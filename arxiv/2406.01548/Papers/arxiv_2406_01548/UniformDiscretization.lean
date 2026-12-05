module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.SymbolicAbstraction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Uniform Box Discretization, Standard Discretized Q-Learning, and Reachable Mismatch

Formalization of coordinate-wise uniform box partitioning, standard center-based uniform
discretization Q-learning (`Algorithm 2`), the discretization-induced reachable-set mismatch
(`Figure 1`), and the symbolic abstraction witness on `plant2DDyn` from
`main.tex` (`arXiv:2406.01548v1`, Sections III-C and IV) under
standard Lean axioms:

1. **Coordinate-wise uniform box partition**: closed sub-boxes `uniformBoxCell lo hi N idx`,
   cell centers `uniformBoxCenter lo hi N idx`, nonemptiness (`uniformBoxCell_nonempty`),
   compactness (`isCompact_uniformBoxCell`), box inclusion and exact covering
   (`uniformBoxCell_subset_box`, `iUnion_uniformBoxCell_eq_box`), and supremum-norm radius
   bounds (`norm_sub_uniformBoxCenter_le`).
2. **Standard uniform-discretization Q-learning (Section III-C, Algorithm 2)**: induced
   deterministic transition kernel `uniformTransPMF`, Bellman optimality operator
   `uniformQBellmanOp` and $\gamma$-contraction `contractingWith_uniformQBellmanOp`, unique fixed
   point `uniformOptQValue`, asynchronous update operator `uniformQUpdate`, and both deterministic
   and stochastic almost-sure convergence (`uniformQUpdate_det_tendsto`,
   `uniformQUpdate_ae_tendsto`).
3. **Discretization-induced reachable-set mismatch (Section III-C & IV, Figure 1)**:
   `uniformDiscretisation_reachable_mismatch` proves both the general Lipschitz reachable-ball
   inclusion inside `reachBall` and an explicit 2D $2 \times 2$ uniform grid witness where a cell
   center and an interior point of the same cell map to distinct grid cells both captured by
   `symTrans`.
4. **Two-dimensional nonlinear symbolic benchmark witness**: `plant2D_symbolic_witness`.

## Main declarations

* Uniform box partition: `uniformBoxCell`, `uniformBoxCell_def`, `uniformBoxCenter`,
  `uniformBoxCenter_def`, `uniformBoxCenter_apply`, `mem_uniformBoxCell_iff`,
  `uniformBoxCenter_mem_uniformBoxCell`, `uniformBoxCell_nonempty`, `isCompact_uniformBoxCell`,
  `uniformBoxCell_subset_box`, `iUnion_uniformBoxCell_eq_box`, `norm_sub_uniformBoxCenter_le`.
* Algorithm 2 (uniform discretization Q-learning): `uniformTransPMF`, `uniformTransPMF_def`,
  `uniformTransPMF_apply`, `uniformQBellmanOp`, `uniformQBellmanOp_def`,
  `uniformQBellmanOp_apply`, `contractingWith_uniformQBellmanOp`, `uniformOptQValue`,
  `uniformOptQValue_def`, `uniformQUpdate`, `uniformQUpdate_def`, `uniformQUpdate_apply`,
  `uniformQUpdate_det_tendsto`, `uniformQUpdate_ae_tendsto`.
* Reachable mismatch & plant witness: `uniformDiscretisation_reachable_mismatch`,
  `plant2D_symbolic_witness`.

## Source correspondence

* Section IV (Uniform coordinate partition): `uniformBoxCell`, `uniformBoxCenter`,
  `iUnion_uniformBoxCell_eq_box`, `norm_sub_uniformBoxCenter_le`.
* Section III-C, Algorithm 2: `uniformTransPMF`,
  `uniformQBellmanOp`, `contractingWith_uniformQBellmanOp`, `uniformOptQValue`,
  `uniformQUpdate`, `uniformQUpdate_det_tendsto`, `uniformQUpdate_ae_tendsto`.
* Section III-C & IV, Figure 1:
  `uniformDiscretisation_reachable_mismatch`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_01548

/-! ### Coordinate-Wise Uniform Box Partition -/

section UniformBoxPartition

/-- Coordinate-wise uniform closed sub-box of `∏ k, [lo k, hi k]` with per-coordinate grid
counts `N : Fin n → ℕ`, indexed by `idx : ∀ k : Fin n, Fin (N k)`. -/
def uniformBoxCell {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) : Set (Fin n → ℝ) :=
  Set.univ.pi fun k ↦ let δ : ℝ := (hi k - lo k) / (N k : ℝ)
    Set.Icc (lo k + ((idx k : ℕ) : ℝ) * δ) (lo k + (((idx k : ℕ) + 1 : ℕ) : ℝ) * δ)

/-- Definitional unfolding of `uniformBoxCell`. -/
theorem uniformBoxCell_def {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) :
    uniformBoxCell lo hi N idx =
      Set.univ.pi fun k ↦ let δ : ℝ := (hi k - lo k) / (N k : ℝ)
        Set.Icc (lo k + ((idx k : ℕ) : ℝ) * δ)
          (lo k + (((idx k : ℕ) + 1 : ℕ) : ℝ) * δ) := rfl

/-- Center point of `uniformBoxCell lo hi N idx`. -/
def uniformBoxCenter {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) : Fin n → ℝ :=
  fun k ↦ lo k + (((idx k : ℕ) : ℝ) + 1 / 2) * ((hi k - lo k) / (N k : ℝ))

/-- Definitional unfolding of `uniformBoxCenter`. -/
theorem uniformBoxCenter_def {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) :
    uniformBoxCenter lo hi N idx =
      fun k ↦ lo k + (((idx k : ℕ) : ℝ) + 1 / 2) * ((hi k - lo k) / (N k : ℝ)) := rfl

/-- Coordinate evaluation of `uniformBoxCenter lo hi N idx`. -/
@[simp, grind =]
theorem uniformBoxCenter_apply {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) (k : Fin n) :
    uniformBoxCenter lo hi N idx k =
      lo k + (((idx k : ℕ) : ℝ) + 1 / 2) * ((hi k - lo k) / (N k : ℝ)) := rfl

/-- Membership characterization for `uniformBoxCell`. -/
theorem mem_uniformBoxCell_iff {n : ℕ} {lo hi : Fin n → ℝ} {N : Fin n → ℕ}
    {idx : ∀ k : Fin n, Fin (N k)} {ξ : Fin n → ℝ} :
    ξ ∈ uniformBoxCell lo hi N idx ↔
      ∀ k, lo k + ((idx k : ℕ) : ℝ) * ((hi k - lo k) / (N k : ℝ)) ≤ ξ k ∧
        ξ k ≤ lo k + (((idx k : ℕ) + 1 : ℕ) : ℝ) * ((hi k - lo k) / (N k : ℝ)) :=
  Set.mem_univ_pi

/-- Every uniform box cell contains its center `uniformBoxCenter lo hi N idx` when `lo ≤ hi`. -/
theorem uniformBoxCenter_mem_uniformBoxCell {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) (hbox : ∀ k, lo k ≤ hi k) :
    uniformBoxCenter lo hi N idx ∈ uniformBoxCell lo hi N idx := by
  rw [mem_uniformBoxCell_iff]; intro k
  have hδ : 0 ≤ (hi k - lo k) / (N k : ℝ) :=
    div_nonneg (sub_nonneg.mpr (hbox k)) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right
    (show ((idx k : ℕ) : ℝ) ≤ (idx k : ℕ) + 1 / 2 by linarith) hδ
  have h2 := mul_le_mul_of_nonneg_right (show ((idx k : ℕ) : ℝ) + 1 / 2 ≤ ((idx k : ℕ) + 1 : ℕ) by
    rw [Nat.cast_add, Nat.cast_one]; linarith) hδ
  simp only [uniformBoxCenter_apply]
  exact ⟨by linarith, by linarith⟩

/-- Every uniform box cell is nonempty when `lo ≤ hi`. -/
theorem uniformBoxCell_nonempty {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) (hbox : ∀ k, lo k ≤ hi k) :
    (uniformBoxCell lo hi N idx).Nonempty :=
  ⟨uniformBoxCenter lo hi N idx, uniformBoxCenter_mem_uniformBoxCell lo hi N idx hbox⟩

/-- Every uniform box cell `uniformBoxCell lo hi N idx` is compact. -/
theorem isCompact_uniformBoxCell {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) : IsCompact (uniformBoxCell lo hi N idx) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every uniform box cell is contained in the ambient box `∏ k, [lo k, hi k]` when `0 < N k`
and `lo k ≤ hi k`. -/
theorem uniformBoxCell_subset_box {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) (hN : ∀ k, 0 < N k) (hbox : ∀ k, lo k ≤ hi k) :
    uniformBoxCell lo hi N idx ⊆ Set.univ.pi fun k ↦ Set.Icc (lo k) (hi k) := by
  intro ξ hξ; rw [mem_uniformBoxCell_iff] at hξ; rw [Set.mem_univ_pi]; intro k
  have hδ : 0 ≤ (hi k - lo k) / (N k : ℝ) :=
    div_nonneg (sub_nonneg.mpr (hbox k)) (Nat.cast_nonneg _)
  have hlo : lo k ≤ ξ k := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (idx k)) hδ, (hξ k).1]
  have hhi : ξ k ≤ hi k := by
    have hm := mul_le_mul_of_nonneg_right
      (show (((idx k : ℕ) + 1 : ℕ) : ℝ) ≤ N k by exact_mod_cast (idx k).isLt) hδ
    have hcancel : (N k : ℝ) * ((hi k - lo k) / (N k : ℝ)) = hi k - lo k :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hN k).ne')
    linarith [(hξ k).2]
  exact ⟨hlo, hhi⟩

private lemma exists_fin_mem_uniformSubinterval {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ m : Fin M, a + (m : ℝ) * ((b - a) / (M : ℝ)) ≤ x ∧
      x ≤ a + (((m : ℕ) + 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ)) := by
  rcases eq_or_lt_of_le hab with rfl | hablt
  · exact ⟨⟨0, hM⟩, by simp [hx.1], by simp [hx.2]⟩
  · set δ : ℝ := (b - a) / (M : ℝ)
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hδpos : 0 < δ := div_pos (sub_pos.mpr hablt) hMpos
    have hMδ : (M : ℝ) * δ = b - a := mul_div_cancel₀ _ hMpos.ne'
    rcases eq_or_lt_of_le hx.2 with rfl | hxlt
    · refine ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, ?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_right
          (show ((M - 1 : ℕ) : ℝ) ≤ M by exact_mod_cast Nat.sub_le M 1) hδpos.le]
      · rw [show (((M - 1 : ℕ) + 1 : ℕ) : ℝ) = M by exact_mod_cast Nat.sub_add_cancel hM, hMδ]
        linarith
    · set t : ℝ := (x - a) / δ
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hδpos.le
      have htM : t < M := by rw [div_lt_iff₀ hδpos, hMδ]; linarith
      set k : ℕ := Nat.floor t
      have hkM : k < M := by
        by_contra hle; rw [not_lt] at hle
        linarith [Nat.floor_le ht0, (by exact_mod_cast hle : (M : ℝ) ≤ k)]
      refine ⟨⟨k, hkM⟩, ?_, ?_⟩
      · linarith [(le_div_iff₀ hδpos).mp (Nat.floor_le ht0)]
      · have hlt_k := (div_lt_iff₀ hδpos).mp (Nat.lt_floor_add_one t)
        rw [← Nat.cast_one, ← Nat.cast_add] at hlt_k; linarith

/-- The uniform box cells `uniformBoxCell lo hi N idx` cover the box `∏ k, [lo k, hi k]`. -/
theorem iUnion_uniformBoxCell_eq_box {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (hN : ∀ k, 0 < N k) (hbox : ∀ k, lo k ≤ hi k) :
    (Set.univ.pi fun k ↦ Set.Icc (lo k) (hi k)) =
      ⋃ idx : (∀ k : Fin n, Fin (N k)), uniformBoxCell lo hi N idx := by
  refine le_antisymm ?_ (Set.iUnion_subset fun idx ↦ uniformBoxCell_subset_box lo hi N idx hN hbox)
  intro ξ hξ; rw [Set.mem_univ_pi] at hξ
  choose idx hidx using fun k ↦ exists_fin_mem_uniformSubinterval (hbox k) (hN k) (hξ k)
  exact Set.mem_iUnion.mpr ⟨idx, mem_uniformBoxCell_iff.mpr hidx⟩

/-- Supremum-norm radius bound: every point `ξ ∈ uniformBoxCell lo hi N idx` lies within
supremum distance `η` of `uniformBoxCenter lo hi N idx` whenever
`(hi k - lo k) / (2 * N k) ≤ η` for every coordinate `k`. -/
theorem norm_sub_uniformBoxCenter_le {n : ℕ} (lo hi : Fin n → ℝ) (N : Fin n → ℕ)
    (idx : ∀ k : Fin n, Fin (N k)) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : ∀ k, (hi k - lo k) / (2 * (N k : ℝ)) ≤ η)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ uniformBoxCell lo hi N idx) :
    ‖ξ - uniformBoxCenter lo hi N idx‖ ≤ η := by
  rw [mem_uniformBoxCell_iff] at hξ
  refine (pi_norm_le_iff_of_nonneg hη₀).mpr fun k ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  set δ : ℝ := (hi k - lo k) / (N k : ℝ)
  have hδ2 : δ / 2 = (hi k - lo k) / (2 * (N k : ℝ)) := by dsimp [δ]; ring
  have hcast : (((idx k : ℕ) + 1 : ℕ) : ℝ) = ((idx k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have hlo := (hξ k).1; have hhi := (hξ k).2; rw [hcast] at hhi
  have hc : uniformBoxCenter lo hi N idx k = lo k + (((idx k : ℕ) : ℝ) + 1 / 2) * δ := rfl
  have hk := hη k; constructor <;> linarith

end UniformBoxPartition

/-! ### Algorithm 2: Standard Discretized Q-Learning on Representative Grid Centers -/

section UniformDiscretizationQLearning

variable {n m : ℕ} {ιS ιA : Type*}

/-- Induced deterministic transition kernel on representative grid cells `ιS` in Algorithm 2:
executing representative action `centerAction j` from representative state `centerState i`
transitions to the assigned grid cell `selectCell (f (centerState i) (centerAction j))`. -/
def uniformTransPMF (selectCell : (Fin n → ℝ) → ιS)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (i : ιS) (j : ιA) : PMF ιS :=
  PMF.pure (selectCell (f (centerState i) (centerAction j)))

/-- Definitional unfolding of `uniformTransPMF`. -/
theorem uniformTransPMF_def (selectCell : (Fin n → ℝ) → ιS)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (i : ιS) (j : ιA) :
    uniformTransPMF selectCell f centerState centerAction i j =
      PMF.pure (selectCell (f (centerState i) (centerAction j))) := rfl

/-- Evaluation of `uniformTransPMF` at a candidate successor cell `i'`. -/
@[simp, grind =]
theorem uniformTransPMF_apply (selectCell : (Fin n → ℝ) → ιS)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (i i' : ιS) (j : ιA) [DecidableEq ιS] :
    uniformTransPMF selectCell f centerState centerAction i j i' =
      if i' = selectCell (f (centerState i) (centerAction j)) then 1 else 0 := by
  rw [uniformTransPMF_def, PMF.pure_apply]
  split_ifs <;> rfl

/-- Optimal Bellman Q-operator for standard uniform-discretization Q-learning (Algorithm 2). -/
def uniformQBellmanOp [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) (γ : ℝ) :
    (ιS × ιA → ℝ) → (ιS × ιA → ℝ) :=
  ProbabilityTheory.mdpQBellmanOp (uniformTransPMF selectCell f centerState centerAction)
    (fun i j ↦ g (centerState i) (centerAction j)) γ

/-- Definitional unfolding of `uniformQBellmanOp`. -/
theorem uniformQBellmanOp_def [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) (γ : ℝ) :
    uniformQBellmanOp selectCell f g centerState centerAction γ =
      ProbabilityTheory.mdpQBellmanOp (uniformTransPMF selectCell f centerState centerAction)
        (fun i j ↦ g (centerState i) (centerAction j)) γ := rfl

/-- Pointwise formula for the Algorithm 2 Bellman Q-operator:
$$(T_{\mathrm{unif}} Q)(i, j) = g(x_i, a_j) + \gamma \max_{j' \in \iota_A}
  Q(\mathrm{selectCell}(f(x_i, a_j)), j').$$ -/
@[simp, grind =]
theorem uniformQBellmanOp_apply [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) (γ : ℝ) (q : ιS × ιA → ℝ) (ij : ιS × ιA) :
    uniformQBellmanOp selectCell f g centerState centerAction γ q ij =
      g (centerState ij.1) (centerAction ij.2) +
        γ * Finset.univ.sup' Finset.univ_nonempty
          (fun j' ↦ q (selectCell (f (centerState ij.1) (centerAction ij.2)), j')) := by
  classical
  rw [uniformQBellmanOp_def, ProbabilityTheory.mdpQBellmanOp_apply]
  congr 2
  let iNext : ιS := selectCell (f (centerState ij.1) (centerAction ij.2))
  calc ∑ i' : ιS,
        (uniformTransPMF selectCell f centerState centerAction ij.1 ij.2 i').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ q (i', j'))
      = ∑ i' : ιS,
          (if i' = iNext then (1 : ℝ) else 0) *
            Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ q (i', j')) := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [uniformTransPMF_apply]; split_ifs <;> simp
    _ = Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ q (iNext, j')) := by
          simp

/-- For `0 ≤ γ < 1`, `uniformQBellmanOp` is a supremum-norm $\gamma$-contraction on
`ιS × ιA → ℝ`. -/
theorem contractingWith_uniformQBellmanOp [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0)
      (uniformQBellmanOp selectCell f g centerState centerAction γ) :=
  ProbabilityTheory.contractingWith_mdpQBellmanOp
    (uniformTransPMF selectCell f centerState centerAction)
    (fun i j ↦ g (centerState i) (centerAction j)) hγ₀ hγ₁

/-- Unique optimal $Q$-value table for standard uniform discretization (Algorithm 2). -/
def uniformOptQValue [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ιS × ιA → ℝ :=
  ProbabilityTheory.mdpOptQValue (uniformTransPMF selectCell f centerState centerAction)
    (fun i j ↦ g (centerState i) (centerAction j)) hγ₀ hγ₁

/-- Definitional unfolding of `uniformOptQValue`. -/
theorem uniformOptQValue_def [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    uniformOptQValue selectCell f g centerState centerAction hγ₀ hγ₁ =
      ProbabilityTheory.mdpOptQValue (uniformTransPMF selectCell f centerState centerAction)
        (fun i j ↦ g (centerState i) (centerAction j)) hγ₀ hγ₁ := rfl

/-- Single-step tabular Q-learning update in Algorithm 2:
$$Q(x, a) \leftarrow (1 - \alpha) Q(x, a) + \alpha \bigl(g(x, a) +
  \gamma \max_{a' \in H} Q(x', a')\bigr),$$
where $x'$ is the grid representative associated with $f(x, a)$. -/
def uniformQUpdate [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) (γ α : ℝ) (q : ιS × ιA → ℝ) (ij : ιS × ιA) : ℝ :=
  (1 - α) * q ij + α * uniformQBellmanOp selectCell f g centerState centerAction γ q ij

/-- Definitional unfolding of `uniformQUpdate`. -/
theorem uniformQUpdate_def [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) (γ α : ℝ) (q : ιS × ιA → ℝ) (ij : ιS × ιA) :
    uniformQUpdate selectCell f g centerState centerAction γ α q ij =
      (1 - α) * q ij + α * uniformQBellmanOp selectCell f g centerState centerAction γ q ij :=
  rfl

/-- Pointwise evaluation of `uniformQUpdate`. -/
@[simp, grind =]
theorem uniformQUpdate_apply [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) (γ α : ℝ) (q : ιS × ιA → ℝ) (ij : ιS × ιA) :
    uniformQUpdate selectCell f g centerState centerAction γ α q ij =
      (1 - α) * q ij + α * (g (centerState ij.1) (centerAction ij.2) +
        γ * Finset.univ.sup' Finset.univ_nonempty
          (fun j' ↦ q (selectCell (f (centerState ij.1) (centerAction ij.2)), j'))) := by
  rw [uniformQUpdate_def, uniformQBellmanOp_apply]

/-- Deterministic asynchronous convergence of Algorithm 2 (`uniformQUpdate`) with Robbins–Monro
step sizes `α_k(i, j) ∈ [0, 1]`, `∑_k α_k(i, j) = ∞`, and vanishing perturbation `w_k(i, j) → 0`
to `uniformOptQValue`. -/
theorem uniformQUpdate_det_tendsto [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q α w : ℕ → ιS × ιA → ℝ}
    (hq : ∀ k ij, q (k + 1) ij =
      uniformQUpdate selectCell f g centerState centerAction γ (α k ij) (q k) ij +
        α k ij * w k ij)
    (hα₀ : ∀ k ij, 0 ≤ α k ij) (hα₁ : ∀ k ij, α k ij ≤ 1)
    (hα_ns : ∀ ij, ¬ Summable (fun k ↦ α k ij))
    (hw : ∀ ij, Tendsto (fun k ↦ w k ij) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 (uniformOptQValue selectCell f g centerState centerAction hγ₀ hγ₁)) := by
  have hT := contractingWith_uniformQBellmanOp selectCell f g centerState centerAction hγ₀ hγ₁
  have hconv := ProbabilityTheory.detAsyncContraction_tendsto hγ₀ hT
    (x := q) (α := α) (w := w)
    (fun k ij ↦ by
      rw [hq k ij, uniformQUpdate_def, uniformQBellmanOp_def]
      ring)
    hα₀ hα₁ hα_ns hw
  simpa only [uniformOptQValue_def, ProbabilityTheory.mdpOptQValue_def,
    uniformQBellmanOp_def] using hconv

/-- Stochastic almost-sure convergence of Algorithm 2
under random exploration/sampling on a filtered probability space. -/
theorem uniformQUpdate_ae_tendsto [Fintype ιS] [Fintype ιA] [Nonempty ιA]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace ιS] [MeasurableSingletonClass ιS]
    (selectCell : (Fin n → ℝ) → ιS) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (centerState : ιS → Fin n → ℝ)
    (centerAction : ιA → Fin m → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → Ω → ιS × ιA → ℝ} {α : ℕ → Ω → ιS × ιA → ℝ}
    {nextCell : ℕ → ιS → ιA → Ω → ιS} {rewardSample : ℕ → ιS → ιA → Ω → ℝ}
    (hQ_meas : StronglyAdapted ℱ Q) (hα_meas : StronglyAdapted ℱ α)
    (hS'_meas : ∀ k i j, Measurable[ℱ (k + 1)] (nextCell k i j))
    (hR_meas : ∀ k i j, StronglyMeasurable[ℱ (k + 1)] (rewardSample k i j))
    (hQ_upd : ∀ k ω (ij : ιS × ιA),
      Q (k + 1) ω ij = (1 - α k ω ij) * Q k ω ij +
        α k ω ij * (rewardSample k ij.1 ij.2 ω +
          γ * Finset.univ.sup' Finset.univ_nonempty
            (fun j' ↦ Q k ω (nextCell k ij.1 ij.2 ω, j'))))
    (hα₀ : ∀ k ω ij, 0 ≤ α k ω ij) (hα₁ : ∀ k ω ij, α k ω ij ≤ 1)
    {Q_max R_max : ℝ} (hQ₀ : ∀ ω ij, |Q 0 ω ij| ≤ Q_max)
    (hR_bdd : ∀ k i j ω, |rewardSample k i j ω| ≤ R_max)
    (hR_mean : ∀ k i j,
      μ[rewardSample k i j | ℱ k] =ᵐ[μ] fun _ ↦ g (centerState i) (centerAction j))
    (hP_law : ∀ k i j i',
      μ[Set.indicator {ω | nextCell k i j ω = i'} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun _ ↦ (uniformTransPMF selectCell f centerState centerAction i j i').toReal)
    (hα_ns : ∀ ij, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω ij))
    (hα_sq : ∀ ij, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω ij ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Q k ω) atTop
      (𝓝 (uniformOptQValue selectCell f g centerState centerAction hγ₀ hγ₁)) :=
  ProbabilityTheory.watkins_qLearning_ae_tendsto
    (uniformTransPMF selectCell f centerState centerAction)
    (fun i j ↦ g (centerState i) (centerAction j)) hγ₀ hγ₁
    hQ_meas hα_meas hS'_meas hR_meas hQ_upd hα₀ hα₁ hQ₀ hR_bdd hR_mean hP_law hα_ns hα_sq

end UniformDiscretizationQLearning

/-! ### Discretization-Induced Reachable-Set Mismatch (Figure 1) and Plant Witness -/

section ReachableMismatchAndWitness

/-- Discretization-induced reachable-set mismatch (Section III-C & Figure 1):
1. Under Lipschitz dynamics `f` and cell radii `(η, μ)`, every trajectory `f ξ v` from
   `(ξ, v) ∈ cellState i × cellAction j` stays within `reachBall` and hits some symbolic
   successor cell in `symTrans`.
2. In standard center-based uniform discretization (Algorithm 2), two points in the same grid
   cell can land in disjoint successor cells: on the $2 \times 2$ uniform grid on $[-1, 1]^2$
   with translation $f(\xi, v) = \xi + (1/4, 1/4)$, the center $(-1/2, -1/2)$ of cell $(0, 0)$
   maps into cell $(0, 0)$ whereas $(-1/8, -1/8) \in \mathrm{cell}(0, 0)$ maps to $(1/8, 1/8) \in
   \mathrm{cell}(1, 1) \setminus \mathrm{cell}(0, 0)$, while both $(0, 0)$ and $(1, 1)$ belong to
   `symTrans`. -/
theorem uniformDiscretisation_reachable_mismatch :
    (∀ {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
      {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
      {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
      {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
      {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ},
      IsDynamicsLipschitz S A_adm f Lfξ Lfv →
      S = (⋃ i', cellState i') →
      (∀ i, centerState i ∈ cellState i) →
      (∀ j, centerAction j ∈ cellAction j) →
      (∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ) →
      (∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η) →
      (∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ) →
      ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j,
          f ξ v ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j ∧
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j,
            f ξ v ∈ cellState i') ∧
    (let loS : Fin 2 → ℝ := fun _ ↦ -1
     let hiS : Fin 2 → ℝ := fun _ ↦ 1
     let NS : Fin 2 → ℕ := fun _ ↦ 2
     let cellS := uniformBoxCell loS hiS NS
     let centerS := uniformBoxCenter loS hiS NS
     let centerA : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
     let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun ξ _ k ↦ ξ k + 1 / 4
     let i00 : ∀ k : Fin 2, Fin (NS k) := fun _ ↦ ⟨0, by decide⟩
     let i11 : ∀ k : Fin 2, Fin (NS k) := fun _ ↦ ⟨1, by decide⟩
     let ξ : Fin 2 → ℝ := fun _ ↦ -1 / 8
     let v : Fin 1 → ℝ := fun _ ↦ 0
     f (centerS i00) (centerA 0) ∈ cellS i00 ∧
     ξ ∈ cellS i00 ∧
     f ξ v ∈ cellS i11 ∧
     f ξ v ∉ cellS i00 ∧
     i00 ∈ symTrans cellS f 1 0 (1 / 2) 0 centerS centerA i00 0 ∧
     i11 ∈ symTrans cellS f 1 0 (1 / 2) 0 centerS centerA i00 0) := by
  refine ⟨?_, ?_⟩
  · intro n m ιS ιA _ _ S A_adm cellState cellAction f Lfξ Lfv η μ centerState centerAction
      hf hcov hcenS hcenA hsubA hradS hradA i j hj ξ hξ v hv
    have hsubS : ∀ i', cellState i' ⊆ S := fun i' x hx ↦ hcov ▸ Set.mem_iUnion.mpr ⟨i', hx⟩
    have hball : f ξ v ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j :=
      f_mem_reachBall hf (hsubS i hξ) (hsubS i (hcenS i))
        (hsubA i j ξ hξ hv) (hsubA i j (centerState i) (hcenS i) (hcenA j))
        (hradS i ξ hξ) (hradA j v hv)
    obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp (hcov ▸ (mem_symEnabled_iff.mp hj) hball)
    exact ⟨hball, i', mem_symTrans_iff.mpr ⟨f ξ v, hi', hball⟩, hi'⟩
  · intro loS hiS NS cellS centerS centerA f i00 i11 ξ v
    have hcen00 : ∀ k, centerS i00 k = -1 / 2 := fun k ↦ by
      simp only [centerS, uniformBoxCenter_apply, i00, loS, hiS, NS]
      norm_num
    have hf_cen : f (centerS i00) (centerA 0) ∈ cellS i00 := by
      rw [mem_uniformBoxCell_iff]
      intro k
      simp only [f, hcen00, loS, hiS, NS, i00]
      norm_num
    have hξ_mem : ξ ∈ cellS i00 := by
      rw [mem_uniformBoxCell_iff]
      intro k
      simp only [ξ, loS, hiS, NS, i00]
      norm_num
    have hfx_mem : f ξ v ∈ cellS i11 := by
      rw [mem_uniformBoxCell_iff]
      intro k
      simp only [f, ξ, loS, hiS, NS, i11]
      norm_num
    have hfx_nmem : f ξ v ∉ cellS i00 := by
      rw [mem_uniformBoxCell_iff]
      intro hmem
      have hk := (hmem 0).2
      simp only [f, ξ, loS, hiS, NS, i00] at hk
      norm_num at hk
    have hball_cen : f (centerS i00) (centerA 0) ∈
        reachBall f 1 0 (1 / 2) 0 centerS centerA i00 0 :=
      Metric.mem_closedBall_self (by norm_num)
    have hball_fx : f ξ v ∈ reachBall f 1 0 (1 / 2) 0 centerS centerA i00 0 := by
      rw [mem_reachBall_iff_norm]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ ?_
      simp only [Pi.sub_apply, Real.norm_eq_abs, f, ξ, hcen00]
      norm_num
    refine ⟨hf_cen, hξ_mem, hfx_mem, hfx_nmem, ?_, ?_⟩
    · exact mem_symTrans_iff.mpr ⟨f (centerS i00) (centerA 0), hf_cen, hball_cen⟩
    · exact mem_symTrans_iff.mpr ⟨f ξ v, hfx_mem, hball_fx⟩

private lemma plant2DDyn_norm_le {ξ : Fin 2 → ℝ} (hξ : ξ ∈ plant2DState)
    {v : Fin 1 → ℝ} (hv : v ∈ plant2DAction) : ‖plant2DDyn ξ v‖ ≤ 3 / 5 := by
  have hξ0 := abs_le.mpr (Set.mem_univ_pi.mp hξ 0)
  have hξ1 := abs_le.mpr (Set.mem_univ_pi.mp hξ 1)
  have hv0 := abs_le.mpr (Set.mem_univ_pi.mp hv 0); have hcos := Real.abs_cos_le_one (3 * ξ 1)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  fin_cases i
  · change |1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)| ≤ 3 / 5
    linarith [show |1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)| ≤
      1 / 2 * |ξ 0| + 1 / 10 * |Real.cos (3 * ξ 1)| by
        simpa [abs_mul] using abs_add_le (1 / 2 * ξ 0) (1 / 10 * Real.cos (3 * ξ 1))]
  · change |1 / 2 * ξ 1 + 1 / 100 * v 0| ≤ 3 / 5
    linarith [show |1 / 2 * ξ 1 + 1 / 100 * v 0| ≤ 1 / 2 * |ξ 1| + 1 / 100 * |v 0| by
      simpa [abs_mul] using abs_add_le (1 / 2 * ξ 1) (1 / 100 * v 0)]

private lemma plant2DDyn_isDynamicsLipschitz :
    IsDynamicsLipschitz plant2DState (fun _ ↦ plant2DAction) plant2DDyn (4 / 5) (1 / 100) := by
  refine ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have h1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have hu : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
  fin_cases i
  · have hcos : |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| ≤ 3 * |ξ 1 - ξ' 1| := by
      simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (3 * ξ 1) (3 * ξ' 1)
    have habs : |1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1))| ≤
        1 / 2 * |ξ 0 - ξ' 0| + 1 / 10 * |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| := by
      simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 0 - ξ' 0))
        (1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)))
    change |(1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1))| ≤ 4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
    rw [show (1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1)) =
        1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)) by ring]
    nlinarith [norm_nonneg (v - v')]
  · have habs : |1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0)| ≤
        1 / 2 * |ξ 1 - ξ' 1| + 1 / 100 * |v 0 - v' 0| := by
      simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 1 - ξ' 1)) (1 / 100 * (v 0 - v' 0))
    change |(1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0)| ≤
      4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
    rw [show (1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0) =
        1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0) by ring]
    nlinarith [norm_nonneg (ξ - ξ')]

private lemma plant2DReward_isRewardLipschitz :
    IsRewardLipschitz plant2DState (fun _ ↦ plant2DAction) plant2DReward 4 0 := by
  refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' v _ v' _ ↦ ?_⟩
  have hξ0 := abs_le.mpr (Set.mem_univ_pi.mp hξ 0)
  have hξ1 := abs_le.mpr (Set.mem_univ_pi.mp hξ 1)
  have hξ'0 := abs_le.mpr (Set.mem_univ_pi.mp hξ' 0)
  have hξ'1 := abs_le.mpr (Set.mem_univ_pi.mp hξ' 1)
  have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have ha0 : |ξ' 0 + ξ 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have ha1 : |ξ' 1 + ξ 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have habs := abs_add_le ((ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)) ((ξ' 1 - ξ 1) * (ξ' 1 + ξ 1))
  rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
  have hm0 := mul_le_mul hd0 ha0 (abs_nonneg _) (norm_nonneg _)
  have hm1 := mul_le_mul hd1 ha1 (abs_nonneg _) (norm_nonneg _)
  change |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤ 4 * ‖ξ - ξ'‖ + 0 * ‖v - v'‖
  rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
      (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
  linarith

/-- Non-vacuity witness instantiating `uniformBoxCell`, `uniformBoxCenter`,
`prop1_altSimulation`, `thm2_symOptimalValues`, `cor2_symGreedyPolicies`, and
`alg3_symQLearning_det_tendsto` on the two-dimensional nonlinear benchmark plant `plant2DDyn`. -/
theorem plant2D_symbolic_witness :
    let loS : Fin 2 → ℝ := fun _ ↦ -1; let hiS : Fin 2 → ℝ := fun _ ↦ 1
    let NS : Fin 2 → ℕ := fun _ ↦ 4; let loA : Fin 1 → ℝ := fun _ ↦ -1
    let hiA : Fin 1 → ℝ := fun _ ↦ 1; let NA : Fin 1 → ℕ := fun _ ↦ 2
    let cellS := uniformBoxCell loS hiS NS; let centerS := uniformBoxCenter loS hiS NS
    let cellA := uniformBoxCell loA hiA NA; let centerA := uniformBoxCenter loA hiA NA
    let E := symEnabled plant2DState plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA
    let Δ := symTrans cellS plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA
    SetRel.IsFullAltSimulation
      (symTransRel cellS plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA)
      (symEnabledSet plant2DState plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA)
      (concreteTransRel plant2DState plant2DAction plant2DDyn)
      (enabledInputs plant2DState plant2DAction plant2DDyn) (symAltRel plant2DState cellS) ∧
    ∃ (hE : ∀ i, (E i).Nonempty) (hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty)
      (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1)
      (qMax qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ),
      symMinOptValue plant2DState cellS cellA plant2DDyn plant2DReward
          (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ hγ₀ hγ₁ ≤
        symMaxOptValue plant2DState cellS cellA plant2DDyn plant2DReward
          (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ hγ₀ hγ₁ ∧
      Tendsto qMax atTop (𝓝 (symMaxOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
        (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ hγ₀ hγ₁)) ∧
      Tendsto qMin atTop (𝓝 (symMinOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
        (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ hγ₀ hγ₁)) := by
  intro loS hiS NS loA hiA NA cellS centerS cellA centerA E Δ
  have hboxS : ∀ k : Fin 2, loS k ≤ hiS k := fun _ ↦ by norm_num [loS, hiS]
  have hboxA : ∀ k : Fin 1, loA k ≤ hiA k := fun _ ↦ by norm_num [loA, hiA]
  have hNS : ∀ k : Fin 2, 0 < NS k := fun _ ↦ by decide
  have hNA : ∀ k : Fin 1, 0 < NA k := fun _ ↦ by decide
  have hsubS : ∀ i, cellS i ⊆ plant2DState :=
    fun i ↦ uniformBoxCell_subset_box loS hiS NS i hNS hboxS
  have hsubA : ∀ j, cellA j ⊆ plant2DAction :=
    fun j ↦ uniformBoxCell_subset_box loA hiA NA j hNA hboxA
  have hinv : ∀ i j,
      reachBall plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA i j ⊆
        plant2DState := by
    intro i j y hy; rw [mem_reachBall_iff_norm] at hy
    have hc_norm := plant2DDyn_norm_le
      (hsubS i (uniformBoxCenter_mem_uniformBoxCell loS hiS NS i hboxS))
      (hsubA j (uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA))
    have hy_norm : ‖y‖ ≤ 1 := by
      have htri := norm_add_le (y - plant2DDyn (centerS i) (centerA j))
        (plant2DDyn (centerS i) (centerA j))
      rw [sub_add_cancel] at htri; linarith
    refine Set.mem_univ_pi.mpr fun k ↦ ?_
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]; exact (norm_le_pi_norm y k).trans hy_norm
  have hE : ∀ i, (E i).Nonempty := symEnabled_nonempty_of_invariant hinv
  have hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty := fun _ _ hj ↦ symTrans_nonempty_of_enabled
    (by norm_num) (iUnion_uniformBoxCell_eq_box loS hiS NS hNS hboxS) hj
  let α : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    fun k _ ↦ 1 / ((k : ℝ) + 1)
  have hα₀ : ∀ k ij, 0 ≤ α k ij := fun k _ ↦ by positivity
  have hα₁ : ∀ k ij, α k ij ≤ 1 := fun k _ ↦ by
    dsimp [α]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hα_ns : ∀ ij, ¬ Summable (fun k ↦ α k ij) := fun _ ↦
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.not_summable
  let qMax : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMaxOptQBellmanOp E hE Δ hΔ
        (symRewardMax cellS cellA plant2DReward) (1 / 2) prev ij)
  let qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMinOptQBellmanOp E hE Δ hΔ
        (symRewardMin cellS cellA plant2DReward) (1 / 2) prev ij)
  obtain ⟨hqMax_conv, hqMin_conv⟩ := alg3_symQLearning_det_tendsto plant2DState cellS cellA
    plant2DDyn plant2DReward (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
    (γ := 1 / 2) (by norm_num) (by norm_num) (qMax := qMax) (qMin := qMin)
    (fun _ _ ↦ by dsimp [qMax, E, Δ]; simp only [add_zero])
    (fun _ _ ↦ by dsimp [qMin, E, Δ]; simp only [add_zero])
    hα₀ hα₁ hα₀ hα₁ hα_ns hα_ns (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
  exact ⟨prop1_altSimulation plant2DDyn_isDynamicsLipschitz
      (iUnion_uniformBoxCell_eq_box loS hiS NS hNS hboxS)
      (fun i ↦ uniformBoxCenter_mem_uniformBoxCell loS hiS NS i hboxS)
      (fun j ↦ uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA) hsubA
      (fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le loS hiS NS i (by norm_num)
        (fun _ ↦ by norm_num [loS, hiS, NS]) hξ)
      (fun j v hv ↦ norm_sub_uniformBoxCenter_le loA hiA NA j (by norm_num)
        (fun _ ↦ by norm_num [loA, hiA, NA]) hv),
    hE, hΔ, by norm_num, by norm_num, qMax, qMin,
    (symMinOptValue_le_symMaxOptValue plant2DReward_isRewardLipschitz
      (fun i ↦ uniformBoxCell_nonempty loS hiS NS i hboxS)
      (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
      (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
      (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
      hsubS (fun _ j _ _ ↦ hsubA j) hE hΔ (by norm_num) (by norm_num)).1,
    hqMax_conv, hqMin_conv⟩

end ReachableMismatchAndWitness

end Papers.arxiv_2406_01548

end

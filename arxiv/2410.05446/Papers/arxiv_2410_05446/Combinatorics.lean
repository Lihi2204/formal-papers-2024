module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SortContraction
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Combinatorial Sorting-Coorbit and Stabiliser Lemmas

This module formalizes Section 3 of Balan, Tsoukanis, and Wellershoff,
*Stability of sorting based embeddings* (`arXiv:2410.05446`), establishing the combinatorial
properties of sorting permutations, coordinate stabilisers, hyperplane distances, coordinate
oscillation, and isometric group stabilisers used in the stability proof.

## Main declarations

* `Papers.arxiv_2410_05446.permAct`, `Papers.arxiv_2410_05446.sortingPerms`,
  `Papers.arxiv_2410_05446.vecStabiliser`,
  `Papers.arxiv_2410_05446.sortingPerms_eq_coset`:
  left permutation action on `Fin M → ℝ`, sorting coorbits `L(x)`, coordinate stabiliser
  subgroups `H(x)`, and the coset identity `L(x) = σ H(x)`.
* `Papers.arxiv_2410_05446.hyperplaneDist`,
  `Papers.arxiv_2410_05446.hyperplaneDist_eq_iInf_stabiliser`,
  `Papers.arxiv_2410_05446.hyperplaneDist_eq_iInf_sortingPerms`:
  the hyperplane distance `δ(x) : WithTop ℝ` (taking `⊤` on constant vectors) and its
  reformulations via `H(x)` and `L(x)`.
* `Papers.arxiv_2410_05446.minMaxDiff`, `Papers.arxiv_2410_05446.diffMatrix`,
  `Papers.arxiv_2410_05446.minMaxDiff_eq_norm_diffMatrix_mulVec`,
  `Papers.arxiv_2410_05446.minMaxDiff_le_sqrt_two_mul_norm`:
  coordinate spread `Δ(x)`, pairwise difference matrix `D`, triangle and homogeneity properties,
  and the `ℓ²`-norm bound `Δ(x) ≤ √2 ‖x‖₂`.
* `Papers.arxiv_2410_05446.prop_useless_inequality_counterexample`,
  `Papers.arxiv_2410_05446.hyperplaneDist_le_minMaxDiff`:
  counterexample on constant vectors and the sharp nonconstant inequality `δ(x) ≤ Δ(x)`.
* `Papers.arxiv_2410_05446.sortingPerms_add_subset`,
  `Papers.arxiv_2410_05446.sortingPerms_add_smul_eq`,
  `Papers.arxiv_2410_05446.sortingPerms_linearCombo_eq`,
  `Papers.arxiv_2410_05446.hyperplaneDist_linearCombo_bounds`,
  `Papers.arxiv_2410_05446.lem_finally_done_counterexample`,
  `Papers.arxiv_2410_05446.sortingPerms_linearCombo_add_eq`:
  perturbation stability of sorting permutations, stabilisers, and hyperplane distances.
* `Papers.arxiv_2410_05446.groupStabiliser`, `Papers.arxiv_2410_05446.stabiliserGap`,
  `Papers.arxiv_2410_05446.groupStabiliser_add_le`:
  stabilisers `H(v)` of an isometric group action and the perturbation inclusion
  `H(v + w) ≤ H(v)`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.05446`):

* `\label{prop:sorting_stabiliser}`: `sortingPerms_eq_coset`.
* `\label{prop:reexpress_d}`: `hyperplaneDist_eq_iInf_stabiliser`,
  `hyperplaneDist_eq_iInf_sortingPerms`.
* `\label{prop:useless_inequality}`: `prop_useless_inequality_counterexample` (constant-vector
  discrepancy) and `hyperplaneDist_le_minMaxDiff`, `hyperplaneDist_le_minMaxDiff_iff` (sharp
  nonconstant repair).
* `\label{lem:simple_inclusion:sec:D}`: `sortingPerms_add_subset`, `vecStabiliser_add_le`.
* `\label{lem:equality_along_interval:sec:D}`: `sortingPerms_add_smul_eq`,
  `vecStabiliser_add_smul_eq`.
* `\label{lem:stability_of_sets:sec:D}`: `sortingPerms_linearCombo_eq`,
  `vecStabiliser_linearCombo_eq`, `hyperplaneDist_linearCombo_bounds` (generalized to arbitrary
  real coefficients `c : Fin p → ℝ`).
* `\label{lem:finally_done:sec:D}`: `lem_finally_done_counterexample` (boundary equality
  discrepancy) and repaired forms `sortingPerms_linearCombo_add_eq_of_lt`,
  `vecStabiliser_linearCombo_add_eq_of_lt`, `sortingPerms_linearCombo_add_eq`,
  `vecStabiliser_linearCombo_add_eq`, `sortingPerms_linearCombo_add_eq'`,
  `vecStabiliser_linearCombo_add_eq'` (generalized to arbitrary `c : Fin p → ℝ`).
* `\label{lem:simple_inclusion_stabilisers}`: `groupStabiliser_add_le`,
  `groupStabiliser_add_le_of_forall`.

## Formalization Notes

Two boundary discrepancies in Section 3 of `arXiv:2410.05446` are recorded and repaired here:

1. In Proposition `\label{prop:useless_inequality}` (`main.tex` lines 794–796), the inequality
   `δ(x) ≤ Δ(x)` is stated for every `x ∈ ℝ^M`. For a constant vector (for example
   `x = 0 : Fin 2 → ℝ`), the minimum over `{i, j | x_i ≠ x_j}` is empty (`⊤` in `WithTop ℝ`)
   while `Δ(x) = 0`. `prop_useless_inequality_counterexample` exhibits this counterexample, and
   `hyperplaneDist_le_minMaxDiff_iff` proves `δ(x) ≤ Δ(x)` holds if and only if `x` is
   nonconstant (`∃ i j, x i ≠ x j`).
2. In Lemma `\label{lem:finally_done:sec:D}` (`main.tex` lines 961–973), both perturbation
   bounds use non-strict `≤ (1 / 2) * δ(∑ x_k)`. When equality holds in both bounds, ties can
   be created in `∑ c_k x_k + y` that are absent from `∑ x_k + y` (for example `p = 2`,
   `M = 2`, `x₀ = (4, 0)`, `x₁ = (2, 0)`, `c₀ = c₁ = 1 / 2`, `y = (0, 3)`).
   `lem_finally_done_counterexample` exhibits this witness, and
   `sortingPerms_linearCombo_add_eq_of_lt` / `sortingPerms_linearCombo_add_eq` /
   `sortingPerms_linearCombo_add_eq'` prove the repaired statement whenever `Δ(y) < (1 - ε) * δ`
   (or either `1 / 2` bound is strict).
-/

@[expose] public section

namespace Papers.arxiv_2410_05446

open Finset Function

/-! ### 1. Permutation action, sorting coorbits, and stabilisers -/

section SortingCoorbits

/-- Left coordinate-permutation action of `σ : Equiv.Perm (Fin M)` on `x : Fin M → ℝ`, given by
`(permAct σ x) i = x (σ⁻¹ i)`. -/
def permAct {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ x (σ⁻¹ i)

theorem permAct_def {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    permAct σ x = fun i ↦ x (σ⁻¹ i) := rfl

@[simp, grind =]
theorem permAct_apply {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) (i : Fin M) :
    permAct σ x i = x (σ⁻¹ i) := rfl

@[simp]
theorem permAct_one {M : ℕ} (x : Fin M → ℝ) : permAct 1 x = x := rfl

theorem permAct_mul {M : ℕ} (τ σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    permAct (τ * σ) x = permAct τ (permAct σ x) := by
  ext i; simp [permAct_apply, mul_inv_rev]

@[simp]
theorem permAct_inv_cancel {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    permAct σ⁻¹ (permAct σ x) = x := by rw [← permAct_mul, inv_mul_cancel, permAct_one]

@[simp]
theorem permAct_cancel_inv {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    permAct σ (permAct σ⁻¹ x) = x := by rw [← permAct_mul, mul_inv_cancel, permAct_one]

@[simp]
theorem permAct_zero {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    permAct σ (0 : Fin M → ℝ) = 0 := rfl

@[simp]
theorem permAct_add {M : ℕ} (σ : Equiv.Perm (Fin M)) (x y : Fin M → ℝ) :
    permAct σ (x + y) = permAct σ x + permAct σ y := rfl

@[simp]
theorem permAct_sub {M : ℕ} (σ : Equiv.Perm (Fin M)) (x y : Fin M → ℝ) :
    permAct σ (x - y) = permAct σ x - permAct σ y := rfl

@[simp]
theorem permAct_neg {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    permAct σ (-x) = -permAct σ x := rfl

@[simp]
theorem permAct_smul {M : ℕ} (σ : Equiv.Perm (Fin M)) (c : ℝ) (x : Fin M → ℝ) :
    permAct σ (c • x) = c • permAct σ x := rfl

@[simp]
theorem permAct_const {M : ℕ} (σ : Equiv.Perm (Fin M)) (c : ℝ) :
    permAct σ (fun _ : Fin M ↦ c) = fun _ ↦ c := rfl

theorem permAct_sum {M : ℕ} {ι : Type*} (s : Finset ι) (σ : Equiv.Perm (Fin M))
    (f : ι → Fin M → ℝ) :
    permAct σ (∑ k ∈ s, f k) = ∑ k ∈ s, permAct σ (f k) := by ext i; simp [permAct_apply]

theorem permAct_eq_comp_inv {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    permAct σ x = x ∘ ⇑(σ⁻¹) := rfl

@[simp]
theorem decSort_permAct {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    TauCeti.decSort (permAct σ x) = TauCeti.decSort x := by
  rw [permAct_eq_comp_inv, TauCeti.decSort_comp_perm]

@[simp]
theorem norm_permAct {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    ‖permAct σ x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦
      by rw [permAct_apply]; exact norm_le_pi_norm x (σ⁻¹ i)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (permAct σ x))).2 fun i ↦ ?_
    have hi : x i = permAct σ x (σ i) := by simp [permAct_apply]
    rw [hi]; exact norm_le_pi_norm (permAct σ x) (σ i)

/-- The set `L(x) ⊆ S_M` of permutations sorting `x : Fin M → ℝ` in nonincreasing order. -/
def sortingPerms {M : ℕ} (x : Fin M → ℝ) : Set (Equiv.Perm (Fin M)) :=
  {σ | permAct σ x = TauCeti.decSort x}

theorem sortingPerms_def {M : ℕ} (x : Fin M → ℝ) :
    sortingPerms x = {σ | permAct σ x = TauCeti.decSort x} := rfl

@[simp, grind =]
theorem mem_sortingPerms_iff {M : ℕ} {x : Fin M → ℝ} {σ : Equiv.Perm (Fin M)} :
    σ ∈ sortingPerms x ↔ permAct σ x = TauCeti.decSort x := Iff.rfl

theorem mem_sortingPerms_iff_antitone {M : ℕ} {x : Fin M → ℝ} {σ : Equiv.Perm (Fin M)} :
    σ ∈ sortingPerms x ↔ Antitone (permAct σ x) := by
  rw [mem_sortingPerms_iff]
  refine ⟨fun h ↦ h ▸ TauCeti.decSort_antitone x, fun h ↦ ?_⟩
  calc permAct σ x = TauCeti.decSort (permAct σ x) :=
        (TauCeti.decSort_eq_self_of_antitone h).symm
    _ = TauCeti.decSort x := decSort_permAct σ x

theorem mem_sortingPerms_iff_forall_lt {M : ℕ} {x : Fin M → ℝ} {σ : Equiv.Perm (Fin M)} :
    σ ∈ sortingPerms x ↔ ∀ ⦃i j : Fin M⦄, i < j → permAct σ x j ≤ permAct σ x i := by
  rw [mem_sortingPerms_iff_antitone]
  refine ⟨fun h _ _ hij ↦ h hij.le, fun h i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact h hlt

/-- Every finite real tuple admits at least one sorting permutation. -/
theorem sortingPerms_nonempty {M : ℕ} (x : Fin M → ℝ) : (sortingPerms x).Nonempty := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  exact ⟨σ⁻¹, mem_sortingPerms_iff.2 (by ext i; simp [permAct_apply, hσ])⟩

theorem sortingPerms_eq_univ_of_const {M : ℕ} {x : Fin M → ℝ}
    (hx : ∀ i j : Fin M, x i = x j) : sortingPerms x = Set.univ := by
  ext σ; simp only [Set.mem_univ, iff_true, mem_sortingPerms_iff_forall_lt]
  exact fun i j _ ↦ (hx (σ⁻¹ j) (σ⁻¹ i)).le

theorem sortingPerms_const_add {M : ℕ} (x : Fin M → ℝ) (c : ℝ) :
    sortingPerms ((fun _ ↦ c) + x) = sortingPerms x := by
  ext σ; simp only [mem_sortingPerms_iff_forall_lt, permAct_apply, Pi.add_apply]
  constructor <;> intro h i j hij <;> linarith [h hij]

/-- The stabiliser subgroup `H(x) ≤ S_M` of `x : Fin M → ℝ` under coordinate permutation. -/
def vecStabiliser {M : ℕ} (x : Fin M → ℝ) : Subgroup (Equiv.Perm (Fin M)) where
  carrier := {σ | permAct σ x = x}
  mul_mem' {τ σ} hτ hσ := by change permAct (τ * σ) x = x; rw [permAct_mul, hσ, hτ]
  one_mem' := permAct_one x
  inv_mem' {σ} hσ := by
    change permAct σ⁻¹ x = x
    calc permAct σ⁻¹ x = permAct σ⁻¹ (permAct σ x) := by rw [hσ]
      _ = x := permAct_inv_cancel σ x

theorem vecStabiliser_def {M : ℕ} (x : Fin M → ℝ) :
    (vecStabiliser x : Set (Equiv.Perm (Fin M))) = {σ | permAct σ x = x} := rfl

@[simp, grind =]
theorem mem_vecStabiliser_iff {M : ℕ} {x : Fin M → ℝ} {σ : Equiv.Perm (Fin M)} :
    σ ∈ vecStabiliser x ↔ permAct σ x = x := Iff.rfl

theorem swap_mem_vecStabiliser_iff {M : ℕ} {x : Fin M → ℝ} {i j : Fin M} :
    Equiv.swap i j ∈ vecStabiliser x ↔ x i = x j := by
  rw [mem_vecStabiliser_iff]
  constructor
  · intro h; simpa [permAct_apply] using (congr_fun h i).symm
  · intro hij; ext k; simp only [permAct_apply, Equiv.swap_inv]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem vecStabiliser_eq_top_iff {M : ℕ} {x : Fin M → ℝ} :
    vecStabiliser x = ⊤ ↔ ∀ i j : Fin M, x i = x j := by
  constructor
  · intro h i j; rw [← swap_mem_vecStabiliser_iff, h]; trivial
  · intro h; ext σ; simp only [Subgroup.mem_top, iff_true, mem_vecStabiliser_iff]
    ext i; exact h (σ⁻¹ i) i

/-- **Sorting-stabiliser coset identity**: if `σ ∈ L(x)`, then `L(x) = σ H(x)`. -/
theorem sortingPerms_eq_coset {M : ℕ} {x : Fin M → ℝ} {σ : Equiv.Perm (Fin M)}
    (hσ : σ ∈ sortingPerms x) :
    sortingPerms x = (fun ρ ↦ σ * ρ) '' (vecStabiliser x : Set (Equiv.Perm (Fin M))) := by
  ext τ; simp only [Set.mem_image, SetLike.mem_coe, mem_vecStabiliser_iff, mem_sortingPerms_iff]
  constructor
  · intro hτ
    refine ⟨σ⁻¹ * τ, ?_, mul_inv_cancel_left σ τ⟩
    rw [permAct_mul, hτ, ← hσ, permAct_inv_cancel]
  · rintro ⟨ρ, hρ, rfl⟩; rw [permAct_mul, hρ, hσ]

theorem mem_sortingPerms_iff_inv_mul_mem_vecStabiliser {M : ℕ} {x : Fin M → ℝ}
    {σ τ : Equiv.Perm (Fin M)} (hσ : σ ∈ sortingPerms x) :
    τ ∈ sortingPerms x ↔ σ⁻¹ * τ ∈ vecStabiliser x := by
  rw [sortingPerms_eq_coset hσ]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩; simpa using hρ
  · intro h; exact ⟨σ⁻¹ * τ, h, mul_inv_cancel_left σ τ⟩

theorem vecStabiliser_le_of_sortingPerms_subset {M : ℕ} {x y : Fin M → ℝ}
    (h : sortingPerms y ⊆ sortingPerms x) : vecStabiliser y ≤ vecStabiliser x := by
  obtain ⟨σ, hσy⟩ := sortingPerms_nonempty y
  have hσx : σ ∈ sortingPerms x := h hσy
  intro ρ hρ
  have h1 : σ * ρ ∈ sortingPerms y := (sortingPerms_eq_coset hσy).symm ▸ ⟨ρ, hρ, rfl⟩
  simpa using (mem_sortingPerms_iff_inv_mul_mem_vecStabiliser hσx).1 (h h1)

theorem vecStabiliser_eq_of_sortingPerms_eq {M : ℕ} {x y : Fin M → ℝ}
    (h : sortingPerms x = sortingPerms y) : vecStabiliser x = vecStabiliser y :=
  le_antisymm (vecStabiliser_le_of_sortingPerms_subset h.le)
    (vecStabiliser_le_of_sortingPerms_subset h.symm.le)

end SortingCoorbits

/-! ### 2. Hyperplane distance `δ(x)` and its stabiliser/sorting reformulations -/

section HyperplaneDist

private lemma finset_inf_eq_iInf_filter {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    (Finset.univ.filter P).inf (fun i ↦ ((f i : ℝ) : WithTop ℝ)) =
      ⨅ (i : ι) (_ : P i), ((f i : ℝ) : WithTop ℝ) := by
  by_cases hne : IsEmpty ι
  · rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.inf_empty]; simp
  · rw [not_isEmpty_iff] at hne
    let m : ℝ := (Finset.univ.image f).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
    have hB : BddBelow (Set.range fun i : ι ↦ ⨅ (_ : P i), ((f i : ℝ) : WithTop ℝ)) := by
      refine ⟨(m : WithTop ℝ), ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases hi : P i
      · rw [@ciInf_const _ _ _ ⟨hi⟩ _]
        exact WithTop.coe_le_coe.mpr
          (Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))
      · simp [hi]
    apply le_antisymm
    · refine le_ciInf fun i ↦ ?_
      by_cases hi : P i
      · rw [@ciInf_const _ _ _ ⟨hi⟩ _]
        exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      · simp [hi]
    · rw [Finset.le_inf_iff]
      intro i hi
      rw [Finset.mem_filter] at hi
      have hci : (⨅ (j : ι) (_ : P j), ((f j : ℝ) : WithTop ℝ)) ≤
          ⨅ (_ : P i), ((f i : ℝ) : WithTop ℝ) := ciInf_le hB i
      rwa [@ciInf_const _ _ _ ⟨hi.2⟩ _] at hci

/-- The hyperplane distance `δ(x) := min_{i, j, x i ≠ x j} |x i - x j|` in `WithTop ℝ`
(taking `⊤` when `x` is constant). -/
noncomputable def hyperplaneDist {M : ℕ} (x : Fin M → ℝ) : WithTop ℝ :=
  ⨅ (p : Fin M × Fin M) (_ : x p.1 ≠ x p.2), ((|x p.1 - x p.2| : ℝ) : WithTop ℝ)

theorem hyperplaneDist_def {M : ℕ} (x : Fin M → ℝ) :
    hyperplaneDist x =
      ⨅ (p : Fin M × Fin M) (_ : x p.1 ≠ x p.2), ((|x p.1 - x p.2| : ℝ) : WithTop ℝ) := rfl

private lemma hyperplaneDist_eq_finset_inf {M : ℕ} (x : Fin M → ℝ)
    [DecidablePred (fun p : Fin M × Fin M ↦ x p.1 ≠ x p.2)] :
    hyperplaneDist x =
      (Finset.univ.filter (fun p : Fin M × Fin M ↦ x p.1 ≠ x p.2)).inf
        (fun p ↦ ((|x p.1 - x p.2| : ℝ) : WithTop ℝ)) :=
  (finset_inf_eq_iInf_filter (fun p : Fin M × Fin M ↦ x p.1 ≠ x p.2)
    (fun p ↦ |x p.1 - x p.2|)).symm

theorem le_hyperplaneDist_iff {M : ℕ} (x : Fin M → ℝ) (r : ℝ) :
    (r : WithTop ℝ) ≤ hyperplaneDist x ↔ ∀ i j : Fin M, x i ≠ x j → r ≤ |x i - x j| := by
  classical
  rw [hyperplaneDist_eq_finset_inf x, Finset.le_inf_iff]; simp [Finset.mem_filter]

theorem hyperplaneDist_le_norm_sub {M : ℕ} {x : Fin M → ℝ} {i j : Fin M} (h : x i ≠ x j) :
    hyperplaneDist x ≤ ((|x i - x j| : ℝ) : WithTop ℝ) := by
  classical
  rw [hyperplaneDist_eq_finset_inf x]
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), h⟩)

theorem hyperplaneDist_lt_iff {M : ℕ} (x : Fin M → ℝ) (r : ℝ) :
    hyperplaneDist x < (r : WithTop ℝ) ↔ ∃ i j : Fin M, x i ≠ x j ∧ |x i - x j| < r := by
  classical
  rw [hyperplaneDist_eq_finset_inf x, Finset.inf_lt_iff]
  simp [Finset.mem_filter, WithTop.coe_lt_coe]

theorem hyperplaneDist_eq_top_iff {M : ℕ} (x : Fin M → ℝ) :
    hyperplaneDist x = ⊤ ↔ ∀ i j : Fin M, x i = x j := by
  classical
  rw [hyperplaneDist_eq_finset_inf x, Finset.inf_eq_top_iff]
  simp [Finset.mem_filter, WithTop.coe_ne_top]

theorem hyperplaneDist_lt_top_iff {M : ℕ} (x : Fin M → ℝ) :
    hyperplaneDist x < ⊤ ↔ ∃ i j : Fin M, x i ≠ x j := by
  rw [WithTop.lt_top_iff_ne_top, ne_eq, hyperplaneDist_eq_top_iff]; push Not; rfl

/-- `0 < δ(x)` holds for every vector `x : Fin M → ℝ` (including constant vectors). -/
theorem hyperplaneDist_pos {M : ℕ} (x : Fin M → ℝ) : (0 : WithTop ℝ) < hyperplaneDist x := by
  classical
  rw [hyperplaneDist_eq_finset_inf x]
  exact (Finset.lt_inf_iff (WithTop.coe_lt_top (0 : ℝ))).2 fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact WithTop.coe_lt_coe.mpr (abs_pos.mpr (sub_ne_zero.mpr hp))

theorem exists_ne_hyperplaneDist_eq {M : ℕ} {x : Fin M → ℝ}
    (hx : ∃ i j : Fin M, x i ≠ x j) :
    ∃ i j : Fin M, x i ≠ x j ∧ hyperplaneDist x = ((|x i - x j| : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨i₀, j₀, hne⟩ := hx
  let S := Finset.univ.filter fun p : Fin M × Fin M ↦ x p.1 ≠ x p.2
  have hS : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  obtain ⟨p, hp, hmin⟩ :=
    Finset.exists_mem_eq_inf S hS (fun p : Fin M × Fin M ↦ ((|x p.1 - x p.2| : ℝ) : WithTop ℝ))
  exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, by rw [hyperplaneDist_eq_finset_inf x]; exact hmin⟩

theorem hyperplaneDist_permAct {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    hyperplaneDist (permAct σ x) = hyperplaneDist x := by
  classical
  apply le_antisymm
  · rw [hyperplaneDist_eq_finset_inf x, Finset.le_inf_iff]
    intro p hp
    have hp' : x p.1 ≠ x p.2 := (Finset.mem_filter.mp hp).2
    simpa [permAct_apply] using hyperplaneDist_le_norm_sub (x := permAct σ x)
      (i := σ p.1) (j := σ p.2) (by simpa [permAct_apply] using hp')
  · rw [hyperplaneDist_eq_finset_inf (permAct σ x), Finset.le_inf_iff]
    intro p hp
    exact hyperplaneDist_le_norm_sub (x := x) (i := σ⁻¹ p.1) (j := σ⁻¹ p.2)
      (Finset.mem_filter.mp hp).2

theorem hyperplaneDist_smul {M : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin M → ℝ) :
    hyperplaneDist (c • x) = ((|c| : ℝ) : WithTop ℝ) * hyperplaneDist x := by
  by_cases hconst : ∀ i j : Fin M, x i = x j
  · have hcx : ∀ i j : Fin M, (c • x) i = (c • x) j := fun i j ↦ by simp [hconst i j]
    rw [(hyperplaneDist_eq_top_iff x).2 hconst, (hyperplaneDist_eq_top_iff (c • x)).2 hcx,
      WithTop.mul_top (WithTop.coe_ne_zero.2 (abs_ne_zero.2 hc))]
  · push Not at hconst
    obtain ⟨i, j, hne, hdx⟩ := exists_ne_hyperplaneDist_eq hconst
    have hconst' : ∃ a b : Fin M, (c • x) a ≠ (c • x) b := by
      obtain ⟨a, b, hab⟩ := hconst
      exact ⟨a, b, fun h ↦ hab (mul_left_cancel₀ hc (by simpa using h))⟩
    obtain ⟨a, b, hne', hdcx⟩ := exists_ne_hyperplaneDist_eq hconst'
    rw [hdx, hdcx, ← WithTop.coe_mul, WithTop.coe_eq_coe]
    apply le_antisymm
    · have hle := hyperplaneDist_le_norm_sub (x := c • x)
        (fun h ↦ hne (mul_left_cancel₀ hc (by simpa using h)))
      rw [hdcx, WithTop.coe_le_coe] at hle
      simpa [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul] using hle
    · have hle := hyperplaneDist_le_norm_sub (x := x) (fun h ↦ hne' (congrArg (c * ·) h))
      rw [hdx, WithTop.coe_le_coe] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg c)
      simpa [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul] using hmul

/-- **Hyperplane distance via stabilisers**:
`δ(x) = inf_{σ ∉ H(x)} ‖permAct σ x - x‖`. -/
theorem hyperplaneDist_eq_iInf_stabiliser {M : ℕ} (x : Fin M → ℝ) :
    hyperplaneDist x =
      ⨅ (σ : Equiv.Perm (Fin M)) (_ : σ ∉ vecStabiliser x),
        ((‖permAct σ x - x‖ : ℝ) : WithTop ℝ) := by
  classical
  rw [← finset_inf_eq_iInf_filter (fun σ ↦ σ ∉ vecStabiliser x) (fun σ ↦ ‖permAct σ x - x‖)]
  by_cases hconst : ∀ i j : Fin M, x i = x j
  · have htop : hyperplaneDist x = ⊤ := (hyperplaneDist_eq_top_iff x).2 hconst
    have hstab : vecStabiliser x = ⊤ := vecStabiliser_eq_top_iff.2 hconst
    rw [htop, Eq.comm, Finset.inf_eq_top_iff]
    intro σ hσ; simp [hstab] at hσ
  · push Not at hconst
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro σ hσ
      have hne : permAct σ x ≠ x := by
        simpa [Finset.mem_filter, mem_vecStabiliser_iff] using hσ
      obtain ⟨i, hi⟩ : ∃ i : Fin M, permAct σ x i ≠ x i := by
        by_contra h; push Not at h; exact hne (funext h)
      have h1 := hyperplaneDist_le_norm_sub (x := x) hi
      have h2 : |x (σ⁻¹ i) - x i| ≤ ‖permAct σ x - x‖ := by
        simpa [permAct_apply, Real.norm_eq_abs] using norm_le_pi_norm (permAct σ x - x) i
      exact h1.trans (WithTop.coe_le_coe.mpr h2)
    · obtain ⟨i₀, j₀, hne, hdx⟩ := exists_ne_hyperplaneDist_eq hconst
      rw [hdx]
      have hswap : Equiv.swap i₀ j₀ ∉ vecStabiliser x := by rwa [swap_mem_vecStabiliser_iff]
      have hmem : Equiv.swap i₀ j₀ ∈ Finset.univ.filter (fun σ ↦ σ ∉ vecStabiliser x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap⟩
      have hle := Finset.inf_le
        (f := fun σ : Equiv.Perm (Fin M) ↦ ((‖permAct σ x - x‖ : ℝ) : WithTop ℝ)) hmem
      have hnorm : ‖permAct (Equiv.swap i₀ j₀) x - x‖ = |x i₀ - x j₀| := by
        apply le_antisymm
        · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k ↦ ?_
          simp only [Pi.sub_apply, permAct_apply, Equiv.swap_inv, Real.norm_eq_abs]
          by_cases hki : k = i₀
          · subst hki; simp [abs_sub_comm]
          · by_cases hkj : k = j₀
            · subst hkj; simp
            · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
        · simpa [permAct_apply, Real.norm_eq_abs, abs_sub_comm] using
            norm_le_pi_norm (permAct (Equiv.swap i₀ j₀) x - x) i₀
      simpa [hnorm] using hle

/-- **Hyperplane distance via sorting permutations**:
`δ(x) = inf_{σ ∉ L(x)} ‖permAct σ x - decSort x‖`. -/
theorem hyperplaneDist_eq_iInf_sortingPerms {M : ℕ} (x : Fin M → ℝ) :
    hyperplaneDist x =
      ⨅ (σ : Equiv.Perm (Fin M)) (_ : σ ∉ sortingPerms x),
        ((‖permAct σ x - TauCeti.decSort x‖ : ℝ) : WithTop ℝ) := by
  classical
  rw [hyperplaneDist_eq_iInf_stabiliser]
  rw [← finset_inf_eq_iInf_filter (fun σ ↦ σ ∉ vecStabiliser x) (fun σ ↦ ‖permAct σ x - x‖)]
  rw [← finset_inf_eq_iInf_filter (fun σ ↦ σ ∉ sortingPerms x)
    (fun σ ↦ ‖permAct σ x - TauCeti.decSort x‖)]
  obtain ⟨τ, hτ⟩ := sortingPerms_nonempty x
  have hτ_eq : permAct τ x = TauCeti.decSort x := mem_sortingPerms_iff.1 hτ
  apply le_antisymm <;> rw [Finset.le_inf_iff] <;> intro σ hσ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  · have hσ' : τ⁻¹ * σ ∉ vecStabiliser x := by
      rwa [← mem_sortingPerms_iff_inv_mul_mem_vecStabiliser hτ]
    have hmem : τ⁻¹ * σ ∈ Finset.univ.filter (fun ρ ↦ ρ ∉ vecStabiliser x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'⟩
    have hle := Finset.inf_le
      (f := fun ρ : Equiv.Perm (Fin M) ↦ ((‖permAct ρ x - x‖ : ℝ) : WithTop ℝ)) hmem
    have hnorm : ‖permAct (τ⁻¹ * σ) x - x‖ = ‖permAct σ x - TauCeti.decSort x‖ := by
      calc ‖permAct (τ⁻¹ * σ) x - x‖
          = ‖permAct τ⁻¹ (permAct σ x - permAct τ x)‖ := by
              rw [permAct_sub, permAct_mul, permAct_inv_cancel]
        _ = ‖permAct σ x - TauCeti.decSort x‖ := by rw [norm_permAct, hτ_eq]
    simpa [hnorm] using hle
  · have hσ' : τ * σ ∉ sortingPerms x := by
      intro hmem
      have hinv := (mem_sortingPerms_iff_inv_mul_mem_vecStabiliser hτ).1 hmem
      simp only [inv_mul_cancel_left] at hinv; exact hσ hinv
    have hmem : τ * σ ∈ Finset.univ.filter (fun ρ ↦ ρ ∉ sortingPerms x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'⟩
    have hle := Finset.inf_le
      (f := fun ρ : Equiv.Perm (Fin M) ↦ ((‖permAct ρ x - TauCeti.decSort x‖ : ℝ) : WithTop ℝ))
      hmem
    have hnorm : ‖permAct (τ * σ) x - TauCeti.decSort x‖ = ‖permAct σ x - x‖ := by
      calc ‖permAct (τ * σ) x - TauCeti.decSort x‖
          = ‖permAct τ (permAct σ x - x)‖ := by rw [permAct_sub, permAct_mul, hτ_eq]
        _ = ‖permAct σ x - x‖ := norm_permAct τ _
    simpa [hnorm] using hle

end HyperplaneDist

/-! ### 3. Coordinate oscillation `Δ(x)`, difference matrix `D`, and `δ(x) ≤ Δ(x)` -/

section MinMaxDiff

/-- The coordinate spread / oscillation `Δ(x) = max_{i, j} |x i - x j|` of `x : Fin M → ℝ`. -/
noncomputable def minMaxDiff {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ((Finset.univ.sup (fun p : Fin M × Fin M ↦ ‖x p.1 - x p.2‖₊) : NNReal) : ℝ)

theorem minMaxDiff_def {M : ℕ} (x : Fin M → ℝ) :
    minMaxDiff x =
      ((Finset.univ.sup (fun p : Fin M × Fin M ↦ ‖x p.1 - x p.2‖₊) : NNReal) : ℝ) := rfl

theorem minMaxDiff_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ minMaxDiff x :=
  NNReal.coe_nonneg _

theorem abs_sub_le_minMaxDiff {M : ℕ} (x : Fin M → ℝ) (i j : Fin M) :
    |x i - x j| ≤ minMaxDiff x := by
  rw [minMaxDiff_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun p : Fin M × Fin M ↦ ‖x p.1 - x p.2‖₊)
    (Finset.mem_univ (i, j)))

theorem minMaxDiff_le_iff {M : ℕ} {x : Fin M → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    minMaxDiff x ≤ r ↔ ∀ i j : Fin M, |x i - x j| ≤ r := by
  constructor
  · intro h i j; exact (abs_sub_le_minMaxDiff x i j).trans h
  · intro h
    rw [minMaxDiff_def]
    lift r to NNReal using hr
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p _ ↦ ?_)
    exact NNReal.coe_le_coe.mp (by simpa [Real.norm_eq_abs] using h p.1 p.2)

/-- The pairwise difference matrix `D` with rows indexed by ordered pairs `i < j` in `Fin M`,
having `+1` at column `i`, `-1` at column `j`, and `0` elsewhere. -/
def diffMatrix (M : ℕ) : Matrix {p : Fin M × Fin M // p.1 < p.2} (Fin M) ℝ :=
  Matrix.of fun p k ↦ if k = p.1.1 then 1 else if k = p.1.2 then -1 else 0

theorem diffMatrix_def (M : ℕ) :
    diffMatrix M =
      Matrix.of (fun (p : {p : Fin M × Fin M // p.1 < p.2}) (k : Fin M) ↦
        if k = p.1.1 then 1 else if k = p.1.2 then -1 else 0) := rfl

theorem diffMatrix_mulVec {M : ℕ} (x : Fin M → ℝ) (p : {p : Fin M × Fin M // p.1 < p.2}) :
    Matrix.mulVec (diffMatrix M) x p = x p.1.1 - x p.1.2 := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [Matrix.mulVec, dotProduct]
  calc ∑ k : Fin M, diffMatrix M p k * x k
      = ∑ k : Fin M, (if k = p.1.1 then x p.1.1 else if k = p.1.2 then -x p.1.2 else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [diffMatrix_def, Matrix.of_apply]
          split_ifs with h1 h2
          · subst h1; ring
          · subst h2; ring
          · ring
    _ = (∑ k : Fin M, if k = p.1.1 then x p.1.1 else 0) +
          ∑ k : Fin M, if k = p.1.2 then -x p.1.2 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h1 : k = p.1.1
          · subst h1; simp [hne]
          · by_cases h2 : k = p.1.2
            · subst h2; simp [h1]
            · simp [h1, h2]
    _ = x p.1.1 - x p.1.2 := by simp [sub_eq_add_neg]

theorem minMaxDiff_eq_norm_diffMatrix_mulVec {M : ℕ} (x : Fin M → ℝ) :
    minMaxDiff x = ‖Matrix.mulVec (diffMatrix M) x‖ := by
  apply le_antisymm
  · rw [minMaxDiff_le_iff (norm_nonneg _)]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [← diffMatrix_mulVec x ⟨(i, j), hij⟩, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (Matrix.mulVec (diffMatrix M) x) ⟨(i, j), hij⟩
    · simp
    · rw [abs_sub_comm, ← diffMatrix_mulVec x ⟨(j, i), hij⟩, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (Matrix.mulVec (diffMatrix M) x) ⟨(j, i), hij⟩
  · refine (pi_norm_le_iff_of_nonneg (minMaxDiff_nonneg x)).2 fun p ↦ ?_
    rw [diffMatrix_mulVec, Real.norm_eq_abs]
    exact abs_sub_le_minMaxDiff x p.1.1 p.1.2

theorem minMaxDiff_eq_sub {M : ℕ} [NeZero M] (x : Fin M → ℝ) :
    minMaxDiff x =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  have hle : Finset.univ.inf' Finset.univ_nonempty x ≤
      Finset.univ.sup' Finset.univ_nonempty x := by
    rw [hi₁]; exact Finset.inf'_le x (Finset.mem_univ i₁)
  apply le_antisymm
  · rw [minMaxDiff_le_iff (sub_nonneg.mpr hle)]
    intro i j
    have hi_le := Finset.le_sup' x (Finset.mem_univ i)
    have hi_ge := Finset.inf'_le x (Finset.mem_univ i)
    have hj_le := Finset.le_sup' x (Finset.mem_univ j)
    have hj_ge := Finset.inf'_le x (Finset.mem_univ j)
    rw [abs_le]; constructor <;> linarith
  · have h01 : x i₀ ≤ x i₁ := by rw [← hi₀, ← hi₁]; exact hle
    rw [hi₁, hi₀, ← abs_of_nonneg (sub_nonneg.mpr h01)]
    exact abs_sub_le_minMaxDiff x i₁ i₀

@[simp]
theorem minMaxDiff_zero (M : ℕ) : minMaxDiff (0 : Fin M → ℝ) = 0 := by simp [minMaxDiff_def]

@[simp]
theorem minMaxDiff_const {M : ℕ} (c : ℝ) : minMaxDiff (fun _ : Fin M ↦ c) = 0 := by
  simp [minMaxDiff_def]

@[simp]
theorem minMaxDiff_neg {M : ℕ} (x : Fin M → ℝ) : minMaxDiff (-x) = minMaxDiff x := by
  simp [minMaxDiff_eq_norm_diffMatrix_mulVec, Matrix.mulVec_neg]

theorem minMaxDiff_add_le {M : ℕ} (x y : Fin M → ℝ) :
    minMaxDiff (x + y) ≤ minMaxDiff x + minMaxDiff y := by
  simpa [minMaxDiff_eq_norm_diffMatrix_mulVec, Matrix.mulVec_add] using
    norm_add_le (Matrix.mulVec (diffMatrix M) x) (Matrix.mulVec (diffMatrix M) y)

theorem minMaxDiff_sub_le {M : ℕ} (x y : Fin M → ℝ) :
    minMaxDiff (x - y) ≤ minMaxDiff x + minMaxDiff y := by
  simpa [sub_eq_add_neg, minMaxDiff_neg] using minMaxDiff_add_le x (-y)

@[simp]
theorem minMaxDiff_smul {M : ℕ} (c : ℝ) (x : Fin M → ℝ) :
    minMaxDiff (c • x) = |c| * minMaxDiff x := by
  simp [minMaxDiff_eq_norm_diffMatrix_mulVec, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs]

theorem minMaxDiff_eq_zero_iff {M : ℕ} (x : Fin M → ℝ) :
    minMaxDiff x = 0 ↔ ∀ i j : Fin M, x i = x j := by
  constructor
  · intro h i j
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_minMaxDiff x i j))
  · intro h
    refine le_antisymm ((minMaxDiff_le_iff le_rfl).2 fun i j ↦ ?_) (minMaxDiff_nonneg x)
    simp [h i j]

theorem minMaxDiff_permAct {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    minMaxDiff (permAct σ x) = minMaxDiff x := by
  apply le_antisymm
  · rw [minMaxDiff_le_iff (minMaxDiff_nonneg x)]
    exact fun i j ↦ abs_sub_le_minMaxDiff x (σ⁻¹ i) (σ⁻¹ j)
  · rw [minMaxDiff_le_iff (minMaxDiff_nonneg (permAct σ x))]
    exact fun i j ↦ by simpa [permAct_apply] using abs_sub_le_minMaxDiff (permAct σ x) (σ i) (σ j)

/-- Bound relating coordinate oscillation to the Euclidean `ℓ²`-norm:
`Δ(x) ≤ √2 * ‖WithLp.toLp 2 x‖`. -/
theorem minMaxDiff_le_sqrt_two_mul_norm {M : ℕ} (x : Fin M → ℝ) :
    minMaxDiff x ≤ √2 * ‖WithLp.toLp 2 x‖ := by
  rw [minMaxDiff_le_iff (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))]
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · have hsq1 : (x i - x j) ^ 2 ≤ 2 * (x i ^ 2 + x j ^ 2) := by nlinarith [sq_nonneg (x i + x j)]
    have hsq2 : x i ^ 2 + x j ^ 2 ≤ ∑ k : Fin M, x k ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset _))
        fun k _ _ ↦ sq_nonneg (x k)
      rwa [Finset.sum_pair hij] at hsum
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ k : Fin M, x k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hsq : (x i - x j) ^ 2 ≤ (√2 * ‖WithLp.toLp 2 x‖) ^ 2 := by
      calc (x i - x j) ^ 2 ≤ 2 * (x i ^ 2 + x j ^ 2) := hsq1
        _ ≤ 2 * ∑ k : Fin M, x k ^ 2 := by linarith
        _ = (√2) ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by rw [hnorm, Real.sq_sqrt (by norm_num)]
        _ = (√2 * ‖WithLp.toLp 2 x‖) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)))

/-- Counterexample to the unguarded statement `δ(x) ≤ Δ(x)` on constant vectors:
for `x = 0 : Fin 2 → ℝ`, `δ(x) = ⊤` while `Δ(x) = 0`. -/
theorem prop_useless_inequality_counterexample :
    ∃ x : Fin 2 → ℝ, ¬ (hyperplaneDist x ≤ ((minMaxDiff x : ℝ) : WithTop ℝ)) := by
  refine ⟨0, ?_⟩
  have htop : hyperplaneDist (0 : Fin 2 → ℝ) = ⊤ :=
    (hyperplaneDist_eq_top_iff (0 : Fin 2 → ℝ)).2 fun _ _ ↦ rfl
  rw [htop, minMaxDiff_zero, top_le_iff]
  exact WithTop.coe_ne_top

/-- Sharp repaired inequality `δ(x) ≤ Δ(x)` for nonconstant vectors `x : Fin M → ℝ`. -/
theorem hyperplaneDist_le_minMaxDiff {M : ℕ} {x : Fin M → ℝ} (hx : ∃ i j : Fin M, x i ≠ x j) :
    hyperplaneDist x ≤ ((minMaxDiff x : ℝ) : WithTop ℝ) := by
  obtain ⟨i, j, hij⟩ := hx
  exact (hyperplaneDist_le_norm_sub hij).trans
    (WithTop.coe_le_coe.mpr (abs_sub_le_minMaxDiff x i j))

/-- Exact characterization of when `δ(x) ≤ Δ(x)` holds in `WithTop ℝ`. -/
theorem hyperplaneDist_le_minMaxDiff_iff {M : ℕ} (x : Fin M → ℝ) :
    hyperplaneDist x ≤ ((minMaxDiff x : ℝ) : WithTop ℝ) ↔ ∃ i j : Fin M, x i ≠ x j :=
  ⟨fun h ↦ (hyperplaneDist_lt_top_iff x).1 (lt_of_le_of_lt h (WithTop.coe_lt_top _)),
    hyperplaneDist_le_minMaxDiff⟩

end MinMaxDiff

/-! ### 4. Perturbation stability of sorting coorbits and stabilisers -/

section Stability

/-- **Simple inclusion**: if `Δ(y) < δ(x)`, then `L(x + y) ⊆ L(x)`. -/
theorem sortingPerms_add_subset {M : ℕ} {x y : Fin M → ℝ}
    (h : ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist x) :
    sortingPerms (x + y) ⊆ sortingPerms x := by
  intro σ hσ
  by_contra hnot
  rw [mem_sortingPerms_iff_forall_lt] at hnot hσ
  push Not at hnot
  obtain ⟨i, j, hij, hlt⟩ := hnot
  simp only [permAct_apply] at hlt
  have hdx : ((minMaxDiff y : ℝ) : WithTop ℝ) < ((|x (σ⁻¹ i) - x (σ⁻¹ j)| : ℝ) : WithTop ℝ) :=
    lt_of_lt_of_le h (hyperplaneDist_le_norm_sub (ne_of_lt hlt))
  rw [WithTop.coe_lt_coe, abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdx
  have hy : y (σ⁻¹ i) - y (σ⁻¹ j) ≤ minMaxDiff y :=
    (le_abs_self _).trans (abs_sub_le_minMaxDiff y (σ⁻¹ i) (σ⁻¹ j))
  have hle : (x + y) (σ⁻¹ j) ≤ (x + y) (σ⁻¹ i) := hσ hij
  simp only [Pi.add_apply] at hle
  linarith

/-- **Simple stabiliser inclusion**: if `Δ(y) < δ(x)`, then `H(x + y) ≤ H(x)`. -/
theorem vecStabiliser_add_le {M : ℕ} {x y : Fin M → ℝ}
    (h : ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist x) :
    vecStabiliser (x + y) ≤ vecStabiliser x :=
  vecStabiliser_le_of_sortingPerms_subset (sortingPerms_add_subset h)

/-- **Equality along straight line segments**: if `Δ(y) < δ(x)`, then `L(x + t • y) = L(x + y)`
for all `t ∈ (0, 1]`. -/
theorem sortingPerms_add_smul_eq {M : ℕ} {x y : Fin M → ℝ} {t : ℝ}
    (h : ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist x)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    sortingPerms (x + t • y) = sortingPerms (x + y) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hty : ((minMaxDiff (t • y) : ℝ) : WithTop ℝ) < hyperplaneDist x := by
    have hle : minMaxDiff (t • y) ≤ minMaxDiff y := by
      rw [minMaxDiff_smul, abs_of_pos ht0]
      exact mul_le_of_le_one_left (minMaxDiff_nonneg y) ht1
    exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) h
  ext σ; constructor
  · intro hσ
    have hσx : σ ∈ sortingPerms x := sortingPerms_add_subset hty hσ
    rw [mem_sortingPerms_iff_forall_lt] at hσ hσx ⊢
    intro i j hij
    have hxji : x (σ⁻¹ j) ≤ x (σ⁻¹ i) := hσx hij
    rcases eq_or_lt_of_le hxji with heq | hlt
    · have hle : (x + t • y) (σ⁻¹ j) ≤ (x + t • y) (σ⁻¹ i) := hσ hij
      simp only [permAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle ⊢
      have hy_le : y (σ⁻¹ j) ≤ y (σ⁻¹ i) := le_of_mul_le_mul_left (by linarith) ht0
      linarith
    · have hdx : ((minMaxDiff y : ℝ) : WithTop ℝ) <
          ((|x (σ⁻¹ i) - x (σ⁻¹ j)| : ℝ) : WithTop ℝ) :=
        lt_of_lt_of_le h (hyperplaneDist_le_norm_sub (ne_of_gt hlt))
      rw [WithTop.coe_lt_coe, abs_of_pos (sub_pos.mpr hlt)] at hdx
      have hy : y (σ⁻¹ j) - y (σ⁻¹ i) ≤ minMaxDiff y :=
        (le_abs_self _).trans (abs_sub_le_minMaxDiff y (σ⁻¹ j) (σ⁻¹ i))
      simp only [permAct_apply, Pi.add_apply]; linarith
  · intro hσ
    have hσx : σ ∈ sortingPerms x := sortingPerms_add_subset h hσ
    rw [mem_sortingPerms_iff_forall_lt] at hσ hσx ⊢
    intro i j hij
    have h1 : (x + y) (σ⁻¹ j) ≤ (x + y) (σ⁻¹ i) := hσ hij
    have h2 : x (σ⁻¹ j) ≤ x (σ⁻¹ i) := hσx hij
    simp only [Pi.add_apply] at h1
    simp only [permAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1m : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith

/-- **Stabiliser equality along line segments**: if `Δ(y) < δ(x)`, then
`H(x + t • y) = H(x + y)` for all `t ∈ (0, 1]`. -/
theorem vecStabiliser_add_smul_eq {M : ℕ} {x y : Fin M → ℝ} {t : ℝ}
    (h : ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist x)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    vecStabiliser (x + t • y) = vecStabiliser (x + y) :=
  vecStabiliser_eq_of_sortingPerms_eq (sortingPerms_add_smul_eq h ht)

private lemma filter_lt_succ_eq_insert {p m : ℕ} (hm : m < p) :
    Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.Iio ⟨m, hm⟩) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_Iio, Fin.ext_iff, Fin.lt_def]; omega

private lemma filter_lt_eq_Iio {p m : ℕ} (hm : m < p) :
    Finset.univ.filter (fun j : Fin p ↦ j.val < m) = Finset.Iio ⟨m, hm⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]

private lemma filter_lt_eq_Iic {p m : ℕ} (hm : m < p) :
    Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) = Finset.Iic ⟨m, hm⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]; omega

/-- Under the nested separation hypothesis `Δ(x_k) < δ(∑_{j < k} x_j)`, sorting permutations
of the full sum also sort every nonempty prefix sum `∑_{j ≤ k} x_j`. -/
theorem sortingPerms_sum_subset_Iic {M p : ℕ} {x : Fin p → Fin M → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (k : Fin p) :
    sortingPerms (∑ j, x j) ⊆ sortingPerms (∑ j ∈ Finset.Iic k, x j) := by
  suffices h : ∀ d : ℕ, ∀ m : ℕ, (hm : m < p) → m + 1 + d = p →
      sortingPerms (∑ j, x j) ⊆
        sortingPerms (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1), x j) by
    simpa only [filter_lt_eq_Iic k.isLt] using h (p - (k.val + 1)) k.val k.isLt (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm hmp
    have hfull : Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [hfull]
  | succ d ih =>
    intro m hm hmp
    have hm1 : m + 1 < p := by omega
    let k' : Fin p := ⟨m + 1, hm1⟩
    have hk'0 : 0 < k'.val := by simp [k']
    have hsub := ih (m + 1) hm1 (by omega)
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < m + 2), x j) =
        (∑ j ∈ Finset.Iio k', x j) + x k' := by
      rw [filter_lt_succ_eq_insert hm1, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    have hinc : sortingPerms ((∑ j ∈ Finset.Iio k', x j) + x k') ⊆
        sortingPerms (∑ j ∈ Finset.Iio k', x j) :=
      sortingPerms_add_subset (h_nest hk'0)
    rw [← hsum, ← filter_lt_eq_Iio hm1] at hinc
    exact hsub.trans hinc

/-- Under the nested separation hypothesis `Δ(x_k) < δ(∑_{j < k} x_j)`, the stabiliser of the
full sum is contained in the stabiliser of every prefix sum `∑_{j ≤ k} x_j`. -/
theorem vecStabiliser_sum_le_Iic {M p : ℕ} {x : Fin p → Fin M → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (k : Fin p) :
    vecStabiliser (∑ j, x j) ≤ vecStabiliser (∑ j ∈ Finset.Iic k, x j) :=
  vecStabiliser_le_of_sortingPerms_subset (sortingPerms_sum_subset_Iic h_nest k)

private lemma permAct_eq_of_mem_sortingPerms_sum {M p : ℕ} {x : Fin p → Fin M → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    {σ τ : Equiv.Perm (Fin M)}
    (hσ : σ ∈ sortingPerms (∑ j, x j)) (hτ : τ ∈ sortingPerms (∑ j, x j)) (k : Fin p) :
    permAct σ (x k) = permAct τ (x k) := by
  have hprefix : ∀ m : Fin p,
      permAct σ (∑ j ∈ Finset.Iic m, x j) = permAct τ (∑ j ∈ Finset.Iic m, x j) := fun m ↦
    (mem_sortingPerms_iff.1 (sortingPerms_sum_subset_Iic h_nest m hσ)).trans
      (mem_sortingPerms_iff.1 (sortingPerms_sum_subset_Iic h_nest m hτ)).symm
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    have hIic : (Finset.Iic (⟨0, hkv⟩ : Fin p)) = {⟨0, hkv⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    simpa [hIic] using hprefix ⟨0, hkv⟩
  | succ kv =>
    let k0 : Fin p := ⟨kv, by omega⟩
    let k1 : Fin p := ⟨kv + 1, hkv⟩
    have hIic : Finset.Iic k1 = insert k1 (Finset.Iic k0) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k0, k1]; omega
    have hnot : k1 ∉ Finset.Iic k0 := by simp [Finset.mem_Iic, Fin.le_def, k0, k1]
    have h1 := hprefix k1
    rw [hIic, Finset.sum_insert hnot, permAct_add, permAct_add, hprefix k0] at h1
    exact add_right_cancel h1

/-- Equal coordinates of `∑ k, x k` enforce equal coordinates on every summand `x k` under the
nested separation hypothesis. -/
theorem eq_coord_of_sum_eq_coord {M p : ℕ} {x : Fin p → Fin M → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    {i j : Fin M} (heq : (∑ k, x k) i = (∑ k, x k) j) (k : Fin p) :
    x k i = x k j := by
  have hswap : Equiv.swap i j ∈ vecStabiliser (∑ m, x m) := swap_mem_vecStabiliser_iff.2 heq
  have hprefix : ∀ m : Fin p,
      (∑ r ∈ Finset.Iic m, x r) i = (∑ r ∈ Finset.Iic m, x r) j := fun m ↦
    swap_mem_vecStabiliser_iff.1 (vecStabiliser_sum_le_Iic h_nest m hswap)
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    have hIic : (Finset.Iic (⟨0, hkv⟩ : Fin p)) = {⟨0, hkv⟩} := by
      ext r; simp [Fin.ext_iff, Fin.le_def]
    simpa [hIic] using hprefix ⟨0, hkv⟩
  | succ kv =>
    let k0 : Fin p := ⟨kv, by omega⟩
    let k1 : Fin p := ⟨kv + 1, hkv⟩
    have hIic : Finset.Iic k1 = insert k1 (Finset.Iic k0) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k0, k1]; omega
    have hnot : k1 ∉ Finset.Iic k0 := by simp [Finset.mem_Iic, Fin.le_def, k0, k1]
    have h1 := hprefix k1
    have h0 := hprefix k0
    rw [hIic, Finset.sum_insert hnot] at h1
    simp only [Pi.add_apply] at h1
    linarith

private lemma coe_lt_coe_mul_hyperplaneDist {M : ℕ} {z x : Fin M → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((minMaxDiff z : ℝ) : WithTop ℝ) ≤ ((ε : ℝ) : WithTop ℝ) * hyperplaneDist x) :
    ((minMaxDiff z : ℝ) : WithTop ℝ) < hyperplaneDist x := by
  cases h : hyperplaneDist x with
  | top => exact WithTop.coe_lt_top _
  | coe d =>
    rw [h, ← WithTop.coe_mul, WithTop.coe_le_coe] at hle
    have hd : 0 < d := WithTop.coe_lt_coe.1 (h ▸ hyperplaneDist_pos x)
    rw [WithTop.coe_lt_coe]
    nlinarith [hε.1, hε.2]

/-- **Stability of sorting permutations on hypercubes** (item 1):
under the nested separation hypothesis and `Δ(∑ (c_k - 1) x_k) ≤ ε * δ(∑ x_k)` with `ε ∈ (0, 1)`,
`L(∑ x_k) = L(∑ c_k x_k)`. -/
theorem sortingPerms_linearCombo_eq {M p : ℕ} {x : Fin p → Fin M → ℝ} {c : Fin p → ℝ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    sortingPerms (∑ k, x k) = sortingPerms (∑ k, c k • x k) := by
  have hsum_eq : ∑ k, c k • x k = (∑ k, x k) + ∑ k, (c k - 1) • x k := by
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlt := coe_lt_coe_mul_hyperplaneDist hε hc
  have hsup : sortingPerms (∑ k, c k • x k) ⊆ sortingPerms (∑ k, x k) := by
    rw [hsum_eq]; exact sortingPerms_add_subset hlt
  refine subset_antisymm ?_ hsup
  intro σ hσ
  obtain ⟨τ, hτc⟩ := sortingPerms_nonempty (∑ k, c k • x k)
  have hτ : τ ∈ sortingPerms (∑ k, x k) := hsup hτc
  rw [mem_sortingPerms_iff] at hτc ⊢
  calc permAct σ (∑ k, c k • x k)
      = ∑ k, c k • permAct σ (x k) := by
          rw [permAct_sum]; exact Finset.sum_congr rfl fun k _ ↦ permAct_smul σ (c k) (x k)
    _ = ∑ k, c k • permAct τ (x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [permAct_eq_of_mem_sortingPerms_sum h_nest hσ hτ k]
    _ = permAct τ (∑ k, c k • x k) := by
          rw [permAct_sum]; exact Finset.sum_congr rfl fun k _ ↦ (permAct_smul τ (c k) (x k)).symm
    _ = TauCeti.decSort (∑ k, c k • x k) := hτc

/-- **Stability of coordinate stabilisers on hypercubes** (item 2):
under the hypotheses of `sortingPerms_linearCombo_eq`, `H(∑ x_k) = H(∑ c_k x_k)`. -/
theorem vecStabiliser_linearCombo_eq {M p : ℕ} {x : Fin p → Fin M → ℝ} {c : Fin p → ℝ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    vecStabiliser (∑ k, x k) = vecStabiliser (∑ k, c k • x k) :=
  vecStabiliser_eq_of_sortingPerms_eq (sortingPerms_linearCombo_eq hε h_nest hc)

/-- Strict coordinate ordering is preserved between `∑ x_k` and `∑ c_k x_k`. -/
theorem linearCombo_lt_iff {M p : ℕ} {x : Fin p → Fin M → ℝ} {c : Fin p → ℝ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (i j : Fin M) :
    (∑ k, c k • x k) j < (∑ k, c k • x k) i ↔ (∑ k, x k) j < (∑ k, x k) i := by
  have heq_iff : (∑ k, c k • x k) i = (∑ k, c k • x k) j ↔ (∑ k, x k) i = (∑ k, x k) j := by
    rw [← swap_mem_vecStabiliser_iff, ← swap_mem_vecStabiliser_iff,
      vecStabiliser_linearCombo_eq hε h_nest hc]
  have aux : ∀ ⦃a b : Fin M⦄, (∑ k, c k • x k) b < (∑ k, c k • x k) a →
      (∑ k, x k) a < (∑ k, x k) b → False := by
    intro a b hcab hba
    let f : ℝ → ℝ := fun t ↦ ∑ k : Fin p, (1 + t * (c k - 1)) * (x k a - x k b)
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := Continuous.continuousOn (by fun_prop)
    have hf0 : f 0 < 0 := by
      simp only [f, zero_mul, add_zero, one_mul, Finset.sum_sub_distrib, ← Finset.sum_apply]
      linarith
    have hf1 : 0 < f 1 := by
      have heq1 : f 1 = (∑ k, c k • x k) a - (∑ k, c k • x k) b := by
        simp only [f, one_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf_cont ⟨hf0.le, hf1.le⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by rw [← h0] at hft; linarith
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 ↦ by rw [h1] at hft; linarith
    let c' : Fin p → ℝ := fun k ↦ 1 + t * (c k - 1)
    let ε' : ℝ := t * ε
    have hε' : ε' ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos ht0 hε.1, by nlinarith [hε.1, hε.2]⟩
    have hc' : ((minMaxDiff (∑ k, (c' k - 1) • x k) : ℝ) : WithTop ℝ) ≤
        ((ε' : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) := by
      have hvec : ∑ k, (c' k - 1) • x k = t • ∑ k, (c k - 1) • x k := by
        ext r; simp only [c', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hvec, minMaxDiff_smul, abs_of_pos ht0]
      cases hd : hyperplaneDist (∑ k, x k) with
      | top => rw [WithTop.mul_top (WithTop.coe_ne_zero.2 hε'.1.ne')]; exact le_top
      | coe d =>
        rw [hd, ← WithTop.coe_mul, WithTop.coe_le_coe] at hc
        rw [← WithTop.coe_mul, WithTop.coe_le_coe]
        calc t * minMaxDiff (∑ k, (c k - 1) • x k) ≤ t * (ε * d) :=
              mul_le_mul_of_nonneg_left hc ht0.le
          _ = ε' * d := by ring
    have hswap' : Equiv.swap a b ∈ vecStabiliser (∑ k, c' k • x k) := by
      rw [swap_mem_vecStabiliser_iff]
      have hdiff0 : (∑ k, c' k • x k) a - (∑ k, c' k • x k) b = f t := by
        simp only [f, c', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [← vecStabiliser_linearCombo_eq hε' h_nest hc', swap_mem_vecStabiliser_iff] at hswap'
    linarith
  constructor
  · intro hcab
    rcases lt_trichotomy ((∑ k, x k) j) ((∑ k, x k) i) with h | heq | h
    · exact h
    · exact absurd (heq_iff.2 heq.symm) (ne_of_gt hcab)
    · exact False.elim (aux hcab h)
  · intro hji
    rcases lt_trichotomy ((∑ k, c k • x k) j) ((∑ k, c k • x k) i) with h | heq | h
    · exact h
    · exact absurd (heq_iff.1 heq.symm) (ne_of_gt hji)
    · exact False.elim (aux h hji)

/-- **Stability of hyperplane distances on hypercubes** (item 3):
`(1 - ε) * δ(∑ x_k) ≤ δ(∑ c_k x_k) ≤ (1 + ε) * δ(∑ x_k)`. -/
theorem hyperplaneDist_linearCombo_bounds {M p : ℕ} {x : Fin p → Fin M → ℝ} {c : Fin p → ℝ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    ((1 - ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) ≤
        hyperplaneDist (∑ k, c k • x k) ∧
      hyperplaneDist (∑ k, c k • x k) ≤
        ((1 + ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) := by
  have h1m : 1 - ε ≠ 0 := by linarith [hε.2]
  have h1p : 1 + ε ≠ 0 := by linarith [hε.1]
  by_cases hconst : ∀ i j : Fin M, (∑ k, x k) i = (∑ k, x k) j
  · have hcconst : ∀ i j : Fin M, (∑ k, c k • x k) i = (∑ k, c k • x k) j := fun i j ↦ by
      rw [← swap_mem_vecStabiliser_iff, ← vecStabiliser_linearCombo_eq hε h_nest hc,
        swap_mem_vecStabiliser_iff]
      exact hconst i j
    rw [(hyperplaneDist_eq_top_iff _).2 hconst, (hyperplaneDist_eq_top_iff _).2 hcconst,
      WithTop.mul_top (WithTop.coe_ne_zero.2 h1m),
      WithTop.mul_top (WithTop.coe_ne_zero.2 h1p)]
    exact ⟨le_rfl, le_rfl⟩
  · push Not at hconst
    obtain ⟨i₀, j₀, hne₀, hd⟩ := exists_ne_hyperplaneDist_eq hconst
    have hcconst : ∃ a b : Fin M, (∑ k, c k • x k) a ≠ (∑ k, c k • x k) b := by
      obtain ⟨a, b, hab⟩ := hconst
      refine ⟨a, b, fun h ↦ hab ?_⟩
      rwa [← swap_mem_vecStabiliser_iff, ← vecStabiliser_linearCombo_eq hε h_nest hc,
        swap_mem_vecStabiliser_iff] at h
    obtain ⟨a₀, b₀, hnec₀, hdc⟩ := exists_ne_hyperplaneDist_eq hcconst
    set d : ℝ := |(∑ k, x k) i₀ - (∑ k, x k) j₀|
    set dc : ℝ := |(∑ k, c k • x k) a₀ - (∑ k, c k • x k) b₀|
    have hc_real : minMaxDiff (∑ k, (c k - 1) • x k) ≤ ε * d := by
      rw [hd, ← WithTop.coe_mul, WithTop.coe_le_coe] at hc; exact hc
    have hlt_iff := linearCombo_lt_iff hε h_nest hc
    have hdiff_id : ∀ r s : Fin M, (∑ k, c k • x k) r - (∑ k, c k • x k) s =
        ((∑ k, x k) r - (∑ k, x k) s) +
          ((∑ k, (c k - 1) • x k) r - (∑ k, (c k - 1) • x k) s) := by
      intro r s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hd, hdc, ← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor
    · have hpair : ∃ r s : Fin M, (∑ k, c k • x k) s < (∑ k, c k • x k) r ∧
          dc = (∑ k, c k • x k) r - (∑ k, c k • x k) s := by
        rcases lt_or_gt_of_ne hnec₀ with hlt | hgt
        · exact ⟨b₀, a₀, hlt, by simp [dc, abs_of_neg (sub_neg.mpr hlt)]⟩
        · exact ⟨a₀, b₀, hgt, by simp [dc, abs_of_pos (sub_pos.mpr hgt)]⟩
      obtain ⟨r, s, hcrs, hdc_eq⟩ := hpair
      have hrs : (∑ k, x k) s < (∑ k, x k) r := (hlt_iff r s).1 hcrs
      have hd_le : d ≤ (∑ k, x k) r - (∑ k, x k) s := by
        have hle := hyperplaneDist_le_norm_sub (ne_of_gt hrs)
        rwa [hd, WithTop.coe_le_coe, abs_of_pos (sub_pos.mpr hrs)] at hle
      have herr := (abs_le.1 (abs_sub_le_minMaxDiff (∑ k, (c k - 1) • x k) r s)).1
      linarith [hdiff_id r s]
    · have hpair : ∃ r s : Fin M, (∑ k, x k) s < (∑ k, x k) r ∧
          d = (∑ k, x k) r - (∑ k, x k) s := by
        rcases lt_or_gt_of_ne hne₀ with hlt | hgt
        · exact ⟨j₀, i₀, hlt, by simp [d, abs_of_neg (sub_neg.mpr hlt)]⟩
        · exact ⟨i₀, j₀, hgt, by simp [d, abs_of_pos (sub_pos.mpr hgt)]⟩
      obtain ⟨r, s, hrs, hd_eq⟩ := hpair
      have hcrs : (∑ k, c k • x k) s < (∑ k, c k • x k) r := (hlt_iff r s).2 hrs
      have hdc_le : dc ≤ (∑ k, c k • x k) r - (∑ k, c k • x k) s := by
        have hle := hyperplaneDist_le_norm_sub (ne_of_gt hcrs)
        rwa [hdc, WithTop.coe_le_coe, abs_of_pos (sub_pos.mpr hcrs)] at hle
      have herr := (abs_le.1 (abs_sub_le_minMaxDiff (∑ k, (c k - 1) • x k) r s)).2
      linarith [hdiff_id r s]

/-- Counterexample showing that allowing non-strict `≤ (1 / 2) * δ(∑ x_k)` in both bounds of
`lem:finally_done:sec:D` can create ties in `∑ c_k x_k + y` that break equality of `L` and `H`:
with `p = 2`, `M = 2`, `x₀ = (4, 0)`, `x₁ = (2, 0)`, `c₀ = c₁ = 1 / 2`, and `y = (0, 3)`,
all standing hypotheses hold, yet `L((6, 3)) = {1}` while `L((3, 3)) = S₂`. -/
theorem lem_finally_done_counterexample :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ) (c : Fin 2 → ℝ),
      (∀ k, 0 < c k) ∧
      (∀ ⦃k : Fin 2⦄, 0 < k.val →
        ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j)) ∧
      ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
        ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) ∧
      ((minMaxDiff y : ℝ) : WithTop ℝ) ≤
        ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) ∧
      sortingPerms (∑ k, x k + y) ≠ sortingPerms (∑ k, c k • x k + y) ∧
      vecStabiliser (∑ k, x k + y) ≠ vecStabiliser (∑ k, c k • x k + y) := by
  let x : Fin 2 → Fin 2 → ℝ := ![![4, 0], ![2, 0]]
  let y : Fin 2 → ℝ := ![0, 3]
  let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hsum_eval : ∑ k : Fin 2, x k = ![6, 0] := by
    ext i; fin_cases i <;> norm_num [Fin.sum_univ_two, x]
  have hdelta_x0 : hyperplaneDist (x 0) = ((4 : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · have hle := hyperplaneDist_le_norm_sub (x := x 0) (i := 0) (j := 1) (by norm_num [x])
      rwa [show |x 0 0 - x 0 1| = 4 by norm_num [x]] at hle
    · rw [le_hyperplaneDist_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]
  have hdelta_sum : hyperplaneDist (∑ k : Fin 2, x k) = ((6 : ℝ) : WithTop ℝ) := by
    rw [hsum_eval]
    apply le_antisymm
    · have hle := hyperplaneDist_le_norm_sub (x := (![6, 0] : Fin 2 → ℝ)) (i := 0) (j := 1)
        (by norm_num)
      rwa [show |(![6, 0] : Fin 2 → ℝ) 0 - (![6, 0] : Fin 2 → ℝ) 1| = 6 by norm_num] at hle
    · rw [le_hyperplaneDist_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hΔx1 : minMaxDiff (x 1) = 2 := by
    refine le_antisymm ((minMaxDiff_le_iff (by norm_num)).2 fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> norm_num [x]
    · simpa [x] using abs_sub_le_minMaxDiff (x 1) 0 1
  have hΔerr : minMaxDiff (∑ k : Fin 2, (c k - 1) • x k) = 3 := by
    have hev : ∑ k : Fin 2, (c k - 1) • x k = ![-3, 0] := by
      ext i; fin_cases i <;> norm_num [Fin.sum_univ_two, x, c]
    rw [hev]
    refine le_antisymm ((minMaxDiff_le_iff (by norm_num)).2 fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> norm_num
    · simpa using abs_sub_le_minMaxDiff ![-3, 0] 0 1
  have hΔy : minMaxDiff y = 3 := by
    refine le_antisymm ((minMaxDiff_le_iff (by norm_num)).2 fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> norm_num [y]
    · simpa [y] using abs_sub_le_minMaxDiff y 0 1
  have hsum_y : ∑ k : Fin 2, x k + y = ![6, 3] := by
    ext i; fin_cases i <;> norm_num [Fin.sum_univ_two, x, y]
  have hcsum_y : ∑ k : Fin 2, c k • x k + y = ![3, 3] := by
    ext i; fin_cases i <;> norm_num [Fin.sum_univ_two, x, y, c]
  have hswap1 : Equiv.swap (0 : Fin 2) 1 ∉ vecStabiliser (∑ k : Fin 2, x k + y) := by
    rw [hsum_y, swap_mem_vecStabiliser_iff]; norm_num
  have hswap2 : Equiv.swap (0 : Fin 2) 1 ∈ vecStabiliser (∑ k : Fin 2, c k • x k + y) := by
    rw [hcsum_y, swap_mem_vecStabiliser_iff]; norm_num
  have hstab_ne : vecStabiliser (∑ k, x k + y) ≠ vecStabiliser (∑ k, c k • x k + y) := fun h ↦
    hswap1 (h ▸ hswap2)
  refine ⟨x, y, c, ?_, ?_, ?_, ?_, ?_, hstab_ne⟩
  · intro k; fin_cases k <;> norm_num [c]
  · intro k hk
    fin_cases k
    · exact absurd hk (lt_irrefl 0)
    · dsimp
      have hIio : (∑ j ∈ Finset.Iio (1 : Fin 2), x j) = x 0 := by
        have hset : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
        rw [hset, Finset.sum_singleton]
      rw [hIio, hdelta_x0, hΔx1, WithTop.coe_lt_coe]; norm_num
  · rw [hΔerr, hdelta_sum, ← WithTop.coe_mul, WithTop.coe_le_coe]; norm_num
  · rw [hΔy, hdelta_sum, ← WithTop.coe_mul, WithTop.coe_le_coe]; norm_num
  · intro hL; exact hstab_ne (vecStabiliser_eq_of_sortingPerms_eq hL)

/-- **Repaired perturbation stability with additive remainder** (general `(ε, 1 - ε)` form):
if `ε ∈ (0, 1)`, `Δ(∑ (c_k - 1) x_k) ≤ ε * δ(∑ x_k)`, and `Δ(y) < (1 - ε) * δ(∑ x_k)`, then
`L(∑ x_k + y) = L(∑ c_k x_k + y)`. -/
theorem sortingPerms_linearCombo_add_eq_of_lt {M p : ℕ} {x : Fin p → Fin M → ℝ}
    {y : Fin M → ℝ} {c : Fin p → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (hy : ((minMaxDiff y : ℝ) : WithTop ℝ) <
      ((1 - ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    sortingPerms (∑ k, x k + y) = sortingPerms (∑ k, c k • x k + y) := by
  by_cases hconst : ∀ i j : Fin M, (∑ k, x k) i = (∑ k, x k) j
  · have hcconst : ∀ i j : Fin M, (∑ k, c k • x k) i = (∑ k, c k • x k) j := fun i j ↦ by
      rw [← swap_mem_vecStabiliser_iff, ← vecStabiliser_linearCombo_eq hε h_nest hc,
        swap_mem_vecStabiliser_iff]
      exact hconst i j
    by_cases hM : M = 0
    · subst hM; ext σ; simp
    · obtain ⟨i₀⟩ : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
      have hx_c : ∑ k, x k = fun _ ↦ (∑ k, x k) i₀ := funext fun i ↦ hconst i i₀
      have hcx_c : ∑ k, c k • x k = fun _ ↦ (∑ k, c k • x k) i₀ := funext fun i ↦ hcconst i i₀
      rw [hx_c, hcx_c, sortingPerms_const_add, sortingPerms_const_add]
  · push Not at hconst
    obtain ⟨i₀, j₀, hne₀, hd⟩ := exists_ne_hyperplaneDist_eq hconst
    have hy_x : ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist (∑ k, x k) := by
      rw [hd, ← WithTop.coe_mul, WithTop.coe_lt_coe] at hy
      have hd_pos : 0 < |(∑ k, x k) i₀ - (∑ k, x k) j₀| := abs_pos.mpr (sub_ne_zero.mpr hne₀)
      rw [hd, WithTop.coe_lt_coe]; nlinarith [hε.1, hε.2]
    have hy_cx : ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist (∑ k, c k • x k) :=
      lt_of_lt_of_le hy (hyperplaneDist_linearCombo_bounds hε h_nest hc).1
    have hsub_x := sortingPerms_add_subset hy_x
    have hsub_cx := sortingPerms_add_subset hy_cx
    have h_fwd : sortingPerms (∑ k, x k + y) ⊆ sortingPerms (∑ k, c k • x k + y) := by
      intro σ hσ
      have hσx : σ ∈ sortingPerms (∑ k, x k) := hsub_x hσ
      rw [mem_sortingPerms_iff_forall_lt] at hσ hσx ⊢
      intro i j hij
      have hxji : (∑ k, x k) (σ⁻¹ j) ≤ (∑ k, x k) (σ⁻¹ i) := hσx hij
      rcases eq_or_lt_of_le hxji with heq | hlt
      · have hceq : (∑ k, c k • x k) (σ⁻¹ j) = (∑ k, c k • x k) (σ⁻¹ i) := by
          rw [← swap_mem_vecStabiliser_iff, ← vecStabiliser_linearCombo_eq hε h_nest hc,
            swap_mem_vecStabiliser_iff]
          exact heq
        have hxy := hσ hij
        simp only [permAct_apply, Pi.add_apply] at hxy ⊢; linarith
      · have hclt := (linearCombo_lt_iff hε h_nest hc (σ⁻¹ i) (σ⁻¹ j)).2 hlt
        have hdc : ((minMaxDiff y : ℝ) : WithTop ℝ) <
            ((|(∑ k, c k • x k) (σ⁻¹ i) - (∑ k, c k • x k) (σ⁻¹ j)| : ℝ) : WithTop ℝ) :=
          lt_of_lt_of_le hy_cx (hyperplaneDist_le_norm_sub (ne_of_gt hclt))
        rw [WithTop.coe_lt_coe, abs_of_pos (sub_pos.mpr hclt)] at hdc
        have hy_diff : y (σ⁻¹ j) - y (σ⁻¹ i) ≤ minMaxDiff y :=
          (le_abs_self _).trans (abs_sub_le_minMaxDiff y (σ⁻¹ j) (σ⁻¹ i))
        simp only [permAct_apply, Pi.add_apply]; linarith
    refine subset_antisymm h_fwd ?_
    intro σ hσ
    have hσx : σ ∈ sortingPerms (∑ k, x k) := by
      rw [sortingPerms_linearCombo_eq hε h_nest hc]; exact hsub_cx hσ
    obtain ⟨τ, hτy⟩ := sortingPerms_nonempty (∑ k, x k + y)
    have hτcy : τ ∈ sortingPerms (∑ k, c k • x k + y) := h_fwd hτy
    have hτx : τ ∈ sortingPerms (∑ k, x k) := hsub_x hτy
    have hcx_eq : permAct σ (∑ k, c k • x k) = permAct τ (∑ k, c k • x k) := by
      rw [permAct_sum, permAct_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [permAct_smul, permAct_smul, permAct_eq_of_mem_sortingPerms_sum h_nest hσx hτx k]
    have hx_eq : permAct σ (∑ k, x k) = permAct τ (∑ k, x k) := by
      rw [permAct_sum, permAct_sum]
      exact Finset.sum_congr rfl fun k _ ↦ permAct_eq_of_mem_sortingPerms_sum h_nest hσx hτx k
    have hcy_eq : permAct σ (∑ k, c k • x k + y) = permAct τ (∑ k, c k • x k + y) :=
      (mem_sortingPerms_iff.1 hσ).trans (mem_sortingPerms_iff.1 hτcy).symm
    have hy_eq : permAct σ y = permAct τ y := by
      rw [permAct_add, permAct_add, hcx_eq] at hcy_eq; exact add_left_cancel hcy_eq
    rw [mem_sortingPerms_iff, permAct_add, hx_eq, hy_eq, ← permAct_add]
    exact mem_sortingPerms_iff.1 hτy

/-- Stabiliser equality under the general `(ε, 1 - ε)` perturbation hypothesis. -/
theorem vecStabiliser_linearCombo_add_eq_of_lt {M p : ℕ} {x : Fin p → Fin M → ℝ}
    {y : Fin M → ℝ} {c : Fin p → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (hy : ((minMaxDiff y : ℝ) : WithTop ℝ) <
      ((1 - ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    vecStabiliser (∑ k, x k + y) = vecStabiliser (∑ k, c k • x k + y) :=
  vecStabiliser_eq_of_sortingPerms_eq (sortingPerms_linearCombo_add_eq_of_lt hε h_nest hc hy)

/-- Repaired `1 / 2` stability of sorting permutations when the `y` bound is strict. -/
theorem sortingPerms_linearCombo_add_eq {M p : ℕ} {x : Fin p → Fin M → ℝ}
    {y : Fin M → ℝ} {c : Fin p → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (hy : ((minMaxDiff y : ℝ) : WithTop ℝ) <
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    sortingPerms (∑ k, x k + y) = sortingPerms (∑ k, c k • x k + y) :=
  sortingPerms_linearCombo_add_eq_of_lt ⟨by norm_num, by norm_num⟩ h_nest hc
    (by convert hy using 2; norm_num)

/-- Repaired `1 / 2` stability of coordinate stabilisers when the `y` bound is strict. -/
theorem vecStabiliser_linearCombo_add_eq {M p : ℕ} {x : Fin p → Fin M → ℝ}
    {y : Fin M → ℝ} {c : Fin p → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (hy : ((minMaxDiff y : ℝ) : WithTop ℝ) <
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    vecStabiliser (∑ k, x k + y) = vecStabiliser (∑ k, c k • x k + y) :=
  vecStabiliser_eq_of_sortingPerms_eq (sortingPerms_linearCombo_add_eq h_nest hc hy)

/-- Repaired `1 / 2` stability of sorting permutations when the linear-combination bound
is strict. -/
theorem sortingPerms_linearCombo_add_eq' {M p : ℕ} {x : Fin p → Fin M → ℝ}
    {y : Fin M → ℝ} {c : Fin p → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) <
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (hy : ((minMaxDiff y : ℝ) : WithTop ℝ) ≤
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    sortingPerms (∑ k, x k + y) = sortingPerms (∑ k, c k • x k + y) := by
  cases hd : hyperplaneDist (∑ k, x k) with
  | top =>
    have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hy' : ((minMaxDiff y : ℝ) : WithTop ℝ) <
        ((1 - 1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) := by
      rw [hd, WithTop.mul_top (WithTop.coe_ne_zero.2 (by norm_num))]; exact WithTop.coe_lt_top _
    exact sortingPerms_linearCombo_add_eq_of_lt hε h_nest hc.le hy'
  | coe d =>
    have hd_pos : 0 < d := WithTop.coe_lt_coe.1 (hd ▸ hyperplaneDist_pos _)
    rw [hd, ← WithTop.coe_mul, WithTop.coe_lt_coe] at hc
    rw [hd, ← WithTop.coe_mul, WithTop.coe_le_coe] at hy
    set r := minMaxDiff (∑ k, (c k - 1) • x k)
    let ε := max (1 / 4 : ℝ) ((r / d + 1 / 2) / 2)
    have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hrd : r / d < 1 / 2 := (div_lt_iff₀ hd_pos).2 (by linarith)
    have hε_half : ε < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, by linarith⟩
    have hc' : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) ≤
        ((ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) := by
      rw [hd, ← WithTop.coe_mul, WithTop.coe_le_coe]
      exact (div_le_iff₀ hd_pos).1 (le_trans (by linarith) (le_max_right _ _))
    have hy' : ((minMaxDiff y : ℝ) : WithTop ℝ) <
        ((1 - ε : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k) := by
      rw [hd, ← WithTop.coe_mul, WithTop.coe_lt_coe]; nlinarith
    exact sortingPerms_linearCombo_add_eq_of_lt hε h_nest hc' hy'

/-- Repaired `1 / 2` stability of coordinate stabilisers when the linear-combination bound is
strict. -/
theorem vecStabiliser_linearCombo_add_eq' {M p : ℕ} {x : Fin p → Fin M → ℝ}
    {y : Fin M → ℝ} {c : Fin p → ℝ}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (x k) : ℝ) : WithTop ℝ) < hyperplaneDist (∑ j ∈ Finset.Iio k, x j))
    (hc : ((minMaxDiff (∑ k, (c k - 1) • x k) : ℝ) : WithTop ℝ) <
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k))
    (hy : ((minMaxDiff y : ℝ) : WithTop ℝ) ≤
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ k, x k)) :
    vecStabiliser (∑ k, x k + y) = vecStabiliser (∑ k, c k • x k + y) :=
  vecStabiliser_eq_of_sortingPerms_eq (sortingPerms_linearCombo_add_eq' h_nest hc hy)

end Stability

/-! ### 5. Stabilisers of the isometric group action -/

section GroupStabiliser

/-- The stabiliser subgroup `H(v) := {g ∈ G | g • v = v}` of `v : V` under a group action. -/
abbrev groupStabiliser (G : Type*) {V : Type*} [Group G] [MulAction G V] (v : V) :
    Subgroup G :=
  MulAction.stabilizer G v

/-- The stabiliser separation gap `min_{g ∉ H(v)} ‖v - g • v‖` in `WithTop ℝ`
(taking `⊤` when `H(v) = G`). -/
noncomputable def stabiliserGap (G : Type*) {V : Type*} [Group G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) : WithTop ℝ :=
  ⨅ (g : G) (_ : g ∉ groupStabiliser G v), ((‖v - g • v‖ : ℝ) : WithTop ℝ)

theorem stabiliserGap_def (G : Type*) {V : Type*} [Group G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) :
    stabiliserGap G v =
      ⨅ (g : G) (_ : g ∉ groupStabiliser G v), ((‖v - g • v‖ : ℝ) : WithTop ℝ) := rfl

private lemma stabiliserGap_eq_finset_inf (G : Type*) {V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [MulAction G V] (v : V)
    [DecidablePred (fun g : G ↦ g ∉ groupStabiliser G v)] :
    stabiliserGap G v =
      (Finset.univ.filter (fun g ↦ g ∉ groupStabiliser G v)).inf
        (fun g ↦ ((‖v - g • v‖ : ℝ) : WithTop ℝ)) :=
  (finset_inf_eq_iInf_filter (fun g : G ↦ g ∉ groupStabiliser G v) (fun g ↦ ‖v - g • v‖)).symm

theorem le_stabiliserGap_iff {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) (r : ℝ) :
    (r : WithTop ℝ) ≤ stabiliserGap G v ↔
      ∀ g : G, g ∉ groupStabiliser G v → r ≤ ‖v - g • v‖ := by
  cases nonempty_fintype G; classical
  rw [stabiliserGap_eq_finset_inf G v, Finset.le_inf_iff]
  simp [Finset.mem_filter]

theorem stabiliserGap_le_norm_sub {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] {v : V} {g : G} (hg : g ∉ groupStabiliser G v) :
    stabiliserGap G v ≤ ((‖v - g • v‖ : ℝ) : WithTop ℝ) := by
  cases nonempty_fintype G; classical
  rw [stabiliserGap_eq_finset_inf G v]
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩)

theorem stabiliserGap_lt_iff {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) (r : ℝ) :
    stabiliserGap G v < (r : WithTop ℝ) ↔
      ∃ g : G, g ∉ groupStabiliser G v ∧ ‖v - g • v‖ < r := by
  cases nonempty_fintype G; classical
  rw [stabiliserGap_eq_finset_inf G v, Finset.inf_lt_iff]
  simp [Finset.mem_filter, WithTop.coe_lt_coe]

theorem stabiliserGap_eq_top_iff {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) :
    stabiliserGap G v = ⊤ ↔ groupStabiliser G v = ⊤ := by
  cases nonempty_fintype G; classical
  rw [stabiliserGap_eq_finset_inf G v, Finset.inf_eq_top_iff, Subgroup.eq_top_iff']
  simp [Finset.mem_filter, WithTop.coe_ne_top]

theorem stabiliserGap_pos (G : Type*) {V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) :
    (0 : WithTop ℝ) < stabiliserGap G v := by
  cases nonempty_fintype G; classical
  rw [stabiliserGap_eq_finset_inf G v]
  exact (Finset.lt_inf_iff (WithTop.coe_lt_top (0 : ℝ))).2 fun g hg ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff] at hg
    exact WithTop.coe_lt_coe.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hg)))

private lemma norm_smul_eq_norm_of_isIsometricSMul {G V : Type*} [Group G]
    [NormedAddCommGroup V] [DistribMulAction G V] [IsIsometricSMul G V] (g : G) (w : V) :
    ‖g • w‖ = ‖w‖ := by
  simpa [dist_zero_right] using (isometry_smul V g).dist_eq w 0

/-- Elementwise form of the group-stabiliser inclusion: if `2 ‖w‖ < ‖v - g • v‖` for every
`g ∉ H(v)`, then `H(v + w) ≤ H(v)`. -/
theorem groupStabiliser_add_le_of_forall {G V : Type*} [Group G]
    [NormedAddCommGroup V] [DistribMulAction G V] [IsIsometricSMul G V] {v w : V}
    (hw : ∀ g : G, g ∉ groupStabiliser G v → 2 * ‖w‖ < ‖v - g • v‖) :
    groupStabiliser G (v + w) ≤ groupStabiliser G v := by
  intro g hgw
  by_contra hgv
  have h1 : 2 * ‖w‖ < ‖v - g • v‖ := hw g hgv
  have h2 : ‖g • (v + w) - (v + w)‖ = 0 := by
    rw [MulAction.mem_stabilizer_iff] at hgw; simp [hgw]
  have htri : ‖v - g • v‖ - 2 * ‖w‖ ≤ ‖g • (v + w) - (v + w)‖ := by
    have hsm : ‖g • w‖ = ‖w‖ := norm_smul_eq_norm_of_isIsometricSMul g w
    have hrewrite : g • (v + w) - (v + w) = (g • v - v) - -(g • w - w) := by
      rw [smul_add]; abel
    have hge : ‖g • v - v‖ - ‖g • w - w‖ ≤ ‖g • (v + w) - (v + w)‖ := by
      rw [hrewrite]
      simpa [norm_neg, norm_sub_rev] using norm_sub_norm_le (g • v - v) (-(g • w - w))
    have hdiff : ‖g • w - w‖ ≤ 2 * ‖w‖ := by
      calc ‖g • w - w‖ ≤ ‖g • w‖ + ‖w‖ := norm_sub_le _ _
        _ = 2 * ‖w‖ := by rw [hsm]; ring
    rw [norm_sub_rev v (g • v)]
    linarith
  linarith

/-- **Stabiliser inclusion under small perturbation**:
if `‖w‖ < (1 / 2) * min_{g ∉ H(v)} ‖v - g • v‖`, then `H(v + w) ≤ H(v)`. -/
theorem groupStabiliser_add_le {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [DistribMulAction G V] [IsIsometricSMul G V] {v w : V}
    (hw : ((‖w‖ : ℝ) : WithTop ℝ) < ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G v) :
    groupStabiliser G (v + w) ≤ groupStabiliser G v := by
  refine groupStabiliser_add_le_of_forall fun g hg ↦ ?_
  have hlt : ((‖w‖ : ℝ) : WithTop ℝ) <
      ((1 / 2 : ℝ) : WithTop ℝ) * ((‖v - g • v‖ : ℝ) : WithTop ℝ) :=
    lt_of_lt_of_le hw (by
      cases hd : stabiliserGap G v with
      | top =>
        exfalso
        exact hg ((stabiliserGap_eq_top_iff v).1 hd ▸ Subgroup.mem_top g)
      | coe d =>
        have hle := stabiliserGap_le_norm_sub hg
        rw [hd, WithTop.coe_le_coe] at hle
        rw [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_le_coe]
        linarith)
  rw [← WithTop.coe_mul, WithTop.coe_lt_coe] at hlt
  linarith

end GroupStabiliser

end Papers.arxiv_2410_05446

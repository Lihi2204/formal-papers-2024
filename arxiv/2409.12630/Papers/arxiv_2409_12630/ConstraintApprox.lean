module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.ConstraintUncertainty
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2409_12630.ObjectiveUncertainty
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Constraint-Uncertainty Tightness Examples and Approximation Bounds

Formalization of Section 4.1 tightness examples (`main.tex`,
lines 592--631) and the constraint-uncertainty approximation bound
`\label{thm:approximation_bound_constr}` (`main.tex:750-811`) from Jannis Kurtz,
*"Bounding the Optimal Number of Policies for Robust K-Adaptability"*, `arXiv:2409.12630v2`.

## Main declarations

- **Tightness Example 1 (`main.tex:592-619`, Case 1 Errata + Sharp Repair)**:
  `tightExBoxU`, `tightExBinaryY`, `tightEx1Sys`, `tightEx1Sys_isFixedRecourse`,
  `tightEx1Sys_isFeasible_iff`, `tightEx1HalfOpen`, `tightEx1Open`,
  `tightEx1_sign_typo_disproof`, `tightEx1_halfOpen_not_isRecourseStable_of_ge_two`,
  `tightEx1_halfOpen_two_not_isRecourseStable`, `tightEx1_open_isRecourseStable`,
  `tightEx1_boxU_subset_iUnion_closure_open`, `tightEx1_twoStage_eq_zero`,
  `tightEx1_kAdapt_ny_eq_zero`, `tightEx1_kAdapt_lt_ny_eq_top`, `tightEx1_sharp_threshold`.
- **Tightness Example 2 (`main.tex:620-631`, Case 1 Erratum)**:
  `tightEx2U`, `tightEx2Y`, `tightEx2Sys`, `tightEx2Sys_isFixedRecourse`,
  `tightEx2Sys_isFeasible_iff`, `tightEx2Obj`, `tightEx2_twoStage_eq`,
  `tightEx2_kAdapt_mul_eq`, `tightEx2_kAdapt_lt_mul_gt`.
- **Approximation Bound (`\label{thm:approximation_bound_constr}`, `main.tex:752-811`)**:
  `kAdaptConstrInnerVal_mul_le_twoStageConstrInnerVal_add_log`,
  `kAdaptConstrOptVal_mul_le_twoStageConstrOptVal_add_log`,
  `kAdaptConstrOptVal_le_twoStageConstrOptVal_add_log_of_ge`.

## Source correspondence

- `main.tex:592-619`: Tightness Example 1 for `rem:bound_k_constraint_rank` (uncertainty-independent
  objective `g ≡ 0`, rank `ω = 1`).
- `main.tex:620-631`: Tightness Example 2 for `rem:bound_k_constraint_rank` (`ξ`-dependent
  objective combining Example 1's `n_y` slices with `ex:bound_k_tight_objective`).
- `main.tex:750-811` (`\label{thm:approximation_bound_constr}` and following monotonicity remark):
  additive logarithmic approximation bound `opt(R * s) - opt(2RO) ≤ L diam(Y₀) ln((n_ξ + 1) / s)`
  for `1 ≤ s ≤ n_ξ + 1`, and monotonicity extension to `R * s ≤ k`.

## Formalization Notes

- `main.tex:607`: prints `-ξ_1 ≥ -∑ y_i + 1` instead of `-ξ_1 ≥ -(∑ y_i + 1)`
  (`tightEx1_sign_typo_disproof`).
- `main.tex:611`: claims half-open intervals `[j - 1, j)` are recourse-stable; for `j ≥ 2`,
  `y` with `∑ y_i = j - 2` is feasible at `j - 1` and infeasible on `(j - 1, j)`
  (`tightEx1_halfOpen_not_isRecourseStable_of_ge_two`,
  `tightEx1_halfOpen_two_not_isRecourseStable`).
- `main.tex:618`: claims `k^* = n_y + 1` policies are needed; `k = n_y` already achieves `0`
  (`tightEx1_kAdapt_ny_eq_zero`), and the sharp threshold with open recourse-stable intervals
  `(j - 1, j)` (`j = 1, ..., n_y`) is `k^* = n_y` (`tightEx1_sharp_threshold`).
- `main.tex:621`: omits the `^{n_ξ}` exponent in `U' = {ξ ∈ [0, n_y]^{n_ξ} : ∑_{i=2}^{n_ξ} ξ_i = 1}`
  (`tightEx2U` restores `[0, n_y]^{n_ξ}` and verifies `k^* = n_y (n_ξ - 1)`).
- `main.tex:800`: harmless proof typo `g(x^*, ȳ_i^{t^*}, ξ^*)` for `g(x̄, ȳ_i^{t^*}, ξ^*)`.
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace
open Filter Topology

/-! ### 1. Tightness Example 1 (`main.tex:592-619`, Case 1 Errata + Sharp Repair) -/

section TightnessExample1

/-- Hypercube uncertainty set `[0, n_y]^{n_ξ}` inside `EuclidVec n_ξ`. -/
def tightExBoxU (n_y n_ξ : ℕ) : Set (EuclidVec n_ξ) :=
  {ξ : EuclidVec n_ξ | ∀ i : Fin n_ξ, 0 ≤ ξ i ∧ ξ i ≤ (n_y : ℝ)}

lemma tightExBoxU_def (n_y n_ξ : ℕ) :
    tightExBoxU n_y n_ξ = {ξ : EuclidVec n_ξ | ∀ i : Fin n_ξ, 0 ≤ ξ i ∧ ξ i ≤ (n_y : ℝ)} := by
  simp only [tightExBoxU]

@[simp]
lemma mem_tightExBoxU_iff {n_y n_ξ : ℕ} {ξ : EuclidVec n_ξ} :
    ξ ∈ tightExBoxU n_y n_ξ ↔ ∀ i : Fin n_ξ, 0 ≤ ξ i ∧ ξ i ≤ (n_y : ℝ) :=
  tightExBoxU_def n_y n_ξ ▸ Iff.rfl

/-- Binary integer vectors `{0, 1}^{n_y}` inside `Fin n_y → ℤ`. -/
def tightExBinaryY (n_y : ℕ) : Set (Fin n_y → ℤ) :=
  {y : Fin n_y → ℤ | ∀ i : Fin n_y, y i = 0 ∨ y i = 1}

lemma tightExBinaryY_def (n_y : ℕ) :
    tightExBinaryY n_y = {y : Fin n_y → ℤ | ∀ i : Fin n_y, y i = 0 ∨ y i = 1} := by
  simp only [tightExBinaryY]

@[simp]
lemma mem_tightExBinaryY_iff {n_y : ℕ} {y : Fin n_y → ℤ} :
    y ∈ tightExBinaryY n_y ↔ ∀ i : Fin n_y, y i = 0 ∨ y i = 1 :=
  tightExBinaryY_def n_y ▸ Iff.rfl

/-- Fixed-recourse constraint system for Tightness Example 1 (`main.tex:600, 605-608`), encoding
`∑ y_i ≤ ξ_0` (`l = 0`) and `ξ_0 ≤ ∑ y_i + 1` (`l = 1`) with `n_x = 0`. -/
noncomputable def tightEx1Sys (n_y n_ξ : ℕ) :
    AffineConstrSystem 0 n_y n_ξ 2 where
  A0 := 0
  Ai := 0
  B0 := Matrix.of fun l _ ↦ if l = 0 then (-1 : ℝ) else 1
  Bi := 0
  h0 := fun l ↦ if l = 0 then (0 : ℝ) else -1
  Hi := Matrix.of fun l j ↦ if j.1 = 0 then (if l = 0 then (-1 : ℝ) else 1) else 0

lemma tightEx1Sys_def (n_y n_ξ : ℕ) :
    tightEx1Sys n_y n_ξ = {
      A0 := 0
      Ai := 0
      B0 := Matrix.of fun l _ ↦ if l = 0 then (-1 : ℝ) else 1
      Bi := 0
      h0 := fun l ↦ if l = 0 then (0 : ℝ) else -1
      Hi := Matrix.of fun l j ↦ if j.1 = 0 then (if l = 0 then (-1 : ℝ) else 1) else 0
    } := by
  simp only [tightEx1Sys]

/-- `tightEx1Sys` has fixed recourse (`Bi = 0`). -/
theorem tightEx1Sys_isFixedRecourse (n_y n_ξ : ℕ) :
    (tightEx1Sys n_y n_ξ).IsFixedRecourse := by
  rw [AffineConstrSystem.isFixedRecourse_iff]
  intro i
  simp [tightEx1Sys_def]

/-- Exact feasibility characterization for `tightEx1Sys`:
`sys.IsFeasible x y ξ ↔ ∑ i, (y i : ℝ) ≤ ξ_0 ∧ ξ_0 ≤ ∑ i, (y i : ℝ) + 1`. -/
theorem tightEx1Sys_isFeasible_iff {n_y n_ξ : ℕ} (hnξ : 1 ≤ n_ξ)
    (x : EuclidVec 0) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    (tightEx1Sys n_y n_ξ).IsFeasible x y ξ ↔
      (∑ i : Fin n_y, (y i : ℝ)) ≤ ξ ⟨0, hnξ⟩ ∧
        ξ ⟨0, hnξ⟩ ≤ (∑ i : Fin n_y, (y i : ℝ)) + 1 := by
  rw [AffineConstrSystem.isFeasible_iff]
  have hA : ∀ l : Fin 2, ((tightEx1Sys n_y n_ξ).evalA ξ *ᵥ x.ofLp) l = 0 := fun l ↦ by
    simp [AffineConstrSystem.evalA_def, tightEx1Sys_def]
  have hB0 : (tightEx1Sys n_y n_ξ).evalB ξ = (tightEx1Sys n_y n_ξ).B0 :=
    AffineConstrSystem.evalB_eq_B0_of_isFixedRecourse (tightEx1Sys_isFixedRecourse n_y n_ξ) ξ
  have hB : ∀ l : Fin 2,
      ((tightEx1Sys n_y n_ξ).evalB ξ *ᵥ (intToEuclid y).ofLp) l =
        if l = 0 then -(∑ i : Fin n_y, (y i : ℝ)) else ∑ i : Fin n_y, (y i : ℝ) := by
    intro l
    rw [hB0]
    simp only [Matrix.mulVec, dotProduct, tightEx1Sys_def, Matrix.of_apply, intToEuclid_apply]
    split_ifs <;> simp [Finset.sum_neg_distrib]
  have hH : ∀ l : Fin 2, (tightEx1Sys n_y n_ξ).evalH ξ l =
      if l = 0 then -ξ ⟨0, hnξ⟩ else -1 + ξ ⟨0, hnξ⟩ := by
    intro l
    rw [AffineConstrSystem.evalH_def]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, tightEx1Sys_def, Matrix.of_apply]
    have hsum : (∑ j : Fin n_ξ,
        (if j.1 = 0 then (if l = 0 then (-1 : ℝ) else 1) else 0) * ξ.ofLp j) =
        (if l = 0 then (-1 : ℝ) else 1) * ξ ⟨0, hnξ⟩ := by
      rw [Finset.sum_eq_single ⟨0, hnξ⟩]
      · simp
      · intro j _ hj
        simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    split_ifs <;> ring
  rw [Fin.forall_fin_two]
  simp only [hA, hB, hH, zero_add, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Half-open slice `{ξ ∈ [0, n_y]^{n_ξ} | j - 1 ≤ ξ_0 < j}` from `main.tex:611`. -/
def tightEx1HalfOpen (n_y n_ξ : ℕ) (hnξ : 1 ≤ n_ξ) (j : ℕ) : Set (EuclidVec n_ξ) :=
  {ξ ∈ tightExBoxU n_y n_ξ | ((j - 1 : ℕ) : ℝ) ≤ ξ ⟨0, hnξ⟩ ∧ ξ ⟨0, hnξ⟩ < (j : ℝ)}

lemma tightEx1HalfOpen_def (n_y n_ξ : ℕ) (hnξ : 1 ≤ n_ξ) (j : ℕ) :
    tightEx1HalfOpen n_y n_ξ hnξ j =
      {ξ ∈ tightExBoxU n_y n_ξ | ((j - 1 : ℕ) : ℝ) ≤ ξ ⟨0, hnξ⟩ ∧ ξ ⟨0, hnξ⟩ < (j : ℝ)} := by
  simp only [tightEx1HalfOpen]

@[simp]
lemma mem_tightEx1HalfOpen_iff {n_y n_ξ : ℕ} {hnξ : 1 ≤ n_ξ} {j : ℕ} {ξ : EuclidVec n_ξ} :
    ξ ∈ tightEx1HalfOpen n_y n_ξ hnξ j ↔
      ξ ∈ tightExBoxU n_y n_ξ ∧ ((j - 1 : ℕ) : ℝ) ≤ ξ ⟨0, hnξ⟩ ∧ ξ ⟨0, hnξ⟩ < (j : ℝ) :=
  tightEx1HalfOpen_def n_y n_ξ hnξ j ▸ Iff.rfl

/-- Open interval slice `{ξ ∈ [0, n_y]^{n_ξ} | j < ξ_0 < j + 1}` for `j : Fin n_y`,
representing the repaired recourse-stable intervals `(j - 1, j)` (`j = 1, ..., n_y`). -/
def tightEx1Open (n_y n_ξ : ℕ) (hnξ : 1 ≤ n_ξ) (j : Fin n_y) : Set (EuclidVec n_ξ) :=
  {ξ ∈ tightExBoxU n_y n_ξ | (j.1 : ℝ) < ξ ⟨0, hnξ⟩ ∧ ξ ⟨0, hnξ⟩ < (j.1 + 1 : ℝ)}

lemma tightEx1Open_def (n_y n_ξ : ℕ) (hnξ : 1 ≤ n_ξ) (j : Fin n_y) :
    tightEx1Open n_y n_ξ hnξ j =
      {ξ ∈ tightExBoxU n_y n_ξ | (j.1 : ℝ) < ξ ⟨0, hnξ⟩ ∧ ξ ⟨0, hnξ⟩ < (j.1 + 1 : ℝ)} := by
  simp only [tightEx1Open]

@[simp]
lemma mem_tightEx1Open_iff {n_y n_ξ : ℕ} {hnξ : 1 ≤ n_ξ} {j : Fin n_y} {ξ : EuclidVec n_ξ} :
    ξ ∈ tightEx1Open n_y n_ξ hnξ j ↔
      ξ ∈ tightExBoxU n_y n_ξ ∧ (j.1 : ℝ) < ξ ⟨0, hnξ⟩ ∧ ξ ⟨0, hnξ⟩ < (j.1 + 1 : ℝ) :=
  tightEx1Open_def n_y n_ξ hnξ j ▸ Iff.rfl

private def prefixOnesInt (n_y : ℕ) (m : ℕ) : Fin n_y → ℤ :=
  fun i ↦ if i.1 < m then 1 else 0

private lemma prefixOnesInt_mem_binaryY {n_y : ℕ} (m : ℕ) :
    prefixOnesInt n_y m ∈ tightExBinaryY n_y := fun i ↦ by
  dsimp only [prefixOnesInt]; split_ifs <;> simp

private lemma sum_prefixOnesInt_eq {n_y m : ℕ} (hm : m ≤ n_y) :
    (∑ i : Fin n_y, (prefixOnesInt n_y m i : ℝ)) = (m : ℝ) := by
  simp only [prefixOnesInt]
  have hcast : (∑ i : Fin n_y, ((if i.1 < m then (1 : ℤ) else 0 : ℤ) : ℝ)) =
      ∑ i : Fin n_y, if i.1 < m then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hcast, Finset.sum_boole]
  have himg : Finset.univ.filter (fun i : Fin n_y ↦ i.1 < m) =
      Finset.univ.image (Fin.castLE hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private lemma sum_binaryY_eq_nat {n_y : ℕ} {y : Fin n_y → ℤ} (hy : y ∈ tightExBinaryY n_y) :
    ∃ m : ℕ, m ≤ n_y ∧ (∑ i : Fin n_y, (y i : ℝ)) = (m : ℝ) := by
  have hnonneg : ∀ i : Fin n_y, 0 ≤ y i := fun i ↦ by rcases hy i with h | h <;> omega
  have hle1 : ∀ i : Fin n_y, y i ≤ 1 := fun i ↦ by rcases hy i with h | h <;> omega
  have hsum_nonneg : 0 ≤ ∑ i : Fin n_y, y i := Finset.sum_nonneg fun i _ ↦ hnonneg i
  have hsum_le : ∑ i : Fin n_y, y i ≤ (n_y : ℤ) :=
    (Finset.sum_le_sum fun i _ ↦ hle1 i).trans_eq (by simp)
  refine ⟨(∑ i : Fin n_y, y i).toNat, by omega, ?_⟩
  have hcoe : ((∑ i : Fin n_y, y i).toNat : ℤ) = ∑ i : Fin n_y, y i :=
    Int.toNat_of_nonneg hsum_nonneg
  rw [← Int.cast_natCast, hcoe, Int.cast_sum]

private lemma exists_fin_interval_of_nonneg_le {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℝ)) :
    ∃ j : Fin n, (j.1 : ℝ) ≤ c ∧ c ≤ (j.1 : ℝ) + 1 := by
  rcases eq_or_lt_of_le hcn with htop | hlt
  · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      exact htop ▸ h1
    · have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      linarith
  · have hm_lt : Nat.floor c < n := by
      by_contra hge
      have hn_le : (n : ℝ) ≤ (Nat.floor c : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
      linarith [Nat.floor_le hc0]
    exact ⟨⟨Nat.floor c, hm_lt⟩, Nat.floor_le hc0, (Nat.lt_floor_add_one _).le⟩

private lemma eq_of_le_half_le_succ {m j : ℕ} {z : ℝ} (hz : z = (j : ℝ) + 1 / 2)
    (h1 : (m : ℝ) ≤ z) (h2 : z ≤ (m : ℝ) + 1) : m = j := by
  have hm1 : m ≤ j := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < (j : ℝ) + 1))
  have hm2 : j ≤ m := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (j : ℝ) < (m : ℝ) + 1))
  omega

/-- **Case 1 Erratum Disproof 1a (`main.tex:607`)**: the printed inequality
`-ξ_1 ≥ -∑ y_i + 1` is not equivalent to `ξ_1 ≤ ∑ y_i + 1` (witnessed by `ξ = (1, ..., 1)`,
`y = 0`). -/
theorem tightEx1_sign_typo_disproof {n_y n_ξ : ℕ} (hny : 1 ≤ n_y) (hnξ : 1 ≤ n_ξ) :
    ∃ ξ ∈ tightExBoxU n_y n_ξ, ∃ y ∈ tightExBinaryY n_y,
      ξ ⟨0, hnξ⟩ ≤ (∑ i : Fin n_y, (y i : ℝ)) + 1 ∧
        ¬ (-(ξ ⟨0, hnξ⟩) ≥ -(∑ i : Fin n_y, (y i : ℝ)) + 1) := by
  let ξ : EuclidVec n_ξ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let y : Fin n_y → ℤ := fun _ ↦ 0
  have h1 : (1 : ℝ) ≤ (n_y : ℝ) := by exact_mod_cast hny
  have hξ : ξ ∈ tightExBoxU n_y n_ξ := fun _ ↦ ⟨by norm_num, h1⟩
  refine ⟨ξ, hξ, y, (fun _ ↦ Or.inl rfl), by simp [ξ, y], by simp [ξ, y]⟩

/-- **Case 1 Erratum Disproof 1b (`main.tex:611`)**: for `n_y ≥ 2` and `2 ≤ j ≤ n_y`, the
half-open slice `tightEx1HalfOpen n_y n_ξ hnξ j` (`[j - 1, j)`) is NOT recourse-stable,
witnessed by `y` with `∑ y_i = j - 2` which is feasible at `ξ_0 = j - 1` and infeasible at
`ξ_0 = j - 1 / 2`. -/
theorem tightEx1_halfOpen_not_isRecourseStable_of_ge_two {n_y n_ξ j : ℕ}
    (hnξ : 1 ≤ n_ξ) (hj2 : 2 ≤ j) (hjy : j ≤ n_y) :
    ¬ IsRecourseStable (tightEx1Sys n_y n_ξ) (tightExBoxU n_y n_ξ)
        (fun _ ↦ tightExBinaryY n_y) 0 (tightEx1HalfOpen n_y n_ξ hnξ j) := by
  intro hstab
  let ξ₁ : EuclidVec n_ξ := WithLp.toLp 2 fun i ↦ if i.1 = 0 then ((j - 1 : ℕ) : ℝ) else 0
  let ξ₂ : EuclidVec n_ξ :=
    WithLp.toLp 2 fun i ↦ if i.1 = 0 then ((j - 1 : ℕ) : ℝ) + 1 / 2 else 0
  have hξ₁0 : ξ₁ ⟨0, hnξ⟩ = ((j - 1 : ℕ) : ℝ) := by simp [ξ₁]
  have hξ₂0 : ξ₂ ⟨0, hnξ⟩ = ((j - 1 : ℕ) : ℝ) + 1 / 2 := by simp [ξ₂]
  have hj_succ : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
  have hj_eq : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : j - 1 = j - 2 + 1)
  have hξ₁_mem : ξ₁ ∈ tightEx1HalfOpen n_y n_ξ hnξ j := by
    refine ⟨fun i ↦ ?_, by rw [hξ₁0], by rw [hξ₁0]; exact_mod_cast (by omega : j - 1 < j)⟩
    dsimp only [ξ₁]
    split_ifs
    · exact ⟨by positivity, by exact_mod_cast (by omega : j - 1 ≤ n_y)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hξ₂_mem : ξ₂ ∈ tightEx1HalfOpen n_y n_ξ hnξ j := by
    refine ⟨fun i ↦ ?_, by rw [hξ₂0]; linarith, by rw [hξ₂0]; linarith⟩
    dsimp only [ξ₂]
    split_ifs
    · have hle : ((j - 1 : ℕ) : ℝ) + 1 ≤ (n_y : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 ≤ n_y)
      exact ⟨by positivity, by linarith⟩
    · exact ⟨le_rfl, by positivity⟩
  let y : Fin n_y → ℤ := prefixOnesInt n_y (j - 2)
  have hsum_y : (∑ i : Fin n_y, (y i : ℝ)) = ((j - 2 : ℕ) : ℝ) :=
    sum_prefixOnesInt_eq (by omega)
  have hfeas₁ : (tightEx1Sys n_y n_ξ).IsFeasible 0 y ξ₁ := by
    rw [tightEx1Sys_isFeasible_iff hnξ, hsum_y, hξ₁0]
    exact ⟨by exact_mod_cast (by omega : j - 2 ≤ j - 1), hj_eq.le⟩
  have hy_all := mem_feasibleSecondStageOn_iff.mp
    (mem_feasibleSecondStageOn_of_exists_isFeasible hstab (prefixOnesInt_mem_binaryY (j - 2))
      hξ₁_mem hfeas₁)
  have hfeas₂ := hy_all.2 ξ₂ hξ₂_mem
  rw [tightEx1Sys_isFeasible_iff hnξ, hsum_y, hξ₂0] at hfeas₂
  linarith [hfeas₂.2, hj_eq]

/-- Specialized Disproof 1b (`main.tex:611`) for `D₂ = {ξ ∈ [0, n_y]^{n_ξ} | 1 ≤ ξ_0 < 2}`
when `n_y ≥ 2`. -/
theorem tightEx1_halfOpen_two_not_isRecourseStable {n_y n_ξ : ℕ}
    (hny : 2 ≤ n_y) (hnξ : 1 ≤ n_ξ) :
    ¬ IsRecourseStable (tightEx1Sys n_y n_ξ) (tightExBoxU n_y n_ξ)
        (fun _ ↦ tightExBinaryY n_y) 0 (tightEx1HalfOpen n_y n_ξ hnξ 2) :=
  tightEx1_halfOpen_not_isRecourseStable_of_ge_two hnξ le_rfl hny

/-- Repaired recourse stability (`main.tex:611`): each open slice `(j, j + 1)` (`j : Fin n_y`) is
recourse-stable for `tightEx1Sys`. -/
theorem tightEx1_open_isRecourseStable {n_y n_ξ : ℕ} (hnξ : 1 ≤ n_ξ) (j : Fin n_y) :
    IsRecourseStable (tightEx1Sys n_y n_ξ) (tightExBoxU n_y n_ξ)
      (fun _ ↦ tightExBinaryY n_y) 0 (tightEx1Open n_y n_ξ hnξ j) := by
  rw [isRecourseStable_iff]
  refine ⟨fun _ hξ ↦ hξ.1, ?_, ?_⟩
  · rintro ξ₁ ⟨h1U, h1a, h1b⟩ ξ₂ ⟨h2U, h2a, h2b⟩ a b ha hb hab
    have hcomb_lo : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := by
      intro u v c hcu hcv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa [(by linarith : b = 1)] using hcv
      · have heq : a * c + b * c = c := by linear_combination c * hab
        linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hcu ha_pos)
          (mul_le_mul_of_nonneg_left hcv.le hb)]
    have hcomb_hi : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := by
      intro u v c huc hvc
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa [(by linarith : b = 1)] using hvc
      · have heq : a * c + b * c = c := by linear_combination c * hab
        linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left huc ha_pos)
          (mul_le_mul_of_nonneg_left hvc.le hb)]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have h1 := h1U i; have h2 := h2U i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
      calc a * ξ₁ i + b * ξ₂ i ≤ a * (n_y : ℝ) + b * (n_y : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
        _ = (n_y : ℝ) := by linear_combination (n_y : ℝ) * hab
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact hcomb_lo h1a h2a
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact hcomb_hi h1b h2b
  · ext y
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨hy, ξ₀, ⟨_, h0a, h0b⟩, hfeas⟩
      refine ⟨hy, fun ξ ⟨_, hxa, hxb⟩ ↦ ?_⟩
      rw [tightEx1Sys_isFeasible_iff hnξ] at hfeas ⊢
      obtain ⟨m, _, hm⟩ := sum_binaryY_eq_nat hy
      rw [hm] at hfeas ⊢
      have hm_eq : m = j.1 := by
        have h1 : m < j.1 + 1 := by exact_mod_cast hfeas.1.trans_lt h0b
        have h2 : j.1 < m + 1 := by exact_mod_cast h0a.trans_le hfeas.2
        omega
      rw [hm_eq]
      exact ⟨hxa.le, hxb.le⟩
    · rintro ⟨hy, hall⟩
      let ξMid : EuclidVec n_ξ :=
        WithLp.toLp 2 fun i ↦ if i.1 = 0 then (j.1 : ℝ) + 1 / 2 else 0
      have hξMid : ξMid ∈ tightEx1Open n_y n_ξ hnξ j := by
        refine ⟨fun i ↦ ?_, by simp [ξMid], by simp [ξMid]; norm_num⟩
        dsimp only [ξMid]
        split_ifs
        · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (n_y : ℝ) := by exact_mod_cast j.2
          push_cast at hle; exact ⟨by positivity, by linarith⟩
        · exact ⟨le_rfl, by positivity⟩
      exact ⟨hy, ξMid, hξMid, hall ξMid hξMid⟩

/-- Closure cover for Tightness Example 1: the closures of the `n_y` open recourse-stable slices
cover `[0, n_y]^{n_ξ}`. -/
theorem tightEx1_boxU_subset_iUnion_closure_open {n_y n_ξ : ℕ}
    (hny : 1 ≤ n_y) (hnξ : 1 ≤ n_ξ) :
    tightExBoxU n_y n_ξ ⊆ ⋃ j : Fin n_y, closure (tightEx1Open n_y n_ξ hnξ j) := by
  intro ξ hξU
  obtain ⟨j, hja, hjb⟩ := exists_fin_interval_of_nonneg_le hny
    (hξU ⟨0, hnξ⟩).1 (hξU ⟨0, hnξ⟩).2
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  let ξMid : EuclidVec n_ξ :=
    WithLp.toLp 2 fun i ↦ if i.1 = 0 then (j.1 : ℝ) + 1 / 2 else ξ i
  let seq : ℕ → EuclidVec n_ξ :=
    fun t ↦ (1 - 1 / ((t + 2 : ℕ) : ℝ)) • ξ + (1 / ((t + 2 : ℕ) : ℝ)) • ξMid
  have hmem : ∀ t : ℕ, seq t ∈ tightEx1Open n_y n_ξ hnξ j := by
    intro t
    let δ : ℝ := 1 / ((t + 2 : ℕ) : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr
      ((div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < t + 2)))
    have hcoord0 : (seq t) ⟨0, hnξ⟩ = (1 - δ) * ξ ⟨0, hnξ⟩ + δ * ((j.1 : ℝ) + 1 / 2) := by
      simp [seq, δ, ξMid]
    have hlo : (j.1 : ℝ) < (seq t) ⟨0, hnξ⟩ := by
      rw [hcoord0]
      have : (j.1 : ℝ) = (1 - δ) * (j.1 : ℝ) + δ * (j.1 : ℝ) := by ring
      nlinarith
    have hhi : (seq t) ⟨0, hnξ⟩ < (j.1 : ℝ) + 1 := by
      rw [hcoord0]
      have : (j.1 : ℝ) + 1 = (1 - δ) * ((j.1 : ℝ) + 1) + δ * ((j.1 : ℝ) + 1) := by ring
      nlinarith
    refine ⟨fun i ↦ ?_, hlo, hhi⟩
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hnξ⟩ := Fin.ext hi
      rw [hi0]
      exact ⟨le_trans (by positivity) hlo.le,
        hhi.le.trans (by exact_mod_cast (j.2 : j.1 + 1 ≤ n_y))⟩
    · have hci : (seq t) i = ξ i := by
        simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ξMid, hi, ↓reduceIte]
        ring
      exact hci ▸ hξU i
  have htend : Tendsto seq atTop (𝓝 ξ) := by
    have hδ_tend : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h1_tend : Tendsto (fun t : ℕ ↦ (1 : ℝ) - 1 / ((t + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hδ_tend
    simpa [seq] using (h1_tend.smul_const ξ).add (hδ_tend.smul_const ξMid)
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- In Tightness Example 1, the `(2RO-C)` inner value equals `0`. -/
theorem tightEx1_twoStage_eq_zero {n_y n_ξ : ℕ} (hny : 1 ≤ n_y) (hnξ : 1 ≤ n_ξ) :
    twoStageConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
      (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) = 0 := by
  have hle : twoStageConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
      (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) ≤ 0 := by
    rw [twoStageConstrInnerVal_def]
    refine iSup₂_le fun ξ hξU ↦ ?_
    obtain ⟨j, hja, hjb⟩ := exists_fin_interval_of_nonneg_le hny
      (hξU ⟨0, hnξ⟩).1 (hξU ⟨0, hnξ⟩).2
    refine iInf₂_le_of_le (prefixOnesInt n_y j.1) (prefixOnesInt_mem_binaryY j.1) ?_
    have hfeas : (tightEx1Sys n_y n_ξ).IsFeasible 0 (prefixOnesInt n_y j.1) ξ := by
      rw [tightEx1Sys_isFeasible_iff hnξ, sum_prefixOnesInt_eq (le_of_lt j.2)]
      exact ⟨hja, hjb⟩
    rw [constrObj_of_isFeasible hfeas]
    simp
  have hge : (0 : EReal) ≤ twoStageConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
      (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) := by
    rw [twoStageConstrInnerVal_def]
    refine le_iSup₂_of_le (0 : EuclidVec n_ξ)
      (fun _ ↦ ⟨le_rfl, by positivity⟩) (le_iInf₂ fun y _ ↦ ?_)
    by_cases hfeas : (tightEx1Sys n_y n_ξ).IsFeasible 0 y 0
    · rw [constrObj_of_isFeasible hfeas]; simp
    · rw [constrObj_of_not_isFeasible hfeas]; exact le_top
  exact le_antisymm hle hge

/-- **Case 1 Erratum Disproof 1c (`main.tex:618`)**: `k = n_y` policies already achieve optimal
value `0` in Tightness Example 1 (refuting the claim `k^* = n_y + 1`). -/
theorem tightEx1_kAdapt_ny_eq_zero {n_y n_ξ : ℕ} (hny : 1 ≤ n_y) (hnξ : 1 ≤ n_ξ) :
    kAdaptConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
      (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) n_y = 0 := by
  refine le_antisymm ?_ ?_
  · rw [kAdaptConstrInnerVal_def]
    let yBar : Fin n_y → (Fin n_y → ℤ) := fun j ↦ prefixOnesInt n_y j.1
    refine iInf₂_le_of_le yBar (fun j ↦ prefixOnesInt_mem_binaryY j.1) (iSup₂_le fun ξ hξU ↦ ?_)
    obtain ⟨j, hja, hjb⟩ := exists_fin_interval_of_nonneg_le hny
      (hξU ⟨0, hnξ⟩).1 (hξU ⟨0, hnξ⟩).2
    refine iInf_le_of_le j ?_
    have hfeas : (tightEx1Sys n_y n_ξ).IsFeasible 0 (yBar j) ξ := by
      rw [tightEx1Sys_isFeasible_iff hnξ, sum_prefixOnesInt_eq (le_of_lt j.2)]
      exact ⟨hja, hjb⟩
    rw [constrObj_of_isFeasible hfeas]
    simp
  · rw [← tightEx1_twoStage_eq_zero hny hnξ]
    exact twoStageConstrInnerVal_le_kAdaptConstrInnerVal _ _ _ n_y

/-- Lower bound for Tightness Example 1 (`main.tex:617-618`): any `k < n_y` policies leave at
least one midpoint scenario `ξ_0 = j + 1 / 2` uncovered, forcing inner value `⊤`. -/
theorem tightEx1_kAdapt_lt_ny_eq_top {n_y n_ξ k : ℕ}
    (hnξ : 1 ≤ n_ξ) (hk : k < n_y) :
    kAdaptConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
      (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) k = ⊤ := by
  refine kAdaptConstrInnerVal_eq_top_of_not_isKAdaptConstrFeasible
    (Yset := fun _ ↦ tightExBinaryY n_y) _ ?_
  rw [isKAdaptConstrFeasible_iff]
  rintro ⟨y, hy_mem, hcov⟩
  choose idx hidx using fun i : Fin k ↦ sum_binaryY_eq_nat (hy_mem i)
  have himg_lt : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin n_y)).card :=
    Finset.card_image_le.trans_lt (by simpa [Finset.card_fin] using hk)
  obtain ⟨j, hj⟩ : ∃ j : Fin n_y, j.1 ∉ Finset.univ.image idx := by
    by_contra hnot
    push Not at hnot
    have hsub : Finset.univ.image (Fin.val : Fin n_y → ℕ) ⊆ Finset.univ.image idx := by
      intro m hm
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact hnot j
    have hcard := (Finset.card_le_card hsub).trans_lt himg_lt
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
    exact lt_irrefl _ hcard
  let ξMid : EuclidVec n_ξ :=
    WithLp.toLp 2 fun a ↦ if a.1 = 0 then (j.1 : ℝ) + 1 / 2 else 0
  have hξMid : ξMid ∈ tightExBoxU n_y n_ξ := fun a ↦ by
    dsimp only [ξMid]
    split_ifs
    · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (n_y : ℝ) := by exact_mod_cast j.2
      push_cast at hle; exact ⟨by positivity, by linarith⟩
    · exact ⟨le_rfl, by positivity⟩
  obtain ⟨i₀, hi₀_feas⟩ := hcov ξMid hξMid
  rw [tightEx1Sys_isFeasible_iff hnξ, (hidx i₀).2] at hi₀_feas
  have h_eq := eq_of_le_half_le_succ (by simp [ξMid] : ξMid ⟨0, hnξ⟩ = (j.1 : ℝ) + 1 / 2)
    hi₀_feas.1 hi₀_feas.2
  exact hj (h_eq ▸ Finset.mem_image_of_mem idx (Finset.mem_univ i₀))

/-- **Sharp threshold repair for Tightness Example 1 (`main.tex:592-619`)**:
`k = n_y` policies are necessary and sufficient for optimal value `0` (`k^* = n_y`). -/
theorem tightEx1_sharp_threshold {n_y n_ξ k : ℕ} (hny : 1 ≤ n_y) (hnξ : 1 ≤ n_ξ) :
    kAdaptConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
      (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) k = 0 ↔ n_y ≤ k := by
  constructor
  · intro hzero
    by_contra hlt
    have htop := tightEx1_kAdapt_lt_ny_eq_top hnξ (Nat.lt_of_not_le hlt)
    rw [htop] at hzero
    exact EReal.top_ne_zero hzero
  · intro hk
    refine le_antisymm ?_ ?_
    · calc kAdaptConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
            (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) k
          ≤ kAdaptConstrInnerVal (tightExBoxU n_y n_ξ) (tightExBinaryY n_y)
              (constrObj (fun _ _ _ ↦ (0 : ℝ)) (tightEx1Sys n_y n_ξ) 0) n_y :=
            kAdaptConstrInnerVal_le_of_le _ _ _ hny hk
        _ = 0 := tightEx1_kAdapt_ny_eq_zero hny hnξ
    · rw [← tightEx1_twoStage_eq_zero hny hnξ]
      exact twoStageConstrInnerVal_le_kAdaptConstrInnerVal _ _ _ k

end TightnessExample1

/-! ### 2. Tightness Example 2 (`main.tex:620-631`, Case 1 Erratum) -/

section TightnessExample2

/-- Repaired uncertainty set `U' = {ξ ∈ [0, n_y]^{n_ξ} | ∑_{1 ≤ i} ξ_i = 1}` for Tightness
Example 2 (`main.tex:621` omits the `^{n_ξ}` exponent on `[0, n_y]`). -/
def tightEx2U (n_y n_ξ : ℕ) : Set (EuclidVec n_ξ) :=
  {ξ ∈ tightExBoxU n_y n_ξ | ∑ i ∈ Finset.univ.filter (fun i : Fin n_ξ ↦ 1 ≤ i.1), ξ i = 1}

lemma tightEx2U_def (n_y n_ξ : ℕ) :
    tightEx2U n_y n_ξ =
      {ξ ∈ tightExBoxU n_y n_ξ |
        ∑ i ∈ Finset.univ.filter (fun i : Fin n_ξ ↦ 1 ≤ i.1), ξ i = 1} := by
  simp only [tightEx2U]

@[simp]
lemma mem_tightEx2U_iff {n_y n_ξ : ℕ} {ξ : EuclidVec n_ξ} :
    ξ ∈ tightEx2U n_y n_ξ ↔
      ξ ∈ tightExBoxU n_y n_ξ ∧
        ∑ i ∈ Finset.univ.filter (fun i : Fin n_ξ ↦ 1 ≤ i.1), ξ i = 1 :=
  tightEx2U_def n_y n_ξ ▸ Iff.rfl

/-- Second-stage decision set
`Y' = {(y, z) ∈ {0, 1}^{n_y} × {0, 1}^{n_ξ - 1} | ∑ z_j = 1}` embedded in
`Fin (n_y + (n_ξ - 1)) → ℤ`. -/
def tightEx2Y (n_y n_ξ : ℕ) : Set (Fin (n_y + (n_ξ - 1)) → ℤ) :=
  {yz : Fin (n_y + (n_ξ - 1)) → ℤ |
    (∀ k, yz k = 0 ∨ yz k = 1) ∧ ∑ j : Fin (n_ξ - 1), yz (Fin.natAdd n_y j) = 1}

lemma tightEx2Y_def (n_y n_ξ : ℕ) :
    tightEx2Y n_y n_ξ =
      {yz : Fin (n_y + (n_ξ - 1)) → ℤ |
        (∀ k, yz k = 0 ∨ yz k = 1) ∧ ∑ j : Fin (n_ξ - 1), yz (Fin.natAdd n_y j) = 1} := by
  simp only [tightEx2Y]

@[simp]
lemma mem_tightEx2Y_iff {n_y n_ξ : ℕ} {yz : Fin (n_y + (n_ξ - 1)) → ℤ} :
    yz ∈ tightEx2Y n_y n_ξ ↔
      (∀ k, yz k = 0 ∨ yz k = 1) ∧ ∑ j : Fin (n_ξ - 1), yz (Fin.natAdd n_y j) = 1 :=
  tightEx2Y_def n_y n_ξ ▸ Iff.rfl

/-- Fixed-recourse constraint system for Tightness Example 2 (`main.tex:625-628`), encoding
`∑_{i < n_y} y_i ≤ ξ_0 ≤ ∑_{i < n_y} y_i + 1`. -/
noncomputable def tightEx2Sys (n_y n_ξ : ℕ) :
    AffineConstrSystem 0 (n_y + (n_ξ - 1)) n_ξ 2 where
  A0 := 0
  Ai := 0
  B0 := Matrix.of fun l k ↦ if k.1 < n_y then (if l = 0 then (-1 : ℝ) else 1) else 0
  Bi := 0
  h0 := fun l ↦ if l = 0 then (0 : ℝ) else -1
  Hi := Matrix.of fun l j ↦ if j.1 = 0 then (if l = 0 then (-1 : ℝ) else 1) else 0

lemma tightEx2Sys_def (n_y n_ξ : ℕ) :
    tightEx2Sys n_y n_ξ = {
      A0 := 0
      Ai := 0
      B0 := Matrix.of fun l k ↦ if k.1 < n_y then (if l = 0 then (-1 : ℝ) else 1) else 0
      Bi := 0
      h0 := fun l ↦ if l = 0 then (0 : ℝ) else -1
      Hi := Matrix.of fun l j ↦ if j.1 = 0 then (if l = 0 then (-1 : ℝ) else 1) else 0
    } := by
  simp only [tightEx2Sys]

/-- `tightEx2Sys` has fixed recourse (`Bi = 0`). -/
theorem tightEx2Sys_isFixedRecourse (n_y n_ξ : ℕ) :
    (tightEx2Sys n_y n_ξ).IsFixedRecourse := by
  rw [AffineConstrSystem.isFixedRecourse_iff]
  intro i
  simp [tightEx2Sys_def]

/-- Exact feasibility characterization for `tightEx2Sys`:
`sys.IsFeasible x yz ξ ↔ ∑ y_i ≤ ξ_0 ∧ ξ_0 ≤ ∑ y_i + 1`. -/
theorem tightEx2Sys_isFeasible_iff {n_y n_ξ : ℕ} (hnξ : 2 ≤ n_ξ)
    (x : EuclidVec 0) (yz : Fin (n_y + (n_ξ - 1)) → ℤ) (ξ : EuclidVec n_ξ) :
    (tightEx2Sys n_y n_ξ).IsFeasible x yz ξ ↔
      (∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ)) ≤ ξ ⟨0, by omega⟩ ∧
        ξ ⟨0, by omega⟩ ≤ (∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ)) + 1 := by
  rw [AffineConstrSystem.isFeasible_iff]
  have hA : ∀ l : Fin 2, ((tightEx2Sys n_y n_ξ).evalA ξ *ᵥ x.ofLp) l = 0 := fun l ↦ by
    simp [AffineConstrSystem.evalA_def, tightEx2Sys_def]
  have hB0 : (tightEx2Sys n_y n_ξ).evalB ξ = (tightEx2Sys n_y n_ξ).B0 :=
    AffineConstrSystem.evalB_eq_B0_of_isFixedRecourse (tightEx2Sys_isFixedRecourse n_y n_ξ) ξ
  have hB : ∀ l : Fin 2,
      ((tightEx2Sys n_y n_ξ).evalB ξ *ᵥ (intToEuclid yz).ofLp) l =
        if l = 0 then -(∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ))
        else ∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ) := by
    intro l
    rw [hB0]
    simp only [Matrix.mulVec, dotProduct, tightEx2Sys_def, Matrix.of_apply, intToEuclid_apply,
      Fin.sum_univ_add]
    have hfst : (∑ i : Fin n_y,
        (if (Fin.castAdd (n_ξ - 1) i).1 < n_y then (if l = 0 then (-1 : ℝ) else 1) else 0) *
          (yz (Fin.castAdd (n_ξ - 1) i) : ℝ)) =
        if l = 0 then -(∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ))
        else ∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ) := by
      have hcon : (∑ i : Fin n_y,
          (if (Fin.castAdd (n_ξ - 1) i).1 < n_y then (if l = 0 then (-1 : ℝ) else 1) else 0) *
            (yz (Fin.castAdd (n_ξ - 1) i) : ℝ)) =
          ∑ i : Fin n_y, (if l = 0 then (-1 : ℝ) else 1) * (yz (Fin.castAdd (n_ξ - 1) i) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      rw [hcon]
      split_ifs <;> simp [Finset.sum_neg_distrib]
    have hsnd : (∑ j : Fin (n_ξ - 1),
        (if (Fin.natAdd n_y j).1 < n_y then (if l = 0 then (-1 : ℝ) else 1) else 0) *
          (yz (Fin.natAdd n_y j) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hfst, hsnd, add_zero]
  have hH : ∀ l : Fin 2, (tightEx2Sys n_y n_ξ).evalH ξ l =
      if l = 0 then -ξ ⟨0, by omega⟩ else -1 + ξ ⟨0, by omega⟩ := by
    intro l
    rw [AffineConstrSystem.evalH_def]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, tightEx2Sys_def, Matrix.of_apply]
    have hsum : (∑ j : Fin n_ξ,
        (if j.1 = 0 then (if l = 0 then (-1 : ℝ) else 1) else 0) * ξ.ofLp j) =
        (if l = 0 then (-1 : ℝ) else 1) * ξ ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    split_ifs <;> ring
  rw [Fin.forall_fin_two]
  simp only [hA, hB, hH, zero_add, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Objective function `g(x, (y, z), ξ) = ∑_{j=0}^{n_ξ - 2} ξ_{j+1} * z_j` for Tightness
Example 2 (`main.tex:625`). -/
noncomputable def tightEx2Obj (n_y n_ξ : ℕ) :
    EuclidVec 0 → (Fin (n_y + (n_ξ - 1)) → ℤ) → EuclidVec n_ξ → ℝ :=
  fun _ yz ξ ↦ ∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩ * (yz (Fin.natAdd n_y j) : ℝ)

lemma tightEx2Obj_def (n_y n_ξ : ℕ) :
    tightEx2Obj n_y n_ξ =
      fun _ yz ξ ↦ ∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩ * (yz (Fin.natAdd n_y j) : ℝ) := by
  funext x yz ξ
  simp only [tightEx2Obj]

private lemma sum_tail_eq_sum_succ {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (ξ : EuclidVec n_ξ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n_ξ ↦ 1 ≤ i.1), ξ i) =
      ∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩ := by
  refine Finset.sum_nbij'
    (fun i ↦ if h : 1 ≤ i.1 then ⟨i.1 - 1, by omega⟩ else ⟨0, by omega⟩)
    (fun j ↦ ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    ext; simp only [hi, ↓reduceDIte]; omega
  · intro j _; ext; simp
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact congrArg (fun k ↦ ξ k) (Fin.ext (by simp only [hi, ↓reduceDIte]; omega))

private lemma tightEx2Obj_eq_of_coord {n_y n_ξ : ℕ} {yz : Fin (n_y + (n_ξ - 1)) → ℤ}
    {q : Fin (n_ξ - 1)}
    (hq : ∀ j : Fin (n_ξ - 1), yz (Fin.natAdd n_y j) = if j = q then 1 else 0)
    (ξ : EuclidVec n_ξ) :
    tightEx2Obj n_y n_ξ 0 yz ξ = ξ ⟨q.1 + 1, by omega⟩ := by
  simp only [tightEx2Obj_def]
  simp_rw [hq]
  rw [Finset.sum_eq_single q]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ q) hmem

private def tightEx2Pair (n_y n_ξ m : ℕ) (q : Fin (n_ξ - 1)) :
    Fin (n_y + (n_ξ - 1)) → ℤ :=
  fun k ↦ if k.1 < n_y then (if k.1 < m then 1 else 0) else (if k.1 - n_y = q.1 then 1 else 0)

private lemma tightEx2Pair_castAdd {n_y n_ξ m : ℕ} (q : Fin (n_ξ - 1)) (i : Fin n_y) :
    tightEx2Pair n_y n_ξ m q (Fin.castAdd (n_ξ - 1) i) = if i.1 < m then 1 else 0 := by
  simp [tightEx2Pair, i.2]

private lemma tightEx2Pair_natAdd {n_y n_ξ m : ℕ} (q : Fin (n_ξ - 1)) (j : Fin (n_ξ - 1)) :
    tightEx2Pair n_y n_ξ m q (Fin.natAdd n_y j) = if j = q then 1 else 0 := by
  have hge : ¬ (Fin.natAdd n_y j).1 < n_y := by simp
  have hsub : (Fin.natAdd n_y j).1 - n_y = j.1 := by simp
  simp only [tightEx2Pair, hge, ↓reduceIte, hsub, Fin.ext_iff]

private lemma tightEx2Pair_mem_Y {n_y n_ξ m : ℕ} (q : Fin (n_ξ - 1)) :
    tightEx2Pair n_y n_ξ m q ∈ tightEx2Y n_y n_ξ := by
  refine ⟨fun k ↦ ?_, by simp_rw [tightEx2Pair_natAdd]; simp⟩
  dsimp only [tightEx2Pair]; split_ifs <;> simp

private lemma tightEx2Pair_sum_y {n_y n_ξ m : ℕ} (hm : m ≤ n_y) (q : Fin (n_ξ - 1)) :
    (∑ i : Fin n_y, (tightEx2Pair n_y n_ξ m q (Fin.castAdd (n_ξ - 1) i) : ℝ)) = (m : ℝ) := by
  simp_rw [tightEx2Pair_castAdd]
  have hcast : (∑ i : Fin n_y, ((if i.1 < m then (1 : ℤ) else 0 : ℤ) : ℝ)) =
      ∑ i : Fin n_y, if i.1 < m then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hcast, Finset.sum_boole]
  have himg : Finset.univ.filter (fun i : Fin n_y ↦ i.1 < m) =
      Finset.univ.image (Fin.castLE hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private lemma tightEx2Y_decompose {n_y n_ξ : ℕ} {yz : Fin (n_y + (n_ξ - 1)) → ℤ}
    (hyz : yz ∈ tightEx2Y n_y n_ξ) :
    (∃ m : ℕ, m ≤ n_y ∧
      (∑ i : Fin n_y, (yz (Fin.castAdd (n_ξ - 1) i) : ℝ)) = (m : ℝ)) ∧
      (∃ q : Fin (n_ξ - 1), ∀ j : Fin (n_ξ - 1),
        yz (Fin.natAdd n_y j) = if j = q then 1 else 0) := by
  refine ⟨sum_binaryY_eq_nat (fun i ↦ hyz.1 (Fin.castAdd (n_ξ - 1) i)), ?_⟩
  have hz_bin : ∀ j : Fin (n_ξ - 1), yz (Fin.natAdd n_y j) = 0 ∨ yz (Fin.natAdd n_y j) = 1 :=
    fun j ↦ hyz.1 (Fin.natAdd n_y j)
  have hz_nonneg : ∀ j ∈ Finset.univ, 0 ≤ yz (Fin.natAdd n_y j) := fun j _ ↦ by
    rcases hz_bin j with h | h <;> omega
  have hpos : ∃ q : Fin (n_ξ - 1), yz (Fin.natAdd n_y q) = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ j, yz (Fin.natAdd n_y j) = 0 := fun j ↦ (hz_bin j).resolve_right (h j)
    have hsum := hyz.2
    simp [h0] at hsum
  obtain ⟨q, hq⟩ := hpos
  refine ⟨q, fun j ↦ ?_⟩
  by_cases hj : j = q
  · simp [hj, hq]
  · simp only [hj, ↓reduceIte]
    have hle := Finset.single_le_sum (fun k hk ↦ hz_nonneg k (Finset.erase_subset _ _ hk))
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have heq := Finset.add_sum_erase Finset.univ (fun k : Fin (n_ξ - 1) ↦ yz (Fin.natAdd n_y k))
      (Finset.mem_univ q)
    have hsum := hyz.2
    rcases hz_bin j with hj0 | hj1 <;> omega

private lemma exists_coord_le_one_div {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) {ξ : EuclidVec n_ξ}
    (hsum : ∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩ = 1) :
    ∃ q : Fin (n_ξ - 1), ξ ⟨q.1 + 1, by omega⟩ ≤ 1 / ((n_ξ - 1 : ℕ) : ℝ) := by
  have hn1_pos : (0 : ℝ) < ((n_ξ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n_ξ - 1)
  by_contra hgt
  push Not at hgt
  have hne : (Finset.univ : Finset (Fin (n_ξ - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_gt : (1 : ℝ) < ∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩ := by
    calc (1 : ℝ) = ∑ _j : Fin (n_ξ - 1), 1 / ((n_ξ - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hn1_pos.ne']
      _ < ∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩ :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hgt j
  linarith

/-- In Tightness Example 2 (`n_y ≥ 1`, `n_ξ ≥ 3`), the `(2RO-C)` inner value equals
`1 / (n_ξ - 1)`. -/
theorem tightEx2_twoStage_eq {n_y n_ξ : ℕ} (hny : 1 ≤ n_y) (hnξ : 3 ≤ n_ξ) :
    twoStageConstrInnerVal (tightEx2U n_y n_ξ) (tightEx2Y n_y n_ξ)
      (constrObj (tightEx2Obj n_y n_ξ) (tightEx2Sys n_y n_ξ) 0) =
        ((1 / ((n_ξ - 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  have hn1_pos : (0 : ℝ) < ((n_ξ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n_ξ - 1)
  have hn1_ge_one : (1 : ℝ) ≤ ((n_ξ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n_ξ - 1)
  have hny1 : (1 : ℝ) ≤ (n_y : ℝ) := by exact_mod_cast hny
  have hge : ((1 / ((n_ξ - 1 : ℕ) : ℝ) : ℝ) : EReal) ≤
      twoStageConstrInnerVal (tightEx2U n_y n_ξ) (tightEx2Y n_y n_ξ)
        (constrObj (tightEx2Obj n_y n_ξ) (tightEx2Sys n_y n_ξ) 0) := by
    let ξ₀ : EuclidVec n_ξ :=
      WithLp.toLp 2 fun i ↦ if i.1 = 0 then (1 / 2 : ℝ) else 1 / ((n_ξ - 1 : ℕ) : ℝ)
    have hξ₀ : ξ₀ ∈ tightEx2U n_y n_ξ := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [ξ₀]
        split_ifs
        · exact ⟨by norm_num, by linarith⟩
        · exact ⟨by positivity, (div_le_one_of_le₀ hn1_ge_one hn1_pos.le).trans hny1⟩
      · rw [sum_tail_eq_sum_succ (by omega : 2 ≤ n_ξ)]
        have hcon : (∑ j : Fin (n_ξ - 1), ξ₀ ⟨j.1 + 1, by omega⟩) =
            ∑ _j : Fin (n_ξ - 1), 1 / ((n_ξ - 1 : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [ξ₀]
        rw [hcon, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hn1_pos.ne']
    rw [twoStageConstrInnerVal_def]
    refine le_iSup₂_of_le ξ₀ hξ₀ (le_iInf₂ fun yz hyz ↦ ?_)
    by_cases hfeas : (tightEx2Sys n_y n_ξ).IsFeasible 0 yz ξ₀
    · rw [constrObj_of_isFeasible hfeas, EReal.coe_le_coe_iff]
      obtain ⟨_, q, hq⟩ := tightEx2Y_decompose hyz
      rw [tightEx2Obj_eq_of_coord hq ξ₀]
      simp [ξ₀]
    · rw [constrObj_of_not_isFeasible hfeas]; exact le_top
  have hle : twoStageConstrInnerVal (tightEx2U n_y n_ξ) (tightEx2Y n_y n_ξ)
      (constrObj (tightEx2Obj n_y n_ξ) (tightEx2Sys n_y n_ξ) 0) ≤
        ((1 / ((n_ξ - 1 : ℕ) : ℝ) : ℝ) : EReal) := by
    rw [twoStageConstrInnerVal_def]
    refine iSup₂_le fun ξ ⟨hξBox, hξSum⟩ ↦ ?_
    obtain ⟨p, hpa, hpb⟩ := exists_fin_interval_of_nonneg_le hny
      (hξBox ⟨0, by omega⟩).1 (hξBox ⟨0, by omega⟩).2
    rw [sum_tail_eq_sum_succ (by omega : 2 ≤ n_ξ)] at hξSum
    obtain ⟨q, hq_le⟩ := exists_coord_le_one_div (by omega : 2 ≤ n_ξ) hξSum
    let yz := tightEx2Pair n_y n_ξ p.1 q
    refine iInf₂_le_of_le yz (tightEx2Pair_mem_Y q) ?_
    have hfeas : (tightEx2Sys n_y n_ξ).IsFeasible 0 yz ξ := by
      rw [tightEx2Sys_isFeasible_iff (by omega), tightEx2Pair_sum_y (le_of_lt p.2)]
      exact ⟨hpa, hpb⟩
    rw [constrObj_of_isFeasible hfeas, tightEx2Obj_eq_of_coord (tightEx2Pair_natAdd q) ξ,
      EReal.coe_le_coe_iff]
    exact hq_le
  exact le_antisymm hle hge

/-- In Tightness Example 2 (`n_y ≥ 1`, `n_ξ ≥ 3`), `k = n_y * (n_ξ - 1)` policies achieve the
`(2RO-C)` value `1 / (n_ξ - 1)`. -/
theorem tightEx2_kAdapt_mul_eq {n_y n_ξ : ℕ} (hny : 1 ≤ n_y) (hnξ : 3 ≤ n_ξ) :
    kAdaptConstrInnerVal (tightEx2U n_y n_ξ) (tightEx2Y n_y n_ξ)
      (constrObj (tightEx2Obj n_y n_ξ) (tightEx2Sys n_y n_ξ) 0)
      (n_y * (n_ξ - 1)) = ((1 / ((n_ξ - 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [kAdaptConstrInnerVal_def]
    let yzBar : Fin (n_y * (n_ξ - 1)) → (Fin (n_y + (n_ξ - 1)) → ℤ) := fun idx ↦
      tightEx2Pair n_y n_ξ (finProdFinEquiv.symm idx).1.1 (finProdFinEquiv.symm idx).2
    refine iInf₂_le_of_le yzBar (fun idx ↦ tightEx2Pair_mem_Y _)
      (iSup₂_le fun ξ ⟨hξBox, hξSum⟩ ↦ ?_)
    obtain ⟨p, hpa, hpb⟩ := exists_fin_interval_of_nonneg_le hny
      (hξBox ⟨0, by omega⟩).1 (hξBox ⟨0, by omega⟩).2
    rw [sum_tail_eq_sum_succ (by omega : 2 ≤ n_ξ)] at hξSum
    obtain ⟨q, hq_le⟩ := exists_coord_le_one_div (by omega : 2 ≤ n_ξ) hξSum
    let idx := finProdFinEquiv (p, q)
    refine iInf_le_of_le idx ?_
    have hyz_eq : yzBar idx = tightEx2Pair n_y n_ξ p.1 q := by
      dsimp only [yzBar, idx]; rw [Equiv.symm_apply_apply]
    rw [hyz_eq]
    have hfeas : (tightEx2Sys n_y n_ξ).IsFeasible 0 (tightEx2Pair n_y n_ξ p.1 q) ξ := by
      rw [tightEx2Sys_isFeasible_iff (by omega), tightEx2Pair_sum_y (le_of_lt p.2)]
      exact ⟨hpa, hpb⟩
    rw [constrObj_of_isFeasible hfeas, tightEx2Obj_eq_of_coord (tightEx2Pair_natAdd q) ξ,
      EReal.coe_le_coe_iff]
    exact hq_le
  · rw [← tightEx2_twoStage_eq hny hnξ]
    exact twoStageConstrInnerVal_le_kAdaptConstrInnerVal _ _ _ (n_y * (n_ξ - 1))

/-- Lower bound for Tightness Example 2 (`n_y ≥ 1`, `n_ξ ≥ 3`): any `k < n_y * (n_ξ - 1)`
policies yield a strictly worse inner value `> 1 / (n_ξ - 1)`. -/
theorem tightEx2_kAdapt_lt_mul_gt {n_y n_ξ k : ℕ} (hny : 1 ≤ n_y) (hnξ : 3 ≤ n_ξ)
    (hk : k < n_y * (n_ξ - 1)) :
    ((1 / ((n_ξ - 1 : ℕ) : ℝ) : ℝ) : EReal) <
      kAdaptConstrInnerVal (tightEx2U n_y n_ξ) (tightEx2Y n_y n_ξ)
        (constrObj (tightEx2Obj n_y n_ξ) (tightEx2Sys n_y n_ξ) 0) k := by
  have hn2_pos : (0 : ℝ) < ((n_ξ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n_ξ - 2)
  have hstrict : ((1 / ((n_ξ - 1 : ℕ) : ℝ) : ℝ) : EReal) <
      ((1 / ((n_ξ - 2 : ℕ) : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    exact one_div_lt_one_div_of_lt hn2_pos (by exact_mod_cast (by omega : n_ξ - 2 < n_ξ - 1))
  refine lt_of_lt_of_le hstrict ?_
  rw [kAdaptConstrInnerVal_def]
  refine le_iInf₂ fun yz hyz ↦ ?_
  choose m hm using fun i : Fin k ↦ (tightEx2Y_decompose (hyz i)).1
  choose q hq using fun i : Fin k ↦ (tightEx2Y_decompose (hyz i)).2
  let S : Fin n_y → Finset (Fin k) := fun p ↦ Finset.univ.filter fun i : Fin k ↦ m i = p.1
  have hdisj : (Set.univ : Set (Fin n_y)).PairwiseDisjoint S := by
    intro p₁ _ p₂ _ hp
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hp (Fin.ext (hi₁.symm.trans hi₂))
  have hsum_le : ∑ p : Fin n_y, (S p).card ≤ k := by
    have hcard_union : (Finset.univ.biUnion S).card = ∑ p : Fin n_y, (S p).card :=
      Finset.card_biUnion fun p₁ _ p₂ _ hp ↦ hdisj (Set.mem_univ p₁) (Set.mem_univ p₂) hp
    rw [← hcard_union]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin k)
  have hsum_lt : ∑ p : Fin n_y, (S p).card < ∑ _p : Fin n_y, (n_ξ - 1) := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    exact lt_of_le_of_lt hsum_le hk
  obtain ⟨p₀, -, hp₀_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  let Q : Finset (Fin (n_ξ - 1)) := (S p₀).image q
  have hQ_le : Q.card ≤ n_ξ - 2 := by
    have h1 : Q.card ≤ (S p₀).card := Finset.card_image_le
    omega
  by_cases hQ_ne : Q.Nonempty
  · have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ_ne.card_pos
    have hQ_ge_one : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ_ne.card_pos
    let ξ : EuclidVec n_ξ := WithLp.toLp 2 fun a ↦
      if a.1 = 0 then (p₀.1 : ℝ) + 1 / 2
      else if h : 1 ≤ a.1 then (if (⟨a.1 - 1, by omega⟩ : Fin (n_ξ - 1)) ∈ Q
        then 1 / (Q.card : ℝ) else 0)
      else 0
    have hξ : ξ ∈ tightEx2U n_y n_ξ := by
      refine ⟨fun a ↦ ?_, ?_⟩
      · dsimp only [ξ]
        split_ifs
        · have hle : ((p₀.1 + 1 : ℕ) : ℝ) ≤ (n_y : ℝ) := by exact_mod_cast p₀.2
          push_cast at hle; exact ⟨by positivity, by linarith⟩
        · have hle1 : 1 / (Q.card : ℝ) ≤ 1 := div_le_one_of_le₀ hQ_ge_one hQ_pos.le
          exact ⟨by positivity, hle1.trans (by exact_mod_cast hny)⟩
        · exact ⟨le_rfl, by positivity⟩
        · exact ⟨le_rfl, by positivity⟩
      · rw [sum_tail_eq_sum_succ (by omega : 2 ≤ n_ξ)]
        have hcon : (∑ j : Fin (n_ξ - 1), ξ ⟨j.1 + 1, by omega⟩) =
            ∑ j : Fin (n_ξ - 1), if j ∈ Q then 1 / (Q.card : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [ξ]
        rw [hcon, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel hQ_pos.ne']
    refine le_iSup₂_of_le ξ hξ (le_iInf fun i ↦ ?_)
    by_cases hfeas : (tightEx2Sys n_y n_ξ).IsFeasible 0 (yz i) ξ
    · have hi_m : m i = p₀.1 := by
        rw [tightEx2Sys_isFeasible_iff (by omega), (hm i).2] at hfeas
        exact eq_of_le_half_le_succ (by simp [ξ] : ξ ⟨0, by omega⟩ = (p₀.1 : ℝ) + 1 / 2)
          hfeas.1 hfeas.2
      have hqiQ : q i ∈ Q := Finset.mem_image_of_mem q
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_m⟩)
      have hqval : ξ ⟨(q i).1 + 1, by omega⟩ = 1 / (Q.card : ℝ) := by simp [ξ, hqiQ]
      rw [constrObj_of_isFeasible hfeas, tightEx2Obj_eq_of_coord (hq i) ξ, hqval,
        EReal.coe_le_coe_iff]
      exact one_div_le_one_div_of_le hQ_pos (by exact_mod_cast hQ_le)
    · rw [constrObj_of_not_isFeasible hfeas]; exact le_top
  · have hS_empty : S p₀ = ∅ := by
      by_contra hSne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      exact hQ_ne ⟨q i, Finset.mem_image_of_mem q hi⟩
    let ξ : EuclidVec n_ξ := WithLp.toLp 2 fun a ↦
      if a.1 = 0 then (p₀.1 : ℝ) + 1 / 2 else if a.1 = 1 then 1 else 0
    have hξ : ξ ∈ tightEx2U n_y n_ξ := by
      refine ⟨fun a ↦ ?_, ?_⟩
      · dsimp only [ξ]
        split_ifs
        · have hle : ((p₀.1 + 1 : ℕ) : ℝ) ≤ (n_y : ℝ) := by exact_mod_cast p₀.2
          push_cast at hle; exact ⟨by positivity, by linarith⟩
        · exact ⟨by norm_num, by exact_mod_cast hny⟩
        · exact ⟨le_rfl, by positivity⟩
      · rw [sum_tail_eq_sum_succ (by omega : 2 ≤ n_ξ), Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [ξ]
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [ξ, hj0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine le_iSup₂_of_le ξ hξ (le_iInf fun i ↦ ?_)
    have hnofeas : ¬ (tightEx2Sys n_y n_ξ).IsFeasible 0 (yz i) ξ := by
      intro hfeas
      rw [tightEx2Sys_isFeasible_iff (by omega), (hm i).2] at hfeas
      have hi_m := eq_of_le_half_le_succ (by simp [ξ] : ξ ⟨0, by omega⟩ = (p₀.1 : ℝ) + 1 / 2)
        hfeas.1 hfeas.2
      have hiS : i ∈ S p₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_m⟩
      simp [hS_empty] at hiS
    rw [constrObj_of_not_isFeasible hnofeas]; exact le_top

end TightnessExample2

/-! ### 3. Constraint-Uncertainty Approximation Bound (`thm:approximation_bound_constr`) -/

section ConstraintApproximation

private lemma continuousOn_finset_inf' {n : ℕ} {α : Type*}
    (W : Finset α) (hW : W.Nonempty) (φ : α → EuclidVec n → ℝ)
    {C : Set (EuclidVec n)} (hφ : ∀ y ∈ W, ContinuousOn (φ y) C) :
    ContinuousOn (fun ξ ↦ W.inf' hW (fun y ↦ φ y ξ)) C := by
  classical
  induction hW using Finset.Nonempty.cons_induction with
  | singleton y => simpa using hφ y (Finset.mem_singleton_self y)
  | cons y W' hy hW' ih =>
    simp_rw [Finset.inf'_cons hW']
    exact (hφ y (Finset.mem_cons_self y W')).inf
      (ih fun z hz ↦ hφ z (Finset.mem_cons_of_mem hz))

private lemma ereal_le_of_forall_pos_le_add_coe (a : EReal) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((r + ε : ℝ) : EReal)) : a ≤ (r : EReal) := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

private lemma ereal_eq_bot_of_forall_le_coe (a : EReal) (h : ∀ r : ℝ, a ≤ (r : EReal)) :
    a = ⊥ := by
  induction a using EReal.rec with
  | bot => rfl
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top 0))
  | coe x =>
    have h0 : ((x : ℝ) : EReal) ≤ ((x - 1 : ℝ) : EReal) := h (x - 1)
    rw [EReal.coe_le_coe_iff] at h0
    linarith

private lemma iInf₂_le_iInf₂_add_coe {α : Type*} (X : Set α) (K V : α → EReal) (C : ℝ)
    (h : ∀ x ∈ X, K x ≤ V x + (C : EReal)) :
    (⨅ x ∈ X, K x) ≤ (⨅ x ∈ X, V x) + (C : EReal) := by
  let IV : EReal := ⨅ x ∈ X, V x
  let IK : EReal := ⨅ x ∈ X, K x
  change IK ≤ IV + (C : EReal)
  rcases eq_or_ne IV ⊤ with htop | hne_top
  · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot C)]
    exact le_top
  · rcases eq_or_ne IV ⊥ with hbot | hne_bot
    · rw [hbot, EReal.bot_add (C : EReal)]
      have hle_all : ∀ r : ℝ, IK ≤ (r : EReal) := by
        intro r
        have hex : ∃ x ∈ X, V x < ((r - C : ℝ) : EReal) := by
          by_contra hno
          push Not at hno
          have hle : ((r - C : ℝ) : EReal) ≤ IV := le_iInf₂ fun x hx ↦ hno x hx
          rw [hbot] at hle
          exact not_le_of_gt (EReal.bot_lt_coe _) hle
        obtain ⟨x, hx, hVx⟩ := hex
        calc IK ≤ K x := iInf₂_le x hx
          _ ≤ V x + (C : EReal) := h x hx
          _ ≤ ((r - C : ℝ) : EReal) + (C : EReal) := add_le_add hVx.le le_rfl
          _ = (r : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
      exact (ereal_eq_bot_of_forall_le_coe IK hle_all).le
    · let v : ℝ := IV.toReal
      have hv : (v : EReal) = IV := EReal.coe_toReal hne_top hne_bot
      rw [← hv, ← EReal.coe_add]
      refine ereal_le_of_forall_pos_le_add_coe IK (v + C) fun ε hε ↦ ?_
      have hex : ∃ x ∈ X, V x < ((v + ε : ℝ) : EReal) := by
        by_contra hno
        push Not at hno
        have hle : ((v + ε : ℝ) : EReal) ≤ IV := le_iInf₂ fun x hx ↦ hno x hx
        rw [← hv, EReal.coe_le_coe_iff] at hle
        linarith
      obtain ⟨x, hx, hVx⟩ := hex
      calc IK ≤ K x := iInf₂_le x hx
        _ ≤ V x + (C : EReal) := h x hx
        _ ≤ ((v + ε : ℝ) : EReal) + (C : EReal) := add_le_add hVx.le le_rfl
        _ = (((v + C) + ε : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring

/-- Inner per-`x` logarithmic approximation bound for `(k-ARO-C)`
(`thm:approximation_bound_constr`): for fixed `x`, an `R`-element recourse-stable cover `D` of
`U`, and `1 ≤ s ≤ n_ξ + 1`, `kAdaptConstrInnerVal ... (R * s) ≤ twoStageConstrInnerVal ... +
L * diam(Y₀) * ln((n_ξ + 1) / s)`. -/
theorem kAdaptConstrInnerVal_mul_le_twoStageConstrInnerVal_add_log {n_x n_y n_ξ m R s : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ) {x : EuclidVec n_x}
    (hYx : Yset x ⊆ Y₀)
    (hg_cont : ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ y ∈ Yset x, ∀ y' ∈ Yset x, ∀ ξ ∈ U,
      |g x y ξ - g x y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖)
    (D : Fin R → Set (EuclidVec n_ξ))
    (hD : ∀ t : Fin R, IsRecourseStable sys U Yset x (D t))
    (hcov : U ⊆ ⋃ t : Fin R, closure (D t))
    (hs1 : 1 ≤ s) (hsn : s ≤ n_ξ + 1) :
    kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) (R * s) ≤
      twoStageConstrInnerVal U (Yset x) (constrObj g sys x) +
        (L * setDiam (intToEuclid '' Y₀) * Real.log (((n_ξ + 1 : ℕ) : ℝ) / (s : ℝ)) : EReal) := by
  let C : ℝ := L * setDiam (intToEuclid '' Y₀) * Real.log (((n_ξ + 1 : ℕ) : ℝ) / (s : ℝ))
  by_cases hx_feas : IsConstrFeasible sys U Yset x
  · have hY₀_fin : Y₀.Finite := finite_of_isBounded_intToEuclid hY₀
    have hYx_fin : (Yset x).Finite := hY₀_fin.subset hYx
    obtain ⟨ξ₀, hξ₀U⟩ := hU_ne
    obtain ⟨y₀, hy₀, -⟩ := isConstrFeasible_iff.mp hx_feas ξ₀ hξ₀U
    have hYx_ne : (Yset x).Nonempty := ⟨y₀, hy₀⟩
    let V : EReal := twoStageConstrInnerVal U (Yset x) (constrObj g sys x)
    have hV_lt_top : V < ⊤ :=
      twoStageConstrInnerVal_lt_top_of_isConstrFeasible g hYx_fin
        (fun y hy ↦ (hU_comp.image_of_continuousOn (hg_cont y hy)).bddAbove) hx_feas
    have hbot_lt_V : ⊥ < V := by
      let Wx : Finset (Fin n_y → ℤ) := hYx_fin.toFinset
      have hWx_ne : Wx.Nonempty := hYx_fin.toFinset_nonempty.mpr hYx_ne
      let m₀ : ℝ := Wx.inf' hWx_ne (fun y ↦ g x y ξ₀)
      have hm₀_le : (m₀ : EReal) ≤ V := by
        dsimp only [V]
        rw [twoStageConstrInnerVal_def]
        refine le_iSup₂_of_le ξ₀ hξ₀U (le_iInf₂ fun y hy ↦ ?_)
        by_cases hfeas : sys.IsFeasible x y ξ₀
        · rw [constrObj_of_isFeasible hfeas, EReal.coe_le_coe_iff]
          exact Finset.inf'_le (fun w ↦ g x w ξ₀) (hYx_fin.mem_toFinset.mpr hy)
        · rw [constrObj_of_not_isFeasible hfeas]
          exact le_top
      exact (EReal.bot_lt_coe m₀).trans_le hm₀_le
    let v : ℝ := V.toReal
    have hv : (v : EReal) = V := EReal.coe_toReal hV_lt_top.ne hbot_lt_V.ne'
    change kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) (R * s) ≤ V + (C : EReal)
    rw [← hv, ← EReal.coe_add]
    refine ereal_le_of_forall_pos_le_add_coe _ (v + C) fun ε hε ↦ ?_
    have hex_reg : ∀ t : Fin R, (D t).Nonempty →
        ∃ yt : Fin s → (Fin n_y → ℤ),
          (∀ i : Fin s, yt i ∈ feasibleSecondStageOn sys Yset x (D t)) ∧
          ∀ ξ ∈ closure (D t), ∃ i : Fin s,
            constrObj g sys x (yt i) ξ ≤ (((v + C) + ε : ℝ) : EReal) := by
      intro t hDt
      let Ct : Set (EuclidVec n_ξ) := closure (D t)
      let YDt : Set (Fin n_y → ℤ) := feasibleSecondStageOn sys Yset x (D t)
      have hDt_sub : D t ⊆ U := (isRecourseStable_iff.mp (hD t)).1
      have hDt_conv : Convex ℝ (D t) := (isRecourseStable_iff.mp (hD t)).2.1
      have hCt_ne : Ct.Nonempty := hDt.closure
      have hCt_sub : Ct ⊆ U := closure_minimal hDt_sub hU_comp.isClosed
      have hCt_comp : IsCompact Ct := hU_comp.of_isClosed_subset isClosed_closure hCt_sub
      have hCt_conv : Convex ℝ Ct := hDt_conv.closure
      have hYDt_ne : YDt.Nonempty :=
        feasibleSecondStageOn_nonempty_of_isRecourseStable hx_feas hDt (hD t)
      have hYDt_fin : YDt.Finite :=
        hYx_fin.subset fun y hy ↦ (mem_feasibleSecondStageOn_iff.mp hy).1
      have hYDt_sub_Yx : YDt ⊆ Yset x := fun y hy ↦ (mem_feasibleSecondStageOn_iff.mp hy).1
      have hYDt_sub : YDt ⊆ Y₀ := hYDt_sub_Yx.trans hYx
      have hg_cont_Ct : ∀ y ∈ YDt, ContinuousOn (g x y) Ct := fun y hy ↦
        (hg_cont y (hYDt_sub_Yx hy)).mono hCt_sub
      have hg_conc_Ct : ∀ y ∈ YDt, ConcaveOn ℝ Ct (g x y) := fun y hy ↦
        (hg_conc y (hYDt_sub_Yx hy)).subset hCt_sub hCt_conv
      have hLip_Ct : ∀ y ∈ YDt, ∀ y' ∈ YDt, ∀ ξ ∈ Ct,
          |g x y ξ - g x y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖ :=
        fun y hy y' hy' ξ hξ ↦ hLip y (hYDt_sub_Yx hy) y' (hYDt_sub_Yx hy') ξ (hCt_sub hξ)
      have htwo_le_v : twoStageInnerVal Ct YDt (g x) ≤ v := by
        let Wt : Finset (Fin n_y → ℤ) := hYDt_fin.toFinset
        have hWt_ne : Wt.Nonempty := hYDt_fin.toFinset_nonempty.mpr hYDt_ne
        let ψ : EuclidVec n_ξ → ℝ := fun ξ ↦ Wt.inf' hWt_ne (fun y ↦ g x y ξ)
        have hψ_cont : ContinuousOn ψ Ct :=
          continuousOn_finset_inf' Wt hWt_ne (g x) fun y hy ↦
            hg_cont_Ct y (hYDt_fin.mem_toFinset.mp hy)
        have hψ_eq : ∀ ξ, sInf ((fun y ↦ g x y ξ) '' YDt) = ψ ξ := fun ξ ↦ by
          refine le_antisymm ?_ (le_csInf (hYDt_ne.image _) ?_)
          · obtain ⟨y', hy', hy'_eq⟩ := Finset.exists_mem_eq_inf' hWt_ne (fun y ↦ g x y ξ)
            dsimp only [ψ]
            rw [hy'_eq]
            exact csInf_le (hYDt_fin.image _).bddBelow ⟨y', hYDt_fin.mem_toFinset.mp hy', rfl⟩
          · rintro _ ⟨y, hy, rfl⟩
            exact Finset.inf'_le (fun w ↦ g x w ξ) (hYDt_fin.mem_toFinset.mpr hy)
        have hψ_Dt : ∀ ξ ∈ D t, ψ ξ ≤ v := fun ξ hξDt ↦ by
          have hE : (ψ ξ : EReal) ≤ V := by
            dsimp only [V]
            rw [twoStageConstrInnerVal_def]
            refine le_iSup₂_of_le ξ (hDt_sub hξDt) (le_iInf₂ fun y hyYx ↦ ?_)
            by_cases hfeas : sys.IsFeasible x y ξ
            · have hyWt : y ∈ Wt := hYDt_fin.mem_toFinset.mpr
                (mem_feasibleSecondStageOn_of_exists_isFeasible (hD t) hyYx hξDt hfeas)
              rw [constrObj_of_isFeasible hfeas, EReal.coe_le_coe_iff]
              exact Finset.inf'_le (fun w ↦ g x w ξ) hyWt
            · rw [constrObj_of_not_isFeasible hfeas]
              exact le_top
          rw [← hv, EReal.coe_le_coe_iff] at hE
          exact hE
        have hψ_Ct : ∀ ξ ∈ Ct, ψ ξ ≤ v := fun ξ hξCt ↦ by
          obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hξCt
          have htend : Tendsto (fun k ↦ ψ (u k)) atTop (𝓝 (ψ ξ)) :=
            (hψ_cont.continuousWithinAt hξCt).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
                (Eventually.of_forall fun k ↦ subset_closure (hu_mem k)))
          exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hψ_Dt (u k) (hu_mem k))
        rw [twoStageInnerVal_def]
        refine csSup_le (hCt_ne.image _) ?_
        rintro _ ⟨ξ, hξCt, rfl⟩
        dsimp only
        rw [hψ_eq ξ]
        exact hψ_Ct ξ hξCt
      have heq_succ := twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ hCt_ne hCt_comp hCt_conv
        hYDt_ne hYDt_sub hY₀ hg_cont_Ct hg_conc_Ct (le_refl (n_ξ + 1))
      have hlog := kAdaptInnerVal_sub_le_log hCt_ne hCt_comp hCt_conv hYDt_ne hYDt_sub hY₀
        hg_cont_Ct hg_conc_Ct hL hLip_Ct hs1 hsn
      have hk_lt : kAdaptInnerVal Ct YDt (g x) s < (v + C) + ε := by linarith
      rw [kAdaptInnerVal_def] at hk_lt
      obtain ⟨y₀', hy₀'⟩ := hYDt_ne
      obtain ⟨_, ⟨yt, hyt, rfl⟩, hyt_lt⟩ :=
        exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨fun _ ↦ y₀', fun _ ↦ hy₀'⟩) hk_lt
      dsimp only at hyt_lt
      refine ⟨yt, hyt, fun ξ hξCt ↦ ?_⟩
      have hbdd : BddAbove
          ((fun ξ' ↦ sInf (Set.range fun i : Fin s ↦ g x (yt i) ξ')) '' Ct) := by
        let i₀ : Fin s := ⟨0, hs1⟩
        obtain ⟨M, hM⟩ := (hCt_comp.image_of_continuousOn (hg_cont_Ct (yt i₀) (hyt i₀))).bddAbove
        refine ⟨M, ?_⟩
        rintro _ ⟨ξ', hξ', rfl⟩
        exact (csInf_le (Set.finite_range _).bddBelow ⟨i₀, rfl⟩).trans (hM ⟨ξ', hξ', rfl⟩)
      have hinf_lt : sInf (Set.range fun i : Fin s ↦ g x (yt i) ξ) < (v + C) + ε :=
        (le_csSup hbdd ⟨ξ, hξCt, rfl⟩).trans_lt hyt_lt
      have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
      obtain ⟨i, _, hi_eq⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin s ↦ g x (yt j) ξ)
      have hinf_eq : sInf (Set.range fun j : Fin s ↦ g x (yt j) ξ) = g x (yt i) ξ := by
        refine le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩)
          (le_csInf (Set.range_nonempty _) ?_)
        rintro _ ⟨j, rfl⟩
        exact hi_eq ▸ Finset.inf'_le (fun w : Fin s ↦ g x (yt w) ξ) (Finset.mem_univ j)
      have hfeas_i : sys.IsFeasible x (yt i) ξ :=
        isFeasible_closure_of_mem_feasibleSecondStageOn (hyt i) ξ hξCt
      refine ⟨i, ?_⟩
      rw [constrObj_of_isFeasible hfeas_i, EReal.coe_le_coe_iff]
      exact (hinf_eq ▸ hinf_lt).le
    classical
    let yBlock : Fin R → Fin s → (Fin n_y → ℤ) := fun t i ↦
      if hDt : (D t).Nonempty then (hex_reg t hDt).choose i else y₀
    let yAll : Fin (R * s) → (Fin n_y → ℤ) := fun p ↦
      yBlock (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    have hyAll_mem : ∀ p : Fin (R * s), yAll p ∈ Yset x := fun p ↦ by
      dsimp only [yAll, yBlock]
      split_ifs with hDt
      · exact (mem_feasibleSecondStageOn_iff.mp ((hex_reg _ hDt).choose_spec.1 _)).1
      · exact hy₀
    rw [kAdaptConstrInnerVal_def]
    refine iInf₂_le_of_le yAll hyAll_mem (iSup₂_le fun ξ hξU ↦ ?_)
    obtain ⟨t, hξCt⟩ := Set.mem_iUnion.mp (hcov hξU)
    have hDt : (D t).Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      simp [hnot] at hξCt
    obtain ⟨i, hi_le⟩ := (hex_reg t hDt).choose_spec.2 ξ hξCt
    let p : Fin (R * s) := finProdFinEquiv (t, i)
    have hp_eq : yAll p = (hex_reg t hDt).choose i := by
      dsimp only [yAll, p]
      rw [Equiv.symm_apply_apply]
      simp [yBlock, hDt]
    exact iInf_le_of_le p (hp_eq ▸ hi_le)
  · change kAdaptConstrInnerVal U (Yset x) (constrObj g sys x) (R * s) ≤
      twoStageConstrInnerVal U (Yset x) (constrObj g sys x) + (C : EReal)
    rw [twoStageConstrInnerVal_eq_top_of_not_isConstrFeasible g hx_feas,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot C)]
    exact le_top

/-- **Theorem (`\label{thm:approximation_bound_constr}`, `main.tex:752-810`)**: under compact `U`,
bounded `Y₀`, continuous concave-in-`ξ` and `L`-Lipschitz-in-`y` objective `g`, and `R`-element
recourse-stable covers for every `x ∈ X`, for any `1 ≤ s ≤ n_ξ + 1`:
`opt(R * s) ≤ opt(2RO-C) + L * diam(Y₀) * ln((n_ξ + 1) / s)`. -/
theorem kAdaptConstrOptVal_mul_le_twoStageConstrOptVal_add_log {n_x n_y n_ξ m R s : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ y' ∈ Yset x, ∀ ξ ∈ U,
      |g x y ξ - g x y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖)
    (hcover : ∀ x ∈ X, ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ t : Fin R, IsRecourseStable sys U Yset x (D t)) ∧ U ⊆ ⋃ t : Fin R, closure (D t))
    (hs1 : 1 ≤ s) (hsn : s ≤ n_ξ + 1) :
    kAdaptConstrOptVal X U Yset (constrObj g sys) (R * s) ≤
      twoStageConstrOptVal X U Yset (constrObj g sys) +
        (L * setDiam (intToEuclid '' Y₀) * Real.log (((n_ξ + 1 : ℕ) : ℝ) / (s : ℝ)) : EReal) := by
  rw [kAdaptConstrOptVal_def, twoStageConstrOptVal_def]
  refine iInf₂_le_iInf₂_add_coe X _ _ _ fun x hx ↦ ?_
  obtain ⟨D, hD, hcov⟩ := hcover x hx
  exact kAdaptConstrInnerVal_mul_le_twoStageConstrInnerVal_add_log hU_ne hU_comp hY₀ g
    (hYx x hx) (hg_cont x hx) (hg_conc x hx) hL (hLip x hx) D hD hcov hs1 hsn

/-- **Monotonicity Remark (`main.tex:811`)**: the approximation guarantee of
`thm:approximation_bound_constr` extends to every `k ≥ R * s` by antitonicity of
`kAdaptConstrOptVal`. -/
theorem kAdaptConstrOptVal_le_twoStageConstrOptVal_add_log_of_ge {n_x n_y n_ξ m R s k : ℕ}
    (X : Set (EuclidVec n_x)) {sys : AffineConstrSystem n_x n_y n_ξ m}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {Y₀ : Set (Fin n_y → ℤ)} (hY₀ : Bornology.IsBounded (intToEuclid '' Y₀))
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (hYx : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) U)
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (g x y))
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ y' ∈ Yset x, ∀ ξ ∈ U,
      |g x y ξ - g x y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖)
    (hcover : ∀ x ∈ X, ∃ D : Fin R → Set (EuclidVec n_ξ),
      (∀ t : Fin R, IsRecourseStable sys U Yset x (D t)) ∧ U ⊆ ⋃ t : Fin R, closure (D t))
    (hs1 : 1 ≤ s) (hsn : s ≤ n_ξ + 1) (hk : R * s ≤ k) :
    kAdaptConstrOptVal X U Yset (constrObj g sys) k ≤
      kAdaptConstrOptVal X U Yset (constrObj g sys) (R * s) ∧
    kAdaptConstrOptVal X U Yset (constrObj g sys) k ≤
      twoStageConstrOptVal X U Yset (constrObj g sys) +
        (L * setDiam (intToEuclid '' Y₀) * Real.log (((n_ξ + 1 : ℕ) : ℝ) / (s : ℝ)) : EReal) := by
  have hmono := kAdaptConstrOptVal_antitone X hU_ne Yset (constrObj g sys) hk
  have hbound := kAdaptConstrOptVal_mul_le_twoStageConstrOptVal_add_log X hU_ne hU_comp hY₀ g
    hYx hg_cont hg_conc hL hLip hcover hs1 hsn
  exact ⟨hmono, hmono.trans hbound⟩

end ConstraintApproximation

end Papers.arxiv_2409_12630

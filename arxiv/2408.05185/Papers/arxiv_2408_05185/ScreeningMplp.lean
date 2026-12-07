module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05185.ParametricMplp
public import Papers.arxiv_2408_05185.Screening

import Mathlib.Tactic.FinCases

/-!
# MPLP Formulations for Deterministic, Chance-Constrained, and Robust UC Screening

This module constructs explicit right-hand-side multi-parametric linear program ($\mathrm{MPLP}$)
matrix encodings for the deterministic, repaired chance-constrained, and robust unit commitment
line-flow screening models from Section 4.1 (`arXiv:2408.05185v1`), proves unconditional primal
optimal attainment directly from screening feasibility via
`Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow`, and deduces convexity,
piecewise-affine representation, and continuity of the minimum and maximum screened line flows:

1. **Deterministic UC screening MPLP**:
   - `DetRowIdx`, `detRowEquiv`, `detRowA`, `detRowB`, `detRowF`, `detScreeningMplpCost`,
     `detScreeningMplpA`, `detScreeningMplpB`, `detScreeningMplpF`, `detScreeningUnpack`,
     `detScreeningPack`, `mem_mplpFeasible_detScreening_iff`, `detScreeningObj_eq`,
     `detScreeningSet`, `detScreeningMinFlow`, `detScreeningMaxFlow`,
     `exists_mplpOptSet_nonempty_detScreening`, and `detScreening_piecewiseAffine`.
2. **Repaired chance-constrained UC screening MPLP**:
   - `CcRowIdx`, `ccRowEquiv`, `ccRowA`, `ccRowB`, `ccRowF`, `ccScreeningMplpCost`,
     `ccScreeningMplpA`, `ccScreeningMplpB`, `ccScreeningMplpF`,
     `mem_mplpFeasible_ccScreening_iff`, `ccScreeningObj_eq`, `ccScreeningSet`,
     `ccScreeningMinFlow`, `ccScreeningMaxFlow`, `exists_mplpOptSet_nonempty_ccScreening`, and
     `ccScreening_piecewiseAffine`.
3. **Robust UC screening MPLP**:
   - `RoRowIdx`, `roRowEquiv`, `roRowA`, `roRowB`, `roRowF`, `roScreeningMplpCost`,
     `roScreeningMplpA`, `roScreeningMplpB`, `roScreeningMplpF`,
     `mem_mplpFeasible_roScreening_iff`, `roScreeningObj_eq`, `roScreeningSet`,
     `roScreeningMinFlow`, `roScreeningMaxFlow`, `exists_mplpOptSet_nonempty_roScreening`, and
     `roScreening_piecewiseAffine`.
4. **Two-bus MPLP non-vacuity and non-constant piecewise affinity witness**:
   - `twoBus_detScreening_piecewiseAffine_witness`.

## Source correspondence

- `arxiv_ver.tex`: Section 4.1 screening MPLP reformulation
  (Eqs. `(16)`–`(17)`) applied to deterministic screening (Eq. `(7)`),
  repaired chance-constrained screening (Eq. `(12)`), and robust
  screening (Eq. `(9)`), with Figure 4 (`MPP_region.jpg`).

## Formalization Notes

- Consistent with `Screening.lean`, `ccRowB` and `ccScreeningSet` include `|G.participation i|` in
  the reserve quantile lower bound (missing in `arxiv_ver.tex` Eq. `(12c)`) and full Gaussian
  line-flow standard deviation `G.ccFlowStd S_cov k` (omitting cross-covariance in line 252).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2408_05185

private lemma abs_unit_mul_le_max {u x gMin gMax : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmin : u * gMin ≤ x) (hmax : x ≤ u * gMax) :
    |x| ≤ max |gMin| |gMax| := by
  have h1 : -|gMin| ≤ u * gMin := by
    have hmul : |u * gMin| ≤ |gMin| := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_of_le_one_left (abs_nonneg gMin) hu1
    linarith [neg_le_abs (u * gMin), hmul]
  have h2 : u * gMax ≤ |gMax| := by
    have hmul : |u * gMax| ≤ |gMax| := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_of_le_one_left (abs_nonneg gMax) hu1
    linarith [le_abs_self (u * gMax), hmul]
  exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans h1 hmin),
    le_trans (le_trans hmax h2) (le_max_right _ _)⟩

/-! ### Deterministic UC Screening MPLP -/

section DeterministicScreeningMplp

/-- Row index type for the deterministic line-flow screening MPLP. -/
abbrev DetRowIdx (N M : ℕ) :=
  (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) ⊕ (Fin 1 ⊕ Fin 1) ⊕ (Fin M ⊕ Fin M)

/-- Row equivalence for the deterministic line-flow screening MPLP. -/
def detRowEquiv (N M : ℕ) :
    DetRowIdx N M ≃ Fin ((N + N) + ((N + N) + ((1 + 1) + (M + M)))) :=
  sumFinEquiv (pairFinEquiv N N)
    (sumFinEquiv (pairFinEquiv N N) (sumFinEquiv (pairFinEquiv 1 1) (pairFinEquiv M M)))

/-- Constraint matrix entries for deterministic line-flow screening. -/
def detRowA {N M : ℕ} (G : PowerGrid N M) (j : Fin M) : DetRowIdx N M → Fin N ⊕ Fin N → ℝ
  | Sum.inl (Sum.inl i) => Sum.elim (kdelta i (-1)) 0
  | Sum.inl (Sum.inr i) => Sum.elim (kdelta i 1) 0
  | Sum.inr (Sum.inl (Sum.inl i)) => Sum.elim (kdelta i (G.genMin i)) (kdelta i (-1))
  | Sum.inr (Sum.inl (Sum.inr i)) => Sum.elim (kdelta i (-G.genMax i)) (kdelta i 1)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => Sum.elim 0 (fun _ ↦ 1)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => Sum.elim 0 (fun _ ↦ -1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      Sum.elim 0 (fun i' ↦ if k = j then 0 else -G.ptdf i' k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) =>
      Sum.elim 0 (fun i' ↦ if k = j then 0 else G.ptdf i' k)

/-- Constant RHS entries for deterministic line-flow screening. -/
def detRowB {N M : ℕ} (G : PowerGrid N M) (j : Fin M) : DetRowIdx N M → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => if k = j then 0 else G.flowLimit k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => if k = j then 0 else G.flowLimit k

/-- Parameter coupling entries for deterministic line-flow screening. -/
def detRowF {N M : ℕ} (G : PowerGrid N M) (j : Fin M) : DetRowIdx N M → Fin N → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => fun _ ↦ 1
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => fun _ ↦ -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => fun i' ↦ if k = j then 0 else -G.ptdf i' k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => fun i' ↦ if k = j then 0 else G.ptdf i' k

/-- Cost vector for the deterministic line-flow screening MPLP in variables `(u, x)`. -/
def detScreeningMplpCost {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ) : Fin (N + N) → ℝ :=
  Sum.elim (fun _ ↦ (0 : ℝ)) (fun i ↦ sgn * G.ptdf i j) ∘ (col2Equiv N).symm

/-- Constraint matrix `A` for the deterministic line-flow screening MPLP. -/
def detScreeningMplpA {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Matrix (Fin ((N + N) + ((N + N) + ((1 + 1) + (M + M))))) (Fin (N + N)) ℝ :=
  mkMat (detRowEquiv N M) (col2Equiv N) (detRowA G j)

/-- Constant right-hand-side vector `b` for the deterministic line-flow screening MPLP. -/
def detScreeningMplpB {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Fin ((N + N) + ((N + N) + ((1 + 1) + (M + M)))) → ℝ :=
  detRowB G j ∘ (detRowEquiv N M).symm

/-- Parameter coupling matrix `F` for the deterministic line-flow screening MPLP in `lHat`. -/
def detScreeningMplpF {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Matrix (Fin ((N + N) + ((N + N) + ((1 + 1) + (M + M))))) (Fin N) ℝ :=
  mkMat (detRowEquiv N M) (Equiv.refl (Fin N)) (detRowF G j)

/-- Unpacks `(u, x)` from the deterministic screening vector `y : Fin (N + N) → ℝ`. -/
def detScreeningUnpack {N : ℕ} (y : Fin (N + N) → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i ↦ y (col2Equiv N (Sum.inl i)), fun i ↦ y (col2Equiv N (Sum.inr i)))

/-- Packs `(u, x)` into the deterministic screening vector `Fin (N + N) → ℝ`. -/
def detScreeningPack {N : ℕ} (u x : Fin N → ℝ) : Fin (N + N) → ℝ :=
  Sum.elim u x ∘ (col2Equiv N).symm

@[simp]
lemma detScreeningUnpack_pack {N : ℕ} (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    detScreeningUnpack (detScreeningPack ux.1 ux.2) = ux := by
  ext i <;> simp [detScreeningUnpack, detScreeningPack]

/-- Exact equivalence between MPLP feasibility for `detScreeningMplp*` and deterministic UC
screening constraints for line `j`. -/
theorem mem_mplpFeasible_detScreening_iff {N M : ℕ} (G : PowerGrid N M) (j : Fin M)
    (lHat : Fin N → ℝ) (y : Fin (N + N) → ℝ) :
    y ∈ Optimization.mplpFeasible (detScreeningMplpA G j) (detScreeningMplpB G j)
      (detScreeningMplpF G j) lHat ↔
      let ux := detScreeningUnpack y
      (∀ i, 0 ≤ ux.1 i ∧ ux.1 i ≤ 1) ∧
      (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
      (∑ i, ux.2 i - ∑ i, lHat i = 0) ∧
      (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
        G.lineFlow ux.2 lHat k ≤ G.flowLimit k) := by
  rw [detScreeningMplpA, detScreeningMplpB, detScreeningMplpF,
    mem_mplpFeasible_mkMat_iff (detRowEquiv N M) (col2Equiv N) (Equiv.refl (Fin N))]
  simp only [Sum.forall, Fin.forall_fin_one, Fintype.sum_sum_type, detRowA, detRowB, detRowF,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ite_mul, zero_mul, neg_mul, Finset.sum_const_zero,
    add_zero, zero_add, sum_kdelta_mul, one_mul, Equiv.refl_apply, Finset.sum_neg_distrib]
  dsimp only [detScreeningUnpack]
  rw [ptdf_box_iff]
  refine ⟨fun ⟨⟨hu0, hu1⟩, ⟨hmin, hmax⟩, ⟨hbal1, hbal2⟩, hline⟩ ↦
      ⟨fun i ↦ ⟨by linarith [hu0 i], hu1 i⟩,
       fun i ↦ ⟨by linarith [hmin i], by linarith [hmax i]⟩, by linarith, hline⟩,
    fun ⟨hu, hgen, hbal, hline⟩ ↦
      ⟨⟨fun i ↦ by linarith [(hu i).1], fun i ↦ (hu i).2⟩,
       ⟨fun i ↦ by linarith [(hgen i).1], fun i ↦ by linarith [(hgen i).2]⟩,
       ⟨by linarith, by linarith⟩, hline⟩⟩

/-- Objective identity relating `detScreeningMplpCost G j sgn ⬝ᵥ y` to
`sgn * G.lineFlow x lHat j`. -/
theorem detScreeningObj_eq {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ)
    (lHat : Fin N → ℝ) (y : Fin (N + N) → ℝ) :
    detScreeningMplpCost G j sgn ⬝ᵥ y + (-sgn * ∑ i, G.ptdf i j * lHat i) =
      sgn * G.lineFlow (detScreeningUnpack y).2 lHat j := by
  rw [dotProduct, ← (col2Equiv N).sum_comp fun x ↦ detScreeningMplpCost G j sgn x * y x]
  simp only [detScreeningMplpCost, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    PowerGrid.lineFlow_apply, detScreeningUnpack]
  have hL : -sgn * ∑ i, G.ptdf i j * lHat i = ∑ i, -(sgn * G.ptdf i j * lHat i) := by
    rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hR : sgn * ∑ i, G.ptdf i j * (y (col2Equiv N (Sum.inr i)) - lHat i) =
      ∑ i, sgn * (G.ptdf i j * (y (col2Equiv N (Sum.inr i)) - lHat i)) := by
    rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
  rw [hL, hR, ← Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin N)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- LP-relaxed deterministic UC screening feasible set for line `j`. -/
def detScreeningSet {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (lHat : Fin N → ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux | (∀ i, 0 ≤ ux.1 i ∧ ux.1 i ≤ 1) ∧
    (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
    (∑ i, ux.2 i - ∑ i, lHat i = 0) ∧
    (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
      G.lineFlow ux.2 lHat k ≤ G.flowLimit k)}

/-- Membership characterization for `detScreeningSet`. -/
@[simp, grind =]
theorem mem_detScreeningSet_iff {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (lHat : Fin N → ℝ)
    (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    ux ∈ detScreeningSet G j lHat ↔
      (∀ i, 0 ≤ ux.1 i ∧ ux.1 i ≤ 1) ∧
      (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
      (∑ i, ux.2 i - ∑ i, lHat i = 0) ∧
      (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
        G.lineFlow ux.2 lHat k ≤ G.flowLimit k) := by rfl

/-- Minimum screened line flow `f*_{min,j}(lHat)` for the deterministic UC screening LP. -/
noncomputable def detScreeningMinFlow {N M : ℕ} (G : PowerGrid N M) (j : Fin M)
    (lHat : Fin N → ℝ) : ℝ :=
  sInf ((fun ux : (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow ux.2 lHat j) ''
    detScreeningSet G j lHat)

/-- Definitional expansion of `detScreeningMinFlow`. -/
theorem detScreeningMinFlow_def {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (lHat : Fin N → ℝ) :
    detScreeningMinFlow G j lHat =
      sInf ((fun ux : (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow ux.2 lHat j) ''
        detScreeningSet G j lHat) := by rfl

/-- Maximum screened line flow `f*_{max,j}(lHat)` for the deterministic UC screening LP. -/
noncomputable def detScreeningMaxFlow {N M : ℕ} (G : PowerGrid N M) (j : Fin M)
    (lHat : Fin N → ℝ) : ℝ :=
  sSup ((fun ux : (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow ux.2 lHat j) ''
    detScreeningSet G j lHat)

/-- Definitional expansion of `detScreeningMaxFlow`. -/
theorem detScreeningMaxFlow_def {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (lHat : Fin N → ℝ) :
    detScreeningMaxFlow G j lHat =
      sSup ((fun ux : (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow ux.2 lHat j) ''
        detScreeningSet G j lHat) := by rfl

/-- Unconditional optimal attainment for the deterministic screening MPLP whenever
`detScreeningSet G j lHat` is nonempty. -/
theorem exists_mplpOptSet_nonempty_detScreening {N M : ℕ} (G : PowerGrid N M) (j : Fin M)
    (sgn : ℝ) {lHat : Fin N → ℝ} (hfeas : (detScreeningSet G j lHat).Nonempty) :
    (Optimization.mplpOptSet (detScreeningMplpCost G j sgn) (detScreeningMplpA G j)
      (detScreeningMplpB G j) (detScreeningMplpF G j) lHat).Nonempty := by
  refine Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow ?_ ?_
  · obtain ⟨ux, hux⟩ := hfeas
    exact ⟨detScreeningPack ux.1 ux.2,
      (mem_mplpFeasible_detScreening_iff G j lHat _).mpr (by simpa using hux)⟩
  · let B : ℝ := ∑ i, |G.ptdf i j| * (max |G.genMin i| |G.genMax i| + |lHat i|)
    refine ⟨-|sgn| * B - (-sgn * ∑ i, G.ptdf i j * lHat i), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_mplpFeasible_detScreening_iff] at hy
    obtain ⟨hu, hx, _, _⟩ := hy
    have hflow : |G.lineFlow (detScreeningUnpack y).2 lHat j| ≤ B := by
      rw [PowerGrid.lineFlow_apply]
      calc |∑ i, G.ptdf i j * ((detScreeningUnpack y).2 i - lHat i)|
          ≤ ∑ i, |G.ptdf i j * ((detScreeningUnpack y).2 i - lHat i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |(detScreeningUnpack y).2 i - lHat i|
                ≤ |(detScreeningUnpack y).2 i| + |lHat i| := abs_sub _ _
              _ ≤ max |G.genMin i| |G.genMax i| + |lHat i| :=
                  add_le_add (abs_unit_mul_le_max (hu i).1 (hu i).2 (hx i).1 (hx i).2) le_rfl
    have hobj : detScreeningMplpCost G j sgn ⬝ᵥ y =
        sgn * G.lineFlow (detScreeningUnpack y).2 lHat j - (-sgn * ∑ i, G.ptdf i j * lHat i) :=
      eq_sub_of_add_eq (detScreeningObj_eq G j sgn lHat y)
    have hmul : -|sgn| * B ≤ sgn * G.lineFlow (detScreeningUnpack y).2 lHat j := by
      have habs : |sgn * G.lineFlow (detScreeningUnpack y).2 lHat j| ≤ |sgn| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hflow (abs_nonneg sgn)
      linarith [neg_le_abs (sgn * G.lineFlow (detScreeningUnpack y).2 lHat j), habs]
    linarith

/-- Piecewise affinity of `detScreeningMinFlow` and `detScreeningMaxFlow` over any convex parameter
region `ΘHat` on which `detScreeningSet G j lHat` is nonempty. -/
theorem detScreening_piecewiseAffine {N M : ℕ} (G : PowerGrid N M) (j : Fin M)
    {ΘHat : Set (Fin N → ℝ)} (hΘ : Convex ℝ ΘHat)
    (hfeas : ∀ lHat ∈ ΘHat, (detScreeningSet G j lHat).Nonempty) :
    PiecewiseAffineBounds (detScreeningMplpCost G j 1) (detScreeningMplpCost G j (-1))
      (detScreeningMplpA G j) (detScreeningMplpB G j) (detScreeningMplpF G j)
      ΘHat (detScreeningMinFlow G j) (detScreeningMaxFlow G j) :=
  piecewiseAffine_ptdf_screening G j (fun ux ↦ detScreeningPack ux.1 ux.2) detScreeningUnpack
    detScreeningUnpack_pack (detScreeningMplpCost G j 1) (detScreeningMplpCost G j (-1))
    (detScreeningMplpA G j) (detScreeningMplpB G j) (detScreeningMplpF G j) hΘ
    (detScreeningSet G j) (fun lHat ux ↦ G.lineFlow ux.2 lHat j)
    (mem_mplpFeasible_detScreening_iff G j)
    (fun lHat y ↦ by simpa [ptdfOffsetAffine_apply] using detScreeningObj_eq G j 1 lHat y)
    (fun lHat y ↦ by simpa [ptdfOffsetAffine_apply] using detScreeningObj_eq G j (-1) lHat y)
    (fun lHat hl ↦ exists_mplpOptSet_nonempty_detScreening G j 1 (hfeas lHat hl))
    (fun lHat hl ↦ exists_mplpOptSet_nonempty_detScreening G j (-1) (hfeas lHat hl))

end DeterministicScreeningMplp

/-! ### Repaired Chance-Constrained UC Screening MPLP -/

section ChanceConstrainedScreeningMplp

/-- Row index type for the repaired chance-constrained line-flow screening MPLP. -/
abbrev CcRowIdx (N M : ℕ) :=
  ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ⊕ (Fin N ⊕ (Fin 1 ⊕ Fin 1) ⊕ (Fin M ⊕ Fin M))

/-- Row equivalence for the repaired chance-constrained line-flow screening MPLP. -/
def ccRowEquiv (N M : ℕ) :
    CcRowIdx N M ≃ Fin (((N + N) + (N + N)) + (N + ((1 + 1) + (M + M)))) :=
  sumFinEquiv (sumFinEquiv (pairFinEquiv N N) (pairFinEquiv N N))
    (sumFinEquiv (Equiv.refl (Fin N)) (sumFinEquiv (pairFinEquiv 1 1) (pairFinEquiv M M)))

/-- Constraint matrix entries for repaired chance-constrained line-flow screening. -/
def ccRowA {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    CcRowIdx N M → (Fin N ⊕ Fin N) ⊕ Fin N → ℝ
  | Sum.inl (Sum.inl (Sum.inl i)) => Sum.elim (Sum.elim (kdelta i (-1)) 0) 0
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.elim (Sum.elim (kdelta i 1) 0) 0
  | Sum.inl (Sum.inr (Sum.inl i)) =>
      Sum.elim (Sum.elim (kdelta i (G.genMin i)) (kdelta i (-1))) (kdelta i 1)
  | Sum.inl (Sum.inr (Sum.inr i)) =>
      Sum.elim (Sum.elim (kdelta i (-G.genMax i)) (kdelta i 1)) (kdelta i 1)
  | Sum.inr (Sum.inl i) => Sum.elim 0 (kdelta i (-1))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => Sum.elim (Sum.elim 0 (fun _ ↦ 1)) 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => Sum.elim (Sum.elim 0 (fun _ ↦ -1)) 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      Sum.elim (Sum.elim 0 (fun i' ↦ if k = j then 0 else -G.ptdf i' k)) 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) =>
      Sum.elim (Sum.elim 0 (fun i' ↦ if k = j then 0 else G.ptdf i' k)) 0

/-- Constant RHS entries for repaired chance-constrained line-flow screening. -/
noncomputable def ccRowB {N M : ℕ} (G : PowerGrid N M) (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (εx εf : ℝ) (j : Fin M) : CcRowIdx N M → ℝ
  | Sum.inl (Sum.inl (Sum.inl _)) => 0
  | Sum.inl (Sum.inl (Sum.inr _)) => 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl i) =>
      -(|G.participation i| * G.totalMismatchStd S_cov *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx))
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      if k = j then 0 else G.ccEffectiveFlowLimit S_cov εf k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) =>
      if k = j then 0 else G.ccEffectiveFlowLimit S_cov εf k

/-- Parameter coupling entries for repaired chance-constrained line-flow screening. -/
def ccRowF {N M : ℕ} (G : PowerGrid N M) (j : Fin M) : CcRowIdx N M → Fin N → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => fun _ ↦ 1
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => fun _ ↦ -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => fun i' ↦ if k = j then 0 else -G.ptdf i' k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => fun i' ↦ if k = j then 0 else G.ptdf i' k

/-- Cost vector for the repaired chance-constrained line-flow screening MPLP in `(u, x, r)`. -/
def ccScreeningMplpCost {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ) :
    Fin (N + N + N) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ (0 : ℝ)) (fun i ↦ sgn * G.ptdf i j)) (fun _ ↦ (0 : ℝ)) ∘
    (col3Equiv N).symm

/-- Constraint matrix `A` for the repaired chance-constrained line-flow screening MPLP. -/
def ccScreeningMplpA {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Matrix (Fin (((N + N) + (N + N)) + (N + ((1 + 1) + (M + M))))) (Fin (N + N + N)) ℝ :=
  mkMat (ccRowEquiv N M) (col3Equiv N) (ccRowA G j)

/-- Constant right-hand-side vector `b` for the repaired chance-constrained screening MPLP. -/
noncomputable def ccScreeningMplpB {N M : ℕ} (G : PowerGrid N M) (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (εx εf : ℝ) (j : Fin M) :
    Fin (((N + N) + (N + N)) + (N + ((1 + 1) + (M + M)))) → ℝ :=
  ccRowB G S_cov εx εf j ∘ (ccRowEquiv N M).symm

/-- Parameter coupling matrix `F` for the repaired chance-constrained screening MPLP in `lHat`. -/
def ccScreeningMplpF {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Matrix (Fin (((N + N) + (N + N)) + (N + ((1 + 1) + (M + M))))) (Fin N) ℝ :=
  mkMat (ccRowEquiv N M) (Equiv.refl (Fin N)) (ccRowF G j)

/-- Exact equivalence between MPLP feasibility for `ccScreeningMplp*` and repaired
chance-constrained screening constraints for line `j`. -/
theorem mem_mplpFeasible_ccScreening_iff {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M)
    (lHat : Fin N → ℝ) (y : Fin (N + N + N) → ℝ) :
    y ∈ Optimization.mplpFeasible (ccScreeningMplpA G j) (ccScreeningMplpB G S_cov εx εf j)
      (ccScreeningMplpF G j) lHat ↔
      let uxr := col3Unpack y
      (∀ i, 0 ≤ uxr.1 i ∧ uxr.1 i ≤ 1) ∧
      (∀ i, uxr.1 i * G.genMin i + uxr.2.2 i ≤ uxr.2.1 i ∧
        uxr.2.1 i ≤ uxr.1 i * G.genMax i - uxr.2.2 i) ∧
      (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ uxr.2.2 i) ∧
      (∑ i, uxr.2.1 i - ∑ i, lHat i = 0) ∧
      (∀ k ≠ j, -G.ccEffectiveFlowLimit S_cov εf k ≤ G.lineFlow uxr.2.1 lHat k ∧
        G.lineFlow uxr.2.1 lHat k ≤ G.ccEffectiveFlowLimit S_cov εf k) := by
  rw [ccScreeningMplpA, ccScreeningMplpB, ccScreeningMplpF,
    mem_mplpFeasible_mkMat_iff (ccRowEquiv N M) (col3Equiv N) (Equiv.refl (Fin N))]
  simp only [Sum.forall, Fin.forall_fin_one, Fintype.sum_sum_type, ccRowA, ccRowB, ccRowF,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ite_mul, zero_mul, neg_mul, Finset.sum_const_zero,
    add_zero, zero_add, sum_kdelta_mul, one_mul, Equiv.refl_apply, Finset.sum_neg_distrib]
  simp only [col3Unpack_fst, col3Unpack_snd_fst, col3Unpack_snd_snd]
  rw [ptdf_box_iff]
  refine ⟨fun ⟨⟨⟨hu0, hu1⟩, ⟨hmin, hmax⟩⟩, hres, ⟨hbal1, hbal2⟩, hline⟩ ↦
      ⟨fun i ↦ ⟨by linarith [hu0 i], hu1 i⟩,
       fun i ↦ ⟨by linarith [hmin i], by linarith [hmax i]⟩,
       fun i ↦ by linarith [hres i], by linarith, by simpa [col3Unpack_def] using hline⟩,
    fun ⟨hu, hgen, hres, hbal, hline⟩ ↦
      ⟨⟨⟨fun i ↦ by linarith [(hu i).1], fun i ↦ (hu i).2⟩,
        ⟨fun i ↦ by linarith [(hgen i).1], fun i ↦ by linarith [(hgen i).2]⟩⟩,
       fun i ↦ by linarith [hres i], ⟨by linarith, by linarith⟩,
       by simpa [col3Unpack_def] using hline⟩⟩

/-- Objective identity relating `ccScreeningMplpCost G j sgn ⬝ᵥ y` to
`sgn * G.lineFlow x lHat j`. -/
theorem ccScreeningObj_eq {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ)
    (lHat : Fin N → ℝ) (y : Fin (N + N + N) → ℝ) :
    ccScreeningMplpCost G j sgn ⬝ᵥ y + (-sgn * ∑ i, G.ptdf i j * lHat i) =
      sgn * G.lineFlow (col3Unpack y).2.1 lHat j := by
  rw [dotProduct, ← (col3Equiv N).sum_comp fun x ↦ ccScreeningMplpCost G j sgn x * y x]
  simp only [ccScreeningMplpCost, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, PowerGrid.lineFlow_apply, col3Unpack_snd_fst]
  have hL : -sgn * ∑ i, G.ptdf i j * lHat i = ∑ i, -(sgn * G.ptdf i j * lHat i) := by
    rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hR : sgn * ∑ i, G.ptdf i j * (y (col3Equiv N (Sum.inl (Sum.inr i))) - lHat i) =
      ∑ i, sgn * (G.ptdf i j * (y (col3Equiv N (Sum.inl (Sum.inr i))) - lHat i)) := by
    rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
  rw [hL, hR, ← Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin N)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- LP-relaxed repaired chance-constrained screening feasible set for line `j`. -/
def ccScreeningSet {N M : ℕ} (G : PowerGrid N M) (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (εx εf : ℝ) (j : Fin M) (lHat : Fin N → ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {uxr | (∀ i, 0 ≤ uxr.1 i ∧ uxr.1 i ≤ 1) ∧
    (∀ i, uxr.1 i * G.genMin i + uxr.2.2 i ≤ uxr.2.1 i ∧
      uxr.2.1 i ≤ uxr.1 i * G.genMax i - uxr.2.2 i) ∧
    (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ uxr.2.2 i) ∧
    (∑ i, uxr.2.1 i - ∑ i, lHat i = 0) ∧
    (∀ k ≠ j, -G.ccEffectiveFlowLimit S_cov εf k ≤ G.lineFlow uxr.2.1 lHat k ∧
      G.lineFlow uxr.2.1 lHat k ≤ G.ccEffectiveFlowLimit S_cov εf k)}

/-- Membership characterization for `ccScreeningSet`. -/
@[simp, grind =]
theorem mem_ccScreeningSet_iff {N M : ℕ} (G : PowerGrid N M) (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (εx εf : ℝ) (j : Fin M) (lHat : Fin N → ℝ)
    (uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    uxr ∈ ccScreeningSet G S_cov εx εf j lHat ↔
      (∀ i, 0 ≤ uxr.1 i ∧ uxr.1 i ≤ 1) ∧
      (∀ i, uxr.1 i * G.genMin i + uxr.2.2 i ≤ uxr.2.1 i ∧
        uxr.2.1 i ≤ uxr.1 i * G.genMax i - uxr.2.2 i) ∧
      (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ uxr.2.2 i) ∧
      (∑ i, uxr.2.1 i - ∑ i, lHat i = 0) ∧
      (∀ k ≠ j, -G.ccEffectiveFlowLimit S_cov εf k ≤ G.lineFlow uxr.2.1 lHat k ∧
        G.lineFlow uxr.2.1 lHat k ≤ G.ccEffectiveFlowLimit S_cov εf k) := by rfl

/-- Minimum screened nominal line flow for the repaired chance-constrained UC screening LP. -/
noncomputable def ccScreeningMinFlow {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M) (lHat : Fin N → ℝ) : ℝ :=
  sInf ((fun uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow uxr.2.1 lHat j) ''
    ccScreeningSet G S_cov εx εf j lHat)

/-- Definitional expansion of `ccScreeningMinFlow`. -/
theorem ccScreeningMinFlow_def {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M) (lHat : Fin N → ℝ) :
    ccScreeningMinFlow G S_cov εx εf j lHat =
      sInf ((fun uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow uxr.2.1 lHat j) ''
        ccScreeningSet G S_cov εx εf j lHat) := by rfl

/-- Maximum screened nominal line flow for the repaired chance-constrained UC screening LP. -/
noncomputable def ccScreeningMaxFlow {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M) (lHat : Fin N → ℝ) : ℝ :=
  sSup ((fun uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow uxr.2.1 lHat j) ''
    ccScreeningSet G S_cov εx εf j lHat)

/-- Definitional expansion of `ccScreeningMaxFlow`. -/
theorem ccScreeningMaxFlow_def {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M) (lHat : Fin N → ℝ) :
    ccScreeningMaxFlow G S_cov εx εf j lHat =
      sSup ((fun uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ G.lineFlow uxr.2.1 lHat j) ''
        ccScreeningSet G S_cov εx εf j lHat) := by rfl

/-- Unconditional optimal attainment for the repaired chance-constrained screening MPLP whenever
`ccScreeningSet G S_cov εx εf j lHat` is nonempty. -/
theorem exists_mplpOptSet_nonempty_ccScreening {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M) (sgn : ℝ)
    {lHat : Fin N → ℝ} (hfeas : (ccScreeningSet G S_cov εx εf j lHat).Nonempty) :
    (Optimization.mplpOptSet (ccScreeningMplpCost G j sgn) (ccScreeningMplpA G j)
      (ccScreeningMplpB G S_cov εx εf j) (ccScreeningMplpF G j) lHat).Nonempty := by
  refine Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow ?_ ?_
  · obtain ⟨uxr, huxr⟩ := hfeas
    exact ⟨col3Pack uxr.1 uxr.2.1 uxr.2.2,
      (mem_mplpFeasible_ccScreening_iff G S_cov εx εf j lHat _).mpr (by simpa using huxr)⟩
  · let margin : Fin N → ℝ := fun i ↦
      |G.participation i| * G.totalMismatchStd S_cov *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)
    let B : ℝ := ∑ i, |G.ptdf i j| * (max |G.genMin i| |G.genMax i| + |margin i| + |lHat i|)
    refine ⟨-|sgn| * B - (-sgn * ∑ i, G.ptdf i j * lHat i), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_mplpFeasible_ccScreening_iff] at hy
    obtain ⟨hu, hx, hr, _, _⟩ := hy
    have hx_abs : ∀ i, |(col3Unpack y).2.1 i| ≤ max |G.genMin i| |G.genMax i| + |margin i| := by
      intro i
      have hlo_g : -max |G.genMin i| |G.genMax i| ≤ (col3Unpack y).1 i * G.genMin i := by
        have hmul : |(col3Unpack y).1 i * G.genMin i| ≤ |G.genMin i| := by
          rw [abs_mul, abs_of_nonneg (hu i).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hu i).2
        linarith [neg_le_abs ((col3Unpack y).1 i * G.genMin i), hmul,
          le_max_left |G.genMin i| |G.genMax i|]
      have hhi_g : (col3Unpack y).1 i * G.genMax i ≤ max |G.genMin i| |G.genMax i| := by
        have hmul : |(col3Unpack y).1 i * G.genMax i| ≤ |G.genMax i| := by
          rw [abs_mul, abs_of_nonneg (hu i).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hu i).2
        linarith [le_abs_self ((col3Unpack y).1 i * G.genMax i), hmul,
          le_max_right |G.genMin i| |G.genMax i|]
      have hm_lo : -|margin i| ≤ margin i := neg_abs_le (margin i)
      have hm_hi : margin i ≤ |margin i| := le_abs_self (margin i)
      exact abs_le.mpr
        ⟨by linarith [(hx i).1, hr i, hlo_g, hm_lo],
         by linarith [(hx i).2, hr i, hhi_g, hm_hi]⟩
    have hflow : |G.lineFlow (col3Unpack y).2.1 lHat j| ≤ B := by
      rw [PowerGrid.lineFlow_apply]
      calc |∑ i, G.ptdf i j * ((col3Unpack y).2.1 i - lHat i)|
          ≤ ∑ i, |G.ptdf i j * ((col3Unpack y).2.1 i - lHat i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |(col3Unpack y).2.1 i - lHat i|
                ≤ |(col3Unpack y).2.1 i| + |lHat i| := abs_sub _ _
              _ ≤ max |G.genMin i| |G.genMax i| + |margin i| + |lHat i| :=
                  add_le_add (hx_abs i) le_rfl
    have hobj : ccScreeningMplpCost G j sgn ⬝ᵥ y =
        sgn * G.lineFlow (col3Unpack y).2.1 lHat j - (-sgn * ∑ i, G.ptdf i j * lHat i) :=
      eq_sub_of_add_eq (ccScreeningObj_eq G j sgn lHat y)
    have hmul : -|sgn| * B ≤ sgn * G.lineFlow (col3Unpack y).2.1 lHat j := by
      have habs : |sgn * G.lineFlow (col3Unpack y).2.1 lHat j| ≤ |sgn| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hflow (abs_nonneg sgn)
      linarith [neg_le_abs (sgn * G.lineFlow (col3Unpack y).2.1 lHat j), habs]
    linarith

/-- Piecewise affinity of `ccScreeningMinFlow` and `ccScreeningMaxFlow` over any convex parameter
region `ΘHat` on which `ccScreeningSet G S_cov εx εf j lHat` is nonempty. -/
theorem ccScreening_piecewiseAffine {N M : ℕ} (G : PowerGrid N M)
    (S_cov : Matrix (Fin N) (Fin N) ℝ) (εx εf : ℝ) (j : Fin M)
    {ΘHat : Set (Fin N → ℝ)} (hΘ : Convex ℝ ΘHat)
    (hfeas : ∀ lHat ∈ ΘHat, (ccScreeningSet G S_cov εx εf j lHat).Nonempty) :
    PiecewiseAffineBounds (ccScreeningMplpCost G j 1) (ccScreeningMplpCost G j (-1))
      (ccScreeningMplpA G j) (ccScreeningMplpB G S_cov εx εf j) (ccScreeningMplpF G j)
      ΘHat (ccScreeningMinFlow G S_cov εx εf j) (ccScreeningMaxFlow G S_cov εx εf j) :=
  piecewiseAffine_ptdf_screening G j (fun uxr ↦ col3Pack uxr.1 uxr.2.1 uxr.2.2) col3Unpack
    col3Unpack_pack (ccScreeningMplpCost G j 1) (ccScreeningMplpCost G j (-1))
    (ccScreeningMplpA G j) (ccScreeningMplpB G S_cov εx εf j) (ccScreeningMplpF G j) hΘ
    (ccScreeningSet G S_cov εx εf j) (fun lHat uxr ↦ G.lineFlow uxr.2.1 lHat j)
    (mem_mplpFeasible_ccScreening_iff G S_cov εx εf j)
    (fun lHat y ↦ by simpa [ptdfOffsetAffine_apply] using ccScreeningObj_eq G j 1 lHat y)
    (fun lHat y ↦ by simpa [ptdfOffsetAffine_apply] using ccScreeningObj_eq G j (-1) lHat y)
    (fun lHat hl ↦ exists_mplpOptSet_nonempty_ccScreening G S_cov εx εf j 1 (hfeas lHat hl))
    (fun lHat hl ↦ exists_mplpOptSet_nonempty_ccScreening G S_cov εx εf j (-1) (hfeas lHat hl))

end ChanceConstrainedScreeningMplp

/-! ### Robust UC Screening MPLP -/

section RobustScreeningMplp

/-- Row index type for the robust line-flow screening MPLP. -/
abbrev RoRowIdx (N M : ℕ) :=
  ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ⊕ ((Fin N ⊕ Fin N) ⊕ (Fin 1 ⊕ Fin 1) ⊕ (Fin M ⊕ Fin M))

/-- Row equivalence for the robust line-flow screening MPLP. -/
def roRowEquiv (N M : ℕ) :
    RoRowIdx N M ≃ Fin (((N + N) + (N + N)) + ((N + N) + ((1 + 1) + (M + M)))) :=
  sumFinEquiv (sumFinEquiv (pairFinEquiv N N) (pairFinEquiv N N))
    (sumFinEquiv (pairFinEquiv N N) (sumFinEquiv (pairFinEquiv 1 1) (pairFinEquiv M M)))

/-- Constraint matrix entries for robust line-flow screening. -/
def roRowA {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    RoRowIdx N M → (Fin N ⊕ Fin N) ⊕ Fin N → ℝ
  | Sum.inl (Sum.inl (Sum.inl i)) => Sum.elim (Sum.elim (kdelta i (-1)) 0) 0
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.elim (Sum.elim (kdelta i 1) 0) 0
  | Sum.inl (Sum.inr (Sum.inl i)) => Sum.elim (Sum.elim (kdelta i (G.genMin i)) (kdelta i (-1))) 0
  | Sum.inl (Sum.inr (Sum.inr i)) => Sum.elim (Sum.elim (kdelta i (-G.genMax i)) (kdelta i 1)) 0
  | Sum.inr (Sum.inl (Sum.inl i)) => Sum.elim 0 (kdelta i 1)
  | Sum.inr (Sum.inl (Sum.inr i)) => Sum.elim 0 (kdelta i (-1))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => Sum.elim (Sum.elim 0 (fun _ ↦ 1)) (fun _ ↦ 1)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => Sum.elim (Sum.elim 0 (fun _ ↦ -1)) (fun _ ↦ -1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      Sum.elim (Sum.elim 0 (fun i' ↦ if k = j then 0 else -G.ptdf i' k))
        (fun i' ↦ if k = j then 0 else -G.ptdf i' k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) =>
      Sum.elim (Sum.elim 0 (fun i' ↦ if k = j then 0 else G.ptdf i' k))
        (fun i' ↦ if k = j then 0 else G.ptdf i' k)

/-- Constant RHS entries for robust line-flow screening. -/
def roRowB {N M : ℕ} (G : PowerGrid N M) (j : Fin M) : RoRowIdx N M → ℝ
  | Sum.inl (Sum.inl (Sum.inl _)) => 0
  | Sum.inl (Sum.inl (Sum.inr _)) => 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => if k = j then 0 else G.flowLimit k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => if k = j then 0 else G.flowLimit k

/-- Parameter coupling entries for robust line-flow screening. -/
def roRowF {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ) (j : Fin M) :
    RoRowIdx N M → Fin N → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (Sum.inl i)) => kdelta i (1 - β₁ i)
  | Sum.inr (Sum.inl (Sum.inr i)) => kdelta i (β₂ i - 1)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => fun _ ↦ 1
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => fun _ ↦ -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => fun i' ↦ if k = j then 0 else -G.ptdf i' k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => fun i' ↦ if k = j then 0 else G.ptdf i' k

/-- Cost vector for the robust line-flow screening MPLP in variables `(u, x', ω)`. -/
def roScreeningMplpCost {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ) :
    Fin (N + N + N) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ (0 : ℝ)) (fun i ↦ sgn * G.ptdf i j)) (fun i ↦ sgn * G.ptdf i j) ∘
    (col3Equiv N).symm

/-- Constraint matrix `A` for the robust line-flow screening MPLP. -/
def roScreeningMplpA {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Matrix (Fin (((N + N) + (N + N)) + ((N + N) + ((1 + 1) + (M + M))))) (Fin (N + N + N)) ℝ :=
  mkMat (roRowEquiv N M) (col3Equiv N) (roRowA G j)

/-- Constant right-hand-side vector `b` for the robust line-flow screening MPLP. -/
def roScreeningMplpB {N M : ℕ} (G : PowerGrid N M) (j : Fin M) :
    Fin (((N + N) + (N + N)) + ((N + N) + ((1 + 1) + (M + M)))) → ℝ :=
  roRowB G j ∘ (roRowEquiv N M).symm

/-- Parameter coupling matrix `F` for the robust line-flow screening MPLP in `lHat`. -/
def roScreeningMplpF {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ) (j : Fin M) :
    Matrix (Fin (((N + N) + (N + N)) + ((N + N) + ((1 + 1) + (M + M))))) (Fin N) ℝ :=
  mkMat (roRowEquiv N M) (Equiv.refl (Fin N)) (roRowF G β₁ β₂ j)

/-- Exact equivalence between MPLP feasibility for `roScreeningMplp*` and robust UC screening
constraints for line `j`. -/
theorem mem_mplpFeasible_roScreening_iff {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) (lHat : Fin N → ℝ) (y : Fin (N + N + N) → ℝ) :
    y ∈ Optimization.mplpFeasible (roScreeningMplpA G j) (roScreeningMplpB G j)
      (roScreeningMplpF G β₁ β₂ j) lHat ↔
      let uxω := col3Unpack y
      (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
      (∀ i, uxω.1 i * G.genMin i ≤ uxω.2.1 i ∧ uxω.2.1 i ≤ uxω.1 i * G.genMax i) ∧
      uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
      (∑ i, uxω.2.1 i - ∑ i, (lHat i - uxω.2.2 i) = 0) ∧
      (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ∧
        G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ≤ G.flowLimit k) := by
  rw [roScreeningMplpA, roScreeningMplpB, roScreeningMplpF,
    mem_mplpFeasible_mkMat_iff (roRowEquiv N M) (col3Equiv N) (Equiv.refl (Fin N))]
  simp only [Sum.forall, Fin.forall_fin_one, Fintype.sum_sum_type, roRowA, roRowB, roRowF,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ite_mul, zero_mul, neg_mul, Finset.sum_const_zero,
    add_zero, zero_add, sum_kdelta_mul, one_mul, Equiv.refl_apply, Finset.sum_neg_distrib,
    mem_boxUncertaintySet_iff]
  simp only [col3Unpack_fst, col3Unpack_snd_fst, col3Unpack_snd_snd]
  rw [ptdf_ro_box_iff]
  have hbal_eq :
      (∑ i, y (col3Equiv N (Sum.inl (Sum.inr i))) - ∑ i, (lHat i - y (col3Equiv N (Sum.inr i)))) =
        (∑ i, y (col3Equiv N (Sum.inl (Sum.inr i))) + ∑ i, y (col3Equiv N (Sum.inr i))) -
          ∑ i, lHat i := by
    simp_rw [Finset.sum_sub_distrib]
    ring
  refine ⟨fun ⟨⟨⟨hu0, hu1⟩, ⟨hmin, hmax⟩⟩, ⟨hbox1, hbox2⟩, ⟨hbal1, hbal2⟩, hline⟩ ↦
      ⟨fun i ↦ ⟨by linarith [hu0 i], hu1 i⟩,
       fun i ↦ ⟨by linarith [hmin i], by linarith [hmax i]⟩,
       fun i ↦ ⟨by linarith [hbox1 i], by linarith [hbox2 i]⟩,
       by rw [hbal_eq]; linarith, by simpa [col3Unpack_def] using hline⟩,
    fun ⟨hu, hgen, hbox, hbal, hline⟩ ↦
      ⟨⟨⟨fun i ↦ by linarith [(hu i).1], fun i ↦ (hu i).2⟩,
        ⟨fun i ↦ by linarith [(hgen i).1], fun i ↦ by linarith [(hgen i).2]⟩⟩,
       ⟨fun i ↦ by linarith [(hbox i).1], fun i ↦ by linarith [(hbox i).2]⟩,
       ⟨by rw [hbal_eq] at hbal; linarith, by rw [hbal_eq] at hbal; linarith⟩,
       by simpa [col3Unpack_def] using hline⟩⟩

/-- Objective identity relating `roScreeningMplpCost G j sgn ⬝ᵥ y` to
`sgn * G.lineFlow x' (lHat - ω) j`. -/
theorem roScreeningObj_eq {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ)
    (lHat : Fin N → ℝ) (y : Fin (N + N + N) → ℝ) :
    roScreeningMplpCost G j sgn ⬝ᵥ y + (-sgn * ∑ i, G.ptdf i j * lHat i) =
      sgn * G.lineFlow (col3Unpack y).2.1 (lHat - (col3Unpack y).2.2) j := by
  rw [dotProduct, ← (col3Equiv N).sum_comp fun x ↦ roScreeningMplpCost G j sgn x * y x]
  simp only [roScreeningMplpCost, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    PowerGrid.lineFlow_apply, col3Unpack_snd_fst, col3Unpack_snd_snd, Pi.sub_apply]
  have hL : -sgn * ∑ i, G.ptdf i j * lHat i = ∑ i, -(sgn * G.ptdf i j * lHat i) := by
    rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hR :
      sgn * ∑ i, G.ptdf i j * (y (col3Equiv N (Sum.inl (Sum.inr i))) -
        (lHat i - y (col3Equiv N (Sum.inr i)))) =
      ∑ i, sgn * (G.ptdf i j * (y (col3Equiv N (Sum.inl (Sum.inr i))) -
        (lHat i - y (col3Equiv N (Sum.inr i))))) := by
    rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
  rw [hL, hR]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- LP-relaxed robust UC screening feasible set for line `j`. -/
def roScreeningSet {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ) (j : Fin M)
    (lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {uxω | (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
    (∀ i, uxω.1 i * G.genMin i ≤ uxω.2.1 i ∧ uxω.2.1 i ≤ uxω.1 i * G.genMax i) ∧
    uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
    (∑ i, uxω.2.1 i - ∑ i, (lHat i - uxω.2.2 i) = 0) ∧
    (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ∧
      G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ≤ G.flowLimit k)}

/-- Membership characterization for `roScreeningSet`. -/
@[simp, grind =]
theorem mem_roScreeningSet_iff {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ) (j : Fin M)
    (lHat : Fin N → ℝ) (uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    uxω ∈ roScreeningSet G β₁ β₂ j lHat ↔
      (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
      (∀ i, uxω.1 i * G.genMin i ≤ uxω.2.1 i ∧ uxω.2.1 i ≤ uxω.1 i * G.genMax i) ∧
      uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
      (∑ i, uxω.2.1 i - ∑ i, (lHat i - uxω.2.2 i) = 0) ∧
      (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ∧
        G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ≤ G.flowLimit k) := by rfl

/-- Minimum screened line flow for the robust UC screening LP. -/
noncomputable def roScreeningMinFlow {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) (lHat : Fin N → ℝ) : ℝ :=
  sInf ((fun uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
    G.lineFlow uxω.2.1 (lHat - uxω.2.2) j) '' roScreeningSet G β₁ β₂ j lHat)

/-- Definitional expansion of `roScreeningMinFlow`. -/
theorem roScreeningMinFlow_def {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) (lHat : Fin N → ℝ) :
    roScreeningMinFlow G β₁ β₂ j lHat =
      sInf ((fun uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        G.lineFlow uxω.2.1 (lHat - uxω.2.2) j) '' roScreeningSet G β₁ β₂ j lHat) := by rfl

/-- Maximum screened line flow for the robust UC screening LP. -/
noncomputable def roScreeningMaxFlow {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) (lHat : Fin N → ℝ) : ℝ :=
  sSup ((fun uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
    G.lineFlow uxω.2.1 (lHat - uxω.2.2) j) '' roScreeningSet G β₁ β₂ j lHat)

/-- Definitional expansion of `roScreeningMaxFlow`. -/
theorem roScreeningMaxFlow_def {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) (lHat : Fin N → ℝ) :
    roScreeningMaxFlow G β₁ β₂ j lHat =
      sSup ((fun uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        G.lineFlow uxω.2.1 (lHat - uxω.2.2) j) '' roScreeningSet G β₁ β₂ j lHat) := by rfl

/-- Unconditional optimal attainment for the robust screening MPLP whenever
`roScreeningSet G β₁ β₂ j lHat` is nonempty. -/
theorem exists_mplpOptSet_nonempty_roScreening {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) (sgn : ℝ) {lHat : Fin N → ℝ}
    (hfeas : (roScreeningSet G β₁ β₂ j lHat).Nonempty) :
    (Optimization.mplpOptSet (roScreeningMplpCost G j sgn) (roScreeningMplpA G j)
      (roScreeningMplpB G j) (roScreeningMplpF G β₁ β₂ j) lHat).Nonempty := by
  refine Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow ?_ ?_
  · obtain ⟨uxω, huxω⟩ := hfeas
    exact ⟨col3Pack uxω.1 uxω.2.1 uxω.2.2,
      (mem_mplpFeasible_roScreening_iff G β₁ β₂ j lHat _).mpr (by simpa using huxω)⟩
  · let B : ℝ := ∑ i, |G.ptdf i j| *
      (max |G.genMin i| |G.genMax i| + max |β₁ i * lHat i| |β₂ i * lHat i|)
    refine ⟨-|sgn| * B - (-sgn * ∑ i, G.ptdf i j * lHat i), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_mplpFeasible_roScreening_iff] at hy
    obtain ⟨hu, hx, hbox, _, _⟩ := hy
    rw [mem_boxUncertaintySet_iff] at hbox
    have hlω_abs : ∀ i, |lHat i - (col3Unpack y).2.2 i| ≤
        max |β₁ i * lHat i| |β₂ i * lHat i| := by
      intro i
      have hbi := hbox i
      exact abs_le.mpr
        ⟨le_trans (neg_le_neg (le_max_left _ _))
          (le_trans (neg_abs_le (β₁ i * lHat i)) hbi.1),
         le_trans hbi.2
          (le_trans (le_abs_self (β₂ i * lHat i)) (le_max_right _ _))⟩
    have hflow : |G.lineFlow (col3Unpack y).2.1 (lHat - (col3Unpack y).2.2) j| ≤ B := by
      rw [PowerGrid.lineFlow_apply]
      calc |∑ i, G.ptdf i j * ((col3Unpack y).2.1 i - (lHat - (col3Unpack y).2.2) i)|
          ≤ ∑ i, |G.ptdf i j * ((col3Unpack y).2.1 i - (lHat - (col3Unpack y).2.2) i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, Pi.sub_apply]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |(col3Unpack y).2.1 i - (lHat i - (col3Unpack y).2.2 i)|
                ≤ |(col3Unpack y).2.1 i| + |lHat i - (col3Unpack y).2.2 i| := abs_sub _ _
              _ ≤ max |G.genMin i| |G.genMax i| + max |β₁ i * lHat i| |β₂ i * lHat i| :=
                  add_le_add (abs_unit_mul_le_max (hu i).1 (hu i).2 (hx i).1 (hx i).2)
                    (hlω_abs i)
    have hobj : roScreeningMplpCost G j sgn ⬝ᵥ y =
        sgn * G.lineFlow (col3Unpack y).2.1 (lHat - (col3Unpack y).2.2) j -
          (-sgn * ∑ i, G.ptdf i j * lHat i) :=
      eq_sub_of_add_eq (roScreeningObj_eq G j sgn lHat y)
    have hmul : -|sgn| * B ≤ sgn * G.lineFlow (col3Unpack y).2.1 (lHat - (col3Unpack y).2.2) j := by
      have habs : |sgn * G.lineFlow (col3Unpack y).2.1 (lHat - (col3Unpack y).2.2) j| ≤
          |sgn| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hflow (abs_nonneg sgn)
      linarith [neg_le_abs (sgn * G.lineFlow (col3Unpack y).2.1 (lHat - (col3Unpack y).2.2) j),
        habs]
    linarith

/-- Piecewise affinity of `roScreeningMinFlow` and `roScreeningMaxFlow` over any convex parameter
region `ΘHat` on which `roScreeningSet G β₁ β₂ j lHat` is nonempty. -/
theorem roScreening_piecewiseAffine {N M : ℕ} (G : PowerGrid N M) (β₁ β₂ : Fin N → ℝ)
    (j : Fin M) {ΘHat : Set (Fin N → ℝ)} (hΘ : Convex ℝ ΘHat)
    (hfeas : ∀ lHat ∈ ΘHat, (roScreeningSet G β₁ β₂ j lHat).Nonempty) :
    PiecewiseAffineBounds (roScreeningMplpCost G j 1) (roScreeningMplpCost G j (-1))
      (roScreeningMplpA G j) (roScreeningMplpB G j) (roScreeningMplpF G β₁ β₂ j)
      ΘHat (roScreeningMinFlow G β₁ β₂ j) (roScreeningMaxFlow G β₁ β₂ j) :=
  piecewiseAffine_ptdf_screening G j (fun uxω ↦ col3Pack uxω.1 uxω.2.1 uxω.2.2) col3Unpack
    col3Unpack_pack (roScreeningMplpCost G j 1) (roScreeningMplpCost G j (-1))
    (roScreeningMplpA G j) (roScreeningMplpB G j) (roScreeningMplpF G β₁ β₂ j) hΘ
    (roScreeningSet G β₁ β₂ j) (fun lHat uxω ↦ G.lineFlow uxω.2.1 (lHat - uxω.2.2) j)
    (mem_mplpFeasible_roScreening_iff G β₁ β₂ j)
    (fun lHat y ↦ by simpa [ptdfOffsetAffine_apply] using roScreeningObj_eq G j 1 lHat y)
    (fun lHat y ↦ by simpa [ptdfOffsetAffine_apply] using roScreeningObj_eq G j (-1) lHat y)
    (fun lHat hl ↦ exists_mplpOptSet_nonempty_roScreening G β₁ β₂ j 1 (hfeas lHat hl))
    (fun lHat hl ↦ exists_mplpOptSet_nonempty_roScreening G β₁ β₂ j (-1) (hfeas lHat hl))

end RobustScreeningMplp

/-! ### Non-Vacuity and Non-Constant Piecewise Affinity Witness on `twoBusGrid` -/

section TwoBusMplpWitness

private lemma twoBusGrid_genMin' : twoBusGrid.genMin = ![0, 0] := rfl
private lemma twoBusGrid_genMax' : twoBusGrid.genMax = ![8, 8] := rfl
private lemma twoBusGrid_ptdf' : twoBusGrid.ptdf = Matrix.of ![![1], ![0]] := rfl
private lemma twoBusForecast_eq' : twoBusForecast = ![5, 5] := rfl

private lemma twoBus_detScreeningMaxFlow_eq (lHat : Fin 2 → ℝ)
    (hl0 : 4 ≤ lHat 0 ∧ lHat 0 ≤ 6) (hl1 : 4 ≤ lHat 1 ∧ lHat 1 ≤ 6) :
    detScreeningMaxFlow twoBusGrid 0 lHat = min (8 - lHat 0) (lHat 1) := by
  let xStar : Fin 2 → ℝ := ![min 8 (lHat 0 + lHat 1), lHat 0 + lHat 1 - min 8 (lHat 0 + lHat 1)]
  have hmem : (![1, 1], xStar) ∈ detScreeningSet twoBusGrid 0 lHat := by
    rw [mem_detScreeningSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩
    · rw [Fin.forall_fin_two, twoBusGrid_genMin', twoBusGrid_genMax']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, xStar]
      have hmin_ge0 : (0 : ℝ) ≤ min 8 (lHat 0 + lHat 1) :=
        le_min (by norm_num) (by linarith [hl0.1, hl1.1])
      have hmin_le8 : min 8 (lHat 0 + lHat 1) ≤ 8 := min_le_left _ _
      have hmin_le_sum : min 8 (lHat 0 + lHat 1) ≤ lHat 0 + lHat 1 := min_le_right _ _
      have hmin_ge8 : (8 : ℝ) ≤ min 8 (lHat 0 + lHat 1) :=
        le_min le_rfl (by linarith [hl0.1, hl1.1])
      exact ⟨⟨hmin_ge0, hmin_le8⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [Fin.sum_univ_two, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hval : twoBusGrid.lineFlow xStar lHat 0 = min (8 - lHat 0) (lHat 1) := by
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf', Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, xStar]
    rw [← min_sub_sub_right, add_sub_cancel_left]
  have hgreat : IsGreatest
      ((fun ux : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ twoBusGrid.lineFlow ux.2 lHat 0) ''
        detScreeningSet twoBusGrid 0 lHat) (min (8 - lHat 0) (lHat 1)) := by
    refine ⟨⟨(![1, 1], xStar), hmem, hval⟩, ?_⟩
    rintro _ ⟨ux, hux, rfl⟩
    rw [mem_detScreeningSet_iff] at hux
    obtain ⟨hu, hx, hbal, _⟩ := hux
    have hu0 := (hu 0).2
    have hu1 := (hu 1).1
    have hx0 := (hx 0).2
    have hx1 := (hx 1).1
    rw [twoBusGrid_genMax'] at hx0
    rw [twoBusGrid_genMin'] at hx1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at hx0 hx1
    have hx0_le : ux.2 0 ≤ 8 := by nlinarith
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hbal
    dsimp only
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf', Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero]
    exact le_min (by linarith) (by linarith)
  exact hgreat.csSup_eq

/-- **Two-Bus Deterministic Screening MPLP Witness**: over the convex forecast box
`ΘHat = [4, 6]²`, `detScreeningSet twoBusGrid 0 lHat` is nonempty everywhere,
`detScreening_piecewiseAffine` certifies `PiecewiseAffineBounds`, and `detScreeningMaxFlow` exhibits
strictly non-constant piecewise-affine values `3` at `![5, 5]` and `2` at `![6, 4]`. -/
theorem twoBus_detScreening_piecewiseAffine_witness :
    let ΘHat : Set (Fin 2 → ℝ) := {lHat | ∀ i, 4 ≤ lHat i ∧ lHat i ≤ 6}
    IsPowerGrid twoBusGrid ∧
      Convex ℝ ΘHat ∧
      ΘHat.Nonempty ∧
      (∀ lHat ∈ ΘHat, (detScreeningSet twoBusGrid 0 lHat).Nonempty) ∧
      PiecewiseAffineBounds (detScreeningMplpCost twoBusGrid 0 1)
        (detScreeningMplpCost twoBusGrid 0 (-1)) (detScreeningMplpA twoBusGrid 0)
        (detScreeningMplpB twoBusGrid 0) (detScreeningMplpF twoBusGrid 0) ΘHat
        (detScreeningMinFlow twoBusGrid 0) (detScreeningMaxFlow twoBusGrid 0) ∧
      detScreeningMaxFlow twoBusGrid 0 twoBusForecast = 3 ∧
      detScreeningMaxFlow twoBusGrid 0 ![6, 4] = 2 := by
  intro ΘHat
  have hΘ : Convex ℝ ΘHat := by
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab i
    have hxi := hx i
    have hyi := hy i
    refine ⟨?_, ?_⟩
    · calc (4 : ℝ) = a * 4 + b * 4 := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x i + b * y i :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.1 ha) (mul_le_mul_of_nonneg_left hyi.1 hb)
    · calc a * x i + b * y i ≤ a * 6 + b * 6 :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha) (mul_le_mul_of_nonneg_left hyi.2 hb)
        _ = 6 := by rw [← add_mul, hab, one_mul]
  have hne : ΘHat.Nonempty := ⟨twoBusForecast, fun i ↦ by
    rw [twoBusForecast_eq']
    fin_cases i <;> norm_num⟩
  have hfeas : ∀ lHat ∈ ΘHat, (detScreeningSet twoBusGrid 0 lHat).Nonempty := by
    intro lHat hl
    refine ⟨(![1, 1], lHat), (mem_detScreeningSet_iff twoBusGrid 0 lHat _).mpr ?_⟩
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, by simp,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩
    rw [Fin.forall_fin_two, twoBusGrid_genMin', twoBusGrid_genMax']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact ⟨⟨by linarith [(hl 0).1], by linarith [(hl 0).2]⟩,
      ⟨by linarith [(hl 1).1], by linarith [(hl 1).2]⟩⟩
  have hpwa := detScreening_piecewiseAffine twoBusGrid 0 hΘ hfeas
  have hf1 : detScreeningMaxFlow twoBusGrid 0 twoBusForecast = 3 := by
    rw [twoBusForecast_eq', twoBus_detScreeningMaxFlow_eq ![5, 5] (by norm_num) (by norm_num)]
    norm_num
  have hf2 : detScreeningMaxFlow twoBusGrid 0 ![6, 4] = 2 := by
    rw [twoBus_detScreeningMaxFlow_eq ![6, 4] (by norm_num) (by norm_num)]
    norm_num
  exact ⟨inferInstance, hΘ, hne, hfeas, hpwa, hf1, hf2⟩

private lemma twoBusGrid_participation' : twoBusGrid.participation = ![1 / 2, 1 / 2] := rfl
private lemma twoBusBetaLo' : twoBusBetaLo = ![2 / 5, 2 / 5] := rfl
private lemma twoBusBetaHi' : twoBusBetaHi = ![8 / 5, 8 / 5] := rfl

private lemma twoBus_ccScreeningMaxFlow_eq (lHat : Fin 2 → ℝ)
    (hl0 : 4 ≤ lHat 0 ∧ lHat 0 ≤ 6) (hl1 : 4 ≤ lHat 1 ∧ lHat 1 ≤ 6) :
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    ccScreeningMaxFlow twoBusGrid 1 ε ε 0 lHat = min (8 - √2 / 2 - lHat 0) (lHat 1 - √2 / 2) := by
  intro ε
  have hcdf_pos : 0 < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hq : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) = 1 := by
    have h1ε : 1 - ε = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by ring
    rw [h1ε]
    exact MeasureTheory.Measure.quantile_cdf (ProbabilityTheory.gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      ⟨hcdf_pos, hcdf_lt⟩
  have hres : ∀ i, |twoBusGrid.participation i| * twoBusGrid.totalMismatchStd 1 *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) = √2 / 2 := by
    intro i
    rw [twoBus_ccFeasible_witness.1, hq, twoBusGrid_participation']
    fin_cases i <;> norm_num <;> ring
  have hsqrt_le : √2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  let s := √2 / 2
  have hs_le : s ≤ 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let x₀ := min (8 - s) (lHat 0 + lHat 1 - s)
  let xStar : Fin 2 → ℝ := ![x₀, lHat 0 + lHat 1 - x₀]
  let rStar : Fin 2 → ℝ := ![s, s]
  have hx₀_ge : s ≤ x₀ := le_min (by linarith) (by linarith [hl0.1, hl1.1])
  have hx₀_le : x₀ ≤ 8 - s := min_le_left _ _
  have hx₀_sum : x₀ ≤ lHat 0 + lHat 1 - s := min_le_right _ _
  have hx₁_ge : s ≤ lHat 0 + lHat 1 - x₀ := by linarith
  have hx₁_le : lHat 0 + lHat 1 - x₀ ≤ 8 - s := by
    have : 8 - s ≤ lHat 0 + lHat 1 - s := by linarith [hl0.1, hl1.1]
    have hx₀_eq : x₀ = 8 - s := min_eq_left this
    rw [hx₀_eq]
    linarith [hl0.2, hl1.2]
  have hmem : (![1, 1], xStar, rStar) ∈ ccScreeningSet twoBusGrid 1 ε ε 0 lHat := by
    rw [mem_ccScreeningSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩
    · rw [Fin.forall_fin_two, twoBusGrid_genMin', twoBusGrid_genMax']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, zero_add, xStar,
        rStar]
      exact ⟨⟨hx₀_ge, hx₀_le⟩, ⟨hx₁_ge, hx₁_le⟩⟩
    · intro i
      rw [hres i]
      fin_cases i <;> simp [rStar, s]
    · simp only [Fin.sum_univ_two, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hval : twoBusGrid.lineFlow xStar lHat 0 = min (8 - s - lHat 0) (lHat 1 - s) := by
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf', Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, xStar, x₀]
    rw [← min_sub_sub_right]
    congr 1
    ring
  have hgreat : IsGreatest
      ((fun uxr : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        twoBusGrid.lineFlow uxr.2.1 lHat 0) '' ccScreeningSet twoBusGrid 1 ε ε 0 lHat)
      (min (8 - s - lHat 0) (lHat 1 - s)) := by
    refine ⟨⟨(![1, 1], xStar, rStar), hmem, hval⟩, ?_⟩
    rintro _ ⟨uxr, huxr, rfl⟩
    rw [mem_ccScreeningSet_iff] at huxr
    obtain ⟨hu, hx, hr, hbal, _⟩ := huxr
    have hu0 := (hu 0).2
    have hx0 := (hx 0).2
    have hx1 := (hx 1).1
    have hr0 := hr 0
    have hr1 := hr 1
    rw [hres 0] at hr0
    rw [hres 1] at hr1
    rw [twoBusGrid_genMax'] at hx0
    rw [twoBusGrid_genMin'] at hx1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hx0 hx1
    have hx0_le : uxr.2.1 0 ≤ 8 - s := by dsimp [s]; nlinarith
    have hx1_ge : s ≤ uxr.2.1 1 := by dsimp [s]; linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hbal
    dsimp only
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf', Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero]
    exact le_min (by linarith) (by linarith)
  exact hgreat.csSup_eq

/-- **Two-Bus CC-Screening MPLP Witness**: over `ΘHat = [4, 6]²` with covariance `I₂` and
confidence level `1 - ε = Φ(1)`, `ccScreeningSet` is nonempty everywhere,
`ccScreening_piecewiseAffine` certifies `PiecewiseAffineBounds`, and `ccScreeningMaxFlow` evaluates
to strictly distinct values `3 - √2 / 2` at `twoBusForecast` and `2 - √2 / 2` at `![6, 4]`. -/
theorem twoBus_ccScreening_piecewiseAffine_witness :
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    let ΘHat : Set (Fin 2 → ℝ) := {lHat | ∀ i, 4 ≤ lHat i ∧ lHat i ≤ 6}
    (∀ lHat ∈ ΘHat, (ccScreeningSet twoBusGrid 1 ε ε 0 lHat).Nonempty) ∧
      PiecewiseAffineBounds (ccScreeningMplpCost twoBusGrid 0 1)
        (ccScreeningMplpCost twoBusGrid 0 (-1)) (ccScreeningMplpA twoBusGrid 0)
        (ccScreeningMplpB twoBusGrid 1 ε ε 0) (ccScreeningMplpF twoBusGrid 0) ΘHat
        (ccScreeningMinFlow twoBusGrid 1 ε ε 0) (ccScreeningMaxFlow twoBusGrid 1 ε ε 0) ∧
      ccScreeningMaxFlow twoBusGrid 1 ε ε 0 twoBusForecast = 3 - √2 / 2 ∧
      ccScreeningMaxFlow twoBusGrid 1 ε ε 0 ![6, 4] = 2 - √2 / 2 := by
  intro ε ΘHat
  have hΘ : Convex ℝ ΘHat := by
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab i
    simp only [ΘHat, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩
  have hcdf_pos : 0 < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hq : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) = 1 := by
    have h1ε : 1 - ε = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by ring
    rw [h1ε]
    exact MeasureTheory.Measure.quantile_cdf (ProbabilityTheory.gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      ⟨hcdf_pos, hcdf_lt⟩
  have hsqrt_le : √2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hfeas : ∀ lHat ∈ ΘHat, (ccScreeningSet twoBusGrid 1 ε ε 0 lHat).Nonempty := by
    intro lHat hl
    refine ⟨(![1, 1], lHat, ![√2 / 2, √2 / 2]), (mem_ccScreeningSet_iff _ _ _ _ _ _ _).mpr ?_⟩
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, by simp,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩
    · rw [Fin.forall_fin_two, twoBusGrid_genMin', twoBusGrid_genMax']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, zero_add]
      exact ⟨⟨by linarith [(hl 0).1], by linarith [(hl 0).2]⟩,
        ⟨by linarith [(hl 1).1], by linarith [(hl 1).2]⟩⟩
    · intro i
      rw [twoBus_ccFeasible_witness.1, hq, twoBusGrid_participation']
      fin_cases i <;> norm_num <;> linarith
  have hpwa := ccScreening_piecewiseAffine twoBusGrid 1 ε ε 0 hΘ hfeas
  have hf1 : ccScreeningMaxFlow twoBusGrid 1 ε ε 0 twoBusForecast = 3 - √2 / 2 := by
    rw [twoBusForecast_eq', twoBus_ccScreeningMaxFlow_eq ![5, 5] (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [min_eq_left (by linarith)]
    ring
  have hf2 : ccScreeningMaxFlow twoBusGrid 1 ε ε 0 ![6, 4] = 2 - √2 / 2 := by
    rw [twoBus_ccScreeningMaxFlow_eq ![6, 4] (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [min_eq_left (by linarith)]
    ring
  exact ⟨hfeas, hpwa, hf1, hf2⟩

private lemma twoBus_roScreeningMaxFlow_eq (lHat : Fin 2 → ℝ)
    (hl0 : 4 ≤ lHat 0 ∧ lHat 0 ≤ 6) (hl1 : 4 ≤ lHat 1 ∧ lHat 1 ≤ 6) :
    roScreeningMaxFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0 lHat = 8 - (2 / 5) * lHat 0 := by
  let lStar : Fin 2 → ℝ := ![(2 / 5) * lHat 0, (8 / 5) * lHat 1]
  let xStar : Fin 2 → ℝ := ![8, (2 / 5) * lHat 0 + (8 / 5) * lHat 1 - 8]
  let ωStar : Fin 2 → ℝ := lHat - lStar
  have hmem : (![1, 1], xStar, ωStar) ∈
      roScreeningSet twoBusGrid twoBusBetaLo twoBusBetaHi 0 lHat := by
    rw [mem_roScreeningSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩
    · rw [Fin.forall_fin_two, twoBusGrid_genMin', twoBusGrid_genMax']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, xStar]
      exact ⟨⟨by norm_num, le_rfl⟩,
        ⟨by linarith [hl0.1, hl1.1], by linarith [hl0.2, hl1.2]⟩⟩
    · rw [mem_boxUncertaintySet_iff, Fin.forall_fin_two, twoBusBetaLo', twoBusBetaHi']
      simp only [ωStar, lStar, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_sub_cancel]
      exact ⟨⟨le_rfl, by linarith [hl0.1]⟩, ⟨by linarith [hl1.1], le_rfl⟩⟩
    · simp only [Fin.sum_univ_two, xStar, ωStar, lStar, Pi.sub_apply, sub_sub_cancel,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hval : twoBusGrid.lineFlow xStar (lHat - ωStar) 0 = 8 - (2 / 5) * lHat 0 := by
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf', Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, xStar, ωStar, lStar, Pi.sub_apply, sub_sub_cancel]
  have hgreat : IsGreatest
      ((fun uxω : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        twoBusGrid.lineFlow uxω.2.1 (lHat - uxω.2.2) 0) ''
        roScreeningSet twoBusGrid twoBusBetaLo twoBusBetaHi 0 lHat)
      (8 - (2 / 5) * lHat 0) := by
    refine ⟨⟨(![1, 1], xStar, ωStar), hmem, hval⟩, ?_⟩
    rintro _ ⟨uxω, huxω, rfl⟩
    rw [mem_roScreeningSet_iff] at huxω
    obtain ⟨hu, hx, hω, _, _⟩ := huxω
    rw [mem_boxUncertaintySet_iff] at hω
    have hu0 := (hu 0).2
    have hx0 := (hx 0).2
    have hω0 := (hω 0).1
    rw [twoBusGrid_genMax'] at hx0
    rw [twoBusBetaLo'] at hω0
    simp only [Matrix.cons_val_zero] at hx0 hω0
    have hx0_le : uxω.2.1 0 ≤ 8 := by nlinarith
    dsimp only
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf', Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, Pi.sub_apply]
    linarith
  exact hgreat.csSup_eq

/-- **Two-Bus Robust-Screening MPLP Witness**: over `ΘHat = [4, 6]²` with box scaling
`twoBusBetaLo = ![2/5, 2/5]` and `twoBusBetaHi = ![8/5, 8/5]`, `roScreeningSet` is nonempty
everywhere, `roScreening_piecewiseAffine` certifies `PiecewiseAffineBounds`, and
`roScreeningMaxFlow` evaluates to strictly distinct values `6` at `twoBusForecast` and
`28 / 5` at `![6, 4]`. -/
theorem twoBus_roScreening_piecewiseAffine_witness :
    let ΘHat : Set (Fin 2 → ℝ) := {lHat | ∀ i, 4 ≤ lHat i ∧ lHat i ≤ 6}
    (∀ lHat ∈ ΘHat, (roScreeningSet twoBusGrid twoBusBetaLo twoBusBetaHi 0 lHat).Nonempty) ∧
      PiecewiseAffineBounds (roScreeningMplpCost twoBusGrid 0 1)
        (roScreeningMplpCost twoBusGrid 0 (-1)) (roScreeningMplpA twoBusGrid 0)
        (roScreeningMplpB twoBusGrid 0) (roScreeningMplpF twoBusGrid twoBusBetaLo twoBusBetaHi 0)
        ΘHat (roScreeningMinFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0)
        (roScreeningMaxFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0) ∧
      roScreeningMaxFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0 twoBusForecast = 6 ∧
      roScreeningMaxFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0 ![6, 4] = 28 / 5 := by
  intro ΘHat
  have hΘ : Convex ℝ ΘHat := by
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab i
    simp only [ΘHat, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩
  have hfeas : ∀ lHat ∈ ΘHat,
      (roScreeningSet twoBusGrid twoBusBetaLo twoBusBetaHi 0 lHat).Nonempty := by
    intro lHat hl
    refine ⟨(![1, 1], lHat, 0), (mem_roScreeningSet_iff _ _ _ _ _ _).mpr ?_⟩
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, by simp,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk⟩
    · rw [Fin.forall_fin_two, twoBusGrid_genMin', twoBusGrid_genMax']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact ⟨⟨by linarith [(hl 0).1], by linarith [(hl 0).2]⟩,
        ⟨by linarith [(hl 1).1], by linarith [(hl 1).2]⟩⟩
    · rw [zero_mem_boxUncertaintySet_iff, Fin.forall_fin_two, twoBusBetaLo', twoBusBetaHi']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith [(hl 0).1], by linarith [(hl 0).1]⟩,
        ⟨by linarith [(hl 1).1], by linarith [(hl 1).1]⟩⟩
  have hpwa := roScreening_piecewiseAffine twoBusGrid twoBusBetaLo twoBusBetaHi 0 hΘ hfeas
  have hf1 : roScreeningMaxFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0 twoBusForecast = 6 := by
    rw [twoBusForecast_eq', twoBus_roScreeningMaxFlow_eq ![5, 5] (by norm_num) (by norm_num)]
    norm_num
  have hf2 : roScreeningMaxFlow twoBusGrid twoBusBetaLo twoBusBetaHi 0 ![6, 4] = 28 / 5 := by
    rw [twoBus_roScreeningMaxFlow_eq ![6, 4] (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hfeas, hpwa, hf1, hf2⟩

end TwoBusMplpWitness

end Papers.arxiv_2408_05185

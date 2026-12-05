module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v1), https://arxiv.org/abs/2403.01192v1. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.SeparableBasisFunctions
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Separable Benchmark Basis Functions (`arXiv:2403.01192v1`, Section IV.A)

Formalization of the three non-separable CEC'2013 basis functions underlying the BMS benchmark
suite in Section IV.A of Tian, Chen, Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for
Large-Scale Global Optimization"* (`arXiv:2403.01192v1`), together with both differential-grouping
additive non-separability and variational argmin / minimum-points-shift non-separability:
1. **Non-separable CEC'2013 basis functions**:
   - `basisRosenbrock`: global minimum at `fun _ ↦ 1`, adjacent `dgCrossResidual = -200 ≠ 0`, and
     chain-connected additive non-separability (`basisRosenbrock_nonseparable`).
   - `basisSchwefel12`: global minimum at `0`, single-coordinate evaluation
     `basisSchwefel12_coordReplace_zero`, all-pairs `dgCrossResidual = 2 * (d - q) ≠ 0`, and clique
     additive non-separability (`basisSchwefel12_nonseparable`).
   - `basisRotRastrigin` and explicit Givens rotation `givensRot ∈ Matrix.orthogonalGroup`:
     orthogonality, unique zero minimizer, and `dgCrossResidual = -60 ≠ 0`.
2. **Variational non-separability on `boxDomain`**:
   - Failure of `HasCoordMinShiftInvarianceOn` and `IsFullySeparableOn` on `[-2, 2]^d` (`2 ≤ d`)
     for both `basisRosenbrock` and `basisSchwefel12`.

## Main declarations

- `Papers.arxiv_2403_01192.basisRosenbrock`, `dgCrossResidual_basisRosenbrock_adj_ne_zero`,
  `basisRosenbrock_nonseparable`.
- `Papers.arxiv_2403_01192.basisSchwefel12`, `basisSchwefel12_coordReplace_zero`,
  `dgCrossResidual_basisSchwefel12_ne_zero`, `basisSchwefel12_nonseparable`.
- `Papers.arxiv_2403_01192.basisRotRastrigin`, `givensRot`, `givensRot_mem_orthogonalGroup`,
  `dgCrossResidual_basisRotRastrigin_givens_ne_zero`.
- `Papers.arxiv_2403_01192.not_hasCoordMinShiftInvarianceOn_basisRosenbrock`,
  `not_isFullySeparableOn_basisRosenbrock`,
  `not_hasCoordMinShiftInvarianceOn_basisSchwefel12`,
  `not_isFullySeparableOn_basisSchwefel12`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v1`, Section IV.A,
Table II `\label{tab BMS}`, lines 887–964, and Section II.A `\label{defn:Separability}`,
lines 279–300):
- Non-separable CEC'2013 basis functions `F_rosen`, `F_schw`, `F_{rot_rast}` (Table II
  `\label{tab BMS}`, lines 907–947): `basisRosenbrock`, `basisSchwefel12`, `basisRotRastrigin`,
  `givensRot`.
- Additive and Definition-1 variational non-separability (lines 279–313, 442–476, 946–955):
  `basisRosenbrock_nonseparable`, `basisSchwefel12_nonseparable`,
  `not_hasCoordMinShiftInvarianceOn_basisRosenbrock`, `not_isFullySeparableOn_basisRosenbrock`,
  `not_hasCoordMinShiftInvarianceOn_basisSchwefel12`, `not_isFullySeparableOn_basisSchwefel12`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Non-Separable CEC'2013 Basis Functions -/

section NonseparableBasisFunctions

private lemma sum_univ_erase_pair_eq_zero {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (t : Fin d → ℝ) (ht : ∀ i, i ≠ p → i ≠ q → t i = 0) :
    ∑ i : Fin d, t i = t p + t q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.sum_eq_zero (fun i hi ↦ ht i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1), add_zero]

private lemma coordShift_pair_replace {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (δ b : ℝ) :
    coordShift (coordReplace (coordReplace (0 : Fin d → ℝ) p 0) q b) p δ =
      coordReplace (coordReplace (0 : Fin d → ℝ) p δ) q b := by
  ext i; by_cases hip : i = p
  · subst hip; rw [coordShift_same, coordReplace_ne _ _ hpq, coordReplace_same, zero_add,
      coordReplace_ne _ _ hpq, coordReplace_same]
  · rw [coordShift_ne _ _ hip]; by_cases hiq : i = q
    · subst hiq; simp [coordReplace_same]
    · simp [coordReplace_ne, hip, hiq]

private lemma coordReplace_pair_apply_p {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (a b : ℝ) :
    coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b p = a := by
  rw [coordReplace_ne _ _ hpq, coordReplace_same]

private lemma coordReplace_pair_apply_ne {d : ℕ} {p q i : Fin d} (hip : i ≠ p) (hiq : i ≠ q)
    (a b : ℝ) : coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b i = 0 := by
  rw [coordReplace_ne _ _ hiq, coordReplace_ne _ _ hip]; rfl

/-- Non-separable Rosenbrock basis function
`F_rosen(z) = ∑ i : Fin (d - 1), (100 * (z_i^2 - z_{i+1})^2 + (z_i - 1)^2)`. -/
def basisRosenbrock {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  ∑ i : Fin (d - 1), (100 * ((z ⟨i.1, by omega⟩) ^ 2 - z ⟨i.1 + 1, by omega⟩) ^ 2 +
    (z ⟨i.1, by omega⟩ - 1) ^ 2)
theorem basisRosenbrock_def {d : ℕ} (z : Fin d → ℝ) :
    basisRosenbrock z =
      ∑ i : Fin (d - 1), (100 * ((z ⟨i.1, by omega⟩) ^ 2 - z ⟨i.1 + 1, by omega⟩) ^ 2 +
        (z ⟨i.1, by omega⟩ - 1) ^ 2) := by rfl

/-- `basisRosenbrock` is nonnegative on `Fin d → ℝ`. -/
theorem basisRosenbrock_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisRosenbrock z :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

@[simp, grind =] theorem basisRosenbrock_ones {d : ℕ} :
    basisRosenbrock (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by simp [basisRosenbrock_def]

/-- For `d ≥ 2`, `basisRosenbrock z = 0` if and only if `z = fun _ ↦ 1`. -/
theorem basisRosenbrock_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℝ) :
    basisRosenbrock z = 0 ↔ z = fun _ ↦ 1 := by
  rw [basisRosenbrock_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases Nat.lt_or_ge j.1 (d - 1) with hj_lt | hj_ge
  · have hi := h ⟨j.1, hj_lt⟩ (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((z ⟨j.1, by omega⟩) ^ 2 - z ⟨j.1 + 1, by omega⟩),
        sq_nonneg (z ⟨j.1, by omega⟩ - 1)]))
  · have hi := h ⟨d - 2, by omega⟩ (Finset.mem_univ _)
    have h1 : 100 * ((z ⟨d - 2, by omega⟩) ^ 2 - z ⟨d - 2 + 1, by omega⟩) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((z ⟨d - 2, by omega⟩) ^ 2 - z ⟨d - 2 + 1, by omega⟩),
        sq_nonneg (z ⟨d - 2, by omega⟩ - 1)]
    have h2 : (z ⟨d - 2, by omega⟩ - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((z ⟨d - 2, by omega⟩) ^ 2 - z ⟨d - 2 + 1, by omega⟩),
        sq_nonneg (z ⟨d - 2, by omega⟩ - 1)]
    have hprev : z ⟨d - 2, by omega⟩ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hdiff : (z ⟨d - 2, by omega⟩) ^ 2 - z ⟨d - 2 + 1, by omega⟩ = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    have hj' : j = ⟨d - 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj']; linarith

/-- Adjacent coordinates `k` and `k + 1` in `basisRosenbrock` have `dgCrossResidual = -200 ≠ 0`. -/
theorem dgCrossResidual_basisRosenbrock_adj_ne_zero {d : ℕ} (k : ℕ) (hk : k + 1 < d) :
    let p : Fin d := ⟨k, by omega⟩; let q : Fin d := ⟨k + 1, by omega⟩
    dgCrossResidual basisRosenbrock p q 1 0 1 0 0 = -200 ∧
      dgCrossResidual basisRosenbrock p q 1 0 1 0 0 ≠ 0 := by
  intro p q
  have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [p, q] at this; omega
  let T : Fin (d - 1) → (Fin d → ℝ) → ℝ := fun i z ↦
    100 * ((z ⟨i.1, by omega⟩) ^ 2 - z ⟨i.1 + 1, by omega⟩) ^ 2 + (z ⟨i.1, by omega⟩ - 1) ^ 2
  have hsum := dgCrossResidual_sum Finset.univ T p q 1 0 1 0 0
  let kIdx : Fin (d - 1) := ⟨k, by omega⟩
  have hother : ∀ i : Fin (d - 1), i ≠ kIdx → dgCrossResidual (T i) p q 1 0 1 0 0 = 0 := by
    intro i hik; have hne_val : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
    let Si : Set (Fin d) := {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}
    have hdep_Ti : ∀ x y : Fin d → ℝ, (∀ r ∈ Si, x r = y r) → T i x = T i y := fun x y hxy ↦ by
      dsimp only [T]
      rw [hxy ⟨i.1, by omega⟩ (by simp [Si]), hxy ⟨i.1 + 1, by omega⟩ (by simp [Si])]
    by_cases hki : k = i.1 + 1
    · have hq_not : q ∉ Si := by
        intro hqm; rcases hqm with h1 | h2 <;>
          (have := congrArg Fin.val (by assumption); dsimp [q] at this; omega)
      have hq_eq : ∀ a : ℝ, T i (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q 1) =
          T i (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q 0) := fun a ↦
        hdep_Ti _ _ fun r hr ↦ by
          have hrq : r ≠ q := fun h ↦ hq_not (h ▸ hr)
          rw [coordReplace_ne _ _ hrq, coordReplace_ne _ _ hrq]
      rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
        coordShift_pair_replace hpq 1 1, coordShift_pair_replace hpq 1 0,
        hq_eq 1, hq_eq 0, sub_self]
    · have hp_not : p ∉ Si := by
        intro hpm; rcases hpm with h1 | h2 <;>
          (have := congrArg Fin.val (by assumption); dsimp [p] at this; omega)
      have hc : ∀ b : ℝ, coordForwardDiff (T i) p 1
          (coordReplace (coordReplace (0 : Fin d → ℝ) p 0) q b) = 0 := fun b ↦ by
        rw [coordForwardDiff_def,
          hdep_Ti _ _ fun j hj ↦ coordShift_ne _ _ (by rintro rfl; exact hp_not hj), sub_self]
      rw [dgCrossResidual_def, hc 1, hc 0, sub_zero]
  have hk_term : dgCrossResidual (T kIdx) p q 1 0 1 0 0 = -200 := by
    have heval : ∀ a b : ℝ, T kIdx (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) =
        100 * (a ^ 2 - b) ^ 2 + (a - 1) ^ 2 := fun a b ↦ by
      dsimp only [T]
      rw [show (⟨kIdx.1, by omega⟩ : Fin d) = p from rfl,
        show (⟨kIdx.1 + 1, by omega⟩ : Fin d) = q from rfl,
        coordReplace_pair_apply_p hpq, coordReplace_same]
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq 1 1, coordShift_pair_replace hpq 1 0,
      heval 1 1, heval 0 1, heval 1 0, heval 0 0]; norm_num
  have hval : dgCrossResidual basisRosenbrock p q 1 0 1 0 0 = -200 := by
    have hfun : (basisRosenbrock : (Fin d → ℝ) → ℝ) = fun z ↦ ∑ i : Fin (d - 1), T i z :=
      funext fun z ↦ basisRosenbrock_def z
    rw [hfun, hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ kIdx), hk_term,
      Finset.sum_eq_zero (fun i hi ↦ hother i (Finset.mem_erase.mp hi).1), add_zero]
  exact ⟨hval, by norm_num [hval]⟩

/-- Chain-connected non-separability of `basisRosenbrock`: any pairwise-disjoint additive
decomposition covering `Fin d` (`d ≥ 1`) must place all coordinates in a single block `Set.univ`. -/
theorem basisRosenbrock_nonseparable {d : ℕ} (hd : 1 ≤ d) {κ : Type*} {s : Finset κ}
    {B : κ → Set (Fin d)} {fk : κ → (Fin d → ℝ) → ℝ}
    (hdisj : (s : Set κ).PairwiseDisjoint B) (hcover : (⋃ j ∈ s, B j) = Set.univ)
    (hf : ∀ z, basisRosenbrock z = ∑ j ∈ s, fk j z)
    (hdep : ∀ j ∈ s, ∀ x y, (∀ i ∈ B j, x i = y i) → fk j x = fk j y) :
    ∃ j₀ ∈ s, B j₀ = Set.univ := by
  have hadj : ∀ (k : ℕ) (hk : k + 1 < d),
      ∃ j ∈ s, (⟨k, by omega⟩ : Fin d) ∈ B j ∧ (⟨k + 1, hk⟩ : Fin d) ∈ B j := fun k hk ↦
    exists_block_mem_of_dgCrossResidual_ne_zero hf hdep
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (dgCrossResidual_basisRosenbrock_adj_ne_zero k hk).2
  have h0 : (⟨0, hd⟩ : Fin d) ∈ ⋃ j ∈ s, B j := by rw [hcover]; exact Set.mem_univ _
  rw [Set.mem_iUnion₂] at h0; rcases h0 with ⟨j₀, hj₀, h0B⟩
  refine ⟨j₀, hj₀, Set.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
  rcases i with ⟨n, hn⟩; induction n with
  | zero => exact h0B
  | succ m ih =>
    obtain ⟨j', hj', hmB', hm1B'⟩ := hadj m hn
    have hjj' : j' = j₀ := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hj' hj₀ hne) hmB' (ih (Nat.lt_of_succ_lt hn))
    exact hjj' ▸ hm1B'

/-- Non-separable Schwefel's Problem 1.2 basis function `F_schw(z) = ∑ i, (∑ j ≤ i, z j)^2`. -/
def basisSchwefel12 {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (∑ j : Fin (i.1 + 1), z ⟨j.1, by omega⟩) ^ 2
theorem basisSchwefel12_def {d : ℕ} (z : Fin d → ℝ) :
    basisSchwefel12 z = ∑ i : Fin d, (∑ j : Fin (i.1 + 1), z ⟨j.1, by omega⟩) ^ 2 := by rfl

/-- `basisSchwefel12` is nonnegative on `Fin d → ℝ`. -/
theorem basisSchwefel12_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisSchwefel12 z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem basisSchwefel12_zero {d : ℕ} : basisSchwefel12 (0 : Fin d → ℝ) = 0 := by
  simp [basisSchwefel12_def]

/-- `basisSchwefel12 z = 0` if and only if `z = 0`. -/
theorem basisSchwefel12_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : basisSchwefel12 z = 0 ↔ z = 0 := by
  rw [basisSchwefel12_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hprefix : ∀ i : Fin d, ∑ j : Fin (i.1 + 1), z ⟨j.1, by omega⟩ = 0 :=
    fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  ext ⟨n, hn⟩; cases n with
  | zero => simpa using hprefix ⟨0, hn⟩
  | succ m =>
    have hm := hprefix ⟨m, by omega⟩; have hm1 := hprefix ⟨m + 1, hn⟩
    have hsplit : ∑ j : Fin (m + 2), z ⟨j.1, by omega⟩ =
        (∑ j : Fin (m + 1), z ⟨j.1, by omega⟩) + z ⟨m + 1, hn⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [hsplit, hm, zero_add] at hm1; exact hm1

/-- Evaluating `basisSchwefel12` when only coordinate `0` is set to `t` yields `d * t^2`. -/
theorem basisSchwefel12_coordReplace_zero {d : ℕ} (hd : 0 < d) (t : ℝ) :
    basisSchwefel12 (coordReplace (0 : Fin d → ℝ) ⟨0, hd⟩ t) = (d : ℝ) * t ^ 2 := by
  rw [basisSchwefel12_def]
  have hinner : ∀ i : Fin d,
      (∑ j : Fin (i.1 + 1), coordReplace (0 : Fin d → ℝ) ⟨0, hd⟩ t ⟨j.1, by omega⟩) = t := by
    intro i
    let z0 : Fin (i.1 + 1) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single z0]
    · exact coordReplace_same (0 : Fin d → ℝ) ⟨0, hd⟩ t
    · intro j _ hj0
      have hjne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨0, hd⟩ := fun heq ↦ hj0 (Fin.ext (by
        have := congrArg Fin.val heq; dsimp [z0] at this ⊢; exact this))
      rw [coordReplace_ne (0 : Fin d → ℝ) t hjne]; rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp [hinner]

/-- Every ordered pair `p < q` in `basisSchwefel12` has `dgCrossResidual = 2 * (d - q) > 0`. -/
theorem dgCrossResidual_basisSchwefel12_ne_zero {d : ℕ} {p q : Fin d} (hpq : p.1 < q.1) :
    dgCrossResidual basisSchwefel12 p q 1 0 1 0 0 = 2 * ((d - q.1 : ℕ) : ℝ) ∧
      dgCrossResidual basisSchwefel12 p q 1 0 1 0 0 ≠ 0 := by
  have hpq_ne : p ≠ q := fun h ↦ by omega
  have hpqv : (p : ℕ) ≠ q := by omega
  have hinner : ∀ (a b : ℝ) (i : Fin d),
      (∑ j : Fin (i.1 + 1), coordReplace
        (coordReplace (0 : Fin d → ℝ) p a) q b ⟨j.1, by omega⟩) =
        (if (p : ℕ) ≤ i then a else 0) + (if (q : ℕ) ≤ i then b else 0) := by
    intro a b i
    have hterm : ∀ j : Fin (i.1 + 1), coordReplace
        (coordReplace (0 : Fin d → ℝ) p a) q b ⟨j.1, by omega⟩ =
        (if (j : ℕ) = p then a else 0) + (if (j : ℕ) = q then b else 0) := fun j ↦ by
      by_cases hjq : (⟨j.1, by omega⟩ : Fin d) = q
      · have hjqv : (j : ℕ) = q := congrArg Fin.val hjq
        rw [hjq, coordReplace_same]; simp [hjqv, hpqv.symm]
      · by_cases hjp : (⟨j.1, by omega⟩ : Fin d) = p
        · have hjpv : (j : ℕ) = p := congrArg Fin.val hjp
          rw [coordReplace_ne _ _ hjq, hjp, coordReplace_same]; simp [hjpv, hpqv]
        · have hjpv : (j : ℕ) ≠ p := fun h ↦ hjp (Fin.ext h)
          have hjqv : (j : ℕ) ≠ q := fun h ↦ hjq (Fin.ext h)
          rw [coordReplace_pair_apply_ne hjp hjq]; simp [hjpv, hjqv]
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_add_distrib]
    have hsum_eq : ∀ (r : ℕ) (v : ℝ),
        (∑ j : Fin (i.1 + 1), if (j : ℕ) = r then v else 0) = if r ≤ i then v else 0 := by
      intro r v; split_ifs with hr
      · let zr : Fin (i.1 + 1) := ⟨r, by omega⟩
        rw [Finset.sum_eq_single zr]
        · simp [zr]
        · intro j _ hj; simp [Fin.ext_iff, zr] at hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : (j : ℕ) ≠ r := by omega
        simp [hj]
    rw [hsum_eq p a, hsum_eq q b]
  have hdiff : ∀ i : Fin d,
      ((if (p : ℕ) ≤ i then (1 : ℝ) else 0) + (if (q : ℕ) ≤ i then (1 : ℝ) else 0)) ^ 2 -
        ((if (p : ℕ) ≤ i then (0 : ℝ) else 0) + (if (q : ℕ) ≤ i then (1 : ℝ) else 0)) ^ 2 -
        (((if (p : ℕ) ≤ i then (1 : ℝ) else 0) + (if (q : ℕ) ≤ i then (0 : ℝ) else 0)) ^ 2 -
          ((if (p : ℕ) ≤ i then (0 : ℝ) else 0) + (if (q : ℕ) ≤ i then (0 : ℝ) else 0)) ^ 2) =
        if (q : ℕ) ≤ i then 2 else 0 := fun i ↦ by
    split_ifs <;> first | omega | norm_num
  have hval : dgCrossResidual basisSchwefel12 p q 1 0 1 0 0 = 2 * ((d - q.1 : ℕ) : ℝ) := by
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq_ne 1 1, coordShift_pair_replace hpq_ne 1 0]
    simp only [basisSchwefel12_def, hinner, ← Finset.sum_sub_distrib, hdiff, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun i : Fin d ↦ (q : ℕ) ≤ i).card = d - q.1 := by
      let f : Fin (d - q.1) ↪ Fin d :=
        ⟨fun k ↦ ⟨q.1 + k.1, by omega⟩, fun a b h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      have heq : Finset.univ.filter (fun i : Fin d ↦ (q : ℕ) ≤ i) = Finset.univ.map f := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨fun hi ↦ ⟨⟨i.1 - q.1, by omega⟩, Fin.ext ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
        · change q.1 + (i.1 - q.1) = i.1; omega
        · subst hk; change q.1 ≤ q.1 + k.1; omega
      rw [heq, Finset.card_map, Finset.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  have hpos : (0 : ℝ) < 2 * ((d - q.1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((d - q.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); linarith
  exact ⟨hval, by rw [hval]; exact hpos.ne'⟩

/-- Clique non-separability of `basisSchwefel12`: any pairwise-disjoint additive decomposition
covering `Fin d` (`d ≥ 1`) must place all coordinates in a single block `Set.univ`. -/
theorem basisSchwefel12_nonseparable {d : ℕ} (hd : 1 ≤ d) {κ : Type*} {s : Finset κ}
    {B : κ → Set (Fin d)} {fk : κ → (Fin d → ℝ) → ℝ}
    (hdisj : (s : Set κ).PairwiseDisjoint B) (hcover : (⋃ j ∈ s, B j) = Set.univ)
    (hf : ∀ z, basisSchwefel12 z = ∑ j ∈ s, fk j z)
    (hdep : ∀ j ∈ s, ∀ x y, (∀ i ∈ B j, x i = y i) → fk j x = fk j y) :
    ∃ j₀ ∈ s, B j₀ = Set.univ := by
  have h0 : (⟨0, hd⟩ : Fin d) ∈ ⋃ j ∈ s, B j := by rw [hcover]; exact Set.mem_univ _
  rw [Set.mem_iUnion₂] at h0; rcases h0 with ⟨j₀, hj₀, h0B⟩
  refine ⟨j₀, hj₀, Set.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
  by_cases hi0 : i = ⟨0, hd⟩
  · exact hi0 ▸ h0B
  · have hlt : (⟨0, hd⟩ : Fin d).1 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    obtain ⟨j', hj', h0B', hiB'⟩ := exists_block_mem_of_dgCrossResidual_ne_zero hf hdep
      (fun h ↦ hi0 h.symm) (dgCrossResidual_basisSchwefel12_ne_zero hlt).2
    have hjj' : j' = j₀ := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hj' hj₀ hne) h0B' h0B
    exact hjj' ▸ hiB'

/-- Non-separable rotated Rastrigin basis function `F_{rot_rast}(z) = F_rast(R *ᵥ z)`. -/
noncomputable def basisRotRastrigin {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : ℝ :=
  basisRastrigin (R.mulVec z)
theorem basisRotRastrigin_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    basisRotRastrigin R z = basisRastrigin (R.mulVec z) := by rfl

/-- `basisRotRastrigin R` is nonnegative on `Fin d → ℝ`. -/
theorem basisRotRastrigin_nonneg {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    0 ≤ basisRotRastrigin R z := basisRastrigin_nonneg _

@[simp, grind =] theorem basisRotRastrigin_zero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    basisRotRastrigin R 0 = 0 := by simp [basisRotRastrigin_def]

/-- For an orthogonal matrix `R`, `basisRotRastrigin R z = 0` if and only if `z = 0`. -/
theorem basisRotRastrigin_eq_zero_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Fin d → ℝ) :
    basisRotRastrigin R z = 0 ↔ z = 0 := by
  rw [basisRotRastrigin_def, basisRastrigin_eq_zero_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; exact Matrix.mulVec_zero R⟩
  have horth : R.transpose * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR
  calc z = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec z := (Matrix.one_mulVec z).symm
    _ = (R.transpose * R).mulVec z := by rw [horth]
    _ = R.transpose.mulVec (R.mulVec z) := (Matrix.mulVec_mulVec z R.transpose R).symm
    _ = R.transpose.mulVec 0 := by rw [hz]
    _ = 0 := Matrix.mulVec_zero R.transpose

/-- Explicit Givens rotation matrix `givensRot p q` with `(3/5, -4/5; 4/5, 3/5)` on `(p, q)`
and identity elsewhere. -/
noncomputable def givensRot {d : ℕ} (p q : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = p then if j = p then 3 / 5 else if j = q then -(4 / 5) else 0
    else if i = q then if j = p then 4 / 5 else if j = q then 3 / 5 else 0
    else if i = j then 1 else 0

theorem givensRot_def {d : ℕ} (p q : Fin d) :
    givensRot p q = Matrix.of fun i j ↦
      if i = p then if j = p then 3 / 5 else if j = q then -(4 / 5) else 0
      else if i = q then if j = p then 4 / 5 else if j = q then 3 / 5 else 0
      else if i = j then 1 else 0 := by rfl

@[simp, grind =] theorem givensRot_apply {d : ℕ} (p q i j : Fin d) :
    givensRot p q i j =
      if i = p then if j = p then 3 / 5 else if j = q then -(4 / 5) else 0
      else if i = q then if j = p then 4 / 5 else if j = q then 3 / 5 else 0
      else if i = j then 1 else 0 := by rfl

/-- `givensRot p q` belongs to `Matrix.orthogonalGroup (Fin d) ℝ` whenever `p ≠ q`. -/
theorem givensRot_mem_orthogonalGroup {d : ℕ} {p q : Fin d} (hpq : p ≠ q) :
    givensRot p q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, givensRot_apply]
  by_cases hip : i = p
  · subst hip
    rw [sum_univ_erase_pair_eq_zero hpq _ fun k hkp hkq ↦ by simp [hkp, hkq]]
    by_cases hjp : j = i
    · subst hjp; simp [hpq.symm]; norm_num
    · by_cases hjq : j = q
      · subst hjq; simp [hpq, hpq.symm]; norm_num
      · simp [hjp, hjq, Ne.symm hjp]
  · by_cases hiq : i = q
    · subst hiq
      rw [sum_univ_erase_pair_eq_zero hpq _ fun k hkp hkq ↦ by simp [hpq.symm, hkp, hkq]]
      by_cases hjp : j = p
      · subst hjp; simp [hpq.symm]; norm_num
      · by_cases hjq : j = i
        · subst hjq; simp [hpq.symm]; norm_num
        · simp [hpq.symm, hjp, hjq, Ne.symm hjq]
    · rw [Finset.sum_eq_single i]
      · by_cases hjp : j = p
        · subst hjp; simp [hip, hiq]
        · by_cases hjq : j = q
          · subst hjq; simp [hip, hiq, hpq.symm]
          · simp [hip, hiq, hjp, hjq, eq_comm]
      · intro k _ hki; simp [hip, hiq, hki.symm]
      · intro hni; exact absurd (Finset.mem_univ i) hni

/-- Under the orthogonal rotation `givensRot p q` (`p ≠ q`), `basisRotRastrigin` couples coordinates
`p` and `q` with `dgCrossResidual = -60 ≠ 0`. -/
theorem dgCrossResidual_basisRotRastrigin_givens_ne_zero {d : ℕ} {p q : Fin d} (hpq : p ≠ q) :
    dgCrossResidual (basisRotRastrigin (givensRot p q)) p q (5 / 6) 0 (5 / 6) 0 0 = -60 ∧
      dgCrossResidual (basisRotRastrigin (givensRot p q)) p q (5 / 6) 0 (5 / 6) 0 0 ≠ 0 := by
  have heval : ∀ a b : ℝ, basisRotRastrigin (givensRot p q)
      (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) =
        rastriginTerm ((3 / 5) * a - (4 / 5) * b) +
          rastriginTerm ((4 / 5) * a + (3 / 5) * b) := fun a b ↦ by
    have hmul : ∀ i : Fin d,
        (givensRot p q).mulVec (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) i =
        if i = p then (3 / 5) * a - (4 / 5) * b
        else if i = q then (4 / 5) * a + (3 / 5) * b else 0 := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_univ_erase_pair_eq_zero hpq _ (fun k hkp hkq ↦ by
        change givensRot p q i k * coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b k = 0
        rw [coordReplace_pair_apply_ne hkp hkq, mul_zero])]
      change givensRot p q i p * coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b p +
        givensRot p q i q * coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b q = _
      rw [coordReplace_pair_apply_p hpq, coordReplace_same]
      by_cases hip : i = p <;> by_cases hiq : i = q
      · exact absurd (hip.symm.trans hiq) hpq
      · simp [hip, hpq.symm]; ring
      · simp [hiq, hpq.symm]
      · simp [hip, hiq]
    rw [basisRotRastrigin_def, basisRastrigin_def]; simp_rw [hmul]
    rw [sum_univ_erase_pair_eq_zero hpq _ (fun i hip hiq ↦ by simp [hip, hiq])]
    simp [hpq.symm]
  have hcos0 : Real.cos (2 * Real.pi * (1 / 6 : ℝ)) = 1 / 2 := by
    rw [show (2 * Real.pi * (1 / 6 : ℝ)) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hcos1 : Real.cos (2 * Real.pi * (-1 / 6 : ℝ)) = 1 / 2 := by
    rw [show (2 * Real.pi * (-1 / 6 : ℝ)) = -(Real.pi / 3) by ring, Real.cos_neg,
      Real.cos_pi_div_three]
  have hcos2 : Real.cos (2 * Real.pi * (7 / 6 : ℝ)) = 1 / 2 := by
    rw [show (2 * Real.pi * (7 / 6 : ℝ)) = Real.pi / 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_three]
  have hcos3 : Real.cos (2 * Real.pi * (-2 / 3 : ℝ)) = -(1 / 2) := by
    rw [show (2 * Real.pi * (-2 / 3 : ℝ)) = -(Real.pi / 3 + Real.pi) by ring,
      Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_three]
  have hcos4 : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
    rw [show (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi by ring, Real.cos_pi]
  have hcos5 : Real.cos (2 * Real.pi * (2 / 3 : ℝ)) = -(1 / 2) := by
    rw [show (2 * Real.pi * (2 / 3 : ℝ)) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  have hval : dgCrossResidual (basisRotRastrigin (givensRot p q)) p q
      (5 / 6) 0 (5 / 6) 0 0 = -60 := by
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq (5 / 6) (5 / 6), coordShift_pair_replace hpq (5 / 6) 0,
      heval (5 / 6) (5 / 6), heval 0 (5 / 6), heval (5 / 6) 0, heval 0 0]
    simp only [rastriginTerm_def]
    norm_num [hcos0, hcos1, hcos2, hcos3, hcos4, hcos5]
  exact ⟨hval, by norm_num [hval]⟩

end NonseparableBasisFunctions

/-! ### 2. Variational Non-Separability on Rectangular Box Domains -/

section VariationalNonseparability

private lemma basisRosenbrock_update_zero_lt {d : ℕ} (hd : 2 ≤ d) :
    let p₀ : Fin d := ⟨0, by omega⟩
    basisRosenbrock (Function.update (0 : Fin d → ℝ) p₀ (1 / 2)) <
      basisRosenbrock (Function.update (0 : Fin d → ℝ) p₀ 1) := by
  intro p₀
  let T : Fin (d - 1) → (Fin d → ℝ) → ℝ := fun i z ↦
    100 * ((z ⟨i.1, by omega⟩) ^ 2 - z ⟨i.1 + 1, by omega⟩) ^ 2 + (z ⟨i.1, by omega⟩ - 1) ^ 2
  let i₀ : Fin (d - 1) := ⟨0, by omega⟩
  have hrest : ∀ i ∈ Finset.univ.erase i₀,
      T i (Function.update (0 : Fin d → ℝ) p₀ (1 / 2)) =
        T i (Function.update (0 : Fin d → ℝ) p₀ 1) := by
    intro i hi
    have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hne1 : (⟨i.1, by omega⟩ : Fin d) ≠ p₀ := fun h ↦ hi0 (congrArg Fin.val h)
    have hne2 : (⟨i.1 + 1, by omega⟩ : Fin d) ≠ p₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [p₀] at this; omega
    dsimp only [T]; simp [hne1, hne2]
  have h0_eval : ∀ a : ℝ, T i₀ (Function.update (0 : Fin d → ℝ) p₀ a) =
      100 * (a ^ 2 - 0) ^ 2 + (a - 1) ^ 2 := fun a ↦ by
    have hne : (⟨1, by omega⟩ : Fin d) ≠ p₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [p₀] at this; omega
    dsimp only [T]
    rw [show (⟨i₀.1, by omega⟩ : Fin d) = p₀ from rfl,
      show (⟨i₀.1 + 1, by omega⟩ : Fin d) = ⟨1, by omega⟩ from rfl,
      Function.update_self, Function.update_of_ne hne]; rfl
  rw [basisRosenbrock_def, basisRosenbrock_def]
  change ∑ i : Fin (d - 1), T i (Function.update (0 : Fin d → ℝ) p₀ (1 / 2)) <
    ∑ i : Fin (d - 1), T i (Function.update (0 : Fin d → ℝ) p₀ 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl hrest, h0_eval (1 / 2), h0_eval 1]
  linarith [show (100 * ((1 / 2 : ℝ) ^ 2 - 0) ^ 2 + (1 / 2 - 1) ^ 2) <
    100 * ((1 : ℝ) ^ 2 - 0) ^ 2 + (1 - 1) ^ 2 by norm_num]

/-- For `2 ≤ d`, `basisRosenbrock` fails minimum-points-shift invariance along coordinate `0` on
`boxDomain (fun _ ↦ -2) (fun _ ↦ 2)`. -/
theorem not_hasCoordMinShiftInvarianceOn_basisRosenbrock {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasCoordMinShiftInvarianceOn
      (boxDomain (fun _ : Fin d ↦ (-2 : ℝ)) (fun _ : Fin d ↦ (2 : ℝ)))
      ⟨0, by omega⟩ basisRosenbrock := by
  let p₀ : Fin d := ⟨0, by omega⟩
  let ones : Fin d → ℝ := fun _ ↦ 1
  rw [boxDomain_def]
  refine not_hasCoordMinShiftInvarianceOn_of_lt_update
    (c₁ := ones) (c₂ := 0) (x := ones) (i := p₀) (a := 1 / 2)
    (fun _ _ ↦ by norm_num [ones]) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num [ones])
    (by norm_num) (fun y _ ↦ ?_) ?_
  · change basisRosenbrock (coordSplice {p₀} ones ones) ≤ basisRosenbrock (coordSplice {p₀} ones y)
    have hself : coordSplice ({p₀} : Set (Fin d)) ones ones = ones := by
      ext j; by_cases hj : j = p₀ <;> simp [hj]
    rw [hself, basisRosenbrock_ones]; exact basisRosenbrock_nonneg _
  · simpa [ones, p₀] using basisRosenbrock_update_zero_lt hd

/-- For `2 ≤ d`, `basisRosenbrock` fails `IsFullySeparableOn` on
`boxDomain (fun _ ↦ -2) (fun _ ↦ 2)` at context `0` (and hence is not context-universally fully
separable on the box). -/
theorem not_isFullySeparableOn_basisRosenbrock {d : ℕ} (hd : 2 ≤ d) :
    let lb : Fin d → ℝ := fun _ ↦ -2; let ub : Fin d → ℝ := fun _ ↦ 2
    (0 : Fin d → ℝ) ∈ boxDomain lb ub ∧
      ¬ IsFullySeparableOn lb ub 0 basisRosenbrock ∧
      ¬ (∀ c ∈ boxDomain lb ub, IsFullySeparableOn lb ub c basisRosenbrock) := by
  intro lb ub
  have h0_mem : (0 : Fin d → ℝ) ∈ boxDomain lb ub :=
    mem_boxDomain_iff.mpr fun _ ↦ by norm_num [lb, ub]
  have hnot0 : ¬ IsFullySeparableOn lb ub 0 basisRosenbrock := by
    intro hsep
    let p₀ : Fin d := ⟨0, by omega⟩
    let ones : Fin d → ℝ := fun _ ↦ 1
    have hones_mem : ones ∈ boxDomain lb ub :=
      mem_boxDomain_iff.mpr fun _ ↦ by norm_num [ones, lb, ub]
    have hmin_ones : IsMinOn basisRosenbrock (boxDomain lb ub) ones := fun y _ ↦ by
      change basisRosenbrock ones ≤ basisRosenbrock y
      dsimp only [ones]; rw [basisRosenbrock_ones]; exact basisRosenbrock_nonneg y
    have hslice := ((isCoordSeparableOn_iff.mp
      (isFullySeparableOn_iff_isCoordSeparableOn.mp hsep)) hones_mem).mp hmin_ones p₀
    rw [boxDomain_def] at h0_mem hslice
    rw [isMinOn_coordSplice_singleton_pi_iff h0_mem] at hslice
    have hle : basisRosenbrock (Function.update (0 : Fin d → ℝ) p₀ 1) ≤
        basisRosenbrock (Function.update (0 : Fin d → ℝ) p₀ (1 / 2)) :=
      hslice (by norm_num [lb, ub] : (1 / 2 : ℝ) ∈ Set.Icc (lb p₀) (ub p₀))
    exact (basisRosenbrock_update_zero_lt hd).not_ge hle
  exact ⟨h0_mem, hnot0, fun hall ↦ hnot0 (hall 0 h0_mem)⟩

private lemma basisSchwefel12_update_c2_lt {d : ℕ} (hd : 2 ≤ d) :
    let p₀ : Fin d := ⟨0, by omega⟩; let p₁ : Fin d := ⟨1, by omega⟩
    let c₂ : Fin d → ℝ := coordReplace 0 p₁ 1
    basisSchwefel12 (Function.update c₂ p₀ (-1 / 2)) <
      basisSchwefel12 (Function.update c₂ p₀ 0) := by
  intro p₀ p₁ c₂
  have hp01 : p₀ ≠ p₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
  have hprefix : ∀ (a : ℝ) (i : Fin d),
      (∑ j : Fin (i.1 + 1), Function.update c₂ p₀ a ⟨j.1, by omega⟩) =
        if i = p₀ then a else a + 1 := by
    intro a i; split_ifs with hi0
    · subst hi0
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (p₀.1 + 1))]
      · exact Function.update_self p₀ a c₂
      · intro j _ hj; refine False.elim (hj (Fin.ext ?_))
        have hjlt : j.1 < 1 := j.isLt
        exact Nat.lt_one_iff.mp hjlt
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hi_ge : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      let z0 : Fin (i.1 + 1) := ⟨0, by omega⟩
      let z1 : Fin (i.1 + 1) := ⟨1, by omega⟩
      have hz01 : z0 ≠ z1 := fun h ↦ by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
      rw [sum_univ_erase_pair_eq_zero hz01 _ (fun j hj0 hj1 ↦ by
        have hnep0 : (⟨j.1, by omega⟩ : Fin d) ≠ p₀ := fun h ↦ hj0 (Fin.ext (by
          have := congrArg Fin.val h; dsimp [p₀, z0] at this ⊢; exact this))
        have hnep1 : (⟨j.1, by omega⟩ : Fin d) ≠ p₁ := fun h ↦ hj1 (Fin.ext (by
          have := congrArg Fin.val h; dsimp [p₁, z1] at this ⊢; exact this))
        simp [c₂, hnep0, coordReplace_ne _ _ hnep1])]
      have h0 : Function.update c₂ p₀ a ⟨z0.1, by omega⟩ = a := Function.update_self p₀ a c₂
      have h1 : Function.update c₂ p₀ a ⟨z1.1, by omega⟩ = 1 := by
        have hupd : Function.update c₂ p₀ a p₁ = 1 := by
          rw [Function.update_of_ne hp01.symm]; exact coordReplace_same 0 p₁ 1
        exact hupd
      rw [h0, h1]
  have hlhs : basisSchwefel12 (Function.update c₂ p₀ (-1 / 2)) = (d : ℝ) * (1 / 4) := by
    rw [basisSchwefel12_def]
    have hterm : ∀ i : Fin d,
        (∑ j : Fin (i.1 + 1), Function.update c₂ p₀ (-1 / 2) ⟨j.1, by omega⟩) ^ 2 = 1 / 4 := by
      intro i; rw [hprefix]; split_ifs <;> norm_num
    simp [hterm]
  have hrhs : ((d - 1 : ℕ) : ℝ) = basisSchwefel12 (Function.update c₂ p₀ 0) := by
    rw [basisSchwefel12_def]
    have hterm : ∀ i : Fin d,
        (∑ j : Fin (i.1 + 1), Function.update c₂ p₀ 0 ⟨j.1, by omega⟩) ^ 2 =
          if i = p₀ then 0 else 1 := by
      intro i; rw [hprefix]; split_ifs <;> norm_num
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      zero_add, Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ absurd h (Finset.mem_erase.mp hi).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p₀),
      Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hlhs, ← hrhs, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  linarith

/-- For `2 ≤ d`, `basisSchwefel12` fails minimum-points-shift invariance along coordinate `0` on
`boxDomain (fun _ ↦ -2) (fun _ ↦ 2)`. -/
theorem not_hasCoordMinShiftInvarianceOn_basisSchwefel12 {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasCoordMinShiftInvarianceOn
      (boxDomain (fun _ : Fin d ↦ (-2 : ℝ)) (fun _ : Fin d ↦ (2 : ℝ)))
      ⟨0, by omega⟩ basisSchwefel12 := by
  let p₀ : Fin d := ⟨0, by omega⟩
  let p₁ : Fin d := ⟨1, by omega⟩
  let c₂ : Fin d → ℝ := coordReplace 0 p₁ 1
  have hc₂ : c₂ ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-2 : ℝ) 2) := by
    intro j _; by_cases hj : j = p₁
    · subst hj; simp only [c₂, coordReplace_same, Set.mem_Icc]; norm_num
    · simp only [c₂, coordReplace_ne _ _ hj, Pi.zero_apply, Set.mem_Icc]; norm_num
  rw [boxDomain_def]
  refine not_hasCoordMinShiftInvarianceOn_of_lt_update
    (c₁ := 0) (c₂ := c₂) (x := 0) (i := p₀) (a := -1 / 2)
    (fun _ _ ↦ by norm_num) hc₂ (fun _ _ ↦ by norm_num) (by norm_num) (fun y _ ↦ ?_) ?_
  · change basisSchwefel12 (coordSplice {p₀} 0 0) ≤ basisSchwefel12 (coordSplice {p₀} 0 y)
    have h0 : coordSplice ({p₀} : Set (Fin d)) (0 : Fin d → ℝ) 0 = 0 := by
      ext j; by_cases hj : j = p₀ <;> simp [hj]
    rw [h0, basisSchwefel12_zero]; exact basisSchwefel12_nonneg _
  · simpa [p₀, p₁, c₂] using basisSchwefel12_update_c2_lt hd

/-- For `2 ≤ d`, `basisSchwefel12` fails `IsFullySeparableOn` on
`boxDomain (fun _ ↦ -2) (fun _ ↦ 2)` at context `coordReplace 0 ⟨1, _⟩ 1` (and hence is not
context-universally fully separable on the box). -/
theorem not_isFullySeparableOn_basisSchwefel12 {d : ℕ} (hd : 2 ≤ d) :
    let lb : Fin d → ℝ := fun _ ↦ -2; let ub : Fin d → ℝ := fun _ ↦ 2
    let c₂ : Fin d → ℝ := coordReplace 0 ⟨1, by omega⟩ 1
    c₂ ∈ boxDomain lb ub ∧
      ¬ IsFullySeparableOn lb ub c₂ basisSchwefel12 ∧
      ¬ (∀ c ∈ boxDomain lb ub, IsFullySeparableOn lb ub c basisSchwefel12) := by
  intro lb ub c₂
  let p₀ : Fin d := ⟨0, by omega⟩
  let p₁ : Fin d := ⟨1, by omega⟩
  have hc₂_mem : c₂ ∈ boxDomain lb ub := by
    refine coordReplace_mem_boxDomain (mem_boxDomain_iff.mpr fun _ ↦ by norm_num [lb, ub]) p₁ ?_
    norm_num [lb, ub]
  have hnot : ¬ IsFullySeparableOn lb ub c₂ basisSchwefel12 := by
    intro hsep
    have h0_mem : (0 : Fin d → ℝ) ∈ boxDomain lb ub :=
      mem_boxDomain_iff.mpr fun _ ↦ by norm_num [lb, ub]
    have hmin0 : IsMinOn basisSchwefel12 (boxDomain lb ub) 0 := fun y _ ↦ by
      change basisSchwefel12 0 ≤ basisSchwefel12 y
      rw [basisSchwefel12_zero]; exact basisSchwefel12_nonneg y
    have hslice := ((isCoordSeparableOn_iff.mp
      (isFullySeparableOn_iff_isCoordSeparableOn.mp hsep)) h0_mem).mp hmin0 p₀
    rw [boxDomain_def] at hc₂_mem hslice
    rw [isMinOn_coordSplice_singleton_pi_iff hc₂_mem] at hslice
    have hle : basisSchwefel12 (Function.update c₂ p₀ 0) ≤
        basisSchwefel12 (Function.update c₂ p₀ (-1 / 2)) :=
      hslice (by norm_num [lb, ub] : (-1 / 2 : ℝ) ∈ Set.Icc (lb p₀) (ub p₀))
    exact (basisSchwefel12_update_c2_lt hd).not_ge hle
  exact ⟨hc₂_mem, hnot, fun hall ↦ hnot (hall c₂ hc₂_mem)⟩

end VariationalNonseparability

end Papers.arxiv_2403_01192

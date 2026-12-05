/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import PaperLib.Probability.SakhanenkoQuantile.CondDensity
public import Papers.arxiv_2412_15043.DyadicBlocking

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Probability.Independence.InfinitePi

/-!
# Komlós–Major–Tusnády Dyadic Coupling Scheme

Top-down Komlós–Major–Tusnády (KMT) dyadic conditional quantile coupling for `2 ^ m` independent
source variables `ξ : Fin (2 ^ m) → Ω' → ℝ` on `(Ω', P')` and `2 ^ m` independent centered Gaussian
variables `η : Fin (2 ^ m) → Ω → ℝ` with matching positive variances `v : Fin (2 ^ m) → ℝ` on
`(Ω, P)`.

## Main declarations

* `Papers.arxiv_2412_15043.dyadicTreeIndices`: leaf indices in `Fin (2 ^ m)` below `(k, j)`, with
  `Papers.arxiv_2412_15043.dyadicTreeIndices_self`,
  `Papers.arxiv_2412_15043.dyadicTreeIndices_zero`,
  `Papers.arxiv_2412_15043.dyadicTreeIndices_split`, and
  `Papers.arxiv_2412_15043.dyadicTreeIndices_disjoint`.
* `Papers.arxiv_2412_15043.dyadicSourceSum`, `Papers.arxiv_2412_15043.dyadicGaussSum`,
  `Papers.arxiv_2412_15043.dyadicBlockVar`, `Papers.arxiv_2412_15043.dyadicAlphaLeft`,
  `Papers.arxiv_2412_15043.dyadicAlphaRight`, `Papers.arxiv_2412_15043.dyadicSourceDiff`,
  `Papers.arxiv_2412_15043.dyadicGaussDiff`: subtree sums, block variances, variance-ratio
  weights, and weighted differences, plus
  `Papers.arxiv_2412_15043.dyadicBlockIdx_eq_biUnion_dyadicTreeIndices`,
  `Papers.arxiv_2412_15043.sum_dyadicBlockIdx_eq_dyadicSourceSum`, and
  `Papers.arxiv_2412_15043.blockVarSum_eq_dyadicBlockVar`.
* `Papers.arxiv_2412_15043.dyadicCoupledSum`, `Papers.arxiv_2412_15043.dyadicCoupledDiff`:
  recursive KMT coupled subtree sums `ξ̃_{k, j}` and conditional quantile differences `T̃_{k, j}`,
  with `Papers.arxiv_2412_15043.dyadicCoupledSum_zero`,
  `Papers.arxiv_2412_15043.dyadicCoupledSum_succ_even`,
  `Papers.arxiv_2412_15043.dyadicCoupledSum_succ_odd`,
  `Papers.arxiv_2412_15043.dyadicCoupledSum_children_add`,
  `Papers.arxiv_2412_15043.dyadicCoupledSum_children_weightedDiff`, and
  `Papers.arxiv_2412_15043.dyadicCoupledSum_eq_sum_leaves`.
* `Papers.arxiv_2412_15043.lemma_L_B1`, `Papers.arxiv_2412_15043.lemma_L_B2`,
  `Papers.arxiv_2412_15043.hasLaw_pi_dyadicCoupledSum_prod_gaussDiff`,
  `Papers.arxiv_2412_15043.dyadicCoupledSum_and_gaussDiff_joint_iIndepFun`,
  `Papers.arxiv_2412_15043.dyadicCoupledDiff_ae_eq_smoothCondKernel`,
  `Papers.arxiv_2412_15043.dyadicCoupledDiff_ae_eq_smoothCondKernel_map`: marginal laws, joint
  independence, measurable dependence on `(η_{k, j})_{j < 2 ^ k}`, and smooth kernel bridge.

## Source correspondence

* `main.tex`: Section 5.2.1 (`\label{sec:DYAD-PROC}`, lines
  891–1001), `\eqref{VKJ-not}`, `\eqref{XX-0}`, `\eqref{SYST-dyad}`, Lemma `\label{L B1}`,
  Lemma `\label{L B2}`, and Section 5.2.3 (lines 1137–1195).

## Formalization Notes

* In Lemma `\label{L B2}` (lines 990 and 995 of `main.tex`), the
  index range is written $k = 0, \dots, m$, whereas $V_{k, j}$ and $\widetilde{T}_{k, j}$ are
  defined over $k = 0, \dots, m - 1$ (`k < m`; cf. lines 908, 920–923, and line 1491).
-/

@[expose] public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Dyadic Subtree Leaf Indices -/

section DyadicTreeIndices

/-- Leaf indices in `Fin (2 ^ m)` under dyadic node `(k, j)` (0-indexed `j < 2 ^ k`, `k ≤ m`). -/
def dyadicTreeIndices (m k j : ℕ) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun i ↦ j * 2 ^ (m - k) ≤ i.1 ∧ i.1 < (j + 1) * 2 ^ (m - k)

/-- Explicit filter characterization of `dyadicTreeIndices`. -/
lemma dyadicTreeIndices_def (m k j : ℕ) : dyadicTreeIndices m k j =
    Finset.univ.filter fun i ↦ j * 2 ^ (m - k) ≤ i.1 ∧ i.1 < (j + 1) * 2 ^ (m - k) := rfl

/-- Membership characterization for `dyadicTreeIndices m k j`. -/
@[simp] lemma mem_dyadicTreeIndices_iff {m k j : ℕ} {i : Fin (2 ^ m)} :
    i ∈ dyadicTreeIndices m k j ↔ j * 2 ^ (m - k) ≤ i.1 ∧ i.1 < (j + 1) * 2 ^ (m - k) := by
  rw [dyadicTreeIndices_def, Finset.mem_filter]; simp

/-- At `k = m`, `dyadicTreeIndices m m j` for `j < 2 ^ m` is `{⟨j, hj⟩}`. -/
lemma dyadicTreeIndices_self {m j : ℕ} (hj : j < 2 ^ m) : dyadicTreeIndices m m j = {⟨j, hj⟩} := by
  ext i; simp only [mem_dyadicTreeIndices_iff, Finset.mem_singleton, Nat.sub_self, pow_zero,
    mul_one, Fin.ext_iff]; omega

/-- At `(k, j) = (0, 0)`, `dyadicTreeIndices m 0 0` is `Finset.univ`. -/
@[simp] lemma dyadicTreeIndices_zero (m : ℕ) : dyadicTreeIndices m 0 0 = Finset.univ := by
  ext i; simp [mem_dyadicTreeIndices_iff, i.2]

/-- Out-of-range nodes `j ≥ 2 ^ k` at level `k ≤ m` have empty leaf index set. -/
lemma dyadicTreeIndices_eq_empty_of_ge {m k j : ℕ} (hk : k ≤ m) (hj : 2 ^ k ≤ j) :
    dyadicTreeIndices m k j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; rw [mem_dyadicTreeIndices_iff] at hi
  have hpow : 2 ^ m ≤ j * 2 ^ (m - k) := by
    calc 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
      _ ≤ j * 2 ^ (m - k) := Nat.mul_le_mul_right _ hj
  omega

/-- Left and right child subtrees `(k + 1, 2 * j)` and `(k + 1, 2 * j + 1)` are disjoint. -/
lemma disjoint_dyadicTreeIndices_children (m k j : ℕ) :
    Disjoint (dyadicTreeIndices m (k + 1) (2 * j)) (dyadicTreeIndices m (k + 1) (2 * j + 1)) := by
  rw [Finset.disjoint_left]; intro i hiL hiR; rw [mem_dyadicTreeIndices_iff] at hiL hiR
  set d := 2 ^ (m - (k + 1))
  have h1 : (2 * j + 1) * d = 2 * j * d + d := by ring
  omega

/-- For `k < m`, `dyadicTreeIndices m k j` splits into its left and right children. -/
lemma dyadicTreeIndices_split {m k : ℕ} (hk : k < m) (j : ℕ) :
    dyadicTreeIndices m k j =
      dyadicTreeIndices m (k + 1) (2 * j) ∪ dyadicTreeIndices m (k + 1) (2 * j + 1) := by
  ext i; simp only [Finset.mem_union, mem_dyadicTreeIndices_iff]
  set d := 2 ^ (m - (k + 1))
  have hpow : 2 ^ (m - k) = 2 * d := by
    dsimp [d]; rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
  have h1 : j * 2 ^ (m - k) = 2 * (j * d) := by rw [hpow]; ring
  have h2 : 2 * j * d = 2 * (j * d) := by ring
  have h3 : (2 * j + 1) * d = 2 * (j * d) + d := by ring
  have h4 : (2 * j + 1 + 1) * d = 2 * (j * d) + 2 * d := by ring
  have h5 : (j + 1) * 2 ^ (m - k) = 2 * (j * d) + 2 * d := by rw [hpow]; ring
  omega

/-- Distinct nodes `j₁ ≠ j₂` at level `k` have disjoint leaf index sets. -/
lemma dyadicTreeIndices_disjoint {m k j₁ j₂ : ℕ} (h : j₁ ≠ j₂) :
    Disjoint (dyadicTreeIndices m k j₁) (dyadicTreeIndices m k j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this h.symm (lt_of_le_of_ne (not_lt.mp hlt) h.symm)).symm
  rw [Finset.disjoint_left]; intro i hi1 hi2; rw [mem_dyadicTreeIndices_iff] at hi1 hi2
  have hstep : (j₁ + 1) * 2 ^ (m - k) ≤ j₂ * 2 ^ (m - k) := Nat.mul_le_mul_right _ hlt
  omega

/-- Every valid node `(k, j)` with `k ≤ m` and `j < 2 ^ k` has a nonempty leaf index set. -/
lemma dyadicTreeIndices_nonempty {m k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    (dyadicTreeIndices m k j).Nonempty := by
  have hlt : j * 2 ^ (m - k) < 2 ^ m := by
    calc j * 2 ^ (m - k) < 2 ^ k * 2 ^ (m - k) :=
          Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos (m - k))
      _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hk]
  refine ⟨⟨j * 2 ^ (m - k), hlt⟩, mem_dyadicTreeIndices_iff.mpr ⟨le_rfl, ?_⟩⟩
  calc j * 2 ^ (m - k) < j * 2 ^ (m - k) + 2 ^ (m - k) :=
        Nat.lt_add_of_pos_right (Nat.two_pow_pos (m - k))
    _ = (j + 1) * 2 ^ (m - k) := by ring

/-- At any level `k ≤ m`, the `2 ^ k` leaf blocks `dyadicTreeIndices m k j` partition
`Fin (2 ^ m)`. -/
lemma biUnion_dyadicTreeIndices {m k : ℕ} (hk : k ≤ m) :
    (Finset.range (2 ^ k)).biUnion (dyadicTreeIndices m k) = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_range, mem_dyadicTreeIndices_iff,
    Finset.mem_univ, iff_true]
  let d := 2 ^ (m - k)
  have hd_pos : 0 < d := Nat.two_pow_pos (m - k)
  refine ⟨i.1 / d, ?_, Nat.div_mul_le_self i.1 d, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hd_pos, show 2 ^ k * d = 2 ^ m by
      dsimp [d]; rw [← pow_add, Nat.add_sub_cancel' hk]]; exact i.2
  · calc i.1 = d * (i.1 / d) + i.1 % d := (Nat.div_add_mod i.1 d).symm
      _ < d * (i.1 / d) + d := Nat.add_lt_add_left (Nat.mod_lt i.1 hd_pos) _
      _ = (i.1 / d + 1) * d := by ring

end DyadicTreeIndices

/-! ### Dyadic Subtree Sums, Block Variances, Ratios, and Weighted Differences -/

section DyadicSumsAndVariances

/-- Dyadic subtree sum `ξ_{k, j} = ∑ i ∈ dyadicTreeIndices m k j, ξ i` on `Ω'`. -/
def dyadicSourceSum {Ω' : Type*} (m : ℕ) (ξ : Fin (2 ^ m) → Ω' → ℝ) (k j : ℕ) (ω' : Ω') : ℝ :=
  ∑ i ∈ dyadicTreeIndices m k j, ξ i ω'

/-- Unfolding lemma for `dyadicSourceSum`. -/
lemma dyadicSourceSum_def {Ω' : Type*} (m : ℕ) (ξ : Fin (2 ^ m) → Ω' → ℝ) (k j : ℕ) (ω' : Ω') :
    dyadicSourceSum m ξ k j ω' = ∑ i ∈ dyadicTreeIndices m k j, ξ i ω' := rfl

/-- At `k = m`, `dyadicSourceSum m ξ m j` equals `ξ ⟨j, hj⟩`. -/
lemma dyadicSourceSum_self {Ω' : Type*} {m j : ℕ} (ξ : Fin (2 ^ m) → Ω' → ℝ) (hj : j < 2 ^ m)
    (ω' : Ω') : dyadicSourceSum m ξ m j ω' = ξ ⟨j, hj⟩ ω' := by
  rw [dyadicSourceSum_def, dyadicTreeIndices_self hj, Finset.sum_singleton]

/-- At `(k, j) = (0, 0)`, `dyadicSourceSum m ξ 0 0` is `∑ i, ξ i`. -/
@[simp] lemma dyadicSourceSum_zero {Ω' : Type*} (m : ℕ) (ξ : Fin (2 ^ m) → Ω' → ℝ) (ω' : Ω') :
    dyadicSourceSum m ξ 0 0 ω' = ∑ i : Fin (2 ^ m), ξ i ω' := by
  rw [dyadicSourceSum_def, dyadicTreeIndices_zero]

/-- Dyadic splitting `ξ_{k, j} = ξ_{k+1, 2j} + ξ_{k+1, 2j+1}` for `k < m`. -/
lemma dyadicSourceSum_split {Ω' : Type*} {m k : ℕ} (ξ : Fin (2 ^ m) → Ω' → ℝ) (hk : k < m)
    (j : ℕ) (ω' : Ω') : dyadicSourceSum m ξ k j ω' =
      dyadicSourceSum m ξ (k + 1) (2 * j) ω' + dyadicSourceSum m ξ (k + 1) (2 * j + 1) ω' := by
  rw [dyadicSourceSum_def, dyadicSourceSum_def, dyadicSourceSum_def, dyadicTreeIndices_split hk,
    Finset.sum_union (disjoint_dyadicTreeIndices_children m k j)]

/-- Measurability of `dyadicSourceSum m ξ k j`. -/
@[fun_prop] lemma measurable_dyadicSourceSum {Ω' : Type*} [MeasurableSpace Ω'] (m : ℕ)
    {ξ : Fin (2 ^ m) → Ω' → ℝ} (hξ : ∀ i, Measurable (ξ i)) (k j : ℕ) :
    Measurable (dyadicSourceSum m ξ k j) := Finset.measurable_sum _ fun i _ ↦ hξ i

/-- Dyadic subtree sum `η_{k, j} = ∑ i ∈ dyadicTreeIndices m k j, η i` on `Ω`. -/
def dyadicGaussSum {Ω : Type*} (m : ℕ) (η : Fin (2 ^ m) → Ω → ℝ) (k j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ dyadicTreeIndices m k j, η i ω

/-- Unfolding lemma for `dyadicGaussSum`. -/
lemma dyadicGaussSum_def {Ω : Type*} (m : ℕ) (η : Fin (2 ^ m) → Ω → ℝ) (k j : ℕ) (ω : Ω) :
    dyadicGaussSum m η k j ω = ∑ i ∈ dyadicTreeIndices m k j, η i ω := rfl

/-- At `k = m`, `dyadicGaussSum m η m j` equals `η ⟨j, hj⟩`. -/
lemma dyadicGaussSum_self {Ω : Type*} {m j : ℕ} (η : Fin (2 ^ m) → Ω → ℝ) (hj : j < 2 ^ m)
    (ω : Ω) : dyadicGaussSum m η m j ω = η ⟨j, hj⟩ ω := dyadicSourceSum_self η hj ω

/-- At `(k, j) = (0, 0)`, `dyadicGaussSum m η 0 0` is `∑ i, η i`. -/
@[simp] lemma dyadicGaussSum_zero {Ω : Type*} (m : ℕ) (η : Fin (2 ^ m) → Ω → ℝ) (ω : Ω) :
    dyadicGaussSum m η 0 0 ω = ∑ i : Fin (2 ^ m), η i ω := dyadicSourceSum_zero m η ω

/-- Dyadic splitting `η_{k, j} = η_{k+1, 2j} + η_{k+1, 2j+1}` for `k < m`. -/
lemma dyadicGaussSum_split {Ω : Type*} {m k : ℕ} (η : Fin (2 ^ m) → Ω → ℝ) (hk : k < m)
    (j : ℕ) (ω : Ω) : dyadicGaussSum m η k j ω =
      dyadicGaussSum m η (k + 1) (2 * j) ω + dyadicGaussSum m η (k + 1) (2 * j + 1) ω :=
  dyadicSourceSum_split η hk j ω

/-- Measurability of `dyadicGaussSum m η k j`. -/
@[fun_prop] lemma measurable_dyadicGaussSum {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    {η : Fin (2 ^ m) → Ω → ℝ} (hη : ∀ i, Measurable (η i)) (k j : ℕ) :
    Measurable (dyadicGaussSum m η k j) := measurable_dyadicSourceSum m hη k j

/-- Dyadic subtree variance sum `B_{k, j} = ∑ i ∈ dyadicTreeIndices m k j, v i`. -/
def dyadicBlockVar (m : ℕ) (v : Fin (2 ^ m) → ℝ) (k j : ℕ) : ℝ :=
  ∑ i ∈ dyadicTreeIndices m k j, v i

/-- Unfolding lemma for `dyadicBlockVar`. -/
lemma dyadicBlockVar_def (m : ℕ) (v : Fin (2 ^ m) → ℝ) (k j : ℕ) :
    dyadicBlockVar m v k j = ∑ i ∈ dyadicTreeIndices m k j, v i := rfl

/-- At `k = m`, `dyadicBlockVar m v m j` equals `v ⟨j, hj⟩`. -/
lemma dyadicBlockVar_self {m j : ℕ} (v : Fin (2 ^ m) → ℝ) (hj : j < 2 ^ m) :
    dyadicBlockVar m v m j = v ⟨j, hj⟩ := by
  rw [dyadicBlockVar_def, dyadicTreeIndices_self hj, Finset.sum_singleton]

/-- At `(k, j) = (0, 0)`, `dyadicBlockVar m v 0 0` is `∑ i, v i`. -/
@[simp] lemma dyadicBlockVar_zero (m : ℕ) (v : Fin (2 ^ m) → ℝ) :
    dyadicBlockVar m v 0 0 = ∑ i : Fin (2 ^ m), v i := by
  rw [dyadicBlockVar_def, dyadicTreeIndices_zero]

/-- Dyadic variance splitting `B_{k, j} = B_{k+1, 2j} + B_{k+1, 2j+1}` for `k < m`. -/
lemma dyadicBlockVar_split {m k : ℕ} (v : Fin (2 ^ m) → ℝ) (hk : k < m) (j : ℕ) :
    dyadicBlockVar m v k j =
      dyadicBlockVar m v (k + 1) (2 * j) + dyadicBlockVar m v (k + 1) (2 * j + 1) := by
  rw [dyadicBlockVar_def, dyadicBlockVar_def, dyadicBlockVar_def, dyadicTreeIndices_split hk,
    Finset.sum_union (disjoint_dyadicTreeIndices_children m k j)]

/-- Nonnegativity of `dyadicBlockVar m v k j` when all leaf variances are nonnegative. -/
lemma dyadicBlockVar_nonneg {m : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 ≤ v i) (k j : ℕ) :
    0 ≤ dyadicBlockVar m v k j := Finset.sum_nonneg fun i _ ↦ hv i

/-- Strict positivity of `dyadicBlockVar m v k j` for `k ≤ m`, `j < 2 ^ k`. -/
lemma dyadicBlockVar_pos {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (hk : k ≤ m) (hj : j < 2 ^ k) : 0 < dyadicBlockVar m v k j :=
  Finset.sum_pos (fun i _ ↦ hv i) (dyadicTreeIndices_nonempty hk hj)

/-- Strict positivity of both child block variances for `k < m`, `j < 2 ^ k`. -/
lemma dyadicBlockVar_children_pos {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (hk : k < m) (hj : j < 2 ^ k) :
    0 < dyadicBlockVar m v (k + 1) (2 * j) ∧ 0 < dyadicBlockVar m v (k + 1) (2 * j + 1) :=
  ⟨dyadicBlockVar_pos hv hk (by rw [pow_succ']; omega),
    dyadicBlockVar_pos hv hk (by rw [pow_succ']; omega)⟩

/-- Left variance-ratio weight `α_{k+1, 2j-1} = √(B_{k+1, 2j} / B_{k+1, 2j+1})` (0-indexed). -/
noncomputable def dyadicAlphaLeft (m : ℕ) (v : Fin (2 ^ m) → ℝ) (k j : ℕ) : ℝ :=
  Real.sqrt (dyadicBlockVar m v (k + 1) (2 * j) / dyadicBlockVar m v (k + 1) (2 * j + 1))

/-- Right variance-ratio weight `α_{k+1, 2j} = √(B_{k+1, 2j+1} / B_{k+1, 2j})` (0-indexed). -/
noncomputable def dyadicAlphaRight (m : ℕ) (v : Fin (2 ^ m) → ℝ) (k j : ℕ) : ℝ :=
  Real.sqrt (dyadicBlockVar m v (k + 1) (2 * j + 1) / dyadicBlockVar m v (k + 1) (2 * j))

/-- Unfolding lemma for `dyadicAlphaLeft`. -/
lemma dyadicAlphaLeft_def (m : ℕ) (v : Fin (2 ^ m) → ℝ) (k j : ℕ) : dyadicAlphaLeft m v k j =
    Real.sqrt (dyadicBlockVar m v (k + 1) (2 * j) / dyadicBlockVar m v (k + 1) (2 * j + 1)) := rfl

/-- Unfolding lemma for `dyadicAlphaRight`. -/
lemma dyadicAlphaRight_def (m : ℕ) (v : Fin (2 ^ m) → ℝ) (k j : ℕ) : dyadicAlphaRight m v k j =
    Real.sqrt (dyadicBlockVar m v (k + 1) (2 * j + 1) / dyadicBlockVar m v (k + 1) (2 * j)) := rfl

/-- Strict positivity of `dyadicAlphaLeft m v k j` for `k < m`, `j < 2 ^ k`. -/
lemma dyadicAlphaLeft_pos {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (hk : k < m) (hj : j < 2 ^ k) : 0 < dyadicAlphaLeft m v k j := by
  obtain ⟨hL, hR⟩ := dyadicBlockVar_children_pos hv hk hj; exact Real.sqrt_pos.mpr (div_pos hL hR)

/-- Strict positivity of `dyadicAlphaRight m v k j` for `k < m`, `j < 2 ^ k`. -/
lemma dyadicAlphaRight_pos {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (hk : k < m) (hj : j < 2 ^ k) : 0 < dyadicAlphaRight m v k j := by
  obtain ⟨hL, hR⟩ := dyadicBlockVar_children_pos hv hk hj; exact Real.sqrt_pos.mpr (div_pos hR hL)

/-- Strict positivity of `dyadicAlphaLeft + dyadicAlphaRight` for `k < m`, `j < 2 ^ k`. -/
lemma dyadicAlphaLeft_add_right_pos {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (hk : k < m) (hj : j < 2 ^ k) : 0 < dyadicAlphaLeft m v k j + dyadicAlphaRight m v k j :=
  add_pos (dyadicAlphaLeft_pos hv hk hj) (dyadicAlphaRight_pos hv hk hj)

/-- Reciprocal identity `dyadicAlphaLeft * dyadicAlphaRight = 1` for `k < m`, `j < 2 ^ k`. -/
lemma dyadicAlphaLeft_mul_right_eq_one {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (hk : k < m) (hj : j < 2 ^ k) : dyadicAlphaLeft m v k j * dyadicAlphaRight m v k j = 1 := by
  obtain ⟨hL, hR⟩ := dyadicBlockVar_children_pos hv hk hj
  rw [dyadicAlphaLeft_def, dyadicAlphaRight_def, ← Real.sqrt_mul (div_nonneg hL.le hR.le),
    div_mul_div_cancel₀ hR.ne', div_self hL.ne', Real.sqrt_one]

/-- Variance-balanced weighted difference `T_{k, j} = α_R * ξ_{k+1, 2j} - α_L * ξ_{k+1, 2j+1}`. -/
noncomputable def dyadicSourceDiff {Ω' : Type*} (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (k j : ℕ) (ω' : Ω') : ℝ :=
  dyadicAlphaRight m v k j * dyadicSourceSum m ξ (k + 1) (2 * j) ω' -
    dyadicAlphaLeft m v k j * dyadicSourceSum m ξ (k + 1) (2 * j + 1) ω'

/-- Unfolding lemma for `dyadicSourceDiff`. -/
lemma dyadicSourceDiff_def {Ω' : Type*} (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (k j : ℕ) (ω' : Ω') : dyadicSourceDiff m v ξ k j ω' =
      dyadicAlphaRight m v k j * dyadicSourceSum m ξ (k + 1) (2 * j) ω' -
        dyadicAlphaLeft m v k j * dyadicSourceSum m ξ (k + 1) (2 * j + 1) ω' := rfl

/-- Measurability of `dyadicSourceDiff m v ξ k j`. -/
@[fun_prop] lemma measurable_dyadicSourceDiff {Ω' : Type*} [MeasurableSpace Ω'] (m : ℕ)
    (v : Fin (2 ^ m) → ℝ) {ξ : Fin (2 ^ m) → Ω' → ℝ} (hξ : ∀ i, Measurable (ξ i)) (k j : ℕ) :
    Measurable (dyadicSourceDiff m v ξ k j) :=
  (measurable_const.mul (measurable_dyadicSourceSum m hξ (k + 1) (2 * j))).sub
    (measurable_const.mul (measurable_dyadicSourceSum m hξ (k + 1) (2 * j + 1)))

/-- Variance-balanced Gaussian weighted difference
`V_{k, j} = α_R * η_{k+1, 2j} - α_L * η_{k+1, 2j+1}` (`\eqref{VKJ-not}`). -/
noncomputable def dyadicGaussDiff {Ω : Type*} (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (η : Fin (2 ^ m) → Ω → ℝ) (k j : ℕ) (ω : Ω) : ℝ :=
  dyadicAlphaRight m v k j * dyadicGaussSum m η (k + 1) (2 * j) ω -
    dyadicAlphaLeft m v k j * dyadicGaussSum m η (k + 1) (2 * j + 1) ω

/-- Unfolding lemma for `dyadicGaussDiff`. -/
lemma dyadicGaussDiff_def {Ω : Type*} (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (η : Fin (2 ^ m) → Ω → ℝ) (k j : ℕ) (ω : Ω) : dyadicGaussDiff m v η k j ω =
      dyadicAlphaRight m v k j * dyadicGaussSum m η (k + 1) (2 * j) ω -
        dyadicAlphaLeft m v k j * dyadicGaussSum m η (k + 1) (2 * j + 1) ω := rfl

/-- Measurability of `dyadicGaussDiff m v η k j`. -/
@[fun_prop] lemma measurable_dyadicGaussDiff {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (v : Fin (2 ^ m) → ℝ) {η : Fin (2 ^ m) → Ω → ℝ} (hη : ∀ i, Measurable (η i)) (k j : ℕ) :
    Measurable (dyadicGaussDiff m v η k j) := measurable_dyadicSourceDiff m v hη k j

/-- Bridge from `dyadicBlockIdx` to `dyadicTreeIndices`: for `k ≤ m` and `j < 2 ^ k`, `I_{k, j}^m`
is the disjoint union of the leaf blocks `I_{m, r}^m` over `r ∈ dyadicTreeIndices m k j`. -/
theorem dyadicBlockIdx_eq_biUnion_dyadicTreeIndices {n M m k j : ℕ} (v : ℕ → ℝ)
    (hk : k ≤ m) (hj : j < 2 ^ k) : dyadicBlockIdx n M m k j v =
      (dyadicTreeIndices m k j).biUnion (fun r ↦ dyadicBlockIdx n M m m r.1 v) := by
  generalize hd : m - k = d
  induction d generalizing k j with
  | zero =>
    have hk_eq : k = m := by omega
    subst hk_eq; rw [dyadicTreeIndices_self hj, Finset.singleton_biUnion]
  | succ d ih =>
    have hk_lt : k < m := by omega
    have ihL := ih (k := k + 1) (j := 2 * j) (by omega) (by rw [pow_succ']; omega) (by omega)
    have ihR := ih (k := k + 1) (j := 2 * j + 1) (by omega) (by rw [pow_succ']; omega) (by omega)
    rw [dyadicBlockIdx_split, dyadicTreeIndices_split hk_lt, Finset.union_biUnion, ihL, ihR]

/-- Summing `Y` over `dyadicBlockIdx n M m k j v` (`k ≤ m`, `j < 2 ^ k`) coincides with
`dyadicSourceSum` applied to the leaf block sums `r ↦ ∑ i ∈ dyadicBlockIdx n M m m r.1 v, Y i`. -/
theorem sum_dyadicBlockIdx_eq_dyadicSourceSum {Ω' : Type*} {n M m k j : ℕ} (v : ℕ → ℝ)
    (Y : ℕ → Ω' → ℝ) (hk : k ≤ m) (hj : j < 2 ^ k) (ω' : Ω') :
    (∑ i ∈ dyadicBlockIdx n M m k j v, Y i ω') = dyadicSourceSum m
      (fun r : Fin (2 ^ m) ↦ fun ω' ↦ ∑ i ∈ dyadicBlockIdx n M m m r.1 v, Y i ω') k j ω' := by
  rw [dyadicBlockIdx_eq_biUnion_dyadicTreeIndices v hk hj, dyadicSourceSum_def, Finset.sum_biUnion]
  exact fun _ _ _ _ hne ↦ dyadicBlockIdx_disjoint v (Fin.val_ne_of_ne hne)

/-- `blockVarSum n M m k j v` (`k ≤ m`, `j < 2 ^ k`) coincides with `dyadicBlockVar` applied to the
leaf block variances `r ↦ blockVarSum n M m m r.1 v`. -/
theorem blockVarSum_eq_dyadicBlockVar {n M m k j : ℕ} (v : ℕ → ℝ) (hk : k ≤ m) (hj : j < 2 ^ k) :
    blockVarSum n M m k j v =
      dyadicBlockVar m (fun r : Fin (2 ^ m) ↦ blockVarSum n M m m r.1 v) k j := by
  simp_rw [blockVarSum_def, dyadicBlockVar_def,
    dyadicBlockIdx_eq_biUnion_dyadicTreeIndices v hk hj]
  exact Finset.sum_biUnion fun _ _ _ _ hne ↦ dyadicBlockIdx_disjoint v (Fin.val_ne_of_ne hne)

end DyadicSumsAndVariances

/-! ### Top-Down Recursive KMT Dyadic Coupling -/

section DyadicCoupling

/-- Top-down recursive Komlós–Major–Tusnády coupled subtree sums `ξ̃_{k, j}` on `Ω`. -/
noncomputable def dyadicCoupledSum {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, j, ω =>
    if j = 0 then
      (P'.map (dyadicSourceSum m ξ 0 0)).quantile
        (cdf (gaussianReal 0 (dyadicBlockVar m v 0 0).toNNReal) (dyadicGaussSum m η 0 0 ω))
    else 0
  | k + 1, l, ω =>
    if l < 2 ^ (k + 1) then
      let j := l / 2
      let x₀ := dyadicCoupledSum P' m v ξ η k j ω
      let t₀ := condQuantileMap
        (condDistrib (dyadicSourceDiff m v ξ k j) (dyadicSourceSum m ξ k j) P')
        (dyadicBlockVar m v k j).toNNReal x₀ (dyadicGaussDiff m v η k j ω)
      if l % 2 = 0 then
        linearReconstructLeft (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j) x₀ t₀
      else
        linearReconstructRight (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j) x₀ t₀
    else 0

/-- Conditional quantile transformation `T̃_{k, j}` (`\eqref{XX-0}`) of `V_{k, j}` given
`ξ̃_{k, j}`. -/
noncomputable def dyadicCoupledDiff {Ω Ω' : Type*} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsFiniteMeasure P'] (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) (k j : ℕ) (ω : Ω) : ℝ :=
  condQuantileMap (condDistrib (dyadicSourceDiff m v ξ k j) (dyadicSourceSum m ξ k j) P')
    (dyadicBlockVar m v k j).toNNReal (dyadicCoupledSum P' m v ξ η k j ω)
    (dyadicGaussDiff m v η k j ω)

section CouplingIdentities

variable {Ω Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsFiniteMeasure P']

/-- Unfolding lemma for `dyadicCoupledDiff`. -/
lemma dyadicCoupledDiff_def (m : ℕ) (v : Fin (2 ^ m) → ℝ) (ξ : Fin (2 ^ m) → Ω' → ℝ)
    (η : Fin (2 ^ m) → Ω → ℝ) (k j : ℕ) (ω : Ω) : dyadicCoupledDiff P' m v ξ η k j ω =
      condQuantileMap (condDistrib (dyadicSourceDiff m v ξ k j) (dyadicSourceSum m ξ k j) P')
        (dyadicBlockVar m v k j).toNNReal (dyadicCoupledSum P' m v ξ η k j ω)
        (dyadicGaussDiff m v η k j ω) := rfl

/-- Root formula for `dyadicCoupledSum` at `(k, j) = (0, 0)`. -/
@[simp] theorem dyadicCoupledSum_zero (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) (ω : Ω) :
    dyadicCoupledSum P' m v ξ η 0 0 ω = (P'.map (dyadicSourceSum m ξ 0 0)).quantile
      (cdf (gaussianReal 0 (dyadicBlockVar m v 0 0).toNNReal) (dyadicGaussSum m η 0 0 ω)) := by
  simp [dyadicCoupledSum]

/-- Out-of-range guard: `dyadicCoupledSum P' m v ξ η k j ω = 0` whenever `2 ^ k ≤ j`. -/
theorem dyadicCoupledSum_of_ge (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) {k j : ℕ} (hj : 2 ^ k ≤ j) (ω : Ω) :
    dyadicCoupledSum P' m v ξ η k j ω = 0 := by
  cases k with
  | zero => simp [dyadicCoupledSum, show j ≠ 0 by simp at hj; omega]
  | succ k => simp [dyadicCoupledSum, not_lt.mpr hj]

/-- Left child recursion formula (`2 * j`) for `dyadicCoupledSum` when `j < 2 ^ k`. -/
theorem dyadicCoupledSum_succ_even (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) {k j : ℕ} (hj : j < 2 ^ k) (ω : Ω) :
    dyadicCoupledSum P' m v ξ η (k + 1) (2 * j) ω =
      linearReconstructLeft (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j)
        (dyadicCoupledSum P' m v ξ η k j ω) (dyadicCoupledDiff P' m v ξ η k j ω) := by
  simp [dyadicCoupledSum, show 2 * j < 2 ^ (k + 1) by rw [pow_succ']; omega,
    show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, dyadicCoupledDiff_def]

/-- Right child recursion formula (`2 * j + 1`) for `dyadicCoupledSum` when `j < 2 ^ k`. -/
theorem dyadicCoupledSum_succ_odd (m : ℕ) (v : Fin (2 ^ m) → ℝ)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) {k j : ℕ} (hj : j < 2 ^ k) (ω : Ω) :
    dyadicCoupledSum P' m v ξ η (k + 1) (2 * j + 1) ω =
      linearReconstructRight (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j)
        (dyadicCoupledSum P' m v ξ η k j ω) (dyadicCoupledDiff P' m v ξ η k j ω) := by
  simp [dyadicCoupledSum, show 2 * j + 1 < 2 ^ (k + 1) by rw [pow_succ']; omega,
    show (2 * j + 1) / 2 = j by omega, dyadicCoupledDiff_def]

/-- Second equation of `\eqref{SYST-dyad}`: `ξ̃_{k+1, 2j} + ξ̃_{k+1, 2j+1} = ξ̃_{k, j}`. -/
theorem dyadicCoupledSum_children_add {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) (hk : k < m) (hj : j < 2 ^ k) (ω : Ω) :
    dyadicCoupledSum P' m v ξ η (k + 1) (2 * j) ω +
        dyadicCoupledSum P' m v ξ η (k + 1) (2 * j + 1) ω =
      dyadicCoupledSum P' m v ξ η k j ω := by
  rw [dyadicCoupledSum_succ_even P' m v ξ η hj, dyadicCoupledSum_succ_odd P' m v ξ η hj]
  exact linearReconstructLeft_add_right (dyadicAlphaLeft_add_right_pos hv hk hj).ne' _ _

/-- First equation of `\eqref{SYST-dyad}`:
`α_R * ξ̃_{k+1, 2j} - α_L * ξ̃_{k+1, 2j+1} = T̃_{k, j}`. -/
theorem dyadicCoupledSum_children_weightedDiff {m k j : ℕ} {v : Fin (2 ^ m) → ℝ}
    (hv : ∀ i, 0 < v i) (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ)
    (hk : k < m) (hj : j < 2 ^ k) (ω : Ω) :
    dyadicAlphaRight m v k j * dyadicCoupledSum P' m v ξ η (k + 1) (2 * j) ω -
        dyadicAlphaLeft m v k j * dyadicCoupledSum P' m v ξ η (k + 1) (2 * j + 1) ω =
      dyadicCoupledDiff P' m v ξ η k j ω := by
  rw [dyadicCoupledSum_succ_even P' m v ξ η hj, dyadicCoupledSum_succ_odd P' m v ξ η hj]
  exact weightedDiff_linearReconstruct (dyadicAlphaLeft_add_right_pos hv hk hj).ne' _ _

/-- Subtree additivity: for `k ≤ m` and `j < 2 ^ k`, `ξ̃_{k, j}` equals the sum of the coupled leaf
variables `ξ̃_{m, i}` over `i ∈ dyadicTreeIndices m k j`. -/
theorem dyadicCoupledSum_eq_sum_leaves {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} (hv : ∀ i, 0 < v i)
    (ξ : Fin (2 ^ m) → Ω' → ℝ) (η : Fin (2 ^ m) → Ω → ℝ) (hk : k ≤ m) (hj : j < 2 ^ k) (ω : Ω) :
    dyadicCoupledSum P' m v ξ η k j ω =
      ∑ i ∈ dyadicTreeIndices m k j, dyadicCoupledSum P' m v ξ η m i.1 ω := by
  generalize hd : m - k = d
  induction d generalizing k j with
  | zero =>
    have hk_eq : k = m := by omega
    subst hk_eq; rw [dyadicTreeIndices_self hj, Finset.sum_singleton]
  | succ d ih =>
    have hk_lt : k < m := by omega
    have ihL := ih (k := k + 1) (j := 2 * j) (by omega) (by rw [pow_succ']; omega) (by omega)
    have ihR := ih (k := k + 1) (j := 2 * j + 1) (by omega) (by rw [pow_succ']; omega) (by omega)
    rw [← dyadicCoupledSum_children_add P' hv ξ η hk_lt hj ω, ihL, ihR,
      ← Finset.sum_union (disjoint_dyadicTreeIndices_children m k j),
      ← dyadicTreeIndices_split hk_lt j]

end CouplingIdentities

/-- Measurability of `dyadicCoupledSum P' m v ξ η k j` for all `k ≤ m` and `j : ℕ`. -/
@[fun_prop] theorem measurable_dyadicCoupledSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') [IsFiniteMeasure P'] {m : ℕ} {v : Fin (2 ^ m) → ℝ}
    (hv : ∀ i, 0 < v i) (ξ : Fin (2 ^ m) → Ω' → ℝ) {η : Fin (2 ^ m) → Ω → ℝ}
    (hη : ∀ i, Measurable (η i)) :
    ∀ {k : ℕ}, k ≤ m → ∀ j : ℕ, Measurable (dyadicCoupledSum P' m v ξ η k j)
  | 0, _, j => by
    by_cases hj : j = 0
    · subst hj; rw [funext (dyadicCoupledSum_zero P' m v ξ η)]
      exact (Measure.measurable_quantile _).comp
        ((cdf _).mono.measurable.comp (measurable_dyadicGaussSum m hη 0 0))
    · rw [show dyadicCoupledSum P' m v ξ η 0 j = fun _ ↦ 0 by ext ω; simp [dyadicCoupledSum, hj]]
      exact measurable_const
  | k + 1, hk, l => by
    by_cases hl : l < 2 ^ (k + 1)
    · have hj : l / 2 < 2 ^ k := by rw [pow_succ'] at hl; omega
      have hparent := measurable_dyadicCoupledSum P' hv ξ hη (Nat.le_of_succ_le hk) (l / 2)
      have hB_ne := (Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv (Nat.le_of_succ_le hk) hj)).ne'
      have hdiff : Measurable (dyadicCoupledDiff P' m v ξ η k (l / 2)) :=
        (measurable_condQuantileMap _ hB_ne).comp
          (hparent.prodMk (measurable_dyadicGaussDiff m v hη k (l / 2)))
      by_cases hmod : l % 2 = 0
      · rw [show l = 2 * (l / 2) by omega, funext (dyadicCoupledSum_succ_even P' m v ξ η hj)]
        exact (measurable_linearReconstructLeft _ _).comp (hparent.prodMk hdiff)
      · rw [show l = 2 * (l / 2) + 1 by omega, funext (dyadicCoupledSum_succ_odd P' m v ξ η hj)]
        exact (measurable_linearReconstructRight _ _).comp (hparent.prodMk hdiff)
    · rw [funext (dyadicCoupledSum_of_ge P' m v ξ η (not_lt.mp hl))]; exact measurable_const

/-- Measurability of `dyadicCoupledDiff P' m v ξ η k j` for `k < m` and `j < 2 ^ k`. -/
@[fun_prop] theorem measurable_dyadicCoupledDiff {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') [IsFiniteMeasure P'] {m k j : ℕ} {v : Fin (2 ^ m) → ℝ}
    (hv : ∀ i, 0 < v i) (ξ : Fin (2 ^ m) → Ω' → ℝ) {η : Fin (2 ^ m) → Ω → ℝ}
    (hη : ∀ i, Measurable (η i)) (hk : k < m) (hj : j < 2 ^ k) :
    Measurable (dyadicCoupledDiff P' m v ξ η k j) :=
  (measurable_condQuantileMap _
    (Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv hk.le hj)).ne').comp
    ((measurable_dyadicCoupledSum P' hv ξ hη hk.le j).prodMk
      (measurable_dyadicGaussDiff m v hη k j))

end DyadicCoupling

/-! ### Distributional Properties: Lemma B.1, Lemma B.2, and Smooth Kernel Bridge -/

section DistributionalProperties

private lemma iIndepFun_of_all_eq {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hsub : ∀ a b : ι, a = b) (f : ∀ i, Ω₀ → β i) : iIndepFun f μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
  · simp
  · have hS : S = {i₀} := by ext j; simp [hsub j i₀, hi₀]
    subst hS; simp

private lemma iIndepFun_bool_of_indepFun {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {f g : Ω₀ → ℝ} (h : IndepFun f g μ) :
    iIndepFun (fun (b : Bool) ω ↦ if b then g ω else f ω) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · have hS : S = insert false {true} := by ext b; cases b <;> simp [hf, ht]
    subst hS
    rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.prod_pair Bool.false_ne_true]
    simpa using h.measure_inter_preimage_eq_mul (sets false) (sets true)
      (hsets false (by simp)) (hsets true (by simp))
  · have hS : S = {false} := by ext b; cases b <;> simp [hf, ht]
    subst hS; simp
  · have hS : S = {true} := by ext b; cases b <;> simp [hf, ht]
    subst hS; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [hf, ht]
    subst hS; simp

private lemma iIndepFun_curry {Ω₀ α : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {κ : α → Type*} {𝓧 : (a : α) → κ a → Type*}
    [∀ a j, MeasurableSpace (𝓧 a j)] {X : (a : α) → (j : κ a) → Ω₀ → 𝓧 a j}
    (mX : ∀ a j, Measurable (X a j))
    (h : iIndepFun (fun (p : (a : α) × κ a) ω ↦ X p.1 p.2 ω) μ) :
    iIndepFun (fun a ω j ↦ X a j ω) μ := by
  have hflat := h.map_fun_eq_infinitePi_map (fun p ↦ mX p.1 p.2)
  have hrow : ∀ a, μ.map (fun ω j ↦ X a j ω) = Measure.infinitePi (fun j ↦ μ.map (X a j)) :=
    fun a ↦ (h.precomp (g := fun j ↦ (⟨a, j⟩ : (a : α) × κ a))
      (fun _ _ heq ↦ eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).map_fun_eq_infinitePi_map (mX a)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun a ↦ Measurable.of_eval fun j ↦ mX a j)]
  have hcomp : (MeasurableEquiv.piCurry 𝓧) ∘ (fun ω (p : (a : α) × κ a) ↦ X p.1 p.2 ω) =
      fun ω a j ↦ X a j ω := by ext; simp [Sigma.curry]
  rw [← hcomp, ← Measure.map_map (MeasurableEquiv.piCurry 𝓧).measurable
    (Measurable.of_eval fun p ↦ mX p.1 p.2), hflat,
    Measure.infinitePi_map_piCurry (fun a j ↦ μ.map (X a j))]
  simp_rw [← hrow]

private lemma iIndepFun_finsetSum_of_pairwise_disjoint {Ω₀ ι α : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : ι → Ω₀ → ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {S : α → Finset ι} (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun a ω ↦ ∑ i ∈ S a, Z i ω) μ := by
  have hinj : Function.Injective (fun p : (a : α) × ↥(S a) ↦ (p.2 : ι)) := by
    rintro ⟨a₁, i₁, hi₁⟩ ⟨a₂, i₂, hi₂⟩ (heq : i₁ = i₂); subst heq
    have ha : a₁ = a₂ := by by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hi₁ hi₂
    subst ha; rfl
  have hrows := iIndepFun_curry (X := fun (a : α) (j : ↥(S a)) ω ↦ Z j.1 ω)
    (fun _ j ↦ hZ_meas j.1) (hZ_indep.precomp hinj)
  have hc := hrows.comp (fun (a : α) (u : ↥(S a) → ℝ) ↦ ∑ j : ↥(S a), u j)
    (fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hfun : (fun (a : α) ω ↦ ∑ j : ↥(S a), Z j.1 ω) = fun a ω ↦ ∑ i ∈ S a, Z i ω := by
    ext a ω; exact Finset.sum_coe_sort (S a) (fun i ↦ Z i ω)
  simpa only [Function.comp_def, hfun] using hc

private lemma hasLaw_finsetSum_gaussianReal {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z : ι → Ω₀ → ℝ} {v : ι → ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i)) (hv : ∀ i, 0 ≤ v i)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 (v i).toNNReal) μ) (S : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ S, Z i ω) (gaussianReal 0 (∑ i ∈ S, v i).toNNReal) μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq EventuallyEq.rfl
  | @insert a s ha ih =>
    have hdisj : Pairwise (Disjoint on (fun b : Bool ↦ if b then s else {a})) := by
      intro b₁ b₂ hne; cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact Finset.disjoint_singleton_left.mpr ha
      · exact (Finset.disjoint_singleton_left.mpr ha).symm
      · exact absurd rfl hne
    have hind_pair := (iIndepFun_finsetSum_of_pairwise_disjoint hZ_indep hZ_meas hdisj).indepFun
      Bool.false_ne_true
    have h0 : (fun ω ↦ ∑ i ∈ (if false then s else {a}), Z i ω) = Z a := by ext ω; simp
    have h1 : (fun ω ↦ ∑ i ∈ (if true then s else {a}), Z i ω) = fun ω ↦ ∑ i ∈ s, Z i ω := by
      ext ω; simp
    rw [h0, h1] at hind_pair
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_pair (hlaw a) ih
    rw [zero_add, ← Real.toNNReal_add (hv a) (Finset.sum_nonneg fun i _ ↦ hv i),
      ← Finset.sum_insert ha] at hmap
    exact ⟨(Finset.measurable_sum _ fun i _ ↦ hZ_meas i).aemeasurable,
      by simpa only [Pi.add_def, Finset.sum_insert ha] using hmap⟩

/-- Mutual independence of `(dyadicSourceSum m ξ k j)_{j : Fin (2 ^ k)}`. -/
theorem dyadicSourceSum_iIndepFun {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m k : ℕ} {ξ : Fin (2 ^ m) → Ω' → ℝ}
    (hξ_indep : iIndepFun ξ P') (hξ_meas : ∀ i, Measurable (ξ i)) :
    iIndepFun (fun j : Fin (2 ^ k) ↦ dyadicSourceSum m ξ k j.1) P' :=
  iIndepFun_finsetSum_of_pairwise_disjoint hξ_indep hξ_meas
    fun _ _ hne ↦ dyadicTreeIndices_disjoint (Fin.val_ne_of_ne hne)

/-- Independence of sibling source child sums `ξ_{k+1, 2j}` and `ξ_{k+1, 2j+1}`. -/
theorem dyadicSourceSum_children_indepFun {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m : ℕ} {ξ : Fin (2 ^ m) → Ω' → ℝ}
    (hξ_indep : iIndepFun ξ P') (hξ_meas : ∀ i, Measurable (ξ i)) (k j : ℕ) :
    IndepFun (dyadicSourceSum m ξ (k + 1) (2 * j))
      (dyadicSourceSum m ξ (k + 1) (2 * j + 1)) P' := by
  let S : Bool → Finset (Fin (2 ^ m)) := fun b ↦
    if b then dyadicTreeIndices m (k + 1) (2 * j + 1) else dyadicTreeIndices m (k + 1) (2 * j)
  have hdisj : Pairwise (Disjoint on S) := by
    intro b₁ b₂ hne; cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact disjoint_dyadicTreeIndices_children m k j
    · exact (disjoint_dyadicTreeIndices_children m k j).symm
    · exact absurd rfl hne
  have hind := (iIndepFun_finsetSum_of_pairwise_disjoint hξ_indep hξ_meas hdisj).indepFun
    Bool.false_ne_true
  have h0 : (fun ω' ↦ ∑ i ∈ S false, ξ i ω') = dyadicSourceSum m ξ (k + 1) (2 * j) := by
    ext ω'; simp [S, dyadicSourceSum_def]
  have h1 : (fun ω' ↦ ∑ i ∈ S true, ξ i ω') = dyadicSourceSum m ξ (k + 1) (2 * j + 1) := by
    ext ω'; simp [S, dyadicSourceSum_def]
  rwa [h0, h1] at hind

/-- Mutual independence of `(dyadicGaussSum m η k j)_{j : Fin (2 ^ k)}`. -/
theorem dyadicGaussSum_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k : ℕ} {η : Fin (2 ^ m) → Ω → ℝ}
    (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i)) :
    iIndepFun (fun j : Fin (2 ^ k) ↦ dyadicGaussSum m η k j.1) P :=
  dyadicSourceSum_iIndepFun hη_indep hη_meas

/-- Centered Gaussian law `gaussianReal 0 (dyadicBlockVar m v k j).toNNReal` of
`dyadicGaussSum m η k j`. -/
theorem hasLaw_dyadicGaussSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {v : Fin (2 ^ m) → ℝ} {η : Fin (2 ^ m) → Ω → ℝ}
    (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i)) (hv : ∀ i, 0 ≤ v i)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) (k j : ℕ) :
    HasLaw (dyadicGaussSum m η k j) (gaussianReal 0 (dyadicBlockVar m v k j).toNNReal) P :=
  hasLaw_finsetSum_gaussianReal hη_indep hη_meas hv hη_law (dyadicTreeIndices m k j)

private lemma orth_dyadicGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} {η : Fin (2 ^ m) → Ω → ℝ}
    (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i)) (hv : ∀ i, 0 < v i)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P)
    (hk : k < m) (hj : j < 2 ^ k) :
    HasLaw (dyadicGaussSum m η k j) (gaussianReal 0 (dyadicBlockVar m v k j).toNNReal) P ∧
      HasLaw (dyadicGaussDiff m v η k j) (gaussianReal 0 (dyadicBlockVar m v k j).toNNReal) P ∧
      IndepFun (dyadicGaussSum m η k j) (dyadicGaussDiff m v η k j) P := by
  obtain ⟨hvL, hvR⟩ := dyadicBlockVar_children_pos hv hk hj
  have h0 : ∀ i, 0 ≤ v i := fun i ↦ (hv i).le
  have horth := indepFun_sum_weightedDiff_gaussian (γ := ℝ) hvL hvR
    (hasLaw_dyadicGaussSum hη_indep hη_meas h0 hη_law (k + 1) (2 * j))
    (hasLaw_dyadicGaussSum hη_indep hη_meas h0 hη_law (k + 1) (2 * j + 1))
    (dyadicSourceSum_children_indepFun hη_indep hη_meas k j)
  dsimp only at horth
  rw [← dyadicBlockVar_split v hk j, ← dyadicAlphaLeft_def m v k j,
    ← dyadicAlphaRight_def m v k j,
    show (fun ω ↦ dyadicGaussSum m η (k + 1) (2 * j) ω +
      dyadicGaussSum m η (k + 1) (2 * j + 1) ω) = dyadicGaussSum m η k j from
      funext fun ω ↦ (dyadicGaussSum_split η hk j ω).symm,
    show (fun ω ↦ dyadicAlphaRight m v k j * dyadicGaussSum m η (k + 1) (2 * j) ω -
      dyadicAlphaLeft m v k j * dyadicGaussSum m η (k + 1) (2 * j + 1) ω) =
      dyadicGaussDiff m v η k j from funext fun ω ↦ (dyadicGaussDiff_def m v η k j ω).symm]
    at horth
  exact ⟨horth.1, horth.2.1, horth.2.2.1⟩

/-- Centered Gaussian law `gaussianReal 0 (dyadicBlockVar m v k j).toNNReal` of
`dyadicGaussDiff m v η k j` for `k < m` and `j < 2 ^ k`. -/
theorem hasLaw_dyadicGaussDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k j : ℕ} {v : Fin (2 ^ m) → ℝ} {η : Fin (2 ^ m) → Ω → ℝ}
    (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i)) (hv : ∀ i, 0 < v i)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P)
    (hk : k < m) (hj : j < 2 ^ k) :
    HasLaw (dyadicGaussDiff m v η k j) (gaussianReal 0 (dyadicBlockVar m v k j).toNNReal) P :=
  (orth_dyadicGauss hη_indep hη_meas hv hη_law hk hj).2.1

private def dyadicParent (k : ℕ) (l : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨l.1 / 2, by have hl : (l : ℕ) < 2 * 2 ^ k := by { simpa [pow_succ'] using l.isLt }; omega⟩

private def dyadicChildEquiv (k : ℕ) : Fin (2 ^ k) × Bool ≃ Fin (2 ^ (k + 1)) where
  toFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by
    cases p.2
    · simp [pow_succ']
    · simp [pow_succ']; omega⟩
  invFun l := (dyadicParent k l, decide (l.1 % 2 = 1))
  left_inv := by
    rintro ⟨⟨j, hj⟩, b⟩; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dyadicParent, Prod.mk.injEq,
        Fin.mk.injEq]; exact ⟨by omega, by simp⟩
    · simp only [↓reduceIte, dyadicParent, Prod.mk.injEq, Fin.mk.injEq]; exact ⟨by omega, by simp⟩
  right_inv := by
    rintro ⟨l, hl⟩; ext; dsimp [dyadicParent]; by_cases h : l % 2 = 1 <;> simp [h] <;> omega

private lemma dyadicChildEquiv_false (k : ℕ) (j : Fin (2 ^ k)) :
    (dyadicChildEquiv k (j, false)).1 = 2 * j.1 := rfl

private lemma dyadicChildEquiv_true (k : ℕ) (j : Fin (2 ^ k)) :
    (dyadicChildEquiv k (j, true)).1 = 2 * j.1 + 1 := rfl

/-- Joint product Gaussian law of `(dyadicGaussSum m η k j, dyadicGaussDiff m v η k j)` across
`j : Fin (2 ^ k)` for `k < m`. -/
theorem hasLaw_pi_dyadicGaussSum_prod_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k : ℕ} {v : Fin (2 ^ m) → ℝ} {η : Fin (2 ^ m) → Ω → ℝ}
    (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i)) (hv : ∀ i, 0 < v i)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P) (hk : k < m) :
    HasLaw (fun ω (j : Fin (2 ^ k)) ↦
        (dyadicGaussSum m η k j.1 ω, dyadicGaussDiff m v η k j.1 ω))
      (Measure.pi fun j : Fin (2 ^ k) ↦
        (gaussianReal 0 (dyadicBlockVar m v k j.1).toNNReal).prod
          (gaussianReal 0 (dyadicBlockVar m v k j.1).toNNReal)) P := by
  have hsigma : Function.Injective
      (fun p : (_ : Fin (2 ^ k)) × Bool ↦ dyadicChildEquiv k (p.1, p.2)) := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((dyadicChildEquiv k).injective heq); rfl
  have hrows := iIndepFun_curry
    (X := fun (j : Fin (2 ^ k)) (b : Bool) ω ↦
      dyadicGaussSum m η (k + 1) (dyadicChildEquiv k (j, b)).1 ω)
    (fun _ _ ↦ measurable_dyadicGaussSum m hη_meas (k + 1) _)
    ((dyadicGaussSum_iIndepFun (k := k + 1) hη_indep hη_meas).precomp hsigma)
  have hpairs_indep : iIndepFun (fun (j : Fin (2 ^ k)) ω ↦
      (dyadicGaussSum m η (k + 1) (2 * j.1) ω,
        dyadicGaussSum m η (k + 1) (2 * j.1 + 1) ω)) P := by
    simpa only [Function.comp_def, dyadicChildEquiv_false, dyadicChildEquiv_true] using
      hrows.comp (fun (_ : Fin (2 ^ k)) (u : Bool → ℝ) ↦ (u false, u true))
        (fun _ ↦ (measurable_pi_apply false).prodMk (measurable_pi_apply true))
  have hlin_indep : iIndepFun (fun (j : Fin (2 ^ k)) ω ↦
      (dyadicGaussSum m η k j.1 ω, dyadicGaussDiff m v η k j.1 ω)) P := by
    have hc := hpairs_indep.comp
      (fun (j : Fin (2 ^ k)) (p : ℝ × ℝ) ↦
        (p.1 + p.2, dyadicAlphaRight m v k j.1 * p.1 - dyadicAlphaLeft m v k j.1 * p.2))
      (fun _ ↦ (measurable_fst.add measurable_snd).prodMk
        ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)))
    have hfun : (fun (j : Fin (2 ^ k)) ω ↦
        (dyadicGaussSum m η (k + 1) (2 * j.1) ω + dyadicGaussSum m η (k + 1) (2 * j.1 + 1) ω,
          dyadicAlphaRight m v k j.1 * dyadicGaussSum m η (k + 1) (2 * j.1) ω -
            dyadicAlphaLeft m v k j.1 * dyadicGaussSum m η (k + 1) (2 * j.1 + 1) ω)) =
      fun (j : Fin (2 ^ k)) ω ↦
        (dyadicGaussSum m η k j.1 ω, dyadicGaussDiff m v η k j.1 ω) := by
      ext j ω <;> simp [dyadicGaussSum_split η hk, dyadicGaussDiff_def]
    simpa only [Function.comp_def, hfun] using hc
  refine hlin_indep.hasLaw_pi fun j ↦ ?_
  obtain ⟨hS, hD, hI⟩ := orth_dyadicGauss hη_indep hη_meas hv hη_law hk j.2
  exact hI.hasLaw_prod hS hD

section CoupledTheorems

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {m : ℕ} {v : Fin (2 ^ m) → ℝ} {ξ : Fin (2 ^ m) → Ω' → ℝ} {η : Fin (2 ^ m) → Ω → ℝ}
  (hξ_indep : iIndepFun ξ P') (hξ_meas : ∀ i, Measurable (ξ i))
  (hη_indep : iIndepFun η P) (hη_meas : ∀ i, Measurable (η i))
  (hv : ∀ i, 0 < v i)
  (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P)

private lemma isProb_map_sourceSum (hξ_m : ∀ i, Measurable (ξ i)) (k j : ℕ) :
    IsProbabilityMeasure (P'.map (dyadicSourceSum m ξ k j)) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_dyadicSourceSum m hξ_m k j).aemeasurable).mpr inferInstance

private lemma hasLaw_pi_coupled_prod_gaussDiff_of_ih {k : ℕ}
    (hξ_m : ∀ i, Measurable (ξ i)) (hη_i : iIndepFun η P) (hη_m : ∀ i, Measurable (η i))
    (hv_pos : ∀ i, 0 < v i) (hη_l : ∀ i, HasLaw (η i) (gaussianReal 0 (v i).toNNReal) P)
    (hk : k < m)
    (hcoupl_indep : iIndepFun (fun j : Fin (2 ^ k) ↦ dyadicCoupledSum P' m v ξ η k j.1) P)
    (hcoupl_law : ∀ j : Fin (2 ^ k),
      HasLaw (dyadicCoupledSum P' m v ξ η k j.1) (P'.map (dyadicSourceSum m ξ k j.1)) P)
    {Φ : (Fin (2 ^ k) → ℝ) → (Fin (2 ^ k) → ℝ)} (hΦ_meas : Measurable Φ)
    (hΦ_eq : ∀ (ω : Ω) (j : Fin (2 ^ k)), dyadicCoupledSum P' m v ξ η k j.1 ω =
      Φ (fun r : Fin (2 ^ k) ↦ dyadicGaussSum m η k r.1 ω) j) :
    HasLaw (fun ω (j : Fin (2 ^ k)) ↦
        (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω))
      (Measure.pi fun j : Fin (2 ^ k) ↦
        (P'.map (dyadicSourceSum m ξ k j.1)).prod
          (gaussianReal 0 (dyadicBlockVar m v k j.1).toNNReal)) P := by
  let γ : Fin (2 ^ k) → Measure ℝ := fun j ↦ gaussianReal 0 (dyadicBlockVar m v k j.1).toNNReal
  let ν : Fin (2 ^ k) → Measure ℝ := fun j ↦ P'.map (dyadicSourceSum m ξ k j.1)
  have _ : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProb_map_sourceSum hξ_m k j.1
  have hη_vec : HasLaw (fun ω (r : Fin (2 ^ k)) ↦ dyadicGaussSum m η k r.1 ω) (Measure.pi γ) P :=
    (dyadicGaussSum_iIndepFun hη_i hη_m).hasLaw_pi fun r ↦
      hasLaw_dyadicGaussSum hη_i hη_m (fun i ↦ (hv_pos i).le) hη_l k r.1
  have hcoupl_vec := hcoupl_indep.hasLaw_pi hcoupl_law
  have hmap_Φ : (Measure.pi γ).map Φ = Measure.pi ν := by
    have hcomp_eq : Φ ∘ (fun ω (r : Fin (2 ^ k)) ↦ dyadicGaussSum m η k r.1 ω) =
        fun ω (j : Fin (2 ^ k)) ↦ dyadicCoupledSum P' m v ξ η k j.1 ω := by
      ext ω j; exact (hΦ_eq ω j).symm
    rw [← hη_vec.map_eq,
      AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hη_vec.aemeasurable,
      hcomp_eq, hcoupl_vec.map_eq]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (2 ^ k))
  have hsplit := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (2 ^ k)) γ γ).hasLaw.comp
    (hasLaw_pi_dyadicGaussSum_prod_diff hη_i hη_m hv_pos hη_l hk)
  have hprod_Φ : HasLaw ((Prod.map Φ id) ∘ e ∘ fun ω (j : Fin (2 ^ k)) ↦
      (dyadicGaussSum m η k j.1 ω, dyadicGaussDiff m v η k j.1 ω))
      ((Measure.pi ν).prod (Measure.pi γ)) P := by
    refine HasLaw.comp ⟨(hΦ_meas.prodMap measurable_id).aemeasurable, ?_⟩ hsplit
    rw [← Measure.map_prod_map _ _ hΦ_meas measurable_id, hmap_Φ, Measure.map_id]
  have hmerge := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (2 ^ k)) ν γ).symm.hasLaw.comp
    hprod_Φ
  have hfun_eq : (e.symm ∘ Prod.map Φ id ∘ e ∘ fun ω (j : Fin (2 ^ k)) ↦
      (dyadicGaussSum m η k j.1 ω, dyadicGaussDiff m v η k j.1 ω)) =
      fun ω (j : Fin (2 ^ k)) ↦
        (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω) := by
    ext ω j
    · exact (hΦ_eq ω j).symm
    · rfl
  rwa [hfun_eq] at hmerge

include hξ_indep hξ_meas hη_indep hη_meas hv hη_law

/-- **Lemma B.1**: at every level `k ≤ m`, `(ξ̃_{k, j})_{j < 2 ^ k}` are mutually
independent under `P`, each `ξ̃_{k, j}` has law `P'.map (dyadicSourceSum m ξ k j)`, and
`(ξ̃_{k, j})_{j < 2 ^ k}` is a Borel-measurable function of `(η_{k, j})_{j < 2 ^ k}` alone. -/
theorem lemma_L_B1 {k : ℕ} (hk : k ≤ m) :
    iIndepFun (fun j : Fin (2 ^ k) ↦ dyadicCoupledSum P' m v ξ η k j.1) P ∧
      (∀ j : Fin (2 ^ k),
        HasLaw (dyadicCoupledSum P' m v ξ η k j.1) (P'.map (dyadicSourceSum m ξ k j.1)) P) ∧
      ∃ Φ : (Fin (2 ^ k) → ℝ) → (Fin (2 ^ k) → ℝ), Measurable Φ ∧
        ∀ (ω : Ω) (j : Fin (2 ^ k)), dyadicCoupledSum P' m v ξ η k j.1 ω =
          Φ (fun r : Fin (2 ^ k) ↦ dyadicGaussSum m η k r.1 ω) j := by
  induction k with
  | zero =>
    have hB0_ne : (dyadicBlockVar m v 0 0).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv (Nat.zero_le m) (by simp))).ne'
    have _ : IsProbabilityMeasure (P'.map (dyadicSourceSum m ξ 0 0)) :=
      isProb_map_sourceSum hξ_meas 0 0
    let q0 : ℝ → ℝ := fun y ↦ (P'.map (dyadicSourceSum m ξ 0 0)).quantile
      (cdf (gaussianReal 0 (dyadicBlockVar m v 0 0).toNNReal) y)
    have hq0_meas : Measurable q0 := (Measure.measurable_quantile _).comp (cdf _).mono.measurable
    have hlaw0 : HasLaw (dyadicCoupledSum P' m v ξ η 0 0) (P'.map (dyadicSourceSum m ξ 0 0)) P := by
      have hg0 := hasLaw_dyadicGaussSum hη_indep hη_meas (fun i ↦ (hv i).le) hη_law 0 0
      have hc := HasLaw.comp ⟨hq0_meas.aemeasurable,
        map_quantile_cdf_gaussianReal (P'.map (dyadicSourceSum m ξ 0 0)) hB0_ne⟩ hg0
      rw [funext (dyadicCoupledSum_zero P' m v ξ η)]
      exact hc
    refine ⟨iIndepFun_of_all_eq (fun a b ↦ Fin.ext (by have := a.2; have := b.2; omega)) _,
      fun j ↦ ?_, fun w _ ↦ q0 (w ⟨0, by simp⟩),
      Measurable.of_eval fun _ ↦ hq0_meas.comp (measurable_pi_apply _), fun ω j ↦ ?_⟩
    · simpa only [show j.1 = 0 by have := j.2; omega] using hlaw0
    · simp only [show j.1 = 0 by have := j.2; omega, dyadicCoupledSum_zero, q0]
  | succ k ih =>
    have hk_lt : k < m := hk
    obtain ⟨hind_k, hlaw_k, Φ, hΦ_meas, hΦ_eq⟩ := ih hk_lt.le
    have hjoint := hasLaw_pi_coupled_prod_gaussDiff_of_ih hξ_meas hη_indep hη_meas hv hη_law
      hk_lt hind_k hlaw_k hΦ_meas hΦ_eq
    have _ : ∀ j : Fin (2 ^ k), IsProbabilityMeasure (P'.map (dyadicSourceSum m ξ k j.1)) :=
      fun j ↦ isProb_map_sourceSum hξ_meas k j.1
    have hpairs_indep : iIndepFun (fun (j : Fin (2 ^ k)) ω ↦
        (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω)) P :=
      (iIndepFun_iff_hasLaw_pi_pi fun j ↦ (measurePreserving_eval _ j).hasLaw.comp hjoint).mpr
        hjoint
    let Ψ : Fin (2 ^ k) → ℝ × ℝ → ℝ × ℝ := fun j q ↦
      let t₀ := condQuantileMap
        (condDistrib (dyadicSourceDiff m v ξ k j.1) (dyadicSourceSum m ξ k j.1) P')
        (dyadicBlockVar m v k j.1).toNNReal q.1 q.2
      (linearReconstructLeft (dyadicAlphaLeft m v k j.1) (dyadicAlphaRight m v k j.1) q.1 t₀,
        linearReconstructRight (dyadicAlphaLeft m v k j.1) (dyadicAlphaRight m v k j.1) q.1 t₀)
    have hΨ_meas : ∀ j : Fin (2 ^ k), Measurable (Ψ j) := fun j ↦ by
      have ht := measurable_condQuantileMap
        (condDistrib (dyadicSourceDiff m v ξ k j.1) (dyadicSourceSum m ξ k j.1) P')
        (Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv hk_lt.le j.2)).ne'
      exact ((measurable_linearReconstructLeft _ _).comp (measurable_fst.prodMk ht)).prodMk
        ((measurable_linearReconstructRight _ _).comp (measurable_fst.prodMk ht))
    have hstep : ∀ j : Fin (2 ^ k),
        IndepFun (dyadicCoupledSum P' m v ξ η (k + 1) (2 * j.1))
          (dyadicCoupledSum P' m v ξ η (k + 1) (2 * j.1 + 1)) P ∧
        HasLaw (dyadicCoupledSum P' m v ξ η (k + 1) (2 * j.1))
          (P'.map (dyadicSourceSum m ξ (k + 1) (2 * j.1))) P ∧
        HasLaw (dyadicCoupledSum P' m v ξ η (k + 1) (2 * j.1 + 1))
          (P'.map (dyadicSourceSum m ξ (k + 1) (2 * j.1 + 1))) P := fun j ↦ by
      have hj_pair := (measurePreserving_eval _ j).hasLaw.comp hjoint
      have hV0 := hasLaw_dyadicGaussDiff hη_indep hη_meas hv hη_law hk_lt j.2
      have hj_indep := (indepFun_iff_hasLaw_prodMk_prod (hlaw_k j) hV0).mpr hj_pair
      have hB_ne := (Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv hk_lt.le j.2)).ne'
      have hX_sum : (fun ω' ↦ dyadicSourceSum m ξ (k + 1) (2 * j.1) ω' +
          dyadicSourceSum m ξ (k + 1) (2 * j.1 + 1) ω') = dyadicSourceSum m ξ k j.1 :=
        funext fun ω' ↦ (dyadicSourceSum_split ξ hk_lt j.1 ω').symm
      have hX_diff : (fun ω' ↦
          dyadicAlphaRight m v k j.1 * dyadicSourceSum m ξ (k + 1) (2 * j.1) ω' -
            dyadicAlphaLeft m v k j.1 * dyadicSourceSum m ξ (k + 1) (2 * j.1 + 1) ω') =
          dyadicSourceDiff m v ξ k j.1 :=
        funext fun ω' ↦ (dyadicSourceDiff_def m v ξ k j.1 ω').symm
      have hκ_dis := compProd_map_condDistrib (μ := P')
        (measurable_dyadicSourceSum m hξ_meas k j.1).aemeasurable
        (measurable_dyadicSourceDiff m v hξ_meas k j.1).aemeasurable
      rw [← hX_sum, ← hX_diff] at hκ_dis
      have hY0 : HasLaw (dyadicCoupledSum P' m v ξ η k j.1)
          (P'.map (fun ω' ↦ dyadicSourceSum m ξ (k + 1) (2 * j.1) ω' +
            dyadicSourceSum m ξ (k + 1) (2 * j.1 + 1) ω')) P := by rw [hX_sum]; exact hlaw_k j
      have hRQ := condQuantile_linearReconstruct
        (measurable_dyadicSourceSum m hξ_meas (k + 1) (2 * j.1)).aemeasurable
        (measurable_dyadicSourceSum m hξ_meas (k + 1) (2 * j.1 + 1)).aemeasurable
        (dyadicSourceSum_children_indepFun hξ_indep hξ_meas k j.1)
        (dyadicAlphaLeft_pos hv hk_lt j.2) (dyadicAlphaRight_pos hv hk_lt j.2)
        hκ_dis hB_ne hY0 hV0 hj_indep
      dsimp only at hRQ
      simp_rw [hX_sum, hX_diff, ← dyadicGaussDiff_def, ← dyadicCoupledDiff_def,
        ← dyadicCoupledSum_succ_even P' m v ξ η j.2,
        ← dyadicCoupledSum_succ_odd P' m v ξ η j.2] at hRQ
      exact ⟨hRQ.2.2.2.1, hRQ.2.2.2.2.1, hRQ.2.2.2.2.2.1⟩
    have hchildren_pairs_indep : iIndepFun (fun (j : Fin (2 ^ k)) ω (b : Bool) ↦
        dyadicCoupledSum P' m v ξ η (k + 1) (dyadicChildEquiv k (j, b)).1 ω) P := by
      have hc := hpairs_indep.comp
        (fun (j : Fin (2 ^ k)) (q : ℝ × ℝ) (b : Bool) ↦ if b then (Ψ j q).2 else (Ψ j q).1)
        (fun j ↦ Measurable.of_eval fun b ↦ by
          cases b <;>
            [exact measurable_fst.comp (hΨ_meas j); exact measurable_snd.comp (hΨ_meas j)])
      have hfun : (fun (j : Fin (2 ^ k)) ω (b : Bool) ↦
          if b then (Ψ j (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω)).2
          else (Ψ j (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω)).1) =
          fun (j : Fin (2 ^ k)) ω (b : Bool) ↦
            dyadicCoupledSum P' m v ξ η (k + 1) (dyadicChildEquiv k (j, b)).1 ω := by
        ext j ω b; cases b
        · simp [dyadicChildEquiv_false, Ψ, dyadicCoupledSum_succ_even P' m v ξ η j.2,
            dyadicCoupledDiff_def]
        · simp [dyadicChildEquiv_true, Ψ, dyadicCoupledSum_succ_odd P' m v ξ η j.2,
            dyadicCoupledDiff_def]
      simpa only [Function.comp_def, hfun] using hc
    have hrow_indep : ∀ j : Fin (2 ^ k), iIndepFun (fun (b : Bool) ω ↦
        dyadicCoupledSum P' m v ξ η (k + 1) (dyadicChildEquiv k (j, b)).1 ω) P := fun j ↦ by
      have hb := iIndepFun_bool_of_indepFun (hstep j).1
      have hfun : (fun (b : Bool) ω ↦
          if b then dyadicCoupledSum P' m v ξ η (k + 1) (2 * j.1 + 1) ω
          else dyadicCoupledSum P' m v ξ η (k + 1) (2 * j.1) ω) =
          fun (b : Bool) ω ↦
            dyadicCoupledSum P' m v ξ η (k + 1) (dyadicChildEquiv k (j, b)).1 ω := by
        ext b ω; cases b <;> simp [dyadicChildEquiv_false, dyadicChildEquiv_true]
      rwa [hfun] at hb
    have huncurry := iIndepFun_uncurry'
      (X := fun (j : Fin (2 ^ k)) (b : Bool) ω ↦
        dyadicCoupledSum P' m v ξ η (k + 1) (dyadicChildEquiv k (j, b)).1 ω)
      (fun _ _ ↦ measurable_dyadicCoupledSum P' hv ξ hη_meas hk _)
      hchildren_pairs_indep hrow_indep
    have hind_succ : iIndepFun (fun l : Fin (2 ^ (k + 1)) ↦
        dyadicCoupledSum P' m v ξ η (k + 1) l.1) P := by
      simpa only [Function.comp_def, Prod.mk.eta, Equiv.apply_symm_apply] using
        huncurry.precomp (dyadicChildEquiv k).symm.injective
    have hlaw_succ : ∀ l : Fin (2 ^ (k + 1)),
        HasLaw (dyadicCoupledSum P' m v ξ η (k + 1) l.1)
          (P'.map (dyadicSourceSum m ξ (k + 1) l.1)) P := fun l ↦ by
      let j := dyadicParent k l
      by_cases hmod : l.1 % 2 = 0
      · rw [show l.1 = 2 * j.1 by dsimp [j, dyadicParent]; omega]; exact (hstep j).2.1
      · rw [show l.1 = 2 * j.1 + 1 by dsimp [j, dyadicParent]; omega]; exact (hstep j).2.2
    let sumParent : (Fin (2 ^ (k + 1)) → ℝ) → (Fin (2 ^ k) → ℝ) := fun w r ↦
      w ⟨2 * r.1, by rw [pow_succ']; omega⟩ + w ⟨2 * r.1 + 1, by rw [pow_succ']; omega⟩
    have hsumParent_meas : Measurable sumParent := by fun_prop
    let diffParent : Fin (2 ^ k) → (Fin (2 ^ (k + 1)) → ℝ) → ℝ := fun j w ↦
      dyadicAlphaRight m v k j.1 * w ⟨2 * j.1, by rw [pow_succ']; omega⟩ -
        dyadicAlphaLeft m v k j.1 * w ⟨2 * j.1 + 1, by rw [pow_succ']; omega⟩
    have hdiffParent_meas : ∀ j : Fin (2 ^ k), Measurable (diffParent j) := fun _ ↦ by fun_prop
    let Φ_succ : (Fin (2 ^ (k + 1)) → ℝ) → (Fin (2 ^ (k + 1)) → ℝ) := fun w l ↦
      let j := dyadicParent k l
      let q := Ψ j (Φ (sumParent w) j, diffParent j w)
      if l.1 % 2 = 0 then q.1 else q.2
    have hΦ_succ_meas : Measurable Φ_succ := by
      refine Measurable.of_eval fun l ↦ ?_
      let j := dyadicParent k l
      have hpair_m : Measurable (fun w : Fin (2 ^ (k + 1)) → ℝ ↦
          Ψ j (Φ (sumParent w) j, diffParent j w)) :=
        (hΨ_meas j).comp (((measurable_pi_apply j).comp (hΦ_meas.comp hsumParent_meas)).prodMk
          (hdiffParent_meas j))
      by_cases hmod : l.1 % 2 = 0 <;>
        [simpa only [Φ_succ, hmod, ↓reduceIte, Function.comp_def, j] using
          measurable_fst.comp hpair_m;
          simpa only [Φ_succ, hmod, ↓reduceIte, Function.comp_def, j] using
            measurable_snd.comp hpair_m]
    refine ⟨hind_succ, hlaw_succ, Φ_succ, hΦ_succ_meas, fun ω l ↦ ?_⟩
    let j := dyadicParent k l
    have hsum_w : sumParent (fun r : Fin (2 ^ (k + 1)) ↦ dyadicGaussSum m η (k + 1) r.1 ω) =
        fun r : Fin (2 ^ k) ↦ dyadicGaussSum m η k r.1 ω :=
      funext fun r ↦ (dyadicGaussSum_split η hk_lt r.1 ω).symm
    have hdiff_w : diffParent j (fun r : Fin (2 ^ (k + 1)) ↦ dyadicGaussSum m η (k + 1) r.1 ω) =
        dyadicGaussDiff m v η k j.1 ω := (dyadicGaussDiff_def m v η k j.1 ω).symm
    by_cases hmod : l.1 % 2 = 0
    · simp only [Φ_succ, hmod, ↓reduceIte]
      rw [hsum_w, ← hΦ_eq ω j, hdiff_w, show l.1 = 2 * j.1 by dsimp [j, dyadicParent]; omega,
        dyadicCoupledSum_succ_even P' m v ξ η j.2 ω, dyadicCoupledDiff_def]
    · simp only [Φ_succ, hmod, ↓reduceIte]
      rw [hsum_w, ← hΦ_eq ω j, hdiff_w, show l.1 = 2 * j.1 + 1 by dsimp [j, dyadicParent]; omega,
        dyadicCoupledSum_succ_odd P' m v ξ η j.2 ω, dyadicCoupledDiff_def]

/-- Mutual independence of `(dyadicCoupledSum P' m v ξ η k j.1)` across `j : Fin (2 ^ k)`
(`k ≤ m`). -/
theorem dyadicCoupledSum_iIndepFun {k : ℕ} (hk : k ≤ m) :
    iIndepFun (fun j : Fin (2 ^ k) ↦ dyadicCoupledSum P' m v ξ η k j.1) P :=
  (lemma_L_B1 hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk).1

/-- Marginal law `P'.map (dyadicSourceSum m ξ k j)` of `dyadicCoupledSum P' m v ξ η k j`. -/
theorem hasLaw_dyadicCoupledSum {k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    HasLaw (dyadicCoupledSum P' m v ξ η k j) (P'.map (dyadicSourceSum m ξ k j)) P :=
  (lemma_L_B1 hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk).2.1 ⟨j, hj⟩

/-- Leaf-level (`k = m`) specialization of Lemma B.1: `(ξ̃_{m, i})_{i : Fin (2 ^ m)}` are mutually
independent with marginal laws `P'.map (ξ i)` and equal a Borel-measurable function of `η`. -/
theorem dyadicCoupledSum_leaves_spec :
    iIndepFun (fun i : Fin (2 ^ m) ↦ dyadicCoupledSum P' m v ξ η m i.1) P ∧
      (∀ i : Fin (2 ^ m), HasLaw (dyadicCoupledSum P' m v ξ η m i.1) (P'.map (ξ i)) P) ∧
      ∃ Φ : (Fin (2 ^ m) → ℝ) → (Fin (2 ^ m) → ℝ), Measurable Φ ∧
        ∀ (ω : Ω) (i : Fin (2 ^ m)), dyadicCoupledSum P' m v ξ η m i.1 ω = Φ (fun r ↦ η r ω) i := by
  obtain ⟨hind, hlaw, Φ, hΦ_meas, hΦ_eq⟩ :=
    lemma_L_B1 hξ_indep hξ_meas hη_indep hη_meas hv hη_law (le_rfl : m ≤ m)
  refine ⟨hind, fun i ↦ ?_, Φ, hΦ_meas, fun ω i ↦ ?_⟩
  · simpa only [funext (dyadicSourceSum_self ξ i.2)] using hlaw i
  · simpa only [show (fun r : Fin (2 ^ m) ↦ dyadicGaussSum m η m r.1 ω) = fun r ↦ η r ω from
      funext fun r ↦ dyadicGaussSum_self η r.2 ω] using hΦ_eq ω i

/-- Joint product law of `(dyadicCoupledSum P' m v ξ η k j.1, dyadicGaussDiff m v η k j.1)` across
all `j : Fin (2 ^ k)` for `k < m`. -/
theorem hasLaw_pi_dyadicCoupledSum_prod_gaussDiff {k : ℕ} (hk : k < m) :
    HasLaw (fun ω (j : Fin (2 ^ k)) ↦
        (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω))
      (Measure.pi fun j : Fin (2 ^ k) ↦
        (P'.map (dyadicSourceSum m ξ k j.1)).prod
          (gaussianReal 0 (dyadicBlockVar m v k j.1).toNNReal)) P := by
  obtain ⟨hind_k, hlaw_k, Φ, hΦ_meas, hΦ_eq⟩ :=
    lemma_L_B1 hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk.le
  exact hasLaw_pi_coupled_prod_gaussDiff_of_ih hξ_meas hη_indep hη_meas hv hη_law hk
    hind_k hlaw_k hΦ_meas hΦ_eq

/-- Mutual independence across `j : Fin (2 ^ k)` of the pairs
`(dyadicCoupledSum P' m v ξ η k j.1, dyadicGaussDiff m v η k j.1)` for `k < m`. -/
theorem dyadicCoupledSum_prod_gaussDiff_iIndepFun {k : ℕ} (hk : k < m) :
    iIndepFun (fun (j : Fin (2 ^ k)) ω ↦
      (dyadicCoupledSum P' m v ξ η k j.1 ω, dyadicGaussDiff m v η k j.1 ω)) P := by
  have _ : ∀ j : Fin (2 ^ k), IsProbabilityMeasure (P'.map (dyadicSourceSum m ξ k j.1)) :=
    fun j ↦ isProb_map_sourceSum hξ_meas k j.1
  have hjoint := hasLaw_pi_dyadicCoupledSum_prod_gaussDiff
    hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk
  exact (iIndepFun_iff_hasLaw_pi_pi fun j ↦ (measurePreserving_eval _ j).hasLaw.comp hjoint).mpr
    hjoint

/-- Independence of `dyadicCoupledSum P' m v ξ η k j` and `dyadicGaussDiff m v η k j` for `k < m`
and `j < 2 ^ k`. -/
theorem indepFun_dyadicCoupledSum_dyadicGaussDiff {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k) :
    IndepFun (dyadicCoupledSum P' m v ξ η k j) (dyadicGaussDiff m v η k j) P := by
  have _ : ∀ r : Fin (2 ^ k), IsProbabilityMeasure (P'.map (dyadicSourceSum m ξ k r.1)) :=
    fun r ↦ isProb_map_sourceSum hξ_meas k r.1
  have hjoint := hasLaw_pi_dyadicCoupledSum_prod_gaussDiff
    hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_dyadicCoupledSum hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk.le hj)
    (hasLaw_dyadicGaussDiff hη_indep hη_meas hv hη_law hk hj)).mpr
    ((measurePreserving_eval _ (⟨j, hj⟩ : Fin (2 ^ k))).hasLaw.comp hjoint)

/-- Joint law of `(dyadicCoupledSum P' m v ξ η k j, dyadicCoupledDiff P' m v ξ η k j)` (`k < m`,
`j < 2 ^ k`). -/
theorem hasLaw_pair_dyadicCoupledSum_dyadicCoupledDiff {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k) :
    HasLaw (fun ω ↦ (dyadicCoupledSum P' m v ξ η k j ω, dyadicCoupledDiff P' m v ξ η k j ω))
      (P'.map (fun ω' ↦ (dyadicSourceSum m ξ k j ω', dyadicSourceDiff m v ξ k j ω'))) P :=
  hasLaw_pair_condQuantileMap_condDistrib
    (measurable_dyadicSourceSum m hξ_meas k j).aemeasurable
    (measurable_dyadicSourceDiff m v hξ_meas k j).aemeasurable
    (Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv hk.le hj)).ne'
    (hasLaw_dyadicCoupledSum hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk.le hj)
    (hasLaw_dyadicGaussDiff hη_indep hη_meas hv hη_law hk hj)
    (indepFun_dyadicCoupledSum_dyadicGaussDiff
      hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk hj)

/-- Joint mutual independence of the `2 * 2 ^ k` random variables
`{dyadicCoupledSum P' m v ξ η k j.1, dyadicGaussDiff m v η k j.1 : j : Fin (2 ^ k)}` (`k < m`). -/
theorem dyadicCoupledSum_and_gaussDiff_joint_iIndepFun {k : ℕ} (hk : k < m) :
    iIndepFun (fun (p : Fin (2 ^ k) × Bool) ω ↦
      if p.2 then dyadicGaussDiff m v η k p.1.1 ω
      else dyadicCoupledSum P' m v ξ η k p.1.1 ω) P := by
  have hpairs := dyadicCoupledSum_prod_gaussDiff_iIndepFun
    hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk
  have hrows : iIndepFun (fun (j : Fin (2 ^ k)) ω (b : Bool) ↦
      if b then dyadicGaussDiff m v η k j.1 ω else dyadicCoupledSum P' m v ξ η k j.1 ω) P :=
    hpairs.comp (fun _ (q : ℝ × ℝ) (b : Bool) ↦ if b then q.2 else q.1)
      (fun _ ↦ Measurable.of_eval fun b ↦ by
        cases b <;> [exact measurable_fst; exact measurable_snd])
  exact iIndepFun_uncurry'
    (X := fun (j : Fin (2 ^ k)) (b : Bool) ω ↦
      if b then dyadicGaussDiff m v η k j.1 ω else dyadicCoupledSum P' m v ξ η k j.1 ω)
    (fun j b ↦ by
      cases b <;> [exact measurable_dyadicCoupledSum P' hv ξ hη_meas hk.le j.1;
        exact measurable_dyadicGaussDiff m v hη_meas k j.1])
    hrows fun j ↦ iIndepFun_bool_of_indepFun
      (indepFun_dyadicCoupledSum_dyadicGaussDiff
        hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk j.2)

/-- **Lemma B.2**: for every internal dyadic level `k < m`, the conditional
quantile coupling discrepancies
`j ↦ dyadicCoupledDiff P' m v ξ η k j.1 ω - dyadicGaussDiff m v η k j.1 ω` (`j : Fin (2 ^ k)`)
are mutually independent under `P`. -/
theorem lemma_L_B2 {k : ℕ} (hk : k < m) :
    iIndepFun (fun (j : Fin (2 ^ k)) (ω : Ω) ↦
      dyadicCoupledDiff P' m v ξ η k j.1 ω - dyadicGaussDiff m v η k j.1 ω) P := by
  have hpairs := dyadicCoupledSum_prod_gaussDiff_iIndepFun
    hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk
  simpa only [Function.comp_def, dyadicCoupledDiff_def] using hpairs.comp
    (fun (j : Fin (2 ^ k)) (q : ℝ × ℝ) ↦
      condQuantileMap
        (condDistrib (dyadicSourceDiff m v ξ k j.1) (dyadicSourceSum m ξ k j.1) P')
        (dyadicBlockVar m v k j.1).toNNReal q.1 q.2 - q.2)
    (fun j ↦ (measurable_condQuantileMap _
      ((Real.toNNReal_pos.mpr (dyadicBlockVar_pos hv hk.le j.2)).ne')).sub measurable_snd)

/-- Almost-everywhere identification of `dyadicCoupledDiff` with `condQuantileMap` of
`smoothCondKernel ν₁ ν₂ (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j)` whenever the source
child sums `ξ_{k+1, 2j} ~ ν₁` and `ξ_{k+1, 2j+1} ~ ν₂` have integrable characteristic functions. -/
theorem dyadicCoupledDiff_ae_eq_smoothCondKernel {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k)
    {ν₁ ν₂ : Measure ℝ}
    (hX₁ : HasLaw (dyadicSourceSum m ξ (k + 1) (2 * j)) ν₁ P')
    (hX₂ : HasLaw (dyadicSourceSum m ξ (k + 1) (2 * j + 1)) ν₂ P')
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume) :
    dyadicCoupledDiff P' m v ξ η k j =ᵐ[P]
      fun ω ↦ condQuantileMap
        (smoothCondKernel ν₁ ν₂ (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j))
        (dyadicBlockVar m v k j).toNNReal
        (dyadicCoupledSum P' m v ξ η k j ω) (dyadicGaussDiff m v η k j ω) := by
  have hX_sum : (fun ω' ↦ dyadicSourceSum m ξ (k + 1) (2 * j) ω' +
      dyadicSourceSum m ξ (k + 1) (2 * j + 1) ω') = dyadicSourceSum m ξ k j :=
    funext fun ω' ↦ (dyadicSourceSum_split ξ hk j ω').symm
  have hX_diff : (fun ω' ↦
      dyadicAlphaRight m v k j * dyadicSourceSum m ξ (k + 1) (2 * j) ω' -
        dyadicAlphaLeft m v k j * dyadicSourceSum m ξ (k + 1) (2 * j + 1) ω') =
      dyadicSourceDiff m v ξ k j :=
    funext fun ω' ↦ (dyadicSourceDiff_def m v ξ k j ω').symm
  have hY0 : HasLaw (dyadicCoupledSum P' m v ξ η k j)
      (P'.map (fun ω' ↦ dyadicSourceSum m ξ (k + 1) (2 * j) ω' +
        dyadicSourceSum m ξ (k + 1) (2 * j + 1) ω')) P := by
    rw [hX_sum]
    exact hasLaw_dyadicCoupledSum hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk.le hj
  have hae := condQuantileMap_condDistrib_ae_eq_smoothCondKernel hX₁ hX₂
    (dyadicSourceSum_children_indepFun hξ_indep hξ_meas k j) hcf₁ hcf₂
    (dyadicAlphaLeft_add_right_pos hv hk hj) hY0
    (dyadicBlockVar m v k j).toNNReal (dyadicGaussDiff m v η k j)
  rw [hX_sum, hX_diff] at hae
  exact (EventuallyEq.of_eq (funext (dyadicCoupledDiff_def P' m v ξ η k j))).trans hae

/-- Specialization of `dyadicCoupledDiff_ae_eq_smoothCondKernel` to the pushforward laws
`P'.map (dyadicSourceSum m ξ (k + 1) (2 * j))` and
`P'.map (dyadicSourceSum m ξ (k + 1) (2 * j + 1))`. -/
theorem dyadicCoupledDiff_ae_eq_smoothCondKernel_map {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k)
    (hcf₁ : Integrable (charFun (P'.map (dyadicSourceSum m ξ (k + 1) (2 * j)))) volume)
    (hcf₂ : Integrable (charFun (P'.map (dyadicSourceSum m ξ (k + 1) (2 * j + 1)))) volume) :
    dyadicCoupledDiff P' m v ξ η k j =ᵐ[P]
      fun ω ↦ condQuantileMap
        (smoothCondKernel (P'.map (dyadicSourceSum m ξ (k + 1) (2 * j)))
          (P'.map (dyadicSourceSum m ξ (k + 1) (2 * j + 1)))
          (dyadicAlphaLeft m v k j) (dyadicAlphaRight m v k j))
        (dyadicBlockVar m v k j).toNNReal
        (dyadicCoupledSum P' m v ξ η k j ω) (dyadicGaussDiff m v η k j ω) :=
  dyadicCoupledDiff_ae_eq_smoothCondKernel hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk hj
    ⟨(measurable_dyadicSourceSum m hξ_meas _ _).aemeasurable, rfl⟩
    ⟨(measurable_dyadicSourceSum m hξ_meas _ _).aemeasurable, rfl⟩ hcf₁ hcf₂

/-- Second-moment identity `∫ (dyadicSourceSum m ξ k j) ^ 2 ∂P' = dyadicBlockVar m v k j` and
`∫ (dyadicCoupledSum P' m v ξ η k j) ^ 2 ∂P = dyadicBlockVar m v k j` (`\eqref{BBB-m}`) when `ξ i`
are centered in `L^2(P')` with `v i = ∫ (ξ i) ^ 2 ∂P'`. -/
theorem integral_sq_dyadicSourceSum_and_coupledSum
    (hξ_memLp : ∀ i, MemLp (ξ i) 2 P') (hξ_mean : ∀ i, ∫ ω', ξ i ω' ∂P' = 0)
    (hv_eq : ∀ i, v i = ∫ ω', (ξ i ω') ^ 2 ∂P') {k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    (∫ ω', (dyadicSourceSum m ξ k j ω') ^ 2 ∂P' = dyadicBlockVar m v k j) ∧
      (∫ ω, (dyadicCoupledSum P' m v ξ η k j ω) ^ 2 ∂P = dyadicBlockVar m v k j) := by
  have hvar_sum : ∫ ω', (dyadicSourceSum m ξ k j ω') ^ 2 ∂P' = dyadicBlockVar m v k j := by
    have hzero_mean_sum : ∫ ω', dyadicSourceSum m ξ k j ω' ∂P' = 0 := by
      simp_rw [dyadicSourceSum_def]
      rw [integral_finsetSum _ fun i _ ↦ (hξ_memLp i).integrable one_le_two]
      exact Finset.sum_eq_zero fun i _ ↦ hξ_mean i
    have hsum_fn : dyadicSourceSum m ξ k j = ∑ i ∈ dyadicTreeIndices m k j, ξ i := by
      ext ω'; simp [dyadicSourceSum_def]
    have hmem_sum : MemLp (dyadicSourceSum m ξ k j) 2 P' :=
      hsum_fn ▸ memLp_finsetSum' _ fun i _ ↦ hξ_memLp i
    have hvar_eq := variance_eq_integral hmem_sum.aemeasurable
    simp only [hzero_mean_sum, sub_zero] at hvar_eq
    have hpair_indep : Set.Pairwise ↑(dyadicTreeIndices m k j)
        fun i₁ i₂ ↦ IndepFun (ξ i₁) (ξ i₂) P' := fun _ _ _ _ hne ↦ hξ_indep.indepFun hne
    rw [← hvar_eq, hsum_fn, IndepFun.variance_sum (fun i _ ↦ hξ_memLp i) hpair_indep,
      dyadicBlockVar_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi := variance_eq_integral (hξ_memLp i).aemeasurable
    simp only [hξ_mean i, sub_zero, ← hv_eq i] at hvi; exact hvi
  refine ⟨hvar_sum, ?_⟩
  have hlaw := hasLaw_dyadicCoupledSum hξ_indep hξ_meas hη_indep hη_meas hv hη_law hk hj
  rw [show ∫ ω, (dyadicCoupledSum P' m v ξ η k j ω) ^ 2 ∂P =
      ∫ x : ℝ, x ^ 2 ∂(P'.map (dyadicSourceSum m ξ k j)) by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)],
    integral_map (measurable_dyadicSourceSum m hξ_meas k j).aemeasurable (by fun_prop), hvar_sum]

end CoupledTheorems

end DistributionalProperties

/-! ### Concrete Non-Vacuity Witness Check -/

section WitnessCheck

private lemma dyadicScheme_witness_check :
    let P₀ : Measure (Fin (2 ^ 2) → ℝ) := Measure.pi fun _ : Fin (2 ^ 2) ↦ gaussianReal 0 1
    let v₀ : Fin (2 ^ 2) → ℝ := fun _ ↦ 1
    let coord : Fin (2 ^ 2) → (Fin (2 ^ 2) → ℝ) → ℝ := Function.eval
    iIndepFun (fun i : Fin (2 ^ 2) ↦ dyadicCoupledSum P₀ 2 v₀ coord coord 2 i.1) P₀ ∧
      (∀ i : Fin (2 ^ 2),
        HasLaw (dyadicCoupledSum P₀ 2 v₀ coord coord 2 i.1) (gaussianReal 0 1) P₀) ∧
      iIndepFun (fun (j : Fin (2 ^ 1)) ω ↦
        dyadicCoupledDiff P₀ 2 v₀ coord coord 1 j.1 ω -
          dyadicGaussDiff 2 v₀ coord 1 j.1 ω) P₀ := by
  intro P₀ v₀ coord
  have hind : iIndepFun coord P₀ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmeas : ∀ i : Fin (2 ^ 2), Measurable (coord i) := fun i ↦ measurable_pi_apply i
  have hv : ∀ i : Fin (2 ^ 2), 0 < v₀ i := fun _ ↦ zero_lt_one
  have hlaw : ∀ i : Fin (2 ^ 2), HasLaw (coord i) (gaussianReal 0 (v₀ i).toNNReal) P₀ := fun i ↦ by
    have hp := (measurePreserving_eval (fun _ : Fin (2 ^ 2) ↦ gaussianReal 0 1) i).hasLaw
    simpa only [v₀, Real.toNNReal_one] using hp
  obtain ⟨hL_indep, hL_law, _⟩ := dyadicCoupledSum_leaves_spec hind hmeas hind hmeas hv hlaw
  refine ⟨hL_indep, fun i ↦ ⟨(hL_law i).aemeasurable, (hL_law i).map_eq.trans ?_⟩,
    lemma_L_B2 hind hmeas hind hmeas hv hlaw (by norm_num : 1 < 2)⟩
  simpa only [v₀, Real.toNNReal_one] using (hlaw i).map_eq

end WitnessCheck

end Papers.arxiv_2412_15043

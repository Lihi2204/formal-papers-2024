module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Notation
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.MeasureTheory.Group.Measure

/-!
# Random Walk Bridges with Cyclically Exchangeable Increments

Formalization of cyclic permutations (`Cyc(m)`), cyclic exchangeability of finite random sequences,
random walk bridges with cyclically exchangeable increments, and Proposition
`prop:uniform_law_random_bridges` (`P(S_1 > 0, ..., S_{m-1} > 0) = 1 / m`) from Section 2.1
(lines 510, 610–660) of Aurzada–Döring–Pitters (`arXiv:2406.09886`).

## Main declarations

* `Papers.«arxiv-2406.09886».IsCyclicPerm`: full-support 1-cycle predicate on `Equiv.Perm (Fin m)`.
* `Papers.«arxiv-2406.09886».IsCyclicallyExchangeable`: distributional invariance under all cyclic
  permutations, together with `IsCyclicallyExchangeable.map_shift`.
* `Papers.«arxiv-2406.09886».walkBridgeSum`: partial sums `S_k = ∑_{i < k} ξ_i`.
* `Papers.«arxiv-2406.09886».IsRandomWalkBridge`: random walk bridge with `S_m = 0` a.s.,
  cyclically exchangeable increments, and atomless partial sums `S_k` for `1 ≤ k ≤ m - 1`, plus
  `not_nullSingletonClass_walkBridgeSum_self` documenting the `1 ≤ k ≤ m` typo at line 626.
* `Papers.«arxiv-2406.09886».uniform_law_random_bridges`: `P(∀ k ∈ [1, m - 1], 0 < S_k) = 1 / m`.
* `Papers.«arxiv-2406.09886».isRandomWalkBridge_uniform_neg_one_one`: explicit `m = 2` witness on
  `uniformMeasure (-1) 1`.

## Source correspondence

* `occupation_time.tex`: Section 2.1, lines 510 and 610–660,
  Proposition `prop:uniform_law_random_bridges`.

## Formalization notes

* Line 626 of `occupation_time.tex` writes `1 ≤ k ≤ m` instead of `1 ≤ k ≤ m - 1` (as in line
  621) for the atomlessness assumption on `S_k`, which contradicts `S_m = 0` a.s. when `m ≥ 1`
  (`not_nullSingletonClass_walkBridgeSum_self`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2406_09886

/-! ### 1. Cyclic permutations and cyclic exchangeability -/

section CyclicExchangeability

/-- A permutation `σ` of `Fin m` is cyclic (`σ ∈ Cyc(m)`) if `m ≤ 1` or `σ` consists of a single
cycle with full support `Finset.univ`. -/
def IsCyclicPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  m ≤ 1 ∨ (σ.IsCycle ∧ σ.support = Finset.univ)

/-- Definitional expansion of `IsCyclicPerm`. -/
theorem isCyclicPerm_def {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsCyclicPerm σ = (m ≤ 1 ∨ (σ.IsCycle ∧ σ.support = Finset.univ)) := rfl

/-- Characterization of `IsCyclicPerm`. -/
@[simp, grind =]
theorem isCyclicPerm_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsCyclicPerm σ ↔ m ≤ 1 ∨ (σ.IsCycle ∧ σ.support = Finset.univ) := Iff.rfl

/-- Every permutation of `Fin m` for `m ≤ 1` is cyclic. -/
theorem isCyclicPerm_of_le_one {m : ℕ} (hm : m ≤ 1) (σ : Equiv.Perm (Fin m)) :
    IsCyclicPerm σ :=
  Or.inl hm

/-- For `2 ≤ m`, `σ` is cyclic if and only if `σ` is a cycle of full support. -/
theorem isCyclicPerm_iff_isCycle_of_two_le {m : ℕ} (hm : 2 ≤ m) {σ : Equiv.Perm (Fin m)} :
    IsCyclicPerm σ ↔ σ.IsCycle ∧ σ.support = Finset.univ := by
  simp [IsCyclicPerm, show ¬m ≤ 1 by omega]

private def cyclicShiftPerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := by simp
  right_inv i := by simp

private lemma cyclicShiftPerm_pow_apply {m : ℕ} [NeZero m] (n : ℕ) (x : Fin m) :
    ((cyclicShiftPerm m) ^ n) x = ⟨(x.1 + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  induction n generalizing x with
  | zero => exact Fin.ext (by simp [Nat.mod_eq_of_lt x.2])
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((cyclicShiftPerm m) ^ n) x + 1) = _
    rw [ih]
    ext
    simp only [Fin.val_add, Fin.val_one']
    rw [← Nat.add_mod, Nat.add_assoc]

private lemma isCyclicPerm_cyclicShift (m : ℕ) [NeZero m] :
    IsCyclicPerm (cyclicShiftPerm m) := by
  rcases le_or_gt m 1 with hm | hm
  · exact Or.inl hm
  · refine Or.inr ⟨⟨0, ?_, ?_⟩, ?_⟩
    · change (0 + 1 : Fin m) ≠ 0
      intro h
      have hval := congrArg Fin.val h
      simp only [zero_add, Fin.val_one', Fin.val_zero] at hval
      rw [Nat.mod_eq_of_lt hm] at hval
      exact one_ne_zero hval
    · intro y _
      refine ⟨(y.1 : ℤ), ?_⟩
      rw [zpow_natCast, cyclicShiftPerm_pow_apply]
      ext
      simp [Nat.mod_eq_of_lt y.2]
    · ext i
      simp only [Equiv.Perm.mem_support, ne_eq, Finset.mem_univ, iff_true]
      change i + 1 ≠ i
      intro h
      have h1 : (1 : Fin m) = 0 := add_left_cancel (a := i) (by simpa using h)
      have hval := congrArg Fin.val h1
      simp only [Fin.val_one', Fin.val_zero] at hval
      rw [Nat.mod_eq_of_lt hm] at hval
      exact one_ne_zero hval

/-- A finite sequence `Y : Fin m → Ω → α` is cyclically exchangeable under `P` if for every
cyclic permutation `σ ∈ Cyc(m)`, `(Y (σ k))_{k < m}` and `(Y k)_{k < m}` have the same law. -/
def IsCyclicallyExchangeable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {m : ℕ}
    (Y : Fin m → Ω → α) (P : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), IsCyclicPerm σ → P.map (fun ω k ↦ Y (σ k) ω) = P.map (fun ω k ↦ Y k ω)

/-- Definitional expansion of `IsCyclicallyExchangeable`. -/
theorem isCyclicallyExchangeable_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} (Y : Fin m → Ω → α) (P : Measure Ω) :
    IsCyclicallyExchangeable Y P =
      ∀ σ : Equiv.Perm (Fin m), IsCyclicPerm σ →
        P.map (fun ω k ↦ Y (σ k) ω) = P.map (fun ω k ↦ Y k ω) := rfl

/-- Characterization of `IsCyclicallyExchangeable`. -/
@[simp, grind =]
theorem isCyclicallyExchangeable_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} {Y : Fin m → Ω → α} {P : Measure Ω} :
    IsCyclicallyExchangeable Y P ↔
      ∀ σ : Equiv.Perm (Fin m), IsCyclicPerm σ →
        P.map (fun ω k ↦ Y (σ k) ω) = P.map (fun ω k ↦ Y k ω) := Iff.rfl

/-- Applying a cyclic permutation to a cyclically exchangeable sequence preserves its joint law. -/
theorem IsCyclicallyExchangeable.map_perm {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} {Y : Fin m → Ω → α} {P : Measure Ω} (hY : IsCyclicallyExchangeable Y P)
    {σ : Equiv.Perm (Fin m)} (hσ : IsCyclicPerm σ) :
    P.map (fun ω k ↦ Y (σ k) ω) = P.map (fun ω k ↦ Y k ω) :=
  hY σ hσ

/-- Cyclic exchangeability implies invariance under every cyclic shift `k ↦ k + r` on `Fin m`. -/
theorem IsCyclicallyExchangeable.map_shift {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} {Y : Fin m → Ω → α} {P : Measure Ω} (hY : IsCyclicallyExchangeable Y P)
    (r : Fin m) :
    P.map (fun ω k ↦ Y (k + r) ω) = P.map (fun ω k ↦ Y k ω) := by
  let _ : NeZero m := ⟨by have := r.2; omega⟩
  let σ₀ : Equiv.Perm (Fin m) := cyclicShiftPerm m
  have hsh : (fun ω k ↦ Y (k + r) ω) = fun ω k ↦ Y ((σ₀ ^ r.1) k) ω := by
    ext ω k
    congr 1
    rw [cyclicShiftPerm_pow_apply]
    exact Fin.ext (Fin.val_add k r)
  rw [hsh]
  by_cases hmeas : AEMeasurable (fun ω k ↦ Y k ω) P
  · let S : (Fin m → α) → (Fin m → α) := fun x k ↦ x (σ₀ k)
    have hS : Measurable S := Measurable.of_eval fun k ↦ measurable_pi_apply (σ₀ k)
    have hstep (n : ℕ) : P.map (fun ω k ↦ Y ((σ₀ ^ n) k) ω) = P.map (fun ω k ↦ Y k ω) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hcomp : (fun ω k ↦ Y ((σ₀ ^ (n + 1)) k) ω) =
            S ∘ (fun ω k ↦ Y ((σ₀ ^ n) k) ω) := by
          ext ω k; simp [S, pow_succ, Equiv.Perm.mul_apply]
        have hcomp0 : (fun ω k ↦ Y (σ₀ k) ω) = S ∘ (fun ω k ↦ Y k ω) := rfl
        have hn_meas : AEMeasurable (fun ω k ↦ Y ((σ₀ ^ n) k) ω) P := by
          have hSn : Measurable (fun (x : Fin m → α) k ↦ x ((σ₀ ^ n) k)) :=
            Measurable.of_eval fun k ↦ measurable_pi_apply ((σ₀ ^ n) k)
          exact hSn.comp_aemeasurable hmeas
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hn_meas, ih,
          AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hmeas, ← hcomp0]
        exact hY σ₀ (isCyclicPerm_cyclicShift m)
    exact hstep r.1
  · rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · have hmeas' : ¬AEMeasurable (fun ω k ↦ Y ((σ₀ ^ r.1) k) ω) P := by
        intro h
        apply hmeas
        have hinv : (fun ω k ↦ Y k ω) =
            (fun (x : Fin m → α) k ↦ x (((σ₀ ^ r.1)⁻¹) k)) ∘
              (fun ω k ↦ Y ((σ₀ ^ r.1) k) ω) := by
          ext ω k; simp
        rw [hinv]
        exact (Measurable.of_eval fun k ↦ measurable_pi_apply _).comp_aemeasurable h
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hmeas' hP0,
        Measure.map_of_not_aemeasurable_of_ne_zero hmeas hP0]

end CyclicExchangeability

/-! ### 2. Partial sums and random walk bridges -/

section RandomWalkBridge

/-- Partial sum `S_k = ∑_{i < k} ξ_i` of a finite increment family `ξ : Fin m → Ω → ℝ`. -/
def walkBridgeSum {Ω : Type*} {m : ℕ} (ξ : Fin m → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin m with i.1 < k, ξ i ω

/-- Definitional expansion of `walkBridgeSum`. -/
theorem walkBridgeSum_def {Ω : Type*} {m : ℕ} (ξ : Fin m → Ω → ℝ) (k : ℕ) (ω : Ω) :
    walkBridgeSum ξ k ω = ∑ i : Fin m with i.1 < k, ξ i ω := rfl

/-- At `k = 0`, `walkBridgeSum ξ 0 ω` vanishes. -/
@[simp]
theorem walkBridgeSum_zero {Ω : Type*} {m : ℕ} (ξ : Fin m → Ω → ℝ) (ω : Ω) :
    walkBridgeSum ξ 0 ω = 0 := by
  simp [walkBridgeSum]

/-- At `k = m`, `walkBridgeSum ξ m ω` equals the full increment sum `∑ i : Fin m, ξ i ω`. -/
@[simp]
theorem walkBridgeSum_self {Ω : Type*} {m : ℕ} (ξ : Fin m → Ω → ℝ) (ω : Ω) :
    walkBridgeSum ξ m ω = ∑ i : Fin m, ξ i ω := by
  simp [walkBridgeSum]

/-- Measurability of `walkBridgeSum ξ k` when each increment `ξ i` is measurable. -/
theorem measurable_walkBridgeSum {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {ξ : Fin m → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) :
    Measurable (walkBridgeSum ξ k) := by
  unfold walkBridgeSum
  exact Finset.measurable_sum _ fun i _ ↦ hξ i

private lemma walkBridgeSum_sub_eq_shift {Ω : Type*} {m : ℕ} (ξ : Fin m → Ω → ℝ)
    {j k : ℕ} (hj : j < m) (hjk : j ≤ k) (hk : k ≤ m) (ω : Ω) :
    walkBridgeSum ξ k ω - walkBridgeSum ξ j ω =
      walkBridgeSum (fun i ↦ ξ (i + ⟨j, hj⟩)) (k - j) ω := by
  rw [walkBridgeSum_def, walkBridgeSum_def, walkBridgeSum_def]
  have hsplit : (Finset.univ.filter fun i : Fin m ↦ i.1 < k) =
      (Finset.univ.filter fun i : Fin m ↦ i.1 < j) ∪
        (Finset.univ.filter fun i : Fin m ↦ j ≤ i.1 ∧ i.1 < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
    add_sub_cancel_left]
  refine Finset.sum_nbij (fun l : Fin m ↦ (⟨l.1 - j, by omega⟩ : Fin m))
    (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega)
    (fun l₁ hl₁ l₂ hl₂ heq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1 + j, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      congr 1; ext; simp only [Fin.val_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

private lemma walkBridgeSum_shift_of_sum_zero {Ω : Type*} {m : ℕ} (ξ : Fin m → Ω → ℝ)
    {ω : Ω} (hzero : (∑ i : Fin m, ξ i ω) = 0) (j : Fin m) {k : ℕ} (hk : k < m) :
    walkBridgeSum (fun i ↦ ξ (i + j)) k ω =
      walkBridgeSum ξ (⟨k, hk⟩ + j).1 ω - walkBridgeSum ξ j.1 ω := by
  by_cases hkj : k + j.1 < m
  · have hadd : (⟨k, hk⟩ + j).1 = k + j.1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hkj]
    rw [hadd, show k = (k + j.1) - j.1 by omega,
      ← walkBridgeSum_sub_eq_shift ξ j.2 (by omega) hkj.le ω, Nat.add_sub_cancel]
  · have hm_kj : m ≤ k + j.1 := not_lt.mp hkj
    have hadd : (⟨k, hk⟩ + j).1 = k + j.1 - m := by
      simp only [Fin.val_add]
      rw [Nat.mod_eq_sub_mod hm_kj, Nat.mod_eq_of_lt (by omega)]
    rw [hadd, walkBridgeSum_def, walkBridgeSum_def, walkBridgeSum_def]
    have hpart : (Finset.univ.filter fun i : Fin m ↦ i.1 < k) =
        (Finset.univ.filter fun i : Fin m ↦ i.1 < m - j.1) ∪
          (Finset.univ.filter fun i : Fin m ↦ m - j.1 ≤ i.1 ∧ i.1 < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    have h1 : (∑ i : Fin m with i.1 < m - j.1, ξ (i + j) ω) =
        ∑ l : Fin m with j.1 ≤ l.1, ξ l ω := by
      refine Finset.sum_nbij (fun i : Fin m ↦ i + j)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_add] at hi ⊢
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (fun i₁ _ i₂ _ heq ↦ add_right_cancel heq)
        (fun l hl ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          refine ⟨⟨l.1 - j.1, by omega⟩, ?_, Fin.ext ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · simp only [Fin.val_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (fun _ _ ↦ rfl)
    have h2 : (∑ i : Fin m with m - j.1 ≤ i.1 ∧ i.1 < k, ξ (i + j) ω) =
        ∑ l : Fin m with l.1 < k + j.1 - m, ξ l ω := by
      refine Finset.sum_nbij (fun i : Fin m ↦ i + j)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_add] at hi ⊢
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        (fun i₁ _ i₂ _ heq ↦ add_right_cancel heq)
        (fun l hl ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          refine ⟨⟨l.1 + m - j.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; simp only [Fin.val_add]
            rw [show l.1 + m - j.1 + j.1 = l.1 + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt l.2])
        (fun _ _ ↦ rfl)
    have hfull : (∑ l : Fin m with l.1 < j.1, ξ l ω) + (∑ l : Fin m with j.1 ≤ l.1, ξ l ω) =
        ∑ l : Fin m, ξ l ω := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      exact Finset.sum_congr (by ext l; simp; omega) fun _ _ ↦ rfl
    rw [h1, h2]
    linarith [hzero, hfull]

/-- A finite sequence `ξ : Fin m → Ω → ℝ` under a measure `P` forms a random walk bridge with
cyclically exchangeable increments (`lines 610–623` of `occupation_time.tex`) if `P` is a
probability measure, each `ξ i` is measurable, `S_m = 0` a.s., `ξ` is cyclically exchangeable, and
`S_k` is atomless for every `1 ≤ k ≤ m - 1`. -/
structure IsRandomWalkBridge {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (ξ : Fin m → Ω → ℝ)
    (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbability : IsProbabilityMeasure P
  /-- Each increment `ξ i` is measurable. -/
  measurable_inc : ∀ i, Measurable (ξ i)
  /-- Bridge endpoint condition `S_m = ∑ i, ξ_i = 0` almost surely. -/
  bridge_zero : ∀ᵐ ω ∂P, (∑ i : Fin m, ξ i ω) = 0
  /-- Cyclic exchangeability of the increment vector `(ξ_0, ..., ξ_{m-1})`. -/
  cyc_exch : IsCyclicallyExchangeable ξ P
  /-- Atomlessness of intermediate partial sums `S_k` for `1 ≤ k ≤ m - 1`. -/
  no_atoms : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → NullSingletonClass (P.map (walkBridgeSum ξ k))

/-- Equivalence characterization of `IsRandomWalkBridge`. -/
@[simp, grind =]
theorem isRandomWalkBridge_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {ξ : Fin m → Ω → ℝ} {P : Measure Ω} :
    IsRandomWalkBridge ξ P ↔
      IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧
        (∀ᵐ ω ∂P, (∑ i : Fin m, ξ i ω) = 0) ∧ IsCyclicallyExchangeable ξ P ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → NullSingletonClass (P.map (walkBridgeSum ξ k)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- When `S_m = 0` almost surely under a probability measure, `S_m` is a.s. zero (`Dirac 0`), so
`P.map (walkBridgeSum ξ m)` cannot satisfy `NullSingletonClass`. In particular, the literal
`1 ≤ k ≤ m` condition in Proposition `prop:uniform_law_random_bridges` (line 626) is
unsatisfiable for `m ≥ 1` and must be `1 ≤ k ≤ m - 1` (line 621). -/
theorem not_nullSingletonClass_walkBridgeSum_self {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {ξ : Fin m → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hzero : ∀ᵐ ω ∂P, (∑ i : Fin m, ξ i ω) = 0) :
    ¬ NullSingletonClass (P.map (walkBridgeSum ξ m)) := by
  intro hns
  have hae : walkBridgeSum ξ m =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    hzero.mono fun ω hω ↦ (walkBridgeSum_self ξ ω).trans hω
  have hmap : P.map (walkBridgeSum ξ m) = Measure.dirac 0 := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hzero_dirac : (Measure.dirac (0 : ℝ)) {0} = 0 := by
    rw [← hmap]; exact measure_singleton 0
  simp at hzero_dirac

end RandomWalkBridge

/-! ### 3. Persistence probability of random walk bridges (`prop:uniform_law_random_bridges`) -/

section UniformLawRandomBridges

/-- Cyclic-shift-invariant bridge persistence (`prop:uniform_law_random_bridges`, sharp cyclic-shift
form): if `ξ : Fin m → Ω → ℝ` (`1 ≤ m`) has measurable increments summing to `0` a.s., is
invariant in law under every cyclic shift `k ↦ k + j`, and has atomless partial sums `S_k` for
`1 ≤ k ≤ m - 1`, then `ℙ(S_1 > 0, ..., S_{m-1} > 0) = 1 / m`. -/
theorem uniform_law_random_bridges_of_shiftInvariant {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {ξ : Fin m → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (ξ i))
    (hzero : ∀ᵐ ω ∂P, (∑ i : Fin m, ξ i ω) = 0)
    (hshift : ∀ j : Fin m, P.map (fun ω k ↦ ξ (k + j) ω) = P.map (fun ω k ↦ ξ k ω))
    (hno_atoms : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → NullSingletonClass (P.map (walkBridgeSum ξ k))) :
    P.real {ω | ∀ k ∈ Finset.Icc 1 (m - 1), 0 < walkBridgeSum ξ k ω} = 1 / (m : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  have : NeZero m := ⟨by omega⟩
  have hdiff_null {j k : Fin m} (hjk : j < k) :
      P {ω | walkBridgeSum ξ j.1 ω = walkBridgeSum ξ k.1 ω} = 0 := by
    have hm_sub : 1 ≤ k.1 - j.1 := by change j.1 < k.1 at hjk; omega
    have hm_le : k.1 - j.1 ≤ m - 1 := by omega
    have hns := hno_atoms (k.1 - j.1) hm_sub hm_le
    let S' : Ω → ℝ := walkBridgeSum (fun i ↦ ξ (i + j)) (k.1 - j.1)
    have hS'_eq (ω : Ω) :
        S' ω = walkBridgeSum ξ k.1 ω - walkBridgeSum ξ j.1 ω :=
      (walkBridgeSum_sub_eq_shift ξ j.2 (by change j.1 < k.1 at hjk; omega) k.2.le ω).symm
    have hS'_map : P.map S' = P.map (walkBridgeSum ξ (k.1 - j.1)) := by
      let F : (Fin m → ℝ) → ℝ := fun x ↦ ∑ i : Fin m with i.1 < k.1 - j.1, x i
      have hF : Measurable F := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      have hm1 : Measurable (fun ω i ↦ ξ (i + j) ω) :=
        Measurable.of_eval fun i ↦ hmeas (i + j)
      have hm2' : Measurable (fun ω i ↦ ξ i ω) :=
        Measurable.of_eval fun i ↦ hmeas i
      change P.map (F ∘ fun ω i ↦ ξ (i + j) ω) = P.map (F ∘ fun ω i ↦ ξ i ω)
      rw [← Measure.map_map hF hm1, ← Measure.map_map hF hm2', hshift j]
    have hS'_meas : Measurable S' :=
      measurable_walkBridgeSum (fun i ↦ hmeas (i + j)) (k.1 - j.1)
    have hzero_set : {ω | walkBridgeSum ξ j.1 ω = walkBridgeSum ξ k.1 ω} = S' ⁻¹' {0} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hS'_eq ω, eq_comm,
        sub_eq_zero, eq_comm]
    rw [hzero_set, ← Measure.map_apply hS'_meas (measurableSet_singleton 0), hS'_map]
    exact measure_singleton 0
  let E : Fin m → Set Ω := fun j ↦
    {ω | ∀ k : Fin m, k ≠ j → walkBridgeSum ξ j.1 ω < walkBridgeSum ξ k.1 ω}
  have hE_meas (j : Fin m) : MeasurableSet (E j) := by
    rw [show E j = ⋂ k : Fin m, if k ≠ j then
        {ω | walkBridgeSum ξ j.1 ω < walkBridgeSum ξ k.1 ω} else Set.univ by
      ext ω; simp [E]]
    refine MeasurableSet.iInter fun k ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_walkBridgeSum hmeas j.1)
        (measurable_walkBridgeSum hmeas k.1)
    · exact MeasurableSet.univ
  have hE_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin m)) E := by
    intro j₁ _ j₂ _ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
    exact (h₁ j₂ hne.symm).not_gt (h₂ j₁ hne)
  have hE_cover : P (⋃ j : Fin m, E j)ᶜ = 0 := by
    have hsub : (⋃ j : Fin m, E j)ᶜ ⊆
        ⋃ p : {p : Fin m × Fin m // p.1 < p.2},
          {ω | walkBridgeSum ξ p.1.1.1 ω = walkBridgeSum ξ p.1.2.1 ω} := by
      intro ω hω
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      obtain ⟨j, -, hj⟩ := (Finset.univ : Finset (Fin m)).exists_min_image
        (fun i ↦ walkBridgeSum ξ i.1 ω) hne
      have hnot : ¬ω ∈ E j := fun h ↦ hω (Set.mem_iUnion.mpr ⟨j, h⟩)
      simp only [E, Set.mem_ofPred_eq, not_forall] at hnot
      obtain ⟨k, hkj, hle⟩ := hnot
      have heq : walkBridgeSum ξ j.1 ω = walkBridgeSum ξ k.1 ω :=
        le_antisymm (hj k (Finset.mem_univ k)) (not_lt.mp hle)
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact Set.mem_iUnion.mpr ⟨⟨(k, j), hlt⟩, heq.symm⟩
      · exact Set.mem_iUnion.mpr ⟨⟨(j, k), hgt⟩, heq⟩
    refine measure_mono_null hsub (measure_iUnion_null fun p ↦ hdiff_null p.2)
  have hsum_E : ∑ j : Fin m, P.real (E j) = 1 := by
    rw [← measureReal_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hE_disj (Set.mem_univ j₁)
      (Set.mem_univ j₂) hne) (fun j _ ↦ hE_meas j)]
    have hbi : (⋃ j ∈ (Finset.univ : Finset (Fin m)), E j) = ⋃ j : Fin m, E j := by
      ext ω; simp
    rw [hbi]
    have hfull := measure_add_measure_compl
      (MeasurableSet.iUnion hE_meas) (μ := P)
    rw [hE_cover, add_zero, measure_univ] at hfull
    rw [Measure.real, hfull, ENNReal.toReal_one]
  let A : Set (Fin m → ℝ) :=
    {x | ∀ k ∈ Finset.Icc 1 (m - 1), 0 < ∑ i : Fin m with i.1 < k, x i}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ k ∈ (↑(Finset.Icc 1 (m - 1)) : Set ℕ),
        {x : Fin m → ℝ | 0 < ∑ i : Fin m with i.1 < k, x i} by ext x; simp [A]]
    exact MeasurableSet.biInter (Finset.Icc 1 (m - 1)).countable_toSet fun k _ ↦
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hE0_eq : E ⟨0, hm⟩ = {ω | ∀ k ∈ Finset.Icc 1 (m - 1), 0 < walkBridgeSum ξ k ω} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, walkBridgeSum_zero]
    constructor
    · intro h k hk
      have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      exact h ⟨k, by omega⟩ (fun h0 ↦ by have := congrArg Fin.val h0; dsimp at this; omega)
    · intro h k hne
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      exact h k.1 (Finset.mem_Icc.mpr ⟨hk0, by omega⟩)
  have hEj_eq (j : Fin m) : P.real (E j) = P.real (E ⟨0, hm⟩) := by
    let E' : Set Ω := (fun ω i ↦ ξ (i + j) ω) ⁻¹' A
    have hm_sh : Measurable (fun ω i ↦ ξ (i + j) ω) :=
      Measurable.of_eval fun i ↦ hmeas (i + j)
    have hm_id : Measurable (fun ω i ↦ ξ i ω) :=
      Measurable.of_eval fun i ↦ hmeas i
    have hE'_eq : P.real E' = P.real (E ⟨0, hm⟩) := by
      rw [Measure.real, Measure.real,
        ← Measure.map_apply hm_sh hA_meas, hshift j,
        Measure.map_apply hm_id hA_meas, hE0_eq]
      rfl
    have hae : E' =ᵐ[P] E j := by
      filter_upwards [hzero] with ω hzeroω
      simp only [E', Set.mem_preimage, A, Set.mem_ofPred_eq, E]
      constructor
      · intro h k hne
        have hkj : k - j ≠ 0 := sub_ne_zero.mpr hne
        have hpos : 0 < (k - j).1 := Nat.pos_of_ne_zero fun h0 ↦ hkj (Fin.ext h0)
        have h1 := h (k - j).1 (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)
        have hsh := walkBridgeSum_shift_of_sum_zero ξ hzeroω j (k - j).2
        rw [Fin.eta, sub_add_cancel] at hsh
        change 0 < walkBridgeSum (fun i ↦ ξ (i + j)) (k - j).1 ω at h1
        rw [hsh] at h1
        linarith
      · intro h k hk
        have hkm : k < m := by have := (Finset.mem_Icc.mp hk).2; omega
        have hk0 : (⟨k, hkm⟩ : Fin m) ≠ 0 := fun h0 ↦ by
          have := congrArg Fin.val h0; dsimp at this; exact absurd this (by
            have := (Finset.mem_Icc.mp hk).1; omega)
        have hkj : ⟨k, hkm⟩ + j ≠ j := by
          intro heq
          exact hk0 (add_right_cancel (b := j) (by simpa using heq))
        have h1 := h (⟨k, hkm⟩ + j) hkj
        change 0 < walkBridgeSum (fun i ↦ ξ (i + j)) k ω
        rw [walkBridgeSum_shift_of_sum_zero ξ hzeroω j hkm]
        linarith
    rw [← hE'_eq, measureReal_congr hae]
  have hmul : (m : ℝ) * P.real (E ⟨0, hm⟩) = 1 := by
    calc (m : ℝ) * P.real (E ⟨0, hm⟩)
        = ∑ _ : Fin m, P.real (E ⟨0, hm⟩) := by simp
      _ = ∑ j : Fin m, P.real (E j) := Finset.sum_congr rfl fun j _ ↦ (hEj_eq j).symm
      _ = 1 := hsum_E
  rw [← hE0_eq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]
  rw [mul_comm]
  exact hmul

/-- **Proposition `prop:uniform_law_random_bridges`** (lines 625–659 of `occupation_time.tex`):
for `m ≥ 1` and a random walk bridge `(S_k)_{k=0}^m` with cyclically exchangeable increments and
atomless `S_k` for `1 ≤ k ≤ m - 1`, `ℙ(S_1 > 0, ..., S_{m-1} > 0) = 1 / m`. -/
theorem uniform_law_random_bridges {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 1 ≤ m)
    {ξ : Fin m → Ω → ℝ} {P : Measure Ω} (hbridge : IsRandomWalkBridge ξ P) :
    P.real {ω | ∀ k ∈ Finset.Icc 1 (m - 1), 0 < walkBridgeSum ξ k ω} = 1 / (m : ℝ) := by
  have := hbridge.isProbability
  exact uniform_law_random_bridges_of_shiftInvariant hm hbridge.measurable_inc
    hbridge.bridge_zero hbridge.cyc_exch.map_shift hbridge.no_atoms

end UniformLawRandomBridges

/-! ### 4. Intended-domain non-vacuity witness (`m = 2`) -/

section Witness

private lemma map_neg_uniformMeasure_neg_one_one :
    (uniformMeasure (-1 : ℝ) 1).map Neg.neg = uniformMeasure (-1 : ℝ) 1 := by
  have hpre : Neg.neg ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨_, _⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.map_smul _ measurable_neg.aemeasurable]
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map measurable_neg measurableSet_Icc, Measure.map_neg_eq_self volume]

/-- Explicit `m = 2` non-vacuity witness for `IsRandomWalkBridge`: `ξ₀ ~ U[-1, 1]` and
`ξ₁ = -ξ₀`. -/
theorem isRandomWalkBridge_uniform_neg_one_one :
    IsRandomWalkBridge (m := 2) (fun i (x : ℝ) ↦ if i = 0 then x else -x)
      (uniformMeasure (-1) 1) := by
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsAtomless (uniformMeasure (-1 : ℝ) 1) :=
    isAtomless_uniformMeasure (by norm_num)
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact measurable_id
    · simpa using measurable_neg
  · exact Filter.Eventually.of_forall fun x ↦ by simp [Fin.sum_univ_two]
  · intro σ _
    have h2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) zero_ne_one
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
      · exact absurd (σ.injective (h0.trans h1.symm)) zero_ne_one
    rcases hσ with rfl | rfl
    · rfl
    · let ξ : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else -x
      have hm : Measurable (fun x : ℝ ↦ fun k : Fin 2 ↦ ξ k x) :=
        Measurable.of_eval fun k ↦ by
          fin_cases k
          · exact measurable_id
          · simpa only [ξ, Fin.mk_one, one_ne_zero, ↓reduceIte] using measurable_neg
      have hcomp : (fun x : ℝ ↦ fun k : Fin 2 ↦ ξ (Equiv.swap 0 1 k) x) =
          (fun y : ℝ ↦ fun k : Fin 2 ↦ ξ k y) ∘ Neg.neg := by
        ext x k; fin_cases k <;> simp [ξ]
      change (uniformMeasure (-1 : ℝ) 1).map (fun x k ↦ ξ (Equiv.swap 0 1 k) x) =
        (uniformMeasure (-1 : ℝ) 1).map (fun x k ↦ ξ k x)
      rw [hcomp, ← Measure.map_map hm measurable_neg, map_neg_uniformMeasure_neg_one_one]
  · intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    have hsum : walkBridgeSum (m := 2) (fun i (x : ℝ) ↦ if i = 0 then x else -x) 1 = id := by
      ext x
      rw [walkBridgeSum_def,
        show (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1) = {0} by
          ext i; fin_cases i <;> simp]
      simp
    rw [hsum, Measure.map_id]
    infer_instance

/-- Persistence probability `1 / 2` evaluated on the `m = 2` witness
`isRandomWalkBridge_uniform_neg_one_one`. -/
theorem uniform_law_random_bridges_witness_two :
    (uniformMeasure (-1 : ℝ) 1).real
        {x | 0 < walkBridgeSum (m := 2) (fun i (y : ℝ) ↦ if i = 0 then y else -y) 1 x} =
      1 / 2 := by
  have h := uniform_law_random_bridges (m := 2) (by omega) isRandomWalkBridge_uniform_neg_one_one
  simpa using h

end Witness

end Papers.arxiv_2406_09886

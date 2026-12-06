module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.EMetricSpace.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Admissible Decay Paths and Antitone Subsequence Extraction

This module defines admissible and antitone decay path sets starting at a point `x : X` for both
extended nonnegative (`X → ℝ≥0∞`) and real-valued (`X → ℝ`) data, and proves the greedy antitone
subsequence extraction principle that reduces weighted path length while preserving step-by-step
potential dissipation, following Section 3.1 of Lê and Tapia-García (`arXiv:2410.00530v1`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».decayPathsENN`, `Papers.«arxiv-2410.00530».antitoneDecayPathsENN`,
  `Papers.«arxiv-2410.00530».decayPaths`, `Papers.«arxiv-2410.00530».antitoneDecayPaths`:
  admissible and antitone decay path sets starting at `x : X`.
- `Papers.«arxiv-2410.00530».exists_antitone_decay_subseq`,
  `Papers.«arxiv-2410.00530».exists_antitone_decay_pathENN_le`,
  `Papers.«arxiv-2410.00530».exists_antitone_decay_path_le`,
  `Papers.«arxiv-2410.00530».exists_antitone_decay_path_with_descent`: antitone subsequence
  extraction reducing weighted path series and preserving potential dissipation.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 3.1 (`\label{subsec: exist}`): admissible and antitone path classes `\mathcal{K}(x)`,
  `\widehat{\mathcal{K}}(x)` and antitone extraction `\label{eqn.n_k}` in Proposition
  `\label{prop.solu_series}`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section Helpers

private lemma ennreal_sum_le_tsum (f : ℕ → ℝ≥0∞) (s : Finset ℕ) :
    (∑ k ∈ s, f k) ≤ ∑' n, f n := by
  rw [ENNReal.tsum_eq_iSup_nat]
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset hsub).trans
    (le_iSup (fun N ↦ ∑ k ∈ Finset.range N, f k) (s.sup id + 1))


private lemma edist_le_sum_Ico {X : Type*} [MetricSpace X] (γ : ℕ → X) {a b : ℕ} (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ ∑ j ∈ Finset.Ico a b, edist (γ j) (γ (j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    exact (edist_triangle _ _ _).trans (add_le_add (ih (Nat.le_add_right a d)) le_rfl)

private lemma dist_le_sum_Ico {X : Type*} [MetricSpace X] (γ : ℕ → X) {a b : ℕ} (hab : a ≤ b) :
    dist (γ a) (γ b) ≤ ∑ j ∈ Finset.Ico a b, dist (γ j) (γ (j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    linarith [ih (Nat.le_add_right a d), dist_triangle (γ a) (γ (a + d)) (γ (a + d + 1))]

private lemma sum_Ico_sub_eq {φ : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (φ j - φ (j + 1)) = φ a - φ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d),
      ih (Nat.le_add_right a d)]; ring

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : (∑' n, ENNReal.ofReal (f n)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le hf (c := (∑' n, ENNReal.ofReal (f n)).toReal) fun s ↦ ?_
  have hle : ENNReal.ofReal (∑ n ∈ s, f n) ≤ ∑' n, ENNReal.ofReal (f n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf n]; exact ennreal_sum_le_tsum _ s
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    (hle.trans_eq (ENNReal.ofReal_toReal h).symm)


end Helpers

section DecayPaths

variable {X : Type*}

/-! ### Admissible and antitone decay path sets -/

/-- Admissible decay paths starting at `x` for extended nonnegative data `ℓ : X → ℝ≥0∞`:
sequences `γ : ℕ → X` with `γ 0 = x` and `ℓ (γ n) → 0` as `n → ∞`. -/
def decayPathsENN (ℓ : X → ℝ≥0∞) (x : X) : Set (ℕ → X) :=
  {γ | γ 0 = x ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)}

theorem decayPathsENN_def (ℓ : X → ℝ≥0∞) (x : X) :
    decayPathsENN ℓ x = {γ | γ 0 = x ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)} := by rfl

@[simp, grind =]
theorem mem_decayPathsENN_iff {ℓ : X → ℝ≥0∞} {x : X} {γ : ℕ → X} :
    γ ∈ decayPathsENN ℓ x ↔ γ 0 = x ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0) := Iff.rfl

/-- Antitone decay paths starting at `x` for extended nonnegative data `ℓ : X → ℝ≥0∞`:
sequences `γ : ℕ → X` with `γ 0 = x`, `ℓ ∘ γ` antitone, and `ℓ (γ n) → 0` as `n → ∞`. -/
def antitoneDecayPathsENN (ℓ : X → ℝ≥0∞) (x : X) : Set (ℕ → X) :=
  {γ | γ 0 = x ∧ Antitone (ℓ ∘ γ) ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)}

theorem antitoneDecayPathsENN_def (ℓ : X → ℝ≥0∞) (x : X) :
    antitoneDecayPathsENN ℓ x =
      {γ | γ 0 = x ∧ Antitone (ℓ ∘ γ) ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)} := by rfl

@[simp, grind =]
theorem mem_antitoneDecayPathsENN_iff {ℓ : X → ℝ≥0∞} {x : X} {γ : ℕ → X} :
    γ ∈ antitoneDecayPathsENN ℓ x ↔
      γ 0 = x ∧ Antitone (ℓ ∘ γ) ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0) := Iff.rfl

/-- Every antitone decay path for `ℓ : X → ℝ≥0∞` is an admissible decay path. -/
theorem antitoneDecayPathsENN_subset_decayPathsENN (ℓ : X → ℝ≥0∞) (x : X) :
    antitoneDecayPathsENN ℓ x ⊆ decayPathsENN ℓ x := fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Admissible decay paths starting at `x` for real-valued data `ℓ : X → ℝ`: sequences `γ : ℕ → X`
with `γ 0 = x` and `ℓ (γ n) → 0` as `n → ∞`. -/
def decayPaths (ℓ : X → ℝ) (x : X) : Set (ℕ → X) :=
  {γ | γ 0 = x ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)}

theorem decayPaths_def (ℓ : X → ℝ) (x : X) :
    decayPaths ℓ x = {γ | γ 0 = x ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)} := by rfl

@[simp, grind =]
theorem mem_decayPaths_iff {ℓ : X → ℝ} {x : X} {γ : ℕ → X} :
    γ ∈ decayPaths ℓ x ↔ γ 0 = x ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0) := Iff.rfl

/-- Antitone decay paths starting at `x` for real-valued data `ℓ : X → ℝ`: sequences `γ : ℕ → X`
with `γ 0 = x`, `ℓ ∘ γ` antitone, and `ℓ (γ n) → 0` as `n → ∞`. -/
def antitoneDecayPaths (ℓ : X → ℝ) (x : X) : Set (ℕ → X) :=
  {γ | γ 0 = x ∧ Antitone (ℓ ∘ γ) ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)}

theorem antitoneDecayPaths_def (ℓ : X → ℝ) (x : X) :
    antitoneDecayPaths ℓ x =
      {γ | γ 0 = x ∧ Antitone (ℓ ∘ γ) ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0)} := by rfl

@[simp, grind =]
theorem mem_antitoneDecayPaths_iff {ℓ : X → ℝ} {x : X} {γ : ℕ → X} :
    γ ∈ antitoneDecayPaths ℓ x ↔
      γ 0 = x ∧ Antitone (ℓ ∘ γ) ∧ Tendsto (ℓ ∘ γ) atTop (𝓝 0) := Iff.rfl

/-- Every antitone decay path for `ℓ : X → ℝ` is an admissible decay path. -/
theorem antitoneDecayPaths_subset_decayPaths (ℓ : X → ℝ) (x : X) :
    antitoneDecayPaths ℓ x ⊆ decayPaths ℓ x := fun _ h ↦ ⟨h.1, h.2.2⟩

/-- For nonnegative real-valued data `ℓ`, `decayPathsENN` for `ENNReal.ofReal ∘ ℓ` coincides with
`decayPaths ℓ`. -/
theorem decayPathsENN_ofReal_eq {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) (x : X) :
    decayPathsENN (fun y ↦ ENNReal.ofReal (ℓ y)) x = decayPaths ℓ x := by
  ext γ; simp only [mem_decayPathsENN_iff, mem_decayPaths_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hreal : Tendsto (fun n ↦ (ENNReal.ofReal (ℓ (γ n))).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    exact hreal.congr fun n ↦ ENNReal.toReal_ofReal (hℓ (γ n))
  · simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h

theorem mem_decayPathsENN_ofReal_iff {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) {x : X} {γ : ℕ → X} :
    γ ∈ decayPathsENN (fun y ↦ ENNReal.ofReal (ℓ y)) x ↔ γ ∈ decayPaths ℓ x := by
  rw [decayPathsENN_ofReal_eq hℓ]

/-- For nonnegative real-valued data `ℓ`, `antitoneDecayPathsENN` for `ENNReal.ofReal ∘ ℓ`
coincides with `antitoneDecayPaths ℓ`. -/
theorem antitoneDecayPathsENN_ofReal_eq {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) (x : X) :
    antitoneDecayPathsENN (fun y ↦ ENNReal.ofReal (ℓ y)) x = antitoneDecayPaths ℓ x := by
  ext γ; have hmem := mem_decayPathsENN_ofReal_iff hℓ (x := x) (γ := γ)
  simp only [mem_decayPathsENN_iff, mem_decayPaths_iff] at hmem
  simp only [mem_antitoneDecayPathsENN_iff, mem_antitoneDecayPaths_iff]
  exact ⟨fun ⟨h0, hanti, hlim⟩ ↦ ⟨h0,
      fun m n hmn ↦ (ENNReal.ofReal_le_ofReal_iff (hℓ (γ m))).1 (hanti hmn),
      (hmem.1 ⟨h0, hlim⟩).2⟩,
    fun ⟨h0, hanti, hlim⟩ ↦ ⟨h0, fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hanti hmn),
      (hmem.2 ⟨h0, hlim⟩).2⟩⟩

theorem mem_antitoneDecayPathsENN_ofReal_iff {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    {x : X} {γ : ℕ → X} :
    γ ∈ antitoneDecayPathsENN (fun y ↦ ENNReal.ofReal (ℓ y)) x ↔ γ ∈ antitoneDecayPaths ℓ x := by
  rw [antitoneDecayPathsENN_ofReal_eq hℓ]

/-- Shifting an admissible `ℝ≥0∞`-decay path by `m` steps produces an admissible decay path
starting at `γ m`. -/
theorem decayPathsENN_shift {ℓ : X → ℝ≥0∞} {x : X} {γ : ℕ → X}
    (hγ : γ ∈ decayPathsENN ℓ x) (m : ℕ) : (fun n ↦ γ (n + m)) ∈ decayPathsENN ℓ (γ m) :=
  ⟨by simp, (tendsto_add_atTop_iff_nat m).2 hγ.2⟩

/-- Shifting an admissible `ℝ`-decay path by `m` steps produces an admissible decay path starting
at `γ m`. -/
theorem decayPaths_shift {ℓ : X → ℝ} {x : X} {γ : ℕ → X}
    (hγ : γ ∈ decayPaths ℓ x) (m : ℕ) : (fun n ↦ γ (n + m)) ∈ decayPaths ℓ (γ m) :=
  ⟨by simp, (tendsto_add_atTop_iff_nat m).2 hγ.2⟩

/-- Prepending `x` to any sequence `γ` with `ℓ (γ n) → 0` yields an admissible `ℝ≥0∞`-decay path
starting at `x`. -/
theorem cons_mem_decayPathsENN {ℓ : X → ℝ≥0∞} (x : X) {γ : ℕ → X}
    (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0)) : (fun n ↦ Nat.casesOn n x γ) ∈ decayPathsENN ℓ x :=
  ⟨rfl, (tendsto_add_atTop_iff_nat 1).1 hlim⟩

/-- Prepending `x` to any sequence `γ` with `ℓ (γ n) → 0` yields an admissible `ℝ`-decay path
starting at `x`. -/
theorem cons_mem_decayPaths {ℓ : X → ℝ} (x : X) {γ : ℕ → X}
    (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0)) : (fun n ↦ Nat.casesOn n x γ) ∈ decayPaths ℓ x :=
  ⟨rfl, (tendsto_add_atTop_iff_nat 1).1 hlim⟩

end DecayPaths

section AntitoneExtraction

variable {X : Type*} [MetricSpace X]

/-! ### Reusable antitone subsequence extraction -/

/-- From any sequence `γ : ℕ → X` with `ℓ (γ n) → 0` (for `ℓ : X → ℝ≥0∞`), one can extract a
monotone index sequence `idx : ℕ → ℕ` starting at `0` (advancing greedily to the first index of
strictly smaller `ℓ`-value while `ℓ > 0`, and freezing once `ℓ = 0`) such that `ℓ ∘ γ ∘ idx` is
antitone, tends to `0`, minorizes `ℓ ∘ γ` on each intermediate block `[idx k, idx (k + 1))`, and
does not increase the weighted step series. -/
theorem exists_antitone_decay_subseq {ℓ : X → ℝ≥0∞} {γ : ℕ → X}
    (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0)) :
    ∃ idx : ℕ → ℕ, idx 0 = 0 ∧ Monotone idx ∧
      Antitone (fun k ↦ ℓ (γ (idx k))) ∧
      Tendsto (fun k ↦ ℓ (γ (idx k))) atTop (𝓝 0) ∧
      (∀ k, ∀ j ∈ Finset.Ico (idx k) (idx (k + 1)), ℓ (γ (idx k)) ≤ ℓ (γ j)) ∧
      (∑' k, ℓ (γ (idx k)) * edist (γ (idx k)) (γ (idx (k + 1)))) ≤
        ∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1)) := by
  classical
  have hex_next {m : ℕ} (hm : ℓ (γ m) ≠ 0) : ∃ n, m < n ∧ ℓ (γ n) < ℓ (γ m) := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hm)))
    exact ⟨max M (m + 1), (Nat.lt_succ_self m).trans_le (le_max_right _ _),
      hM _ (le_max_left _ _)⟩
  let nextIdx (m : ℕ) : ℕ := if hm : ℓ (γ m) = 0 then m else Nat.find (hex_next hm)
  have hnext_zero {m : ℕ} (hm : ℓ (γ m) = 0) : nextIdx m = m :=
    dite_eq_left_of_eq_true (eq_true hm)
  have hnext_spec {m : ℕ} (hm : ℓ (γ m) ≠ 0) :
      m < nextIdx m ∧ ℓ (γ (nextIdx m)) < ℓ (γ m) ∧
        ∀ j, m < j → j < nextIdx m → ℓ (γ m) ≤ ℓ (γ j) := by
    have heq : nextIdx m = Nat.find (hex_next hm) := dite_eq_right_of_eq_false (eq_false hm)
    rw [heq]
    refine ⟨(Nat.find_spec (hex_next hm)).1, (Nat.find_spec (hex_next hm)).2, fun j hj1 hj2 ↦ ?_⟩
    have hnot := Nat.find_min (hex_next hm) hj2
    push Not at hnot; exact hnot hj1
  let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ m ↦ nextIdx m) k
  have hidx0 : idx 0 = 0 := rfl
  have hidx_succ (k : ℕ) : idx (k + 1) = nextIdx (idx k) := rfl
  have hstep_le (k : ℕ) : idx k ≤ idx (k + 1) := by
    by_cases hm : ℓ (γ (idx k)) = 0
    · rw [hidx_succ, hnext_zero hm]
    · rw [hidx_succ]; exact (hnext_spec hm).1.le
  have hmono : Monotone idx := monotone_nat_of_le_succ hstep_le
  have hanti : Antitone (fun k ↦ ℓ (γ (idx k))) := antitone_nat_of_succ_le fun k ↦ by
    by_cases hm : ℓ (γ (idx k)) = 0
    · rw [hidx_succ, hnext_zero hm]
    · rw [hidx_succ]; exact (hnext_spec hm).2.1.le
  have hblock (k : ℕ) : ∀ j ∈ Finset.Ico (idx k) (idx (k + 1)), ℓ (γ (idx k)) ≤ ℓ (γ j) := by
    intro j hj; obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.1 hj
    rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
    · exact le_rfl
    · by_cases hm : ℓ (γ (idx k)) = 0
      · rw [hidx_succ, hnext_zero hm] at hj_lt; exact absurd (hj_gt.trans hj_lt) (lt_irrefl _)
      · rw [hidx_succ] at hj_lt; exact (hnext_spec hm).2.2 j hj_gt hj_lt
  have hlim_sub : Tendsto (fun k ↦ ℓ (γ (idx k))) atTop (𝓝 0) := by
    by_cases hex0 : ∃ k₀, ℓ (γ (idx k₀)) = 0
    · obtain ⟨k₀, hk₀⟩ := hex0
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)
      exact (nonpos_iff_eq_zero.1 ((hanti hk).trans_eq hk₀)).symm
    · push Not at hex0
      have hstrict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
        rw [hidx_succ]; exact (hnext_spec (hex0 k)).1
      exact hlim.comp hstrict.tendsto_atTop
  have hstep_cost (k : ℕ) :
      ℓ (γ (idx k)) * edist (γ (idx k)) (γ (idx (k + 1))) ≤
        ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), ℓ (γ j) * edist (γ j) (γ (j + 1)) := by
    calc ℓ (γ (idx k)) * edist (γ (idx k)) (γ (idx (k + 1)))
        ≤ ℓ (γ (idx k)) * ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), edist (γ j) (γ (j + 1)) :=
          mul_le_mul_of_nonneg_left (edist_le_sum_Ico γ (hstep_le k)) zero_le
      _ = ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), ℓ (γ (idx k)) * edist (γ j) (γ (j + 1)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), ℓ (γ j) * edist (γ j) (γ (j + 1)) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hblock k j hj) zero_le
  have hsum_Ico (K : ℕ) :
      ∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), ℓ (γ j) * edist (γ j) (γ (j + 1))) =
        ∑ j ∈ Finset.Ico 0 (idx K), ℓ (γ j) * edist (γ j) (γ (j + 1)) := by
    induction K with
    | zero => simp [hidx0]
    | succ K ih => rw [Finset.sum_range_succ, ih,
        Finset.sum_Ico_consecutive _ (Nat.zero_le (idx K)) (hstep_le K)]
  have htsum_le :
      (∑' k, ℓ (γ (idx k)) * edist (γ (idx k)) (γ (idx (k + 1)))) ≤
        ∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1)) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun K ↦ (Finset.sum_le_sum fun k _ ↦ hstep_cost k).trans
      ((hsum_Ico K).trans_le (ennreal_sum_le_tsum _ _))
  exact ⟨idx, hidx0, hmono, hanti, hlim_sub, hblock, htsum_le⟩

/-- Given any sequence `γ : ℕ → X` with `ℓ (γ n) → 0` for `ℓ : X → ℝ≥0∞`, there exists an antitone
decay sequence `η : ℕ → X` with `η 0 = γ 0`, `Antitone (ℓ ∘ η)`, `ℓ (η k) → 0`, and no larger
weighted step series. -/
theorem exists_antitone_decay_pathENN_le {ℓ : X → ℝ≥0∞} {γ : ℕ → X}
    (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0)) :
    ∃ η : ℕ → X, η 0 = γ 0 ∧ Antitone (ℓ ∘ η) ∧ Tendsto (ℓ ∘ η) atTop (𝓝 0) ∧
      (∑' k, ℓ (η k) * edist (η k) (η (k + 1))) ≤
        ∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1)) := by
  obtain ⟨idx, h0, _, hanti, hlim', _, hsum⟩ := exists_antitone_decay_subseq hlim
  exact ⟨fun k ↦ γ (idx k), congrArg γ h0, hanti, hlim', hsum⟩

/-- Real-valued version of `exists_antitone_decay_pathENN_le`: for nonnegative `ℓ : X → ℝ` and any
sequence `γ : ℕ → X` with `ℓ (γ n) → 0` and summable weighted steps, there exists `η : ℕ → X` with
`η 0 = γ 0`, `Antitone (ℓ ∘ η)`, `ℓ (η k) → 0`, summable weighted steps, and no larger series
sum. -/
theorem exists_antitone_decay_path_le {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) {γ : ℕ → X}
    (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0))
    (hsum : Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))) :
    ∃ η : ℕ → X, η 0 = γ 0 ∧ Antitone (ℓ ∘ η) ∧ Tendsto (ℓ ∘ η) atTop (𝓝 0) ∧
      Summable (fun k ↦ ℓ (η k) * dist (η k) (η (k + 1))) ∧
      (∑' k, ℓ (η k) * dist (η k) (η (k + 1))) ≤
        ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1)) := by
  let ℓ' : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ℓ y)
  have hlim' : Tendsto (ℓ' ∘ γ) atTop (𝓝 0) := by
    simpa [ℓ', Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  obtain ⟨η, hη0, hanti', hlim_η', hle_enn⟩ := exists_antitone_decay_pathENN_le hlim'
  have hη_mem : η ∈ antitoneDecayPaths ℓ (γ 0) :=
    (mem_antitoneDecayPathsENN_ofReal_iff hℓ).1 ⟨hη0, hanti', hlim_η'⟩
  have hterm_eq (ξ : ℕ → X) (n : ℕ) :
      ℓ' (ξ n) * edist (ξ n) (ξ (n + 1)) = ENNReal.ofReal (ℓ (ξ n) * dist (ξ n) (ξ (n + 1))) := by
    rw [edist_dist, ← ENNReal.ofReal_mul (hℓ (ξ n))]
  simp only [hterm_eq] at hle_enn
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hℓ _) dist_nonneg) hsum] at hle_enn
  have hsum_η : Summable (fun k ↦ ℓ (η k) * dist (η k) (η (k + 1))) :=
    summable_of_tsum_ofReal_ne_top (fun k ↦ mul_nonneg (hℓ _) dist_nonneg)
      (hle_enn.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hℓ _) dist_nonneg) hsum_η] at hle_enn
  exact ⟨η, hη_mem.1, hη_mem.2.1, hη_mem.2.2, hsum_η, (ENNReal.ofReal_le_ofReal_iff
    (tsum_nonneg fun n ↦ mul_nonneg (hℓ _) dist_nonneg)).1 hle_enn⟩

/-- Potential-descent antitone subsequence extraction: if `γ : ℕ → X` has `ℓ (γ n) → 0` with finite
values `ℓ (γ n) ≠ ⊤` and satisfies a step-by-step potential dissipation inequality
`c * (ℓ (γ n)).toReal * dist (γ n) (γ (n + 1)) ≤ φ (γ n) - φ (γ (n + 1))` (with `0 ≤ c`), then
there exists a subsequence `η` starting at `γ 0` with `range η ⊆ range γ`, `Antitone (ℓ ∘ η)`,
`ℓ (η k) → 0`, no larger weighted step series, and the same step-by-step potential dissipation
inequality at every step `k`. -/
theorem exists_antitone_decay_path_with_descent {ℓ : X → ℝ≥0∞} {γ : ℕ → X}
    (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0)) (hfin : ∀ n, ℓ (γ n) ≠ ⊤)
    {φ : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hdesc : ∀ n, c * (ℓ (γ n)).toReal * dist (γ n) (γ (n + 1)) ≤ φ (γ n) - φ (γ (n + 1))) :
    ∃ η : ℕ → X, η 0 = γ 0 ∧ Antitone (ℓ ∘ η) ∧ Tendsto (ℓ ∘ η) atTop (𝓝 0) ∧
      range η ⊆ range γ ∧
      (∑' k, ℓ (η k) * edist (η k) (η (k + 1))) ≤
        ∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1)) ∧
      (∀ k, c * (ℓ (η k)).toReal * dist (η k) (η (k + 1)) ≤ φ (η k) - φ (η (k + 1))) := by
  obtain ⟨idx, h0, hmono, hanti, hlim', hblock, hsum⟩ := exists_antitone_decay_subseq hlim
  let η : ℕ → X := fun k ↦ γ (idx k)
  refine ⟨η, congrArg γ h0, hanti, hlim', by rintro _ ⟨k, rfl⟩; exact mem_range_self _, hsum,
    fun k ↦ ?_⟩
  have hle_idx : idx k ≤ idx (k + 1) := hmono (Nat.le_succ k)
  calc c * (ℓ (η k)).toReal * dist (η k) (η (k + 1))
      ≤ c * (ℓ (η k)).toReal * ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), dist (γ j) (γ (j + 1)) :=
        mul_le_mul_of_nonneg_left (dist_le_sum_Ico γ hle_idx)
          (mul_nonneg hc ENNReal.toReal_nonneg)
    _ = ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)),
          c * (ℓ (η k)).toReal * dist (γ j) (γ (j + 1)) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)),
          c * (ℓ (γ j)).toReal * dist (γ j) (γ (j + 1)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin j) (hblock k j hj)) hc) dist_nonneg
    _ ≤ ∑ j ∈ Finset.Ico (idx k) (idx (k + 1)), (φ (γ j) - φ (γ (j + 1))) :=
        Finset.sum_le_sum fun j _ ↦ hdesc j
    _ = φ (η k) - φ (η (k + 1)) := sum_Ico_sub_eq (φ := φ ∘ γ) hle_idx

end AntitoneExtraction

end Papers.arxiv_2410_00530

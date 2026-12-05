module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "Fast
   ergodicity of rotations on the circle and stability of one-dimensional non-periodic Sturmian
   ground states", arXiv:2401.15736, https://arxiv.org/abs/2401.15736. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Papers.arxiv_2401_15736.StrictBoundary

import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Translation-Invariant Lattice Hamiltonians, Segment Energy, and Summability

This module formalizes the general translation-invariant 1D lattice-gas Hamiltonian framework of
Section 4 of Głodkowski–Miȩkisz (2024) under standard Lean axioms:

* `AnchoredPattern`: translation-normalized finite patterns on `{0, 1}` wrapping
  `SymbolicDynamics.FullShift.Pattern (Fin 2) ℕ` with `0 ∈ support`, together with
  `pairOnePattern` and `zeroRunPattern`;
* `LatticeHamiltonian`, `segmentEnergy`, and `energyDensity` (`Definition \ref{energy-density}`);
* `IsPerturbation`, `IsStableWrt`, and `IsStable` (`main.tex` lines 224–232);
* `PatternsContaining`, `IsSummable`, equivalence with weighted pattern summability,
  perturbation invariance of summability, and nested-segment collar bounds.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2401_15736

/-! ### 1. Anchored Finite Patterns -/

/-- A translation-normalized finite pattern on `{0, 1}`: wraps canonical
`SymbolicDynamics.FullShift.Pattern (Fin 2) ℕ` with leftmost support coordinate `0 ∈ support`. -/
structure AnchoredPattern where
  /-- Underlying `Mathlib` symbolic pattern on `ℕ`. -/
  toPattern : SymbolicDynamics.FullShift.Pattern (Fin 2) ℕ
  /-- Leftmost coordinate normalization: `0` lies in the finite support. -/
  zero_mem : 0 ∈ toPattern.support

/-- Finite coordinate support of an `AnchoredPattern`. -/
def AnchoredPattern.support (p : AnchoredPattern) : Finset ℕ :=
  p.toPattern.support

/-- Symbol configuration of an `AnchoredPattern` (zero outside `p.support`). -/
def AnchoredPattern.config (p : AnchoredPattern) : ℕ → Fin 2 :=
  p.toPattern.config

/-- Definitional expansion of `AnchoredPattern.support`. -/
theorem AnchoredPattern.support_def (p : AnchoredPattern) :
    p.support = p.toPattern.support := by rfl

/-- Definitional expansion of `AnchoredPattern.config`. -/
theorem AnchoredPattern.config_def (p : AnchoredPattern) :
    p.config = p.toPattern.config := by rfl

/-- `0` always belongs to `p.support`. -/
@[simp]
theorem AnchoredPattern.zero_mem_support (p : AnchoredPattern) : 0 ∈ p.support :=
  p.zero_mem

/-- `p.support` is nonempty. -/
theorem AnchoredPattern.support_nonempty (p : AnchoredPattern) : p.support.Nonempty :=
  ⟨0, p.zero_mem⟩

/-- `1 ≤ p.support.card` for every `AnchoredPattern`. -/
theorem AnchoredPattern.one_le_card_support (p : AnchoredPattern) : 1 ≤ p.support.card :=
  Finset.card_pos.mpr p.support_nonempty

/-- Outside `p.support`, `p.config` takes the default value `0 : Fin 2`. -/
theorem AnchoredPattern.config_eq_zero_of_not_mem (p : AnchoredPattern) {j : ℕ}
    (hj : j ∉ p.support) : p.config j = 0 :=
  p.toPattern.condition j hj

/-- Extensionality for `AnchoredPattern`: two anchored patterns are equal iff they have the same
support and agree on all coordinates in that support. -/
@[ext]
theorem AnchoredPattern.ext {p q : AnchoredPattern} (hsupp : p.support = q.support)
    (hcfg : ∀ j ∈ p.support, p.config j = q.config j) : p = q := by
  rcases p with ⟨⟨cfg1, supp1, cond1⟩, hz1⟩
  rcases q with ⟨⟨cfg2, supp2, cond2⟩, hz2⟩
  change supp1 = supp2 at hsupp
  subst hsupp
  congr 1
  simp only [SymbolicDynamics.FullShift.Pattern.mk.injEq, and_true]
  funext j
  by_cases hj : j ∈ supp1
  · exact hcfg j hj
  · rw [cond1 j hj, cond2 j hj]

/-- Constructor helper for `AnchoredPattern` from `S : Finset ℕ` (`0 ∈ S`) and `v : ℕ → Fin 2`. -/
def AnchoredPattern.ofSupport (S : Finset ℕ) (h0 : 0 ∈ S) (v : ℕ → Fin 2) : AnchoredPattern where
  toPattern :=
    { config := fun j ↦ if j ∈ S then v j else 0
      support := S
      condition := fun _j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj }
  zero_mem := h0

/-- Support of `AnchoredPattern.ofSupport`. -/
@[simp]
theorem AnchoredPattern.support_ofSupport (S : Finset ℕ) (h0 : 0 ∈ S) (v : ℕ → Fin 2) :
    (AnchoredPattern.ofSupport S h0 v).support = S := by rfl

/-- Evaluation of `(AnchoredPattern.ofSupport S h0 v).config`. -/
@[simp]
theorem AnchoredPattern.config_ofSupport (S : Finset ℕ) (h0 : 0 ∈ S) (v : ℕ → Fin 2) (j : ℕ) :
    (AnchoredPattern.ofSupport S h0 v).config j = if j ∈ S then v j else 0 := by rfl

/-- Decidable equality on `AnchoredPattern`. -/
noncomputable instance instDecidableEqAnchoredPattern : DecidableEq AnchoredPattern :=
  Classical.decEq _

/-- Maximum coordinate offset `max p.support` of an `AnchoredPattern`. -/
def AnchoredPattern.maxOffset (p : AnchoredPattern) : ℕ :=
  p.support.max' p.support_nonempty

/-- Definitional expansion of `AnchoredPattern.maxOffset`. -/
theorem AnchoredPattern.maxOffset_def (p : AnchoredPattern) :
    p.maxOffset = p.support.max' p.support_nonempty := by rfl

/-- `p.maxOffset` belongs to `p.support`. -/
theorem AnchoredPattern.maxOffset_mem (p : AnchoredPattern) : p.maxOffset ∈ p.support :=
  Finset.max'_mem p.support p.support_nonempty

/-- Every coordinate in `p.support` is at most `p.maxOffset`. -/
theorem AnchoredPattern.le_maxOffset {p : AnchoredPattern} {j : ℕ} (hj : j ∈ p.support) :
    j ≤ p.maxOffset :=
  Finset.le_max' p.support j hj

/-- `p.maxOffset = p.support.sup id`. -/
theorem AnchoredPattern.maxOffset_eq_sup (p : AnchoredPattern) :
    p.maxOffset = p.support.sup id := by
  apply le_antisymm
  · exact Finset.le_sup (f := id) p.maxOffset_mem
  · exact Finset.sup_le fun j hj ↦ p.le_maxOffset hj

/-- Contiguous bounding length `|p| = p.maxOffset + 1` of an `AnchoredPattern`. -/
def AnchoredPattern.span (p : AnchoredPattern) : ℕ :=
  p.maxOffset + 1

/-- Definitional expansion of `AnchoredPattern.span`. -/
theorem AnchoredPattern.span_def (p : AnchoredPattern) : p.span = p.maxOffset + 1 := by rfl

/-- Finset of all `AnchoredPattern`s with `maxOffset ≤ M`. -/
noncomputable def anchoredPatternsUpTo (M : ℕ) : Finset AnchoredPattern :=
  (((Finset.range (M + 1)).powerset.filter (fun S : Finset ℕ ↦ 0 ∈ S)).attach).biUnion
    fun ⟨S, hS⟩ ↦
      (Fintype.piFinset fun _ : Fin (M + 1) ↦ (Finset.univ : Finset (Fin 2))).image
        fun f ↦ AnchoredPattern.ofSupport S (Finset.mem_filter.mp hS).2
          (fun j ↦ if hj : j < M + 1 then f ⟨j, hj⟩ else 0)

/-- Membership characterization for `anchoredPatternsUpTo M`. -/
@[simp]
theorem mem_anchoredPatternsUpTo {M : ℕ} {p : AnchoredPattern} :
    p ∈ anchoredPatternsUpTo M ↔ p.maxOffset ≤ M := by
  constructor
  · intro hp
    rw [anchoredPatternsUpTo, Finset.mem_biUnion] at hp
    rcases hp with ⟨⟨S, hS⟩, -, hf⟩
    rw [Finset.mem_image] at hf
    rcases hf with ⟨f, -, rfl⟩
    have hsub : S ⊆ Finset.range (M + 1) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    let q := AnchoredPattern.ofSupport S (Finset.mem_filter.mp hS).2
      (fun j ↦ if hj : j < M + 1 then f ⟨j, hj⟩ else 0)
    have hm : q.maxOffset ∈ S := q.maxOffset_mem
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hm))
  · intro hle
    rw [anchoredPatternsUpTo, Finset.mem_biUnion]
    have hsub : p.support ⊆ Finset.range (M + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((p.le_maxOffset hj).trans hle))
    have hmem : p.support ∈ (Finset.range (M + 1)).powerset.filter (fun S ↦ 0 ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, p.zero_mem_support⟩
    refine ⟨⟨p.support, hmem⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ?_⟩
    refine ⟨fun i ↦ p.config i.1, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
    apply AnchoredPattern.ext (by simp)
    intro j hj
    rw [AnchoredPattern.support_ofSupport] at hj
    have hj_lt : j < M + 1 := Finset.mem_range.mp (hsub hj)
    rw [AnchoredPattern.config_ofSupport, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    simp [hj_lt]

/-- `AnchoredPattern` is countable. -/
instance instCountableAnchoredPattern : Countable AnchoredPattern := by
  have huniv : (Set.univ : Set AnchoredPattern) =
      ⋃ M : ℕ, (anchoredPatternsUpTo M : Set AnchoredPattern) := by
    ext p
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, mem_anchoredPatternsUpTo, true_iff]
    exact ⟨p.maxOffset, le_rfl⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun M ↦ (anchoredPatternsUpTo M).countable_toSet

/-! ### 2. Canonical Two-Body `1`-Pair and `0`-Run Patterns -/

/-- Anchored pattern consisting of two `1`'s separated by positive distance `n` (`{0, n}`). -/
def pairOnePattern (n : ℕ) (_hn : 0 < n) : AnchoredPattern :=
  AnchoredPattern.ofSupport {0, n} (by simp) (fun j ↦ if j = 0 ∨ j = n then 1 else 0)

/-- Support of `pairOnePattern n hn`. -/
@[simp]
theorem support_pairOnePattern (n : ℕ) (hn : 0 < n) :
    (pairOnePattern n hn).support = {0, n} := by rfl

/-- Configuration of `pairOnePattern n hn`. -/
@[simp]
theorem config_pairOnePattern (n : ℕ) (hn : 0 < n) (j : ℕ) :
    (pairOnePattern n hn).config j = if j = 0 ∨ j = n then 1 else 0 := by
  simp only [pairOnePattern, AnchoredPattern.config_ofSupport, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> rfl

/-- `maxOffset` of `pairOnePattern n hn` is `n`. -/
@[simp]
theorem maxOffset_pairOnePattern (n : ℕ) (hn : 0 < n) :
    (pairOnePattern n hn).maxOffset = n := by
  apply le_antisymm
  · have hm := (pairOnePattern n hn).maxOffset_mem
    rw [support_pairOnePattern, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h0 | hn_eq <;> omega
  · exact (pairOnePattern n hn).le_maxOffset (by simp)

/-- Support cardinality of `pairOnePattern n hn` is `2`. -/
theorem card_support_pairOnePattern (n : ℕ) (hn : 0 < n) :
    (pairOnePattern n hn).support.card = 2 := by
  rw [support_pairOnePattern, Finset.card_pair hn.ne]

/-- Injectivity of `pairOnePattern` in `n`. -/
theorem pairOnePattern_inj {n₁ n₂ : ℕ} {hn₁ : 0 < n₁} {hn₂ : 0 < n₂} :
    pairOnePattern n₁ hn₁ = pairOnePattern n₂ hn₂ ↔ n₁ = n₂ := by
  constructor
  · intro h
    have hm := congrArg AnchoredPattern.maxOffset h
    simpa using hm
  · rintro rfl; rfl

/-- Cylinder match criterion for `pairOnePattern n hn`. -/
theorem matchesCylinder_pairOnePattern (n : ℕ) (hn : 0 < n) (X : ℤ → Fin 2) (g : ℤ) :
    MatchesCylinder (pairOnePattern n hn).support (pairOnePattern n hn).config X g ↔
      X g = 1 ∧ X (g + (n : ℤ)) = 1 := by
  simp [matchesCylinder_iff]

/-- Anchored pattern consisting of `m > 0` consecutive `0`'s (`Finset.range m`). -/
def zeroRunPattern (m : ℕ) (hm : 0 < m) : AnchoredPattern :=
  AnchoredPattern.ofSupport (Finset.range m) (Finset.mem_range.mpr hm) (fun _ ↦ 0)

/-- Support of `zeroRunPattern m hm`. -/
@[simp]
theorem support_zeroRunPattern (m : ℕ) (hm : 0 < m) :
    (zeroRunPattern m hm).support = Finset.range m := by rfl

/-- Configuration of `zeroRunPattern m hm` is identically `0`. -/
@[simp]
theorem config_zeroRunPattern (m : ℕ) (hm : 0 < m) (j : ℕ) :
    (zeroRunPattern m hm).config j = 0 := by
  simp [zeroRunPattern]

/-- `maxOffset` of `zeroRunPattern m hm` is `m - 1`. -/
@[simp]
theorem maxOffset_zeroRunPattern (m : ℕ) (hm : 0 < m) :
    (zeroRunPattern m hm).maxOffset = m - 1 := by
  apply le_antisymm
  · have hmem := (zeroRunPattern m hm).maxOffset_mem
    rw [support_zeroRunPattern, Finset.mem_range] at hmem
    omega
  · exact (zeroRunPattern m hm).le_maxOffset
      (by rw [support_zeroRunPattern, Finset.mem_range]; omega)

/-- `pairOnePattern` and `zeroRunPattern` are always distinct. -/
theorem pairOnePattern_ne_zeroRunPattern (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : 0 < m) :
    pairOnePattern n hn ≠ zeroRunPattern m hm := by
  intro h
  have h0 := congrFun (congrArg AnchoredPattern.config h) 0
  simp at h0

/-- Cylinder match criterion for `zeroRunPattern m hm`. -/
theorem matchesCylinder_zeroRunPattern (m : ℕ) (hm : 0 < m) (X : ℤ → Fin 2) (g : ℤ) :
    MatchesCylinder (zeroRunPattern m hm).support (zeroRunPattern m hm).config X g ↔
      ∀ j : Fin m, X (g + (j : ℤ)) = 0 := by
  rw [matchesCylinder_iff, support_zeroRunPattern]
  simp only [Finset.mem_range, config_zeroRunPattern]
  exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩

/-! ### 3. Segment Occurrence Counts, Lattice Hamiltonians, and Segment Energy -/

/-- Number of occurrences of an anchored pattern `p` completely contained in the finite segment
`X([a, b])`: counts positions `g ∈ [a, b]` with `g + p.support ⊆ [a, b]` matching `p`. -/
def patternSegmentCount (p : AnchoredPattern) (X : ℤ → Fin 2) (a b : ℤ) : ℕ :=
  ((Finset.Icc a b).filter (fun g : ℤ ↦
    (∀ j ∈ p.support, g + (j : ℤ) ∈ Set.Icc a b) ∧
      MatchesCylinder p.support p.config X g)).card

/-- Definitional expansion of `patternSegmentCount`. -/
theorem patternSegmentCount_def (p : AnchoredPattern) (X : ℤ → Fin 2) (a b : ℤ) :
    patternSegmentCount p X a b =
      ((Finset.Icc a b).filter (fun g : ℤ ↦
        (∀ j ∈ p.support, g + (j : ℤ) ∈ Set.Icc a b) ∧
          MatchesCylinder p.support p.config X g)).card := by rfl

/-- Containment of translated pattern support `g + p.support` in `[a, b]`. -/
theorem AnchoredPattern.support_in_Icc_iff (p : AnchoredPattern) (a b g : ℤ) :
    (∀ j ∈ p.support, g + (j : ℤ) ∈ Set.Icc a b) ↔ a ≤ g ∧ g + (p.maxOffset : ℤ) ≤ b := by
  constructor
  · intro h
    have h0 := h 0 p.zero_mem_support
    have hm := h p.maxOffset p.maxOffset_mem
    exact ⟨by simpa using h0.1, hm.2⟩
  · rintro ⟨hag, hgb⟩ j hj
    have hj_le : (j : ℤ) ≤ (p.maxOffset : ℤ) := by exact_mod_cast p.le_maxOffset hj
    exact ⟨by omega, by omega⟩

/-- Exact identity expressing `patternSegmentCount p X a b` via `cylinderCount`. -/
theorem patternSegmentCount_eq_cylinderCount (p : AnchoredPattern) (X : ℤ → Fin 2) (a b : ℤ) :
    patternSegmentCount p X a b =
      cylinderCount p.support p.config X a ((b + 1 - a - (p.maxOffset : ℤ)).toNat) := by
  rw [patternSegmentCount_def, cylinderCount_def]
  set L : ℕ := (b + 1 - a - (p.maxOffset : ℤ)).toNat
  refine Finset.card_bij (fun g _ ↦ (g - a).toNat) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc, p.support_in_Icc_iff] at hg
    rcases hg with ⟨⟨hag, _⟩, ⟨_, hgb⟩, hmatch⟩
    have hga : a + (((g - a).toNat : ℕ) : ℤ) = g := by omega
    rw [Finset.mem_filter, Finset.mem_range, hga]
    exact ⟨by omega, hmatch⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hg₁ hg₂
    omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨a + (i : ℤ), ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc, p.support_in_Icc_iff]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hi.2⟩

/-- `patternSegmentCount p X a b = 0` when `b < a + p.maxOffset`. -/
theorem patternSegmentCount_eq_zero_of_gt {p : AnchoredPattern} {X : ℤ → Fin 2} {a b : ℤ}
    (h : b < a + (p.maxOffset : ℤ)) : patternSegmentCount p X a b = 0 := by
  rw [patternSegmentCount_eq_cylinderCount,
    show (b + 1 - a - (p.maxOffset : ℤ)).toNat = 0 by omega, cylinderCount_def]
  simp

/-- Upper bound `patternSegmentCount p X a b ≤ (b + 1 - a).toNat`. -/
theorem patternSegmentCount_le (p : AnchoredPattern) (X : ℤ → Fin 2) (a b : ℤ) :
    patternSegmentCount p X a b ≤ (b + 1 - a).toNat := by
  rw [patternSegmentCount_eq_cylinderCount, cylinderCount_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)

/-- Shift invariance of `patternSegmentCount`. -/
@[simp]
theorem patternSegmentCount_shift (p : AnchoredPattern) (X : ℤ → Fin 2) (s a b : ℤ) :
    patternSegmentCount p (fun i ↦ X (i + s)) a b =
      patternSegmentCount p X (a + s) (b + s) := by
  rw [patternSegmentCount_eq_cylinderCount, patternSegmentCount_eq_cylinderCount,
    cylinderCount_shift]
  congr 1; omega

/-- A translation-invariant one-dimensional lattice-gas Hamiltonian, assigning an interaction
energy `potential p : ℝ` (`Φ(p)`) to each anchored finite pattern `p : AnchoredPattern`. -/
@[ext]
structure LatticeHamiltonian where
  /-- Interaction energy `Φ(p)` of anchored pattern `p`. -/
  potential : AnchoredPattern → ℝ

/-- Joint energy `H(X([a, b]))` of all anchored pattern occurrences completely contained in the
finite segment `X([a, b])`. -/
noncomputable def segmentEnergy (H : LatticeHamiltonian) (X : ℤ → Fin 2) (a b : ℤ) : ℝ :=
  if a ≤ b then
    ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
      (patternSegmentCount p X a b : ℝ) * H.potential p
  else 0

/-- Definitional expansion of `segmentEnergy`. -/
theorem segmentEnergy_def (H : LatticeHamiltonian) (X : ℤ → Fin 2) (a b : ℤ) :
    segmentEnergy H X a b =
      if a ≤ b then
        ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
          (patternSegmentCount p X a b : ℝ) * H.potential p
      else 0 := by rfl

/-- Unconditional `tsum` representation of `segmentEnergy` over all `AnchoredPattern`s. -/
theorem segmentEnergy_eq_tsum (H : LatticeHamiltonian) (X : ℤ → Fin 2) (a b : ℤ) :
    segmentEnergy H X a b =
      ∑' p : AnchoredPattern, (patternSegmentCount p X a b : ℝ) * H.potential p := by
  rw [segmentEnergy_def]
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, tsum_eq_sum]
    intro p hp
    rw [mem_anchoredPatternsUpTo, not_le] at hp
    rw [patternSegmentCount_eq_zero_of_gt (by omega), Nat.cast_zero, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hz : ∀ p : AnchoredPattern, (patternSegmentCount p X a b : ℝ) * H.potential p = 0 :=
      fun p ↦ by rw [patternSegmentCount_eq_zero_of_gt (by omega), Nat.cast_zero, zero_mul]
    simp [hz]

/-- Sum representation of `segmentEnergy` difference over any `Finset` supporting `H₁ - H₂`. -/
theorem segmentEnergy_sub_eq_sum {H₁ H₂ : LatticeHamiltonian} {P : Finset AnchoredPattern}
    (hP : ∀ q ∉ P, H₁.potential q = H₂.potential q) (X : ℤ → Fin 2) (a b : ℤ) :
    segmentEnergy H₁ X a b - segmentEnergy H₂ X a b =
      ∑ p ∈ P, (patternSegmentCount p X a b : ℝ) * (H₁.potential p - H₂.potential p) := by
  by_cases hab : a ≤ b
  · rw [segmentEnergy_def, segmentEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h,
      ite_eq_left_iff.mpr fun h ↦ absurd hab h, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    let U := anchoredPatternsUpTo (b - a).toNat ∪ P
    have h1 : ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
        (patternSegmentCount p X a b : ℝ) * (H₁.potential p - H₂.potential p) =
        ∑ p ∈ U, (patternSegmentCount p X a b : ℝ) * (H₁.potential p - H₂.potential p) :=
      Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by
        rw [mem_anchoredPatternsUpTo, not_le] at hp
        rw [patternSegmentCount_eq_zero_of_gt (by omega), Nat.cast_zero, zero_mul]
    have h2 : ∑ p ∈ P,
        (patternSegmentCount p X a b : ℝ) * (H₁.potential p - H₂.potential p) =
        ∑ p ∈ U, (patternSegmentCount p X a b : ℝ) * (H₁.potential p - H₂.potential p) :=
      Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ by
        rw [hP p hp, sub_self, mul_zero]
    rw [h1, h2]
  · rw [segmentEnergy_def, segmentEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      ite_eq_right_iff.mpr fun h ↦ absurd h hab, sub_self]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [patternSegmentCount_eq_zero_of_gt (by omega), Nat.cast_zero, zero_mul]

/-- Shift invariance of `segmentEnergy`. -/
@[simp]
theorem segmentEnergy_shift (H : LatticeHamiltonian) (X : ℤ → Fin 2) (s a b : ℤ) :
    segmentEnergy H (fun i ↦ X (i + s)) a b = segmentEnergy H X (a + s) (b + s) := by
  rw [segmentEnergy_def, segmentEnergy_def]
  have hiff : a ≤ b ↔ a + s ≤ b + s := by omega
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hab) h,
      show (b + s - (a + s)).toNat = (b - a).toNat by omega]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [patternSegmentCount_shift]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hab]

/-! ### 4. Energy Density, Perturbations, and Ground-State Stability -/

/-- Asymptotic energy density `ρ_H(X) = liminf_{k → ∞} H(X([-k, k])) / (2k + 1)`. -/
noncomputable def energyDensity (H : LatticeHamiltonian) (X : ℤ → Fin 2) : ℝ :=
  Filter.liminf (fun k : ℕ ↦ segmentEnergy H X (-(k : ℤ)) (k : ℤ) / (2 * (k : ℝ) + 1)) atTop

/-- Definitional expansion of `energyDensity`. -/
theorem energyDensity_def (H : LatticeHamiltonian) (X : ℤ → Fin 2) :
    energyDensity H X =
      Filter.liminf (fun k : ℕ ↦ segmentEnergy H X (-(k : ℤ)) (k : ℤ) / (2 * (k : ℝ) + 1))
        atTop := by rfl

/-- `Htilde` is a `(λ, P)`-perturbation of `H` if `λ > 0`, `|Φ(p) - Φ̃(p)| < λ` for all `p ∈ P`,
and `Φ(q) = Φ̃(q)` for all `q ∉ P`. -/
def IsPerturbation (H Htilde : LatticeHamiltonian) (lam : ℝ)
    (P : Finset AnchoredPattern) : Prop :=
  0 < lam ∧ (∀ p ∈ P, |H.potential p - Htilde.potential p| < lam) ∧
    (∀ q ∉ P, H.potential q = Htilde.potential q)

/-- Definitional expansion of `IsPerturbation`. -/
theorem isPerturbation_def (H Htilde : LatticeHamiltonian) (lam : ℝ)
    (P : Finset AnchoredPattern) :
    IsPerturbation H Htilde lam P =
      (0 < lam ∧ (∀ p ∈ P, |H.potential p - Htilde.potential p| < lam) ∧
        (∀ q ∉ P, H.potential q = Htilde.potential q)) := by rfl

/-- Quantified characterization of `IsPerturbation`. -/
@[simp]
theorem isPerturbation_iff {H Htilde : LatticeHamiltonian} {lam : ℝ}
    {P : Finset AnchoredPattern} :
    IsPerturbation H Htilde lam P ↔
      0 < lam ∧ (∀ p ∈ P, |H.potential p - Htilde.potential p| < lam) ∧
        (∀ q ∉ P, H.potential q = Htilde.potential q) := Iff.rfl

/-- Stability of a configuration `X` for `H` with respect to a comparison class `W ⊆ {0, 1}^ℤ`
against finite-range perturbations. -/
def IsStableWrt (H : LatticeHamiltonian) (X : ℤ → Fin 2) (W : Set (ℤ → Fin 2)) : Prop :=
  ∀ P : Finset AnchoredPattern, ∃ lam > (0 : ℝ), ∀ Htilde : LatticeHamiltonian,
    IsPerturbation H Htilde lam P → ∀ Y ∈ W, energyDensity Htilde X ≤ energyDensity Htilde Y

/-- Definitional expansion of `IsStableWrt`. -/
theorem isStableWrt_def (H : LatticeHamiltonian) (X : ℤ → Fin 2) (W : Set (ℤ → Fin 2)) :
    IsStableWrt H X W =
      (∀ P : Finset AnchoredPattern, ∃ lam > (0 : ℝ), ∀ Htilde : LatticeHamiltonian,
        IsPerturbation H Htilde lam P →
          ∀ Y ∈ W, energyDensity Htilde X ≤ energyDensity Htilde Y) := by rfl

/-- Monotonicity of `IsStableWrt` in the comparison set `W' ⊆ W`. -/
theorem IsStableWrt.mono {H : LatticeHamiltonian} {X : ℤ → Fin 2} {W W' : Set (ℤ → Fin 2)}
    (h : IsStableWrt H X W) (hsub : W' ⊆ W) : IsStableWrt H X W' :=
  fun P ↦ let ⟨lam, hlam, hstab⟩ := h P
    ⟨lam, hlam, fun Htilde hpert Y hY ↦ hstab Htilde hpert Y (hsub hY)⟩

/-- Full ground-state stability against small perturbations with respect to the entire space
`{0, 1}^ℤ`. -/
def IsStable (H : LatticeHamiltonian) (X : ℤ → Fin 2) : Prop :=
  IsStableWrt H X Set.univ

/-- Definitional expansion of `IsStable`. -/
theorem isStable_def (H : LatticeHamiltonian) (X : ℤ → Fin 2) :
    IsStable H X = IsStableWrt H X Set.univ := by rfl

/-! ### 5. Summable Hamiltonians and Nested-Segment Collar Bounds -/

/-- Set `P_i` of positioned finite patterns `(g, p) : ℤ × AnchoredPattern` whose translated
support `g + p.support` contains coordinate `i : ℤ`. -/
def PatternsContaining (i : ℤ) : Set (ℤ × AnchoredPattern) :=
  {gp : ℤ × AnchoredPattern | ∃ j ∈ gp.2.support, gp.1 + (j : ℤ) = i}

/-- Definitional expansion of `PatternsContaining`. -/
theorem patternsContaining_def (i : ℤ) :
    PatternsContaining i =
      {gp : ℤ × AnchoredPattern | ∃ j ∈ gp.2.support, gp.1 + (j : ℤ) = i} := by rfl

/-- A `LatticeHamiltonian` is summable if there exists `M > 0` such that at every site `i : ℤ`,
`|Φ(p)|` is summable over `PatternsContaining i` with sum `< M`. -/
def IsSummable (H : LatticeHamiltonian) : Prop :=
  ∃ M > (0 : ℝ), ∀ i : ℤ,
    Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
      (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M

/-- Definitional expansion of `IsSummable`. -/
theorem isSummable_def (H : LatticeHamiltonian) :
    IsSummable H =
      (∃ M > (0 : ℝ), ∀ i : ℤ,
        Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
          (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M) := by rfl

private lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s'.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

/-- Characterization of `IsSummable H` via summability of `p.support.card * |H.potential p|`. -/
theorem isSummable_iff_summable_card_mul (H : LatticeHamiltonian) :
    IsSummable H ↔
      Summable (fun p : AnchoredPattern ↦ (p.support.card : ℝ) * |H.potential p|) := by
  classical
  constructor
  · rintro ⟨M, _, hM⟩
    refine summable_of_sum_le (c := M)
      (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) fun P ↦ ?_
    let mkGP (p : AnchoredPattern) (j : {x : ℕ // x ∈ p.support}) : PatternsContaining 0 :=
      ⟨(-(j.1 : ℤ), p), ⟨j.1, j.2, by omega⟩⟩
    let F : Finset (PatternsContaining 0) :=
      P.biUnion fun p ↦ p.support.attach.image (mkGP p)
    have hdisj : (P : Set AnchoredPattern).PairwiseDisjoint
        (fun p ↦ p.support.attach.image (mkGP p)) := by
      intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rcases Finset.mem_image.mp hx₁ with ⟨j₁, -, hj₁⟩
      rcases Finset.mem_image.mp hx₂ with ⟨j₂, -, hj₂⟩
      have h1 : x.1.2 = p₁ := congrArg (fun y : PatternsContaining 0 ↦ y.1.2) hj₁.symm
      have h2 : x.1.2 = p₂ := congrArg (fun y : PatternsContaining 0 ↦ y.1.2) hj₂.symm
      exact h1.symm.trans h2
    have hsum_eq : ∑ gp ∈ F, |H.potential gp.1.2| =
        ∑ p ∈ P, (p.support.card : ℝ) * |H.potential p| := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hinj : Function.Injective (mkGP p) := fun j₁ j₂ h ↦ by
        have hfst : -(j₁.1 : ℤ) = -(j₂.1 : ℤ) :=
          congrArg (fun y : PatternsContaining 0 ↦ y.1.1) h
        exact Subtype.ext (by omega)
      rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
      simp [mkGP, Finset.sum_const, nsmul_eq_mul]
    rw [← hsum_eq]
    exact ((hM 0).1.sum_le_tsum F fun _ _ ↦ abs_nonneg _).trans (hM 0).2.le
  · intro hsum
    let S := ∑' p : AnchoredPattern, (p.support.card : ℝ) * |H.potential p|
    have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hfin_le (i : ℤ) (F : Finset (PatternsContaining i)) :
        ∑ gp ∈ F, |H.potential gp.1.2| ≤ S := by
      let P : Finset AnchoredPattern := F.image (fun gp ↦ gp.1.2)
      have hpart : F ⊆ P.biUnion (fun p ↦ F.filter (fun gp ↦ gp.1.2 = p)) := fun gp hgp ↦
        Finset.mem_biUnion.mpr ⟨gp.1.2, Finset.mem_image_of_mem _ hgp,
          Finset.mem_filter.mpr ⟨hgp, rfl⟩⟩
      have hcard_le (p : AnchoredPattern) :
          (F.filter (fun gp ↦ gp.1.2 = p)).card ≤ p.support.card := by
        let toSupp (gp : PatternsContaining i) : ℕ := (i - gp.1.1).toNat
        have hmaps : ∀ gp ∈ F.filter (fun gp ↦ gp.1.2 = p), toSupp gp ∈ p.support := by
          intro gp hgp
          have hp_eq := (Finset.mem_filter.mp hgp).2
          rcases gp.2 with ⟨j, hj, hij⟩
          have hjeq : toSupp gp = j := by dsimp [toSupp]; omega
          rw [hjeq, ← hp_eq]; exact hj
        refine Finset.card_le_card_of_injOn toSupp hmaps fun x hx y hy hxy ↦ ?_
        have hx_p := (Finset.mem_filter.mp hx).2
        have hy_p := (Finset.mem_filter.mp hy).2
        rcases x with ⟨⟨gx, px⟩, ⟨jx, _, hjx⟩⟩
        rcases y with ⟨⟨gy, py⟩, ⟨jy, _, hjy⟩⟩
        dsimp [toSupp] at hx_p hy_p hxy
        subst hx_p; subst hy_p
        apply Subtype.ext; simp only [Prod.mk.injEq, and_true]; omega
      calc ∑ gp ∈ F, |H.potential gp.1.2|
          ≤ ∑ p ∈ P, ∑ gp ∈ F.filter (fun gp ↦ gp.1.2 = p), |H.potential gp.1.2| :=
            (Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ abs_nonneg _).trans
              (finset_sum_biUnion_le_of_nonneg P _ fun _ ↦ abs_nonneg _)
        _ ≤ ∑ p ∈ P, (p.support.card : ℝ) * |H.potential p| := Finset.sum_le_sum fun p _ ↦ by
            have heq : ∑ gp ∈ F.filter (fun gp ↦ gp.1.2 = p), |H.potential gp.1.2| =
                ((F.filter (fun gp ↦ gp.1.2 = p)).card : ℝ) * |H.potential p| := by
              rw [Finset.sum_congr rfl fun gp hgp ↦ by rw [(Finset.mem_filter.mp hgp).2],
                Finset.sum_const, nsmul_eq_mul]
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le p) (abs_nonneg _)
        _ ≤ S := hsum.sum_le_tsum P fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    refine ⟨S + 1, by linarith, fun i ↦ ?_⟩
    have hsi : Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) :=
      summable_of_sum_le (fun _ ↦ abs_nonneg _) (hfin_le i)
    exact ⟨hsi, lt_of_le_of_lt (hsi.tsum_le_of_sum_le (hfin_le i)) (by linarith)⟩

/-- If `IsSummable H`, then `|H.potential p|` itself is summable over `AnchoredPattern`. -/
theorem IsSummable.summable_abs_potential {H : LatticeHamiltonian} (hH : IsSummable H) :
    Summable (fun p : AnchoredPattern ↦ |H.potential p|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
    ((isSummable_iff_summable_card_mul H).mp hH)
  have h1 : (1 : ℝ) ≤ p.support.card := by exact_mod_cast p.one_le_card_support
  nlinarith [abs_nonneg (H.potential p)]

/-- Summability is preserved under any `(λ, P)`-perturbation. -/
theorem IsSummable.of_isPerturbation {H Htilde : LatticeHamiltonian} {lam : ℝ}
    {P : Finset AnchoredPattern} (hH : IsSummable H) (hp : IsPerturbation H Htilde lam P) :
    IsSummable Htilde := by
  rw [isSummable_iff_summable_card_mul] at hH ⊢
  refine Summable.of_norm_bounded_eventually (g := fun p : AnchoredPattern ↦
      (p.support.card : ℝ) * |H.potential p|) hH ?_
  rw [Filter.eventually_cofinite]
  refine P.finite_toSet.subset fun p hp_ne ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hp_ne
  by_contra hnot
  apply hp_ne
  rw [← hp.2.2 p hnot, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))]

private lemma sum_patternsContaining_le {H : LatticeHamiltonian} {M : ℝ}
    (hM : ∀ i : ℤ, Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
      (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M)
    (i : ℤ) (F : Finset (ℤ × AnchoredPattern))
    (hF : ∀ gp ∈ F, gp ∈ PatternsContaining i) :
    ∑ gp ∈ F, |H.potential gp.2| ≤ M := by
  classical
  let mkSub (x : {gp : ℤ × AnchoredPattern // gp ∈ F}) : PatternsContaining i :=
    ⟨x.1, hF x.1 x.2⟩
  let F' : Finset (PatternsContaining i) := F.attach.image mkSub
  have heq : ∑ gp ∈ F, |H.potential gp.2| = ∑ y ∈ F', |H.potential y.1.2| := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))]
    exact (Finset.sum_attach F fun gp ↦ |H.potential gp.2|).symm
  rw [heq]
  exact ((hM i).1.sum_le_tsum F' (fun _ _ ↦ abs_nonneg _)).trans (hM i).2.le

/-- Segment energy growth bound: `|segmentEnergy H X a b| ≤ (b + 1 - a) * M` for `a ≤ b`. -/
theorem abs_segmentEnergy_le {H : LatticeHamiltonian} {M : ℝ}
    (hM : ∀ i : ℤ, Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
      (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M)
    (X : ℤ → Fin 2) {a b : ℤ} (hab : a ≤ b) :
    |segmentEnergy H X a b| ≤ ((b + 1 - a : ℤ) : ℝ) * M := by
  rw [segmentEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h]
  have hsum_le : ∑ p ∈ anchoredPatternsUpTo (b - a).toNat, |H.potential p| ≤ M := by
    let F : Finset (ℤ × AnchoredPattern) :=
      (anchoredPatternsUpTo (b - a).toNat).image (fun p ↦ ((0 : ℤ), p))
    have hF : ∑ p ∈ anchoredPatternsUpTo (b - a).toNat, |H.potential p| =
        ∑ gp ∈ F, |H.potential gp.2| := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    rw [hF]
    exact sum_patternsContaining_le hM 0 F fun gp hgp ↦ by
      rcases Finset.mem_image.mp hgp with ⟨p, _, rfl⟩
      exact ⟨0, p.zero_mem_support, by simp⟩
  calc |∑ p ∈ anchoredPatternsUpTo (b - a).toNat, (patternSegmentCount p X a b : ℝ) * H.potential p|
      ≤ ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
          |(patternSegmentCount p X a b : ℝ) * H.potential p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
          ((b + 1 - a : ℤ) : ℝ) * |H.potential p| := Finset.sum_le_sum fun p _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hcnt := patternSegmentCount_le p X a b
        have hcast : (patternSegmentCount p X a b : ℝ) ≤ ((b + 1 - a : ℤ) : ℝ) := by
          have : ((patternSegmentCount p X a b : ℕ) : ℤ) ≤ b + 1 - a := by omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hcast (abs_nonneg _)
    _ = ((b + 1 - a : ℤ) : ℝ) * ∑ p ∈ anchoredPatternsUpTo (b - a).toNat, |H.potential p| := by
        rw [← Finset.mul_sum]
    _ ≤ ((b + 1 - a : ℤ) : ℝ) * M :=
        mul_le_mul_of_nonneg_left hsum_le (by exact_mod_cast (by omega : (0 : ℤ) ≤ b + 1 - a))

/-- Collar bound on nested segments `[a₁, b₁] ⊆ [a₂, b₂]`: patterns in `[a₂, b₂]` not contained in
`[a₁, b₁]` must intersect the boundary collar `[a₂, a₁ - 1] ∪ [b₁ + 1, b₂]`. -/
theorem abs_segmentEnergy_sub_nested_le {H : LatticeHamiltonian} {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i : ℤ, Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
      (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M)
    (X : ℤ → Fin 2) {a₁ b₁ a₂ b₂ : ℤ}
    (ha : a₂ ≤ a₁) (hab : a₁ ≤ b₁) (hb : b₁ ≤ b₂) :
    |segmentEnergy H X a₂ b₂ - segmentEnergy H X a₁ b₁| ≤
      (((a₁ - a₂) + (b₂ - b₁) : ℤ) : ℝ) * M := by
  classical
  have hab₂ : a₂ ≤ b₂ := ha.trans (hab.trans hb)
  let P₂ := anchoredPatternsUpTo (b₂ - a₂).toNat
  have hexp (a b : ℤ) (h : a ≤ b) (hsub : anchoredPatternsUpTo (b - a).toNat ⊆ P₂) :
      segmentEnergy H X a b =
        ∑ gp ∈ (Finset.Icc a b ×ˢ P₂).filter (fun gp : ℤ × AnchoredPattern ↦
          (∀ j ∈ gp.2.support, gp.1 + (j : ℤ) ∈ Set.Icc a b) ∧
            MatchesCylinder gp.2.support gp.2.config X gp.1), H.potential gp.2 := by
    rw [segmentEnergy_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
    have hext : ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
        (patternSegmentCount p X a b : ℝ) * H.potential p =
        ∑ p ∈ P₂, (patternSegmentCount p X a b : ℝ) * H.potential p :=
      Finset.sum_subset hsub fun p _ hp ↦ by
        rw [mem_anchoredPatternsUpTo, not_le] at hp
        rw [patternSegmentCount_eq_zero_of_gt (by omega), Nat.cast_zero, zero_mul]
    rw [hext, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [patternSegmentCount_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> simp
  have hsub₁₂ : anchoredPatternsUpTo (b₁ - a₁).toNat ⊆ P₂ := fun p hp ↦ by
    rw [mem_anchoredPatternsUpTo] at hp ⊢; omega
  rw [hexp a₂ b₂ hab₂ Finset.Subset.rfl, hexp a₁ b₁ hab hsub₁₂]
  set S₂ := (Finset.Icc a₂ b₂ ×ˢ P₂).filter (fun gp : ℤ × AnchoredPattern ↦
    (∀ j ∈ gp.2.support, gp.1 + (j : ℤ) ∈ Set.Icc a₂ b₂) ∧
      MatchesCylinder gp.2.support gp.2.config X gp.1)
  set S₁ := (Finset.Icc a₁ b₁ ×ˢ P₂).filter (fun gp : ℤ × AnchoredPattern ↦
    (∀ j ∈ gp.2.support, gp.1 + (j : ℤ) ∈ Set.Icc a₁ b₁) ∧
      MatchesCylinder gp.2.support gp.2.config X gp.1)
  have hS_sub : S₁ ⊆ S₂ := fun gp hgp ↦ by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hgp ⊢
    exact ⟨⟨⟨ha.trans hgp.1.1.1, hgp.1.1.2.trans hb⟩, hgp.1.2⟩,
      fun j hj ↦ ⟨ha.trans (hgp.2.1 j hj).1, (hgp.2.1 j hj).2.trans hb⟩, hgp.2.2⟩
  rw [← Finset.sum_sdiff hS_sub, add_sub_cancel_right]
  let collar : Finset ℤ := Finset.Icc a₂ (a₁ - 1) ∪ Finset.Icc (b₁ + 1) b₂
  have hcollar_cover : ∀ gp ∈ S₂ \ S₁, ∃ i ∈ collar, gp ∈ PatternsContaining i := by
    intro gp hgp
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product] at hgp
    rcases hgp with ⟨⟨⟨_, hpP₂⟩, hg_supp₂, hmatch⟩, hnot₁⟩
    rw [gp.2.support_in_Icc_iff] at hg_supp₂
    by_cases hleft : gp.1 < a₁
    · refine ⟨gp.1, Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hg_supp₂.1, by omega⟩), ?_⟩
      exact ⟨0, gp.2.zero_mem_support, by simp⟩
    · have hright : b₁ < gp.1 + (gp.2.maxOffset : ℤ) := by
        by_contra hle
        apply hnot₁
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, gp.2.support_in_Icc_iff]
        exact ⟨⟨⟨by omega, by omega⟩, hpP₂⟩, ⟨by omega, by omega⟩, hmatch⟩
      refine ⟨gp.1 + (gp.2.maxOffset : ℤ),
        Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hg_supp₂.2⟩), ?_⟩
      exact ⟨gp.2.maxOffset, gp.2.maxOffset_mem, rfl⟩
  have hcollar_card : (collar.card : ℝ) ≤ ((a₁ - a₂ + (b₂ - b₁) : ℤ) : ℝ) := by
    have hdisj : Disjoint (Finset.Icc a₂ (a₁ - 1)) (Finset.Icc (b₁ + 1) b₂) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]
    have hc : (((a₁ - 1 + 1 - a₂).toNat + (b₂ + 1 - (b₁ + 1)).toNat : ℕ) : ℤ) =
        (a₁ - a₂) + (b₂ - b₁) := by omega
    exact_mod_cast hc.le
  calc |∑ gp ∈ S₂ \ S₁, H.potential gp.2|
      ≤ ∑ gp ∈ S₂ \ S₁, |H.potential gp.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ collar, ∑ gp ∈ (S₂ \ S₁).filter (fun gp ↦ gp ∈ PatternsContaining i),
          |H.potential gp.2| := by
        have hsub : S₂ \ S₁ ⊆
            collar.biUnion (fun i ↦ (S₂ \ S₁).filter (fun gp ↦ gp ∈ PatternsContaining i)) :=
          fun gp hgp ↦ by
            obtain ⟨i, hi, hmem⟩ := hcollar_cover gp hgp
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hgp, hmem⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
          (finset_sum_biUnion_le_of_nonneg collar _ fun _ ↦ abs_nonneg _)
    _ ≤ ∑ _i ∈ collar, M := Finset.sum_le_sum fun i _ ↦
        sum_patternsContaining_le hM i _ (fun _ h ↦ (Finset.mem_filter.mp h).2)
    _ = (collar.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((a₁ - a₂) + (b₂ - b₁) : ℤ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right hcollar_card hM_pos.le

end Papers.arxiv_2401_15736

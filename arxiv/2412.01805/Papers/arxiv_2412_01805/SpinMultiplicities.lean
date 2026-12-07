module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.SatoTate
public import Papers.arxiv_2412_01805.ConfigurationPoset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin Validity, Ballot Multiplicities, and Highest-Weight Configuration

Formalization of configuration spin-validity, ballot-number multiplicities, the highest-weight
configuration `i_0`, and the stability-shift poset construction from Sections 3.1–3.2 of
Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Spin validity and multiplicities**: `OrbitalConfig.unpairedCount`,
   `OrbitalConfig.IsSpinValid`, `spinMultiplicity` via `TauCeti.SU2.ballotMultiplicity` matching
   `C(N_u, (N_u - 2S)/2) - C(N_u, (N_u - 2S)/2 - 1)`, and `SpinConfigState`.
2. **Highest-weight configuration**: `highestWeightConfig` (`w-spin-v5quantum.tex:349`), its
   uniqueness (`spinMultiplicity = 1`), and its poset minimality (`highestWeightConfig_le`).
3. **Stability lower-configuration family**: `exists_spinValid_lt_of_unpairedCount_gt` constructs
   `r` distinct spin-valid configurations strictly below any `c` with `twoS < c.unpairedCount`,
   underpinning the stability multiplicity-one theorem for valid lineups.
4. **Non-vacuity witnesses**: `spinMultiplicity 3` equals `4` for `(1,1,2,2,3,4,5,6,7)` in
   `N = 9, S = 3/2` (`spinMultiplicity_cfg9_112234567`; spin-validity of the `S = 0` and `S = 3/2`
   discrepancy configurations is verified in `fig4_singlet_hasse_witness` and
   `fig3_generic_hasse_witness` in `ConfigExamples.lean`).

## Main declarations

* `Papers.arxiv_2412_01805.OrbitalConfig.unpairedCount`,
  `Papers.arxiv_2412_01805.OrbitalConfig.IsSpinValid`,
  `Papers.arxiv_2412_01805.spinMultiplicity`,
  `Papers.arxiv_2412_01805.SpinConfigState`.
* `Papers.arxiv_2412_01805.spinMultiplicity_eq_choose_sub`: exact binomial-difference formula.
* `Papers.arxiv_2412_01805.highestWeightConfig`,
  `Papers.arxiv_2412_01805.highestWeightConfig_le`: highest-weight orbital configuration and
  poset minimality.
* `Papers.arxiv_2412_01805.exists_spinValid_lt_of_unpairedCount_gt`: `r` distinct spin-valid
  predecessors below any `c` with `twoS < c.unpairedCount`.
* `Papers.arxiv_2412_01805.spinMultiplicity_cfg9_112234567`: `N = 9, S = 3/2` multiplicity `4`
  witness (`w-spin-v5quantum.tex:400`).

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 3.1
  (`w-spin-v5quantum.tex:349,362`, stability conditions Eqs. (26)–(28)) and
  Section 3.2 (multiplicity formula `m_i`, `N = 9, S = 3/2` witness, stability `m_i = 1` claim).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean` for line 358 (`sumOrder`).
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

section SpinMultiplicity

/-- Number `N_u` of singly occupied (unpaired) spatial orbitals in an `OrbitalConfig`. -/
@[expose] def OrbitalConfig.unpairedCount {N d : ℕ} (c : OrbitalConfig N d) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ c.occ i = 1).card

/-- Definitional expansion of `OrbitalConfig.unpairedCount`. -/
theorem OrbitalConfig.unpairedCount_def {N d : ℕ} (c : OrbitalConfig N d) :
    c.unpairedCount = (Finset.univ.filter fun i : Fin d ↦ c.occ i = 1).card := rfl

/-- Orbital swapping preserves the number of singly occupied orbitals. -/
@[simp]
theorem OrbitalConfig.swapOcc_unpairedCount {N d : ℕ} (c : OrbitalConfig N d) (i j : Fin d) :
    (c.swapOcc i j).unpairedCount = c.unpairedCount := by
  rw [OrbitalConfig.unpairedCount_def, OrbitalConfig.unpairedCount_def]
  exact Finset.card_bij (fun k _ ↦ Equiv.swap i j k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [OrbitalConfig.swapOcc_occ] using (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
    (fun k hk ↦ ⟨Equiv.swap i j k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [OrbitalConfig.swapOcc_occ] using (Finset.mem_filter.mp hk).2⟩, by simp⟩)

/-- Particle decomposition `N_u + 2 * N_2 = N` into singly and doubly occupied orbitals. -/
theorem OrbitalConfig.occ_decomposition {N d : ℕ} (c : OrbitalConfig N d) :
    c.unpairedCount + 2 * (Finset.univ.filter fun i : Fin d ↦ c.occ i = 2).card = N := by
  let S₁ := Finset.univ.filter fun i : Fin d ↦ c.occ i = 1
  let S₂ := Finset.univ.filter fun i : Fin d ↦ c.occ i = 2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hzero : ∑ i ∈ Finset.univ \ (S₁ ∪ S₂), c.occ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, not_or, S₁, S₂] at hi
      have hle := c.occ_le_two i
      omega
  have h1 : ∑ i ∈ S₁, c.occ i = S₁.card := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have h2 : ∑ i ∈ S₂, c.occ i = 2 * S₂.card := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hN := c.sum_occ
  rw [← Finset.sum_sdiff (Finset.subset_univ (S₁ ∪ S₂)), hzero, zero_add,
    Finset.sum_union hdisj, h1, h2] at hN
  simpa [OrbitalConfig.unpairedCount_def, S₁, S₂] using hN

/-- Unpaired orbital count never exceeds total fermion number `N`. -/
theorem OrbitalConfig.unpairedCount_le {N d : ℕ} (c : OrbitalConfig N d) :
    c.unpairedCount ≤ N := by
  have := c.occ_decomposition
  omega

/-- Parity compatibility between `c.unpairedCount` and `N`. -/
theorem OrbitalConfig.even_sub_unpairedCount {N d : ℕ} (c : OrbitalConfig N d) :
    Even (N - c.unpairedCount) := by
  have h := c.occ_decomposition
  exact ⟨(Finset.univ.filter fun i : Fin d ↦ c.occ i = 2).card, by omega⟩

/-- Spin-sector validity of a configuration for doubled total spin `twoS = 2S`:
`2S ≤ N_u` and `N_u - 2S` is even. -/
@[expose] def OrbitalConfig.IsSpinValid {N d : ℕ} (twoS : ℕ) (c : OrbitalConfig N d) : Prop :=
  twoS ≤ c.unpairedCount ∧ Even (c.unpairedCount - twoS)

/-- Definitional expansion of `OrbitalConfig.IsSpinValid`. -/
theorem OrbitalConfig.isSpinValid_def {N d : ℕ} (twoS : ℕ) (c : OrbitalConfig N d) :
    c.IsSpinValid twoS ↔ twoS ≤ c.unpairedCount ∧ Even (c.unpairedCount - twoS) := by
  show c.IsSpinValid twoS ↔ _
  rw [OrbitalConfig.IsSpinValid]

instance instDecidablePredIsSpinValid (N d twoS : ℕ) :
    DecidablePred (@OrbitalConfig.IsSpinValid N d twoS) := fun c ↦
  decidable_of_iff (twoS ≤ c.unpairedCount ∧ (c.unpairedCount - twoS) % 2 = 0)
    (by simp [OrbitalConfig.isSpinValid_def, Nat.even_iff])

/-- Spin-sector multiplicity `m_i` of configuration `c` for doubled spin `twoS = 2S`,
defined via `TauCeti.SU2.ballotMultiplicity`. -/
def spinMultiplicity {N d : ℕ} (twoS : ℕ) (c : OrbitalConfig N d) : ℕ :=
  if c.IsSpinValid twoS then
    TauCeti.SU2.ballotMultiplicity c.unpairedCount ((c.unpairedCount - twoS) / 2)
  else 0

/-- Definitional expansion of `spinMultiplicity`. -/
theorem spinMultiplicity_def {N d : ℕ} (twoS : ℕ) (c : OrbitalConfig N d) :
    spinMultiplicity twoS c = if c.IsSpinValid twoS then
      TauCeti.SU2.ballotMultiplicity c.unpairedCount ((c.unpairedCount - twoS) / 2)
    else 0 := by
  show spinMultiplicity twoS c = _
  rw [spinMultiplicity]

/-- Positivity of `spinMultiplicity` characterizes `OrbitalConfig.IsSpinValid`. -/
theorem spinMultiplicity_pos_iff {N d : ℕ} (twoS : ℕ) (c : OrbitalConfig N d) :
    0 < spinMultiplicity twoS c ↔ c.IsSpinValid twoS := by
  rw [spinMultiplicity_def]
  by_cases h : c.IsSpinValid twoS
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot)]
    have hsub : 2 * ((c.unpairedCount - twoS) / 2) ≤ c.unpairedCount := by
      have hle := h.1
      omega
    exact ⟨fun _ ↦ h, fun _ ↦ TauCeti.SU2.ballotMultiplicity_pos hsub⟩
  · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h)]
    exact ⟨fun hpos ↦ absurd hpos (Nat.not_lt_zero 0), fun hc ↦ absurd hc h⟩

/-- Exact binomial-difference multiplicity formula for spin-valid configurations:
`1` when `twoS = c.unpairedCount`, and
`C(N_u, (N_u - 2S)/2) - C(N_u, (N_u - 2S)/2 - 1)` when `twoS < c.unpairedCount`. -/
theorem spinMultiplicity_eq_choose_sub {N d : ℕ} {twoS : ℕ} {c : OrbitalConfig N d}
    (hc : c.IsSpinValid twoS) :
    spinMultiplicity twoS c =
      if twoS = c.unpairedCount then 1
      else c.unpairedCount.choose ((c.unpairedCount - twoS) / 2) -
        c.unpairedCount.choose ((c.unpairedCount - twoS) / 2 - 1) := by
  rw [spinMultiplicity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
    TauCeti.SU2.ballotMultiplicity_def]
  obtain ⟨hle, ⟨k, hk⟩⟩ := hc
  have hdiv : (c.unpairedCount - twoS) / 2 = k := by omega
  rw [hdiv]
  by_cases heq : twoS = c.unpairedCount
  · have hk0 : k = 0 := by omega
    simp [heq, hk0]
  · have hkpos : k ≠ 0 := by omega
    simp [heq, hkpos]

/-- Orthonormal configuration basis states of the `(N, S, M)` spin-symmetry sector, indexed by
pairs `(c, idx)` with `c` spin-valid and `idx < spinMultiplicity twoS c`. -/
abbrev SpinConfigState (N twoS d : ℕ) :=
  Σ c : { c : OrbitalConfig N d // c.IsSpinValid twoS }, Fin (spinMultiplicity twoS c.1)

private def highestWeightOcc (N twoS d : ℕ) : Fin d → ℕ :=
  fun i ↦ if i.1 < (N - twoS) / 2 then 2 else if i.1 < (N + twoS) / 2 then 1 else 0

private lemma highestWeightOcc_eq_add (N twoS d : ℕ) (hle : twoS ≤ N) (i : Fin d) :
    highestWeightOcc N twoS d i =
      (if i.1 < (N - twoS) / 2 then 1 else 0) + (if i.1 < (N + twoS) / 2 then 1 else 0) := by
  simp only [highestWeightOcc]
  split_ifs <;> first | rfl | omega

private lemma sum_ite_lt_fin {d m : ℕ} (hm : m ≤ d) :
    ∑ i : Fin d, (if i.1 < m then 1 else 0) = m := by
  have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.1 < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_map, Finset.card_fin,
    smul_eq_mul, mul_one]

private lemma sum_Iic_ite_lt_fin {d m : ℕ} (k : Fin d) :
    ∑ i ∈ Finset.Iic k, (if i.1 < m then 1 else 0) = min (k.1 + 1) m := by
  let f : Fin (min (k.1 + 1) m) → Fin d := fun j ↦ ⟨j.1, by have := j.2; omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f] at hv; exact hv)
  have hfilt : (Finset.Iic k).filter (fun i : Fin d ↦ i.1 < m) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hik, him⟩ ↦ ⟨⟨i.1, Nat.lt_min.mpr ⟨by omega, him⟩⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ ↦ ⟨by
        have := (Nat.lt_min.mp j.2).1
        have hjv := congrArg Fin.val hj
        dsimp [f] at hjv
        omega,
        by
          have := (Nat.lt_min.mp j.2).2
          have hjv := congrArg Fin.val hj
          dsimp [f] at hjv
          omega⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_map, Finset.card_fin,
    smul_eq_mul, mul_one]

private lemma highestWeightOcc_sum (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) :
    ∑ i : Fin d, highestWeightOcc N twoS d i = N := by
  have hcongr : ∑ i : Fin d, highestWeightOcc N twoS d i =
      ∑ i : Fin d, ((if i.1 < (N - twoS) / 2 then 1 else 0) +
        (if i.1 < (N + twoS) / 2 then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ highestWeightOcc_eq_add N twoS d hle i
  rw [hcongr, Finset.sum_add_distrib, sum_ite_lt_fin (by omega), sum_ite_lt_fin hd]
  obtain ⟨k, hk⟩ := heven
  omega

/-- Highest-weight orbital configuration `i_0 = (1, 1, ..., K, K, K + 1, ..., J)` with
`K = (N - 2S)/2` doubly occupied orbitals followed by `2S` singly occupied orbitals. -/
def highestWeightConfig (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) : OrbitalConfig N d :=
  OrbitalConfig.ofOcc (highestWeightOcc N twoS d)
    (fun i ↦ by simp only [highestWeightOcc]; split_ifs <;> omega)
    (highestWeightOcc_sum N twoS d hle heven hd)

/-- Occupation numbers of `highestWeightConfig`. -/
@[simp]
theorem highestWeightConfig_occ (N twoS d : ℕ) (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (i : Fin d) :
    (highestWeightConfig N twoS d hle heven hd).occ i =
      if i.1 < (N - twoS) / 2 then 2 else if i.1 < (N + twoS) / 2 then 1 else 0 := by
  rw [highestWeightConfig, OrbitalConfig.occ_ofOcc]
  rfl

/-- The highest-weight configuration has exactly `twoS` unpaired orbitals. -/
@[simp]
theorem highestWeightConfig_unpairedCount (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    (highestWeightConfig N twoS d hle heven hd).unpairedCount = twoS := by
  rw [OrbitalConfig.unpairedCount_def]
  obtain ⟨k, hk⟩ := id heven
  have hK : (N - twoS) / 2 = k := by omega
  have hJ : (N + twoS) / 2 = k + twoS := by omega
  let f : Fin twoS → Fin d := fun j ↦ ⟨k + j.1, by have := j.2; omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f] at hv; omega)
  have hfilt : (Finset.univ.filter fun i : Fin d ↦
      (highestWeightConfig N twoS d hle heven hd).occ i = 1) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, highestWeightConfig_occ,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    rw [hK, hJ]
    constructor
    · intro hi
      split_ifs at hi with h1 h2
      · omega
      · exact ⟨⟨i.1 - k, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨j, rfl⟩
      dsimp [f]
      have := j.2
      split_ifs <;> omega
  rw [hfilt, Finset.card_map, Finset.card_fin]

/-- The highest-weight configuration is spin-valid. -/
theorem highestWeightConfig_isSpinValid (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    (highestWeightConfig N twoS d hle heven hd).IsSpinValid twoS := by
  rw [OrbitalConfig.isSpinValid_def, highestWeightConfig_unpairedCount]
  exact ⟨le_rfl, by simp⟩

/-- Cartan highest-weight uniqueness: `spinMultiplicity` of `highestWeightConfig` equals `1`. -/
@[simp]
theorem spinMultiplicity_highestWeightConfig_eq_one (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    spinMultiplicity twoS (highestWeightConfig N twoS d hle heven hd) = 1 := by
  have hval : (highestWeightConfig N twoS d hle heven hd).IsSpinValid twoS :=
    highestWeightConfig_isSpinValid N twoS d hle heven hd
  have hu : (highestWeightConfig N twoS d hle heven hd).unpairedCount = twoS :=
    highestWeightConfig_unpairedCount N twoS d hle heven hd
  rw [spinMultiplicity_def]
  simp only [hval, ↓reduceIte]
  rw [hu, Nat.sub_self, Nat.zero_div]
  exact TauCeti.SU2.ballotMultiplicity_zero twoS

private lemma prefix_sum_occ_split {N d : ℕ} (c : OrbitalConfig N d) (k : Fin d) :
    let S₁ := (Finset.Iic k).filter fun i : Fin d ↦ c.occ i = 1
    let S₂ := (Finset.Iic k).filter fun i : Fin d ↦ c.occ i = 2
    S₁.card + S₂.card ≤ k.1 + 1 ∧
      ∑ i ∈ Finset.Iic k, c.occ i = S₁.card + 2 * S₂.card ∧
      S₂.card ≤ (Finset.univ.filter fun i : Fin d ↦ c.occ i = 2).card ∧
      ∑ i ∈ Finset.Iic k, c.occ i ≤ N := by
  intro S₁ S₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hsub : S₁ ∪ S₂ ⊆ Finset.Iic k :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iic k)
  · have hzero : ∑ i ∈ Finset.Iic k \ (S₁ ∪ S₂), c.occ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_union, Finset.mem_filter,
          not_or, not_and, S₁, S₂] at hi
        have := c.occ_le_two i
        omega
    have h1 : ∑ i ∈ S₁, c.occ i = S₁.card := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have h2 : ∑ i ∈ S₂, c.occ i = 2 * S₂.card := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [← Finset.sum_sdiff hsub, hzero, zero_add, Finset.sum_union hdisj, h1, h2]
  · exact Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq c.sum_occ

/-- **Poset minimality of the highest-weight configuration**: `highestWeightConfig ≤ c` for every
spin-valid configuration `c`. -/
theorem highestWeightConfig_le {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS) :
    highestWeightConfig N twoS d hle heven hd ≤ c := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]
  intro k
  let K := (N - twoS) / 2
  let J := (N + twoS) / 2
  obtain ⟨r, hr⟩ := id heven
  have hhw : ∑ i ∈ Finset.Iic k, (highestWeightConfig N twoS d hle heven hd).occ i =
      min (k.1 + 1) K + min (k.1 + 1) J := by
    have hcongr : ∑ i ∈ Finset.Iic k, (highestWeightConfig N twoS d hle heven hd).occ i =
        ∑ i ∈ Finset.Iic k, ((if i.1 < K then 1 else 0) + (if i.1 < J then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [highestWeightConfig_occ]
        exact highestWeightOcc_eq_add N twoS d hle i
    rw [hcongr, Finset.sum_add_distrib, sum_Iic_ite_lt_fin, sum_Iic_ite_lt_fin]
  rw [hhw]
  obtain ⟨hcard12, hSk, hS2_le, hSk_le_N⟩ := prefix_sum_occ_split c k
  have hdecomp := c.occ_decomposition
  have htwoS := hc.1
  omega

private def stabilityShiftOcc (N twoS : ℕ) {d r : ℕ} (m : Fin r) (i : Fin d) : ℕ :=
  let K := (N - twoS) / 2
  let J := (N + twoS) / 2
  if i.1 < K then 2
  else if i.1 < J - m.1 then 1
  else if i.1 = J - m.1 then 0
  else if i.1 ≤ J then 1
  else 0

private lemma stabilityShiftOcc_add_hole (N twoS : ℕ) {d r : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hm_le : r - 1 ≤ twoS) {m : Fin r} (hm : 1 ≤ m.1) (i : Fin d) :
    stabilityShiftOcc N twoS m i + (if i.1 = (N + twoS) / 2 - m.1 then 1 else 0) =
      (if i.1 < (N - twoS) / 2 then 1 else 0) + (if i.1 < (N + twoS) / 2 + 1 then 1 else 0) := by
  obtain ⟨k, hk⟩ := id heven
  have h1 : (N - twoS) / 2 = k := by omega
  have h2 : (N + twoS) / 2 = k + twoS := by omega
  have hm2 : m.1 ≤ twoS := by have := m.2; omega
  simp only [stabilityShiftOcc]
  split_ifs <;> omega

private lemma stabilityShiftOcc_sum (N twoS : ℕ) {d r : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS)
    (m : Fin r) :
    ∑ i : Fin d, stabilityShiftOcc N twoS m i = N := by
  by_cases hm0 : m.1 = 0
  · have hEq : stabilityShiftOcc N twoS m = highestWeightOcc N twoS d := by
      ext i
      simp only [stabilityShiftOcc, highestWeightOcc, hm0, Nat.sub_zero]
      split_ifs <;> first | rfl | omega
    rw [hEq]
    exact highestWeightOcc_sum N twoS d hle heven (by omega)
  · have hm : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
    have hr2 : 2 ≤ r := by have := m.2; omega
    have hJd : (N + twoS) / 2 + 1 ≤ d := by omega
    have hKd : (N - twoS) / 2 ≤ d := by omega
    let j₀ : Fin d := ⟨(N + twoS) / 2 - m.1, by omega⟩
    have hadd : ∑ i : Fin d, (stabilityShiftOcc N twoS m i +
        (if i.1 = (N + twoS) / 2 - m.1 then 1 else 0)) =
        (∑ i : Fin d, stabilityShiftOcc N twoS m i) + 1 := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro i _ hi
        have hval : i.1 ≠ (N + twoS) / 2 - m.1 := fun h ↦ hi (Fin.ext h)
        simp [hval]
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h
    have hrhs : ∑ i : Fin d, ((if i.1 < (N - twoS) / 2 then 1 else 0) +
        (if i.1 < (N + twoS) / 2 + 1 then 1 else 0)) = N + 1 := by
      rw [Finset.sum_add_distrib, sum_ite_lt_fin hKd, sum_ite_lt_fin hJd]
      obtain ⟨k, hk⟩ := id heven
      omega
    have hcongr : ∑ i : Fin d, (stabilityShiftOcc N twoS m i +
        (if i.1 = (N + twoS) / 2 - m.1 then 1 else 0)) =
        ∑ i : Fin d, ((if i.1 < (N - twoS) / 2 then 1 else 0) +
          (if i.1 < (N + twoS) / 2 + 1 then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ stabilityShiftOcc_add_hole N twoS hle heven hm_le hm i
    rw [hadd, hrhs] at hcongr
    omega

private def stabilityShiftConfig {N twoS d r : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS) (m : Fin r) : OrbitalConfig N d :=
  OrbitalConfig.ofOcc (stabilityShiftOcc N twoS m)
    (fun i ↦ by simp only [stabilityShiftOcc]; split_ifs <;> omega)
    (stabilityShiftOcc_sum N twoS hle heven hd hm_le m)

private lemma stabilityShiftConfig_occ {N twoS d r : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS) (m : Fin r) (i : Fin d) :
    (stabilityShiftConfig hle heven hd hm_le m).occ i = stabilityShiftOcc N twoS m i :=
  OrbitalConfig.occ_ofOcc _ _ _ i

private lemma stabilityShiftConfig_unpaired {N twoS d r : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS)
    (m : Fin r) :
    (stabilityShiftConfig hle heven hd hm_le m).unpairedCount = twoS := by
  by_cases hm0 : m.1 = 0
  · have hEq : stabilityShiftConfig hle heven hd hm_le m =
        highestWeightConfig N twoS d hle heven (by omega) := by
      apply OrbitalConfig.occ_injective
      ext i
      rw [stabilityShiftConfig_occ, highestWeightConfig_occ]
      simp only [stabilityShiftOcc, hm0, Nat.sub_zero]
      split_ifs <;> first | rfl | omega
    rw [hEq]
    exact highestWeightConfig_unpairedCount N twoS d hle heven (by omega)
  · have hm : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
    have hr2 : 2 ≤ r := by have := m.2; omega
    obtain ⟨k, hk⟩ := id heven
    have hK : (N - twoS) / 2 = k := by omega
    have hJ : (N + twoS) / 2 = k + twoS := by omega
    have hm2 : m.1 ≤ twoS := by have := m.2; omega
    rw [OrbitalConfig.unpairedCount_def]
    let f : Fin twoS → Fin d := fun j ↦
      if j.1 < twoS - m.1 then ⟨k + j.1, by have := j.2; omega⟩
      else ⟨k + j.1 + 1, by have := j.2; omega⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
      dsimp [f] at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega)
      · have hv := congrArg Fin.val heq; dsimp at hv; omega
      · have hv := congrArg Fin.val heq; dsimp at hv; omega
      · exact Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega)
    have hfilt : (Finset.univ.filter fun i : Fin d ↦
        (stabilityShiftConfig hle heven hd hm_le m).occ i = 1) =
        Finset.univ.map ⟨f, hf_inj⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stabilityShiftConfig_occ,
        stabilityShiftOcc, Finset.mem_map, Function.Embedding.coeFn_mk]
      rw [hK, hJ]
      constructor
      · intro hi
        have hsub : k + twoS - m.1 = k + (twoS - m.1) := by omega
        rw [hsub] at hi
        rcases lt_or_ge i.1 k with hik | hik
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h)] at hi
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hik))] at hi
          rcases lt_or_ge i.1 (k + (twoS - m.1)) with him | him
          · refine ⟨⟨i.1 - k, by omega⟩, ?_⟩
            dsimp [f]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show (⟨i.1 - k, by omega⟩ : Fin twoS).1 <
                twoS - m.1 by dsimp; omega) h)]
            exact Fin.ext (by dsimp; omega)
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge him))] at hi
            rcases eq_or_ne i.1 (k + (twoS - m.1)) with hieq | hine
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hieq h)] at hi
              omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hine)] at hi
              rcases le_or_gt i.1 (k + twoS) with hile | higt
              · have hgej : ¬ (⟨i.1 - k - 1, by omega⟩ : Fin twoS).1 < twoS - m.1 := by
                  dsimp
                  omega
                refine ⟨⟨i.1 - k - 1, by omega⟩, ?_⟩
                dsimp [f]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgej)]
                exact Fin.ext (by dsimp; omega)
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt higt))] at hi
                omega
      · rintro ⟨j, rfl⟩
        dsimp [f]
        have hj2 := j.2
        split_ifs <;> simp only at * <;> omega
    rw [hfilt, Finset.card_map, Finset.card_fin]

private lemma stabilityShiftConfig_injective {N twoS d r : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS) :
    Function.Injective (stabilityShiftConfig hle heven hd hm_le) := by
  intro m₁ m₂ heq
  by_contra hne
  rcases Nat.lt_trichotomy m₁.1 m₂.1 with hlt | heqm | hlt
  · have hm₂ : 1 ≤ m₂.1 := by omega
    have hr2 : 2 ≤ r := by have := m₂.2; omega
    obtain ⟨k, hk⟩ := id heven
    have hK : (N - twoS) / 2 = k := by omega
    have hJ : (N + twoS) / 2 = k + twoS := by omega
    let i₀ : Fin d := ⟨(N + twoS) / 2 - m₂.1, by omega⟩
    have hocc := congrFun (congrArg OrbitalConfig.occ heq) i₀
    rw [stabilityShiftConfig_occ, stabilityShiftConfig_occ] at hocc
    simp only [stabilityShiftOcc, i₀, hK, hJ] at hocc
    have hm2_le : m₂.1 ≤ twoS := by have := m₂.2; omega
    split_ifs at hocc <;> omega
  · exact hne (Fin.ext heqm)
  · have hm₁ : 1 ≤ m₁.1 := by omega
    have hr2 : 2 ≤ r := by have := m₁.2; omega
    obtain ⟨k, hk⟩ := id heven
    have hK : (N - twoS) / 2 = k := by omega
    have hJ : (N + twoS) / 2 = k + twoS := by omega
    let i₀ : Fin d := ⟨(N + twoS) / 2 - m₁.1, by omega⟩
    have hocc := congrFun (congrArg OrbitalConfig.occ heq) i₀
    rw [stabilityShiftConfig_occ, stabilityShiftConfig_occ] at hocc
    simp only [stabilityShiftOcc, i₀, hK, hJ] at hocc
    have hm1_le : m₁.1 ≤ twoS := by have := m₁.2; omega
    split_ifs at hocc <;> omega

private lemma stabilityShiftConfig_lt {N twoS d r : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS)
    {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS) (hgt : twoS < c.unpairedCount)
    (m : Fin r) :
    stabilityShiftConfig hle heven hd hm_le m < c := by
  have hN2 : c.unpairedCount ≤ N := c.unpairedCount_le
  have hKpos : 1 ≤ (N - twoS) / 2 := by
    obtain ⟨k, hk⟩ := id heven
    obtain ⟨l, hl⟩ := hc.2
    omega
  obtain ⟨r₀, hr₀⟩ := id heven
  have htwoS_add : twoS + 2 ≤ c.unpairedCount := by
    obtain ⟨l, hl⟩ := hc.2
    omega
  have hN2_le : (Finset.univ.filter fun i : Fin d ↦ c.occ i = 2).card ≤ (N - twoS) / 2 - 1 := by
    have hdec := c.occ_decomposition
    omega
  have hle_b : stabilityShiftConfig hle heven hd hm_le m ≤ c := by
    rw [orbitalConfig_le_iff_prefixSum_occ_ge]
    intro k
    obtain ⟨hcard12, hSk, hS2_le, hSk_le_N⟩ := prefix_sum_occ_split c k
    by_cases hm0 : m.1 = 0
    · have hhw : ∑ i ∈ Finset.Iic k, (stabilityShiftConfig hle heven hd hm_le m).occ i =
          min (k.1 + 1) ((N - twoS) / 2) + min (k.1 + 1) ((N + twoS) / 2) := by
        have hcongr : ∑ i ∈ Finset.Iic k, (stabilityShiftConfig hle heven hd hm_le m).occ i =
            ∑ i ∈ Finset.Iic k,
              ((if i.1 < (N - twoS) / 2 then 1 else 0) +
               (if i.1 < (N + twoS) / 2 then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [stabilityShiftConfig_occ]
            simp only [stabilityShiftOcc, hm0, Nat.sub_zero]
            split_ifs <;> first | rfl | omega
        rw [hcongr, Finset.sum_add_distrib, sum_Iic_ite_lt_fin, sum_Iic_ite_lt_fin]
      rw [hhw]
      omega
    · have hm : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
      have hr2 : 2 ≤ r := by have := m.2; omega
      let j₀ : Fin d := ⟨(N + twoS) / 2 - m.1, by omega⟩
      have hj₀_mem : j₀ ∈ Finset.Iic k ↔ (N + twoS) / 2 - m.1 ≤ k.1 := by
        simp [Finset.mem_Iic, Fin.le_def, j₀]
      have hadd : ∑ i ∈ Finset.Iic k,
          ((stabilityShiftConfig hle heven hd hm_le m).occ i +
            (if i.1 = (N + twoS) / 2 - m.1 then 1 else 0)) =
          (∑ i ∈ Finset.Iic k, (stabilityShiftConfig hle heven hd hm_le m).occ i) +
            (if (N + twoS) / 2 - m.1 ≤ k.1 then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hj : j₀ ∈ Finset.Iic k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hj₀_mem.mp hj) h), Finset.sum_eq_single j₀]
          · simp [j₀]
          · intro i _ hi
            have hval : i.1 ≠ (N + twoS) / 2 - m.1 := fun h ↦ hi (Fin.ext h)
            simp [hval]
          · exact fun h ↦ absurd hj h
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hj₀_mem.mpr h) hj), Finset.sum_eq_zero]
          intro i hi
          have hval : i.1 ≠ (N + twoS) / 2 - m.1 := fun h ↦ by
            have hji : i = j₀ := Fin.ext h
            exact hj (hji ▸ hi)
          simp [hval]
      have hrhs : ∑ i ∈ Finset.Iic k,
          ((if i.1 < (N - twoS) / 2 then 1 else 0) +
            (if i.1 < (N + twoS) / 2 + 1 then 1 else 0)) =
          min (k.1 + 1) ((N - twoS) / 2) + min (k.1 + 1) ((N + twoS) / 2 + 1) := by
        rw [Finset.sum_add_distrib, sum_Iic_ite_lt_fin, sum_Iic_ite_lt_fin]
      have hcongr : ∑ i ∈ Finset.Iic k,
          ((stabilityShiftConfig hle heven hd hm_le m).occ i +
            (if i.1 = (N + twoS) / 2 - m.1 then 1 else 0)) =
          ∑ i ∈ Finset.Iic k,
            ((if i.1 < (N - twoS) / 2 then 1 else 0) +
              (if i.1 < (N + twoS) / 2 + 1 then 1 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [stabilityShiftConfig_occ]
          exact stabilityShiftOcc_add_hole N twoS hle heven hm_le hm i
      rw [hadd, hrhs] at hcongr
      by_cases hcond : (N + twoS) / 2 - m.1 ≤ k.1 <;> simp only [hcond, ↓reduceIte] at hcongr <;>
        omega
  refine lt_of_le_of_ne hle_b fun heq ↦ ?_
  have hu := congrArg OrbitalConfig.unpairedCount heq
  rw [stabilityShiftConfig_unpaired] at hu
  omega

/-- **Stability predecessor family**: whenever `twoS ≤ N`, `Even (N - twoS)`,
`(N + twoS) / 2 + (r - 1) ≤ d`, and `r - 1 ≤ twoS`, any spin-valid configuration `c` with
`twoS < c.unpairedCount` admits `r` distinct spin-valid configurations strictly below `c` in the
configuration poset (each with `unpairedCount = twoS` and `spinMultiplicity = 1`). -/
theorem exists_spinValid_lt_of_unpairedCount_gt {N twoS d r : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 + (r - 1) ≤ d) (hm_le : r - 1 ≤ twoS)
    {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS) (hgt : twoS < c.unpairedCount) :
    ∃ b : Fin r → { c' : OrbitalConfig N d // c'.IsSpinValid twoS },
      Function.Injective b ∧
      ∀ m : Fin r, b m < c ∧ (b m).1.unpairedCount = twoS ∧ spinMultiplicity twoS (b m).1 = 1 := by
  refine ⟨fun m ↦ ⟨stabilityShiftConfig hle heven hd hm_le m, by
      rw [OrbitalConfig.isSpinValid_def, stabilityShiftConfig_unpaired]
      exact ⟨le_rfl, by simp⟩⟩,
    fun m₁ m₂ h ↦ stabilityShiftConfig_injective hle heven hd hm_le (congrArg Subtype.val h),
    fun m ↦ ?_⟩
  have hu := stabilityShiftConfig_unpaired hle heven hd hm_le m
  refine ⟨stabilityShiftConfig_lt hle heven hd hm_le hc hgt m, hu, ?_⟩
  rw [spinMultiplicity_eq_choose_sub (by
      rw [OrbitalConfig.isSpinValid_def, hu]; exact ⟨le_rfl, by simp⟩), hu,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

end SpinMultiplicity

section MultiplicityWitness

/-- The `N = 9, S = 3/2` configuration `(1,1,2,2,3,4,5,6,7)` from Section 3.2
(`w-spin-v5quantum.tex:400`). -/
def cfg9112234567 : OrbitalConfig 9 9 :=
  ⟨![0, 0, 1, 1, 2, 3, 4, 5, 6], by decide, by decide⟩

/-- The configuration `(1,1,2,2,3,4,5,6,7)` for `N = 9, S = 3/2` (`twoS = 3`) is spin-valid
with `unpairedCount = 5` and exact multiplicity `spinMultiplicity 3 cfg9112234567 = 4`. -/
theorem spinMultiplicity_cfg9_112234567 :
    cfg9112234567.unpairedCount = 5 ∧ cfg9112234567.IsSpinValid 3 ∧
      spinMultiplicity 3 cfg9112234567 = 4 := by
  have hu : cfg9112234567.unpairedCount = 5 := by decide
  have hv : cfg9112234567.IsSpinValid 3 := by decide
  refine ⟨hu, hv, ?_⟩
  rw [spinMultiplicity_eq_choose_sub hv, hu]
  decide

end MultiplicityWitness

end Papers.arxiv_2412_01805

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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbital Configuration Poset and Monotone-Energy Partial Order

Formalization of orbital configurations and their componentwise Hasse partial order in Section 3.1
of Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Orbital configurations (`OrbitalConfig`)**: nondecreasing tuples `Fin N → Fin d` with spatial
   orbital occupation numbers `occ ≤ 2`, real occupation vectors `occVec`, prefix-sum and
   monotone-energy partial-order characterizations, reconstruction `ofOcc`, and transposition
   `swapOcc`.
2. **Source discrepancy witness**: explicit genuine-carrier refutations showing that the total-index
   sum relation written at line 358 of `w-spin-v5quantum.tex` fails antisymmetry and disagrees
   with monotone single-particle energy ordering.

## Main declarations

* `Papers.arxiv_2412_01805.OrbitalConfig`: orbital configurations with occupation numbers `≤ 2`.
* `Papers.arxiv_2412_01805.orbitalConfig_le_iff_prefixSum_occ_ge`: prefix-sum characterization of
  the configuration poset.
* `Papers.arxiv_2412_01805.orbitalConfig_le_iff_forall_monotone_energy_le`: monotone
  single-particle energy characterization of the configuration poset.
* `Papers.arxiv_2412_01805.OrbitalConfig.ofOcc`,
  `Papers.arxiv_2412_01805.OrbitalConfig.swapOcc`: reconstruction from occupation vectors and
  orbital transpositions.
* `Papers.arxiv_2412_01805.sumOrder`,
  `Papers.arxiv_2412_01805.erratum_sumOrder_not_antisymmetric_and_violates_energy`: literal
  refutation of the total-sum ordering at `w-spin-v5quantum.tex:358`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 3.1: orbital configurations `i = (i_1,
  ..., i_N)`, occupation bounds
  `n_i ∈ {0, 1, 2}`, componentwise Hasse partial order, and line 358 discrepancy witness.

## Formalization Notes

Line 358 of `w-spin-v5quantum.tex` writes a total-index sum inequality
`i_{k_1} + ... + i_{k_N} ≤ j_{k_1} + ... + ≤ j_{k_N}` rather than the componentwise partial order
`∀ a, c₁.tuple a ≤ c₂.tuple a` used in Section 3 and Figures 3–5; see
`erratum_sumOrder_not_antisymmetric_and_violates_energy`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function

section OrbitalConfig

/-- An orbital configuration of `N` spin-`1/2` fermions in `d` spatial orbitals, represented as
a nondecreasing tuple `Fin N → Fin d` in which each spatial orbital occurs at most twice. -/
@[ext]
structure OrbitalConfig (N d : ℕ) where
  /-- Nondecreasing orbital indices of the `N` fermions. -/
  tuple : Fin N → Fin d
  /-- Monotonicity of the orbital-index tuple. -/
  monotone_tuple : Monotone tuple
  /-- Pauli exclusion bound: each spatial orbital appears at most twice. -/
  card_le_two : ∀ i : Fin d, (Finset.univ.filter fun a ↦ tuple a = i).card ≤ 2

instance instDecidableEqOrbitalConfig (N d : ℕ) : DecidableEq (OrbitalConfig N d) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.tuple = c₂.tuple) OrbitalConfig.ext_iff.symm

instance instFintypeOrbitalConfig (N d : ℕ) : Fintype (OrbitalConfig N d) :=
  Fintype.ofEquiv
    { f : Fin N → Fin d //
      Monotone f ∧ ∀ i : Fin d, (Finset.univ.filter fun a ↦ f a = i).card ≤ 2 }
    { toFun := fun f ↦ ⟨f.1, f.2.1, f.2.2⟩
      invFun := fun c ↦ ⟨c.tuple, c.monotone_tuple, c.card_le_two⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instPartialOrderOrbitalConfig (N d : ℕ) : PartialOrder (OrbitalConfig N d) where
  le c₁ c₂ := ∀ a : Fin N, c₁.tuple a ≤ c₂.tuple a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ a := (h₁₂ a).trans (h₂₃ a)
  le_antisymm _ _ h₁₂ h₂₁ := OrbitalConfig.ext (funext fun a ↦ le_antisymm (h₁₂ a) (h₂₁ a))

/-- Definitional expansion of the componentwise partial order on `OrbitalConfig`. -/
theorem orbitalConfig_le_def {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} :
    c₁ ≤ c₂ ↔ ∀ a : Fin N, c₁.tuple a ≤ c₂.tuple a := Iff.rfl

/-- Strict order characterization on `OrbitalConfig`. -/
theorem orbitalConfig_lt_iff {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} :
    c₁ < c₂ ↔
      (∀ a : Fin N, c₁.tuple a ≤ c₂.tuple a) ∧ ∃ a : Fin N, c₁.tuple a < c₂.tuple a := by
  rw [lt_iff_le_and_ne, orbitalConfig_le_def]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩,
    fun ⟨hle, a, hlt⟩ ↦ ⟨hle, fun h ↦ hlt.ne (congrFun (congrArg OrbitalConfig.tuple h) a)⟩⟩
  by_contra hnot
  push Not at hnot
  exact hne (OrbitalConfig.ext (funext fun a ↦ le_antisymm (hle a) (hnot a)))

/-- Spatial orbital occupation count `n_i ∈ {0, 1, 2}` of an `OrbitalConfig`. -/
@[expose] def OrbitalConfig.occ {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun a ↦ c.tuple a = i).card

/-- Definitional expansion of `OrbitalConfig.occ`. -/
theorem OrbitalConfig.occ_def {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) :
    c.occ i = (Finset.univ.filter fun a ↦ c.tuple a = i).card := rfl

/-- Every spatial orbital in an `OrbitalConfig` has occupation number at most `2`. -/
theorem OrbitalConfig.occ_le_two {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) :
    c.occ i ≤ 2 := c.card_le_two i

/-- The spatial orbital occupation numbers of an `OrbitalConfig` sum to `N`. -/
@[simp]
theorem OrbitalConfig.sum_occ {N d : ℕ} (c : OrbitalConfig N d) :
    ∑ i : Fin d, c.occ i = N := by
  simpa only [OrbitalConfig.occ_def, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin d))) (f := c.tuple) fun _ _ ↦ Finset.mem_univ _).symm

/-- Real-valued spatial orbital occupation vector `Fin d → ℝ` of an `OrbitalConfig`. -/
def OrbitalConfig.occVec {N d : ℕ} (c : OrbitalConfig N d) : Fin d → ℝ :=
  fun i ↦ (c.occ i : ℝ)

/-- Definitional expansion of `OrbitalConfig.occVec`. -/
theorem OrbitalConfig.occVec_def {N d : ℕ} (c : OrbitalConfig N d) :
    c.occVec = fun i ↦ (c.occ i : ℝ) := by
  show c.occVec = fun i ↦ (c.occ i : ℝ)
  delta OrbitalConfig.occVec
  rfl

/-- Pointwise evaluation of `OrbitalConfig.occVec`. -/
@[simp, grind =]
theorem OrbitalConfig.occVec_apply {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) :
    c.occVec i = (c.occ i : ℝ) := by rw [c.occVec_def]

/-- Nonnegativity of `OrbitalConfig.occVec`. -/
theorem OrbitalConfig.occVec_nonneg {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) :
    0 ≤ c.occVec i := by rw [c.occVec_apply]; exact Nat.cast_nonneg _

/-- Upper bound `2` on coordinates of `OrbitalConfig.occVec`. -/
theorem OrbitalConfig.occVec_le_two {N d : ℕ} (c : OrbitalConfig N d) (i : Fin d) :
    c.occVec i ≤ 2 := by
  rw [c.occVec_apply]
  exact_mod_cast c.occ_le_two i

/-- Total particle number normalization of `OrbitalConfig.occVec`. -/
theorem OrbitalConfig.sum_occVec {N d : ℕ} (c : OrbitalConfig N d) :
    ∑ i : Fin d, c.occVec i = (N : ℝ) := by
  simp only [c.occVec_apply, ← Nat.cast_sum, c.sum_occ]

/-- Prefix sums of occupation numbers count particles in orbitals `≤ k`. -/
theorem OrbitalConfig.sum_Iic_occ_eq_card_filter_le {N d : ℕ}
    (c : OrbitalConfig N d) (k : Fin d) :
    ∑ i ∈ Finset.Iic k, c.occ i = (Finset.univ.filter fun a : Fin N ↦ c.tuple a ≤ k).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun a : Fin N ↦ c.tuple a ≤ k)
    (t := Finset.Iic k) (f := c.tuple) (fun a ha ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp ha).2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [OrbitalConfig.occ_def]
  exact congrArg Finset.card (by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.trans_le (Finset.mem_Iic.mp hi), h⟩, fun ⟨_, h⟩ ↦ h⟩)

/-- Because `c.tuple` is monotone, `c.tuple a ≤ k` iff `a` precedes the `k`-prefix count. -/
theorem OrbitalConfig.tuple_le_iff_lt_sum_Iic_occ {N d : ℕ}
    (c : OrbitalConfig N d) (a : Fin N) (k : Fin d) :
    c.tuple a ≤ k ↔ a.1 < ∑ i ∈ Finset.Iic k, c.occ i := by
  rw [c.sum_Iic_occ_eq_card_filter_le k]
  let S := Finset.univ.filter fun b : Fin N ↦ c.tuple b ≤ k
  change c.tuple a ≤ k ↔ a.1 < S.card
  constructor
  · intro ha
    have hcard := Finset.card_le_card (s := Finset.Iic a) (t := S) fun b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, (c.monotone_tuple (Finset.mem_Iic.mp hb)).trans ha⟩
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hk : k < c.tuple a := lt_of_not_ge hnot
    have hcard := Finset.card_le_card (s := S) (t := Finset.Iio a) fun b hb ↦ by
      rw [Finset.mem_Iio]
      by_contra hba
      exact (hk.trans_le (c.monotone_tuple (not_lt.mp hba))).not_ge (Finset.mem_filter.mp hb).2
    rw [Fin.card_Iio] at hcard
    omega

/-- **Prefix-sum characterization of the configuration poset**: `c₁ ≤ c₂` iff for every orbital
cutoff `k`, `c₂` places at most as many particles in orbitals `≤ k` as `c₁`. -/
theorem orbitalConfig_le_iff_prefixSum_occ_ge {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} :
    c₁ ≤ c₂ ↔
      ∀ k : Fin d, ∑ i ∈ Finset.Iic k, c₂.occ i ≤ ∑ i ∈ Finset.Iic k, c₁.occ i := by
  refine ⟨fun hle k ↦ ?_, fun hsum a ↦ ?_⟩
  · rw [c₁.sum_Iic_occ_eq_card_filter_le k, c₂.sum_Iic_occ_eq_card_filter_le k]
    exact Finset.card_le_card fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (hle a).trans (Finset.mem_filter.mp ha).2⟩
  · have hlt₂ := (c₂.tuple_le_iff_lt_sum_Iic_occ a (c₂.tuple a)).mp le_rfl
    exact (c₁.tuple_le_iff_lt_sum_Iic_occ a (c₂.tuple a)).mpr (hlt₂.trans_le (hsum (c₂.tuple a)))

/-- Real-valued prefix-sum characterization of the configuration poset via `occVec`. -/
theorem orbitalConfig_le_iff_prefixSum_occVec_ge {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} :
    c₁ ≤ c₂ ↔
      ∀ k : Fin d, ∑ i ∈ Finset.Iic k, c₂.occVec i ≤ ∑ i ∈ Finset.Iic k, c₁.occVec i := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]
  refine forall_congr' fun k ↦ ?_
  simp only [OrbitalConfig.occVec_apply, ← Nat.cast_sum, Nat.cast_le]

/-- Occupation vectors uniquely determine an `OrbitalConfig`. -/
theorem OrbitalConfig.occ_injective {N d : ℕ} : Function.Injective (@OrbitalConfig.occ N d) :=
  fun _ _ hocc ↦ le_antisymm
    (orbitalConfig_le_iff_prefixSum_occ_ge.mpr fun _ ↦ by rw [hocc])
    (orbitalConfig_le_iff_prefixSum_occ_ge.mpr fun _ ↦ by rw [hocc])

/-- Real occupation vectors uniquely determine an `OrbitalConfig`. -/
theorem OrbitalConfig.occVec_injective {N d : ℕ} :
    Function.Injective (@OrbitalConfig.occVec N d) := fun _ _ hvec ↦
  OrbitalConfig.occ_injective (funext fun i ↦ by
    have hi := congrFun hvec i
    simp only [OrbitalConfig.occVec_apply, Nat.cast_inj] at hi
    exact hi)

private lemma exists_mem_filter_prefix_gt {N d : ℕ} {n : Fin d → ℕ} (hsum : ∑ i, n i = N)
    (a : Fin N) :
    (Finset.univ.filter fun k : Fin d ↦ a.1 < ∑ i ∈ Finset.Iic k, n i).Nonempty := by
  have hd : 0 < d := by
    by_contra hd0
    have hdzero : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hdzero
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have := a.2
    omega
  refine ⟨⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hIic : Finset.Iic (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
    omega
  rw [hIic, hsum]
  exact a.2

private def ofOccTuple {N d : ℕ} (n : Fin d → ℕ) (hsum : ∑ i, n i = N) (a : Fin N) : Fin d :=
  (Finset.univ.filter fun k : Fin d ↦ a.1 < ∑ i ∈ Finset.Iic k, n i).min'
    (exists_mem_filter_prefix_gt hsum a)

private lemma ofOccTuple_le_iff {N d : ℕ} (n : Fin d → ℕ) (hsum : ∑ i, n i = N)
    (a : Fin N) (k : Fin d) :
    ofOccTuple n hsum a ≤ k ↔ a.1 < ∑ i ∈ Finset.Iic k, n i :=
  ⟨fun hle ↦
      (Finset.mem_filter.mp (Finset.min'_mem _ (exists_mem_filter_prefix_gt hsum a))).2.trans_le
        (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hle)),
    fun hlt ↦ Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)⟩

private lemma ofOccTuple_lt_iff {N d : ℕ} (n : Fin d → ℕ) (hsum : ∑ i, n i = N)
    (a : Fin N) (k : Fin d) :
    ofOccTuple n hsum a < k ↔ a.1 < ∑ i ∈ Finset.Iio k, n i := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hIio : Finset.Iio k = ∅ := by
      ext j
      simp only [Finset.mem_Iio, Fin.lt_def, Finset.notMem_empty, iff_false]
      omega
    rw [hIio, Finset.sum_empty]
    simp [Fin.lt_def, hk0]
  · let kpred : Fin d := ⟨k.1 - 1, by omega⟩
    have hlt_iff : ofOccTuple n hsum a < k ↔ ofOccTuple n hsum a ≤ kpred := by
      simp only [Fin.lt_def, Fin.le_def, kpred]
      omega
    have hIic : Finset.Iic kpred = Finset.Iio k := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, kpred]
      omega
    rw [hlt_iff, ofOccTuple_le_iff, hIic]

private lemma card_filter_ofOccTuple_eq {N d : ℕ} (n : Fin d → ℕ) (hsum : ∑ i, n i = N)
    (i : Fin d) :
    (Finset.univ.filter fun a : Fin N ↦ ofOccTuple n hsum a = i).card = n i := by
  let p := ∑ j ∈ Finset.Iio i, n j
  have hIic : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt, eq_comm]
  have hq : ∑ j ∈ Finset.Iic i, n j = p + n i := by
    rw [hIic, Finset.sum_insert Finset.notMem_Iio_self]
    ring
  have hpm : p + n i ≤ N := by
    rw [← hq, ← hsum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have heq_iff : ∀ a : Fin N, ofOccTuple n hsum a = i ↔ p ≤ a.1 ∧ a.1 < p + n i := fun a ↦ by
    have h1 := ofOccTuple_le_iff n hsum a i
    have h2 := ofOccTuple_lt_iff n hsum a i
    rw [hq] at h1
    constructor
    · rintro rfl
      exact ⟨not_lt.mp (fun h ↦ (h2.mpr h).ne rfl), h1.mp le_rfl⟩
    · rintro ⟨hpa, hap⟩
      exact le_antisymm (h1.mpr hap) (not_lt.mp fun hlt ↦ (by omega : ¬ p ≤ a.1) hpa |>.elim)
  let f : Fin (n i) → Fin N := fun k ↦ ⟨p + k.1, by have := k.2; omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [f] at hv; omega)
  have hfilt : (Finset.univ.filter fun a : Fin N ↦ ofOccTuple n hsum a = i) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, heq_iff,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨a.1 - p, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨k, hk⟩ ↦ by subst hk; exact ⟨by dsimp [f]; omega, by dsimp [f]; have := k.2; omega⟩⟩
  rw [hfilt, Finset.card_map, Finset.card_fin]

/-- Reconstruct an `OrbitalConfig N d` from an occupation-number vector `n : Fin d → ℕ`
satisfying `∀ i, n i ≤ 2` and `∑ i, n i = N`. -/
def OrbitalConfig.ofOcc {N d : ℕ} (n : Fin d → ℕ) (hn : ∀ i : Fin d, n i ≤ 2)
    (hsum : ∑ i : Fin d, n i = N) : OrbitalConfig N d where
  tuple := ofOccTuple n hsum
  monotone_tuple _ _ hab := (ofOccTuple_le_iff n hsum _ _).mpr
    (lt_of_le_of_lt hab ((ofOccTuple_le_iff n hsum _ _).mp le_rfl))
  card_le_two i := by rw [card_filter_ofOccTuple_eq n hsum i]; exact hn i

/-- Occupation numbers of `OrbitalConfig.ofOcc n hn hsum` recover `n`. -/
@[simp]
theorem OrbitalConfig.occ_ofOcc {N d : ℕ} (n : Fin d → ℕ) (hn : ∀ i : Fin d, n i ≤ 2)
    (hsum : ∑ i : Fin d, n i = N) (i : Fin d) :
    (OrbitalConfig.ofOcc n hn hsum).occ i = n i := by
  rw [OrbitalConfig.occ_def]
  exact card_filter_ofOccTuple_eq n hsum i

/-- Applying `OrbitalConfig.ofOcc` to `c.occ` recovers `c`. -/
theorem OrbitalConfig.ofOcc_occ {N d : ℕ} (c : OrbitalConfig N d) :
    OrbitalConfig.ofOcc c.occ c.occ_le_two c.sum_occ = c :=
  OrbitalConfig.occ_injective
    (funext fun i ↦ OrbitalConfig.occ_ofOcc c.occ c.occ_le_two c.sum_occ i)

/-- Rewriting the sum of single-particle orbital values along `c.tuple` via `c.occVec`. -/
theorem OrbitalConfig.sum_h_tuple_eq_sum_occVec_mul {N d : ℕ} (c : OrbitalConfig N d)
    (h : Fin d → ℝ) :
    ∑ a : Fin N, h (c.tuple a) = ∑ i : Fin d, h i * c.occVec i := by
  rw [← Finset.sum_fiberwise Finset.univ c.tuple (fun a ↦ h (c.tuple a))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ a ∈ Finset.univ.filter (fun a ↦ c.tuple a = i), h (c.tuple a) =
      ∑ _ ∈ Finset.univ.filter (fun a ↦ c.tuple a = i), h i :=
    Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  rw [hconst, Finset.sum_const, ← OrbitalConfig.occ_def, nsmul_eq_mul, mul_comm,
    OrbitalConfig.occVec_apply]

/-- **Monotone-energy characterization of the configuration poset**: `c₁ ≤ c₂` iff every
monotone single-particle energy spectrum `h` assigns at most as much total energy to `c₁` as
to `c₂`. -/
theorem orbitalConfig_le_iff_forall_monotone_energy_le {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} :
    c₁ ≤ c₂ ↔
      ∀ h : Fin d → ℝ, Monotone h →
        ∑ a : Fin N, h (c₁.tuple a) ≤ ∑ a : Fin N, h (c₂.tuple a) := by
  refine ⟨fun hle _ hh ↦ Finset.sum_le_sum fun a _ ↦ hh (hle a), fun hmono ↦ ?_⟩
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]
  intro k
  let hk : Fin d → ℝ := fun i ↦ if i ≤ k then 0 else 1
  have hhk : Monotone hk := fun i j hij ↦ by
    simp only [hk]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact zero_le_one
    · exact absurd (hij.trans hj) hi
    · exact le_rfl
  have heq : ∀ c : OrbitalConfig N d,
      ∑ a : Fin N, hk (c.tuple a) = (N : ℝ) - ∑ i ∈ Finset.Iic k, (c.occ i : ℝ) := fun c ↦ by
    rw [c.sum_h_tuple_eq_sum_occVec_mul hk]
    have h1 : ∑ i ∈ Finset.univ \ Finset.Iic k, hk i * c.occVec i =
        ∑ i ∈ Finset.univ \ Finset.Iic k, c.occVec i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hnot : ¬ i ≤ k := fun hik ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_Iic.mpr hik)
        simp [hk, hnot]
    have h2 : ∑ i ∈ Finset.Iic k, hk i * c.occVec i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hk, Finset.mem_Iic.mp hi]
    have hsp1 := (Finset.sum_sdiff (Finset.subset_univ (Finset.Iic k))
      (f := fun i ↦ hk i * c.occVec i)).symm
    have hsp2 := (Finset.sum_sdiff (Finset.subset_univ (Finset.Iic k)) (f := c.occVec)).symm
    rw [hsp1, h1, h2, add_zero]
    have hN := c.sum_occVec
    simp only [OrbitalConfig.occVec_apply] at hsp2 hN ⊢
    linarith
  have hineq := hmono hk hhk
  rw [heq c₁, heq c₂] at hineq
  have hcast : ((∑ i ∈ Finset.Iic k, c₂.occ i : ℕ) : ℝ) ≤ (∑ i ∈ Finset.Iic k, c₁.occ i : ℕ) := by
    simp only [Nat.cast_sum]
    linarith
  exact Nat.cast_le.mp hcast

/-- For antitone `η`, `c₁ ≤ c₂` implies `∑ i, η i * c₂.occVec i ≤ ∑ i, η i * c₁.occVec i`. -/
theorem sum_occVec_mul_le_of_le_of_antitone {N d : ℕ} {c₁ c₂ : OrbitalConfig N d}
    (hle : c₁ ≤ c₂) {η : Fin d → ℝ} (hη : Antitone η) :
    ∑ i : Fin d, η i * c₂.occVec i ≤ ∑ i : Fin d, η i * c₁.occVec i := by
  rw [← c₁.sum_h_tuple_eq_sum_occVec_mul η, ← c₂.sum_h_tuple_eq_sum_occVec_mul η]
  exact Finset.sum_le_sum fun a _ ↦ hη (hle a)

/-- For strictly antitone `η`, `c₁ < c₂` implies strict inequality on `occVec` pairings. -/
theorem sum_occVec_mul_lt_of_lt_of_strictAnti {N d : ℕ} {c₁ c₂ : OrbitalConfig N d}
    (hlt : c₁ < c₂) {η : Fin d → ℝ} (hη : StrictAnti η) :
    ∑ i : Fin d, η i * c₂.occVec i < ∑ i : Fin d, η i * c₁.occVec i := by
  rw [← c₁.sum_h_tuple_eq_sum_occVec_mul η, ← c₂.sum_h_tuple_eq_sum_occVec_mul η]
  obtain ⟨hle, a₀, ha₀⟩ := orbitalConfig_lt_iff.mp hlt
  exact Finset.sum_lt_sum (fun a _ ↦ hη.antitone (hle a)) ⟨a₀, Finset.mem_univ a₀, hη ha₀⟩

/-- Transposition of two spatial orbital occupancies of an `OrbitalConfig`. -/
def OrbitalConfig.swapOcc {N d : ℕ} (c : OrbitalConfig N d) (i j : Fin d) : OrbitalConfig N d :=
  OrbitalConfig.ofOcc (c.occ ∘ Equiv.swap i j)
    (fun k ↦ c.occ_le_two (Equiv.swap i j k))
    (by have h := Equiv.sum_comp (Equiv.swap i j) c.occ; simpa [c.sum_occ] using h)

/-- Occupation numbers of `c.swapOcc i j`. -/
@[simp]
theorem OrbitalConfig.swapOcc_occ {N d : ℕ} (c : OrbitalConfig N d) (i j k : Fin d) :
    (c.swapOcc i j).occ k = c.occ (Equiv.swap i j k) :=
  OrbitalConfig.occ_ofOcc (c.occ ∘ Equiv.swap i j) (fun _ ↦ c.occ_le_two _) _ k

/-- Involution law for `OrbitalConfig.swapOcc`. -/
@[simp]
theorem OrbitalConfig.swapOcc_swapOcc {N d : ℕ} (c : OrbitalConfig N d) (i j : Fin d) :
    (c.swapOcc i j).swapOcc i j = c :=
  OrbitalConfig.occ_injective (funext fun k ↦ by
    simp [c.swapOcc_occ, (c.swapOcc i j).swapOcc_occ])

private lemma sum_Iic_swapOcc_helper {d : ℕ} {i j k : Fin d} (hij : i < j) (f : Fin d → ℕ) :
    ∑ m ∈ Finset.Iic k, f m =
      (∑ m ∈ (Finset.Iic k).erase i |>.erase j, f m) +
        (if i ≤ k then f i else 0) + (if j ≤ k then f j else 0) := by
  by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
  · rw [← Finset.add_sum_erase _ f (Finset.mem_Iic.mpr hik),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_Iic.mpr hjk⟩)]
    simp [hik, hjk]
    ring
  · rw [Finset.erase_eq_of_notMem (fun h ↦ hjk (Finset.mem_Iic.mp (Finset.mem_erase.mp h).2)),
      ← Finset.add_sum_erase _ f (Finset.mem_Iic.mpr hik)]
    simp [hik, hjk]
    ring
  · exact absurd (hij.le.trans hjk) hik
  · rw [Finset.erase_eq_of_notMem (fun h ↦ hjk (Finset.mem_Iic.mp (Finset.mem_erase.mp h).2)),
      Finset.erase_eq_of_notMem (fun h ↦ hik (Finset.mem_Iic.mp h))]
    simp [hik, hjk]

/-- Swapping two orbitals `i < j` with `c.occ i < c.occ j` moves strictly down in the poset. -/
theorem OrbitalConfig.swapOcc_lt_of_occ_lt {N d : ℕ} {c : OrbitalConfig N d}
    {i j : Fin d} (hij : i < j) (hocc : c.occ i < c.occ j) : c.swapOcc i j < c := by
  have hle : c.swapOcc i j ≤ c := by
    rw [orbitalConfig_le_iff_prefixSum_occ_ge]
    intro k
    rw [sum_Iic_swapOcc_helper hij c.occ, sum_Iic_swapOcc_helper hij (c.swapOcc i j).occ]
    have hrest : ∑ m ∈ (Finset.Iic k).erase i |>.erase j, c.occ m =
        ∑ m ∈ (Finset.Iic k).erase i |>.erase j, (c.swapOcc i j).occ m :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [OrbitalConfig.swapOcc_occ, Equiv.swap_apply_of_ne_of_ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1]
    rw [hrest, OrbitalConfig.swapOcc_occ, OrbitalConfig.swapOcc_occ,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k <;> simp [hik, hjk] <;> omega
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h0 := congrFun (congrArg OrbitalConfig.occ heq) i
  rw [OrbitalConfig.swapOcc_occ, Equiv.swap_apply_left] at h0
  omega

end OrbitalConfig

section SourceErratum

/-- The total-index-sum relation written at line 358 of `w-spin-v5quantum.tex`:
`c₁ ≤_sum c₂ ↔ ∑ a, (c₁.tuple a).1 ≤ ∑ a, (c₂.tuple a).1`. -/
def sumOrder {N d : ℕ} (c₁ c₂ : OrbitalConfig N d) : Prop :=
  ∑ a : Fin N, (c₁.tuple a).1 ≤ ∑ a : Fin N, (c₂.tuple a).1

/-- Definitional expansion of `sumOrder`. -/
theorem sumOrder_def {N d : ℕ} (c₁ c₂ : OrbitalConfig N d) :
    sumOrder c₁ c₂ ↔ ∑ a : Fin N, (c₁.tuple a).1 ≤ ∑ a : Fin N, (c₂.tuple a).1 := by
  rw [sumOrder]

/-- **Discrepancy disproof (line 358 of `w-spin-v5quantum.tex`)**: the total-sum relation `sumOrder`
is not a partial order (fails antisymmetry) and disagrees with monotone single-particle energy
ordering, witnessed explicitly on configurations in `OrbitalConfig 6 6` (`S = 0`) and
`OrbitalConfig 7 7` (`S = 3/2`):
* `(1,1,2,2,4,4)` and `(1,1,2,2,3,5)` have equal total index sum `14`, are distinct and
  componentwise incomparable, and `sumOrder` holds symmetrically;
* `(1,1,2,2,4,4)` has strictly smaller total index sum `14 < 15` than `(1,1,2,3,3,5)` yet
  strictly larger energy under the monotone spectrum `(0,0,0,1,1,1)`;
* `(1,1,2,3,3,4,5)` and `(1,1,2,2,3,4,6)` have equal total index sum `19`, are distinct and
  componentwise incomparable, and invert order across monotone energy spectra. -/
theorem erratum_sumOrder_not_antisymmetric_and_violates_energy :
    (∃ (c₆₁ c₆₂ c₆₃ : OrbitalConfig 6 6) (h₆ : Fin 6 → ℝ),
      c₆₁ ≠ c₆₂ ∧ sumOrder c₆₁ c₆₂ ∧ sumOrder c₆₂ c₆₁ ∧ ¬ (c₆₁ ≤ c₆₂) ∧ ¬ (c₆₂ ≤ c₆₁) ∧
      sumOrder c₆₁ c₆₃ ∧ ¬ sumOrder c₆₃ c₆₁ ∧ ¬ (c₆₁ ≤ c₆₃) ∧ Monotone h₆ ∧
      ∑ a, h₆ (c₆₃.tuple a) < ∑ a, h₆ (c₆₁.tuple a)) ∧
    (∃ (c₇₁ c₇₂ : OrbitalConfig 7 7) (h₇ : Fin 7 → ℝ),
      c₇₁ ≠ c₇₂ ∧ sumOrder c₇₁ c₇₂ ∧ sumOrder c₇₂ c₇₁ ∧ ¬ (c₇₁ ≤ c₇₂) ∧ ¬ (c₇₂ ≤ c₇₁) ∧
      Monotone h₇ ∧ ∑ a, h₇ (c₇₂.tuple a) < ∑ a, h₇ (c₇₁.tuple a)) := by
  let c₆₁ : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 3, 3], by decide, by decide⟩
  let c₆₂ : OrbitalConfig 6 6 := ⟨![0, 0, 1, 1, 2, 4], by decide, by decide⟩
  let c₆₃ : OrbitalConfig 6 6 := ⟨![0, 0, 1, 2, 2, 4], by decide, by decide⟩
  let h₆ : Fin 6 → ℝ := ![0, 0, 0, 1, 1, 1]
  let c₇₁ : OrbitalConfig 7 7 := ⟨![0, 0, 1, 2, 2, 3, 4], by decide, by decide⟩
  let c₇₂ : OrbitalConfig 7 7 := ⟨![0, 0, 1, 1, 2, 3, 5], by decide, by decide⟩
  let h₇ : Fin 7 → ℝ := ![0, 0, 1, 1, 1, 1, 1]
  refine ⟨⟨c₆₁, c₆₂, c₆₃, h₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨c₇₁, c₇₂, h₇, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h; have h4 := congrFun (congrArg OrbitalConfig.tuple h) 4; simp [c₆₁, c₆₂] at h4
  · rw [sumOrder_def]; decide
  · rw [sumOrder_def]; decide
  · intro h; have h4 := h 4; simp [c₆₁, c₆₂] at h4
  · intro h; have h5 := h 5; simp [c₆₁, c₆₂] at h5
  · rw [sumOrder_def]; decide
  · rw [sumOrder_def]; decide
  · intro h; have h4 := h 4; simp [c₆₁, c₆₃] at h4
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [h₆]
  · norm_num [Fin.sum_univ_six, c₆₁, c₆₃, h₆]
  · intro h; have h3 := congrFun (congrArg OrbitalConfig.tuple h) 3; simp [c₇₁, c₇₂] at h3
  · rw [sumOrder_def]; decide
  · rw [sumOrder_def]; decide
  · intro h; have h3 := h 3; simp [c₇₁, c₇₂] at h3
  · intro h; have h6 := h 6; simp [c₇₁, c₇₂] at h6
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [h₇]
  · norm_num [Fin.sum_univ_seven, c₇₁, c₇₂, h₇]

end SourceErratum

end Papers.arxiv_2412_01805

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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2412_01805.LineupPolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Singlet Orbital Configuration Poset (`S = 0`)

Formalization of the singlet (`S = 0`) orbital configuration poset up to excitation level `3` in
Section 4.4, Figure 4, and Appendix A.2 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2412_01805.patchOcc`, `mkSingletCfg`, `singletState`: patch constructors and
  singlet spin-validity/multiplicity criteria (`singlet_spin_zero`, `singlet_spin_two`).
* `Papers.arxiv_2412_01805.cfgC0`–`cfgC3e` and `cfgC0_spin`–`cfgC3e_spin`: level `0`–`3`
  singlet configurations and spin-validity (`10` canonical configurations).
* `Papers.arxiv_2412_01805.cfgC0_le`, `cfgC1_le_of_ne_cfgC0`, `cfgC2_cover_of_gt_cfgC1`,
  `cfgC3_cover_of_gt_cfgC2a`–`c`, `singlet_strict_order`, `singlet_r3_strict_order`,
  `singlet_r4_strict_order`: Hasse lower bounds, cover relations, and strict poset orderings.
* `Papers.arxiv_2412_01805.ηOfG`, `ηOfG_strictAnti`, `sum_ηOfG_mul_occVec`: chamber duals.

## Source correspondence

`w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 4.4, Figure 4, and Appendix A.2.

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

section SingletConfigs

/-- Number of indices in `Fin d` strictly below `m`. -/
theorem card_filter_lt (d m : ℕ) :
    (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card = min m d := by
  have hbij : (Finset.univ.filter fun i : Fin d ↦ i.1 < m) =
      Finset.univ.map (Fin.castLEEmb (min_le_right m d)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, Nat.lt_min.mpr ⟨hi, i.2⟩⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ (Nat.lt_min.mp j.2).1⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- Patch occupation vector: `2` below `m`, `a` on `[m, m + k)`, and `0` above. -/
def patchOcc (d m k : ℕ) (a : Fin k → ℕ) (i : Fin d) : ℕ :=
  if i.1 < m then 2 else ∑ j : Fin k, if i.1 = m + j.1 then a j else 0

/-- Definitional expansion of `patchOcc`. -/
theorem patchOcc_def (d m k : ℕ) (a : Fin k → ℕ) :
    patchOcc d m k a =
      fun i ↦ if i.1 < m then 2 else ∑ j : Fin k, if i.1 = m + j.1 then a j else 0 := by
  delta patchOcc; rfl

/-- Evaluation of `patchOcc` below `m`. -/
theorem patchOcc_eq_of_lt {d m k : ℕ} (a : Fin k → ℕ) {i : Fin d} (h : i.1 < m) :
    patchOcc d m k a i = 2 := by simp [patchOcc, h]

/-- Evaluation of `patchOcc` inside `[m, m + k)`. -/
theorem patchOcc_eq_of_add {d m k : ℕ} (a : Fin k → ℕ) {i : Fin d} {j : Fin k}
    (h : i.1 = m + j.1) : patchOcc d m k a i = a j := by
  have him : ¬ i.1 < m := by omega
  simp only [patchOcc, ite_eq_right_iff.mpr fun h' ↦ absurd h' him]
  rw [Finset.sum_eq_single j
    (fun _ _ hj' ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by omega)) hj')
    (fun h' ↦ absurd (Finset.mem_univ j) h'), ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Evaluation of `patchOcc` at or above `m + k`. -/
theorem patchOcc_eq_zero_of_ge {d m k : ℕ} (a : Fin k → ℕ) {i : Fin d}
    (h : m + k ≤ i.1) : patchOcc d m k a i = 0 := by
  have him : ¬ i.1 < m := by omega
  simp only [patchOcc, ite_eq_right_iff.mpr fun h' ↦ absurd h' him]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun _ ↦ by have := j.2; omega

/-- Every entry of `patchOcc` is at most `2` when `a ≤ 2`. -/
theorem patchOcc_le_two {d m k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, a j ≤ 2) (i : Fin d) :
    patchOcc d m k a i ≤ 2 := by
  rcases lt_or_ge i.1 m with h | h
  · rw [patchOcc_eq_of_lt a h]
  · rcases lt_or_ge i.1 (m + k) with hik | hik
    · rw [patchOcc_eq_of_add a (j := ⟨i.1 - m, by omega⟩) (by dsimp; omega)]; exact ha _
    · rw [patchOcc_eq_zero_of_ge a hik]; exact Nat.zero_le 2

/-- Dependent-branch form of `patchOcc`. -/
theorem patchOcc_eq_dite {d m k : ℕ} (a : Fin k → ℕ) (i : Fin d) :
    patchOcc d m k a i =
      if i.1 < m then 2 else if h : i.1 - m < k then a ⟨i.1 - m, h⟩ else 0 := by
  rcases lt_or_ge i.1 m with h | h
  · simp [patchOcc_eq_of_lt a h, h]
  · rcases lt_or_ge (i.1 - m) k with hk | hk
    · rw [patchOcc_eq_of_add a (j := ⟨i.1 - m, hk⟩) (by dsimp; omega)]
      simp [Nat.not_lt.mpr h, hk]
    · rw [patchOcc_eq_zero_of_ge a (by omega)]; simp [Nat.not_lt.mpr h, Nat.not_lt.mpr hk]

/-- Additive splitting of `patchOcc` into its doubly occupied prefix and patch sum. -/
theorem patchOcc_split {d m k : ℕ} (a : Fin k → ℕ) (i : Fin d) :
    patchOcc d m k a i =
      (if i.1 < m then 2 else 0) + ∑ j : Fin k, if i.1 = m + j.1 then a j else 0 := by
  simp only [patchOcc]; split_ifs with h
  · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero]
  · ring

/-- Total sum of `patchOcc` when `m + k ≤ d`. -/
theorem patchOcc_sum {d m k : ℕ} {a : Fin k → ℕ} (hmk : m + k ≤ d) :
    ∑ i : Fin d, patchOcc d m k a i = 2 * m + ∑ j : Fin k, a j := by
  simp_rw [patchOcc_split, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_filter_lt,
      min_eq_left (by omega), smul_eq_mul, mul_comm]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    let idx : Fin d := ⟨m + j.1, by have := j.2; omega⟩
    have hid : ∀ i : Fin d, (if i.1 = m + j.1 then a j else 0) = if i = idx then a j else 0 :=
      fun i ↦ by simp [idx, Fin.ext_iff]
    simp only [hid, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Prefix sum of `patchOcc` up to `r : Fin d`. -/
theorem patchOcc_sum_Iic {d m k : ℕ} {a : Fin k → ℕ} (hmk : m + k ≤ d) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, patchOcc d m k a i =
      2 * min (r.1 + 1) m + ∑ j : Fin k, if m + j.1 ≤ r.1 then a j else 0 := by
  simp_rw [patchOcc_split, Finset.sum_add_distrib]; congr 1
  · have hfilt : (Finset.Iic r).filter (fun i : Fin d ↦ i.1 < m) =
        Finset.univ.filter (fun i : Fin d ↦ i.1 < min (r.1 + 1) m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def, Finset.mem_univ, true_and]
      omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, card_filter_lt,
      min_eq_left (by have := r.2; omega), smul_eq_mul, mul_comm]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    let idx : Fin d := ⟨m + j.1, by have := j.2; omega⟩
    have hid : ∀ i : Fin d, (if i.1 = m + j.1 then a j else 0) = if i = idx then a j else 0 :=
      fun i ↦ by simp [idx, Fin.ext_iff]
    simp only [hid, Finset.sum_ite_eq']; simp [idx, Fin.le_def]

/-- Construct an `OrbitalConfig N d` from a `patchOcc` specification. -/
def mkSingletCfg {N d : ℕ} (m k : ℕ) (a : Fin k → ℕ) (hmk : m + k ≤ d)
    (ha : ∀ j, a j ≤ 2) (hsum : 2 * m + ∑ j : Fin k, a j = N) : OrbitalConfig N d :=
  OrbitalConfig.ofOcc (patchOcc d m k a) (patchOcc_le_two ha) ((patchOcc_sum hmk).trans hsum)

/-- Definitional expansion of `mkSingletCfg`. -/
theorem mkSingletCfg_def {N d : ℕ} (m k : ℕ) (a : Fin k → ℕ) (hmk : m + k ≤ d)
    (ha : ∀ j, a j ≤ 2) (hsum : 2 * m + ∑ j : Fin k, a j = N) :
    mkSingletCfg m k a hmk ha hsum =
      OrbitalConfig.ofOcc (patchOcc d m k a) (patchOcc_le_two ha)
        ((patchOcc_sum hmk).trans hsum) := by delta mkSingletCfg; rfl

/-- Occupation counts of `mkSingletCfg` recover `patchOcc`. -/
theorem mkSingletCfg_occ {N d m k : ℕ} {a : Fin k → ℕ} (hmk : m + k ≤ d)
    (ha : ∀ j, a j ≤ 2) (hsum : 2 * m + ∑ j : Fin k, a j = N) (i : Fin d) :
    (mkSingletCfg m k a hmk ha hsum).occ i = patchOcc d m k a i := OrbitalConfig.occ_ofOcc _ _ _ i

/-- Closed-shell configuration (`occ ≠ 1` everywhere) has singlet spin multiplicity `1`. -/
theorem singlet_spin_zero {N d : ℕ} {c : OrbitalConfig N d} (h0 : ∀ i : Fin d, c.occ i ≠ 1) :
    c.unpairedCount = 0 ∧ c.IsSpinValid 0 ∧ spinMultiplicity 0 c = 1 := by
  have hu : c.unpairedCount = 0 := by
    rw [OrbitalConfig.unpairedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ h0 i
  have hv : c.IsSpinValid 0 := by rw [OrbitalConfig.isSpinValid_def, hu]; exact ⟨le_rfl, by simp⟩
  exact ⟨hu, hv, by rw [spinMultiplicity_eq_choose_sub hv, hu]; simp⟩

/-- Configuration with exactly two unpaired orbitals `p < q` has singlet multiplicity `1`. -/
theorem singlet_spin_two {N d : ℕ} {c : OrbitalConfig N d} {p q : ℕ}
    (hpq : p < q) (hq : q < d) (h1 : ∀ i : Fin d, c.occ i = 1 ↔ i.1 = p ∨ i.1 = q) :
    c.unpairedCount = 2 ∧ c.IsSpinValid 0 ∧ spinMultiplicity 0 c = 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ c.occ i = 1) = {⟨p, by omega⟩, ⟨q, hq⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, h1 i, Fin.ext_iff]
  have hu : c.unpairedCount = 2 := by
    rw [OrbitalConfig.unpairedCount_def, hfilt,
      Finset.card_pair fun h ↦ hpq.ne (congrArg Fin.val h)]
  have hv : c.IsSpinValid 0 := by
    rw [OrbitalConfig.isSpinValid_def, hu]; exact ⟨Nat.zero_le 2, by decide⟩
  exact ⟨hu, hv, by rw [spinMultiplicity_eq_choose_sub hv, hu]; decide⟩

/-- `patchOcc` has no singly occupied orbitals when `a j ≠ 1` for all `j`. -/
theorem patchOcc_unpaired_empty {d m k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, a j ≠ 1) (i : Fin d) :
    patchOcc d m k a i ≠ 1 := by
  rcases lt_or_ge i.1 m with h | h
  · rw [patchOcc_eq_of_lt a h]; decide
  · rcases lt_or_ge i.1 (m + k) with hik | hik
    · rw [patchOcc_eq_of_add a (j := ⟨i.1 - m, by omega⟩) (by dsimp; omega)]; exact ha _
    · rw [patchOcc_eq_zero_of_ge a hik]; decide

/-- `patchOcc` has singly occupied orbitals iff `i.1 = m + j₁.1` or `i.1 = m + j₂.1`. -/
theorem patchOcc_unpaired_two {d m k : ℕ} {a : Fin k → ℕ} {j₁ j₂ : Fin k}
    (ha1 : a j₁ = 1) (ha2 : a j₂ = 1) (ha_other : ∀ j, j ≠ j₁ → j ≠ j₂ → a j ≠ 1) (i : Fin d) :
    patchOcc d m k a i = 1 ↔ i.1 = m + j₁.1 ∨ i.1 = m + j₂.1 := by
  rcases lt_or_ge i.1 m with h | h
  · rw [patchOcc_eq_of_lt a h]
    exact ⟨fun h1 ↦ absurd h1 (by decide), fun h2 ↦ by rcases h2 with _ | _ <;> omega⟩
  · rcases lt_or_ge i.1 (m + k) with hik | hik
    · let j₀ : Fin k := ⟨i.1 - m, by omega⟩
      have hij : i.1 = m + j₀.1 := by dsimp [j₀]; omega
      rw [patchOcc_eq_of_add a hij]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · by_contra hn; rw [not_or] at hn
        exact ha_other j₀ (fun e ↦ hn.1 (by rw [hij, e])) (fun e ↦ hn.2 (by rw [hij, e])) h1
      · rcases h2 with e | e
        · rw [show j₀ = j₁ from Fin.ext (by omega)]; exact ha1
        · rw [show j₀ = j₂ from Fin.ext (by omega)]; exact ha2
    · rw [patchOcc_eq_zero_of_ge a hik]
      exact ⟨fun h1 ↦ absurd h1 (by decide), fun h2 ↦ by
        rcases h2 with _ | _ <;> [have := j₁.2; have := j₂.2] <;> omega⟩

/-- Singlet `SpinConfigState`s with equal underlying `OrbitalConfig` and multiplicity `1` agree. -/
theorem spinState_eq_of_cfg_eq {N d : ℕ} {s₁ s₂ : SpinConfigState N 0 d}
    (hcfg : s₁.1.1 = s₂.1.1) (hm : spinMultiplicity 0 s₂.1.1 = 1) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨c₁, hc₁⟩, m₁⟩; rcases s₂ with ⟨⟨c₂, hc₂⟩, m₂⟩
  dsimp at hcfg hm; subst hcfg
  have h1 : m₁.1 = 0 := by have h : m₁.1 < 1 := hm ▸ m₁.2; omega
  have h2 : m₂.1 = 0 := by have h : m₂.1 < 1 := hm ▸ m₂.2; omega
  exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (h1.trans h2.symm))

/-- Unique `SpinConfigState N 0 d` built from a singlet configuration of multiplicity `1`. -/
def singletState {N d : ℕ} (c : OrbitalConfig N d) (hc : c.IsSpinValid 0)
    (hm : spinMultiplicity 0 c = 1) : SpinConfigState N 0 d :=
  ⟨⟨c, hc⟩, ⟨0, by rw [hm]; exact Nat.one_pos⟩⟩

/-- Definitional expansion of `singletState`. -/
theorem singletState_def {N d : ℕ} (c : OrbitalConfig N d) (hc : c.IsSpinValid 0)
    (hm : spinMultiplicity 0 c = 1) :
    singletState c hc hm = ⟨⟨c, hc⟩, ⟨0, by rw [hm]; exact Nat.one_pos⟩⟩ := by
  show singletState c hc hm = _
  delta singletState
  rfl

/-- Underlying `OrbitalConfig` of `singletState c hc hm` is `c`. -/
@[simp]
theorem singletState_cfg {N d : ℕ} (c : OrbitalConfig N d) (hc : c.IsSpinValid 0)
    (hm : spinMultiplicity 0 c = 1) : (singletState c hc hm).1.1 = c := by
  rw [singletState_def c hc hm]

/-- Monotonicity of `∑ i ∈ Finset.Iic r, f i` for `ℕ`-valued `f`. -/
private lemma sum_Iic_mono_nat {d : ℕ} {r₁ r₂ : Fin d} (hle : r₁.1 ≤ r₂.1) (f : Fin d → ℕ) :
    ∑ i ∈ Finset.Iic r₁, f i ≤ ∑ i ∈ Finset.Iic r₂, f i :=
  Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr (Fin.le_def.mpr hle))

/-- Prefix sum up to `r` of `c.occ` is at most `2 * (r.1 + 1)`. -/
theorem sum_Iic_occ_le_two_mul {N d : ℕ} (c : OrbitalConfig N d) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, c.occ i ≤ 2 * (r.1 + 1) := by
  calc ∑ i ∈ Finset.Iic r, c.occ i ≤ ∑ _i ∈ Finset.Iic r, 2 :=
        Finset.sum_le_sum fun i _ ↦ c.occ_le_two i
    _ = 2 * (r.1 + 1) := by rw [Finset.sum_const, Fin.card_Iic, smul_eq_mul, mul_comm]

/-- Prefix sum up to `r` of `c.occ` is at most `N`. -/
theorem sum_Iic_occ_le_N {N d : ℕ} (c : OrbitalConfig N d) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, c.occ i ≤ N :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq c.sum_occ

/-- Saturated prefix sum `2 * (r.1 + 1)` forces `c.occ i = 2` for all `i ≤ r`. -/
theorem occ_eq_two_of_sum_Iic_eq {N d : ℕ} {c : OrbitalConfig N d} {r : Fin d}
    (hr : ∑ i ∈ Finset.Iic r, c.occ i = 2 * (r.1 + 1)) {i : Fin d} (hi : i ≤ r) :
    c.occ i = 2 := by
  have hsum0 : ∑ j ∈ Finset.Iic r, (2 - c.occ j) = 0 := by
    have hadd : ∑ j ∈ Finset.Iic r, ((2 - c.occ j) + c.occ j) = 2 * (r.1 + 1) := by
      rw [Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (c.occ_le_two j),
        Finset.sum_const, Fin.card_Iic, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, hr] at hadd; omega
  have hi0 := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_Iic.mpr hi)
  have hle := c.occ_le_two i; omega

/-- Full prefix sum `N` up to `r` forces `c.occ i = 0` for all `r < i`. -/
theorem occ_eq_zero_of_sum_Iic_eq_N {N d : ℕ} {c : OrbitalConfig N d} {r : Fin d}
    (hr : ∑ i ∈ Finset.Iic r, c.occ i = N) {i : Fin d} (hi : r < i) : c.occ i = 0 := by
  have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.Iic r)) (f := c.occ)
  rw [c.sum_occ, hr] at hsplit
  have hs0 : ∑ j ∈ Finset.univ \ Finset.Iic r, c.occ j = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hs0) i
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hi.not_ge (Finset.mem_Iic.mp h)⟩)

/-- Pin a prefix sum at `r₀` when `c` dominates `cfg₁` and fails to dominate `cfg₂`. -/
theorem sum_Iic_eq_of_not_le_patchDrop {N d m₁ k₁ m₂ k₂ : ℕ} {a₁ : Fin k₁ → ℕ}
    {a₂ : Fin k₂ → ℕ} (hm₁ : m₁ + k₁ ≤ d) (ha₁ : ∀ j, a₁ j ≤ 2) (hs₁ : 2 * m₁ + ∑ j, a₁ j = N)
    (hm₂ : m₂ + k₂ ≤ d) (ha₂ : ∀ j, a₂ j ≤ 2) (hs₂ : 2 * m₂ + ∑ j, a₂ j = N)
    {c : OrbitalConfig N d} (hle : mkSingletCfg m₁ k₁ a₁ hm₁ ha₁ hs₁ ≤ c)
    (hnot : ¬ mkSingletCfg m₂ k₂ a₂ hm₂ ha₂ hs₂ ≤ c) {r₀ : ℕ}
    (hdiff : ∀ r : Fin d, ∑ i ∈ Finset.Iic r, patchOcc d m₂ k₂ a₂ i =
      if r.1 = r₀ then ∑ i ∈ Finset.Iic r, patchOcc d m₁ k₁ a₁ i - 1
      else ∑ i ∈ Finset.Iic r, patchOcc d m₁ k₁ a₁ i) :
    ∀ r : Fin d, r.1 = r₀ → ∑ i ∈ Finset.Iic r, c.occ i =
      ∑ i ∈ Finset.Iic r, patchOcc d m₁ k₁ a₁ i := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge] at hle hnot; simp_rw [mkSingletCfg_occ] at hle hnot
  obtain ⟨r₁, hr₁⟩ := not_forall.mp hnot; rw [hdiff r₁] at hr₁
  by_cases hrr : r₁.1 = r₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrr h] at hr₁
    have hle1 := hle r₁; intro r hr; rw [show r = r₁ from Fin.ext (hr.trans hrr.symm)]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrr] at hr₁; exact absurd (hle r₁) hr₁

/-- Upper bound `c ≤ mkSingletCfg m k a` from equality of prefix sums on `[m, m + k)`. -/
theorem le_mkSingletCfg_of_sum_Iic_eq {N d m k : ℕ} {a : Fin k → ℕ}
    (hk : 1 ≤ k) (hmk : m + k ≤ d) (ha : ∀ j, a j ≤ 2) (hsum : 2 * m + ∑ j, a j = N)
    {c : OrbitalConfig N d}
    (hm : ∀ _hm0 : 0 < m, ∀ r : Fin d, r.1 = m - 1 → ∑ i ∈ Finset.Iic r, c.occ i = 2 * m)
    (hj : ∀ j : Fin k, ∀ r : Fin d, r.1 = m + j.1 →
      ∑ i ∈ Finset.Iic r, c.occ i = ∑ i ∈ Finset.Iic r, patchOcc d m k a i) :
    c ≤ mkSingletCfg m k a hmk ha hsum := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]; intro r
  rcases lt_or_ge r.1 m with hrm | hrm
  · have hm0 : 0 < m := by omega
    have hc2 : ∀ i ∈ Finset.Iic r, c.occ i = 2 := fun i hi ↦ occ_eq_two_of_sum_Iic_eq
      (r := ⟨m - 1, by omega⟩)
      (by simpa [Nat.sub_add_cancel hm0] using hm hm0 ⟨m - 1, by omega⟩ rfl)
      ((Finset.mem_Iic.mp hi).trans (Fin.le_def.mpr (by change r.1 ≤ m - 1; omega)))
    rw [Finset.sum_congr rfl hc2, Finset.sum_const, Fin.card_Iic, smul_eq_mul, mul_comm]
    exact sum_Iic_occ_le_two_mul _ r
  · rcases lt_or_ge r.1 (m + k) with hrk | hrk
    · simp_rw [mkSingletCfg_occ]; exact (hj ⟨r.1 - m, by omega⟩ r (by dsimp; omega)).ge
    · have hlast : ∑ i ∈ Finset.Iic (⟨m + (k - 1), by omega⟩ : Fin d), c.occ i = N := by
        rw [hj ⟨k - 1, by omega⟩ ⟨m + (k - 1), by omega⟩ rfl, patchOcc_sum_Iic hmk]
        have hall : ∑ l : Fin k, (if m + l.1 ≤ m + (k - 1) then a l else 0) = ∑ l, a l :=
          Finset.sum_congr rfl fun l _ ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (by have := l.2; omega) h
        dsimp; rw [min_eq_right (by omega), hall, hsum]
      have hsub :=
        sum_Iic_mono_nat (r₁ := ⟨m + (k - 1), by omega⟩) (r₂ := r) (by dsimp; omega) c.occ
      exact (sum_Iic_occ_le_N _ r).trans (by omega)

/-- Ground singlet configuration `c₀ = (1,1,...,N/2,N/2)`. -/
def cfgC0 (N d : ℕ) (hN : Even N) (hd : N / 2 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2) 0 Fin.elim0 (by omega) (fun j ↦ Fin.elim0 j)
    (by obtain ⟨k, hk⟩ := hN; simp; omega)
/-- Definitional expansion of `cfgC0`. -/
theorem cfgC0_def (N d : ℕ) (hN : Even N) (hd : N / 2 ≤ d) :
    cfgC0 N d hN hd = mkSingletCfg (N / 2) 0 Fin.elim0 (by omega) (fun j ↦ Fin.elim0 j)
      (by obtain ⟨k, hk⟩ := hN; simp; omega) := by delta cfgC0; rfl

/-- First excited singlet configuration `c₁ = (1,1,...,N/2-1,N/2-1,N/2,N/2+1)`. -/
def cfgC1 (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 1) 2 ![1, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_two]; omega)
/-- Definitional expansion of `cfgC1`. -/
theorem cfgC1_def (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) :
    cfgC1 N d hN hN2 hd = mkSingletCfg (N / 2 - 1) 2 ![1, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_two]; omega) := by delta cfgC1; rfl

/-- Level-2 singlet configuration `c₂a` with patch `![1, 0, 1]`. -/
def cfgC2a (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 1) 3 ![1, 0, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega)
/-- Definitional expansion of `cfgC2a`. -/
theorem cfgC2a_def (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d) :
    cfgC2a N d hN hN2 hd = mkSingletCfg (N / 2 - 1) 3 ![1, 0, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega) := by delta cfgC2a; rfl

/-- Level-2 singlet configuration `c₂b` with patch `![0, 2]`. -/
def cfgC2b (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 1) 2 ![0, 2] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_two]; omega)
/-- Definitional expansion of `cfgC2b`. -/
theorem cfgC2b_def (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) :
    cfgC2b N d hN hN2 hd = mkSingletCfg (N / 2 - 1) 2 ![0, 2] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_two]; omega) := by delta cfgC2b; rfl

/-- Level-2 singlet configuration `c₂c` with patch `![1, 2, 1]`. -/
def cfgC2c (N d : ℕ) (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 2) 3 ![1, 2, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega)
/-- Definitional expansion of `cfgC2c`. -/
theorem cfgC2c_def (N d : ℕ) (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d) :
    cfgC2c N d hN hN4 hd = mkSingletCfg (N / 2 - 2) 3 ![1, 2, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega) := by delta cfgC2c; rfl

/-- Level-3 singlet configuration `c₃a` with patch `![1, 0, 0, 1]`. -/
def cfgC3a (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 3 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 1) 4 ![1, 0, 0, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_four]; omega)
/-- Definitional expansion of `cfgC3a`. -/
theorem cfgC3a_def (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 3 ≤ d) :
    cfgC3a N d hN hN2 hd = mkSingletCfg (N / 2 - 1) 4 ![1, 0, 0, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_four]; omega) := by delta cfgC3a; rfl

/-- Level-3 singlet configuration `c₃b` with patch `![0, 1, 1]`. -/
def cfgC3b (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 1) 3 ![0, 1, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega)
/-- Definitional expansion of `cfgC3b`. -/
theorem cfgC3b_def (N d : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d) :
    cfgC3b N d hN hN2 hd = mkSingletCfg (N / 2 - 1) 3 ![0, 1, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega) := by delta cfgC3b; rfl

/-- Level-3 singlet configuration `c₃c` with patch `![1, 1, 2]`. -/
def cfgC3c (N d : ℕ) (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 2) 3 ![1, 1, 2] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega)
/-- Definitional expansion of `cfgC3c`. -/
theorem cfgC3c_def (N d : ℕ) (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d) :
    cfgC3c N d hN hN4 hd = mkSingletCfg (N / 2 - 2) 3 ![1, 1, 2] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_three]; omega) := by delta cfgC3c; rfl

/-- Level-3 singlet configuration `c₃d` with patch `![1, 2, 0, 1]`. -/
def cfgC3d (N d : ℕ) (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 2) 4 ![1, 2, 0, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_four]; omega)
/-- Definitional expansion of `cfgC3d`. -/
theorem cfgC3d_def (N d : ℕ) (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d) :
    cfgC3d N d hN hN4 hd = mkSingletCfg (N / 2 - 2) 4 ![1, 2, 0, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_four]; omega) := by delta cfgC3d; rfl

/-- Level-3 singlet configuration `c₃e` with patch `![1, 2, 2, 1]`. -/
def cfgC3e (N d : ℕ) (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 1 ≤ d) : OrbitalConfig N d :=
  mkSingletCfg (N / 2 - 3) 4 ![1, 2, 2, 1] (by omega) (by decide)
    (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_four]; omega)
/-- Definitional expansion of `cfgC3e`. -/
theorem cfgC3e_def (N d : ℕ) (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 1 ≤ d) :
    cfgC3e N d hN hN6 hd = mkSingletCfg (N / 2 - 3) 4 ![1, 2, 2, 1] (by omega) (by decide)
      (by obtain ⟨k, hk⟩ := hN; simp [Fin.sum_univ_four]; omega) := by delta cfgC3e; rfl

/-- Singlet spin-validity and multiplicity `1` for `mkSingletCfg` with no unpaired patch slots. -/
theorem mkSingletCfg_spin_zero {N d m k : ℕ} {a : Fin k → ℕ} (hmk : m + k ≤ d)
    (ha : ∀ j, a j ≤ 2) (hsum : 2 * m + ∑ j, a j = N) (ha1 : ∀ j, a j ≠ 1) :
    (mkSingletCfg m k a hmk ha hsum).IsSpinValid 0 ∧
      spinMultiplicity 0 (mkSingletCfg m k a hmk ha hsum) = 1 :=
  (singlet_spin_zero fun i ↦ by rw [mkSingletCfg_occ]; exact patchOcc_unpaired_empty ha1 i).2

/-- Singlet spin-validity and multiplicity `1` for `mkSingletCfg` with two unpaired patch slots. -/
theorem mkSingletCfg_spin_two {N d m k : ℕ} {a : Fin k → ℕ} (hmk : m + k ≤ d)
    (ha : ∀ j, a j ≤ 2) (hsum : 2 * m + ∑ j, a j = N) {j₁ j₂ : Fin k} (hj : j₁.1 < j₂.1)
    (ha1 : a j₁ = 1) (ha2 : a j₂ = 1) (ha_other : ∀ j, j ≠ j₁ → j ≠ j₂ → a j ≠ 1) :
    (mkSingletCfg m k a hmk ha hsum).IsSpinValid 0 ∧
      spinMultiplicity 0 (mkSingletCfg m k a hmk ha hsum) = 1 :=
  (singlet_spin_two (p := m + j₁.1) (q := m + j₂.1) (by omega) (by have := j₂.2; omega) fun i ↦ by
    rw [mkSingletCfg_occ]; exact patchOcc_unpaired_two ha1 ha2 ha_other i).2

/-- `cfgC0` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC0_spin {N d : ℕ} (hN : Even N) (hd : N / 2 ≤ d) :
    (cfgC0 N d hN hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC0 N d hN hd) = 1 :=
  mkSingletCfg_spin_zero _ _ _ fun j ↦ Fin.elim0 j
/-- `cfgC1` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC1_spin {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) :
    (cfgC1 N d hN hN2 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC1 N d hN hN2 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 1) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> contradiction
/-- `cfgC2a` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC2a_spin {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d) :
    (cfgC2a N d hN hN2 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC2a N d hN hN2 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 2) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all
/-- `cfgC2b` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC2b_spin {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) :
    (cfgC2b N d hN hN2 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC2b N d hN hN2 hd) = 1 :=
  mkSingletCfg_spin_zero _ _ _ fun j ↦ by fin_cases j <;> decide
/-- `cfgC2c` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC2c_spin {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d) :
    (cfgC2c N d hN hN4 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC2c N d hN hN4 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 2) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all
/-- `cfgC3a` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC3a_spin {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 3 ≤ d) :
    (cfgC3a N d hN hN2 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC3a N d hN hN2 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 3) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all
/-- `cfgC3b` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC3b_spin {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d) :
    (cfgC3b N d hN hN2 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC3b N d hN hN2 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 1) (j₂ := 2) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all
/-- `cfgC3c` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC3c_spin {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d) :
    (cfgC3c N d hN hN4 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC3c N d hN hN4 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 1) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all
/-- `cfgC3d` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC3d_spin {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d) :
    (cfgC3d N d hN hN4 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC3d N d hN hN4 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 3) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all
/-- `cfgC3e` is singlet spin-valid with multiplicity `1`. -/
theorem cfgC3e_spin {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 1 ≤ d) :
    (cfgC3e N d hN hN6 hd).IsSpinValid 0 ∧ spinMultiplicity 0 (cfgC3e N d hN hN6 hd) = 1 :=
  mkSingletCfg_spin_two (j₁ := 0) (j₂ := 3) _ _ _ (by decide) (by decide) (by decide)
    fun j _ _ ↦ by fin_cases j <;> simp_all

/-- Explicit prefix sum of `patchOcc` for a length-2 patch `![a₀, a₁]`. -/
theorem patchOcc_sum_Iic_two {d m : ℕ} (a₀ a₁ : ℕ) (hm : m + 2 ≤ d) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, patchOcc d m 2 ![a₀, a₁] i =
      2 * min (r.1 + 1) m + (if m ≤ r.1 then a₀ else 0) + (if m + 1 ≤ r.1 then a₁ else 0) := by
  rw [patchOcc_sum_Iic hm, Fin.sum_univ_two]; simp [Nat.add_assoc]

/-- Explicit prefix sum of `patchOcc` for a length-3 patch `![a₀, a₁, a₂]`. -/
theorem patchOcc_sum_Iic_three {d m : ℕ} (a₀ a₁ a₂ : ℕ) (hm : m + 3 ≤ d) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, patchOcc d m 3 ![a₀, a₁, a₂] i =
      2 * min (r.1 + 1) m + (if m ≤ r.1 then a₀ else 0) + (if m + 1 ≤ r.1 then a₁ else 0) +
        (if m + 2 ≤ r.1 then a₂ else 0) := by
  rw [patchOcc_sum_Iic hm, Fin.sum_univ_three]; simp [Nat.add_assoc]

/-- Explicit prefix sum of `patchOcc` for a length-4 patch `![a₀, a₁, a₂, a₃]`. -/
theorem patchOcc_sum_Iic_four {d m : ℕ} (a₀ a₁ a₂ a₃ : ℕ) (hm : m + 4 ≤ d) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, patchOcc d m 4 ![a₀, a₁, a₂, a₃] i =
      2 * min (r.1 + 1) m + (if m ≤ r.1 then a₀ else 0) + (if m + 1 ≤ r.1 then a₁ else 0) +
        (if m + 2 ≤ r.1 then a₂ else 0) + (if m + 3 ≤ r.1 then a₃ else 0) := by
  rw [patchOcc_sum_Iic hm, Fin.sum_univ_four]; simp [Nat.add_assoc]

/-- `cfgC0` is the unique minimum in `OrbitalConfig N d`. -/
theorem cfgC0_le {N d : ℕ} (hN : Even N) (hd : N / 2 ≤ d) (c : OrbitalConfig N d) :
    cfgC0 N d hN hd ≤ c := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]; intro r
  simp_rw [cfgC0, mkSingletCfg_occ]; rw [patchOcc_sum_Iic (by omega), Fin.sum_univ_zero, add_zero]
  have h1 := sum_Iic_occ_le_two_mul c r; have h2 := sum_Iic_occ_le_N c r
  obtain ⟨k, hk⟩ := hN; omega

/-- Every configuration `c ≠ cfgC0` satisfies `cfgC1 ≤ c`. -/
theorem cfgC1_le_of_ne_cfgC0 {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    (hd : N / 2 + 1 ≤ d) {c : OrbitalConfig N d} (hne : c ≠ cfgC0 N d hN (by omega)) :
    cfgC1 N d hN hN2 hd ≤ c := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]; intro r
  simp_rw [cfgC1, mkSingletCfg_occ]; rw [patchOcc_sum_Iic_two _ _ (by omega)]
  obtain ⟨k, hk⟩ := hN
  have h1 := sum_Iic_occ_le_two_mul c r; have h2 := sum_Iic_occ_le_N c r
  by_cases hr2 : r.1 = N / 2 - 1
  · have hsum_lt : ∑ i ∈ Finset.Iic r, c.occ i ≤ N - 1 := by
      by_contra hnot; have heq : ∑ i ∈ Finset.Iic r, c.occ i = N := by omega
      apply hne; apply OrbitalConfig.occ_injective; ext i; simp_rw [cfgC0, mkSingletCfg_occ]
      rcases lt_or_ge i.1 (N / 2) with him | him
      · rw [patchOcc_eq_of_lt _ him]
        exact occ_eq_two_of_sum_Iic_eq (r := r) (by omega) (Fin.le_def.mpr (by omega))
      · rw [patchOcc_eq_zero_of_ge _ (by simp only [add_zero]; exact him)]
        exact occ_eq_zero_of_sum_Iic_eq_N heq (Fin.lt_def.mpr (by omega))
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Every configuration strictly above `cfgC1` lies above `cfgC2a`, `cfgC2b`, or `cfgC2c`. -/
theorem cfgC2_cover_of_gt_cfgC1 {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {c : OrbitalConfig N d} (hgt : cfgC1 N d hN (by omega) (by omega) < c) :
    cfgC2a N d hN (by omega) hd ≤ c ∨ cfgC2b N d hN (by omega) (by omega) ≤ c ∨
      cfgC2c N d hN hN4 (by omega) ≤ c := by
  by_contra hnot; push Not at hnot; obtain ⟨hna, hnb, hnc⟩ := hnot; obtain ⟨k, hk⟩ := id hN
  have hSa := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hna (r₀ := N / 2) fun r ↦ by
    rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)]
    split_ifs <;> omega
  have hSb := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnb (r₀ := N / 2 - 1) fun r ↦ by
    rw [patchOcc_sum_Iic_two _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)]
    split_ifs <;> omega
  have hSc := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnc (r₀ := N / 2 - 2) fun r ↦ by
    rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)]
    split_ifs <;> omega
  have hle_back : c ≤ cfgC1 N d hN (by omega) (by omega) := by
    rw [cfgC1]; refine le_mkSingletCfg_of_sum_Iic_eq (by omega) (by omega) _ _
      (fun _ r hr ↦ by
        rw [hSc r (by omega), patchOcc_sum_Iic_two _ _ (by omega)]; split_ifs <;> omega)
      fun j r hr ↦ by
        fin_cases j <;> [exact hSb r (by dsimp at hr; omega); exact hSa r (by dsimp at hr; omega)]
  exact hgt.ne (le_antisymm hgt.le hle_back)

/-- Every configuration strictly above `cfgC2a` lies above `cfgC3a`, `cfgC3b`, or `cfgC3d`. -/
theorem cfgC3_cover_of_gt_cfgC2a {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 3 ≤ d) {c : OrbitalConfig N d}
    (hgt : cfgC2a N d hN (by omega) (by omega) < c) :
    cfgC3a N d hN (by omega) hd ≤ c ∨ cfgC3b N d hN (by omega) (by omega) ≤ c ∨
      cfgC3d N d hN hN4 (by omega) ≤ c := by
  by_contra hnot; push Not at hnot; obtain ⟨hna, hnb, hnd⟩ := hnot; obtain ⟨k, hk⟩ := id hN
  have hSa := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hna (r₀ := N / 2 + 1) fun r ↦ by
    rw [patchOcc_sum_Iic_four _ _ _ _ (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]
    split_ifs <;> omega
  have hSb := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnb (r₀ := N / 2 - 1) fun r ↦ by
    rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]
    split_ifs <;> omega
  have hSd := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnd (r₀ := N / 2 - 2) fun r ↦ by
    rw [patchOcc_sum_Iic_four _ _ _ _ (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]
    split_ifs <;> omega
  have hSk : ∀ r : Fin d, r.1 = N / 2 → ∑ i ∈ Finset.Iic r, c.occ i =
      ∑ i ∈ Finset.Iic r, patchOcc d (N / 2 - 1) 3 ![1, 0, 1] i := by
    intro r hr; have h1 := (orbitalConfig_le_iff_prefixSum_occ_ge.mp hgt.le) r
    have hmono := sum_Iic_mono_nat (r₁ := ⟨N / 2 - 1, by omega⟩) (r₂ := r) (by dsimp; omega) c.occ
    have hSb1 := hSb ⟨N / 2 - 1, by omega⟩ rfl; simp_rw [cfgC2a, mkSingletCfg_occ] at h1
    rw [patchOcc_sum_Iic_three _ _ _ (by omega)] at h1 hSb1 ⊢; dsimp at hSb1; rw [hr] at h1 ⊢
    split_ifs at h1 hSb1 ⊢ <;> omega
  have hle_back : c ≤ cfgC2a N d hN (by omega) (by omega) := by
    rw [cfgC2a]; refine le_mkSingletCfg_of_sum_Iic_eq (by omega) (by omega) _ _
      (fun _ r hr ↦ by
        rw [hSd r (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]; split_ifs <;> omega)
      fun j r hr ↦ by
        fin_cases j <;> [exact hSb r (by dsimp at hr; omega);
          exact hSk r (by dsimp at hr; omega); exact hSa r (by dsimp at hr; omega)]
  exact hgt.ne (le_antisymm hgt.le hle_back)

/-- Every configuration strictly above `cfgC2b` lies above `cfgC3b` or `cfgC3c`. -/
theorem cfgC3_cover_of_gt_cfgC2b {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {c : OrbitalConfig N d}
    (hgt : cfgC2b N d hN (by omega) (by omega) < c) :
    cfgC3b N d hN (by omega) hd ≤ c ∨ cfgC3c N d hN hN4 (by omega) ≤ c := by
  by_contra hnot; push Not at hnot; obtain ⟨hnb, hnc⟩ := hnot; obtain ⟨k, hk⟩ := id hN
  have hSb := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnb (r₀ := N / 2) fun r ↦ by
    rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)]
    split_ifs <;> omega
  have hSc := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnc (r₀ := N / 2 - 2) fun r ↦ by
    rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)]
    split_ifs <;> omega
  have hSk1 : ∀ r : Fin d, r.1 = N / 2 - 1 → ∑ i ∈ Finset.Iic r, c.occ i =
      ∑ i ∈ Finset.Iic r, patchOcc d (N / 2 - 1) 2 ![0, 2] i := by
    intro r hr; have h1 := (orbitalConfig_le_iff_prefixSum_occ_ge.mp hgt.le) r
    have hmono := sum_Iic_mono_nat (r₁ := ⟨N / 2 - 2, by omega⟩) (r₂ := r) (by dsimp; omega) c.occ
    have hSc2 := hSc ⟨N / 2 - 2, by omega⟩ rfl; simp_rw [cfgC2b, mkSingletCfg_occ] at h1
    rw [patchOcc_sum_Iic_two _ _ (by omega)] at h1 hSc2 ⊢; dsimp at hSc2; rw [hr] at h1 ⊢
    split_ifs at h1 hSc2 ⊢ <;> omega
  have hle_back : c ≤ cfgC2b N d hN (by omega) (by omega) := by
    rw [cfgC2b]; refine le_mkSingletCfg_of_sum_Iic_eq (by omega) (by omega) _ _
      (fun _ r hr ↦ by
        rw [hSc r (by omega), patchOcc_sum_Iic_two _ _ (by omega)]; split_ifs <;> omega)
      fun j r hr ↦ by
        fin_cases j <;> [exact hSk1 r (by dsimp at hr; omega); exact hSb r (by dsimp at hr; omega)]
  exact hgt.ne (le_antisymm hgt.le hle_back)

/-- Every configuration strictly above `cfgC2c` lies above `cfgC3c`, `cfgC3d`, or `cfgC3e`. -/
theorem cfgC3_cover_of_gt_cfgC2c {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 2 ≤ d) {c : OrbitalConfig N d}
    (hgt : cfgC2c N d hN (by omega) (by omega) < c) :
    cfgC3c N d hN (by omega) (by omega) ≤ c ∨ cfgC3d N d hN (by omega) hd ≤ c ∨
      cfgC3e N d hN hN6 (by omega) ≤ c := by
  by_contra hnot; push Not at hnot; obtain ⟨hnc, hnd, hne⟩ := hnot; obtain ⟨k, hk⟩ := id hN
  have hSc := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnc (r₀ := N / 2 - 1) fun r ↦ by
    rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]
    split_ifs <;> omega
  have hSd := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hnd (r₀ := N / 2) fun r ↦ by
    rw [patchOcc_sum_Iic_four _ _ _ _ (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]
    split_ifs <;> omega
  have hSe := sum_Iic_eq_of_not_le_patchDrop _ _ _ _ _ _ hgt.le hne (r₀ := N / 2 - 3) fun r ↦ by
    rw [patchOcc_sum_Iic_four _ _ _ _ (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]
    split_ifs <;> omega
  have hSk2 : ∀ r : Fin d, r.1 = N / 2 - 2 → ∑ i ∈ Finset.Iic r, c.occ i =
      ∑ i ∈ Finset.Iic r, patchOcc d (N / 2 - 2) 3 ![1, 2, 1] i := by
    intro r hr; have h1 := (orbitalConfig_le_iff_prefixSum_occ_ge.mp hgt.le) r
    simp_rw [cfgC2c, mkSingletCfg_occ] at h1; let r1 : Fin d := ⟨N / 2 - 1, by omega⟩
    have hIic_eq : Finset.Iic r1 = insert r1 (Finset.Iic r) := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      dsimp [r1]; omega
    have hadd := Finset.sum_insert (s := Finset.Iic r) (a := r1) (f := c.occ)
      (by simp only [Finset.mem_Iic, Fin.le_def]; dsimp [r1]; omega)
    have hocc := c.occ_le_two r1; rw [← hIic_eq, hSc r1 rfl] at hadd
    rw [patchOcc_sum_Iic_three _ _ _ (by omega)] at h1 hadd ⊢
    rw [hr] at h1 ⊢; change _ + _ = _ at hadd; dsimp [r1] at hocc hadd
    split_ifs at h1 hadd ⊢ <;> omega
  have hle_back : c ≤ cfgC2c N d hN (by omega) (by omega) := by
    rw [cfgC2c]; refine le_mkSingletCfg_of_sum_Iic_eq (by omega) (by omega) _ _
      (fun _ r hr ↦ by
        rw [hSe r (by omega), patchOcc_sum_Iic_three _ _ _ (by omega)]; split_ifs <;> omega)
      fun j r hr ↦ by
        fin_cases j <;> [exact hSk2 r (by dsimp at hr; omega);
          exact hSc r (by dsimp at hr; omega); exact hSd r (by dsimp at hr; omega)]
  exact hgt.ne (le_antisymm hgt.le hle_back)

/-- Strict inequality `c₁ < c₂` from `c₁ ≤ c₂` and one strictly larger prefix sum of `c₁`. -/
theorem cfg_lt_of_prefixSum_gt {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} (hle : c₁ ≤ c₂)
    {r : Fin d} (hlt : ∑ i ∈ Finset.Iic r, c₂.occ i < ∑ i ∈ Finset.Iic r, c₁.occ i) : c₁ < c₂ :=
  lt_of_le_of_ne hle fun heq ↦ by subst heq; exact hlt.ne rfl

/-- Strict inequality between `mkSingletCfg` configurations from patch prefix sums. -/
theorem cfg_lt_of_patchOcc {N d m₁ k₁ m₂ k₂ : ℕ} {a₁ : Fin k₁ → ℕ} {a₂ : Fin k₂ → ℕ}
    (hm₁ : m₁ + k₁ ≤ d) (ha₁ : ∀ j, a₁ j ≤ 2) (hs₁ : 2 * m₁ + ∑ j, a₁ j = N)
    (hm₂ : m₂ + k₂ ≤ d) (ha₂ : ∀ j, a₂ j ≤ 2) (hs₂ : 2 * m₂ + ∑ j, a₂ j = N)
    (hle : ∀ r : Fin d, ∑ i ∈ Finset.Iic r, patchOcc d m₂ k₂ a₂ i ≤
      ∑ i ∈ Finset.Iic r, patchOcc d m₁ k₁ a₁ i)
    {r₀ : ℕ} (hr₀ : r₀ < d)
    (hlt : ∑ i ∈ Finset.Iic (⟨r₀, hr₀⟩ : Fin d), patchOcc d m₂ k₂ a₂ i <
      ∑ i ∈ Finset.Iic (⟨r₀, hr₀⟩ : Fin d), patchOcc d m₁ k₁ a₁ i) :
    mkSingletCfg m₁ k₁ a₁ hm₁ ha₁ hs₁ < mkSingletCfg m₂ k₂ a₂ hm₂ ha₂ hs₂ :=
  cfg_lt_of_prefixSum_gt (orbitalConfig_le_iff_prefixSum_occ_ge.mpr fun r ↦ by
    simp_rw [mkSingletCfg_occ]; exact hle r)
    (r := ⟨r₀, hr₀⟩) (by simp_rw [mkSingletCfg_occ]; exact hlt)

/-- Prefix-sum difference formula for moving one particle from `r₀` to `r₀ + 1`. -/
theorem sum_Iic_step_drop {d : ℕ} {f₁ f₂ : Fin d → ℕ} {r₀ : ℕ} (hr₀ : r₀ + 1 < d)
    (hdrop : f₂ ⟨r₀, by omega⟩ + 1 = f₁ ⟨r₀, by omega⟩)
    (hgain : f₂ ⟨r₀ + 1, hr₀⟩ = f₁ ⟨r₀ + 1, hr₀⟩ + 1)
    (hother : ∀ i : Fin d, i.1 ≠ r₀ → i.1 ≠ r₀ + 1 → f₂ i = f₁ i) (r : Fin d) :
    ∑ i ∈ Finset.Iic r, f₂ i =
      if r.1 = r₀ then ∑ i ∈ Finset.Iic r, f₁ i - 1 else ∑ i ∈ Finset.Iic r, f₁ i := by
  let a₀ : Fin d := ⟨r₀, by omega⟩; let a₁ : Fin d := ⟨r₀ + 1, hr₀⟩
  have hcast : ((∑ i ∈ Finset.Iic r, f₂ i : ℕ) : ℤ) - (∑ i ∈ Finset.Iic r, f₁ i : ℕ) =
      (if a₀ ∈ Finset.Iic r then (-1 : ℤ) else 0) +
        (if a₁ ∈ Finset.Iic r then (1 : ℤ) else 0) := by
    push_cast; rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i ∈ Finset.Iic r, (f₂ i : ℤ) - f₁ i =
        (if i = a₀ then (-1 : ℤ) else 0) + (if i = a₁ then (1 : ℤ) else 0) := fun i _ ↦ by
      by_cases h0 : i = a₀
      · subst h0; have hne : a₀ ≠ a₁ := Fin.ne_of_val_ne (by dsimp [a₀, a₁]; omega)
        simp only [↓reduceIte, hne, add_zero]; dsimp only [a₀]; omega
      · by_cases h1 : i = a₁
        · subst h1; simp only [h0, ↓reduceIte, zero_add]; dsimp only [a₁]; omega
        · simp [h0, h1, hother i (fun h ↦ h0 (Fin.ext h)) (fun h ↦ h1 (Fin.ext h))]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Iic, Fin.le_def] at hcast; dsimp only [a₀, a₁] at hcast
  have hle0 : (if r.1 = r₀ then 1 else 0) ≤ ∑ i ∈ Finset.Iic r, f₁ i := by
    split_ifs with hr
    · have hle := Finset.single_le_sum (f := f₁) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [a₀]; omega)) : a₀ ∈ Finset.Iic r)
      dsimp only [a₀] at hle; omega
    · exact Nat.zero_le _
  split_ifs at hcast ⊢ <;> omega

/-- Strict order between two `mkSingletCfg` configurations differing by one `r₀ ↦ r₀ + 1` hop. -/
theorem mkSingletCfg_lt_step {N d m₁ k₁ m₂ k₂ : ℕ} {a₁ : Fin k₁ → ℕ} {a₂ : Fin k₂ → ℕ}
    (hm₁ : m₁ + k₁ ≤ d) (ha₁ : ∀ j, a₁ j ≤ 2) (hs₁ : 2 * m₁ + ∑ j, a₁ j = N)
    (hm₂ : m₂ + k₂ ≤ d) (ha₂ : ∀ j, a₂ j ≤ 2) (hs₂ : 2 * m₂ + ∑ j, a₂ j = N)
    {r₀ : ℕ} (hr₀ : r₀ + 1 < d)
    (hdrop : patchOcc d m₂ k₂ a₂ ⟨r₀, by omega⟩ + 1 = patchOcc d m₁ k₁ a₁ ⟨r₀, by omega⟩)
    (hgain : patchOcc d m₂ k₂ a₂ ⟨r₀ + 1, hr₀⟩ = patchOcc d m₁ k₁ a₁ ⟨r₀ + 1, hr₀⟩ + 1)
    (hother : ∀ i : Fin d, i.1 ≠ r₀ → i.1 ≠ r₀ + 1 →
      patchOcc d m₂ k₂ a₂ i = patchOcc d m₁ k₁ a₁ i) :
    mkSingletCfg m₁ k₁ a₁ hm₁ ha₁ hs₁ < mkSingletCfg m₂ k₂ a₂ hm₂ ha₂ hs₂ := by
  have hdiff := sum_Iic_step_drop hr₀ hdrop hgain hother
  refine cfg_lt_of_patchOcc hm₁ ha₁ hs₁ hm₂ ha₂ hs₂ (fun r ↦ ?_) (r₀ := r₀) (by omega) ?_
  · rw [hdiff r]; split_ifs <;> omega
  · rw [hdiff ⟨r₀, by omega⟩, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hpos : patchOcc d m₁ k₁ a₁ ⟨r₀, by omega⟩ ≤
        ∑ i ∈ Finset.Iic (⟨r₀, by omega⟩ : Fin d), patchOcc d m₁ k₁ a₁ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
    omega

/-- Strict Hasse relation `cfgC0 < cfgC1`. -/
theorem singlet_strict_order {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) :
    cfgC0 N d hN (by omega) < cfgC1 N d hN hN2 hd := by
  refine cfg_lt_of_prefixSum_gt (cfgC0_le hN (by omega) _) (r := ⟨N / 2 - 1, by omega⟩) ?_
  simp_rw [cfgC0, cfgC1, mkSingletCfg_occ]
  rw [patchOcc_sum_Iic_two _ _ (by omega), patchOcc_sum_Iic (by omega), Fin.sum_univ_zero]
  obtain ⟨k, hk⟩ := hN; dsimp; split_ifs <;> omega

/-- Strict Hasse relations from `cfgC1` to `cfgC2a`, `cfgC2b`, and `cfgC2c`. -/
theorem singlet_r3_strict_order {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d) :
    cfgC1 N d hN (by omega) (by omega) < cfgC2a N d hN (by omega) hd ∧
    cfgC1 N d hN (by omega) (by omega) < cfgC2b N d hN (by omega) (by omega) ∧
    cfgC1 N d hN (by omega) (by omega) < cfgC2c N d hN hN4 (by omega) := by
  obtain ⟨k, hk⟩ := id hN
  refine ⟨cfg_lt_of_patchOcc _ _ _ _ _ _ (fun r ↦ ?_) (r₀ := N / 2) (by omega) ?_,
    cfg_lt_of_patchOcc _ _ _ _ _ _ (fun r ↦ ?_) (r₀ := N / 2 - 1) (by omega) ?_,
    cfg_lt_of_patchOcc _ _ _ _ _ _ (fun r ↦ ?_) (r₀ := N / 2 - 2) (by omega) ?_⟩ <;>
  first
  | (rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)];
     first | (dsimp; split_ifs <;> omega) | (split_ifs <;> omega))
  | (rw [patchOcc_sum_Iic_two _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega)];
     first | (dsimp; split_ifs <;> omega) | (split_ifs <;> omega))

private lemma patchOcc_at_offset {d m₀ o k : ℕ} (ho : o ≤ 3) (hm₀ : 3 ≤ m₀)
    (a : Fin k → ℕ) {i : Fin d} {t : ℕ} (hit : i.1 = m₀ - 3 + t) :
    patchOcc d (m₀ - o) k a i =
      if t + o < 3 then 2 else if h : t + o - 3 < k then a ⟨t + o - 3, h⟩ else 0 := by
  rw [patchOcc_eq_dite]
  have hlt : (i.1 < m₀ - o) ↔ (t + o < 3) := by omega
  by_cases h1 : t + o < 3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hlt.mpr h1) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · have hi1 : ¬ i.1 < m₀ - o := fun h ↦ h1 (hlt.mp h)
    have hsub : i.1 - (m₀ - o) = t + o - 3 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    simp only [hsub]

private lemma r4_edge {N d o₁ o₂ k₁ k₂ t₀ : ℕ} {a₁ : Fin k₁ → ℕ} {a₂ : Fin k₂ → ℕ}
    (ho₁ : o₁ ≤ 3) (ho₂ : o₂ ≤ 3) (hN6 : 6 ≤ N)
    (hm₁ : N / 2 - o₁ + k₁ ≤ d) (ha₁ : ∀ j, a₁ j ≤ 2) (hs₁ : 2 * (N / 2 - o₁) + ∑ j, a₁ j = N)
    (hm₂ : N / 2 - o₂ + k₂ ≤ d) (ha₂ : ∀ j, a₂ j ≤ 2) (hs₂ : 2 * (N / 2 - o₂) + ∑ j, a₂ j = N)
    (hk₁ : N / 2 - o₁ + k₁ ≤ N / 2 + 3) (hk₂ : N / 2 - o₂ + k₂ ≤ N / 2 + 3)
    (ht₀ : t₀ + 1 < 6) (hd₀ : N / 2 - 3 + t₀ + 1 < d)
    (hok : ∀ t : Fin 6,
      let v : ∀ k, ℕ → (Fin k → ℕ) → ℕ := fun k o a ↦
        if t.1 + o < 3 then 2 else if h : t.1 + o - 3 < k then a ⟨t.1 + o - 3, h⟩ else 0
      (t.1 = t₀ → v k₂ o₂ a₂ + 1 = v k₁ o₁ a₁) ∧ (t.1 = t₀ + 1 → v k₂ o₂ a₂ = v k₁ o₁ a₁ + 1) ∧
        (t.1 ≠ t₀ → t.1 ≠ t₀ + 1 → v k₂ o₂ a₂ = v k₁ o₁ a₁)) :
    mkSingletCfg (N / 2 - o₁) k₁ a₁ hm₁ ha₁ hs₁ <
      mkSingletCfg (N / 2 - o₂) k₂ a₂ hm₂ ha₂ hs₂ := by
  refine mkSingletCfg_lt_step hm₁ ha₁ hs₁ hm₂ ha₂ hs₂ (r₀ := N / 2 - 3 + t₀) hd₀
    ?_ ?_ fun i hi0 hi1 ↦ ?_
  · rw [patchOcc_at_offset ho₂ (by omega) a₂ (t := t₀) rfl,
      patchOcc_at_offset ho₁ (by omega) a₁ (t := t₀) rfl]; exact (hok ⟨t₀, by omega⟩).1 rfl
  · rw [patchOcc_at_offset ho₂ (by omega) a₂ (t := t₀ + 1) (by dsimp; omega),
      patchOcc_at_offset ho₁ (by omega) a₁ (t := t₀ + 1) (by dsimp; omega)]
    exact (hok ⟨t₀ + 1, ht₀⟩).2.1 rfl
  · rcases lt_or_ge i.1 (N / 2 - 3) with hlo | hlo
    · rw [patchOcc_eq_of_lt _ (by omega), patchOcc_eq_of_lt _ (by omega)]
    · rcases lt_or_ge i.1 (N / 2 + 3) with hhi | hhi
      · let t : Fin 6 := ⟨i.1 - (N / 2 - 3), by omega⟩
        have hit : i.1 = N / 2 - 3 + t.1 := by dsimp [t]; omega
        rw [patchOcc_at_offset ho₂ (by omega) a₂ hit, patchOcc_at_offset ho₁ (by omega) a₁ hit]
        exact (hok t).2.2 (by dsimp [t]; omega) (by dsimp [t]; omega)
      · rw [patchOcc_eq_zero_of_ge _ (by omega), patchOcc_eq_zero_of_ge _ (by omega)]

/-- All eight strict Hasse cover relations between level-2 and level-3 singlet configurations. -/
theorem singlet_r4_strict_order {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d) :
    cfgC2a N d hN (by omega) (by omega) < cfgC3a N d hN (by omega) hd ∧
    cfgC2a N d hN (by omega) (by omega) < cfgC3b N d hN (by omega) (by omega) ∧
    cfgC2a N d hN (by omega) (by omega) < cfgC3d N d hN (by omega) (by omega) ∧
    cfgC2b N d hN (by omega) (by omega) < cfgC3b N d hN (by omega) (by omega) ∧
    cfgC2b N d hN (by omega) (by omega) < cfgC3c N d hN (by omega) (by omega) ∧
    cfgC2c N d hN (by omega) (by omega) < cfgC3c N d hN (by omega) (by omega) ∧
    cfgC2c N d hN (by omega) (by omega) < cfgC3d N d hN (by omega) (by omega) ∧
    cfgC2c N d hN (by omega) (by omega) < cfgC3e N d hN hN6 (by omega) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply r4_edge (o₁ := 1) (o₂ := 1) (t₀ := 4) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 1) (o₂ := 1) (t₀ := 2) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 1) (o₂ := 2) (t₀ := 1) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 1) (o₂ := 1) (t₀ := 3) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 1) (o₂ := 2) (t₀ := 1) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 2) (o₂ := 2) (t₀ := 2) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 2) (o₂ := 2) (t₀ := 3) <;> first | exact hN6 | omega | decide
  · apply r4_edge (o₁ := 2) (o₂ := 3) (t₀ := 0) <;> first | exact hN6 | omega | decide

/-- Antitone fundamental-chamber functional built from step gaps `g : Fin (d - 1) → ℝ`. -/
def ηOfG {d : ℕ} (g : Fin (d - 1) → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin (d - 1), if i.1 ≤ j.1 then g j else 0

/-- Definitional expansion of `ηOfG`. -/
theorem ηOfG_def {d : ℕ} (g : Fin (d - 1) → ℝ) :
    ηOfG g = fun i ↦ ∑ j : Fin (d - 1), if i.1 ≤ j.1 then g j else 0 := by delta ηOfG; rfl

/-- `ηOfG g` is strictly antitone whenever every step gap `g j` is positive. -/
theorem ηOfG_strictAnti {d : ℕ} {g : Fin (d - 1) → ℝ} (hg : ∀ j, 0 < g j) :
    StrictAnti (ηOfG g) := by
  intro i₁ i₂ hij; let j₀ : Fin (d - 1) := ⟨i₁.1, by have := i₂.2; omega⟩
  refine Finset.sum_lt_sum (fun j _ ↦ by
    split_ifs with h2 h1 <;> first | exact le_rfl | exact (hg j).le |
      exact absurd (le_trans (Fin.lt_def.mp hij).le h2) h1) ⟨j₀, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Fin.lt_def.mp hij))]
  exact hg j₀

/-- Abel-summation pairing of `ηOfG g` with `c.occVec`. -/
theorem sum_ηOfG_mul_occVec {N d : ℕ} (g : Fin (d - 1) → ℝ) (c : OrbitalConfig N d) :
    ∑ i : Fin d, ηOfG g i * c.occVec i =
      ∑ j : Fin (d - 1), g j * ((∑ i ∈ Finset.Iic ⟨j.1, by omega⟩, c.occ i : ℕ) : ℝ) := by
  have hcongr : ∀ i : Fin d, ηOfG g i * c.occVec i =
      ∑ j : Fin (d - 1), if i.1 ≤ j.1 then g j * c.occVec i else 0 := fun i ↦ by
    rw [ηOfG, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  simp_rw [hcongr]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hflt : (∑ i : Fin d, if i.1 ≤ j.1 then g j * c.occVec i else 0) =
      g j * ∑ i ∈ Finset.Iic (⟨j.1, by omega⟩ : Fin d), c.occVec i := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp [Finset.mem_Iic, Fin.le_def]) fun _ _ ↦ rfl
  rw [hflt]; congr 1; simp [OrbitalConfig.occVec_apply]

end SingletConfigs

end Papers.arxiv_2412_01805

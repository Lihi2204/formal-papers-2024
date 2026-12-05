module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2406_10145.LowerSets
public import Papers.arxiv_2406_10145.NecessaryConditions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix Multi-Index Projections, Sign-Flip Dictionaries, and Admissibility Verification

Coordinate prefix projections of downward-closed multi-index sets, hierarchical rank-1 lattice
admissibility across dimensions, precomputed sign-flip dot-product dictionaries, and incremental
modular admissibility verification for reconstruction plans `0, A, B, C` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2406_10145.prefixMulti`, `Papers.arxiv_2406_10145.extendZeroNat`,
  `Papers.arxiv_2406_10145.extendZeroInt`, `Papers.arxiv_2406_10145.prefixSet`,
  `Papers.arxiv_2406_10145.prefixFinset`: coordinate prefix restrictions `\Lambda_{[j]}` and
  zero-padded extensions `(k, \mathbf{0})`.
- `Papers.arxiv_2406_10145.isLowerSet_prefixSet`,
  `Papers.arxiv_2406_10145.snoc_zero_mem_prefixSet`,
  `Papers.arxiv_2406_10145.mem_prefixSet_iff_extendZeroNat_mem`,
  `Papers.arxiv_2406_10145.mem_mirroredSet_prefixSet_iff`,
  `Papers.arxiv_2406_10145.mem_prefixFinset_one_iff`,
  `Papers.arxiv_2406_10145.mem_mirroredFinset_prefixFinset_one_iff`: lower-set preservation,
  zero-extension membership equivalences, and one-dimensional base-case characterizations.
- `Papers.arxiv_2406_10145.IsAdmissible.prefixSet`,
  `Papers.arxiv_2406_10145.IsAdmissible.prefixSet_step`,
  `Papers.arxiv_2406_10145.IsIntAdmissible.prefixSet`,
  `Papers.arxiv_2406_10145.IsIntAdmissible.prefixSet_step`,
  `Papers.arxiv_2406_10145.isAdmissible_plan0_one_iff`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_one_iff`,
  `Papers.arxiv_2406_10145.isAdmissible_planB_one_iff`,
  `Papers.arxiv_2406_10145.isAdmissible_planC_one_iff`: hierarchical admissibility across
  prefix dimensions and one-dimensional admissibility criteria.
- `Papers.arxiv_2406_10145.SignFlipDict`, `Papers.arxiv_2406_10145.signFlipDotSet`,
  `Papers.arxiv_2406_10145.signFlipDictEntry`, `Papers.arxiv_2406_10145.SignFlipDictAgrees`,
  `Papers.arxiv_2406_10145.dictionarySet`, `Papers.arxiv_2406_10145.dictionarySet_mono`,
  `Papers.arxiv_2406_10145.updateDictEntry`,
  `Papers.arxiv_2406_10145.updateDictEntry_signFlipDictEntry`: sign-flip dot-product
  dictionaries `\mathcal{D}_j(\Lambda)` and incremental coordinate extension updates.
- `Papers.arxiv_2406_10145.violatesPlanCondition`,
  `Papers.arxiv_2406_10145.admissibilityVerification`,
  `Papers.arxiv_2406_10145.admissibilityVerification_fst_eq_true_iff`,
  `Papers.arxiv_2406_10145.admissibilityVerification_snd_agrees`,
  `Papers.arxiv_2406_10145.card_aliasing_sets_planA`: modular collision verification, exact
  soundness and completeness for all four reconstruction plans, and aliasing residue set sizes.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 5.1 (`\label{sec:specialized_cbc}`, Lemma 5.2 `\label{chain_rule_lower}`,
    lines 1426–1532): prefix decompositions `\Lambda_{[j]}`, zero-extension characterizations of
    `\Lambda_{[j]}` and `\mathcal{M}(\Lambda_{[j]})`, hierarchical admissibility chain rule,
    first-iteration admissibility conditions, and dictionary sets `\mathcal{D}_j(\Lambda)`.
  - Section 5.2 (Algorithm 2 `\label{admissibility_verification}`, Table 3
    `\label{plan_conditions_complexity}`, Remark 5.3, lines 1572–1643): incremental dictionary
    value updates, per-plan modular collision tests, admissibility verification soundness and
    completeness, and cardinality formulas `\#V = \#\Lambda` and
    `\#V^* = \#\mathcal{M}(\Lambda) - \#\Lambda`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2406_10145

/-! ### 1. Prefix Multi-Index Projections and Zero-Extensions -/

/-- Restriction `x_{[j]}` of a tuple `x : Fin d → α` to its first `j` coordinates (`j ≤ d`). -/
def prefixMulti {α : Type*} {d : ℕ} (j : ℕ) (hj : j ≤ d) (x : Fin d → α) : Fin j → α :=
  fun i ↦ x (Fin.castLE hj i)

theorem prefixMulti_def {α : Type*} {d : ℕ} (j : ℕ) (hj : j ≤ d) (x : Fin d → α) :
    prefixMulti j hj x = fun i ↦ x (Fin.castLE hj i) := rfl

@[simp, grind =]
theorem prefixMulti_apply {α : Type*} {d : ℕ} (j : ℕ) (hj : j ≤ d) (x : Fin d → α) (i : Fin j) :
    prefixMulti j hj x i = x (Fin.castLE hj i) := rfl

@[simp]
theorem prefixMulti_self {α : Type*} {d : ℕ} (x : Fin d → α) : prefixMulti d le_rfl x = x := by
  ext i; simp

@[simp]
theorem prefixMulti_comp {α : Type*} {d j₁ j₂ : ℕ} (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d)
    (x : Fin d → α) :
    prefixMulti j₁ hj₁ (prefixMulti j₂ hj₂ x) = prefixMulti j₁ (le_trans hj₁ hj₂) x := by
  ext i; simp

/-- Restricting `x : Fin (j + 1) → α` to its first `j` coordinates agrees with `Fin.init x`. -/
theorem prefixMulti_eq_init {α : Type*} {j : ℕ} (x : Fin (j + 1) → α) :
    prefixMulti j (Nat.le_succ j) x = Fin.init x := by ext i; rfl

@[simp]
theorem prefixMulti_snoc {α : Type*} {j : ℕ} (x : Fin j → α) (a : α) :
    prefixMulti j (Nat.le_succ j) (Fin.snoc x a) = x := by
  ext i; exact @Fin.snoc_castSucc j (fun _ ↦ α) a x i

@[simp]
theorem snoc_prefixMulti_last {α : Type*} {j : ℕ} (x : Fin (j + 1) → α) :
    Fin.snoc (prefixMulti j (Nat.le_succ j) x) (x (Fin.last j)) = x := by
  rw [prefixMulti_eq_init]; exact Fin.snoc_init_self x

/-- Zero-padded extension `(k, \mathbf{0}) : Fin d → ℕ` of `k : Fin j → ℕ` (`j ≤ d`). -/
def extendZeroNat {j d : ℕ} (hj : j ≤ d) (k : Fin j → ℕ) : Fin d → ℕ :=
  fun i ↦ if hi : (Fin.cast (Nat.add_sub_of_le hj).symm i).1 < j then k ⟨i.1, hi⟩ else 0

theorem extendZeroNat_def {j d : ℕ} (hj : j ≤ d) (k : Fin j → ℕ) :
    extendZeroNat hj k = fun i ↦ if hi : i.1 < j then k ⟨i.1, hi⟩ else 0 := rfl

@[simp, grind =]
theorem extendZeroNat_apply {j d : ℕ} (hj : j ≤ d) (k : Fin j → ℕ) (i : Fin d) :
    extendZeroNat hj k i = if hi : i.1 < j then k ⟨i.1, hi⟩ else 0 := rfl

@[simp]
theorem prefixMulti_extendZeroNat {j d : ℕ} (hj : j ≤ d) (k : Fin j → ℕ) :
    prefixMulti j hj (extendZeroNat hj k) = k := by ext i; simp [i.isLt]

@[simp]
theorem extendZeroNat_zero {j d : ℕ} (hj : j ≤ d) : extendZeroNat hj (0 : Fin j → ℕ) = 0 := by
  ext i; simp

/-- Composing two zero-extensions agrees with a single zero-extension. -/
@[simp]
theorem extendZeroNat_comp {j₁ j₂ d : ℕ} (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d) (k : Fin j₁ → ℕ) :
    extendZeroNat hj₂ (extendZeroNat hj₁ k) = extendZeroNat (le_trans hj₁ hj₂) k := by
  ext i; simp only [extendZeroNat_apply]
  by_cases hi₁ : i.1 < j₁
  · simp [hi₁, lt_of_lt_of_le hi₁ hj₁]
  · by_cases hi₂ : i.1 < j₂ <;> simp [hi₁, hi₂]

/-- Zero-extension `extendZeroNat hj` is injective. -/
theorem injective_extendZeroNat {j d : ℕ} (hj : j ≤ d) :
    Function.Injective (extendZeroNat hj) := fun k₁ k₂ heq ↦ by
  rw [← prefixMulti_extendZeroNat hj k₁, ← prefixMulti_extendZeroNat hj k₂, heq]

@[simp]
theorem extendZeroNat_inj {j d : ℕ} (hj : j ≤ d) {k₁ k₂ : Fin j → ℕ} :
    extendZeroNat hj k₁ = extendZeroNat hj k₂ ↔ k₁ = k₂ := (injective_extendZeroNat hj).eq_iff

@[simp]
theorem extendZeroNat_eq_zero_iff {j d : ℕ} (hj : j ≤ d) {k : Fin j → ℕ} :
    extendZeroNat hj k = 0 ↔ k = 0 := by rw [← extendZeroNat_zero hj, extendZeroNat_inj hj]

/-- Zero-extending the `j`-prefix of `x : Fin d → ℕ` lies componentwise below `x`. -/
theorem extendZeroNat_prefixMulti_le {j d : ℕ} (hj : j ≤ d) (x : Fin d → ℕ) :
    extendZeroNat hj (prefixMulti j hj x) ≤ x := fun i ↦ by
  simp only [extendZeroNat_apply, prefixMulti_apply]
  split_ifs
  · rfl
  · exact Nat.zero_le (x i)

/-- Appending `0` via `Fin.snoc k 0` coincides with one-step zero-extension `extendZeroNat`. -/
theorem snoc_zero_eq_extendZeroNat {j : ℕ} (k : Fin j → ℕ) :
    Fin.snoc k 0 = extendZeroNat (Nat.le_succ j) k := by
  ext i; exact Fin.lastCases (by simp) (fun m ↦ by simp [Fin.snoc_castSucc, m.isLt]) i

/-- Zero-padded extension `(h, \mathbf{0}) : Fin d → ℤ` of `h : Fin j → ℤ` (`j ≤ d`). -/
def extendZeroInt {j d : ℕ} (hj : j ≤ d) (h : Fin j → ℤ) : Fin d → ℤ :=
  fun i ↦ if hi : (Fin.cast (Nat.add_sub_of_le hj).symm i).1 < j then h ⟨i.1, hi⟩ else 0

theorem extendZeroInt_def {j d : ℕ} (hj : j ≤ d) (h : Fin j → ℤ) :
    extendZeroInt hj h = fun i ↦ if hi : i.1 < j then h ⟨i.1, hi⟩ else 0 := rfl

@[simp, grind =]
theorem extendZeroInt_apply {j d : ℕ} (hj : j ≤ d) (h : Fin j → ℤ) (i : Fin d) :
    extendZeroInt hj h i = if hi : i.1 < j then h ⟨i.1, hi⟩ else 0 := rfl

@[simp]
theorem prefixMulti_extendZeroInt {j d : ℕ} (hj : j ≤ d) (h : Fin j → ℤ) :
    prefixMulti j hj (extendZeroInt hj h) = h := by ext i; simp [i.isLt]

@[simp]
theorem extendZeroInt_zero {j d : ℕ} (hj : j ≤ d) : extendZeroInt hj (0 : Fin j → ℤ) = 0 := by
  ext i; simp

/-- Zero-extension `extendZeroInt hj` is injective. -/
theorem injective_extendZeroInt {j d : ℕ} (hj : j ≤ d) :
    Function.Injective (extendZeroInt hj) := fun h₁ h₂ heq ↦ by
  rw [← prefixMulti_extendZeroInt hj h₁, ← prefixMulti_extendZeroInt hj h₂, heq]

@[simp]
theorem extendZeroInt_inj {j d : ℕ} (hj : j ≤ d) {h₁ h₂ : Fin j → ℤ} :
    extendZeroInt hj h₁ = extendZeroInt hj h₂ ↔ h₁ = h₂ := (injective_extendZeroInt hj).eq_iff

@[simp]
theorem extendZeroInt_eq_zero_iff {j d : ℕ} (hj : j ≤ d) {h : Fin j → ℤ} :
    extendZeroInt hj h = 0 ↔ h = 0 := by rw [← extendZeroInt_zero hj, extendZeroInt_inj hj]

@[simp]
theorem extendZeroInt_natToIntMulti {j d : ℕ} (hj : j ≤ d) (k : Fin j → ℕ) :
    extendZeroInt hj (natToIntMulti k) = natToIntMulti (extendZeroNat hj k) := by
  ext i; simp only [extendZeroInt_apply, natToIntMulti_apply, extendZeroNat_apply]
  split_ifs <;> simp

@[simp]
theorem intAbsMulti_extendZeroInt {j d : ℕ} (hj : j ≤ d) (h : Fin j → ℤ) :
    intAbsMulti (extendZeroInt hj h) = extendZeroNat hj (intAbsMulti h) := by
  ext i; simp only [intAbsMulti_apply, extendZeroInt_apply, extendZeroNat_apply]
  split_ifs <;> simp

/-- Dot-product reduction `(h, \mathbf{0}) \cdot z = h \cdot z_{[j]}` for `j ≤ d`. -/
theorem dotProduct_extendZeroInt {j d : ℕ} (hj : j ≤ d) (h : Fin j → ℤ) (z : Fin d → ℤ) :
    dotProduct (extendZeroInt hj h) z = dotProduct h (prefixMulti j hj z) := by
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hj)))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castLEEmb, i.isLt]
  · intro i _ hi
    have hge : ¬ i.1 < j := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
    simp [hge]

private def extendOneSign {j d : ℕ} (hj : j ≤ d) (σ : Fin j → ℤ) : Fin d → ℤ :=
  fun i ↦ if hi : (Fin.cast (Nat.add_sub_of_le hj).symm i).1 < j then σ ⟨i.1, hi⟩ else 1

@[simp]
private theorem extendOneSign_apply {j d : ℕ} (hj : j ≤ d) (σ : Fin j → ℤ) (i : Fin d) :
    extendOneSign hj σ i = if hi : i.1 < j then σ ⟨i.1, hi⟩ else 1 := rfl

private theorem extendOneSign_mem_signFlips_iff {j d : ℕ} (hj : j ≤ d) {k : Fin j → ℕ}
    {σ : Fin j → ℤ} :
    extendOneSign hj σ ∈ signFlips (extendZeroNat hj k) ↔ σ ∈ signFlips k := by
  rw [mem_signFlips, mem_signFlips]
  refine ⟨fun ⟨hpm, hzero⟩ ↦ ⟨fun i ↦ by simpa [i.isLt] using hpm (Fin.castLE hj i),
    fun i hik ↦ by simpa [i.isLt] using hzero (Fin.castLE hj i) (by simpa [i.isLt] using hik)⟩,
    fun ⟨hpm, hzero⟩ ↦ ⟨fun i ↦ ?_, fun i hik ↦ ?_⟩⟩
  · simp only [extendOneSign_apply]
    split_ifs with hi
    · exact hpm ⟨i.1, hi⟩
    · exact Or.inl rfl
  · simp only [extendOneSign_apply]
    split_ifs with hi
    · simp only [extendZeroNat_apply, hi, ↓reduceDIte] at hik
      exact hzero ⟨i.1, hi⟩ hik
    · rfl

private theorem applySign_extendOneSign_extendZeroNat {j d : ℕ} (hj : j ≤ d) (σ : Fin j → ℤ)
    (k : Fin j → ℕ) :
    applySign (extendOneSign hj σ) (extendZeroNat hj k) = extendZeroInt hj (applySign σ k) := by
  ext i; simp only [applySign_apply, extendOneSign_apply, extendZeroNat_apply, extendZeroInt_apply]
  split_ifs <;> simp

private theorem image_extendOneSign_signFlips {j d : ℕ} (hj : j ≤ d) (k : Fin j → ℕ) :
    (signFlips k).image (extendOneSign hj) = signFlips (extendZeroNat hj k) := by
  ext τ; simp only [Finset.mem_image]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ (extendOneSign_mem_signFlips_iff hj).mpr hσ, fun hτ ↦ ?_⟩
  have heq : extendOneSign hj (prefixMulti j hj τ) = τ := by
    rcases mem_signFlips.mp hτ with ⟨_, hzero⟩
    ext i; simp only [extendOneSign_apply, prefixMulti_apply]
    split_ifs with hi
    · rfl
    · exact (hzero i (by simp [hi])).symm
  exact ⟨prefixMulti j hj τ, (extendOneSign_mem_signFlips_iff hj).mp (heq.symm ▸ hτ), heq⟩

/-- Coordinate prefix projection `\Lambda_{[j]} = \{k_{[j]} \mid k \in \Lambda\}` of `Λ`. -/
def prefixSet {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Set (Fin d → ℕ)) : Set (Fin j → ℕ) :=
  prefixMulti j hj '' Λ

/-- Coordinate prefix projection `\Lambda_{[j]}` of `Λ : Finset (Fin d → ℕ)`. -/
def prefixFinset {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Finset (Fin d → ℕ)) : Finset (Fin j → ℕ) :=
  Λ.image (prefixMulti j hj)

theorem prefixSet_def {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Set (Fin d → ℕ)) :
    prefixSet j hj Λ = prefixMulti j hj '' Λ := rfl

theorem prefixFinset_def {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Finset (Fin d → ℕ)) :
    prefixFinset j hj Λ = Λ.image (prefixMulti j hj) := rfl

@[simp, grind =]
theorem mem_prefixSet {d : ℕ} {j : ℕ} {hj : j ≤ d} {Λ : Set (Fin d → ℕ)} {k : Fin j → ℕ} :
    k ∈ prefixSet j hj Λ ↔ ∃ x ∈ Λ, prefixMulti j hj x = k := Iff.rfl

@[simp, grind =]
theorem mem_prefixFinset {d : ℕ} {j : ℕ} {hj : j ≤ d} {Λ : Finset (Fin d → ℕ)} {k : Fin j → ℕ} :
    k ∈ prefixFinset j hj Λ ↔ ∃ x ∈ Λ, prefixMulti j hj x = k := Finset.mem_image

@[simp]
theorem coe_prefixFinset {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Finset (Fin d → ℕ)) :
    (prefixFinset j hj Λ : Set (Fin j → ℕ)) = prefixSet j hj (Λ : Set (Fin d → ℕ)) := by
  simp [prefixFinset_def, prefixSet_def]

@[simp]
theorem prefixSet_self {d : ℕ} (Λ : Set (Fin d → ℕ)) : prefixSet d le_rfl Λ = Λ := by ext k; simp

/-- Full-dimension prefix projection `\Lambda_{[d]} = \Lambda` for `Finset`. -/
@[simp]
theorem prefixFinset_self {d : ℕ} (Λ : Finset (Fin d → ℕ)) : prefixFinset d le_rfl Λ = Λ := by
  ext k; simp

/-- Iterated prefix projection agrees with direct projection to `j₁ ≤ j₂ ≤ d`. -/
@[simp]
theorem prefixSet_comp {d j₁ j₂ : ℕ} (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d) (Λ : Set (Fin d → ℕ)) :
    prefixSet j₁ hj₁ (prefixSet j₂ hj₂ Λ) = prefixSet j₁ (le_trans hj₁ hj₂) Λ := by
  ext k; simp only [mem_prefixSet]
  exact ⟨fun ⟨_, ⟨x, hx, h2⟩, h1⟩ ↦ ⟨x, hx, h1 ▸ h2 ▸ prefixMulti_comp hj₁ hj₂ x⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨prefixMulti j₂ hj₂ x, ⟨x, hx, rfl⟩, h ▸ prefixMulti_comp hj₁ hj₂ x⟩⟩

@[simp]
theorem prefixFinset_comp {d j₁ j₂ : ℕ} (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d)
    (Λ : Finset (Fin d → ℕ)) :
    prefixFinset j₁ hj₁ (prefixFinset j₂ hj₂ Λ) = prefixFinset j₁ (le_trans hj₁ hj₂) Λ := by
  rw [← Finset.coe_inj]; simp

/-- Every prefix projection `\Lambda_{[j]}` of a lower set `\Lambda` is a lower set. -/
theorem isLowerSet_prefixSet {d j : ℕ} (hj : j ≤ d) {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) : IsLowerSet (prefixSet j hj Λ) := by
  rintro a b hba ⟨x, hx, rfl⟩
  let y : Fin d → ℕ := fun i ↦ if hi : i.1 < j then b ⟨i.1, hi⟩ else x i
  have hyx : y ≤ x := fun i ↦ by
    dsimp only [y]
    split_ifs with hi
    · exact hba ⟨i.1, hi⟩
    · exact le_rfl
  exact ⟨y, hΛ hyx hx, by ext i; simp [y, i.isLt]⟩

/-- Every finite prefix projection `prefixFinset j hj Λ` of a lower set defines a lower set. -/
theorem isLowerSet_coe_prefixFinset {d j : ℕ} (hj : j ≤ d) {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    IsLowerSet (prefixFinset j hj Λ : Set (Fin j → ℕ)) :=
  coe_prefixFinset j hj Λ ▸ isLowerSet_prefixSet hj hΛ

/-- Zero-extension characterization `\Lambda_{[j]} = \{k \in \mathbb{N}_0^j \mid (k, \mathbf{0})
\in \Lambda\}` for any lower set `Λ`. -/
theorem mem_prefixSet_iff_extendZeroNat_mem {d j : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) (hj : j ≤ d) {k : Fin j → ℕ} :
    k ∈ prefixSet j hj Λ ↔ extendZeroNat hj k ∈ Λ :=
  ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hΛ (extendZeroNat_prefixMulti_le hj x) hx,
    fun hk ↦ ⟨extendZeroNat hj k, hk, prefixMulti_extendZeroNat hj k⟩⟩

/-- Finite zero-extension characterization `k ∈ prefixFinset j hj Λ ↔ extendZeroNat hj k ∈ Λ`. -/
theorem mem_prefixFinset_iff_extendZeroNat_mem {d j : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hj : j ≤ d) {k : Fin j → ℕ} :
    k ∈ prefixFinset j hj Λ ↔ extendZeroNat hj k ∈ Λ := by
  rw [← Finset.mem_coe, coe_prefixFinset, mem_prefixSet_iff_extendZeroNat_mem hΛ hj,
    Finset.mem_coe]

/-- Inclusion `\Lambda_{[j]} \times \{0\} \subseteq \Lambda_{[j+1]}` for any lower set `Λ` and
`j + 1 ≤ d`. -/
theorem snoc_zero_mem_prefixSet {d j : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    (hj : j + 1 ≤ d) {k : Fin j → ℕ} (hk : k ∈ prefixSet j (Nat.le_of_succ_le hj) Λ) :
    Fin.snoc k 0 ∈ prefixSet (j + 1) hj Λ := by
  rw [mem_prefixSet_iff_extendZeroNat_mem hΛ (Nat.le_of_succ_le hj)] at hk
  rwa [mem_prefixSet_iff_extendZeroNat_mem hΛ hj, snoc_zero_eq_extendZeroNat, extendZeroNat_comp]

/-- Finite inclusion `Fin.snoc k 0 ∈ prefixFinset (j + 1) hj Λ` for `k ∈ prefixFinset j _ Λ`. -/
theorem snoc_zero_mem_prefixFinset {d j : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hj : j + 1 ≤ d) {k : Fin j → ℕ}
    (hk : k ∈ prefixFinset j (Nat.le_of_succ_le hj) Λ) :
    Fin.snoc k 0 ∈ prefixFinset (j + 1) hj Λ := by
  rw [← Finset.mem_coe, coe_prefixFinset] at hk ⊢
  exact snoc_zero_mem_prefixSet hΛ hj hk

/-- Mirrored prefix characterization `\mathcal{M}(\Lambda_{[j]}) = \{h \in \mathbb{Z}^j \mid
(h, \mathbf{0}) \in \mathcal{M}(\Lambda)\}` for any lower set `Λ`. -/
theorem mem_mirroredSet_prefixSet_iff {d j : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    (hj : j ≤ d) {h : Fin j → ℤ} :
    h ∈ mirroredSet (prefixSet j hj Λ) ↔ extendZeroInt hj h ∈ mirroredSet Λ := by
  rw [mem_mirroredSet, mem_prefixSet_iff_extendZeroNat_mem hΛ hj, mem_mirroredSet,
    intAbsMulti_extendZeroInt]

/-- Finite mirrored prefix characterization `h ∈ mirroredFinset (prefixFinset j hj Λ) ↔
extendZeroInt hj h ∈ mirroredFinset Λ`. -/
theorem mem_mirroredFinset_prefixFinset_iff {d j : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hj : j ≤ d) {h : Fin j → ℤ} :
    h ∈ mirroredFinset (prefixFinset j hj Λ) ↔ extendZeroInt hj h ∈ mirroredFinset Λ := by
  rw [← Finset.mem_coe, coe_mirroredFinset, coe_prefixFinset,
    mem_mirroredSet_prefixSet_iff hΛ hj, ← coe_mirroredFinset, Finset.mem_coe]

/-- One-dimensional prefix characterization
`\Lambda_{[1]} = \{0, \dots, \max_{x \in \Lambda} x_1\}` for any nonempty finite lower set `Λ`. -/
theorem mem_prefixFinset_one_iff {d : ℕ} (hd : 1 ≤ d) {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) {k : Fin 1 → ℕ} :
    k ∈ prefixFinset 1 hd Λ ↔ k ⟨0, Nat.zero_lt_one⟩ ≤ Λ.sup fun x ↦ x ⟨0, hd⟩ := by
  refine ⟨fun hk ↦ ?_, fun hle ↦ ?_⟩
  · rcases mem_prefixFinset.mp hk with ⟨x, hx, rfl⟩
    exact Finset.le_sup (f := fun y : Fin d → ℕ ↦ y ⟨0, hd⟩) hx
  · let S : Finset ℕ := Λ.image fun y ↦ y ⟨0, hd⟩
    rcases Finset.mem_image.mp (Finset.max'_mem S (hne.image _)) with ⟨x, hx, hxeq⟩
    have hk_le : k ⟨0, Nat.zero_lt_one⟩ ≤ x ⟨0, hd⟩ :=
      le_trans hle (Finset.sup_le fun y hy ↦
        hxeq ▸ Finset.le_max' S (y ⟨0, hd⟩) (Finset.mem_image_of_mem _ hy))
    rw [mem_prefixFinset_iff_extendZeroNat_mem hΛ hd]
    refine hΛ (fun i ↦ ?_) hx
    simp only [extendZeroNat_apply]
    split_ifs with hi
    · have hi_val : i.1 = 0 := Nat.lt_one_iff.mp hi
      rw [show (⟨i.1, hi⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from Fin.ext hi_val,
        show i = ⟨0, hd⟩ from Fin.ext hi_val]
      exact hk_le
    · exact Nat.zero_le (x i)

/-- Identification of `prefixFinset 1 hd Λ` with
`blockFinset (fun _ ↦ \max_{x \in \Lambda} x_1)`. -/
theorem prefixFinset_one_eq_blockFinset {d : ℕ} (hd : 1 ≤ d) {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    prefixFinset 1 hd Λ = blockFinset (fun _ : Fin 1 ↦ Λ.sup fun x ↦ x ⟨0, hd⟩) := by
  ext k; rw [mem_prefixFinset_one_iff hd hΛ hne, mem_blockFinset]
  exact ⟨fun h i ↦ Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩ ▸ h, fun h ↦ h ⟨0, Nat.zero_lt_one⟩⟩

/-- Mirrored one-dimensional prefix characterization
`\mathcal{M}(\Lambda_{[1]}) = \{-q, \dots, q\}` with `q = \max_{x \in \Lambda} x_1`. -/
theorem mem_mirroredFinset_prefixFinset_one_iff {d : ℕ} (hd : 1 ≤ d) {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) {h : Fin 1 → ℤ} :
    h ∈ mirroredFinset (prefixFinset 1 hd Λ) ↔
      (h ⟨0, Nat.zero_lt_one⟩).natAbs ≤ Λ.sup fun x ↦ x ⟨0, hd⟩ := by
  rw [mem_mirroredFinset, mem_prefixFinset_one_iff hd hΛ hne, intAbsMulti_apply]

/-! ### 2. Hierarchical Admissibility Across Prefix Projections -/

@[simp]
theorem isAdmissible_empty_iff {d : ℕ} {plan : Plan} {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible plan (∅ : Set (Fin d → ℕ)) n z ↔ 0 < n := by cases plan <;> simp

@[simp]
theorem isIntAdmissible_empty {d : ℕ} (plan : Plan) (z : Fin d → ℤ) :
    IsIntAdmissible plan (∅ : Set (Fin d → ℕ)) z := by cases plan <;> simp

/-- Hierarchical admissibility for lower sets: if `(n, z)` is admissible for `plan` on a lower set
`Λ`, then `(n, z_{[j]})` is admissible for `plan` on `Λ_{[j]}` for every `j ≤ d`. -/
theorem IsAdmissible.prefixSet {d j : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hΛ : IsLowerSet Λ) (hj : j ≤ d) (hadm : IsAdmissible plan Λ n z) :
    IsAdmissible plan (Papers.arxiv_2406_10145.prefixSet j hj Λ) n (prefixMulti j hj z) := by
  rcases hadm with ⟨hn, hadm⟩
  refine ⟨hn, ?_⟩
  cases plan with
  | plan0 =>
      intro h hh hne
      rw [mem_mirroredSet_prefixSet_iff hΛ hj] at hh
      rw [← dotProduct_extendZeroInt hj h z]
      exact hadm _ hh ((extendZeroInt_eq_zero_iff hj).not.mpr hne)
  | planA =>
      intro h hh h' hh' hne
      rw [mem_mirroredSet_prefixSet_iff hΛ hj] at hh hh'
      rw [← dotProduct_extendZeroInt hj h z, ← dotProduct_extendZeroInt hj h' z]
      exact hadm _ hh _ hh' ((extendZeroInt_inj hj).not.mpr hne)
  | planB =>
      intro h hh h' hh' σ hσ hne
      rw [mem_prefixSet_iff_extendZeroNat_mem hΛ hj] at hh hh'
      rw [← dotProduct_extendZeroInt, ← applySign_extendOneSign_extendZeroNat,
        ← dotProduct_extendZeroInt, extendZeroInt_natToIntMulti]
      refine hadm _ hh _ hh' _ ((extendOneSign_mem_signFlips_iff hj).mpr hσ) ?_
      rw [applySign_extendOneSign_extendZeroNat, ← extendZeroInt_natToIntMulti]
      exact (extendZeroInt_inj hj).not.mpr hne
  | planC =>
      intro h hh h' hh' σ hσ hne
      rw [mem_prefixSet_iff_extendZeroNat_mem hΛ hj] at hh hh'
      rw [← dotProduct_extendZeroInt, ← applySign_extendOneSign_extendZeroNat,
        ← dotProduct_extendZeroInt, extendZeroInt_natToIntMulti]
      exact hadm _ hh _ hh' _ ((extendOneSign_mem_signFlips_iff hj).mpr hσ)
        ((extendZeroNat_inj hj).not.mpr hne)

/-- Finite-set version of `IsAdmissible.prefixSet` on `prefixFinset j hj Λ`. -/
theorem IsAdmissible.prefixFinset {d j : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hj : j ≤ d)
    (hadm : IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z) :
    IsAdmissible plan (Papers.arxiv_2406_10145.prefixFinset j hj Λ : Set (Fin j → ℕ)) n
      (prefixMulti j hj z) :=
  coe_prefixFinset j hj Λ ▸ hadm.prefixSet hΛ hj

/-- Stepwise admissibility chain rule across prefix dimensions `j₁ ≤ j₂ ≤ d`. -/
theorem IsAdmissible.prefixSet_step {d j₁ j₂ : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hΛ : IsLowerSet Λ) (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d)
    (hadm : IsAdmissible plan (Papers.arxiv_2406_10145.prefixSet j₂ hj₂ Λ) n
      (prefixMulti j₂ hj₂ z)) :
    IsAdmissible plan (Papers.arxiv_2406_10145.prefixSet j₁ (le_trans hj₁ hj₂) Λ) n
      (prefixMulti j₁ (le_trans hj₁ hj₂) z) := by
  rw [← prefixSet_comp hj₁ hj₂, ← prefixMulti_comp hj₁ hj₂]
  exact hadm.prefixSet (isLowerSet_prefixSet hj₂ hΛ) hj₁

/-- Modulus-free hierarchical integer admissibility across prefix projections `j ≤ d`. -/
theorem IsIntAdmissible.prefixSet {d j : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ}
    (hΛ : IsLowerSet Λ) (hj : j ≤ d) (hadm : IsIntAdmissible plan Λ z) :
    IsIntAdmissible plan (Papers.arxiv_2406_10145.prefixSet j hj Λ) (prefixMulti j hj z) := by
  cases plan with
  | plan0 =>
      intro h hh hne
      rw [mem_mirroredSet_prefixSet_iff hΛ hj] at hh
      rw [← dotProduct_extendZeroInt hj h z]
      exact hadm _ hh ((extendZeroInt_eq_zero_iff hj).not.mpr hne)
  | planA =>
      intro h hh h' hh' hne
      rw [mem_mirroredSet_prefixSet_iff hΛ hj] at hh hh'
      rw [← dotProduct_extendZeroInt hj h z, ← dotProduct_extendZeroInt hj h' z]
      exact hadm _ hh _ hh' ((extendZeroInt_inj hj).not.mpr hne)
  | planB =>
      intro h hh h' hh' σ hσ hne
      rw [mem_prefixSet_iff_extendZeroNat_mem hΛ hj] at hh hh'
      rw [← dotProduct_extendZeroInt, ← applySign_extendOneSign_extendZeroNat,
        ← dotProduct_extendZeroInt, extendZeroInt_natToIntMulti]
      refine hadm _ hh _ hh' _ ((extendOneSign_mem_signFlips_iff hj).mpr hσ) ?_
      rw [applySign_extendOneSign_extendZeroNat, ← extendZeroInt_natToIntMulti]
      exact (extendZeroInt_inj hj).not.mpr hne
  | planC =>
      intro h hh h' hh' σ hσ hne
      rw [mem_prefixSet_iff_extendZeroNat_mem hΛ hj] at hh hh'
      rw [← dotProduct_extendZeroInt, ← applySign_extendOneSign_extendZeroNat,
        ← dotProduct_extendZeroInt, extendZeroInt_natToIntMulti]
      exact hadm _ hh _ hh' _ ((extendOneSign_mem_signFlips_iff hj).mpr hσ)
        ((extendZeroNat_inj hj).not.mpr hne)

/-- Finite-set version of `IsIntAdmissible.prefixSet` on `prefixFinset j hj Λ`. -/
theorem IsIntAdmissible.prefixFinset {d j : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)}
    {z : Fin d → ℤ} (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hj : j ≤ d)
    (hadm : IsIntAdmissible plan (Λ : Set (Fin d → ℕ)) z) :
    IsIntAdmissible plan (Papers.arxiv_2406_10145.prefixFinset j hj Λ : Set (Fin j → ℕ))
      (prefixMulti j hj z) :=
  coe_prefixFinset j hj Λ ▸ hadm.prefixSet hΛ hj

/-- Stepwise modulus-free integer admissibility chain rule across `j₁ ≤ j₂ ≤ d`. -/
theorem IsIntAdmissible.prefixSet_step {d j₁ j₂ : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)}
    {z : Fin d → ℤ} (hΛ : IsLowerSet Λ) (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d)
    (hadm : IsIntAdmissible plan (Papers.arxiv_2406_10145.prefixSet j₂ hj₂ Λ)
      (prefixMulti j₂ hj₂ z)) :
    IsIntAdmissible plan (Papers.arxiv_2406_10145.prefixSet j₁ (le_trans hj₁ hj₂) Λ)
      (prefixMulti j₁ (le_trans hj₁ hj₂) z) := by
  rw [← prefixSet_comp hj₁ hj₂, ← prefixMulti_comp hj₁ hj₂]
  exact hadm.prefixSet (isLowerSet_prefixSet hj₂ hΛ) hj₁

/-! ### 3. One-Dimensional (`d = 1`) Admissibility Criteria -/

private theorem dotProduct_fin_one (x y : Fin 1 → ℤ) : dotProduct x y = x 0 * y 0 := by
  simp [dotProduct]

private theorem mem_mirroredSet_blockSet_one_iff {q : ℕ} {h : Fin 1 → ℤ} :
    h ∈ mirroredSet (blockSet (fun _ : Fin 1 ↦ q)) ↔ (h 0).natAbs ≤ q := by
  rw [mem_mirroredSet, mem_blockSet, Pi.le_def]
  exact ⟨fun hh ↦ hh 0, fun hh i ↦ Subsingleton.elim i 0 ▸ hh⟩

/-- One-dimensional Plan 0 admissibility criterion on `\{0, \dots, q\}`: `0 < n` and
`a z_1 \not\equiv 0 \pmod n` for every nonzero integer `a` with `|a| \le q`. -/
theorem isAdmissible_plan0_one_iff {q n : ℕ} {z : Fin 1 → ℤ} :
    IsAdmissible .plan0 (blockSet (fun _ : Fin 1 ↦ q)) n z ↔
      0 < n ∧ ∀ a : ℤ, a.natAbs ≤ q → a ≠ 0 → ¬ (a * z 0 ≡ 0 [ZMOD (n : ℤ)]) := by
  rw [isAdmissible_plan0_iff]
  refine and_congr_right fun _ ↦ ⟨fun hadm a ha hne ↦ ?_, fun hadm h hh hne ↦ ?_⟩
  · simpa [dotProduct_fin_one] using hadm (fun _ ↦ a) (mem_mirroredSet_blockSet_one_iff.mpr ha)
      (fun h0 ↦ hne (congr_fun h0 0))
  · simpa [dotProduct_fin_one] using hadm (h 0) (mem_mirroredSet_blockSet_one_iff.mp hh)
      (fun h0 ↦ hne (funext fun i ↦ Subsingleton.elim i 0 ▸ h0))

/-- One-dimensional Plan A admissibility criterion on `\{0, \dots, q\}`: `0 < n` and the residues
`a z_1 \bmod n` are pairwise distinct across `a \in \{-q, \dots, q\}`. -/
theorem isAdmissible_planA_one_iff {q n : ℕ} {z : Fin 1 → ℤ} :
    IsAdmissible .planA (blockSet (fun _ : Fin 1 ↦ q)) n z ↔
      0 < n ∧ ∀ a b : ℤ, a.natAbs ≤ q → b.natAbs ≤ q → a ≠ b →
        ¬ (a * z 0 ≡ b * z 0 [ZMOD (n : ℤ)]) := by
  rw [isAdmissible_planA_iff]
  refine and_congr_right fun _ ↦ ⟨fun hadm a b ha hb hab ↦ ?_, fun hadm h hh h' hh' hne ↦ ?_⟩
  · simpa [dotProduct_fin_one] using hadm (fun _ ↦ a) (mem_mirroredSet_blockSet_one_iff.mpr ha)
      (fun _ ↦ b) (mem_mirroredSet_blockSet_one_iff.mpr hb) (fun h ↦ hab (congr_fun h 0))
  · simpa [dotProduct_fin_one] using hadm (h 0) (h' 0) (mem_mirroredSet_blockSet_one_iff.mp hh)
      (mem_mirroredSet_blockSet_one_iff.mp hh')
      (fun h0 ↦ hne (funext fun i ↦ Subsingleton.elim i 0 ▸ h0))

/-- One-dimensional Plan B admissibility criterion on `\{0, \dots, q\}`, coinciding with Plan A:
`0 < n` and `a z_1 \not\equiv b z_1 \pmod n` for all distinct `a, b \in \{-q, \dots, q\}`. -/
theorem isAdmissible_planB_one_iff {q n : ℕ} {z : Fin 1 → ℤ} :
    IsAdmissible .planB (blockSet (fun _ : Fin 1 ↦ q)) n z ↔
      0 < n ∧ ∀ a b : ℤ, a.natAbs ≤ q → b.natAbs ≤ q → a ≠ b →
        ¬ (a * z 0 ≡ b * z 0 [ZMOD (n : ℤ)]) := by
  rw [← isAdmissible_planA_one_iff]
  refine ⟨fun hB ↦ ?_, fun hA ↦ hA.planB_of_planA⟩
  rw [isAdmissible_planA_one_iff]
  refine ⟨hB.pos, fun a b ha hb hab hmod ↦ ?_⟩
  have hnonneg : ∀ u v : ℤ, u.natAbs ≤ q → v.natAbs ≤ q → 0 ≤ v → u ≠ v →
      ¬ (u * z 0 ≡ v * z 0 [ZMOD (n : ℤ)]) := by
    intro u v hu hv hv0 huv
    let U : Fin 1 → ℤ := fun _ ↦ u
    let k' : Fin 1 → ℕ := fun _ ↦ v.natAbs
    have hk : intAbsMulti U ∈ blockSet (fun _ : Fin 1 ↦ q) := fun i ↦ Subsingleton.elim i 0 ▸ hu
    have hk' : k' ∈ blockSet (fun _ : Fin 1 ↦ q) := fun i ↦ Subsingleton.elim i 0 ▸ hv
    have hnat_v : natToIntMulti k' = fun _ ↦ v := by ext i; simp [k', Int.natAbs_of_nonneg hv0]
    have hne' : applySign (intSign U) (intAbsMulti U) ≠ natToIntMulti k' := by
      rw [applySign_intSign_intAbsMulti, hnat_v]; exact fun heq ↦ huv (congr_fun heq 0)
    simpa [applySign_intSign_intAbsMulti, hnat_v, dotProduct_fin_one, U] using
      hB.2 _ hk _ hk' (intSign U) (intSign_mem_signFlips U) hne'
  by_cases hb0 : 0 ≤ b
  · exact hnonneg a b ha hb hb0 hab hmod
  · exact hnonneg (-a) (-b) (by simp [ha]) (by simp [hb]) (by omega) (by omega)
      (by simpa [neg_mul] using hmod.neg)

/-- One-dimensional Plan C admissibility criterion on `\{0, \dots, q\}`: `0 < n` and
`a z_1 \not\equiv b z_1 \pmod n` whenever `|a| \neq |b|` in `\{-q, \dots, q\}`. -/
theorem isAdmissible_planC_one_iff {q n : ℕ} {z : Fin 1 → ℤ} :
    IsAdmissible .planC (blockSet (fun _ : Fin 1 ↦ q)) n z ↔
      0 < n ∧ ∀ a b : ℤ, a.natAbs ≤ q → b.natAbs ≤ q → a.natAbs ≠ b.natAbs →
        ¬ (a * z 0 ≡ b * z 0 [ZMOD (n : ℤ)]) := by
  rw [isAdmissible_planC_iff]
  refine and_congr_right fun _ ↦
    ⟨fun hC a b ha hb hab hmod ↦ ?_, fun hadm h hh h' hh' σ hσ hne ↦ ?_⟩
  · have hnonneg : ∀ u v : ℤ, u.natAbs ≤ q → v.natAbs ≤ q → 0 ≤ v → u.natAbs ≠ v.natAbs →
        ¬ (u * z 0 ≡ v * z 0 [ZMOD (n : ℤ)]) := by
      intro u v hu hv hv0 huv
      let U : Fin 1 → ℤ := fun _ ↦ u
      let k' : Fin 1 → ℕ := fun _ ↦ v.natAbs
      have hk : intAbsMulti U ∈ blockSet (fun _ : Fin 1 ↦ q) := fun i ↦ Subsingleton.elim i 0 ▸ hu
      have hk' : k' ∈ blockSet (fun _ : Fin 1 ↦ q) := fun i ↦ Subsingleton.elim i 0 ▸ hv
      have hnat_v : natToIntMulti k' = fun _ ↦ v := by ext i; simp [k', Int.natAbs_of_nonneg hv0]
      have hne' : intAbsMulti U ≠ k' := fun heq ↦ huv (congr_fun heq 0)
      simpa [applySign_intSign_intAbsMulti, hnat_v, dotProduct_fin_one, U] using
        hC _ hk _ hk' (intSign U) (intSign_mem_signFlips U) hne'
    by_cases hb0 : 0 ≤ b
    · exact hnonneg a b ha hb hb0 hab hmod
    · exact hnonneg (-a) (-b) (by simp [ha]) (by simp [hb]) (by omega) (by simpa using hab)
        (by simpa [neg_mul] using hmod.neg)
  · have h0 : (applySign σ h 0).natAbs = h 0 := congr_fun (intAbsMulti_applySign hσ) 0
    have hab : (applySign σ h 0).natAbs ≠ ((natToIntMulti h') 0).natAbs := by
      rw [h0]
      simpa using fun heq : h 0 = h' 0 ↦ hne (funext fun i ↦ Subsingleton.elim i 0 ▸ heq)
    simpa [dotProduct_fin_one] using
      hadm (applySign σ h 0) (natToIntMulti h' 0) (h0 ▸ hh 0) (by simpa using hh' 0) hab

/-! ### 4. Sign-Flip Dot-Product Dictionaries and Incremental Updates -/

/-- Type of sign-flip dot-product dictionaries mapping `h : Fin j → ℕ` to `(v_{\mathrm{id}},
V_{\mathrm{other}})`. -/
abbrev SignFlipDict (j : ℕ) : Type := (Fin j → ℕ) → ℤ × Finset ℤ

/-- Full sign-flip dot-product set `V_h = \{\sigma(h) \cdot z \mid \sigma \in \mathcal{S}_h\}`. -/
def signFlipDotSet {j : ℕ} (z : Fin j → ℤ) (h : Fin j → ℕ) : Finset ℤ :=
  (signFlips h).image fun σ ↦ dotProduct (applySign σ h) z

theorem signFlipDotSet_def {j : ℕ} (z : Fin j → ℤ) (h : Fin j → ℕ) :
    signFlipDotSet z h = (signFlips h).image fun σ ↦ dotProduct (applySign σ h) z := rfl

@[simp, grind =]
theorem mem_signFlipDotSet {j : ℕ} {z : Fin j → ℤ} {h : Fin j → ℕ} {w : ℤ} :
    w ∈ signFlipDotSet z h ↔ ∃ σ ∈ signFlips h, dotProduct (applySign σ h) z = w :=
  Finset.mem_image

/-- Canonical dictionary entry `(h \cdot z, \{\sigma(h) \cdot z \mid \sigma \in \mathcal{S}_h^*\})`
separating the identity sign-flip dot product from non-identity sign-flip dot products. -/
def signFlipDictEntry {j : ℕ} (z : Fin j → ℤ) (h : Fin j → ℕ) : ℤ × Finset ℤ :=
  (dotProduct (natToIntMulti h) z,
    (signFlipsNeId h).image fun σ ↦ dotProduct (applySign σ h) z)

theorem signFlipDictEntry_def {j : ℕ} (z : Fin j → ℤ) (h : Fin j → ℕ) :
    signFlipDictEntry z h =
      (dotProduct (natToIntMulti h) z,
        (signFlipsNeId h).image fun σ ↦ dotProduct (applySign σ h) z) := rfl

@[simp, grind =]
theorem signFlipDictEntry_fst {j : ℕ} (z : Fin j → ℤ) (h : Fin j → ℕ) :
    (signFlipDictEntry z h).1 = dotProduct (natToIntMulti h) z := rfl

@[simp, grind =]
theorem signFlipDictEntry_snd {j : ℕ} (z : Fin j → ℤ) (h : Fin j → ℕ) :
    (signFlipDictEntry z h).2 =
      (signFlipsNeId h).image fun σ ↦ dotProduct (applySign σ h) z := rfl

@[grind =]
theorem mem_signFlipDictEntry_snd {j : ℕ} {z : Fin j → ℤ} {h : Fin j → ℕ} {w : ℤ} :
    w ∈ (signFlipDictEntry z h).2 ↔
      ∃ σ ∈ signFlipsNeId h, dotProduct (applySign σ h) z = w := Finset.mem_image

@[simp]
theorem signFlipDictEntry_zero {j : ℕ} (z : Fin j → ℤ) :
    signFlipDictEntry z (0 : Fin j → ℕ) = (0, ∅) := by simp [signFlipDictEntry_def]

@[simp]
theorem signFlipDictEntry_finZero (z : Fin 0 → ℤ) :
    signFlipDictEntry z ![] = (0, ∅) := by
  rw [Subsingleton.elim (![] : Fin 0 → ℕ) 0, signFlipDictEntry_zero]

/-- Zero-extending `k : Fin j₁ → ℕ` to `Fin j₂ → ℕ` preserves `signFlipDotSet` against `z`. -/
theorem signFlipDotSet_extendZeroNat {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (z : Fin j₂ → ℤ)
    (k : Fin j₁ → ℕ) :
    signFlipDotSet z (extendZeroNat hj k) = signFlipDotSet (prefixMulti j₁ hj z) k := by
  rw [signFlipDotSet_def, ← image_extendOneSign_signFlips hj k, Finset.image_image]
  exact Finset.image_congr fun σ _ ↦ by
    simp [Function.comp_apply, applySign_extendOneSign_extendZeroNat, dotProduct_extendZeroInt]

/-- Predicate asserting that `D : SignFlipDict j` agrees with `signFlipDictEntry z` on `Λ`. -/
def SignFlipDictAgrees {j : ℕ} (Λ : Finset (Fin j → ℕ)) (z : Fin j → ℤ)
    (D : SignFlipDict j) : Prop :=
  ∀ h ∈ Λ, D h = signFlipDictEntry z h

theorem signFlipDictAgrees_def {j : ℕ} (Λ : Finset (Fin j → ℕ)) (z : Fin j → ℤ)
    (D : SignFlipDict j) :
    SignFlipDictAgrees Λ z D = (∀ h ∈ Λ, D h = signFlipDictEntry z h) := rfl

@[simp, grind =]
theorem signFlipDictAgrees_iff {j : ℕ} {Λ : Finset (Fin j → ℕ)} {z : Fin j → ℤ}
    {D : SignFlipDict j} :
    SignFlipDictAgrees Λ z D ↔ ∀ h ∈ Λ, D h = signFlipDictEntry z h := Iff.rfl

theorem signFlipDictAgrees_empty {j : ℕ} (z : Fin j → ℤ) (D : SignFlipDict j) :
    SignFlipDictAgrees ∅ z D := by
  simp

theorem signFlipDictAgrees_signFlipDictEntry {j : ℕ} (Λ : Finset (Fin j → ℕ)) (z : Fin j → ℤ) :
    SignFlipDictAgrees Λ z (signFlipDictEntry z) := fun _ _ ↦ rfl

/-- On dimension `0`, the empty-entry constant dictionary `fun _ ↦ (0, ∅)` agrees on `Λ`. -/
theorem signFlipDictAgrees_zero_dim (Λ : Finset (Fin 0 → ℕ)) (z : Fin 0 → ℤ) :
    SignFlipDictAgrees Λ z (fun _ ↦ (0, ∅)) := by simp

/-- Prefix dictionary family `\mathcal{D}_j(\Lambda) = \{V_h \mid h \in \Lambda_{[j]}\}` of full
sign-flip dot-product sets in dimension `j ≤ d`. -/
def dictionarySet {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Finset (Fin d → ℕ))
    (z : Fin d → ℤ) : Finset (Finset ℤ) :=
  (prefixFinset j hj Λ).image (signFlipDotSet (prefixMulti j hj z))

theorem dictionarySet_def {d : ℕ} (j : ℕ) (hj : j ≤ d) (Λ : Finset (Fin d → ℕ))
    (z : Fin d → ℤ) :
    dictionarySet j hj Λ z =
      (prefixFinset j hj Λ).image (signFlipDotSet (prefixMulti j hj z)) := rfl

@[simp, grind =]
theorem mem_dictionarySet {d j : ℕ} {hj : j ≤ d} {Λ : Finset (Fin d → ℕ)} {z : Fin d → ℤ}
    {V : Finset ℤ} :
    V ∈ dictionarySet j hj Λ z ↔
      ∃ h ∈ prefixFinset j hj Λ, signFlipDotSet (prefixMulti j hj z) h = V := Finset.mem_image

/-- Monotonicity `\mathcal{D}_{j₁}(\Lambda) \subseteq \mathcal{D}_{j₂}(\Lambda)` across dimensions
`j₁ ≤ j₂ ≤ d` for any finite lower set `Λ` and generator `z : Fin d → ℤ`. -/
theorem dictionarySet_mono {d j₁ j₂ : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ d) (z : Fin d → ℤ) :
    dictionarySet j₁ (le_trans hj₁ hj₂) Λ z ⊆ dictionarySet j₂ hj₂ Λ z := by
  intro V hV
  rcases mem_dictionarySet.mp hV with ⟨k, hk, rfl⟩
  rw [mem_prefixFinset_iff_extendZeroNat_mem hΛ (le_trans hj₁ hj₂), ← extendZeroNat_comp hj₁ hj₂,
    ← mem_prefixFinset_iff_extendZeroNat_mem hΛ hj₂] at hk
  refine mem_dictionarySet.mpr ⟨extendZeroNat hj₁ k, hk, ?_⟩
  rw [signFlipDotSet_extendZeroNat hj₁ (prefixMulti j₂ hj₂ z) k, prefixMulti_comp]

/-- Incremental dictionary entry update extending `prev = (v_{\mathrm{id}}, V_{\mathrm{other}})`
by a new last multi-index coordinate `hLast : ℕ` and generator coordinate `ζ : ℤ`. -/
def updateDictEntry (prev : ℤ × Finset ℤ) (hLast : ℕ) (ζ : ℤ) : ℤ × Finset ℤ :=
  if hLast = 0 then prev
  else
    (prev.1 + (hLast : ℤ) * ζ,
      insert (prev.1 - (hLast : ℤ) * ζ)
        (prev.2.biUnion fun w ↦ {w + (hLast : ℤ) * ζ, w - (hLast : ℤ) * ζ}))

theorem updateDictEntry_def (prev : ℤ × Finset ℤ) (hLast : ℕ) (ζ : ℤ) :
    updateDictEntry prev hLast ζ =
      if hLast = 0 then prev
      else
        (prev.1 + (hLast : ℤ) * ζ,
          insert (prev.1 - (hLast : ℤ) * ζ)
            (prev.2.biUnion fun w ↦ {w + (hLast : ℤ) * ζ, w - (hLast : ℤ) * ζ})) := rfl

@[simp, grind =]
theorem updateDictEntry_zero (prev : ℤ × Finset ℤ) (ζ : ℤ) :
    updateDictEntry prev 0 ζ = prev := rfl

theorem updateDictEntry_of_ne_zero (prev : ℤ × Finset ℤ) {hLast : ℕ} (hh : hLast ≠ 0) (ζ : ℤ) :
    updateDictEntry prev hLast ζ =
      (prev.1 + (hLast : ℤ) * ζ,
        insert (prev.1 - (hLast : ℤ) * ζ)
          (prev.2.biUnion fun w ↦ {w + (hLast : ℤ) * ζ, w - (hLast : ℤ) * ζ})) := by
  simp [updateDictEntry_def, hh]

@[local simp]
private theorem dotProduct_snoc {j : ℕ} (u v : Fin j → ℤ) (a b : ℤ) :
    dotProduct (Fin.snoc u a) (Fin.snoc v b) = dotProduct u v + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

@[simp]
theorem natToIntMulti_snoc {j : ℕ} (hInit : Fin j → ℕ) (hLast : ℕ) :
    natToIntMulti (Fin.snoc hInit hLast) = Fin.snoc (natToIntMulti hInit) (hLast : ℤ) := by
  ext i; exact Fin.lastCases (by simp) (fun m ↦ by simp) i

@[simp]
theorem applySign_snoc {j : ℕ} (σ : Fin j → ℤ) (s : ℤ) (hInit : Fin j → ℕ) (hLast : ℕ) :
    applySign (Fin.snoc σ s) (Fin.snoc hInit hLast) =
      Fin.snoc (applySign σ hInit) (s * (hLast : ℤ)) := by
  ext i; exact Fin.lastCases (by simp) (fun m ↦ by simp) i

private theorem snoc_one_one {j : ℕ} :
    Fin.snoc (1 : Fin j → ℤ) (1 : ℤ) = (1 : Fin (j + 1) → ℤ) := by
  ext i; exact Fin.lastCases (by simp) (fun m ↦ by simp) i

private theorem mem_signFlips_snoc_iff {j : ℕ} {hInit : Fin j → ℕ} {hLast : ℕ} {σ : Fin j → ℤ}
    {s : ℤ} :
    Fin.snoc σ s ∈ signFlips (Fin.snoc hInit hLast) ↔
      σ ∈ signFlips hInit ∧ (s = 1 ∨ s = -1) ∧ (hLast = 0 → s = 1) := by
  rw [mem_signFlips, mem_signFlips]
  exact ⟨fun ⟨hpm, hzero⟩ ↦
    ⟨⟨fun i ↦ by simpa using hpm i.castSucc,
      fun i hi ↦ by simpa using hzero i.castSucc (by simpa using hi)⟩,
      by simpa using hpm (Fin.last j),
      fun hh ↦ by simpa using hzero (Fin.last j) (by simpa using hh)⟩,
    fun ⟨⟨hpm, hzero⟩, hs, hh⟩ ↦
      ⟨fun i ↦ Fin.lastCases (by simpa using hs) (fun m ↦ by simpa using hpm m) i,
        fun i hi ↦ Fin.lastCases (fun h0 ↦ by simpa using hh (by simpa using h0))
          (fun m hm ↦ by simpa using hzero m (by simpa using hm)) i hi⟩⟩

/-- Incremental dictionary correctness: `updateDictEntry` applied to `signFlipDictEntry z hInit`
computes `signFlipDictEntry (Fin.snoc z ζ) (Fin.snoc hInit hLast)` exactly. -/
@[simp]
theorem updateDictEntry_signFlipDictEntry {j : ℕ} (z : Fin j → ℤ) (hInit : Fin j → ℕ)
    (hLast : ℕ) (ζ : ℤ) :
    updateDictEntry (signFlipDictEntry z hInit) hLast ζ =
      signFlipDictEntry (Fin.snoc z ζ) (Fin.snoc hInit hLast) := by
  by_cases hh : hLast = 0
  · subst hh; rw [updateDictEntry_zero]; ext1; · simp
    ext w; simp only [mem_signFlipDictEntry_snd, mem_signFlipsNeId]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, ⟨hσ1, hσ⟩, rfl⟩
      exact ⟨Fin.snoc σ 1, ⟨fun h ↦ hσ1 ((Fin.snoc_inj.mp (snoc_one_one.symm ▸ h)).1),
        mem_signFlips_snoc_iff.mpr ⟨hσ, Or.inl rfl, fun _ ↦ rfl⟩⟩, by simp⟩
    · rintro ⟨τ, ⟨hτ1, hτ⟩, rfl⟩
      rw [← Fin.snoc_init_self τ] at hτ1 hτ ⊢
      rcases mem_signFlips_snoc_iff.mp hτ with ⟨hinit, _, hs⟩
      rw [hs rfl] at hτ1 ⊢
      exact ⟨Fin.init τ, ⟨fun h1 ↦ hτ1 (by rw [h1, snoc_one_one]), hinit⟩, by simp⟩
  · rw [updateDictEntry_of_ne_zero _ hh]; ext1; · simp
    ext w
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton,
      mem_signFlipDictEntry_snd, mem_signFlipsNeId]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨u, ⟨σ, ⟨hσ1, hσ⟩, rfl⟩, rfl | rfl⟩)
      · refine ⟨Fin.snoc 1 (-1), ⟨?_, mem_signFlips_snoc_iff.mpr ⟨one_mem_signFlips hInit,
          Or.inr rfl, fun h0 ↦ (hh h0).elim⟩⟩, by simp [sub_eq_add_neg]⟩
        rw [ne_eq, ← snoc_one_one, Fin.snoc_inj]; omega
      · exact ⟨Fin.snoc σ 1, ⟨fun h ↦ hσ1 ((Fin.snoc_inj.mp (snoc_one_one.symm ▸ h)).1),
          mem_signFlips_snoc_iff.mpr ⟨hσ, Or.inl rfl, fun h0 ↦ (hh h0).elim⟩⟩, by simp⟩
      · refine ⟨Fin.snoc σ (-1), ⟨?_, mem_signFlips_snoc_iff.mpr ⟨hσ, Or.inr rfl,
          fun h0 ↦ (hh h0).elim⟩⟩, by simp [sub_eq_add_neg]⟩
        rw [ne_eq, ← snoc_one_one, Fin.snoc_inj]; omega
    · rintro ⟨τ, ⟨hτ1, hτ⟩, rfl⟩
      rw [← Fin.snoc_init_self τ] at hτ1 hτ ⊢
      rcases mem_signFlips_snoc_iff.mp hτ with ⟨hinit, hs | hs, _⟩
      · rw [hs] at hτ1 ⊢
        exact Or.inr ⟨dotProduct (applySign (Fin.init τ) hInit) z,
          ⟨Fin.init τ, ⟨fun h1 ↦ hτ1 (by rw [h1, snoc_one_one]), hinit⟩, rfl⟩,
          Or.inl (by simp)⟩
      · rw [hs]
        by_cases h1 : Fin.init τ = 1
        · rw [h1]; exact Or.inl (by simp [sub_eq_add_neg])
        · exact Or.inr ⟨dotProduct (applySign (Fin.init τ) hInit) z,
            ⟨Fin.init τ, ⟨h1, hinit⟩, rfl⟩, Or.inr (by simp [sub_eq_add_neg])⟩

/-! ### 5. Dictionary-Based Admissibility Verification and Aliasing Set Sizes -/

/-- Modular collision test for reconstruction plan `plan` at multi-index `h` with dictionary entry
`entry = (v_{\mathrm{id}}, V_{\mathrm{other}})` against accumulated residue sets `(V, V^*)`
modulo `n`. -/
def violatesPlanCondition (plan : Plan) (n : ℕ) {j : ℕ} (h : Fin j → ℕ)
    (entry : ℤ × Finset ℤ) (V VStar : Finset (ZMod n)) : Bool :=
  let vIdMod : ZMod n := (entry.1 : ZMod n)
  let vOtherMod : Finset (ZMod n) := entry.2.image fun w : ℤ ↦ (w : ZMod n)
  match plan with
  | .plan0 => decide (h ≠ 0) && decide ((0 : ZMod n) ∈ insert vIdMod vOtherMod)
  | .planC => decide (vIdMod ∈ V ∪ VStar) || decide ((vOtherMod ∩ V).Nonempty)
  | .planB =>
      decide (vIdMod ∈ vOtherMod) || decide (vIdMod ∈ V ∪ VStar) ||
        decide ((vOtherMod ∩ V).Nonempty)
  | .planA =>
      decide (vOtherMod.card < 2 ^ supportCard h - 1) || decide (vIdMod ∈ vOtherMod) ||
        decide (vIdMod ∈ V ∪ VStar) || decide ((vOtherMod ∩ (V ∪ VStar)).Nonempty)

theorem violatesPlanCondition_def (plan : Plan) (n : ℕ) {j : ℕ} (h : Fin j → ℕ)
    (entry : ℤ × Finset ℤ) (V VStar : Finset (ZMod n)) :
    violatesPlanCondition plan n h entry V VStar =
      let vIdMod : ZMod n := (entry.1 : ZMod n)
      let vOtherMod : Finset (ZMod n) := entry.2.image fun w : ℤ ↦ (w : ZMod n)
      match plan with
      | .plan0 => decide (h ≠ 0) && decide ((0 : ZMod n) ∈ insert vIdMod vOtherMod)
      | .planC => decide (vIdMod ∈ V ∪ VStar) || decide ((vOtherMod ∩ V).Nonempty)
      | .planB =>
          decide (vIdMod ∈ vOtherMod) || decide (vIdMod ∈ V ∪ VStar) ||
            decide ((vOtherMod ∩ V).Nonempty)
      | .planA =>
          decide (vOtherMod.card < 2 ^ supportCard h - 1) || decide (vIdMod ∈ vOtherMod) ||
            decide (vIdMod ∈ V ∪ VStar) || decide ((vOtherMod ∩ (V ∪ VStar)).Nonempty) := rfl

@[simp, grind =]
theorem violatesPlanCondition_plan0 (n : ℕ) {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset (ZMod n)) :
    violatesPlanCondition .plan0 n h entry V VStar =
      (decide (h ≠ 0) && decide ((0 : ZMod n) ∈
        insert (entry.1 : ZMod n) (entry.2.image fun w : ℤ ↦ (w : ZMod n)))) := rfl

@[simp, grind =]
theorem violatesPlanCondition_planC (n : ℕ) {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset (ZMod n)) :
    violatesPlanCondition .planC n h entry V VStar =
      (decide ((entry.1 : ZMod n) ∈ V ∪ VStar) ||
        decide (((entry.2.image fun w : ℤ ↦ (w : ZMod n)) ∩ V).Nonempty)) := rfl

@[simp, grind =]
theorem violatesPlanCondition_planB (n : ℕ) {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset (ZMod n)) :
    violatesPlanCondition .planB n h entry V VStar =
      (decide ((entry.1 : ZMod n) ∈ entry.2.image fun w : ℤ ↦ (w : ZMod n)) ||
        decide ((entry.1 : ZMod n) ∈ V ∪ VStar) ||
        decide (((entry.2.image fun w : ℤ ↦ (w : ZMod n)) ∩ V).Nonempty)) := rfl

@[simp, grind =]
theorem violatesPlanCondition_planA (n : ℕ) {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset (ZMod n)) :
    violatesPlanCondition .planA n h entry V VStar =
      (decide ((entry.2.image fun w : ℤ ↦ (w : ZMod n)).card < 2 ^ supportCard h - 1) ||
        decide ((entry.1 : ZMod n) ∈ entry.2.image fun w : ℤ ↦ (w : ZMod n)) ||
        decide ((entry.1 : ZMod n) ∈ V ∪ VStar) ||
        decide (((entry.2.image fun w : ℤ ↦ (w : ZMod n)) ∩ (V ∪ VStar)).Nonempty)) := rfl

/-- Set `V = \{h \cdot z \bmod n \mid h \in S\}` of identity sign-flip dot-product residues. -/
def idResidueFinset {m : ℕ} (S : Finset (Fin m → ℕ)) (n : ℕ) (z : Fin m → ℤ) : Finset (ZMod n) :=
  S.image fun k ↦ Int.cast (dotProduct (natToIntMulti k) z)

/-- Set `V^* = \bigcup_{h \in S} \{\sigma(h) \cdot z \bmod n \mid \sigma \in \mathcal{S}_h^*\}`
of non-identity sign-flip dot-product residues. -/
def otherResidueFinset {m : ℕ} (S : Finset (Fin m → ℕ)) (n : ℕ) (z : Fin m → ℤ) :
    Finset (ZMod n) :=
  S.biUnion fun k ↦ (signFlipsNeId k).image fun σ ↦ Int.cast (dotProduct (applySign σ k) z)

theorem idResidueFinset_def {m : ℕ} (S : Finset (Fin m → ℕ)) (n : ℕ) (z : Fin m → ℤ) :
    idResidueFinset S n z = S.image fun k ↦ Int.cast (dotProduct (natToIntMulti k) z) := rfl

theorem otherResidueFinset_def {m : ℕ} (S : Finset (Fin m → ℕ)) (n : ℕ) (z : Fin m → ℤ) :
    otherResidueFinset S n z =
      S.biUnion fun k ↦ (signFlipsNeId k).image fun σ ↦
        Int.cast (dotProduct (applySign σ k) z) := rfl

@[simp, grind =]
theorem mem_idResidueFinset {m : ℕ} {S : Finset (Fin m → ℕ)} {n : ℕ} {z : Fin m → ℤ}
    {r : ZMod n} :
    r ∈ idResidueFinset S n z ↔
      ∃ k ∈ S, (Int.cast (dotProduct (natToIntMulti k) z) : ZMod n) = r := Finset.mem_image

@[simp, grind =]
theorem mem_otherResidueFinset {m : ℕ} {S : Finset (Fin m → ℕ)} {n : ℕ} {z : Fin m → ℤ}
    {r : ZMod n} :
    r ∈ otherResidueFinset S n z ↔
      ∃ k ∈ S, ∃ σ ∈ signFlipsNeId k,
        (Int.cast (dotProduct (applySign σ k) z) : ZMod n) = r := by
  simp [otherResidueFinset_def]

@[simp]
theorem idResidueFinset_empty {m : ℕ} (n : ℕ) (z : Fin m → ℤ) :
    idResidueFinset (∅ : Finset (Fin m → ℕ)) n z = ∅ := by simp [idResidueFinset_def]

@[simp]
theorem otherResidueFinset_empty {m : ℕ} (n : ℕ) (z : Fin m → ℤ) :
    otherResidueFinset (∅ : Finset (Fin m → ℕ)) n z = ∅ := by simp [otherResidueFinset_def]

@[simp]
theorem idResidueFinset_insert {m : ℕ} (h : Fin m → ℕ) (S : Finset (Fin m → ℕ)) (n : ℕ)
    (z : Fin m → ℤ) :
    idResidueFinset (insert h S) n z =
      insert (Int.cast (dotProduct (natToIntMulti h) z)) (idResidueFinset S n z) :=
  Finset.image_insert _ _ _

@[simp]
theorem otherResidueFinset_insert {m : ℕ} (h : Fin m → ℕ) (S : Finset (Fin m → ℕ)) (n : ℕ)
    (z : Fin m → ℤ) :
    otherResidueFinset (insert h S) n z =
      otherResidueFinset S n z ∪
        ((signFlipDictEntry z h).2.image fun w : ℤ ↦ (w : ZMod n)) := by
  classical
  rw [otherResidueFinset_def, Finset.biUnion_insert, Finset.union_comm, signFlipDictEntry_snd,
    Finset.image_image]
  rfl

private theorem card_otherMod_lt_iff {m : ℕ} (n : ℕ) (h : Fin m → ℕ) (z : Fin m → ℤ) :
    ((signFlipDictEntry z h).2.image fun w : ℤ ↦ (w : ZMod n)).card < 2 ^ supportCard h - 1 ↔
      ∃ σ ∈ signFlipsNeId h, ∃ σ' ∈ signFlipsNeId h, σ ≠ σ' ∧
        dotProduct (applySign σ h) z ≡ dotProduct (applySign σ' h) z [ZMOD (n : ℤ)] := by
  have himg : ((signFlipDictEntry z h).2.image fun w : ℤ ↦ (w : ZMod n)) =
      (signFlipsNeId h).image (fun σ ↦ (Int.cast (dotProduct (applySign σ h) z) : ZMod n)) := by
    rw [signFlipDictEntry_snd, Finset.image_image]; rfl
  rw [himg, ← card_signFlipsNeId h]
  have hle := Finset.card_image_le (s := signFlipsNeId h)
    (f := fun σ ↦ (Int.cast (dotProduct (applySign σ h) z) : ZMod n))
  have hlt_iff : ((signFlipsNeId h).image
      (fun σ ↦ (Int.cast (dotProduct (applySign σ h) z) : ZMod n))).card <
      (signFlipsNeId h).card ↔
      ¬ ((signFlipsNeId h).image
        (fun σ ↦ (Int.cast (dotProduct (applySign σ h) z) : ZMod n))).card =
        (signFlipsNeId h).card :=
    ⟨fun hlt heq ↦ (ne_of_lt hlt) heq, fun hne ↦ lt_of_le_of_ne hle hne⟩
  rw [hlt_iff, Finset.card_image_iff]
  simp only [Set.InjOn, Finset.mem_coe, ZMod.intCast_eq_intCast_iff]
  push Not
  simp_rw [and_comm]

private theorem isAdmissible_planC_insert_iff {m : ℕ} {n : ℕ} {S : Finset (Fin m → ℕ)}
    {h : Fin m → ℕ} (hhS : h ∉ S) {z : Fin m → ℤ}
    (hadm : IsAdmissible .planC (S : Set (Fin m → ℕ)) n z) :
    IsAdmissible .planC ((insert h S : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) n z ↔
      violatesPlanCondition .planC n h (signFlipDictEntry z h)
        (idResidueFinset S n z) (otherResidueFinset S n z) = false := by
  have hne_of_mem : ∀ k ∈ S, h ≠ k := fun k hk heq ↦ hhS (heq ▸ hk)
  rw [violatesPlanCondition_planC]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  simp only [Finset.mem_union, not_or, Finset.not_nonempty_iff_eq_empty,
    Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, signFlipDictEntry_fst, Finset.mem_image,
    mem_signFlipDictEntry_snd, mem_idResidueFinset, mem_otherResidueFinset]
  rw [isAdmissible_planC_iff_incremental]
  rw [isAdmissible_planC_iff_incremental] at hadm
  rcases hadm with ⟨⟨hn, hoo⟩, hcross⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, hoo'⟩, hcross'⟩
    refine ⟨⟨fun ⟨k, hk, hmod⟩ ↦ hoo' k (Finset.mem_insert_of_mem hk) h
        (Finset.mem_insert_self h S) (hne_of_mem k hk).symm
        ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod),
      fun ⟨k, hk, σ, hσ, hmod⟩ ↦ hcross' k (Finset.mem_insert_of_mem hk) h
        (Finset.mem_insert_self h S) (hne_of_mem k hk).symm σ hσ
        ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod)⟩,
      fun _ ⟨⟨_, ⟨σ, hσ, rfl⟩, hr⟩, ⟨k, hk, hmod⟩⟩ ↦
        hcross' h (Finset.mem_insert_self h S) k (Finset.mem_insert_of_mem hk)
          (hne_of_mem k hk) σ hσ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hr.trans hmod.symm))⟩
  · rintro ⟨⟨hnid, hnstar⟩, hninter⟩
    refine ⟨⟨hn, fun x hx y hy hxy ↦ ?_⟩, fun x hx y hy hxy σ hσ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun hm ↦ hnid ⟨y, hy, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm.symm⟩
      · exact fun hm ↦ hnid ⟨x, hx, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm⟩
      · exact hoo x hx y hy hxy
    · simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun hm ↦ hninter (Int.cast (dotProduct (applySign σ x) z))
          ⟨⟨_, ⟨σ, hσ, rfl⟩, rfl⟩, ⟨y, hy, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm.symm⟩⟩
      · exact fun hm ↦ hnstar ⟨x, hx, σ, hσ, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm⟩
      · exact hcross x hx y hy hxy σ hσ

private theorem isAdmissible_planB_insert_iff {m : ℕ} {n : ℕ} {S : Finset (Fin m → ℕ)}
    {h : Fin m → ℕ} (hhS : h ∉ S) {z : Fin m → ℤ}
    (hadm : IsAdmissible .planB (S : Set (Fin m → ℕ)) n z) :
    IsAdmissible .planB ((insert h S : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) n z ↔
      violatesPlanCondition .planB n h (signFlipDictEntry z h)
        (idResidueFinset S n z) (otherResidueFinset S n z) = false := by
  have hC_iff := isAdmissible_planC_insert_iff hhS hadm.planC_of_planB
  rw [isAdmissible_planB_iff_planC_and_self] at hadm ⊢
  rw [hC_iff, violatesPlanCondition_planB, violatesPlanCondition_planC]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  simp only [signFlipDictEntry_fst, Finset.mem_image, mem_signFlipDictEntry_snd, Finset.mem_coe,
    Finset.mem_insert]
  refine ⟨fun ⟨⟨hc1, hc2⟩, hself⟩ ↦ ⟨⟨fun ⟨_, ⟨σ, hσ, rfl⟩, hmod⟩ ↦
      hself h (Or.inl rfl) σ hσ ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod), hc1⟩, hc2⟩,
    fun ⟨⟨hnself, hc1⟩, hc2⟩ ↦ ⟨⟨hc1, hc2⟩, fun k hk σ hσ ↦ ?_⟩⟩
  rcases hk with rfl | hk
  · exact fun hm ↦ hnself ⟨_, ⟨σ, hσ, rfl⟩, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm⟩
  · exact hadm.2 k hk σ hσ

/-- Single-element insertion theorem for all four plans: extending an admissible finite set `S` by
`h ∉ S` preserves `IsAdmissible plan` iff `violatesPlanCondition` returns `false`. -/
theorem isAdmissible_insert_iff_violatesPlanCondition_eq_false {m : ℕ} (plan : Plan) {n : ℕ}
    {S : Finset (Fin m → ℕ)} {h : Fin m → ℕ} (hhS : h ∉ S) {z : Fin m → ℤ}
    (hadm : IsAdmissible plan (S : Set (Fin m → ℕ)) n z) :
    IsAdmissible plan ((insert h S : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) n z ↔
      violatesPlanCondition plan n h (signFlipDictEntry z h)
        (idResidueFinset S n z) (otherResidueFinset S n z) = false := by
  cases plan with
  | plan0 =>
      rw [violatesPlanCondition_plan0]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
      simp only [Finset.mem_insert, signFlipDictEntry_fst, Finset.mem_image,
        mem_signFlipDictEntry_snd]
      rw [isAdmissible_plan0_iff] at hadm ⊢
      rcases hadm with ⟨hn, h0S⟩
      refine ⟨?_, fun hcond ↦ ⟨hn, fun x hx hne0 ↦ ?_⟩⟩
      · rintro ⟨_, h0'⟩
        by_cases hh0 : h = 0
        · exact Or.inl hh0
        · refine Or.inr ?_
          rintro (hid | ⟨w, ⟨σ, hσ, rfl⟩, hmod⟩)
          · rw [← Int.cast_zero] at hid
            exact h0' _ (natToIntMulti_mem_mirroredSet (Finset.mem_insert_self h S))
              (natToIntMulti_eq_zero_iff.not.mpr hh0)
              ((ZMod.intCast_eq_intCast_iff 0 (dotProduct (natToIntMulti h) z) n).mp hid).symm
          · have hσm := (mem_signFlipsNeId.mp hσ).2
            rw [← Int.cast_zero] at hmod
            have hne0 : applySign σ h ≠ 0 := by
              rw [ne_eq, ← intAbsMulti_eq_zero_iff, intAbsMulti_applySign hσm]; exact hh0
            exact h0' _ (applySign_mem_mirroredSet (Finset.mem_insert_self h S) hσm) hne0
              ((ZMod.intCast_eq_intCast_iff (dotProduct (applySign σ h) z) 0 n).mp hmod)
      · rw [mem_mirroredSet, Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with habs | habs
        · rcases hcond with hh0 | hnot0
          · exfalso; rw [hh0, intAbsMulti_eq_zero_iff] at habs; exact hne0 habs
          · intro hm
            apply hnot0
            have hcast : (Int.cast (dotProduct x z) : ZMod n) = 0 := by
              simpa using (ZMod.intCast_eq_intCast_iff (dotProduct x z) 0 n).mpr hm
            by_cases h1 : intSign x = 1
            · left
              have hx_eq : x = natToIntMulti h := by
                rw [← applySign_intSign_intAbsMulti x, habs, h1, applySign_one]
              rw [← hx_eq, hcast]
            · right
              exact ⟨dotProduct x z, ⟨intSign x, mem_signFlipsNeId.mpr ⟨h1, habs ▸
                intSign_mem_signFlips x⟩, by rw [← habs, applySign_intSign_intAbsMulti]⟩, hcast⟩
        · exact h0S x (mem_mirroredSet.mpr habs) hne0
  | planC => exact isAdmissible_planC_insert_iff hhS hadm
  | planB => exact isAdmissible_planB_insert_iff hhS hadm
  | planA =>
      have hB_iff := isAdmissible_planB_insert_iff hhS hadm.planB_of_planA
      have hne_of_mem : ∀ k ∈ S, h ≠ k := fun k hk heq ↦ hhS (heq ▸ hk)
      rw [isAdmissible_planA_iff_planB_and_other] at hadm ⊢
      rw [hB_iff, violatesPlanCondition_planA, violatesPlanCondition_planB]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      simp only [card_otherMod_lt_iff, Finset.not_nonempty_iff_eq_empty,
        Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
        mem_signFlipDictEntry_snd, mem_idResidueFinset, mem_otherResidueFinset, Finset.mem_coe,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨hb1, hb2⟩, hb3⟩, hsame, hdiff⟩
        refine ⟨⟨⟨fun ⟨σ, hσ, σ', hσ', hne, hm⟩ ↦ hsame h (Or.inl rfl) σ hσ σ' hσ' hne hm,
          hb1⟩, hb2⟩, ?_⟩
        rintro r ⟨⟨w, ⟨σ, hσ, rfl⟩, hr⟩, hV | ⟨k, hk, σ', hσ', hmod⟩⟩
        · exact hb3 r ⟨⟨_, ⟨σ, hσ, rfl⟩, hr⟩, hV⟩
        · exact hdiff h (Or.inl rfl) k (Or.inr hk) (hne_of_mem k hk) σ hσ σ' hσ'
            ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hr.trans hmod.symm))
      · rintro ⟨⟨⟨hnsame, hb1⟩, hb2⟩, hninter⟩
        refine ⟨⟨⟨hb1, hb2⟩, fun r ⟨hw, hk⟩ ↦ hninter r ⟨hw, Or.inl hk⟩⟩,
          fun k hk σ hσ σ' hσ' hne ↦ ?_, fun x hx y hy hxy σ hσ σ' hσ' ↦ ?_⟩
        · rcases hk with rfl | hk
          · exact fun hm ↦ hnsame ⟨σ, hσ, σ', hσ', hne, hm⟩
          · exact hadm.2.1 k hk σ hσ σ' hσ' hne
        · rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact fun hm ↦ hninter (Int.cast (dotProduct (applySign σ x) z))
              ⟨⟨_, ⟨σ, hσ, rfl⟩, rfl⟩,
                Or.inr ⟨y, hy, σ', hσ', (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm.symm⟩⟩
          · exact fun hm ↦ hninter (Int.cast (dotProduct (applySign σ' y) z))
              ⟨⟨_, ⟨σ', hσ', rfl⟩, rfl⟩,
                Or.inr ⟨x, hx, σ, hσ, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm⟩⟩
          · exact hadm.2.2 x hx y hy hxy σ hσ σ' hσ'

/-- Recursive list traversal underlying `admissibilityVerification`, accumulating residue sets
`(V, V^*)` and output dictionary `DOut` while short-circuiting on modular collisions. -/
noncomputable def admissibilityVerificationLoop (plan : Plan) {j : ℕ} (D : SignFlipDict j)
    (n : ℕ) (ζ : ℤ) :
    List (Fin (j + 1) → ℕ) → Finset (ZMod n) → Finset (ZMod n) → SignFlipDict (j + 1) →
      Bool × SignFlipDict (j + 1)
  | [], _, _, DOut => (true, DOut)
  | h :: hs, V, VStar, DOut =>
      let entry := updateDictEntry (D (prefixMulti j (Nat.le_succ j) h)) (h (Fin.last j)) ζ
      if violatesPlanCondition plan n h entry V VStar then
        (false, fun _ ↦ (0, ∅))
      else
        admissibilityVerificationLoop plan D n ζ hs
          (insert (entry.1 : ZMod n) V)
          (VStar ∪ entry.2.image fun w : ℤ ↦ (w : ZMod n))
          (Function.update DOut h entry)

/-- Dictionary-based incremental admissibility verification for `(n, [\mathbf{z}, \zeta])` on a
finite multi-index set `Λ : Finset (Fin (j + 1) → ℕ)` given precomputed prefix dictionary `D`. -/
noncomputable def admissibilityVerification (plan : Plan) {j : ℕ}
    (Λ : Finset (Fin (j + 1) → ℕ)) (D : SignFlipDict j) (n : ℕ) (ζ : ℤ) :
    Bool × SignFlipDict (j + 1) :=
  if n = 0 then (false, fun _ ↦ (0, ∅))
  else admissibilityVerificationLoop plan D n ζ Λ.toList ∅ ∅ (fun _ ↦ (0, ∅))

theorem admissibilityVerification_def (plan : Plan) {j : ℕ}
    (Λ : Finset (Fin (j + 1) → ℕ)) (D : SignFlipDict j) (n : ℕ) (ζ : ℤ) :
    admissibilityVerification plan Λ D n ζ =
      if n = 0 then (false, fun _ ↦ (0, ∅))
      else admissibilityVerificationLoop plan D n ζ Λ.toList ∅ ∅ (fun _ ↦ (0, ∅)) := rfl

@[simp]
theorem admissibilityVerification_zero_modulus (plan : Plan) {j : ℕ}
    (Λ : Finset (Fin (j + 1) → ℕ)) (D : SignFlipDict j) (ζ : ℤ) :
    admissibilityVerification plan Λ D 0 ζ = (false, fun _ ↦ (0, ∅)) := rfl

private theorem admissibilityVerificationLoop_spec (plan : Plan) {j : ℕ} (D : SignFlipDict j)
    {n : ℕ} (z : Fin j → ℤ) (ζ : ℤ) :
    ∀ (l : List (Fin (j + 1) → ℕ)) (S : Finset (Fin (j + 1) → ℕ))
      (V VStar : Finset (ZMod n)) (DOut : SignFlipDict (j + 1)),
      l.Nodup →
      (∀ x ∈ l, x ∉ S) →
      (∀ x ∈ l,
        D (prefixMulti j (Nat.le_succ j) x) =
          signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x)) →
      IsAdmissible plan (S : Set (Fin (j + 1) → ℕ)) n (Fin.snoc z ζ) →
      V = idResidueFinset S n (Fin.snoc z ζ) →
      VStar = otherResidueFinset S n (Fin.snoc z ζ) →
      SignFlipDictAgrees S (Fin.snoc z ζ) DOut →
      ((admissibilityVerificationLoop plan D n ζ l V VStar DOut).1 = true ↔
        IsAdmissible plan ((S ∪ l.toFinset : Finset _) : Set _) n (Fin.snoc z ζ)) ∧
      ((admissibilityVerificationLoop plan D n ζ l V VStar DOut).1 = true →
        SignFlipDictAgrees (S ∪ l.toFinset) (Fin.snoc z ζ)
          (admissibilityVerificationLoop plan D n ζ l V VStar DOut).2)
  | [], S, _, _, DOut, _, _, _, hadmS, _, _, hDOut =>
      ⟨by simp [admissibilityVerificationLoop, hadmS],
        fun _ ↦ by simpa [admissibilityVerificationLoop] using hDOut⟩
  | h :: hs, S, V, VStar, DOut, hnodup, hdisj, hD, hadmS, hV, hVStar, hDOut => by
      subst hV; subst hVStar
      rcases List.nodup_cons.mp hnodup with ⟨hh_hs, hnodup_hs⟩
      have hhS : h ∉ S := hdisj h List.mem_cons_self
      have hentry :
          updateDictEntry (D (prefixMulti j (Nat.le_succ j) h)) (h (Fin.last j)) ζ =
            signFlipDictEntry (Fin.snoc z ζ) h := by
        rw [hD h List.mem_cons_self, updateDictEntry_signFlipDictEntry, snoc_prefixMulti_last]
      have hunion : insert h S ∪ hs.toFinset = S ∪ (h :: hs).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      dsimp only [admissibilityVerificationLoop]
      rw [hentry]
      by_cases hviol :
          violatesPlanCondition plan n h (signFlipDictEntry (Fin.snoc z ζ) h)
            (idResidueFinset S n (Fin.snoc z ζ))
            (otherResidueFinset S n (Fin.snoc z ζ)) = true
      · simp only [hviol, ↓reduceIte]
        refine ⟨⟨fun hfalse ↦ absurd hfalse (by decide), fun hadmAll ↦ ?_⟩,
          fun hfalse ↦ absurd hfalse (by decide)⟩
        have hsub : ((insert h S : Finset (Fin (j + 1) → ℕ)) : Set (Fin (j + 1) → ℕ)) ⊆
            ((S ∪ (h :: hs).toFinset : Finset (Fin (j + 1) → ℕ)) : Set (Fin (j + 1) → ℕ)) := by
          rw [← hunion]; exact Finset.coe_subset.mpr Finset.subset_union_left
        have hfalse := (isAdmissible_insert_iff_violatesPlanCondition_eq_false plan hhS hadmS).mp
          (hadmAll.mono hsub)
        rw [hviol] at hfalse; exact absurd hfalse (by decide)
      · simp only [hviol]
        have hadmIns := (isAdmissible_insert_iff_violatesPlanCondition_eq_false plan hhS hadmS).mpr
          (Bool.eq_false_iff.mpr hviol)
        have hdisj' : ∀ x ∈ hs, x ∉ insert h S := fun x hx hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hxS
          · exact hh_hs hx
          · exact hdisj x (List.mem_cons_of_mem h hx) hxS
        have hD' : ∀ x ∈ hs,
            D (prefixMulti j (Nat.le_succ j) x) =
              signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x) :=
          fun x hx ↦ hD x (List.mem_cons_of_mem h hx)
        have hDOut' : SignFlipDictAgrees (insert h S) (Fin.snoc z ζ)
            (Function.update DOut h (signFlipDictEntry (Fin.snoc z ζ) h)) := fun k hk ↦ by
          by_cases hkh : k = h
          · subst k; exact Function.update_self h _ DOut
          · rw [Function.update_of_ne hkh]
            exact hDOut k (Finset.mem_of_mem_insert_of_ne hk hkh)
        have hIH := admissibilityVerificationLoop_spec plan D z ζ hs (insert h S) _ _ _
          hnodup_hs hdisj' hD' hadmIns
          (idResidueFinset_insert h S n (Fin.snoc z ζ)).symm
          (otherResidueFinset_insert h S n (Fin.snoc z ζ)).symm hDOut'
        rwa [hunion] at hIH

/-- Soundness and completeness of `admissibilityVerification`: when `D` agrees with
`signFlipDictEntry z` on `prefixFinset j (Nat.le_succ j) Λ`, the boolean flag equals `true` if and
only if `(n, Fin.snoc z ζ)` is admissible for `plan` on `Λ`. -/
theorem admissibilityVerification_fst_eq_true_iff {plan : Plan} {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {D : SignFlipDict j} {n : ℕ} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D) :
    (admissibilityVerification plan Λ D n ζ).1 = true ↔
      IsAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) n (Fin.snoc z ζ) := by
  rw [admissibilityVerification_def]
  split_ifs with hn0
  · subst hn0; exact ⟨by simp, fun hadm ↦ (Nat.lt_irrefl 0 hadm.pos).elim⟩
  · have hadm0 : IsAdmissible plan ((∅ : Finset (Fin (j + 1) → ℕ)) : Set _) n (Fin.snoc z ζ) := by
      simpa using Nat.pos_of_ne_zero hn0
    have hD_list : ∀ x ∈ Λ.toList, D (prefixMulti j (Nat.le_succ j) x) =
        signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x) :=
      fun x hx ↦ hD _ (mem_prefixFinset.mpr ⟨x, Finset.mem_toList.mp hx, rfl⟩)
    simpa [Finset.toList_toFinset] using
      (admissibilityVerificationLoop_spec plan D z ζ Λ.toList ∅ ∅ ∅ (fun _ ↦ (0, ∅))
        (Finset.nodup_toList Λ) (by simp) hD_list hadm0 (idResidueFinset_empty _ _).symm
        (otherResidueFinset_empty _ _).symm (signFlipDictAgrees_empty _ _)).1

/-- Negated form of `admissibilityVerification_fst_eq_true_iff`: the boolean flag equals `false`
iff `(n, Fin.snoc z ζ)` is not admissible for `plan` on `Λ`. -/
theorem admissibilityVerification_fst_eq_false_iff {plan : Plan} {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {D : SignFlipDict j} {n : ℕ} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D) :
    (admissibilityVerification plan Λ D n ζ).1 = false ↔
      ¬ IsAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) n (Fin.snoc z ζ) := by
  rw [← Bool.not_eq_true, admissibilityVerification_fst_eq_true_iff hD]

/-- Dictionary output correctness of `admissibilityVerification`: whenever the boolean flag is
`true`, the returned dictionary agrees with `signFlipDictEntry (Fin.snoc z ζ)` on `Λ`. -/
theorem admissibilityVerification_snd_agrees {plan : Plan} {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {D : SignFlipDict j} {n : ℕ} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D)
    (hok : (admissibilityVerification plan Λ D n ζ).1 = true) :
    SignFlipDictAgrees Λ (Fin.snoc z ζ) (admissibilityVerification plan Λ D n ζ).2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp at hok
  · simp only [admissibilityVerification_def, hn0, ↓reduceIte] at hok ⊢
    have hadm0 : IsAdmissible plan ((∅ : Finset (Fin (j + 1) → ℕ)) : Set _) n (Fin.snoc z ζ) := by
      simpa using Nat.pos_of_ne_zero hn0
    have hD_list : ∀ x ∈ Λ.toList, D (prefixMulti j (Nat.le_succ j) x) =
        signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x) :=
      fun x hx ↦ hD _ (mem_prefixFinset.mpr ⟨x, Finset.mem_toList.mp hx, rfl⟩)
    simpa [Finset.toList_toFinset] using
      (admissibilityVerificationLoop_spec plan D z ζ Λ.toList ∅ ∅ ∅ (fun _ ↦ (0, ∅))
        (Finset.nodup_toList Λ) (by simp) hD_list hadm0 (idResidueFinset_empty _ _).symm
        (otherResidueFinset_empty _ _).symm (signFlipDictAgrees_empty _ _)).2 hok

/-- Prefix-projection specialization of `admissibilityVerification_fst_eq_true_iff` at step
`j + 1 ≤ d` on `prefixFinset (j + 1) hj Λ`. -/
theorem admissibilityVerification_prefixFinset_fst_eq_true_iff {d j : ℕ} (hj : j + 1 ≤ d)
    {plan : Plan} {Λ : Finset (Fin d → ℕ)} {D : SignFlipDict j} {n : ℕ} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_of_succ_le hj) Λ) z D) :
    (admissibilityVerification plan (prefixFinset (j + 1) hj Λ) D n ζ).1 = true ↔
      IsAdmissible plan (prefixSet (j + 1) hj (Λ : Set (Fin d → ℕ))) n (Fin.snoc z ζ) := by
  have hD' :
      SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) (prefixFinset (j + 1) hj Λ)) z D := by
    rwa [prefixFinset_comp]
  rw [admissibilityVerification_fst_eq_true_iff hD', coe_prefixFinset]

/-- Prefix-projection specialization of `admissibilityVerification_snd_agrees` at `j + 1 ≤ d`. -/
theorem admissibilityVerification_prefixFinset_snd_agrees {d j : ℕ} (hj : j + 1 ≤ d)
    {plan : Plan} {Λ : Finset (Fin d → ℕ)} {D : SignFlipDict j} {n : ℕ} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_of_succ_le hj) Λ) z D)
    (hok : (admissibilityVerification plan (prefixFinset (j + 1) hj Λ) D n ζ).1 = true) :
    SignFlipDictAgrees (prefixFinset (j + 1) hj Λ) (Fin.snoc z ζ)
      (admissibilityVerification plan (prefixFinset (j + 1) hj Λ) D n ζ).2 :=
  admissibilityVerification_snd_agrees (by rwa [prefixFinset_comp]) hok

/-- Pruning soundness on lower sets: if `admissibilityVerification` rejects
`(n, [z_{[j]}, z_{j+1}])` at dimension `j + 1 ≤ d` on a lower set `Λ`, then `(n, z)` is not
admissible on `Λ`. -/
theorem not_isAdmissible_of_admissibilityVerification_eq_false {d j : ℕ} (hj : j + 1 ≤ d)
    {plan : Plan} {Λ : Finset (Fin d → ℕ)} (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ)))
    {D : SignFlipDict j} {n : ℕ} {z : Fin d → ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_of_succ_le hj) Λ)
      (prefixMulti j (Nat.le_of_succ_le hj) z) D)
    (hfalse :
      (admissibilityVerification plan (prefixFinset (j + 1) hj Λ) D n (z ⟨j, hj⟩)).1 = false) :
    ¬ IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z := by
  intro hadm
  have hpref := hadm.prefixSet hΛ hj
  have hsnoc : Fin.snoc (prefixMulti j (Nat.le_of_succ_le hj) z) (z ⟨j, hj⟩) =
      prefixMulti (j + 1) hj z := by
    ext i; exact Fin.lastCases (by simp [Fin.castLE]) (fun m ↦ by simp [Fin.snoc_castSucc]) i
  rw [← hsnoc, ← admissibilityVerification_prefixFinset_fst_eq_true_iff hj hD, hfalse] at hpref
  exact absurd hpref (by decide)

private theorem sdiff_mirroredFinset_image_natToIntMulti {m : ℕ} (Λ : Finset (Fin m → ℕ)) :
    mirroredFinset Λ \ Λ.image natToIntMulti =
      Λ.biUnion fun h ↦ (signFlipsNeId h).image fun σ ↦ applySign σ h := by
  ext x
  simp only [Finset.mem_sdiff, mem_mirroredFinset, Finset.mem_image, Finset.mem_biUnion,
    mem_signFlipsNeId]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨intAbsMulti x, hx, intSign x,
      ⟨fun h1 ↦ hnot ⟨intAbsMulti x, hx, ?_⟩, intSign_mem_signFlips x⟩,
      applySign_intSign_intAbsMulti x⟩, ?_⟩
  · rw [← applySign_one (intAbsMulti x), ← h1, applySign_intSign_intAbsMulti]
  · rintro ⟨h, hh, σ, ⟨hσ1, hσ⟩, rfl⟩
    rw [intAbsMulti_applySign hσ]
    exact ⟨hh, fun ⟨_, _, heq⟩ ↦ hσ1 ((applySign_eq_natToIntMulti_iff hσ).mp heq.symm).2⟩

/-- Under Plan A admissibility on `Λ`, the identity dot-product residue set `V` modulo `n` has
cardinality `#Λ`, and the non-identity sign-flip residue set `V^*` has cardinality
`#\mathcal{M}(\Lambda) - #\Lambda`. -/
theorem card_aliasing_sets_planA {m : ℕ} {Λ : Finset (Fin m → ℕ)} {n : ℕ} {z : Fin m → ℤ}
    (hadm : IsAdmissible .planA (Λ : Set (Fin m → ℕ)) n z) :
    (idResidueFinset Λ n z).card = Λ.card ∧
      (otherResidueFinset Λ n z).card = (mirroredFinset Λ).card - Λ.card := by
  let φ : (Fin m → ℤ) → ZMod n := fun x ↦ Int.cast (dotProduct x z)
  have hinj : Set.InjOn φ (mirroredFinset Λ) := fun x hx y hy heq ↦ by
    by_contra hne
    exact hadm.2 x (coe_mirroredFinset Λ ▸ hx) y (coe_mirroredFinset Λ ▸ hy) hne
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp heq)
  have hsub_id : (Λ.image natToIntMulti : Finset (Fin m → ℤ)) ⊆ mirroredFinset Λ := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩; exact natToIntMulti_mem_mirroredFinset hh
  have hid_eq : idResidueFinset Λ n z = (Λ.image natToIntMulti).image φ := by
    rw [idResidueFinset_def, Finset.image_image]; rfl
  have hother_eq : otherResidueFinset Λ n z =
      (mirroredFinset Λ \ Λ.image natToIntMulti).image φ := by
    rw [sdiff_mirroredFinset_image_natToIntMulti, otherResidueFinset_def, Finset.biUnion_image]
    refine Finset.biUnion_congr rfl fun h _ ↦ ?_; rw [Finset.image_image]; rfl
  exact ⟨by rw [hid_eq, Finset.card_image_of_injOn (hinj.mono hsub_id),
      Finset.card_image_of_injective Λ injective_natToIntMulti],
    by rw [hother_eq, Finset.card_image_of_injOn (hinj.mono Finset.sdiff_subset),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_id,
      Finset.card_image_of_injective Λ injective_natToIntMulti]⟩

end Papers.arxiv_2406_10145

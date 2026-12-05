module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16153.Defs
public import PaperLib.Analysis.Fourier.BabenkoBeckner.CentralLimit
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PaperLib.Analysis.BooleanFunction.ComplexSpectral

/-!
# Dyadic Filtrations, Haar and Rademacher Systems, and Best Constants

This file develops the dyadic partition filtration on `[0, 1)` (`UnitIco`), the Haar and
Rademacher function systems, their discrete martingale-difference realizations (`haarMDSystem`,
`rademacherMDSystem`), the Khintchine-type constants `A_haar`, `A_rademacher`,
`rademacherUnitNorm`, and `khintchineGaussianConst`, the measure-preserving binary encoding from
`UnitIco` to `Fin n → Bool`, the comparison chain
`rademacherUnitNorm p n ≤ A_rademacher p n ≤ A_haar p n ≤ A_const p n`, and the exact realization
of any dyadic discrete MD-system as a Haar MD-system. All results use only standard Lean axioms.

References: Karagulyan, *On the best constants in Khintchine type inequalities for martingales*,
arXiv:2401.16153, Sections 1.1 and 1.3.
-/

namespace Papers.arxiv_2401_16153

universe u

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

public section

/-! ### 1. Dyadic Intervals and Dyadic Partition Filtration on `UnitIco` -/

/-- The `j`-th dyadic interval `[j / 2^k, (j + 1) / 2^k)` at scale `k`. -/
noncomputable def dyadicIco (k j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Unfolding lemma for `dyadicIco`. -/
lemma dyadicIco_def (k j : ℕ) :
    dyadicIco k j = Set.Ico ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) := by rfl

/-- Membership characterization for `dyadicIco`. -/
@[simp]
lemma mem_dyadicIco {k j : ℕ} {x : ℝ} :
    x ∈ dyadicIco k j ↔ (j : ℝ) / (2 : ℝ) ^ k ≤ x ∧ x < ((j : ℝ) + 1) / (2 : ℝ) ^ k := by rfl

/-- The `j`-th dyadic atom at scale `k` as a subset of `UnitIco`. -/
noncomputable def dyadicAtom (k j : ℕ) : Set UnitIco :=
  Subtype.val ⁻¹' dyadicIco k j

/-- Unfolding lemma for `dyadicAtom`. -/
lemma dyadicAtom_def (k j : ℕ) : dyadicAtom k j = Subtype.val ⁻¹' dyadicIco k j := by rfl

/-- Membership characterization for `dyadicAtom`. -/
lemma mem_dyadicAtom {k j : ℕ} {x : UnitIco} :
    x ∈ dyadicAtom k j ↔ x.1 ∈ dyadicIco k j := by rfl

/-- Every dyadic interval is measurable in `ℝ`. -/
lemma measurableSet_dyadicIco (k j : ℕ) : MeasurableSet (dyadicIco k j) :=
  measurableSet_Ico

/-- Every dyadic atom is measurable in `UnitIco`. -/
lemma measurableSet_dyadicAtom (k j : ℕ) : MeasurableSet (dyadicAtom k j) :=
  (measurableSet_dyadicIco k j).preimage measurable_subtype_coe

/-- For `x ≥ 0`, membership in `dyadicIco k j` is equivalent to `⌊2^k * x⌋₊ = j`. -/
lemma mem_dyadicIco_iff_floor {k j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ∈ dyadicIco k j ↔ ⌊(2 : ℝ) ^ k * x⌋₊ = j := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [mem_dyadicIco, div_le_iff₀ hpos, lt_div_iff₀ hpos, mul_comm x,
    Nat.floor_eq_iff (mul_nonneg hpos.le hx)]

/-- Membership in `dyadicAtom k j` is equivalent to `⌊2^k * x⌋₊ = j`. -/
lemma mem_dyadicAtom_iff_floor {k j : ℕ} {x : UnitIco} :
    x ∈ dyadicAtom k j ↔ ⌊(2 : ℝ) ^ k * x.1⌋₊ = j :=
  mem_dyadicIco_iff_floor x.2.1

/-- For `x : UnitIco`, `⌊2^k * x⌋₊ < 2^k`. -/
lemma floor_two_pow_mul_lt (k : ℕ) (x : UnitIco) :
    ⌊(2 : ℝ) ^ k * x.1⌋₊ < 2 ^ k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : (2 : ℝ) ^ k * x.1 < ((2 ^ k : ℕ) : ℝ) := by push_cast; nlinarith [x.2.2]
  exact (Nat.floor_lt (mul_nonneg hpos.le x.2.1)).mpr hlt

/-- Every dyadic atom with `j < 2^k` is nonempty. -/
lemma dyadicAtom_nonempty {k j : ℕ} (hj : j < 2 ^ k) : (dyadicAtom k j).Nonempty := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : (j : ℝ) / (2 : ℝ) ^ k < 1 := (div_lt_one hpos).mpr (by exact_mod_cast hj)
  refine ⟨⟨(j : ℝ) / (2 : ℝ) ^ k, div_nonneg (Nat.cast_nonneg j) hpos.le, hlt⟩, ?_⟩
  rw [mem_dyadicAtom, mem_dyadicIco]
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hpos⟩

/-- Measure of `dyadicAtom k j` for `j < 2^k` is `2⁻ᵏ`. -/
lemma unitIcoMeasure_dyadicAtom {k j : ℕ} (hj : j < 2 ^ k) :
    unitIcoMeasure (dyadicAtom k j) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ha : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ k := div_nonneg (Nat.cast_nonneg j) hpos.le
  have hb : ((j : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hj)
  rw [dyadicAtom_def, dyadicIco_def, unitIcoMeasure_preimage_Ico ha hb]
  have hsub : ((j : ℝ) + 1) / (2 : ℝ) ^ k - (j : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
    field_simp; ring
  rw [hsub, ← inv_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Distinct dyadic intervals at the same scale are disjoint. -/
lemma dyadicIco_disjoint {k i j : ℕ} (h : i ≠ j) : Disjoint (dyadicIco k i) (dyadicIco k j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg i) hpos.le) hxi.1
  exact h (((mem_dyadicIco_iff_floor hx0).mp hxi).symm.trans ((mem_dyadicIco_iff_floor hx0).mp hxj))

/-- Distinct dyadic atoms at the same scale are disjoint. -/
lemma dyadicAtom_disjoint {k i j : ℕ} (h : i ≠ j) :
    Disjoint (dyadicAtom k i) (dyadicAtom k j) :=
  (dyadicIco_disjoint h).preimage Subtype.val

/-- Each dyadic interval splits into its two child dyadic intervals. -/
lemma dyadicIco_split (k j : ℕ) :
    dyadicIco k j = dyadicIco (k + 1) (2 * j) ∪ dyadicIco (k + 1) (2 * j + 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have h1 : (j : ℝ) / (2 : ℝ) ^ k = ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ k = (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]; field_simp; ring
  have hmid : (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) =
      ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by push_cast; rfl
  have hle1 : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤
      (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hle2 : (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤
      (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le
  rw [dyadicIco_def, dyadicIco_def, dyadicIco_def, h1, h2, ← hmid]
  exact (Set.Ico_union_Ico_eq_Ico hle1 hle2).symm

/-- Each dyadic atom splits into its two child dyadic atoms. -/
lemma dyadicAtom_split (k j : ℕ) :
    dyadicAtom k j = dyadicAtom (k + 1) (2 * j) ∪ dyadicAtom (k + 1) (2 * j + 1) := by
  rw [dyadicAtom_def, dyadicIco_split, Set.preimage_union]; rfl

/-- At level `0`, the unique dyadic atom is `Set.univ`. -/
lemma dyadicAtom_zero_zero : dyadicAtom 0 0 = Set.univ := by
  ext x
  simp only [mem_dyadicAtom, mem_dyadicIco, Nat.cast_zero, pow_zero, div_one, zero_add,
    Set.mem_univ, iff_true]
  exact x.2

/-- Dyadic atoms at scale `k` cover `Set.univ`. -/
lemma dyadicAtom_biUnion_eq_univ (k : ℕ) :
    (⋃ j ∈ Finset.range (2 ^ k), dyadicAtom k j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
  exact ⟨⌊(2 : ℝ) ^ k * x.1⌋₊, floor_two_pow_mul_lt k x, mem_dyadicAtom_iff_floor.mpr rfl⟩

/-- Parent inclusion for dyadic intervals: `dyadicIco (k + 1) l ⊆ dyadicIco k (l / 2)`. -/
lemma dyadicIco_succ_subset (k l : ℕ) : dyadicIco (k + 1) l ⊆ dyadicIco k (l / 2) := by
  rw [dyadicIco_split k (l / 2)]
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m by omega]; exact Set.subset_union_left
  · rw [show (2 * m + 1) / 2 = m by omega]; exact Set.subset_union_right

/-- Parent inclusion for dyadic atoms: `dyadicAtom (k + 1) l ⊆ dyadicAtom k (l / 2)`. -/
lemma dyadicAtom_succ_subset (k l : ℕ) : dyadicAtom (k + 1) l ⊆ dyadicAtom k (l / 2) :=
  Set.preimage_mono (dyadicIco_succ_subset k l)

/-- Ancestor inclusion for dyadic atoms: for `k ≤ n`,
`dyadicAtom n l ⊆ dyadicAtom k (l / 2 ^ (n - k))`. -/
lemma dyadicAtom_subset_ancestor {k n : ℕ} (hkn : k ≤ n) (l : ℕ) :
    dyadicAtom n l ⊆ dyadicAtom k (l / 2 ^ (n - k)) := by
  induction n generalizing l with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hsub := (dyadicAtom_succ_subset m l).trans (ih (Nat.le_of_lt_succ hlt) (l / 2))
      have hdiv : (l / 2) / 2 ^ (m - k) = l / 2 ^ (m + 1 - k) := by
        rw [Nat.div_div_eq_div_mul, show m + 1 - k = (m - k) + 1 by omega, pow_succ, mul_comm]
      rwa [hdiv] at hsub

/-- The standard dyadic partition filtration of length `n` on `(UnitIco, unitIcoMeasure)`. -/
noncomputable def dyadicPartitionFiltration (n : ℕ) :
    DiscretePartitionFiltration unitIcoMeasure n where
  atoms k := {A : Set UnitIco | ∃ j < 2 ^ k.1, A = dyadicAtom k.1 j}
  atoms_zero := by
    ext A
    simp only [Set.mem_ofPred_eq, Fin.val_zero, pow_zero, Nat.lt_one_iff, exists_eq_left,
      dyadicAtom_zero_zero, Set.mem_singleton_iff]
  countable k :=
    (Set.countable_range (dyadicAtom k.1)).mono (by rintro A ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
  nonempty k := by rintro A ⟨j, hj, rfl⟩; exact dyadicAtom_nonempty hj
  measurable k := by rintro A ⟨j, _, rfl⟩; exact measurableSet_dyadicAtom k.1 j
  pairwiseDisjoint k := by
    rintro A ⟨i, _, rfl⟩ B ⟨j, _, rfl⟩ hne
    exact dyadicAtom_disjoint (fun h ↦ hne (h ▸ rfl))
  sUnion_eq_univ k := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨dyadicAtom k.1 ⌊(2 : ℝ) ^ k.1 * x.1⌋₊,
      ⟨⌊(2 : ℝ) ^ k.1 * x.1⌋₊, floor_two_pow_mul_lt k.1 x, rfl⟩,
      mem_dyadicAtom_iff_floor.mpr rfl⟩
  refines k := by
    rintro B ⟨l, hl, rfl⟩
    have hl2 : l / 2 < 2 ^ k.1 := by
      simp only [Fin.val_succ] at hl; rw [pow_succ] at hl; omega
    exact ⟨dyadicAtom k.1 (l / 2), ⟨l / 2, hl2, rfl⟩, dyadicAtom_succ_subset k.1 l⟩

/-- Membership characterization for atoms of `dyadicPartitionFiltration`. -/
@[simp]
lemma mem_dyadicPartitionFiltration_atoms (n : ℕ) (k : Fin (n + 1)) (A : Set UnitIco) :
    A ∈ (dyadicPartitionFiltration n).atoms k ↔ ∃ j < 2 ^ k.1, A = dyadicAtom k.1 j := by rfl

/-- The dyadic partition filtration is dyadic. -/
theorem dyadicPartitionFiltration_isDyadic (n : ℕ) :
    (dyadicPartitionFiltration n).IsDyadic := by
  rw [DiscretePartitionFiltration.isDyadic_iff, DiscretePartitionFiltration.isKDyadic_iff]
  intro k _ V hV
  rcases (mem_dyadicPartitionFiltration_atoms n k.castSucc V).mp hV with ⟨j, hj, rfl⟩
  simp only [Fin.val_castSucc] at hj ⊢
  have h1 : 2 * j < 2 ^ (k.1 + 1) := by rw [pow_succ]; omega
  have h2 : 2 * j + 1 < 2 ^ (k.1 + 1) := by rw [pow_succ]; omega
  refine ⟨dyadicAtom (k.1 + 1) (2 * j), dyadicAtom (k.1 + 1) (2 * j + 1),
    ⟨2 * j, h1, rfl⟩, ⟨2 * j + 1, h2, rfl⟩,
    dyadicAtom_disjoint (by omega), (dyadicAtom_split k.1 j).symm, ?_, ?_⟩
  · rw [unitIcoMeasure_dyadicAtom h1, unitIcoMeasure_dyadicAtom hj, pow_succ,
      ENNReal.div_eq_inv_mul, mul_comm]
  · rw [unitIcoMeasure_dyadicAtom h2, unitIcoMeasure_dyadicAtom hj, pow_succ,
      ENNReal.div_eq_inv_mul, mul_comm]

/-! ### 2. Haar Functions and Rademacher Functions -/

/-- The `m`-th Haar function `h_m`: `h_0 = 0`, `h_1 = 1`, and for
`m = 2^k + j + 1` with `0 ≤ j < 2^k`, `h_m = 1_{Δ_m^+} - 1_{Δ_m^-}`. -/
noncomputable def haarFun (m : ℕ) (x : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | 1 => 1
  | m' + 2 =>
    let k := Nat.log 2 (m' + 1)
    let j := m' + 1 - 2 ^ k
    (dyadicIco (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) x -
      (dyadicIco (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) x

/-- `h_0(x) = 0`. -/
@[simp]
lemma haarFun_zero (x : ℝ) : haarFun 0 x = 0 := by rfl

/-- `h_1(x) = 1`. -/
@[simp]
lemma haarFun_one (x : ℝ) : haarFun 1 x = 1 := by rfl

private lemma nat_log_two_pow_add {k j : ℕ} (hj : j < 2 ^ k) :
    Nat.log 2 (2 ^ k + j) = k := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  exact ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩

/-- Formula for `haarFun (2^k + j + 1)` when `j < 2^k`. -/
lemma haarFun_two_pow_add {k j : ℕ} (hj : j < 2 ^ k) (x : ℝ) :
    haarFun (2 ^ k + j + 1) x =
      (dyadicIco (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) x -
        (dyadicIco (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨m', hm'⟩ : ∃ m', 2 ^ k + j + 1 = m' + 2 := ⟨2 ^ k + j - 1, by omega⟩
  have hm1 : m' + 1 = 2 ^ k + j := by omega
  rw [hm']
  change (dyadicIco (Nat.log 2 (m' + 1) + 1)
      (2 * (m' + 1 - 2 ^ Nat.log 2 (m' + 1)))).indicator (fun _ ↦ (1 : ℝ)) x -
    (dyadicIco (Nat.log 2 (m' + 1) + 1)
      (2 * (m' + 1 - 2 ^ Nat.log 2 (m' + 1)) + 1)).indicator (fun _ ↦ (1 : ℝ)) x = _
  rw [hm1, nat_log_two_pow_add hj, Nat.add_sub_cancel_left]

/-- `haarFun (2^k + j + 1)` takes value `1` on the left half `dyadicIco (k + 1) (2 * j)`. -/
lemma haarFun_eq_one_of_mem_left {k j : ℕ} (hj : j < 2 ^ k) {x : ℝ}
    (hx : x ∈ dyadicIco (k + 1) (2 * j)) :
    haarFun (2 ^ k + j + 1) x = 1 := by
  have hnot : x ∉ dyadicIco (k + 1) (2 * j + 1) :=
    Set.disjoint_left.mp (dyadicIco_disjoint (by omega)) hx
  rw [haarFun_two_pow_add hj, Set.indicator_of_mem hx, Set.indicator_of_notMem hnot, sub_zero]

/-- `haarFun (2^k + j + 1)` takes value `-1` on the right half `dyadicIco (k + 1) (2 * j + 1)`. -/
lemma haarFun_eq_neg_one_of_mem_right {k j : ℕ} (hj : j < 2 ^ k) {x : ℝ}
    (hx : x ∈ dyadicIco (k + 1) (2 * j + 1)) :
    haarFun (2 ^ k + j + 1) x = -1 := by
  have hnot : x ∉ dyadicIco (k + 1) (2 * j) :=
    Set.disjoint_right.mp (dyadicIco_disjoint (by omega)) hx
  rw [haarFun_two_pow_add hj, Set.indicator_of_notMem hnot, Set.indicator_of_mem hx, zero_sub]

/-- `haarFun (2^k + j + 1)` vanishes outside `dyadicIco k j`. -/
lemma haarFun_eq_zero_of_notMem {k j : ℕ} (hj : j < 2 ^ k) {x : ℝ}
    (hx : x ∉ dyadicIco k j) :
    haarFun (2 ^ k + j + 1) x = 0 := by
  rw [dyadicIco_split k j, Set.mem_union, not_or] at hx
  rw [haarFun_two_pow_add hj, Set.indicator_of_notMem hx.1, Set.indicator_of_notMem hx.2, sub_self]

/-- Every Haar function is measurable. -/
lemma measurable_haarFun (m : ℕ) : Measurable (haarFun m) := by
  match m with
  | 0 => exact measurable_const
  | 1 => exact measurable_const
  | m' + 2 =>
    change Measurable (fun x : ℝ ↦
      (dyadicIco _ _).indicator (fun _ ↦ (1 : ℝ)) x -
        (dyadicIco _ _).indicator (fun _ ↦ (1 : ℝ)) x)
    exact (measurable_const.indicator (measurableSet_dyadicIco _ _)).sub
      (measurable_const.indicator (measurableSet_dyadicIco _ _))

/-- Every Haar function satisfies `|h_m(x)| ≤ 1`. -/
lemma abs_haarFun_le_one (m : ℕ) (x : ℝ) : |haarFun m x| ≤ 1 := by
  match m with
  | 0 => simp
  | 1 => simp
  | m' + 2 =>
    classical
    change |(dyadicIco _ _).indicator (fun _ ↦ (1 : ℝ)) x -
      (dyadicIco _ _).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num

/-- The 1-indexed Rademacher function `r_k` (`r_0 = 0`, and
`r_{k+1} = ∑_{j < 2^k} h_{2^k + j + 1}`). -/
noncomputable def rademacherFun (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | k' + 1 => ∑ j ∈ Finset.range (2 ^ k'), haarFun (2 ^ k' + j + 1) x

/-- `r_0(x) = 0`. -/
@[simp]
lemma rademacherFun_zero (x : ℝ) : rademacherFun 0 x = 0 := by rfl

/-- Unfolding lemma for `rademacherFun (k + 1)`. -/
lemma rademacherFun_succ (k : ℕ) (x : ℝ) :
    rademacherFun (k + 1) x = ∑ j ∈ Finset.range (2 ^ k), haarFun (2 ^ k + j + 1) x := by rfl

private lemma haarFun_on_child_ico {k l : ℕ} (hl : l < 2 ^ (k + 1)) {x : ℝ}
    (hx : x ∈ dyadicIco (k + 1) l) :
    haarFun (2 ^ k + l / 2 + 1) x = if Even l then 1 else -1 := by
  have hj₀ : l / 2 < 2 ^ k := by rw [pow_succ] at hl; omega
  rcases Nat.even_or_odd' l with ⟨r, hr | hr⟩
  · have hdiv : l / 2 = r := by omega
    have hev : Even l := ⟨r, by omega⟩
    simp only [hev, ↓reduceIte]
    exact haarFun_eq_one_of_mem_left hj₀ (by rwa [hdiv, ← hr])
  · have hdiv : l / 2 = r := by omega
    have hodd : ¬ Even l := by rintro ⟨s, hs⟩; omega
    simp only [hodd, ↓reduceIte]
    exact haarFun_eq_neg_one_of_mem_right hj₀ (by rwa [hdiv, ← hr])

/-- On `[0, 1)`, `r_{k+1}(x) = 1` if `⌊2^{k+1} x⌋₊` is even and `-1` otherwise. -/
lemma rademacherFun_eq_ite_floor (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    rademacherFun (k + 1) x = if Even ⌊(2 : ℝ) ^ (k + 1) * x⌋₊ then 1 else -1 := by
  set m := ⌊(2 : ℝ) ^ (k + 1) * x⌋₊
  have hm_lt : m < 2 ^ (k + 1) := floor_two_pow_mul_lt (k + 1) ⟨x, hx⟩
  have hj₀_lt : m / 2 < 2 ^ k := by rw [pow_succ] at hm_lt; omega
  have hxm : x ∈ dyadicIco (k + 1) m := (mem_dyadicIco_iff_floor hx.1).mpr rfl
  have hxj₀ : x ∈ dyadicIco k (m / 2) := dyadicIco_succ_subset k m hxm
  rw [rademacherFun_succ, Finset.sum_eq_single (m / 2)]
  · exact haarFun_on_child_ico hm_lt hxm
  · intro j hj hne
    exact haarFun_eq_zero_of_notMem (Finset.mem_range.mp hj)
      (Set.disjoint_left.mp (dyadicIco_disjoint hne.symm) hxj₀)
  · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot

/-- On `dyadicAtom (k + 1) j` (`j < 2^(k + 1)`), `r_{k+1}` equals `1` for even `j` and `-1`
for odd `j`. -/
lemma rademacherFun_on_dyadicAtom {k j : ℕ} (_hj : j < 2 ^ (k + 1)) {x : UnitIco}
    (hx : x ∈ dyadicAtom (k + 1) j) :
    rademacherFun (k + 1) x.1 = if Even j then 1 else -1 := by
  rw [rademacherFun_eq_ite_floor k x.2, mem_dyadicAtom_iff_floor.mp hx]

/-- On `[0, 1)`, `|r_{k+1}(x)| = 1`. -/
lemma abs_rademacherFun_eq_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |rademacherFun (k + 1) x| = 1 := by
  rw [rademacherFun_eq_ite_floor k hx]; split_ifs <;> norm_num

/-- Every Rademacher function is measurable. -/
lemma measurable_rademacherFun (k : ℕ) : Measurable (rademacherFun k) := by
  match k with
  | 0 => exact measurable_const
  | k' + 1 => exact Finset.measurable_sum _ (fun j _ ↦ measurable_haarFun (2 ^ k' + j + 1))

/-! ### 3. Haar and Rademacher MD-Systems and Constants -/

private lemma sum_fin_range_two_pow (n : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin n, ∑ j ∈ Finset.range (2 ^ k.1), f (2 ^ k.1 + j + 1) =
      ∑ m ∈ Finset.Icc 2 (2 ^ n), f m := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hsplit : Finset.Icc 2 (2 ^ (m + 1)) =
        Finset.Icc 2 (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Finset.Icc 2 (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_nbij (fun j ↦ 2 ^ m + j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; rw [pow_succ]; omega
    · intro _ _ _ _ h; dsimp at h; omega
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_Icc, pow_succ] at hr
      exact ⟨r - 2 ^ m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
        by dsimp; omega⟩

private lemma integrable_haar_level (k : ℕ) (a : ℕ → ℝ) :
    Integrable (fun x : UnitIco ↦
      ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j + 1) * haarFun (2 ^ k + j + 1) x.1)
      unitIcoMeasure := by
  suffices ∀ s : Finset ℕ, Integrable (fun x : UnitIco ↦
      ∑ j ∈ s, a (2 ^ k + j + 1) * haarFun (2 ^ k + j + 1) x.1) unitIcoMeasure from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    simp_rw [Finset.sum_cons]
    refine Integrable.add ?_ ih
    have hm : AEStronglyMeasurable (fun x : UnitIco ↦
        a (2 ^ k + j + 1) * haarFun (2 ^ k + j + 1) x.1) unitIcoMeasure :=
      (measurable_const.mul
        ((measurable_haarFun _).comp measurable_subtype_coe)).aestronglyMeasurable
    refine Integrable.of_bound hm |a (2 ^ k + j + 1)| (Filter.Eventually.of_forall (fun x ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul]
    calc |a (2 ^ k + j + 1)| * |haarFun (2 ^ k + j + 1) x.1|
        ≤ |a (2 ^ k + j + 1)| * 1 :=
          mul_le_mul_of_nonneg_left (abs_haarFun_le_one _ _) (abs_nonneg _)
      _ = |a (2 ^ k + j + 1)| := mul_one _

private lemma haar_level_on_child {k l : ℕ} (hl : l < 2 ^ (k + 1)) (a : ℕ → ℝ) {x : UnitIco}
    (hx : x ∈ dyadicAtom (k + 1) l) :
    (∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j + 1) * haarFun (2 ^ k + j + 1) x.1) =
      a (2 ^ k + l / 2 + 1) * if Even l then 1 else -1 := by
  have hj₀ : l / 2 < 2 ^ k := by rw [pow_succ] at hl; omega
  have hx0 : x.1 ∈ dyadicIco k (l / 2) := dyadicIco_succ_subset k l hx
  rw [Finset.sum_eq_single (l / 2)]
  · rw [haarFun_on_child_ico hl hx]
  · intro j hj hne
    rw [haarFun_eq_zero_of_notMem (Finset.mem_range.mp hj)
        (Set.disjoint_left.mp (dyadicIco_disjoint hne.symm) hx0), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr hj₀) hnot

/-- The Haar discrete MD-system of length `n` with coefficients `a : ℕ → ℝ`. -/
noncomputable def haarMDSystem (n : ℕ) (a : ℕ → ℝ) : DiscreteMDSystem unitIcoMeasure n where
  filt := dyadicPartitionFiltration n
  diff k x := ∑ j ∈ Finset.range (2 ^ k.1), a (2 ^ k.1 + j + 1) * haarFun (2 ^ k.1 + j + 1) x.1
  const_on_atom k B hB := by
    rcases (mem_dyadicPartitionFiltration_atoms n k.succ B).mp hB with ⟨l, hl, rfl⟩
    simp only [Fin.val_succ] at hl ⊢
    exact ⟨a (2 ^ k.1 + l / 2 + 1) * (if Even l then 1 else -1),
      fun x hx ↦ haar_level_on_child hl a hx⟩
  integrable k := integrable_haar_level k.1 a
  integral_zero k V hV := by
    rcases (mem_dyadicPartitionFiltration_atoms n k.castSucc V).mp hV with ⟨j₀, hj₀, rfl⟩
    simp only [Fin.val_castSucc] at hj₀ ⊢
    have h1 : 2 * j₀ < 2 ^ (k.1 + 1) := by rw [pow_succ]; omega
    have h2 : 2 * j₀ + 1 < 2 ^ (k.1 + 1) := by rw [pow_succ]; omega
    have hconst1 : ∀ x ∈ dyadicAtom (k.1 + 1) (2 * j₀),
        (∑ j ∈ Finset.range (2 ^ k.1), a (2 ^ k.1 + j + 1) * haarFun (2 ^ k.1 + j + 1) x.1) =
          a (2 ^ k.1 + j₀ + 1) := by
      intro x hx
      have hev : Even (2 * j₀) := ⟨j₀, by omega⟩
      rw [haar_level_on_child h1 a hx, show 2 * j₀ / 2 = j₀ by omega]
      simp [hev]
    have hconst2 : ∀ x ∈ dyadicAtom (k.1 + 1) (2 * j₀ + 1),
        (∑ j ∈ Finset.range (2 ^ k.1), a (2 ^ k.1 + j + 1) * haarFun (2 ^ k.1 + j + 1) x.1) =
          -a (2 ^ k.1 + j₀ + 1) := by
      intro x hx
      have hodd : ¬ Even (2 * j₀ + 1) := by rintro ⟨s, hs⟩; omega
      rw [haar_level_on_child h2 a hx, show (2 * j₀ + 1) / 2 = j₀ by omega]
      simp [hodd]
    have hint := integrable_haar_level k.1 a
    rw [dyadicAtom_split k.1 j₀,
      setIntegral_union (dyadicAtom_disjoint (by omega)) (measurableSet_dyadicAtom _ _)
        hint.integrableOn hint.integrableOn,
      setIntegral_congr_fun (measurableSet_dyadicAtom _ _) hconst1,
      setIntegral_congr_fun (measurableSet_dyadicAtom _ _) hconst2,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def,
      unitIcoMeasure_dyadicAtom h1, unitIcoMeasure_dyadicAtom h2]
    ring

/-- The filtration of `haarMDSystem` is `dyadicPartitionFiltration`. -/
@[simp]
lemma haarMDSystem_filt (n : ℕ) (a : ℕ → ℝ) :
    (haarMDSystem n a).filt = dyadicPartitionFiltration n := by rfl

/-- The `k`-th difference of `haarMDSystem`. -/
@[simp]
lemma haarMDSystem_diff (n : ℕ) (a : ℕ → ℝ) (k : Fin n) (x : UnitIco) :
    (haarMDSystem n a).diff k x =
      ∑ j ∈ Finset.range (2 ^ k.1), a (2 ^ k.1 + j + 1) * haarFun (2 ^ k.1 + j + 1) x.1 := by rfl

/-- Total martingale sum of `haarMDSystem`: `∑_{m=2}^{2^n} a_m h_m(x)`. -/
theorem haarMDSystem_sumDiff (n : ℕ) (a : ℕ → ℝ) (x : UnitIco) :
    (haarMDSystem n a).sumDiff x = ∑ m ∈ Finset.Icc 2 (2 ^ n), a m * haarFun m x.1 := by
  rw [DiscreteMDSystem.sumDiff_apply]
  simp only [haarMDSystem_diff]
  exact sum_fin_range_two_pow n (fun m ↦ a m * haarFun m x.1)

/-- Squared Chang-Wilson-Wolff square function of `haarMDSystem`. -/
theorem haarMDSystem_cwwSquareFn_sq (n : ℕ) (a : ℕ → ℝ) (x : UnitIco) :
    ((haarMDSystem n a).cwwSquareFn x) ^ 2 =
      ∑ m ∈ Finset.Icc 2 (2 ^ n), (a m * haarFun m x.1) ^ 2 := by
  rw [(haarMDSystem n a).cwwSquareFn_eq_classicalSquareFn_of_dyadic
      (dyadicPartitionFiltration_isDyadic n) x,
    DiscreteMDSystem.classicalSquareFn_def,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  have hlevel : ∀ k : Fin n, ((haarMDSystem n a).diff k x) ^ 2 =
      ∑ j ∈ Finset.range (2 ^ k.1),
        (a (2 ^ k.1 + j + 1) * haarFun (2 ^ k.1 + j + 1) x.1) ^ 2 := by
    intro k
    set j₀ := ⌊(2 : ℝ) ^ k.1 * x.1⌋₊
    have hj₀ : j₀ < 2 ^ k.1 := floor_two_pow_mul_lt k.1 x
    have hxj₀ : x.1 ∈ dyadicIco k.1 j₀ := (mem_dyadicIco_iff_floor x.2.1).mpr rfl
    rw [haarMDSystem_diff, Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
    · intro j hj hne
      rw [haarFun_eq_zero_of_notMem (Finset.mem_range.mp hj)
          (Set.disjoint_left.mp (dyadicIco_disjoint hne.symm) hxj₀),
        mul_zero, zero_pow (by norm_num)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj₀) hnot
    · intro j hj hne
      rw [haarFun_eq_zero_of_notMem (Finset.mem_range.mp hj)
          (Set.disjoint_left.mp (dyadicIco_disjoint hne.symm) hxj₀), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj₀) hnot
  simp_rw [hlevel]
  exact sum_fin_range_two_pow n (fun m ↦ (a m * haarFun m x.1) ^ 2)

private lemma rademacher_diff_eq_haar_diff (n : ℕ) (a : Fin n → ℝ) (k : Fin n) :
    (fun x : UnitIco ↦ a k * rademacherFun (k.1 + 1) x.1) =
      (haarMDSystem n (fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
        then a ⟨Nat.log 2 (m - 1), h.2⟩ else 0)).diff k := by
  funext x
  rw [haarMDSystem_diff, rademacherFun_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hge : 2 ≤ 2 ^ k.1 + j + 1 := by have := Nat.one_le_two_pow (n := k.1); omega
  have hlog : Nat.log 2 (2 ^ k.1 + j + 1 - 1) = k.1 := by
    simp only [Nat.add_sub_cancel]; exact nat_log_two_pow_add (Finset.mem_range.mp hj)
  have hcond : 2 ≤ 2 ^ k.1 + j + 1 ∧ Nat.log 2 (2 ^ k.1 + j + 1 - 1) < n :=
    ⟨hge, by rw [hlog]; exact k.2⟩
  split_ifs
  congr 2
  exact Fin.ext hlog.symm

/-- The Rademacher discrete MD-system of length `n` with coefficients `a : Fin n → ℝ`. -/
noncomputable def rademacherMDSystem (n : ℕ) (a : Fin n → ℝ) :
    DiscreteMDSystem unitIcoMeasure n where
  filt := dyadicPartitionFiltration n
  diff k x := a k * rademacherFun (k.1 + 1) x.1
  const_on_atom k B hB := by
    rcases (mem_dyadicPartitionFiltration_atoms n k.succ B).mp hB with ⟨j, hj, rfl⟩
    exact ⟨a k * (if Even j then 1 else -1), fun x hx ↦ by rw [rademacherFun_on_dyadicAtom hj hx]⟩
  integrable k := by
    rw [rademacher_diff_eq_haar_diff n a k]
    exact (haarMDSystem n _).integrable k
  integral_zero k V hV := by
    rw [rademacher_diff_eq_haar_diff n a k]
    exact (haarMDSystem n _).integral_zero k V hV

/-- The filtration of `rademacherMDSystem` is `dyadicPartitionFiltration`. -/
@[simp]
lemma rademacherMDSystem_filt (n : ℕ) (a : Fin n → ℝ) :
    (rademacherMDSystem n a).filt = dyadicPartitionFiltration n := by rfl

/-- The `k`-th difference of `rademacherMDSystem`. -/
@[simp]
lemma rademacherMDSystem_diff (n : ℕ) (a : Fin n → ℝ) (k : Fin n) (x : UnitIco) :
    (rademacherMDSystem n a).diff k x = a k * rademacherFun (k.1 + 1) x.1 := by rfl

private lemma discreteMDSystem_ext {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {d₁ d₂ : DiscreteMDSystem μ n} (hfilt : d₁.filt = d₂.filt) (hdiff : d₁.diff = d₂.diff) :
    d₁ = d₂ := by
  cases d₁; cases d₂; simp only at hfilt hdiff; subst hfilt; subst hdiff; rfl

/-- Every Rademacher MD-system is a Haar MD-system. -/
theorem rademacherMDSystem_eq_haarMDSystem (n : ℕ) (a : Fin n → ℝ) :
    rademacherMDSystem n a =
      haarMDSystem n (fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
        then a ⟨Nat.log 2 (m - 1), h.2⟩ else 0) :=
  discreteMDSystem_ext rfl (funext (fun k ↦ rademacher_diff_eq_haar_diff n a k))

/-- Pointwise `eCwwSquareFn` of a Rademacher MD-system equals `ENNReal.ofReal (√(∑ a_k^2))`. -/
lemma rademacherMDSystem_eCwwSquareFn (n : ℕ) (a : Fin n → ℝ) (x : UnitIco) :
    (rademacherMDSystem n a).eCwwSquareFn x =
      ENNReal.ofReal (Real.sqrt (∑ k : Fin n, a k ^ 2)) := by
  rw [DiscreteMDSystem.eCwwSquareFn_def, Real.sqrt_eq_rpow]
  have hterm : ∀ k : Fin n,
      ((rademacherMDSystem n a).eStepMax k x) ^ 2 = ENNReal.ofReal (a k ^ 2) := by
    intro k
    rw [(rademacherMDSystem n a).eStepMax_eq_abs_diff_of_dyadic
        (dyadicPartitionFiltration_isDyadic n) k x,
      rademacherMDSystem_diff, abs_mul, abs_rademacherFun_eq_one k.1 x.2, mul_one,
      sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, sq]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun k _ ↦ sq_nonneg _)) (by norm_num)]

/-- `‖S_CWW(rademacherMDSystem n a)‖_∞ = √(∑ a_k^2)` in `ℝ≥0∞`. -/
theorem rademacherMDSystem_eSquareFnSup (n : ℕ) (a : Fin n → ℝ) :
    (rademacherMDSystem n a).eSquareFnSup =
      ENNReal.ofReal (Real.sqrt (∑ k : Fin n, a k ^ 2)) := by
  rw [DiscreteMDSystem.eSquareFnSup_def,
    show (rademacherMDSystem n a).eCwwSquareFn =
      fun _ ↦ ENNReal.ofReal (Real.sqrt (∑ k : Fin n, a k ^ 2)) from
      funext (rademacherMDSystem_eCwwSquareFn n a),
    essSup_const _ (IsProbabilityMeasure.ne_zero unitIcoMeasure)]

/-- `‖S_CWW(rademacherMDSystem n a)‖_∞ = √(∑ a_k^2)` in `ℝ`. -/
theorem rademacherMDSystem_squareFnSup (n : ℕ) (a : Fin n → ℝ) :
    (rademacherMDSystem n a).squareFnSup = Real.sqrt (∑ k : Fin n, a k ^ 2) := by
  rw [DiscreteMDSystem.squareFnSup_def, rademacherMDSystem_eSquareFnSup,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- A Rademacher MD-system is nontrivial iff at least one coefficient `a k` is nonzero. -/
lemma rademacherMDSystem_nontrivial_iff (n : ℕ) (a : Fin n → ℝ) :
    (rademacherMDSystem n a).Nontrivial ↔ ∃ k : Fin n, a k ≠ 0 := by
  rw [DiscreteMDSystem.nontrivial_iff, rademacherMDSystem_eSquareFnSup]
  constructor
  · intro ⟨hpos, _⟩
    have hsum_pos : 0 < ∑ k : Fin n, a k ^ 2 := Real.sqrt_pos.mp (ENNReal.ofReal_pos.mp hpos)
    by_contra hall
    push Not at hall
    have : ∑ k : Fin n, a k ^ 2 = 0 := Finset.sum_eq_zero (fun k _ ↦ by simp [hall k])
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ?_), ENNReal.ofReal_ne_top⟩
    have h1 : 0 < a k ^ 2 := sq_pos_of_ne_zero hk
    have h2 : a k ^ 2 ≤ ∑ j : Fin n, a j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    linarith

/-- Best Khintchine constant `A_{p,n}(Haar)` over nontrivial length-`n` Haar MD-systems. -/
noncomputable def A_haar (p : ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ a : ℕ → ℝ, (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p}

/-- Unfolding lemma for `A_haar`. -/
lemma A_haar_def (p : ℝ) (n : ℕ) :
    A_haar p n =
      sSup {r : ℝ | ∃ a : ℕ → ℝ, (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p} :=
  by rfl

/-- Best Khintchine constant `A_{p,n}(Rademacher)` over nontrivial length-`n` Rademacher
MD-systems. -/
noncomputable def A_rademacher (p : ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ a : Fin n → ℝ,
    (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p}

/-- Unfolding lemma for `A_rademacher`. -/
lemma A_rademacher_def (p : ℝ) (n : ℕ) :
    A_rademacher p n =
      sSup {r : ℝ | ∃ a : Fin n → ℝ,
        (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p} :=
  by rfl

/-- The `L^p` norm `‖n^{-1/2} ∑_{k=1}^n r_k‖_p` of the normalized Rademacher sum. -/
noncomputable def rademacherUnitNorm (p : ℝ) (n : ℕ) : ℝ :=
  (eLpNorm (fun x : UnitIco ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, rademacherFun (k.1 + 1) x.1)
    (ENNReal.ofReal p) unitIcoMeasure).toReal

/-- Unfolding lemma for `rademacherUnitNorm`. -/
lemma rademacherUnitNorm_def (p : ℝ) (n : ℕ) :
    rademacherUnitNorm p n =
      (eLpNorm (fun x : UnitIco ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, rademacherFun (k.1 + 1) x.1)
        (ENNReal.ofReal p) unitIcoMeasure).toReal :=
  by rfl

/-- The Gaussian Khintchine constant `√2 (Γ((p + 1) / 2) / √π)^{1/p}`. -/
noncomputable def khintchineGaussianConst (p : ℝ) : ℝ :=
  Real.sqrt 2 * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) ^ (1 / p)

/-- Unfolding lemma for `khintchineGaussianConst`. -/
lemma khintchineGaussianConst_def (p : ℝ) :
    khintchineGaussianConst p =
      Real.sqrt 2 * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) ^ (1 / p) :=
  by rfl

/-! ### 4. Bridge Between `UnitIco` Rademacher Functions and Discrete Cube `Fin n → Bool` -/

/-- The binary dyadic encoding map `UnitIco → (Fin n → Bool)` recording the signs of the
first `n` Rademacher functions. -/
noncomputable def dyadicBits (n : ℕ) (x : UnitIco) : Fin n → Bool :=
  fun k ↦ decide (Even ⌊(2 : ℝ) ^ (k.1 + 1) * x.1⌋₊)

/-- Application lemma for `dyadicBits`. -/
@[simp]
lemma dyadicBits_apply (n : ℕ) (x : UnitIco) (k : Fin n) :
    dyadicBits n x k = decide (Even ⌊(2 : ℝ) ^ (k.1 + 1) * x.1⌋₊) := by rfl

/-- Characterization of `dyadicBits n x k = true`. -/
lemma dyadicBits_eq_true_iff (n : ℕ) (x : UnitIco) (k : Fin n) :
    dyadicBits n x k = true ↔ Even ⌊(2 : ℝ) ^ (k.1 + 1) * x.1⌋₊ := by
  simp [dyadicBits_apply]

/-- Rademacher values expressed via `dyadicBits`. -/
lemma rademacherFun_eq_ite_dyadicBits (n : ℕ) (x : UnitIco) (k : Fin n) :
    rademacherFun (k.1 + 1) x.1 = if dyadicBits n x k then 1 else -1 := by
  rw [rademacherFun_eq_ite_floor k.1 x.2]
  by_cases h : Even ⌊(2 : ℝ) ^ (k.1 + 1) * x.1⌋₊ <;> simp [dyadicBits_apply, h]

private def bitsToNat : ∀ n : ℕ, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, ε => 2 * bitsToNat n (fun k ↦ ε k.castSucc) + if ε (Fin.last n) then 0 else 1

private lemma bitsToNat_lt (n : ℕ) (ε : Fin n → Bool) : bitsToNat n ε < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ m ih =>
    simp only [bitsToNat, pow_succ]
    have h := ih (fun k ↦ ε k.castSucc)
    cases ε (Fin.last m) <;> simp <;> omega

private lemma dyadicBits_preimage_singleton (n : ℕ) (ε : Fin n → Bool) :
    dyadicBits n ⁻¹' {ε} = dyadicAtom n (bitsToNat n ε) := by
  induction n with
  | zero =>
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, bitsToNat, dyadicAtom_zero_zero,
      Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  | succ m ih =>
    set ε' : Fin m → Bool := fun k ↦ ε k.castSucc
    set j₀ := bitsToNat m ε'
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    have hiff : dyadicBits (m + 1) x = ε ↔
        dyadicBits m x = ε' ∧ dyadicBits (m + 1) x (Fin.last m) = ε (Fin.last m) := by
      refine ⟨fun h ↦
        ⟨funext (fun k ↦ by simpa [dyadicBits_apply, ε'] using congr_fun h k.castSucc),
          congr_fun h (Fin.last m)⟩, ?_⟩
      rintro ⟨h1, h2⟩
      funext k
      refine Fin.lastCases h2 (fun j ↦ ?_) k
      simpa [dyadicBits_apply, ε'] using congr_fun h1 j
    have hih : dyadicBits m x = ε' ↔ x ∈ dyadicAtom m j₀ := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff, j₀] using Set.ext_iff.mp (ih ε') x
    rw [hiff, hih]
    change (x ∈ dyadicAtom m j₀ ∧ dyadicBits (m + 1) x (Fin.last m) = ε (Fin.last m)) ↔
      x ∈ dyadicAtom (m + 1) (2 * j₀ + if ε (Fin.last m) then 0 else 1)
    rw [dyadicAtom_split m j₀]
    have hbit_even : ∀ hx : x ∈ dyadicAtom (m + 1) (2 * j₀),
        dyadicBits (m + 1) x (Fin.last m) = true := fun hx ↦ by
      have hev : Even ⌊(2 : ℝ) ^ (m + 1) * x.1⌋₊ := by
        rw [mem_dyadicAtom_iff_floor.mp hx]; exact ⟨j₀, by omega⟩
      simp [dyadicBits_apply, hev]
    have hbit_odd : ∀ hx : x ∈ dyadicAtom (m + 1) (2 * j₀ + 1),
        dyadicBits (m + 1) x (Fin.last m) = false := fun hx ↦ by
      have hodd : ¬ Even ⌊(2 : ℝ) ^ (m + 1) * x.1⌋₊ := by
        rw [mem_dyadicAtom_iff_floor.mp hx]; rintro ⟨s, hs⟩; omega
      simp [dyadicBits_apply, hodd]
    cases ε (Fin.last m)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, fun hx2 ↦ ⟨Or.inr hx2, hbit_odd hx2⟩⟩
      rintro ⟨hx1 | hx2, hb⟩
      · rw [hbit_even hx1] at hb; cases hb
      · exact hx2
    · simp only [↓reduceIte, add_zero]
      refine ⟨?_, fun hx1 ↦ ⟨Or.inl hx1, hbit_even hx1⟩⟩
      rintro ⟨hx1 | hx2, hb⟩
      · exact hx1
      · rw [hbit_odd hx2] at hb; cases hb

/-- `dyadicBits n` is measurable. -/
lemma measurable_dyadicBits (n : ℕ) : Measurable (dyadicBits n) := by
  intro s _
  have hunion : dyadicBits n ⁻¹' s = ⋃ ε ∈ s, dyadicBits n ⁻¹' {ε} := by ext x; simp
  rw [hunion]
  refine MeasurableSet.biUnion (Set.to_countable s) (fun ε _ ↦ ?_)
  rw [dyadicBits_preimage_singleton]
  exact measurableSet_dyadicAtom n (bitsToNat n ε)

/-- `dyadicBits n` is measure-preserving from `(UnitIco, unitIcoMeasure)` to the uniform
measure on the discrete cube `Fin n → Bool`. -/
theorem measurePreserving_dyadicBits (n : ℕ) :
    MeasurePreserving (dyadicBits n) unitIcoMeasure
      (BooleanFunction.uniformCubeMeasure (Fin n)) := by
  refine ⟨measurable_dyadicBits n, ?_⟩
  ext s _
  have hs : s = ⋃ ε ∈ s.toFinite.toFinset, ({ε} : Set (Fin n → Bool)) := by ext ε; simp
  rw [hs, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.sum_congr rfl (fun ε _ ↦ ?_)
  rw [Measure.map_apply (measurable_dyadicBits n) (measurableSet_singleton ε),
    dyadicBits_preimage_singleton, unitIcoMeasure_dyadicAtom (bitsToNat_lt n ε),
    BooleanFunction.uniformCubeMeasure_singleton, Fintype.card_fin, ENNReal.inv_pow]

/-- Expectation of any function of the first `n` Rademacher functions equals its average over
the discrete cube `Fin n → Bool`. -/
theorem integral_rademacherFun_eq_cube_avg (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ∫ x : UnitIco, f (fun k : Fin n ↦ rademacherFun (k.1 + 1) x.1) ∂unitIcoMeasure =
      ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, f (fun k ↦ if ε k then 1 else -1) := by
  let g : (Fin n → Bool) → ℝ := fun ε ↦ f (fun k ↦ if ε k then 1 else -1)
  have hcomp : (fun x : UnitIco ↦ f (fun k : Fin n ↦ rademacherFun (k.1 + 1) x.1)) =
      fun x ↦ g (dyadicBits n x) := by
    funext x
    change f (fun k : Fin n ↦ rademacherFun (k.1 + 1) x.1) =
      f (fun k ↦ if dyadicBits n x k then 1 else -1)
    congr 1; funext k; exact rademacherFun_eq_ite_dyadicBits n x k
  have hmap : ∫ x : UnitIco, g (dyadicBits n x) ∂unitIcoMeasure =
      ∫ ε : Fin n → Bool, g ε ∂BooleanFunction.uniformCubeMeasure (Fin n) := by
    rw [← (measurePreserving_dyadicBits n).map_eq,
      integral_map (measurable_dyadicBits n).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
  rw [hcomp, hmap, BooleanFunction.integral_uniformCubeMeasure_eq_sum, Fintype.card_fin,
    smul_eq_mul, inv_pow]
  convert rfl

private lemma eLpNorm_toReal_uniformCube {p : ℝ} (hp : 0 < p) (n : ℕ)
    (g : (Fin n → Bool) → ℝ) :
    (eLpNorm g (ENNReal.ofReal p) (BooleanFunction.uniformCubeMeasure (Fin n))).toReal =
      (∫ ω : Fin n → Bool, |g ω| ^ p ∂BooleanFunction.uniformCubeMeasure (Fin n)) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (measurable_of_finite g).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hlint : ∫⁻ ω : Fin n → Bool, ‖g ω‖ₑ ^ p ∂BooleanFunction.uniformCubeMeasure (Fin n) =
      ENNReal.ofReal
        (∫ ω : Fin n → Bool, |g ω| ^ p ∂BooleanFunction.uniformCubeMeasure (Fin n)) := by
    have hfun : (fun ω : Fin n → Bool ↦ ‖g ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (|g ω| ^ p) := by
      funext ω; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p))).symm
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)) (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)) _)]

/-- `rademacherUnitNorm p n` equals the `L^p` norm of `MeasureTheory.rademacherSum n` on the
discrete cube. -/
theorem rademacherUnitNorm_eq_cube {p : ℝ} (hp : 0 < p) (n : ℕ) :
    rademacherUnitNorm p n =
      (∫ ω : Fin n → Bool, |MeasureTheory.rademacherSum n ω| ^ p
        ∂BooleanFunction.uniformCubeMeasure (Fin n)) ^ (1 / p) := by
  rw [rademacherUnitNorm_def]
  have hcomp : (fun x : UnitIco ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, rademacherFun (k.1 + 1) x.1) =
      MeasureTheory.rademacherSum n ∘ dyadicBits n := by
    funext x
    simp only [Function.comp_apply, MeasureTheory.rademacherSum_def]
    congr 1; exact Finset.sum_congr rfl (fun k _ ↦ rademacherFun_eq_ite_dyadicBits n x k)
  rw [hcomp, eLpNorm_comp_measurePreserving
      (MeasureTheory.measurable_rademacherSum n).aestronglyMeasurable
      (measurePreserving_dyadicBits n)]
  exact eLpNorm_toReal_uniformCube hp n (MeasureTheory.rademacherSum n)

/-- Exact discrete-cube formula for the `L^p` norm of a Rademacher MD-system. -/
theorem rademacherMDSystem_lpNorm_eq_cube {p : ℝ} (hp : 0 < p) (n : ℕ) (a : Fin n → ℝ) :
    (rademacherMDSystem n a).lpNorm p =
      (((2 : ℝ) ^ n)⁻¹ *
        ∑ ε : Fin n → Bool, |∑ k : Fin n, a k * (if ε k then 1 else -1)| ^ p) ^ (1 / p) := by
  rw [DiscreteMDSystem.lpNorm_def]
  let g : (Fin n → Bool) → ℝ := fun ε ↦ ∑ k : Fin n, a k * (if ε k then 1 else -1)
  have hcomp : (rademacherMDSystem n a).sumDiff = g ∘ dyadicBits n := by
    funext x
    simp only [DiscreteMDSystem.sumDiff_apply, rademacherMDSystem_diff, Function.comp_apply, g]
    exact Finset.sum_congr rfl (fun k _ ↦ by rw [rademacherFun_eq_ite_dyadicBits n x k])
  rw [hcomp, eLpNorm_comp_measurePreserving (measurable_of_finite g).aestronglyMeasurable
      (measurePreserving_dyadicBits n),
    eLpNorm_toReal_uniformCube hp n g,
    BooleanFunction.integral_uniformCubeMeasure_eq_sum, Fintype.card_fin, smul_eq_mul, inv_pow]
  convert rfl

/-! ### 5. Inequality Chain `(1.11)` and Dyadic-to-Haar Realization -/

private lemma not_nontrivial_of_length_zero {X : Type u} [MeasurableSpace X] {μ : Measure X}
    (d : DiscreteMDSystem μ 0) : ¬ d.Nontrivial := by
  rw [DiscreteMDSystem.nontrivial_iff, DiscreteMDSystem.eSquareFnSup_def]
  have hfn : d.eCwwSquareFn = fun _ ↦ 0 := by
    funext x; rw [DiscreteMDSystem.eCwwSquareFn_def]; simp
  have h0 : essSup d.eCwwSquareFn μ = 0 := by
    rw [hfn]
    exact le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall (fun _ ↦ le_rfl))) zero_le
  rw [h0]; simp

private lemma bddAbove_haar_ratios {p : ℝ} (hp : 0 < p) (n : ℕ) :
    BddAbove {r : ℝ | ∃ a : ℕ → ℝ,
      (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p} :=
  ⟨(n : ℝ), by rintro r ⟨a, ha, rfl⟩; exact (haarMDSystem n a).ratio_le_length ha hp⟩

private lemma bddAbove_rademacher_ratios {p : ℝ} (hp : 0 < p) (n : ℕ) :
    BddAbove {r : ℝ | ∃ a : Fin n → ℝ,
      (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p} :=
  ⟨(n : ℝ), by rintro r ⟨a, ha, rfl⟩; exact (rademacherMDSystem n a).ratio_le_length ha hp⟩

/-- `‖n^{-1/2} ∑_{k=1}^n r_k‖_p ≤ A_{p,n}(Rademacher)` for all `p > 0` and `n : ℕ`. -/
theorem rademacherUnitNorm_le_A_rademacher {p : ℝ} (hp : 0 < p) (n : ℕ) :
    rademacherUnitNorm p n ≤ A_rademacher p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrad : rademacherUnitNorm p 0 = 0 := by rw [rademacherUnitNorm_def]; simp
    have hset : {r : ℝ | ∃ a : Fin 0 → ℝ,
        (rademacherMDSystem 0 a).Nontrivial ∧ r = (rademacherMDSystem 0 a).ratio p} = ∅ := by
      ext r; simp [not_nontrivial_of_length_zero]
    rw [hrad, A_rademacher_def, hset, Real.sSup_empty]
  · let a : Fin n → ℝ := fun _ ↦ 1
    have hant : (rademacherMDSystem n a).Nontrivial :=
      (rademacherMDSystem_nontrivial_iff n a).mpr ⟨⟨0, hn⟩, by simp [a]⟩
    have hsq : (rademacherMDSystem n a).squareFnSup = Real.sqrt n := by
      rw [rademacherMDSystem_squareFnSup]; simp [a]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hratio : (rademacherMDSystem n a).ratio p = rademacherUnitNorm p n := by
      rw [DiscreteMDSystem.ratio_def, DiscreteMDSystem.lpNorm_def, hsq, rademacherUnitNorm_def]
      have hscale : (fun x : UnitIco ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, rademacherFun (k.1 + 1) x.1) =
          (Real.sqrt n)⁻¹ • (rademacherMDSystem n a).sumDiff := by
        funext x; simp [DiscreteMDSystem.sumDiff_apply, rademacherMDSystem_diff, a]
      rw [hscale, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hsqrt_pos.le),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hsqrt_pos.le), div_eq_inv_mul]
    rw [← hratio, A_rademacher_def]
    exact le_csSup (bddAbove_rademacher_ratios hp n) ⟨a, hant, rfl⟩

/-- `A_{p,n}(Rademacher) ≤ A_{p,n}(Haar)` for all `p > 0` and `n : ℕ`. -/
theorem A_rademacher_le_A_haar {p : ℝ} (hp : 0 < p) (n : ℕ) :
    A_rademacher p n ≤ A_haar p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : {r : ℝ | ∃ a : Fin 0 → ℝ,
        (rademacherMDSystem 0 a).Nontrivial ∧ r = (rademacherMDSystem 0 a).ratio p} = ∅ := by
      ext r; simp [not_nontrivial_of_length_zero]
    have h2 : {r : ℝ | ∃ a : ℕ → ℝ,
        (haarMDSystem 0 a).Nontrivial ∧ r = (haarMDSystem 0 a).ratio p} = ∅ := by
      ext r; simp [not_nontrivial_of_length_zero]
    rw [A_rademacher_def, A_haar_def, h1, h2]
  · rw [A_rademacher_def, A_haar_def]
    have hne : {r : ℝ | ∃ a : Fin n → ℝ,
        (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p}.Nonempty :=
      ⟨(rademacherMDSystem n (fun _ ↦ 1)).ratio p, fun _ ↦ 1,
        (rademacherMDSystem_nontrivial_iff n (fun _ ↦ 1)).mpr ⟨⟨0, hn⟩, one_ne_zero⟩, rfl⟩
    refine csSup_le_csSup (bddAbove_haar_ratios hp n) hne ?_
    rintro r ⟨a, ha, rfl⟩
    refine ⟨fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
      then a ⟨Nat.log 2 (m - 1), h.2⟩ else 0, ?_, ?_⟩
    · rwa [← rademacherMDSystem_eq_haarMDSystem n a]
    · rw [← rademacherMDSystem_eq_haarMDSystem n a]

/-- `A_{p,n}(Haar) ≤ A_{p,n}` for all `p > 0` and `n : ℕ`. -/
theorem A_haar_le_A_const {p : ℝ} (hp : 0 < p) (n : ℕ) :
    A_haar p n ≤ A_const.{u} p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : {r : ℝ | ∃ a : ℕ → ℝ,
        (haarMDSystem 0 a).Nontrivial ∧ r = (haarMDSystem 0 a).ratio p} = ∅ := by
      ext r; simp [not_nontrivial_of_length_zero]
    have h2 : {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ 0),
        d.Nontrivial ∧ r = d.ratio p} = ∅ := by
      ext r; simp [not_nontrivial_of_length_zero]
    rw [A_haar_def, A_const_def, h1, h2]
  · rw [A_haar_def, A_const_def]
    have hne : {r : ℝ | ∃ a : ℕ → ℝ,
        (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p}.Nonempty := by
      let b : Fin n → ℝ := fun _ ↦ 1
      let a : ℕ → ℝ := fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
        then b ⟨Nat.log 2 (m - 1), h.2⟩ else 0
      refine ⟨(haarMDSystem n a).ratio p, a, ?_, rfl⟩
      rw [← rademacherMDSystem_eq_haarMDSystem n b]
      exact (rademacherMDSystem_nontrivial_iff n b).mpr ⟨⟨0, hn⟩, one_ne_zero⟩
    have hbdd : BddAbove {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        d.Nontrivial ∧ r = d.ratio p} :=
      ⟨(n : ℝ), by rintro r ⟨_, _, _, _, d, hd, rfl⟩; exact d.ratio_le_length hd hp⟩
    refine csSup_le_csSup hbdd hne ?_
    rintro r ⟨a, ha, rfl⟩
    let d := haarMDSystem n a
    let mX : MeasurableSpace (ULift.{u} UnitIco) := MeasurableSpace.comap ULift.down inferInstance
    have hm_down : Measurable (ULift.down : ULift.{u} UnitIco → UnitIco) :=
      comap_measurable ULift.down
    have hm_up : Measurable (ULift.up : UnitIco → ULift.{u} UnitIco) := by
      intro s hs; rcases hs with ⟨t, ht, rfl⟩; exact ht
    let e : ULift.{u} UnitIco ≃ᵐ UnitIco :=
      ⟨⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩, hm_down, hm_up⟩
    let μ' : Measure (ULift.{u} UnitIco) := unitIcoMeasure.map ULift.up
    have hprob : IsProbabilityMeasure μ' :=
      ⟨by rw [Measure.map_apply hm_up MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hmp_down : MeasurePreserving ULift.down μ' unitIcoMeasure :=
      ⟨hm_down, by rw [Measure.map_map hm_down hm_up, show ULift.down ∘ ULift.up = id from rfl,
        Measure.map_id]⟩
    have hmp_up : MeasurePreserving ULift.up unitIcoMeasure μ' := ⟨hm_up, rfl⟩
    let d' : DiscreteMDSystem μ' n :=
      { filt :=
          { atoms := fun k ↦ (fun A ↦ ULift.down ⁻¹' A) '' d.filt.atoms k
            atoms_zero := by rw [d.filt.atoms_zero, Set.image_singleton]; rfl
            countable := fun k ↦ (d.filt.countable k).image _
            nonempty := by
              rintro k _ ⟨A, hA, rfl⟩
              rcases d.filt.nonempty k A hA with ⟨x, hx⟩
              exact ⟨ULift.up x, hx⟩
            measurable := by
              rintro k _ ⟨A, hA, rfl⟩
              exact (d.filt.measurable k A hA).preimage hm_down
            pairwiseDisjoint := by
              rintro k _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
              exact (d.filt.pairwiseDisjoint k hA hB (fun h ↦ hne (h ▸ rfl))).preimage ULift.down
            sUnion_eq_univ := fun k ↦ by
              ext x
              rcases Set.mem_sUnion.mp (by rw [d.filt.sUnion_eq_univ k]; trivial : x.down ∈ _) with
                ⟨A, hA, hxA⟩
              exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨ULift.down ⁻¹' A, ⟨A, hA, rfl⟩, hxA⟩⟩
            refines := by
              rintro k _ ⟨B, hB, rfl⟩
              rcases d.filt.refines k B hB with ⟨A, hA, hBA⟩
              exact ⟨ULift.down ⁻¹' A, ⟨A, hA, rfl⟩, Set.preimage_mono hBA⟩ }
        diff := fun k x ↦ d.diff k x.down
        const_on_atom := by
          rintro k _ ⟨B, hB, rfl⟩
          rcases d.const_on_atom k B hB with ⟨c, hc⟩
          exact ⟨c, fun x hx ↦ hc x.down hx⟩
        integrable := fun k ↦ hmp_down.integrable_comp_of_integrable (d.integrable k)
        integral_zero := by
          rintro k _ ⟨V, hV, rfl⟩
          rw [← integral_indicator ((d.filt.measurable k.castSucc V hV).preimage hm_down)]
          change ∫ x, (ULift.down ⁻¹' V).indicator (fun y : ULift.{u} UnitIco ↦ d.diff k y.down) x
              ∂(unitIcoMeasure.map e.symm) = 0
          rw [e.symm.measurableEmbedding.integral_map]
          have hcomp : (fun x : UnitIco ↦ (ULift.down ⁻¹' V).indicator
              (fun y : ULift.{u} UnitIco ↦ d.diff k y.down) (e.symm x)) =
              V.indicator (d.diff k) := by
            ext x; by_cases hx : x ∈ V <;> simp [hx, e]
          rw [hcomp, integral_indicator (d.filt.measurable k.castSucc V hV)]
          exact d.integral_zero k V hV }
    have hlp : d'.lpNorm p = d.lpNorm p := by
      have hsum : d'.sumDiff = d.sumDiff ∘ ULift.down := by
        funext x; simp [DiscreteMDSystem.sumDiff_apply, d']
      rw [DiscreteMDSystem.lpNorm_def, DiscreteMDSystem.lpNorm_def, hsum,
        eLpNorm_comp_measurePreserving d.measurable_sumDiff.aestronglyMeasurable hmp_down]
    have hsup : d'.eSquareFnSup = d.eSquareFnSup := by
      have hstep : ∀ (k : Fin n) (x : ULift.{u} UnitIco),
          d'.eStepMax k x = d.eStepMax k x.down := by
        intro k x
        have hatom : d'.filt.atomAt k.castSucc x = ULift.down ⁻¹' d.filt.atomAt k.castSucc x.down :=
          d'.filt.atomAt_eq_of_mem k.castSucc
            ⟨d.filt.atomAt k.castSucc x.down, d.filt.atomAt_mem k.castSucc x.down, rfl⟩
            (d.filt.mem_atomAt k.castSucc x.down)
        rw [DiscreteMDSystem.eStepMax_def, DiscreteMDSystem.eStepMax_def, hatom]
        have hcomp : (ULift.down ⁻¹' d.filt.atomAt k.castSucc x.down).indicator (d'.diff k) =
            ((d.filt.atomAt k.castSucc x.down).indicator (d.diff k)) ∘ ULift.down := by
          funext y
          by_cases hy : y.down ∈ d.filt.atomAt k.castSucc x.down <;> simp [hy, d']
        rw [hcomp]
        exact eLpNorm_comp_measurePreserving
          ((d.stronglyMeasurable_diff k).indicator
            (d.filt.measurable k.castSucc _
              (d.filt.atomAt_mem k.castSucc x.down))).aestronglyMeasurable hmp_down
      have hcww : d'.eCwwSquareFn = d.eCwwSquareFn ∘ ULift.down := by
        funext x; simp only [DiscreteMDSystem.eCwwSquareFn_def, Function.comp_apply, hstep]
      rw [DiscreteMDSystem.eSquareFnSup_def, DiscreteMDSystem.eSquareFnSup_def, hcww]
      refine le_antisymm (essSup_le_of_ae_le _ (hmp_down.quasiMeasurePreserving.ae
        (ae_le_essSup (f := d.eCwwSquareFn)))) (essSup_le_of_ae_le _ ?_)
      exact hmp_up.quasiMeasurePreserving.ae (ae_le_essSup (f := d.eCwwSquareFn ∘ ULift.down))
    refine ⟨ULift.{u} UnitIco, mX, μ', hprob, d', ?_, ?_⟩
    · rw [DiscreteMDSystem.nontrivial_iff, hsup]
      exact (DiscreteMDSystem.nontrivial_iff d).mp ha
    · rw [DiscreteMDSystem.ratio_def, DiscreteMDSystem.ratio_def,
        DiscreteMDSystem.squareFnSup_def, DiscreteMDSystem.squareFnSup_def, hsup, hlp]

/-! ### Dyadic-to-Haar Realization -/

/-- A binary tree of atoms realizing a dyadic filtration up to level `k ≤ n`. -/
private structure DyadicTree {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (F : DiscretePartitionFiltration μ n) (k : ℕ) (hk : k ≤ n) where
  atom : ∀ i : ℕ, i ≤ k → ℕ → Set X
  mem : ∀ (i : ℕ) (hi : i ≤ k) (j : ℕ), j < 2 ^ i →
    atom i hi j ∈ F.atoms ⟨i, Nat.lt_succ_of_le (hi.trans hk)⟩
  disj : ∀ (i : ℕ) (hi : i ≤ k) (j₁ j₂ : ℕ), j₁ < 2 ^ i → j₂ < 2 ^ i → j₁ ≠ j₂ →
    Disjoint (atom i hi j₁) (atom i hi j₂)
  cover : ∀ (i : ℕ) (hi : i ≤ k), (⋃ j ∈ Finset.range (2 ^ i), atom i hi j) = Set.univ
  split : ∀ (i : ℕ) (hi : i + 1 ≤ k) (j : ℕ), j < 2 ^ i →
    atom i (Nat.le_of_succ_le hi) j = atom (i + 1) hi (2 * j) ∪ atom (i + 1) hi (2 * j + 1)

private lemma exists_dyadicTree {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (F : DiscretePartitionFiltration μ n) (hdyad : F.IsDyadic) :
    ∀ (k : ℕ) (hk : k ≤ n), Nonempty (DyadicTree F k hk) := by
  have hkd := (F.isKDyadic_iff n).mp (F.isDyadic_iff.mp hdyad)
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨{
      atom := fun _ _ _ ↦ Set.univ
      mem := fun i hi _ _ ↦ by
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
        rw [show (⟨0, Nat.lt_succ_of_le (hi.trans hk)⟩ : Fin (n + 1)) = 0 from rfl, F.atoms_zero]
        exact Set.mem_singleton _
      disj := fun i hi j₁ j₂ hj₁ hj₂ hne ↦ by
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp at hj₁ hj₂; omega
      cover := fun i hi ↦ by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp
      split := fun i hi _ _ ↦ by omega }⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨T⟩
    have hsplit_ex : ∀ j : ℕ, j < 2 ^ m →
        ∃ V₁ V₂, V₁ ∈ F.atoms (⟨m, hm⟩ : Fin n).succ ∧
          V₂ ∈ F.atoms (⟨m, hm⟩ : Fin n).succ ∧
          Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = T.atom m le_rfl j := by
      intro j hj
      rcases hkd ⟨m, hm⟩ hm (T.atom m le_rfl j) (T.mem m le_rfl j hj) with
        ⟨V₁, V₂, hV₁, hV₂, hdisj, hunion, _, _⟩
      exact ⟨V₁, V₂, hV₁, hV₂, hdisj, hunion⟩
    let leftChild (j : ℕ) : Set X := if hj : j < 2 ^ m then (hsplit_ex j hj).choose else ∅
    let rightChild (j : ℕ) : Set X :=
      if hj : j < 2 ^ m then (hsplit_ex j hj).choose_spec.choose else ∅
    have hleft_mem : ∀ j (hj : j < 2 ^ m), leftChild j ∈ F.atoms (⟨m, hm⟩ : Fin n).succ := by
      intro j hj; simp only [leftChild, hj, ↓reduceDIte]
      exact (hsplit_ex j hj).choose_spec.choose_spec.1
    have hright_mem : ∀ j (hj : j < 2 ^ m), rightChild j ∈ F.atoms (⟨m, hm⟩ : Fin n).succ := by
      intro j hj; simp only [rightChild, hj, ↓reduceDIte]
      exact (hsplit_ex j hj).choose_spec.choose_spec.2.1
    have hchild_disj : ∀ j (hj : j < 2 ^ m), Disjoint (leftChild j) (rightChild j) := by
      intro j hj; simp only [leftChild, rightChild, hj, ↓reduceDIte]
      exact (hsplit_ex j hj).choose_spec.choose_spec.2.2.1
    have hchild_union : ∀ j (hj : j < 2 ^ m), leftChild j ∪ rightChild j = T.atom m le_rfl j := by
      intro j hj; simp only [leftChild, rightChild, hj, ↓reduceDIte]
      exact (hsplit_ex j hj).choose_spec.choose_spec.2.2.2
    let nextAtom (l : ℕ) : Set X := if Even l then leftChild (l / 2) else rightChild (l / 2)
    have hnext_even : ∀ j, nextAtom (2 * j) = leftChild j := fun j ↦ by
      simp [nextAtom, show Even (2 * j) from ⟨j, by omega⟩, show 2 * j / 2 = j by omega]
    have hnext_odd : ∀ j, nextAtom (2 * j + 1) = rightChild j := fun j ↦ by
      have hodd : ¬ Even (2 * j + 1) := by rintro ⟨s, hs⟩; omega
      simp [nextAtom, hodd, show (2 * j + 1) / 2 = j by omega]
    have hnext_sub : ∀ l, l < 2 ^ (m + 1) → nextAtom l ⊆ T.atom m le_rfl (l / 2) := by
      intro l hl
      have hl2 : l / 2 < 2 ^ m := by rw [pow_succ] at hl; omega
      rw [← hchild_union (l / 2) hl2]
      by_cases hev : Even l <;> simp [nextAtom, hev]
    let atom' (i : ℕ) (hi : i ≤ m + 1) (j : ℕ) : Set X :=
      if h : i ≤ m then T.atom i h j else nextAtom j
    refine ⟨{
      atom := atom'
      mem := fun i hi j hj ↦ by
        by_cases h : i ≤ m
        · simp only [atom', h, ↓reduceDIte]; exact T.mem i h j hj
        · obtain rfl : i = m + 1 := by omega
          simp only [atom', h, ↓reduceDIte]
          have hj2 : j / 2 < 2 ^ m := by rw [pow_succ] at hj; omega
          by_cases hev : Even j
          · simp only [nextAtom, hev, ↓reduceIte]; exact hleft_mem (j / 2) hj2
          · simp only [nextAtom, hev, ↓reduceIte]; exact hright_mem (j / 2) hj2
      disj := fun i hi j₁ j₂ hj₁ hj₂ hne ↦ by
        by_cases h : i ≤ m
        · simp only [atom', h, ↓reduceDIte]; exact T.disj i h j₁ j₂ hj₁ hj₂ hne
        · obtain rfl : i = m + 1 := by omega
          simp only [atom', h, ↓reduceDIte]
          have h1 : j₁ / 2 < 2 ^ m := by rw [pow_succ] at hj₁; omega
          have h2 : j₂ / 2 < 2 ^ m := by rw [pow_succ] at hj₂; omega
          by_cases hq : j₁ / 2 = j₂ / 2
          · by_cases hev1 : Even j₁
            · have hodd2 : ¬ Even j₂ := by rcases hev1 with ⟨r, hr⟩; rintro ⟨s, hs⟩; omega
              simp only [nextAtom, hev1, hodd2, ↓reduceIte, ← hq]
              exact hchild_disj (j₁ / 2) h1
            · have hev2 : Even j₂ := by
                rcases Nat.even_or_odd' j₁ with ⟨r, hr | hr⟩
                · exact absurd ⟨r, by omega⟩ hev1
                · rcases Nat.even_or_odd' j₂ with ⟨s, hs | hs⟩
                  · exact ⟨s, by omega⟩
                  · omega
              simp only [nextAtom, hev1, hev2, ↓reduceIte, ← hq]
              exact (hchild_disj (j₁ / 2) h1).symm
          · exact (T.disj m le_rfl (j₁ / 2) (j₂ / 2) h1 h2 hq).mono
              (hnext_sub j₁ hj₁) (hnext_sub j₂ hj₂)
      cover := fun i hi ↦ by
        by_cases h : i ≤ m
        · simp only [atom', h, ↓reduceDIte]; exact T.cover i h
        · obtain rfl : i = m + 1 := by omega
          simp only [atom', h, ↓reduceDIte]
          ext x
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
          have hx : x ∈ ⋃ j ∈ Finset.range (2 ^ m), T.atom m le_rfl j := by
            rw [T.cover m le_rfl]; trivial
          simp only [Set.mem_iUnion, Finset.mem_range] at hx
          rcases hx with ⟨j, hj, hxj⟩
          rw [← hchild_union j hj] at hxj
          rcases hxj with hx1 | hx2
          · exact ⟨2 * j, by rw [pow_succ]; omega, by rwa [hnext_even]⟩
          · exact ⟨2 * j + 1, by rw [pow_succ]; omega, by rwa [hnext_odd]⟩
      split := fun i hi j hj ↦ by
        by_cases h : i + 1 ≤ m
        · simp only [atom', Nat.le_of_succ_le h, h, ↓reduceDIte]; exact T.split i h j hj
        · obtain rfl : i = m := by omega
          simp only [atom', le_rfl, h, ↓reduceDIte, hnext_even, hnext_odd]
          exact (hchild_union j hj).symm }⟩

private lemma dyadicTree_subset_ancestor {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {F : DiscretePartitionFiltration μ n} (T : DyadicTree F n le_rfl)
    {k : ℕ} (hk : k ≤ n) {m : ℕ} (hm : m ≤ n) (hkm : k ≤ m) {l : ℕ} (hl : l < 2 ^ m) :
    T.atom m hm l ⊆ T.atom k hk (l / 2 ^ (m - k)) := by
  induction m generalizing l with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm; simp
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · have hl2 : l / 2 < 2 ^ r := by rw [pow_succ] at hl; omega
      have hsub1 : T.atom (r + 1) hm l ⊆ T.atom r (Nat.le_of_succ_le hm) (l / 2) := by
        rw [T.split r hm (l / 2) hl2]
        rcases Nat.even_or_odd' l with ⟨q, rfl | rfl⟩
        · rw [show 2 * q / 2 = q by omega]; exact Set.subset_union_left
        · rw [show (2 * q + 1) / 2 = q by omega]; exact Set.subset_union_right
      have hsub2 := ih (Nat.le_of_succ_le hm) (Nat.le_of_lt_succ hlt) hl2
      have hdiv : (l / 2) / 2 ^ (r - k) = l / 2 ^ (r + 1 - k) := by
        rw [Nat.div_div_eq_div_mul, show r + 1 - k = (r - k) + 1 by omega, pow_succ, mul_comm]
      rw [hdiv] at hsub2
      exact hsub1.trans hsub2

private lemma essSup_eq_iSup_of_partition {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A : ℕ → Set X} {f : X → ℝ≥0∞} {C : ℕ → ℝ≥0∞}
    (hcover : (⋃ l ∈ Finset.range N, A l) = Set.univ)
    (hpos : ∀ l < N, 0 < μ (A l))
    (hconst : ∀ l < N, ∀ x ∈ A l, f x = C l) :
    essSup f μ = ⨆ l : Fin N, C l.1 := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall (fun x ↦ ?_))
    have hx : x ∈ ⋃ l ∈ Finset.range N, A l := by rw [hcover]; trivial
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨l, hl, hxl⟩
    rw [hconst l hl x hxl]
    exact le_iSup (fun i : Fin N ↦ C i.1) ⟨l, hl⟩
  · refine iSup_le (fun ⟨l, hl⟩ ↦ le_of_forall_lt_imp_le_of_dense (fun a ha ↦ ?_))
    by_contra hlt
    push Not at hlt
    have hzero : μ {x | ¬ f x ≤ essSup f μ} = 0 := ae_le_essSup (f := f) (μ := μ)
    have hsub : A l ⊆ {x | ¬ f x ≤ essSup f μ} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, hconst l hl x hx, not_le]; exact lt_trans hlt ha
    exact (hpos l hl).not_ge (hzero ▸ measure_mono hsub)

private lemma lintegral_eq_sum_of_partition {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A : ℕ → Set X} {f : X → ℝ≥0∞} {C : ℕ → ℝ≥0∞}
    (hmeas : ∀ l < N, MeasurableSet (A l))
    (hdisj : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (A i) (A j))
    (hcover : (⋃ l ∈ Finset.range N, A l) = Set.univ)
    (hconst : ∀ l < N, ∀ x ∈ A l, f x = C l) :
    ∫⁻ x, f x ∂μ = ∑ l ∈ Finset.range N, C l * μ (A l) := by
  rw [← setLIntegral_univ, ← hcover,
    lintegral_biUnion_finset (fun i hi j hj hne ↦
      hdisj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hne)
      (fun l hl ↦ hmeas l (Finset.mem_range.mp hl))]
  refine Finset.sum_congr rfl (fun l hl ↦ ?_)
  have hlt := Finset.mem_range.mp hl
  have hcongr : ∀ᵐ x ∂μ.restrict (A l), f x = C l := by
    filter_upwards [ae_restrict_mem (hmeas l hlt)] with x hx; exact hconst l hlt x hx
  rw [lintegral_congr_ae hcongr, setLIntegral_const]

/-- **Dyadic-to-Haar realization**: every dyadic discrete MD-system `d` on an arbitrary
probability space `(X, μ)` in universe `u` is realized by a Haar MD-system `haarMDSystem n a`
with identical `eSquareFnSup`, `lpNorm p`, `Nontrivial`, and `ratio p`. -/
theorem exists_haarMDSystem_of_isDyadic {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hdyad : d.filt.IsDyadic) :
    ∃ a : ℕ → ℝ,
      (haarMDSystem n a).eSquareFnSup = d.eSquareFnSup ∧
      (∀ p : ℝ, 0 < p → (haarMDSystem n a).lpNorm p = d.lpNorm p) ∧
      ((haarMDSystem n a).Nontrivial ↔ d.Nontrivial) ∧
      (∀ p : ℝ, 0 < p → (haarMDSystem n a).ratio p = d.ratio p) := by
  have hkd : d.filt.IsKDyadic n := d.filt.isDyadic_iff.mp hdyad
  rcases exists_dyadicTree d.filt hdyad n le_rfl with ⟨T⟩
  have hconst_child : ∀ (k : Fin n) (j : ℕ) (hj : j < 2 ^ k.1),
      ∃ c : ℝ,
        (∀ x ∈ T.atom (k.1 + 1) k.2 (2 * j), d.diff k x = c) ∧
        (∀ x ∈ T.atom (k.1 + 1) k.2 (2 * j + 1), d.diff k x = -c) := by
    intro k j hj
    have h1 : 2 * j < 2 ^ (k.1 + 1) := by rw [pow_succ]; omega
    have h2 : 2 * j + 1 < 2 ^ (k.1 + 1) := by rw [pow_succ]; omega
    have hmem1 := T.mem (k.1 + 1) k.2 (2 * j) h1
    have hmem2 := T.mem (k.1 + 1) k.2 (2 * j + 1) h2
    have hmemV := T.mem k.1 (Nat.le_of_lt k.2) j hj
    rcases d.const_on_atom k _ hmem1 with ⟨c₁, hc₁⟩
    rcases d.const_on_atom k _ hmem2 with ⟨c₂, hc₂⟩
    have h0 := d.integral_zero k _ hmemV
    rw [T.split k.1 k.2 j hj,
      setIntegral_union (T.disj (k.1 + 1) k.2 (2 * j) (2 * j + 1) h1 h2 (by omega))
        (d.filt.measurable k.succ _ hmem2)
        (d.integrable k).integrableOn (d.integrable k).integrableOn,
      setIntegral_congr_fun (d.filt.measurable k.succ _ hmem1) hc₁,
      setIntegral_congr_fun (d.filt.measurable k.succ _ hmem2) hc₂,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def,
      hkd.measure_atom_eq_inv_two_pow k.succ k.2 hmem1,
      hkd.measure_atom_eq_inv_two_pow k.succ k.2 hmem2] at h0
    have hpos : (0 : ℝ) < ((2 : ℝ≥0∞)⁻¹ ^ k.succ.1).toReal :=
      ENNReal.toReal_pos
        (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).ne'
        (ENNReal.pow_ne_top (by simp))
    have hc2_eq : c₂ = -c₁ := by
      have hmul : ((2 : ℝ≥0∞)⁻¹ ^ k.succ.1).toReal * (c₁ + c₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hpos.ne']
    exact ⟨c₁, hc₁, fun x hx ↦ by rw [hc₂ x hx, hc2_eq]⟩
  let coeff (k : Fin n) (j : ℕ) : ℝ :=
    if hj : j < 2 ^ k.1 then (hconst_child k j hj).choose else 0
  let a : ℕ → ℝ := fun m ↦
    if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
    then coeff ⟨Nat.log 2 (m - 1), h.2⟩ (m - 1 - 2 ^ Nat.log 2 (m - 1))
    else 0
  have ha_eq : ∀ (k : Fin n) (j : ℕ) (hj : j < 2 ^ k.1), a (2 ^ k.1 + j + 1) = coeff k j := by
    intro k j hj
    have hge : 2 ≤ 2 ^ k.1 + j + 1 := by have := Nat.one_le_two_pow (n := k.1); omega
    have hlog : Nat.log 2 (2 ^ k.1 + j + 1 - 1) = k.1 := by
      simp only [Nat.add_sub_cancel]; exact nat_log_two_pow_add hj
    have hcond : 2 ≤ 2 ^ k.1 + j + 1 ∧ Nat.log 2 (2 ^ k.1 + j + 1 - 1) < n :=
      ⟨hge, by rw [hlog]; exact k.2⟩
    dsimp only [a]
    split_ifs
    have hfin : (⟨Nat.log 2 (2 ^ k.1 + j + 1 - 1), hcond.2⟩ : Fin n) = k := Fin.ext hlog
    have harg : 2 ^ k.1 + j + 1 - 1 - 2 ^ Nat.log 2 (2 ^ k.1 + j + 1 - 1) = j := by
      rw [hlog]; omega
    rw [hfin, harg]
  let vDiff (k : Fin n) (l : ℕ) : ℝ :=
    let m := l / 2 ^ (n - (k.1 + 1))
    coeff k (m / 2) * if Even m then 1 else -1
  have hm_bound : ∀ (l : ℕ) (hl : l < 2 ^ n) (k : Fin n),
      l / 2 ^ (n - (k.1 + 1)) < 2 ^ (k.1 + 1) := by
    intro l hl k
    have hpow : 2 ^ n = 2 ^ (k.1 + 1) * 2 ^ (n - (k.1 + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' k.2]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  have hd_leaf : ∀ (l : ℕ) (hl : l < 2 ^ n) (k : Fin n) (x : X),
      x ∈ T.atom n le_rfl l → d.diff k x = vDiff k l := by
    intro l hl k x hx
    dsimp only [vDiff]
    set m := l / 2 ^ (n - (k.1 + 1))
    have hxm := dyadicTree_subset_ancestor T k.2 le_rfl k.2 hl hx
    have hm_lt := hm_bound l hl k
    have hj_lt : m / 2 < 2 ^ k.1 := by rw [pow_succ] at hm_lt; omega
    have hspec := (hconst_child k (m / 2) hj_lt).choose_spec
    have hcoeff : coeff k (m / 2) = (hconst_child k (m / 2) hj_lt).choose := by
      simp only [coeff, hj_lt, ↓reduceDIte]
    rw [hcoeff]
    rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
    · have hdiv : m / 2 = r := by omega
      have hev : Even m := ⟨r, by omega⟩
      simp only [hev, ↓reduceIte, mul_one]
      exact hspec.1 x (by rwa [hdiv, ← hr])
    · have hdiv : m / 2 = r := by omega
      have hodd : ¬ Even m := by rintro ⟨s, hs⟩; omega
      simp only [hodd, ↓reduceIte, mul_neg_one]
      exact hspec.2 x (by rwa [hdiv, ← hr])
  have hh_leaf : ∀ (l : ℕ) (hl : l < 2 ^ n) (k : Fin n) (y : UnitIco),
      y ∈ dyadicAtom n l → (haarMDSystem n a).diff k y = vDiff k l := by
    intro l hl k y hy
    have hm_lt := hm_bound l hl k
    have hj_lt : (l / 2 ^ (n - (k.1 + 1))) / 2 < 2 ^ k.1 := by rw [pow_succ] at hm_lt; omega
    rw [haarMDSystem_diff, haar_level_on_child hm_lt a (dyadicAtom_subset_ancestor k.2 l hy),
      ha_eq k _ hj_lt]
  let leafCww (l : ℕ) : ℝ≥0∞ := (∑ k : Fin n, (ENNReal.ofReal |vDiff k l|) ^ 2) ^ (1 / 2 : ℝ)
  have hsup : (haarMDSystem n a).eSquareFnSup = d.eSquareFnSup := by
    rw [DiscreteMDSystem.eSquareFnSup_def, DiscreteMDSystem.eSquareFnSup_def,
      essSup_eq_iSup_of_partition (dyadicAtom_biUnion_eq_univ n)
        (fun l hl ↦ by
          rw [unitIcoMeasure_dyadicAtom hl]
          exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _)
        (C := leafCww) (fun l hl y hy ↦ by
          rw [DiscreteMDSystem.eCwwSquareFn_def]
          refine congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl (fun k _ ↦ ?_))
          rw [(haarMDSystem n a).eStepMax_eq_abs_diff_of_dyadic
            (dyadicPartitionFiltration_isDyadic n) k y, hh_leaf l hl k y hy]),
      essSup_eq_iSup_of_partition (T.cover n le_rfl)
        (fun l hl ↦ hkd.measure_atom_pos (Fin.last n) le_rfl (T.mem n le_rfl l hl))
        (C := leafCww) (fun l hl x hx ↦ by
          rw [DiscreteMDSystem.eCwwSquareFn_def]
          refine congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl (fun k _ ↦ ?_))
          rw [d.eStepMax_eq_abs_diff_of_dyadic hdyad k x, hd_leaf l hl k x hx])]
  have hlp : ∀ p : ℝ, 0 < p → (haarMDSystem n a).lpNorm p = d.lpNorm p := by
    intro p hp
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    rw [DiscreteMDSystem.lpNorm_def, DiscreteMDSystem.lpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
        (haarMDSystem n a).measurable_sumDiff.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop d.measurable_sumDiff.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    congr 2
    rw [lintegral_eq_sum_of_partition (fun l _ ↦ measurableSet_dyadicAtom n l)
        (fun i _ j _ hne ↦ dyadicAtom_disjoint hne) (dyadicAtom_biUnion_eq_univ n)
        (C := fun l ↦ ‖∑ k : Fin n, vDiff k l‖ₑ ^ p)
        (fun l hl y hy ↦ by
          rw [DiscreteMDSystem.sumDiff_apply]
          congr 2; exact Finset.sum_congr rfl (fun k _ ↦ hh_leaf l hl k y hy)),
      lintegral_eq_sum_of_partition
        (fun l hl ↦ d.filt.measurable (Fin.last n) _ (T.mem n le_rfl l hl))
        (fun i hi j hj hne ↦ T.disj n le_rfl i j hi hj hne) (T.cover n le_rfl)
        (C := fun l ↦ ‖∑ k : Fin n, vDiff k l‖ₑ ^ p)
        (fun l hl x hx ↦ by
          rw [DiscreteMDSystem.sumDiff_apply]
          congr 2; exact Finset.sum_congr rfl (fun k _ ↦ hd_leaf l hl k x hx))]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hlt := Finset.mem_range.mp hl
    rw [unitIcoMeasure_dyadicAtom hlt,
      hkd.measure_atom_eq_inv_two_pow (Fin.last n) le_rfl (T.mem n le_rfl l hlt), Fin.val_last]
  exact ⟨a, hsup, hlp,
    by rw [DiscreteMDSystem.nontrivial_iff, DiscreteMDSystem.nontrivial_iff, hsup],
    fun p hp ↦ by
      rw [DiscreteMDSystem.ratio_def, DiscreteMDSystem.ratio_def,
        DiscreteMDSystem.squareFnSup_def, DiscreteMDSystem.squareFnSup_def, hsup, hlp p hp]⟩

end

end Papers.arxiv_2401_16153

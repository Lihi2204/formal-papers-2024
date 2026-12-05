module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.LocalPartition
public import Papers.arxiv_2402_15837.SortedSubset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First Reduction: Penalty-Scale Shifting (Section 3.1)

This module formalizes Section 3.1 (`main.tex:333-429`):
- **Observation 6 (`obs-unba`, `main.tex:354-362`)**: unbalanced edges satisfy
  `pen(p) + pen(q) ≤ (1 + ε/3) · |e|`.
- **Observation 7 (`obs-largeIe`, `main.tex:370-378`)**: every balanced edge has at least `w - 1`
  compatible shifts in `[w]`, where `w = ⌈3/ε⌉`.
- **Observation 8 (`obs-onegoodidx`, `main.tex:384-413`)**: some shift `i ∈ [w]` satisfies
  `∑_{R ∈ R_i} opt(R) ≤ (1 + ε/3) · opt(S)`.
- **Lemma 5 (`lem-first`, `main.tex:339-342`)**: linear-time `O_ε(n)` reduction from `Prob(S)`
  to subproblems `Prob(R)` with aspect ratio `Δ_R ≤ (3/ε)^{⌈3/ε⌉}`.

## Main definitions

- `logPhi`, `IsBalanced`, `firstGridWidth`, `sameCellShifts`, `firstGridPart`: penalty-scale grid
  and partition definitions.
- `firstReductionAlgo`, `firstReductionConst`: `O_ε(n)` algorithm and constant for Lemma 5.

## Main results

- `pen_add_le_of_unbalanced` (**Observation 6**).
- `card_sameCellShifts_ge` (**Observation 7**).
- `exists_good_firstGridShift` (**Observation 8**).
- `firstReductionAlgo_spec` (**Lemma 5**).
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal
open Cslib.Algorithms.Lean

/-! ### Section 3.1 Definitions and Observations 6, 7, 8 -/

section FirstReductionDefs

variable {d : ℕ} {p : ℝ≥0∞}

/-- Rescaled logarithmic penalty `φ'(x) = log_{3/ε}(pen(x))` (`main.tex:351`). -/
public noncomputable def logPhi (ε : ℝ) (pen : LpPoint d p → ℝ) (x : LpPoint d p) : ℝ :=
  Real.logb (3 / ε) (pen x)

/-- An edge `e = s(x, y)` is balanced if `|φ'(x) - φ'(y)| ≤ 1` (`main.tex:352`). -/
public def IsBalanced (ε : ℝ) (pen : LpPoint d p → ℝ) (e : Sym2 (LpPoint d p)) : Prop :=
  e.lift ⟨fun x y => |logPhi ε pen x - logPhi ε pen y| ≤ 1,
    fun x y => propext (by dsimp only; rw [abs_sub_comm])⟩

/-- Characterization of `IsBalanced` on `s(x, y)`. -/
theorem isBalanced_mk_iff (ε : ℝ) (pen : LpPoint d p → ℝ) (x y : LpPoint d p) :
    IsBalanced ε pen s(x, y) ↔ |logPhi ε pen x - logPhi ε pen y| ≤ 1 := by
  rfl

/-- Grid width `w = ⌈3 / ε⌉` for the first reduction (`main.tex:365`). -/
public noncomputable def firstGridWidth (ε : ℝ) : ℕ :=
  ⌈3 / ε⌉₊

/-- Explicit ceiling formula for `firstGridWidth`. -/
theorem firstGridWidth_eq (ε : ℝ) : firstGridWidth ε = ⌈3 / ε⌉₊ := by
  rfl

/-- For `0 < ε ≤ 1`, `3 ≤ firstGridWidth ε` and in particular `0 < firstGridWidth ε`. -/
theorem three_le_firstGridWidth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    3 ≤ firstGridWidth ε := by
  have h3 : (3 : ℝ) ≤ 3 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  exact_mod_cast h3.trans (Nat.le_ceil (3 / ε))

/-- The set `I_e ⊆ [w]` of shifts for which `φ'(p)` and `φ'(q)` fall in the same cell of
`Γ_w(i)` (`main.tex:368`). -/
public noncomputable def sameCellShifts (ε : ℝ) (pen : LpPoint d p → ℝ)
    (e : Sym2 (LpPoint d p)) : Finset (Fin (firstGridWidth ε)) := by
  classical
  exact Finset.univ.filter fun i =>
    e.lift ⟨fun x y =>
      gridCellIdx1D (firstGridWidth ε : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen x) =
        gridCellIdx1D (firstGridWidth ε : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen y),
      fun x y => propext eq_comm⟩

/-- Membership in `sameCellShifts` on `s(x, y)`. -/
theorem mem_sameCellShifts_mk_iff (ε : ℝ) (pen : LpPoint d p → ℝ) (x y : LpPoint d p)
    (i : Fin (firstGridWidth ε)) :
    i ∈ sameCellShifts ε pen s(x, y) ↔
      gridCellIdx1D (firstGridWidth ε : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen x) =
        gridCellIdx1D (firstGridWidth ε : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen y) := by
  classical
  simp [sameCellShifts]

/-- Partition `R_i` of `S` induced by `Γ_w(i)` on `logPhi`-values (`main.tex:380-382`). -/
public noncomputable def firstGridPart (S : Finset (LpPoint d p)) (ε : ℝ)
    (pen : LpPoint d p → ℝ) (i : Fin (firstGridWidth ε)) : Finset (Finset (LpPoint d p)) := by
  classical
  let idx (x : LpPoint d p) : ℤ :=
    gridCellIdx1D (firstGridWidth ε : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen x)
  exact (S.image idx).image fun t => S.filter fun x => idx x = t

end FirstReductionDefs

section FirstReductionMath

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- **Observation 6 (`obs-unba`, `main.tex:354-362`)**: For any unbalanced edge `s(x, y) ∈ E(S)`
under any `δ`-approximate penalty `pen` (`δ ≥ 0`), `pen x + pen y ≤ (1 + ε/3) * dist x y`. -/
theorem pen_add_le_of_unbalanced {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfn : HasForeignNeighbor S cl) (hδ : 0 ≤ δ) (hpen : IsApproxPenalty S cl δ pen)
    {x y : LpPoint d p} (hx : x ∈ S) (hy : y ∈ S) (hcl : cl x ≠ cl y)
    (hunbal : ¬IsBalanced ε pen s(x, y)) :
    pen x + pen y ≤ (1 + ε / 3) * dist x y := by
  have hbase : (1 : ℝ) < 3 / ε := by
    rw [one_lt_div hε]
    linarith
  have hpx : 0 < pen x := hpen.pos hfn hδ hx
  have hpy : 0 < pen y := hpen.pos hfn hδ hy
  rw [isBalanced_mk_iff, not_le] at hunbal
  have hmain : ∀ {a b : LpPoint d p}, a ∈ S → b ∈ S → cl a ≠ cl b →
      0 < pen a → 0 < pen b → pen b ≤ pen a → 1 < |logPhi ε pen a - logPhi ε pen b| →
      pen a + pen b ≤ (1 + ε / 3) * dist a b := by
    intro a b ha hb hcl' hpa hpb hba hgt
    have hlog_ge : logPhi ε pen b ≤ logPhi ε pen a :=
      Real.logb_le_logb_of_le hbase hpb hba
    have hdiff_gt : 1 < logPhi ε pen a - logPhi ε pen b := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hlog_ge)] at hgt
    have hlog_div : 1 < Real.logb (3 / ε) (pen a / pen b) := by
      rwa [Real.logb_div hpa.ne' hpb.ne']
    have hratio : 3 / ε < pen a / pen b := by
      have h1 := (Real.lt_logb_iff_rpow_lt hbase (div_pos hpa hpb)).mp hlog_div
      simpa using h1
    have hpb_lt : pen b < (ε / 3) * pen a := by
      have hmul : (3 / ε) * pen b < pen a := (lt_div_iff₀ hpb).mp hratio
      have h3e : (0 : ℝ) < ε / 3 := by positivity
      calc pen b = (ε / 3) * ((3 / ε) * pen b) := by field_simp [hε.ne']
        _ < (ε / 3) * pen a := mul_lt_mul_of_pos_left hmul h3e
    have hpa_le : pen a ≤ dist a b := hpen.le_dist ha hb hcl'
    have h1e : (0 : ℝ) ≤ 1 + ε / 3 := by positivity
    nlinarith
  rcases le_total (pen y) (pen x) with hle | hle
  · exact hmain hx hy hcl hpx hpy hle hunbal
  · rw [add_comm, dist_comm]
    rw [abs_sub_comm] at hunbal
    exact hmain hy hx hcl.symm hpy hpx hle hunbal

omit [Fact (1 ≤ p)] in
/-- **Observation 7 (`obs-largeIe`, `main.tex:370-378`)**: For any balanced edge `e`,
`|I_e| ≥ w - 1` where `w = ⌈3 / ε⌉`. -/
theorem card_sameCellShifts_ge {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {pen : LpPoint d p → ℝ} {e : Sym2 (LpPoint d p)} (hbal : IsBalanced ε pen e) :
    firstGridWidth ε - 1 ≤ (sameCellShifts ε pen e).card := by
  classical
  let w := firstGridWidth ε
  have hw3 : 3 ≤ w := three_le_firstGridWidth hε hε1
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  induction e using Sym2.ind with
  | _ x y =>
    rw [isBalanced_mk_iff] at hbal
    let a := min (logPhi ε pen x) (logPhi ε pen y)
    let b := max (logPhi ε pen x) (logPhi ε pen y)
    have hab_le : a ≤ b := min_le_max
    have hab_diff : b - a ≤ 1 := by
      have hba : b - a = |logPhi ε pen x - logPhi ε pen y| := by
        simp only [a, b]
        rcases le_total (logPhi ε pen x) (logPhi ε pen y) with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
      linarith
    have hbad_sub : ∀ i₁ i₂ : Fin w,
        i₁ ∉ sameCellShifts ε pen s(x, y) → i₂ ∉ sameCellShifts ε pen s(x, y) → i₁ = i₂ := by
      intro i₁ i₂ h₁ h₂
      have hex : ∀ i : Fin w, i ∉ sameCellShifts ε pen s(x, y) →
          ∃ t : ℤ, a < ((t * (w : ℤ) + ((i.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ∧
            ((t * (w : ℤ) + ((i.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ b := by
        intro i hi
        rw [mem_sameCellShifts_mk_iff] at hi
        let k : ℝ := ((i.1 + 1 : ℕ) : ℝ)
        have hne : gridCellIdx1D (w : ℝ) k a ≠ gridCellIdx1D (w : ℝ) k b := by
          rcases le_total (logPhi ε pen x) (logPhi ε pen y) with h | h
          · rw [show a = logPhi ε pen x from min_eq_left h,
              show b = logPhi ε pen y from max_eq_right h]
            exact hi
          · rw [show a = logPhi ε pen y from min_eq_right h,
              show b = logPhi ε pen x from max_eq_left h]
            exact Ne.symm hi
        have hle_fl : gridCellIdx1D (w : ℝ) k a ≤ gridCellIdx1D (w : ℝ) k b := by
          rw [gridCellIdx1D_eq_floor, gridCellIdx1D_eq_floor]
          exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw_pos.le)
        have hlt_fl : ⌊(a - k) / (w : ℝ)⌋ < ⌊(b - k) / (w : ℝ)⌋ := by
          simpa [gridCellIdx1D_eq_floor] using lt_of_le_of_ne hle_fl hne
        have hk_cast : k = ((i.1 : ℕ) : ℝ) + 1 := by simp [k]
        refine ⟨⌊(b - k) / (w : ℝ)⌋, ?_, ?_⟩
        · have h1 : (⌊(a - k) / (w : ℝ)⌋ : ℝ) + 1 ≤ (⌊(b - k) / (w : ℝ)⌋ : ℝ) := by
            exact_mod_cast hlt_fl
          have h2 : (a - k) / (w : ℝ) < (⌊(a - k) / (w : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have h3 : (a - k) / (w : ℝ) < (⌊(b - k) / (w : ℝ)⌋ : ℝ) := lt_of_lt_of_le h2 h1
          have h4 := (div_lt_iff₀ hw_pos).mp h3
          push_cast
          linarith
        · have h1 : (⌊(b - k) / (w : ℝ)⌋ : ℝ) ≤ (b - k) / (w : ℝ) := Int.floor_le _
          have h2 := (le_div_iff₀ hw_pos).mp h1
          push_cast
          linarith
      obtain ⟨t₁, ha₁, hb₁⟩ := hex i₁ h₁
      obtain ⟨t₂, ha₂, hb₂⟩ := hex i₂ h₂
      let z₁ : ℤ := t₁ * (w : ℤ) + ((i₁.1 + 1 : ℕ) : ℤ)
      let z₂ : ℤ := t₂ * (w : ℤ) + ((i₂.1 + 1 : ℕ) : ℤ)
      have hz_diff : |(z₁ : ℝ) - (z₂ : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hz_eq : z₁ = z₂ := by
        have hlt1 : z₁ - z₂ < 1 := by exact_mod_cast (abs_lt.mp hz_diff).2
        have hgt1 : -1 < z₁ - z₂ := by exact_mod_cast (abs_lt.mp hz_diff).1
        omega
      have hmod : (i₁.1 + 1 : ℤ) % (w : ℤ) = (i₂.1 + 1 : ℤ) % (w : ℤ) := by
        have h1 : z₁ % (w : ℤ) = ((i₁.1 + 1 : ℕ) : ℤ) % (w : ℤ) := by simp [z₁]
        have h2 : z₂ % (w : ℤ) = ((i₂.1 + 1 : ℕ) : ℤ) % (w : ℤ) := by simp [z₂]
        have h3 := congrArg (· % (w : ℤ)) hz_eq
        rw [h1, h2] at h3
        exact_mod_cast h3
      have hnat : (i₁.1 + 1) % w = (i₂.1 + 1) % w := by
        have h1 : ((i₁.1 + 1 : ℕ) : ℤ) % (w : ℤ) = ((i₂.1 + 1 : ℕ) : ℤ) % (w : ℤ) := by
          simpa using hmod
        exact_mod_cast h1
      have hhi₁ : i₁.1 < w := i₁.2
      have hhi₂ : i₂.1 < w := i₂.2
      apply Fin.ext
      by_cases hc₁ : i₁.1 + 1 = w
      · by_cases hc₂ : i₂.1 + 1 = w
        · omega
        · have hlt₂ : i₂.1 + 1 < w := by omega
          rw [hc₁, Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at hnat
          omega
      · have hlt₁ : i₁.1 + 1 < w := by omega
        by_cases hc₂ : i₂.1 + 1 = w
        · rw [hc₂, Nat.mod_self, Nat.mod_eq_of_lt hlt₁] at hnat
          omega
        · have hlt₂ : i₂.1 + 1 < w := by omega
          rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hnat
          omega
    have hbad_card : (Finset.univ \ sameCellShifts ε pen s(x, y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      exact hbad_sub i₁ i₂ (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_sdiff.mp hi₂).2
    have hcard_univ : (Finset.univ : Finset (Fin w)).card = w := Fintype.card_fin w
    have hsum_card : (sameCellShifts ε pen s(x, y)).card +
        (Finset.univ \ sameCellShifts ε pen s(x, y)).card = w := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (sameCellShifts ε pen s(x, y)))
      omega
    omega

omit [Fact (1 ≤ p)] in
/-- Basic partition properties of `firstGridPart S ε pen i`. -/
theorem firstGridPart_properties {S : Finset (LpPoint d p)} {ε : ℝ}
    {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpen_pos : ∀ x ∈ S, 0 < pen x) (i : Fin (firstGridWidth ε)) :
    (firstGridPart S ε pen i : Set (Finset (LpPoint d p))).PairwiseDisjoint id ∧
    (firstGridPart S ε pen i).biUnion id = S ∧
    ∀ R ∈ firstGridPart S ε pen i,
      R.Nonempty ∧ R ⊆ S ∧ phiRatio R pen ≤ (3 / ε) ^ firstGridWidth ε := by
  classical
  let w := firstGridWidth ε
  have hw3 : 3 ≤ w := three_le_firstGridWidth hε hε1
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hbase : (1 : ℝ) < 3 / ε := by rw [one_lt_div hε]; linarith
  let idx (x : LpPoint d p) : ℤ := gridCellIdx1D (w : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen x)
  have hmem_part : ∀ R, R ∈ firstGridPart S ε pen i ↔
      ∃ t ∈ S.image idx, S.filter (fun x => idx x = t) = R := by
    intro R; simp [firstGridPart, idx, w]
  refine ⟨?_, ?_, ?_⟩
  · intro R₁ hR₁ R₂ hR₂ hne
    rw [Finset.mem_coe, hmem_part] at hR₁ hR₂
    obtain ⟨t₁, _, rfl⟩ := hR₁
    obtain ⟨t₂, _, rfl⟩ := hR₂
    have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [id_eq, Finset.mem_filter] at hx₁ hx₂
    exact htne (hx₁.2.symm.trans hx₂.2)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, hmem_part]
    constructor
    · rintro ⟨R, ⟨t, _, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact ⟨S.filter fun y => idx y = idx x, ⟨idx x, Finset.mem_image_of_mem idx hx, rfl⟩,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro R hR
    rw [hmem_part] at hR
    obtain ⟨t, ht, rfl⟩ := hR
    obtain ⟨x₀, hx₀S, rfl⟩ := Finset.mem_image.mp ht
    have hRne : (S.filter fun x => idx x = idx x₀).Nonempty :=
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀S, rfl⟩⟩
    have hRsub : S.filter (fun x => idx x = idx x₀) ⊆ S := Finset.filter_subset _ _
    refine ⟨hRne, hRsub, ?_⟩
    obtain ⟨xmin, hxminR, hxmin_eq⟩ := exists_eq_minPen hRne pen
    obtain ⟨xmax, hxmaxR, hxmax_eq⟩ := exists_eq_maxPen hRne pen
    have hxminS : xmin ∈ S := hRsub hxminR
    have hxmaxS : xmax ∈ S := hRsub hxmaxR
    have hpmin : 0 < pen xmin := hpen_pos xmin hxminS
    have hpmax : 0 < pen xmax := hpen_pos xmax hxmaxS
    have hidx_min : idx xmin = idx x₀ := (Finset.mem_filter.mp hxminR).2
    have hidx_max : idx xmax = idx x₀ := (Finset.mem_filter.mp hxmaxR).2
    have hfl_min : ((idx x₀ : ℝ) ≤
        (logPhi ε pen xmin - ((i.1 + 1 : ℕ) : ℝ)) / (w : ℝ)) ∧
        (logPhi ε pen xmin - ((i.1 + 1 : ℕ) : ℝ)) / (w : ℝ) < (idx x₀ : ℝ) + 1 := by
      have h : ⌊(logPhi ε pen xmin - ((i.1 + 1 : ℕ) : ℝ)) / (w : ℝ)⌋ = idx x₀ := by
        rw [← gridCellIdx1D_eq_floor]; exact hidx_min
      exact Int.floor_eq_iff.mp h
    have hfl_max : ((idx x₀ : ℝ) ≤
        (logPhi ε pen xmax - ((i.1 + 1 : ℕ) : ℝ)) / (w : ℝ)) ∧
        (logPhi ε pen xmax - ((i.1 + 1 : ℕ) : ℝ)) / (w : ℝ) < (idx x₀ : ℝ) + 1 := by
      have h : ⌊(logPhi ε pen xmax - ((i.1 + 1 : ℕ) : ℝ)) / (w : ℝ)⌋ = idx x₀ := by
        rw [← gridCellIdx1D_eq_floor]; exact hidx_max
      exact Int.floor_eq_iff.mp h
    have hmin_ge : (idx x₀ : ℝ) * (w : ℝ) + ((i.1 + 1 : ℕ) : ℝ) ≤ logPhi ε pen xmin := by
      have := (le_div_iff₀ hw_pos).mp hfl_min.1; linarith
    have hmax_lt : logPhi ε pen xmax < ((idx x₀ : ℝ) + 1) * (w : ℝ) + ((i.1 + 1 : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hw_pos).mp hfl_max.2; linarith
    have hlog_diff : logPhi ε pen xmax - logPhi ε pen xmin ≤ (w : ℝ) := by linarith
    have hlog_div : Real.logb (3 / ε) (pen xmax / pen xmin) ≤ (w : ℝ) := by
      rwa [Real.logb_div hpmax.ne' hpmin.ne']
    have hratio : pen xmax / pen xmin ≤ (3 / ε) ^ (w : ℝ) :=
      (Real.logb_le_iff_le_rpow hbase (div_pos hpmax hpmin)).mp hlog_div
    rw [phiRatio_eq_div, ← hxmax_eq, ← hxmin_eq]
    simpa [Real.rpow_natCast] using hratio

/-- **Observation 8 (`obs-onegoodidx`, `main.tex:384-413`)**: There exists a shift `i ∈ [w]`
such that `∑_{R ∈ R_i} opt(R) ≤ (1 + ε / 3) * opt(S)`. -/
theorem exists_good_firstGridShift {S : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfn : HasForeignNeighbor S cl) (hδ : 0 ≤ δ) (hpen : IsApproxPenalty S cl δ pen) :
    ∃ i : Fin (firstGridWidth ε),
      (∑ R ∈ firstGridPart S ε pen i, penOpt R cl pen) ≤ (1 + ε / 3) * penOpt S cl pen := by
  classical
  let w := firstGridWidth ε
  have hw3 : 3 ≤ w := three_le_firstGridWidth hε hε1
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hpen_pos : ∀ x ∈ S, 0 < pen x := fun x hx => hpen.pos hfn hδ hx
  have hpen_nn : ∀ x ∈ S, 0 ≤ pen x := fun x hx => (hpen_pos x hx).le
  obtain ⟨Estar, hEopt_all⟩ := exists_isOptimalPen S cl pen
  obtain ⟨hEsub, hEopt⟩ := isOptimalPen_iff.mp hEopt_all
  let Bstar := Estar.filter (IsBalanced ε pen)
  let Ustar := Estar.filter (fun e => ¬IsBalanced ε pen e)
  have hBU_union : Bstar ∪ Ustar = Estar := Finset.filter_union_filter_not_eq _ Estar
  have hBU_disj : Disjoint Bstar Ustar := Finset.disjoint_filter_filter_not Estar Estar _
  have hedge_split : edgeCost Bstar + edgeCost Ustar = edgeCost Estar := by
    rw [← edgeCost_union_of_disjoint hBU_disj, hBU_union]
  let N : Fin w → Finset (Sym2 (LpPoint d p)) := fun i =>
    Bstar.filter fun e => i ∉ sameCellShifts ε pen e
  have hdouble : (∑ i : Fin w, edgeCost (N i)) ≤ edgeCost Bstar := by
    have hswap : (∑ i : Fin w, ∑ e ∈ N i, edgeLen e) =
        ∑ e ∈ Bstar, ∑ i ∈ Finset.univ.filter (fun i : Fin w => i ∉ sameCellShifts ε pen e),
          edgeLen e := by
      simp only [N, Finset.sum_filter]
      rw [Finset.sum_comm]
    simp only [edgeCost_eq_sum]
    rw [hswap]
    refine Finset.sum_le_sum fun e he => ?_
    have hbal : IsBalanced ε pen e := (Finset.mem_filter.mp he).2
    have hcard_ge := card_sameCellShifts_ge hε hε1 hbal
    have hbad_card : (Finset.univ.filter fun i : Fin w => i ∉ sameCellShifts ε pen e).card ≤ 1 := by
      have hEq : (Finset.univ.filter fun i : Fin w => i ∉ sameCellShifts ε pen e) =
          Finset.univ \ sameCellShifts ε pen e := by
        ext i; simp
      rw [hEq]
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (sameCellShifts ε pen e))
      have hcard_univ : (Finset.univ : Finset (Fin w)).card = w := Fintype.card_fin w
      omega
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc_le :
        ((Finset.univ.filter fun i : Fin w => i ∉ sameCellShifts ε pen e).card : ℝ) ≤ 1 := by
      exact_mod_cast hbad_card
    have hlen_nn : 0 ≤ edgeLen e := edgeLen_nonneg e
    nlinarith
  have hne_w : (Finset.univ : Finset (Fin w)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hex_i : ∃ i : Fin w, edgeCost (N i) ≤ (ε / 3) * edgeCost Bstar := by
    have havg : (∑ i : Fin w, edgeCost (N i)) ≤ ∑ _i : Fin w, (edgeCost Bstar / (w : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hw_pos.ne']
      exact hdouble
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne_w havg
    have hw_ge : 3 / ε ≤ (w : ℝ) := Nat.le_ceil (3 / ε)
    have hdiv_le : edgeCost Bstar / (w : ℝ) ≤ (ε / 3) * edgeCost Bstar := by
      have hnn : 0 ≤ edgeCost Bstar := edgeCost_nonneg Bstar
      have hinv : ((w : ℝ))⁻¹ ≤ ε / 3 := by
        rw [inv_le_comm₀ hw_pos (by positivity : (0 : ℝ) < ε / 3)]
        have : (ε / 3)⁻¹ = 3 / ε := by field_simp [hε.ne']
        rwa [this]
      calc edgeCost Bstar / (w : ℝ) = ((w : ℝ))⁻¹ * edgeCost Bstar := by ring
        _ ≤ (ε / 3) * edgeCost Bstar := mul_le_mul_of_nonneg_right hinv hnn
    exact ⟨i, hi.trans hdiv_le⟩
  obtain ⟨i, hi_bound⟩ := hex_i
  refine ⟨i, ?_⟩
  obtain ⟨hdisj, hcover, _⟩ := firstGridPart_properties hε hε1 hpen_pos i
  have hdrop_eq : (firstGridPart S ε pen i).biUnion (fun R => Bstar ∩ edgeSet R cl) =
      Estar \ (Ustar ∪ N i) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨R, hR, heB, heER⟩
      have heE : e ∈ Estar := (Finset.mem_filter.mp heB).1
      have hbal : IsBalanced ε pen e := (Finset.mem_filter.mp heB).2
      refine ⟨heE, fun hbad => ?_⟩
      rcases hbad with heU | heN
      · exact (Finset.mem_filter.mp heU).2 hbal
      · have hnoti : i ∉ sameCellShifts ε pen e := (Finset.mem_filter.mp heN).2
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet_iff] at heER
          rw [mem_sameCellShifts_mk_iff] at hnoti
          simp only [firstGridPart, Finset.mem_image] at hR
          obtain ⟨t, _, rfl⟩ := hR
          have hx_idx := (Finset.mem_filter.mp heER.1).2
          have hy_idx := (Finset.mem_filter.mp heER.2.1).2
          exact hnoti (hx_idx.trans hy_idx.symm)
    · rintro ⟨heE, hnotbad⟩
      push Not at hnotbad
      have hbal : IsBalanced ε pen e := by
        by_contra hnb
        exact hnotbad.1 (Finset.mem_filter.mpr ⟨heE, hnb⟩)
      have heB : e ∈ Bstar := Finset.mem_filter.mpr ⟨heE, hbal⟩
      have hi_mem : i ∈ sameCellShifts ε pen e := by
        by_contra hni
        exact hnotbad.2 (Finset.mem_filter.mpr ⟨heB, hni⟩)
      have heES := hEsub heE
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet_iff] at heES
        rw [mem_sameCellShifts_mk_iff] at hi_mem
        let idx (z : LpPoint d p) : ℤ :=
          gridCellIdx1D (w : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen z)
        let R := S.filter fun z => idx z = idx x
        refine ⟨R, ?_, heB, mem_edgeSet_iff.mpr ⟨Finset.mem_filter.mpr ⟨heES.1, rfl⟩,
          Finset.mem_filter.mpr ⟨heES.2.1, hi_mem.symm⟩, heES.2.2⟩⟩
        simp only [firstGridPart, Finset.mem_image]
        exact ⟨idx x, ⟨x, heES.1, rfl⟩, rfl⟩
  have hsum_opt_le : (∑ R ∈ firstGridPart S ε pen i, penOpt R cl pen) ≤
      penCost S pen (Estar \ (Ustar ∪ N i)) := by
    calc (∑ R ∈ firstGridPart S ε pen i, penOpt R cl pen)
        ≤ ∑ R ∈ firstGridPart S ε pen i, penCost R pen (Bstar ∩ edgeSet R cl) :=
          Finset.sum_le_sum fun R _ => penOpt_le Finset.inter_subset_right
      _ = penCost S pen ((firstGridPart S ε pen i).biUnion fun R => Bstar ∩ edgeSet R cl) :=
          (penCost_biUnion_of_partition hdisj hcover fun R _ => Finset.inter_subset_right).symm
      _ = penCost S pen (Estar \ (Ustar ∪ N i)) := by rw [hdrop_eq]
  let pen' (x : LpPoint d p) : ℝ := if x ∈ S then pen x else 0
  have hpen'_nn : ∀ x, 0 ≤ pen' x := fun x => by
    simp only [pen']
    split_ifs with hx
    · exact hpen_nn x hx
    · exact le_rfl
  have hpenCost_eq : ∀ E, penCost S pen E = penCost S pen' E := fun E => by
    simp only [penCost_eq_edgeCost_add_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [pen', (Finset.mem_sdiff.mp hx).1]
  have hD_sub_E : Ustar ∪ N i ⊆ Estar := Finset.union_subset (Finset.filter_subset _ _)
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hD_sub_ES : Ustar ∪ N i ⊆ edgeSet S cl := hD_sub_E.trans hEsub
  have hsdiff_bound : penCost S pen (Estar \ (Ustar ∪ N i)) ≤
      penCost S pen Estar - edgeCost (Ustar ∪ N i) + ∑ x ∈ endpoints (Ustar ∪ N i), pen x := by
    have h1 := penCost_sdiff_le (R := S) (pen := pen') hD_sub_E hpen'_nn
    rw [← hpenCost_eq, ← hpenCost_eq] at h1
    have hsum_eq : ∑ x ∈ endpoints (Ustar ∪ N i), pen' x =
        ∑ x ∈ endpoints (Ustar ∪ N i), pen x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxS : x ∈ S := endpoints_subset_of_subset_edgeSet hD_sub_ES hx
      simp [pen', hxS]
    rwa [hsum_eq] at h1
  have hUN_disj : Disjoint Ustar (N i) :=
    hBU_disj.symm.mono_right (Finset.filter_subset _ _)
  have hedge_UN : edgeCost (Ustar ∪ N i) = edgeCost Ustar + edgeCost (N i) :=
    edgeCost_union_of_disjoint hUN_disj
  have hend_sum_le : ∑ x ∈ endpoints (Ustar ∪ N i), pen x ≤
      (∑ x ∈ endpoints Ustar, pen x) + ∑ x ∈ endpoints (N i), pen x := by
    rw [endpoints_union]
    have h := Finset.sum_union_inter (s₁ := endpoints Ustar) (s₂ := endpoints (N i)) (f := pen)
    have hnn : 0 ≤ ∑ x ∈ endpoints Ustar ∩ endpoints (N i), pen x := by
      refine Finset.sum_nonneg fun x hx => hpen_nn x ?_
      exact endpoints_subset_of_subset_edgeSet ((Finset.filter_subset _ _).trans hEsub)
        (Finset.mem_inter.mp hx).1
    linarith
  have hU_bound : ∑ x ∈ endpoints Ustar, pen x ≤ (1 + ε / 3) * edgeCost Ustar := by
    have hgen : ∀ D : Finset (Sym2 (LpPoint d p)),
        D ⊆ edgeSet S cl → (∀ e ∈ D, ¬IsBalanced ε pen e) →
        ∑ x ∈ endpoints D, pen x ≤ (1 + ε / 3) * edgeCost D := by
      intro D
      induction D using Finset.induction_on with
      | empty => intro _ _; simp [endpoints_empty, edgeCost_empty]
      | @insert e D' heD' ih =>
        intro hDsub hDunb
        have hD'sub : D' ⊆ edgeSet S cl := (Finset.subset_insert e D').trans hDsub
        have hD'unb : ∀ e' ∈ D', ¬IsBalanced ε pen e' := fun e' he' =>
          hDunb e' (Finset.mem_insert_of_mem he')
        have ih' := ih hD'sub hD'unb
        have heS : e ∈ edgeSet S cl := hDsub (Finset.mem_insert_self e D')
        have heU : ¬IsBalanced ε pen e := hDunb e (Finset.mem_insert_self e D')
        have hcost : edgeCost (insert e D') = edgeLen e + edgeCost D' := by
          simp [edgeCost_eq_sum, Finset.sum_insert heD']
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet_iff] at heS
          have hobs6 := pen_add_le_of_unbalanced hε hε1 hfn hδ hpen heS.1 heS.2.1 heS.2.2 heU
          rw [edgeLen_mk] at hcost
          rw [endpoints_insert]
          have h1 : ∑ z ∈ insert x (insert y (endpoints D')), pen z ≤
              pen x + ∑ z ∈ insert y (endpoints D'), pen z := by
            by_cases hx : x ∈ insert y (endpoints D')
            · rw [Finset.insert_eq_of_mem hx]; linarith [hpen_nn x heS.1]
            · rw [Finset.sum_insert hx]
          have h2 : ∑ z ∈ insert y (endpoints D'), pen z ≤
              pen y + ∑ z ∈ endpoints D', pen z := by
            by_cases hy : y ∈ endpoints D'
            · rw [Finset.insert_eq_of_mem hy]; linarith [hpen_nn y heS.2.1]
            · rw [Finset.sum_insert hy]
          rw [hcost]
          linarith
    exact hgen Ustar ((Finset.filter_subset _ _).trans hEsub) fun e he =>
      (Finset.mem_filter.mp he).2
  have hN_bound : ∑ x ∈ endpoints (N i), pen x ≤ 2 * edgeCost (N i) :=
    sum_pen_endpoints_le_two_mul_edgeCost hpen hpen_nn
      (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hEsub)
  have hedge_le_cost : edgeCost Estar ≤ penCost S pen Estar := by
    rw [penCost_eq_edgeCost_add_sum]
    have hnn : 0 ≤ ∑ x ∈ S \ endpoints Estar, pen x :=
      Finset.sum_nonneg fun x hx => hpen_nn x (Finset.mem_sdiff.mp hx).1
    linarith
  have hmul_split : (ε / 3) * edgeCost Bstar + (ε / 3) * edgeCost Ustar =
      (ε / 3) * edgeCost Estar := by
    rw [← mul_add, hedge_split]
  have hmul_le : (ε / 3) * edgeCost Estar ≤ (ε / 3) * penCost S pen Estar :=
    mul_le_mul_of_nonneg_left hedge_le_cost (by positivity)
  rw [← hEopt]
  linarith

end FirstReductionMath

/-! ### `O_ε(n)` Algorithm for Lemma 5 (`lem-first`, `main.tex:339-342`) -/

section FirstReductionAlgo

variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Explicit `O_{d,ε}(1)` time constant for Lemma 5 (`lem-first`, `main.tex:339-342`). -/
public noncomputable def firstReductionConst (d : ℕ) (ε : ℝ) (C_sub : ℕ) : ℕ :=
  firstGridWidth ε * (3 * d + C_sub + 14)

/-- **Algorithm for Lemma 5 (`lem-first`, `main.tex:339-342`)**: tries all `w = ⌈3/ε⌉` grid shifts
`i ∈ [w]` and returns the minimum-cost solution in `O_ε(|S|)` time. -/
public noncomputable def firstReductionAlgo (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (ε : ℝ) (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (subAlgo : ∀ (R : SortedSubset d n), TimeM ℕ (List (Fin R.size × Fin R.size))) :
    TimeM ℕ (List (Fin sub.size × Fin sub.size)) := do
  if h0 : sub.size = 0 then
    pure []
  else
    let hm : 0 < sub.size := Nat.pos_of_ne_zero h0
    let w := firstGridWidth ε
    if hw : w = 0 then
      pure []
    else
      let tryShift (i : Fin w) : TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ) := do
        let key (u : Fin sub.size) : ℤ :=
          gridCellIdx1D (w : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen (localPt I hn sub hsz u))
        let (k, grpArr) ← scanMonotoneGroups key sub.byPen
        if hk0 : k = 0 then
          let cost ← evalLocalPenCost I hn pen sub hsz []
          pure ([], cost)
        else
          let grpFn : Fin sub.size → Fin k := fun u =>
            if hlt : grpArr.getD u.1 0 < k then ⟨grpArr.getD u.1 0, hlt⟩
            else ⟨0, Nat.pos_of_ne_zero hk0⟩
          let (locParts, globParts) ← partitionWithLocalView sub hsz k grpFn
          let edges ← solveBuckets hm locParts globParts subAlgo
          let cost ← evalLocalPenCost I hn pen sub hsz edges
          pure (edges, cost)
      let shifts := List.finRange w
      have hne : shifts ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [shifts, List.length_finRange, List.length_nil] at hlen
        exact hw hlen
      let best ← pickMinCandidate tryShift shifts hne
      pure best.1

/-- **Lemma 5 (`lem-first`, `main.tex:339-342`)**: Suppose for every valid nonempty `SortedSubset`
`R` of `S` satisfying `Δ_R ≤ (3/ε)^{⌈3/ε⌉}`, `subAlgo` computes in `≤ C_sub · |R|` time a
`(1 + ε/2)`-approximation solution for `Prob(R)` (returning at most `|R|` duplicate-free edges).
Then `firstReductionAlgo` computes in `O_{d,ε}(|S|)` time a `(1 + ε)`-approximation solution for
`Prob(S)` (returning at most `|S|` duplicate-free edges). -/
theorem firstReductionAlgo_spec (I : IndexedPointSet d p C) (hn : I.size = n)
    {δ ε : ℝ} {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfn : HasForeignNeighbor I.toFinset I.cl) (hδ : 0 ≤ δ)
    (hpen : IsApproxPenalty I.toFinset I.cl δ pen)
    (sub : SortedSubset d n) (hsub : IsValidSortedSubset I hn pen sub)
    (hfull : sub.toFinset I hn = I.toFinset)
    (subAlgo : ∀ (R : SortedSubset d n), TimeM ℕ (List (Fin R.size × Fin R.size)))
    (C_sub : ℕ)
    (hsub_ok : ∀ (R : SortedSubset d n) (hR : IsValidSortedSubset I hn pen R),
      0 < R.size →
      phiRatio (R.toFinset I hn) pen ≤ (3 / ε) ^ firstGridWidth ε →
      let r := subAlgo R
      r.time ≤ C_sub * R.size ∧
      r.ret.length ≤ R.size ∧
      IsNodupLocalEdges r.ret ∧
      edgesOfLocalList I hn R hR.size_eq r.ret ⊆ edgeSet (R.toFinset I hn) I.cl ∧
      penCost (R.toFinset I hn) pen (edgesOfLocalList I hn R hR.size_eq r.ret) ≤
        (1 + ε / 2) * penOpt (R.toFinset I hn) I.cl pen) :
    let res := firstReductionAlgo I hn pen ε sub hsub.size_eq subAlgo
    res.time ≤ firstReductionConst d ε C_sub * sub.size ∧
    res.ret.length ≤ sub.size ∧
    IsNodupLocalEdges res.ret ∧
    edgesOfLocalList I hn sub hsub.size_eq res.ret ⊆ edgeSet I.toFinset I.cl ∧
    penCost I.toFinset pen (edgesOfLocalList I hn sub hsub.size_eq res.ret) ≤
      (1 + ε) * penOpt I.toFinset I.cl pen := by
  classical
  let w := firstGridWidth ε
  have hw3 : 3 ≤ w := three_le_firstGridWidth hε hε1
  have hw_ne : w ≠ 0 := by omega
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hbase : (1 : ℝ) < 3 / ε := by rw [one_lt_div hε]; linarith
  by_cases h0 : sub.size = 0
  · have hS_empty : I.toFinset = ∅ := by
      rw [← hfull, ← Finset.card_eq_zero, hsub.card_toFinset, h0]
    have hres0 : firstReductionAlgo I hn pen ε sub hsub.size_eq subAlgo = pure [] := by
      simp [firstReductionAlgo, h0]
    rw [hres0]
    refine ⟨by simp, by simp, by simp [isNodupLocalEdges_iff],
      by simp [TimeM.ret_pure, edgesOfLocalList_nil], ?_⟩
    rw [hS_empty]
    have hopt_nn : 0 ≤ penOpt (∅ : Finset (LpPoint d p)) I.cl pen :=
      penOpt_nonneg (fun _ h => by cases h)
    have hcost_zero : penCost (∅ : Finset (LpPoint d p)) pen
        (edgesOfLocalList I hn sub hsub.size_eq []) = 0 := by
      simp [edgesOfLocalList_nil, penCost_eq_edgeCost_add_sum]
    rw [TimeM.ret_pure, hcost_zero]
    have : (0 : ℝ) ≤ 1 + ε := by linarith
    nlinarith
  · have hm : 0 < sub.size := Nat.pos_of_ne_zero h0
    let tryShift (i : Fin w) : TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ) := do
      let key (u : Fin sub.size) : ℤ :=
        gridCellIdx1D (w : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen (localPt I hn sub hsub.size_eq u))
      let (k, grpArr) ← scanMonotoneGroups key sub.byPen
      if hk0 : k = 0 then
        let cost ← evalLocalPenCost I hn pen sub hsub.size_eq []
        pure ([], cost)
      else
        let grpFn : Fin sub.size → Fin k := fun u =>
          if hlt : grpArr.getD u.1 0 < k then ⟨grpArr.getD u.1 0, hlt⟩
          else ⟨0, Nat.pos_of_ne_zero hk0⟩
        let (locParts, globParts) ← partitionWithLocalView sub hsub.size_eq k grpFn
        let edges ← solveBuckets hm locParts globParts subAlgo
        let cost ← evalLocalPenCost I hn pen sub hsub.size_eq edges
        pure (edges, cost)
    have hpen_pos : ∀ x ∈ I.toFinset, 0 < pen x := fun x hx => hpen.pos hfn hδ hx
    have hshift : ∀ i : Fin w,
        let r := tryShift i
        r.time ≤ (3 * d + C_sub + 13) * sub.size ∧
        r.ret.1.length ≤ sub.size ∧
        IsNodupLocalEdges r.ret.1 ∧
        edgesOfLocalList I hn sub hsub.size_eq r.ret.1 ⊆ edgeSet I.toFinset I.cl ∧
        r.ret.2 = penCost I.toFinset pen (edgesOfLocalList I hn sub hsub.size_eq r.ret.1) ∧
        r.ret.2 ≤ (1 + ε / 2) * ∑ R ∈ firstGridPart I.toFinset ε pen i, penOpt R I.cl pen := by
      intro i
      let key (u : Fin sub.size) : ℤ :=
        gridCellIdx1D (w : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen (localPt I hn sub hsub.size_eq u))
      have hmono_key : sub.byPen.Pairwise fun a b => key a ≤ key b := by
        refine hsub.byPen_sorted.imp fun {a b} hab => ?_
        have haS : localPt I hn sub hsub.size_eq a ∈ I.toFinset := by
          rw [← hfull]; exact localPt_mem_toFinset hsub a
        have hpa : 0 < pen (localPt I hn sub hsub.size_eq a) := hpen_pos _ haS
        have hlog : logPhi ε pen (localPt I hn sub hsub.size_eq a) ≤
            logPhi ε pen (localPt I hn sub hsub.size_eq b) := by
          rw [localPt_eq] at hpa
          rw [localPt_eq, localPt_eq]
          exact Real.logb_le_logb_of_le hbase hpa hab
        simp only [key, gridCellIdx1D_eq_floor]
        exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw_pos.le)
      have hscan := scanMonotoneGroups_spec key sub.byPen hsub.byPen_perm hmono_key
      let k := (scanMonotoneGroups key sub.byPen).ret.1
      let grpArr := (scanMonotoneGroups key sub.byPen).ret.2
      have hk_le : k ≤ sub.size := hscan.2.1
      have hgrp_sz : grpArr.size = sub.size := hscan.2.2.1
      have hgrp_lt : ∀ u : Fin sub.size, grpArr[u.1]'(by omega) < k := hscan.2.2.2.1
      have hgrp_iff : ∀ u v : Fin sub.size,
          grpArr[u.1]'(by omega) = grpArr[v.1]'(by omega) ↔ key u = key v := hscan.2.2.2.2
      have hk_ne : k ≠ 0 := by
        have := hgrp_lt ⟨0, hm⟩
        omega
      let grpFn : Fin sub.size → Fin k := fun u =>
        if hlt : grpArr.getD u.1 0 < k then ⟨grpArr.getD u.1 0, hlt⟩
        else ⟨0, Nat.pos_of_ne_zero hk_ne⟩
      have hgrpFn_val : ∀ u : Fin sub.size, (grpFn u).1 = grpArr[u.1]'(by omega) := fun u => by
        have hget : grpArr.getD u.1 0 = grpArr[u.1]'(by omega) := by
          simp [Array.getD, hgrp_sz]
        have hlt : grpArr.getD u.1 0 < k := by rw [hget]; exact hgrp_lt u
        simp only [grpFn, dite_eq_left hlt, hget]
      have hgrpFn_iff : ∀ u v : Fin sub.size, grpFn u = grpFn v ↔ key u = key v := fun u v => by
        rw [Fin.ext_iff, hgrpFn_val u, hgrpFn_val v, hgrp_iff u v]
      let partRes := partitionWithLocalView sub hsub.size_eq k grpFn
      have hpart := partitionWithLocalView_spec I hn pen sub hsub k grpFn
      let globOf (b : Fin k) : SortedSubset d n :=
        partRes.ret.2[b.1]'(by rw [partitionWithLocalView_size_snd]; exact b.2)
      have hvalid_b : ∀ b : Fin k, IsValidSortedSubset I hn pen (globOf b) := fun b =>
        (hpart.2.1 b).choose
      have hmem_b : ∀ b : Fin k, ∀ x : LpPoint d p, x ∈ (globOf b).toFinset I hn ↔
          ∃ u : Fin sub.size, grpFn u = b ∧ localPt I hn sub hsub.size_eq u = x := fun b => by
        obtain ⟨_, _, _, _, _, hm⟩ := hpart.2.1 b
        exact hm
      have hbucket_mem_part : ∀ b : Fin k,
          (globOf b).size ≠ 0 → (globOf b).toFinset I hn ∈ firstGridPart I.toFinset ε pen i := by
        intro b hne_b
        have hpos_b : 0 < (globOf b).size := Nat.pos_of_ne_zero hne_b
        let u0 : Fin (globOf b).size := ⟨0, hpos_b⟩
        have hx0_mem : localPt I hn (globOf b) (hvalid_b b).size_eq u0 ∈ (globOf b).toFinset I hn :=
          localPt_mem_toFinset (hvalid_b b) u0
        obtain ⟨i0, hgi0, _⟩ := (hmem_b b _).mp hx0_mem
        let idx (x : LpPoint d p) : ℤ :=
          gridCellIdx1D (w : ℝ) ((i.1 + 1 : ℕ) : ℝ) (logPhi ε pen x)
        have hset_eq : (globOf b).toFinset I hn = I.toFinset.filter fun x => idx x = key i0 := by
          ext x
          rw [hmem_b b x, Finset.mem_filter, ← hfull, hsub.mem_toFinset_iff]
          constructor
          · rintro ⟨j, hgj, rfl⟩
            refine ⟨⟨j, (localPt_eq hsub.size_eq j).symm⟩, ?_⟩
            have : grpFn j = grpFn i0 := hgj.trans hgi0.symm
            exact (hgrpFn_iff j i0).mp this
          · rintro ⟨⟨j, rfl⟩, hidx⟩
            refine ⟨j, ?_, localPt_eq hsub.size_eq j⟩
            have hidx' : key j = key i0 := by
              simpa only [key, localPt_eq] using hidx
            have : grpFn j = grpFn i0 := (hgrpFn_iff j i0).mpr hidx'
            exact this.trans hgi0
        rw [hset_eq]
        simp only [firstGridPart, Finset.mem_image]
        refine ⟨key i0, ⟨localPt I hn sub hsub.size_eq i0, ?_, rfl⟩, rfl⟩
        rw [← hfull]; exact localPt_mem_toFinset hsub i0
      have hprop := firstGridPart_properties hε hε1 hpen_pos i
      have hsub_ok' : ∀ b : Fin k, (globOf b).size ≠ 0 →
          ∀ hv : IsValidSortedSubset I hn pen (globOf b),
          let r := subAlgo (globOf b)
          r.time ≤ C_sub * (globOf b).size ∧
          r.ret.length ≤ (globOf b).size ∧
          IsNodupLocalEdges r.ret ∧
          edgesOfLocalList I hn (globOf b) hv.size_eq r.ret ⊆
            edgeSet ((globOf b).toFinset I hn) I.cl := by
        intro b hne_b hv
        have hmem_p := hbucket_mem_part b hne_b
        have hratio := (hprop.2.2 _ hmem_p).2.2
        have hok := hsub_ok (globOf b) hv (Nat.pos_of_ne_zero hne_b) hratio
        exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
      have hsolve := solveBuckets_spec I hn pen sub hsub hm k grpFn subAlgo C_sub hsub_ok'
      let edges := (solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo).ret
      have heval := evalLocalPenCost_spec I hn pen sub hsub edges hsolve.2.2.1
      have htry_ret : (tryShift i).ret =
          (edges, (evalLocalPenCost I hn pen sub hsub.size_eq edges).ret) := by
        simp only [tryShift, TimeM.ret_bind]
        change (if hk0 : k = 0 then _ else _ :
          TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ)).ret = _
        rw [dite_eq_right hk_ne]
        rfl
      have htry_time : (tryShift i).time =
          (scanMonotoneGroups key sub.byPen).time +
          partRes.time +
          (solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo).time +
          (evalLocalPenCost I hn pen sub hsub.size_eq edges).time := by
        simp only [tryShift, TimeM.time_bind]
        change (scanMonotoneGroups key sub.byPen).time +
          (if hk0 : k = 0 then _ else _ :
            TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ)).time = _
        rw [dite_eq_right hk_ne]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, partRes, edges, grpFn, k, grpArr,
          key]
        omega
      let edgeBucket (b : Fin k) : Finset (Sym2 (LpPoint d p)) :=
        if (globOf b).size = 0 then ∅
        else edgesOfLocalList I hn (globOf b) (hvalid_b b).size_eq (subAlgo (globOf b)).ret
      have hedges_biUnion : edgesOfLocalList I hn sub hsub.size_eq edges =
          Finset.univ.biUnion edgeBucket := by
        ext e
        rw [hsolve.2.2.2 e, Finset.mem_biUnion]
        constructor
        · rintro ⟨b, h0b, hv, he⟩
          refine ⟨b, Finset.mem_univ b, ?_⟩
          change e ∈ if (globOf b).size = 0 then ∅ else
            edgesOfLocalList I hn (globOf b) (hvalid_b b).size_eq (subAlgo (globOf b)).ret
          rw [ite_eq_right h0b]
          exact he
        · rintro ⟨b, _, he⟩
          by_cases h0b : (globOf b).size = 0
          · simp [edgeBucket, h0b] at he
          · simp only [edgeBucket, ite_eq_right h0b] at he
            exact ⟨b, h0b, hvalid_b b, he⟩
      have hedges_sub : edgesOfLocalList I hn sub hsub.size_eq edges ⊆ edgeSet I.toFinset I.cl := by
        rw [hedges_biUnion]
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨b, _, heb⟩ := he
        by_cases h0b : (globOf b).size = 0
        · simp [edgeBucket, h0b] at heb
        · simp only [edgeBucket, ite_eq_right h0b] at heb
          have h1 := (hsub_ok' b h0b (hvalid_b b)).2.2.2 heb
          exact edgeSet_mono ((globOf b).toFinset_subset I hn) h1
      have hdisj_k : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
          (fun b => (globOf b).toFinset I hn) := by
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨u₁, hg₁, hu₁⟩ := (hmem_b b₁ x).mp hx₁
        obtain ⟨u₂, hg₂, hu₂⟩ := (hmem_b b₂ x).mp hx₂
        have hu_eq : u₁ = u₂ := localPt_injective hsub (hu₁.trans hu₂.symm)
        rw [hu_eq] at hg₁
        exact hne (hg₁.symm.trans hg₂)
      have hcover_k : (Finset.univ : Finset (Fin k)).biUnion (fun b => (globOf b).toFinset I hn) =
          I.toFinset := by
        rw [← hfull]
        ext x
        rw [Finset.mem_biUnion, hsub.mem_toFinset_iff]
        constructor
        · rintro ⟨b, _, hx⟩
          obtain ⟨u, _, hu⟩ := (hmem_b b x).mp hx
          exact ⟨u, (localPt_eq hsub.size_eq u).symm.trans hu⟩
        · rintro ⟨u, rfl⟩
          exact ⟨grpFn u, Finset.mem_univ _,
            (hmem_b (grpFn u) _).mpr ⟨u, rfl, localPt_eq hsub.size_eq u⟩⟩
      have hcost_shift : penCost I.toFinset pen (edgesOfLocalList I hn sub hsub.size_eq edges) ≤
          (1 + ε / 2) * ∑ R ∈ firstGridPart I.toFinset ε pen i, penOpt R I.cl pen := by
        rw [hedges_biUnion, penCost_biUnion_of_partition hdisj_k hcover_k]
        · have hle_sum : ∑ b : Fin k, penCost ((globOf b).toFinset I hn) pen (edgeBucket b) ≤
              ∑ b : Fin k, (1 + ε / 2) * penOpt ((globOf b).toFinset I hn) I.cl pen := by
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases h0b : (globOf b).size = 0
            · have hB_empty : (globOf b).toFinset I hn = ∅ := by
                rw [← Finset.card_eq_zero, (hvalid_b b).card_toFinset, h0b]
              simp only [edgeBucket, ite_eq_left h0b, hB_empty]
              have h1 : penCost (∅ : Finset (LpPoint d p)) pen ∅ = 0 := by
                simp [penCost_eq_edgeCost_add_sum, edgeCost_empty]
              have h2 : 0 ≤ penOpt (∅ : Finset (LpPoint d p)) I.cl pen :=
                penOpt_nonneg (fun _ h => by cases h)
              rw [h1]
              have : (0 : ℝ) ≤ 1 + ε / 2 := by linarith
              nlinarith
            · simp only [edgeBucket, ite_eq_right h0b]
              have hmem_p := hbucket_mem_part b h0b
              have hratio := (hprop.2.2 _ hmem_p).2.2
              exact (hsub_ok (globOf b) (hvalid_b b) (Nat.pos_of_ne_zero h0b) hratio).2.2.2.2
          rw [← Finset.mul_sum] at hle_sum
          have hsum_opt_eq : (∑ b : Fin k, penOpt ((globOf b).toFinset I hn) I.cl pen) =
              ∑ R ∈ firstGridPart I.toFinset ε pen i, penOpt R I.cl pen := by
            let active : Finset (Fin k) := Finset.univ.filter fun b => (globOf b).size ≠ 0
            have hsum_active : (∑ b : Fin k, penOpt ((globOf b).toFinset I hn) I.cl pen) =
                ∑ b ∈ active, penOpt ((globOf b).toFinset I hn) I.cl pen := by
              rw [← Finset.sum_subset (Finset.subset_univ active)]
              intro b _ hb
              simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
              have hB_empty : (globOf b).toFinset I hn = ∅ := by
                rw [← Finset.card_eq_zero, (hvalid_b b).card_toFinset, hb]
              rw [hB_empty]
              apply le_antisymm
              · have h1 := penOpt_le (R := (∅ : Finset (LpPoint d p))) (cl := I.cl) (pen := pen)
                  (E := ∅) (Finset.empty_subset _)
                simpa [penCost_eq_edgeCost_add_sum, edgeCost_empty] using h1
              · exact penOpt_nonneg (fun _ h => by cases h)
            rw [hsum_active]
            refine Finset.sum_bij (fun b _ => (globOf b).toFinset I hn)
              (fun b hb => hbucket_mem_part b (Finset.mem_filter.mp hb).2)
              (fun b₁ hb₁ b₂ hb₂ heq => by
                have hne₁ : ((globOf b₁).toFinset I hn).Nonempty := by
                  rw [← Finset.card_pos, (hvalid_b b₁).card_toFinset]
                  exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hb₁).2
                by_contra hne_b
                have hd := hdisj_k (Finset.mem_univ b₁) (Finset.mem_univ b₂) hne_b
                obtain ⟨x, hx⟩ := hne₁
                have hx₂ : x ∈ (globOf b₂).toFinset I hn := by rw [← heq]; exact hx
                exact Finset.disjoint_left.mp hd hx hx₂)
              (fun R hR => by
                obtain ⟨hRne, hRsub, _⟩ := hprop.2.2 R hR
                obtain ⟨x, hxR⟩ := hRne
                have hxS : x ∈ sub.toFinset I hn := by rw [hfull]; exact hRsub hxR
                obtain ⟨u, rfl⟩ := (hsub.mem_toFinset_iff x).mp hxS
                let b := grpFn u
                have hxB : localPt I hn sub hsub.size_eq u ∈ (globOf b).toFinset I hn :=
                  (hmem_b b _).mpr ⟨u, rfl, rfl⟩
                have hBne : (globOf b).size ≠ 0 := by
                  have hpos : 0 < ((globOf b).toFinset I hn).card := Finset.card_pos.mpr ⟨_, hxB⟩
                  rw [(hvalid_b b).card_toFinset] at hpos
                  omega
                refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hBne⟩, ?_⟩
                have hB_in : (globOf b).toFinset I hn ∈ firstGridPart I.toFinset ε pen i :=
                  hbucket_mem_part b hBne
                by_contra hneR
                rw [localPt_eq] at hxB
                exact Finset.disjoint_left.mp (hprop.1 hB_in hR hneR) hxB hxR)
              (fun _ _ => rfl)
          rw [← hsum_opt_eq]
          exact hle_sum
        · intro b _
          by_cases h0b : (globOf b).size = 0
          · simp [edgeBucket, h0b]
          · simp only [edgeBucket, ite_eq_right h0b]
            exact (hsub_ok' b h0b (hvalid_b b)).2.2.2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htry_time]
        have h1 : (scanMonotoneGroups key sub.byPen).time = 2 * sub.size := hscan.1
        have h2 : partRes.time = (d + 2) * (k + sub.size) + k * (d + 1) + 2 * sub.size := hpart.1
        have h3 : (solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo).time ≤
            (C_sub + 1) * sub.size := hsolve.1
        have h4 : (evalLocalPenCost I hn pen sub hsub.size_eq edges).time =
            edges.length + sub.size := heval.1
        have h5 : edges.length ≤ sub.size := hsolve.2.1
        have hpart_le : (d + 2) * (k + sub.size) + k * (d + 1) + 2 * sub.size ≤
            (3 * d + 7) * sub.size := by
          have ha : (d + 2) * (k + sub.size) ≤ (d + 2) * (2 * sub.size) :=
            Nat.mul_le_mul_left _ (by omega)
          have hb : k * (d + 1) ≤ sub.size * (d + 1) := Nat.mul_le_mul_right _ hk_le
          have hc : (d + 2) * (2 * sub.size) + sub.size * (d + 1) + 2 * sub.size =
              (3 * d + 7) * sub.size := by ring
          omega
        have hsum_c : 2 * sub.size + (3 * d + 7) * sub.size + (C_sub + 1) * sub.size +
            2 * sub.size = (3 * d + C_sub + 12) * sub.size := by ring
        have hle_c : (3 * d + C_sub + 12) * sub.size ≤ (3 * d + C_sub + 13) * sub.size :=
          Nat.mul_le_mul_right sub.size (by omega)
        omega
      · rw [htry_ret]; exact hsolve.2.1
      · rw [htry_ret]; exact hsolve.2.2.1
      · rw [htry_ret]; exact hedges_sub
      · rw [htry_ret]; simpa [hfull] using heval.2
      · rw [htry_ret]; simpa [hfull, heval.2] using hcost_shift
    let shifts := List.finRange w
    have hne_s : shifts ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [shifts, List.length_finRange, List.length_nil] at hlen
      exact hw_ne hlen
    have hpick := pickMinCandidate_spec tryShift shifts hne_s ((3 * d + C_sub + 13) * sub.size)
      (fun i _ => (hshift i).1)
    obtain ⟨i_best, _, hi_best_eq⟩ := hpick.2.1
    obtain ⟨i_good, hi_good⟩ := exists_good_firstGridShift hε hε1 hfn hδ hpen
    have hres_eq : firstReductionAlgo I hn pen ε sub hsub.size_eq subAlgo =
        (do let best ← pickMinCandidate tryShift shifts hne_s; pure best.1) := by
      unfold firstReductionAlgo
      rw [dite_eq_right h0]
      change (if hw : w = 0 then pure [] else do
        let best ← pickMinCandidate tryShift shifts hne_s
        pure best.1) = _
      rw [dite_eq_right hw_ne]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq, TimeM.time_bind, TimeM.time_pure, add_zero]
      have hlen_s : shifts.length = w := List.length_finRange
      have ht := hpick.1
      rw [hlen_s] at ht
      have h1 : (3 * d + C_sub + 13) * sub.size + 1 ≤ (3 * d + C_sub + 14) * sub.size := by
        have : (3 * d + C_sub + 14) * sub.size = (3 * d + C_sub + 13) * sub.size + sub.size := by
          ring
        omega
      calc (pickMinCandidate tryShift shifts hne_s).time
          ≤ w * ((3 * d + C_sub + 13) * sub.size + 1) := ht
        _ ≤ w * ((3 * d + C_sub + 14) * sub.size) := Nat.mul_le_mul_left w h1
        _ = firstReductionConst d ε C_sub * sub.size := by unfold firstReductionConst; ring
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_pure, hi_best_eq]
      exact (hshift i_best).2.1
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_pure, hi_best_eq]
      exact (hshift i_best).2.2.1
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_pure, hi_best_eq]
      exact (hshift i_best).2.2.2.1
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_pure, hi_best_eq, ← (hshift i_best).2.2.2.2.1]
      have hle_good : (tryShift i_best).ret.2 ≤ (tryShift i_good).ret.2 := by
        rw [← hi_best_eq]
        exact hpick.2.2 i_good (List.mem_finRange i_good)
      have hgood_cost := (hshift i_good).2.2.2.2.2
      have hopt_nn : 0 ≤ penOpt I.toFinset I.cl pen :=
        penOpt_nonneg fun x hx => (hpen_pos x hx).le
      have hmul : (1 + ε / 2) * (1 + ε / 3) ≤ 1 + ε := by nlinarith
      calc (tryShift i_best).ret.2
          ≤ (tryShift i_good).ret.2 := hle_good
        _ ≤ (1 + ε / 2) * ∑ R ∈ firstGridPart I.toFinset ε pen i_good, penOpt R I.cl pen :=
            hgood_cost
        _ ≤ (1 + ε / 2) * ((1 + ε / 3) * penOpt I.toFinset I.cl pen) := by
            have : (0 : ℝ) ≤ 1 + ε / 2 := by linarith
            exact mul_le_mul_of_nonneg_left hi_good this
        _ = ((1 + ε / 2) * (1 + ε / 3)) * penOpt I.toFinset I.cl pen := by ring
        _ ≤ (1 + ε) * penOpt I.toFinset I.cl pen :=
            mul_le_mul_of_nonneg_right hmul hopt_nn

end FirstReductionAlgo

end Papers.arxiv_2402_15837

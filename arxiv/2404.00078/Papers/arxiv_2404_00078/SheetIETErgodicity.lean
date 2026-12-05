module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.Surface.IntervalExchange
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2404_00078.SkewErgodicity

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Ergodicity and Unique Ergodicity of Multi-Sheet Interval Exchange Transformations

This module formalizes `[BCY23, Lemma 4.1]` (`lem41` in Section 4 of `arXiv:2404.00078`,
`paper-ids-bcy.tex`) for `s`-sheet interval exchange
transformations `T_α` whose discontinuities modulo `1` lie in `{-α, 0, α, ..., ℓ₀ α}` and whose
modulo-`1` action is `y ↦ Int.fract (y + α)`:

- **Critical partition (`critPts`, `critEndpoint`, `critInterval`, `critIndex`)**: partitions
  `[0, 1)` into `ℓ₀ + 2` critical subintervals `J_k` and lifts to `s * (ℓ₀ + 2)` subintervals.
- **Exact `ℓ₀`-step coboundary gauge reduction**: eliminates interior breakpoints `{m α}`
  (`m = ℓ₀` down to `1`), conjugating the cocycle to `twoIntervalPerm 1 (Int.fract α) g₀ g₁`.
- **Overlapping graph connectivity (`sheetOverlappingGraph`, `ietOverlappingGraph`)**: forces
  `Subgroup.closure {g₀, g₁}` to act pretransitively on `Sq`.
- **Ergodicity and unique ergodicity (`lem41_sheet`, `lem41_flat`, `lem41`)**: via
  `twoIntervalSkew_no_invariant_set`, circle-rotation projection, and Radon–Nikodym invariance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal

section CriticalPartition

/-- Critical partition points `{ Int.fract (m * α) | m ∈ [-1, ℓ₀] }` in `[0, 1)`. -/
@[expose] def critPts (α : ℝ) (ℓ₀ : ℕ) : Set ℝ :=
  { x : ℝ | ∃ m : ℤ, m ∈ Icc (-1 : ℤ) (ℓ₀ : ℤ) ∧ x = Int.fract ((m : ℝ) * α) }

lemma critPts_def (α : ℝ) (ℓ₀ : ℕ) : critPts α ℓ₀ =
    { x : ℝ | ∃ m : ℤ, m ∈ Icc (-1 : ℤ) (ℓ₀ : ℤ) ∧ x = Int.fract ((m : ℝ) * α) } := rfl

@[simp] lemma mem_critPts_iff {α : ℝ} {ℓ₀ : ℕ} {x : ℝ} :
    x ∈ critPts α ℓ₀ ↔ ∃ m : ℤ, m ∈ Icc (-1 : ℤ) (ℓ₀ : ℤ) ∧ x = Int.fract ((m : ℝ) * α) := Iff.rfl

lemma zero_mem_critPts (α : ℝ) (ℓ₀ : ℕ) : (0 : ℝ) ∈ critPts α ℓ₀ :=
  ⟨0, ⟨by omega, by omega⟩, by simp⟩

lemma critPts_subset_Ico (α : ℝ) (ℓ₀ : ℕ) : critPts α ℓ₀ ⊆ Ico 0 1 :=
  fun _ ⟨_, _, h⟩ ↦ h ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma critPts_mono {α : ℝ} {m n : ℕ} (hmn : m ≤ n) : critPts α m ⊆ critPts α n :=
  fun _ ⟨k, hk, h⟩ ↦ ⟨k, ⟨hk.1, hk.2.trans (by exact_mod_cast hmn)⟩, h⟩

private lemma irrational_fract {α : ℝ} (hα : Irrational α) : Irrational (Int.fract α) := by
  rw [Int.fract]; exact irrational_sub_intCast_iff.mpr hα

private lemma fract_pos_of_irrational {α : ℝ} (hα : Irrational α) : 0 < Int.fract α :=
  (Int.fract_nonneg α).lt_of_ne' fun h ↦ by
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp h; exact hα.ne_int k hk.symm

private lemma fract_neg_one_mul {α : ℝ} (hα : Irrational α) :
    Int.fract (((-1 : ℤ) : ℝ) * α) = 1 - Int.fract α := by
  have h0 := fract_pos_of_irrational hα; have h1 := Int.fract_lt_one α
  rw [show ((-1 : ℤ) : ℝ) * α = (1 - Int.fract α) + ((-⌊α⌋ - 1 : ℤ) : ℝ) by
      push_cast; rw [Int.fract]; ring,
    Int.fract_add_intCast, Int.fract_eq_self]; exact ⟨by linarith, by linarith⟩

private lemma critPoint_injective {α : ℝ} (hα : Irrational α) :
    Function.Injective (fun m : ℤ ↦ Int.fract ((m : ℝ) * α)) := fun m₁ m₂ h ↦ by
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h; by_contra hne
  have hne' : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hne
  exact (irrational_iff_ne_rational α).mp hα z (m₁ - m₂) hne'
    (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hne') (by push_cast; linarith))

/-- Finite set of critical partition points `critPts α ℓ₀`. -/
noncomputable def critPtsFinset (α : ℝ) (ℓ₀ : ℕ) : Finset ℝ := by
  classical
  exact (Finset.Icc (-1 : ℤ) (ℓ₀ : ℤ)).image fun m : ℤ ↦ Int.fract ((m : ℝ) * α)

private lemma mem_critPtsFinset_iff {α : ℝ} {ℓ₀ : ℕ} {x : ℝ} :
    x ∈ critPtsFinset α ℓ₀ ↔ x ∈ critPts α ℓ₀ := by
  classical
  simp only [critPtsFinset, Finset.mem_image, Finset.mem_Icc, critPts_def, mem_ofPred_eq, mem_Icc]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm⟩, fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm⟩⟩

private lemma card_insert_critPtsFinset {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    (insert (1 : ℝ) (critPtsFinset α ℓ₀)).card = ℓ₀ + 3 := by
  classical
  have h1 : (1 : ℝ) ∉ critPtsFinset α ℓ₀ :=
    fun h ↦ (critPts_subset_Ico α ℓ₀ (mem_critPtsFinset_iff.mp h)).2.ne rfl
  rw [Finset.card_insert_of_notMem h1, critPtsFinset,
    Finset.card_image_of_injective _ (critPoint_injective hα), Int.card_Icc]; omega

/-- Ordered partition endpoints `0 = γ₀ < γ₁ < ... < γ_{ℓ₀+2} = 1` of `[0, 1]`. -/
noncomputable def critEndpoint (α : ℝ) (ℓ₀ : ℕ) (i : Fin (ℓ₀ + 3)) : ℝ := by
  classical
  exact if h : (insert (1 : ℝ) (critPtsFinset α ℓ₀)).card = ℓ₀ + 3 then
    (insert (1 : ℝ) (critPtsFinset α ℓ₀)).orderEmbOfFin h i else 0

lemma strictMono_critEndpoint {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    StrictMono (critEndpoint α ℓ₀) := by
  classical
  have hc := card_insert_critPtsFinset hα ℓ₀; intro i j hij
  simp only [critEndpoint, hc, ↓reduceDIte]
  exact ((insert (1 : ℝ) (critPtsFinset α ℓ₀)).orderEmbOfFin hc).strictMono hij

lemma critEndpoint_mem {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (i : Fin (ℓ₀ + 3)) :
    critEndpoint α ℓ₀ i ∈ insert (1 : ℝ) (critPts α ℓ₀) := by
  classical
  have hc := card_insert_critPtsFinset hα ℓ₀; simp only [critEndpoint, hc, ↓reduceDIte]
  exact (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem _ hc i)).elim
    (fun h ↦ by rw [h]; exact mem_insert _ _)
    fun h ↦ mem_insert_of_mem _ (mem_critPtsFinset_iff.mp h)

lemma range_critEndpoint {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    Set.range (critEndpoint α ℓ₀) = insert (1 : ℝ) (critPts α ℓ₀) := by
  classical
  have hc := card_insert_critPtsFinset hα ℓ₀; ext x
  simp only [Set.mem_range, critEndpoint, hc, ↓reduceDIte]
  rw [← Set.mem_range, Finset.range_orderEmbOfFin]; simp [mem_critPtsFinset_iff]

@[simp] lemma critEndpoint_zero {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    critEndpoint α ℓ₀ 0 = 0 := by
  classical
  have hc := card_insert_critPtsFinset hα ℓ₀; simp only [critEndpoint, hc, ↓reduceDIte]
  change (insert (1 : ℝ) (critPtsFinset α ℓ₀)).orderEmbOfFin hc ⟨0, Nat.succ_pos _⟩ = 0
  rw [Finset.orderEmbOfFin_zero hc (Nat.succ_pos _)]
  exact le_antisymm (Finset.min'_le _ 0 (Finset.mem_insert_of_mem
    (mem_critPtsFinset_iff.mpr (zero_mem_critPts α ℓ₀)))) (Finset.le_min' _ _ _ fun _ hy ↦
      (Finset.mem_insert.mp hy).elim (· ▸ zero_le_one)
        fun hy' ↦ (critPts_subset_Ico α ℓ₀ (mem_critPtsFinset_iff.mp hy')).1)

@[simp] lemma critEndpoint_last {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    critEndpoint α ℓ₀ (Fin.last (ℓ₀ + 2)) = 1 := by
  classical
  have hc := card_insert_critPtsFinset hα ℓ₀; simp only [critEndpoint, hc, ↓reduceDIte]
  rw [show Fin.last (ℓ₀ + 2) = ⟨ℓ₀ + 3 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ from rfl,
    Finset.orderEmbOfFin_last hc (Nat.succ_pos _)]
  exact le_antisymm (Finset.max'_le _ _ _ fun _ hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ le_rfl)
    fun hy' ↦ (critPts_subset_Ico α ℓ₀ (mem_critPtsFinset_iff.mp hy')).2.le)
    (Finset.le_max' _ 1 (Finset.mem_insert_self 1 _))

lemma critEndpoint_nonneg {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (i : Fin (ℓ₀ + 3)) :
    0 ≤ critEndpoint α ℓ₀ i :=
  critEndpoint_zero hα ℓ₀ ▸ (strictMono_critEndpoint hα ℓ₀).monotone (Fin.zero_le i)

lemma critEndpoint_le_one {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (i : Fin (ℓ₀ + 3)) :
    critEndpoint α ℓ₀ i ≤ 1 :=
  critEndpoint_last hα ℓ₀ ▸ (strictMono_critEndpoint hα ℓ₀).monotone (Fin.le_last i)

lemma critEndpoint_lt_one_of_castSucc {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    critEndpoint α ℓ₀ k.castSucc < 1 :=
  critEndpoint_last hα ℓ₀ ▸ strictMono_critEndpoint hα ℓ₀ (Fin.castSucc_lt_last k)

lemma critPts_disjoint_Ioo_critEndpoint {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    ∀ z ∈ critPts α ℓ₀, z ∉ Ioo (critEndpoint α ℓ₀ k.castSucc) (critEndpoint α ℓ₀ k.succ) := by
  intro z hz ⟨h1, h2⟩
  obtain ⟨i, rfl⟩ := (range_critEndpoint hα ℓ₀).symm ▸ Set.mem_insert_of_mem _ hz
  have h1' := Fin.lt_def.mp ((strictMono_critEndpoint hα ℓ₀).lt_iff_lt.mp h1)
  have h2' := Fin.lt_def.mp ((strictMono_critEndpoint hα ℓ₀).lt_iff_lt.mp h2)
  rw [Fin.val_castSucc] at h1'; rw [Fin.val_succ] at h2'; omega

/-- The `k`-th half-open critical subinterval `[γ_k, γ_{k+1}) ⊆ [0, 1)`. -/
@[expose] noncomputable def critInterval (α : ℝ) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) : Set ℝ :=
  Ico (critEndpoint α ℓ₀ k.castSucc) (critEndpoint α ℓ₀ k.succ)

lemma critInterval_def (α : ℝ) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    critInterval α ℓ₀ k = Ico (critEndpoint α ℓ₀ k.castSucc) (critEndpoint α ℓ₀ k.succ) := rfl

lemma measurableSet_critInterval (α : ℝ) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    MeasurableSet (critInterval α ℓ₀ k) := measurableSet_Ico

lemma critInterval_subset_Ico {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    critInterval α ℓ₀ k ⊆ Ico 0 1 := fun _ hx ↦
  ⟨(critEndpoint_nonneg hα ℓ₀ k.castSucc).trans hx.1,
    hx.2.trans_le (critEndpoint_le_one hα ℓ₀ k.succ)⟩

lemma left_mem_critInterval {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    critEndpoint α ℓ₀ k.castSucc ∈ critInterval α ℓ₀ k :=
  ⟨le_rfl, strictMono_critEndpoint hα ℓ₀ k.castSucc_lt_succ⟩

lemma critInterval_nonempty {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    (critInterval α ℓ₀ k).Nonempty := ⟨_, left_mem_critInterval hα ℓ₀ k⟩

@[simp] lemma iUnion_critInterval_eq_Ico {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    (⋃ k : Fin (ℓ₀ + 2), critInterval α ℓ₀ k) = Ico 0 1 := by
  classical
  refine subset_antisymm (iUnion_subset fun k ↦ critInterval_subset_Ico hα ℓ₀ k) fun y hy ↦ ?_
  let S : Finset (Fin (ℓ₀ + 3)) := Finset.univ.filter fun i ↦ critEndpoint α ℓ₀ i ≤ y
  have h0S : (0 : Fin (ℓ₀ + 3)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [critEndpoint_zero hα ℓ₀] using hy.1⟩
  let i := S.max' ⟨0, h0S⟩
  have hi_le : critEndpoint α ℓ₀ i ≤ y := (Finset.mem_filter.mp (S.max'_mem _)).2
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, hk⟩ | hk
  · refine mem_iUnion.mpr ⟨k, hk ▸ hi_le, lt_of_not_ge fun hk1 ↦ ?_⟩
    exact (by rw [hk]; exact Fin.castSucc_lt_succ : i < k.succ).not_ge
      (S.le_max' k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩))
  · rw [hk, critEndpoint_last hα ℓ₀] at hi_le; exact False.elim (by linarith [hy.2])

lemma pairwiseDisjoint_critInterval {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    (univ : Set (Fin (ℓ₀ + 2))).PairwiseDisjoint (critInterval α ℓ₀) := fun i _ j _ hij ↦ by
  rw [Function.onFun, disjoint_iff_inf_le]; intro _ ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hij with h | h <;> exact False.elim (by
    linarith [h1.1, h1.2, h2.1, h2.2,
      (strictMono_critEndpoint hα ℓ₀).monotone (Fin.succ_le_castSucc_iff.mpr h)])

lemma critInterval_eq_of_mem {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ} {i j : Fin (ℓ₀ + 2)}
    {y : ℝ} (hi : y ∈ critInterval α ℓ₀ i) (hj : y ∈ critInterval α ℓ₀ j) : i = j :=
  by_contra fun hij ↦
    disjoint_left.mp (pairwiseDisjoint_critInterval hα ℓ₀ (mem_univ i) (mem_univ j) hij) hi hj

private lemma exists_critInterval_eq_Ico {α : ℝ} (hα : Irrational α) (n : ℕ) {u v : ℝ}
    (huv : u < v) (hu : u ∈ insert (1 : ℝ) (critPts α n))
    (hv : v ∈ insert (1 : ℝ) (critPts α n)) (hv1 : v ≤ 1)
    (hno : ∀ z ∈ critPts α n, z ∉ Ioo u v) :
    ∃ k : Fin (n + 2), Ico u v = critInterval α n k ∧ critEndpoint α n k.castSucc = u := by
  rw [← range_critEndpoint hα n] at hu hv; obtain ⟨i₀, rfl⟩ := hu; obtain ⟨i₁, rfl⟩ := hv
  have hi_lt : i₀ < i₁ := (strictMono_critEndpoint hα n).lt_iff_lt.mp huv
  rcases Fin.eq_castSucc_or_eq_last i₀ with ⟨k, rfl⟩ | rfl
  · refine ⟨k, ?_, rfl⟩
    rw [critInterval_def, le_antisymm (not_lt.mp fun hgt ↦ hno _
      ((critEndpoint_mem hα n k.succ).resolve_left
        (lt_of_lt_of_le (strictMono_critEndpoint hα n hgt) hv1).ne)
      ⟨strictMono_critEndpoint hα n k.castSucc_lt_succ, strictMono_critEndpoint hα n hgt⟩)
      (Fin.castSucc_lt_iff_succ_le.mp hi_lt)]
  · exact False.elim ((hi_lt.trans_le (Fin.le_last i₁)).ne rfl)

lemma critInterval_subset_left_or_right {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    critInterval α ℓ₀ k ⊆ Ico 0 (1 - Int.fract α) ∨
      critInterval α ℓ₀ k ⊆ Ico (1 - Int.fract α) 1 := by
  have h1β : 1 - Int.fract α ∈ critPts α ℓ₀ :=
    ⟨-1, ⟨le_rfl, by omega⟩, (fract_neg_one_mul hα).symm⟩
  rcases le_or_gt (critEndpoint α ℓ₀ k.succ) (1 - Int.fract α) with hle | hgt
  · exact Or.inl fun _ hy ↦ ⟨(critEndpoint_nonneg hα ℓ₀ k.castSucc).trans hy.1, hy.2.trans_le hle⟩
  · have hge := le_of_not_gt fun hlt ↦ critPts_disjoint_Ioo_critEndpoint hα ℓ₀ k _ h1β ⟨hlt, hgt⟩
    exact Or.inr fun _ hy ↦ ⟨hge.trans hy.1, hy.2.trans_le (critEndpoint_le_one hα ℓ₀ k.succ)⟩

private lemma fract_add_eq_twoIntervalStep {α y : ℝ} (hy : y ∈ Ico 0 1) :
    Int.fract (y + α) = twoIntervalStep 1 (Int.fract α) y := by
  rw [show y + α = y + Int.fract α + (⌊α⌋ : ℤ) by rw [Int.fract]; ring, Int.fract_add_intCast]
  by_cases hlt : y < 1 - Int.fract α
  · rw [twoIntervalStep_of_lt hlt, Int.fract_eq_self]
    exact ⟨add_nonneg hy.1 (Int.fract_nonneg α), by linarith⟩
  · push Not at hlt; rw [twoIntervalStep_of_le hlt]
    conv_lhs => rw [show y + Int.fract α = (y + Int.fract α - 1) + ((1 : ℤ) : ℝ) by
      push_cast; ring, Int.fract_add_intCast]
    rw [Int.fract_eq_self]; exact ⟨by linarith, by linarith [hy.2, Int.fract_lt_one α]⟩

lemma fract_add_eq_of_mem_critInterval {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) (k : Fin (ℓ₀ + 2)) :
    ∃ δ : ℝ, ∀ y ∈ critInterval α ℓ₀ k, Int.fract (y + α) = y + δ := by
  rcases critInterval_subset_left_or_right hα ℓ₀ k with hL | hR
  · exact ⟨Int.fract α, fun y hy ↦ by
      rw [fract_add_eq_twoIntervalStep (critInterval_subset_Ico hα ℓ₀ k hy),
        twoIntervalStep_of_lt (hL hy).2]⟩
  · exact ⟨Int.fract α - 1, fun y hy ↦ by
      rw [fract_add_eq_twoIntervalStep (critInterval_subset_Ico hα ℓ₀ k hy),
        twoIntervalStep_of_le (hR hy).1]; ring⟩

/-- Index `k : Fin (ℓ₀ + 2)` of the critical subinterval containing `y ∈ [0, 1)` (`0` outside). -/
noncomputable def critIndex (α : ℝ) (ℓ₀ : ℕ) (y : ℝ) : Fin (ℓ₀ + 2) := by
  classical
  exact if h : ∃ k : Fin (ℓ₀ + 2), y ∈ critInterval α ℓ₀ k then h.choose else 0

lemma critIndex_spec {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    y ∈ critInterval α ℓ₀ (critIndex α ℓ₀ y) := by
  classical
  have hex : ∃ k : Fin (ℓ₀ + 2), y ∈ critInterval α ℓ₀ k :=
    mem_iUnion.mp ((iUnion_critInterval_eq_Ico hα ℓ₀).symm ▸ hy)
  simp only [critIndex, hex, ↓reduceDIte]; exact hex.choose_spec

lemma critIndex_eq_of_mem {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ} {k : Fin (ℓ₀ + 2)} {y : ℝ}
    (hy : y ∈ critInterval α ℓ₀ k) : critIndex α ℓ₀ y = k :=
  critInterval_eq_of_mem hα (critIndex_spec hα ℓ₀ (critInterval_subset_Ico hα ℓ₀ k hy)) hy

lemma measurable_critIndex {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) : Measurable (critIndex α ℓ₀) := by
  classical
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.to_countable fun k _ ↦ ?_
  have hout {y : ℝ} (hy : y ∉ Ico 0 1) : critIndex α ℓ₀ y = 0 := by
    have hn : ¬ ∃ i, y ∈ critInterval α ℓ₀ i :=
      fun ⟨i, hi⟩ ↦ hy (critInterval_subset_Ico hα ℓ₀ i hi)
    simp only [critIndex, hn, ↓reduceDIte]
  have hmem {y : ℝ} (hy : y ∈ Ico 0 1) : critIndex α ℓ₀ y = k ↔ y ∈ critInterval α ℓ₀ k :=
    ⟨fun h ↦ h ▸ critIndex_spec hα ℓ₀ hy, critIndex_eq_of_mem hα⟩
  by_cases hk0 : k = 0
  · subst hk0
    convert (measurableSet_critInterval α ℓ₀ 0).union
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1)).compl using 1
    ext y; by_cases hy : y ∈ Ico 0 1 <;> simp [hy, hmem, hout]
  · convert measurableSet_critInterval α ℓ₀ k using 1
    ext y; by_cases hy : y ∈ Ico 0 1
    · exact hmem hy
    · exact ⟨fun h ↦ absurd (h.symm.trans (hout hy)) hk0,
        fun h ↦ absurd (critInterval_subset_Ico hα ℓ₀ k h) hy⟩

end CriticalPartition

section CoboundaryReduction

/-- A cocycle `τ : ℝ → Equiv.Perm Sq` is piecewise constant on the level-`m` critical
subintervals `[γ_k, γ_{k+1})` (`k : Fin (m + 2)`). -/
@[expose] def IsPiecewiseConstOnCrit {Sq : Type*} (α : ℝ) (m : ℕ) (τ : ℝ → Equiv.Perm Sq) : Prop :=
  ∀ k : Fin (m + 2), ∀ y ∈ critInterval α m k, τ y = τ (critEndpoint α m k.castSucc)

private lemma twoIntervalStep_eq_ite (β y : ℝ) :
    twoIntervalStep 1 β y = if y < 1 - β then y + β else y + β - 1 := by
  split_ifs with h <;> [exact twoIntervalStep_of_lt h; exact twoIntervalStep_of_le (not_lt.mp h)]

private lemma twoIntervalPerm_eq_ite {Sq : Type*} (β : ℝ) (g₀ g₁ : Equiv.Perm Sq) (y : ℝ) :
    twoIntervalPerm 1 β g₀ g₁ y = if y < 1 - β then g₀ else g₁ := by
  split_ifs with h <;>
    [exact twoIntervalPerm_of_lt _ _ h; exact twoIntervalPerm_of_le _ _ (not_lt.mp h)]

private lemma measurableSet_piecewise_lt {α : Type*} {x : ℝ} (h1 h2 c : α) :
    MeasurableSet { y : ℝ | (if y < x then h1 else h2) = c } := by
  by_cases hA : h1 = c <;> by_cases hB : h2 = c
  · simp [hA, hB]
  · exact (show { y : ℝ | (if y < x then h1 else h2) = c } = Iio x by
      ext y; simp only [Set.mem_ofPred_eq, mem_Iio]; split_ifs with hy
      · exact ⟨fun _ ↦ hy, fun _ ↦ hA⟩
      · exact ⟨fun h ↦ absurd h hB, fun h ↦ absurd h hy⟩) ▸ measurableSet_Iio
  · exact (show { y : ℝ | (if y < x then h1 else h2) = c } = Ici x by
      ext y; simp only [Set.mem_ofPred_eq, mem_Ici]; split_ifs with hy
      · exact ⟨fun h ↦ absurd h hA, fun h ↦ absurd h (not_le.mpr hy)⟩
      · exact ⟨fun _ ↦ not_lt.mp hy, fun _ ↦ hB⟩) ▸ measurableSet_Ici
  · exact (show { y : ℝ | (if y < x then h1 else h2) = c } = ∅ by
      ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      split_ifs; exacts [hA, hB]) ▸ MeasurableSet.empty

private lemma gauge_step_elim {Sq : Type*} {α : ℝ} (hα : Irrational α) (m : ℕ)
    {τ : ℝ → Equiv.Perm Sq} (hτ : IsPiecewiseConstOnCrit α (m + 1) τ) :
    ∃ Φ : ℝ → Equiv.Perm Sq, (∀ g, MeasurableSet { y : ℝ | Φ y = g }) ∧
      (∀ n, m + 1 ≤ n → IsPiecewiseConstOnCrit α n Φ) ∧ IsPiecewiseConstOnCrit α m
        (fun y ↦ Φ (twoIntervalStep 1 (Int.fract α) y) * τ y * (Φ y)⁻¹) := by
  classical
  let x : ℝ := Int.fract (((m + 1 : ℕ) : ℝ) * α)
  have hx_mem : x ∈ critPts α (m + 1) := ⟨m + 1, ⟨by omega, by exact_mod_cast le_rfl⟩, by simp [x]⟩
  have hx_pos : 0 < x := (Int.fract_nonneg _).lt_of_ne' fun h ↦ by
    have := @critPoint_injective α hα (m + 1 : ℕ) 0 (by simpa [x] using h); omega
  have hx_lt : x < 1 := Int.fract_lt_one _
  have hx_not : x ∉ critPts α m := fun ⟨j, ⟨_, hj2⟩, hjeq⟩ ↦ by
    have := @critPoint_injective α hα (m + 1 : ℕ) j (by simpa [x] using hjeq); omega
  let k₀ : Fin (m + 2) := critIndex α m x; have hxk₀ := critIndex_spec hα m ⟨hx_pos.le, hx_lt⟩
  let a₀ := critEndpoint α m k₀.castSucc; let b₀ := critEndpoint α m k₀.succ
  have ha₀x : a₀ < x := lt_of_le_of_ne hxk₀.1 fun h ↦ (critEndpoint_mem hα m k₀.castSucc).elim
    (critEndpoint_lt_one_of_castSucc hα m k₀).ne fun hm ↦ hx_not (h ▸ hm)
  let Φ : ℝ → Equiv.Perm Sq := fun y ↦ if y < x then (τ x)⁻¹ * τ a₀ else 1
  refine ⟨Φ, fun g ↦ measurableSet_piecewise_lt ((τ x)⁻¹ * τ a₀) 1 g, fun n hn k y hy ↦ ?_,
    fun k y hy ↦ ?_⟩
  · have hnot := critPts_disjoint_Ioo_critEndpoint hα n k x (critPts_mono hn hx_mem)
    dsimp only [Φ]; simp only [show y < x ↔ critEndpoint α n k.castSucc < x from
      (lt_or_ge (critEndpoint α n k.castSucc) x).elim
        (fun h1 ↦ iff_of_true (hy.2.trans_le (le_of_not_gt fun h2 ↦ hnot ⟨h1, h2⟩)) h1)
        (fun h1 ↦ iff_of_false (not_lt.mpr (h1.trans hy.1)) (not_lt.mpr h1))]
  · let a := critEndpoint α m k.castSucc; let b := critEndpoint α m k.succ
    have hab : a < b := strictMono_critEndpoint hα m k.castSucc_lt_succ
    have hup (i : Fin (m + 3)) : critEndpoint α m i ∈ insert (1 : ℝ) (critPts α (m + 1)) :=
      (critEndpoint_mem hα m i).elim (· ▸ mem_insert _ _)
        fun hm ↦ mem_insert_of_mem _ (critPts_mono (Nat.le_succ m) hm)
    have hb1 : b ≤ 1 := critEndpoint_le_one hα m k.succ
    have hshift (s₀ : ℝ) (hs₀ : Int.fract s₀ = Int.fract (x - Int.fract α)) : y < s₀ ↔ a < s₀ := by
      have hnot : s₀ ∉ Ioo a b := fun hc ↦ critPts_disjoint_Ioo_critEndpoint hα m k s₀ (by
        rw [← Int.fract_eq_self.mpr ⟨(critEndpoint_nonneg hα m _).trans hc.1.le, hc.2.trans_le hb1⟩,
          hs₀, show x - Int.fract α = ((m : ℤ) : ℝ) * α + (-⌊((m + 1 : ℕ) : ℝ) * α⌋ + ⌊α⌋ : ℤ) by
            dsimp [x]; push_cast; rw [Int.fract, Int.fract]; ring, Int.fract_add_intCast]
        exact ⟨m, ⟨by omega, le_rfl⟩, rfl⟩) hc
      exact (le_or_gt s₀ a).elim (fun _ ↦ iff_of_false (by linarith [hy.1]) (by linarith)) fun hgt ↦
        iff_of_true (by linarith [hy.2, le_of_not_gt fun hlt ↦ hnot ⟨hgt, hlt⟩]) (by linarith)
    have hstep_const :
        Φ (twoIntervalStep 1 (Int.fract α) y) = Φ (twoIntervalStep 1 (Int.fract α) a) := by
      dsimp only [Φ]; rcases critInterval_subset_left_or_right hα m k with hL | hR
      · rw [twoIntervalStep_of_lt (hL (left_mem_critInterval hα m k)).2,
          twoIntervalStep_of_lt (hL hy).2]
        simp only [a, show y + Int.fract α < x ↔ a + Int.fract α < x from by
          simpa only [lt_sub_iff_add_lt] using hshift (x - Int.fract α) rfl]
      · rw [twoIntervalStep_of_le (hR (left_mem_critInterval hα m k)).1,
          twoIntervalStep_of_le (hR hy).1]
        have hc := hshift (x + 1 - Int.fract α) (by rw [show x + 1 - Int.fract α =
          (x - Int.fract α) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast])
        simp only [a, show y + Int.fract α - 1 < x ↔ a + Int.fract α - 1 < x from
          ⟨fun h ↦ by linarith [hc.mp (by linarith)], fun h ↦ by linarith [hc.mpr (by linarith)]⟩]
    have hsub_avoid (u' v' : ℝ) (hu' : a ≤ u') (hv' : v' ≤ b) (hnx : x ∉ Ioo u' v') :
        ∀ z ∈ critPts α (m + 1), z ∉ Ioo u' v' := fun z hz ⟨hz1, hz2⟩ ↦ by
      rcases mem_critPts_iff.mp hz with ⟨j, ⟨hj1, hj2⟩, rfl⟩
      by_cases hjm : j = ((m + 1 : ℕ) : ℤ)
      · subst hjm; exact hnx (by dsimp [x]; push_cast at hz1 hz2 ⊢; exact ⟨hz1, hz2⟩)
      · exact critPts_disjoint_Ioo_critEndpoint hα m k _
          ⟨j, ⟨hj1, by push_cast at hj2 hjm; omega⟩, rfl⟩ ⟨hu'.trans_lt hz1, hz2.trans_le hv'⟩
    have hright_const : τ y * (Φ y)⁻¹ = τ a * (Φ a)⁻¹ := by
      by_cases hx_in : x ∈ Ioo a b
      · obtain rfl := critInterval_eq_of_mem hα (Ioo_subset_Ico_self hx_in) hxk₀
        obtain ⟨j₁, hj₁, hj₁a⟩ := exists_critInterval_eq_Ico hα (m + 1) ha₀x (hup k₀.castSucc)
          (mem_insert_of_mem _ hx_mem) hx_lt.le (hsub_avoid a₀ x le_rfl hxk₀.2.le (·.2.false))
        obtain ⟨j₂, hj₂, hj₂x⟩ := exists_critInterval_eq_Ico hα (m + 1) hxk₀.2
          (mem_insert_of_mem _ hx_mem) (hup k₀.succ) hb1
          (hsub_avoid x b₀ ha₀x.le le_rfl (·.1.false))
        change τ y * (Φ y)⁻¹ = τ a₀ * (Φ a₀)⁻¹
        rw [show τ a₀ * (Φ a₀)⁻¹ = τ x by simp only [Φ, ha₀x, ↓reduceIte]; group]
        rcases lt_or_ge y x with hyx | hxy
        · rw [hτ j₁ y (hj₁ ▸ ⟨hy.1, hyx⟩), hj₁a]; simp only [Φ, hyx, ↓reduceIte]; group
        · rw [hτ j₂ y (hj₂ ▸ ⟨hxy, hy.2⟩), hj₂x]; simp only [Φ, not_lt.mpr hxy, ↓reduceIte]; simp
      · obtain ⟨j, hj, hja⟩ := exists_critInterval_eq_Ico hα (m + 1) hab (hup k.castSucc)
          (hup k.succ) hb1 (hsub_avoid a b le_rfl le_rfl hx_in)
        rw [hτ j y (hj ▸ hy), hja, show Φ y = Φ a by
          dsimp only [Φ]; simp only [show y < x ↔ a < x from (lt_or_ge a x).elim
            (fun hax ↦ iff_of_true (hy.2.trans_le (le_of_not_gt fun hxb ↦ hx_in ⟨hax, hxb⟩)) hax)
            (fun hxa ↦ iff_of_false (not_lt.mpr (hxa.trans hy.1)) (not_lt.mpr hxa))]]
    dsimp only; rw [mul_assoc, hright_const, ← mul_assoc, hstep_const, mul_assoc]

private lemma gauge_reduction {Sq : Type*} [Finite Sq] {α : ℝ} (hα : Irrational α) (ℓ₀ : ℕ) :
    ∀ (m : ℕ), m ≤ ℓ₀ → ∀ (τ : ℝ → Equiv.Perm Sq), IsPiecewiseConstOnCrit α m τ →
      ∃ (Ψ : ℝ → Equiv.Perm Sq) (g₀ g₁ : Equiv.Perm Sq),
        (∀ g, MeasurableSet { y : ℝ | Ψ y = g }) ∧ IsPiecewiseConstOnCrit α ℓ₀ Ψ ∧
        ∀ y ∈ Ico 0 1, Ψ (twoIntervalStep 1 (Int.fract α) y) * τ y * (Ψ y)⁻¹ =
            twoIntervalPerm 1 (Int.fract α) g₀ g₁ y := by
  intro m; induction m with
  | zero =>
    intro _ τ hτ
    refine ⟨fun _ ↦ 1, τ 0, τ (1 - Int.fract α),
      fun g ↦ by by_cases hg : (1 : Equiv.Perm Sq) = g <;> simp [hg],
      fun _ _ _ ↦ rfl, fun y hy ↦ ?_⟩
    simp only [inv_one, one_mul, mul_one]
    let k := critIndex α 0 y; have hyk := critIndex_spec hα 0 hy
    obtain ⟨j, ⟨hj1, hj2⟩, haj⟩ := mem_critPts_iff.mp
      ((critEndpoint_mem hα 0 k.castSucc).resolve_left (critEndpoint_lt_one_of_castSucc hα 0 k).ne)
    have ha_eq : critEndpoint α 0 k.castSucc = 0 ∨
        critEndpoint α 0 k.castSucc = 1 - Int.fract α := by
      rcases (by omega : j = -1 ∨ j = 0) with rfl | rfl
      exacts [Or.inr (haj.trans (fract_neg_one_mul hα)), by simp [haj]]
    rcases critInterval_subset_left_or_right hα 0 k with hL | hR <;> rcases ha_eq with ha0 | ha1
    · rw [twoIntervalPerm_of_lt _ _ (hL hyk).2, hτ k y hyk, ha0]
    · exact False.elim (by linarith [(hL (left_mem_critInterval hα 0 k)).2, ha1])
    · exact False.elim
        (by linarith [(hR (left_mem_critInterval hα 0 k)).1, ha0, Int.fract_lt_one α])
    · rw [twoIntervalPerm_of_le _ _ (hR hyk).1, hτ k y hyk, ha1]
  | succ m ih =>
    intro hm τ hτ
    obtain ⟨Φ, hΦm, hΦp, hτ'⟩ := gauge_step_elim hα m hτ
    obtain ⟨Ψ', g₀, g₁, hΨ'm, hΨ'p, heq⟩ := ih (Nat.le_of_succ_le hm) _ hτ'
    refine ⟨fun y ↦ Ψ' y * Φ y, g₀, g₁, fun g ↦ ?_,
      fun k y hy ↦ by dsimp only; rw [hΨ'p k y hy, hΦp ℓ₀ hm k y hy],
      fun y hy ↦ by dsimp only; rw [← heq y hy]; group⟩
    classical
    exact (show { y : ℝ | Ψ' y * Φ y = g } =
        ⋃ h : Equiv.Perm Sq, { y : ℝ | Ψ' y = g * h⁻¹ } ∩ { y : ℝ | Φ y = h } by
      ext y; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun hy ↦ ⟨Φ y, by rw [← hy]; group, rfl⟩,
        fun ⟨h, h1, h2⟩ ↦ by rw [h1, h2]; group⟩) ▸
      MeasurableSet.iUnion fun h ↦ (hΨ'm _).inter (hΦm _)

end CoboundaryReduction

section SheetIETAndGraphs

/-- Lifted critical subinterval `{v.1} × critInterval α ℓ₀ v.2` in `Sq × ℝ`. -/
@[expose] noncomputable def liftedCritInterval (Sq : Type*) (α : ℝ) (ℓ₀ : ℕ)
    (v : Sq × Fin (ℓ₀ + 2)) : Set (Sq × ℝ) := ({v.1} : Set Sq) ×ˢ critInterval α ℓ₀ v.2

lemma liftedCritInterval_def (Sq : Type*) (α : ℝ) (ℓ₀ : ℕ) (v : Sq × Fin (ℓ₀ + 2)) :
    liftedCritInterval Sq α ℓ₀ v = ({v.1} : Set Sq) ×ˢ critInterval α ℓ₀ v.2 := rfl

/-- Flat critical subinterval `[c + γ_k, c + γ_{k+1})` in `[0, s)`. -/
@[expose] noncomputable def flatCritInterval (α : ℝ) (ℓ₀ : ℕ) (v : ℕ × Fin (ℓ₀ + 2)) : Set ℝ :=
  Ico ((v.1 : ℝ) + critEndpoint α ℓ₀ v.2.castSucc) ((v.1 : ℝ) + critEndpoint α ℓ₀ v.2.succ)

lemma flatCritInterval_def (α : ℝ) (ℓ₀ : ℕ) (v : ℕ × Fin (ℓ₀ + 2)) : flatCritInterval α ℓ₀ v =
    Ico ((v.1 : ℝ) + critEndpoint α ℓ₀ v.2.castSucc) ((v.1 : ℝ) + critEndpoint α ℓ₀ v.2.succ) := rfl

/-- Multi-sheet interval exchange transformation `T_α` on `Sq × ℝ`. -/
@[expose] noncomputable def sheetIET {Sq : Type*} (α : ℝ) (ℓ₀ : ℕ)
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq) (p : Sq × ℝ) : Sq × ℝ :=
  (σ (critIndex α ℓ₀ p.2) p.1, Int.fract (p.2 + α))

lemma sheetIET_def {Sq : Type*} (α : ℝ) (ℓ₀ : ℕ) (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq)
    (p : Sq × ℝ) : sheetIET α ℓ₀ σ p = (σ (critIndex α ℓ₀ p.2) p.1, Int.fract (p.2 + α)) := rfl

/-- Domain-restricted multi-sheet interval exchange `T_α : Sq × [0, 1) → Sq × [0, 1)`. -/
@[expose] noncomputable def sheetIETDom {Sq : Type*} (α : ℝ) (ℓ₀ : ℕ)
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq) (p : Sq × Ico (0 : ℝ) 1) : Sq × Ico (0 : ℝ) 1 :=
  (σ (critIndex α ℓ₀ p.2.1) p.1, ⟨Int.fract (p.2.1 + α), Int.fract_nonneg _, Int.fract_lt_one _⟩)

lemma sheetIETDom_def {Sq : Type*} (α : ℝ) (ℓ₀ : ℕ) (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq)
    (p : Sq × Ico (0 : ℝ) 1) : sheetIETDom α ℓ₀ σ p = (σ (critIndex α ℓ₀ p.2.1) p.1,
      ⟨Int.fract (p.2.1 + α), Int.fract_nonneg _, Int.fract_lt_one _⟩) := rfl

/-- Ambient Lebesgue product measure `Measure.count × volume|_{[0, 1)}` on `Sq × ℝ`. -/
@[expose] noncomputable def sheetMeasure (Sq : Type*) [MeasurableSpace Sq] : Measure (Sq × ℝ) :=
  Measure.count.prod (volume.restrict (Ico 0 1))

/-- Normalized uniform probability measure on `Sq × ℝ` supported on `Sq × [0, 1)`. -/
@[expose] noncomputable def sheetProbMeasure (Sq : Type*) [MeasurableSpace Sq] :
    Measure (Sq × ℝ) := ((Nat.card Sq : ℝ≥0∞)⁻¹) • sheetMeasure Sq

/-- Domain Lebesgue product measure `Measure.count × volume|_{[0, 1)}` on `Sq × [0, 1)`. -/
@[expose] noncomputable def sheetDomMeasure (Sq : Type*) [MeasurableSpace Sq] :
    Measure (Sq × Ico (0 : ℝ) 1) := Measure.count.prod (volume.comap Subtype.val)

/-- Normalized uniform probability measure on `Sq × [0, 1)`. -/
@[expose] noncomputable def sheetDomProbMeasure (Sq : Type*) [MeasurableSpace Sq] :
    Measure (Sq × Ico (0 : ℝ) 1) := ((Nat.card Sq : ℝ≥0∞)⁻¹) • sheetDomMeasure Sq

/-- Undirected overlapping graph on the `|Sq| * (ℓ₀ + 2)` lifted critical subintervals. -/
@[expose] noncomputable def sheetOverlappingGraph {Sq : Type*} (α : ℝ) (ℓ₀ : ℕ)
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq) : SimpleGraph (Sq × Fin (ℓ₀ + 2)) where
  Adj u v := u ≠ v ∧
    ((∃ y ∈ critInterval α ℓ₀ u.2, σ u.2 u.1 = v.1 ∧ Int.fract (y + α) ∈ critInterval α ℓ₀ v.2) ∨
     (∃ y ∈ critInterval α ℓ₀ v.2, σ v.2 v.1 = u.1 ∧ Int.fract (y + α) ∈ critInterval α ℓ₀ u.2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma sheetOverlappingGraph_adj_iff_exists_hit {Sq : Type*} {α : ℝ} (hα : Irrational α)
    {ℓ₀ : ℕ} {σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq} {u v : Sq × Fin (ℓ₀ + 2)} :
    (sheetOverlappingGraph α ℓ₀ σ).Adj u v ↔ u ≠ v ∧
      ((∃ p ∈ liftedCritInterval Sq α ℓ₀ u, sheetIET α ℓ₀ σ p ∈ liftedCritInterval Sq α ℓ₀ v) ∨
       (∃ p ∈ liftedCritInterval Sq α ℓ₀ v, sheetIET α ℓ₀ σ p ∈ liftedCritInterval Sq α ℓ₀ u)) := by
  have h1 (a b : Sq × Fin (ℓ₀ + 2)) :
      (∃ y ∈ critInterval α ℓ₀ a.2, σ a.2 a.1 = b.1 ∧ Int.fract (y + α) ∈ critInterval α ℓ₀ b.2) ↔
      (∃ p ∈ liftedCritInterval Sq α ℓ₀ a, sheetIET α ℓ₀ σ p ∈ liftedCritInterval Sq α ℓ₀ b) :=
    ⟨fun ⟨y, hy, hc, hy'⟩ ↦ ⟨(a.1, y), ⟨rfl, hy⟩, by
      simp [sheetIET_def, liftedCritInterval_def, critIndex_eq_of_mem hα hy, hc, hy']⟩,
     fun ⟨⟨c, y⟩, ⟨hc, hy⟩, hm⟩ ↦ by
      simp only [liftedCritInterval_def, mem_prod, mem_singleton_iff] at hc hm; subst hc
      rw [sheetIET_def, critIndex_eq_of_mem hα hy] at hm; exact ⟨y, hy, hm.1, hm.2⟩⟩
  simp only [sheetOverlappingGraph, h1 u v, h1 v u]

lemma sheetOverlappingGraph_adj_iff_volume_pos {Sq : Type*} {α : ℝ} (hα : Irrational α)
    {ℓ₀ : ℕ} {σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq} {u v : Sq × Fin (ℓ₀ + 2)} :
    (sheetOverlappingGraph α ℓ₀ σ).Adj u v ↔
      u ≠ v ∧ ((σ u.2 u.1 = v.1 ∧ 0 < volume (critInterval α ℓ₀ u.2 ∩
          (fun y ↦ Int.fract (y + α)) ⁻¹' critInterval α ℓ₀ v.2)) ∨
        (σ v.2 v.1 = u.1 ∧ 0 < volume (critInterval α ℓ₀ v.2 ∩
          (fun y ↦ Int.fract (y + α)) ⁻¹' critInterval α ℓ₀ u.2))) := by
  have haux (a b : Fin (ℓ₀ + 2)) :
      (∃ y ∈ critInterval α ℓ₀ a, Int.fract (y + α) ∈ critInterval α ℓ₀ b) ↔ 0 < volume
        (critInterval α ℓ₀ a ∩ (fun y ↦ Int.fract (y + α)) ⁻¹' critInterval α ℓ₀ b) := by
    obtain ⟨δ, hδ⟩ := fract_add_eq_of_mem_critInterval hα ℓ₀ a
    have hS : critInterval α ℓ₀ a ∩ (fun y ↦ Int.fract (y + α)) ⁻¹' critInterval α ℓ₀ b =
        critInterval α ℓ₀ a ∩
          Ico (critEndpoint α ℓ₀ b.castSucc - δ) (critEndpoint α ℓ₀ b.succ - δ) := by
      ext y; simp only [mem_inter_iff, mem_preimage, critInterval_def, mem_Ico]
      exact and_congr_right fun hy ↦ by rw [hδ y hy]; exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hS, critInterval_def, Ico_inter_Ico, Real.volume_Ico, ENNReal.ofReal_pos, sub_pos,
      ← Set.nonempty_Ico, ← Ico_inter_Ico, ← critInterval_def, ← hS]; rfl
  have hdir (a b : Sq × Fin (ℓ₀ + 2)) :
      (∃ y ∈ critInterval α ℓ₀ a.2, σ a.2 a.1 = b.1 ∧ Int.fract (y + α) ∈ critInterval α ℓ₀ b.2) ↔
      (σ a.2 a.1 = b.1 ∧ 0 < volume (critInterval α ℓ₀ a.2 ∩
        (fun y ↦ Int.fract (y + α)) ⁻¹' critInterval α ℓ₀ b.2)) := by
    rw [← haux a.2 b.2]
    exact ⟨fun ⟨y, hy, hc, hy'⟩ ↦ ⟨hc, y, hy, hy'⟩, fun ⟨hc, y, hy, hy'⟩ ↦ ⟨y, hy, hc, hy'⟩⟩
  simp only [sheetOverlappingGraph, hdir u v, hdir v u]

private lemma pretransitive_of_connected {Sq : Type*} {α : ℝ} (hα : Irrational α)
    {ℓ₀ : ℕ} {σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq} (hconn : (sheetOverlappingGraph α ℓ₀ σ).Connected)
    {Ψ : ℝ → Equiv.Perm Sq} {g₀ g₁ : Equiv.Perm Sq} (hΨp : IsPiecewiseConstOnCrit α ℓ₀ Ψ)
    (hconj : ∀ y ∈ Ico 0 1, Ψ (twoIntervalStep 1 (Int.fract α) y) * σ (critIndex α ℓ₀ y) *
      (Ψ y)⁻¹ = twoIntervalPerm 1 (Int.fract α) g₀ g₁ y) :
    MulAction.IsPretransitive (Subgroup.closure {g₀, g₁}) Sq := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  let S : Set Sq := { c : Sq | ∃ g ∈ Subgroup.closure {g₀, g₁}, g c₁ = c }
  let V : Set (Sq × Fin (ℓ₀ + 2)) := { v | Ψ (critEndpoint α ℓ₀ v.2.castSucc) v.1 ∈ S }
  have hStep (u v : Sq × Fin (ℓ₀ + 2)) :
      (∃ y ∈ critInterval α ℓ₀ u.2, σ u.2 u.1 = v.1 ∧ Int.fract (y + α) ∈ critInterval α ℓ₀ v.2) →
      (u ∈ V ↔ v ∈ V) := by
    rintro ⟨y, hy, hσ, hy'⟩
    have hy01 := critInterval_subset_Ico hα ℓ₀ u.2 hy; have hconj_y := hconj y hy01
    rw [critIndex_eq_of_mem hα hy, ← fract_add_eq_twoIntervalStep hy01] at hconj_y
    have hΨv : Ψ (critEndpoint α ℓ₀ v.2.castSucc) v.1 =
        (twoIntervalPerm 1 (Int.fract α) g₀ g₁ y) (Ψ (critEndpoint α ℓ₀ u.2.castSucc) u.1) := by
      rw [← hσ, ← hΨp v.2 _ hy', ← hΨp u.2 y hy, ← hconj_y]; simp [Equiv.Perm.mul_apply]
    have hperm : twoIntervalPerm 1 (Int.fract α) g₀ g₁ y ∈ Subgroup.closure {g₀, g₁} := by
      by_cases hlt : y < 1 - Int.fract α
      · rw [twoIntervalPerm_of_lt _ _ hlt]; exact Subgroup.subset_closure (by simp)
      · rw [twoIntervalPerm_of_le _ _ (not_lt.mp hlt)]; exact Subgroup.subset_closure (by simp)
    simp only [V, Set.mem_ofPred_eq, hΨv, S]
    exact ⟨fun ⟨g, hg, hgc⟩ ↦ ⟨_ * g, Subgroup.mul_mem _ hperm hg, by simp [hgc]⟩,
      fun ⟨g, hg, hgc⟩ ↦ ⟨_⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ hperm) hg,
        by simp [Equiv.Perm.mul_apply, hgc]⟩⟩
  have hwalk {a b : Sq × Fin (ℓ₀ + 2)} (w : (sheetOverlappingGraph α ℓ₀ σ).Walk a b)
      (ha : a ∈ V) : b ∈ V := by
    induction w with
    | nil => exact ha
    | cons h _ ih => exact ih ((h.2.elim (hStep _ _) fun h' ↦ (hStep _ _ h').symm).mp ha)
  have h0 (c : Sq) : ((Ψ 0)⁻¹ c, (0 : Fin (ℓ₀ + 2))) ∈ V ↔ c ∈ S := by
    simp [V, Fin.castSucc_zero, critEndpoint_zero hα ℓ₀]
  obtain ⟨w⟩ := hconn ((Ψ 0)⁻¹ c₁, 0) ((Ψ 0)⁻¹ c₂, 0)
  obtain ⟨g, hg, hgc⟩ := (h0 c₂).mp (hwalk w ((h0 c₁).mpr ⟨1, Subgroup.one_mem _, rfl⟩))
  exact ⟨⟨g, hg⟩, hgc⟩

end SheetIETAndGraphs

section SkewErgodicityAndUniqueErgodicity

private def setMeasEquiv {s t : Set ℝ} (h : s = t) : s ≃ᵐ t where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun x := ⟨x.1, h.symm ▸ x.2⟩; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

private lemma measurePreserving_setMeasEquiv {s t : Set ℝ} (h : s = t) :
    MeasurePreserving (setMeasEquiv h) (volume.comap Subtype.val) (volume.comap Subtype.val) := by
  subst h; exact MeasurePreserving.id _

private noncomputable def addCircleEquivIco : AddCircle (1 : ℝ) ≃ᵐ Ico (0 : ℝ) 1 :=
  (AddCircle.measurableEquivIco (1 : ℝ) 0).trans (setMeasEquiv (by simp))

private lemma isProbabilityMeasure_Ico :
    IsProbabilityMeasure ((volume : Measure ℝ).comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ)) := ⟨by
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := 1))).comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

private lemma addOrderOf_coe_irrational {β : ℝ} (hβ : Irrational β) :
    addOrderOf (β : AddCircle (1 : ℝ)) = 0 := by
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]; exact hβ

private lemma measurable_fiberPerm {X Sq : Type*} [MeasurableSpace X] [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] {Φ : X → Equiv.Perm Sq}
    (hΦ : ∀ g : Equiv.Perm Sq, MeasurableSet { x : X | Φ x = g }) :
    Measurable fun p : Sq × X ↦ Φ p.2 p.1 := by
  classical
  intro s _
  rw [show (fun p : Sq × X ↦ Φ p.2 p.1) ⁻¹' s = ⋃ g : Equiv.Perm Sq,
      (Prod.snd ⁻¹' { x : X | Φ x = g }) ∩ (Prod.fst ⁻¹' (g ⁻¹' s)) by
    ext ⟨c, x⟩; simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Φ x, rfl, h⟩, fun ⟨g, hg, hs⟩ ↦ hg ▸ hs⟩]
  exact MeasurableSet.iUnion fun g ↦
    (measurable_snd (hΦ g)).inter (MeasurableSet.of_discrete.preimage measurable_fst)

private lemma measurePreserving_fiberPerm {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {Φ : Ico (0 : ℝ) 1 → Equiv.Perm Sq}
    (hΦ : ∀ g : Equiv.Perm Sq, MeasurableSet { y : Ico (0 : ℝ) 1 | Φ y = g })
    {step : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1}
    (hstep : MeasurePreserving step (volume.comap Subtype.val) (volume.comap Subtype.val)) :
    MeasurePreserving (fun p : Sq × Ico (0 : ℝ) 1 ↦ (Φ p.2 p.1, step p.2))
      (sheetDomMeasure Sq) (sheetDomMeasure Sq) := by
  classical
  have instF : Fintype Sq := Fintype.ofFinite Sq; have hI := isProbabilityMeasure_Ico
  have hm : Measurable (fun p : Sq × Ico (0 : ℝ) 1 ↦ (Φ p.2 p.1, step p.2)) :=
    (measurable_fiberPerm hΦ).prodMk (hstep.measurable.comp measurable_snd)
  refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
  have hsum (S : Set (Sq × Ico (0 : ℝ) 1)) (hS : MeasurableSet S) :
      ∑ c : Sq, (volume.comap Subtype.val) (Prod.mk c ⁻¹' S) = ∫⁻ y : Ico (0 : ℝ) 1,
        ∑ c : Sq, (Prod.mk c ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(volume.comap Subtype.val)
      := by
    rw [lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator (measurable_prodMk_left hS)]
    exact Finset.sum_congr rfl fun _ _ ↦ (lintegral_indicator_one (measurable_prodMk_left hS)).symm
  rw [Measure.map_apply hm hA, sheetDomMeasure, Measure.prod_apply (hA.preimage hm),
    Measure.prod_apply hA, lintegral_count, lintegral_count, tsum_fintype, tsum_fintype,
    hsum _ (hA.preimage hm), hsum _ hA]
  simp_rw [show ∀ y : Ico (0 : ℝ) 1, ∑ c : Sq, (Prod.mk c ⁻¹' ((fun p : Sq × Ico (0 : ℝ) 1 ↦
        (Φ p.2 p.1, step p.2)) ⁻¹' A)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
      ∑ c : Sq, (Prod.mk c ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (step y) from fun y ↦
    Finset.sum_bij (fun c _ ↦ Φ y c) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦
      (Φ y).injective h) (fun b _ ↦ ⟨(Φ y)⁻¹ b, Finset.mem_univ _, by simp⟩)
      fun c _ ↦ by by_cases h : (Φ y c, step y) ∈ A <;> simp [h]]
  exact hstep.lintegral_comp (Finset.measurable_sum Finset.univ
    fun _ _ ↦ measurable_const.indicator (measurable_prodMk_left hA))

private noncomputable def twoIntervalStepDom (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (y : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨twoIntervalStep 1 β y.1, twoIntervalStep_mem_Ico hβ0 hβ1 y.2⟩

private lemma measurable_twoIntervalStepDom (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Measurable (twoIntervalStepDom β hβ0 hβ1) := Measurable.subtype_mk (by
  simp_rw [twoIntervalStep_eq_ite]
  exact Measurable.ite (measurable_subtype_coe measurableSet_Iio)
    (measurable_subtype_coe.add_const _) ((measurable_subtype_coe.add_const _).sub_const _))

private lemma measurePreserving_twoIntervalStepDom (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    MeasurePreserving (twoIntervalStepDom β hβ0 hβ1)
      (volume.comap Subtype.val) (volume.comap Subtype.val) := by
  have hm := measurable_twoIntervalStepDom β hβ0 hβ1; refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  have hval := MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [Measure.map_apply hm hs, hval.comap_apply, hval.comap_apply]
  let A : Set ℝ := Subtype.val '' s; have hAm : MeasurableSet A := hval.measurableSet_image.mpr hs
  have hpre : Subtype.val '' (twoIntervalStepDom β hβ0 hβ1 ⁻¹' s) =
      ((fun y ↦ y + β) ⁻¹' (A ∩ Ico β 1)) ∪ ((fun y ↦ y + (β - 1)) ⁻¹' (A ∩ Ico 0 β)) := by
    ext y; simp only [mem_image, mem_preimage, mem_union, mem_inter_iff, mem_Ico, A]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y', hy'⟩, hy_pre, rfl⟩; rcases lt_or_ge y' (1 - β) with hlt | hge
      · exact Or.inl ⟨⟨_, hy_pre, by simp [twoIntervalStepDom, twoIntervalStep_of_lt hlt]⟩,
          by linarith [hy'.1], by linarith⟩
      · exact Or.inr ⟨⟨_, hy_pre, by simp [twoIntervalStepDom, twoIntervalStep_of_le hge]; ring⟩,
          by linarith, by linarith [hy'.2]⟩
    · rintro (⟨⟨z, hz, hz_eq⟩, h1, h2⟩ | ⟨⟨z, hz, hz_eq⟩, h1, h2⟩)
      · exact ⟨⟨y, by linarith, by linarith⟩, (Subtype.ext (by
          dsimp [twoIntervalStepDom]; rw [twoIntervalStep_of_lt (by linarith), ← hz_eq]) :
          twoIntervalStepDom β hβ0 hβ1 ⟨y, by linarith, by linarith⟩ = z) ▸ hz, rfl⟩
      · exact ⟨⟨y, by linarith, by linarith⟩, (Subtype.ext (by
          dsimp [twoIntervalStepDom]
          rw [twoIntervalStep_of_le (by linarith), add_sub_assoc, ← hz_eq]) :
          twoIntervalStepDom β hβ0 hβ1 ⟨y, by linarith, by linarith⟩ = z) ▸ hz, rfl⟩
  rw [hpre, measure_union (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1])
      ((hAm.inter measurableSet_Ico).preimage (by fun_prop)),
    measure_preimage_add_right, measure_preimage_add_right, ← measure_union
      (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.1, h2.2.2])
      (hAm.inter measurableSet_Ico)]
  congr 1; ext x; simp only [mem_union, mem_inter_iff, mem_Ico]
  exact ⟨fun h ↦ h.elim And.left And.left, fun ⟨y, hy_s, hy⟩ ↦
    (lt_or_ge x β).elim (fun h ↦ Or.inr ⟨⟨y, hy_s, hy⟩, (hy ▸ y.2).1, h⟩)
      (fun h ↦ Or.inl ⟨⟨y, hy_s, hy⟩, h, (hy ▸ y.2).2⟩)⟩

private lemma semiconj_addCircle_twoIntervalStepDom (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Function.Semiconj addCircleEquivIco.symm (twoIntervalStepDom β hβ0 hβ1)
      ((β : AddCircle (1 : ℝ)) + ·) := fun y ↦ by
  change ((twoIntervalStep 1 β y.1 : ℝ) : AddCircle (1 : ℝ)) =
    ((β : ℝ) : AddCircle (1 : ℝ)) + ((y.1 : ℝ) : AddCircle (1 : ℝ))
  by_cases hy : y.1 < 1 - β
  · rw [twoIntervalStep_of_lt hy, AddCircle.coe_add, add_comm]
  · rw [twoIntervalStep_of_le (not_lt.mp hy), sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_add,
      AddCircle.coe_neg, AddCircle.coe_period (1 : ℝ), neg_zero, add_zero, add_comm]

private lemma ergodic_twoIntervalStepDom {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβ : Irrational β) : Ergodic (twoIntervalStepDom β hβ0 hβ1) (volume.comap Subtype.val) := by
  let μI : Measure (Ico (0 : ℝ) 1) := volume.comap Subtype.val
  have hI := isProbabilityMeasure_Ico; let e := addCircleEquivIco
  have herg := (AddCircle.isUniquelyErgodic_add_left_iff.mpr (addOrderOf_coe_irrational hβ))
    |>.ergodic_of_measurePreserving
      ((⟨e.symm.measurable, rfl⟩ : MeasurePreserving e.symm μI (μI.map e.symm)).of_semiconj
        (measurePreserving_twoIntervalStepDom β hβ0 hβ1)
        (semiconj_addCircle_twoIntervalStepDom β hβ0 hβ1) (measurable_const_add _))
  exact (⟨e.measurable, by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]⟩ :
      MeasurePreserving e (μI.map e.symm) μI).ergodic_of_ergodic_semiconj herg
    (measurable_twoIntervalStepDom β hβ0 hβ1) fun z ↦ e.symm.injective (by
      rw [e.symm_apply_apply, semiconj_addCircle_twoIntervalStepDom β hβ0 hβ1 (e z),
        e.symm_apply_apply])

private noncomputable def twoIntervalSkewDom {Sq : Type*} (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (g₀ g₁ : Equiv.Perm Sq) (p : Sq × Ico (0 : ℝ) 1) : Sq × Ico (0 : ℝ) 1 :=
  (twoIntervalPerm 1 β g₀ g₁ p.2.1 p.1, twoIntervalStepDom β hβ0 hβ1 p.2)

private lemma measurableSet_twoIntervalPerm_eq {Sq : Type*} (β : ℝ) (g₀ g₁ g : Equiv.Perm Sq) :
    MeasurableSet { y : Ico (0 : ℝ) 1 | twoIntervalPerm 1 β g₀ g₁ y.1 = g } :=
  (show { y : Ico (0 : ℝ) 1 | twoIntervalPerm 1 β g₀ g₁ y.1 = g } = Subtype.val ⁻¹'
      { r : ℝ | (if r < 1 - β then g₀ else g₁) = g } from
    ext fun y ↦ by simp only [Set.mem_ofPred_eq, mem_preimage, twoIntervalPerm_eq_ite]) ▸
    (measurableSet_piecewise_lt g₀ g₁ g).preimage measurable_subtype_coe

private noncomputable def twoIntervalSkewEquiv {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (g₀ g₁ : Equiv.Perm Sq) : (Sq × Ico (0 : ℝ) 1) ≃ᵐ (Sq × Ico (0 : ℝ) 1) where
  toFun := twoIntervalSkewDom β hβ0 hβ1 g₀ g₁
  invFun p := ((if p.2.1 < β then g₁⁻¹ else g₀⁻¹) p.1,
    twoIntervalStepDom (1 - β) (sub_pos.mpr hβ1) (sub_lt_self 1 hβ0) p.2)
  left_inv := fun ⟨c, y⟩ ↦ by
    by_cases hy : y.1 < 1 - β <;> ext <;> dsimp [twoIntervalSkewDom, twoIntervalStepDom]
    · simp [twoIntervalStep_of_lt hy, twoIntervalPerm_of_lt _ _ hy,
        show ¬ (y.1 + β < β) by linarith [y.2.1]]
    · rw [twoIntervalStep_of_lt hy, twoIntervalStep_of_le (by linarith [y.2.1])]; ring
    · simp [twoIntervalStep_of_le (not_lt.mp hy), twoIntervalPerm_of_le _ _ (not_lt.mp hy),
        show y.1 + β - 1 < β by linarith [y.2.2]]
    · rw [twoIntervalStep_of_le (not_lt.mp hy), twoIntervalStep_of_lt (by linarith [y.2.2])]; ring
  right_inv := fun ⟨c, y⟩ ↦ by
    by_cases hy : y.1 < β <;> ext <;> dsimp [twoIntervalSkewDom, twoIntervalStepDom]
    · rw [twoIntervalPerm_of_le _ _ (by rw [twoIntervalStep_of_lt (by linarith)]; linarith [y.2.1])]
      simp [hy]
    · rw [twoIntervalStep_of_le (by rw [twoIntervalStep_of_lt (by linarith)]; linarith [y.2.1]),
        twoIntervalStep_of_lt (by linarith : y.1 < 1 - (1 - β))]; ring
    · rw [twoIntervalPerm_of_lt _ _ (by
        rw [twoIntervalStep_of_le (by linarith [not_lt.mp hy])]; linarith [y.2.2])]; simp [hy]
    · rw [twoIntervalStep_of_lt (by rw [twoIntervalStep_of_le (by linarith)]; linarith [y.2.2]),
        twoIntervalStep_of_le (by linarith : 1 - (1 - β) ≤ y.1)]; ring
  measurable_toFun := (measurable_fiberPerm (measurableSet_twoIntervalPerm_eq β g₀ g₁)).prodMk
    ((measurable_twoIntervalStepDom β hβ0 hβ1).comp measurable_snd)
  measurable_invFun := (measurable_fiberPerm
      (Φ := fun y : Ico (0 : ℝ) 1 ↦ if y.1 < β then g₁⁻¹ else g₀⁻¹)
      fun g ↦ (measurableSet_piecewise_lt g₁⁻¹ g₀⁻¹ g).preimage measurable_subtype_coe).prodMk
    ((measurable_twoIntervalStepDom (1 - β) (sub_pos.mpr hβ1)
      (sub_lt_self 1 hβ0)).comp measurable_snd)

private lemma measurePreserving_twoIntervalSkewDom {Sq : Type*} [Finite Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (g₀ g₁ : Equiv.Perm Sq) :
    MeasurePreserving (twoIntervalSkewDom β hβ0 hβ1 g₀ g₁)
      (sheetDomMeasure Sq) (sheetDomMeasure Sq) :=
  measurePreserving_fiberPerm (measurableSet_twoIntervalPerm_eq β g₀ g₁)
    (measurePreserving_twoIntervalStepDom β hβ0 hβ1)

private lemma ergodic_twoIntervalSkewDom {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : Irrational β)
    (g₀ g₁ : Equiv.Perm Sq) (htrans : MulAction.IsPretransitive (Subgroup.closure {g₀, g₁}) Sq) :
    Ergodic (twoIntervalSkewDom β hβ0 hβ1 g₀ g₁) (sheetDomMeasure Sq) := by
  classical
  have instF : Fintype Sq := Fintype.ofFinite Sq
  refine Ergodic.of_preimage_eq (measurePreserving_twoIntervalSkewDom hβ0 hβ1 g₀ g₁) ?_
  intro A hAm hAinv; let A₀ : Sq → Set ℝ := fun c ↦ Subtype.val '' (Prod.mk c ⁻¹' A)
  have hA₀_m (c : Sq) : MeasurableSet (A₀ c) := (MeasurableEmbedding.subtype_coe
    measurableSet_Ico).measurableSet_image.mpr (measurable_prodMk_left hAm)
  have hA₀_iff (c : Sq) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : y ∈ A₀ c ↔ (c, ⟨y, hy⟩) ∈ A :=
    ⟨fun ⟨w, hw, hw_eq⟩ ↦ (Subtype.ext hw_eq : w = ⟨y, hy⟩) ▸ hw, fun h ↦ ⟨⟨y, hy⟩, h, rfl⟩⟩
  let E : ℝ → Finset Sq := fun y ↦ Finset.univ.filter fun c ↦ y ∈ A₀ c
  have hEm (S : Finset Sq) : MeasurableSet { y : ℝ | E y = S } :=
    (show { y : ℝ | E y = S } = (⋂ c ∈ S, A₀ c) ∩ (⋂ c ∈ Finset.univ \ S, (A₀ c)ᶜ) by
      ext y; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff,
        Finset.mem_sdiff, Finset.mem_univ, true_and, E, Finset.ext_iff, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨fun c hc ↦ (h c).2 hc, fun c hc hcA ↦ hc ((h c).1 hcA)⟩,
        fun ⟨h1, h2⟩ c ↦ ⟨fun hcA ↦ by_contra fun hcS ↦ h2 c hcS hcA, h1 c⟩⟩) ▸
      (MeasurableSet.biInter S.countable_toSet fun c _ ↦ hA₀_m c).inter
        (MeasurableSet.biInter (Finset.univ \ S).countable_toSet fun c _ ↦ (hA₀_m c).compl)
  have hstep_E (y : Ico (0 : ℝ) 1) :
      E (twoIntervalStep 1 β y.1) = (E y.1).image (twoIntervalPerm 1 β g₀ g₁ y.1) := by
    have hy' := twoIntervalStep_mem_Ico hβ0 hβ1 y.2
    ext c'; simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      hA₀_iff _ y.2, hA₀_iff _ hy']
    refine ⟨fun hA' ↦ ⟨(twoIntervalPerm 1 β g₀ g₁ y.1)⁻¹ c', ?_, by simp⟩, fun ⟨c, hcA, hceq⟩ ↦ ?_⟩
    · rw [← hAinv]; simpa [twoIntervalSkewDom, twoIntervalStepDom] using hA'
    · rw [← show twoIntervalSkewDom β hβ0 hβ1 g₀ g₁ (c, y) = (c', ⟨twoIntervalStep 1 β y.1, hy'⟩)
        by simp [twoIntervalSkewDom, twoIntervalStepDom, hceq], ← mem_preimage, hAinv]; exact hcA
  let μI : Measure (Ico (0 : ℝ) 1) := volume.comap Subtype.val; have hI := isProbabilityMeasure_Ico
  let S_k : ℕ → Set ℝ := fun k ↦ { r : ℝ | (E r).card = k }
  have hS_meas (k : ℕ) : MeasurableSet (S_k k) :=
    (show S_k k = ⋃ S ∈ Finset.univ.powerset.filter (fun S : Finset Sq ↦ S.card = k),
        { r : ℝ | E r = S } by
      ext r; simp only [S_k, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun hk ↦ ⟨E r, ⟨Finset.subset_univ _, hk⟩, rfl⟩, fun ⟨_, ⟨_, hk⟩, h⟩ ↦ h ▸ hk⟩) ▸
      MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ ↦ hEm S
  let Bk : ℕ → Set (Ico (0 : ℝ) 1) := fun k ↦ Subtype.val ⁻¹' S_k k
  obtain ⟨k₀, hk₀_le, hk₀_one⟩ : ∃ k₀ ≤ Fintype.card Sq, μI (Bk k₀) = 1 := by
    by_contra! hno
    have h0 : μI (⋃ k ∈ Finset.range (Fintype.card Sq + 1), Bk k) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk ↦
        ((ergodic_twoIntervalStepDom hβ0 hβ1 hβ).prob_eq_zero_or_one
          ((hS_meas k).preimage measurable_subtype_coe).nullMeasurableSet
          (Eventually.of_forall fun y ↦ by
            simp [S_k, twoIntervalStepDom, hstep_E y,
              Finset.card_image_of_injective _ (Equiv.injective _)])).resolve_right
          (hno k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    rw [show (⋃ k ∈ Finset.range (Fintype.card Sq + 1), Bk k) = univ from eq_univ_of_forall fun y ↦
      mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), rfl⟩,
      measure_univ] at h0; exact one_ne_zero h0
  have hae_k₀ : ∀ᵐ y ∂μI, (E y.1).card = k₀ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff ((hS_meas k₀).preimage measurable_subtype_coe)).mpr hk₀_one)
  rw [eventuallyEmptyOrUniv_iff']
  rcases eq_or_lt_of_le (Nat.zero_le k₀) with rfl | hk₀_pos
  · left; refine ae_eq_empty.2 ?_
    rw [sheetDomMeasure, Measure.prod_apply hAm, lintegral_count, tsum_fintype]
    exact Finset.sum_eq_zero fun c _ ↦ measure_eq_zero_iff_ae_notMem.mpr
      (hae_k₀.mono fun y hy hcy ↦ by
        have hm : c ∈ E y.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, (hA₀_iff c y.2).mpr hcy⟩
        rw [Finset.card_eq_zero.mp hy] at hm; simp at hm)
  · rcases eq_or_lt_of_le hk₀_le with rfl | hk₀_lt
    · right; refine ae_eq_univ.2 ?_
      rw [sheetDomMeasure, Measure.prod_apply hAm.compl, lintegral_count, tsum_fintype]
      exact Finset.sum_eq_zero fun c _ ↦ measure_eq_zero_iff_ae_notMem.mpr
        (hae_k₀.mono fun y hy hcy ↦ by
          have hE : E y.1 = Finset.univ := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset (fun c ↦ y.1 ∈ A₀ c) Finset.univ) hy.ge
          exact hcy ((hA₀_iff c y.2).mp
            (by simpa [E] using (hE ▸ Finset.mem_univ c : c ∈ E y.1))))
    · exfalso
      have hnull_S₀ : (volume.restrict (Ico 0 1)) (S_k k₀)ᶜ = 0 :=
        ((measurePreserving_subtype_coe measurableSet_Ico).measure_preimage
          (hS_meas k₀).compl.nullMeasurableSet).symm.trans (ae_iff.mp hae_k₀)
      refine twoIntervalSkew_no_invariant_set hβ0 hβ1 hβ g₀ g₁ htrans hEm
        ((ae_iff.mpr hnull_S₀).mono fun _ hyE ↦ ⟨hyE ▸ hk₀_pos, hyE ▸ hk₀_lt⟩) ?_
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards with y hy; exact hstep_E ⟨y, hy⟩

private lemma isProbabilityMeasure_sheetDomProbMeasure (Sq : Type*) [Finite Sq] [Nonempty Sq]
    [MeasurableSpace Sq] : IsProbabilityMeasure (sheetDomProbMeasure Sq) := ⟨by
  have hI := isProbabilityMeasure_Ico
  rw [sheetDomProbMeasure, smul_apply, smul_eq_mul, sheetDomMeasure, ← univ_prod_univ,
    Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_natCard, measure_univ, mul_one]
  simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)]⟩

private lemma isUniquelyErgodic_twoIntervalSkewDom {Sq : Type*} [Finite Sq] [Nonempty Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβ : Irrational β) (g₀ g₁ : Equiv.Perm Sq)
    (htrans : MulAction.IsPretransitive (Subgroup.closure {g₀, g₁}) Sq) :
    IsUniquelyErgodic (twoIntervalSkewDom β hβ0 hβ1 g₀ g₁) := by
  classical
  have instF : Fintype Sq := Fintype.ofFinite Sq
  let T := twoIntervalSkewDom β hβ0 hβ1 g₀ g₁; let eT := twoIntervalSkewEquiv β hβ0 hβ1 g₀ g₁
  let μProb := sheetDomProbMeasure Sq; let μI : Measure (Ico (0 : ℝ) 1) := volume.comap Subtype.val
  have hP := isProbabilityMeasure_sheetDomProbMeasure Sq; have hI := isProbabilityMeasure_Ico
  have hμProb_mp : MeasurePreserving T μProb μProb :=
    (measurePreserving_twoIntervalSkewDom hβ0 hβ1 g₀ g₁).smul_measure _
  have hErg : Ergodic T μProb := (ergodic_twoIntervalSkewDom hβ0 hβ1 hβ g₀ g₁ htrans).smul_measure _
  refine ⟨μProb, ⟨hμProb_mp, inferInstance⟩, ?_⟩; rintro ν ⟨hν_mp, hν_prob⟩
  let e := addCircleEquivIco; let π : Sq × Ico (0 : ℝ) 1 → AddCircle (1 : ℝ) := e.symm ∘ Prod.snd
  have hπ_m : Measurable π := e.symm.measurable.comp measurable_snd
  have hmap_circ : ν.map π = μI.map e.symm :=
    (AddCircle.isUniquelyErgodic_add_left_iff.mpr (addOrderOf_coe_irrational hβ)).measure_eq
      ((⟨hπ_m, rfl⟩ : MeasurePreserving π ν (ν.map π)).of_semiconj hν_mp
        (fun p ↦ semiconj_addCircle_twoIntervalStepDom β hβ0 hβ1 p.2) (measurable_const_add _))
      inferInstance
      ((⟨e.symm.measurable, rfl⟩ : MeasurePreserving e.symm μI (μI.map e.symm)).of_semiconj
        (measurePreserving_twoIntervalStepDom β hβ0 hβ1)
        (semiconj_addCircle_twoIntervalStepDom β hβ0 hβ1) (measurable_const_add _)) inferInstance
  have hmarg : ν.map Prod.snd = μI := by
    have heq := congr_arg (Measure.map e) hmap_circ
    rw [Measure.map_map e.measurable hπ_m,
      show e ∘ π = Prod.snd by ext p; exact congr_arg Subtype.val (e.apply_symm_apply p.2),
      Measure.map_map e.measurable e.symm.measurable] at heq; simpa using heq
  have hle_dom : ν ≤ sheetDomMeasure Sq := Measure.le_iff.mpr fun A hA ↦ by
    calc ν A = ν (⋃ c : Sq, ({c} : Set Sq) ×ˢ (Prod.mk c ⁻¹' A)) := by
          congr 1; ext ⟨c, y⟩; simp
      _ ≤ ∑ c : Sq, ν (({c} : Set Sq) ×ˢ (Prod.mk c ⁻¹' A)) := by
        simpa [tsum_fintype] using measure_iUnion_le (μ := ν) fun c : Sq ↦ _
      _ ≤ ∑ c : Sq, μI (Prod.mk c ⁻¹' A) := Finset.sum_le_sum fun c _ ↦
        (measure_mono (prod_subset_preimage_snd _ _)).trans_eq
          (by rw [← hmarg, Measure.map_apply measurable_snd (measurable_prodMk_left hA)])
      _ = sheetDomMeasure Sq A := by
        rw [sheetDomMeasure, Measure.prod_apply hA, lintegral_count, tsum_fintype]
  have hac : ν ≪ μProb := (Measure.absolutelyContinuous_of_le hle_dom).trans
    (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
  let f := ν.rnDeriv μProb; have hm_f := Measure.measurable_rnDeriv ν μProb
  have hf_eq : μProb.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν μProb hac
  have hf_int : ∫⁻ x, f x ∂μProb = 1 := by
    have h1 := withDensity_apply (μ := μProb) f MeasurableSet.univ
    rw [Measure.restrict_univ, hf_eq] at h1; simpa using h1.symm
  have hf_inv : (f ∘ eT) =ᵐ[μProb] f := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (hm_f.comp eT.measurable) hm_f fun B hB _ ↦ by
      have hB_im := eT.measurableEmbedding.measurableSet_image.mpr hB
      have h1 := setLIntegral_map hB_im hm_f eT.measurable (μ := μProb)
      rw [show Measure.map (⇑eT) μProb = μProb from hμProb_mp.map_eq, eT.preimage_image] at h1
      change ∫⁻ y in ⇑eT '' B, f y ∂μProb = ∫⁻ x in B, f (eT x) ∂μProb at h1
      dsimp only [Function.comp_apply]
      rw [← h1, ← withDensity_apply f hB_im, hf_eq,
        ← hν_mp.measure_preimage hB_im.nullMeasurableSet,
        show T ⁻¹' (⇑eT '' B) = ⇑eT ⁻¹' (⇑eT '' B) from rfl, eT.preimage_image,
        ← hf_eq, withDensity_apply f hB]
  have h1_int : ∫⁻ _ : Sq × Ico (0 : ℝ) 1, (1 : ℝ≥0∞) ∂μProb = 1 := by simp
  have hlt_inv : T ⁻¹' { x | f x < 1 } =ᵐ[μProb] { x | f x < 1 } := by
    filter_upwards [hf_inv] with x hx; have hx' : f (T x) = f x := hx; simp [hx']
  have hf_one : f =ᵐ[μProb] 1 := by
    rcases hErg.prob_eq_zero_or_one (hm_f measurableSet_Iio).nullMeasurableSet hlt_inv with
      h0 | h1
    · have h0' : μProb { x | f x < 1 } = 0 := h0
      exact (ae_eq_of_ae_le_of_lintegral_le (ae_iff.mpr (by simpa [not_le] using h0'))
        (by rw [h1_int]; exact ENNReal.one_ne_top) hm_f.aemeasurable
        (le_of_eq (hf_int.trans h1_int.symm))).symm
    · exact ae_eq_of_ae_le_of_lintegral_le
        ((ae_iff.mpr ((prob_compl_eq_zero_iff (hm_f measurableSet_Iio)).mpr h1)).mono
          fun _ h ↦ h.le)
        (by rw [hf_int]; exact ENNReal.one_ne_top) aemeasurable_const
        (le_of_eq (h1_int.trans hf_int.symm))
  calc ν = μProb.withDensity f := hf_eq.symm
    _ = μProb.withDensity 1 := withDensity_congr_ae hf_one
    _ = μProb := withDensity_one

end SkewErgodicityAndUniqueErgodicity

section Lem41AndIntervalExchangeBridge

private lemma isUniquelyErgodic_of_measurableEquiv_semiconj {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {T : X → X} {S : Y → Y} (e : X ≃ᵐ Y) (hconj : Function.Semiconj e T S)
    (hT : IsUniquelyErgodic T) : IsUniquelyErgodic S := by
  have hS_meas : Measurable S :=
    (show S = e ∘ T ∘ e.symm from funext fun y ↦ by simpa using (hconj (e.symm y)).symm) ▸
      e.measurable.comp
        (hT.measurePreserving_uniqueErgodicMeasure.measurable.comp e.symm.measurable)
  have hTprob := hT.isProbabilityMeasure_uniqueErgodicMeasure
  refine ⟨hT.uniqueErgodicMeasure.map e,
    ⟨(⟨e.measurable, rfl⟩ : MeasurePreserving e hT.uniqueErgodicMeasure _).of_semiconj
      hT.measurePreserving_uniqueErgodicMeasure hconj hS_meas, inferInstance⟩, ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩
  have hpre : MeasurePreserving T (ν.map e.symm) (ν.map e.symm) :=
    (⟨e.symm.measurable, rfl⟩ : MeasurePreserving e.symm ν (ν.map e.symm)).of_semiconj hν_mp
      (fun y ↦ e.injective (by rw [e.apply_symm_apply, hconj (e.symm y), e.apply_symm_apply]))
      hT.measurePreserving_uniqueErgodicMeasure.measurable
  calc ν = (ν.map e.symm).map e := by rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ = hT.uniqueErgodicMeasure.map e := by rw [hT.eq_uniqueErgodicMeasure hpre inferInstance]

private noncomputable def gaugeEquiv {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (Ψ : ℝ → Equiv.Perm Sq)
    (hΨ : ∀ g : Equiv.Perm Sq, MeasurableSet { y : ℝ | Ψ y = g }) :
    (Sq × Ico (0 : ℝ) 1) ≃ᵐ (Sq × Ico (0 : ℝ) 1) where
  toFun p := (Ψ p.2.1 p.1, p.2); invFun p := ((Ψ p.2.1)⁻¹ p.1, p.2)
  left_inv p := by ext <;> simp [(Ψ p.2.1).symm_apply_apply]
  right_inv p := by ext <;> simp [(Ψ p.2.1).apply_symm_apply]
  measurable_toFun :=
    (measurable_fiberPerm fun g ↦ (hΨ g).preimage measurable_subtype_coe).prodMk measurable_snd
  measurable_invFun := (measurable_fiberPerm fun g ↦ (show { y : Ico (0 : ℝ) 1 | (Ψ y.1)⁻¹ = g } =
      Subtype.val ⁻¹' { y : ℝ | Ψ y = g⁻¹ } from ext fun _ ↦ inv_eq_iff_eq_inv) ▸
    (hΨ g⁻¹).preimage measurable_subtype_coe).prodMk measurable_snd

private lemma measurable_sheetPerm {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ}
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq) :
    Measurable fun p : Sq × ℝ ↦ σ (critIndex α ℓ₀ p.2) p.1 :=
  measurable_fiberPerm (Φ := fun y ↦ σ (critIndex α ℓ₀ y)) fun g ↦
    measurable_critIndex hα ℓ₀ (MeasurableSet.of_discrete (s := { k | σ k = g }))

private lemma measurable_sheetIET {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ}
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq) : Measurable (sheetIET α ℓ₀ σ) :=
  (measurable_sheetPerm hα σ).prodMk (measurable_fract.comp (measurable_snd.add_const α))

private lemma measurable_sheetIETDom {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ}
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq) : Measurable (sheetIETDom α ℓ₀ σ) :=
  ((measurable_sheetPerm hα σ).comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).prodMk
    ((measurable_fract.comp ((measurable_subtype_coe.comp measurable_snd).add_const α)).subtype_mk)

/-- **`[BCY23, Lemma 4.1]` on `Sq × [0, 1)`**: if `α` is irrational and the overlapping graph of
the `|Sq| * (ℓ₀ + 2)` lifted critical subintervals of `sheetIETDom α ℓ₀ σ` is connected, then
`sheetIETDom α ℓ₀ σ` is ergodic and uniquely ergodic. -/
theorem lem41_sheetDom {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ}
    {σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq} (hconn : (sheetOverlappingGraph α ℓ₀ σ).Connected) :
    Ergodic (sheetIETDom α ℓ₀ σ) (sheetDomMeasure Sq) ∧
      IsUniquelyErgodic (sheetIETDom α ℓ₀ σ) := by
  have hne : Nonempty Sq := ⟨hconn.nonempty.some.1⟩
  have hβ0 := fract_pos_of_irrational hα; have hβ1 := Int.fract_lt_one α
  let τ : ℝ → Equiv.Perm Sq := fun y ↦ σ (critIndex α ℓ₀ y)
  have hτ : IsPiecewiseConstOnCrit α ℓ₀ τ := fun k y hy ↦ by
    simp only [τ, critIndex_eq_of_mem hα hy, critIndex_eq_of_mem hα (left_mem_critInterval hα ℓ₀ k)]
  obtain ⟨Ψ, g₀, g₁, hΨm, hΨp, hconj⟩ := gauge_reduction hα ℓ₀ ℓ₀ le_rfl τ hτ
  have htrans := pretransitive_of_connected hα hconn hΨp hconj
  let e := gaugeEquiv Ψ hΨm
  have he_mp := measurePreserving_fiberPerm (fun g ↦ (hΨm g).preimage measurable_subtype_coe)
    (MeasurePreserving.id (volume.comap Subtype.val))
  have hsemi : Function.Semiconj e (sheetIETDom α ℓ₀ σ)
      (twoIntervalSkewDom (Int.fract α) hβ0 hβ1 g₀ g₁) := fun ⟨c, y⟩ ↦ by
    ext
    · dsimp [e, gaugeEquiv, sheetIETDom, twoIntervalSkewDom]
      have h1 := hconj y.1 y.2; rw [← fract_add_eq_twoIntervalStep y.2] at h1
      rw [show Ψ (Int.fract (y.1 + α)) (σ (critIndex α ℓ₀ y.1) c) =
          (Ψ (Int.fract (y.1 + α)) * τ y.1 * (Ψ y.1)⁻¹) (Ψ y.1 c) by
        simp [τ, Equiv.Perm.mul_apply], h1]
    · exact fract_add_eq_twoIntervalStep y.2
  have hsymm : Function.Semiconj e.symm (twoIntervalSkewDom (Int.fract α) hβ0 hβ1 g₀ g₁)
      (sheetIETDom α ℓ₀ σ) :=
    fun p ↦ e.injective (by rw [e.apply_symm_apply, hsemi (e.symm p), e.apply_symm_apply])
  exact ⟨(he_mp.symm e).ergodic_of_ergodic_semiconj
      (ergodic_twoIntervalSkewDom hβ0 hβ1 (irrational_fract hα) g₀ g₁ htrans)
      (measurable_sheetIETDom hα σ) hsymm,
    isUniquelyErgodic_of_measurableEquiv_semiconj e.symm hsymm
      (isUniquelyErgodic_twoIntervalSkewDom hβ0 hβ1 (irrational_fract hα) g₀ g₁ htrans)⟩

/-- **`[BCY23, Lemma 4.1]` on `Sq × ℝ` and `Sq × [0, 1)`**: connectedness of the overlapping
graph implies both ergodicity and unique ergodicity on both domains. -/
theorem lem41_sheet {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {α : ℝ} (hα : Irrational α) {ℓ₀ : ℕ}
    {σ : Fin (ℓ₀ + 2) → Equiv.Perm Sq} (hconn : (sheetOverlappingGraph α ℓ₀ σ).Connected) :
    Ergodic (sheetIET α ℓ₀ σ) (sheetMeasure Sq) ∧
      Ergodic (sheetIETDom α ℓ₀ σ) (sheetDomMeasure Sq) ∧
      IsUniquelyErgodic (sheetIET α ℓ₀ σ) ∧
      IsUniquelyErgodic (sheetIETDom α ℓ₀ σ) := by
  have hne : Nonempty Sq := ⟨hconn.nonempty.some.1⟩
  obtain ⟨hDomErg, hDomUE⟩ := lem41_sheetDom hα hconn
  let ι : Sq × Ico (0 : ℝ) 1 → Sq × ℝ := Prod.map id Subtype.val
  have hι_emb : MeasurableEmbedding ι :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ico)
  have hI := isProbabilityMeasure_Ico
  have hI_fin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num⟩
  have hι_mp : MeasurePreserving ι (sheetDomMeasure Sq) (sheetMeasure Sq) :=
    (MeasurePreserving.id _).prod (measurePreserving_subtype_coe measurableSet_Ico)
  have hsemi : Function.Semiconj ι (sheetIETDom α ℓ₀ σ) (sheetIET α ℓ₀ σ) := fun ⟨_, _⟩ ↦ rfl
  have hMeas := measurable_sheetIET hα σ; have hDP := isProbabilityMeasure_sheetDomProbMeasure Sq
  have hDomProb_eq := (hDomUE.eq_uniqueErgodicMeasure
    (hDomErg.toMeasurePreserving.smul_measure _) hDP).symm
  have hsm : ((sheetDomProbMeasure Sq).map ι) = sheetProbMeasure Sq := by
    rw [sheetDomProbMeasure, Measure.map_smul _ hι_emb.measurable.aemeasurable,
      hι_mp.map_eq, sheetProbMeasure]
  have hUE : IsUniquelyErgodic (sheetIET α ℓ₀ σ) := by
    refine ⟨sheetProbMeasure Sq, ⟨hsm ▸ (⟨hι_emb.measurable, rfl⟩ : MeasurePreserving ι
        (sheetDomProbMeasure Sq) _).of_semiconj (hDomErg.toMeasurePreserving.smul_measure _)
        hsemi hMeas,
      hsm ▸ ⟨by rw [Measure.map_apply hι_emb.measurable .univ, preimage_univ, hDP.measure_univ]⟩⟩,
      ?_⟩; rintro ν ⟨hν_mp, hν_prob⟩
    have hν_range : ν (range ι) = 1 := by
      rw [← hν_mp.measure_preimage hι_emb.measurableSet_range.nullMeasurableSet,
        show (sheetIET α ℓ₀ σ) ⁻¹' (range ι) = univ from eq_univ_of_forall fun ⟨c, y⟩ ↦
          ⟨(σ (critIndex α ℓ₀ y) c, ⟨Int.fract (y + α), Int.fract_nonneg _, Int.fract_lt_one _⟩),
            rfl⟩, measure_univ]
    have hν_null := (prob_compl_eq_zero_iff hι_emb.measurableSet_range).mpr hν_range
    let ν₀ : Measure (Sq × Ico (0 : ℝ) 1) := ν.comap ι
    have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by rw [hι_emb.comap_apply, image_univ, hν_range]⟩
    have hν₀_mp : MeasurePreserving (sheetIETDom α ℓ₀ σ) ν₀ ν₀ :=
      ⟨measurable_sheetIETDom hα σ, Measure.ext fun B hB ↦ by
        rw [Measure.map_apply (measurable_sheetIETDom hα σ) hB, hι_emb.comap_apply,
          hι_emb.comap_apply, show ι '' (sheetIETDom α ℓ₀ σ ⁻¹' B) =
            ((sheetIET α ℓ₀ σ) ⁻¹' (ι '' B)) ∩ range ι by
          ext x; simp only [mem_image, mem_preimage, mem_inter_iff, mem_range]
          exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ ⟨⟨sheetIETDom α ℓ₀ σ p, hp, hsemi p⟩, ⟨p, rfl⟩⟩,
            fun ⟨⟨_, hpB, hp_eq⟩, q, hqx⟩ ↦ ⟨q, hι_emb.injective
              ((hqx ▸ hp_eq).trans (hsemi q).symm) ▸ hpB, hqx⟩⟩,
          ← sdiff_compl, measure_sdiff_null hν_null,
          hν_mp.measure_preimage (hι_emb.measurableSet_image.mpr hB).nullMeasurableSet]⟩
    have hmap_ν₀ : ν₀.map ι = ν := by
      ext A hA; rw [Measure.map_apply hι_emb.measurable hA, hι_emb.comap_apply,
        image_preimage_eq_inter_range, ← sdiff_compl, measure_sdiff_null hν_null]
    rw [← hmap_ν₀, (hDomUE.eq_uniqueErgodicMeasure hν₀_mp hν₀_prob).trans hDomProb_eq]; exact hsm
  exact ⟨hι_mp.ergodic_of_ergodic_semiconj hDomErg hMeas hsemi, hDomErg, hUE, hDomUE⟩

/-- Sheet index `⌊x⌋` as `Fin s` for `x ∈ [0, s)`. -/
@[expose] noncomputable def flatFloorFin (s : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (s : ℝ)) : Fin s :=
  ⟨⌊x⌋.toNat, by
    have h0 := Int.floor_nonneg.mpr hx.1
    have hs := Int.floor_lt.mpr (by exact_mod_cast hx.2 : x < ((s : ℤ) : ℝ)); omega⟩

lemma flatFloorFin_coe {s : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (s : ℝ)) :
    ((flatFloorFin s hx : Fin s) : ℝ) = (⌊x⌋ : ℝ) := by
  dsimp [flatFloorFin]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1)

/-- Measurable coordinate isomorphism `(c, y) ↦ (c : ℝ) + y` between `Fin s × [0, 1)` and
`[0, s)`. -/
@[expose] noncomputable def flatSheetEquiv (s : ℕ) :
    (Fin s × Ico (0 : ℝ) 1) ≃ᵐ Ico (0 : ℝ) (s : ℝ) where
  toFun p := ⟨(p.1 : ℝ) + p.2.1, ⟨add_nonneg (Nat.cast_nonneg _) p.2.2.1, by
    have : ((p.1 : ℕ) + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast p.1.isLt
    linarith [p.2.2.2]⟩⟩
  invFun x := (flatFloorFin s x.2, ⟨Int.fract x.1, Int.fract_nonneg _, Int.fract_lt_one _⟩)
  left_inv := fun ⟨c, y⟩ ↦ by
    ext <;> dsimp [flatFloorFin]
    · rw [add_comm, ← Int.cast_natCast (c : ℕ), Int.floor_add_intCast,
        Int.floor_eq_zero_iff.mpr y.2, zero_add]; simp
    · rw [add_comm, ← Int.cast_natCast (c : ℕ), Int.fract_add_intCast, Int.fract_eq_self.mpr y.2]
  right_inv x := by ext; dsimp only; rw [flatFloorFin_coe, Int.floor_add_fract]
  measurable_toFun := ((Measurable.of_discrete (f := fun c : Fin s ↦ (c : ℝ))).comp
    measurable_fst |>.add (measurable_subtype_coe.comp measurable_snd)).subtype_mk
  measurable_invFun := by
    refine Measurable.prodMk ?_ ((measurable_fract.comp measurable_subtype_coe).subtype_mk)
    cases s with
    | zero => intro _ _; convert MeasurableSet.empty; ext x
              linarith [x.2.1, show (x.1 : ℝ) < 0 from by simpa using x.2.2]
    | succ n =>
      rw [show (fun x : Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ) ↦ flatFloorFin (n + 1) x.2) =
          (fun z : ℤ ↦ Fin.ofNat (n + 1) z.toNat) ∘ Int.floor ∘ Subtype.val from funext fun x ↦
        Fin.ext (Nat.mod_eq_of_lt (flatFloorFin (n + 1) x.2).isLt).symm]
      exact Measurable.of_discrete.comp (Int.measurable_floor.comp measurable_subtype_coe)

lemma flatSheetEquiv_apply (s : ℕ) (p : Fin s × Ico (0 : ℝ) 1) :
    (flatSheetEquiv s p : ℝ) = (p.1 : ℝ) + p.2.1 := rfl

lemma measurePreserving_flatSheetEquiv (s : ℕ) :
    MeasurePreserving (flatSheetEquiv s) (sheetDomMeasure (Fin s)) (volume.comap Subtype.val) := by
  have hI := isProbabilityMeasure_Ico
  refine ⟨(flatSheetEquiv s).measurable, Measure.ext fun B hB ↦ ?_⟩
  have hval_s := MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := s))
  have hval_1 := MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [Measure.map_apply (flatSheetEquiv s).measurable hB, sheetDomMeasure,
    Measure.prod_apply (hB.preimage (flatSheetEquiv s).measurable), lintegral_count, tsum_fintype,
    hval_s.comap_apply]
  let A : Set ℝ := Subtype.val '' B; have hAm : MeasurableSet A := hval_s.measurableSet_image.mpr hB
  have hterm (c : Fin s) :
      (volume.comap Subtype.val) (Prod.mk c ⁻¹' (flatSheetEquiv s ⁻¹' B)) =
        volume (A ∩ Ico (c : ℝ) ((c : ℝ) + 1)) := by
    rw [hval_1.comap_apply, ← measure_preimage_add volume (c : ℝ) (A ∩ Ico (c : ℝ) ((c : ℝ) + 1))]
    congr 1; ext y; simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ico, A]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨y', hy'⟩, hyB, rfl⟩
      exact ⟨⟨flatSheetEquiv s (c, ⟨y', hy'⟩), hyB, rfl⟩, by linarith [hy'.1], by linarith [hy'.2]⟩
    · rintro ⟨⟨x, hxB, hx_eq⟩, hx1, hx2⟩
      exact ⟨⟨y, by linarith, by linarith⟩, (by convert hxB; ext; exact hx_eq.symm), rfl⟩
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  have hunion : (⋃ c : Fin s, A ∩ Ico (c : ℝ) ((c : ℝ) + 1)) = A :=
    (inter_iUnion _ _).symm ▸ inter_eq_left.mpr fun _ ⟨x, _, hx⟩ ↦ mem_iUnion.mpr
      ⟨flatFloorFin s (hx ▸ x.2), by
        change ((flatFloorFin s _ : Fin s) : ℝ) ≤ _ ∧ _
        rw [flatFloorFin_coe]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun c : Fin s ↦ A ∩ Ico (c : ℝ) ((c : ℝ) + 1)) :=
    fun i j hij ↦ disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hi.2, hj.1, (by exact_mod_cast Fin.lt_def.mp h : ((i : ℕ) + 1 : ℝ) ≤ j)]
      · linarith [hj.2, hi.1, (by exact_mod_cast Fin.lt_def.mp h : ((j : ℕ) + 1 : ℝ) ≤ i)]
  conv_rhs => change volume A; rw [← hunion,
    measure_iUnion hdisj fun _ ↦ hAm.inter measurableSet_Ico, tsum_fintype]

/-- Overlapping graph on the `s * (ℓ₀ + 2)` flat critical subintervals `[c + γ_k, c + γ_{k+1})`
of a map `T : ℝ → ℝ` on `[0, s)`. -/
@[expose] noncomputable def ietOverlappingGraph (α : ℝ) (ℓ₀ s : ℕ) (T : ℝ → ℝ) :
    SimpleGraph (Fin s × Fin (ℓ₀ + 2)) where
  Adj u v := u ≠ v ∧
    ((∃ x ∈ flatCritInterval α ℓ₀ (u.1.1, u.2), T x ∈ flatCritInterval α ℓ₀ (v.1.1, v.2)) ∨
     (∃ x ∈ flatCritInterval α ℓ₀ (v.1.1, v.2), T x ∈ flatCritInterval α ℓ₀ (u.1.1, u.2)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Flat `[0, s)` representation of `sheetIET α ℓ₀ σ` (identity outside `[0, s)`). -/
@[expose] noncomputable def flatSheetIET (α : ℝ) (ℓ₀ s : ℕ)
    (σ : Fin (ℓ₀ + 2) → Equiv.Perm (Fin s)) (x : ℝ) : ℝ :=
  if h : x ∈ Ico (0 : ℝ) (s : ℝ) then
    ((σ (critIndex α ℓ₀ (Int.fract x)) (flatFloorFin s h) : Fin s) : ℝ) + Int.fract (x + α)
  else x

lemma flatSheetIET_mapsTo {α : ℝ} {ℓ₀ s : ℕ} (σ : Fin (ℓ₀ + 2) → Equiv.Perm (Fin s)) :
    MapsTo (flatSheetIET α ℓ₀ s σ) (Ico 0 (s : ℝ)) (Ico 0 (s : ℝ)) := fun x hx ↦ by
  dsimp only [flatSheetIET]; rw [dite_eq_left hx]
  have hlt : ((σ (critIndex α ℓ₀ (Int.fract x)) (flatFloorFin s hx) : ℕ) + 1 : ℝ) ≤ (s : ℝ) :=
    by exact_mod_cast Fin.isLt _
  exact ⟨add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _),
    by linarith [Int.fract_lt_one (x + α)]⟩

private lemma flatSheetIET_semiconj (α : ℝ) (ℓ₀ s : ℕ) (σ : Fin (ℓ₀ + 2) → Equiv.Perm (Fin s)) :
    Function.Semiconj (flatSheetEquiv s) (sheetIETDom α ℓ₀ σ)
      (MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ)) := fun ⟨c, y⟩ ↦ by
  ext; have hx : (c : ℝ) + y.1 ∈ Ico (0 : ℝ) (s : ℝ) := (flatSheetEquiv s (c, y)).2
  have hL : (flatFloorFin s hx, ⟨Int.fract ((c : ℝ) + y.1), Int.fract_nonneg _,
      Int.fract_lt_one _⟩) = (c, y) := (flatSheetEquiv s).left_inv (c, y)
  have hfl : flatFloorFin s hx = c := congr_arg Prod.fst hL
  have hfr : Int.fract ((c : ℝ) + y.1) = y.1 := congr_arg (Subtype.val ∘ Prod.snd) hL
  change ((σ (critIndex α ℓ₀ y.1) c : Fin s) : ℝ) + Int.fract (y.1 + α) =
    flatSheetIET α ℓ₀ s σ ((c : ℝ) + y.1)
  rw [flatSheetIET, dite_eq_left hx, hfl, hfr, show Int.fract ((c : ℝ) + y.1 + α) =
    Int.fract (y.1 + α) by
      rw [add_assoc, add_comm (c : ℝ), ← Int.cast_natCast (c : ℕ), Int.fract_add_intCast]]

/-- **`[BCY23, Lemma 4.1]` on `[0, s)` for `flatSheetIET`**: connectedness of the flat
overlapping graph implies both ergodicity and unique ergodicity. -/
theorem lem41_flat {α : ℝ} (hα : Irrational α) {ℓ₀ s : ℕ}
    {σ : Fin (ℓ₀ + 2) → Equiv.Perm (Fin s)}
    (hconn : (ietOverlappingGraph α ℓ₀ s (flatSheetIET α ℓ₀ s σ)).Connected) :
    Ergodic (flatSheetIET α ℓ₀ s σ) (volume.restrict (Ico 0 (s : ℝ))) ∧
      Ergodic (MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ))
        (volume.comap Subtype.val) ∧
      IsUniquelyErgodic (MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ)) := by
  have hconn_sh : (sheetOverlappingGraph α ℓ₀ σ).Connected := by
    have hsemi_val (c : Fin s) {k : Fin (ℓ₀ + 2)} {y : ℝ} (hy : y ∈ critInterval α ℓ₀ k) :
        flatSheetIET α ℓ₀ s σ ((c : ℝ) + y) = ((σ k c : Fin s) : ℝ) + Int.fract (y + α) := by
      have heq := congr_arg Subtype.val
        (flatSheetIET_semiconj α ℓ₀ s σ (c, ⟨y, critInterval_subset_Ico hα ℓ₀ k hy⟩))
      simpa [flatSheetEquiv_apply, sheetIETDom, critIndex_eq_of_mem hα hy] using heq.symm
    have hdir (a b : Fin s × Fin (ℓ₀ + 2)) :
        (∃ y ∈ critInterval α ℓ₀ a.2, σ a.2 a.1 = b.1 ∧ Int.fract (y + α) ∈ critInterval α ℓ₀ b.2) ↔
        (∃ x ∈ flatCritInterval α ℓ₀ (a.1.1, a.2),
          flatSheetIET α ℓ₀ s σ x ∈ flatCritInterval α ℓ₀ (b.1.1, b.2)) := ⟨
      fun ⟨y, hy, hσ, hy'⟩ ↦ ⟨(a.1 : ℝ) + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by
        rw [hsemi_val a.1 hy, hσ]; exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩,
      fun ⟨x, hx, hx'⟩ ↦ by
        let y := x - (a.1 : ℝ)
        have hy : y ∈ critInterval α ℓ₀ a.2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [← show (a.1 : ℝ) + y = x by dsimp [y]; ring, hsemi_val a.1 hy] at hx'
        have h1 : ((σ a.2 a.1).1 : ℝ) < ((b.1.1 + 1 : ℕ) : ℝ) := by
          push_cast; linarith [hx'.2, Int.fract_nonneg (y + α), critEndpoint_le_one hα ℓ₀ b.2.succ]
        have h2 : (b.1.1 : ℝ) < (((σ a.2 a.1).1 + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [hx'.1, Int.fract_lt_one (y + α), critEndpoint_nonneg hα ℓ₀ b.2.castSucc]
        rw [Nat.cast_lt] at h1 h2; have hσb : (σ a.2 a.1).1 = b.1.1 := by omega
        exact ⟨y, hy, Fin.ext hσb,
          by rw [hσb] at hx'; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩⟩⟩
    exact (show sheetOverlappingGraph α ℓ₀ σ = ietOverlappingGraph α ℓ₀ s (flatSheetIET α ℓ₀ s σ)
      by ext u v; exact and_congr_right fun _ ↦ by rw [hdir u v, hdir v u]) ▸ hconn
  obtain ⟨_, hDomErg, _, hDomUE⟩ := lem41_sheet hα hconn_sh
  have hf_mp := measurePreserving_flatSheetEquiv s; have hsemi := flatSheetIET_semiconj α ℓ₀ s σ
  have hmeas_res :
      Measurable (MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ)) :=
    (show MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ) =
        (flatSheetEquiv s) ∘ sheetIETDom α ℓ₀ σ ∘ (flatSheetEquiv s).symm from funext fun x ↦ by
      simpa using (hsemi ((flatSheetEquiv s).symm x)).symm) ▸
      (hf_mp.measurable.comp (measurable_sheetIETDom hα σ)).comp (flatSheetEquiv s).symm.measurable
  have hErgDom := hf_mp.ergodic_of_ergodic_semiconj hDomErg hmeas_res hsemi
  have hmeas_amb : Measurable (flatSheetIET α ℓ₀ s σ) :=
    (show flatSheetIET α ℓ₀ s σ = fun x : ℝ ↦ if h : x ∈ Ico (0 : ℝ) (s : ℝ) then
        (MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ) ⟨x, h⟩).1 else x
      from funext fun x ↦ by by_cases hx : x ∈ Ico (0 : ℝ) (s : ℝ) <;> simp [flatSheetIET, hx]) ▸
      Measurable.dite (measurable_subtype_coe.comp hmeas_res)
        measurable_subtype_coe measurableSet_Ico
  exact ⟨(measurePreserving_subtype_coe measurableSet_Ico).ergodic_of_ergodic_semiconj hErgDom
    hmeas_amb fun _ ↦ rfl, hErgDom,
    isUniquelyErgodic_of_measurableEquiv_semiconj (flatSheetEquiv s) hsemi hDomUE⟩

private lemma lem41_piece {d : ℕ} (T : Dynamics.IntervalExchange d) {α : ℝ} (hα : Irrational α)
    {ℓ₀ s : ℕ} (hs : T.totalLength = (s : ℝ))
    (hdisc : ∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α ℓ₀)
    (hshift : ∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α))
    (c : Fin s) (k : Fin (ℓ₀ + 2)) :
    ∃ c' : Fin s, ∀ y ∈ critInterval α ℓ₀ k, T ((c : ℝ) + y) = (c' : ℝ) + Int.fract (y + α) := by
  have hDom_eq : T.domain = Ico 0 (s : ℝ) := by rw [T.domain_def, hs]
  let u := (c : ℝ) + critEndpoint α ℓ₀ k.castSucc; let v := (c : ℝ) + critEndpoint α ℓ₀ k.succ
  have huv : u < v := by dsimp [u, v]; linarith [strictMono_critEndpoint hα ℓ₀ k.castSucc_lt_succ]
  have hc_le : ((c : ℕ) + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast c.isLt
  have hIoo : Ioo u v ⊆ Ioo 0 T.totalLength := fun _ ⟨hz1, hz2⟩ ↦
    ⟨lt_of_le_of_lt (add_nonneg (Nat.cast_nonneg _) (critEndpoint_nonneg hα ℓ₀ _)) hz1,
     hz2.trans_le (by linarith [critEndpoint_le_one hα ℓ₀ k.succ, hs])⟩
  have hno_disc : ∀ z ∈ T.discontinuities, z ∉ Ioo u v := fun z hz ⟨hz1, hz2⟩ ↦
    critPts_disjoint_Ioo_critEndpoint hα ℓ₀ k _
      (show Int.fract z = z - (c : ℝ) by rw [Int.fract, show ⌊z⌋ = (c : ℤ) from Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [critEndpoint_nonneg hα ℓ₀ k.castSucc],
         by push_cast; linarith [critEndpoint_le_one hα ℓ₀ k.succ]⟩, Int.cast_natCast] ▸
        hdisc z hz) ⟨by linarith, by linarith⟩
  obtain ⟨i, hi_trans, _, _⟩ := T.step_translate_of_disjoint_discontinuities huv hIoo hno_disc
  obtain ⟨δ, hδ⟩ := fract_add_eq_of_mem_critInterval hα ℓ₀ k
  let y₀ := critEndpoint α ℓ₀ k.castSucc; have hy₀ := left_mem_critInterval hα ℓ₀ k
  have hdom {w : ℝ} (hw : w ∈ critInterval α ℓ₀ k) : (c : ℝ) + w ∈ T.domain := hDom_eq ▸
    ⟨add_nonneg (Nat.cast_nonneg _) (critInterval_subset_Ico hα ℓ₀ k hw).1,
      by linarith [(critInterval_subset_Ico hα ℓ₀ k hw).2]⟩
  refine ⟨flatFloorFin s (hDom_eq ▸ T.mapsTo_domain (hdom hy₀)), fun y hy ↦ ?_⟩
  have hfr (w : ℝ) (hw : w ∈ critInterval α ℓ₀ k) : Int.fract (T ((c : ℝ) + w)) = w + δ := by
    rw [hshift _ (hdom hw), add_assoc, add_comm (c : ℝ), ← Int.cast_natCast (c : ℕ),
      Int.fract_add_intCast, hδ w hw]
  have hfl_eq : (⌊T ((c : ℝ) + y)⌋ : ℝ) = (⌊T ((c : ℝ) + y₀)⌋ : ℝ) := by
    rw [eq_sub_of_add_eq (Int.floor_add_fract (T ((c : ℝ) + y))),
      eq_sub_of_add_eq (Int.floor_add_fract (T ((c : ℝ) + y₀))), hfr y hy, hfr y₀ hy₀,
      hi_trans _ ⟨add_le_add_right hy.1 _, add_lt_add_right hy.2 _⟩, hi_trans _ ⟨le_rfl, huv⟩]; ring
  rw [← Int.floor_add_fract (T ((c : ℝ) + y)), hfl_eq, flatFloorFin_coe, hfr y hy, hδ y hy]

/-- **`[BCY23, Lemma 4.1]` for `Dynamics.IntervalExchange`**: let `T : Dynamics.IntervalExchange d`
have integer total length `s` (`[0, s)`), discontinuities modulo `1` inside
`{-α, 0, α, ..., ℓ₀ α}` (`critPts α ℓ₀`), and modulo-`1` action `x ↦ Int.fract (x + α)`. If the
overlapping graph of its `s * (ℓ₀ + 2)` critical subintervals is connected, then `T` is both
ergodic and uniquely ergodic. -/
theorem lem41 {d : ℕ} (T : Dynamics.IntervalExchange d) {α : ℝ} (hα : Irrational α)
    (ℓ₀ s : ℕ) (hs : T.totalLength = (s : ℝ))
    (hdisc : ∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α ℓ₀)
    (hshift : ∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α))
    (hconn : (ietOverlappingGraph α ℓ₀ s T).Connected) :
    Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) ∧
      Ergodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain)
        (volume.comap Subtype.val) ∧
      IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain) := by
  have hDom_eq : T.domain = Ico 0 (s : ℝ) := by rw [T.domain_def, hs]
  let f : Fin (ℓ₀ + 2) → Fin s → Fin s := fun k c ↦ (lem41_piece T hα hs hdisc hshift c k).choose
  have hf_spec (k : Fin (ℓ₀ + 2)) (c : Fin s) (y : ℝ) (hy : y ∈ critInterval α ℓ₀ k) :
      T ((c : ℝ) + y) = (f k c : ℝ) + Int.fract (y + α) :=
    (lem41_piece T hα hs hdisc hshift c k).choose_spec y hy
  let σ : Fin (ℓ₀ + 2) → Equiv.Perm (Fin s) := fun k ↦ Equiv.ofBijective (f k)
    (Finite.injective_iff_bijective.mp fun c₁ c₂ hfc ↦ Fin.ext (by
      exact_mod_cast (add_right_cancel (T.injective_coe (by
        rw [hf_spec k c₁ _ (left_mem_critInterval hα ℓ₀ k),
          hf_spec k c₂ _ (left_mem_critInterval hα ℓ₀ k), hfc])) : (c₁ : ℝ) = (c₂ : ℝ))))
  have hT_eq_flat (x : ℝ) (hx : x ∈ Ico (0 : ℝ) (s : ℝ)) : T x = flatSheetIET α ℓ₀ s σ x := by
    dsimp [flatSheetIET]; rw [dite_eq_left hx]; let c : Fin s := flatFloorFin s hx
    have hx_split : x = (c : ℝ) + Int.fract x := by rw [flatFloorFin_coe, Int.floor_add_fract]
    conv_lhs => rw [hx_split]
    rw [hf_spec _ c _ (critIndex_spec hα ℓ₀ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩),
      show Int.fract (Int.fract x + α) = Int.fract (x + α) by conv_rhs => rw [hx_split, add_assoc,
        add_comm (c : ℝ), ← Int.cast_natCast (c : ℕ), Int.fract_add_intCast]]; rfl
  have hconn_flat : (ietOverlappingGraph α ℓ₀ s (flatSheetIET α ℓ₀ s σ)).Connected := by
    have hdir (a b : Fin s × Fin (ℓ₀ + 2)) :
        (∃ x ∈ flatCritInterval α ℓ₀ (a.1.1, a.2), T x ∈ flatCritInterval α ℓ₀ (b.1.1, b.2)) ↔
        (∃ x ∈ flatCritInterval α ℓ₀ (a.1.1, a.2),
          flatSheetIET α ℓ₀ s σ x ∈ flatCritInterval α ℓ₀ (b.1.1, b.2)) :=
      exists_congr fun x ↦ and_congr_right fun hx ↦ by
        have hc_le : ((a.1 : ℕ) + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast a.1.isLt
        rw [hT_eq_flat x ⟨(add_nonneg (Nat.cast_nonneg _) (critEndpoint_nonneg hα ℓ₀ _)).trans hx.1,
          hx.2.trans_le (by linarith [critEndpoint_le_one hα ℓ₀ a.2.succ])⟩]
    exact (show ietOverlappingGraph α ℓ₀ s T = ietOverlappingGraph α ℓ₀ s (flatSheetIET α ℓ₀ s σ)
      by ext u v; exact and_congr_right fun _ ↦ by rw [hdir u v, hdir v u]) ▸ hconn
  obtain ⟨_, hErgDom_f, hUE_f⟩ := lem41_flat hα hconn_flat
  let eDom : Ico (0 : ℝ) (s : ℝ) ≃ᵐ T.domain := setMeasEquiv hDom_eq.symm
  have hsemi : Function.Semiconj eDom
      (MapsTo.restrict (flatSheetIET α ℓ₀ s σ) _ _ (flatSheetIET_mapsTo σ))
      (MapsTo.restrict T T.domain T.domain T.mapsTo_domain) :=
    fun x ↦ Subtype.ext (hT_eq_flat x.1 x.2).symm
  have hErgDom := (measurePreserving_setMeasEquiv hDom_eq.symm).ergodic_of_ergodic_semiconj
    hErgDom_f ((T.measurable_coe.comp measurable_subtype_coe).subtype_mk) hsemi
  exact ⟨(measurePreserving_subtype_coe T.measurableSet_domain).ergodic_of_ergodic_semiconj
    hErgDom T.measurable_coe fun _ ↦ rfl, hErgDom,
    isUniquelyErgodic_of_measurableEquiv_semiconj eDom hsemi hUE_f⟩

/-- Identification of the unique invariant probability measure in `lem41` as normalized
Lebesgue measure `((s : ℝ≥0∞)⁻¹) • (volume.comap Subtype.val)` on `T.domain`. -/
theorem uniqueErgodicMeasure_lem41 {d : ℕ} (T : Dynamics.IntervalExchange d) {α : ℝ}
    (hα : Irrational α) (ℓ₀ s : ℕ) (hs : T.totalLength = (s : ℝ))
    (hdisc : ∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α ℓ₀)
    (hshift : ∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α))
    (hconn : (ietOverlappingGraph α ℓ₀ s T).Connected) :
    (lem41 T hα ℓ₀ s hs hdisc hshift hconn).2.2.uniqueErgodicMeasure =
      ((s : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ)) := by
  have hres := lem41 T hα ℓ₀ s hs hdisc hshift hconn
  have hprob : IsProbabilityMeasure
      (((s : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ))) := ⟨by
    rw [smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe T.measurableSet_domain).comap_apply,
      image_univ, Subtype.range_coe, T.domain_def, hs, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by
        exact_mod_cast (hs ▸ T.totalLength_pos : (0 : ℝ) < s).ne')) (ENNReal.natCast_ne_top s)]⟩
  exact (hres.2.2.eq_uniqueErgodicMeasure (hres.2.1.toMeasurePreserving.smul_measure _) hprob).symm

end Lem41AndIntervalExchangeBridge

section NonVacuityExample

/-- Joint intended-domain non-vacuity witness for `lem41`: an explicit 5-interval exchange `T` on
`[0, 2)` (`s = 2`) with irrational shift `α = 1 / √2` (`ℓ₀ = 1`), nonempty interior
discontinuities in `critPts α 1`, connected 6-vertex overlapping graph, and both ergodicity and
unique ergodicity. -/
theorem exists_nontrivial_lem41_example :
    ∃ (T : Dynamics.IntervalExchange 5) (α : ℝ),
      Irrational α ∧ 0 < α ∧ T.totalLength = (2 : ℕ) ∧
        (∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α 1) ∧
        (∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α)) ∧
        (ietOverlappingGraph α 1 2 T).Connected ∧ T.discontinuities.Nonempty ∧
        Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) ∧
        IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain) := by
  let α : ℝ := 1 / Real.sqrt 2; have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hα_pos : 0 < α := div_pos one_pos hsq_pos
  have hα_irr : Irrational α := by simpa [α, one_div] using irrational_sqrt_two.inv
  have hα_gt : (2 : ℝ) / 3 < α := (lt_div_iff₀ hsq_pos).mpr
    (by linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)])
  have hα_lt : α < (3 : ℝ) / 4 := (div_lt_iff₀ hsq_pos).mpr
    (by linarith [Real.lt_sqrt_of_sq_lt (by norm_num : ((4 : ℝ) / 3) ^ 2 < 2)])
  let len : Fin 5 → ℝ := ![1 - α, 2 * α - 1, 2 - 2 * α, 2 * α - 1, 1 - α]
  let π : Equiv.Perm (Fin 5) := ⟨![4, 2, 1, 0, 3], ![3, 2, 1, 4, 0], by decide, by decide⟩
  let T : Dynamics.IntervalExchange 5 :=
    ⟨by omega, len, fun i ↦ by fin_cases i <;> dsimp [len] <;> linarith, π⟩
  have hlen : T.totalLength = (2 : ℕ) := by
    rw [T.totalLength_def, Fin.sum_univ_five]; dsimp [T, len]; norm_num; ring
  have hp : ∀ j : Fin 6, T.partEndpoint j = ![0, 1 - α, α, 2 - α, 1 + α, 2] j := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact T.partEndpoint_zero
    | succ i ih => rw [T.partEndpoint_succ, ih]; fin_cases i <;> (dsimp [T, len]; ring)
  have hfr_α : Int.fract α = α := Int.fract_eq_self.mpr ⟨hα_pos.le, by linarith⟩
  have h1α_mem : 1 - α ∈ critPts α 1 :=
    ⟨-1, ⟨le_rfl, by omega⟩, by rw [fract_neg_one_mul hα_irr, hfr_α]⟩
  have hα_mem : α ∈ critPts α 1 := ⟨1, ⟨by omega, le_rfl⟩, by simp [hfr_α]⟩
  have hdisc : ∀ z ∈ T.discontinuities, Int.fract z ∈ critPts α 1 := by
    rintro z ⟨i, hi1, rfl⟩; fin_cases i <;> dsimp at hi1 ⊢ <;> rw [hp] <;> dsimp
    · simp at hi1
    · rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · rwa [hfr_α]
    · rw [show (2 - α : ℝ) = (1 - α) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; exact h1α_mem
    · rw [show (1 + α : ℝ) = α + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast, hfr_α]
      exact hα_mem
  have hπ (i : Fin 5) : T.perm i = ![4, 2, 1, 0, 3] i := by fin_cases i <;> rfl
  have htrans : ∀ i : Fin 5, T.translation i = ![α + 1, α, α - 1, α - 2, α - 1] i := fun i ↦ by
    rw [T.translation_def]; simp only [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases i <;> simp [hπ, T, len, Fin.lt_def] <;> ring
  have hshift : ∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α) := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
    have ⟨k, hk⟩ : ∃ k : ℤ, T.translation i = α + (k : ℝ) := by
      fin_cases i <;> rw [htrans]; exacts [⟨1, by push_cast; ring⟩, ⟨0, by simp⟩,
        ⟨-1, by push_cast; ring⟩, ⟨-2, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩]
    rw [T.apply_of_mem_subinterval hxi, hk, ← add_assoc, Int.fract_add_intCast]
  have hlt_ce {a b : Fin 4} (h : critEndpoint α 1 a < critEndpoint α 1 b) : a < b :=
    ((strictMono_critEndpoint hα_irr 1).lt_iff_lt (a := a) (b := b)).mp h
  have hce : ∀ k : Fin 4, critEndpoint α 1 k = ![0, 1 - α, α, 1] k := fun k ↦ by
    obtain ⟨j₁, hj₁⟩ : ∃ j : Fin 4, critEndpoint α 1 j = 1 - α :=
      Set.mem_range.mp ((range_critEndpoint hα_irr 1).symm ▸ mem_insert_of_mem _ h1α_mem)
    obtain ⟨j₂, hj₂⟩ : ∃ j : Fin 4, critEndpoint α 1 j = α :=
      Set.mem_range.mp ((range_critEndpoint hα_irr 1).symm ▸ mem_insert_of_mem _ hα_mem)
    have hce3 : critEndpoint α 1 3 = 1 := critEndpoint_last hα_irr 1
    have h01 := hlt_ce (a := 0) (b := j₁) (by rw [critEndpoint_zero hα_irr 1, hj₁]; linarith)
    have h12 := hlt_ce (a := j₁) (b := j₂) (by rw [hj₁, hj₂]; linarith)
    have h23 := hlt_ce (a := j₂) (b := 3) (by rw [hj₂, hce3]; linarith)
    fin_cases k <;> simp [critEndpoint_zero hα_irr 1, hce3,
      (show j₁ = 1 by omega) ▸ hj₁, (show j₂ = 2 by omega) ▸ hj₂]
  have hr_edge (u v : Fin 2 × Fin 3) (x : ℝ) (hne : u ≠ v) (i : Fin 5)
      (h : (u.1.1 : ℝ) + ![0, 1 - α, α, 1] u.2.castSucc ≤ x ∧
        x < (u.1.1 : ℝ) + ![0, 1 - α, α, 1] u.2.succ ∧
        ![0, 1 - α, α, 2 - α, 1 + α, 2] i.castSucc ≤ x ∧
        x < ![0, 1 - α, α, 2 - α, 1 + α, 2] i.succ ∧
        (v.1.1 : ℝ) + ![0, 1 - α, α, 1] v.2.castSucc ≤
          x + ![α + 1, α, α - 1, α - 2, α - 1] i ∧
        x + ![α + 1, α, α - 1, α - 2, α - 1] i < (v.1.1 : ℝ) + ![0, 1 - α, α, 1] v.2.succ) :
      (ietOverlappingGraph α 1 2 T).Reachable u v :=
    SimpleGraph.Adj.reachable ⟨hne, Or.inl ⟨x, by simpa [flatCritInterval, hce] using ⟨h.1, h.2.1⟩,
      by
        rw [T.apply_of_mem_subinterval
          (T.mem_subinterval_iff.mpr (by simpa [hp] using ⟨h.2.2.1, h.2.2.2.1⟩))]
        simpa [flatCritInterval, hce, htrans] using h.2.2.2.2⟩⟩
  have hconn : (ietOverlappingGraph α 1 2 T).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    have r12 := hr_edge (0, 0) (1, 2) 0 (by decide) 0
      (by dsimp; repeat' constructor <;> (norm_num; try linarith))
    have r11 := r12.trans (hr_edge (1, 2) (1, 1) (1 + α) (by decide) 4
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have r01 := r11.trans (hr_edge (1, 1) (0, 1) (3 - 2 * α) (by decide) 3
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have r10 := r01.trans (hr_edge (0, 1) (1, 0) (1 - α) (by decide) 1
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have r02 := r10.trans (hr_edge (1, 0) (0, 2) 1 (by decide) 2
      (by dsimp; repeat' constructor <;> (norm_num; try linarith)))
    have hr (w : Fin 2 × Fin 3) : (ietOverlappingGraph α 1 2 T).Reachable (0, 0) w := by
      rcases w with ⟨c, k⟩; fin_cases c <;> fin_cases k; exacts [.refl _, r01, r02, r10, r11, r12]
    exact (hr u).symm.trans (hr v)
  obtain ⟨hErg, _, hUE⟩ := lem41 T hα_irr 1 2 hlen hdisc hshift hconn
  exact ⟨T, α, hα_irr, hα_pos, hlen, hdisc, hshift, hconn,
    ⟨T.partEndpoint (1 : Fin 5).castSucc, ⟨1, le_rfl, rfl⟩⟩, hErg, hUE⟩

end NonVacuityExample

end Papers.arxiv_2404_00078

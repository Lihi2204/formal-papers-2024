module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09835.TroubledCells

/-!
# Conservative Cell Merging, EL CFL Gain, and Non-Intersection (`arXiv:2405.09835`)

Formalization (under standard Lean axioms) of conservative cell merging, local/global oscillation
CFL bounds,
Eulerian–Lagrangian factor-of-two CFL gain over `cflTimeStep`, unconditional post-merging
characteristic non-intersection (`postMerging_burgers_char_lt`), time-step and stencil-radius
sharpness witnesses, and explicit finite-grid partitioning with exact discrete total-mass
conservation (`sum_partitionByMergedInterfaces_mass`) from Section 3 of *A high-order
Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar nonlinear conservation
laws* by Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang
(`sec_ELRKFV_forward.tex`).

## Main declarations

- **Conservative merging & oscillation bounds**: `mergedCellAvg`, `mergedCellAvg_self`,
  `mergedCellAvg_five_cells`, `mergedCellMass_eq_sum`, `mergedCellAvg_const`,
  `mergedCellAvg_mem_Icc`, `elLocalWindowMax`, `elLocalWindowMin`, `elLocalWindowMax_Min_const`,
  `mem_Icc_elLocalWindowMin_Max`, `elLocalWindow_le_global`, `elGlobalLambda_le_local`.
- **Eulerian–Lagrangian CFL gain**: `two_mul_eulerianCFL_le_elGlobalTimeLimit`,
  `two_mul_cflTimeStep_le_elGlobalTimeLimit`, `two_mul_eulerianCFL_eq_elGlobalTimeLimit_symm`.
- **Post-merging non-intersection & sharpness**: `isMergedInterface`,
  `postMergingCell_dichotomy`, `postMerging_burgers_downstream_width_pos`,
  `postMerging_burgers_char_lt`, `postMerging_firstOrder_burgers_char_lt`,
  `postMerging_higherOrder_burgers_char_lt`,
  `downstream_width_fourCell_eq_zero_at_elGlobalTimeLimit`,
  `exists_postMerging_downstream_width_eq_zero_at_elGlobalTimeLimit`,
  `exists_threeCell_merge_downstream_width_neg`.
- **Finite-grid partitioning & mass conservation**: `partitionByMergedInterfaces`,
  `exists_cons_partitionByMergedInterfaces`, `partitionByMergedInterfaces_invariants`,
  `partitionByMergedInterfaces_outer_unmerged`, `nodup_partitionByMergedInterfaces`,
  `sum_map_Icc_partitionByMergedInterfaces`, `sum_partitionByMergedInterfaces_mass`,
  `sum_toFinset_partitionByMergedInterfaces_mass`.

## Source correspondence

- `sec_ELRKFV_forward.tex` (`\label{sec:ELRKFV_forward}`):
  - `\label{rem: timesteprestriction}` & `\label{eq: timeconstraint}` (lines 90–125):
    `mergedCellAvg`, `mergedCellMass_eq_sum`, `elLocalWindowMax`, `elLocalWindowMin`,
    `two_mul_eulerianCFL_le_elGlobalTimeLimit`, `two_mul_cflTimeStep_le_elGlobalTimeLimit`,
    `isMergedInterface`, `postMergingCell_dichotomy`, `postMerging_burgers_downstream_width_pos`,
    `postMerging_burgers_char_lt`, `downstream_width_fourCell_eq_zero_at_elGlobalTimeLimit`,
    `exists_postMerging_downstream_width_eq_zero_at_elGlobalTimeLimit`,
    `exists_threeCell_merge_downstream_width_neg`, `partitionByMergedInterfaces`,
    `sum_partitionByMergedInterfaces_mass`.

## Formalization notes

All results in this module hold unconditionally under the stated hypotheses; see
`Papers.arxiv_2405_09835.TroubledCells` for the disproof and sharp repair on Definition 3.2(1).
-/

@[expose] public section

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume

section MergingAndCFL

/-- Arithmetic cell average $\frac{1}{r - l + 1}\sum_{i = l}^r u_i$ over a merged block `[l, r]` of
uniform cells. -/
noncomputable def mergedCellAvg (u : ℤ → ℝ) (l r : ℤ) : ℝ :=
  (∑ i ∈ Finset.Icc l r, u i) / ((r - l + 1 : ℤ) : ℝ)

theorem mergedCellAvg_def (u : ℤ → ℝ) (l r : ℤ) :
    mergedCellAvg u l r = (∑ i ∈ Finset.Icc l r, u i) / ((r - l + 1 : ℤ) : ℝ) := rfl

@[simp, grind =]
theorem mergedCellAvg_self (u : ℤ → ℝ) (j : ℤ) : mergedCellAvg u j j = u j := by
  rw [mergedCellAvg_def, Finset.Icc_self, Finset.sum_singleton,
    show ((j - j + 1 : ℤ) : ℝ) = 1 by push_cast; ring, div_one]

/-- Five-cell merged average identity matching the Case 4 influence region `[j - 2, j + 2]`. -/
theorem mergedCellAvg_five_cells (u : ℤ → ℝ) (j : ℤ) :
    mergedCellAvg u (j - 2) (j + 2) =
      (u (j - 2) + u (j - 1) + u j + u (j + 1) + u (j + 2)) / 5 := by
  rw [mergedCellAvg_def, show ((j + 2 - (j - 2) + 1 : ℤ) : ℝ) = 5 by push_cast; ring]
  congr 1
  have hset : Finset.Icc (j - 2) (j + 2) =
      insert (j - 2) (insert (j - 1) (insert j (insert (j + 1) {j + 2}))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hset,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton]
  ring

/-- Exact discrete mass identity on a merged block `[l, r]` (`l ≤ r`): multiplying
`(r - l + 1) * dx` by `mergedCellAvg u l r` recovers the sum of uniform cell masses `dx * u i`. -/
theorem mergedCellMass_eq_sum (u : ℤ → ℝ) (dx : ℝ) {l r : ℤ} (hlr : l ≤ r) :
    ((r - l + 1 : ℤ) : ℝ) * dx * mergedCellAvg u l r = ∑ i ∈ Finset.Icc l r, dx * u i := by
  rw [mergedCellAvg_def]
  have hpos : (0 : ℝ) < ((r - l + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < r - l + 1)
  have hmul : ((r - l + 1 : ℤ) : ℝ) * dx *
      ((∑ i ∈ Finset.Icc l r, u i) / ((r - l + 1 : ℤ) : ℝ)) =
      dx * ∑ i ∈ Finset.Icc l r, u i := by field_simp [hpos.ne']
  rw [hmul, Finset.mul_sum]

/-- Averaging a constant state `c` over any nonempty merged block `[l, r]` (`l ≤ r`) preserves `c`.
-/
theorem mergedCellAvg_const {l r : ℤ} (hlr : l ≤ r) (c : ℝ) :
    mergedCellAvg (fun _ ↦ c) l r = c := by
  rw [mergedCellAvg_def, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have htoNat : (((r + 1 - l).toNat : ℕ) : ℝ) = ((r - l + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : ((r + 1 - l).toNat : ℤ) = r - l + 1)
  have hpos : (0 : ℝ) < ((r - l + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < r - l + 1)
  rw [htoNat, mul_div_cancel_left₀ c hpos.ne']

/-- Maximum-principle preservation of cell merging: if `b ≤ u i ≤ a` for all `i ∈ [l, r]` (`l ≤ r`),
then `b ≤ mergedCellAvg u l r ≤ a`. -/
theorem mergedCellAvg_mem_Icc {u : ℤ → ℝ} {b a : ℝ} {l r : ℤ} (hlr : l ≤ r)
    (hu : ∀ i ∈ Finset.Icc l r, b ≤ u i ∧ u i ≤ a) :
    b ≤ mergedCellAvg u l r ∧ mergedCellAvg u l r ≤ a := by
  have hpos : (0 : ℝ) < ((r - l + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < r - l + 1)
  have hcard : ((Finset.Icc l r).card : ℝ) = ((r - l + 1 : ℤ) : ℝ) := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : ((r + 1 - l).toNat : ℤ) = r - l + 1)
  rw [mergedCellAvg_def]
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · calc b * ((r - l + 1 : ℤ) : ℝ)
        = ∑ _i ∈ Finset.Icc l r, b := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
      _ ≤ ∑ i ∈ Finset.Icc l r, u i := Finset.sum_le_sum fun i hi ↦ (hu i hi).1
  · calc ∑ i ∈ Finset.Icc l r, u i
        ≤ ∑ _i ∈ Finset.Icc l r, a := Finset.sum_le_sum fun i hi ↦ (hu i hi).2
      _ = a * ((r - l + 1 : ℤ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- Local seven-cell stencil maximum $a_j = \max_{i \in [j-3, j+3]} u_i$. -/
def elLocalWindowMax (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (Finset.Icc (j - 3) (j + 3)).sup' ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ u

/-- Local seven-cell stencil minimum $b_j = \min_{i \in [j-3, j+3]} u_i$. -/
def elLocalWindowMin (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (Finset.Icc (j - 3) (j + 3)).inf' ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ u

theorem elLocalWindowMax_def (u : ℤ → ℝ) (j : ℤ) :
    elLocalWindowMax u j =
      (Finset.Icc (j - 3) (j + 3)).sup' ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ u := rfl

theorem elLocalWindowMin_def (u : ℤ → ℝ) (j : ℤ) :
    elLocalWindowMin u j =
      (Finset.Icc (j - 3) (j + 3)).inf' ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ u := rfl

/-- On a constant profile `c`, `elLocalWindowMax` and `elLocalWindowMin` both equal `c`. -/
theorem elLocalWindowMax_Min_const (c : ℝ) (j : ℤ) :
    elLocalWindowMax (fun _ ↦ c) j = c ∧ elLocalWindowMin (fun _ ↦ c) j = c := by
  have hj : j ∈ Finset.Icc (j - 3) (j + 3) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [elLocalWindowMax_def, elLocalWindowMin_def]
  exact ⟨le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' (fun _ : ℤ ↦ c) hj),
    le_antisymm (Finset.inf'_le (fun _ : ℤ ↦ c) hj) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)⟩

/-- Every cell value in `[j - 3, j + 3]` lies in `[elLocalWindowMin u j, elLocalWindowMax u j]`. -/
theorem mem_Icc_elLocalWindowMin_Max {u : ℤ → ℝ} {j i : ℤ}
    (hi : i ∈ Finset.Icc (j - 3) (j + 3)) :
    elLocalWindowMin u j ≤ u i ∧ u i ≤ elLocalWindowMax u j :=
  ⟨Finset.inf'_le u hi, Finset.le_sup' u hi⟩

/-- Comparison between local and global oscillation bounds on `[j - 3, j + 3]`. -/
theorem elLocalWindow_le_global {u : ℤ → ℝ} {a b : ℝ} {j : ℤ}
    (hu : ∀ i ∈ Finset.Icc (j - 3) (j + 3), b ≤ u i ∧ u i ≤ a) :
    b ≤ elLocalWindowMin u j ∧ elLocalWindowMax u j ≤ a ∧
      elLocalWindowMax u j - elLocalWindowMin u j ≤ a - b := by
  have hmin : b ≤ elLocalWindowMin u j := Finset.le_inf' _ _ fun i hi ↦ (hu i hi).1
  have hmax : elLocalWindowMax u j ≤ a := Finset.sup'_le _ _ fun i hi ↦ (hu i hi).2
  exact ⟨hmin, hmax, by linarith⟩

/-- When `b ≤ u i ≤ a` on `[j - 3, j + 3]` and the local seven-cell window is non-constant, the
local EL ratio `4 / (a_j - b_j)` is at least as permissive as `elGlobalLambda a b`. -/
theorem elGlobalLambda_le_local {u : ℤ → ℝ} {a b : ℝ} {j : ℤ}
    (hu : ∀ i ∈ Finset.Icc (j - 3) (j + 3), b ≤ u i ∧ u i ≤ a)
    (hloc : elLocalWindowMin u j < elLocalWindowMax u j) :
    elGlobalLambda a b ≤ 4 / (elLocalWindowMax u j - elLocalWindowMin u j) := by
  obtain ⟨_, _, hdiff⟩ := elLocalWindow_le_global hu
  rw [elGlobalLambda_def]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hdiff

/-- Eulerian–Lagrangian CFL gain for Burgers' equation on `[b, a]` (`b < a`, `0 < dx`): the maximum
wave speed `max |a| |b|` is strictly positive and the allowable EL time-step limit
`elGlobalLambda a b * dx = (4 / (a - b)) * dx` is at least twice the standard unit-Courant Eulerian
CFL limit `dx / max |a| |b|`. -/
theorem two_mul_eulerianCFL_le_elGlobalTimeLimit {a b dx : ℝ} (hab : b < a) (hdx : 0 < dx) :
    0 < max |a| |b| ∧ 2 * (dx / max |a| |b|) ≤ elGlobalLambda a b * dx := by
  have hmax : 0 < max |a| |b| := by
    by_contra hle; push Not at hle
    have ha : a = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left |a| |b|).trans hle) (abs_nonneg a))
    have hb : b = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_right |a| |b|).trans hle) (abs_nonneg b))
    linarith
  refine ⟨hmax, ?_⟩
  have ha_le : a ≤ max |a| |b| := (le_abs_self a).trans (le_max_left |a| |b|)
  have hb_le : -b ≤ max |a| |b| := (neg_le_abs b).trans (le_max_right |a| |b|)
  rw [elGlobalLambda_def]
  have hratio : 2 / max |a| |b| ≤ 4 / (a - b) := by
    rw [div_le_div_iff₀ hmax (by linarith)]; linarith
  calc 2 * (dx / max |a| |b|)
      = (2 / max |a| |b|) * dx := by ring
    _ ≤ (4 / (a - b)) * dx := mul_le_mul_of_nonneg_right hratio hdx.le

/-- Connection with `cflTimeStep` from `LaxFriedrichs`: for any Courant number `ν ≤ 1`, `b < a`, and
`0 < dx`, twice `cflTimeStep ν dx (max |a| |b|)` never exceeds `elGlobalLambda a b * dx`. -/
theorem two_mul_cflTimeStep_le_elGlobalTimeLimit {ν a b dx : ℝ} (hν : ν ≤ 1) (hab : b < a)
    (hdx : 0 < dx) :
    2 * cflTimeStep ν dx (max |a| |b|) ≤ elGlobalLambda a b * dx := by
  obtain ⟨hmax, hbound⟩ := two_mul_eulerianCFL_le_elGlobalTimeLimit hab hdx
  rw [cflTimeStep_def]
  linarith [div_le_div_of_nonneg_right (by nlinarith : ν * dx ≤ dx) hmax.le]

/-- Tightness of the factor `2` in the Eulerian–Lagrangian CFL gain on symmetric intervals
`[-a, a]` with `0 < a`. -/
theorem two_mul_eulerianCFL_eq_elGlobalTimeLimit_symm {a : ℝ} (ha : 0 < a) (dx : ℝ) :
    2 * (dx / max |a| |-a|) = elGlobalLambda a (-a) * dx := by
  rw [abs_neg, max_self, abs_of_pos ha, elGlobalLambda_def]
  have hne : a ≠ 0 := ha.ne'; field_simp; ring

/-- Predicate asserting that cell interface $x_{k + 1/2}$ between uniform cells `k` and `k + 1` is
merged because both `k` and `k + 1` lie inside the influence region of some `j ∈ etc`. -/
def isMergedInterface (etc : Finset ℤ) (u : ℤ → ℝ) (θ a b : ℝ) (k : ℤ) : Prop :=
  ∃ j ∈ etc, k ∈ influenceRegionWith u θ a b j ∧ (k + 1) ∈ influenceRegionWith u θ a b j

theorem isMergedInterface_def (etc : Finset ℤ) (u : ℤ → ℝ) (θ a b : ℝ) (k : ℤ) :
    isMergedInterface etc u θ a b k =
      (∃ j ∈ etc, k ∈ influenceRegionWith u θ a b j ∧
        (k + 1) ∈ influenceRegionWith u θ a b j) := rfl

@[simp, grind =]
theorem isMergedInterface_iff (etc : Finset ℤ) (u : ℤ → ℝ) (θ a b : ℝ) (k : ℤ) :
    isMergedInterface etc u θ a b k ↔
      ∃ j ∈ etc, k ∈ influenceRegionWith u θ a b j ∧
        (k + 1) ∈ influenceRegionWith u θ a b j := Iff.rfl

/-- Post-merging cell dichotomy: any contiguous block `[l, r]` (`l ≤ r`) bounded by unmerged outer
interfaces `l - 1` and `r`, with merged internal interfaces `Ico l r` and neighbor-covered troubled
cells, is either a single untroubled uniform cell (`l = r ∧ ¬ IsTroubledCellWith u θ l`) or a merged
macro-cell spanning at least `4` uniform cells (`4 ≤ r - l + 1`). -/
theorem postMergingCell_dichotomy {etc : Finset ℤ} {u : ℤ → ℝ} {θ a b : ℝ} {l r : ℤ}
    (hlr : l ≤ r) (hLeft : ¬ isMergedInterface etc u θ a b (l - 1))
    (hRight : ¬ isMergedInterface etc u θ a b r)
    (hInt : ∀ k ∈ Finset.Ico l r, isMergedInterface etc u θ a b k)
    (hCov : ∀ i ∈ Finset.Icc l r, IsTroubledCellWith u θ i → i ∈ etc ∨ (i - 1) ∈ etc) :
    (l = r ∧ ¬ IsTroubledCellWith u θ l) ∨ 4 ≤ r - l + 1 := by
  rcases eq_or_lt_of_le hlr with rfl | hlt
  · left
    refine ⟨rfl, fun ht ↦ ?_⟩
    rcases hCov l (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) ht with hmem | hpred
    · exact hRight ⟨l, hmem,
        core_subset_influenceRegionWith u θ a b l (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        core_subset_influenceRegionWith u θ a b l (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
    · exact hLeft ⟨l - 1, hpred,
        core_subset_influenceRegionWith u θ a b (l - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        core_subset_influenceRegionWith u θ a b (l - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  · right
    obtain ⟨j, hj_mem, hl_in, hl1_in⟩ := hInt l (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
    rw [mem_influenceRegionWith_iff] at hl_in hl1_in
    obtain ⟨_, _, hspan, _⟩ := influenceEndpoints_bounds u θ a b j
    have hL_eq : influenceLeftWith u θ a b j = l := by
      by_contra hne
      exact hLeft ⟨j, hj_mem,
        (mem_influenceRegionWith_iff u θ a b j (l - 1)).mpr ⟨by omega, by omega⟩,
        (mem_influenceRegionWith_iff u θ a b j (l - 1 + 1)).mpr ⟨by omega, by omega⟩⟩
    by_contra hsmall; push Not at hsmall
    exact hRight ⟨j, hj_mem,
      (mem_influenceRegionWith_iff u θ a b j r).mpr ⟨by omega, by omega⟩,
      (mem_influenceRegionWith_iff u θ a b j (r + 1)).mpr ⟨by omega, by omega⟩⟩

/-- Main post-merging Burgers downstream width positivity theorem: under `b < a`, `b ≤ u i ≤ a` for
all `i`, `0 < dx`, `0 ≤ dt < elGlobalLambda a b * dx`, and any threshold
`θ ≤ 2 / elGlobalLambda a b` (covering both first-order `θ = 2 / elGlobalLambda a b` and
higher-order `θ = 1 / elGlobalLambda a b`), every post-merging cell `[l, r]` has strictly positive
downstream width at `dt`. -/
theorem postMerging_burgers_downstream_width_pos {etc : Finset ℤ} {u : ℤ → ℝ} {θ a b dx dt : ℝ}
    {l r : ℤ} (hab : b < a) (hu : ∀ i : ℤ, b ≤ u i ∧ u i ≤ a) (hdx : 0 < dx)
    (hdt0 : 0 ≤ dt) (hdt : dt < elGlobalLambda a b * dx)
    (hθ : θ ≤ 2 / elGlobalLambda a b) (hlr : l ≤ r)
    (hLeft : ¬ isMergedInterface etc u θ a b (l - 1))
    (hRight : ¬ isMergedInterface etc u θ a b r)
    (hInt : ∀ k ∈ Finset.Ico l r, isMergedInterface etc u θ a b k)
    (hCov : ∀ i ∈ Finset.Icc l r, IsTroubledCellWith u θ i → i ∈ etc ∨ (i - 1) ∈ etc) :
    0 < (cellRightEdge dx r + (u r + u (r + 1)) / 2 * dt) -
      (cellLeftEdge dx l + (u (l - 1) + u l) / 2 * dt) := by
  have hθ_bound : θ ≤ (a - b) / 2 := by rwa [two_div_elGlobalLambda hab] at hθ
  have hdt_prod : (a - b) * dt < 4 * dx := by
    rw [elGlobalLambda_def] at hdt
    have hmul := mul_lt_mul_of_pos_left hdt (by linarith : 0 < a - b)
    have hne : a - b ≠ 0 := by linarith
    have hrhs : (a - b) * (4 / (a - b) * dx) = 4 * dx := by field_simp
    linarith
  rcases postMergingCell_dichotomy hlr hLeft hRight hInt hCov with ⟨rfl, hnot⟩ | hfour
  · have hn1 : ¬ IsTroubledTypeIWith u θ l := fun h1 ↦ hnot (Or.inl h1)
    rw [isTroubledTypeIWith_iff] at hn1
    have hsub := cellRightEdge_sub_cellLeftEdge dx l
    have hvel_dt : -((a - b) / 4) * dt ≤ (u (l + 1) - u (l - 1)) / 2 * dt :=
      mul_le_mul_of_nonneg_right (by linarith) hdt0
    linarith
  · rw [cellRightEdge_def, cellLeftEdge_def]
    have hwidth : 4 * dx ≤ (((r : ℝ) + 1 / 2) - ((l : ℝ) - 1 / 2)) * dx := by
      have h4 : (4 : ℝ) ≤ ((r - l + 1 : ℤ) : ℝ) := by exact_mod_cast hfour
      push_cast at h4
      exact mul_le_mul_of_nonneg_right (by linarith) hdx.le
    have hvdiff : -(a - b) * dt ≤ ((u r + u (r + 1)) / 2 - (u (l - 1) + u l) / 2) * dt :=
      mul_le_mul_of_nonneg_right
        (by linarith [(hu r).1, (hu (r + 1)).1, (hu (l - 1)).2, (hu l).2]) hdt0
    linarith

/-- Unconditional characteristic non-intersection across `[tCurr, tCurr + dt]`: the left and right
linear approximate characteristics of every post-merging cell `[l, r]` remain strictly ordered at
every intermediate time `t ∈ Set.Icc tCurr (tCurr + dt)`. -/
theorem postMerging_burgers_char_lt {etc : Finset ℤ} {u : ℤ → ℝ} {θ a b dx dt tCurr t : ℝ}
    {l r : ℤ} (hab : b < a) (hu : ∀ i : ℤ, b ≤ u i ∧ u i ≤ a) (hdx : 0 < dx)
    (hdt : dt < elGlobalLambda a b * dx) (hθ : θ ≤ 2 / elGlobalLambda a b)
    (ht : t ∈ Set.Icc tCurr (tCurr + dt)) (hlr : l ≤ r)
    (hLeft : ¬ isMergedInterface etc u θ a b (l - 1))
    (hRight : ¬ isMergedInterface etc u θ a b r)
    (hInt : ∀ k ∈ Finset.Ico l r, isMergedInterface etc u θ a b k)
    (hCov : ∀ i ∈ Finset.Icc l r, IsTroubledCellWith u θ i → i ∈ etc ∨ (i - 1) ∈ etc) :
    cellLeftEdge dx l + (u (l - 1) + u l) / 2 * (t - tCurr) <
      cellRightEdge dx r + (u r + u (r + 1)) / 2 * (t - tCurr) := by
  rw [Set.mem_Icc] at ht
  linarith [postMerging_burgers_downstream_width_pos hab hu hdx (by linarith : 0 ≤ t - tCurr)
    (by linarith : t - tCurr < elGlobalLambda a b * dx) hθ hlr hLeft hRight hInt hCov]

/-- First-order (`θ = 2 / elGlobalLambda a b`) specialization of post-merging Burgers characteristic
non-intersection on `[tCurr, tCurr + dt]`. -/
theorem postMerging_firstOrder_burgers_char_lt {etc : Finset ℤ} {u : ℤ → ℝ}
    {a b dx dt tCurr t : ℝ} {l r : ℤ} (hab : b < a) (hu : ∀ i : ℤ, b ≤ u i ∧ u i ≤ a)
    (hdx : 0 < dx) (hdt : dt < elGlobalLambda a b * dx)
    (ht : t ∈ Set.Icc tCurr (tCurr + dt)) (hlr : l ≤ r)
    (hLeft : ¬ isMergedInterface etc u (2 / elGlobalLambda a b) a b (l - 1))
    (hRight : ¬ isMergedInterface etc u (2 / elGlobalLambda a b) a b r)
    (hInt : ∀ k ∈ Finset.Ico l r, isMergedInterface etc u (2 / elGlobalLambda a b) a b k)
    (hCov : ∀ i ∈ Finset.Icc l r, IsTroubledCell u (elGlobalLambda a b) i →
      i ∈ etc ∨ (i - 1) ∈ etc) :
    cellLeftEdge dx l + (u (l - 1) + u l) / 2 * (t - tCurr) <
      cellRightEdge dx r + (u r + u (r + 1)) / 2 * (t - tCurr) :=
  postMerging_burgers_char_lt hab hu hdx hdt le_rfl ht hlr hLeft hRight hInt hCov

/-- Higher-order (`θ = 1 / elGlobalLambda a b`) specialization of post-merging Burgers
characteristic non-intersection on `[tCurr, tCurr + dt]`. -/
theorem postMerging_higherOrder_burgers_char_lt {etc : Finset ℤ} {u : ℤ → ℝ}
    {a b dx dt tCurr t : ℝ} {l r : ℤ} (hab : b < a) (hu : ∀ i : ℤ, b ≤ u i ∧ u i ≤ a)
    (hdx : 0 < dx) (hdt : dt < elGlobalLambda a b * dx)
    (ht : t ∈ Set.Icc tCurr (tCurr + dt)) (hlr : l ≤ r)
    (hLeft : ¬ isMergedInterface etc u (1 / elGlobalLambda a b) a b (l - 1))
    (hRight : ¬ isMergedInterface etc u (1 / elGlobalLambda a b) a b r)
    (hInt : ∀ k ∈ Finset.Ico l r, isMergedInterface etc u (1 / elGlobalLambda a b) a b k)
    (hCov : ∀ i ∈ Finset.Icc l r, IsHigherOrderTroubledCell u (elGlobalLambda a b) i →
      i ∈ etc ∨ (i - 1) ∈ etc) :
    cellLeftEdge dx l + (u (l - 1) + u l) / 2 * (t - tCurr) <
      cellRightEdge dx r + (u r + u (r + 1)) / 2 * (t - tCurr) :=
  postMerging_burgers_char_lt hab hu hdx hdt
    (div_le_div_of_nonneg_right (by norm_num) (elGlobalLambda_pos hab).le)
    ht hlr hLeft hRight hInt hCov

/-- Time-step sharpness on four-cell merged blocks `[l, l + 3]`: for any `b < a` and profile
achieving `a` on `{l - 1, l}` and `b` on `{l + 3, l + 4}`, at `dt = elGlobalLambda a b * dx` the
four-cell downstream width vanishes (`= 0`). -/
theorem downstream_width_fourCell_eq_zero_at_elGlobalTimeLimit {u : ℤ → ℝ} {a b dx : ℝ} {l : ℤ}
    (hab : b < a) (ul1 : u (l - 1) = a) (ul0 : u l = a)
    (ur0 : u (l + 3) = b) (ur1 : u (l + 3 + 1) = b) :
    (cellRightEdge dx (l + 3) + (u (l + 3) + u (l + 3 + 1)) / 2 * (elGlobalLambda a b * dx)) -
      (cellLeftEdge dx l + (u (l - 1) + u l) / 2 * (elGlobalLambda a b * dx)) = 0 := by
  rw [cellRightEdge_def, cellLeftEdge_def, elGlobalLambda_def, ul1, ul0, ur0, ur1]
  have hne : a - b ≠ 0 := by linarith
  push_cast; field_simp; ring

/-- End-to-end post-merging sharpness at `dt = elGlobalLambda a b * dx`: there exists a profile `u`
attaining both bounds `b = -2` and `a = 2` with zero troubled cells (`etc = ∅`) whose downstream
width on cell `0` hits `0` at `dt = elGlobalLambda a b * dx`. -/
theorem exists_postMerging_downstream_width_eq_zero_at_elGlobalTimeLimit :
    ∃ (a b dx : ℝ) (u : ℤ → ℝ),
      b < a ∧ 0 < dx ∧ (∀ i : ℤ, b ≤ u i ∧ u i ≤ a) ∧
      (∀ i : ℤ, ¬ IsTroubledCell u (elGlobalLambda a b) i) ∧
      (cellRightEdge dx 0 + (u 0 + u (0 + 1)) / 2 * (elGlobalLambda a b * dx)) -
        (cellLeftEdge dx 0 + (u (0 - 1) + u 0) / 2 * (elGlobalLambda a b * dx)) = 0 := by
  let u : ℤ → ℝ := fun i ↦ if i ≤ -1 then 2 else if i ≤ 1 then 0 else -2
  refine ⟨2, -2, 1, u, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i
    by_cases h1 : i ≤ -1; · simp [u, h1]
    by_cases h2 : i ≤ 1 <;> simp [u, h1, h2]
  · intro i
    rw [isTroubledCell_iff, two_div_elGlobalLambda (by norm_num), isTroubledCellWith_iff_jump]
    push Not
    have hstep : ∀ k : ℤ, u k - u (k + 1) ≤ 2 ∧ u (k - 1) - u (k + 1) ≤ 2 := by
      intro k; dsimp only [u]; split_ifs <;> norm_num <;> omega
    obtain ⟨hs1, hs2⟩ := hstep i
    obtain ⟨hs3, _⟩ := hstep (i - 1)
    rw [show i - 1 + 1 = i by ring] at hs3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [cellRightEdge_def, cellLeftEdge_def, elGlobalLambda_def]; norm_num [u]

/-- Stencil-radius sharpness (`m = 1` vs `m = 2`): under `b = -2`, `a = 2`, `dx = 1`, and strict
time-step `dt = 7 / 8 < elGlobalLambda a b * dx`, merging only the three-cell (`m = 1`) stencil
`[-1, 1]` around the isolated effective troubled cell `0` of a Riemann shock yields strictly
negative downstream width (`< 0`), whereas the five-cell (`m = 2`) merge `[-2, 2]` has strictly
positive downstream width (`> 0`). -/
theorem exists_threeCell_merge_downstream_width_neg :
    ∃ (a b dx dt : ℝ) (u : ℤ → ℝ),
      b < a ∧ 0 < dx ∧ 0 < dt ∧ dt < elGlobalLambda a b * dx ∧
      (∀ i : ℤ, b ≤ u i ∧ u i ≤ a) ∧
      0 ∈ effectiveTroubledCells u (elGlobalLambda a b) (-2) 5 ∧
      (cellRightEdge dx 1 + (u 1 + u (1 + 1)) / 2 * dt) -
        (cellLeftEdge dx (-1) + (u (-1 - 1) + u (-1)) / 2 * dt) < 0 ∧
      0 < (cellRightEdge dx 2 + (u 2 + u (2 + 1)) / 2 * dt) -
        (cellLeftEdge dx (-2) + (u (-2 - 1) + u (-2)) / 2 * dt) := by
  let u : ℤ → ℝ := fun i ↦ if i ≤ 0 then 2 else -2
  refine ⟨2, -2, 1, 7 / 8, u, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [elGlobalLambda_def]; norm_num
  · intro i; by_cases hi : i ≤ 0 <;> simp [u, hi]
  · rw [effectiveTroubledCells_def, two_div_elGlobalLambda (by norm_num),
      show ((2 : ℝ) - -2) / 2 = 2 by norm_num]
    have hnt_m2 : ¬ IsTroubledCellWith u 2 (-2) := by
      rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have hnt_m1 : ¬ IsTroubledCellWith u 2 (-1) := by
      rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have ht0 : IsTroubledCellWith u 2 0 := by rw [isTroubledCellWith_iff_jump]; norm_num [u]
    have hs1 : effectiveTroubledCellsWith u 2 (-2) 5 =
        effectiveTroubledCellsWith u 2 (-2 + 1) 4 :=
      effectiveTroubledCellsWith_succ_of_neg hnt_m2 4
    have hs2 : effectiveTroubledCellsWith u 2 (-1) 4 =
        effectiveTroubledCellsWith u 2 (-1 + 1) 3 :=
      effectiveTroubledCellsWith_succ_of_neg hnt_m1 3
    have hs3 : effectiveTroubledCellsWith u 2 0 3 = 0 :: effectiveTroubledCellsWith u 2 (0 + 2) 1 :=
      effectiveTroubledCellsWith_add_two_of_pos ht0 1
    rw [hs1, show (-2 : ℤ) + 1 = -1 by norm_num, hs2, show (-1 : ℤ) + 1 = 0 by norm_num, hs3]
    exact List.mem_cons_self
  · rw [cellRightEdge_def, cellLeftEdge_def]; norm_num [u]
  · rw [cellRightEdge_def, cellLeftEdge_def]; norm_num [u]

/-- Explicit finite-grid partitioning of `Finset.Icc l₀ (l₀ + n)` into contiguous post-merging
blocks `(l, r)` determined by a decidable merged-interface predicate `isMerged`. -/
def partitionByMergedInterfaces (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (l₀ : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(l₀, l₀)]
  | n + 1 =>
    let tail := partitionByMergedInterfaces isMerged (l₀ + 1) n
    if isMerged l₀ then
      match tail with
      | [] => [(l₀, l₀ + (n : ℤ) + 1)]
      | (_, r₁) :: rest => (l₀, r₁) :: rest
    else (l₀, l₀) :: tail

theorem partitionByMergedInterfaces_def (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (l₀ : ℤ) (n : ℕ) :
    partitionByMergedInterfaces isMerged l₀ n = match n with
      | 0 => [(l₀, l₀)]
      | m + 1 =>
        let tail := partitionByMergedInterfaces isMerged (l₀ + 1) m
        if isMerged l₀ then
          match tail with
          | [] => [(l₀, l₀ + (m : ℤ) + 1)]
          | (_, r₁) :: rest => (l₀, r₁) :: rest
        else (l₀, l₀) :: tail := by cases n <;> rfl

@[simp, grind =]
theorem partitionByMergedInterfaces_zero (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (l₀ : ℤ) : partitionByMergedInterfaces isMerged l₀ 0 = [(l₀, l₀)] := rfl

@[simp, grind =]
theorem partitionByMergedInterfaces_succ_of_not_merged (isMerged : ℤ → Prop)
    [DecidablePred isMerged] {l₀ : ℤ} (h : ¬ isMerged l₀) (n : ℕ) :
    partitionByMergedInterfaces isMerged l₀ (n + 1) =
      (l₀, l₀) :: partitionByMergedInterfaces isMerged (l₀ + 1) n := by
  rw [partitionByMergedInterfaces_def]; simp only [h, ↓reduceIte]

/-- Structural head decomposition of `partitionByMergedInterfaces`: for every `l₀` and `n`, the
partition starts with a block `(l₀, r₁)` satisfying `l₀ ≤ r₁ ≤ l₀ + n`. -/
theorem exists_cons_partitionByMergedInterfaces (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (l₀ : ℤ) (n : ℕ) :
    ∃ r₁ rest, partitionByMergedInterfaces isMerged l₀ n = (l₀, r₁) :: rest ∧
      l₀ ≤ r₁ ∧ r₁ ≤ l₀ + (n : ℤ) := by
  induction n generalizing l₀ with
  | zero => exact ⟨l₀, [], rfl, le_rfl, by omega⟩
  | succ m ih =>
    obtain ⟨r₁, rest, htail, hlo, hhi⟩ := ih (l₀ + 1)
    rw [partitionByMergedInterfaces_def]; dsimp only; rw [htail]
    by_cases hm : isMerged l₀ <;> simp only [hm, ↓reduceIte]
    · exact ⟨r₁, rest, rfl, by omega, by omega⟩
    · exact ⟨l₀, (l₀ + 1, r₁) :: rest, rfl, le_rfl, by omega⟩

/-- Structural invariants of `partitionByMergedInterfaces`: every block `(l, r)` has `l ≤ r`, lies
in `[l₀, l₀ + n]`, has all internal interfaces `Ico l r` merged, and consecutive blocks are
contiguous (`p.2 + 1 = q.1`) across unmerged interfaces (`¬ isMerged p.2`). -/
theorem partitionByMergedInterfaces_invariants (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (l₀ : ℤ) (n : ℕ) :
    (∀ p ∈ partitionByMergedInterfaces isMerged l₀ n,
      p.1 ≤ p.2 ∧ l₀ ≤ p.1 ∧ p.2 ≤ l₀ + (n : ℤ) ∧ ∀ k ∈ Finset.Ico p.1 p.2, isMerged k) ∧
    List.IsChain (fun p q ↦ p.2 + 1 = q.1 ∧ ¬ isMerged p.2)
      (partitionByMergedInterfaces isMerged l₀ n) := by
  induction n generalizing l₀ with
  | zero =>
    refine ⟨fun p hp ↦ ?_, .singleton (l₀, l₀)⟩
    rw [partitionByMergedInterfaces_zero, List.mem_singleton] at hp
    subst hp
    refine ⟨le_rfl, le_rfl, by omega, fun k hk ↦ ?_⟩
    simp at hk
  | succ m ih =>
    obtain ⟨r₁, rest, htail, _, _⟩ := exists_cons_partitionByMergedInterfaces isMerged (l₀ + 1) m
    obtain ⟨hmem_ih, hchain_ih⟩ := ih (l₀ + 1)
    rw [htail] at hmem_ih hchain_ih
    rw [partitionByMergedInterfaces_def]; dsimp only; rw [htail]
    by_cases hm : isMerged l₀ <;> simp only [hm, ↓reduceIte]
    · have hhead := hmem_ih (l₀ + 1, r₁) List.mem_cons_self
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hrest
        · refine ⟨by omega, le_rfl, by omega, fun k hk ↦ ?_⟩
          rw [Finset.mem_Ico] at hk
          rcases eq_or_lt_of_le hk.1 with rfl | hgt
          · exact hm
          · exact hhead.2.2.2 k (Finset.mem_Ico.mpr ⟨by omega, hk.2⟩)
        · obtain ⟨h1, h2, h3, h4⟩ := hmem_ih p (List.mem_cons_of_mem _ hrest)
          exact ⟨h1, by omega, by omega, h4⟩
      · cases rest with
        | nil => exact .singleton (l₀, r₁)
        | cons q qs =>
          rw [List.isChain_cons_cons] at hchain_ih ⊢
          exact hchain_ih
    · refine ⟨fun p hp ↦ ?_, .cons_cons ⟨rfl, hm⟩ hchain_ih⟩
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨le_rfl, le_rfl, by omega, by simp⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hmem_ih p hrest
        exact ⟨h1, by omega, by omega, h4⟩

/-- Outer-boundary unmerged invariance: when `l₀ - 1` and `l₀ + n` are unmerged, every block
`p ∈ partitionByMergedInterfaces isMerged l₀ n` satisfies `¬ isMerged (p.1 - 1) ∧ ¬ isMerged p.2`.
-/
theorem partitionByMergedInterfaces_outer_unmerged (isMerged : ℤ → Prop) [DecidablePred isMerged]
    {l₀ : ℤ} {n : ℕ} (hLeft : ¬ isMerged (l₀ - 1)) (hRight : ¬ isMerged (l₀ + (n : ℤ))) :
    ∀ p ∈ partitionByMergedInterfaces isMerged l₀ n,
      ¬ isMerged (p.1 - 1) ∧ ¬ isMerged p.2 := by
  suffices haux : ∀ (a : ℤ) (k : ℕ), ¬ isMerged (a + (k : ℤ)) →
      ∀ r₁ rest, partitionByMergedInterfaces isMerged a k = (a, r₁) :: rest →
        ¬ isMerged r₁ ∧ ∀ q ∈ rest, ¬ isMerged (q.1 - 1) ∧ ¬ isMerged q.2 by
    obtain ⟨r₁, rest, hEq, _, _⟩ := exists_cons_partitionByMergedInterfaces isMerged l₀ n
    obtain ⟨hr₁, hrest⟩ := haux l₀ n hRight r₁ rest hEq
    rw [hEq]; intro p hp
    rcases List.mem_cons.mp hp with rfl | hq
    · exact ⟨hLeft, hr₁⟩
    · exact hrest p hq
  intro a k
  induction k generalizing a with
  | zero =>
    intro hR r₁ rest hEq
    rw [partitionByMergedInterfaces_zero, List.cons.injEq] at hEq
    obtain ⟨hpair, rfl⟩ := hEq
    have hr : r₁ = a := (Prod.mk.inj hpair).2.symm; subst hr
    exact ⟨by simpa using hR, by simp⟩
  | succ m ih =>
    intro hR r₁ rest hEq
    obtain ⟨r₂, rest₂, htail, _, _⟩ := exists_cons_partitionByMergedInterfaces isMerged (a + 1) m
    have hR' : ¬ isMerged (a + 1 + (m : ℤ)) := by
      rwa [show a + 1 + (m : ℤ) = a + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
    obtain ⟨hr₂, hrest₂⟩ := ih (a + 1) hR' r₂ rest₂ htail
    rw [partitionByMergedInterfaces_def] at hEq; dsimp only at hEq; rw [htail] at hEq
    by_cases hm : isMerged a <;> simp only [hm, ↓reduceIte, List.cons.injEq] at hEq
    · obtain ⟨hpair, rfl⟩ := hEq
      have hr : r₁ = r₂ := (Prod.mk.inj hpair).2.symm; subst hr
      exact ⟨hr₂, hrest₂⟩
    · obtain ⟨hpair, rfl⟩ := hEq
      have hr : r₁ = a := (Prod.mk.inj hpair).2.symm; subst hr
      refine ⟨hm, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [show r₁ + 1 - 1 = r₁ by ring]; exact ⟨hm, hr₂⟩
      · exact hrest₂ q hq'

/-- Strict left-endpoint ordering and `List.Nodup` of `partitionByMergedInterfaces`. -/
theorem nodup_partitionByMergedInterfaces (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (l₀ : ℤ) (n : ℕ) : (partitionByMergedInterfaces isMerged l₀ n).Nodup := by
  obtain ⟨hmem, hchain⟩ := partitionByMergedInterfaces_invariants isMerged l₀ n
  suffices hpw : ∀ L : List (ℤ × ℤ),
      (∀ p ∈ L, p.1 ≤ p.2) → List.IsChain (fun p q ↦ p.2 + 1 = q.1 ∧ ¬ isMerged p.2) L →
        List.Pairwise (fun p q ↦ p.1 < q.1) L by
    exact (hpw _ (fun p hp ↦ (hmem p hp).1) hchain).imp fun hlt hEq ↦ by
      rw [hEq] at hlt; exact lt_irrefl _ hlt
  intro L
  induction L with
  | nil => simp
  | cons x xs ih =>
    intro hle hc; rw [List.pairwise_cons]
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.isChain_cons_cons] at hc
      have hx : x.1 ≤ x.2 := hle x List.mem_cons_self
      have hpw_tail := ih (fun p hp ↦ hle p (List.mem_cons_of_mem x hp)) hc.2
      refine ⟨fun z hz ↦ ?_, hpw_tail⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · omega
      · have hyz : y.1 < z.1 := (List.pairwise_cons.mp hpw_tail).1 z hzys
        omega

/-- Interval-sum partition identity for `partitionByMergedInterfaces`: summing `f` over each block
`Finset.Icc p.1 p.2` recovers the sum of `f` over `Finset.Icc l₀ (l₀ + n)`. -/
theorem sum_map_Icc_partitionByMergedInterfaces (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (f : ℤ → ℝ) (l₀ : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isMerged l₀ n).map
      (fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, f i)).sum =
      ∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), f i := by
  induction n generalizing l₀ with
  | zero => simp
  | succ m ih =>
    obtain ⟨r₁, rest, htail, hlo₁, _⟩ := exists_cons_partitionByMergedInterfaces isMerged
      (l₀ + 1) m
    have hih := ih (l₀ + 1)
    rw [htail, List.map_cons, List.sum_cons] at hih
    have hsplit_full : ∑ i ∈ Finset.Icc l₀ (l₀ + ((m + 1 : ℕ) : ℤ)), f i =
        f l₀ + ∑ i ∈ Finset.Icc (l₀ + 1) (l₀ + 1 + (m : ℤ)), f i := by
      have heq : Finset.Icc l₀ (l₀ + ((m + 1 : ℕ) : ℤ)) =
          insert l₀ (Finset.Icc (l₀ + 1) (l₀ + 1 + (m : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp)]
    rw [partitionByMergedInterfaces_def]; dsimp only; rw [htail]
    by_cases hm : isMerged l₀
    · simp only [hm, ↓reduceIte, List.map_cons, List.sum_cons]
      have hsplit_head : ∑ i ∈ Finset.Icc l₀ r₁, f i =
          f l₀ + ∑ i ∈ Finset.Icc (l₀ + 1) r₁, f i := by
        have heq : Finset.Icc l₀ r₁ = insert l₀ (Finset.Icc (l₀ + 1) r₁) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp)]
      linarith
    · simp only [hm, ↓reduceIte, List.map_cons, List.sum_cons, Finset.Icc_self,
        Finset.sum_singleton]
      linarith

/-- Exact discrete total-mass conservation (`List.sum` form) across the post-merging grid
`partitionByMergedInterfaces isMerged l₀ n`. -/
theorem sum_partitionByMergedInterfaces_mass (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (u : ℤ → ℝ) (dx : ℝ) (l₀ : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isMerged l₀ n).map
      (fun p ↦ ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2)).sum =
      ∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i := by
  obtain ⟨hmem, _⟩ := partitionByMergedInterfaces_invariants isMerged l₀ n
  have hmap : (partitionByMergedInterfaces isMerged l₀ n).map
      (fun p ↦ ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) =
      (partitionByMergedInterfaces isMerged l₀ n).map
      (fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, dx * u i) :=
    List.map_congr_left fun p hp ↦ mergedCellMass_eq_sum u dx (hmem p hp).1
  rw [hmap, sum_map_Icc_partitionByMergedInterfaces]

/-- Exact discrete total-mass conservation (`Finset.sum` form over `.toFinset`) across the
post-merging grid `partitionByMergedInterfaces isMerged l₀ n`. -/
theorem sum_toFinset_partitionByMergedInterfaces_mass (isMerged : ℤ → Prop)
    [DecidablePred isMerged] (u : ℤ → ℝ) (dx : ℝ) (l₀ : ℤ) (n : ℕ) :
    ∑ p ∈ (partitionByMergedInterfaces isMerged l₀ n).toFinset,
      ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2 =
      ∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i := by
  rw [List.sum_toFinset _ (nodup_partitionByMergedInterfaces isMerged l₀ n),
    sum_partitionByMergedInterfaces_mass]

end MergingAndCFL

end Papers.arxiv_2405_09835

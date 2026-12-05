module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Alexander Martin, Sebastian
   Pokutta, Kartikey Sharma, "Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
   Functions", arXiv:2403.11546, https://arxiv.org/abs/2403.11546, DOI:
   https://doi.org/10.1007/s10898-025-01563-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2403_11546.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Infeasible Termination, Volume-Ratio Packing Bounds, and Concrete Domain Examples

This module formalizes Section 4.1 (`termination.tex`, lines 7–71, including Lemma 4.1, Eq. (5),
Remark 4.2, and Table 2) and Appendix B (`appendix.tex`, lines 88–136) of
*Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions* (`arXiv:2403.11546`).

## Main declarations

- **Minimum violation and finite packing/covering termination**: `minViolation`, `minViolation_def`,
  `bddBelow_image_norm_sup_zero`, `minViolation_nonneg`, `minViolation_le_of_mem`,
  `exists_mem_eq_minViolation`, `minViolation_pos`,
  `injOn_of_mem_relaxedSet_of_feasibleSet_eq_empty`, `isPacking_image_range_of_mem_relaxedSet`,
  `card_image_range_of_mem_relaxedSet`, `le_normPackingNumber_of_mem_relaxedSet`,
  `exists_nicRun_infeasible_le_packingNumber_of_continuousOn`,
  `exists_nicRun_infeasible_le_packingNumber`, `exists_nicRun_infeasible_le_encard`.
- **Additive-Haar Minkowski volume-ratio bound**: `volumeRatioBound`, `volumeRatioBound_def`,
  `smul_half_unitBall_eq`, `volumeRatioBound_eq_div_ball`, `volumeRatioBound_nonneg`,
  `volumeRatioBound_mono_set`, `volumeRatioBound_translate`, `volumeRatioBound_image_add_left`,
  `normPackingNumber_lt_top_of_isBounded`, `card_le_volumeRatioBound_of_isPacking`,
  `normPackingNumber_le_volumeRatioBound`, `normPackingNumber_div_le_volumeRatioBound`,
  `exists_nicRun_infeasible_le_volumeRatioBound`.
- **Axis-aligned `L^∞` boxes (`Ω₁`), integer lattice boxes (`Ω₂`), and Euclidean balls (`Ω₃`)**:
  `boxSet`, `boxSet_def`, `mem_boxSet_iff`, `isCompact_boxSet`, `isBounded_boxSet`,
  `boxSet_add_ball_zero`, `boxSet_add_scaledHalfBall`, `volumeReal_unitBall_pi`,
  `volumeReal_scaledHalfBall_pi`, `volumeReal_boxSet_add_scaledHalfBall`,
  `volumeRatioBound_boxSet`, `intBoxSet`, `intBoxSet_def`, `mem_intBoxSet_iff`,
  `finite_intBoxSet`, `isCompact_intBoxSet`, `ncard_intBoxSet`,
  `disjoint_singleton_add_scaledHalfBall_of_mem_intBoxSet`,
  `inter_singleton_add_scaledHalfBall_eq_empty_of_mem_intBoxSet`,
  `volumeReal_intBoxSet_add_scaledHalfBall`, `volumeRatioBound_intBoxSet`,
  `volumeRatioBound_intBoxSet_eq_prod`, `ball_add_ball_zero`, `volumeRatioBound_ball`,
  `volumeReal_euclideanBall`, `volumeReal_euclideanBall_eq_mul_pow`,
  `volumeRatioBound_euclideanBall`, `exists_nicRun_infeasible_boxSet_fin_two`.

## Source correspondence

- Section 4.1 (`termination.tex:10-24`): `minViolation`,
  `minViolation_def`, `bddBelow_image_norm_sup_zero`, `minViolation_nonneg`,
  `minViolation_le_of_mem`, `exists_mem_eq_minViolation`, `minViolation_pos`,
  `injOn_of_mem_relaxedSet_of_feasibleSet_eq_empty`, `isPacking_image_range_of_mem_relaxedSet`,
  `card_image_range_of_mem_relaxedSet`, `le_normPackingNumber_of_mem_relaxedSet`,
  `exists_nicRun_infeasible_le_packingNumber_of_continuousOn`,
  `exists_nicRun_infeasible_le_packingNumber`.
- Remark 4.2 (`termination.tex:47-56`): `exists_nicRun_infeasible_le_packingNumber`
  (`openInternalCoveringNumber` bound), `exists_nicRun_infeasible_le_encard`.
- Lemma 4.1, Eq. (5) (`termination.tex:28-42`):
  `volumeRatioBound`, `volumeRatioBound_def`, `smul_half_unitBall_eq`,
  `volumeRatioBound_eq_div_ball`, `volumeRatioBound_nonneg`, `volumeRatioBound_mono_set`,
  `volumeRatioBound_translate`, `volumeRatioBound_image_add_left`,
  `normPackingNumber_lt_top_of_isBounded`, `card_le_volumeRatioBound_of_isPacking`,
  `normPackingNumber_le_volumeRatioBound`, `normPackingNumber_div_le_volumeRatioBound`,
  `exists_nicRun_infeasible_le_volumeRatioBound`.
- Table 2 (`termination.tex:58-71`) and Appendix B (`appendix.tex:88-136`):
  - Case (a) (`appendix.tex:94-105`): `boxSet`, `boxSet_def`, `mem_boxSet_iff`, `isCompact_boxSet`,
    `isBounded_boxSet`, `boxSet_add_ball_zero`, `boxSet_add_scaledHalfBall`,
    `volumeReal_unitBall_pi`, `volumeReal_scaledHalfBall_pi`,
    `volumeReal_boxSet_add_scaledHalfBall`, `volumeRatioBound_boxSet`.
  - Case (b) (`appendix.tex:107-120`): `intBoxSet`, `intBoxSet_def`, `mem_intBoxSet_iff`,
    `finite_intBoxSet`, `isCompact_intBoxSet`, `ncard_intBoxSet`,
    `disjoint_singleton_add_scaledHalfBall_of_mem_intBoxSet`,
    `inter_singleton_add_scaledHalfBall_eq_empty_of_mem_intBoxSet`,
    `volumeReal_intBoxSet_add_scaledHalfBall`, `volumeRatioBound_intBoxSet`,
    `volumeRatioBound_intBoxSet_eq_prod`.
  - Case (c) (`appendix.tex:122-135`): `ball_add_ball_zero`, `volumeRatioBound_ball`,
    `volumeReal_euclideanBall`, `volumeReal_euclideanBall_eq_mul_pow`,
    `volumeRatioBound_euclideanBall`, `exists_nicRun_infeasible_boxSet_fin_two`.

## Formalization notes

None.
-/

public section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace Papers.arxiv_2403_11546

/-! ### 1. Minimum Violation `δ` and Finite Packing/Covering Termination -/

section MinViolationDefs

variable {X Y : Type*} [NormedAddCommGroup Y] [Lattice Y]

/-- The infimum positive-part constraint violation `δ = inf_{x ∈ Ω} ‖r x ⊔ 0‖` of `r` over `Ω`. -/
noncomputable def minViolation (Ω : Set X) (r : X → Y) : ℝ :=
  sInf ((fun x ↦ ‖r x ⊔ 0‖) '' Ω)

/-- Explicit equational unfolding of `minViolation`. -/
theorem minViolation_def (Ω : Set X) (r : X → Y) :
    minViolation Ω r = sInf ((fun x ↦ ‖r x ⊔ 0‖) '' Ω) := by rfl

/-- The image of `x ↦ ‖r x ⊔ 0‖` on `Ω` is bounded below by `0`. -/
theorem bddBelow_image_norm_sup_zero (Ω : Set X) (r : X → Y) :
    BddBelow ((fun x ↦ ‖r x ⊔ 0‖) '' Ω) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

/-- The minimum violation `minViolation Ω r` is always nonnegative. -/
theorem minViolation_nonneg (Ω : Set X) (r : X → Y) : 0 ≤ minViolation Ω r := by
  rw [minViolation_def]
  exact Real.sInf_nonneg (by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)

/-- Every point `x ∈ Ω` satisfies `minViolation Ω r ≤ ‖r x ⊔ 0‖`. -/
theorem minViolation_le_of_mem {Ω : Set X} {r : X → Y} {x : X} (hx : x ∈ Ω) :
    minViolation Ω r ≤ ‖r x ⊔ 0‖ :=
  csInf_le (bddBelow_image_norm_sup_zero Ω r) (Set.mem_image_of_mem _ hx)

end MinViolationDefs

section MinViolationCompact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- On a nonempty compact domain `Ω` on which `r` is continuous, `x ↦ ‖r x ⊔ 0‖` attains its
infimum `minViolation Ω r` at some point of `Ω`. -/
theorem exists_mem_eq_minViolation {Ω : Set X} {r : X → Y}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hr : ContinuousOn r Ω) :
    ∃ x ∈ Ω, ‖r x ⊔ 0‖ = minViolation Ω r := by
  obtain ⟨x, hxΩ, hmin⟩ := hΩ.exists_isMinOn hne (continuous_norm_sup_zero.comp_continuousOn hr)
  refine ⟨x, hxΩ, le_antisymm ?_ (minViolation_le_of_mem hxΩ)⟩
  rw [minViolation_def]
  exact le_csInf (hne.image _) (by rintro _ ⟨y, hyΩ, rfl⟩; exact hmin hyΩ)

/-- If `Ω` is compact and nonempty, `r` is continuous on `Ω`, and `feasibleSet Ω r = ∅`, then the
minimum constraint violation `minViolation Ω r` is strictly positive. -/
theorem minViolation_pos {Ω : Set X} {r : X → Y}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hr : ContinuousOn r Ω)
    (hfeas : feasibleSet Ω r = ∅) :
    0 < minViolation Ω r := by
  obtain ⟨x, hxΩ, hxeq⟩ := exists_mem_eq_minViolation hΩ hne hr
  rw [← hxeq, norm_sup_zero_pos_iff]
  exact fun hle ↦ by
    have hmem : x ∈ feasibleSet Ω r := mem_feasibleSet_iff.mpr ⟨hxΩ, hle⟩
    rw [hfeas] at hmem; exact hmem

end MinViolationCompact

section InfeasibleIteratePacking

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

private lemma lt_dist_and_le_dist_of_lt {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X} {k i j : ℕ}
    (hL : 0 < L) (hfeas : feasibleSet Ω r = ∅)
    (hx : ∀ m < k, x m ∈ relaxedSet Ω L r x m) (hij : i < j) (hjk : j < k) :
    0 < dist (x j) (x i) ∧ minViolation Ω r / L ≤ dist (x j) (x i) := by
  have hxiΩ : x i ∈ Ω := (mem_relaxedSet_iff.mp (hx i (hij.trans hjk))).1
  have hcut : ‖r (x i) ⊔ 0‖ / L ≤ ‖x j - x i‖ :=
    isNormInducedCut_iff.mp ((mem_relaxedSet_iff.mp (hx j hjk)).2 i hij)
  have hnotle : ¬ r (x i) ≤ 0 := fun hle ↦ by
    have hmem : x i ∈ feasibleSet Ω r := mem_feasibleSet_iff.mpr ⟨hxiΩ, hle⟩
    rw [hfeas] at hmem; exact hmem
  have hpos : 0 < ‖r (x i) ⊔ 0‖ / L := div_pos (norm_sup_zero_pos_iff.mpr hnotle) hL
  have hmin : minViolation Ω r / L ≤ ‖r (x i) ⊔ 0‖ / L :=
    div_le_div_of_nonneg_right (minViolation_le_of_mem hxiΩ) hL.le
  rw [dist_eq_norm]
  exact ⟨hpos.trans_le hcut, hmin.trans hcut⟩

/-- If `0 < L`, `feasibleSet Ω r = ∅`, and every iterate `x i` for `i < k` belongs to its relaxed
set `relaxedSet Ω L r x i`, then `x 0, ..., x (k - 1)` are pairwise distinct. -/
theorem injOn_of_mem_relaxedSet_of_feasibleSet_eq_empty {Ω : Set X} {L : ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hL : 0 < L) (hfeas : feasibleSet Ω r = ∅)
    (hx : ∀ i < k, x i ∈ relaxedSet Ω L r x i) :
    Set.InjOn x {i | i < k} := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hpos := (lt_dist_and_le_dist_of_lt hL hfeas hx hij hj).1
    rw [heq, dist_self] at hpos; exact False.elim (lt_irrefl 0 hpos)
  · rfl
  · have hpos := (lt_dist_and_le_dist_of_lt hL hfeas hx hji hi).1
    rw [heq, dist_self] at hpos; exact False.elim (lt_irrefl 0 hpos)

/-- If `0 < L`, `feasibleSet Ω r = ∅`, and `x i ∈ relaxedSet Ω L r x i` for all `i < k`, then
`(Finset.range k).image x` is a `(minViolation Ω r / L)`-packing of `Ω`. -/
theorem isPacking_image_range_of_mem_relaxedSet [DecidableEq X] {Ω : Set X} {L : ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hL : 0 < L) (hfeas : feasibleSet Ω r = ∅)
    (hx : ∀ i < k, x i ∈ relaxedSet Ω L r x i) :
    IsPacking Ω (minViolation Ω r / L) ((Finset.range k).image x) := by
  rw [isPacking_iff]
  refine ⟨fun u hu ↦ ?_, Metric.isSeparatedBy_iff.mpr fun u hu v hv hne ↦ ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    exact (mem_relaxedSet_iff.mp (hx i (Finset.mem_range.mp hi))).1
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [dist_comm]
      exact (lt_dist_and_le_dist_of_lt hL hfeas hx hij (Finset.mem_range.mp hj)).2
    · exact False.elim (hne rfl)
    · exact (lt_dist_and_le_dist_of_lt hL hfeas hx hji (Finset.mem_range.mp hi)).2

/-- Under `0 < L`, `feasibleSet Ω r = ∅`, and `∀ i < k, x i ∈ relaxedSet Ω L r x i`, the image
`(Finset.range k).image x` has cardinality `k`. -/
theorem card_image_range_of_mem_relaxedSet [DecidableEq X] {Ω : Set X} {L : ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hL : 0 < L) (hfeas : feasibleSet Ω r = ∅)
    (hx : ∀ i < k, x i ∈ relaxedSet Ω L r x i) :
    ((Finset.range k).image x).card = k := by
  have hinj : Set.InjOn x (Finset.range k : Set ℕ) := by
    rw [Finset.coe_range]
    exact injOn_of_mem_relaxedSet_of_feasibleSet_eq_empty hL hfeas hx
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Under `0 < L`, `feasibleSet Ω r = ∅`, and `∀ i < k, x i ∈ relaxedSet Ω L r x i`, the step
count `k` is bounded by `normPackingNumber Ω (minViolation Ω r / L)`. -/
theorem le_normPackingNumber_of_mem_relaxedSet {Ω : Set X} {L : ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hL : 0 < L) (hfeas : feasibleSet Ω r = ∅)
    (hx : ∀ i < k, x i ∈ relaxedSet Ω L r x i) :
    (k : ℕ∞) ≤ normPackingNumber Ω (minViolation Ω r / L) := by
  classical
  rw [← card_image_range_of_mem_relaxedSet hL hfeas hx]
  exact card_le_normPackingNumber (isPacking_image_range_of_mem_relaxedSet hL hfeas hx)

/-- On any finite domain `Ω` with `0 < L`, `feasibleSet Ω r = ∅`, and an oracle `solve` returning
elements of nonempty compact subsets of `Ω`, Method NIC terminates with `.infeasible k` in at most
`Ω.encard` iterations. -/
theorem exists_nicRun_infeasible_le_encard {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    (hΩ : Ω.Finite) (hL : 0 < L) (hfeas : feasibleSet Ω r = ∅)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S) :
    ∃ k : ℕ, nicRun Ω L r solve = .infeasible k ∧ (k : ℕ∞) ≤ Ω.encard := by
  let x := nicSeq Ω L r solve
  have hmem_of_ne : ∀ i, (relaxedSet Ω L r x i).Nonempty → x i ∈ relaxedSet Ω L r x i := by
    intro i hne
    have hsub := relaxedSet_subset Ω L r x i
    dsimp [x]; rw [nicSeq_apply]
    exact hsolve _ hsub (hΩ.subset hsub).isCompact hne
  have hle_encard : ∀ k, (∀ i < k, (relaxedSet Ω L r x i).Nonempty) → (k : ℕ∞) ≤ Ω.encard := by
    intro k hall
    have hx : ∀ i < k, x i ∈ relaxedSet Ω L r x i := fun i hi ↦ hmem_of_ne i (hall i hi)
    have hinj : Set.InjOn x (Finset.range k : Set ℕ) := by
      rw [Finset.coe_range]
      exact injOn_of_mem_relaxedSet_of_feasibleSet_eq_empty hL hfeas hx
    have hmaps : Set.MapsTo x (Finset.range k : Set ℕ) Ω := fun i hi ↦
      (mem_relaxedSet_iff.mp (hx i (Finset.mem_range.mp hi))).1
    simpa only [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] using
      Set.encard_le_encard_of_injOn hmaps hinj
  rcases hrun : nicRun Ω L r solve with k | ⟨k, xStar⟩ | y
  · obtain ⟨-, hprior⟩ := nicRun_eq_infeasible_iff.mp hrun
    exact ⟨k, rfl, hle_encard k fun i hi ↦ (hprior i hi).1⟩
  · obtain ⟨hne, hrk, -, -⟩ := nicRun_eq_returned_iff.mp hrun
    have hmem : x k ∈ feasibleSet Ω r :=
      mem_feasibleSet_iff.mpr ⟨(mem_relaxedSet_iff.mp (hmem_of_ne k hne)).1, hrk⟩
    rw [hfeas] at hmem; exact False.elim hmem
  · obtain ⟨-, hall⟩ := nicRun_eq_infinite_iff.mp hrun
    obtain ⟨m, hm⟩ := hΩ.exists_encard_eq_coe
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ Ω.encard := hle_encard (m + 1) fun i _ ↦ (hall i).1
    rw [hm, Nat.cast_le] at hle; omega

end InfeasibleIteratePacking

section InfeasibleCompactTermination

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- If `Ω` is compact, `0 < L`, `r` is continuous on `Ω`, `feasibleSet Ω r = ∅`, and `solve`
selects points from nonempty compact subsets of `Ω`, then Method NIC terminates in finitely many
steps with `.infeasible k`, where `k` is bounded both by
`normPackingNumber Ω (minViolation Ω r / L)` and by
`openInternalCoveringNumber Ω (minViolation Ω r / (2 * L))`. -/
theorem exists_nicRun_infeasible_le_packingNumber_of_continuousOn
    {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ContinuousOn r Ω)
    (hfeas : feasibleSet Ω r = ∅)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S) :
    ∃ k : ℕ, nicRun Ω L r solve = .infeasible k ∧
      (k : ℕ∞) ≤ normPackingNumber Ω (minViolation Ω r / L) ∧
      (k : ℕ∞) ≤ openInternalCoveringNumber Ω (minViolation Ω r / (2 * L)) := by
  let x := nicSeq Ω L r solve
  have hmem_of_ne : ∀ i, (relaxedSet Ω L r x i).Nonempty → x i ∈ relaxedSet Ω L r x i := by
    intro i hne; dsimp [x]; rw [nicSeq_apply]
    exact hsolve _ (relaxedSet_subset Ω L r x i) (isCompact_relaxedSet L r x i hΩ) hne
  have hhalf : (minViolation Ω r / L) / 2 = minViolation Ω r / (2 * L) := by
    rw [div_div, mul_comm L 2]
  rcases hrun : nicRun Ω L r solve with k | ⟨k, xStar⟩ | y
  · obtain ⟨-, hprior⟩ := nicRun_eq_infeasible_iff.mp hrun
    have hpack := le_normPackingNumber_of_mem_relaxedSet hL hfeas
      fun i hi ↦ hmem_of_ne i (hprior i hi).1
    have hcov : (k : ℕ∞) ≤ openInternalCoveringNumber Ω (minViolation Ω r / (2 * L)) := by
      rw [← hhalf]; exact hpack.trans (normPackingNumber_le_openInternalCoveringNumber_half Ω _)
    exact ⟨k, rfl, hpack, hcov⟩
  · obtain ⟨hne, hrk, -, -⟩ := nicRun_eq_returned_iff.mp hrun
    have hmem : x k ∈ feasibleSet Ω r :=
      mem_feasibleSet_iff.mpr ⟨(mem_relaxedSet_iff.mp (hmem_of_ne k hne)).1, hrk⟩
    rw [hfeas] at hmem; exact False.elim hmem
  · obtain ⟨-, hall⟩ := nicRun_eq_infinite_iff.mp hrun
    have hΩne : Ω.Nonempty := by simpa only [relaxedSet_zero] using (hall 0).1
    have hδ : 0 < minViolation Ω r := minViolation_pos hΩ hΩne hr hfeas
    have hlt_top : normPackingNumber Ω (minViolation Ω r / L) < ⊤ :=
      normPackingNumber_lt_top_of_isCompact hΩ (div_pos hδ hL)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ normPackingNumber Ω (minViolation Ω r / L) :=
      le_normPackingNumber_of_mem_relaxedSet hL hfeas fun i _ ↦ hmem_of_ne i (hall i).1
    rw [← hm, Nat.cast_le] at hle; omega

/-- Finite termination of Method NIC for infeasible Lipschitz-constrained problems: if `Ω` is
compact, `0 < L`, `r` is `L`-Lipschitz on `Ω`, `feasibleSet Ω r = ∅`, and `solve` selects points
from nonempty compact subsets of `Ω`, then Method NIC halts with `.infeasible k` at an iteration
`k` bounded by `normPackingNumber Ω (minViolation Ω r / L)` and
`openInternalCoveringNumber Ω (minViolation Ω r / (2 * L))`. -/
theorem exists_nicRun_infeasible_le_packingNumber
    {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    (hΩ : IsCompact Ω) (hL : 0 < L)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : feasibleSet Ω r = ∅)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S) :
    ∃ k : ℕ, nicRun Ω L r solve = .infeasible k ∧
      (k : ℕ∞) ≤ normPackingNumber Ω (minViolation Ω r / L) ∧
      (k : ℕ∞) ≤ openInternalCoveringNumber Ω (minViolation Ω r / (2 * L)) := by
  have hlip' : LipschitzOnWith (Real.toNNReal L) r Ω :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ by
      rw [Real.coe_toNNReal L hL.le]; exact hlip u hu v hv
  exact exists_nicRun_infeasible_le_packingNumber_of_continuousOn
    hΩ hL hlip'.continuousOn hfeas hsolve

end InfeasibleCompactTermination

/-! ### 2. Minkowski Volume-Ratio Bound on Packing Numbers -/

section BallScalingAndMinkowski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive rescaling of the open half-unit ball satisfies
`ε • Metric.ball 0 (1 / 2) = Metric.ball 0 (ε / 2)`. -/
theorem smul_half_unitBall_eq {ε : ℝ} (hε : 0 < ε) :
    ε • Metric.ball (0 : E) (1 / 2) = Metric.ball (0 : E) (ε / 2) := by
  rw [_root_.smul_ball hε.ne' (0 : E) (1 / 2), smul_zero, Real.norm_eq_abs, abs_of_pos hε,
    mul_one_div]

/-- The Minkowski sum of two open balls `Metric.ball xBar r₁` and `Metric.ball 0 r₂` of strictly
positive radii in a real normed vector space equals `Metric.ball xBar (r₁ + r₂)`. -/
theorem ball_add_ball_zero (xBar : E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Metric.ball xBar r₁ + Metric.ball (0 : E) r₂ = Metric.ball xBar (r₁ + r₂) := by
  ext z
  simp only [Set.mem_add, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    calc
      ‖u + v - xBar‖ = ‖(u - xBar) + v‖ := by abel_nf
      _ ≤ ‖u - xBar‖ + ‖v‖ := norm_add_le _ _
      _ < r₁ + r₂ := add_lt_add hu hv
  · intro hz
    have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    let t : ℝ := r₁ / (r₁ + r₂)
    have ht_pos : 0 < t := div_pos hr₁ hsum
    have h1t_eq : 1 - t = r₂ / (r₁ + r₂) := by
      dsimp [t]; rw [one_sub_div hsum.ne', add_sub_cancel_left]
    have h1t_pos : 0 < 1 - t := h1t_eq ▸ div_pos hr₂ hsum
    refine ⟨xBar + t • (z - xBar), ?_, (1 - t) • (z - xBar), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (mul_lt_mul_of_pos_left hz ht_pos).trans_eq (div_mul_cancel₀ r₁ hsum.ne')
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t_pos, h1t_eq]
      exact (mul_lt_mul_of_pos_left hz (div_pos hr₂ hsum)).trans_eq (div_mul_cancel₀ r₂ hsum.ne')
    · rw [add_assoc, ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]

end BallScalingAndMinkowski

private lemma singleton_add_ball_zero {E : Type*} [NormedAddCommGroup E] (x : E) (r : ℝ) :
    ({x} : Set E) + Metric.ball (0 : E) r = Metric.ball x r := by
  ext z
  simp only [Set.singleton_add, Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
  exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu, fun hz ↦ ⟨z - x, hz, add_sub_cancel x z⟩⟩

section VolumeRatioBoundDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The Minkowski volume-ratio upper bound
`T = μ.real (Ω + ε • Metric.ball 0 (1 / 2)) / μ.real (ε • Metric.ball 0 (1 / 2))` on the
`ε`-packing number of `Ω`. -/
noncomputable def volumeRatioBound (μ : Measure E) (Ω : Set E) (ε : ℝ) : ℝ :=
  μ.real (Ω + ε • Metric.ball (0 : E) (1 / 2)) / μ.real (ε • Metric.ball (0 : E) (1 / 2))

/-- Explicit equational unfolding of `volumeRatioBound`. -/
theorem volumeRatioBound_def (μ : Measure E) (Ω : Set E) (ε : ℝ) :
    volumeRatioBound μ Ω ε =
      μ.real (Ω + ε • Metric.ball (0 : E) (1 / 2)) /
        μ.real (ε • Metric.ball (0 : E) (1 / 2)) := by rfl

/-- For `0 < ε`, `volumeRatioBound μ Ω ε` equals
`μ.real (Ω + Metric.ball 0 (ε / 2)) / μ.real (Metric.ball 0 (ε / 2))`. -/
theorem volumeRatioBound_eq_div_ball (μ : Measure E) (Ω : Set E) {ε : ℝ} (hε : 0 < ε) :
    volumeRatioBound μ Ω ε =
      μ.real (Ω + Metric.ball (0 : E) (ε / 2)) / μ.real (Metric.ball (0 : E) (ε / 2)) := by
  rw [volumeRatioBound_def, smul_half_unitBall_eq hε]

/-- The volume-ratio bound `volumeRatioBound μ Ω ε` is nonnegative. -/
theorem volumeRatioBound_nonneg (μ : Measure E) (Ω : Set E) (ε : ℝ) :
    0 ≤ volumeRatioBound μ Ω ε :=
  div_nonneg measureReal_nonneg measureReal_nonneg

end VolumeRatioBoundDefs

section VolumeRatioBoundTranslate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translation invariance of `volumeRatioBound` under Minkowski addition with `{xBar}`. -/
theorem volumeRatioBound_translate (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (xBar : E) (Ω : Set E) (ε : ℝ) :
    volumeRatioBound μ ({xBar} + Ω) ε = volumeRatioBound μ Ω ε := by
  rw [volumeRatioBound_def, volumeRatioBound_def, add_assoc, Set.singleton_add,
    Set.image_add_left]
  simp only [Measure.real, measure_preimage_add]

/-- Translation invariance of `volumeRatioBound` under `(xBar + ·) '' Ω`. -/
theorem volumeRatioBound_image_add_left (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (xBar : E) (Ω : Set E) (ε : ℝ) :
    volumeRatioBound μ ((xBar + ·) '' Ω) ε = volumeRatioBound μ Ω ε := by
  rw [← Set.singleton_add]
  exact volumeRatioBound_translate μ xBar Ω ε

end VolumeRatioBoundTranslate

section VolumeRatioBoundFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, every bounded subset `Ω` has finite `ε`-packing
number for `0 < ε`. -/
theorem normPackingNumber_lt_top_of_isBounded {Ω : Set E} {ε : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hε : 0 < ε) :
    normPackingNumber Ω ε < ⊤ :=
  (normPackingNumber_mono_set subset_closure).trans_lt
    (normPackingNumber_lt_top_of_isCompact
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.closure) hε)

end VolumeRatioBoundFiniteDimensional

section VolumeRatioBoundMono

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Set monotonicity of `volumeRatioBound`: if `Ω₁ ⊆ Ω₂` with `Ω₂` bounded and `0 < ε`, then
`volumeRatioBound μ Ω₁ ε ≤ volumeRatioBound μ Ω₂ ε`. -/
theorem volumeRatioBound_mono_set (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Ω₁ Ω₂ : Set E} {ε : ℝ} (hsub : Ω₁ ⊆ Ω₂) (hbdd : Bornology.IsBounded Ω₂) (hε : 0 < ε) :
    volumeRatioBound μ Ω₁ ε ≤ volumeRatioBound μ Ω₂ ε := by
  rw [volumeRatioBound_eq_div_ball μ Ω₁ hε, volumeRatioBound_eq_div_ball μ Ω₂ hε]
  exact div_le_div_of_nonneg_right
    (measureReal_mono (add_subset_add_right hsub)
      (hbdd.add Metric.isBounded_ball).measure_lt_top.ne)
    measureReal_nonneg

end VolumeRatioBoundMono

section VolumeRatioBoundPacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volumetric upper bound on finite packings: in any finite-dimensional real normed space with
additive Haar measure `μ`, every `ε`-packing `P` (with `0 < ε`) of a bounded set `Ω` satisfies
`(P.card : ℝ) ≤ volumeRatioBound μ Ω ε`. -/
theorem card_le_volumeRatioBound_of_isPacking (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} {ε : ℝ} {P : Finset E}
    (hΩ : Bornology.IsBounded Ω) (hε : 0 < ε) (hP : IsPacking Ω ε P) :
    (P.card : ℝ) ≤ volumeRatioBound μ Ω ε := by
  obtain ⟨hPΩ, hdisj⟩ := isPacking_iff_pairwise_disjoint_half_ball.mp hP
  have hball_pos : 0 < μ.real (Metric.ball (0 : E) (ε / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : E) (half_pos hε)).ne' measure_ball_ne_top
  rw [volumeRatioBound_eq_div_ball μ Ω hε, le_div_iff₀ hball_pos]
  have hsub : (⋃ x ∈ P, Metric.ball x (ε / 2)) ⊆ Ω + Metric.ball (0 : E) (ε / 2) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hxP, hzx⟩
    refine ⟨x, hPΩ hxP, z - x, ?_, add_sub_cancel x z⟩
    simpa only [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] using hzx
  calc
    (P.card : ℝ) * μ.real (Metric.ball (0 : E) (ε / 2))
        = ∑ _x ∈ P, μ.real (Metric.ball (0 : E) (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ P, μ.real (Metric.ball x (ε / 2)) :=
        Finset.sum_congr rfl fun x _ ↦ (Measure.addHaar_real_ball_center μ x (ε / 2)).symm
    _ = μ.real (⋃ x ∈ P, Metric.ball x (ε / 2)) :=
        (measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
          (fun _ _ ↦ measure_ball_ne_top)).symm
    _ ≤ μ.real (Ω + Metric.ball (0 : E) (ε / 2)) :=
        measureReal_mono hsub (hΩ.add Metric.isBounded_ball).measure_lt_top.ne

/-- Single-scale volumetric packing-number bound: for a bounded subset `Ω` of a finite-dimensional
real normed space and `0 < ε`,
`(normPackingNumber Ω ε : ℝ≥0∞) ≤ ENNReal.ofReal (volumeRatioBound μ Ω ε)`. -/
theorem normPackingNumber_le_volumeRatioBound (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} {ε : ℝ} (hΩ : Bornology.IsBounded Ω) (hε : 0 < ε) :
    (normPackingNumber Ω ε : ℝ≥0∞) ≤ ENNReal.ofReal (volumeRatioBound μ Ω ε) := by
  obtain ⟨P, hP, hcard⟩ := exists_isPacking_card_eq (normPackingNumber_lt_top_of_isBounded hΩ hε)
  rw [← hcard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (card_le_volumeRatioBound_of_isPacking μ hΩ hε hP)

/-- Quotient-scale volumetric packing-number bound: for bounded `Ω`, `0 < δ`, and `0 < L`,
`(normPackingNumber Ω (δ / L) : ℝ≥0∞) ≤ ENNReal.ofReal (volumeRatioBound μ Ω (δ / L))`. -/
theorem normPackingNumber_div_le_volumeRatioBound (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} {δ L : ℝ} (hΩ : Bornology.IsBounded Ω) (hδ : 0 < δ) (hL : 0 < L) :
    (normPackingNumber Ω (δ / L) : ℝ≥0∞) ≤ ENNReal.ofReal (volumeRatioBound μ Ω (δ / L)) :=
  normPackingNumber_le_volumeRatioBound μ hΩ (div_pos hδ hL)

/-- Volumetric iteration bound for infeasible problems in a finite-dimensional real normed space:
if `Ω` is compact and nonempty, `0 < L`, `r` is `L`-Lipschitz on `Ω`, `feasibleSet Ω r = ∅`, and
`solve` returns points in nonempty compact subsets of `Ω`, then Method NIC halts with
`.infeasible k` for some `k` satisfying
`(k : ℝ) ≤ volumeRatioBound μ Ω (minViolation Ω r / L)`. -/
theorem exists_nicRun_infeasible_le_volumeRatioBound
    {Y : Type*} [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} {L : ℝ} {r : E → Y} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hL : 0 < L)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : feasibleSet Ω r = ∅)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S) :
    ∃ k : ℕ, nicRun Ω L r solve = .infeasible k ∧
      (k : ℝ) ≤ volumeRatioBound μ Ω (minViolation Ω r / L) := by
  obtain ⟨k, hrun, hk_pack, -⟩ :=
    exists_nicRun_infeasible_le_packingNumber hΩ hL hlip hfeas hsolve
  have hlip' : LipschitzOnWith (Real.toNNReal L) r Ω :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ by
      rw [Real.coe_toNNReal L hL.le]; exact hlip u hu v hv
  have hδ : 0 < minViolation Ω r := minViolation_pos hΩ hne hlip'.continuousOn hfeas
  have hk_enn : (k : ℝ≥0∞) ≤ ENNReal.ofReal (volumeRatioBound μ Ω (minViolation Ω r / L)) :=
    (ENat.toENNReal_le.mpr hk_pack).trans
      (normPackingNumber_div_le_volumeRatioBound μ hΩ.isBounded hδ hL)
  rw [← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (volumeRatioBound_nonneg μ Ω _)] at hk_enn
  exact ⟨k, hrun, hk_enn⟩

/-- General ball volume-ratio formula in any finite-dimensional real normed space with additive
Haar measure `μ`: for `0 < R` and `0 < ε`,
`volumeRatioBound μ (Metric.ball xBar R) ε = (2 * R / ε + 1) ^ Module.finrank ℝ E`. -/
theorem volumeRatioBound_ball (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (xBar : E) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    volumeRatioBound μ (Metric.ball xBar R) ε = (2 * R / ε + 1) ^ Module.finrank ℝ E := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hu_pos : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : E) one_pos).ne' measure_ball_ne_top
  have hreal_ball : ∀ (y : E) {s : ℝ}, 0 < s →
      μ.real (Metric.ball y s) = s ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
    intro y s hs
    rw [Measure.real, Measure.addHaar_ball_of_pos μ y hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le _), ← Measure.real]
  rw [volumeRatioBound_eq_div_ball μ _ hε, ball_add_ball_zero xBar hR hε2,
    hreal_ball xBar (add_pos hR hε2), hreal_ball (0 : E) hε2,
    mul_div_mul_right _ _ hu_pos.ne', ← div_pow]
  congr 1; field_simp

end VolumeRatioBoundPacking

/-! ### 3. Concrete Volume-Ratio Formulas -/

section BoxSetExample

/-- The `n`-dimensional closed axis-aligned box `Ω₁ = ∏ j, [a j, b j]` in `Fin n → ℝ`. -/
def boxSet {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)

/-- Explicit equational unfolding of `boxSet`. -/
theorem boxSet_def {n : ℕ} (a b : Fin n → ℝ) :
    boxSet a b = Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j) := by rfl

/-- Coordinatewise characterization of membership in `boxSet a b`. -/
@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ boxSet a b ↔ ∀ j, a j ≤ x j ∧ x j ≤ b j := by
  simp only [boxSet_def, Set.mem_univ_pi, Set.mem_Icc]

/-- Every axis-aligned box `boxSet a b` in `Fin n → ℝ` is compact. -/
theorem isCompact_boxSet {n : ℕ} (a b : Fin n → ℝ) : IsCompact (boxSet a b) := by
  rw [boxSet_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every axis-aligned box `boxSet a b` in `Fin n → ℝ` is bounded. -/
theorem isBounded_boxSet {n : ℕ} (a b : Fin n → ℝ) : Bornology.IsBounded (boxSet a b) :=
  (isCompact_boxSet a b).isBounded

/-- For `a j ≤ b j` and `0 < r`, the Minkowski sum `boxSet a b + Metric.ball 0 r` under the
`L^∞` norm on `Fin n → ℝ` equals the open product box `∏ j, (a j - r, b j + r)`. -/
theorem boxSet_add_ball_zero {n : ℕ} {a b : Fin n → ℝ} {r : ℝ}
    (hab : ∀ j, a j ≤ b j) (hr : 0 < r) :
    boxSet a b + Metric.ball (0 : Fin n → ℝ) r =
      Set.pi Set.univ fun j ↦ Set.Ioo (a j - r) (b j + r) := by
  ext z
  simp only [Set.mem_add, mem_boxSet_iff, ball_pi (0 : Fin n → ℝ) hr, Set.mem_univ_pi,
    Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ j
    rw [Pi.add_apply]
    exact ⟨by linarith [(hx j).1, (hy j).1], by linarith [(hx j).2, (hy j).2]⟩
  · intro hz
    let x : Fin n → ℝ := fun j ↦ min (max (z j) (a j)) (b j)
    refine ⟨x, fun j ↦ ⟨le_min (le_max_right _ _) (hab j), min_le_right _ _⟩,
      z - x, fun j ↦ ?_, add_sub_cancel x z⟩
    dsimp [x]
    rcases le_total (z j) (a j) with hza | haz
    · rw [max_eq_right hza, min_eq_left (hab j)]
      exact ⟨by linarith [(hz j).1], by linarith⟩
    · rw [max_eq_left haz]
      rcases le_total (z j) (b j) with hzb | hbz
      · rw [min_eq_left hzb]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hbz]; exact ⟨by linarith, by linarith [(hz j).2]⟩

/-- For `a j ≤ b j`, `0 < δ`, and `0 < L`, the Minkowski sum
`boxSet a b + (δ / L) • Metric.ball 0 (1 / 2)` equals
`∏ j, (a j - δ / (2 * L), b j + δ / (2 * L))`. -/
theorem boxSet_add_scaledHalfBall {n : ℕ} {a b : Fin n → ℝ} {δ L : ℝ}
    (hab : ∀ j, a j ≤ b j) (hδ : 0 < δ) (hL : 0 < L) :
    boxSet a b + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2) =
      Set.pi Set.univ fun j ↦ Set.Ioo (a j - δ / (2 * L)) (b j + δ / (2 * L)) := by
  have hhalf : (δ / L) / 2 = δ / (2 * L) := by rw [div_div, mul_comm L 2]
  rw [smul_half_unitBall_eq (div_pos hδ hL), hhalf]
  exact boxSet_add_ball_zero hab (div_pos hδ (mul_pos two_pos hL))

/-- The Lebesgue volume of the `L^∞` open unit ball `Metric.ball 0 1` in `Fin n → ℝ` is `2 ^ n`. -/
theorem volumeReal_unitBall_pi (n : ℕ) :
    volume.real (Metric.ball (0 : Fin n → ℝ) 1) = 2 ^ n := by
  rw [Measure.real, ball_pi (0 : Fin n → ℝ) one_pos, volume_pi_pi]
  simp only [Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add, Real.volume_Ioo]
  norm_num

/-- For `0 < δ` and `0 < L`, the Lebesgue volume of `(δ / L) • Metric.ball 0 (1 / 2)` in
`Fin n → ℝ` equals `(δ / L) ^ n`. -/
theorem volumeReal_scaledHalfBall_pi {n : ℕ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    volume.real ((δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) = (δ / L) ^ n := by
  have hδL : 0 < δ / L := div_pos hδ hL
  rw [smul_half_unitBall_eq hδL, Measure.real, ball_pi (0 : Fin n → ℝ) (half_pos hδL), volume_pi_pi]
  have hsub : δ / L / 2 - -(δ / L / 2) = δ / L := by ring
  simp only [Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add, Real.volume_Ioo, hsub,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hδL.le]

/-- For `a j ≤ b j`, `0 < δ`, and `0 < L`, the Lebesgue volume of
`boxSet a b + (δ / L) • Metric.ball 0 (1 / 2)` equals `∏ j : Fin n, (b j - a j + δ / L)`. -/
theorem volumeReal_boxSet_add_scaledHalfBall {n : ℕ} {a b : Fin n → ℝ} {δ L : ℝ}
    (hab : ∀ j, a j ≤ b j) (hδ : 0 < δ) (hL : 0 < L) :
    volume.real (boxSet a b + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) =
      ∏ j : Fin n, (b j - a j + δ / L) := by
  have hδL : 0 < δ / L := div_pos hδ hL
  rw [boxSet_add_scaledHalfBall hab hδ hL, Measure.real, volume_pi_pi]
  have hlen : ∀ j, b j + δ / (2 * L) - (a j - δ / (2 * L)) = b j - a j + δ / L := fun _ ↦ by
    field_simp; ring
  simp only [Real.volume_Ioo, hlen]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by linarith [hab j]),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ by linarith [hab j])]

/-- Exact volume-ratio formula for the `L^∞` box `boxSet a b`: for `a j ≤ b j`, `0 < δ`, and
`0 < L`,
`volumeRatioBound volume (boxSet a b) (δ / L) = ∏ j : Fin n, ((L / δ) * (b j - a j) + 1)`. -/
theorem volumeRatioBound_boxSet {n : ℕ} {a b : Fin n → ℝ} {δ L : ℝ}
    (hab : ∀ j, a j ≤ b j) (hδ : 0 < δ) (hL : 0 < L) :
    volumeRatioBound volume (boxSet a b) (δ / L) =
      ∏ j : Fin n, ((L / δ) * (b j - a j) + 1) := by
  rw [volumeRatioBound_def, volumeReal_boxSet_add_scaledHalfBall hab hδ hL,
    volumeReal_scaledHalfBall_pi hδ hL]
  have hpow : (δ / L) ^ n = ∏ _ : Fin n, (δ / L) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hδ_ne : δ ≠ 0 := hδ.ne'; have hL_ne : L ≠ 0 := hL.ne'
  field_simp

end BoxSetExample

section IntBoxSetExample

/-- The set `Ω₂ = boxSet a b ∩ ℤ^n` of integer-coordinate points inside `boxSet a b`. -/
def intBoxSet {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ boxSet a b | ∀ j, ∃ z : ℤ, x j = z}

/-- Explicit equational unfolding of `intBoxSet`. -/
theorem intBoxSet_def {n : ℕ} (a b : Fin n → ℝ) :
    intBoxSet a b = {x ∈ boxSet a b | ∀ j, ∃ z : ℤ, x j = z} := by rfl

/-- Coordinatewise box-and-integrality characterization of membership in `intBoxSet a b`. -/
@[simp, grind =]
theorem mem_intBoxSet_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ intBoxSet a b ↔ (∀ j, a j ≤ x j ∧ x j ≤ b j) ∧ ∀ j, ∃ z : ℤ, x j = z := by
  simp [intBoxSet_def]

private noncomputable def intBoxFinset {n : ℕ} (a b : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  (Fintype.piFinset fun j : Fin n ↦ Finset.Icc ⌈a j⌉ ⌊b j⌋).map
    ⟨fun z j ↦ (z j : ℝ),
      fun z₁ z₂ h ↦ funext fun j ↦ Int.cast_injective (congrFun h j : (z₁ j : ℝ) = z₂ j)⟩

private lemma coe_intBoxFinset {n : ℕ} (a b : Fin n → ℝ) :
    (intBoxFinset a b : Set (Fin n → ℝ)) = intBoxSet a b := by
  ext x
  simp only [intBoxFinset, Finset.coe_map, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
    Finset.mem_Icc, mem_intBoxSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun j ↦ ⟨Int.ceil_le.mp (hz j).1, Int.le_floor.mp (hz j).2⟩, fun j ↦ ⟨z j, rfl⟩⟩
  · rintro ⟨hbox, hint⟩
    choose z hz using hint
    exact ⟨z, fun j ↦ ⟨Int.ceil_le.mpr (hz j ▸ (hbox j).1), Int.le_floor.mpr (hz j ▸ (hbox j).2)⟩,
      funext fun j ↦ (hz j).symm⟩

/-- The integer lattice box `intBoxSet a b` is finite. -/
theorem finite_intBoxSet {n : ℕ} (a b : Fin n → ℝ) : (intBoxSet a b).Finite :=
  coe_intBoxFinset a b ▸ (intBoxFinset a b).finite_toSet

/-- The integer lattice box `intBoxSet a b` is compact. -/
theorem isCompact_intBoxSet {n : ℕ} (a b : Fin n → ℝ) : IsCompact (intBoxSet a b) :=
  (finite_intBoxSet a b).isCompact

private lemma sub_ceil_add_one_nonneg {u v : ℝ} (huv : u ≤ v) : 0 ≤ ⌊v⌋ - ⌈u⌉ + 1 := by
  have hlt : ((⌈u⌉ - 1 : ℤ) : ℝ) < ((⌊v⌋ + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.ceil_lt_add_one u, Int.lt_floor_add_one v]
  have hlt_int : ⌈u⌉ - 1 < ⌊v⌋ + 1 := Int.cast_lt.mp hlt
  omega

/-- Exact integer-point cardinality of `intBoxSet a b` for `a j ≤ b j`:
`((intBoxSet a b).ncard : ℤ) = ∏ j : Fin n, (⌊b j⌋ - ⌈a j⌉ + 1)`. -/
theorem ncard_intBoxSet {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j ≤ b j) :
    ((intBoxSet a b).ncard : ℤ) = ∏ j : Fin n, (⌊b j⌋ - ⌈a j⌉ + 1) := by
  rw [← coe_intBoxFinset a b, Set.ncard_coe_finset, intBoxFinset, Finset.card_map,
    Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ ⌊b j⌋ + 1 - ⌈a j⌉ := by linarith [sub_ceil_add_one_nonneg (hab j)]
  rw [Int.card_Icc, Int.toNat_of_nonneg hnn]; ring

/-- For `0 < δ`, `0 < L`, and `δ / L < 1`, distinct lattice points `z₁, z₂ ∈ intBoxSet a b` have
disjoint translated `L^∞` balls `{z₁} + (δ / L) • Metric.ball 0 (1 / 2)` and
`{z₂} + (δ / L) • Metric.ball 0 (1 / 2)`. -/
theorem disjoint_singleton_add_scaledHalfBall_of_mem_intBoxSet {n : ℕ} {a b z₁ z₂ : Fin n → ℝ}
    {δ L : ℝ} (hz₁ : z₁ ∈ intBoxSet a b) (hz₂ : z₂ ∈ intBoxSet a b) (hne : z₁ ≠ z₂)
    (hδ : 0 < δ) (hL : 0 < L) (hδL : δ / L < 1) :
    Disjoint ({z₁} + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2))
      ({z₂} + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) := by
  rw [smul_half_unitBall_eq (div_pos hδ hL), singleton_add_ball_zero, singleton_add_ball_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨m₁, hm₁⟩ := (mem_intBoxSet_iff.mp hz₁).2 j
  obtain ⟨m₂, hm₂⟩ := (mem_intBoxSet_iff.mp hz₂).2 j
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hj (by rw [hm₁, hm₂, h])
  have h1_real : (1 : ℝ) ≤ |z₁ j - z₂ j| := by
    rw [hm₁, hm₂]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm_ne)
  have h1_dist : 1 ≤ dist z₁ z₂ := by
    rw [dist_eq_norm]; exact h1_real.trans (norm_le_pi_norm (z₁ - z₂) j)
  refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  have hw₁' : dist z₁ w < δ / L / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hw₁
  linarith [Metric.mem_ball.mp hw₂, dist_triangle z₁ w z₂]

/-- Intersection-empty form of `disjoint_singleton_add_scaledHalfBall_of_mem_intBoxSet`. -/
theorem inter_singleton_add_scaledHalfBall_eq_empty_of_mem_intBoxSet
    {n : ℕ} {a b z₁ z₂ : Fin n → ℝ} {δ L : ℝ}
    (hz₁ : z₁ ∈ intBoxSet a b) (hz₂ : z₂ ∈ intBoxSet a b) (hne : z₁ ≠ z₂)
    (hδ : 0 < δ) (hL : 0 < L) (hδL : δ / L < 1) :
    ({z₁} + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) ∩
      ({z₂} + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp
    (disjoint_singleton_add_scaledHalfBall_of_mem_intBoxSet hz₁ hz₂ hne hδ hL hδL)

/-- For `0 < δ`, `0 < L`, and `δ / L < 1`, the Lebesgue volume of
`intBoxSet a b + (δ / L) • Metric.ball 0 (1 / 2)` equals
`(intBoxSet a b).ncard * volume.real ((δ / L) • Metric.ball 0 (1 / 2))`. -/
theorem volumeReal_intBoxSet_add_scaledHalfBall {n : ℕ} (a b : Fin n → ℝ) {δ L : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hδL : δ / L < 1) :
    volume.real (intBoxSet a b + (δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) =
      (intBoxSet a b).ncard * volume.real ((δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) := by
  let S := intBoxFinset a b
  have hS : (S : Set (Fin n → ℝ)) = intBoxSet a b := coe_intBoxFinset a b
  have hcard : S.card = (intBoxSet a b).ncard := by rw [← hS, Set.ncard_coe_finset]
  have hδL_pos : 0 < δ / L := div_pos hδ hL
  have hunion :
      intBoxSet a b + Metric.ball (0 : Fin n → ℝ) (δ / L / 2) =
        ⋃ x ∈ S, Metric.ball x (δ / L / 2) := by
    ext w
    simp only [← hS, Set.mem_add, Finset.mem_coe, Set.mem_iUnion, Metric.mem_ball,
      dist_eq_norm, sub_zero]
    exact ⟨by rintro ⟨x, hx, u, hu, rfl⟩; exact ⟨x, hx, by simpa using hu⟩,
      fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, w - x, hw, add_sub_cancel x w⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n → ℝ)) (fun x ↦ Metric.ball x (δ / L / 2)) := by
    intro x hx y hy hne
    have hd := disjoint_singleton_add_scaledHalfBall_of_mem_intBoxSet
      (hS ▸ hx) (hS ▸ hy) hne hδ hL hδL
    rwa [smul_half_unitBall_eq hδL_pos, singleton_add_ball_zero, singleton_add_ball_zero] at hd
  rw [smul_half_unitBall_eq hδL_pos, hunion,
    measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball) (fun _ _ ↦ measure_ball_ne_top)]
  calc
    ∑ x ∈ S, volume.real (Metric.ball x (δ / L / 2))
        = ∑ _x ∈ S, volume.real (Metric.ball (0 : Fin n → ℝ) (δ / L / 2)) :=
          Finset.sum_congr rfl fun x _ ↦ Measure.addHaar_real_ball_center volume x _
    _ = (intBoxSet a b).ncard * volume.real (Metric.ball (0 : Fin n → ℝ) (δ / L / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Exact volume-ratio formula for the integer lattice box `intBoxSet a b`: for `0 < δ`, `0 < L`,
and `δ / L < 1`, `volumeRatioBound volume (intBoxSet a b) (δ / L) = (intBoxSet a b).ncard`. -/
theorem volumeRatioBound_intBoxSet {n : ℕ} (a b : Fin n → ℝ) {δ L : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hδL : δ / L < 1) :
    volumeRatioBound volume (intBoxSet a b) (δ / L) = ((intBoxSet a b).ncard : ℝ) := by
  have hball_pos : 0 < volume.real ((δ / L) • Metric.ball (0 : Fin n → ℝ) (1 / 2)) := by
    rw [volumeReal_scaledHalfBall_pi hδ hL]; exact pow_pos (div_pos hδ hL) n
  rw [volumeRatioBound_def, volumeReal_intBoxSet_add_scaledHalfBall a b hδ hL hδL,
    mul_div_cancel_right₀ _ hball_pos.ne']

/-- Explicit floor-ceiling product formula for `volumeRatioBound volume (intBoxSet a b) (δ / L)`
when `a j ≤ b j`, `0 < δ`, `0 < L`, and `δ / L < 1`. -/
theorem volumeRatioBound_intBoxSet_eq_prod {n : ℕ} {a b : Fin n → ℝ} {δ L : ℝ}
    (hab : ∀ j, a j ≤ b j) (hδ : 0 < δ) (hL : 0 < L) (hδL : δ / L < 1) :
    volumeRatioBound volume (intBoxSet a b) (δ / L) =
      ∏ j : Fin n, ((⌊b j⌋ : ℝ) - ⌈a j⌉ + 1) := by
  rw [volumeRatioBound_intBoxSet a b hδ hL hδL]
  have hcard : (((intBoxSet a b).ncard : ℤ) : ℝ) = ((intBoxSet a b).ncard : ℝ) := by norm_cast
  rw [← hcard, ncard_intBoxSet hab]; push_cast; rfl

end IntBoxSetExample

section EuclideanBallExample

/-- For `0 < r`, the Lebesgue volume of the Euclidean open `r`-ball in `EuclideanSpace ℝ (Fin n)`
equals `Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) * r ^ n`. -/
theorem volumeReal_euclideanBall (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) * r ^ n := by
  rcases n with _ | m
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r = Set.univ := by
      ext x; simp [Subsingleton.elim x 0, hr]
    rw [Measure.real, hball, volume_euclideanSpace_eq_dirac (Fin 0)]
    simp [Real.Gamma_one]
  · rw [Measure.real, EuclideanSpace.volume_ball (Fin (m + 1)) 0 r, Fintype.card_fin]
    have hsqrt : √Real.pi ^ (m + 1) = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; ring_nf
    have hgam : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hc_nonneg : 0 ≤ Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) :=
      div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) hgam.le
    rw [hsqrt, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr.le _) hc_nonneg), mul_comm]

/-- Scaling form `volume.real (Metric.ball 0 r) = volume.real (Metric.ball 0 1) * r ^ n` on
`EuclideanSpace ℝ (Fin n)` for `0 < r`. -/
theorem volumeReal_euclideanBall_eq_mul_pow (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ n := by
  rw [volumeReal_euclideanBall n hr, volumeReal_euclideanBall n one_pos, one_pow, mul_one]

/-- Exact volume-ratio formula for the Euclidean ball `Ω₃ = Metric.ball 0 D` in
`EuclideanSpace ℝ (Fin n)`: for `0 < D`, `0 < δ`, and `0 < L`,
`volumeRatioBound volume (Metric.ball 0 D) (δ / L) = (2 * L * D / δ + 1) ^ n`. -/
theorem volumeRatioBound_euclideanBall {n : ℕ} {D δ L : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hL : 0 < L) :
    volumeRatioBound volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) D) (δ / L) =
      (2 * L * D / δ + 1) ^ n := by
  rw [volumeRatioBound_ball volume (0 : EuclideanSpace ℝ (Fin n)) hD (div_pos hδ hL),
    finrank_euclideanSpace_fin]
  congr 1
  have hδ_ne : δ ≠ 0 := hδ.ne'; have hL_ne : L ≠ 0 := hL.ne'
  field_simp

end EuclideanBallExample

section NonVacuityWitness

/-- Joint non-vacuity witness on the two-dimensional unit box `[0, 1]^2 ⊆ ℝ^2` with `1`-Lipschitz
infeasible constraint `r x = fun _ : Fin 1 ↦ 1 + x 0` and `globalMinOracle`: Method NIC terminates
with `.infeasible k` in at most `4` iterations, with `minViolation = 1` and
`volumeRatioBound = 4`. -/
theorem exists_nicRun_infeasible_boxSet_fin_two :
    let Ω : Set (Fin 2 → ℝ) := boxSet 0 1
    let r : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ 1 + x 0
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    minViolation Ω r = 1 ∧
      volumeRatioBound volume Ω (minViolation Ω r / 1) = 4 ∧
      ∃ k : ℕ, nicRun Ω 1 r (globalMinOracle f) = .infeasible k ∧ k ≤ 4 := by
  intro Ω r f
  have hΩ : IsCompact Ω := isCompact_boxSet 0 1
  have h0Ω : (0 : Fin 2 → ℝ) ∈ Ω := by simp [Ω]
  have hΩne : Ω.Nonempty := ⟨0, h0Ω⟩
  have hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ (1 : ℝ) * ‖u - v‖ := by
    intro u _ v _; rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))).mpr fun i ↦ ?_
    have hsub : (r u - r v) 0 = (u - v) 0 := by dsimp [r]; ring
    simpa only [Fin.fin_one_eq_zero i, hsub] using norm_le_pi_norm (u - v) 0
  have hfeas : feasibleSet Ω r = ∅ := by
    ext x; simp only [mem_feasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle
    have hx0 : 0 ≤ x 0 := (mem_boxSet_iff.mp hx 0).1
    have hr0 : 1 + x 0 ≤ 0 := hle 0
    linarith
  have hmin : minViolation Ω r = 1 := by
    refine le_antisymm ?_ ?_
    · have hr00 : (r 0) 0 = 1 := by simp [r]
      have hnorm0 : ‖r 0 ⊔ 0‖ = 1 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
        · rw [Fin.fin_one_eq_zero i, pi_sup_zero_apply, hr00]; norm_num
        · have h := norm_le_pi_norm (r 0 ⊔ 0) 0
          rw [pi_sup_zero_apply, hr00] at h; norm_num at h; exact h
      exact hnorm0 ▸ minViolation_le_of_mem (r := r) h0Ω
    · rw [minViolation_def]
      refine le_csInf (hΩne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x 0 := (mem_boxSet_iff.mp hx 0).1
      have h := norm_le_pi_norm (r x ⊔ 0) 0
      have hrx0 : (r x) 0 = 1 + x 0 := rfl
      rw [pi_sup_zero_apply, hrx0, Real.norm_eq_abs, max_eq_left (by linarith),
        abs_of_pos (by linarith)] at h
      linarith
  have hvol : volumeRatioBound volume Ω (minViolation Ω r / 1) = 4 := by
    dsimp only [Ω]
    rw [hmin, volumeRatioBound_boxSet (a := 0) (b := 1) (fun _ ↦ zero_le_one) one_pos one_pos]
    norm_num
  have hf_cont : Continuous f := (continuous_apply 0).add (continuous_apply 1)
  have hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → globalMinOracle f S ∈ S :=
    fun _ _ hSc hSne ↦ globalMinOracle_mem hSc hSne hf_cont.continuousOn
  obtain ⟨k, hrun, hk⟩ := exists_nicRun_infeasible_le_volumeRatioBound volume
    hΩ hΩne one_pos hlip hfeas hsolve
  rw [hvol] at hk
  exact ⟨hmin, hvol, k, hrun, by exact_mod_cast hk⟩

end NonVacuityWitness

end Papers.arxiv_2403_11546

end

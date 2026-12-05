module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Agarwal, Varun Jindal, "Set
   Convergences via bornology", arXiv:2405.07705, https://arxiv.org/abs/2405.07705. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07705.Defs
public import Papers.arxiv_2405_07705.BasicRelations
public import Papers.arxiv_2405_07705.MissCharacterization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Miss Characterization of Upper Bornological Convergence and Coincidence with Distance Topologies

This module formalizes Section 6 (up to the horizontal-strip example) of Yogesh Agarwal and
Varun Jindal's *Set Convergences via bornology* (`arXiv:2405.07705v1`), under standard Lean
axioms: miss-type characterization of `Bornology.IsUpperFilterLim`, Example 6.2, topologicality
via `Bornology.IsEnlargementStable` (Kelley's diagonal net), variable-radius dichotomy and its
corollaries, Example 6.8, almost-convex equivalence, Beer–Levi sufficiency, and Example 6.10.

## Main declarations

- `isUpperFilterLim_iff_disjoint_thickening`, `isUpperFilterLim_subsets_iff_disjoint_thickening`,
  `isUpperFilterLim_closeds_iff_disjoint_thickening`, `isUpperBornConv_downwardClosure_iff`
- `ex6_2_family`, `ex6_2_A`, `ex6_2_A_seq`, `ex6_2_miss_condition`,
  `ex6_2_not_tendsto_upperAttouchWets`
- `tfae_isEnlargementStable_upperBornological_topological`,
  `isEnlargementStable_iff_tendsto_upperProximalTopology`,
  `isEnlargementStable_iff_exists_topologicalSpace_isUpperFilterLim`
- `upperDistTopology_eq_isUpperFilterLim_iff`, `isEnlargementStable_of_not_isBounded_univ`,
  `tendsto_upperDistTopology_iff_of_dense_or_mem`, `Ex68Space`, `ex68Dist`, `ex68Bornology`,
  `ex68_upperDistTopology_iff_isUpperFilterLim`, `ex68TestFun`, `ex68_not_dense_or_mem`
- `upperDistTopology_eq_isUpperFilterLim_iff_dense_of_isAlmostConvex`,
  `closedEnlargementStable_imp_upperGapConv_eq_upperBornConv`, `ex610Bornology`,
  `ex610_upperGapTopology_iff_isUpperFilterLim`, `ex610_not_upperDistTopology_eq_isUpperFilterLim`
(all in `namespace Papers.«arxiv-2405.07705»`).

## Source correspondence (`Set_Convergences_via_bornology_YV.tex`, `arXiv:2405.07705v1`, L508–691)

- `\label{upperbornologicalrepresentation}` (`L523–535`):
  `isUpperFilterLim_iff_disjoint_thickening`, `isUpperFilterLim_subsets_iff_disjoint_thickening`,
  `isUpperFilterLim_closeds_iff_disjoint_thickening`.
- Lechicki–Levi–Spakowski (`BCL`) Cor. 3.3 & `\label{counterexample_bornollogical}` (`L544–546`):
  `isUpperBornConv_downwardClosure_iff`, `ex6_2_family`, `ex6_2_A`, `ex6_2_A_seq`,
  `ex6_2_isUpperBornConv_iff_upperAttouchWets`, `ex6_2_miss_condition`,
  `ex6_2_not_isUpperBornConv_bounded`, `ex6_2_not_tendsto_upperAttouchWets`.
- Proposition (`L557–575`):
  `isUpperFilterLim_iff_tendsto_upperProximalTopology_of_isEnlargementStable`,
  `tfae_isEnlargementStable_upperBornological_topological`,
  `isEnlargementStable_iff_tendsto_upperProximalTopology`,
  `isEnlargementStable_iff_exists_topologicalSpace_isUpperFilterLim`.
- `\label{equivalence S topology and bornological}` (`L579–592`), Corollaries (`L631–642`), &
  `\label{suffbornlogicalTsd}` (`L645–650`):
  `tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy`,
  `upperDistTopology_eq_isUpperFilterLim_iff`,
  `tendsto_upperDistTopology_iff_of_forall_funEnlargement_mem`,
  `boundedNonemptySets_subset_of_upperDistTopology_eq_isUpperFilterLim`,
  `thickening_mem_nonemptySets_of_not_isBounded_univ`,
  `isEnlargementStable_of_not_isBounded_univ`, `tendsto_upperDistTopology_iff_of_dense_or_mem`.
- Example (`L653–664`) & Theorem (`L670–680`): `Ex68Space`, `ex68Dist`, `ex68Bornology`,
  `ex68_funEnlargement_dichotomy`, `ex68_upperDistTopology_iff_isUpperFilterLim`, `ex68TestFun`,
  `ex68_not_dense_or_mem`, `upperDistTopology_eq_isUpperFilterLim_iff_dense_of_isAlmostConvex`.
- Beer–Levi Thm. 3 helper & Example (`L685–690`):
  `closedEnlargementStable_imp_upperGapConv_eq_upperBornConv`, `ex610Strip`, `ex610Bornology`,
  `ex610_cthickening_mem_nonemptySets`, `ex610_upperGapTopology_iff_isUpperFilterLim`,
  `ex610_not_upperDistTopology_eq_isUpperFilterLim`.
-/

public section

namespace Papers.arxiv_2405_07705

open Filter Set TopologicalSpace
open scoped Topology

universe u

/-! ### Part 1: Miss Characterization of Upper Bornological Convergence and Example 6.2 -/

section BornologicalMiss

private lemma disjoint_thickening_comm {X : Type*} [PseudoMetricSpace X] {A S : Set X} {ε : ℝ} :
    Disjoint S (Metric.thickening ε A) ↔ Disjoint A (Metric.thickening ε S) := by
  simp only [Set.disjoint_left, Metric.mem_thickening_iff]
  exact ⟨fun h a ha ⟨s, hs, has⟩ ↦ h hs ⟨a, ha, dist_comm a s ▸ has⟩,
    fun h s hs ⟨a, ha, hsa⟩ ↦ h ha ⟨s, hs, dist_comm s a ▸ hsa⟩⟩

/-- Miss-type characterization of upper bornological convergence `Bornology.IsUpperFilterLim`:
`D_` upper bornologically converges to `D` along `L` with respect to `b` if and only if for
every `S ∈ nonemptySets b` and `ε > 0`, whenever `D` is disjoint from `Metric.thickening ε S`,
`D_ i` is eventually disjoint from `S` along `L`. -/
theorem isUpperFilterLim_iff_disjoint_thickening {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {ι : Type*} {L : Filter ι} {D_ : ι → Set X} {D : Set X} :
    Bornology.IsUpperFilterLim b L D_ D ↔
      ∀ S ∈ nonemptySets b, ∀ ε : ℝ, 0 < ε → Disjoint D (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (D_ i) S := by
  rw [← isUpperBornConv_nonemptySets_iff, isUpperBornConv_iff]
  constructor
  · intro h S hS ε hε hdisj
    refine (h S hS ε hε).mono fun i hi ↦ Set.disjoint_left.mpr fun x hxDi hxS ↦ ?_
    obtain ⟨d, hdD, hxd⟩ := Metric.mem_thickening_iff.mp (hi ⟨hxDi, hxS⟩)
    exact Set.disjoint_left.mp hdisj hdD
      (Metric.mem_thickening_iff.mpr ⟨x, hxS, dist_comm d x ▸ hxd⟩)
  · intro h S hS ε hε
    let S' : Set X := S \ Metric.thickening ε D
    rcases S'.eq_empty_or_nonempty with hS'empty | hS'ne
    · exact Eventually.of_forall fun i x hx ↦ by_contra fun hxD ↦ hS'empty.subset ⟨hx.2, hxD⟩
    · have hdisj : Disjoint D (Metric.thickening ε S') := by
        rw [← disjoint_thickening_comm]
        exact Set.disjoint_left.mpr fun _ hs hsD ↦ hs.2 hsD
      refine (h S' (subset_mem_nonemptySets hS'ne Set.sdiff_subset hS) ε hε hdisj).mono
        fun i hi x hx ↦ by_contra fun hxD ↦ Set.disjoint_left.mp hi hx.1 ⟨hx.2, hxD⟩

/-- Specialization of `isUpperFilterLim_iff_disjoint_thickening` to `NonemptySubsets X`. -/
theorem isUpperFilterLim_subsets_iff_disjoint_thickening {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {ι : Type*} {L : Filter ι} {A_ : ι → NonemptySubsets X}
    {A : NonemptySubsets X} :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) ↔
      ∀ S ∈ nonemptySets b, ∀ ε : ℝ, 0 < ε → Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) S :=
  isUpperFilterLim_iff_disjoint_thickening

/-- Specialization of `isUpperFilterLim_iff_disjoint_thickening` to `NonemptyCloseds X`. -/
theorem isUpperFilterLim_closeds_iff_disjoint_thickening {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X}
    {A : NonemptyCloseds X} :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) ↔
      ∀ S ∈ nonemptySets b, ∀ ε : ℝ, 0 < ε → Disjoint (A : Set X) (Metric.thickening ε S) →
        ∀ᶠ i in L, Disjoint (A_ i : Set X) S :=
  isUpperFilterLim_iff_disjoint_thickening

/-- Cofinality reduction for `IsUpperBornConv`: if `𝒮₁ ⊆ 𝒮₂` and every member of `𝒮₂` is
contained in some member of `𝒮₁`, then upper bornological convergence agrees for `𝒮₁` and `𝒮₂`. -/
theorem isUpperBornConv_downwardClosure_iff {X : Type*} [PseudoMetricSpace X]
    {𝒮₁ 𝒮₂ : Set (Set X)} (hsub : 𝒮₁ ⊆ 𝒮₂) (hcof : ∀ B ∈ 𝒮₂, ∃ S ∈ 𝒮₁, B ⊆ S)
    {ι : Type*} {L : Filter ι} {D_ : ι → Set X} {D : Set X} :
    IsUpperBornConv 𝒮₁ L D_ D ↔ IsUpperBornConv 𝒮₂ L D_ D := by
  refine ⟨fun h ↦ isUpperBornConv_iff.mpr fun B hB ε hε ↦ ?_, fun h ↦ h.mono_family hsub⟩
  obtain ⟨S, hS, hBS⟩ := hcof B hB
  exact (isUpperBornConv_iff.mp h S hS ε hε).mono fun i hi ↦
    (Set.inter_subset_inter_right (D_ i) hBS).trans hi

end BornologicalMiss

section Example62

private lemma continuous_euc2_coord (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- The cover `{B_d(0, 2 * (m + 1)) | m : ℕ}` of `EuclideanSpace ℝ (Fin 2)` generating the
metric bornology by downward closure. -/
def ex6_2_family : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {S | ∃ m : ℕ, S = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ((m : ℝ) + 1))}

/-- Definitional unfolding of `ex6_2_family`. -/
theorem ex6_2_family_def :
    ex6_2_family =
      {S | ∃ m : ℕ, S = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ((m : ℝ) + 1))} := by rfl

@[simp, grind =]
theorem mem_ex6_2_family_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ ex6_2_family ↔
      ∃ m : ℕ, S = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ((m : ℝ) + 1)) := by rfl

/-- The closed hyperbola branch `A = {(x, y) ∈ ℝ² | x > 0 ∧ y = 1 / x}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def ex6_2_A : NonemptyCloseds (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 0 < p 0 ∧ p 1 = 1 / p 0}
  isClosed' := by
    have hset : {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 1 = 1 / p 0} =
        {p | 0 ≤ p 0 ∧ p 0 * p 1 = 1} := by
      ext p; refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, by rw [h1, mul_one_div_cancel h0.ne']⟩, ?_⟩
      rintro ⟨h0, hmul⟩
      have hne : p 0 ≠ 0 := fun h ↦ by simp [h] at hmul
      exact ⟨lt_of_le_of_ne h0 hne.symm, eq_one_div_of_mul_eq_one_right hmul⟩
    rw [hset]
    exact (isClosed_Ici.preimage (continuous_euc2_coord 0)).inter
      (isClosed_eq ((continuous_euc2_coord 0).mul (continuous_euc2_coord 1)) continuous_const)
  nonempty' := ⟨!₂[1, 1], by simp⟩

/-- Definitional unfolding of `ex6_2_A`. -/
theorem ex6_2_A_def :
    (ex6_2_A : Set (EuclideanSpace ℝ (Fin 2))) = {p | 0 < p 0 ∧ p 1 = 1 / p 0} := by rfl

@[simp, grind =]
theorem mem_ex6_2_A_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex6_2_A ↔ 0 < p 0 ∧ p 1 = 1 / p 0 := by rfl

/-- The closed hyperbola sequence `A_n = {(x, y) ∈ ℝ² | x < 0 ∧ y = 1 / x + 1 / (n + 1)}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def ex6_2_A_seq (n : ℕ) : NonemptyCloseds (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 < 0 ∧ p 1 = 1 / p 0 + 1 / ((n : ℝ) + 1)}
  isClosed' := by
    have hset : {p : EuclideanSpace ℝ (Fin 2) | p 0 < 0 ∧ p 1 = 1 / p 0 + 1 / ((n : ℝ) + 1)} =
        {p | p 0 ≤ 0 ∧ p 0 * (p 1 - 1 / ((n : ℝ) + 1)) = 1} := by
      ext p
      refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, by rw [h1, add_sub_cancel_right, mul_one_div_cancel h0.ne]⟩,
        ?_⟩
      rintro ⟨h0, hmul⟩
      have hne : p 0 ≠ 0 := fun h ↦ by simp [h] at hmul
      exact ⟨lt_of_le_of_ne h0 hne, by linarith [eq_one_div_of_mul_eq_one_right hmul]⟩
    rw [hset]
    exact (isClosed_Iic.preimage (continuous_euc2_coord 0)).inter
      (isClosed_eq ((continuous_euc2_coord 0).mul
        ((continuous_euc2_coord 1).sub continuous_const)) continuous_const)
  nonempty' := ⟨!₂[-1, -1 + 1 / ((n : ℝ) + 1)], by simp⟩

/-- Definitional unfolding of `ex6_2_A_seq`. -/
theorem ex6_2_A_seq_def (n : ℕ) :
    (ex6_2_A_seq n : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | p 0 < 0 ∧ p 1 = 1 / p 0 + 1 / ((n : ℝ) + 1)} := by rfl

@[simp, grind =]
theorem mem_ex6_2_A_seq_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex6_2_A_seq n ↔ p 0 < 0 ∧ p 1 = 1 / p 0 + 1 / ((n : ℝ) + 1) := by rfl

/-- Upper bornological convergence with respect to `ex6_2_family` coincides with upper
bornological convergence with respect to `boundedNonemptySets (EuclideanSpace ℝ (Fin 2))`. -/
theorem ex6_2_isUpperBornConv_iff_bounded {ι : Type*} {L : Filter ι}
    {D_ : ι → Set (EuclideanSpace ℝ (Fin 2))} {D : Set (EuclideanSpace ℝ (Fin 2))} :
    IsUpperBornConv ex6_2_family L D_ D ↔
      IsUpperBornConv (boundedNonemptySets (EuclideanSpace ℝ (Fin 2))) L D_ D := by
  refine isUpperBornConv_downwardClosure_iff ?_ ?_
  · rintro _ ⟨m, rfl⟩
    exact mem_boundedNonemptySets_iff.mpr
      ⟨⟨0, Metric.mem_ball_self (by positivity)⟩, Metric.isBounded_ball⟩
  · intro B hB
    obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp
      (mem_boundedNonemptySets_iff.mp hB).2
    obtain ⟨m, hm⟩ := exists_nat_gt (R / 2)
    exact ⟨_, ⟨m, rfl⟩, hBR.trans (Metric.ball_subset_ball (by linarith))⟩

/-- On `NonemptyCloseds (EuclideanSpace ℝ (Fin 2))`, upper bornological convergence with respect
to `ex6_2_family` is equivalent to upper Attouch–Wets convergence. -/
theorem ex6_2_isUpperBornConv_iff_upperAttouchWets {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds (EuclideanSpace ℝ (Fin 2))}
    {A : NonemptyCloseds (EuclideanSpace ℝ (Fin 2))} :
    IsUpperBornConv ex6_2_family L (fun i ↦ (A_ i : Set _)) (A : Set _) ↔
      Tendsto A_ L (@nhds _ (NonemptyCloseds.upperAttouchWets (EuclideanSpace ℝ (Fin 2))) A) := by
  rw [ex6_2_isUpperBornConv_iff_bounded, boundedNonemptySets_def,
    isUpperBornConv_nonemptySets_iff, isUpperFilterLim_closeds_iff_disjoint_thickening,
    ← upperGapTopology_bounded_eq_upperAttouchWets, boundedNonemptySets_def,
    tendsto_upperGapTopology_iff_disjoint_thickening_closeds
      (fun _ hS ↦ nonempty_of_mem_nonemptySets hS)]
  refine ⟨fun h S hS α ε hα hαε hdisj ↦ h (Metric.thickening α S)
    (mem_nonemptySets.mpr ⟨(nonempty_of_mem_nonemptySets hS).mono
      (Metric.self_subset_thickening hα S), (isBounded_of_mem_nonemptySets hS).thickening⟩)
    (ε - α) (sub_pos.mpr hαε)
    (hdisj.mono_right ((Metric.thickening_thickening_subset _ _ _).trans_eq (by ring_nf))),
    fun h S hS ε hε hdisj ↦ (h S hS (ε / 2) ε (half_pos hε) (half_lt_self hε) hdisj).mono
      fun i hi ↦ hi.mono_right (Metric.self_subset_thickening (half_pos hε) S)⟩

/-- `ex6_2_A_seq` and `ex6_2_A` satisfy the constant-thickening miss condition with respect to
`ex6_2_family` (vacuously, since `ex6_2_A` meets every member of `ex6_2_family`). -/
theorem ex6_2_miss_condition :
    ∀ S ∈ ex6_2_family, ∀ ε : ℝ, 0 < ε →
      Disjoint (ex6_2_A : Set (EuclideanSpace ℝ (Fin 2))) (Metric.thickening ε S) →
      ∀ᶠ n in (atTop : Filter ℕ),
        Disjoint (ex6_2_A_seq n : Set (EuclideanSpace ℝ (Fin 2))) S := by
  rintro _ ⟨m, rfl⟩ ε hε hdisj; exfalso
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hnorm : ‖a‖ = √2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [a]; norm_num
  have hsqrt2 : √2 < 2 := Real.sqrt_lt' two_pos |>.mpr (by norm_num)
  have haS : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * ((m : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact Set.disjoint_left.mp hdisj (by simp [a]) (Metric.self_subset_thickening hε _ haS)

/-- `ex6_2_A_seq` does not upper Attouch–Wets (`boundedNonemptySets`) converge to `ex6_2_A`. -/
theorem ex6_2_not_isUpperBornConv_bounded :
    ¬ IsUpperBornConv (boundedNonemptySets (EuclideanSpace ℝ (Fin 2))) atTop
      (fun n ↦ (ex6_2_A_seq n : Set (EuclideanSpace ℝ (Fin 2))))
      (ex6_2_A : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have hS : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∈
      boundedNonemptySets (EuclideanSpace ℝ (Fin 2)) :=
    mem_boundedNonemptySets_iff.mpr ⟨⟨0, Metric.mem_ball_self two_pos⟩, Metric.isBounded_ball⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (isUpperBornConv_iff.mp h _ hS (1 / 2) (by norm_num))
  let p : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1 + 1 / ((N : ℝ) + 1)]
  have hpS : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hinv_le : 1 / ((N : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_lt' two_pos |>.mpr
      (by nlinarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity])
  obtain ⟨a, haA, hpa⟩ := Metric.mem_thickening_iff.mp (hN N le_rfl ⟨by simp [p], hpS⟩)
  have hcoord := PiLp.dist_apply_le p a 0
  rw [Real.dist_eq, show p 0 = -1 from rfl, abs_sub_comm,
    abs_of_pos (by linarith [haA.1] : 0 < a 0 - -1)] at hcoord
  linarith [haA.1]

/-- Consequently, `ex6_2_A_seq` does not converge to `ex6_2_A` in the upper Attouch–Wets
topology on `NonemptyCloseds (EuclideanSpace ℝ (Fin 2))`. -/
theorem ex6_2_not_tendsto_upperAttouchWets :
    ¬ Tendsto ex6_2_A_seq atTop
      (@nhds _ (NonemptyCloseds.upperAttouchWets (EuclideanSpace ℝ (Fin 2))) ex6_2_A) :=
  fun htend ↦ ex6_2_not_isUpperBornConv_bounded
    (ex6_2_isUpperBornConv_iff_bounded.mp (ex6_2_isUpperBornConv_iff_upperAttouchWets.mpr htend))

end Example62

/-! ### Part 2: When Upper Bornological Convergence is Topological (Proposition 6.3) -/

section EnlargementStableTopological

/-- If `b` is stable under small enlargements, then upper bornological filter convergence with
respect to `b` coincides with convergence in
`NonemptySubsets.upperProximalTopology (nonemptySets b)` for any filter `L`. -/
theorem isUpperFilterLim_iff_tendsto_upperProximalTopology_of_isEnlargementStable
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X} (hb : Bornology.IsEnlargementStable X b)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptySubsets X} {A : NonemptySubsets X} :
    Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) ↔
      Tendsto A_ L (@nhds _ (NonemptySubsets.upperProximalTopology (nonemptySets b)) A) := by
  rw [isUpperFilterLim_subsets_iff_disjoint_thickening,
    NonemptySubsets.tendsto_upperProximalTopology_iff]
  constructor
  · intro h S hS ⟨ε, hε, hdisj⟩
    obtain ⟨δ, hδ, _, hbd⟩ := hb.isBounded_thickening_of_le
      (isBounded_of_mem_nonemptySets hS) (by linarith : 0 < ε / 4)
    have hS'mem : Metric.thickening δ S ∈ nonemptySets b := mem_nonemptySets.mpr
      ⟨(nonempty_of_mem_nonemptySets hS).mono (Metric.self_subset_thickening hδ S), hbd⟩
    have hdisj' : Disjoint (A : Set X) (Metric.thickening (ε / 2) (Metric.thickening δ S)) :=
      (disjoint_thickening_comm.mp hdisj).mono_right
        ((Metric.thickening_thickening_subset _ _ _).trans
          (Metric.thickening_mono (by linarith) S))
    exact (h _ hS'mem (ε / 2) (half_pos hε) hdisj').mono fun i hi ↦
      ⟨δ, hδ, disjoint_thickening_comm.mpr hi⟩
  · intro h S hS ε hε hdisj
    exact (h S hS ⟨ε, hε, disjoint_thickening_comm.mpr hdisj⟩).mono fun i ⟨δ, hδ, hi⟩ ↦
      (hi.mono_right (Metric.self_subset_thickening hδ (A_ i : Set X))).symm

private lemma kelley_diagonal_tendsto {Y : Type*} (t : TopologicalSpace Y)
    {Λ M : Type*} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]
    [Preorder M] [IsDirectedOrder M] [Nonempty M]
    {C : Λ → Y} {L₀ : Y} (hC : Tendsto C atTop (@nhds _ t L₀))
    {D : Λ → M → Y} (hD : ∀ S : Λ, Tendsto (D S) atTop (@nhds _ t (C S))) :
    Tendsto (fun p : Λ × (Λ → M) ↦ D p.1 (p.2 p.1)) atTop (@nhds _ t L₀) := by
  classical
  have : IsDirectedOrder (Λ × (Λ → M)) := ⟨fun a b ↦ by
    obtain ⟨S, haS, hbS⟩ := directed_of (· ≤ ·) a.1 b.1
    choose g hga hgb using fun x ↦ directed_of (· ≤ ·) (a.2 x) (b.2 x)
    exact ⟨(S, g), ⟨haS, hga⟩, ⟨hbS, hgb⟩⟩⟩
  rw [Filter.tendsto_def]; intro s hs
  obtain ⟨U, hUs, hU_open, hL₀U⟩ := (@_root_.mem_nhds_iff Y t L₀ s).mp hs
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hC (@IsOpen.mem_nhds Y t L₀ U hU_open hL₀U))
  let f₀ : Λ → M := fun S ↦ if h : S₀ ≤ S then
    (eventually_atTop.mp ((hD S) (@IsOpen.mem_nhds Y t (C S) U hU_open (hS₀ S h)))).choose
    else Classical.arbitrary M
  refine eventually_atTop.mpr ⟨(S₀, f₀), fun p hp ↦ hUs ?_⟩
  have hspec := (eventually_atTop.mp
    ((hD p.1) (@IsOpen.mem_nhds Y t (C p.1) U hU_open (hS₀ p.1 hp.1)))).choose_spec
  exact hspec (p.2 p.1) (by simpa [f₀, hp.1] using hp.2 p.1)

private lemma kelley_diagonal_contradiction {X : Type u} [MetricSpace X] {b : Bornology X}
    (t : TopologicalSpace (NonemptySubsets X))
    (ht : ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptySubsets X) (A : NonemptySubsets X),
      Tendsto A_ atTop (@nhds _ t A) ↔
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X))
    (T_lim S₀ : Set X) (hT_bd : @Bornology.IsBounded X b T_lim) (hS₀ : S₀ ∈ nonemptySets b)
    (a : X) (δ : ℝ) (hδ : 0 < δ) (N₀ : ℕ)
    (hstep : ∀ S ∈ nonemptySets b, T_lim ⊆ S → ∀ n : ℕ, ∃ x y,
      x ∉ S ∧ y ∈ S₀ ∧ dist x y < 1 / ((n + N₀ : ℝ) + 1) ∧ y ∉ Metric.ball a δ) :
    False := by
  classical
  let Λ := {S : Set X // S ∈ nonemptySets b ∧ T_lim ⊆ S}
  have hdirΛ : IsDirectedOrder Λ := ⟨fun S₁ S₂ ↦ ⟨⟨S₁.1 ∪ S₂.1,
    union_mem_nonemptySets S₁.2.1 S₂.2.1, Set.subset_union_of_subset_left S₁.2.2 _⟩,
    Set.subset_union_left, Set.subset_union_right⟩⟩
  have hneΛ : Nonempty Λ := ⟨⟨S₀ ∪ T_lim, mem_nonemptySets.mpr
    ⟨(nonempty_of_mem_nonemptySets hS₀).mono Set.subset_union_left,
      (isBounded_of_mem_nonemptySets hS₀).union hT_bd⟩, Set.subset_union_right⟩⟩
  have hdirM : IsDirectedOrder (ULift.{u} ℕ) :=
    ⟨fun m₁ m₂ ↦ ⟨⟨max m₁.down m₂.down⟩, le_max_left _ _, le_max_right _ _⟩⟩
  have hneM : Nonempty (ULift.{u} ℕ) := ⟨⟨0⟩⟩
  choose x y hx hy hdist hyball using fun (S : Λ) (n : ℕ) ↦ hstep S.1 S.2.1 S.2.2 n
  let C : Λ → NonemptySubsets X := fun S ↦ ⟨{a} ∪ Set.range (x S), ⟨a, Or.inl rfl⟩⟩
  let D : Λ → ULift.{u} ℕ → NonemptySubsets X := fun S m ↦
    ⟨({a} ∪ Set.range (x S)) ∪ {y S m.down}, ⟨a, Or.inl (Or.inl rfl)⟩⟩
  let A : NonemptySubsets X := NonemptySubsets.singleton a
  have hC_born : Bornology.IsUpperFilterLim b atTop (fun S ↦ (C S : Set X)) (A : Set X) := by
    intro B hB ε hε
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Eventually.of_forall fun _ ↦ by simp
    · let S₁ : Λ := ⟨B ∪ T_lim, mem_nonemptySets.mpr
        ⟨hBne.mono Set.subset_union_left, hB.union hT_bd⟩, Set.subset_union_right⟩
      refine eventually_atTop.mpr ⟨S₁, fun S hS p hp ↦ ?_⟩
      rcases hp.1 with rfl | ⟨n, rfl⟩
      · exact Metric.self_subset_thickening hε (A : Set X) (by simp [A])
      · exact False.elim (hx S n (hS (Set.mem_union_left _ hp.2)))
  have hD_born : ∀ S : Λ, Bornology.IsUpperFilterLim b atTop
      (fun m : ULift.{u} ℕ ↦ (D S m : Set X)) (C S : Set X) := by
    intro S B hB ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨⟨M⟩, fun m hm p hp ↦ ?_⟩
    rcases hp.1 with hpC | rfl
    · exact Metric.self_subset_thickening hε (C S : Set X) hpC
    · refine Metric.mem_thickening_iff.mpr ⟨x S m.down, Or.inr ⟨m.down, rfl⟩, ?_⟩
      have hle1 : (1 : ℝ) / ((m.down + N₀ : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (hm.trans (Nat.le_add_right m.down N₀)))
      rw [dist_comm]; exact (hdist S m.down).trans (hle1.trans_lt hM)
  have hdirP : IsDirectedOrder (Λ × (Λ → ULift.{u} ℕ)) := ⟨fun p q ↦ by
    obtain ⟨S, hpS, hqS⟩ := directed_of (· ≤ ·) p.1 q.1
    exact ⟨(S, fun s ↦ ⟨max (p.2 s).down (q.2 s).down⟩),
      ⟨hpS, fun s ↦ le_max_left _ _⟩, ⟨hqS, fun s ↦ le_max_right _ _⟩⟩⟩
  have hneP : Nonempty (Λ × (Λ → ULift.{u} ℕ)) := ⟨(Classical.arbitrary Λ, fun _ ↦ ⟨0⟩)⟩
  have hdiag_born := (ht (fun p : Λ × (Λ → ULift.{u} ℕ) ↦ D p.1 (p.2 p.1)) A).mp
    (kelley_diagonal_tendsto t ((ht C A).mpr hC_born) fun S ↦ (ht (D S) (C S)).mpr (hD_born S))
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (hdiag_born S₀ (isBounded_of_mem_nonemptySets hS₀) δ hδ)
  exact hyball p₀.1 (p₀.2 p₀.1).down
    (by simpa [A, Metric.thickening_singleton] using hp₀ p₀ le_rfl ⟨Or.inr rfl, hy p₀.1 _⟩)

private lemma not_thickening_witness {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {S S₀ : Set X} (hS : S ∈ nonemptySets b) (hS₀ : S₀.Nonempty) (ε : ℝ) (hε : 0 < ε)
    (hun : Metric.thickening ε S₀ ∉ nonemptySets b) :
    ∃ x y, x ∉ S ∧ y ∈ S₀ ∧ dist x y < ε := by
  have hnot : ¬ Metric.thickening ε S₀ ⊆ S := fun hsub ↦ hun
    (subset_mem_nonemptySets (hS₀.mono (Metric.self_subset_thickening hε S₀)) hsub hS)
  obtain ⟨x, hx_th, hxS⟩ := Set.not_subset.mp hnot
  obtain ⟨y, hyS₀, hxy⟩ := Metric.mem_thickening_iff.mp hx_th
  exact ⟨x, y, hxS, hyS₀, hxy⟩

/-- Three-way equivalence (`List.TFAE`) characterizing when upper bornological net convergence on
`NonemptySubsets X` is topological (and compatible with `NonemptySubsets.upperProximalTopology`):
this holds if and only if `b` is stable under small enlargements. -/
theorem tfae_isEnlargementStable_upperBornological_topological
    {X : Type u} [MetricSpace X] (b : Bornology X) :
    List.TFAE
      [ Bornology.IsEnlargementStable X b,
        ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
          (A_ : ι → NonemptySubsets X) (A : NonemptySubsets X),
          Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X) ↔
            Tendsto A_ atTop
              (@nhds _ (NonemptySubsets.upperProximalTopology (nonemptySets b)) A),
        ∃ t : TopologicalSpace (NonemptySubsets X),
          ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
            (A_ : ι → NonemptySubsets X) (A : NonemptySubsets X),
            Tendsto A_ atTop (@nhds _ t A) ↔
              Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X) ] := by
  tfae_have 1 → 2 := fun hb _ _ _ _ _ _ ↦
    isUpperFilterLim_iff_tendsto_upperProximalTopology_of_isEnlargementStable hb
  tfae_have 2 → 3 := fun h ↦
    ⟨NonemptySubsets.upperProximalTopology (nonemptySets b), fun A_ A ↦ (h A_ A).symm⟩
  tfae_have 3 → 1 := by
    rintro ⟨t, ht⟩; by_contra hnot
    rw [isEnlargementStable_iff_nonemptySets] at hnot; push Not at hnot
    obtain ⟨S₀, hS₀, hS₀_un⟩ := hnot
    by_cases hball : ∃ a : X, ∃ r : ℝ, 0 < r ∧ Metric.thickening r {a} ∈ nonemptySets b
    · obtain ⟨a, r, hr, hrmem⟩ := hball
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos hr)
      refine kelley_diagonal_contradiction t ht (Metric.thickening r {a}) S₀
        (isBounded_of_mem_nonemptySets hrmem) hS₀ a (r / 2) (half_pos hr) N₀ fun S hS hsub n ↦ ?_
      let ε : ℝ := 1 / ((n + N₀ : ℝ) + 1)
      have hε : 0 < ε := by positivity
      obtain ⟨x, y, hxS, hyS₀, hxy⟩ :=
        not_thickening_witness hS (nonempty_of_mem_nonemptySets hS₀) ε hε (hS₀_un ε hε)
      refine ⟨x, y, hxS, hyS₀, hxy, fun hyball ↦ ?_⟩
      have hrx : r ≤ dist x a := not_lt.mp fun hxa ↦
        hxS (hsub (by simpa [Metric.thickening_singleton] using hxa))
      have hya : dist y a < r / 2 := by simpa [Metric.mem_ball] using hyball
      have hlt : ε < r / 2 := (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_left N₀ n))).trans_lt hN₀
      linarith [dist_triangle x y a]
    · push Not at hball; obtain ⟨a₀, _⟩ := nonempty_of_mem_nonemptySets hS₀
      have hex_ne : ∃ a : X, a ≠ a₀ := by
        by_contra! hall
        exact hball a₀ 1 zero_lt_one (by
          have : Metric.thickening (1 : ℝ) {a₀} = {a₀} := by ext z; simp [hall z]
          rw [this]; exact singleton_mem_nonemptySets b a₀)
      obtain ⟨a, hne⟩ := hex_ne
      refine kelley_diagonal_contradiction t ht ∅ {a₀} (@Bornology.isBounded_empty X b)
        (singleton_mem_nonemptySets b a₀) a (dist a a₀ / 2) (half_pos (dist_pos.mpr hne)) 0
        fun S hS _ n ↦ ?_
      let ε : ℝ := 1 / ((n + (0 : ℕ) : ℝ) + 1)
      have hε : 0 < ε := by positivity
      obtain ⟨x, y, hxS, hy_eq, hxy⟩ :=
        not_thickening_witness hS (Set.singleton_nonempty a₀) ε hε (hball a₀ ε hε)
      refine ⟨x, y, hxS, hy_eq, hxy, fun hyball ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hy_eq, Metric.mem_ball, dist_comm] at hyball
      linarith [dist_pos.mpr hne]
  tfae_finish

/-- Stability under small enlargements is equivalent to compatibility of upper bornological net
convergence with `NonemptySubsets.upperProximalTopology`. -/
theorem isEnlargementStable_iff_tendsto_upperProximalTopology
    {X : Type u} [MetricSpace X] (b : Bornology X) :
    Bornology.IsEnlargementStable X b ↔
      ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (A_ : ι → NonemptySubsets X) (A : NonemptySubsets X),
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X) ↔
          Tendsto A_ atTop
            (@nhds _ (NonemptySubsets.upperProximalTopology (nonemptySets b)) A) :=
  (tfae_isEnlargementStable_upperBornological_topological b).out 1 2

/-- Stability under small enlargements is equivalent to upper bornological net convergence being
topological on `NonemptySubsets X`. -/
theorem isEnlargementStable_iff_exists_topologicalSpace_isUpperFilterLim
    {X : Type u} [MetricSpace X] (b : Bornology X) :
    Bornology.IsEnlargementStable X b ↔
      ∃ t : TopologicalSpace (NonemptySubsets X),
        ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
          (A_ : ι → NonemptySubsets X) (A : NonemptySubsets X),
          Tendsto A_ atTop (@nhds _ t A) ↔
            Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X) :=
  (tfae_isEnlargementStable_upperBornological_topological b).out 1 3

end EnlargementStableTopological

/-! ### Part 3: Coincidence of $\tau_{b,d}^+$ and $b^+$ on $CL(X)$ (Thm 6.4–Prop 6.7) -/

section DistanceCoincidence

private lemma thickening_mem_of_dichotomy {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hcond : ∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      0 < sInf ((fun x ↦ g x - f x) '' S) →
      funEnlargement S f ∈ nonemptySets b ∨ funEnlargement S g = Set.univ)
    {S : Set X} (hS : S ∈ nonemptySets b) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hne : Metric.thickening (r + ε) S ≠ Set.univ) :
    Metric.thickening r S ∈ nonemptySets b := by
  have hinf : 0 < sInf ((fun _ : X ↦ (r + ε) - r) '' S) :=
    (pos_sInf_sub_iff (nonempty_of_mem_nonemptySets hS)).mpr ⟨ε, hε, fun _ _ ↦ by linarith⟩
  have hmem := (hcond S hS (fun _ ↦ r) (fun _ ↦ r + ε) (fun _ ↦ hr) (fun _ ↦ by linarith)
    hinf).resolve_right (by simpa [funEnlargement_const] using hne)
  simpa [funEnlargement_const] using hmem

/-- Sufficient dichotomy on variable-radius enlargements ensuring that `upperDistTopology`
convergence and upper bornological convergence coincide on `NonemptyCloseds X` along any filter
`L`. -/
theorem tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hcond : ∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      0 < sInf ((fun x ↦ g x - f x) '' S) →
      funEnlargement S f ∈ nonemptySets b ∨ funEnlargement S g = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  refine ⟨isUpperFilterLim_of_tendsto_upperDistTopology_closeds, fun hborn ↦ ?_⟩
  rw [tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss, isUpperFunEnlargementMiss_iff]
  intro S hS f g hf hg hinf hdisj
  have hne_univ : funEnlargement S g ≠ Set.univ := fun huniv ↦
    Set.disjoint_left.mp hdisj A.nonempty.some_mem (huniv ▸ Set.mem_univ _)
  obtain ⟨r, hr, hrgf⟩ := (pos_sInf_sub_iff (nonempty_of_mem_nonemptySets hS)).mp hinf
  exact isUpperFilterLim_closeds_iff_disjoint_thickening.mp
    hborn (funEnlargement S f) ((hcond S hS f g hf hg hinf).resolve_right hne_univ) r hr
    (hdisj.mono_right (thickening_funEnlargement_subset fun x hx ↦ by linarith [hrgf x hx]))

/-- Coincidence of upper `b`-distance convergence and upper `b`-bornological convergence on
`NonemptyCloseds X` holds if and only if for every `S ∈ nonemptySets b` and positive `f, g` with
positive uniform gap `inf_{x ∈ S} (g x - f x) > 0`, either `funEnlargement S f ∈ nonemptySets b`
or `funEnlargement S g = Set.univ`. -/
theorem upperDistTopology_eq_isUpperFilterLim_iff {X : Type u} [MetricSpace X] (b : Bornology X) :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
      (∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        0 < sInf ((fun x ↦ g x - f x) '' S) →
        funEnlargement S f ∈ nonemptySets b ∨ funEnlargement S g = Set.univ) := by
  refine ⟨fun h ↦ ?_, fun hcond _ _ _ _ _ _ ↦
    tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy hcond⟩
  classical
  by_contra hnot; push Not at hnot
  obtain ⟨S₀, hS₀, f, g, hf, hg, hinf, hfnot, hguniv⟩ := hnot
  let Ω := {S : Set X // S ∈ nonemptySets b ∧
    ∃ ε : ℝ, 0 < ε ∧ Metric.thickening ε S ⊆ funEnlargement S₀ g}
  have hdirΩ : IsDirectedOrder Ω := ⟨fun S₁ S₂ ↦ by
    obtain ⟨ε₁, hε₁, hsub₁⟩ := S₁.2.2; obtain ⟨ε₂, hε₂, hsub₂⟩ := S₂.2.2
    refine ⟨⟨S₁.1 ∪ S₂.1, union_mem_nonemptySets S₁.2.1 S₂.2.1, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩,
      Set.subset_union_left, Set.subset_union_right⟩
    rw [Metric.thickening_union]
    exact Set.union_subset ((Metric.thickening_mono (min_le_left _ _) _).trans hsub₁)
      ((Metric.thickening_mono (min_le_right _ _) _).trans hsub₂)⟩
  obtain ⟨r, hr, hrgf⟩ := (pos_sInf_sub_iff (nonempty_of_mem_nonemptySets hS₀)).mp hinf
  have hneΩ : Nonempty Ω := ⟨⟨S₀, hS₀, r, hr,
    (Metric.thickening_subset_of_subset r (subset_funEnlargement fun x _ ↦ hf x)).trans
      (thickening_funEnlargement_subset fun x hx ↦ by linarith [hrgf x hx])⟩⟩
  choose x hx_enl hx_nmem using fun S : Ω ↦ show ∃ x : X, x ∈ funEnlargement S₀ f ∧ x ∉ S.1 by
    by_contra! hsub
    exact hfnot (subset_mem_nonemptySets
      (nonempty_funEnlargement (nonempty_of_mem_nonemptySets hS₀) fun x _ ↦ hf x) hsub S.2.1)
  let A : NonemptyCloseds X := ⟨⟨(funEnlargement S₀ g)ᶜ,
    (isOpen_funEnlargement S₀ g).isClosed_compl⟩, Set.nonempty_compl.mpr hguniv⟩
  let A_ : Ω → NonemptyCloseds X := fun S ↦
    ⟨⟨(A : Set X) ∪ {x S}, A.isClosed.union isClosed_singleton⟩,
      A.nonempty.mono Set.subset_union_left⟩
  have hborn : Bornology.IsUpperFilterLim b atTop (fun S ↦ (A_ S : Set X)) (A : Set X) := by
    rw [isUpperFilterLim_closeds_iff_disjoint_thickening]
    intro S₁ hS₁ ε₁ hε₁ hdisj
    refine eventually_atTop.mpr ⟨⟨S₁, hS₁, ε₁, hε₁, fun z hz ↦
      by_contra fun hnz ↦ Set.disjoint_left.mp hdisj hnz hz⟩, fun S hS ↦ ?_⟩
    refine Set.disjoint_left.mpr fun z hzAS hzS₁ ↦ ?_
    rcases hzAS with hzA | rfl
    · exact Set.disjoint_left.mp hdisj hzA (Metric.self_subset_thickening hε₁ S₁ hzS₁)
    · exact hx_nmem S (hS hzS₁)
  have htend := (h A_ A).mpr hborn
  rw [tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss,
    isUpperFunEnlargementMiss_iff] at htend
  obtain ⟨S, hS⟩ := eventually_atTop.mp (htend S₀ hS₀ f g hf hg hinf disjoint_compl_left)
  exact Set.disjoint_left.mp (hS S le_rfl) (Or.inr rfl) (hx_enl S)

/-- Sufficient condition: if `funEnlargement S f ∈ nonemptySets b` for every `S ∈ nonemptySets b`
and positive `f : X → ℝ`, then `upperDistTopology` convergence and upper bornological
convergence coincide on `NonemptyCloseds X` for every filter `L`. -/
theorem tendsto_upperDistTopology_iff_of_forall_funEnlargement_mem
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hmem : ∀ S ∈ nonemptySets b, ∀ f : X → ℝ, (∀ x, 0 < f x) →
      funEnlargement S f ∈ nonemptySets b)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) :=
  tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy
    fun S hS f _ hf _ _ ↦ Or.inl (hmem S hS f hf)

/-- In an unbounded metric space, if `upperDistTopology` convergence and upper bornological
convergence coincide on `NonemptyCloseds X`, then every nonempty metrically bounded set belongs to
`nonemptySets b`. -/
theorem boundedNonemptySets_subset_of_upperDistTopology_eq_isUpperFilterLim
    {X : Type u} [MetricSpace X] (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set X))
    {b : Bornology X}
    (heq : ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X)) :
    boundedNonemptySets X ⊆ nonemptySets b := by
  have hcond := (upperDistTopology_eq_isUpperFilterLim_iff b).mp heq
  intro B hB
  obtain ⟨⟨x₀, hx₀⟩, hBbd⟩ := mem_boundedNonemptySets_iff.mp hB
  obtain ⟨r, hrB⟩ := (Metric.isBounded_iff_subset_ball x₀).mp hBbd
  have hball_ne : Metric.thickening (max r 1 + 1) {x₀} ≠ Set.univ := fun huniv ↦
    hunbdd ((Metric.isBounded_ball (x := x₀) (r := max r 1 + 1)).subset fun y _ ↦ by
      rw [← Metric.thickening_singleton, huniv]; exact Set.mem_univ y)
  have hball_mem : Metric.ball x₀ (max r 1) ∈ nonemptySets b := by
    simpa [Metric.thickening_singleton] using thickening_mem_of_dichotomy hcond
      (singleton_mem_nonemptySets b x₀) (by positivity) one_pos hball_ne
  exact subset_mem_nonemptySets ⟨x₀, hx₀⟩
    (hrB.trans (Metric.ball_subset_ball (le_max_left r 1))) hball_mem

/-- In an unbounded metric space, if `upperDistTopology` convergence and upper bornological
convergence coincide on `NonemptyCloseds X`, then `nonemptySets b` is closed under every positive
constant thickening `Metric.thickening r S`. -/
theorem thickening_mem_nonemptySets_of_not_isBounded_univ
    {X : Type u} [MetricSpace X] (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set X))
    {b : Bornology X}
    (heq : ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X)) :
    ∀ S ∈ nonemptySets b, ∀ r : ℝ, 0 < r → Metric.thickening r S ∈ nonemptySets b := by
  have hcond := (upperDistTopology_eq_isUpperFilterLim_iff b).mp heq
  have hbd_sub := boundedNonemptySets_subset_of_upperDistTopology_eq_isUpperFilterLim hunbdd heq
  intro S₀ hS₀ r hr
  by_cases hex : ∃ ε : ℝ, 0 < ε ∧ Metric.thickening (r + ε) S₀ ≠ Set.univ
  · obtain ⟨ε, hε, hne⟩ := hex; exact thickening_mem_of_dichotomy hcond hS₀ hr hε hne
  · push Not at hex
    have huniv2r : Metric.thickening (2 * r) S₀ = Set.univ := by simpa [two_mul] using hex r hr
    obtain ⟨x₀, _⟩ := nonempty_of_mem_nonemptySets hS₀
    let S' : Set X := S₀ \ Metric.ball x₀ (3 * r)
    have hS'ne : S'.Nonempty := by
      by_contra hnot
      have hS₀_sub := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hnot)
      refine hunbdd ((Metric.isBounded_ball (x := x₀) (r := 5 * r)).subset fun y _ ↦ ?_)
      obtain ⟨s, hs, hys⟩ := Metric.mem_thickening_iff.mp (huniv2r ▸ Set.mem_univ y)
      exact Metric.mem_ball.mpr
        ((dist_triangle y s x₀).trans_lt (by linarith [Metric.mem_ball.mp (hS₀_sub hs)]))
    have hne52 : Metric.thickening (2 * r + r / 2) S' ≠ Set.univ := fun huniv ↦ by
      obtain ⟨s, hsS', _⟩ := Metric.mem_thickening_iff.mp (huniv ▸ Set.mem_univ x₀)
      linarith [not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hsS'.2 : ¬ dist x₀ s < _)]
    have h2r_S' := thickening_mem_of_dichotomy hcond
      (subset_mem_nonemptySets hS'ne Set.sdiff_subset hS₀) (by positivity) (half_pos hr) hne52
    have h5r_ball : Metric.ball x₀ (5 * r) ∈ nonemptySets b :=
      hbd_sub (mem_boundedNonemptySets_iff.mpr
        ⟨⟨x₀, Metric.mem_ball_self (by positivity)⟩, Metric.isBounded_ball⟩)
    have h2r_sub : Metric.thickening (2 * r) S₀ ⊆
        Metric.thickening (2 * r) S' ∪ Metric.ball x₀ (5 * r) := fun y hy ↦ by
      obtain ⟨s, hs, hys⟩ := Metric.mem_thickening_iff.mp hy
      by_cases hs_ball : s ∈ Metric.ball x₀ (3 * r)
      · right; rw [Metric.mem_ball] at hs_ball ⊢; linarith [dist_triangle y s x₀]
      · left; exact Metric.mem_thickening_iff.mpr ⟨s, ⟨hs, hs_ball⟩, hys⟩
    have huniv_mem := subset_mem_nonemptySets ⟨x₀, Set.mem_univ x₀⟩ (huniv2r ▸ h2r_sub)
      (union_mem_nonemptySets h2r_S' h5r_ball)
    exact subset_mem_nonemptySets ((nonempty_of_mem_nonemptySets hS₀).mono
      (Metric.self_subset_thickening hr S₀)) (Set.subset_univ _) huniv_mem

/-- In an unbounded metric space, coincidence of `upperDistTopology` convergence and upper
bornological convergence on `NonemptyCloseds X` implies `Bornology.IsEnlargementStable X b`. -/
theorem isEnlargementStable_of_not_isBounded_univ
    {X : Type u} [MetricSpace X] (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set X))
    {b : Bornology X}
    (heq : ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X)) :
    Bornology.IsEnlargementStable X b :=
  isEnlargementStable_iff_nonemptySets.mpr fun S hS ↦
    ⟨1, one_pos, thickening_mem_nonemptySets_of_not_isBounded_univ hunbdd heq S hS 1 one_pos⟩

/-- Sufficient density dichotomy: if for every `S ∈ nonemptySets b` and positive `f : X → ℝ`,
either `funEnlargement S f ∈ nonemptySets b` or `closure (funEnlargement S f) = Set.univ`, then
`upperDistTopology` convergence coincides with upper bornological convergence on
`NonemptyCloseds X` for every filter `L`. -/
theorem tendsto_upperDistTopology_iff_of_dense_or_mem
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hdense : ∀ S ∈ nonemptySets b, ∀ f : X → ℝ, (∀ x, 0 < f x) →
      funEnlargement S f ∈ nonemptySets b ∨ closure (funEnlargement S f) = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  refine tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy fun S hS f g hf _ hinf ↦ ?_
  refine (hdense S hS f hf).imp_right fun hcl ↦ ?_
  obtain ⟨r, hr, hrgf⟩ := (pos_sInf_sub_iff (nonempty_of_mem_nonemptySets hS)).mp hinf
  exact Set.eq_univ_of_univ_subset (hcl ▸ closure_funEnlargement_subset hr hrgf)

end DistanceCoincidence

/-! ### Part 4: Example 6.8 and Almost Convex Equivalence (Theorem 6.9) -/

section Example68

/-- Set of prime powers `{(p : ℝ) ^ (n + 1) | n : ℕ}` in `ℝ`. -/
def ex68PrimeSetReal (p : ℕ) : Set ℝ := {(p : ℝ) ^ (n + 1) | n : ℕ}

/-- Definitional unfolding of `ex68PrimeSetReal`. -/
theorem ex68PrimeSetReal_def (p : ℕ) : ex68PrimeSetReal p = {(p : ℝ) ^ (n + 1) | n : ℕ} := by rfl

/-- Underlying subset `[0, 1] ∪ ⋃_{p prime} {(p : ℝ) ^ (n + 1) | n : ℕ}` of `ℝ` for the
non-almost-convex separating metric space. -/
def ex68Set : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ ⋃ p ∈ {p : ℕ | p.Prime}, ex68PrimeSetReal p

/-- Definitional unfolding of `ex68Set`. -/
theorem ex68Set_def :
    ex68Set = Set.Icc (0 : ℝ) 1 ∪ ⋃ p ∈ {p : ℕ | p.Prime}, ex68PrimeSetReal p := by rfl

/-- Carrier type for the separating metric space built on `[0, 1]` and prime powers. -/
@[ext]
structure Ex68Space where
  /-- Underlying real value inside `ex68Set`. -/
  val : ℝ
  /-- Membership proof in `ex68Set`. -/
  mem : val ∈ ex68Set

/-- The prime-power fiber `{x : Ex68Space | ∃ n : ℕ, x.val = (p : ℝ) ^ (n + 1)}`. -/
def ex68PrimeFiber (p : ℕ) : Set Ex68Space := {x | ∃ n : ℕ, x.val = (p : ℝ) ^ (n + 1)}

/-- Definitional unfolding of `ex68PrimeFiber`. -/
theorem ex68PrimeFiber_def (p : ℕ) :
    ex68PrimeFiber p = {x | ∃ n : ℕ, x.val = (p : ℝ) ^ (n + 1)} := by rfl

@[simp, grind =]
theorem mem_ex68PrimeFiber_iff {p : ℕ} {x : Ex68Space} :
    x ∈ ex68PrimeFiber p ↔ ∃ n : ℕ, x.val = (p : ℝ) ^ (n + 1) := by rfl

/-- Embed a point `t ∈ [0, 1]` into `Ex68Space`. -/
def ex68UnitPt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Ex68Space := ⟨t, Or.inl ht⟩

/-- Embed a prime power `p ^ (n + 1)` (`p.Prime`) into `Ex68Space`. -/
def ex68PrimePt (p : ℕ) (hp : p.Prime) (n : ℕ) : Ex68Space :=
  ⟨(p : ℝ) ^ (n + 1), Or.inr (Set.mem_biUnion hp ⟨n, rfl⟩)⟩

@[simp, grind =]
theorem val_ex68UnitPt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (ex68UnitPt t ht).val = t := by rfl

@[simp, grind =]
theorem val_ex68PrimePt (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (ex68PrimePt p hp n).val = (p : ℝ) ^ (n + 1) := by rfl

private lemma prime_pow_gt_one {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (1 : ℝ) < (p : ℝ) ^ (n + 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) (Nat.le_add_left 1 n)
  linarith [pow_one (p : ℝ)]

private lemma ex68PrimeFiber_eq_of_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : Ex68Space} (hx : x ∈ ex68PrimeFiber p) (hy : x ∈ ex68PrimeFiber q) : p = q := by
  obtain ⟨n, hxn⟩ := hx; obtain ⟨m, hxm⟩ := hy
  have hnat : p ^ (n + 1) = q ^ (m + 1) := by
    exact_mod_cast show ((p ^ (n + 1) : ℕ) : ℝ) = ((q ^ (m + 1) : ℕ) : ℝ) by push_cast; linarith
  exact (hq.eq_one_or_self_of_dvd p
    (hp.dvd_of_dvd_pow (hnat ▸ dvd_pow_self p (Nat.succ_ne_zero n)))).resolve_left hp.ne_one

private lemma ex68Unit_notMem_primeFiber {p : ℕ} (hp : p.Prime) {x : Ex68Space}
    (hx : x.val ∈ Set.Icc (0 : ℝ) 1) : x ∉ ex68PrimeFiber p :=
  fun ⟨n, hn⟩ ↦ by linarith [hx.2, prime_pow_gt_one hp n]

private lemma ex68_cases (x : Ex68Space) :
    x.val ∈ Set.Icc (0 : ℝ) 1 ∨ ∃ p : ℕ, p.Prime ∧ x ∈ ex68PrimeFiber p :=
  x.mem.elim Or.inl fun hxU ↦ let ⟨p, hp, n, hpn⟩ := Set.mem_iUnion₂.mp hxU
    Or.inr ⟨p, hp, n, hpn.symm⟩

private lemma ex68_prime_geom_sum (q : ℕ) :
    1 + ∑ r ∈ Finset.Icc 1 q, (1 / 2 : ℝ) ^ r = 2 - (1 / 2 : ℝ) ^ q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have hsplit : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    linarith [show (1 / 2 : ℝ) ^ (q + 1) = (1 / 2 : ℝ) ^ q / 2 by rw [pow_succ]; ring]

/-- Explicit metric distance function on `Ex68Space`. -/
noncomputable def ex68Dist (x y : Ex68Space) : ℝ := by
  classical
  exact if x = y then 0
    else if hx : ∃ p : ℕ, p.Prime ∧ x ∈ ex68PrimeFiber p then
      if hy : ∃ q : ℕ, q.Prime ∧ y ∈ ex68PrimeFiber q then
        2 - (1 / 2 : ℝ) ^ (max hx.choose hy.choose)
      else 2
    else 2

private lemma ex68Dist_self (x : Ex68Space) : ex68Dist x x = 0 := by classical simp [ex68Dist]

private lemma ex68Dist_bounds {x y : Ex68Space} (hne : x ≠ y) :
    (3 / 2 : ℝ) ≤ ex68Dist x y ∧ ex68Dist x y ≤ 2 := by
  classical
  dsimp only [ex68Dist]; simp only [hne, ↓reduceIte]
  split_ifs with hx hy <;> [skip; norm_num; norm_num]
  have hmax : 1 ≤ max hx.choose hy.choose := le_max_of_le_left hx.choose_spec.1.one_lt.le
  have hpow_le : (1 / 2 : ℝ) ^ (max hx.choose hy.choose) ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) hmax
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ (max hx.choose hy.choose) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Custom metric space instance on `Ex68Space` with nonzero distances in `[3 / 2, 2]`. -/
noncomputable instance instMetricSpaceEx68Space : MetricSpace Ex68Space where
  dist := ex68Dist
  dist_self x := by exact ex68Dist_self x
  dist_comm x y := by
    classical
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      dsimp only [ex68Dist]; simp only [hxy, hyx, ↓reduceIte]
      by_cases hx : ∃ p : ℕ, p.Prime ∧ x ∈ ex68PrimeFiber p <;>
        by_cases hy : ∃ q : ℕ, q.Prime ∧ y ∈ ex68PrimeFiber q <;>
        simp only [hx, hy, ↓reduceDIte, max_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; rw [ex68Dist_self]
      by_cases hxy : x = y
      · subst hxy; rw [ex68Dist_self]; norm_num
      · linarith [(ex68Dist_bounds hxy).1, (ex68Dist_bounds (Ne.symm hxy)).1]
    · by_cases hxy : x = y
      · subst hxy; rw [ex68Dist_self, zero_add]
      · by_cases hyz : y = z
        · subst hyz; rw [ex68Dist_self, add_zero]
        · linarith [(ex68Dist_bounds hxz).2, (ex68Dist_bounds hxy).1, (ex68Dist_bounds hyz).1]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne; linarith [(ex68Dist_bounds hne).1, show ex68Dist x y = 0 from h]

/-- Nonzero distances in `Ex68Space` lie in `[3 / 2, 2]`. -/
theorem ex68_three_halves_le_dist {x y : Ex68Space} (hne : x ≠ y) :
    (3 / 2 : ℝ) ≤ dist x y ∧ dist x y ≤ 2 :=
  ex68Dist_bounds hne

/-- Between distinct points of `Ex68Space`, if `x ∈ [0, 1]` then `dist x y = 2`. -/
theorem ex68_dist_unit_left {x y : Ex68Space} (hne : x ≠ y) (hx : x.val ∈ Set.Icc (0 : ℝ) 1) :
    dist x y = 2 := by
  classical
  have hnot : ¬ ∃ p : ℕ, p.Prime ∧ x ∈ ex68PrimeFiber p := fun ⟨_, hp, hxp⟩ ↦
    ex68Unit_notMem_primeFiber hp hx hxp
  change ex68Dist x y = 2; dsimp only [ex68Dist]; simp only [hne, ↓reduceIte, hnot, ↓reduceDIte]

private lemma ex68_dist_prime_max {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x y : Ex68Space}
    (hne : x ≠ y) (hx : x ∈ ex68PrimeFiber p) (hy : y ∈ ex68PrimeFiber q) :
    dist x y = 2 - (1 / 2 : ℝ) ^ (max p q) := by
  classical
  have hex : ∃ p' : ℕ, p'.Prime ∧ x ∈ ex68PrimeFiber p' := ⟨p, hp, hx⟩
  have hey : ∃ q' : ℕ, q'.Prime ∧ y ∈ ex68PrimeFiber q' := ⟨q, hq, hy⟩
  have hchx := ex68PrimeFiber_eq_of_mem hex.choose_spec.1 hp hex.choose_spec.2 hx
  have hchy := ex68PrimeFiber_eq_of_mem hey.choose_spec.1 hq hey.choose_spec.2 hy
  change ex68Dist x y = _; dsimp only [ex68Dist]
  simp only [hne, ↓reduceIte, hex, hey, ↓reduceDIte, hchx, hchy]

/-- Between distinct points in prime fibers `p ≤ q`, `dist x y = 2 - (1 / 2) ^ q` and equals
`1 + ∑ r ∈ Finset.Icc 1 q, (1 / 2) ^ r`. -/
theorem ex68_dist_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    {x y : Ex68Space} (hne : x ≠ y) (hx : x ∈ ex68PrimeFiber p) (hy : y ∈ ex68PrimeFiber q) :
    dist x y = 2 - (1 / 2 : ℝ) ^ q ∧
      dist x y = 1 + ∑ r ∈ Finset.Icc 1 q, (1 / 2 : ℝ) ^ r :=
  have hdist : dist x y = 2 - (1 / 2 : ℝ) ^ q := by
    rw [ex68_dist_prime_max hp hq hne hx hy, max_eq_right hpq]
  ⟨hdist, hdist.trans (ex68_prime_geom_sum q).symm⟩

/-- The bornology on `Ex68Space` generated by `{ex68PrimeFiber p ∪ F | p.Prime, F.Finite}`. -/
@[instance_reducible]
def ex68Bornology : Bornology Ex68Space :=
  Bornology.generateFrom
    {S : Set Ex68Space | ∃ p : ℕ, p.Prime ∧ ∃ F : Set Ex68Space, F.Finite ∧
      S = ex68PrimeFiber p ∪ F}

/-- Definitional unfolding of `ex68Bornology`. -/
theorem ex68Bornology_def :
    ex68Bornology = Bornology.generateFrom
      {S : Set Ex68Space | ∃ p : ℕ, p.Prime ∧ ∃ F : Set Ex68Space, F.Finite ∧
        S = ex68PrimeFiber p ∪ F} := by rfl

/-- Bounded sets in `ex68Bornology` are precisely subsets of `F₀ ∪ ⋃ p ∈ P₀, ex68PrimeFiber p`
for a finite set `F₀` and a finite set of primes `P₀`. -/
theorem isBounded_ex68Bornology_iff {S : Set Ex68Space} :
    @Bornology.IsBounded Ex68Space ex68Bornology S ↔
      ∃ F₀ : Set Ex68Space, F₀.Finite ∧ ∃ P₀ : Finset ℕ, (∀ p ∈ P₀, p.Prime) ∧
        S ⊆ F₀ ∪ ⋃ p ∈ P₀, ex68PrimeFiber p := by
  classical
  rw [ex68Bornology_def, Bornology.isBounded_generateFrom_iff]
  constructor
  · rintro ⟨F, hF, T, hT, hTg, hsub⟩
    choose p hp Ft hFt hTeq using fun t : T ↦ hTg t.2
    let P₀ : Finset ℕ := hT.toFinset.attach.image fun t ↦ p ⟨t.1, hT.mem_toFinset.mp t.2⟩
    have : Finite T := hT.to_subtype
    refine ⟨F ∪ ⋃ t : T, Ft t, hF.union (Set.finite_iUnion fun t ↦ hFt t), P₀,
      fun q hq ↦ let ⟨t, _, ht⟩ := Finset.mem_image.mp hq; ht ▸ hp _,
      hsub.trans (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        (Set.sUnion_subset fun t ht x hx ↦ ?_))⟩
    rcases (hTeq ⟨t, ht⟩).subset hx with hxp | hxF
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨p ⟨t, ht⟩, Finset.mem_image.mpr
        ⟨⟨t, hT.mem_toFinset.mpr ht⟩, Finset.mem_attach _ _, rfl⟩, hxp⟩)
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hxF⟩))
  · rintro ⟨F₀, hF₀, P₀, hP₀, hsub⟩
    refine ⟨F₀, hF₀, (fun p ↦ ex68PrimeFiber p ∪ ∅) '' (P₀ : Set ℕ), P₀.finite_toSet.image _,
      fun _ ⟨p, hp, heq⟩ ↦ heq ▸ ⟨p, hP₀ p hp, ∅, Set.finite_empty, rfl⟩,
      hsub.trans (Set.union_subset Set.subset_union_left (Set.iUnion₂_subset fun p hp x hx ↦
        Or.inr (Set.mem_sUnion.mpr ⟨_, Set.mem_image_of_mem _ hp, Or.inl hx⟩)))⟩

/-- Membership characterization of `nonemptySets ex68Bornology` (not `@[simp]`). -/
theorem mem_nonemptySets_ex68Bornology_iff {S : Set Ex68Space} :
    S ∈ nonemptySets ex68Bornology ↔
      S.Nonempty ∧ ∃ F₀ : Set Ex68Space, F₀.Finite ∧ ∃ P₀ : Finset ℕ, (∀ p ∈ P₀, p.Prime) ∧
        S ⊆ F₀ ∪ ⋃ p ∈ P₀, ex68PrimeFiber p := by
  rw [mem_nonemptySets, isBounded_ex68Bornology_iff]

private lemma ex68_dist_lt_two_imp_prime {x y : Ex68Space} (hne : y ≠ x) (hlt : dist y x < 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x ∈ ex68PrimeFiber p ∧ y ∈ ex68PrimeFiber q ∧
      dist y x = 2 - (1 / 2 : ℝ) ^ max q p := by
  obtain ⟨p, hp, hxp⟩ := (ex68_cases x).resolve_left fun h ↦ by
    linarith [ex68_dist_unit_left (Ne.symm hne) h, dist_comm y x]
  obtain ⟨q, hq, hyq⟩ := (ex68_cases y).resolve_left fun h ↦ by
    linarith [ex68_dist_unit_left hne h]
  exact ⟨p, q, hp, hq, hxp, hyq, ex68_dist_prime_max hq hp hne hyq hxp⟩

/-- The variable-radius enlargement dichotomy holds on `(Ex68Space, ex68Bornology)`. -/
theorem ex68_funEnlargement_dichotomy :
    ∀ S ∈ nonemptySets ex68Bornology, ∀ f g : Ex68Space → ℝ,
      (∀ x, 0 < f x) → (∀ x, 0 < g x) → 0 < sInf ((fun x ↦ g x - f x) '' S) →
      funEnlargement S f ∈ nonemptySets ex68Bornology ∨ funEnlargement S g = Set.univ := by
  classical
  intro S hS f g hf hg hinf
  obtain ⟨hSne, F₀, hF₀, P₀, hP₀, hSsub⟩ := mem_nonemptySets_ex68Bornology_iff.mp hS
  obtain ⟨r, _, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
  by_cases hc : ∃ c : ℝ, c < 2 ∧ ∀ x ∈ S, f x ≤ c
  · left
    obtain ⟨c, hc2, hfc⟩ := hc
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hc2) (by norm_num : (1 / 2 : ℝ) < 1)
    let P_all : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
    refine mem_nonemptySets_ex68Bornology_iff.mpr
      ⟨nonempty_funEnlargement hSne fun x _ ↦ hf x, F₀, hF₀, P₀ ∪ P_all,
        fun p hp ↦ (Finset.mem_union.mp hp).elim (hP₀ p) fun h ↦ (Finset.mem_filter.mp h).2,
        fun y hy ↦ ?_⟩
    obtain ⟨x, hxS, hxy⟩ := mem_funEnlargement_iff.mp hy
    have hxy_lt : dist y x < c := hxy.trans_le (hfc x hxS)
    by_cases hyx : y = x
    · subst hyx
      exact (hSsub hxS).elim Or.inl fun hxP ↦ let ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxP
        Or.inr (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_union_left P_all hp, hxp⟩)
    · obtain ⟨p, q, _, hq, _, hyq, hdist_max⟩ := ex68_dist_lt_two_imp_prime hyx (hxy_lt.trans hc2)
      have hmax_lt : max q p < N := by
        by_contra! hle
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hle
        linarith
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_union_right P₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (((le_max_left q p).trans_lt hmax_lt).trans (Nat.lt_succ_self N)),
          hq⟩), hyq⟩)
  · right; push Not at hc
    obtain ⟨x, hxS, hfx⟩ := hc (2 - r / 2) (by linarith)
    have hgx : 2 < g x := by linarith [hrgf x hxS]
    refine Set.eq_univ_iff_forall.mpr fun y ↦ mem_funEnlargement_iff.mpr ⟨x, hxS, ?_⟩
    by_cases hyx : y = x
    · rw [hyx, dist_self]; exact hg x
    · exact (ex68_three_halves_le_dist hyx).2.trans_lt hgx

/-- Consequently, on `(Ex68Space, ex68Bornology)`, upper `b`-distance convergence coincides with
upper `b`-bornological convergence on `NonemptyCloseds Ex68Space`. -/
theorem ex68_upperDistTopology_iff_isUpperFilterLim {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds Ex68Space} {A : NonemptyCloseds Ex68Space} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets ex68Bornology)) A) ↔
      Bornology.IsUpperFilterLim ex68Bornology L (fun i ↦ (A_ i : Set Ex68Space))
        (A : Set Ex68Space) :=
  tendsto_upperDistTopology_iff_of_funEnlargement_dichotomy ex68_funEnlargement_dichotomy

/-- Witness function `f(2 ^ (n + 1)) = 2 - 1 / (n + 2)` on `Ex68Space`. -/
noncomputable def ex68TestFun (x : Ex68Space) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, x.val = (2 : ℝ) ^ (n + 1) then 2 - 1 / ((h.choose : ℝ) + 2) else 1

/-- `ex68TestFun` is strictly positive everywhere on `Ex68Space`. -/
theorem ex68TestFun_pos (x : Ex68Space) : 0 < ex68TestFun x := by
  classical
  simp only [ex68TestFun]
  split_ifs with h <;> [skip; exact one_pos]
  linarith [one_div_le_one_div_of_le two_pos
    (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) h.choose) : (2 : ℝ) ≤ _ + 2)]

/-- Evaluation of `ex68TestFun` at `2 ^ (n + 1)`. -/
theorem ex68TestFun_apply (n : ℕ) :
    ex68TestFun (ex68PrimePt 2 Nat.prime_two n) = 2 - 1 / ((n : ℝ) + 2) := by
  classical
  have h : ∃ m : ℕ, (ex68PrimePt 2 Nat.prime_two n).val = (2 : ℝ) ^ (m + 1) := ⟨n, rfl⟩
  have heq : h.choose = n := by
    have hinj := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    exact Nat.succ.inj (hinj ((val_ex68PrimePt 2 Nat.prime_two n).symm.trans h.choose_spec)).symm
  simp only [ex68TestFun, h, ↓reduceDIte, heq]

/-- The prime-power fiber `ex68PrimeFiber 2` and `ex68TestFun` violate the dense-or-bounded
condition on `Ex68Space`. -/
theorem ex68_not_dense_or_mem :
    ex68PrimeFiber 2 ∈ nonemptySets ex68Bornology ∧
      funEnlargement (ex68PrimeFiber 2) ex68TestFun ∉ nonemptySets ex68Bornology ∧
      closure (funEnlargement (ex68PrimeFiber 2) ex68TestFun) ≠ Set.univ := by
  have hE2_mem : ex68PrimeFiber 2 ∈ nonemptySets ex68Bornology :=
    mem_nonemptySets_ex68Bornology_iff.mpr ⟨⟨ex68PrimePt 2 Nat.prime_two 0, 0, rfl⟩,
      ∅, Set.finite_empty, {2}, fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ Nat.prime_two,
      fun _ hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨2, Finset.mem_singleton_self 2, hx⟩)⟩
  have hE_sub : ∀ q : ℕ, q.Prime →
      ex68PrimeFiber q ⊆ funEnlargement (ex68PrimeFiber 2) ex68TestFun := by
    intro q hq y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (max q 2))
    let x := ex68PrimePt 2 Nat.prime_two n
    refine mem_funEnlargement_iff.mpr ⟨x, ⟨n, rfl⟩, ?_⟩
    rw [ex68TestFun_apply]
    by_cases hyx : y = x
    · rw [hyx, dist_self]; linarith [ex68TestFun_pos x, ex68TestFun_apply n]
    · have hdist_le := ex68_dist_prime_max hq Nat.prime_two hyx hy ⟨n, rfl⟩
      have hinv_lt : (1 : ℝ) / ((n : ℝ) + 2) < (1 / 2 : ℝ) ^ (max q 2) :=
        (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
      linarith
  refine ⟨hE2_mem, fun hmem ↦ ?_, fun huniv ↦ ?_⟩
  · obtain ⟨_, F₀, hF₀, P₀, hP₀, hsub⟩ := mem_nonemptySets_ex68Bornology_iff.mp hmem
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (P₀.sup id + 1)
    have hq_nmem : q ∉ P₀ := fun hqP ↦ by
      have hle : q ≤ P₀.sup id := Finset.le_sup (f := id) hqP; omega
    have hFq_sub : ex68PrimeFiber q ⊆ F₀ := fun y hy ↦ (hsub (hE_sub q hq_prime hy)).elim id
      fun hyP ↦ let ⟨p, hpP, hyp⟩ := Set.mem_iUnion₂.mp hyP
        False.elim (hq_nmem ((ex68PrimeFiber_eq_of_mem hq_prime (hP₀ p hpP) hy hyp) ▸ hpP))
    have hinj : Function.Injective (fun n : ℕ ↦ ex68PrimePt q hq_prime n) := fun m n hmn ↦
      Nat.succ.inj (pow_right_injective₀ (by exact_mod_cast hq_prime.pos)
        (by exact_mod_cast hq_prime.ne_one) (congr_arg Ex68Space.val hmn))
    exact Set.infinite_range_of_injective hinj (hF₀.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hFq_sub ⟨n, rfl⟩)
  · let z : Ex68Space := ex68UnitPt 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.mp (huniv ▸ Set.mem_univ z) 1 one_pos
    have hne : z ≠ y := fun heq ↦ by
      obtain ⟨x, hx2, hzx⟩ := mem_funEnlargement_iff.mp (heq ▸ hy)
      have hne_zx : z ≠ x := fun h ↦ ex68Unit_notMem_primeFiber Nat.prime_two
        (⟨le_rfl, zero_le_one⟩ : z.val ∈ Set.Icc (0 : ℝ) 1) (h ▸ hx2)
      rw [ex68_dist_unit_left hne_zx ⟨le_rfl, zero_le_one⟩] at hzx
      obtain ⟨n, hn⟩ := hx2
      rw [show x = ex68PrimePt 2 Nat.prime_two n from Ex68Space.ext hn, ex68TestFun_apply] at hzx
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    linarith [(ex68_three_halves_le_dist hne).1]

end Example68

section AlmostConvexCoincidence

/-- On an almost convex metric space, coincidence of `upperDistTopology` convergence and upper
bornological convergence on `NonemptyCloseds X` is equivalent to the dense-or-bounded dichotomy
for variable-radius enlargements. -/
theorem upperDistTopology_eq_isUpperFilterLim_iff_dense_of_isAlmostConvex
    {X : Type u} [MetricSpace X] [Metric.IsAlmostConvex X] (b : Bornology X) :
    (∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
      Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
        Bornology.IsUpperFilterLim b atTop (fun i ↦ (A_ i : Set X)) (A : Set X)) ↔
      (∀ S ∈ nonemptySets b, ∀ f : X → ℝ, (∀ x, 0 < f x) →
        funEnlargement S f ∈ nonemptySets b ∨ closure (funEnlargement S f) = Set.univ) := by
  refine ⟨fun heq ↦ ?_, fun hdense _ _ _ _ _ _ ↦
    tendsto_upperDistTopology_iff_of_dense_or_mem hdense⟩
  have hcond := (upperDistTopology_eq_isUpperFilterLim_iff b).mp heq
  intro S hS f hf; by_contra hnot; push Not at hnot
  obtain ⟨hf_not, hcl_ne⟩ := hnot; obtain ⟨p, hp⟩ := Set.nonempty_compl.mpr hcl_ne
  let r : ℝ := Metric.infDist p (funEnlargement S f) / 2
  have hr : 0 < r := half_pos ((Metric.infDist_pos_iff_notMem_closure
    (nonempty_funEnlargement (nonempty_of_mem_nonemptySets hS) fun x _ ↦ hf x)).mp
    (by simpa using hp))
  let g : X → ℝ := fun x ↦ f x + r
  have hg : ∀ x, 0 < g x := fun x ↦ add_pos (hf x) hr
  have hinf_sub : 0 < sInf ((fun x ↦ g x - f x) '' S) :=
    (pos_sInf_sub_iff (nonempty_of_mem_nonemptySets hS)).mpr
      ⟨r, hr, fun x _ ↦ by dsimp [g]; linarith⟩
  have hg_sub : funEnlargement S g ⊆ Metric.thickening r (funEnlargement S f) := by
    intro y hy; obtain ⟨x, hxS, hyx⟩ := mem_funEnlargement_iff.mp hy
    refine Metric.thickening_subset_of_subset r (fun z hz ↦ mem_funEnlargement_iff.mpr
      ⟨x, hxS, Metric.mem_ball.mp hz⟩) ?_
    rwa [Metric.IsAlmostConvex.thickening_thickening_singleton (hf x) hr x]
  rcases hcond S hS f g hf hg hinf_sub with hfmem | hgu
  · exact hf_not hfmem
  · obtain ⟨y, hy_enl, hpy⟩ := Metric.mem_thickening_iff.mp (hg_sub (hgu ▸ Set.mem_univ p))
    dsimp [r] at hpy hr; linarith [Metric.infDist_le_dist_of_mem (x := p) hy_enl]

end AlmostConvexCoincidence

/-! ### Part 5: Beer–Levi Closed-Enlargement Sufficiency and Example 6.10 -/

section GapVsDistCoincidence

/-- Sufficiency direction of the Beer–Levi closed-enlargement theorem: if for every
`S ∈ nonemptySets b` and `r > 0`, either `Metric.cthickening r S ∈ nonemptySets b` or
`Metric.cthickening r S = Set.univ`, then `NonemptyCloseds.upperGapTopology (nonemptySets b)`
convergence coincides with `Bornology.IsUpperFilterLim b` for every filter `L`. -/
theorem closedEnlargementStable_imp_upperGapConv_eq_upperBornConv
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hstab : ∀ S ∈ nonemptySets b, ∀ r : ℝ, 0 < r →
      Metric.cthickening r S ∈ nonemptySets b ∨ Metric.cthickening r S = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A) ↔
      Bornology.IsUpperFilterLim b L (fun i ↦ (A_ i : Set X)) (A : Set X) := by
  refine ⟨isUpperFilterLim_of_tendsto_upperGapTopology_closeds, fun hborn ↦ ?_⟩
  rw [tendsto_upperGapTopology_iff_disjoint_thickening_closeds
    (fun _ hS ↦ nonempty_of_mem_nonemptySets hS)]
  intro S hS α ε hα hαε hdisj
  have hsub_th :
      Metric.thickening ((ε - α) / 2) (Metric.cthickening α S) ⊆ Metric.thickening ε S :=
    (Metric.thickening_cthickening_subset ((ε - α) / 2) hα.le S).trans
      (Metric.thickening_mono (by linarith) S)
  have hne_univ : Metric.cthickening α S ≠ Set.univ := fun huniv ↦ by
    have hth : Metric.thickening ε S = Set.univ := Set.eq_univ_of_univ_subset
      (huniv ▸ (Metric.self_subset_thickening (half_pos (sub_pos.mpr hαε)) _).trans hsub_th)
    exact Set.disjoint_left.mp hdisj A.nonempty.some_mem (hth ▸ Set.mem_univ _)
  exact (isUpperFilterLim_closeds_iff_disjoint_thickening.mp hborn (Metric.cthickening α S)
    ((hstab S hS α hα).resolve_right hne_univ) ((ε - α) / 2) (half_pos (sub_pos.mpr hαε))
    (hdisj.mono_right hsub_th)).mono
    fun i hi ↦ hi.mono_right (Metric.thickening_subset_cthickening α S)

/-- Horizontal strip `ℝ × [-n, n]` inside `EuclideanSpace ℝ (Fin 2)`. -/
def ex610Strip (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 1| ≤ (n : ℝ)}

/-- Definitional unfolding of `ex610Strip`. -/
theorem ex610Strip_def (n : ℕ) : ex610Strip n = {p | |p 1| ≤ (n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_ex610Strip_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex610Strip n ↔ |p 1| ≤ (n : ℝ) := by rfl

/-- The horizontal-strip bornology on `EuclideanSpace ℝ (Fin 2)`. -/
@[instance_reducible]
def ex610Bornology : Bornology (EuclideanSpace ℝ (Fin 2)) :=
  Bornology.generateFrom (Set.range ex610Strip)

/-- Definitional unfolding of `ex610Bornology`. -/
theorem ex610Bornology_def :
    ex610Bornology = Bornology.generateFrom (Set.range ex610Strip) := by rfl

/-- Bounded sets in `ex610Bornology` are precisely subsets of some `ex610Strip n`. -/
theorem isBounded_ex610Bornology_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    @Bornology.IsBounded (EuclideanSpace ℝ (Fin 2)) ex610Bornology S ↔
      ∃ n : ℕ, S ⊆ ex610Strip n := by
  classical
  rw [ex610Bornology_def, Bornology.isBounded_generateFrom_iff]
  constructor
  · rintro ⟨F, hF, T, hT, hTr, hsub⟩
    let Nf : ℕ := hF.toFinset.sup fun p : EuclideanSpace ℝ (Fin 2) ↦ ⌈|p 1|⌉₊
    choose idx hidx using fun t : T ↦ hTr t.2
    let Nt : ℕ := hT.toFinset.attach.sup fun t ↦ idx ⟨t.1, hT.mem_toFinset.mp t.2⟩
    refine ⟨max Nf Nt, hsub.trans (Set.union_subset (fun p hp ↦ ?_) (Set.sUnion_subset
      fun t ht p hp ↦ ?_))⟩
    · exact ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup
        (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ ⌈|q 1|⌉₊) (hF.mem_toFinset.mpr hp)))).trans
        (Nat.cast_le.mpr (le_max_left Nf Nt))
    · have hle : idx ⟨t, ht⟩ ≤ Nt := Finset.le_sup
        (f := fun s : {x // x ∈ hT.toFinset} ↦ idx ⟨s.1, hT.mem_toFinset.mp s.2⟩)
        (Finset.mem_attach _ ⟨t, hT.mem_toFinset.mpr ht⟩)
      exact (mem_ex610Strip_iff.mp ((hidx ⟨t, ht⟩).symm.subset hp)).trans
        (Nat.cast_le.mpr (hle.trans (le_max_right Nf Nt)))
  · rintro ⟨n, hn⟩
    exact ⟨∅, Set.finite_empty, {ex610Strip n}, Set.finite_singleton _,
      Set.singleton_subset_iff.mpr (Set.mem_range_self n), by simpa using hn⟩

/-- Membership characterization of `nonemptySets ex610Bornology` (not `@[simp]`). -/
theorem mem_nonemptySets_ex610Bornology_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ nonemptySets ex610Bornology ↔ S.Nonempty ∧ ∃ n : ℕ, S ⊆ ex610Strip n := by
  rw [mem_nonemptySets, isBounded_ex610Bornology_iff]

/-- Every closed `r`-thickening of a member of `nonemptySets ex610Bornology` remains in
`nonemptySets ex610Bornology`. -/
theorem ex610_cthickening_mem_nonemptySets :
    ∀ S ∈ nonemptySets ex610Bornology, ∀ r : ℝ, 0 < r →
      Metric.cthickening r S ∈ nonemptySets ex610Bornology := by
  intro S hS r hr
  obtain ⟨hSne, n, hn⟩ := mem_nonemptySets_ex610Bornology_iff.mp hS
  obtain ⟨m, hm⟩ := exists_nat_gt (r + 1)
  refine mem_nonemptySets_ex610Bornology_iff.mpr ⟨hSne.mono
    ((Metric.self_subset_thickening hr S).trans (Metric.thickening_subset_cthickening r S)),
    n + m, fun q hq ↦ ?_⟩
  obtain ⟨s, hs, hqs⟩ := Metric.infEDist_lt_iff.mp ((Metric.mem_cthickening_iff.mp hq).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < r + 1)).mpr (lt_add_one r)))
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hqs
  have hq1 : |q 1| ≤ |q 1 - s 1| + |s 1| := by
    simpa [sub_add_cancel] using abs_add_le (q 1 - s 1) (s 1)
  rw [mem_ex610Strip_iff, Nat.cast_add]
  linarith [Real.dist_eq (q 1) (s 1) ▸ PiLp.dist_apply_le q s 1, mem_ex610Strip_iff.mp (hn hs)]

/-- On `NonemptyCloseds (EuclideanSpace ℝ (Fin 2))`,
`upperGapTopology (nonemptySets ex610Bornology)` convergence coincides with
`ex610Bornology`-upper bornological convergence for any filter `L`. -/
theorem ex610_upperGapTopology_iff_isUpperFilterLim {ι : Type*} {L : Filter ι}
    {A_ : ι → NonemptyCloseds (EuclideanSpace ℝ (Fin 2))}
    {A : NonemptyCloseds (EuclideanSpace ℝ (Fin 2))} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets ex610Bornology)) A) ↔
      Bornology.IsUpperFilterLim ex610Bornology L (fun i ↦ (A_ i : Set _)) (A : Set _) :=
  closedEnlargementStable_imp_upperGapConv_eq_upperBornConv
    fun S hS r hr ↦ Or.inl (ex610_cthickening_mem_nonemptySets S hS r hr)

/-- Separating test radius `f(x, y) = |x| / 4 + |y| + 1 / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex610TestF (p : EuclideanSpace ℝ (Fin 2)) : ℝ := |p 0| / 4 + |p 1| + 1 / 2

/-- Separating test radius `g(x, y) = |x| / 4 + |y| + 1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex610TestG (p : EuclideanSpace ℝ (Fin 2)) : ℝ := |p 0| / 4 + |p 1| + 1

/-- Definitional unfolding of `ex610TestF`. -/
theorem ex610TestF_def (p : EuclideanSpace ℝ (Fin 2)) :
    ex610TestF p = |p 0| / 4 + |p 1| + 1 / 2 := by rfl

/-- Definitional unfolding of `ex610TestG`. -/
theorem ex610TestG_def (p : EuclideanSpace ℝ (Fin 2)) :
    ex610TestG p = |p 0| / 4 + |p 1| + 1 := by rfl

/-- On `(EuclideanSpace ℝ (Fin 2), ex610Bornology)`, upper distance convergence does not
coincide with upper bornological convergence on `NonemptyCloseds (EuclideanSpace ℝ (Fin 2))`. -/
theorem ex610_not_upperDistTopology_eq_isUpperFilterLim :
    ¬ (∀ {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (A_ : ι → NonemptyCloseds (EuclideanSpace ℝ (Fin 2)))
      (A : NonemptyCloseds (EuclideanSpace ℝ (Fin 2))),
      Tendsto A_ atTop
        (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets ex610Bornology)) A) ↔
        Bornology.IsUpperFilterLim ex610Bornology atTop
          (fun i ↦ (A_ i : Set _)) (A : Set _)) := by
  rw [upperDistTopology_eq_isUpperFilterLim_iff]
  push Not
  have hS₁ : ex610Strip 1 ∈ nonemptySets ex610Bornology :=
    mem_nonemptySets_ex610Bornology_iff.mpr ⟨⟨0, by simp [ex610Strip]⟩, 1, Set.Subset.rfl⟩
  have hf_pos : ∀ p, 0 < ex610TestF p := fun p ↦ by dsimp [ex610TestF]; positivity
  have hg_pos : ∀ p, 0 < ex610TestG p := fun p ↦ by dsimp [ex610TestG]; positivity
  have hinf : 0 < sInf ((fun p ↦ ex610TestG p - ex610TestF p) '' ex610Strip 1) :=
    (pos_sInf_sub_iff (nonempty_of_mem_nonemptySets hS₁)).mpr
      ⟨1 / 2, by norm_num, fun p _ ↦ by dsimp [ex610TestF, ex610TestG]; ring_nf; rfl⟩
  refine ⟨ex610Strip 1, hS₁, ex610TestF, ex610TestG, hf_pos, hg_pos, hinf, ?_, ?_⟩
  · intro hmem
    obtain ⟨_, n, hn⟩ := mem_nonemptySets_ex610Bornology_iff.mp hmem
    let p : EuclideanSpace ℝ (Fin 2) := !₂[4 * ((n : ℝ) + 1), 1]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[4 * ((n : ℝ) + 1), (n : ℝ) + 2]
    have hdist : dist q p = (n : ℝ) + 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, show q 0 = p 0 from rfl, dist_self,
        Real.dist_eq, show q 1 - p 1 = (n : ℝ) + 1 by dsimp [p, q]; ring,
        abs_of_nonneg (by positivity)]
      simp [Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) + 1)]
    have hfp : ex610TestF p = (n : ℝ) + 5 / 2 := by
      dsimp [ex610TestF, p]; simp only [abs_one]
      rw [abs_of_nonneg (by positivity : 0 ≤ 4 * ((n : ℝ) + 1))]; ring
    have hq_strip := mem_ex610Strip_iff.mp
      (hn (mem_funEnlargement_iff.mpr ⟨p, by simp [ex610Strip, p], by linarith⟩))
    simp only [q, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq_strip
    linarith [le_abs_self ((n : ℝ) + 2)]
  · intro huniv
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, 5]
    obtain ⟨p, hpS, hzp⟩ := mem_funEnlargement_iff.mp (huniv ▸ Set.mem_univ z)
    have hp1_le : p 1 ≤ 1 := (le_abs_self (p 1)).trans (by simpa using mem_ex610Strip_iff.mp hpS)
    have hgp_le : ex610TestG p ≤ |p 0| / 4 + 2 := by
      dsimp [ex610TestG]; linarith [show |p 1| ≤ 1 by simpa using mem_ex610Strip_iff.mp hpS]
    have hsq_g : ex610TestG p ^ 2 ≤ (|p 0| / 4 + 2) ^ 2 := by
      have h0 : 0 ≤ ex610TestG p := (hg_pos p).le; nlinarith
    have hdist_sq : dist z p ^ 2 = p 0 ^ 2 + (5 - p 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity : 0 ≤ dist (z 0) (p 0) ^ 2 + dist (z 1) (p 1) ^ 2)]
      simp [z, Real.dist_eq, sq_abs]
    have h5_sq : (16 : ℝ) ≤ (5 - p 1) ^ 2 := by nlinarith
    have hlt_sq : ex610TestG p ^ 2 < dist z p ^ 2 := by
      nlinarith [sq_nonneg (|p 0| - 1), sq_abs (p 0), abs_nonneg (p 0)]
    nlinarith [dist_nonneg (x := z) (y := p)]

end GapVsDistCoincidence

end Papers.arxiv_2405_07705

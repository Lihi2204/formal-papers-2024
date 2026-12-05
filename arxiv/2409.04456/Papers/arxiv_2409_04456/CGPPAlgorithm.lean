module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
"Pattern based learning and optimisation through pricing for bin packing problem",
arXiv:2409.04456, https://arxiv.org/abs/2409.04456.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical formulations, algorithms, and results formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2409_04456.ColumnGeneration
public import Papers.arxiv_2409_04456.UncertaintyAndKDE

/-!
# Column Generation Plan-and-Pack (CGPP) Online Algorithm and Invariants

Formalization of the online `CGPP` algorithm, state machine, Algorithms 1 and 2, safety and
item-conservation invariants, ideal-plan exactness via residual-quota conservation, and Table 1
witnesses (`arXiv:2409.04456`, Sections 4.2–4.5).

## Main declarations
- **State (Sections 4.2–4.5)**: `OpenBin`, `OpenBin.load`, `OpenBin.fillRate`, `OpenBin.Matches`,
  `OpenBin.residual`, `OpenBin.load_add_size_le_of_matches`, `PackingPlan`, `PackingPlan.Matches`,
  `PackingPlan.totalBins`, `PackingPlan.supply`, `CGPPState`, `CGPPState.emptySpace`,
  `CGPPState.totalPacked`, `CGPPState.openResidual`.
- **Algorithm 1 (`algo:planning`)**: `demandCeiling`, `expectedRemainingDemand_le_nat_iff_ceil_le`,
  `exists_optimal_cgpp_ip_plan`, `optimalIPPlan`, `optimalIPPlan_spec`, `optimalIPPlan_feasible`,
  `optimalIPPlan_optimal`, `planningStep`, `planningStep_unchanged_of_not_replanTriggered`,
  `planningStep_replan_spec`, `planningStep_preserves_bins`.
- **Algorithm 2 (`algo:packing`) & loop**: `bestFitOpenBinMinSlack`, `insertFirstOpenBinSlack`,
  `bestFitOpenBinStep`, `packIntoMatchingBin`, `openBinWithPattern`, `packingStep`, `purePlanStep`,
  `purePlanRun`, `packingRun`, `cgppStep`, `cgppRun`.
- **Invariants & exactness**: `BinStateInvariant`, `planningStep_preserves_invariant`,
  `packingStep_preserves_invariant`, `packingStep_item_conservation`, `cgppRun_soundness`,
  `purePlanRun_exact`, `packingRun_ideal_exact`, `cgppRun_ideal_exact`.
- **Table 1 witness**: `table1Case1Items`, `table1Pat1`, `table1Pat2`, `table1Case1Plan`,
  `table1Case1PMF`, `table1Case1InitState`, `table1Case1_plan_optimal`, `table1Case1_cgpp_witness`,
  `table1Case1_cgppRun_witness`.

## Source correspondence (`main.tex`)
- Sections 4.2–4.5 (`\label{fig:framework}`, `\label{algo:planning}`, `\label{algo:packing}`,
  `\label{sec:uncertainty}`, ll. 509–676): CGPP state, Algorithms 1–2, triggers, exactness.
- Section 2.2 (`\label{tab:bpp}`, ll. 357–376): Table 1 Case 1 CGPP execution witness.
-/

@[expose] public section

namespace Papers.«arxiv_2409_04456»

/-! ### CGPP State Structures (Sections 4.2–4.5) -/
section StateStructures

/-- An open bin during online packing, recording packed counts and optional assigned pattern. -/
@[ext] structure OpenBin (ι : Type*) where
  /-- Number of items of each type currently packed in the bin. -/
  packed : ι → ℕ
  /-- Optional assigned pattern guiding this bin (`none` when opened or broken by fallback). -/
  assigned : Option (ι → ℕ)

/-- Total item size currently loaded in open bin `b`. -/
def OpenBin.load {ι : Type*} [Fintype ι] (s : ι → ℝ) (b : OpenBin ι) : ℝ :=
  ∑ t, s t * (b.packed t : ℝ)
lemma OpenBin.load_def {ι : Type*} [Fintype ι] (s : ι → ℝ) (b : OpenBin ι) :
    b.load s = ∑ t, s t * (b.packed t : ℝ) := rfl

/-- Fill rate `b.load s / B` of an open bin `b` relative to bin capacity `B`. -/
noncomputable def OpenBin.fillRate {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ)
    (b : OpenBin ι) : ℝ := b.load s / B
lemma OpenBin.fillRate_def {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (b : OpenBin ι) :
    b.fillRate B s = b.load s / B := rfl
/-- An open bin's fill rate coincides with `patternFillRate B s b.packed`. -/
theorem OpenBin.fillRate_eq_patternFillRate {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ)
    (b : OpenBin ι) : b.fillRate B s = patternFillRate B s b.packed := by
  rw [OpenBin.fillRate_def, OpenBin.load_def, patternFillRate_def]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ mul_comm (s t) (b.packed t : ℝ)
/-- Fill rate bounds `0 ≤ b.fillRate B s ≤ 1` when `0 < B`, `0 ≤ s`, and `b.load s ≤ B`. -/
theorem OpenBin.fillRate_mem_Icc {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {b : OpenBin ι}
    (hB : 0 < B) (hs : ∀ t, 0 ≤ s t) (hcap : b.load s ≤ B) :
    0 ≤ b.fillRate B s ∧ b.fillRate B s ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hs t) (Nat.cast_nonneg _)) hB.le,
    (div_le_one hB).mpr hcap⟩

/-- Pattern-matching predicate for an open bin (`0 ≤ r_t < p_t`). -/
def OpenBin.Matches {ι : Type*} (b : OpenBin ι) (t : ι) : Prop :=
  match b.assigned with | some p => b.packed t < p t | none => False
lemma OpenBin.matches_def {ι : Type*} (b : OpenBin ι) (t : ι) :
    b.Matches t = match b.assigned with | some p => b.packed t < p t | none => False := rfl
@[simp, grind =] lemma OpenBin.matches_iff {ι : Type*} {b : OpenBin ι} {t : ι} :
    b.Matches t ↔ match b.assigned with | some p => b.packed t < p t | none => False := Iff.rfl

/-- Remaining reserved slots for item type `t` in open bin `b`. -/
def OpenBin.residual {ι : Type*} (b : OpenBin ι) (t : ι) : ℕ :=
  match b.assigned with | some p => p t - b.packed t | none => 0
lemma OpenBin.residual_def {ι : Type*} (b : OpenBin ι) (t : ι) :
    b.residual t = match b.assigned with | some p => p t - b.packed t | none => 0 := rfl
/-- An open bin matches `t` iff it has strictly positive residual capacity for `t`. -/
theorem OpenBin.matches_iff_residual_pos {ι : Type*} (b : OpenBin ι) (t : ι) :
    b.Matches t ↔ 0 < b.residual t := by
  rw [OpenBin.matches_def, OpenBin.residual_def]
  cases b.assigned with | none => simp | some p => exact ⟨Nat.sub_pos_of_lt, Nat.lt_of_sub_pos⟩

/-- Adding a matching item of type `t` to a bin dominated by a feasible assigned pattern `p`
automatically preserves the capacity bound `b.load s + s t ≤ B`. -/
theorem OpenBin.load_add_size_le_of_matches {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ}
    {b : OpenBin ι} {p : ι → ℕ} {t : ι} (hb : b.assigned = some p) (hp : IsFeasiblePattern B s p)
    (hle : ∀ t', b.packed t' ≤ p t') (hs : ∀ t', 0 ≤ s t') (hm : b.Matches t) :
    b.load s + s t ≤ B := by
  classical
  have hlt : b.packed t < p t := by rw [OpenBin.matches_iff, hb] at hm; exact hm
  have hterm : ∀ t' : ι, s t' * ((if t' = t then b.packed t' + 1 else b.packed t' : ℕ) : ℝ) =
      s t' * (b.packed t' : ℝ) + if t' = t then s t else 0 := fun t' ↦ by
    by_cases h : t' = t <;> [subst h; skip] <;> simp [*]; ring
  rw [OpenBin.load_def, show ∑ t', s t' * (b.packed t' : ℝ) + s t =
      ∑ t', s t' * ((if t' = t then b.packed t' + 1 else b.packed t' : ℕ) : ℝ) by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp]
  refine (Finset.sum_le_sum fun t' _ ↦ ?_).trans ((isFeasiblePattern_iff).1 hp)
  rw [mul_comm (p t' : ℝ)]; refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (hs t')
  by_cases h : t' = t
  · subst h; simp only [↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; exact hle t'

/-- Increments the count of item type `t` by `1` in open bin `b`, preserving `b.assigned`. -/
def OpenBin.incPacked {ι : Type*} [DecidableEq ι] (b : OpenBin ι) (t : ι) : OpenBin ι :=
  ⟨fun t' ↦ if t' = t then b.packed t' + 1 else b.packed t', b.assigned⟩
@[simp, grind =] lemma OpenBin.incPacked_assigned {ι : Type*} [DecidableEq ι] (b : OpenBin ι)
    (t : ι) : (b.incPacked t).assigned = b.assigned := rfl
@[simp, grind =] lemma OpenBin.incPacked_packed_self {ι : Type*} [DecidableEq ι] (b : OpenBin ι)
    (t : ι) : (b.incPacked t).packed t = b.packed t + 1 := by simp [OpenBin.incPacked]
lemma OpenBin.incPacked_packed_ne {ι : Type*} [DecidableEq ι] (b : OpenBin ι) {t t' : ι}
    (hne : t' ≠ t) : (b.incPacked t).packed t' = b.packed t' := by simp [OpenBin.incPacked, hne]
lemma OpenBin.incPacked_load {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (b : OpenBin ι)
    (t : ι) : (b.incPacked t).load s = b.load s + s t := by
  rw [OpenBin.load_def, OpenBin.load_def]
  have hterm : ∀ t' : ι, s t' * ((b.incPacked t).packed t' : ℝ) =
      s t' * (b.packed t' : ℝ) + if t' = t then s t else 0 := fun t' ↦ by
    by_cases h : t' = t <;> [subst h; skip] <;> simp [OpenBin.incPacked, *]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- Creates a fresh open bin containing one item of type `t` with optional assigned pattern. -/
def OpenBin.singleton {ι : Type*} [DecidableEq ι] (t : ι) (a : Option (ι → ℕ)) : OpenBin ι :=
  ⟨fun t' ↦ if t' = t then 1 else 0, a⟩
@[simp, grind =] lemma OpenBin.singleton_assigned {ι : Type*} [DecidableEq ι] (t : ι)
    (a : Option (ι → ℕ)) : (OpenBin.singleton t a).assigned = a := rfl
@[simp, grind =] lemma OpenBin.singleton_packed_self {ι : Type*} [DecidableEq ι] (t : ι)
    (a : Option (ι → ℕ)) : (OpenBin.singleton t a).packed t = 1 := by simp [OpenBin.singleton]
lemma OpenBin.singleton_packed_ne {ι : Type*} [DecidableEq ι] {t t' : ι} (hne : t' ≠ t)
    (a : Option (ι → ℕ)) : (OpenBin.singleton t a).packed t' = 0 := by simp [OpenBin.singleton, hne]
lemma OpenBin.singleton_load {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (t : ι)
    (a : Option (ι → ℕ)) : (OpenBin.singleton t a).load s = s t := by
  rw [OpenBin.load_def]; have hterm : ∀ t' : ι, s t' * ((OpenBin.singleton t a).packed t' : ℝ) =
      if t' = t then s t else 0 := fun t' ↦ by
    by_cases h : t' = t <;> [subst h; skip] <;> simp [OpenBin.singleton, *]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- A pattern-based packing plan pairing active `patterns` with remaining usage `quota`. -/
@[ext] structure PackingPlan (ι : Type*) where
  /-- Finite set of active patterns in the plan. -/
  patterns : Finset (ι → ℕ)
  /-- Remaining unused bin quota for each pattern. -/
  quota : (ι → ℕ) → ℕ
/-- Pattern-matching predicate (`p ∈ plan.patterns ∧ 0 < p t ∧ 0 < plan.quota p`). -/
def PackingPlan.Matches {ι : Type*} (plan : PackingPlan ι) (t : ι) (p : ι → ℕ) : Prop :=
  p ∈ plan.patterns ∧ 0 < p t ∧ 0 < plan.quota p
lemma PackingPlan.matches_def {ι : Type*} (plan : PackingPlan ι) (t : ι) (p : ι → ℕ) :
    plan.Matches t p = (p ∈ plan.patterns ∧ 0 < p t ∧ 0 < plan.quota p) := rfl
@[simp, grind =] lemma PackingPlan.matches_iff {ι : Type*} {plan : PackingPlan ι} {t : ι}
    {p : ι → ℕ} : plan.Matches t p ↔ p ∈ plan.patterns ∧ 0 < p t ∧ 0 < plan.quota p := Iff.rfl
/-- Total remaining bins allocated by `plan`. -/
def PackingPlan.totalBins {ι : Type*} (plan : PackingPlan ι) : ℕ :=
  ∑ p ∈ plan.patterns, plan.quota p
lemma PackingPlan.totalBins_def {ι : Type*} (plan : PackingPlan ι) :
    plan.totalBins = ∑ p ∈ plan.patterns, plan.quota p := rfl
/-- Total remaining supply of item type `t` across all active patterns and quotas in `plan`. -/
def PackingPlan.supply {ι : Type*} (plan : PackingPlan ι) (t : ι) : ℕ :=
  ∑ p ∈ plan.patterns, p t * plan.quota p
lemma PackingPlan.supply_def {ι : Type*} (plan : PackingPlan ι) (t : ι) :
    plan.supply t = ∑ p ∈ plan.patterns, p t * plan.quota p := rfl
/-- Strictly positive remaining plan supply for `t` guarantees a matching pattern in the plan. -/
theorem PackingPlan.exists_matches_of_supply_pos {ι : Type*} {plan : PackingPlan ι} {t : ι}
    (hpos : 0 < plan.supply t) : ∃ p, plan.Matches t p := by
  rw [PackingPlan.supply_def] at hpos; by_contra hnone; push Not at hnone
  have hzero : ∑ p ∈ plan.patterns, p t * plan.quota p = 0 := Finset.sum_eq_zero fun p hp ↦ by
    have hm := hnone p; rw [PackingPlan.matches_iff, not_and, not_and] at hm
    by_cases hpt : 0 < p t
    · simp [Nat.eq_zero_of_not_pos (hm hp hpt)]
    · simp [Nat.eq_zero_of_not_pos hpt]
  omega

/-- Decrements the remaining quota of pattern `p` by `1` in `plan`. -/
noncomputable def PackingPlan.decrementQuota {ι : Type*} (plan : PackingPlan ι)
    (p : ι → ℕ) : PackingPlan ι :=
  ⟨plan.patterns, fun p' ↦ @ite _ (p' = p) (Classical.propDecidable _) (plan.quota p - 1)
    (plan.quota p')⟩
@[simp, grind =] lemma PackingPlan.decrementQuota_patterns {ι : Type*} (plan : PackingPlan ι)
    (p : ι → ℕ) : (plan.decrementQuota p).patterns = plan.patterns := rfl
@[simp, grind =] lemma PackingPlan.decrementQuota_quota_self {ι : Type*} (plan : PackingPlan ι)
    (p : ι → ℕ) : (plan.decrementQuota p).quota p = plan.quota p - 1 := by
  simp [PackingPlan.decrementQuota]
lemma PackingPlan.decrementQuota_quota_ne {ι : Type*} (plan : PackingPlan ι) {p p' : ι → ℕ}
    (hne : p' ≠ p) : (plan.decrementQuota p).quota p' = plan.quota p' := by
  simp [PackingPlan.decrementQuota, hne]

private lemma sum_decrementQuota_erase {ι : Type*} {plan : PackingPlan ι} {p : ι → ℕ}
    (hp : p ∈ plan.patterns) (hq : 0 < plan.quota p) (w : (ι → ℕ) → ℕ) :
    ∑ p' ∈ (plan.decrementQuota p).patterns, w p' * (plan.decrementQuota p).quota p' =
      (∑ p' ∈ plan.patterns, w p' * plan.quota p') - w p := by
  classical
  rw [PackingPlan.decrementQuota_patterns]
  have hsum : ∀ q : (ι → ℕ) → ℕ, ∑ p' ∈ plan.patterns, w p' * q p' =
      w p * q p + ∑ p' ∈ plan.patterns.erase p, w p' * q p' :=
    fun q ↦ (Finset.add_sum_erase plan.patterns (fun p' ↦ w p' * q p') hp).symm
  have heq : ∑ p' ∈ plan.patterns.erase p, w p' * (plan.decrementQuota p).quota p' =
      ∑ p' ∈ plan.patterns.erase p, w p' * plan.quota p' := Finset.sum_congr rfl fun p' hp' ↦ by
    rw [PackingPlan.decrementQuota_quota_ne plan (Finset.ne_of_mem_erase hp')]
  rw [hsum _, hsum _, PackingPlan.decrementQuota_quota_self, heq,
    Nat.mul_sub_left_distrib, mul_one]
  have hle : w p ≤ w p * plan.quota p := Nat.le_mul_of_pos_right _ hq; omega

/-- Full runtime state of the CGPP online bin packing algorithm. -/
@[ext] structure CGPPState (ι : Type*) where
  /-- Current reference distribution estimate `D`. -/
  dist : PMF ι
  /-- Active packing plan `(P, z)` with remaining bin quotas. -/
  plan : PackingPlan ι
  /-- Ordered list of currently open bins. -/
  openBins : List (OpenBin ι)
  /-- Per-type underestimation tolerance table `T_t`. -/
  underest : ι → ℕ

/-- Total empty space `w = ∑_{b ∈ openBins} (B - b.load s)` across all open bins (Algorithm 2). -/
def CGPPState.emptySpace {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (st : CGPPState ι) : ℝ :=
  (st.openBins.map fun b ↦ B - b.load s).sum
lemma CGPPState.emptySpace_def {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (st : CGPPState ι) :
    st.emptySpace B s = (st.openBins.map fun b ↦ B - b.load s).sum := rfl
/-- Total count of items of type `t` packed across all open bins in `st`. -/
def CGPPState.totalPacked {ι : Type*} (st : CGPPState ι) (t : ι) : ℕ :=
  (st.openBins.map fun b ↦ b.packed t).sum
lemma CGPPState.totalPacked_def {ι : Type*} (st : CGPPState ι) (t : ι) :
    st.totalPacked t = (st.openBins.map fun b ↦ b.packed t).sum := rfl
/-- Total residual planned slots for item type `t` across all open bins in `st`. -/
def CGPPState.openResidual {ι : Type*} (st : CGPPState ι) (t : ι) : ℕ :=
  (st.openBins.map fun b ↦ b.residual t).sum
lemma CGPPState.openResidual_def {ι : Type*} (st : CGPPState ι) (t : ι) :
    st.openResidual t = (st.openBins.map fun b ↦ b.residual t).sum := rfl
/-- An open bin matches item type `t` if and only if `0 < st.openResidual t`. -/
theorem CGPPState.exists_matches_iff_openResidual_pos {ι : Type*} (st : CGPPState ι) (t : ι) :
    (∃ b ∈ st.openBins, b.Matches t) ↔ 0 < st.openResidual t := by
  rw [CGPPState.openResidual_def]
  have haux : ∀ bins : List (OpenBin ι),
      0 < (bins.map fun b ↦ b.residual t).sum → ∃ b ∈ bins, b.Matches t := fun bins ↦ by
    induction bins with | nil => simp | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]; intro hpos
      by_cases hb : 0 < b.residual t
      · exact ⟨b, List.mem_cons_self .., (b.matches_iff_residual_pos t).2 hb⟩
      · obtain ⟨b', hb', hm'⟩ := ih (by omega); exact ⟨b', List.mem_cons_of_mem b hb', hm'⟩
  exact ⟨fun ⟨b, hb, hm⟩ ↦ lt_of_lt_of_le ((b.matches_iff_residual_pos t).1 hm)
    (List.le_sum_of_mem (List.mem_map_of_mem hb)), haux st.openBins⟩

end StateStructures

/-! ### Algorithm 1: Planning through Pricing by Dualism (`algo:planning`, ll. 570–602) -/
section PlanningAlgorithm

/-- Integer demand ceiling `⌈D(t) * (L - i)⌉₊` passed to the pattern-based IP (Algorithm 1). -/
noncomputable def demandCeiling {ι : Type*} (D : PMF ι) (L i : ℕ) (t : ι) : ℕ :=
  Nat.ceil (expectedRemainingDemand D L i t)
lemma demandCeiling_def {ι : Type*} (D : PMF ι) (L i : ℕ) (t : ι) :
    demandCeiling D L i t = Nat.ceil (expectedRemainingDemand D L i t) := rfl
/-- Universal characterization of `demandCeiling`: `D(t)(L - i) ≤ n ↔ demandCeiling D L i t ≤ n`.
-/
theorem expectedRemainingDemand_le_nat_iff_ceil_le {ι : Type*} (D : PMF ι) (L i : ℕ) (t : ι)
    (n : ℕ) : expectedRemainingDemand D L i t ≤ (n : ℝ) ↔ demandCeiling D L i t ≤ n :=
  Nat.ceil_le.symm

section PlanningSpecs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ)
  (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B) (D' : PMF ι) (L i : ℕ)

/-- Existence of an optimal integer pattern plan on `columnGenRun` covering `demandCeiling`. -/
theorem exists_optimal_cgpp_ip_plan :
    let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
      (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
    ∃ z : (ι → ℕ) → ℕ, IsPatternPlanFeasible P_final (demandCeiling D' L i) z ∧
      (patternPlanBinCount P_final z : ENat) = minBinsPattern P_final (demandCeiling D' L i) := by
  classical dsimp only; set q := expectedRemainingDemand D' L i
  set P_final := columnGenRun B hB s hsPos hsLe q (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
  obtain ⟨hP₀, _, _⟩ := columnGenRun_terminates_optimal B hB s hsPos hsLe q
    (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
  let z₀ : (ι → ℕ) → ℕ :=
    fun p ↦ ∑ t : ι, if p = singletonPattern t then demandCeiling D' L i t else 0
  refine exists_optimal_patternPlan ⟨z₀, (isPatternPlanFeasible_iff).2 fun t ↦ ?_⟩
  have hsingle := Finset.single_le_sum (f := fun p ↦ p t * z₀ p) (fun _ _ ↦ Nat.zero_le _)
    (hP₀ (singletonPattern_mem_singletonPatternFinset t))
  have hz₀_val : z₀ (singletonPattern t) = demandCeiling D' L i t := by
    dsimp [z₀]; rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne; simp [singletonPattern_injective.ne hne.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simpa [hz₀_val, singletonPattern_apply] using hsingle

/-- Chosen optimal integer pattern quota vector returned by Algorithm 1 (line 15). -/
noncomputable def optimalIPPlan : (ι → ℕ) → ℕ :=
  Classical.choose (exists_optimal_cgpp_ip_plan B hB s hsPos hsLe D' L i)
/-- Combined feasibility and optimality specification of `optimalIPPlan`. -/
theorem optimalIPPlan_spec :
    let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
      (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
    IsPatternPlanFeasible P_final (demandCeiling D' L i)
        (optimalIPPlan B hB s hsPos hsLe D' L i) ∧
      (patternPlanBinCount P_final (optimalIPPlan B hB s hsPos hsLe D' L i) : ENat) =
        minBinsPattern P_final (demandCeiling D' L i) :=
  Classical.choose_spec (exists_optimal_cgpp_ip_plan B hB s hsPos hsLe D' L i)
/-- Integer demand feasibility of `optimalIPPlan`. -/
theorem optimalIPPlan_feasible :
    let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
      (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
    IsPatternPlanFeasible P_final (demandCeiling D' L i)
      (optimalIPPlan B hB s hsPos hsLe D' L i) := (optimalIPPlan_spec B hB s hsPos hsLe D' L i).1
/-- Optimality of `optimalIPPlan` with respect to `minBinsPattern`. -/
theorem optimalIPPlan_optimal :
    let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
      (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
    (patternPlanBinCount P_final (optimalIPPlan B hB s hsPos hsLe D' L i) : ENat) =
      minBinsPattern P_final (demandCeiling D' L i) :=
  (optimalIPPlan_spec B hB s hsPos hsLe D' L i).2

section PlanningStepSec
variable [MeasurableSpace ι] (θkl : ℝ) (θu : ℕ)

/-- Algorithm 1 (`algo:planning`): checks `replanTriggered`; if triggered, updates `dist`,
regenerates `P_final` and `optimalIPPlan`, keeps `openBins`, and clears `underest`. -/
noncomputable def planningStep (st : CGPPState ι) : CGPPState ι :=
  @ite _ (replanTriggered D' st.dist θkl st.underest θu) (Classical.propDecidable _)
    (let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
      (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
    ⟨D', ⟨P_final, optimalIPPlan B hB s hsPos hsLe D' L i⟩, st.openBins, 0⟩) st
lemma planningStep_def (st : CGPPState ι) :
    planningStep B hB s hsPos hsLe D' L i θkl θu st =
      @ite _ (replanTriggered D' st.dist θkl st.underest θu) (Classical.propDecidable _)
        (let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
          (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
        ⟨D', ⟨P_final, optimalIPPlan B hB s hsPos hsLe D' L i⟩, st.openBins, 0⟩) st := rfl
/-- When neither KL drift nor underestimation triggers, `planningStep` leaves `st` unchanged. -/
theorem planningStep_unchanged_of_not_replanTriggered (st : CGPPState ι)
    (hnt : ¬ replanTriggered D' st.dist θkl st.underest θu) :
    planningStep B hB s hsPos hsLe D' L i θkl θu st = st := by
  classical rw [planningStep_def]; split_ifs; rfl
/-- Post-replanning specification when `replanTriggered` holds. -/
theorem planningStep_replan_spec (st : CGPPState ι)
    (htrig : replanTriggered D' st.dist θkl st.underest θu) :
    let P_final := columnGenRun B hB s hsPos hsLe (expectedRemainingDemand D' L i)
      (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
    let st' := planningStep B hB s hsPos hsLe D' L i θkl θu st
    st'.underest = 0 ∧ st'.dist = D' ∧ st'.plan.patterns = P_final ∧
      P_final ⊆ feasiblePatternFinset B s ∧
      IsPatternPlanFeasible P_final (demandCeiling D' L i) st'.plan.quota ∧
      (patternPlanBinCount P_final st'.plan.quota : ENat) =
        minBinsPattern P_final (demandCeiling D' L i) ∧ st'.openBins = st.openBins := by
  classical dsimp only; rw [planningStep_def]; split_ifs
  obtain ⟨_, hsub, _⟩ := columnGenRun_terminates_optimal B hB s hsPos hsLe
    (expectedRemainingDemand D' L i) (fun t ↦ expectedRemainingDemand_nonneg D' L i t)
  obtain ⟨hfeas, hopt⟩ := optimalIPPlan_spec B hB s hsPos hsLe D' L i
  exact ⟨rfl, rfl, rfl, hsub, hfeas, hopt, rfl⟩
/-- `planningStep` always preserves `openBins`. -/
theorem planningStep_preserves_bins (st : CGPPState ι) :
    (planningStep B hB s hsPos hsLe D' L i θkl θu st).openBins = st.openBins := by
  classical rw [planningStep_def]; split_ifs <;> rfl
/-- `planningStep` always preserves total packed item counts. -/
theorem planningStep_item_conservation (st : CGPPState ι) (t' : ι) :
    (planningStep B hB s hsPos hsLe D' L i θkl θu st).totalPacked t' = st.totalPacked t' := by
  rw [CGPPState.totalPacked_def, CGPPState.totalPacked_def, planningStep_preserves_bins]

end PlanningStepSec
end PlanningSpecs
end PlanningAlgorithm

/-! ### Algorithm 2: Plan-Based Packing and Fallback (`algo:packing`, ll. 619–644) -/
section PackingAlgorithm

/-- Minimum nonnegative slack `B - (b.load s + s t)` among open bins `b` fitting item `t`. -/
noncomputable def bestFitOpenBinMinSlack {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (t : ι) :
    List (OpenBin ι) → Option ℝ
  | [] => none
  | b :: bs =>
    let rest := bestFitOpenBinMinSlack B s t bs
    @ite _ (b.load s + s t ≤ B) (Classical.propDecidable _)
      (match rest with
      | none => some (B - (b.load s + s t))
      | some m => some (min (B - (b.load s + s t)) m)) rest

/-- Characterization of `bestFitOpenBinMinSlack = none`: no open bin has enough room for `t`. -/
theorem bestFitOpenBinMinSlack_eq_none_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {t : ι}
    {bins : List (OpenBin ι)} :
    bestFitOpenBinMinSlack B s t bins = none ↔ ∀ b ∈ bins, B < b.load s + s t := by
  classical induction bins with
  | nil => simp [bestFitOpenBinMinSlack]
  | cons b bs ih =>
    dsimp [bestFitOpenBinMinSlack]; split_ifs with hfit
    · cases bestFitOpenBinMinSlack B s t bs <;> simp [not_lt.mpr hfit]
    · simp [ih, lt_of_not_ge hfit]

/-- Characterization of `bestFitOpenBinMinSlack = some m`. -/
theorem bestFitOpenBinMinSlack_eq_some_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ} {t : ι}
    {m : ℝ} {bins : List (OpenBin ι)} :
    bestFitOpenBinMinSlack B s t bins = some m ↔
      (∃ b ∈ bins, b.load s + s t ≤ B ∧ B - (b.load s + s t) = m) ∧
        (∀ b ∈ bins, b.load s + s t ≤ B → m ≤ B - (b.load s + s t)) := by
  classical induction bins generalizing m with
  | nil => simp [bestFitOpenBinMinSlack]
  | cons b bs ih =>
    dsimp [bestFitOpenBinMinSlack]; split_ifs with hfit
    · cases hrest : bestFitOpenBinMinSlack B s t bs with
      | none =>
        have hnone := bestFitOpenBinMinSlack_eq_none_iff.mp hrest
        simp only [Option.some.injEq, List.mem_cons]; refine ⟨?_, ?_⟩
        · rintro rfl; exact ⟨⟨b, Or.inl rfl, hfit, rfl⟩, fun b' hb' hfit' ↦
            hb'.elim (fun h ↦ h ▸ le_rfl) fun hbs ↦ absurd hfit' (not_le.mpr (hnone b' hbs))⟩
        · rintro ⟨⟨b', hb', hfit', rfl⟩, _⟩
          exact hb'.elim (fun h ↦ h ▸ rfl) fun hbs ↦ absurd hfit' (not_le.mpr (hnone b' hbs))
      | some m' =>
        have ih' := (ih (m := m')).mp hrest
        simp only [Option.some.injEq, List.mem_cons]; refine ⟨?_, ?_⟩
        · rintro rfl; refine ⟨(le_total (B - (b.load s + s t)) m').elim
            (fun h ↦ by rw [min_eq_left h]; exact ⟨b, Or.inl rfl, hfit, rfl⟩)
            (fun h ↦ by rw [min_eq_right h]; rcases ih'.1 with ⟨b', hbs, hf', rfl⟩
                        exact ⟨b', Or.inr hbs, hf', rfl⟩),
            fun b' hb' ↦ hb'.elim (fun h _ ↦ h ▸ min_le_left _ _)
              fun hbs hf ↦ (min_le_right _ _).trans (ih'.2 b' hbs hf)⟩
        · rintro ⟨⟨b', hb', hfit', hslack⟩, hmin⟩; rcases ih'.1 with ⟨b₀, hbs₀, hfit₀, rfl⟩
          exact le_antisymm (hb'.elim (fun h ↦ by rw [← h, ← hslack]; exact min_le_left _ _)
              fun hbs ↦ (min_le_right _ _).trans (hslack ▸ ih'.2 b' hbs hfit'))
            (le_min (hmin b (Or.inl rfl) hfit) (hmin b₀ (Or.inr hbs₀) hfit₀))
    · simp only [List.mem_cons]; rw [ih]
      refine ⟨fun ⟨⟨b', hbs, h1, h2⟩, hm⟩ ↦ ⟨⟨b', Or.inr hbs, h1, h2⟩, fun b'' hb'' hf'' ↦
          hb''.elim (fun h ↦ absurd (h ▸ hf'') hfit) fun hbs'' ↦ hm b'' hbs'' hf''⟩,
        fun ⟨⟨b', hb', h1, h2⟩, hm⟩ ↦ ⟨⟨b', hb'.elim (fun h ↦ absurd (h ▸ h1) hfit) id, h1, h2⟩,
          fun b'' hbs'' ↦ hm b'' (Or.inr hbs'')⟩⟩

/-- Inserts item `t` into the earliest open bin achieving slack `m` (clearing its pattern
assignment since fallback breaks pattern rules, Section 4.4 l. 618), or appends a new bin. -/
noncomputable def insertFirstOpenBinSlack {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (s : ι → ℝ) (t : ι) (m : ℝ) : List (OpenBin ι) → List (OpenBin ι)
  | [] => [OpenBin.singleton t none]
  | b :: bs =>
    @ite _ (b.load s + s t ≤ B ∧ B - (b.load s + s t) = m) (Classical.propDecidable _)
      (⟨(b.incPacked t).packed, none⟩ :: bs) (b :: insertFirstOpenBinSlack B s t m bs)

/-- Best Fit fallback step (`fallback_pack`, Algorithm 2 lines 4 and 13). -/
noncomputable def bestFitOpenBinStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (s : ι → ℝ) (bins : List (OpenBin ι)) (t : ι) : List (OpenBin ι) :=
  match bestFitOpenBinMinSlack B s t bins with
  | none => bins ++ [OpenBin.singleton t none]
  | some m => insertFirstOpenBinSlack B s t m bins
lemma bestFitOpenBinStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ) (s : ι → ℝ)
    (bins : List (OpenBin ι)) (t : ι) :
    bestFitOpenBinStep B s bins t = match bestFitOpenBinMinSlack B s t bins with
      | none => bins ++ [OpenBin.singleton t none]
      | some m => insertFirstOpenBinSlack B s t m bins := rfl

/-- Item conservation for `bestFitOpenBinStep`. -/
theorem bestFitOpenBinStep_totalPacked {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (s : ι → ℝ) (bins : List (OpenBin ι)) (t t' : ι) :
    ((bestFitOpenBinStep B s bins t).map fun b ↦ b.packed t').sum =
      (bins.map fun b ↦ b.packed t').sum + (if t' = t then 1 else 0) := by
  classical
  have hins : ∀ (m : ℝ) (bs : List (OpenBin ι)),
      ((insertFirstOpenBinSlack B s t m bs).map fun b ↦ b.packed t').sum =
        (bs.map fun b ↦ b.packed t').sum + (if t' = t then 1 else 0) := fun m bs ↦ by
    induction bs with
    | nil => dsimp [insertFirstOpenBinSlack]
             by_cases h : t' = t <;> [subst h; skip] <;> simp [OpenBin.singleton_packed_ne, *]
    | cons b bs ih =>
      by_cases h : t' = t
      · subst h; simp only [↓reduceIte] at ih ⊢; dsimp [insertFirstOpenBinSlack]; split_ifs
        · simp [OpenBin.incPacked_packed_self]; omega
        · simp [ih]; omega
      · simp only [h, ↓reduceIte] at ih ⊢; dsimp [insertFirstOpenBinSlack]; split_ifs
        · simp [OpenBin.incPacked_packed_ne b h]
        · simp [ih]
  rw [bestFitOpenBinStep_def]; cases bestFitOpenBinMinSlack B s t bins with
  | none => simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, add_zero]
            by_cases h : t' = t <;> [subst h; skip] <;> simp [OpenBin.singleton_packed_ne, *]
  | some m => exact hins m bins

/-- `bestFitOpenBinStep` preserves bin capacity and assigned-pattern domination invariants. -/
theorem bestFitOpenBinStep_preserves_bin_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s : ι → ℝ} {t : ι} (ht : s t ≤ B) {bins : List (OpenBin ι)}
    (hbins : ∀ b ∈ bins, b.load s ≤ B ∧
      ∀ p, b.assigned = some p → IsFeasiblePattern B s p ∧ ∀ t', b.packed t' ≤ p t') :
    ∀ b ∈ bestFitOpenBinStep B s bins t, b.load s ≤ B ∧
      ∀ p, b.assigned = some p → IsFeasiblePattern B s p ∧ ∀ t', b.packed t' ≤ p t' := by
  classical
  have hmem : ∀ (m : ℝ) {bs : List (OpenBin ι)} {b : OpenBin ι},
      b ∈ insertFirstOpenBinSlack B s t m bs → b ∈ bs ∨ b = OpenBin.singleton t none ∨
        ∃ b₀ ∈ bs, b₀.load s + s t ≤ B ∧ b = ⟨(b₀.incPacked t).packed, none⟩ := by
    intro m bs; induction bs with
    | nil =>
      intro b hb; simp only [insertFirstOpenBinSlack, List.mem_singleton] at hb
      exact Or.inr (Or.inl hb)
    | cons b₀ bs ih =>
      intro b hb; dsimp [insertFirstOpenBinSlack] at hb; split_ifs at hb with hfit
      · rcases List.mem_cons.mp hb with rfl | hbs
        · exact Or.inr (Or.inr ⟨b₀, List.mem_cons_self .., hfit.1, rfl⟩)
        · exact Or.inl (List.mem_cons_of_mem b₀ hbs)
      · rcases List.mem_cons.mp hb with rfl | hbs
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ih hbs with h | h | ⟨b₁, hb₁, hf₁, heq⟩
          · exact Or.inl (List.mem_cons_of_mem b₀ h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨b₁, List.mem_cons_of_mem b₀ hb₁, hf₁, heq⟩)
  rw [bestFitOpenBinStep_def]; cases bestFitOpenBinMinSlack B s t bins with
  | none => intro b hb; rcases List.mem_append.mp hb with hb₀ | hb1
            · exact hbins b hb₀
            · rw [List.mem_singleton.mp hb1]
              exact ⟨(OpenBin.singleton_load s t none).trans_le ht, fun p hp ↦ by simp at hp⟩
  | some m => intro b hb; rcases hmem m hb with hm | rfl | ⟨b₀, _, hfit, rfl⟩
              · exact hbins b hm
              · exact ⟨(OpenBin.singleton_load s t none).trans_le ht, fun p hp ↦ by simp at hp⟩
              · exact ⟨by change (b₀.incPacked t).load s ≤ B; rw [OpenBin.incPacked_load]
                          exact hfit, fun p hp ↦ by simp at hp⟩

/-- Packs one item of type `t` into the earliest open bin `b` with `b.Matches t` (`pack_item`,
Algorithm 2 line 7). -/
noncomputable def packIntoMatchingBin {ι : Type*} [DecidableEq ι] (t : ι) :
    List (OpenBin ι) → List (OpenBin ι)
  | [] => []
  | b :: bs => @ite _ (b.Matches t) (Classical.propDecidable _) (b.incPacked t :: bs)
      (b :: packIntoMatchingBin t bs)

private lemma packIntoMatchingBin_split {ι : Type*} [DecidableEq ι] (t : ι) :
    ∀ {bins : List (OpenBin ι)}, (∃ b ∈ bins, b.Matches t) →
      ∃ l₁ b₀ l₂, bins = l₁ ++ b₀ :: l₂ ∧ (∀ b ∈ l₁, ¬ b.Matches t) ∧ b₀.Matches t ∧
        packIntoMatchingBin t bins = l₁ ++ b₀.incPacked t :: l₂ := by
  classical intro bins; induction bins with
  | nil => rintro ⟨_, hmem, _⟩; simp at hmem
  | cons b bs ih =>
    intro hm; by_cases hmb : b.Matches t
    · refine ⟨[], b, bs, rfl, by simp, hmb, ?_⟩; dsimp [packIntoMatchingBin]; split_ifs; rfl
    · obtain ⟨b', hb', hmb'⟩ := hm
      have hb's : b' ∈ bs := (List.mem_cons.mp hb').elim (fun h ↦ absurd (h ▸ hmb') hmb) id
      obtain ⟨l₁, b₀, l₂, heq, hno, hm₀, hpack⟩ := ih ⟨b', hb's, hmb'⟩
      refine ⟨b :: l₁, b₀, l₂, by simp [heq], fun x hx ↦ ?_, hm₀, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmb
        · exact hno x hx'
      · dsimp [packIntoMatchingBin]; split_ifs; rw [hpack]

/-- `packIntoMatchingBin` never opens a new bin. -/
theorem packIntoMatchingBin_length {ι : Type*} [DecidableEq ι] (t : ι) (bins : List (OpenBin ι)) :
    (packIntoMatchingBin t bins).length = bins.length := by
  classical induction bins with
  | nil => rfl | cons b bs ih => dsimp [packIntoMatchingBin]; split_ifs <;> simp [ih]

/-- Item conservation for `packIntoMatchingBin` when at least one open bin matches `t`. -/
theorem packIntoMatchingBin_totalPacked {ι : Type*} [DecidableEq ι] (t t' : ι)
    {bins : List (OpenBin ι)} (hm : ∃ b ∈ bins, b.Matches t) :
    ((packIntoMatchingBin t bins).map fun b ↦ b.packed t').sum =
      (bins.map fun b ↦ b.packed t').sum + (if t' = t then 1 else 0) := by
  obtain ⟨l₁, b₀, l₂, rfl, _, _, hpack⟩ := packIntoMatchingBin_split t hm
  rw [hpack]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  by_cases h : t' = t <;> [subst h; skip] <;>
    simp [OpenBin.incPacked_packed_self, OpenBin.incPacked_packed_ne, *]; omega

/-- Residual capacity evolution under `packIntoMatchingBin` when a bin matches `t`. -/
theorem packIntoMatchingBin_openResidual {ι : Type*} [DecidableEq ι] (t t' : ι)
    {bins : List (OpenBin ι)} (hm : ∃ b ∈ bins, b.Matches t) :
    ((packIntoMatchingBin t bins).map fun b ↦ b.residual t').sum =
      if t' = t then (bins.map fun b ↦ b.residual t').sum - 1
      else (bins.map fun b ↦ b.residual t').sum := by
  obtain ⟨l₁, b₀, l₂, rfl, _, hm₀, hpack⟩ := packIntoMatchingBin_split t hm
  rw [hpack]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  split_ifs with h
  · subst h; cases hres : b₀.assigned with
    | none => exact absurd hm₀ (by rw [OpenBin.matches_iff, hres]; exact id)
    | some p =>
      have hlt : b₀.packed t' < p t' := by rw [OpenBin.matches_iff, hres] at hm₀; exact hm₀
      rw [OpenBin.residual_def, OpenBin.incPacked_assigned, hres, OpenBin.residual_def, hres,
        OpenBin.incPacked_packed_self]; dsimp; omega
  · rw [OpenBin.residual_def, OpenBin.residual_def, OpenBin.incPacked_assigned]
    cases b₀.assigned with | none => rfl | some p => simp [OpenBin.incPacked_packed_ne b₀ h]

private lemma packIntoMatchingBin_mem_imp {ι : Type*} [DecidableEq ι] {t : ι}
    {bins : List (OpenBin ι)} {b : OpenBin ι} (hb : b ∈ packIntoMatchingBin t bins) :
    b ∈ bins ∨ ∃ b₀ ∈ bins, b₀.Matches t ∧ b = b₀.incPacked t := by
  classical by_cases hm : ∃ b₀ ∈ bins, b₀.Matches t
  · obtain ⟨l₁, b₀, l₂, rfl, _, hm₀, hpack⟩ := packIntoMatchingBin_split t hm
    rw [hpack] at hb; rcases List.mem_append.mp hb with h₁ | h₂
    · exact Or.inl (List.mem_append_left _ h₁)
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact Or.inr ⟨b₀, by simp, hm₀, rfl⟩
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h₂'))
  · have hno : ∀ bs : List (OpenBin ι), (¬ ∃ b ∈ bs, b.Matches t) →
        packIntoMatchingBin t bs = bs := fun bs ↦ by
      induction bs with | nil => exact fun _ ↦ rfl | cons b' bs ih =>
        intro hn; have hnb : ¬ b'.Matches t := fun h ↦ hn ⟨b', List.mem_cons_self .., h⟩
        dsimp [packIntoMatchingBin]; split_ifs
        rw [ih fun ⟨b'', hb'', hm''⟩ ↦ hn ⟨b'', List.mem_cons_of_mem _ hb'', hm''⟩]
    rw [hno bins hm] at hb; exact Or.inl hb

private lemma packIntoMatchingBin_bins_assigned {ι : Type*} [DecidableEq ι] (P₀ : Finset (ι → ℕ))
    (t : ι) {bins : List (OpenBin ι)}
    (hbins : ∀ b ∈ bins, ∃ p ∈ P₀, b.assigned = some p ∧ ∀ t', b.packed t' ≤ p t') :
    ∀ b ∈ packIntoMatchingBin t bins,
      ∃ p ∈ P₀, b.assigned = some p ∧ ∀ t', b.packed t' ≤ p t' := by
  intro b hb; rcases packIntoMatchingBin_mem_imp hb with hm | ⟨b₀, hb₀, hm₀, rfl⟩
  · exact hbins b hm
  · obtain ⟨p, hpP, hass, hle⟩ := hbins b₀ hb₀
    refine ⟨p, hpP, by simpa using hass, fun t' ↦ ?_⟩
    by_cases htt' : t' = t
    · subst htt'; rw [OpenBin.incPacked_packed_self]
      rw [OpenBin.matches_iff, hass] at hm₀; exact hm₀
    · rw [OpenBin.incPacked_packed_ne b₀ htt']; exact hle t'

/-- `packIntoMatchingBin` preserves bin capacity and assigned-pattern domination invariants. -/
theorem packIntoMatchingBin_preserves_bin_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s : ι → ℝ} (hs : ∀ t', 0 ≤ s t') (t : ι) {bins : List (OpenBin ι)}
    (hbins : ∀ b ∈ bins, b.load s ≤ B ∧
      ∀ p, b.assigned = some p → IsFeasiblePattern B s p ∧ ∀ t', b.packed t' ≤ p t') :
    ∀ b ∈ packIntoMatchingBin t bins, b.load s ≤ B ∧
      ∀ p, b.assigned = some p → IsFeasiblePattern B s p ∧ ∀ t', b.packed t' ≤ p t' := by
  intro b hb; rcases packIntoMatchingBin_mem_imp hb with hm | ⟨b₀, hb₀, hmb, rfl⟩
  · exact hbins b hm
  · obtain ⟨_, hinv⟩ := hbins b₀ hb₀
    cases hres : b₀.assigned with
    | none => exact absurd hmb (by rw [OpenBin.matches_iff, hres]; exact id)
    | some p =>
      obtain ⟨hp, hle⟩ := hinv p hres
      refine ⟨by rw [OpenBin.incPacked_load]; exact (OpenBin.load_add_size_le_of_matches
        hres hp hle hs hmb), fun p' hp' ↦ ?_⟩
      rw [OpenBin.incPacked_assigned, hres, Option.some.injEq] at hp'; subst hp'
      refine ⟨hp, fun t' ↦ ?_⟩
      by_cases htt' : t' = t
      · subst htt'; rw [OpenBin.incPacked_packed_self]
        rw [OpenBin.matches_iff, hres] at hmb; exact hmb
      · rw [OpenBin.incPacked_packed_ne b₀ htt']; exact hle t'

/-- Opens a new bin assigned to pattern `p`, packs item `t` into it, and decrements `plan.quota p`
by `1` (`open_bin_with_pattern` + `pack_item`, Algorithm 2 lines 9–10). -/
noncomputable def openBinWithPattern {ι : Type*} [DecidableEq ι] (st : CGPPState ι) (t : ι)
    (p : ι → ℕ) : CGPPState ι :=
  ⟨st.dist, st.plan.decrementQuota p, st.openBins ++ [OpenBin.singleton t (some p)], st.underest⟩
lemma openBinWithPattern_def {ι : Type*} [DecidableEq ι] (st : CGPPState ι) (t : ι)
    (p : ι → ℕ) : openBinWithPattern st t p = ⟨st.dist, st.plan.decrementQuota p,
      st.openBins ++ [OpenBin.singleton t (some p)], st.underest⟩ := rfl
/-- Item conservation for `openBinWithPattern`. -/
theorem openBinWithPattern_totalPacked {ι : Type*} [DecidableEq ι] (st : CGPPState ι)
    (t t' : ι) (p : ι → ℕ) : (openBinWithPattern st t p).totalPacked t' =
      st.totalPacked t' + (if t' = t then 1 else 0) := by
  rw [CGPPState.totalPacked_def, CGPPState.totalPacked_def, openBinWithPattern_def]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  by_cases h : t' = t <;> [subst h; skip] <;> simp [OpenBin.singleton_packed_ne, *]
/-- `openBinWithPattern` increases `openBins.length` by `1`. -/
theorem openBinWithPattern_length {ι : Type*} [DecidableEq ι] (st : CGPPState ι) (t : ι)
    (p : ι → ℕ) : (openBinWithPattern st t p).openBins.length = st.openBins.length + 1 := by
  rw [openBinWithPattern_def]; simp
/-- Residual capacity evolution under `openBinWithPattern`. -/
theorem openBinWithPattern_openResidual {ι : Type*} [DecidableEq ι] (st : CGPPState ι)
    (t t' : ι) (p : ι → ℕ) : (openBinWithPattern st t p).openResidual t' =
      st.openResidual t' + (p t' - if t' = t then 1 else 0) := by
  rw [CGPPState.openResidual_def, CGPPState.openResidual_def, openBinWithPattern_def]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  split_ifs with h
  · subst h; simp [OpenBin.residual_def, OpenBin.singleton]
  · simp [OpenBin.residual_def, OpenBin.singleton, h]

section PackingStepSec
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ) (s : ι → ℝ) (L i : ℕ) (θo : ℝ)

/-- Algorithm 2 (`algo:packing`): packs arriving item `t` at step `i` under section length `L`
and overestimation threshold `θo`. -/
noncomputable def packingStep (st : CGPPState ι) (t : ι) : CGPPState ι :=
  @ite _ (overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo)
    (Classical.propDecidable _)
    ⟨st.dist, st.plan, bestFitOpenBinStep B s st.openBins t, st.underest⟩
    (@ite _ (∃ b ∈ st.openBins, b.Matches t) (Classical.propDecidable _)
      ⟨st.dist, st.plan, packIntoMatchingBin t st.openBins, st.underest⟩
      (@dite _ (∃ p, st.plan.Matches t p) (Classical.propDecidable _)
        (fun hPlan ↦ openBinWithPattern st t (Classical.choose hPlan))
        (fun _ ↦ ⟨st.dist, st.plan, bestFitOpenBinStep B s st.openBins t,
          fun t' ↦ if t' = t then st.underest t' + 1 else st.underest t'⟩)))
lemma packingStep_def (st : CGPPState ι) (t : ι) :
    packingStep B s L i θo st t =
      @ite _ (overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo)
        (Classical.propDecidable _)
        ⟨st.dist, st.plan, bestFitOpenBinStep B s st.openBins t, st.underest⟩
        (@ite _ (∃ b ∈ st.openBins, b.Matches t) (Classical.propDecidable _)
          ⟨st.dist, st.plan, packIntoMatchingBin t st.openBins, st.underest⟩
          (@dite _ (∃ p, st.plan.Matches t p) (Classical.propDecidable _)
            (fun hPlan ↦ openBinWithPattern st t (Classical.choose hPlan))
            (fun _ ↦ ⟨st.dist, st.plan, bestFitOpenBinStep B s st.openBins t,
              fun t' ↦ if t' = t then st.underest t' + 1 else st.underest t'⟩))) := rfl
private lemma packingStep_of_overestimate {B : ℝ} {s : ι → ℝ} {L i : ℕ} {θo : ℝ}
    {st : CGPPState ι} {t : ι}
    (hov : overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo) :
    packingStep B s L i θo st t =
      ⟨st.dist, st.plan, bestFitOpenBinStep B s st.openBins t, st.underest⟩ := by
  classical rw [packingStep_def]; split_ifs; rfl
private lemma packingStep_of_open_match {B : ℝ} {s : ι → ℝ} {L i : ℕ} {θo : ℝ}
    {st : CGPPState ι} {t : ι}
    (hnov : ¬ overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo)
    (hm : ∃ b ∈ st.openBins, b.Matches t) : packingStep B s L i θo st t =
      ⟨st.dist, st.plan, packIntoMatchingBin t st.openBins, st.underest⟩ := by
  classical rw [packingStep_def]; split_ifs; rfl
private lemma packingStep_of_plan_match {B : ℝ} {s : ι → ℝ} {L i : ℕ} {θo : ℝ}
    {st : CGPPState ι} {t : ι}
    (hnov : ¬ overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo)
    (hnm : ¬ ∃ b ∈ st.openBins, b.Matches t) (hp : ∃ p, st.plan.Matches t p) :
    packingStep B s L i θo st t = openBinWithPattern st t (Classical.choose hp) := by
  classical rw [packingStep_def]; split_ifs; rfl
private lemma packingStep_of_underestimate {B : ℝ} {s : ι → ℝ} {L i : ℕ} {θo : ℝ}
    {st : CGPPState ι} {t : ι}
    (hnov : ¬ overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo)
    (hnm : ¬ ∃ b ∈ st.openBins, b.Matches t) (hnp : ¬ ∃ p, st.plan.Matches t p) :
    packingStep B s L i θo st t = ⟨st.dist, st.plan, bestFitOpenBinStep B s st.openBins t,
      fun t' ↦ if t' = t then st.underest t' + 1 else st.underest t'⟩ := by
  classical rw [packingStep_def]; split_ifs; rfl

end PackingStepSec

/-- Pure plan-driven step (without fallbacks). -/
noncomputable def purePlanStep {ι : Type*} [DecidableEq ι] (st : CGPPState ι) (t : ι) :
    CGPPState ι :=
  @ite _ (∃ b ∈ st.openBins, b.Matches t) (Classical.propDecidable _)
    ⟨st.dist, st.plan, packIntoMatchingBin t st.openBins, st.underest⟩
    (@dite _ (∃ p, st.plan.Matches t p) (Classical.propDecidable _)
      (fun hPlan ↦ openBinWithPattern st t (Classical.choose hPlan)) (fun _ ↦ st))
lemma purePlanStep_def {ι : Type*} [DecidableEq ι] (st : CGPPState ι) (t : ι) :
    purePlanStep st t = @ite _ (∃ b ∈ st.openBins, b.Matches t) (Classical.propDecidable _)
      ⟨st.dist, st.plan, packIntoMatchingBin t st.openBins, st.underest⟩
      (@dite _ (∃ p, st.plan.Matches t p) (Classical.propDecidable _)
        (fun hPlan ↦ openBinWithPattern st t (Classical.choose hPlan)) (fun _ ↦ st)) := rfl
private lemma purePlanStep_of_open_match {ι : Type*} [DecidableEq ι] {st : CGPPState ι} {t : ι}
    (hm : ∃ b ∈ st.openBins, b.Matches t) :
    purePlanStep st t = ⟨st.dist, st.plan, packIntoMatchingBin t st.openBins, st.underest⟩ := by
  classical rw [purePlanStep_def]; split_ifs; rfl
private lemma purePlanStep_of_plan_match {ι : Type*} [DecidableEq ι] {st : CGPPState ι} {t : ι}
    (hnm : ¬ ∃ b ∈ st.openBins, b.Matches t) (hp : ∃ p, st.plan.Matches t p) :
    purePlanStep st t = openBinWithPattern st t (Classical.choose hp) := by
  classical rw [purePlanStep_def]; split_ifs; rfl

/-- Runs `purePlanStep` sequentially across an item arrival sequence. -/
noncomputable def purePlanRun {ι : Type*} [DecidableEq ι] (st : CGPPState ι) :
    List ι → CGPPState ι
  | [] => st
  | t :: ts => purePlanRun (purePlanStep st t) ts
@[simp, grind =] lemma purePlanRun_nil {ι : Type*} [DecidableEq ι] (st : CGPPState ι) :
    purePlanRun st [] = st := rfl
@[simp, grind =] lemma purePlanRun_cons {ι : Type*} [DecidableEq ι] (st : CGPPState ι) (t : ι)
    (ts : List ι) : purePlanRun st (t :: ts) = purePlanRun (purePlanStep st t) ts := rfl

/-- Runs `packingStep` sequentially starting from step index `i`. -/
noncomputable def packingRunFrom {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ) (s : ι → ℝ)
    (L : ℕ) (θo : ℝ) (i : ℕ) (st : CGPPState ι) : List ι → CGPPState ι
  | [] => st
  | t :: ts => packingRunFrom B s L θo (i + 1) (packingStep B s L i θo st t) ts
@[simp, grind =] lemma packingRunFrom_nil {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ)
    (s : ι → ℝ) (L : ℕ) (θo : ℝ) (i : ℕ) (st : CGPPState ι) :
    packingRunFrom B s L θo i st [] = st := rfl
@[simp, grind =] lemma packingRunFrom_cons {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ)
    (s : ι → ℝ) (L : ℕ) (θo : ℝ) (i : ℕ) (st : CGPPState ι) (t : ι) (ts : List ι) :
    packingRunFrom B s L θo i st (t :: ts) =
      packingRunFrom B s L θo (i + 1) (packingStep B s L i θo st t) ts := rfl
/-- Runs `packingStep` sequentially over an item sequence starting at step index `0`. -/
noncomputable def packingRun {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ) (s : ι → ℝ)
    (L : ℕ) (θo : ℝ) (st : CGPPState ι) (items : List ι) : CGPPState ι :=
  packingRunFrom B s L θo 0 st items

section CGPPLoop
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B)
  (L : ℕ) (θkl θo : ℝ) (θu : ℕ)

/-- Combined single CGPP iteration at step `i` (`planningStep` followed by `packingStep`). -/
noncomputable def cgppStep (i : ℕ) (st : CGPPState ι) (step : PMF ι × ι) : CGPPState ι :=
  packingStep B s L i θo (planningStep B hB s hsPos hsLe step.1 L i θkl θu st) step.2
lemma cgppStep_def (i : ℕ) (st : CGPPState ι) (step : PMF ι × ι) :
    cgppStep B hB s hsPos hsLe L θkl θo θu i st step =
      packingStep B s L i θo (planningStep B hB s hsPos hsLe step.1 L i θkl θu st) step.2 := rfl
/-- Iterates `cgppStep` over a sequence of `(D', t)` steps starting at step index `i`. -/
noncomputable def cgppRunFrom (i : ℕ) (st : CGPPState ι) : List (PMF ι × ι) → CGPPState ι
  | [] => st
  | step :: rest => cgppRunFrom (i + 1) (cgppStep B hB s hsPos hsLe L θkl θo θu i st step) rest
@[simp, grind =] lemma cgppRunFrom_nil (i : ℕ) (st : CGPPState ι) :
    cgppRunFrom B hB s hsPos hsLe L θkl θo θu i st [] = st := rfl
@[simp, grind =] lemma cgppRunFrom_cons (i : ℕ) (st : CGPPState ι) (step : PMF ι × ι)
    (rest : List (PMF ι × ι)) :
    cgppRunFrom B hB s hsPos hsLe L θkl θo θu i st (step :: rest) =
      cgppRunFrom B hB s hsPos hsLe L θkl θo θu (i + 1)
        (cgppStep B hB s hsPos hsLe L θkl θo θu i st step) rest := rfl
/-- Full CGPP execution over a sequence of `(D', t)` steps starting at step index `0`. -/
noncomputable def cgppRun (st : CGPPState ι) (steps : List (PMF ι × ι)) : CGPPState ι :=
  cgppRunFrom B hB s hsPos hsLe L θkl θo θu 0 st steps

end CGPPLoop
end PackingAlgorithm

/-! ### Capacity Invariants, Item Conservation, and Ideal-Plan Exactness -/
section InvariantsAndExactness

/-- State safety invariant for `CGPPState`: every open bin respects capacity `B`, every
pattern-assigned bin is dominated by a feasible pattern, and all plan patterns are feasible. -/
def BinStateInvariant {ι : Type*} [Fintype ι] (B : ℝ) (s : ι → ℝ) (st : CGPPState ι) : Prop :=
  (∀ b ∈ st.openBins, b.load s ≤ B ∧
    ∀ p, b.assigned = some p → IsFeasiblePattern B s p ∧ ∀ t', b.packed t' ≤ p t') ∧
    ∀ p ∈ st.plan.patterns, IsFeasiblePattern B s p
@[simp, grind =] lemma binStateInvariant_iff {ι : Type*} [Fintype ι] {B : ℝ} {s : ι → ℝ}
    {st : CGPPState ι} :
    BinStateInvariant B s st ↔
      (∀ b ∈ st.openBins, b.load s ≤ B ∧
        ∀ p, b.assigned = some p → IsFeasiblePattern B s p ∧ ∀ t', b.packed t' ≤ p t') ∧
        ∀ p ∈ st.plan.patterns, IsFeasiblePattern B s p := Iff.rfl

/-- `planningStep` preserves `BinStateInvariant`. -/
theorem planningStep_preserves_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t)
    (hsLe : ∀ t, s t ≤ B) (D' : PMF ι) (L i : ℕ) (θkl : ℝ) (θu : ℕ)
    {st : CGPPState ι} (hinv : BinStateInvariant B s st) :
    BinStateInvariant B s (planningStep B hB s hsPos hsLe D' L i θkl θu st) := by
  classical by_cases htrig : replanTriggered D' st.dist θkl st.underest θu
  · obtain ⟨_, _, hpat, hsub, _, _, hbins⟩ :=
      planningStep_replan_spec B hB s hsPos hsLe D' L i θkl θu st htrig
    rw [binStateInvariant_iff, hbins, hpat]
    exact ⟨hinv.1, fun p hp ↦ (mem_feasiblePatternFinset_iff hsPos).1 (hsub hp)⟩
  · rw [planningStep_unchanged_of_not_replanTriggered _ _ _ _ _ _ _ _ _ _ _ htrig]; exact hinv

/-- `packingStep` preserves `BinStateInvariant` whenever all item sizes lie in `[0, B]`. -/
theorem packingStep_preserves_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ} {s : ι → ℝ} (hs : ∀ t', 0 ≤ s t' ∧ s t' ≤ B) (L i : ℕ) (θo : ℝ)
    {st : CGPPState ι} (hinv : BinStateInvariant B s st) (t : ι) :
    BinStateInvariant B s (packingStep B s L i θo st t) := by
  classical rw [binStateInvariant_iff] at hinv ⊢
  by_cases hov : overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo
  · rw [packingStep_of_overestimate hov]
    exact ⟨bestFitOpenBinStep_preserves_bin_inv (hs t).2 hinv.1, hinv.2⟩
  · by_cases hm : ∃ b ∈ st.openBins, b.Matches t
    · rw [packingStep_of_open_match hov hm]
      exact ⟨packIntoMatchingBin_preserves_bin_inv (fun t' ↦ (hs t').1) t hinv.1, hinv.2⟩
    · by_cases hp : ∃ p, st.plan.Matches t p
      · rw [packingStep_of_plan_match hov hm hp, openBinWithPattern_def]
        refine ⟨fun b hb ↦ ?_, hinv.2⟩
        rcases List.mem_append.mp hb with hmem | hnew
        · exact hinv.1 b hmem
        · rw [List.mem_singleton.mp hnew]
          have hspec := Classical.choose_spec hp; rw [PackingPlan.matches_iff] at hspec
          refine ⟨(OpenBin.singleton_load s t _).trans_le (hs t).2, fun p' hp' ↦ ?_⟩
          rw [OpenBin.singleton_assigned, Option.some.injEq] at hp'; subst hp'
          refine ⟨hinv.2 _ hspec.1, fun t' ↦ ?_⟩
          by_cases htt' : t' = t
          · subst htt'; rw [OpenBin.singleton_packed_self]; exact hspec.2.1
          · rw [OpenBin.singleton_packed_ne htt' _]; exact Nat.zero_le _
      · rw [packingStep_of_underestimate hov hm hp]
        exact ⟨bestFitOpenBinStep_preserves_bin_inv (hs t).2 hinv.1, hinv.2⟩

/-- Exact item conservation for `packingStep`. -/
theorem packingStep_item_conservation {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ)
    (s : ι → ℝ) (L i : ℕ) (θo : ℝ) (st : CGPPState ι) (t t' : ι) :
    (packingStep B s L i θo st t).totalPacked t' =
      st.totalPacked t' + (if t' = t then 1 else 0) := by
  classical
  by_cases hov : overestimateTriggered (st.emptySpace B s) (expectedRemainingSize s st.dist L i) θo
  · rw [packingStep_of_overestimate hov, CGPPState.totalPacked_def, CGPPState.totalPacked_def]
    exact bestFitOpenBinStep_totalPacked B s st.openBins t t'
  · by_cases hm : ∃ b ∈ st.openBins, b.Matches t
    · rw [packingStep_of_open_match hov hm, CGPPState.totalPacked_def, CGPPState.totalPacked_def]
      exact packIntoMatchingBin_totalPacked t t' hm
    · by_cases hp : ∃ p, st.plan.Matches t p
      · rw [packingStep_of_plan_match hov hm hp]
        exact openBinWithPattern_totalPacked st t t' (Classical.choose hp)
      · rw [packingStep_of_underestimate hov hm hp, CGPPState.totalPacked_def,
          CGPPState.totalPacked_def]
        exact bestFitOpenBinStep_totalPacked B s st.openBins t t'

section CGPPSoundness
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B)
  (L : ℕ) (θkl θo : ℝ) (θu : ℕ)

/-- `cgppStep` preserves `BinStateInvariant`. -/
theorem cgppStep_preserves_invariant (i : ℕ) {st : CGPPState ι} (hinv : BinStateInvariant B s st)
    (step : PMF ι × ι) :
    BinStateInvariant B s (cgppStep B hB s hsPos hsLe L θkl θo θu i st step) := by
  rw [cgppStep_def]
  exact packingStep_preserves_invariant (fun t ↦ ⟨(hsPos t).le, hsLe t⟩) L i θo
    (planningStep_preserves_invariant B hB s hsPos hsLe step.1 L i θkl θu hinv) step.2

/-- `cgppStep` increases `totalPacked` by `1` at `step.2` and leaves all other counts unchanged. -/
theorem cgppStep_item_conservation (i : ℕ) (st : CGPPState ι) (step : PMF ι × ι) (t' : ι) :
    (cgppStep B hB s hsPos hsLe L θkl θo θu i st step).totalPacked t' =
      st.totalPacked t' + (if t' = step.2 then 1 else 0) := by
  rw [cgppStep_def, packingStep_item_conservation, planningStep_item_conservation]

private lemma cgppRunFrom_soundness_aux (hBPos : 0 < B) (steps : List (PMF ι × ι)) :
    ∀ (i : ℕ) (st₀ : CGPPState ι), BinStateInvariant B s st₀ →
      let stF := cgppRunFrom B hB s hsPos hsLe L θkl θo θu i st₀ steps
      BinStateInvariant B s stF ∧
        (∀ t', stF.totalPacked t' = st₀.totalPacked t' + (steps.map Prod.snd).count t') ∧
        (∀ b ∈ stF.openBins, 0 ≤ b.fillRate B s ∧ b.fillRate B s ≤ 1 ∧
          b.fillRate B s = patternFillRate B s b.packed) := by
  induction steps with
  | nil =>
    intro i st₀ hinv; dsimp only; rw [cgppRunFrom_nil]
    refine ⟨hinv, fun _ ↦ by simp, fun b hb ↦ ?_⟩
    obtain ⟨h0, h1⟩ := OpenBin.fillRate_mem_Icc hBPos (fun t ↦ (hsPos t).le) (hinv.1 b hb).1
    exact ⟨h0, h1, b.fillRate_eq_patternFillRate B s⟩
  | cons step rest ih =>
    intro i st₀ hinv; dsimp only; rw [cgppRunFrom_cons]
    obtain ⟨hinvF, hcons, hfill⟩ := ih (i + 1) _
      (cgppStep_preserves_invariant B hB s hsPos hsLe L θkl θo θu i hinv step)
    refine ⟨hinvF, fun t' ↦ ?_, hfill⟩
    rw [hcons t', cgppStep_item_conservation, List.map_cons, List.count_cons]
    by_cases heq : t' = step.2
    · subst heq; simp; omega
    · simp [heq, Ne.symm heq]

/-- **End-to-End CGPP Soundness**: preserves `BinStateInvariant`, conserves exact item counts,
and bounds every open bin's fill rate in `[0, 1]` matching `patternFillRate B s b.packed`. -/
theorem cgppRun_soundness (hBPos : 0 < B) {st₀ : CGPPState ι} (hinv : BinStateInvariant B s st₀)
    (steps : List (PMF ι × ι)) :
    let stF := cgppRun B hB s hsPos hsLe L θkl θo θu st₀ steps
    BinStateInvariant B s stF ∧
      (∀ t', stF.totalPacked t' = st₀.totalPacked t' + (steps.map Prod.snd).count t') ∧
      (∀ b ∈ stF.openBins, 0 ≤ b.fillRate B s ∧ b.fillRate B s ≤ 1 ∧
        b.fillRate B s = patternFillRate B s b.packed) :=
  cgppRunFrom_soundness_aux B hB s hsPos hsLe L θkl θo θu hBPos steps 0 st₀ hinv

end CGPPSoundness

private structure PurePlanInvariant {ι : Type*} [DecidableEq ι] (P₀ : Finset (ι → ℕ))
    (st : CGPPState ι) (items : List ι) : Prop where
  supply_ge : ∀ t', items.count t' ≤ st.openResidual t' + st.plan.supply t'
  patterns_eq : st.plan.patterns = P₀
  bins_assigned : ∀ b ∈ st.openBins, ∃ p ∈ P₀, b.assigned = some p ∧ ∀ t', b.packed t' ≤ p t'

private lemma purePlanStep_preserves_inv {ι : Type*} [DecidableEq ι] {P₀ : Finset (ι → ℕ)}
    {st : CGPPState ι} {t : ι} {ts : List ι} (hinv : PurePlanInvariant P₀ st (t :: ts)) :
    let st' := purePlanStep st t
    ((∃ b ∈ st.openBins, b.Matches t) ∨ ∃ p, st.plan.Matches t p) ∧
      PurePlanInvariant P₀ st' ts ∧
      st'.openBins.length + st'.plan.totalBins = st.openBins.length + st.plan.totalBins ∧
      st'.underest = st.underest ∧ st'.dist = st.dist ∧
      (∀ t', st'.totalPacked t' = st.totalPacked t' + (if t' = t then 1 else 0)) := by
  classical dsimp only
  have hsup : 1 ≤ st.openResidual t + st.plan.supply t := by
    have hc := hinv.supply_ge t; rw [List.count_cons_self] at hc; omega
  by_cases hm : ∃ b ∈ st.openBins, b.Matches t
  · have hstep := purePlanStep_of_open_match hm
    have hinv' : PurePlanInvariant P₀ (purePlanStep st t) ts := by
      rw [hstep]; refine ⟨fun t' ↦ ?_, hinv.patterns_eq,
        packIntoMatchingBin_bins_assigned P₀ t hinv.bins_assigned⟩
      change ts.count t' ≤
        ((packIntoMatchingBin t st.openBins).map fun b ↦ b.residual t').sum + st.plan.supply t'
      rw [packIntoMatchingBin_openResidual t t' hm]
      have hc := hinv.supply_ge t'; rw [CGPPState.openResidual_def] at hc
      split_ifs with heq
      · subst heq; rw [List.count_cons_self] at hc; omega
      · rw [List.count_cons_of_ne (Ne.symm heq)] at hc; exact hc
    refine ⟨Or.inl hm, hinv', by rw [hstep]; simp [packIntoMatchingBin_length],
      by rw [hstep], by rw [hstep], fun t' ↦ ?_⟩
    rw [hstep, CGPPState.totalPacked_def, CGPPState.totalPacked_def]
    exact packIntoMatchingBin_totalPacked t t' hm
  · have hres0 : st.openResidual t = 0 := by
      by_contra hne
      exact hm ((st.exists_matches_iff_openResidual_pos t).2 (Nat.pos_of_ne_zero hne))
    have hplan : ∃ p, st.plan.Matches t p := st.plan.exists_matches_of_supply_pos (by omega)
    have hstep := purePlanStep_of_plan_match hm hplan
    have hspec := Classical.choose_spec hplan; rw [PackingPlan.matches_iff] at hspec
    set p := Classical.choose hplan
    have hinv' : PurePlanInvariant P₀ (purePlanStep st t) ts := by
      rw [hstep]
      refine ⟨fun t' ↦ ?_, by simp [openBinWithPattern_def, hinv.patterns_eq], fun b hb ↦ ?_⟩
      · rw [openBinWithPattern_openResidual, openBinWithPattern_def]; dsimp only
        rw [PackingPlan.supply_def, sum_decrementQuota_erase hspec.1 hspec.2.2 (fun p' ↦ p' t'),
          ← PackingPlan.supply_def]
        have hc := hinv.supply_ge t'
        have hle : p t' ≤ st.plan.supply t' := by
          rw [PackingPlan.supply_def]
          exact (Nat.le_mul_of_pos_right (p t') hspec.2.2).trans
            (Finset.single_le_sum (f := fun p' ↦ p' t' * st.plan.quota p')
              (fun _ _ ↦ Nat.zero_le _) hspec.1)
        split_ifs with heq
        · subst heq; rw [List.count_cons_self] at hc; have hpt : 1 ≤ p t' := hspec.2.1; omega
        · rw [List.count_cons_of_ne (Ne.symm heq)] at hc; omega
      · rw [openBinWithPattern_def] at hb; rcases List.mem_append.mp hb with hmem | hnew
        · exact hinv.bins_assigned b hmem
        · rw [List.mem_singleton.mp hnew]
          refine ⟨p, hinv.patterns_eq ▸ hspec.1, OpenBin.singleton_assigned t (some p), fun t' ↦ ?_⟩
          by_cases heq : t' = t
          · subst heq; rw [OpenBin.singleton_packed_self]; exact hspec.2.1
          · rw [OpenBin.singleton_packed_ne heq (some p)]; exact Nat.zero_le _
    refine ⟨Or.inr hplan, hinv', ?_, by rw [hstep, openBinWithPattern_def],
      by rw [hstep, openBinWithPattern_def],
      fun t' ↦ by rw [hstep]; exact openBinWithPattern_totalPacked st t t' p⟩
    rw [hstep, openBinWithPattern_length, openBinWithPattern_def]; dsimp only
    have htb := sum_decrementQuota_erase hspec.1 hspec.2.2 (fun _ ↦ 1)
    simp only [one_mul] at htb
    rw [PackingPlan.totalBins_def, htb, ← PackingPlan.totalBins_def]
    have hpos : 1 ≤ st.plan.totalBins := by
      rw [PackingPlan.totalBins_def]
      exact hspec.2.2.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hspec.1)
    omega

private lemma purePlanRun_exact_aux {ι : Type*} [DecidableEq ι] (P₀ : Finset (ι → ℕ)) :
    ∀ (items : List ι) (st : CGPPState ι), PurePlanInvariant P₀ st items →
      let stF := purePlanRun st items
      stF.underest = st.underest ∧ stF.dist = st.dist ∧
        stF.openBins.length + stF.plan.totalBins = st.openBins.length + st.plan.totalBins ∧
        stF.plan.patterns = P₀ ∧
        (∀ b ∈ stF.openBins, ∃ p ∈ P₀, b.assigned = some p ∧ ∀ t', b.packed t' ≤ p t') ∧
        (∀ t', stF.totalPacked t' = st.totalPacked t' + items.count t') := by
  intro items; induction items with
  | nil => intro st hinv; exact ⟨rfl, rfl, rfl, hinv.patterns_eq, hinv.bins_assigned, by simp⟩
  | cons t ts ih =>
    intro st hinv; dsimp only; rw [purePlanRun_cons]
    obtain ⟨_, hinv', hlen, hund, hdist, hpack⟩ := purePlanStep_preserves_inv hinv
    obtain ⟨hundF, hdistF, hlenF, hpatF, hbinsF, hpackF⟩ := ih (purePlanStep st t) hinv'
    refine ⟨hundF.trans hund, hdistF.trans hdist, hlenF.trans hlen, hpatF, hbinsF, fun t' ↦ ?_⟩
    rw [hpackF t', hpack t', List.count_cons]
    by_cases heq : t' = t
    · subst heq; simp; omega
    · simp [heq, Ne.symm heq]

/-- **Pure Plan Exactness**: starting from empty `openBins` and cleared `underest`, if `items`
is covered by `st₀.plan`, then `purePlanRun` packs every item within `st₀.plan.totalBins` bins
with zero underestimation events. -/
theorem purePlanRun_exact {ι : Type*} [DecidableEq ι] {st₀ : CGPPState ι}
    (hbins₀ : st₀.openBins = []) (hund₀ : st₀.underest = 0) (items : List ι)
    (hcov : ∀ t, items.count t ≤ st₀.plan.supply t) :
    let stF := purePlanRun st₀ items
    stF.underest = 0 ∧ stF.dist = st₀.dist ∧
      stF.openBins.length + stF.plan.totalBins = st₀.plan.totalBins ∧
      stF.openBins.length ≤ st₀.plan.totalBins ∧
      (∀ b ∈ stF.openBins,
        ∃ p ∈ st₀.plan.patterns, b.assigned = some p ∧ ∀ t', b.packed t' ≤ p t') ∧
      (∀ t', stF.totalPacked t' = items.count t') := by
  dsimp only
  have hinv₀ : PurePlanInvariant st₀.plan.patterns st₀ items :=
    ⟨fun t ↦ by simpa [CGPPState.openResidual_def, hbins₀] using hcov t, rfl,
      fun b hb ↦ by simp [hbins₀] at hb⟩
  obtain ⟨hundF, hdistF, hlenF, _, hbinsF, hpackF⟩ :=
    purePlanRun_exact_aux st₀.plan.patterns items st₀ hinv₀
  have htot0 : ∀ t', st₀.totalPacked t' = 0 := fun t' ↦ by simp [CGPPState.totalPacked_def, hbins₀]
  rw [hbins₀, List.length_nil, zero_add] at hlenF; rw [hund₀] at hundF
  exact ⟨hundF, hdistF, hlenF, by omega, hbinsF, fun t' ↦ by rw [hpackF t', htot0 t', zero_add]⟩

private lemma packingRunFrom_eq_purePlanRun_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ) (s : ι → ℝ) (L : ℕ) (θo : ℝ) (P₀ : Finset (ι → ℕ)) :
    ∀ (items : List ι) (i : ℕ) (st : CGPPState ι), PurePlanInvariant P₀ st items →
      (∀ k < items.length, let stK := purePlanRun st (items.take k)
        ¬ overestimateTriggered (stK.emptySpace B s)
          (expectedRemainingSize s stK.dist L (i + k)) θo) →
      packingRunFrom B s L θo i st items = purePlanRun st items := by
  intro items; induction items with
  | nil => intro i st _ _; simp
  | cons t ts ih =>
    intro i st hinv hnov; rw [packingRunFrom_cons, purePlanRun_cons]
    have hnov0 := hnov 0 (by simp); simp only [List.take_zero, purePlanRun_nil, add_zero] at hnov0
    obtain ⟨hmatch, hinv', _, _, _, _⟩ := purePlanStep_preserves_inv hinv
    have hstepEq : packingStep B s L i θo st t = purePlanStep st t := by
      rcases hmatch with hm | hp
      · rw [packingStep_of_open_match hnov0 hm, purePlanStep_of_open_match hm]
      · by_cases hm : ∃ b ∈ st.openBins, b.Matches t
        · rw [packingStep_of_open_match hnov0 hm, purePlanStep_of_open_match hm]
        · rw [packingStep_of_plan_match hnov0 hm hp, purePlanStep_of_plan_match hm hp]
    rw [hstepEq]; refine ih (i + 1) (purePlanStep st t) hinv' fun k hk ↦ ?_
    have hnovS := hnov (k + 1) (by simpa using Nat.succ_lt_succ hk)
    rw [show i + 1 + k = i + (k + 1) by omega]
    simpa [List.take_succ_cons, purePlanRun_cons] using hnovS

/-- **Ideal-Plan Exactness (`packingRun_ideal_exact`, Section 4.4 ll. 607 & 615)**: starting from
`openBins = []` and `underest = 0`, if `items` is covered by `st₀.plan.supply` and
`overestimateTriggered` stays false along every prefix state, then `packingRun` executes
`purePlanRun` with zero fallback steps, zero underestimation counters, total packed counts equal
to `items.count`, and bin count at most `st₀.plan.totalBins`. -/
theorem packingRun_ideal_exact {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℝ) (s : ι → ℝ)
    (L : ℕ) (θo : ℝ) {st₀ : CGPPState ι} (hbins₀ : st₀.openBins = []) (hund₀ : st₀.underest = 0)
    (items : List ι) (hcov : ∀ t, items.count t ≤ st₀.plan.supply t)
    (hnov : ∀ k < items.length, let stK := purePlanRun st₀ (items.take k)
      ¬ overestimateTriggered (stK.emptySpace B s) (expectedRemainingSize s st₀.dist L k) θo) :
    let stF := packingRun B s L θo st₀ items
    stF = purePlanRun st₀ items ∧ stF.underest = 0 ∧
      stF.openBins.length + stF.plan.totalBins = st₀.plan.totalBins ∧
      stF.openBins.length ≤ st₀.plan.totalBins ∧
      (∀ b ∈ stF.openBins,
        ∃ p ∈ st₀.plan.patterns, b.assigned = some p ∧ ∀ t', b.packed t' ≤ p t') ∧
      (∀ t', stF.totalPacked t' = items.count t') := by
  have hinv₀ : PurePlanInvariant st₀.plan.patterns st₀ items :=
    ⟨fun t ↦ by simpa [CGPPState.openResidual_def, hbins₀] using hcov t, rfl,
      fun b hb ↦ by simp [hbins₀] at hb⟩
  have hdist_take : ∀ k, (purePlanRun st₀ (items.take k)).dist = st₀.dist := fun k ↦ by
    have hinv_k : PurePlanInvariant st₀.plan.patterns st₀ (items.take k) :=
      ⟨fun t ↦ ((List.take_sublist k items).count_le t).trans
        (by simpa [CGPPState.openResidual_def, hbins₀] using hcov t),
       rfl, fun b hb ↦ by simp [hbins₀] at hb⟩
    exact (purePlanRun_exact_aux st₀.plan.patterns (items.take k) st₀ hinv_k).2.1
  have hrunEq : packingRun B s L θo st₀ items = purePlanRun st₀ items := by
    rw [packingRun]; refine packingRunFrom_eq_purePlanRun_aux B s L θo st₀.plan.patterns items
      0 st₀ hinv₀ fun k hk ↦ ?_
    simpa [hdist_take k] using hnov k hk
  obtain ⟨hundF, _, hlenF, hleF, hbinsF, hpackF⟩ := purePlanRun_exact hbins₀ hund₀ items hcov
  exact ⟨hrunEq, hrunEq ▸ hundF, hrunEq ▸ hlenF, hrunEq ▸ hleF, hrunEq ▸ hbinsF,
    fun t' ↦ hrunEq ▸ hpackF t'⟩

/-- Equivalence between `cgppRunFrom` and `packingRunFrom` when `replanTriggered` stays false. -/
theorem cgppRunFrom_eq_packingRunFrom_of_not_replanTriggered {ι : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B)
    (L : ℕ) (θkl θo : ℝ) (θu : ℕ) :
    ∀ (steps : List (PMF ι × ι)) (i : ℕ) (st : CGPPState ι),
      (∀ (k : ℕ) (hk : k < steps.length),
        let stK := packingRunFrom B s L θo i st ((steps.map Prod.snd).take k)
        ¬ replanTriggered steps[k].1 stK.dist θkl stK.underest θu) →
      cgppRunFrom B hB s hsPos hsLe L θkl θo θu i st steps =
        packingRunFrom B s L θo i st (steps.map Prod.snd) := by
  intro steps; induction steps with
  | nil => intro i st _; simp
  | cons step rest ih =>
    intro i st hnt; rw [cgppRunFrom_cons, List.map_cons, packingRunFrom_cons, cgppStep_def]
    have hnt0 := hnt 0 (by simp)
    simp only [List.take_zero, packingRunFrom_nil, List.getElem_cons_zero] at hnt0
    rw [planningStep_unchanged_of_not_replanTriggered _ _ _ _ _ _ _ _ _ _ _ hnt0]
    refine ih (i + 1) (packingStep B s L i θo st step.2) fun k hk ↦ ?_
    simpa [List.take_succ_cons, packingRunFrom_cons] using hnt (k + 1) (Nat.succ_lt_succ hk)

/-- **Ideal-Plan Exactness for full `cgppRun`**. -/
theorem cgppRun_ideal_exact {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (B : ℝ) (hB : 0 ≤ B) (s : ι → ℝ) (hsPos : ∀ t, 0 < s t) (hsLe : ∀ t, s t ≤ B)
    (L : ℕ) (θkl θo : ℝ) {θu : ℕ} (hθu : 0 < θu) {st₀ : CGPPState ι}
    (hbins₀ : st₀.openBins = []) (hund₀ : st₀.underest = 0) (steps : List (PMF ι × ι))
    (hkl : ∀ step ∈ steps, ¬ klTrigger step.1 st₀.dist θkl)
    (hcov : ∀ t, (steps.map Prod.snd).count t ≤ st₀.plan.supply t)
    (hnov : ∀ k < steps.length, let stK := purePlanRun st₀ ((steps.map Prod.snd).take k)
      ¬ overestimateTriggered (stK.emptySpace B s) (expectedRemainingSize s st₀.dist L k) θo) :
    let stF := cgppRun B hB s hsPos hsLe L θkl θo θu st₀ steps
    stF = purePlanRun st₀ (steps.map Prod.snd) ∧ stF.underest = 0 ∧
      stF.openBins.length + stF.plan.totalBins = st₀.plan.totalBins ∧
      stF.openBins.length ≤ st₀.plan.totalBins ∧
      (∀ t', stF.totalPacked t' = (steps.map Prod.snd).count t') := by
  have htake : ∀ (k : ℕ) (hk : k < steps.length),
      let stK := packingRun B s L θo st₀ ((steps.map Prod.snd).take k)
      stK = purePlanRun st₀ ((steps.map Prod.snd).take k) ∧
        stK.dist = st₀.dist ∧ stK.underest = 0 := fun k hk ↦ by
    dsimp only
    have hcovK : ∀ t, ((steps.map Prod.snd).take k).count t ≤ st₀.plan.supply t := fun t ↦
      ((List.take_sublist k _).count_le t).trans (hcov t)
    have hnovK : ∀ j < ((steps.map Prod.snd).take k).length,
        let stJ := purePlanRun st₀ (((steps.map Prod.snd).take k).take j)
        ¬ overestimateTriggered (stJ.emptySpace B s)
          (expectedRemainingSize s st₀.dist L j) θo := fun j hj ↦ by
      have hj_lt_k : j < k := by simp only [List.length_take] at hj; omega
      simpa [List.take_take, Nat.min_eq_left hj_lt_k.le] using hnov j (hj_lt_k.trans hk)
    obtain ⟨hrunK, hundK, _⟩ := packingRun_ideal_exact B s L θo hbins₀ hund₀ _ hcovK hnovK
    have hinvK : PurePlanInvariant st₀.plan.patterns st₀ ((steps.map Prod.snd).take k) :=
      ⟨fun t ↦ by simpa [CGPPState.openResidual_def, hbins₀] using hcovK t, rfl,
        fun b hb ↦ by simp [hbins₀] at hb⟩
    exact ⟨hrunK, hrunK ▸ (purePlanRun_exact_aux st₀.plan.patterns _ st₀ hinvK).2.1, hundK⟩
  have hcgpp : cgppRun B hB s hsPos hsLe L θkl θo θu st₀ steps =
      packingRun B s L θo st₀ (steps.map Prod.snd) := by
    rw [cgppRun, packingRun]
    refine cgppRunFrom_eq_packingRunFrom_of_not_replanTriggered B hB s hsPos hsLe L θkl θo θu
      steps 0 st₀ fun k hk ↦ ?_
    obtain ⟨_, hdistK, hundK⟩ := htake k hk
    dsimp only; rw [← packingRun, hdistK, hundK, replanTriggered_iff, not_or]
    exact ⟨hkl _ (List.getElem_mem hk),
      by simpa using not_underestimateTriggered_zero_table (ι := ι) hθu⟩
  have hnov' : ∀ k < (steps.map Prod.snd).length,
      let stK := purePlanRun st₀ ((steps.map Prod.snd).take k)
      ¬ overestimateTriggered (stK.emptySpace B s)
        (expectedRemainingSize s st₀.dist L k) θo := by simpa using hnov
  obtain ⟨hrun, hund, hlen, hle, _, hpack⟩ :=
    packingRun_ideal_exact B s L θo hbins₀ hund₀ (steps.map Prod.snd) hcov hnov'
  exact ⟨hcgpp.trans hrun, hcgpp ▸ hund, hcgpp ▸ hlen, hcgpp ▸ hle, fun t' ↦ hcgpp ▸ hpack t'⟩

end InvariantsAndExactness

/-! ### Concrete Table 1 Case 1 CGPP Execution Witness (Section 2.2) -/
section Table1Witness

/-- Item-type index sequence for Table 1 Case 1 (`{5, 4, 4, 3, 2, 2}` under `table1Sizes`). -/
def table1Case1Items : List (Fin 4) := [0, 1, 1, 2, 3, 3]
/-- First optimal pattern `![1, 0, 1, 1]` (`{5, 3, 2}`) for Table 1 Case 1. -/
def table1Pat1 : Fin 4 → ℕ := ![1, 0, 1, 1]
/-- Second optimal pattern `![0, 2, 0, 1]` (`{4, 4, 2}`) for Table 1 Case 1. -/
def table1Pat2 : Fin 4 → ℕ := ![0, 2, 0, 1]
/-- Optimal 2-bin pattern plan `{![1, 0, 1, 1] ↦ 1, ![0, 2, 0, 1] ↦ 1}` for Table 1 Case 1. -/
def table1Case1Plan : PackingPlan (Fin 4) :=
  ⟨{table1Pat1, table1Pat2}, fun p ↦ if p = table1Pat1 then 1 else if p = table1Pat2 then 1 else 0⟩
/-- Empirical discrete item-type distribution `(1/6, 2/6, 1/6, 2/6)` for Table 1 Case 1. -/
noncomputable def table1Case1PMF : PMF (Fin 4) :=
  PMF.ofFintype (fun t : Fin 4 ↦ ENNReal.ofReal ((![(1 : ℝ), 2, 1, 2] t) / 6)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ by fin_cases t <;> dsimp <;> norm_num),
      Fin.sum_univ_four]; norm_num
/-- Initial CGPP state for Table 1 Case 1 with optimal plan and empty open bins. -/
noncomputable def table1Case1InitState : CGPPState (Fin 4) :=
  ⟨table1Case1PMF, table1Case1Plan, [], 0⟩

private lemma table1Sizes_eval (t : Fin 4) : table1Sizes t = ![5, 4, 3, 2] t := by
  fin_cases t <;> rfl
private lemma table1Case1Qty_eval (t : Fin 4) : table1Case1Qty t = ![1, 2, 1, 2] t := by
  fin_cases t <;> rfl
private lemma table1Case1PMF_toReal (t : Fin 4) :
    (table1Case1PMF t).toReal = (![(1 : ℝ), 2, 1, 2] t) / 6 := by
  fin_cases t <;> simp [table1Case1PMF, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 6)]
private lemma table1Pat1_ne_table1Pat2 : table1Pat1 ≠ table1Pat2 := fun h ↦ by
  have h0 := congrFun h 0; simp [table1Pat1, table1Pat2] at h0
private lemma table1Case1Plan_quota_sum (f : (Fin 4 → ℕ) → ℕ) :
    (∑ p ∈ table1Case1Plan.patterns, f p * table1Case1Plan.quota p) =
      f table1Pat1 + f table1Pat2 := by
  change ∑ p ∈ ({table1Pat1, table1Pat2} : Finset (Fin 4 → ℕ)),
      f p * (if p = table1Pat1 then 1 else if p = table1Pat2 then 1 else 0) =
    f table1Pat1 + f table1Pat2
  rw [Finset.sum_insert (Finset.notMem_singleton.mpr table1Pat1_ne_table1Pat2),
    Finset.sum_singleton]; simp [table1Pat1_ne_table1Pat2.symm]
private lemma table1Case1Plan_supply_eq (t : Fin 4) :
    table1Case1Plan.supply t = table1Case1Qty t := by
  rw [PackingPlan.supply_def, table1Case1Plan_quota_sum]
  fin_cases t <;> simp [table1Pat1, table1Pat2, table1Case1Qty_eval]
private lemma table1Case1Items_count_eq (t : Fin 4) :
    table1Case1Items.count t = table1Case1Qty t := by
  fin_cases t <;> simp [table1Case1Items, table1Case1Qty_eval]

/-- Verification that `table1Case1Plan` achieves the exact integer minimum `2` bins over all
feasible patterns on `table1Sizes` and matches `demandCeiling table1Case1PMF 6 0`. -/
theorem table1Case1_plan_optimal :
    (∀ t, demandCeiling table1Case1PMF 6 0 t = table1Case1Qty t) ∧
      IsPatternPlanFeasible table1Case1Plan.patterns table1Case1Qty table1Case1Plan.quota ∧
      table1Case1Plan.totalBins = 2 ∧ (table1Case1Plan.totalBins : ENat) =
        minBinsPattern (feasiblePatternFinset 10 table1Sizes) table1Case1Qty ∧
      BinStateInvariant 10 table1Sizes table1Case1InitState := by
  have hsPos : ∀ t : Fin 4, 0 < table1Sizes t := fun t ↦ by fin_cases t <;> simp [table1Sizes_eval]
  have hsLe : ∀ t : Fin 4, table1Sizes t ≤ 10 := fun t ↦ by
    fin_cases t <;> simp [table1Sizes_eval] <;> norm_num
  have hp1 : IsFeasiblePattern 10 table1Sizes table1Pat1 := by
    rw [isFeasiblePattern_iff, Fin.sum_univ_four]; simp [table1Pat1, table1Sizes_eval]; norm_num
  have hp2 : IsFeasiblePattern 10 table1Sizes table1Pat2 := by
    rw [isFeasiblePattern_iff, Fin.sum_univ_four]; simp [table1Pat2, table1Sizes_eval]; norm_num
  have htot : table1Case1Plan.totalBins = 2 := by
    rw [PackingPlan.totalBins_def]; simpa using table1Case1Plan_quota_sum (fun _ ↦ 1)
  have hceil : ∀ t, demandCeiling table1Case1PMF 6 0 t = table1Case1Qty t := fun t ↦ by
    rw [demandCeiling_def, expectedRemainingDemand_apply, Nat.sub_zero, table1Case1PMF_toReal]
    fin_cases t <;> simp [table1Case1Qty_eval]
  have hfeas : IsPatternPlanFeasible table1Case1Plan.patterns table1Case1Qty
      table1Case1Plan.quota := (isPatternPlanFeasible_iff).2 fun t ↦ by
    have h := table1Case1Plan_supply_eq t; rw [PackingPlan.supply_def] at h; omega
  have hsubQ : table1Case1Plan.patterns ⊆ feasiblePatternFinset 10 table1Sizes := fun p hp ↦ by
    rw [mem_feasiblePatternFinset_iff hsPos]
    change p ∈ ({table1Pat1, table1Pat2} : Finset (Fin 4 → ℕ)) at hp
    rcases Finset.mem_insert.mp hp with rfl | h2
    · exact hp1
    · rw [Finset.mem_singleton.mp h2]; exact hp2
  have hU : ∑ t : Fin 4, table1Case1Qty t ≤ 6 := by
    rw [Fin.sum_univ_four]; simp [table1Case1Qty_eval]
  have hmin : minBinsPattern (feasiblePatternFinset 10 table1Sizes) table1Case1Qty = 2 := by
    rw [← minBinsILP_eq_minBinsPattern hsPos hsLe hU]; exact minBinsILP_table1Case1
  refine ⟨hceil, hfeas, htot, by rw [htot, hmin]; rfl, binStateInvariant_iff.2
    ⟨fun b hb ↦ by simp [table1Case1InitState] at hb,
     fun p hp ↦ (mem_feasiblePatternFinset_iff hsPos).1 (hsubQ hp)⟩⟩

private lemma openBin_fin4_eq {p₁ p₂ : Fin 4 → ℕ} {a₁ a₂ : Option (Fin 4 → ℕ)}
    (hp : ∀ t : Fin 4, p₁ t = p₂ t) (ha : a₁ = a₂) :
    (⟨p₁, a₁⟩ : OpenBin (Fin 4)) = ⟨p₂, a₂⟩ := OpenBin.ext (funext hp) ha

private lemma purePlanStep_unique_open {st : CGPPState (Fin 4)} {t : Fin 4} {p : Fin 4 → ℕ}
    (hnm : ¬ ∃ b ∈ st.openBins, b.Matches t) (hp : st.plan.Matches t p)
    (huniq : ∀ q ∈ st.plan.patterns, 0 < q t → q = p) :
    purePlanStep st t = openBinWithPattern st t p := by
  have hex : ∃ q, st.plan.Matches t q := ⟨p, hp⟩
  have hch : Classical.choose hex = p := by
    rcases (PackingPlan.matches_iff).1 (Classical.choose_spec hex) with ⟨hm, hpos, _⟩
    exact huniq _ hm hpos
  rw [purePlanStep_of_plan_match hnm hex, hch]

private lemma purePlanStep_two_bins {st : CGPPState (Fin 4)} {t : Fin 4} {b₁ b₂ : OpenBin (Fin 4)}
    (hb : st.openBins = [b₁, b₂]) :
    (b₁.Matches t → (purePlanStep st t).openBins = [b₁.incPacked t, b₂]) ∧
      (¬ b₁.Matches t → b₂.Matches t → (purePlanStep st t).openBins = [b₁, b₂.incPacked t]) := by
  classical refine ⟨fun hm ↦ ?_, fun hnm hm ↦ ?_⟩
  · rw [purePlanStep_of_open_match ⟨b₁, by rw [hb]; simp, hm⟩]; dsimp only
    rw [hb]; dsimp [packIntoMatchingBin]; split_ifs; rfl
  · rw [purePlanStep_of_open_match ⟨b₂, by rw [hb]; simp, hm⟩]; dsimp only
    rw [hb]; dsimp [packIntoMatchingBin]; split_ifs; rfl

private lemma table1Case1_purePlan_steps :
    let s0 := table1Case1InitState
    let s1 := purePlanStep s0 0; let s2 := purePlanStep s1 1; let s3 := purePlanStep s2 1
    let s4 := purePlanStep s3 2; let s5 := purePlanStep s4 3; let s6 := purePlanStep s5 3
    s1.openBins = [OpenBin.singleton 0 (some table1Pat1)] ∧
      s2.openBins = [OpenBin.singleton 0 (some table1Pat1),
        OpenBin.singleton 1 (some table1Pat2)] ∧
      s3.openBins = [OpenBin.singleton 0 (some table1Pat1), ⟨![0, 2, 0, 0], some table1Pat2⟩] ∧
      s4.openBins = [⟨![1, 0, 1, 0], some table1Pat1⟩, ⟨![0, 2, 0, 0], some table1Pat2⟩] ∧
      s5.openBins = [⟨![1, 0, 1, 1], some table1Pat1⟩, ⟨![0, 2, 0, 0], some table1Pat2⟩] ∧
      s6.openBins = [⟨table1Pat1, some table1Pat1⟩, ⟨table1Pat2, some table1Pat2⟩] := by
  have hs1 : purePlanStep table1Case1InitState 0 =
      openBinWithPattern table1Case1InitState 0 table1Pat1 :=
    purePlanStep_unique_open (by simp [table1Case1InitState])
      (by simp [table1Case1InitState, table1Case1Plan, table1Pat1]) fun q hq hp ↦ by
        change q ∈ ({table1Pat1, table1Pat2} : Finset (Fin 4 → ℕ)) at hq
        rcases Finset.mem_insert.mp hq with rfl | h2
        · rfl
        · rw [Finset.mem_singleton.mp h2] at hp; simp [table1Pat2] at hp
  have hs1_b : (purePlanStep table1Case1InitState 0).openBins =
      [OpenBin.singleton 0 (some table1Pat1)] := by rw [hs1, openBinWithPattern_def]; rfl
  have hs2 : purePlanStep (purePlanStep table1Case1InitState 0) 1 =
      openBinWithPattern (purePlanStep table1Case1InitState 0) 1 table1Pat2 := by
    refine purePlanStep_unique_open (by
      rw [hs1_b]; rintro ⟨b, hb, hm⟩
      rw [List.mem_singleton.mp hb, OpenBin.matches_iff, OpenBin.singleton_assigned] at hm
      simp [OpenBin.singleton, table1Pat1] at hm) ?_ ?_
    · rw [hs1, openBinWithPattern_def]; dsimp only
      rw [PackingPlan.matches_iff, PackingPlan.decrementQuota_patterns,
        PackingPlan.decrementQuota_quota_ne _ table1Pat1_ne_table1Pat2.symm]
      simp [table1Case1InitState, table1Case1Plan, table1Pat2]
    · intro q hq hp; rw [hs1, openBinWithPattern_def] at hq; dsimp only at hq
      rw [PackingPlan.decrementQuota_patterns] at hq
      change q ∈ ({table1Pat1, table1Pat2} : Finset (Fin 4 → ℕ)) at hq
      rcases Finset.mem_insert.mp hq with rfl | h2
      · simp [table1Pat1] at hp
      · exact Finset.mem_singleton.mp h2
  have hs2_b : (purePlanStep (purePlanStep table1Case1InitState 0) 1).openBins =
      [OpenBin.singleton 0 (some table1Pat1), OpenBin.singleton 1 (some table1Pat2)] := by
    rw [hs2, openBinWithPattern_def, hs1_b]; rfl
  set b1 := OpenBin.singleton 0 (some table1Pat1); set b2 := OpenBin.singleton 1 (some table1Pat2)
  set b2' : OpenBin (Fin 4) := ⟨![0, 2, 0, 0], some table1Pat2⟩
  set b1' : OpenBin (Fin 4) := ⟨![1, 0, 1, 0], some table1Pat1⟩
  set b1'' : OpenBin (Fin 4) := ⟨![1, 0, 1, 1], some table1Pat1⟩
  have hs3_b : (purePlanStep (purePlanStep (purePlanStep table1Case1InitState 0) 1) 1).openBins =
      [b1, b2'] := by
    rw [(purePlanStep_two_bins hs2_b).2 (by simp [b1, OpenBin.singleton, table1Pat1])
      (by simp [b2, OpenBin.singleton, table1Pat2])]
    exact congrArg (b1 :: · :: []) (openBin_fin4_eq (fun t ↦ by fin_cases t <;> decide) rfl)
  have hs4_b : (purePlanStep (purePlanStep (purePlanStep
      (purePlanStep table1Case1InitState 0) 1) 1) 2).openBins = [b1', b2'] := by
    rw [(purePlanStep_two_bins hs3_b).1 (by simp [b1, OpenBin.singleton, table1Pat1])]
    exact congrArg (· :: [b2']) (openBin_fin4_eq (fun t ↦ by fin_cases t <;> decide) rfl)
  have hs5_b : (purePlanStep (purePlanStep (purePlanStep (purePlanStep
      (purePlanStep table1Case1InitState 0) 1) 1) 2) 3).openBins = [b1'', b2'] := by
    rw [(purePlanStep_two_bins hs4_b).1 (by simp [b1', table1Pat1])]
    exact congrArg (· :: [b2']) (openBin_fin4_eq (fun t ↦ by fin_cases t <;> decide) rfl)
  have hs6_b : (purePlanStep (purePlanStep (purePlanStep (purePlanStep (purePlanStep
      (purePlanStep table1Case1InitState 0) 1) 1) 2) 3) 3).openBins =
      [⟨table1Pat1, some table1Pat1⟩, ⟨table1Pat2, some table1Pat2⟩] := by
    rw [(purePlanStep_two_bins hs5_b).2 (by simp [b1'', table1Pat1]) (by simp [b2', table1Pat2])]
    exact congrArg (b1'' :: · :: []) (openBin_fin4_eq (fun t ↦ by fin_cases t <;> decide) rfl)
  exact ⟨hs1_b, hs2_b, hs3_b, hs4_b, hs5_b, hs6_b⟩

private lemma table1Case1_no_overestimate {L : ℕ} {θo : ℝ}
    (hL : (L = 6 ∧ 1 ≤ θo) ∨ (L = 7 ∧ θo = 4 / 5)) :
    ∀ k < table1Case1Items.length,
      let stK := purePlanRun table1Case1InitState (table1Case1Items.take k)
      ¬ overestimateTriggered (stK.emptySpace 10 table1Sizes)
        (expectedRemainingSize table1Sizes table1Case1InitState.dist L k) θo := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, _⟩ := table1Case1_purePlan_steps
  have hl : ∀ p a, (⟨p, a⟩ : OpenBin (Fin 4)).load table1Sizes =
      5 * (p 0 : ℝ) + 4 * (p 1 : ℝ) + 3 * (p 2 : ℝ) + 2 * (p 3 : ℝ) := fun p a ↦ by
    rw [OpenBin.load_def, Fin.sum_univ_four]; simp [table1Sizes_eval]
  have hexp : ∀ L k : ℕ, expectedRemainingSize table1Sizes table1Case1PMF L k =
      ((L - k : ℕ) : ℝ) * (10 / 3) := fun L k ↦ by
    rw [expectedRemainingSize_apply, Fin.sum_univ_four]
    simp only [table1Sizes_eval, table1Case1PMF_toReal]; norm_num
  have hcheck : ∀ (k : ℕ) (w : ℝ), k < 6 → w < ((6 - k : ℕ) : ℝ) * (10 / 3) →
      (L = 7 → w < (4 / 5) * (((7 - k : ℕ) : ℝ) * (10 / 3))) →
      (purePlanRun table1Case1InitState (table1Case1Items.take k)).emptySpace 10 table1Sizes = w →
      ¬ overestimateTriggered ((purePlanRun table1Case1InitState
        (table1Case1Items.take k)).emptySpace 10 table1Sizes)
        (expectedRemainingSize table1Sizes table1Case1InitState.dist L k) θo :=
    fun k w hk h6 h7 hw ↦ by
      change ¬ overestimateTriggered _ (expectedRemainingSize table1Sizes table1Case1PMF L k) θo
      rw [overestimateTriggered_iff, hexp, hw, not_or, not_le, not_le]
      rcases hL with ⟨rfl, hθ⟩ | ⟨rfl, rfl⟩
      · have hpos : (0 : ℝ) < ((6 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ⟨mul_pos hpos (by norm_num),
          h6.trans_le (le_mul_of_one_le_left (mul_nonneg hpos.le (by norm_num)) hθ)⟩
      · exact ⟨mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num), h7 rfl⟩
  intro k hk; have hlen : table1Case1Items.length = 6 := rfl; rw [hlen] at hk
  interval_cases k
  · refine hcheck 0 0 hk (by norm_num) (fun _ ↦ by norm_num)
      (by simp [table1Case1Items, CGPPState.emptySpace_def, table1Case1InitState])
  · refine hcheck 1 5 hk (by norm_num) (fun _ ↦ by norm_num) (by
      change ((purePlanStep table1Case1InitState 0).openBins.map _).sum = 5
      rw [hs1]; simp [OpenBin.singleton_load, table1Sizes_eval]; norm_num)
  · refine hcheck 2 11 hk (by norm_num) (fun _ ↦ by norm_num) (by
      change ((purePlanStep (purePlanStep table1Case1InitState 0) 1).openBins.map _).sum = 11
      rw [hs2]; simp [OpenBin.singleton_load, table1Sizes_eval]; norm_num)
  · refine hcheck 3 7 hk (by norm_num) (fun _ ↦ by norm_num) (by
      change ((purePlanStep (purePlanStep (purePlanStep
        table1Case1InitState 0) 1) 1).openBins.map _).sum = 7
      rw [hs3, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
        List.sum_nil, OpenBin.singleton_load, hl]; simp [table1Sizes_eval]; norm_num)
  · refine hcheck 4 4 hk (by norm_num) (fun _ ↦ by norm_num) (by
      change ((purePlanStep (purePlanStep (purePlanStep (purePlanStep
        table1Case1InitState 0) 1) 1) 2).openBins.map _).sum = 4
      rw [hs4]; simp [hl]; norm_num)
  · refine hcheck 5 2 hk (by norm_num) (fun _ ↦ by norm_num) (by
      change ((purePlanStep (purePlanStep (purePlanStep (purePlanStep (purePlanStep
        table1Case1InitState 0) 1) 1) 2) 3).openBins.map _).sum = 2
      rw [hs5]; simp [hl]; norm_num)

/-- **Table 1 Case 1 CGPP Execution Witness**: running `packingRun` on `table1Case1Items`
(`[0, 1, 1, 2, 3, 3]`, representing `{5, 4, 4, 3, 2, 2}`) with `B = 10`, `table1Sizes`,
and `table1Case1InitState` (for `L = 6`, `θo ≥ 1` or `L = 7`, `θo = 4 / 5`) packs all items into
`[⟨![1, 0, 1, 1], some _⟩, ⟨![0, 2, 0, 1], some _⟩]` using `2` bins (`< 3` from Best Fit). -/
theorem table1Case1_cgpp_witness {L : ℕ} {θo : ℝ}
    (hL : (L = 6 ∧ 1 ≤ θo) ∨ (L = 7 ∧ θo = 4 / 5)) :
    let stF := packingRun 10 table1Sizes L θo table1Case1InitState table1Case1Items
    stF.openBins = [⟨table1Pat1, some table1Pat1⟩, ⟨table1Pat2, some table1Pat2⟩] ∧
      stF.openBins.length = 2 ∧ stF.openBins.length < (bestFitNatRun 10 table1Case1).length ∧
      stF.totalPacked = table1Case1Qty ∧ stF.underest = 0 ∧
      BinStateInvariant 10 table1Sizes stF ∧
      (∀ b ∈ stF.openBins, b.fillRate 10 table1Sizes = 1) := by
  have hcov : ∀ t, table1Case1Items.count t ≤ table1Case1InitState.plan.supply t := fun t ↦ by
    change table1Case1Items.count t ≤ table1Case1Plan.supply t
    rw [table1Case1Items_count_eq, table1Case1Plan_supply_eq]
  obtain ⟨hrun, hund, _, _, _, hpack⟩ := packingRun_ideal_exact 10 table1Sizes L θo rfl rfl
    table1Case1Items hcov (table1Case1_no_overestimate hL)
  obtain ⟨_, _, _, _, _, hs6⟩ := table1Case1_purePlan_steps
  have hbins : (packingRun 10 table1Sizes L θo table1Case1InitState table1Case1Items).openBins =
      [⟨table1Pat1, some table1Pat1⟩, ⟨table1Pat2, some table1Pat2⟩] := by rw [hrun]; exact hs6
  have hqty : (packingRun 10 table1Sizes L θo table1Case1InitState table1Case1Items).totalPacked =
      table1Case1Qty := by ext t; rw [hpack t, table1Case1Items_count_eq]
  have hbf : (bestFitNatRun 10 table1Case1).length = 3 := by rw [bestFitNatRun_table1Case1]; rfl
  have hinv : BinStateInvariant 10 table1Sizes
      (packingRun 10 table1Sizes L θo table1Case1InitState table1Case1Items) := by
    have hs : ∀ t', 0 ≤ table1Sizes t' ∧ table1Sizes t' ≤ 10 := fun t' ↦ by
      fin_cases t' <;> simp [table1Sizes_eval] <;> norm_num
    have haux : ∀ (items : List (Fin 4)) (i : ℕ) (st : CGPPState (Fin 4)),
        BinStateInvariant 10 table1Sizes st →
        BinStateInvariant 10 table1Sizes (packingRunFrom 10 table1Sizes L θo i st items) := by
      intro items; induction items with
      | nil => intro _ _ h; exact h
      | cons t ts ih =>
        intro i st h; exact ih (i + 1) _ (packingStep_preserves_invariant hs L i θo h t)
    exact haux table1Case1Items 0 table1Case1InitState table1Case1_plan_optimal.2.2.2.2
  have hfill : ∀ b ∈
      (packingRun 10 table1Sizes L θo table1Case1InitState table1Case1Items).openBins,
      b.fillRate 10 table1Sizes = 1 := by
    rw [hbins]; intro b hb; rcases List.mem_cons.mp hb with rfl | hb2
    · rw [OpenBin.fillRate_def, OpenBin.load_def, Fin.sum_univ_four]
      simp [table1Pat1, table1Sizes_eval]; norm_num
    · rw [List.mem_singleton.mp hb2, OpenBin.fillRate_def, OpenBin.load_def, Fin.sum_univ_four]
      simp [table1Pat2, table1Sizes_eval]; norm_num
  exact ⟨hbins, by rw [hbins]; rfl, by rw [hbins, hbf]; norm_num, hqty, hund, hinv, hfill⟩

/-- Full `cgppRun` execution witness for Table 1 Case 1 using default planning thresholds
`θkl = 1 / 10`, `θu = 5`, and Section 5.5 overestimation tolerance `θo = 3 / 2` (`L = 6`),
executing both Algorithm 1 (`planningStep`) and Algorithm 2 (`packingStep`) in sequence. -/
theorem table1Case1_cgppRun_witness :
    let hsPos : ∀ t, 0 < table1Sizes t := fun t ↦ by fin_cases t <;> simp [table1Sizes_eval]
    let hsLe : ∀ t, table1Sizes t ≤ 10 := fun t ↦ by
      fin_cases t <;> simp [table1Sizes_eval] <;> norm_num
    let steps := table1Case1Items.map fun t ↦ (table1Case1PMF, t)
    let stF := cgppRun 10 (by norm_num) table1Sizes hsPos hsLe 6 (1 / 10) (3 / 2) 5
      table1Case1InitState steps
    stF.openBins.length = 2 ∧ stF.openBins.length < (bestFitNatRun 10 table1Case1).length ∧
      stF.totalPacked = table1Case1Qty ∧ stF.underest = 0 ∧
      BinStateInvariant 10 table1Sizes stF := by
  intro hsPos hsLe steps stF
  have hmap : steps.map Prod.snd = table1Case1Items := by simp [steps]
  have hcov : ∀ t, (steps.map Prod.snd).count t ≤ table1Case1InitState.plan.supply t := by
    rw [hmap]; intro t; change table1Case1Items.count t ≤ table1Case1Plan.supply t
    rw [table1Case1Items_count_eq, table1Case1Plan_supply_eq]
  have hkl : ∀ step ∈ steps, ¬ klTrigger step.1 table1Case1InitState.dist (1 / 10) := by
    intro step hstep; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hstep
    exact not_klTrigger_self_of_pos table1Case1PMF (by norm_num)
  have hnov : ∀ k < steps.length,
      let stK := purePlanRun table1Case1InitState ((steps.map Prod.snd).take k)
      ¬ overestimateTriggered (stK.emptySpace 10 table1Sizes)
        (expectedRemainingSize table1Sizes table1Case1InitState.dist 6 k) (3 / 2) := by
    intro k hk; rw [hmap]
    exact table1Case1_no_overestimate (Or.inl ⟨rfl, by norm_num⟩) k (by simpa [steps] using hk)
  obtain ⟨hrun, hund, _, _, _⟩ := cgppRun_ideal_exact 10 (by norm_num) table1Sizes hsPos hsLe 6
    (1 / 10) (3 / 2) (by norm_num : 0 < 5) rfl rfl steps hkl hcov hnov
  obtain ⟨_, hlen_w, hlt_w, hqty_w, _, hinv_w, _⟩ :=
    table1Case1_cgpp_witness (L := 6) (θo := 3 / 2) (Or.inl ⟨rfl, by norm_num⟩)
  obtain ⟨hrun_w, _, _, _, _, _⟩ := packingRun_ideal_exact 10 table1Sizes 6 (3 / 2) rfl rfl
    table1Case1Items (fun t ↦ by rw [← hmap]; exact hcov t)
    (table1Case1_no_overestimate (Or.inl ⟨rfl, by norm_num⟩))
  have hEq : stF = packingRun 10 table1Sizes 6 (3 / 2) table1Case1InitState table1Case1Items := by
    dsimp only [stF]; rw [hrun, hmap, ← hrun_w]
  rw [hEq]; exact ⟨hlen_w, hlt_w, hqty_w, by rw [← hEq]; exact hund, hinv_w⟩

end Table1Witness

end Papers.«arxiv_2409_04456»

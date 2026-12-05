module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.EffectiveActivity
public import Papers.arxiv_2406_06249.HierarchicalMeasure

/-!
# One-Dimensional Dyadic Interval Partition Example and Infinite Partition Functions

This module formalizes the one-dimensional dyadic interval partition example on `[0, 1)`:
`[0, 1) = ⋃_{j ∈ ℕ} [s_j, s_{j+1})` with `s_j = ∑_{k=1}^j 2^{-k} = 1 - 2^{-j}`. For any sequence
`lam : ℕ → ℝ≥0`, the independent Bernoulli measure `dyadicStepMeasure lam` with inclusion
probabilities `lam j / (1 + lam j)` on `[s_j, s_{j+1})` and `0` elsewhere coincides with the
hierarchical measure and is a Georgii–Nguyen–Zessin Gibbs measure for `dyadicStepActivity lam`,
even when `Ξ_{[0,1)}(z) = ∏' j, (1 + lam j) = ⊤`. When `lam` is not summable, modifying the
activity arbitrarily on `dyadicInfPFCubes` preserves the Gibbs measure under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06249.dyadicSplitPt`, `Papers.arxiv_2406_06249.dyadicSplitPt_eq_sum`,
  `Papers.arxiv_2406_06249.dyadicStepCube`, `Papers.arxiv_2406_06249.dyadicTailCube`,
  `Papers.arxiv_2406_06249.dyadicStepCube_toSet`,
  `Papers.arxiv_2406_06249.dyadicTailCube_toSet`,
  `Papers.arxiv_2406_06249.iUnion_dyadicStepCube_toSet`,
  `Papers.arxiv_2406_06249.pairwise_disjoint_dyadicStepCube`,
  `Papers.arxiv_2406_06249.dyadicStepCube_injective`: dyadic split points and step/tail cubes.
* `Papers.arxiv_2406_06249.dyadicStepActivity`, `Papers.arxiv_2406_06249.dyadicStepProb`,
  `Papers.arxiv_2406_06249.dyadicStepMeasure`,
  `Papers.arxiv_2406_06249.dyadicStepMeasure_eq_hierMeasure`,
  `Papers.arxiv_2406_06249.isGibbsMeasure_dyadicStepMeasure`: activity, Bernoulli/hierarchical
  measure identification, and unconditional Gibbs property.
* `Papers.arxiv_2406_06249.partitionFn_dyadicStepActivity_unitCube`,
  `Papers.arxiv_2406_06249.dyadicInfPFCubes`,
  `Papers.arxiv_2406_06249.partitionFn_dyadicStepActivity_eq_top_iff`,
  `Papers.arxiv_2406_06249.isGibbsMeasure_dyadicStepMeasure_of_eq_off_infPFCubes`,
  `Papers.arxiv_2406_06249.exists_ne_activity_mem_gibbsMeasures_inter`: infinite partition
  functions and non-uniqueness of the activity for a fixed Gibbs measure.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v1`), Section 2.2 (the `d = 1` dyadic interval partition
example following `\label{thm:existence}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal

section DyadicStepGeometry

/-- The dyadic split point `s_j = 1 - 2 ^ (-j)` in `[0, 1)`. -/
noncomputable def dyadicSplitPt (j : ℕ) : ℝ := 1 - (2 : ℝ) ^ (-(j : ℤ))

/-- Definitional expansion of `dyadicSplitPt`. -/
theorem dyadicSplitPt_def (j : ℕ) : dyadicSplitPt j = 1 - (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [dyadicSplitPt]

/-- The initial dyadic split point `s_0` is `0`. -/
@[simp] theorem dyadicSplitPt_zero : dyadicSplitPt 0 = 0 := by simp [dyadicSplitPt_def]

/-- Geometric series representation `s_j = ∑_{k=0}^{j-1} 2^{-(k+1)}` of `dyadicSplitPt`. -/
theorem dyadicSplitPt_eq_sum (j : ℕ) :
    dyadicSplitPt j = ∑ k ∈ Finset.range j, (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, dyadicSplitPt_def, dyadicSplitPt_def]
    have hstep : (2 : ℝ) ^ (-(j : ℤ)) = 2 * (2 : ℝ) ^ (-((j : ℤ) + 1)) := by
      rw [show -(j : ℤ) = 1 + (-((j : ℤ) + 1)) by omega, zpow_add₀ two_ne_zero, zpow_one]
    push_cast; linarith

private lemma dyadicSplitPt_strictMono : StrictMono dyadicSplitPt := fun i j hij ↦ by
  rw [dyadicSplitPt_def, dyadicSplitPt_def]
  linarith [zpow_right_strictMono₀ (a := (2 : ℝ)) one_lt_two (show -(j : ℤ) < -(i : ℤ) by omega)]

private lemma dyadicSplitPt_nonneg (j : ℕ) : 0 ≤ dyadicSplitPt j :=
  dyadicSplitPt_zero ▸ dyadicSplitPt_strictMono.monotone (Nat.zero_le j)

private lemma dyadicSplitPt_lt_one (j : ℕ) : dyadicSplitPt j < 1 := by
  rw [dyadicSplitPt_def]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) by positivity]

/-- The one-dimensional hierarchical dyadic cube realizing `[s_j, s_{j+1})`. -/
def dyadicStepCube (j : ℕ) : HierCube 1 := ⟨-((j : ℤ) + 1), fun _ ↦ 2 ^ (j + 1) - 2⟩

/-- Definitional expansion of `dyadicStepCube`. -/
theorem dyadicStepCube_def (j : ℕ) :
    dyadicStepCube j = ⟨-((j : ℤ) + 1), fun _ ↦ 2 ^ (j + 1) - 2⟩ := by rw [dyadicStepCube]

@[simp] theorem dyadicStepCube_scale (j : ℕ) : (dyadicStepCube j).scale = -((j : ℤ) + 1) := by
  rw [dyadicStepCube]

@[simp] theorem dyadicStepCube_coord (j : ℕ) (i : Fin 1) :
    (dyadicStepCube j).coord i = 2 ^ (j + 1) - 2 := by rw [dyadicStepCube]

/-- The one-dimensional hierarchical dyadic cube realizing the tail interval `[s_j, 1)`. -/
def dyadicTailCube (j : ℕ) : HierCube 1 := ⟨-(j : ℤ), fun _ ↦ 2 ^ j - 1⟩

/-- Definitional expansion of `dyadicTailCube`. -/
theorem dyadicTailCube_def (j : ℕ) : dyadicTailCube j = ⟨-(j : ℤ), fun _ ↦ 2 ^ j - 1⟩ := by
  rw [dyadicTailCube]

@[simp] theorem dyadicTailCube_scale (j : ℕ) : (dyadicTailCube j).scale = -(j : ℤ) := by
  rw [dyadicTailCube]

@[simp] theorem dyadicTailCube_coord (j : ℕ) (i : Fin 1) :
    (dyadicTailCube j).coord i = 2 ^ j - 1 := by rw [dyadicTailCube]

@[simp] theorem dyadicTailCube_zero : dyadicTailCube 0 = unitCube 1 := by
  ext i <;> simp [dyadicTailCube_def]

/-- Geometric realization of `dyadicStepCube j` as the half-open interval `[s_j, s_{j+1})`. -/
theorem dyadicStepCube_toSet (j : ℕ) :
    (dyadicStepCube j).toSet =
      Set.univ.pi fun _ ↦ Set.Ico (dyadicSplitPt j) (dyadicSplitPt (j + 1)) := by
  rw [HierCube.toSet_eq_pi]
  have hge : 2 ≤ 2 ^ (j + 1) := by simpa using Nat.pow_le_pow_right two_pos (Nat.succ_pos j)
  have hmul : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) = 1 := by
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one, ← zpow_add₀ two_ne_zero, add_neg_cancel,
      zpow_zero]
  have htwo : 2 * (2 : ℝ) ^ (-((j : ℤ) + 1)) = (2 : ℝ) ^ (-(j : ℤ)) := by
    rw [show -(j : ℤ) = 1 + (-((j : ℤ) + 1)) by omega, zpow_add₀ two_ne_zero, zpow_one]
  congr 1; funext i; congr 1
  · simp only [dyadicStepCube_coord, dyadicStepCube_scale, Nat.cast_sub hge, Nat.cast_pow,
      Nat.cast_ofNat, dyadicSplitPt_def, sub_mul, hmul, htwo]
  · simp only [dyadicStepCube_coord, dyadicStepCube_scale, Nat.cast_sub hge, Nat.cast_pow,
      Nat.cast_ofNat, dyadicSplitPt_def, Nat.cast_add, Nat.cast_one]
    linarith [show ((2 : ℝ) ^ (j + 1) - 2 + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) =
      (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) - (2 : ℝ) ^ (-((j : ℤ) + 1)) by ring]

/-- Geometric realization of `dyadicTailCube j` as the half-open interval `[s_j, 1)`. -/
theorem dyadicTailCube_toSet (j : ℕ) :
    (dyadicTailCube j).toSet = Set.univ.pi fun _ ↦ Set.Ico (dyadicSplitPt j) 1 := by
  rw [HierCube.toSet_eq_pi]
  have hge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 two_pos
  have hmul : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  congr 1; funext i; congr 1
  · simp only [dyadicTailCube_coord, dyadicTailCube_scale, Nat.cast_sub hge, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, dyadicSplitPt_def, sub_mul, one_mul, hmul]
  · simp only [dyadicTailCube_coord, dyadicTailCube_scale, Nat.cast_sub hge, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, sub_add_cancel, hmul]

/-- The step cubes `[s_j, s_{j+1})` partition the unit interval `[0, 1)`. -/
theorem iUnion_dyadicStepCube_toSet :
    (⋃ j : ℕ, (dyadicStepCube j).toSet) = (unitCube 1).toSet := by
  classical
  ext x; simp_rw [dyadicStepCube_toSet]; rw [HierCube.toSet_eq_pi]
  simp only [Set.mem_iUnion, unitCube_coord, unitCube_scale, Nat.cast_zero, zero_add,
    zpow_zero, mul_one, Set.mem_univ_pi, Set.mem_Ico, Fin.forall_fin_one]
  refine ⟨fun ⟨j, h1, h2⟩ ↦ ⟨(dyadicSplitPt_nonneg j).trans h1,
    h2.trans (dyadicSplitPt_lt_one (j + 1))⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  have hex : ∃ n : ℕ, x 0 < dyadicSplitPt n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 - x 0)⁻¹ one_lt_two
    exact ⟨n, by rw [dyadicSplitPt_def, zpow_neg, zpow_natCast]; linarith
      [inv_lt_of_inv_lt₀ (sub_pos.2 h1) hn]⟩
  have hm_ne : Nat.find hex ≠ 0 := fun hm0 ↦ by
    have hspec := Nat.find_spec hex; rw [hm0, dyadicSplitPt_zero] at hspec; linarith
  refine ⟨Nat.find hex - 1,
    not_lt.1 (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos)), ?_⟩
  simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm_ne)] using Nat.find_spec hex

/-- Distinct dyadic step cubes have pairwise disjoint geometric realizations. -/
theorem pairwise_disjoint_dyadicStepCube :
    Pairwise fun i j ↦ Disjoint (dyadicStepCube i).toSet (dyadicStepCube j).toSet := by
  have aux {i j : ℕ} (hij : i < j) :
      Disjoint (dyadicStepCube i).toSet (dyadicStepCube j).toSet := by
    rw [Set.disjoint_left]; intro x hxi hxj; rw [dyadicStepCube_toSet, Set.mem_univ_pi] at hxi hxj
    exact absurd ((Set.mem_Ico.1 (hxi 0)).2.trans_le
      ((dyadicSplitPt_strictMono.monotone hij).trans (Set.mem_Ico.1 (hxj 0)).1)) (lt_irrefl _)
  exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim aux fun hji ↦ (aux hji).symm

/-- The indexing `j ↦ dyadicStepCube j` is injective. -/
theorem dyadicStepCube_injective : Function.Injective dyadicStepCube := fun i j h ↦ by
  have hs := congrArg HierCube.scale h; simp only [dyadicStepCube_scale] at hs; omega

private lemma parent_dyadicStepCube (j : ℕ) : (dyadicStepCube j).parent = dyadicTailCube j := by
  ext i; · simp
  simp only [HierCube.parent_coord, dyadicStepCube_coord, dyadicTailCube_coord]
  have := pow_succ' 2 j; have := Nat.one_le_pow j 2 two_pos; omega

private lemma parent_dyadicTailCube_succ (j : ℕ) :
    (dyadicTailCube (j + 1)).parent = dyadicTailCube j := by
  ext i; · simp
  simp only [HierCube.parent_coord, dyadicTailCube_coord]
  have := pow_succ' 2 j; have := Nat.one_le_pow j 2 two_pos; omega

private lemma dyadicTailCube_antitone : Antitone dyadicTailCube :=
  antitone_nat_of_succ_le fun j ↦
    parent_dyadicTailCube_succ j ▸ (dyadicTailCube (j + 1)).le_parent

private lemma dyadicStepCube_le_dyadicTailCube {j k : ℕ} (hjk : j ≤ k) :
    dyadicStepCube k ≤ dyadicTailCube j :=
  ((parent_dyadicStepCube k ▸ (dyadicStepCube k).le_parent) :
    dyadicStepCube k ≤ dyadicTailCube k).trans (dyadicTailCube_antitone hjk)

private lemma dyadicStepCube_le_unitCube (j : ℕ) : dyadicStepCube j ≤ unitCube 1 :=
  dyadicTailCube_zero ▸ dyadicStepCube_le_dyadicTailCube (Nat.zero_le j)

end DyadicStepGeometry

section ActivityAndMeasure

/-- Activity supported on `Set.range dyadicStepCube`, assigning `lam j` to `dyadicStepCube j` and
`0` to all other cubes. -/
def dyadicStepActivity (lam : ℕ → ℝ≥0) (B : HierCube 1) : ℝ≥0 :=
  if B = dyadicStepCube (-B.scale - 1).toNat then lam (-B.scale - 1).toNat else 0

/-- Definitional expansion of `dyadicStepActivity`. -/
theorem dyadicStepActivity_def (lam : ℕ → ℝ≥0) (B : HierCube 1) :
    dyadicStepActivity lam B =
      if B = dyadicStepCube (-B.scale - 1).toNat then lam (-B.scale - 1).toNat else 0 := by
  rw [dyadicStepActivity]

@[simp] theorem dyadicStepActivity_dyadicStepCube (lam : ℕ → ℝ≥0) (j : ℕ) :
    dyadicStepActivity lam (dyadicStepCube j) = lam j := by
  have hj : (-(dyadicStepCube j).scale - 1).toNat = j := by simp
  rw [dyadicStepActivity_def, hj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `dyadicStepActivity lam` vanishes on any cube outside `Set.range dyadicStepCube`. -/
@[simp] theorem dyadicStepActivity_of_notMem_range (lam : ℕ → ℝ≥0) {B : HierCube 1}
    (h : B ∉ Set.range dyadicStepCube) : dyadicStepActivity lam B = 0 :=
  (dyadicStepActivity_def lam B).trans <|
    ite_eq_right_iff.mpr fun hB ↦ absurd ⟨(-B.scale - 1).toNat, hB.symm⟩ h

/-- `dyadicStepActivity lam` vanishes on `B` when `B ≠ dyadicStepCube j` for all `j`. -/
theorem dyadicStepActivity_of_forall_ne (lam : ℕ → ℝ≥0) {B : HierCube 1}
    (h : ∀ j : ℕ, B ≠ dyadicStepCube j) : dyadicStepActivity lam B = 0 :=
  dyadicStepActivity_of_notMem_range lam fun ⟨j, hj⟩ ↦ h j hj.symm

/-- Inclusion probability profile assigning `lam j / (1 + lam j)` to `dyadicStepCube j` and `0`
elsewhere. -/
noncomputable def dyadicStepProb (lam : ℕ → ℝ≥0) (B : HierCube 1) : unitInterval :=
  if B = dyadicStepCube (-B.scale - 1).toNat then
    ⟨(lam (-B.scale - 1).toNat : ℝ) / (1 + (lam (-B.scale - 1).toNat : ℝ)),
      unitInterval.div_mem (NNReal.coe_nonneg _) (by positivity) (by linarith)⟩
  else 0

/-- Definitional expansion of `dyadicStepProb`. -/
theorem dyadicStepProb_def (lam : ℕ → ℝ≥0) (B : HierCube 1) :
    dyadicStepProb lam B = if B = dyadicStepCube (-B.scale - 1).toNat then
      ⟨(lam (-B.scale - 1).toNat : ℝ) / (1 + (lam (-B.scale - 1).toNat : ℝ)),
        unitInterval.div_mem (NNReal.coe_nonneg _) (by positivity) (by linarith)⟩
    else 0 := by rw [dyadicStepProb]

@[simp] theorem coe_dyadicStepProb_dyadicStepCube (lam : ℕ → ℝ≥0) (j : ℕ) :
    (dyadicStepProb lam (dyadicStepCube j) : ℝ) = (lam j : ℝ) / (1 + (lam j : ℝ)) := by
  have hj : (-(dyadicStepCube j).scale - 1).toNat = j := by simp
  rw [dyadicStepProb_def]; simp only [hj, ↓reduceIte]

@[simp] theorem dyadicStepProb_of_notMem_range (lam : ℕ → ℝ≥0) {B : HierCube 1}
    (h : B ∉ Set.range dyadicStepCube) : dyadicStepProb lam B = 0 :=
  (dyadicStepProb_def lam B).trans <|
    ite_eq_right_iff.mpr fun hB ↦ absurd ⟨(-B.scale - 1).toNat, hB.symm⟩ h

/-- `dyadicStepProb lam` vanishes on `B` when `B ≠ dyadicStepCube j` for all `j`. -/
theorem dyadicStepProb_of_forall_ne (lam : ℕ → ℝ≥0) {B : HierCube 1}
    (h : ∀ j : ℕ, B ≠ dyadicStepCube j) : dyadicStepProb lam B = 0 :=
  dyadicStepProb_of_notMem_range lam fun ⟨j, hj⟩ ↦ h j hj.symm

/-- Effective activity coincides identically with bare activity for `dyadicStepActivity`. -/
@[simp] theorem effActivity_dyadicStepActivity (lam : ℕ → ℝ≥0) (B : HierCube 1) :
    effActivity (dyadicStepActivity lam) B = dyadicStepActivity lam B := by
  by_cases hB : B ∈ Set.range dyadicStepCube
  · obtain ⟨j, rfl⟩ := hB
    have hch : ∀ C ∈ (dyadicStepCube j).children,
        partitionFn (dyadicStepActivity lam) C = 1 := fun C hC ↦
      partitionFn_eq_one_of_forall_eq_zero _ C fun A hAC ↦ by
        have hlt := lt_of_le_of_lt hAC ((HierCube.mem_children.1 hC) ▸ C.lt_parent)
        refine dyadicStepActivity_of_forall_ne lam fun k hAk ↦ ?_; subst hAk
        exact hlt.ne (by_contra fun hne ↦ not_disjoint_iff_comparable.2 (Or.inl hlt.le)
          (pairwise_disjoint_dyadicStepCube fun hkj ↦ hne (congrArg dyadicStepCube hkj)))
    rw [← ENNReal.coe_inj, coe_effActivity, Finset.prod_eq_one hch, div_one]
  · rw [effActivity_eq_zero_of_z_eq_zero (dyadicStepActivity_of_notMem_range lam hB),
      dyadicStepActivity_of_notMem_range lam hB]

/-- Top-down probability associated with `dyadicStepActivity lam` equals `dyadicStepProb lam`. -/
@[simp] theorem topDownProb_dyadicStepActivity (lam : ℕ → ℝ≥0) (B : HierCube 1) :
    topDownProb (dyadicStepActivity lam) B = dyadicStepProb lam B := by
  ext; by_cases hB : B ∈ Set.range dyadicStepCube
  · obtain ⟨j, rfl⟩ := hB; simp
  · simp [hB]

/-- The independent Bernoulli measure on `Set (HierCube 1)` with inclusion probabilities
`dyadicStepProb lam`. -/
noncomputable def dyadicStepMeasure (lam : ℕ → ℝ≥0) : Measure (Set (HierCube 1)) :=
  bernoulliHierMeasure (dyadicStepProb lam)

/-- Definitional expansion of `dyadicStepMeasure`. -/
theorem dyadicStepMeasure_def (lam : ℕ → ℝ≥0) :
    dyadicStepMeasure lam = bernoulliHierMeasure (dyadicStepProb lam) := by rw [dyadicStepMeasure]

/-- `dyadicStepMeasure lam` is a probability measure. -/
instance instIsProbabilityMeasureDyadicStepMeasure (lam : ℕ → ℝ≥0) :
    IsProbabilityMeasure (dyadicStepMeasure lam) := by
  rw [dyadicStepMeasure_def]; infer_instance

/-- Under `dyadicStepMeasure lam`, the single-block membership events `{ω | B ∈ ω}` are mutually
independent. -/
theorem iIndepSet_mem_dyadicStepMeasure (lam : ℕ → ℝ≥0) :
    iIndepSet (fun B : HierCube 1 ↦ {ω : Set (HierCube 1) | B ∈ ω}) (dyadicStepMeasure lam) := by
  refine (iIndepSet_iff_meas_biInter fun B ↦ measurableSet_mem B).2 fun S ↦ ?_
  rw [dyadicStepMeasure_def, show (⋂ B ∈ S, {ω : Set (HierCube 1) | B ∈ ω}) =
      {ω | (S : Set (HierCube 1)) ⊆ ω ∧ Disjoint ω (∅ : Set (HierCube 1))} by
      ext ω; simp [Set.subset_def],
    bernoulliHierMeasure_subset_finset_inter_disjoint _ S (disjoint_empty _),
    tprod_empty, mul_one]
  exact Finset.prod_congr rfl fun B _ ↦ (bernoulliHierMeasure_mem_singleton _ B).symm

/-- Single-block marginal of `dyadicStepMeasure lam` on `dyadicStepCube j`. -/
@[simp] theorem dyadicStepMeasure_mem_dyadicStepCube (lam : ℕ → ℝ≥0) (j : ℕ) :
    dyadicStepMeasure lam {ω | dyadicStepCube j ∈ ω} =
      (lam j : ℝ≥0∞) / (1 + (lam j : ℝ≥0∞)) := by
  rw [dyadicStepMeasure_def, bernoulliHierMeasure_mem_singleton, ← topDownProb_dyadicStepActivity,
    toNNReal_topDownProb, effActivity_dyadicStepActivity, dyadicStepActivity_dyadicStepCube,
    ENNReal.coe_div (by positivity), ENNReal.coe_add, ENNReal.coe_one]

/-- Single-block marginal of `dyadicStepMeasure lam` vanishes off `Set.range dyadicStepCube`. -/
theorem dyadicStepMeasure_mem_of_notMem_range (lam : ℕ → ℝ≥0) {B : HierCube 1}
    (h : B ∉ Set.range dyadicStepCube) : dyadicStepMeasure lam {ω | B ∈ ω} = 0 := by
  rw [dyadicStepMeasure_def, bernoulliHierMeasure_mem_singleton,
    dyadicStepProb_of_notMem_range _ h, toNNReal_zero, ENNReal.coe_zero]

private lemma dyadicStepMeasure_compl_subset_range_eq_zero (lam : ℕ → ℝ≥0) :
    dyadicStepMeasure lam {ω | ¬ω ⊆ Set.range dyadicStepCube} = 0 := by
  have hsub : {ω : Set (HierCube 1) | ¬ω ⊆ Set.range dyadicStepCube} ⊆
      ⋃ B ∈ (Set.range dyadicStepCube)ᶜ, {ω | B ∈ ω} := by
    intro ω hω
    obtain ⟨B, hBω, hBr⟩ := Set.not_subset.1 hω
    exact Set.mem_biUnion hBr hBω
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff (Set.to_countable _)]
  intro B hB
  exact dyadicStepMeasure_mem_of_notMem_range lam hB

/-- Because the step cubes are pairwise disjoint, `dyadicStepMeasure lam` coincides with
`hierMeasure (dyadicStepProb lam)`. -/
theorem dyadicStepMeasure_eq_hierMeasure (lam : ℕ → ℝ≥0) :
    dyadicStepMeasure lam = hierMeasure (dyadicStepProb lam) := by
  have hae : maxBlocks =ᶠ[ae (bernoulliHierMeasure (dyadicStepProb lam))] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := {ω | ¬ω ⊆ Set.range dyadicStepCube}) (fun ω hne hsub ↦ hne ?_)
      (dyadicStepMeasure_def lam ▸ dyadicStepMeasure_compl_subset_range_eq_zero lam)
    refine Subset.antisymm (maxBlocks_subset ω)
      fun B hBω ↦ mem_maxBlocks.2 ⟨hBω, fun C hCω hBC ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hsub hBω; obtain ⟨j, rfl⟩ := hsub hCω; by_contra hne'
    exact not_disjoint_iff_comparable.2 (Or.inl hBC)
      (pairwise_disjoint_dyadicStepCube fun hij ↦ hne' (congrArg dyadicStepCube hij.symm))
  rw [hierMeasure_def, dyadicStepMeasure_def, Measure.map_congr hae, Measure.map_id]

/-- For every `lam : ℕ → ℝ≥0`, `dyadicStepMeasure lam` is a GNZ Gibbs measure for
`dyadicStepActivity lam`. -/
theorem isGibbsMeasure_dyadicStepMeasure (lam : ℕ → ℝ≥0) :
    IsGibbsMeasure (dyadicStepActivity lam) (dyadicStepMeasure lam) := by
  classical
  rw [isGibbsMeasure_iff_gnz]; refine ⟨inferInstance, fun B A hA ↦ ?_⟩
  by_cases hB : B ∈ Set.range dyadicStepCube
  · obtain ⟨j, rfl⟩ := hB; set C₀ := dyadicStepCube j; let P := dyadicStepMeasure lam
    let μ₁ := (P.restrict {ω | C₀ ∈ ω}).map (· \ {C₀})
    let μ₂ := (lam j : ℝ≥0∞) • ((P.restrict {ω | Disjoint ω (intersectBlocks C₀)}).map (· \ {C₀}))
    have : IsFiniteMeasure μ₁ := ⟨by
      rw [Measure.map_apply (measurable_sdiff_singleton C₀) MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top P _)⟩
    have hμ : μ₁ = μ₂ := measure_ext_of_subset_finset fun ℬ ↦ by
      have hmℬ := (measurableSet_subset_finset ℬ).preimage (measurable_sdiff_singleton C₀)
      rw [Measure.map_apply (measurable_sdiff_singleton C₀) (measurableSet_subset_finset ℬ),
        Measure.restrict_apply hmℬ, smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_sdiff_singleton C₀) (measurableSet_subset_finset ℬ),
        Measure.restrict_apply hmℬ]
      by_cases hjℬ : C₀ ∈ ℬ
      · rw [show (fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' {S | (ℬ : Set _) ⊆ S} = ∅ by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]; exact fun h ↦ (h hjℬ).2 rfl]; simp
      · have hlhs : P ((fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' {S | (ℬ : Set _) ⊆ S} ∩
            {ω | C₀ ∈ ω}) = (toNNReal (dyadicStepProb lam C₀) : ℝ≥0∞) *
              ∏ C ∈ ℬ, (toNNReal (dyadicStepProb lam C) : ℝ≥0∞) := by
          rw [show (fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' {S | (ℬ : Set _) ⊆ S} ∩
                {ω | C₀ ∈ ω} = {ω | ((insert C₀ ℬ : Finset _) : Set _) ⊆ ω ∧
                  Disjoint ω (∅ : Set (HierCube 1))} by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
                Finset.coe_insert, Set.insert_subset_iff, disjoint_empty, and_true]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.trans Set.sdiff_subset⟩,
                fun ⟨h1, h2⟩ ↦ ⟨fun C hC ↦ ⟨h2 hC, fun heq ↦ hjℬ (heq ▸ hC)⟩, h1⟩⟩,
            show P = bernoulliHierMeasure (dyadicStepProb lam) from dyadicStepMeasure_def lam,
            bernoulliHierMeasure_subset_finset_inter_disjoint _ _ (disjoint_empty _),
            tprod_empty, mul_one, Finset.prod_insert hjℬ]
        have hcongr : P ((fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' {S | (ℬ : Set _) ⊆ S} ∩
            {ω | Disjoint ω (intersectBlocks C₀)}) =
            P {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω ({C₀} : Set (HierCube 1))} := by
          refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null
            (t := {ω | ¬ω ⊆ Set.range dyadicStepCube}) (fun ω hω hsub ↦ ?_)
            (dyadicStepMeasure_compl_subset_range_eq_zero lam)))
          have hiff : Disjoint ω (intersectBlocks C₀) ↔ C₀ ∉ ω :=
            ⟨fun hd hjω ↦ Set.disjoint_left.1 hd hjω (mem_intersectBlocks.2 fun hd0 ↦
              C₀.toSet_nonempty.ne_empty (disjoint_self.1 hd0)),
              fun hnj ↦ Set.disjoint_left.2 fun C hCω hCI ↦ by
                obtain ⟨k, rfl⟩ := hsub hCω
                exact mem_intersectBlocks.1 hCI
                  (pairwise_disjoint_dyadicStepCube fun hkj ↦ hnj (by subst hkj; exact hCω))⟩
          have heq : (ω ∈ (fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' {S | (ℬ : Set _) ⊆ S} ∩
              {ω | Disjoint ω (intersectBlocks C₀)}) ↔
              ((ℬ : Set _) ⊆ ω ∧ Disjoint ω ({C₀} : Set (HierCube 1))) := by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hiff,
              Set.disjoint_singleton_right]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans Set.sdiff_subset, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨fun C hC ↦ ⟨h1 hC, fun heq ↦ hjℬ (heq ▸ hC)⟩, h2⟩⟩
          rw [Set.mem_symmDiff] at hω; tauto
        rw [hlhs, hcongr, show P = bernoulliHierMeasure (dyadicStepProb lam) from
            dyadicStepMeasure_def lam,
          bernoulliHierMeasure_subset_finset_inter_disjoint _ ℬ
            (Set.disjoint_singleton_right.2 hjℬ),
          ← Finset.coe_singleton, Finset.tprod_subtype' ({C₀} : Finset _)
            (fun C ↦ (toNNReal (σ (dyadicStepProb lam C)) : ℝ≥0∞)), Finset.prod_singleton,
          ← topDownProb_dyadicStepActivity, toNNReal_topDownProb, toNNReal_symm_topDownProb,
          effActivity_dyadicStepActivity, show C₀ = dyadicStepCube j from rfl,
          dyadicStepActivity_dyadicStepCube, ENNReal.coe_div (by positivity),
          ENNReal.coe_inv (by positivity), ENNReal.coe_add, ENNReal.coe_one, div_eq_mul_inv]
        ring
    have hev := congrArg (fun ν : Measure (Set (HierCube 1)) ↦ ν A) hμ
    have hmA := hA.preimage (measurable_sdiff_singleton C₀)
    dsimp only [μ₁, μ₂, P] at hev
    rw [Measure.map_apply (measurable_sdiff_singleton C₀) hA, Measure.restrict_apply hmA,
      smul_apply, smul_eq_mul, Measure.map_apply (measurable_sdiff_singleton C₀) hA,
      Measure.restrict_apply hmA,
      show (fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' A ∩ {ω | C₀ ∈ ω} =
        {ω | C₀ ∈ ω ∧ ω \ {C₀} ∈ A} by ext; simp [and_comm],
      show (fun S : Set (HierCube 1) ↦ S \ {C₀}) ⁻¹' A ∩ {ω | Disjoint ω (intersectBlocks C₀)} =
        {ω | Disjoint ω (intersectBlocks C₀) ∧ ω \ {C₀} ∈ A} by ext; simp [and_comm]] at hev
    simpa only [C₀, dyadicStepActivity_dyadicStepCube] using hev
  · rw [dyadicStepActivity_of_notMem_range lam hB, ENNReal.coe_zero, zero_mul]
    exact measure_mono_null (t := {ω | B ∈ ω}) (fun _ h ↦ h.1)
      (dyadicStepMeasure_mem_of_notMem_range lam hB)

/-- For every sequence `lam : ℕ → ℝ≥0`, the set of Gibbs measures for `dyadicStepActivity lam` is
nonempty. -/
theorem gibbsMeasures_dyadicStepActivity_nonempty (lam : ℕ → ℝ≥0) :
    (gibbsMeasures (dyadicStepActivity lam)).Nonempty :=
  ⟨dyadicStepMeasure lam, mem_gibbsMeasures.2 (isGibbsMeasure_dyadicStepMeasure lam)⟩

end ActivityAndMeasure

section InfinitePartitionFunctionAndNonUniqueness

/-- The unit-cube partition function of `dyadicStepActivity lam` equals `∏' j, (1 + lam j)`. -/
theorem partitionFn_dyadicStepActivity_unitCube (lam : ℕ → ℝ≥0) :
    partitionFn (dyadicStepActivity lam) (unitCube 1) = ∏' j : ℕ, (1 + (lam j : ℝ≥0∞)) := by
  classical
  let z := dyadicStepActivity lam; let f : HierCube 1 → ℝ≥0∞ := fun B ↦ 1 + (z B : ℝ≥0∞)
  refine le_antisymm ?_ ?_
  · refine (partitionFn_le_tprod_one_add z (unitCube 1)).trans_eq ?_
    let S : Set (blocksBelow (unitCube 1)) := {B | B.1 ∈ Set.range dyadicStepCube}
    rw [← ennreal_tprod_mul_tprod_compl_of_one_le
      (f := fun B : blocksBelow (unitCube 1) ↦ f B.1) (fun _ ↦ le_self_add) S,
      show (fun B : ↑Sᶜ ↦ f B.1.1) = fun _ ↦ 1 from funext fun B ↦ by
        dsimp [f, z]; rw [dyadicStepActivity_of_notMem_range lam B.2, ENNReal.coe_zero, add_zero],
      tprod_one, mul_one]
    let g : ℕ → S := fun j ↦
      ⟨⟨dyadicStepCube j, mem_blocksBelow.2 (dyadicStepCube_le_unitCube j)⟩, j, rfl⟩
    let e : ℕ ≃ S := Equiv.ofBijective g
      ⟨fun _ _ h ↦ dyadicStepCube_injective (congrArg (fun x : S ↦ x.1.1) h),
        fun x ↦ ⟨x.2.choose, Subtype.ext (Subtype.ext x.2.choose_spec)⟩⟩
    rw [← e.tprod_eq]; exact tprod_congr fun j ↦ by
      change 1 + (dyadicStepActivity lam (g j).1.1 : ℝ≥0∞) = 1 + (lam j : ℝ≥0∞); simp [g]
  · rw [ennreal_tprod_eq_iSup_prod fun j : ℕ ↦ (le_self_add : (1 : ℝ≥0∞) ≤ 1 + (lam j : ℝ≥0∞))]
    refine iSup_le fun F ↦ ?_; rw [Finset.prod_one_add]
    let Cfg := {ℬ : Finset (HierCube 1) //
      (ℬ : Set (HierCube 1)) ⊆ blocksBelow (unitCube 1) ∧ IsNonOverlap (ℬ : Set (HierCube 1))}
    let emb : Finset ℕ → Cfg := fun s ↦ ⟨s.image dyadicStepCube, fun B hB ↦ by
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hB) with ⟨j, _, rfl⟩
      exact mem_blocksBelow.2 (dyadicStepCube_le_unitCube j),
      isNonOverlap_iff.2 fun B₁ h₁ B₂ h₂ hne ↦ by
        rcases Finset.mem_image.1 (Finset.mem_coe.1 h₁) with ⟨i, _, rfl⟩
        rcases Finset.mem_image.1 (Finset.mem_coe.1 h₂) with ⟨j, _, rfl⟩
        exact pairwise_disjoint_dyadicStepCube fun hij ↦ hne (congrArg dyadicStepCube hij)⟩
    have hemb : Function.Injective emb := fun _ _ h ↦
      Finset.image_injective dyadicStepCube_injective (congrArg Subtype.val h)
    calc ∑ s ∈ F.powerset, ∏ j ∈ s, (lam j : ℝ≥0∞)
        = ∑ s ∈ F.powerset, ∏ B ∈ (emb s).1, (z B : ℝ≥0∞) := Finset.sum_congr rfl fun s _ ↦ by
          dsimp [emb, z]; rw [Finset.prod_image fun _ _ _ _ h ↦ dyadicStepCube_injective h]; simp
      _ = ∑ c ∈ F.powerset.image emb, ∏ B ∈ c.1, (z B : ℝ≥0∞) :=
          (Finset.sum_image (f := fun c : Cfg ↦ ∏ B ∈ c.1, (z B : ℝ≥0∞))
            fun _ _ _ _ h ↦ hemb h).symm
      _ ≤ partitionFn z (unitCube 1) := by rw [partitionFn_def]; exact sum_le_tsum _

/-- The unit-cube partition function `Ξ_{[0,1)}(z)` is infinite iff `lam` is not summable. -/
theorem partitionFn_dyadicStepActivity_unitCube_eq_top_iff (lam : ℕ → ℝ≥0) :
    partitionFn (dyadicStepActivity lam) (unitCube 1) = ⊤ ↔ ¬Summable lam := by
  rw [partitionFn_dyadicStepActivity_unitCube, ← not_lt_top_iff,
    ennreal_tprod_one_add_coe_lt_top_iff_summable]

/-- The cubes with infinite partition function when `lam` is not summable:
`{[s_j, 1) | j ∈ ℕ} ∪ {[0, 2^j) | j ≥ 1}`. -/
def dyadicInfPFCubes : Set (HierCube 1) :=
  Set.range dyadicTailCube ∪ {B | ∃ j : ℕ, 1 ≤ j ∧ B = originCube 1 (j : ℤ)}

/-- Definitional expansion of `dyadicInfPFCubes`. -/
theorem dyadicInfPFCubes_def :
    dyadicInfPFCubes =
      Set.range dyadicTailCube ∪ {B | ∃ j : ℕ, 1 ≤ j ∧ B = originCube 1 (j : ℤ)} := by
  rw [dyadicInfPFCubes]

@[simp] theorem mem_dyadicInfPFCubes {B : HierCube 1} :
    B ∈ dyadicInfPFCubes ↔
      B ∈ Set.range dyadicTailCube ∨ ∃ j : ℕ, 1 ≤ j ∧ B = originCube 1 (j : ℤ) := Iff.rfl

private lemma mem_dyadicInfPFCubes_iff_exists_tailCube_le {B : HierCube 1} :
    B ∈ dyadicInfPFCubes ↔ ∃ j : ℕ, dyadicTailCube j ≤ B := by
  refine ⟨?_, ?_⟩
  · rintro (⟨j, rfl⟩ | ⟨j, _, rfl⟩); · exact ⟨j, le_rfl⟩
    exact ⟨0, by rw [dyadicTailCube_zero, le_iff_scale_div]; simp⟩
  · rintro ⟨j, hj⟩; rw [le_iff_scale_div] at hj; obtain ⟨hs, hcoord⟩ := hj
    simp only [dyadicTailCube_scale] at hs
    rcases le_or_gt 1 B.scale with hbs | hbs
    · refine Or.inr ⟨B.scale.toNat, by omega, ?_⟩
      ext i; · simp only [originCube_scale]; omega
      have hc := hcoord i
      simp only [dyadicTailCube_coord, dyadicTailCube_scale, originCube_coord] at hc ⊢
      rw [← hc, show B.scale - -(j : ℤ) = B.scale + (j : ℤ) by ring]
      exact Nat.div_eq_of_lt <| lt_of_lt_of_le
        (Nat.sub_lt (Nat.one_le_pow j 2 two_pos) Nat.one_pos)
        (Nat.pow_le_pow_right two_pos (by omega : j ≤ (B.scale + (j : ℤ)).toNat))
    · have hkj : (-B.scale).toNat ≤ j := by omega
      refine Or.inl ⟨(-B.scale).toNat, ?_⟩
      ext i; · simp only [dyadicTailCube_scale]; omega
      have hc := hcoord i
      simp only [dyadicTailCube_coord, dyadicTailCube_scale] at hc ⊢
      rw [← hc, show (B.scale - -(j : ℤ)).toNat = j - (-B.scale).toNat by omega]
      set a := 2 ^ (-B.scale).toNat; set b := 2 ^ (j - (-B.scale).toNat)
      have ha : 1 ≤ a := Nat.one_le_pow _ 2 two_pos
      have hb : 1 ≤ b := Nat.one_le_pow _ 2 two_pos
      have hsplit : a * b - 1 = (b - 1) + (a - 1) * b := by
        have := add_one_mul (a - 1) b; rw [Nat.sub_add_cancel ha] at this; omega
      rw [show 2 ^ j = a * b by rw [← pow_add, Nat.add_sub_of_le hkj], hsplit,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

private lemma dyadicStepCube_notMem_dyadicInfPFCubes (k : ℕ) :
    dyadicStepCube k ∉ dyadicInfPFCubes := by
  rw [mem_dyadicInfPFCubes_iff_exists_tailCube_le]; rintro ⟨j, hj⟩
  have hjk : k + 1 ≤ j := by
    have hs := scale_le_of_le hj
    simp only [dyadicTailCube_scale, dyadicStepCube_scale] at hs; omega
  obtain ⟨x, hx⟩ := (dyadicTailCube j).toSet_nonempty
  have hx1 : x ∈ (dyadicStepCube k).toSet := le_iff_toSet_subset.1 hj hx
  have hx2 : x ∈ (dyadicTailCube (k + 1)).toSet :=
    le_iff_toSet_subset.1 (dyadicTailCube_antitone hjk) hx
  rw [dyadicStepCube_toSet, Set.mem_univ_pi] at hx1
  rw [dyadicTailCube_toSet, Set.mem_univ_pi] at hx2
  exact absurd ((Set.mem_Ico.1 (hx1 0)).2.trans_le (Set.mem_Ico.1 (hx2 0)).1) (lt_irrefl _)

private lemma summable_nat_add_nnreal_iff (lam : ℕ → ℝ≥0) (j : ℕ) :
    Summable (fun n ↦ lam (n + j)) ↔ Summable lam := by
  rw [← NNReal.summable_coe, ← NNReal.summable_coe]
  exact summable_nat_add_iff (f := fun n ↦ (lam n : ℝ)) j

/-- When `lam` is not summable, `partitionFn (dyadicStepActivity lam) B = ⊤` holds if and only if
`B ∈ dyadicInfPFCubes`. -/
theorem partitionFn_dyadicStepActivity_eq_top_iff (lam : ℕ → ℝ≥0) (hdiv : ¬Summable lam)
    (B : HierCube 1) :
    partitionFn (dyadicStepActivity lam) B = ⊤ ↔ B ∈ dyadicInfPFCubes := by
  classical
  rw [← not_ne_iff, partitionFn_ne_top_iff_summable]
  refine ⟨fun hns ↦ by_contra fun hB ↦ hns ?_, fun hB hsum ↦ ?_⟩
  · refine summable_of_ne_finset_zero (s := {⟨B, mem_blocksBelow.2 le_rfl⟩}) fun C hC ↦
      dyadicStepActivity_of_forall_ne lam fun k hCk ↦ ?_
    rcases lt_or_eq_of_le (hCk ▸ mem_blocksBelow.1 C.2) with hlt | heq
    · exact hB (mem_dyadicInfPFCubes_iff_exists_tailCube_le.2
        ⟨k, parent_dyadicStepCube k ▸ HierCube.parent_le_of_lt hlt⟩)
    · exact hC (Finset.mem_singleton.2 (Subtype.ext (hCk.trans heq)))
  · obtain ⟨j, hj⟩ := mem_dyadicInfPFCubes_iff_exists_tailCube_le.1 hB
    let emb : ℕ → blocksBelow B := fun n ↦ ⟨dyadicStepCube (n + j), mem_blocksBelow.2
      ((dyadicStepCube_le_dyadicTailCube (Nat.le_add_left j n)).trans hj)⟩
    have hinj : Function.Injective emb := fun _ _ h ↦
      Nat.add_right_cancel (dyadicStepCube_injective (congrArg Subtype.val h))
    refine hdiv ((summable_nat_add_nnreal_iff lam j).1 (NNReal.summable_coe.1 ?_))
    simpa only [Function.comp_def, emb, dyadicStepActivity_dyadicStepCube] using
      (NNReal.summable_coe.2 hsum).comp_injective hinj

/-- When `lam` is not summable, modifying `dyadicStepActivity lam` arbitrarily on
`dyadicInfPFCubes` yields another activity for which `dyadicStepMeasure lam` is still a Gibbs
measure. -/
theorem isGibbsMeasure_dyadicStepMeasure_of_eq_off_infPFCubes {lam : ℕ → ℝ≥0}
    (hdiv : ¬Summable lam) {z' : HierCube 1 → ℝ≥0}
    (hz' : ∀ B ∉ dyadicInfPFCubes, z' B = dyadicStepActivity lam B) :
    IsGibbsMeasure z' (dyadicStepMeasure lam) := by
  have hbase := (isGibbsMeasure_iff_gnz.1 (isGibbsMeasure_dyadicStepMeasure lam)).2
  rw [isGibbsMeasure_iff_gnz]; refine ⟨inferInstance, fun B A hA ↦ ?_⟩
  by_cases hB : B ∈ dyadicInfPFCubes
  · have hBn : B ∉ Set.range dyadicStepCube := fun ⟨k, hk⟩ ↦
      dyadicStepCube_notMem_dyadicInfPFCubes k (hk ▸ hB)
    have hlhs : dyadicStepMeasure lam {ω | B ∈ ω ∧ ω \ {B} ∈ A} = 0 :=
      measure_mono_null (t := {ω | B ∈ ω}) (fun _ h ↦ h.1)
        (dyadicStepMeasure_mem_of_notMem_range lam hBn)
    obtain ⟨j, hj⟩ := mem_dyadicInfPFCubes_iff_exists_tailCube_le.1 hB
    let g : ℕ → HierCube 1 := fun n ↦ dyadicStepCube (n + j)
    have hT_sub : Set.range g ⊆ intersectBlocks B := by
      rintro _ ⟨n, rfl⟩; exact mem_intersectBlocks.2 (not_disjoint_iff_comparable.2
        (Or.inl ((dyadicStepCube_le_dyadicTailCube (Nat.le_add_left j n)).trans hj)))
    have hdisj0 : dyadicStepMeasure lam {ω | Disjoint ω (intersectBlocks B)} = 0 := by
      refine measure_mono_null (t := {ω | Disjoint ω (Set.range g)})
        (fun _ hd ↦ hd.mono_right hT_sub) ?_
      rw [dyadicStepMeasure_def, bernoulliHierMeasure_disjoint]
      let e : ℕ ≃ Set.range g := Equiv.ofBijective (fun n ↦ ⟨g n, n, rfl⟩)
        ⟨fun _ _ h ↦ Nat.add_right_cancel (dyadicStepCube_injective (congrArg Subtype.val h)),
          fun x ↦ ⟨x.2.choose, Subtype.ext x.2.choose_spec⟩⟩
      rw [← e.tprod_eq, show (fun n : ℕ ↦ (toNNReal (σ (dyadicStepProb lam (e n).1)) : ℝ≥0∞)) =
          fun n ↦ (1 + (lam (n + j) : ℝ≥0∞))⁻¹ from funext fun n ↦ by
        change (toNNReal (σ (dyadicStepProb lam (g n))) : ℝ≥0∞) = (1 + (lam (n + j) : ℝ≥0∞))⁻¹
        simp only [g, ← topDownProb_dyadicStepActivity, coe_toNNReal_symm_topDownProb,
          effActivity_dyadicStepActivity, dyadicStepActivity_dyadicStepCube],
        ← ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add,
        not_lt_top_iff.1 (mt (ennreal_tprod_one_add_coe_lt_top_iff_summable _).1
          fun hs ↦ hdiv ((summable_nat_add_nnreal_iff lam j).1 hs)), ENNReal.inv_top]
    have hrhs : dyadicStepMeasure lam {ω | Disjoint ω (intersectBlocks B) ∧ ω \ {B} ∈ A} = 0 :=
      measure_mono_null (t := {ω | Disjoint ω (intersectBlocks B)}) (fun _ h ↦ h.1) hdisj0
    rw [hlhs, hrhs, mul_zero]
  · rw [hz' B hB]; exact hbase B hA

/-- Explicit witness of non-uniqueness of the activity determining a Gibbs measure when the unit
cube has infinite partition function (`lam = fun _ ↦ 1`). -/
theorem exists_ne_activity_mem_gibbsMeasures_inter :
    ∃ z₁ z₂ : HierCube 1 → ℝ≥0, z₁ ≠ z₂ ∧
      partitionFn z₁ (unitCube 1) = ⊤ ∧ partitionFn z₂ (unitCube 1) = ⊤ ∧
      dyadicStepMeasure (fun _ ↦ 1) ∈ gibbsMeasures z₁ ∩ gibbsMeasures z₂ := by
  classical
  let lam : ℕ → ℝ≥0 := fun _ ↦ 1
  have hdiv : ¬Summable lam := fun hs ↦
    absurd (NNReal.summable_coe.2 hs).tendsto_atTop_zero (by simp [lam])
  let z₁ : HierCube 1 → ℝ≥0 := dyadicStepActivity lam
  let z₂ : HierCube 1 → ℝ≥0 := Function.update z₁ (unitCube 1) 1
  have hu_mem : unitCube 1 ∈ dyadicInfPFCubes := Or.inl ⟨0, dyadicTailCube_zero⟩
  have hu_not : unitCube 1 ∉ Set.range dyadicStepCube := fun ⟨k, hk⟩ ↦
    dyadicStepCube_notMem_dyadicInfPFCubes k (hk ▸ hu_mem)
  have hne : z₁ ≠ z₂ := fun h ↦ by
    have hev := congrFun h (unitCube 1)
    simp [z₂, z₁, dyadicStepActivity_of_notMem_range lam hu_not] at hev
  have hz₁_top : partitionFn z₁ (unitCube 1) = ⊤ :=
    (partitionFn_dyadicStepActivity_eq_top_iff lam hdiv (unitCube 1)).2 hu_mem
  have hz₂_top : partitionFn z₂ (unitCube 1) = ⊤ := top_le_iff.1 <| hz₁_top ▸
    partitionFn_mono_activity (unitCube 1) fun B _ ↦ by
      by_cases hB : B = unitCube 1
      · subst hB; simp [z₂, z₁, dyadicStepActivity_of_notMem_range lam hu_not]
      · simp [z₂, hB]
  refine ⟨z₁, z₂, hne, hz₁_top, hz₂_top,
    ⟨mem_gibbsMeasures.2 (isGibbsMeasure_dyadicStepMeasure lam),
      mem_gibbsMeasures.2 (isGibbsMeasure_dyadicStepMeasure_of_eq_off_infPFCubes hdiv
        fun B hB ↦ Function.update_of_ne (fun h ↦ by subst h; exact hB hu_mem) 1 z₁)⟩⟩

end InfinitePartitionFunctionAndNonUniqueness

end Papers.arxiv_2406_06249

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2405_18341.PartitionRefinement

/-!
# Step Functions, Bracketing Sets, Best-Fit Steps, and Riemann Step Functions

This module formalizes step functions on partitions and on `[a, b]`, algebraic and lattice closure,
piecewise gluing, upper and lower bracketing step-function sets, best-fit step functions,
tagged-partition Riemann step functions, and the Dirichlet function for David Cruz-Uribe, OFS and
Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.IsStepOnPartition`, `Papers.arxiv_2405_18341.IsStepFun`,
  `Papers.arxiv_2405_18341.glueStepFun`: step functions and algebraic/lattice/gluing API.
* `Papers.arxiv_2405_18341.upperStepSet`, `Papers.arxiv_2405_18341.lowerStepSet`,
  `Papers.arxiv_2405_18341.IsStepBracket`: upper and lower bracketing step functions.
* `Papers.arxiv_2405_18341.bestFitUpper`, `Papers.arxiv_2405_18341.bestFitLower`: best-fit
  upper and lower step functions and refinement monotonicity.
* `Papers.arxiv_2405_18341.IsRiemannStep`, `Papers.arxiv_2405_18341.riemannStepSet`,
  `Papers.arxiv_2405_18341.IntervalPartition.riemannStep`: tagged-partition Riemann step
  functions.
* `Papers.arxiv_2405_18341.dirichletFun`: indicator function of `ℚ` in `ℝ`.

## Source correspondence

* Section 2, Definition 2.4: `IsStepOnPartition`, `IsStepFun`.
* Section 2, Definition 2.7: `upperStepSet`, `lowerStepSet`,
  `IsStepBracket`.
* Section 4, Definition 4.6:
  `bestFitUpper`, `bestFitLower`, `bestFit_bracket_chain`.
* Section 7, Corollary 7.9: `dirichletFun`.
* Section 9, Definition 9.6: `IsRiemannStep`, `riemannStepSet`,
  `IntervalPartition.riemannStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

section StepFunctions

variable {a b : ℝ}

/-- `f` is a step function with respect to partition `P` if `f` is constant on each open cell
`P.openCell i` (equivalently equal to `P.cellVal f i`). -/
def IsStepOnPartition (P : IntervalPartition a b) (f : ℝ → ℝ) : Prop :=
  ∀ i : Fin P.n, ∀ x ∈ P.openCell i, f x = P.cellVal f i

theorem isStepOnPartition_def (P : IntervalPartition a b) (f : ℝ → ℝ) :
    IsStepOnPartition P f = (∀ i : Fin P.n, ∀ x ∈ P.openCell i, f x = P.cellVal f i) := rfl

/-- `IsStepOnPartition P f` holds iff `f` is constant on each open cell `P.openCell i`. -/
theorem isStepOnPartition_iff_exists_const {P : IntervalPartition a b} {f : ℝ → ℝ} :
    IsStepOnPartition P f ↔ ∀ i : Fin P.n, ∃ c : ℝ, ∀ x ∈ P.openCell i, f x = c := by
  refine ⟨fun hf i ↦ ⟨P.cellVal f i, hf i⟩, fun h i x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := h i
  rw [hc x hx, IntervalPartition.cellVal_apply, hc (P.cellMid i) (P.cellMid_mem_openCell i)]

/-- `P.mkStep ptVal cellConst` is a step function on `P`. -/
theorem IntervalPartition.isStepOnPartition_mkStep (P : IntervalPartition a b)
    (ptVal : Fin (P.n + 1) → ℝ) (cellConst : Fin P.n → ℝ) :
    IsStepOnPartition P (P.mkStep ptVal cellConst) := fun _ _ hx ↦ by
  rw [P.mkStep_of_mem_openCell ptVal cellConst hx, P.cellVal_mkStep]

/-- If `f` is a step function on `P` and `Q` refines `P`, then `f` is a step function on `Q`. -/
theorem IsStepOnPartition.mono_refinement {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (hQP : Q.IsRefinement P) (hf : IsStepOnPartition P f) : IsStepOnPartition Q f := fun j x hx ↦ by
  obtain ⟨i, hi⟩ := hQP.exists_openCell_superset j
  exact (hf i x (hi hx)).trans (hf i (Q.cellMid j) (hi (Q.cellMid_mem_openCell j))).symm

/-- Constant functions are step functions on every partition. -/
theorem isStepOnPartition_const (P : IntervalPartition a b) (c : ℝ) :
    IsStepOnPartition P (fun _ ↦ c) := fun _ _ _ ↦ rfl
/-- Step functions on `P` are closed under addition. -/
theorem IsStepOnPartition.add {P : IntervalPartition a b} {f g : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (hg : IsStepOnPartition P g) :
    IsStepOnPartition P (f + g) := fun i x hx ↦ by simp [Pi.add_apply, hf i x hx, hg i x hx]
/-- Step functions on `P` are closed under negation. -/
theorem IsStepOnPartition.neg {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) : IsStepOnPartition P (-f) := fun i x hx ↦ by
  simp [Pi.neg_apply, hf i x hx]
/-- Step functions on `P` are closed under subtraction. -/
theorem IsStepOnPartition.sub {P : IntervalPartition a b} {f g : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (hg : IsStepOnPartition P g) :
    IsStepOnPartition P (f - g) := fun i x hx ↦ by simp [Pi.sub_apply, hf i x hx, hg i x hx]
/-- Step functions on `P` are closed under scalar multiplication. -/
theorem IsStepOnPartition.smul {P : IntervalPartition a b} {f : ℝ → ℝ} (c : ℝ)
    (hf : IsStepOnPartition P f) : IsStepOnPartition P (c • f) := fun i x hx ↦ by
  simp [Pi.smul_apply, hf i x hx]
/-- Step functions on `P` are closed under pointwise constant multiplication. -/
theorem IsStepOnPartition.const_mul {P : IntervalPartition a b} {f : ℝ → ℝ} (c : ℝ)
    (hf : IsStepOnPartition P f) : IsStepOnPartition P (fun x ↦ c * f x) := hf.smul c
/-- Step functions on `P` are closed under pointwise maximum. -/
theorem IsStepOnPartition.max {P : IntervalPartition a b} {f g : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (hg : IsStepOnPartition P g) :
    IsStepOnPartition P (fun x ↦ max (f x) (g x)) := fun i x hx ↦ by simp [hf i x hx, hg i x hx]
/-- Step functions on `P` are closed under pointwise minimum. -/
theorem IsStepOnPartition.min {P : IntervalPartition a b} {f g : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (hg : IsStepOnPartition P g) :
    IsStepOnPartition P (fun x ↦ min (f x) (g x)) := fun i x hx ↦ by simp [hf i x hx, hg i x hx]
/-- Step functions on `P` are closed under pointwise absolute value. -/
theorem IsStepOnPartition.abs {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) : IsStepOnPartition P (fun x ↦ |f x|) := fun i x hx ↦ by
  simp [hf i x hx]
/-- `IsStepOnPartition P` depends only on the values of `f` on `[a, b]`. -/
theorem IsStepOnPartition.congr {P : IntervalPartition a b} {f g : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (hfg : Set.EqOn f g (Set.Icc a b)) :
    IsStepOnPartition P g := fun i x hx ↦ by
  have hxIcc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo i hx)
  have hmIcc := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo i (P.cellMid_mem_openCell i))
  rw [← hfg hxIcc, IntervalPartition.cellVal_apply, ← hfg hmIcc]; exact hf i x hx
/-- Restricting `P` to `[a, m]` at `m ∈ P.pointSet` preserves `IsStepOnPartition`. -/
theorem IsStepOnPartition.restrictLeft {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) {m : ℝ} (hm : m ∈ Set.Ioo a b) (hmP : m ∈ P.pointSet) :
    IsStepOnPartition (P.restrictLeft hm hmP) f := by
  suffices ∀ (R : IntervalPartition a b),
      R = (P.restrictLeft hm hmP).append (P.restrictRight hm hmP) →
      IsStepOnPartition R f → IsStepOnPartition (P.restrictLeft hm hmP) f from
    this P (P.append_restrictLeft_restrictRight hm hmP).symm hf
  rintro _ rfl hR; exact isStepOnPartition_iff_exists_const.mpr fun i ↦
    ⟨_, fun x hx ↦ hR (Fin.castAdd _ i) x
      ((IntervalPartition.openCell_append_castAdd _ _ i).symm ▸ hx)⟩
/-- Restricting `P` to `[m, b]` at `m ∈ P.pointSet` preserves `IsStepOnPartition`. -/
theorem IsStepOnPartition.restrictRight {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) {m : ℝ} (hm : m ∈ Set.Ioo a b) (hmP : m ∈ P.pointSet) :
    IsStepOnPartition (P.restrictRight hm hmP) f := by
  suffices ∀ (R : IntervalPartition a b),
      R = (P.restrictLeft hm hmP).append (P.restrictRight hm hmP) →
      IsStepOnPartition R f → IsStepOnPartition (P.restrictRight hm hmP) f from
    this P (P.append_restrictLeft_restrictRight hm hmP).symm hf
  rintro _ rfl hR; exact isStepOnPartition_iff_exists_const.mpr fun j ↦
    ⟨_, fun x hx ↦ hR (Fin.natAdd _ j) x
      ((IntervalPartition.openCell_append_natAdd _ _ j).symm ▸ hx)⟩

/-- Any function that is a step function on a partition `P` of `[a, b]` is bounded on `[a, b]`. -/
theorem IsStepOnPartition.isBounded_image {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) : Bornology.IsBounded (f '' Set.Icc a b) := by
  let V : Finset ℝ := P.pointSet.image f ∪ Finset.univ.image (P.cellVal f)
  refine V.finite_toSet.isBounded.subset fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ ?_
  rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
  · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem f hxP))
  · rw [hf j x hj]
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- A function `f` is a step function on `[a, b]` (`f ∈ S[a, b]`) if it is bounded on `[a, b]` and
constant on the open cells of some partition `P` of `[a, b]`. -/
def IsStepFun (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  Bornology.IsBounded (f '' Set.Icc a b) ∧ ∃ P : IntervalPartition a b, IsStepOnPartition P f
theorem isStepFun_def (a b : ℝ) (f : ℝ → ℝ) :
    IsStepFun a b f = (Bornology.IsBounded (f '' Set.Icc a b) ∧
      ∃ P : IntervalPartition a b, IsStepOnPartition P f) := rfl
/-- `IsStepFun a b f` holds iff `f` is a step function on some partition of `[a, b]`. -/
theorem isStepFun_iff_exists_partition {f : ℝ → ℝ} :
    IsStepFun a b f ↔ ∃ P : IntervalPartition a b, IsStepOnPartition P f :=
  ⟨And.right, fun ⟨P, hf⟩ ↦ ⟨hf.isBounded_image, P, hf⟩⟩
/-- Any two step functions on `[a, b]` admit a common partition on which both are step functions. -/
theorem IsStepFun.exists_common_partition {f g : ℝ → ℝ} (hf : IsStepFun a b f)
    (hg : IsStepFun a b g) :
    ∃ P : IntervalPartition a b, IsStepOnPartition P f ∧ IsStepOnPartition P g := by
  obtain ⟨_, Pf, hPf⟩ := hf; obtain ⟨_, Pg, hPg⟩ := hg
  have hcomm := Pf.isCommonRefinement_commonRefinement Pg
  exact ⟨Pf.commonRefinement Pg, hPf.mono_refinement hcomm.1, hPg.mono_refinement hcomm.2⟩
/-- Every constant function is a step function on `[a, b]` when `a < b`. -/
theorem isStepFun_const (hab : a < b) (c : ℝ) : IsStepFun a b (fun _ ↦ c) :=
  isStepFun_iff_exists_partition.mpr ⟨IntervalPartition.trivial hab, isStepOnPartition_const _ c⟩
/-- Step functions on `[a, b]` are closed under addition. -/
theorem IsStepFun.add {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g) :
    IsStepFun a b (f + g) :=
  let ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  isStepFun_iff_exists_partition.mpr ⟨P, hPf.add hPg⟩
/-- Step functions on `[a, b]` are closed under negation. -/
theorem IsStepFun.neg {f : ℝ → ℝ} (hf : IsStepFun a b f) : IsStepFun a b (-f) :=
  let ⟨_, P, hPf⟩ := hf; isStepFun_iff_exists_partition.mpr ⟨P, hPf.neg⟩
/-- Step functions on `[a, b]` are closed under subtraction. -/
theorem IsStepFun.sub {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g) :
    IsStepFun a b (f - g) :=
  let ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  isStepFun_iff_exists_partition.mpr ⟨P, hPf.sub hPg⟩
/-- Step functions on `[a, b]` are closed under scalar multiplication. -/
theorem IsStepFun.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsStepFun a b f) : IsStepFun a b (c • f) :=
  let ⟨_, P, hPf⟩ := hf; isStepFun_iff_exists_partition.mpr ⟨P, hPf.smul c⟩
/-- Step functions on `[a, b]` are closed under pointwise constant multiplication. -/
theorem IsStepFun.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : IsStepFun a b f) :
    IsStepFun a b (fun x ↦ c * f x) := hf.smul c
/-- Step functions on `[a, b]` are closed under pointwise maximum. -/
theorem IsStepFun.max {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g) :
    IsStepFun a b (fun x ↦ max (f x) (g x)) :=
  let ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  isStepFun_iff_exists_partition.mpr ⟨P, hPf.max hPg⟩
/-- Step functions on `[a, b]` are closed under pointwise minimum. -/
theorem IsStepFun.min {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g) :
    IsStepFun a b (fun x ↦ min (f x) (g x)) :=
  let ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  isStepFun_iff_exists_partition.mpr ⟨P, hPf.min hPg⟩
/-- Step functions on `[a, b]` are closed under pointwise absolute value. -/
theorem IsStepFun.abs {f : ℝ → ℝ} (hf : IsStepFun a b f) : IsStepFun a b (fun x ↦ |f x|) :=
  let ⟨_, P, hPf⟩ := hf; isStepFun_iff_exists_partition.mpr ⟨P, hPf.abs⟩
/-- `IsStepFun a b` depends only on the values of `f` on `[a, b]`. -/
theorem IsStepFun.congr {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hfg : Set.EqOn f g (Set.Icc a b)) :
    IsStepFun a b g :=
  let ⟨_, P, hPf⟩ := hf; isStepFun_iff_exists_partition.mpr ⟨P, hPf.congr hfg⟩

/-- A step function on `[a, b]` restricts to a step function on `[a, m]` for `m ∈ (a, b)`. -/
theorem IsStepFun.restrictLeft {m : ℝ} {f : ℝ → ℝ} (hf : IsStepFun a b f)
    (hm : m ∈ Set.Ioo a b) : IsStepFun a m f := by
  obtain ⟨_, P, hPf⟩ := hf
  let P' := P.insertPt m (Set.Ioo_subset_Icc_self hm)
  have hmP' : m ∈ P'.pointSet := by simp [P']
  exact isStepFun_iff_exists_partition.mpr ⟨P'.restrictLeft hm hmP',
    (hPf.mono_refinement (P.isRefinement_insertPt m _)).restrictLeft hm hmP'⟩

/-- A step function on `[a, b]` restricts to a step function on `[m, b]` for `m ∈ (a, b)`. -/
theorem IsStepFun.restrictRight {m : ℝ} {f : ℝ → ℝ} (hf : IsStepFun a b f)
    (hm : m ∈ Set.Ioo a b) : IsStepFun m b f := by
  obtain ⟨_, P, hPf⟩ := hf
  let P' := P.insertPt m (Set.Ioo_subset_Icc_self hm)
  have hmP' : m ∈ P'.pointSet := by simp [P']
  exact isStepFun_iff_exists_partition.mpr ⟨P'.restrictRight hm hmP',
    (hPf.mono_refinement (P.isRefinement_insertPt m _)).restrictRight hm hmP'⟩

/-- Piecewise gluing of two functions at `m`: `u₁ x` for `x < m`, `valMid` at `x = m`, and `u₂ x`
for `m < x`. -/
def glueStepFun (m : ℝ) (u₁ u₂ : ℝ → ℝ) (valMid x : ℝ) : ℝ :=
  if x < m then u₁ x else if x = m then valMid else u₂ x

theorem glueStepFun_def (m : ℝ) (u₁ u₂ : ℝ → ℝ) (valMid x : ℝ) :
    glueStepFun m u₁ u₂ valMid x = if x < m then u₁ x else if x = m then valMid else u₂ x := rfl

theorem glueStepFun_of_lt {m x : ℝ} (u₁ u₂ : ℝ → ℝ) (valMid : ℝ) (hx : x < m) :
    glueStepFun m u₁ u₂ valMid x = u₁ x := by simp [glueStepFun, hx]

@[simp, grind =]
theorem glueStepFun_eq (m : ℝ) (u₁ u₂ : ℝ → ℝ) (valMid : ℝ) :
    glueStepFun m u₁ u₂ valMid m = valMid := by simp [glueStepFun]

theorem glueStepFun_of_gt {m x : ℝ} (u₁ u₂ : ℝ → ℝ) (valMid : ℝ) (hx : m < x) :
    glueStepFun m u₁ u₂ valMid x = u₂ x := by
  simp [glueStepFun, not_lt.mpr hx.le, hx.ne']

/-- Gluing step functions on `P₁` and `P₂` produces a step function on `P₁.append P₂`. -/
theorem IsStepOnPartition.glueStepFun {a m b : ℝ} {P₁ : IntervalPartition a m}
    {P₂ : IntervalPartition m b} {u₁ u₂ : ℝ → ℝ} (hu₁ : IsStepOnPartition P₁ u₁)
    (hu₂ : IsStepOnPartition P₂ u₂) (valMid : ℝ) :
    IsStepOnPartition (P₁.append P₂)
      (Papers.arxiv_2405_18341.glueStepFun m u₁ u₂ valMid) := by
  rw [isStepOnPartition_iff_exists_const]
  intro k
  by_cases hk : k.val < P₁.n
  · let i : Fin P₁.n := ⟨k.val, hk⟩
    have hkeq : k = Fin.castAdd P₂.n i := Fin.ext rfl
    refine ⟨P₁.cellVal u₁ i, fun x hx ↦ ?_⟩
    rw [hkeq, IntervalPartition.openCell_append_castAdd] at hx
    rw [glueStepFun_of_lt _ _ _ (P₁.openCell_subset_Ioo i hx).2, hu₁ i x hx]
  · have hklt : k.val < P₁.n + P₂.n := k.isLt
    let j : Fin P₂.n := ⟨k.val - P₁.n, by omega⟩
    have hkeq : k = Fin.natAdd P₁.n j := Fin.ext (by simp [j]; omega)
    refine ⟨P₂.cellVal u₂ j, fun x hx ↦ ?_⟩
    rw [hkeq, IntervalPartition.openCell_append_natAdd] at hx
    rw [glueStepFun_of_gt _ _ _ (P₂.openCell_subset_Ioo j hx).1, hu₂ j x hx]

/-- Gluing step functions on `[a, m]` and `[m, b]` yields a step function on `[a, b]`. -/
theorem IsStepFun.glueStepFun {a m b : ℝ} {u₁ u₂ : ℝ → ℝ} (hu₁ : IsStepFun a m u₁)
    (hu₂ : IsStepFun m b u₂) (valMid : ℝ) :
    IsStepFun a b (Papers.arxiv_2405_18341.glueStepFun m u₁ u₂ valMid) :=
  let ⟨_, P₁, hP₁⟩ := hu₁; let ⟨_, P₂, hP₂⟩ := hu₂
  isStepFun_iff_exists_partition.mpr ⟨P₁.append P₂, hP₁.glueStepFun hP₂ valMid⟩

end StepFunctions

section Bracketing

variable {a b : ℝ}

/-- The set `S_U(f, [a, b])` of step functions on `[a, b]` bounding `f` from above on `[a, b]`. -/
def upperStepSet (a b : ℝ) (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {u | IsStepFun a b u ∧ ∀ x ∈ Set.Icc a b, f x ≤ u x}
theorem upperStepSet_def (a b : ℝ) (f : ℝ → ℝ) :
    upperStepSet a b f = {u | IsStepFun a b u ∧ ∀ x ∈ Set.Icc a b, f x ≤ u x} := rfl
@[simp, grind =] theorem mem_upperStepSet {f u : ℝ → ℝ} :
    u ∈ upperStepSet a b f ↔ IsStepFun a b u ∧ ∀ x ∈ Set.Icc a b, f x ≤ u x := Iff.rfl

/-- The set `S_L(f, [a, b])` of step functions on `[a, b]` bounding `f` from below on `[a, b]`. -/
def lowerStepSet (a b : ℝ) (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {v | IsStepFun a b v ∧ ∀ x ∈ Set.Icc a b, v x ≤ f x}
theorem lowerStepSet_def (a b : ℝ) (f : ℝ → ℝ) :
    lowerStepSet a b f = {v | IsStepFun a b v ∧ ∀ x ∈ Set.Icc a b, v x ≤ f x} := rfl
@[simp, grind =] theorem mem_lowerStepSet {f v : ℝ → ℝ} :
    v ∈ lowerStepSet a b f ↔ IsStepFun a b v ∧ ∀ x ∈ Set.Icc a b, v x ≤ f x := Iff.rfl

/-- Step functions `u` and `v` bracket `f` on `[a, b]` if `u ∈ S_U(f, [a, b])` and
`v ∈ S_L(f, [a, b])`. -/
def IsStepBracket (a b : ℝ) (f u v : ℝ → ℝ) : Prop :=
  u ∈ upperStepSet a b f ∧ v ∈ lowerStepSet a b f
theorem isStepBracket_def (a b : ℝ) (f u v : ℝ → ℝ) :
    IsStepBracket a b f u v = (u ∈ upperStepSet a b f ∧ v ∈ lowerStepSet a b f) := rfl
@[simp, grind =] theorem isStepBracket_iff {f u v : ℝ → ℝ} :
    IsStepBracket a b f u v ↔ u ∈ upperStepSet a b f ∧ v ∈ lowerStepSet a b f := Iff.rfl

/-- When `a < b` and `f` is bounded on `[a, b]`, `upperStepSet a b f` is nonempty. -/
theorem upperStepSet_nonempty (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : (upperStepSet a b f).Nonempty :=
  let ⟨M, hM⟩ := hf.bddAbove; ⟨fun _ ↦ M, isStepFun_const hab M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩

/-- When `a < b` and `f` is bounded on `[a, b]`, `lowerStepSet a b f` is nonempty. -/
theorem lowerStepSet_nonempty (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : (lowerStepSet a b f).Nonempty :=
  let ⟨m, hm⟩ := hf.bddBelow; ⟨fun _ ↦ m, isStepFun_const hab m, fun x hx ↦ hm ⟨x, hx, rfl⟩⟩

/-- Any pair of step functions bracketing `f` admits a common partition. -/
theorem IsStepBracket.exists_common_partition {f u v : ℝ → ℝ} (h : IsStepBracket a b f u v) :
    ∃ P : IntervalPartition a b, IsStepOnPartition P u ∧ IsStepOnPartition P v :=
  h.1.1.exists_common_partition h.2.1

/-- Any function bracketed by step functions on `[a, b]` is bounded on `[a, b]`. -/
theorem IsStepBracket.isBounded_image {f u v : ℝ → ℝ} (h : IsStepBracket a b f u v) :
    Bornology.IsBounded (f '' Set.Icc a b) := by
  obtain ⟨M, hM⟩ := h.1.1.1.bddAbove; obtain ⟨m, hm⟩ := h.2.1.1.bddBelow
  refine (Metric.isBounded_Icc m M).subset fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ ?_
  exact ⟨(hm ⟨x, hx, rfl⟩).trans (h.2.2 x hx), (h.1.2 x hx).trans (hM ⟨x, hx, rfl⟩)⟩

/-- Gluing upper step functions on `[a, m]` and `[m, b]` with value `f m` at `m` yields an upper
step function on `[a, b]` bounded above by `u₁` on `[a, m]` and `u₂` on `[m, b]`. -/
theorem glueStepFun_mem_upperStepSet {a m b : ℝ} {f u₁ u₂ : ℝ → ℝ}
    (hu₁ : u₁ ∈ upperStepSet a m f) (hu₂ : u₂ ∈ upperStepSet m b f) :
    glueStepFun m u₁ u₂ (f m) ∈ upperStepSet a b f ∧
      (∀ x ∈ Set.Icc a m, glueStepFun m u₁ u₂ (f m) x ≤ u₁ x) ∧
      (∀ x ∈ Set.Icc m b, glueStepFun m u₁ u₂ (f m) x ≤ u₂ x) := by
  obtain ⟨_, P₁, _⟩ := hu₁.1; obtain ⟨_, P₂, _⟩ := hu₂.1
  refine ⟨⟨hu₁.1.glueStepFun hu₂.1 (f m), fun x hx ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_trichotomy x m with hlt | rfl | hgt
    · rw [glueStepFun_of_lt _ _ _ hlt]; exact hu₁.2 x ⟨hx.1, hlt.le⟩
    · simp
    · rw [glueStepFun_of_gt _ _ _ hgt]; exact hu₂.2 x ⟨hgt.le, hx.2⟩
  · rcases hx.2.lt_or_eq with hlt | rfl
    · rw [glueStepFun_of_lt _ _ _ hlt]
    · simpa using hu₁.2 x ⟨P₁.lt_endpoints.le, le_rfl⟩
  · rcases hx.1.lt_or_eq with hgt | heq
    · rw [glueStepFun_of_gt _ _ _ hgt]
    · rw [← heq]; simpa using hu₂.2 m ⟨le_rfl, P₂.lt_endpoints.le⟩

/-- Gluing lower step functions on `[a, m]` and `[m, b]` with value `f m` at `m` yields a lower
step function on `[a, b]` bounded below by `v₁` on `[a, m]` and `v₂` on `[m, b]`. -/
theorem glueStepFun_mem_lowerStepSet {a m b : ℝ} {f v₁ v₂ : ℝ → ℝ}
    (hv₁ : v₁ ∈ lowerStepSet a m f) (hv₂ : v₂ ∈ lowerStepSet m b f) :
    glueStepFun m v₁ v₂ (f m) ∈ lowerStepSet a b f ∧
      (∀ x ∈ Set.Icc a m, v₁ x ≤ glueStepFun m v₁ v₂ (f m) x) ∧
      (∀ x ∈ Set.Icc m b, v₂ x ≤ glueStepFun m v₁ v₂ (f m) x) := by
  obtain ⟨_, P₁, _⟩ := hv₁.1; obtain ⟨_, P₂, _⟩ := hv₂.1
  refine ⟨⟨hv₁.1.glueStepFun hv₂.1 (f m), fun x hx ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_trichotomy x m with hlt | rfl | hgt
    · rw [glueStepFun_of_lt _ _ _ hlt]; exact hv₁.2 x ⟨hx.1, hlt.le⟩
    · simp
    · rw [glueStepFun_of_gt _ _ _ hgt]; exact hv₂.2 x ⟨hgt.le, hx.2⟩
  · rcases hx.2.lt_or_eq with hlt | rfl
    · rw [glueStepFun_of_lt _ _ _ hlt]
    · simpa using hv₁.2 x ⟨P₁.lt_endpoints.le, le_rfl⟩
  · rcases hx.1.lt_or_eq with hgt | heq
    · rw [glueStepFun_of_gt _ _ _ hgt]
    · rw [← heq]; simpa using hv₂.2 m ⟨le_rfl, P₂.lt_endpoints.le⟩

end Bracketing

section BestFit

variable {a b : ℝ}

/-- The best-fit upper step function `û` of `f` with respect to partition `P`, equal to `f` at the
nodes of `P` and `sSup (f '' P.openCell j)` on each open cell `P.openCell j`. -/
def bestFitUpper (P : IntervalPartition a b) (f : ℝ → ℝ) : ℝ → ℝ :=
  P.mkStep (fun i ↦ f (P.pts i)) (fun j ↦ sSup (f '' P.openCell j))
theorem bestFitUpper_def (P : IntervalPartition a b) (f : ℝ → ℝ) :
    bestFitUpper P f = P.mkStep (fun i ↦ f (P.pts i)) (fun j ↦ sSup (f '' P.openCell j)) := rfl

/-- The best-fit lower step function `v̂` of `f` with respect to partition `P`, equal to `f` at the
nodes of `P` and `sInf (f '' P.openCell j)` on each open cell `P.openCell j`. -/
def bestFitLower (P : IntervalPartition a b) (f : ℝ → ℝ) : ℝ → ℝ :=
  P.mkStep (fun i ↦ f (P.pts i)) (fun j ↦ sInf (f '' P.openCell j))
theorem bestFitLower_def (P : IntervalPartition a b) (f : ℝ → ℝ) :
    bestFitLower P f = P.mkStep (fun i ↦ f (P.pts i)) (fun j ↦ sInf (f '' P.openCell j)) := rfl

@[simp, grind =] theorem bestFitUpper_pts (P : IntervalPartition a b) (f : ℝ → ℝ)
    (i : Fin (P.n + 1)) : bestFitUpper P f (P.pts i) = f (P.pts i) := P.mkStep_pts _ _ i
@[simp, grind =] theorem bestFitLower_pts (P : IntervalPartition a b) (f : ℝ → ℝ)
    (i : Fin (P.n + 1)) : bestFitLower P f (P.pts i) = f (P.pts i) := P.mkStep_pts _ _ i
theorem bestFitUpper_of_mem_openCell (P : IntervalPartition a b) (f : ℝ → ℝ) {j : Fin P.n}
    {x : ℝ} (hx : x ∈ P.openCell j) : bestFitUpper P f x = sSup (f '' P.openCell j) :=
  P.mkStep_of_mem_openCell _ _ hx
theorem bestFitLower_of_mem_openCell (P : IntervalPartition a b) (f : ℝ → ℝ) {j : Fin P.n}
    {x : ℝ} (hx : x ∈ P.openCell j) : bestFitLower P f x = sInf (f '' P.openCell j) :=
  P.mkStep_of_mem_openCell _ _ hx
@[grind =] theorem cellVal_bestFitUpper (P : IntervalPartition a b) (f : ℝ → ℝ)
    (j : Fin P.n) : P.cellVal (bestFitUpper P f) j = sSup (f '' P.openCell j) :=
  P.cellVal_mkStep _ _ j
@[grind =] theorem cellVal_bestFitLower (P : IntervalPartition a b) (f : ℝ → ℝ)
    (j : Fin P.n) : P.cellVal (bestFitLower P f) j = sInf (f '' P.openCell j) :=
  P.cellVal_mkStep _ _ j
/-- `bestFitUpper P f` is a step function with respect to `P`. -/
theorem isStepOnPartition_bestFitUpper (P : IntervalPartition a b) (f : ℝ → ℝ) :
    IsStepOnPartition P (bestFitUpper P f) := P.isStepOnPartition_mkStep _ _
/-- `bestFitLower P f` is a step function with respect to `P`. -/
theorem isStepOnPartition_bestFitLower (P : IntervalPartition a b) (f : ℝ → ℝ) :
    IsStepOnPartition P (bestFitLower P f) := P.isStepOnPartition_mkStep _ _
/-- `bestFitUpper P f` is a step function on `[a, b]`. -/
theorem isStepFun_bestFitUpper (P : IntervalPartition a b) (f : ℝ → ℝ) :
    IsStepFun a b (bestFitUpper P f) :=
  isStepFun_iff_exists_partition.mpr ⟨P, isStepOnPartition_bestFitUpper P f⟩
/-- `bestFitLower P f` is a step function on `[a, b]`. -/
theorem isStepFun_bestFitLower (P : IntervalPartition a b) (f : ℝ → ℝ) :
    IsStepFun a b (bestFitLower P f) :=
  isStepFun_iff_exists_partition.mpr ⟨P, isStepOnPartition_bestFitLower P f⟩

/-- For bounded `f` on `[a, b]`, `bestFitUpper P f` belongs to `upperStepSet a b f`. -/
theorem bestFitUpper_mem_upperStepSet (P : IntervalPartition a b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : bestFitUpper P f ∈ upperStepSet a b f := by
  refine ⟨isStepFun_bestFitUpper P f, fun x hx ↦ ?_⟩
  rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
  · rcases IntervalPartition.mem_pointSet.mp hxP with ⟨i, rfl⟩; simp
  · rw [bestFitUpper_of_mem_openCell P f hj]
    have hsub := Set.image_mono (f := f) ((P.openCell_subset_Ioo j).trans Set.Ioo_subset_Icc_self)
    exact le_csSup (hf.subset hsub).bddAbove ⟨x, hj, rfl⟩

/-- For bounded `f` on `[a, b]`, `bestFitLower P f` belongs to `lowerStepSet a b f`. -/
theorem bestFitLower_mem_lowerStepSet (P : IntervalPartition a b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : bestFitLower P f ∈ lowerStepSet a b f := by
  refine ⟨isStepFun_bestFitLower P f, fun x hx ↦ ?_⟩
  rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
  · rcases IntervalPartition.mem_pointSet.mp hxP with ⟨i, rfl⟩; simp
  · rw [bestFitLower_of_mem_openCell P f hj]
    have hsub := Set.image_mono (f := f) ((P.openCell_subset_Ioo j).trans Set.Ioo_subset_Icc_self)
    exact csInf_le (hf.subset hsub).bddBelow ⟨x, hj, rfl⟩

/-- For bounded `f` on `[a, b]`, `bestFitUpper P f` and `bestFitLower P f` bracket `f`. -/
theorem isStepBracket_bestFit (P : IntervalPartition a b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    IsStepBracket a b f (bestFitUpper P f) (bestFitLower P f) :=
  ⟨bestFitUpper_mem_upperStepSet P hf, bestFitLower_mem_lowerStepSet P hf⟩

/-- `bestFitUpper P f` is the pointwise least upper step function of `f` on partition `P`. -/
theorem bestFitUpper_le_of_mem_upperStepSet {P : IntervalPartition a b} {f u : ℝ → ℝ}
    (huP : IsStepOnPartition P u) (hu : u ∈ upperStepSet a b f) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : bestFitUpper P f x ≤ u x := by
  rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
  · rcases IntervalPartition.mem_pointSet.mp hxP with ⟨i, rfl⟩
    simpa using hu.2 (P.pts i) (P.pts_mem_Icc i)
  · rw [bestFitUpper_of_mem_openCell P f hj, huP j x hj]
    refine csSup_le ((P.openCell_nonempty j).image f) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hu.2 y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hy))).trans_eq (huP j y hy)

/-- `bestFitLower P f` is the pointwise greatest lower step function of `f` on partition `P`. -/
theorem le_bestFitLower_of_mem_lowerStepSet {P : IntervalPartition a b} {f v : ℝ → ℝ}
    (hvP : IsStepOnPartition P v) (hv : v ∈ lowerStepSet a b f) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : v x ≤ bestFitLower P f x := by
  rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j, hj, -⟩
  · rcases IntervalPartition.mem_pointSet.mp hxP with ⟨i, rfl⟩
    simpa using hv.2 (P.pts i) (P.pts_mem_Icc i)
  · rw [bestFitLower_of_mem_openCell P f hj, hvP j x hj]
    refine le_csInf ((P.openCell_nonempty j).image f) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hvP j y hy).symm.trans_le (hv.2 y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j hy)))

/-- Pointwise sandwiching chain `v x ≤ bestFitLower P f x ≤ f x ≤ bestFitUpper P f x ≤ u x` on
`[a, b]` whenever `u, v` are step functions on `P` bracketing `f`. -/
theorem bestFit_bracket_chain {P : IntervalPartition a b} {f u v : ℝ → ℝ}
    (huP : IsStepOnPartition P u) (hvP : IsStepOnPartition P v) (huv : IsStepBracket a b f u v)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    v x ≤ bestFitLower P f x ∧ bestFitLower P f x ≤ f x ∧
      f x ≤ bestFitUpper P f x ∧ bestFitUpper P f x ≤ u x := by
  have hf := huv.isBounded_image
  exact ⟨le_bestFitLower_of_mem_lowerStepSet hvP huv.2 hx,
    (bestFitLower_mem_lowerStepSet P hf).2 x hx,
    (bestFitUpper_mem_upperStepSet P hf).2 x hx,
    bestFitUpper_le_of_mem_upperStepSet huP huv.1 hx⟩

/-- Passing to a refinement `Q` of `P` decreases `bestFitUpper` pointwise on `[a, b]`. -/
theorem bestFitUpper_le_of_isRefinement {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hQP : Q.IsRefinement P) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : bestFitUpper Q f x ≤ bestFitUpper P f x :=
  bestFitUpper_le_of_mem_upperStepSet
    ((isStepOnPartition_bestFitUpper P f).mono_refinement hQP)
    (bestFitUpper_mem_upperStepSet P hf) hx

/-- Passing to a refinement `Q` of `P` increases `bestFitLower` pointwise on `[a, b]`. -/
theorem bestFitLower_le_of_isRefinement {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hQP : Q.IsRefinement P) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : bestFitLower P f x ≤ bestFitLower Q f x :=
  le_bestFitLower_of_mem_lowerStepSet
    ((isStepOnPartition_bestFitLower P f).mono_refinement hQP)
    (bestFitLower_mem_lowerStepSet P hf) hx

/-- Refinement monotonicity for both best-fit step functions on `[a, b]`. -/
theorem bestFit_mono_refinement {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hQP : Q.IsRefinement P) :
    ∀ x ∈ Set.Icc a b,
      bestFitUpper Q f x ≤ bestFitUpper P f x ∧ bestFitLower P f x ≤ bestFitLower Q f x :=
  fun _ hx ↦ ⟨bestFitUpper_le_of_isRefinement hf hQP hx, bestFitLower_le_of_isRefinement hf hQP hx⟩

end BestFit

section RiemannStep

variable {a b : ℝ}

/-- `r` is a Riemann step function of `f` with respect to partition `P` if `r ∈ S[a, b]` and there
exist sample tags `tags j ∈ P.closedCell j` such that `r = f (tags j)` on `P.openCell j` and
`r (P.pts i) = f (P.pts i)` at every node of `P`. -/
def IsRiemannStep (P : IntervalPartition a b) (f r : ℝ → ℝ) : Prop :=
  IsStepFun a b r ∧ ∃ tags : Fin P.n → ℝ,
    (∀ j, tags j ∈ P.closedCell j) ∧
    (∀ j, ∀ x ∈ P.openCell j, r x = f (tags j)) ∧
    (∀ i, r (P.pts i) = f (P.pts i))

theorem isRiemannStep_def (P : IntervalPartition a b) (f r : ℝ → ℝ) :
    IsRiemannStep P f r = (IsStepFun a b r ∧ ∃ tags : Fin P.n → ℝ,
      (∀ j, tags j ∈ P.closedCell j) ∧
      (∀ j, ∀ x ∈ P.openCell j, r x = f (tags j)) ∧
      (∀ i, r (P.pts i) = f (P.pts i))) := rfl

/-- Every Riemann step function of `f` with respect to `P` is a step function on `P`. -/
theorem IsRiemannStep.isStepOnPartition {P : IntervalPartition a b} {f r : ℝ → ℝ}
    (hr : IsRiemannStep P f r) : IsStepOnPartition P r :=
  let ⟨_, tags, _, hcell, _⟩ := hr
  isStepOnPartition_iff_exists_const.mpr fun j ↦ ⟨f (tags j), hcell j⟩

/-- The collection `R*(f, P)` of all Riemann step functions of `f` with respect to `P`. -/
def riemannStepSet (P : IntervalPartition a b) (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {r | IsRiemannStep P f r}

theorem riemannStepSet_def (P : IntervalPartition a b) (f : ℝ → ℝ) :
    riemannStepSet P f = {r | IsRiemannStep P f r} := rfl
@[simp, grind =] theorem mem_riemannStepSet {P : IntervalPartition a b} {f r : ℝ → ℝ} :
    r ∈ riemannStepSet P f ↔ IsRiemannStep P f r := Iff.rfl

/-- Canonical Riemann step function of `f` on `P` associated to sample tags `tags : Fin P.n → ℝ`. -/
def IntervalPartition.riemannStep (P : IntervalPartition a b) (f : ℝ → ℝ)
    (tags : Fin P.n → ℝ) : ℝ → ℝ :=
  P.mkStep (fun i ↦ f (P.pts i)) (fun j ↦ f (tags j))
theorem IntervalPartition.riemannStep_def (P : IntervalPartition a b) (f : ℝ → ℝ)
    (tags : Fin P.n → ℝ) :
    P.riemannStep f tags = P.mkStep (fun i ↦ f (P.pts i)) (fun j ↦ f (tags j)) := rfl
@[simp, grind =] theorem IntervalPartition.riemannStep_pts (P : IntervalPartition a b) (f : ℝ → ℝ)
    (tags : Fin P.n → ℝ) (i : Fin (P.n + 1)) :
    P.riemannStep f tags (P.pts i) = f (P.pts i) := P.mkStep_pts _ _ i
theorem IntervalPartition.riemannStep_of_mem_openCell (P : IntervalPartition a b) (f : ℝ → ℝ)
    (tags : Fin P.n → ℝ) {j : Fin P.n} {x : ℝ} (hx : x ∈ P.openCell j) :
    P.riemannStep f tags x = f (tags j) := P.mkStep_of_mem_openCell _ _ hx
@[grind =] theorem IntervalPartition.cellVal_riemannStep (P : IntervalPartition a b)
    (f : ℝ → ℝ) (tags : Fin P.n → ℝ) (j : Fin P.n) :
    P.cellVal (P.riemannStep f tags) j = f (tags j) := P.cellVal_mkStep _ _ j
/-- `P.riemannStep f tags` is a step function with respect to `P`. -/
theorem IntervalPartition.isStepOnPartition_riemannStep (P : IntervalPartition a b) (f : ℝ → ℝ)
    (tags : Fin P.n → ℝ) : IsStepOnPartition P (P.riemannStep f tags) :=
  P.isStepOnPartition_mkStep _ _

/-- When `tags j ∈ P.closedCell j` for every `j`, `P.riemannStep f tags` belongs to
`riemannStepSet P f`. -/
theorem IntervalPartition.riemannStep_mem_riemannStepSet (P : IntervalPartition a b) (f : ℝ → ℝ)
    {tags : Fin P.n → ℝ} (htags : ∀ j, tags j ∈ P.closedCell j) :
    P.riemannStep f tags ∈ riemannStepSet P f :=
  ⟨isStepFun_iff_exists_partition.mpr ⟨P, P.isStepOnPartition_riemannStep f tags⟩,
    tags, htags, fun _ _ hx ↦ P.riemannStep_of_mem_openCell f tags hx, P.riemannStep_pts f tags⟩

/-- For every partition `P` and function `f`, `riemannStepSet P f` is nonempty. -/
theorem riemannStepSet_nonempty (P : IntervalPartition a b) (f : ℝ → ℝ) :
    (riemannStepSet P f).Nonempty :=
  ⟨P.riemannStep f P.cellMid, P.riemannStep_mem_riemannStepSet f
    fun j ↦ P.openCell_subset_closedCell j (P.cellMid_mem_openCell j)⟩

end RiemannStep

section Dirichlet

/-- The Dirichlet function `D : ℝ → ℝ`, equal to `1` on rational numbers and `0` on irrational
numbers. -/
def dirichletFun (x : ℝ) : ℝ :=
  ite (h := Classical.propDecidable _) (∃ q : ℚ, (q : ℝ) = x) 1 0

theorem dirichletFun_def (x : ℝ) :
    dirichletFun x = ite (h := Classical.propDecidable _) (∃ q : ℚ, (q : ℝ) = x) 1 0 := rfl

@[simp, grind =]
theorem dirichletFun_rat (q : ℚ) : dirichletFun (q : ℝ) = 1 := by
  classical
  dsimp only [dirichletFun]; split_ifs with h
  · rfl
  · exact (h ⟨q, rfl⟩).elim

/-- `dirichletFun` vanishes at every irrational real number. -/
theorem dirichletFun_of_irrational {x : ℝ} (hx : Irrational x) : dirichletFun x = 0 := by
  classical
  dsimp only [dirichletFun]; split_ifs with h
  · exact (hx h).elim
  · rfl

/-- `dirichletFun` takes values in `[0, 1]`. -/
theorem dirichletFun_mem_Icc (x : ℝ) : dirichletFun x ∈ Set.Icc 0 1 := by
  classical
  dsimp only [dirichletFun]; split_ifs <;> norm_num

/-- The image of any set under `dirichletFun` is bounded. -/
theorem isBounded_dirichletFun (s : Set ℝ) : Bornology.IsBounded (dirichletFun '' s) :=
  (Metric.isBounded_Icc (0 : ℝ) 1).subset (by rintro _ ⟨x, _, rfl⟩; exact dirichletFun_mem_Icc x)

end Dirichlet

end Papers.arxiv_2405_18341

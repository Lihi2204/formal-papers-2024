module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Center, Radius, Quasi-Center, and Quasi-Radius Definitions

Core definitions and definitional/`@[simp]` APIs for the center, radius, semi-radius,
quasi-center, quasi-radius, semi-quasi-radius, concentricity relation, separated-union trim and
excess sets, and boundary sublevel filtration of a subset of a metric space, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.setEDist`: extended distance between two subsets `A` and `B`
  (`⨅ a : A, Metric.infEDist a.1 B`).
- `Papers.arxiv_2406_15772.subsetCenter`: points in `A` maximizing `infEDist · (frontier A)`.
- `Papers.arxiv_2406_15772.subsetRadius`: extended radius
  `setEDist (subsetCenter A) (frontier A)`.
- `Papers.arxiv_2406_15772.subsetSemiRadius`: extended semi-radius
  `⨆ a : A, infEDist a.1 (frontier A)`.
- `Papers.arxiv_2406_15772.subsetQuasiCenter`: points in `A` maximizing `infEDist · Aᶜ`.
- `Papers.arxiv_2406_15772.subsetQuasiRadius`: extended quasi-radius
  `setEDist (subsetQuasiCenter A) Aᶜ`.
- `Papers.arxiv_2406_15772.subsetSemiQuasiRadius`: extended semi-quasi-radius
  `⨆ a : A, infEDist a.1 Aᶜ`.
- `Papers.arxiv_2406_15772.centerTrim`, `Papers.arxiv_2406_15772.excessSet`: auxiliary subsets
  for separated unions.
- `Papers.arxiv_2406_15772.AreConcentric`, `Papers.arxiv_2406_15772.areConcentric_equivalence`:
  the concentricity equivalence relation on subsets with nonempty centers.
- `Papers.arxiv_2406_15772.boundarySublevel`: sublevel sets
  `{a ∈ A | infEDist a (frontier A) ≤ α}`.

## Source correspondence

Definitions from `arXiv:2406.15772v1`:
- Section 2 (`d_X(A, B)`): `setEDist`.
- Section 3 (Center, Radius, Semi-radius): `subsetCenter`, `subsetRadius`, `subsetSemiRadius`.
- Section 5 (`\Tilde{A}`, `\Tilde{\Tilde{A}}`): `centerTrim`, `excessSet`.
- Section 6 (Quasi-center, Quasi-radius, Semi-quasi-radius, Concentric Subsets, equivalence
  relation remark at line 966): `subsetQuasiCenter`, `subsetQuasiRadius`, `subsetSemiQuasiRadius`,
  `AreConcentric`, `areConcentric_equivalence`.
- Section 7 (`P_\alpha`): `boundarySublevel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set
open scoped ENNReal

/-! ### Distance Between Two Subsets -/

section SetEDist

variable {X : Type*} [PseudoEMetricSpace X]

/-- The extended infimum distance between two subsets `A` and `B` of a pseudo-extended metric
space: `⨅ a : A, infEDist a.1 B`. Returns `⊤` if either `A` or `B` is empty. -/
noncomputable def setEDist (A B : Set X) : ℝ≥0∞ :=
  ⨅ a : A, infEDist a.1 B

/-- Definitional unfolding of `setEDist`. -/
theorem setEDist_def (A B : Set X) : setEDist A B = ⨅ a : A, infEDist a.1 B := by rfl

@[simp]
theorem setEDist_empty_left (B : Set X) : setEDist ∅ B = ⊤ := by
  simp [setEDist]

@[simp]
theorem setEDist_empty_right (A : Set X) : setEDist A ∅ = ⊤ := by
  simp [setEDist]

/-- `setEDist A B` equals the double infimum of `edist a.1 b.1` over `a : A` and `b : B`. -/
theorem setEDist_eq_iInf_edist (A B : Set X) :
    setEDist A B = ⨅ (a : A) (b : B), edist a.1 b.1 := by
  simp [setEDist, infEDist, iInf_subtype']

/-- Symmetry of `setEDist`. -/
theorem setEDist_comm (A B : Set X) : setEDist A B = setEDist B A := by
  rw [setEDist_eq_iInf_edist, setEDist_eq_iInf_edist, iInf_comm]
  congr 1; ext b; congr 1; ext a
  exact edist_comm _ _

theorem setEDist_le_edist_of_mem {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setEDist A B ≤ edist a b := by
  rw [setEDist_eq_iInf_edist]
  exact iInf_le_of_le ⟨a, ha⟩ (iInf_le (fun b' : B ↦ edist a b'.1) ⟨b, hb⟩)

theorem le_setEDist {A B : Set X} {r : ℝ≥0∞} :
    r ≤ setEDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, r ≤ edist a b := by
  rw [setEDist_eq_iInf_edist, le_iInf_iff]
  simp only [Subtype.forall, le_iInf_iff]

theorem setEDist_le_infEDist_of_mem {A B : Set X} {a : X} (ha : a ∈ A) :
    setEDist A B ≤ infEDist a B := by
  exact iInf_le (fun x : A ↦ infEDist x.1 B) ⟨a, ha⟩

theorem le_setEDist_iff_le_infEDist {A B : Set X} {r : ℝ≥0∞} :
    r ≤ setEDist A B ↔ ∀ a ∈ A, r ≤ infEDist a B := by
  simp [setEDist, le_iInf_iff]

@[gcongr]
theorem setEDist_anti_left {A₁ A₂ B : Set X} (h : A₁ ⊆ A₂) : setEDist A₂ B ≤ setEDist A₁ B := by
  exact le_setEDist.mpr fun _ ha _ hb ↦ setEDist_le_edist_of_mem (h ha) hb

@[gcongr]
theorem setEDist_anti_right {A B₁ B₂ : Set X} (h : B₁ ⊆ B₂) : setEDist A B₂ ≤ setEDist A B₁ := by
  exact le_setEDist.mpr fun _ ha _ hb ↦ setEDist_le_edist_of_mem ha (h hb)

@[simp]
theorem setEDist_union_left (A₁ A₂ B : Set X) :
    setEDist (A₁ ∪ A₂) B = setEDist A₁ B ⊓ setEDist A₂ B := by
  refine le_antisymm (le_inf (setEDist_anti_left subset_union_left)
    (setEDist_anti_left subset_union_right)) ?_
  rw [le_setEDist]
  rintro a (ha | ha) b hb
  · exact inf_le_of_left_le (setEDist_le_edist_of_mem ha hb)
  · exact inf_le_of_right_le (setEDist_le_edist_of_mem ha hb)

@[simp]
theorem setEDist_union_right (A B₁ B₂ : Set X) :
    setEDist A (B₁ ∪ B₂) = setEDist A B₁ ⊓ setEDist A B₂ := by
  rw [setEDist_comm, setEDist_union_left, setEDist_comm B₁ A, setEDist_comm B₂ A]

end SetEDist

/-! ### Center, Radius, and Semi-Radius -/

section CenterRadius

variable {X : Type*} [PseudoEMetricSpace X]

/-- The **center** of a subset `A` of `X`: all points of `A` maximizing `infEDist · (frontier A)`
over `A`. -/
noncomputable def subsetCenter (A : Set X) : Set X :=
  {a ∈ A | ∀ b ∈ A, infEDist b (frontier A) ≤ infEDist a (frontier A)}

/-- Definitional unfolding of `subsetCenter`. -/
theorem subsetCenter_def (A : Set X) :
    subsetCenter A = {a ∈ A | ∀ b ∈ A, infEDist b (frontier A) ≤ infEDist a (frontier A)} := by rfl

@[simp, grind =]
theorem mem_subsetCenter_iff {A : Set X} {a : X} :
    a ∈ subsetCenter A ↔ a ∈ A ∧ ∀ b ∈ A, infEDist b (frontier A) ≤ infEDist a (frontier A) :=
  by rfl

theorem subsetCenter_subset (A : Set X) : subsetCenter A ⊆ A := by
  exact fun _ h ↦ h.1

@[simp]
theorem subsetCenter_empty : subsetCenter (∅ : Set X) = ∅ := by
  ext; simp [subsetCenter]

@[simp]
theorem subsetCenter_univ : subsetCenter (Set.univ : Set X) = Set.univ := by
  ext; simp [subsetCenter]

/-- The **radius** of a subset `A` of `X`: the extended distance between `subsetCenter A` and
`frontier A`. Equals `⊤` when `subsetCenter A` or `frontier A` is empty. -/
noncomputable def subsetRadius (A : Set X) : ℝ≥0∞ :=
  setEDist (subsetCenter A) (frontier A)

/-- Definitional unfolding of `subsetRadius`. -/
theorem subsetRadius_def (A : Set X) :
    subsetRadius A = setEDist (subsetCenter A) (frontier A) := by rfl

theorem subsetRadius_eq_iInf (A : Set X) :
    subsetRadius A = ⨅ a : subsetCenter A, infEDist a.1 (frontier A) := by
  rw [subsetRadius_def, setEDist_def]

theorem subsetRadius_eq_infEDist_of_mem {A : Set X} {a : X} (ha : a ∈ subsetCenter A) :
    subsetRadius A = infEDist a (frontier A) := by
  refine le_antisymm (setEDist_le_infEDist_of_mem ha) ?_
  rw [subsetRadius_def, le_setEDist_iff_le_infEDist]
  intro a' ha'
  exact (mem_subsetCenter_iff.mp ha').2 a (mem_subsetCenter_iff.mp ha).1

theorem infEDist_le_subsetRadius {A : Set X} {a : X} (ha : a ∈ A) :
    infEDist a (frontier A) ≤ subsetRadius A := by
  rcases (subsetCenter A).eq_empty_or_nonempty with h_empty | ⟨c, hc⟩
  · simp [subsetRadius, h_empty]
  · rw [subsetRadius_eq_infEDist_of_mem hc]
    exact (mem_subsetCenter_iff.mp hc).2 a ha

theorem subsetRadius_eq_top_of_center_empty {A : Set X} (h : subsetCenter A = ∅) :
    subsetRadius A = ⊤ := by
  simp [subsetRadius, h]

@[simp]
theorem subsetRadius_empty : subsetRadius (∅ : Set X) = ⊤ := by
  simp [subsetRadius]

@[simp]
theorem subsetRadius_univ : subsetRadius (Set.univ : Set X) = ⊤ := by
  simp [subsetRadius]

theorem mem_subsetCenter_iff_eq_subsetRadius {A : Set X} {a : X} :
    a ∈ subsetCenter A ↔ a ∈ A ∧ infEDist a (frontier A) = subsetRadius A := by
  constructor
  · intro ha
    exact ⟨(mem_subsetCenter_iff.mp ha).1, (subsetRadius_eq_infEDist_of_mem ha).symm⟩
  · rintro ⟨ha, heq⟩
    rw [mem_subsetCenter_iff]
    refine ⟨ha, fun b hb ↦ ?_⟩
    rw [heq]
    exact infEDist_le_subsetRadius hb

/-- The **semi-radius** of a subset `A` of `X`: `⨆ a : A, infEDist a.1 (frontier A)`. -/
noncomputable def subsetSemiRadius (A : Set X) : ℝ≥0∞ :=
  ⨆ a : A, infEDist a.1 (frontier A)

/-- Definitional unfolding of `subsetSemiRadius`. -/
theorem subsetSemiRadius_def (A : Set X) :
    subsetSemiRadius A = ⨆ a : A, infEDist a.1 (frontier A) := by rfl

@[simp]
theorem subsetSemiRadius_empty : subsetSemiRadius (∅ : Set X) = 0 := by
  simp [subsetSemiRadius]

theorem infEDist_le_subsetSemiRadius {A : Set X} {a : X} (ha : a ∈ A) :
    infEDist a (frontier A) ≤ subsetSemiRadius A := by
  exact le_iSup (fun x : A ↦ infEDist x.1 (frontier A)) ⟨a, ha⟩

theorem subsetSemiRadius_le_iff {A : Set X} {r : ℝ≥0∞} :
    subsetSemiRadius A ≤ r ↔ ∀ a ∈ A, infEDist a (frontier A) ≤ r := by
  simp [subsetSemiRadius, iSup_le_iff]

theorem subsetSemiRadius_le_subsetRadius (A : Set X) :
    subsetSemiRadius A ≤ subsetRadius A := by
  exact subsetSemiRadius_le_iff.mpr fun _ ha ↦ infEDist_le_subsetRadius ha

theorem subsetSemiRadius_eq_subsetRadius_of_nonempty {A : Set X}
    (hne : (subsetCenter A).Nonempty) : subsetSemiRadius A = subsetRadius A := by
  obtain ⟨c, hc⟩ := hne
  refine le_antisymm (subsetSemiRadius_le_subsetRadius A) ?_
  rw [subsetRadius_eq_infEDist_of_mem hc]
  exact infEDist_le_subsetSemiRadius (subsetCenter_subset A hc)

theorem infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty {A : Set X}
    (hempty : subsetCenter A = ∅) {a : X} (ha : a ∈ A) :
    infEDist a (frontier A) < subsetSemiRadius A := by
  have hnot : a ∉ subsetCenter A := by rw [hempty]; exact notMem_empty a
  simp only [mem_subsetCenter_iff, ha, true_and, not_forall, not_le] at hnot
  obtain ⟨b, hb, hlt⟩ := hnot
  exact hlt.trans_le (infEDist_le_subsetSemiRadius hb)

end CenterRadius

/-! ### Quasi-Center, Quasi-Radius, and Semi-Quasi-Radius -/

section QuasiCenterRadius

variable {X : Type*} [PseudoEMetricSpace X]

/-- The **quasi-center** of a subset `A` of `X`: all points of `A` maximizing `infEDist · Aᶜ`
over `A`. -/
noncomputable def subsetQuasiCenter (A : Set X) : Set X :=
  {a ∈ A | ∀ b ∈ A, infEDist b Aᶜ ≤ infEDist a Aᶜ}

/-- Definitional unfolding of `subsetQuasiCenter`. -/
theorem subsetQuasiCenter_def (A : Set X) :
    subsetQuasiCenter A = {a ∈ A | ∀ b ∈ A, infEDist b Aᶜ ≤ infEDist a Aᶜ} := by rfl

@[simp, grind =]
theorem mem_subsetQuasiCenter_iff {A : Set X} {a : X} :
    a ∈ subsetQuasiCenter A ↔ a ∈ A ∧ ∀ b ∈ A, infEDist b Aᶜ ≤ infEDist a Aᶜ :=
  by rfl

theorem subsetQuasiCenter_subset (A : Set X) : subsetQuasiCenter A ⊆ A := by
  exact fun _ h ↦ h.1

@[simp]
theorem subsetQuasiCenter_empty : subsetQuasiCenter (∅ : Set X) = ∅ := by
  ext; simp [subsetQuasiCenter]

@[simp]
theorem subsetQuasiCenter_univ : subsetQuasiCenter (Set.univ : Set X) = Set.univ := by
  ext; simp [subsetQuasiCenter]

/-- The **quasi-radius** of a subset `A` of `X`: `setEDist (subsetQuasiCenter A) Aᶜ`. -/
noncomputable def subsetQuasiRadius (A : Set X) : ℝ≥0∞ :=
  setEDist (subsetQuasiCenter A) Aᶜ

/-- Definitional unfolding of `subsetQuasiRadius`. -/
theorem subsetQuasiRadius_def (A : Set X) :
    subsetQuasiRadius A = setEDist (subsetQuasiCenter A) Aᶜ := by rfl

theorem subsetQuasiRadius_eq_infEDist_of_mem {A : Set X} {a : X} (ha : a ∈ subsetQuasiCenter A) :
    subsetQuasiRadius A = infEDist a Aᶜ := by
  refine le_antisymm (setEDist_le_infEDist_of_mem ha) ?_
  rw [subsetQuasiRadius_def, le_setEDist_iff_le_infEDist]
  intro a' ha'
  exact (mem_subsetQuasiCenter_iff.mp ha').2 a (mem_subsetQuasiCenter_iff.mp ha).1

theorem infEDist_compl_le_subsetQuasiRadius {A : Set X} {a : X} (ha : a ∈ A) :
    infEDist a Aᶜ ≤ subsetQuasiRadius A := by
  rcases (subsetQuasiCenter A).eq_empty_or_nonempty with h_empty | ⟨c, hc⟩
  · simp [subsetQuasiRadius, h_empty]
  · rw [subsetQuasiRadius_eq_infEDist_of_mem hc]
    exact (mem_subsetQuasiCenter_iff.mp hc).2 a ha

theorem subsetQuasiRadius_eq_top_of_center_empty {A : Set X} (h : subsetQuasiCenter A = ∅) :
    subsetQuasiRadius A = ⊤ := by
  simp [subsetQuasiRadius, h]

@[simp]
theorem subsetQuasiRadius_empty : subsetQuasiRadius (∅ : Set X) = ⊤ := by
  simp [subsetQuasiRadius]

@[simp]
theorem subsetQuasiRadius_univ : subsetQuasiRadius (Set.univ : Set X) = ⊤ := by
  simp [subsetQuasiRadius]

/-- The **semi-quasi-radius** of a subset `A` of `X`: `⨆ a : A, infEDist a.1 Aᶜ`. -/
noncomputable def subsetSemiQuasiRadius (A : Set X) : ℝ≥0∞ :=
  ⨆ a : A, infEDist a.1 Aᶜ

/-- Definitional unfolding of `subsetSemiQuasiRadius`. -/
theorem subsetSemiQuasiRadius_def (A : Set X) :
    subsetSemiQuasiRadius A = ⨆ a : A, infEDist a.1 Aᶜ := by rfl

@[simp]
theorem subsetSemiQuasiRadius_empty : subsetSemiQuasiRadius (∅ : Set X) = 0 := by
  simp [subsetSemiQuasiRadius]

theorem infEDist_compl_le_subsetSemiQuasiRadius {A : Set X} {a : X} (ha : a ∈ A) :
    infEDist a Aᶜ ≤ subsetSemiQuasiRadius A := by
  exact le_iSup (fun x : A ↦ infEDist x.1 Aᶜ) ⟨a, ha⟩

theorem subsetSemiQuasiRadius_le_iff {A : Set X} {r : ℝ≥0∞} :
    subsetSemiQuasiRadius A ≤ r ↔ ∀ a ∈ A, infEDist a Aᶜ ≤ r := by
  simp [subsetSemiQuasiRadius, iSup_le_iff]

theorem subsetSemiQuasiRadius_le_subsetQuasiRadius (A : Set X) :
    subsetSemiQuasiRadius A ≤ subsetQuasiRadius A := by
  exact subsetSemiQuasiRadius_le_iff.mpr fun _ ha ↦ infEDist_compl_le_subsetQuasiRadius ha

theorem subsetSemiQuasiRadius_eq_subsetQuasiRadius_of_nonempty {A : Set X}
    (hne : (subsetQuasiCenter A).Nonempty) : subsetSemiQuasiRadius A = subsetQuasiRadius A := by
  obtain ⟨c, hc⟩ := hne
  refine le_antisymm (subsetSemiQuasiRadius_le_subsetQuasiRadius A) ?_
  rw [subsetQuasiRadius_eq_infEDist_of_mem hc]
  exact infEDist_compl_le_subsetSemiQuasiRadius (subsetQuasiCenter_subset A hc)

theorem infEDist_compl_lt_subsetSemiQuasiRadius_of_subsetQuasiCenter_eq_empty {A : Set X}
    (hempty : subsetQuasiCenter A = ∅) {a : X} (ha : a ∈ A) :
    infEDist a Aᶜ < subsetSemiQuasiRadius A := by
  have hnot : a ∉ subsetQuasiCenter A := by rw [hempty]; exact notMem_empty a
  simp only [mem_subsetQuasiCenter_iff, ha, true_and, not_forall, not_le] at hnot
  obtain ⟨b, hb, hlt⟩ := hnot
  exact hlt.trans_le (infEDist_compl_le_subsetSemiQuasiRadius hb)

end QuasiCenterRadius

/-! ### Auxiliary Union Sets, Concentricity, and Boundary Sublevels -/

section AuxAndSublevels

variable {X : Type*} [PseudoEMetricSpace X]

/-- The trimmed part of `subsetCenter A` relative to `B`: those points `a ∈ subsetCenter A`
whose distance to `frontier B` is strictly less than `subsetRadius A`. -/
noncomputable def centerTrim (A B : Set X) : Set X :=
  {a ∈ subsetCenter A | infEDist a (frontier B) < subsetRadius A}

/-- Definitional unfolding of `centerTrim`. -/
theorem centerTrim_def (A B : Set X) :
    centerTrim A B = {a ∈ subsetCenter A | infEDist a (frontier B) < subsetRadius A} := by rfl

@[simp, grind =]
theorem mem_centerTrim_iff {A B : Set X} {a : X} :
    a ∈ centerTrim A B ↔ a ∈ subsetCenter A ∧ infEDist a (frontier B) < subsetRadius A :=
  by rfl

theorem centerTrim_subset (A B : Set X) : centerTrim A B ⊆ subsetCenter A := by
  exact fun _ h ↦ h.1

/-- The excess set of `A` relative to `B`: points `a ∈ A` satisfying
`subsetRadius B < infEDist a (frontier (A ∪ B))`. -/
noncomputable def excessSet (A B : Set X) : Set X :=
  {a ∈ A | subsetRadius B < infEDist a (frontier (A ∪ B))}

/-- Definitional unfolding of `excessSet`. -/
theorem excessSet_def (A B : Set X) :
    excessSet A B = {a ∈ A | subsetRadius B < infEDist a (frontier (A ∪ B))} := by rfl

@[simp, grind =]
theorem mem_excessSet_iff {A B : Set X} {a : X} :
    a ∈ excessSet A B ↔ a ∈ A ∧ subsetRadius B < infEDist a (frontier (A ∪ B)) :=
  by rfl

theorem excessSet_subset (A B : Set X) : excessSet A B ⊆ A := by
  exact fun _ h ↦ h.1

/-- Two subsets `A` and `B` are **concentric** in `X` if they share the same nonempty center. -/
def AreConcentric (A B : Set X) : Prop :=
  (subsetCenter A).Nonempty ∧ subsetCenter A = subsetCenter B

/-- Definitional unfolding of `AreConcentric`. -/
theorem areConcentric_def (A B : Set X) :
    AreConcentric A B = ((subsetCenter A).Nonempty ∧ subsetCenter A = subsetCenter B) := by rfl

@[simp, grind =]
theorem areConcentric_iff {A B : Set X} :
    AreConcentric A B ↔ (subsetCenter A).Nonempty ∧ subsetCenter A = subsetCenter B :=
  by rfl

theorem AreConcentric.nonempty_left {A B : Set X} (h : AreConcentric A B) :
    (subsetCenter A).Nonempty := by
  exact h.1

theorem AreConcentric.nonempty_right {A B : Set X} (h : AreConcentric A B) :
    (subsetCenter B).Nonempty := by
  simpa [← (areConcentric_iff.mp h).2] using (areConcentric_iff.mp h).1

theorem AreConcentric.refl_of_nonempty {A : Set X} (h : (subsetCenter A).Nonempty) :
    AreConcentric A A := by
  exact ⟨h, rfl⟩

theorem AreConcentric.symm {A B : Set X} (h : AreConcentric A B) : AreConcentric B A := by
  exact ⟨h.nonempty_right, (areConcentric_iff.mp h).2.symm⟩

theorem AreConcentric.trans {A B C : Set X} (hAB : AreConcentric A B) (hBC : AreConcentric B C) :
    AreConcentric A C := by
  exact ⟨(areConcentric_iff.mp hAB).1,
    (areConcentric_iff.mp hAB).2.trans (areConcentric_iff.mp hBC).2⟩

/-- `AreConcentric` is an equivalence relation on the subtype of subsets of `X` having nonempty
center. -/
theorem areConcentric_equivalence :
    Equivalence (fun A B : {S : Set X // (subsetCenter S).Nonempty} ↦ AreConcentric A.1 B.1) := by
  refine ⟨fun A ↦ AreConcentric.refl_of_nonempty A.2, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The `α`-sublevel set `{a ∈ A | infEDist a (frontier A) ≤ α}` of the boundary-distance
function on `A`. -/
noncomputable def boundarySublevel (A : Set X) (α : ℝ≥0∞) : Set X :=
  {a ∈ A | infEDist a (frontier A) ≤ α}

/-- Definitional unfolding of `boundarySublevel`. -/
theorem boundarySublevel_def (A : Set X) (α : ℝ≥0∞) :
    boundarySublevel A α = {a ∈ A | infEDist a (frontier A) ≤ α} := by rfl

@[simp, grind =]
theorem mem_boundarySublevel_iff {A : Set X} {α : ℝ≥0∞} {a : X} :
    a ∈ boundarySublevel A α ↔ a ∈ A ∧ infEDist a (frontier A) ≤ α :=
  by rfl

theorem boundarySublevel_subset (A : Set X) (α : ℝ≥0∞) : boundarySublevel A α ⊆ A := by
  exact fun _ h ↦ h.1

theorem boundarySublevel_mono (A : Set X) {α β : ℝ≥0∞} (h : α ≤ β) :
    boundarySublevel A α ⊆ boundarySublevel A β := by
  exact fun _ ⟨ha, hle⟩ ↦ ⟨ha, hle.trans h⟩

@[simp]
theorem boundarySublevel_zero (A : Set X) :
    boundarySublevel A 0 = A ∩ frontier A := by
  ext a
  simp only [mem_boundarySublevel_iff, nonpos_iff_eq_zero, mem_inter_iff]
  constructor
  · rintro ⟨ha, h0⟩
    exact ⟨ha, (mem_iff_infEDist_zero_of_closed isClosed_frontier).mpr h0⟩
  · rintro ⟨ha, hfr⟩
    exact ⟨ha, infEDist_zero_of_mem hfr⟩

end AuxAndSublevels

end Papers.arxiv_2406_15772

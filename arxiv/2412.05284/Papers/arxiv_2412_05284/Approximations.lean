module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodyna A. Hosny, Naglaa M. Madbouly,
   Mostafa K. El-Bably, "Essential Corrigenda to "Generalized approximation spaces generation
   from $\mathbb{I}_{j}$-neighborhoods and ideals with application to Chikungunya disease"",
   arXiv:2412.05284 (v1), https://arxiv.org/abs/2412.05284v1, DOI:
   https://doi.org/10.29020/nybg.ejpam.v18i4.6358. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05284.Neighborhoods
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Basic

/-!
# Rough Approximation Operators, Accuracy Measures, and Neighborhood Topologies

This module formalizes all neighborhood-based and ideal-based rough approximation operators,
boundary regions, accuracy measures, exactness conditions for the empty set, and neighborhood- or
ideal-generated topologies from Section 2 of `arXiv:2412.05284v1`.

## Main declarations

* `Papers.arxiv_2412_05284.lowerApprox`, `upperApprox`, `boundaryApprox`, `accuracyApprox`:
  general neighborhood-based lower/upper approximations, boundary region, and accuracy measure.
* `Papers.arxiv_2412_05284.omegaLowerApprox`, `omegaUpperApprox`, `omegaBoundary`,
  `omegaAccuracy`: $\omega_j$-approximation operators (Definition `\label{d5}`).
* `Papers.arxiv_2412_05284.rhoLowerApprox`, `rhoUpperApprox`, `rhoBoundary`, `rhoAccuracy`:
  $\rho_j$-approximation operators (Definition `\label{d9}`).
* `Papers.arxiv_2412_05284.iLowerApprox`, `iUpperApprox`, `iBoundary`, `iAccuracy`:
  $\mathbb{I}_j$-approximation operators (Definition `\label{d6}`).
* `Papers.arxiv_2412_05284.idealLowerApprox`, `idealUpperApprox`, `idealBoundaryApprox`,
  `idealAccuracyApprox`: general ideal-based lower/upper approximations, boundary, and accuracy.
* `Papers.arxiv_2412_05284.idealILowerApprox`, `idealIUpperApprox`, `idealIBoundary`,
  `idealIAccuracy`: ideal-based $\mathbb{I}_j$-approximation operators (Definition `\label{d8}`).
* `Papers.arxiv_2412_05284.improvedLowerApprox`, `improvedUpperApprox`, `improvedBoundary`,
  `improvedAccuracy`: improved $\mathbb{I}_j^{\mathcal{K}}$-approximation operators
  (Definition `\label{d13}`) and empty-set exactness (Remark `\label{emptycondition}`).
* `Papers.arxiv_2412_05284.nbhdTopology`, `omegaTopology`, `rhoTopology`, `iTopology`:
  Alexandrov neighborhood topologies (Theorem `\label{t1}`), together with topological
  lower/upper approximations, boundary, and accuracy via `interior` and `closure`
  (Definitions `\label{d10}`).
* `Papers.arxiv_2412_05284.idealNbhdTopology`, `idealITopology`, `idealRhoTopology`:
  ideal-neighborhood topologies $\tau^{\mathbb{I}_j^{\mathcal{K}}}$ (Theorem `\label{t103}`) and
  $\tau^{\rho_j^{\mathcal{K}}}$ (Theorem `\label{t1111}`).

## Source correspondence

Corresponds to Section 2 of `arXiv:2412.05284v1`: Definitions `\label{d5}`; Remark
`\label{emptycondition}`; and Theorems `\label{t1}`, `\label{t1111}` (including
the $\mathcal{K} = \{\emptyset\}$ reduction remark between Theorems `\label{t103}` and
`\label{t1111}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2412_05284

universe u

section GenericNeighborhoodApproximations

variable {U : Type u}

/-- The lower approximation of a subset `F ⊆ U` determined by a neighborhood map `η : U → Set U`:
`{s ∈ U | η s ⊆ F}`. -/
def lowerApprox (η : U → Set U) (F : Set U) : Set U :=
  {s | η s ⊆ F}

/-- The upper approximation of a subset `F ⊆ U` determined by a neighborhood map `η : U → Set U`:
`{s ∈ U | (η s ∩ F).Nonempty}`. -/
def upperApprox (η : U → Set U) (F : Set U) : Set U :=
  {s | (η s ∩ F).Nonempty}

/-- The boundary region `upperApprox η F \ lowerApprox η F` determined by a neighborhood map
`η : U → Set U`. -/
def boundaryApprox (η : U → Set U) (F : Set U) : Set U :=
  upperApprox η F \ lowerApprox η F

/-- The generalized accuracy measure `|lowerApprox η F ∩ F| / |upperApprox η F ∪ F|` for a
neighborhood map `η : U → Set U` (meaningful when `upperApprox η F ∪ F` is finite and
nonempty). -/
noncomputable def accuracyApprox (η : U → Set U) (F : Set U) : ℝ :=
  ((lowerApprox η F ∩ F).ncard : ℝ) / ((upperApprox η F ∪ F).ncard : ℝ)

lemma lowerApprox_def (η : U → Set U) (F : Set U) :
    lowerApprox η F = {s | η s ⊆ F} := by
  rfl

lemma upperApprox_def (η : U → Set U) (F : Set U) :
    upperApprox η F = {s | (η s ∩ F).Nonempty} := by
  rfl

lemma boundaryApprox_def (η : U → Set U) (F : Set U) :
    boundaryApprox η F = upperApprox η F \ lowerApprox η F := by
  rfl

lemma accuracyApprox_def (η : U → Set U) (F : Set U) :
    accuracyApprox η F =
      ((lowerApprox η F ∩ F).ncard : ℝ) / ((upperApprox η F ∪ F).ncard : ℝ) := by
  rfl

@[simp]
lemma mem_lowerApprox_iff {η : U → Set U} {F : Set U} {s : U} :
    s ∈ lowerApprox η F ↔ η s ⊆ F := by
  rfl

@[simp]
lemma mem_upperApprox_iff {η : U → Set U} {F : Set U} {s : U} :
    s ∈ upperApprox η F ↔ (η s ∩ F).Nonempty := by
  rfl

@[simp]
lemma mem_boundaryApprox_iff {η : U → Set U} {F : Set U} {s : U} :
    s ∈ boundaryApprox η F ↔ s ∈ upperApprox η F ∧ s ∉ lowerApprox η F := by
  rfl

/-- The upper approximation of `∅` is always empty. -/
@[simp]
theorem upperApprox_empty (η : U → Set U) : upperApprox η ∅ = ∅ := by
  ext s
  simp

/-- If `F` is nonempty in a finite universe `U`, then the denominator of `accuracyApprox η F` is
strictly positive. -/
theorem accuracyApprox_denom_pos [Finite U] (η : U → Set U) {F : Set U} (hF : F.Nonempty) :
    0 < (upperApprox η F ∪ F).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (hF.mono Set.subset_union_right)

/-- For any subset `F` of a finite universe `U`, `accuracyApprox η F` lies in `[0, 1]`. -/
theorem accuracyApprox_mem_Icc [Finite U] (η : U → Set U) (F : Set U) :
    0 ≤ accuracyApprox η F ∧ accuracyApprox η F ≤ 1 := by
  rw [accuracyApprox_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases eq_or_ne ((upperApprox η F ∪ F).ncard : ℝ) 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < ((upperApprox η F ∪ F).ncard : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
    rw [div_le_one hpos]
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_right.trans Set.subset_union_right) (Set.toFinite _)

end GenericNeighborhoodApproximations

section ClassicalApproximations

variable {U : Type u}

/-- The $\omega_j$-lower approximation $R_\star^{\omega_j}(F)$ (Definition `\label{d5}`). -/
def omegaLowerApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  lowerApprox (omegaNbhd R j) F

/-- The $\omega_j$-upper approximation $R^{\star\omega_j}(F)$ (Definition `\label{d5}`). -/
def omegaUpperApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  upperApprox (omegaNbhd R j) F

/-- The $\omega_j$-boundary region $\mathrm{BND}_R^{\star\omega_j}(F)$
(Definition `\label{d5}`). -/
def omegaBoundary (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  boundaryApprox (omegaNbhd R j) F

/-- The $\omega_j$-accuracy measure $\mathrm{ACC}_R^{\star\omega_j}(F)$
(Definition `\label{d5}`). -/
noncomputable def omegaAccuracy (R : U → U → Prop) (j : NbhdType) (F : Set U) : ℝ :=
  accuracyApprox (omegaNbhd R j) F

@[simp]
lemma omegaLowerApprox_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    omegaLowerApprox R j F = lowerApprox (omegaNbhd R j) F := by
  rfl

@[simp]
lemma omegaUpperApprox_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    omegaUpperApprox R j F = upperApprox (omegaNbhd R j) F := by
  rfl

@[simp]
lemma omegaBoundary_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    omegaBoundary R j F = boundaryApprox (omegaNbhd R j) F := by
  rfl

@[simp]
lemma omegaAccuracy_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    omegaAccuracy R j F = accuracyApprox (omegaNbhd R j) F := by
  rfl

/-- The $\rho_j$-lower approximation $R_\star^{\rho_j}(F)$ (Definition `\label{d9}`). -/
def rhoLowerApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  lowerApprox (rhoNbhd R j) F

/-- The $\rho_j$-upper approximation $R^{\star\rho_j}(F)$ (Definition `\label{d9}`). -/
def rhoUpperApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  upperApprox (rhoNbhd R j) F

/-- The $\rho_j$-boundary region $\mathrm{BND}_R^{\star\rho_j}(F)$
(Definition `\label{d9}`). -/
def rhoBoundary (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  boundaryApprox (rhoNbhd R j) F

/-- The $\rho_j$-accuracy measure $\mathrm{ACC}_R^{\star\rho_j}(F) =
|R_\star^{\rho_j}(F)| / |R^{\star\rho_j}(F)|$ (Definition `\label{d9}`). -/
noncomputable def rhoAccuracy (R : U → U → Prop) (j : NbhdType) (F : Set U) : ℝ :=
  ((rhoLowerApprox R j F).ncard : ℝ) / ((rhoUpperApprox R j F).ncard : ℝ)

@[simp]
lemma rhoLowerApprox_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    rhoLowerApprox R j F = lowerApprox (rhoNbhd R j) F := by
  rfl

@[simp]
lemma rhoUpperApprox_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    rhoUpperApprox R j F = upperApprox (rhoNbhd R j) F := by
  rfl

@[simp]
lemma rhoBoundary_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    rhoBoundary R j F = boundaryApprox (rhoNbhd R j) F := by
  rfl

lemma rhoAccuracy_def (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    rhoAccuracy R j F =
      ((rhoLowerApprox R j F).ncard : ℝ) / ((rhoUpperApprox R j F).ncard : ℝ) := by
  rfl

/-- Because $s \in \rho_j(s)$ always holds, $R_\star^{\rho_j}(F) \subseteq F$ for every relation
`R`, index `j`, and subset `F`. -/
theorem rhoLowerApprox_subset (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    rhoLowerApprox R j F ⊆ F :=
  fun s hs ↦ hs (mem_rhoNbhd_self R j s)

/-- Because $s \in \rho_j(s)$ always holds, $F \subseteq R^{\star\rho_j}(F)$ for every relation
`R`, index `j`, and subset `F`. -/
theorem subset_rhoUpperApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    F ⊆ rhoUpperApprox R j F :=
  fun s hs ↦ ⟨s, mem_rhoNbhd_self R j s, hs⟩

/-- Because $R_\star^{\rho_j}(F) \subseteq F \subseteq R^{\star\rho_j}(F)$, the direct ratio
`rhoAccuracy` agrees with the generalized formula `accuracyApprox (rhoNbhd R j)`. -/
theorem rhoAccuracy_eq_accuracyApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    rhoAccuracy R j F = accuracyApprox (rhoNbhd R j) F := by
  have h1 : lowerApprox (rhoNbhd R j) F ∩ F = lowerApprox (rhoNbhd R j) F :=
    Set.inter_eq_left.mpr (rhoLowerApprox_subset R j F)
  have h2 : upperApprox (rhoNbhd R j) F ∪ F = upperApprox (rhoNbhd R j) F :=
    Set.union_eq_left.mpr (subset_rhoUpperApprox R j F)
  rw [rhoAccuracy_def, accuracyApprox_def, rhoLowerApprox_eq, rhoUpperApprox_eq, h1, h2]

/-- The $\mathbb{I}_j$-lower approximation $R_\star^{\mathbb{I}_j}(F)$
(Definition `\label{d6}`). -/
def iLowerApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  lowerApprox (iNbhd R j) F

/-- The $\mathbb{I}_j$-upper approximation $R^{\star\mathbb{I}_j}(F)$
(Definition `\label{d6}`). -/
def iUpperApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  upperApprox (iNbhd R j) F

/-- The $\mathbb{I}_j$-boundary region $\mathrm{BND}_R^{\star\mathbb{I}_j}(F)$
(Definition `\label{d6}`). -/
def iBoundary (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  boundaryApprox (iNbhd R j) F

/-- The $\mathbb{I}_j$-accuracy measure $\mathrm{ACC}_R^{\star\mathbb{I}_j}(F)$
(Definition `\label{d6}`). -/
noncomputable def iAccuracy (R : U → U → Prop) (j : NbhdType) (F : Set U) : ℝ :=
  accuracyApprox (iNbhd R j) F

@[simp]
lemma iLowerApprox_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iLowerApprox R j F = lowerApprox (iNbhd R j) F := by
  rfl

@[simp]
lemma iUpperApprox_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iUpperApprox R j F = upperApprox (iNbhd R j) F := by
  rfl

@[simp]
lemma iBoundary_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iBoundary R j F = boundaryApprox (iNbhd R j) F := by
  rfl

@[simp]
lemma iAccuracy_eq (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iAccuracy R j F = accuracyApprox (iNbhd R j) F := by
  rfl

end ClassicalApproximations

section IdealApproximations

variable {U : Type u}

/-- The ideal-based lower approximation `{s ∈ U | η s \ F ∈ K}` for a neighborhood map
`η : U → Set U` and a set ideal `K : Order.Ideal (Set U)`. -/
def idealLowerApprox (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) : Set U :=
  {s | η s \ F ∈ K}

/-- The ideal-based upper approximation `{s ∈ U | η s ∩ F ∉ K}` for a neighborhood map
`η : U → Set U` and a set ideal `K : Order.Ideal (Set U)`. -/
def idealUpperApprox (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) : Set U :=
  {s | η s ∩ F ∉ K}

/-- The ideal-based boundary region `idealUpperApprox η K F \ idealLowerApprox η K F`. -/
def idealBoundaryApprox (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) : Set U :=
  idealUpperApprox η K F \ idealLowerApprox η K F

/-- The ideal-based accuracy measure
`|idealLowerApprox η K F ∩ F| / |idealUpperApprox η K F ∪ F|`. -/
noncomputable def idealAccuracyApprox (η : U → Set U) (K : Order.Ideal (Set U))
    (F : Set U) : ℝ :=
  ((idealLowerApprox η K F ∩ F).ncard : ℝ) / ((idealUpperApprox η K F ∪ F).ncard : ℝ)

lemma idealLowerApprox_def (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) :
    idealLowerApprox η K F = {s | η s \ F ∈ K} := by
  rfl

lemma idealUpperApprox_def (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) :
    idealUpperApprox η K F = {s | η s ∩ F ∉ K} := by
  rfl

lemma idealBoundaryApprox_def (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) :
    idealBoundaryApprox η K F = idealUpperApprox η K F \ idealLowerApprox η K F := by
  rfl

lemma idealAccuracyApprox_def (η : U → Set U) (K : Order.Ideal (Set U)) (F : Set U) :
    idealAccuracyApprox η K F =
      ((idealLowerApprox η K F ∩ F).ncard : ℝ) / ((idealUpperApprox η K F ∪ F).ncard : ℝ) := by
  rfl

@[simp]
lemma mem_idealLowerApprox_iff {η : U → Set U} {K : Order.Ideal (Set U)} {F : Set U} {s : U} :
    s ∈ idealLowerApprox η K F ↔ η s \ F ∈ K := by
  rfl

@[simp]
lemma mem_idealUpperApprox_iff {η : U → Set U} {K : Order.Ideal (Set U)} {F : Set U} {s : U} :
    s ∈ idealUpperApprox η K F ↔ η s ∩ F ∉ K := by
  rfl

@[simp]
lemma mem_idealBoundaryApprox_iff {η : U → Set U} {K : Order.Ideal (Set U)} {F : Set U}
    {s : U} :
    s ∈ idealBoundaryApprox η K F ↔
      s ∈ idealUpperApprox η K F ∧ s ∉ idealLowerApprox η K F := by
  rfl

/-- The ideal-based upper approximation of the empty set is always empty. -/
@[simp]
theorem idealUpperApprox_empty (η : U → Set U) (K : Order.Ideal (Set U)) :
    idealUpperApprox η K ∅ = ∅ := by
  ext s
  simp only [mem_idealUpperApprox_iff, Set.inter_empty, Set.mem_empty_iff_false, iff_false,
    not_not]
  exact K.bot_mem

/-- The ideal-based lower approximation of `∅` consists of all points whose neighborhood belongs
to the ideal `K`. -/
theorem idealLowerApprox_empty (η : U → Set U) (K : Order.Ideal (Set U)) :
    idealLowerApprox η K ∅ = {s | η s ∈ K} := by
  ext s
  simp

/-- For any nonempty subset `F` of a finite universe `U`, the denominator of `idealAccuracyApprox`
is strictly positive (so the accuracy measure is well-defined and never an indefinite `0/0`). -/
theorem idealAccuracyApprox_denom_pos [Finite U] (η : U → Set U) (K : Order.Ideal (Set U))
    {F : Set U} (hF : F.Nonempty) :
    0 < (idealUpperApprox η K F ∪ F).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (hF.mono Set.subset_union_right)

/-- For any subset `F` of a finite universe `U`, `idealAccuracyApprox η K F` lies in `[0, 1]`. -/
theorem idealAccuracyApprox_mem_Icc [Finite U] (η : U → Set U) (K : Order.Ideal (Set U))
    (F : Set U) :
    0 ≤ idealAccuracyApprox η K F ∧ idealAccuracyApprox η K F ≤ 1 := by
  rw [idealAccuracyApprox_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases eq_or_ne ((idealUpperApprox η K F ∪ F).ncard : ℝ) 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < ((idealUpperApprox η K F ∪ F).ncard : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
    rw [div_le_one hpos]
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_right.trans Set.subset_union_right) (Set.toFinite _)

/-- Ideal-based $\mathbb{I}_j$-lower approximation $L_\star^{\mathbb{I}_j}(F)$
(Definition `\label{d8}`). -/
def idealILowerApprox (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : Set U :=
  idealLowerApprox (iNbhd R j) K F

/-- Ideal-based $\mathbb{I}_j$-upper approximation $U^{\star\mathbb{I}_j}(F)$
(Definition `\label{d8}`). -/
def idealIUpperApprox (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : Set U :=
  idealUpperApprox (iNbhd R j) K F

/-- Ideal-based $\mathbb{I}_j$-boundary region $\triangle_R^{\star\mathbb{I}_j}(F)$
(Definition `\label{d8}`). -/
def idealIBoundary (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : Set U :=
  idealBoundaryApprox (iNbhd R j) K F

/-- Ideal-based $\mathbb{I}_j$-accuracy measure $\mathcal{M}_R^{\star\mathbb{I}_j^{\mathcal{K}}}(F)$
(Definition `\label{d8}`). -/
noncomputable def idealIAccuracy (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : ℝ :=
  idealAccuracyApprox (iNbhd R j) K F

@[simp]
lemma idealILowerApprox_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    idealILowerApprox R K j F = idealLowerApprox (iNbhd R j) K F := by
  rfl

@[simp]
lemma idealIUpperApprox_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    idealIUpperApprox R K j F = idealUpperApprox (iNbhd R j) K F := by
  rfl

@[simp]
lemma idealIBoundary_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    idealIBoundary R K j F = idealBoundaryApprox (iNbhd R j) K F := by
  rfl

@[simp]
lemma idealIAccuracy_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    idealIAccuracy R K j F = idealAccuracyApprox (iNbhd R j) K F := by
  rfl

/-- Improved $\mathbb{I}_j^{\mathcal{K}}$-lower approximation
$R_\star^{\mathbb{I}_j^{\mathcal{K}}}(F)$ (Definition `\label{d13}`). -/
def improvedLowerApprox (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : Set U :=
  idealLowerApprox (idealINbhd R K j) K F

/-- Improved $\mathbb{I}_j^{\mathcal{K}}$-upper approximation
$R^{\star\mathbb{I}_j^{\mathcal{K}}}(F)$ (Definition `\label{d13}`). -/
def improvedUpperApprox (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : Set U :=
  idealUpperApprox (idealINbhd R K j) K F

/-- Improved $\mathbb{I}_j^{\mathcal{K}}$-boundary region
$\mathrm{BND}_R^{\star\mathbb{I}_j^{\mathcal{K}}}(F)$ (Definition `\label{d13}`). -/
def improvedBoundary (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : Set U :=
  idealBoundaryApprox (idealINbhd R K j) K F

/-- Improved $\mathbb{I}_j^{\mathcal{K}}$-accuracy measure
$\mathrm{ACC}_R^{\star\mathbb{I}_j^{\mathcal{K}}}(F)$ (Definition `\label{d13}`). -/
noncomputable def improvedAccuracy (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) : ℝ :=
  idealAccuracyApprox (idealINbhd R K j) K F

@[simp]
lemma improvedLowerApprox_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    improvedLowerApprox R K j F = idealLowerApprox (idealINbhd R K j) K F := by
  rfl

@[simp]
lemma improvedUpperApprox_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    improvedUpperApprox R K j F = idealUpperApprox (idealINbhd R K j) K F := by
  rfl

@[simp]
lemma improvedBoundary_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    improvedBoundary R K j F = idealBoundaryApprox (idealINbhd R K j) K F := by
  rfl

@[simp]
lemma improvedAccuracy_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    (F : Set U) :
    improvedAccuracy R K j F = idealAccuracyApprox (idealINbhd R K j) K F := by
  rfl

/-- Exactness condition for the empty set under the improved operators (Remark
`\label{emptycondition}`): `∅` is exact (definable) iff its improved lower and upper approximations
both vanish. -/
def IsExactEmpty (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) : Prop :=
  improvedLowerApprox R K j ∅ = ∅ ∧ improvedUpperApprox R K j ∅ = ∅

lemma isExactEmpty_def (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) :
    IsExactEmpty R K j =
      (improvedLowerApprox R K j ∅ = ∅ ∧ improvedUpperApprox R K j ∅ = ∅) := by
  rfl

/-- Since `improvedUpperApprox R K j ∅ = ∅` always holds, `∅` is exact if and only if no point
has its $\mathbb{I}_j^{\mathcal{K}}$-neighborhood in `K`. -/
theorem isExactEmpty_iff {R : U → U → Prop} {K : Order.Ideal (Set U)} {j : NbhdType} :
    IsExactEmpty R K j ↔ ∀ s : U, idealINbhd R K j s ∉ K := by
  simp only [isExactEmpty_def, improvedLowerApprox_eq, improvedUpperApprox_eq,
    idealUpperApprox_empty, and_true, idealLowerApprox_empty, Set.eq_empty_iff_forall_notMem,
    Set.mem_ofPred_eq]

end IdealApproximations

section NeighborhoodTopologies

variable {U : Type u}

/-- The topology on `U` generated by an arbitrary neighborhood assignment `η : U → Set U`:
a subset `F ⊆ U` is open iff `∀ s ∈ F, η s ⊆ F`. -/
@[instance_reducible]
def nbhdTopology (η : U → Set U) : TopologicalSpace U where
  IsOpen F := ∀ s ∈ F, η s ⊆ F
  isOpen_univ _ _ := Set.subset_univ _
  isOpen_inter _ _ hF hG s hs := Set.subset_inter (hF s hs.1) (hG s hs.2)
  isOpen_sUnion S hS s hs := by
    rcases Set.mem_sUnion.mp hs with ⟨F, hFS, hsF⟩
    exact (hS F hFS s hsF).trans (Set.subset_sUnion_of_mem hFS)

@[simp]
lemma isOpen_nbhdTopology_iff {η : U → Set U} {F : Set U} :
    (nbhdTopology η).IsOpen F ↔ ∀ s ∈ F, η s ⊆ F := by
  rfl

/-- Every neighborhood-generated topology `nbhdTopology η` is Alexandrov-discrete (arbitrary
intersections of open sets are open). -/
theorem alexandrovDiscrete_nbhdTopology (η : U → Set U) :
    @AlexandrovDiscrete U (nbhdTopology η) := by
  let _ : TopologicalSpace U := nbhdTopology η
  refine ⟨fun S hS s hs ↦ Set.subset_sInter fun F hFS ↦ ?_⟩
  exact hS F hFS s (Set.mem_sInter.mp hs F hFS)

/-- The fundamental $\omega_j$-topology $\top^{\omega_j}$ on `U` (Theorem `\label{t1}`(1)). -/
@[instance_reducible]
def omegaTopology (R : U → U → Prop) (j : NbhdType) : TopologicalSpace U :=
  nbhdTopology (omegaNbhd R j)

/-- The adhesion $\rho_j$-topology $\top^{\rho_j}$ on `U` (Theorem `\label{t1}`(2)). -/
@[instance_reducible]
def rhoTopology (R : U → U → Prop) (j : NbhdType) : TopologicalSpace U :=
  nbhdTopology (rhoNbhd R j)

/-- The $\mathbb{I}_j$-topology $\top^{\mathbb{I}_j}$ on `U` (Theorem `\label{t1}`(3)). -/
@[instance_reducible]
def iTopology (R : U → U → Prop) (j : NbhdType) : TopologicalSpace U :=
  nbhdTopology (iNbhd R j)

@[simp]
lemma omegaTopology_eq (R : U → U → Prop) (j : NbhdType) :
    omegaTopology R j = nbhdTopology (omegaNbhd R j) := by
  rfl

@[simp]
lemma rhoTopology_eq (R : U → U → Prop) (j : NbhdType) :
    rhoTopology R j = nbhdTopology (rhoNbhd R j) := by
  rfl

@[simp]
lemma iTopology_eq (R : U → U → Prop) (j : NbhdType) :
    iTopology R j = nbhdTopology (iNbhd R j) := by
  rfl

/-- The $\top^{\mathbb{I}_j}$-lower approximation $\underline{\top^{\mathbb{I}_j}}(F)$, defined
as the topological interior of `F` in `(U, iTopology R j)` (Definition `\label{d10}`). -/
def iTopLowerApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  @interior U (iTopology R j) F

/-- The $\top^{\mathbb{I}_j}$-upper approximation $\overline{\top^{\mathbb{I}_j}}(F)$, defined
as the topological closure of `F` in `(U, iTopology R j)` (Definition `\label{d10}`). -/
def iTopUpperApprox (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  @closure U (iTopology R j) F

/-- The $\top^{\mathbb{I}_j}$-boundary region
$\mathrm{BND}^{\top^{\mathbb{I}_j}}(F) = \overline{\top^{\mathbb{I}_j}}(F) \setminus
\underline{\top^{\mathbb{I}_j}}(F)$ (Definition `\label{d11}`). -/
def iTopBoundary (R : U → U → Prop) (j : NbhdType) (F : Set U) : Set U :=
  iTopUpperApprox R j F \ iTopLowerApprox R j F

/-- The $\top^{\mathbb{I}_j}$-accuracy measure
$\mathrm{ACC}^{\top^{\mathbb{I}_j}}(F) = |\underline{\top^{\mathbb{I}_j}}(F)| /
|\overline{\top^{\mathbb{I}_j}}(F)|$ (Definition `\label{d11}`). -/
noncomputable def iTopAccuracy (R : U → U → Prop) (j : NbhdType) (F : Set U) : ℝ :=
  ((iTopLowerApprox R j F).ncard : ℝ) / ((iTopUpperApprox R j F).ncard : ℝ)

lemma iTopLowerApprox_def (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iTopLowerApprox R j F = @interior U (iTopology R j) F := by
  rfl

lemma iTopUpperApprox_def (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iTopUpperApprox R j F = @closure U (iTopology R j) F := by
  rfl

lemma iTopBoundary_def (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iTopBoundary R j F = iTopUpperApprox R j F \ iTopLowerApprox R j F := by
  rfl

lemma iTopAccuracy_def (R : U → U → Prop) (j : NbhdType) (F : Set U) :
    iTopAccuracy R j F =
      ((iTopLowerApprox R j F).ncard : ℝ) / ((iTopUpperApprox R j F).ncard : ℝ) := by
  rfl

/-- The topological lower approximation is contained in `F`, which is contained in the topological
upper approximation. -/
theorem iTopLowerApprox_subset_and_subset_iTopUpperApprox (R : U → U → Prop) (j : NbhdType)
    (F : Set U) :
    iTopLowerApprox R j F ⊆ F ∧ F ⊆ iTopUpperApprox R j F := by
  let _ : TopologicalSpace U := iTopology R j
  exact ⟨interior_subset, subset_closure⟩

/-- The topology on `U` generated by a neighborhood map `η : U → Set U` and a set ideal
`K : Order.Ideal (Set U)`: a subset `F ⊆ U` is open iff `∀ s ∈ F, η s \ F ∈ K`. -/
@[instance_reducible]
def idealNbhdTopology (η : U → Set U) (K : Order.Ideal (Set U)) : TopologicalSpace U where
  IsOpen F := ∀ s ∈ F, η s \ F ∈ K
  isOpen_univ s _ := by
    rw [Set.sdiff_univ]
    exact K.bot_mem
  isOpen_inter F G hF hG s hs := by
    rw [Set.sdiff_inter]
    exact K.sup_mem (hF s hs.1) (hG s hs.2)
  isOpen_sUnion S hS s hs := by
    rcases Set.mem_sUnion.mp hs with ⟨F, hFS, hsF⟩
    exact K.lower (Set.sdiff_subset_sdiff_right (Set.subset_sUnion_of_mem hFS)) (hS F hFS s hsF)

@[simp]
lemma isOpen_idealNbhdTopology_iff {η : U → Set U} {K : Order.Ideal (Set U)} {F : Set U} :
    (idealNbhdTopology η K).IsOpen F ↔ ∀ s ∈ F, η s \ F ∈ K := by
  rfl

/-- For the trivial ideal `K = ⊥`, `idealNbhdTopology η ⊥` coincides with `nbhdTopology η`. -/
@[simp]
theorem idealNbhdTopology_bot (η : U → Set U) :
    idealNbhdTopology η ⊥ = nbhdTopology η := by
  refine TopologicalSpace.ext (funext fun F ↦ propext ?_)
  change (idealNbhdTopology η ⊥).IsOpen F ↔ (nbhdTopology η).IsOpen F
  simp only [isOpen_idealNbhdTopology_iff, isOpen_nbhdTopology_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
    Set.subset_empty_iff, Set.sdiff_eq_empty]

/-- Smaller neighborhoods yield larger families of open sets (finer ideal-neighborhood
topologies). -/
theorem isOpen_idealNbhdTopology_of_subset {η₁ η₂ : U → Set U} {K : Order.Ideal (Set U)}
    (hsub : ∀ s : U, η₁ s ⊆ η₂ s) {F : Set U} (hF : (idealNbhdTopology η₂ K).IsOpen F) :
    (idealNbhdTopology η₁ K).IsOpen F := by
  intro s hs
  exact K.lower (Set.sdiff_subset_sdiff_left (hsub s)) (hF s hs)

/-- The ideal-based $\mathbb{I}_j^{\mathcal{K}}$-topology $\tau^{\mathbb{I}_j^{\mathcal{K}}}$ on
`U` (Theorem `\label{t103}`). -/
@[instance_reducible]
def idealITopology (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) :
    TopologicalSpace U :=
  idealNbhdTopology (idealINbhd R K j) K

/-- The ideal-based $\rho_j^{\mathcal{K}}$-topology $\tau^{\rho_j^{\mathcal{K}}}$ on `U`
(Theorem `\label{t1111}`). -/
@[instance_reducible]
def idealRhoTopology (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) :
    TopologicalSpace U :=
  idealNbhdTopology (rhoNbhd R j) K

@[simp]
lemma idealITopology_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) :
    idealITopology R K j = idealNbhdTopology (idealINbhd R K j) K := by
  rfl

@[simp]
lemma idealRhoTopology_eq (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) :
    idealRhoTopology R K j = idealNbhdTopology (rhoNbhd R j) K := by
  rfl

/-- When `K = ⊥` (the trivial ideal `{∅}`), the topology $\tau^{\mathbb{I}_j^{\mathcal{K}}}$
reduces identically to $\top^{\mathbb{I}_j}$ (remark following Theorem `\label{t103}`). -/
theorem idealITopology_bot (R : U → U → Prop) (j : NbhdType) :
    idealITopology R ⊥ j = iTopology R j := by
  rw [idealITopology_eq, iTopology_eq, idealNbhdTopology_bot]
  congr 1
  ext s t
  simp

end NeighborhoodTopologies

end Papers.arxiv_2412_05284

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mohsin and Faik Mayah,
   "On δℙ-approximation Spaces", arXiv:2403.00654v1 (2024-03-01),
   https://arxiv.org/abs/2403.00654. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen
public import PaperLib.Topology.GeneralizedOpen.DeltaPreopen
public import PaperLib.Topology.GeneralizedOpen.EStarOpen
public import PaperLib.Topology.GeneralizedOpen.Preopen

/-!
# Core Definitions for $\delta\mathbb{P}$-Approximation Spaces (`arXiv:2403.00654v1`)

Formalizes the definitions from Sections 2–4 of Huda Mohsin and Faik Mayah, *"On
$\delta\mathbb{P}$-approximation Spaces"* (`arXiv:2403.00654v1`, `my_paper.tex`):

1. **Topological exactness and Pawlak rough sets**: topological exactness/roughness
   (`Papers.arxiv_2403_00654.IsTopoExact`, `Papers.arxiv_2403_00654.IsTopoRough`), Pawlak
   equivalence-class approximations (`Papers.arxiv_2403_00654.pawlakClass`,
   `Papers.arxiv_2403_00654.pawlakLower`, `Papers.arxiv_2403_00654.pawlakUpper`,
   positive/negative/boundary regions, accuracy measure `Papers.arxiv_2403_00654.pawlakAccuracy`,
   and definability classes `Papers.arxiv_2403_00654.PawlakRD`–`TUD`).
2. **Relation-generated approximation spaces**: right neighborhoods
   `Papers.arxiv_2403_00654.relRightNhd`, the subbase-generated topology
   `Papers.arxiv_2403_00654.relTopology`, the bundled space
   `Papers.arxiv_2403_00654.RelApproxSpace`, and equivalence with Pawlak approximations when `R` is
   an equivalence relation.
3. **Membership predicates, accuracy measures, rough inclusion, and exactness**:
   strong/weak, $\mathbb{P}$-strong/$\mathbb{P}$-weak, and
   $\delta\mathbb{P}$-strong/$\delta\mathbb{P}$-weak memberships; accuracy measures
   `Papers.arxiv_2403_00654.topoAccuracy`, `Papers.arxiv_2403_00654.preAccuracy`, and
   `Papers.arxiv_2403_00654.deltaPreAccuracy`; $\delta\mathbb{P}$-rough inclusion
   (`Papers.arxiv_2403_00654.DeltaPreRoughBottomSubset`,
   `Papers.arxiv_2403_00654.DeltaPreRoughTopSubset`,
   `Papers.arxiv_2403_00654.DeltaPreRoughSubset`); $\mathbb{P}$- and $\delta\mathbb{P}$-exactness
   and roughness; and the topological, $\mathbb{P}$-, and $\delta\mathbb{P}$-definability classes
   (`TopoRD`–`TopoTUD`, `PreRD`–`PreTUD`, `DeltaPreRD`–`DeltaPreTUD`).
4. **The 24 approximation regions**: all 24 regions dividing the universe relative to $S$
   (internal/external edges, boundaries, exteriors, and mixed approximation differences).

## Main declarations

- `Papers.arxiv_2403_00654.IsTopoExact`, `Papers.arxiv_2403_00654.IsTopoRough`
- `Papers.arxiv_2403_00654.pawlakClass`, `Papers.arxiv_2403_00654.pawlakLower`,
  `Papers.arxiv_2403_00654.pawlakUpper`, `Papers.arxiv_2403_00654.pawlakNeg`,
  `Papers.arxiv_2403_00654.pawlakPos`, `Papers.arxiv_2403_00654.pawlakBdry`,
  `Papers.arxiv_2403_00654.pawlakAccuracy`, `Papers.arxiv_2403_00654.PawlakRD`,
  `Papers.arxiv_2403_00654.PawlakIUD`, `Papers.arxiv_2403_00654.PawlakEUD`,
  `Papers.arxiv_2403_00654.PawlakTUD`
- `Papers.arxiv_2403_00654.relRightNhd`, `Papers.arxiv_2403_00654.relTopology`,
  `Papers.arxiv_2403_00654.RelApproxSpace`,
  `Papers.arxiv_2403_00654.interior_toTopology_eq_pawlakLower`,
  `Papers.arxiv_2403_00654.closure_toTopology_eq_pawlakUpper`
- `Papers.arxiv_2403_00654.StrongMem`, `Papers.arxiv_2403_00654.WeakMem`,
  `Papers.arxiv_2403_00654.PreStrongMem`, `Papers.arxiv_2403_00654.PreWeakMem`,
  `Papers.arxiv_2403_00654.DeltaPreStrongMem`, `Papers.arxiv_2403_00654.DeltaPreWeakMem`
- `Papers.arxiv_2403_00654.topoAccuracy`, `Papers.arxiv_2403_00654.preAccuracy`,
  `Papers.arxiv_2403_00654.deltaPreAccuracy`
- `Papers.arxiv_2403_00654.DeltaPreRoughBottomSubset`,
  `Papers.arxiv_2403_00654.DeltaPreRoughTopSubset`, `Papers.arxiv_2403_00654.DeltaPreRoughSubset`,
  `Papers.arxiv_2403_00654.IsPreExact`, `Papers.arxiv_2403_00654.IsPreRough`,
  `Papers.arxiv_2403_00654.IsDeltaPreExact`, `Papers.arxiv_2403_00654.IsDeltaPreRough`
- `Papers.arxiv_2403_00654.TopoRD`, `Papers.arxiv_2403_00654.TopoIUD`,
  `Papers.arxiv_2403_00654.TopoEUD`, `Papers.arxiv_2403_00654.TopoTUD`,
  `Papers.arxiv_2403_00654.PreRD`, `Papers.arxiv_2403_00654.PreIUD`,
  `Papers.arxiv_2403_00654.PreEUD`, `Papers.arxiv_2403_00654.PreTUD`,
  `Papers.arxiv_2403_00654.DeltaPreRD`, `Papers.arxiv_2403_00654.DeltaPreIUD`,
  `Papers.arxiv_2403_00654.DeltaPreEUD`, `Papers.arxiv_2403_00654.DeltaPreTUD`
- `Papers.arxiv_2403_00654.topoInternalEdg`, `Papers.arxiv_2403_00654.preInternalEdg`,
  `Papers.arxiv_2403_00654.deltaPreInternalEdg`, `Papers.arxiv_2403_00654.topoExternalEdg`,
  `Papers.arxiv_2403_00654.preExternalEdg`, `Papers.arxiv_2403_00654.deltaPreExternalEdg`,
  `Papers.arxiv_2403_00654.topoBdry`, `Papers.arxiv_2403_00654.preBdry`,
  `Papers.arxiv_2403_00654.deltaPreBdry`, `Papers.arxiv_2403_00654.topoExt`,
  `Papers.arxiv_2403_00654.preExt`, `Papers.arxiv_2403_00654.deltaPreExt`, and the twelve mixed
  difference regions (compiled Definition 19 / per-environment Definition 10 in `my_paper.tex`).

## Source correspondence

Formalizes definitions from `my_paper.tex` (`arXiv:2403.00654v1`):
- Section 2 (`my_paper.tex`, lines 90–138): `IsTopoExact`, `IsTopoRough` (Definitions 1, 3, and 4 /
  per-environment Definitions 1–3 and Lemma 5 / per-environment Lemma 1 are in
  `PaperLib.Topology.GeneralizedOpen`).
- Section 3 (`my_paper.tex`, lines 141–276): Pawlak approximations, Definitions 7, 9, 11, and 12
  (per-environment Definitions 4–7).
- Section 4 (`my_paper.tex`, lines 278–598): Definitions 16, 17, 19, 22, 27, 29, and 31
  (per-environment Definitions 8–14; Definition 19 / per-environment Definition 10 gives Regions
  1–24
  in `TwentyFourRegions`). Definition 31(1) (per-environment Definition 14(1)) uses
  `deltaPreClosure S ≠ Set.univ` in place of the source domain typo
  $\overline{\mathbb{R}}_{\delta\mathbb{P}}(X) \neq \mathbb{X}$; formal notes on this and other
  statement discrepancies are recorded in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2403_00654

open Set TopologicalSpace

section TopologicalExactness

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **topologically exact** if its boundary $b(s) = \overline{s}
\setminus \mathrm{int}(s)$ is empty. -/
def IsTopoExact (s : Set X) : Prop :=
  frontier s = ∅

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.IsTopoExact`. -/
lemma isTopoExact_def (s : Set X) : IsTopoExact s = (frontier s = ∅) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.IsTopoExact`. -/
@[simp, grind =]
lemma isTopoExact_iff {s : Set X} : IsTopoExact s ↔ frontier s = ∅ :=
  Iff.rfl

/-- A subset is topologically exact if and only if its closure equals its interior. -/
theorem isTopoExact_iff_closure_eq_interior {s : Set X} :
    IsTopoExact s ↔ closure s = interior s := by
  rw [isTopoExact_iff, frontier, Set.sdiff_eq_empty]
  exact ⟨fun h ↦ Subset.antisymm h interior_subset_closure, fun h ↦ h.subset⟩

/-- A subset is topologically exact if and only if it is clopen. -/
theorem isTopoExact_iff_isClopen {s : Set X} : IsTopoExact s ↔ IsClopen s := by
  rw [isTopoExact_iff_closure_eq_interior]
  constructor
  · intro h
    refine ⟨isClosed_of_closure_subset (h ▸ interior_subset), ?_⟩
    rw [← interior_eq_iff_isOpen]
    exact Subset.antisymm interior_subset (subset_closure.trans h.subset)
  · intro h
    rw [h.isClosed.closure_eq, h.isOpen.interior_eq]

/-- A subset $s \subseteq X$ is **topologically rough** if its boundary is nonempty. -/
def IsTopoRough (s : Set X) : Prop :=
  frontier s ≠ ∅

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.IsTopoRough`. -/
lemma isTopoRough_def (s : Set X) : IsTopoRough s = (frontier s ≠ ∅) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.IsTopoRough`. -/
@[simp, grind =]
lemma isTopoRough_iff {s : Set X} : IsTopoRough s ↔ frontier s ≠ ∅ :=
  Iff.rfl

/-- A subset is topologically rough if and only if it is not topologically exact. -/
theorem isTopoRough_iff_not_isTopoExact {s : Set X} :
    IsTopoRough s ↔ ¬ IsTopoExact s :=
  Iff.rfl

end TopologicalExactness

section Pawlak

variable {X : Type*}

/-- The equivalence class (granule) $\mathbb{R}_x = \{y \in X \mid x \mathrel{R} y\}$ of
$x \in X$ with respect to a binary relation $R$. -/
def pawlakClass (R : X → X → Prop) (x : X) : Set X :=
  {y : X | R x y}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakClass`. -/
lemma pawlakClass_def (R : X → X → Prop) (x : X) :
    pawlakClass R x = {y : X | R x y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.pawlakClass`. -/
@[simp, grind =]
lemma mem_pawlakClass_iff {R : X → X → Prop} {x y : X} :
    y ∈ pawlakClass R x ↔ R x y :=
  Iff.rfl

/-- Pawlak's lower approximation $\underline{\mathbb{R}}(S) = \{x \in X \mid \mathbb{R}_x
\subseteq S\}$. -/
def pawlakLower (R : X → X → Prop) (S : Set X) : Set X :=
  {x : X | pawlakClass R x ⊆ S}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakLower`. -/
lemma pawlakLower_def (R : X → X → Prop) (S : Set X) :
    pawlakLower R S = {x : X | pawlakClass R x ⊆ S} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.pawlakLower`. -/
@[simp, grind =]
lemma mem_pawlakLower_iff {R : X → X → Prop} {S : Set X} {x : X} :
    x ∈ pawlakLower R S ↔ pawlakClass R x ⊆ S :=
  Iff.rfl

/-- Pawlak's upper approximation $\overline{\mathbb{R}}(S) = \{x \in X \mid (\mathbb{R}_x \cap
S) \neq \emptyset\}$. -/
def pawlakUpper (R : X → X → Prop) (S : Set X) : Set X :=
  {x : X | (pawlakClass R x ∩ S).Nonempty}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakUpper`. -/
lemma pawlakUpper_def (R : X → X → Prop) (S : Set X) :
    pawlakUpper R S = {x : X | (pawlakClass R x ∩ S).Nonempty} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.pawlakUpper`. -/
@[simp, grind =]
lemma mem_pawlakUpper_iff {R : X → X → Prop} {S : Set X} {x : X} :
    x ∈ pawlakUpper R S ↔ (pawlakClass R x ∩ S).Nonempty :=
  Iff.rfl

/-- Pawlak's negative region $NEG_{\mathbb{R}}(S) = X \setminus \overline{\mathbb{R}}(S)$. -/
def pawlakNeg (R : X → X → Prop) (S : Set X) : Set X :=
  (pawlakUpper R S)ᶜ

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakNeg`. -/
lemma pawlakNeg_def (R : X → X → Prop) (S : Set X) :
    pawlakNeg R S = (pawlakUpper R S)ᶜ :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.pawlakNeg`. -/
@[simp, grind =]
lemma mem_pawlakNeg_iff {R : X → X → Prop} {S : Set X} {x : X} :
    x ∈ pawlakNeg R S ↔ x ∉ pawlakUpper R S :=
  Iff.rfl

/-- Pawlak's positive region $POS_{\mathbb{R}}(S) = \underline{\mathbb{R}}(S)$. -/
def pawlakPos (R : X → X → Prop) (S : Set X) : Set X :=
  pawlakLower R S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakPos`. -/
lemma pawlakPos_def (R : X → X → Prop) (S : Set X) :
    pawlakPos R S = pawlakLower R S :=
  rfl

/-- Simplification of `Papers.arxiv_2403_00654.pawlakPos` to `pawlakLower`. -/
@[simp, grind =]
lemma pawlakPos_eq {R : X → X → Prop} {S : Set X} :
    pawlakPos R S = pawlakLower R S :=
  rfl

/-- Pawlak's boundary region $BN_{\mathbb{R}}(S) = \overline{\mathbb{R}}(S) \setminus
\underline{\mathbb{R}}(S)$. -/
def pawlakBdry (R : X → X → Prop) (S : Set X) : Set X :=
  pawlakUpper R S \ pawlakLower R S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakBdry`. -/
lemma pawlakBdry_def (R : X → X → Prop) (S : Set X) :
    pawlakBdry R S = pawlakUpper R S \ pawlakLower R S :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.pawlakBdry`. -/
@[simp, grind =]
lemma mem_pawlakBdry_iff {R : X → X → Prop} {S : Set X} {x : X} :
    x ∈ pawlakBdry R S ↔ x ∈ pawlakUpper R S ∧ x ∉ pawlakLower R S :=
  Iff.rfl

/-- Pawlak's accuracy measure $\alpha_{\mathbb{R}}(S) = |\underline{\mathbb{R}}(S)| /
|\overline{\mathbb{R}}(S)|$. Intended for finite $X$ and nonempty $S$. -/
noncomputable def pawlakAccuracy (R : X → X → Prop) (S : Set X) : ℚ :=
  ((pawlakLower R S).ncard : ℚ) / ((pawlakUpper R S).ncard : ℚ)

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.pawlakAccuracy`. -/
lemma pawlakAccuracy_def (R : X → X → Prop) (S : Set X) :
    pawlakAccuracy R S = ((pawlakLower R S).ncard : ℚ) / ((pawlakUpper R S).ncard : ℚ) :=
  rfl

/-- Roughly $R$-definable subsets $RD(X)$. -/
def PawlakRD (R : X → X → Prop) : Set (Set X) :=
  {S : Set X | (pawlakLower R S).Nonempty ∧ pawlakUpper R S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PawlakRD`. -/
lemma pawlakRD_def (R : X → X → Prop) :
    PawlakRD R = {S : Set X | (pawlakLower R S).Nonempty ∧ pawlakUpper R S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PawlakRD`. -/
@[simp, grind =]
lemma mem_pawlakRD_iff {R : X → X → Prop} {S : Set X} :
    S ∈ PawlakRD R ↔ (pawlakLower R S).Nonempty ∧ pawlakUpper R S ≠ Set.univ :=
  Iff.rfl

/-- Internally $R$-undefinable subsets $IUD(X)$. -/
def PawlakIUD (R : X → X → Prop) : Set (Set X) :=
  {S : Set X | pawlakLower R S = ∅ ∧ pawlakUpper R S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PawlakIUD`. -/
lemma pawlakIUD_def (R : X → X → Prop) :
    PawlakIUD R = {S : Set X | pawlakLower R S = ∅ ∧ pawlakUpper R S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PawlakIUD`. -/
@[simp, grind =]
lemma mem_pawlakIUD_iff {R : X → X → Prop} {S : Set X} :
    S ∈ PawlakIUD R ↔ pawlakLower R S = ∅ ∧ pawlakUpper R S ≠ Set.univ :=
  Iff.rfl

/-- Externally $R$-undefinable subsets $EUD(X)$. -/
def PawlakEUD (R : X → X → Prop) : Set (Set X) :=
  {S : Set X | (pawlakLower R S).Nonempty ∧ pawlakUpper R S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PawlakEUD`. -/
lemma pawlakEUD_def (R : X → X → Prop) :
    PawlakEUD R = {S : Set X | (pawlakLower R S).Nonempty ∧ pawlakUpper R S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PawlakEUD`. -/
@[simp, grind =]
lemma mem_pawlakEUD_iff {R : X → X → Prop} {S : Set X} :
    S ∈ PawlakEUD R ↔ (pawlakLower R S).Nonempty ∧ pawlakUpper R S = Set.univ :=
  Iff.rfl

/-- Totally $R$-undefinable subsets $TUD(X)$. -/
def PawlakTUD (R : X → X → Prop) : Set (Set X) :=
  {S : Set X | pawlakLower R S = ∅ ∧ pawlakUpper R S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PawlakTUD`. -/
lemma pawlakTUD_def (R : X → X → Prop) :
    PawlakTUD R = {S : Set X | pawlakLower R S = ∅ ∧ pawlakUpper R S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PawlakTUD`. -/
@[simp, grind =]
lemma mem_pawlakTUD_iff {R : X → X → Prop} {S : Set X} :
    S ∈ PawlakTUD R ↔ pawlakLower R S = ∅ ∧ pawlakUpper R S = Set.univ :=
  Iff.rfl

end Pawlak

section RelationTopology

variable {X : Type*}

/-- The right neighborhood $xR = \{y \in X \mid x \mathrel{R} y\}$ determined by a binary
relation $R$ on $X$. -/
def relRightNhd (R : X → X → Prop) (x : X) : Set X :=
  {y : X | R x y}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.relRightNhd`. -/
lemma relRightNhd_def (R : X → X → Prop) (x : X) :
    relRightNhd R x = {y : X | R x y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.relRightNhd`. -/
@[simp, grind =]
lemma mem_relRightNhd_iff {R : X → X → Prop} {x y : X} :
    y ∈ relRightNhd R x ↔ R x y :=
  Iff.rfl

/-- The topology on $X$ generated by the subbase of right neighborhoods $\{xR \mid x \in X\}$. -/
@[instance_reducible]
def relTopology (R : X → X → Prop) : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range (relRightNhd R))

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.relTopology`. -/
lemma relTopology_def (R : X → X → Prop) :
    relTopology R = TopologicalSpace.generateFrom (Set.range (relRightNhd R)) :=
  rfl

/-- The relational approximation space $(X, \tau_R)$ built on `WithTopology X (relTopology R)`. -/
abbrev RelApproxSpace (X : Type*) (R : X → X → Prop) :=
  WithTopology X (relTopology R)

/-- Every right neighborhood `relRightNhd R x` is open in `RelApproxSpace X R`. -/
theorem isOpen_toTopology_relRightNhd (R : X → X → Prop) (x : X) :
    IsOpen (WithTopology.toTopology (relTopology R) '' relRightNhd R x) := by
  rw [WithTopology.image_toTopology, WithTopology.isOpen_iff]
  change (relTopology R).IsOpen (WithTopology.toTopology (relTopology R) ⁻¹'
    (WithTopology.ofTopology ⁻¹' relRightNhd R x))
  have hpre : WithTopology.toTopology (relTopology R) ⁻¹'
      (WithTopology.ofTopology ⁻¹' relRightNhd R x) = relRightNhd R x := rfl
  rw [hpre, relTopology_def]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

/-- Characterization of openness in `RelApproxSpace X R` via `TopologicalSpace.GenerateOpen`. -/
theorem isOpen_relApproxSpace_iff {R : X → X → Prop} {U : Set (RelApproxSpace X R)} :
    IsOpen U ↔ TopologicalSpace.GenerateOpen (Set.range (relRightNhd R))
      (WithTopology.toTopology (relTopology R) ⁻¹' U) :=
  Iff.rfl

/-- For an equivalence relation $R$, a subset of `RelApproxSpace X R` is open if and only if it
is saturated with respect to `relRightNhd R`. -/
theorem isOpen_relApproxSpace_iff_of_equivalence {R : X → X → Prop} (hR : Equivalence R)
    {U : Set (RelApproxSpace X R)} :
    IsOpen U ↔ ∀ x ∈ WithTopology.toTopology (relTopology R) ⁻¹' U,
      relRightNhd R x ⊆ WithTopology.toTopology (relTopology R) ⁻¹' U := by
  rw [isOpen_relApproxSpace_iff]
  constructor
  · intro hU
    have hgen : ∀ V : Set X,
        TopologicalSpace.GenerateOpen (Set.range (relRightNhd R)) V →
          ∀ x ∈ V, relRightNhd R x ⊆ V := by
      intro V hV
      induction hV with
      | basic s hs =>
        obtain ⟨a, rfl⟩ := hs
        intro x hx y hy
        exact hR.trans hx hy
      | univ => intro _ _ _ _; trivial
      | inter s t _ _ ihs iht =>
        intro x ⟨hxs, hxt⟩
        exact subset_inter (ihs x hxs) (iht x hxt)
      | sUnion S _ ihS =>
        intro x ⟨s, hsS, hxs⟩
        exact (ihS s hsS x hxs).trans (subset_sUnion_of_mem hsS)
    exact hgen _ hU
  · intro hsat
    let V : Set (RelApproxSpace X R) :=
      ⋃ x ∈ WithTopology.toTopology (relTopology R) ⁻¹' U,
        WithTopology.toTopology (relTopology R) '' relRightNhd R x
    have hVopen : IsOpen V :=
      isOpen_biUnion fun x _ ↦ isOpen_toTopology_relRightNhd R x
    have hVU : V = U := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, ⟨y, hyx, hyz⟩⟩ := by
          simpa only [V, mem_iUnion] using hz
        rw [← hyz]
        exact hsat x hx hyx
      · intro hz
        refine Set.mem_iUnion₂.mpr ⟨z.ofTopology, ?_, z.ofTopology, hR.refl _, ?_⟩
        · simpa only [mem_preimage, WithTopology.toTopology_ofTopology] using hz
        · exact WithTopology.toTopology_ofTopology (relTopology R) z
    rw [hVU] at hVopen
    exact (isOpen_relApproxSpace_iff.mp hVopen)

/-- For an equivalence relation $R$, every open subset of `RelApproxSpace X R` is clopen. -/
theorem isClopen_of_isOpen_relApproxSpace {R : X → X → Prop} (hR : Equivalence R)
    {U : Set (RelApproxSpace X R)} (hU : IsOpen U) : IsClopen U := by
  refine ⟨?_, hU⟩
  rw [← isOpen_compl_iff, isOpen_relApproxSpace_iff_of_equivalence hR]
  intro x hx y hy hyU
  have hx' : x ∈ WithTopology.toTopology (relTopology R) ⁻¹' U :=
    (isOpen_relApproxSpace_iff_of_equivalence hR).mp hU y hyU (hR.symm hy)
  exact hx hx'

/-- For an equivalence relation $R$, topological interior in `RelApproxSpace X R` coincides with
Pawlak's lower approximation. -/
theorem interior_toTopology_eq_pawlakLower {R : X → X → Prop} (hR : Equivalence R)
    (S : Set X) :
    interior (WithTopology.toTopology (relTopology R) '' S) =
      WithTopology.toTopology (relTopology R) '' pawlakLower R S := by
  ext z
  rw [WithTopology.image_toTopology, WithTopology.image_toTopology, mem_preimage,
    mem_pawlakLower_iff]
  constructor
  · intro hz
    have hopen : IsOpen (interior (WithTopology.ofTopology ⁻¹' S : Set (RelApproxSpace X R))) :=
      isOpen_interior
    have hsub := ((isOpen_relApproxSpace_iff_of_equivalence hR).mp hopen z.ofTopology
      (by simpa only [mem_preimage, WithTopology.toTopology_ofTopology] using hz)).trans
      (by
        intro y hy
        have hy' : WithTopology.toTopology (relTopology R) y ∈
            interior (WithTopology.ofTopology ⁻¹' S : Set (RelApproxSpace X R)) := hy
        exact @interior_subset (RelApproxSpace X R) _ _ _ hy')
    exact hsub
  · intro hz
    let U : Set (RelApproxSpace X R) :=
      WithTopology.toTopology (relTopology R) '' pawlakClass R z.ofTopology
    have hUopen : IsOpen U := isOpen_toTopology_relRightNhd R z.ofTopology
    have hUsub : U ⊆ WithTopology.ofTopology ⁻¹' S := by
      rintro w ⟨y, hy, rfl⟩
      exact hz hy
    have hzU : z ∈ U :=
      ⟨z.ofTopology, hR.refl _, WithTopology.toTopology_ofTopology (relTopology R) z⟩
    exact interior_maximal hUsub hUopen hzU

/-- For an equivalence relation $R$, topological closure in `RelApproxSpace X R` coincides with
Pawlak's upper approximation. -/
theorem closure_toTopology_eq_pawlakUpper {R : X → X → Prop} (hR : Equivalence R)
    (S : Set X) :
    closure (WithTopology.toTopology (relTopology R) '' S) =
      WithTopology.toTopology (relTopology R) '' pawlakUpper R S := by
  have hc : (WithTopology.toTopology (relTopology R) '' S)ᶜ =
      WithTopology.toTopology (relTopology R) '' Sᶜ := by
    ext z
    simp only [mem_compl_iff, WithTopology.image_toTopology, mem_preimage]
  have hlow := congrArg compl (interior_toTopology_eq_pawlakLower hR Sᶜ)
  rw [← hc, interior_compl, compl_compl] at hlow
  rw [hlow]
  ext z
  simp only [mem_compl_iff, WithTopology.image_toTopology, mem_preimage, mem_pawlakLower_iff,
    mem_pawlakUpper_iff, pawlakClass_def]
  rw [Set.not_subset]
  constructor
  · rintro ⟨y, hy, hyS⟩
    exact ⟨y, hy, not_notMem.mp hyS⟩
  · rintro ⟨y, hy, hyS⟩
    exact ⟨y, hy, fun hc ↦ hc hyS⟩

end RelationTopology

section Memberships

variable {X : Type*} [TopologicalSpace X]

/-- Strong membership $y \underline{\in} S$: $y \in \mathrm{int}(S)$. -/
def StrongMem (y : X) (S : Set X) : Prop :=
  y ∈ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.StrongMem`. -/
lemma strongMem_def (y : X) (S : Set X) : StrongMem y S = (y ∈ interior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.StrongMem`. -/
@[simp, grind =]
lemma strongMem_iff {y : X} {S : Set X} : StrongMem y S ↔ y ∈ interior S :=
  Iff.rfl

/-- Weak membership $y \overline{\in} S$: $y \in \overline{S}$. -/
def WeakMem (y : X) (S : Set X) : Prop :=
  y ∈ closure S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.WeakMem`. -/
lemma weakMem_def (y : X) (S : Set X) : WeakMem y S = (y ∈ closure S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.WeakMem`. -/
@[simp, grind =]
lemma weakMem_iff {y : X} {S : Set X} : WeakMem y S ↔ y ∈ closure S :=
  Iff.rfl

/-- $\mathbb{P}$-strong membership $y \underline{\in}_{\mathbb{P}} S$:
$y \in \mathbb{P}\mathrm{int}(S)$. -/
def PreStrongMem (y : X) (S : Set X) : Prop :=
  y ∈ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PreStrongMem`. -/
lemma preStrongMem_def (y : X) (S : Set X) : PreStrongMem y S = (y ∈ preInterior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.PreStrongMem`. -/
@[simp, grind =]
lemma preStrongMem_iff {y : X} {S : Set X} : PreStrongMem y S ↔ y ∈ preInterior S :=
  Iff.rfl

/-- $\mathbb{P}$-weak membership $y \overline{\in}_{\mathbb{P}} S$:
$y \in \mathbb{P}\mathrm{cl}(S)$. -/
def PreWeakMem (y : X) (S : Set X) : Prop :=
  y ∈ preClosure S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PreWeakMem`. -/
lemma preWeakMem_def (y : X) (S : Set X) : PreWeakMem y S = (y ∈ preClosure S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.PreWeakMem`. -/
@[simp, grind =]
lemma preWeakMem_iff {y : X} {S : Set X} : PreWeakMem y S ↔ y ∈ preClosure S :=
  Iff.rfl

/-- $\delta\mathbb{P}$-strong membership $y \underline{\in}_{\delta\mathbb{P}} S$:
$y \in \mathbb{P}\mathrm{int}_\delta(S)$. -/
def DeltaPreStrongMem (y : X) (S : Set X) : Prop :=
  y ∈ deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreStrongMem`. -/
lemma deltaPreStrongMem_def (y : X) (S : Set X) :
    DeltaPreStrongMem y S = (y ∈ deltaPreInterior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.DeltaPreStrongMem`. -/
@[simp, grind =]
lemma deltaPreStrongMem_iff {y : X} {S : Set X} :
    DeltaPreStrongMem y S ↔ y ∈ deltaPreInterior S :=
  Iff.rfl

/-- $\delta\mathbb{P}$-weak membership $y \overline{\in}_{\delta\mathbb{P}} S$:
$y \in \mathbb{P}\mathrm{cl}_\delta(S)$. -/
def DeltaPreWeakMem (y : X) (S : Set X) : Prop :=
  y ∈ deltaPreClosure S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreWeakMem`. -/
lemma deltaPreWeakMem_def (y : X) (S : Set X) :
    DeltaPreWeakMem y S = (y ∈ deltaPreClosure S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.DeltaPreWeakMem`. -/
@[simp, grind =]
lemma deltaPreWeakMem_iff {y : X} {S : Set X} :
    DeltaPreWeakMem y S ↔ y ∈ deltaPreClosure S :=
  Iff.rfl

end Memberships

section AccuracyAndInclusion

variable {X : Type*} [TopologicalSpace X]

/-- Topological accuracy measure $|\mathrm{int}(S)| / |\overline{S}|$. Intended for finite
spaces and nonempty $S$. -/
noncomputable def topoAccuracy (S : Set X) : ℚ :=
  ((interior S).ncard : ℚ) / ((closure S).ncard : ℚ)

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoAccuracy`. -/
lemma topoAccuracy_def (S : Set X) :
    topoAccuracy S = ((interior S).ncard : ℚ) / ((closure S).ncard : ℚ) :=
  rfl

/-- $\mathbb{P}$-accuracy measure $|\mathbb{P}\mathrm{int}(S)| / |\mathbb{P}\mathrm{cl}(S)|$.
Intended for finite spaces and nonempty $S$. -/
noncomputable def preAccuracy (S : Set X) : ℚ :=
  ((preInterior S).ncard : ℚ) / ((preClosure S).ncard : ℚ)

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preAccuracy`. -/
lemma preAccuracy_def (S : Set X) :
    preAccuracy S = ((preInterior S).ncard : ℚ) / ((preClosure S).ncard : ℚ) :=
  rfl

/-- $\delta\mathbb{P}$-accuracy measure
$|\mathbb{P}\mathrm{int}_\delta(S)| / |\mathbb{P}\mathrm{cl}_\delta(S)|$. Intended for finite
spaces and nonempty $S$. -/
noncomputable def deltaPreAccuracy (S : Set X) : ℚ :=
  ((deltaPreInterior S).ncard : ℚ) / ((deltaPreClosure S).ncard : ℚ)

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreAccuracy`. -/
lemma deltaPreAccuracy_def (S : Set X) :
    deltaPreAccuracy S = ((deltaPreInterior S).ncard : ℚ) / ((deltaPreClosure S).ncard : ℚ) :=
  rfl

/-- $S$ is $\delta\mathbb{P}$-roughly bottom included in $N$ if
$\mathbb{P}\mathrm{int}_\delta(S) \subseteq \mathbb{P}\mathrm{int}_\delta(N)$. -/
def DeltaPreRoughBottomSubset (S N : Set X) : Prop :=
  deltaPreInterior S ⊆ deltaPreInterior N

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreRoughBottomSubset`. -/
lemma deltaPreRoughBottomSubset_def (S N : Set X) :
    DeltaPreRoughBottomSubset S N = (deltaPreInterior S ⊆ deltaPreInterior N) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.DeltaPreRoughBottomSubset`. -/
@[simp, grind =]
lemma deltaPreRoughBottomSubset_iff {S N : Set X} :
    DeltaPreRoughBottomSubset S N ↔ deltaPreInterior S ⊆ deltaPreInterior N :=
  Iff.rfl

/-- $S$ is $\delta\mathbb{P}$-roughly top included in $N$ if
$\mathbb{P}\mathrm{cl}_\delta(S) \subseteq \mathbb{P}\mathrm{cl}_\delta(N)$. -/
def DeltaPreRoughTopSubset (S N : Set X) : Prop :=
  deltaPreClosure S ⊆ deltaPreClosure N

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreRoughTopSubset`. -/
lemma deltaPreRoughTopSubset_def (S N : Set X) :
    DeltaPreRoughTopSubset S N = (deltaPreClosure S ⊆ deltaPreClosure N) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.DeltaPreRoughTopSubset`. -/
@[simp, grind =]
lemma deltaPreRoughTopSubset_iff {S N : Set X} :
    DeltaPreRoughTopSubset S N ↔ deltaPreClosure S ⊆ deltaPreClosure N :=
  Iff.rfl

/-- $S$ is $\delta\mathbb{P}$-roughly included in $N$ if both
$\mathbb{P}\mathrm{int}_\delta(S) \subseteq \mathbb{P}\mathrm{int}_\delta(N)$ and
$\mathbb{P}\mathrm{cl}_\delta(S) \subseteq \mathbb{P}\mathrm{cl}_\delta(N)$. -/
def DeltaPreRoughSubset (S N : Set X) : Prop :=
  DeltaPreRoughBottomSubset S N ∧ DeltaPreRoughTopSubset S N

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreRoughSubset`. -/
lemma deltaPreRoughSubset_def (S N : Set X) :
    DeltaPreRoughSubset S N = (DeltaPreRoughBottomSubset S N ∧ DeltaPreRoughTopSubset S N) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.DeltaPreRoughSubset`. -/
@[simp, grind =]
lemma deltaPreRoughSubset_iff {S N : Set X} :
    DeltaPreRoughSubset S N ↔
      deltaPreInterior S ⊆ deltaPreInterior N ∧ deltaPreClosure S ⊆ deltaPreClosure N :=
  Iff.rfl

end AccuracyAndInclusion

section ExactnessAndDefinability

variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is **$\mathbb{P}$-exact** ($\mathbb{R}_{\mathbb{P}}$-definable)
if $\mathbb{P}\mathrm{cl}(S) = \mathbb{P}\mathrm{int}(S)$. -/
def IsPreExact (S : Set X) : Prop :=
  preClosure S = preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.IsPreExact`. -/
lemma isPreExact_def (S : Set X) :
    IsPreExact S = (preClosure S = preInterior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.IsPreExact`. -/
@[simp, grind =]
lemma isPreExact_iff {S : Set X} :
    IsPreExact S ↔ preClosure S = preInterior S :=
  Iff.rfl

/-- A subset is $\mathbb{P}$-exact if and only if it is both preopen and preclosed. -/
theorem isPreExact_iff_isPreopen_and_isPreclosed {S : Set X} :
    IsPreExact S ↔ IsPreopen S ∧ IsPreclosed S := by
  rw [isPreExact_iff, ← preInterior_eq_self_iff, ← preClosure_eq_self_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.2.trans h.1.symm⟩
  have h1 : preClosure S ⊆ S := h ▸ preInterior_subset
  have h2 : S ⊆ preInterior S := h ▸ subset_preClosure
  exact ⟨Subset.antisymm preInterior_subset h2, Subset.antisymm h1 subset_preClosure⟩

/-- A subset $S \subseteq X$ is **$\mathbb{P}$-rough** if
$\mathbb{P}\mathrm{cl}(S) \neq \mathbb{P}\mathrm{int}(S)$. -/
def IsPreRough (S : Set X) : Prop :=
  preClosure S ≠ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.IsPreRough`. -/
lemma isPreRough_def (S : Set X) :
    IsPreRough S = (preClosure S ≠ preInterior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.IsPreRough`. -/
@[simp, grind =]
lemma isPreRough_iff {S : Set X} :
    IsPreRough S ↔ preClosure S ≠ preInterior S :=
  Iff.rfl

/-- A subset $S \subseteq X$ is **$\delta\mathbb{P}$-exact**
($\mathbb{R}_{\delta\mathbb{P}}$-definable) if
$\mathbb{P}\mathrm{cl}_\delta(S) = \mathbb{P}\mathrm{int}_\delta(S)$. -/
def IsDeltaPreExact (S : Set X) : Prop :=
  deltaPreClosure S = deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.IsDeltaPreExact`. -/
lemma isDeltaPreExact_def (S : Set X) :
    IsDeltaPreExact S = (deltaPreClosure S = deltaPreInterior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.IsDeltaPreExact`. -/
@[simp, grind =]
lemma isDeltaPreExact_iff {S : Set X} :
    IsDeltaPreExact S ↔ deltaPreClosure S = deltaPreInterior S :=
  Iff.rfl

/-- A subset is $\delta\mathbb{P}$-exact if and only if it is both $\delta$-preopen and
$\delta$-preclosed. -/
theorem isDeltaPreExact_iff_isDeltaPreopen_and_isDeltaPreclosed {S : Set X} :
    IsDeltaPreExact S ↔ IsDeltaPreopen S ∧ IsDeltaPreclosed S := by
  rw [isDeltaPreExact_iff, ← deltaPreInterior_eq_self_iff, ← deltaPreClosure_eq_self_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.2.trans h.1.symm⟩
  have h1 : deltaPreClosure S ⊆ S := h ▸ deltaPreInterior_subset
  have h2 : S ⊆ deltaPreInterior S := h ▸ subset_deltaPreClosure
  exact ⟨Subset.antisymm deltaPreInterior_subset h2,
    Subset.antisymm h1 subset_deltaPreClosure⟩

/-- A subset $S \subseteq X$ is **$\delta\mathbb{P}$-rough** if
$\mathbb{P}\mathrm{cl}_\delta(S) \neq \mathbb{P}\mathrm{int}_\delta(S)$. -/
def IsDeltaPreRough (S : Set X) : Prop :=
  deltaPreClosure S ≠ deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.IsDeltaPreRough`. -/
lemma isDeltaPreRough_def (S : Set X) :
    IsDeltaPreRough S = (deltaPreClosure S ≠ deltaPreInterior S) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2403_00654.IsDeltaPreRough`. -/
@[simp, grind =]
lemma isDeltaPreRough_iff {S : Set X} :
    IsDeltaPreRough S ↔ deltaPreClosure S ≠ deltaPreInterior S :=
  Iff.rfl

end ExactnessAndDefinability

section DefinabilityClasses

/-- Topologically roughly definable subsets $RD(X)$. -/
def TopoRD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | (interior S).Nonempty ∧ closure S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.TopoRD`. -/
lemma topoRD_def (X : Type*) [TopologicalSpace X] :
    TopoRD X = {S : Set X | (interior S).Nonempty ∧ closure S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.TopoRD`. -/
@[simp, grind =]
lemma mem_topoRD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ TopoRD X ↔ (interior S).Nonempty ∧ closure S ≠ Set.univ :=
  Iff.rfl

/-- Topologically internally undefinable subsets $IUD(X)$. -/
def TopoIUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | interior S = ∅ ∧ closure S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.TopoIUD`. -/
lemma topoIUD_def (X : Type*) [TopologicalSpace X] :
    TopoIUD X = {S : Set X | interior S = ∅ ∧ closure S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.TopoIUD`. -/
@[simp, grind =]
lemma mem_topoIUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ TopoIUD X ↔ interior S = ∅ ∧ closure S ≠ Set.univ :=
  Iff.rfl

/-- Topologically externally undefinable subsets $EUD(X)$. -/
def TopoEUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | (interior S).Nonempty ∧ closure S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.TopoEUD`. -/
lemma topoEUD_def (X : Type*) [TopologicalSpace X] :
    TopoEUD X = {S : Set X | (interior S).Nonempty ∧ closure S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.TopoEUD`. -/
@[simp, grind =]
lemma mem_topoEUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ TopoEUD X ↔ (interior S).Nonempty ∧ closure S = Set.univ :=
  Iff.rfl

/-- Topologically totally undefinable subsets $TUD(X)$. -/
def TopoTUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | interior S = ∅ ∧ closure S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.TopoTUD`. -/
lemma topoTUD_def (X : Type*) [TopologicalSpace X] :
    TopoTUD X = {S : Set X | interior S = ∅ ∧ closure S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.TopoTUD`. -/
@[simp, grind =]
lemma mem_topoTUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ TopoTUD X ↔ interior S = ∅ ∧ closure S = Set.univ :=
  Iff.rfl

/-- Roughly $\mathbb{P}$-definable subsets $\mathbb{P}RD(X)$. -/
def PreRD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | (preInterior S).Nonempty ∧ preClosure S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PreRD`. -/
lemma preRD_def (X : Type*) [TopologicalSpace X] :
    PreRD X = {S : Set X | (preInterior S).Nonempty ∧ preClosure S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PreRD`. -/
@[simp, grind =]
lemma mem_preRD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ PreRD X ↔ (preInterior S).Nonempty ∧ preClosure S ≠ Set.univ :=
  Iff.rfl

/-- Internally $\mathbb{P}$-undefinable subsets $\mathbb{P}IUD(X)$. -/
def PreIUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | preInterior S = ∅ ∧ preClosure S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PreIUD`. -/
lemma preIUD_def (X : Type*) [TopologicalSpace X] :
    PreIUD X = {S : Set X | preInterior S = ∅ ∧ preClosure S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PreIUD`. -/
@[simp, grind =]
lemma mem_preIUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ PreIUD X ↔ preInterior S = ∅ ∧ preClosure S ≠ Set.univ :=
  Iff.rfl

/-- Externally $\mathbb{P}$-undefinable subsets $\mathbb{P}EUD(X)$. -/
def PreEUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | (preInterior S).Nonempty ∧ preClosure S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PreEUD`. -/
lemma preEUD_def (X : Type*) [TopologicalSpace X] :
    PreEUD X = {S : Set X | (preInterior S).Nonempty ∧ preClosure S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PreEUD`. -/
@[simp, grind =]
lemma mem_preEUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ PreEUD X ↔ (preInterior S).Nonempty ∧ preClosure S = Set.univ :=
  Iff.rfl

/-- Totally $\mathbb{P}$-undefinable subsets $\mathbb{P}TUD(X)$. -/
def PreTUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | preInterior S = ∅ ∧ preClosure S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.PreTUD`. -/
lemma preTUD_def (X : Type*) [TopologicalSpace X] :
    PreTUD X = {S : Set X | preInterior S = ∅ ∧ preClosure S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.PreTUD`. -/
@[simp, grind =]
lemma mem_preTUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ PreTUD X ↔ preInterior S = ∅ ∧ preClosure S = Set.univ :=
  Iff.rfl

/-- Roughly $\delta\mathbb{P}$-definable subsets $\delta\mathbb{P}RD(X)$. -/
def DeltaPreRD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | (deltaPreInterior S).Nonempty ∧ deltaPreClosure S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreRD`. -/
lemma deltaPreRD_def (X : Type*) [TopologicalSpace X] :
    DeltaPreRD X = {S : Set X | (deltaPreInterior S).Nonempty ∧ deltaPreClosure S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.DeltaPreRD`. -/
@[simp, grind =]
lemma mem_deltaPreRD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ DeltaPreRD X ↔ (deltaPreInterior S).Nonempty ∧ deltaPreClosure S ≠ Set.univ :=
  Iff.rfl

/-- Internally $\delta\mathbb{P}$-undefinable subsets $\delta\mathbb{P}IUD(X)$. -/
def DeltaPreIUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | deltaPreInterior S = ∅ ∧ deltaPreClosure S ≠ Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreIUD`. -/
lemma deltaPreIUD_def (X : Type*) [TopologicalSpace X] :
    DeltaPreIUD X = {S : Set X | deltaPreInterior S = ∅ ∧ deltaPreClosure S ≠ Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.DeltaPreIUD`. -/
@[simp, grind =]
lemma mem_deltaPreIUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ DeltaPreIUD X ↔ deltaPreInterior S = ∅ ∧ deltaPreClosure S ≠ Set.univ :=
  Iff.rfl

/-- Externally $\delta\mathbb{P}$-undefinable subsets $\delta\mathbb{P}EUD(X)$. -/
def DeltaPreEUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | (deltaPreInterior S).Nonempty ∧ deltaPreClosure S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreEUD`. -/
lemma deltaPreEUD_def (X : Type*) [TopologicalSpace X] :
    DeltaPreEUD X = {S : Set X | (deltaPreInterior S).Nonempty ∧ deltaPreClosure S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.DeltaPreEUD`. -/
@[simp, grind =]
lemma mem_deltaPreEUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ DeltaPreEUD X ↔ (deltaPreInterior S).Nonempty ∧ deltaPreClosure S = Set.univ :=
  Iff.rfl

/-- Totally $\delta\mathbb{P}$-undefinable subsets $\delta\mathbb{P}TUD(X)$. -/
def DeltaPreTUD (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {S : Set X | deltaPreInterior S = ∅ ∧ deltaPreClosure S = Set.univ}

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.DeltaPreTUD`. -/
lemma deltaPreTUD_def (X : Type*) [TopologicalSpace X] :
    DeltaPreTUD X = {S : Set X | deltaPreInterior S = ∅ ∧ deltaPreClosure S = Set.univ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2403_00654.DeltaPreTUD`. -/
@[simp, grind =]
lemma mem_deltaPreTUD_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ DeltaPreTUD X ↔ deltaPreInterior S = ∅ ∧ deltaPreClosure S = Set.univ :=
  Iff.rfl

end DefinabilityClasses

section TwentyFourRegions

variable {X : Type*} [TopologicalSpace X]

/-- Topological internal edge $\underline{Edg}(S) = S \setminus \mathrm{int}(S)$. -/
def topoInternalEdg (S : Set X) : Set X := S \ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoInternalEdg`. -/
lemma topoInternalEdg_def (S : Set X) : topoInternalEdg S = S \ interior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoInternalEdg`. -/
@[simp, grind =]
lemma topoInternalEdg_eq (S : Set X) : topoInternalEdg S = S \ interior S := rfl

/-- $\mathbb{P}$-internal edge $\mathbb{P}\underline{Edg}(S) =
S \setminus \mathbb{P}\mathrm{int}(S)$. -/
def preInternalEdg (S : Set X) : Set X := S \ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preInternalEdg`. -/
lemma preInternalEdg_def (S : Set X) : preInternalEdg S = S \ preInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preInternalEdg`. -/
@[simp, grind =]
lemma preInternalEdg_eq (S : Set X) : preInternalEdg S = S \ preInterior S := rfl

/-- $\delta\mathbb{P}$-internal edge $\delta\mathbb{P}\underline{Edg}(S) =
S \setminus \mathbb{P}\mathrm{int}_\delta(S)$. -/
def deltaPreInternalEdg (S : Set X) : Set X := S \ deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreInternalEdg`. -/
lemma deltaPreInternalEdg_def (S : Set X) :
    deltaPreInternalEdg S = S \ deltaPreInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreInternalEdg`. -/
@[simp, grind =]
lemma deltaPreInternalEdg_eq (S : Set X) :
    deltaPreInternalEdg S = S \ deltaPreInterior S := rfl

/-- Topological external edge $\overline{Edg}(S) = \overline{S} \setminus S$. -/
def topoExternalEdg (S : Set X) : Set X := closure S \ S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoExternalEdg`. -/
lemma topoExternalEdg_def (S : Set X) : topoExternalEdg S = closure S \ S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoExternalEdg`. -/
@[simp, grind =]
lemma topoExternalEdg_eq (S : Set X) : topoExternalEdg S = closure S \ S := rfl

/-- $\mathbb{P}$-external edge $\mathbb{P}\overline{Edg}(S) =
\mathbb{P}\mathrm{cl}(S) \setminus S$. -/
def preExternalEdg (S : Set X) : Set X := preClosure S \ S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preExternalEdg`. -/
lemma preExternalEdg_def (S : Set X) : preExternalEdg S = preClosure S \ S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preExternalEdg`. -/
@[simp, grind =]
lemma preExternalEdg_eq (S : Set X) : preExternalEdg S = preClosure S \ S := rfl

/-- $\delta\mathbb{P}$-external edge $\delta\mathbb{P}\overline{Edg}(S) =
\mathbb{P}\mathrm{cl}_\delta(S) \setminus S$. -/
def deltaPreExternalEdg (S : Set X) : Set X := deltaPreClosure S \ S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreExternalEdg`. -/
lemma deltaPreExternalEdg_def (S : Set X) :
    deltaPreExternalEdg S = deltaPreClosure S \ S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreExternalEdg`. -/
@[simp, grind =]
lemma deltaPreExternalEdg_eq (S : Set X) :
    deltaPreExternalEdg S = deltaPreClosure S \ S := rfl

/-- Topological boundary $b(S) = \overline{S} \setminus \mathrm{int}(S)$. -/
def topoBdry (S : Set X) : Set X := closure S \ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoBdry`. -/
lemma topoBdry_def (S : Set X) : topoBdry S = closure S \ interior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoBdry`. -/
@[simp, grind =]
lemma topoBdry_eq (S : Set X) : topoBdry S = closure S \ interior S := rfl

/-- $\mathbb{P}$-boundary $\mathbb{P}b(S) =
\mathbb{P}\mathrm{cl}(S) \setminus \mathbb{P}\mathrm{int}(S)$. -/
def preBdry (S : Set X) : Set X := preClosure S \ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preBdry`. -/
lemma preBdry_def (S : Set X) : preBdry S = preClosure S \ preInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preBdry`. -/
@[simp, grind =]
lemma preBdry_eq (S : Set X) : preBdry S = preClosure S \ preInterior S := rfl

/-- $\delta\mathbb{P}$-boundary $\delta\mathbb{P}b(S) =
\mathbb{P}\mathrm{cl}_\delta(S) \setminus \mathbb{P}\mathrm{int}_\delta(S)$. -/
def deltaPreBdry (S : Set X) : Set X := deltaPreClosure S \ deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreBdry`. -/
lemma deltaPreBdry_def (S : Set X) :
    deltaPreBdry S = deltaPreClosure S \ deltaPreInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreBdry`. -/
@[simp, grind =]
lemma deltaPreBdry_eq (S : Set X) :
    deltaPreBdry S = deltaPreClosure S \ deltaPreInterior S := rfl

/-- Topological exterior $\mathrm{ext}(S) = (\overline{S})^c$. -/
def topoExt (S : Set X) : Set X := (closure S)ᶜ

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoExt`. -/
lemma topoExt_def (S : Set X) : topoExt S = (closure S)ᶜ := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoExt`. -/
@[simp, grind =]
lemma topoExt_eq (S : Set X) : topoExt S = (closure S)ᶜ := rfl

/-- $\mathbb{P}$-exterior $\mathbb{P}\mathrm{ext}(S) = (\mathbb{P}\mathrm{cl}(S))^c$. -/
def preExt (S : Set X) : Set X := (preClosure S)ᶜ

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preExt`. -/
lemma preExt_def (S : Set X) : preExt S = (preClosure S)ᶜ := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preExt`. -/
@[simp, grind =]
lemma preExt_eq (S : Set X) : preExt S = (preClosure S)ᶜ := rfl

/-- $\delta\mathbb{P}$-exterior $\delta\mathbb{P}\mathrm{ext}(S) =
(\mathbb{P}\mathrm{cl}_\delta(S))^c$. -/
def deltaPreExt (S : Set X) : Set X := (deltaPreClosure S)ᶜ

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreExt`. -/
lemma deltaPreExt_def (S : Set X) : deltaPreExt S = (deltaPreClosure S)ᶜ := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreExt`. -/
@[simp, grind =]
lemma deltaPreExt_eq (S : Set X) : deltaPreExt S = (deltaPreClosure S)ᶜ := rfl

/-- Upper topological closure minus $\mathbb{P}$-lower approximation:
$\overline{S} \setminus \mathbb{P}\mathrm{int}(S)$. -/
def topoUpperPreLowerDiff (S : Set X) : Set X := closure S \ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoUpperPreLowerDiff`. -/
lemma topoUpperPreLowerDiff_def (S : Set X) :
    topoUpperPreLowerDiff S = closure S \ preInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoUpperPreLowerDiff`. -/
@[simp, grind =]
lemma topoUpperPreLowerDiff_eq (S : Set X) :
    topoUpperPreLowerDiff S = closure S \ preInterior S := rfl

/-- Upper topological closure minus $\delta\mathbb{P}$-lower approximation:
$\overline{S} \setminus \mathbb{P}\mathrm{int}_\delta(S)$. -/
def topoUpperDeltaPreLowerDiff (S : Set X) : Set X := closure S \ deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoUpperDeltaPreLowerDiff`. -/
lemma topoUpperDeltaPreLowerDiff_def (S : Set X) :
    topoUpperDeltaPreLowerDiff S = closure S \ deltaPreInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoUpperDeltaPreLowerDiff`. -/
@[simp, grind =]
lemma topoUpperDeltaPreLowerDiff_eq (S : Set X) :
    topoUpperDeltaPreLowerDiff S = closure S \ deltaPreInterior S := rfl

/-- Upper topological closure minus $\delta\mathbb{P}$-upper approximation:
$\overline{S} \setminus \mathbb{P}\mathrm{cl}_\delta(S)$. -/
def topoUpperDeltaPreUpperDiff (S : Set X) : Set X := closure S \ deltaPreClosure S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoUpperDeltaPreUpperDiff`. -/
lemma topoUpperDeltaPreUpperDiff_def (S : Set X) :
    topoUpperDeltaPreUpperDiff S = closure S \ deltaPreClosure S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoUpperDeltaPreUpperDiff`. -/
@[simp, grind =]
lemma topoUpperDeltaPreUpperDiff_eq (S : Set X) :
    topoUpperDeltaPreUpperDiff S = closure S \ deltaPreClosure S := rfl

/-- $\mathbb{P}$-upper approximation minus topological lower approximation:
$\mathbb{P}\mathrm{cl}(S) \setminus \mathrm{int}(S)$. -/
def preUpperTopoLowerDiff (S : Set X) : Set X := preClosure S \ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preUpperTopoLowerDiff`. -/
lemma preUpperTopoLowerDiff_def (S : Set X) :
    preUpperTopoLowerDiff S = preClosure S \ interior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preUpperTopoLowerDiff`. -/
@[simp, grind =]
lemma preUpperTopoLowerDiff_eq (S : Set X) :
    preUpperTopoLowerDiff S = preClosure S \ interior S := rfl

/-- $\mathbb{P}$-upper approximation minus $\delta\mathbb{P}$-lower approximation:
$\mathbb{P}\mathrm{cl}(S) \setminus \mathbb{P}\mathrm{int}_\delta(S)$. -/
def preUpperDeltaPreLowerDiff (S : Set X) : Set X := preClosure S \ deltaPreInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preUpperDeltaPreLowerDiff`. -/
lemma preUpperDeltaPreLowerDiff_def (S : Set X) :
    preUpperDeltaPreLowerDiff S = preClosure S \ deltaPreInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preUpperDeltaPreLowerDiff`. -/
@[simp, grind =]
lemma preUpperDeltaPreLowerDiff_eq (S : Set X) :
    preUpperDeltaPreLowerDiff S = preClosure S \ deltaPreInterior S := rfl

/-- $\mathbb{P}$-upper approximation minus $\delta\mathbb{P}$-upper approximation:
$\mathbb{P}\mathrm{cl}(S) \setminus \mathbb{P}\mathrm{cl}_\delta(S)$. -/
def preUpperDeltaPreUpperDiff (S : Set X) : Set X := preClosure S \ deltaPreClosure S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preUpperDeltaPreUpperDiff`. -/
lemma preUpperDeltaPreUpperDiff_def (S : Set X) :
    preUpperDeltaPreUpperDiff S = preClosure S \ deltaPreClosure S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preUpperDeltaPreUpperDiff`. -/
@[simp, grind =]
lemma preUpperDeltaPreUpperDiff_eq (S : Set X) :
    preUpperDeltaPreUpperDiff S = preClosure S \ deltaPreClosure S := rfl

/-- $\mathbb{P}$-lower approximation minus topological lower approximation:
$\mathbb{P}\mathrm{int}(S) \setminus \mathrm{int}(S)$. -/
def preLowerTopoLowerDiff (S : Set X) : Set X := preInterior S \ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.preLowerTopoLowerDiff`. -/
lemma preLowerTopoLowerDiff_def (S : Set X) :
    preLowerTopoLowerDiff S = preInterior S \ interior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.preLowerTopoLowerDiff`. -/
@[simp, grind =]
lemma preLowerTopoLowerDiff_eq (S : Set X) :
    preLowerTopoLowerDiff S = preInterior S \ interior S := rfl

/-- $\delta\mathbb{P}$-upper approximation minus $\mathbb{P}$-lower approximation:
$\mathbb{P}\mathrm{cl}_\delta(S) \setminus \mathbb{P}\mathrm{int}(S)$. -/
def deltaPreUpperPreLowerDiff (S : Set X) : Set X := deltaPreClosure S \ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreUpperPreLowerDiff`. -/
lemma deltaPreUpperPreLowerDiff_def (S : Set X) :
    deltaPreUpperPreLowerDiff S = deltaPreClosure S \ preInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreUpperPreLowerDiff`. -/
@[simp, grind =]
lemma deltaPreUpperPreLowerDiff_eq (S : Set X) :
    deltaPreUpperPreLowerDiff S = deltaPreClosure S \ preInterior S := rfl

/-- $\delta\mathbb{P}$-upper approximation minus topological lower approximation:
$\mathbb{P}\mathrm{cl}_\delta(S) \setminus \mathrm{int}(S)$. -/
def deltaPreUpperTopoLowerDiff (S : Set X) : Set X := deltaPreClosure S \ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreUpperTopoLowerDiff`. -/
lemma deltaPreUpperTopoLowerDiff_def (S : Set X) :
    deltaPreUpperTopoLowerDiff S = deltaPreClosure S \ interior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreUpperTopoLowerDiff`. -/
@[simp, grind =]
lemma deltaPreUpperTopoLowerDiff_eq (S : Set X) :
    deltaPreUpperTopoLowerDiff S = deltaPreClosure S \ interior S := rfl

/-- $\delta\mathbb{P}$-lower approximation minus $\mathbb{P}$-lower approximation:
$\mathbb{P}\mathrm{int}_\delta(S) \setminus \mathbb{P}\mathrm{int}(S)$. -/
def deltaPreLowerPreLowerDiff (S : Set X) : Set X := deltaPreInterior S \ preInterior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreLowerPreLowerDiff`. -/
lemma deltaPreLowerPreLowerDiff_def (S : Set X) :
    deltaPreLowerPreLowerDiff S = deltaPreInterior S \ preInterior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreLowerPreLowerDiff`. -/
@[simp, grind =]
lemma deltaPreLowerPreLowerDiff_eq (S : Set X) :
    deltaPreLowerPreLowerDiff S = deltaPreInterior S \ preInterior S := rfl

/-- $\delta\mathbb{P}$-lower approximation minus topological lower approximation:
$\mathbb{P}\mathrm{int}_\delta(S) \setminus \mathrm{int}(S)$. -/
def deltaPreLowerTopoLowerDiff (S : Set X) : Set X := deltaPreInterior S \ interior S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.deltaPreLowerTopoLowerDiff`. -/
lemma deltaPreLowerTopoLowerDiff_def (S : Set X) :
    deltaPreLowerTopoLowerDiff S = deltaPreInterior S \ interior S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.deltaPreLowerTopoLowerDiff`. -/
@[simp, grind =]
lemma deltaPreLowerTopoLowerDiff_eq (S : Set X) :
    deltaPreLowerTopoLowerDiff S = deltaPreInterior S \ interior S := rfl

/-- Topological upper closure minus $\mathbb{P}$-upper approximation:
$\overline{S} \setminus \mathbb{P}\mathrm{cl}(S)$. -/
def topoUpperPreUpperDiff (S : Set X) : Set X := closure S \ preClosure S

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.topoUpperPreUpperDiff`. -/
lemma topoUpperPreUpperDiff_def (S : Set X) :
    topoUpperPreUpperDiff S = closure S \ preClosure S := rfl

/-- Unfolding lemma for `Papers.arxiv_2403_00654.topoUpperPreUpperDiff`. -/
@[simp, grind =]
lemma topoUpperPreUpperDiff_eq (S : Set X) :
    topoUpperPreUpperDiff S = closure S \ preClosure S := rfl

end TwentyFourRegions

end Papers.arxiv_2403_00654

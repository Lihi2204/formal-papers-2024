module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Abreu, Javier Bracho, "Harmonic
   curves and the beauty of Projective Geometry", arXiv:2410.16667 (v1),
   https://arxiv.org/abs/2410.16667. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16667.Plane

/-!
# Doubly-Ruled Surfaces and the Equipal Axiom

This module formalizes Section 5 (Part 1) and Axiom 6 of Section 6 of Abreu and Bracho
(`arXiv:2410.16667v1`, `HarmonicCurves.tex`,
lines 291–326, 432, 506):

- `GeneratingPair`, `uniqueTransversal`, `existsUnique_transversal`: skew line pairs and the
  unique transversal line `(X ∨ a) ∧ (X ∨ b)` through a point outside both lines.
- `InGeneralPosition3`, `TransversalRuling`, `uniqueRuleThroughPoint`,
  `mem_transversalRuling_iff_exists_plane`: three lines in general position, their transversal
  ruling parametrized by incident points or planes containing one generator, and pairwise
  skewness of rules.
- `EquipalAxiom`: Axiom 6 stating that three lines in general position belong to a unique ruling.
- `RuledSurface`, `ruledSurfaceOfThreeLines`, `tangentPlane`, `isTangentPlane`,
  `line_mem_ruling_of_three_points`: doubly-ruled surfaces swept by opposite rulings, tangent
  planes spanned by the two rules through a surface point, and the three-point rule criterion.

## Main declarations

- `Papers.«arxiv-2410.16667».GeneratingPair`, `uniqueTransversal`, `existsUnique_transversal`
- `Papers.«arxiv-2410.16667».InGeneralPosition3`, `TransversalRuling`, `uniqueRuleThroughPoint`,
  `mem_transversalRuling_iff_exists_plane`, `pairwise_skew_of_mem_transversalRuling`
- `Papers.«arxiv-2410.16667».EquipalAxiom`, `RuledSurface`, `ruledSurfaceOfThreeLines`,
  `tangentPlane`, `isTangentPlane`, `line_mem_ruling_of_three_points`
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section GeneratingPairs

variable {P L : Type*} [Membership P L]

/-- Two lines form a *generating pair* if they are skew (disjoint). -/
def GeneratingPair (a b : L) : Prop := LinesSkew (P := P) a b

/-- Definitional unfolding of `GeneratingPair`. -/
lemma generatingPair_def (a b : L) : GeneratingPair (P := P) a b = LinesSkew (P := P) a b := rfl

/-- Explicit characterization of `GeneratingPair`. -/
@[simp] lemma generatingPair_iff {a b : L} :
    GeneratingPair (P := P) a b ↔ LinesSkew (P := P) a b := Iff.rfl

/-- Symmetry of `GeneratingPair`. -/
lemma GeneratingPair.symm {a b : L} (h : GeneratingPair (P := P) a b) :
    GeneratingPair (P := P) b a := LinesSkew.symm h

/-- A generating pair does not meet. -/
lemma GeneratingPair.not_linesMeet {a b : L} (h : GeneratingPair (P := P) a b) :
    ¬ LinesMeet (P := P) a b :=
  fun ⟨p, ha, hb⟩ ↦ h p ⟨ha, hb⟩

/-- Two lines forming a generating pair are distinct in a projective space. -/
lemma GeneratingPair.ne [ProjectiveSpace P L] {a b : L} (h : GeneratingPair (P := P) a b) :
    a ≠ b := LinesSkew.ne_of_space h

end GeneratingPairs

section UniqueTransversal

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- The planes `X ∨ a` and `X ∨ b` spanned by a point `X` and two skew lines `a, b` are
distinct. -/
lemma planeOfLinePoint_ne_of_generatingPair {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) :
    planeOfLinePoint a hXa ≠ planeOfLinePoint b hXb := by
  intro heq
  have hb_in : LineInPlane b (planeOfLinePoint a hXa) :=
    heq ▸ lineInPlane_planeOfLinePoint b hXb
  exact hgen.not_linesMeet (Plane.lines_meet (lineInPlane_planeOfLinePoint a hXa) hb_in)

/-- Unique transversal line `(X ∨ a) ∧ (X ∨ b)` through `X ∉ a ∪ b` meeting both skew lines
`a` and `b`. -/
noncomputable def uniqueTransversal {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) : L :=
  planeMeetLine (planeOfLinePoint_ne_of_generatingPair hgen hXa hXb)

/-- Definitional unfolding of `uniqueTransversal`. -/
lemma uniqueTransversal_def {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) :
    uniqueTransversal hgen hXa hXb =
      planeMeetLine (planeOfLinePoint_ne_of_generatingPair hgen hXa hXb) := rfl

/-- `uniqueTransversal hgen hXa hXb` passes through `X`. -/
@[simp] lemma mem_uniqueTransversal_self {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) : X ∈ uniqueTransversal hgen hXa hXb :=
  (mem_planeMeetLine_iff _).mpr
    ⟨point_mem_planeOfLinePoint a hXa, point_mem_planeOfLinePoint b hXb⟩

/-- `uniqueTransversal hgen hXa hXb` meets `a`. -/
lemma uniqueTransversal_linesMeet_left {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) : LinesMeet (P := P) (uniqueTransversal hgen hXa hXb) a :=
  Plane.lines_meet (planeMeetLine_lineInPlane_left _) (lineInPlane_planeOfLinePoint a hXa)

/-- `uniqueTransversal hgen hXa hXb` meets `b`. -/
lemma uniqueTransversal_linesMeet_right {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) : LinesMeet (P := P) (uniqueTransversal hgen hXa hXb) b :=
  Plane.lines_meet (planeMeetLine_lineInPlane_right _) (lineInPlane_planeOfLinePoint b hXb)

/-- Through any point `X` outside two skew lines `a` and `b`, there exists a unique line
transversal to both `a` and `b`. -/
theorem existsUnique_transversal {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) :
    ∃! r : L, X ∈ r ∧ LinesMeet (P := P) r a ∧ LinesMeet (P := P) r b := by
  refine ⟨uniqueTransversal hgen hXa hXb,
    ⟨mem_uniqueTransversal_self hgen hXa hXb, uniqueTransversal_linesMeet_left hgen hXa hXb,
      uniqueTransversal_linesMeet_right hgen hXa hXb⟩,
    fun r ⟨hXr, hma, hmb⟩ ↦ ?_⟩
  obtain ⟨ya, hyar, hyaa⟩ := hma
  obtain ⟨yb, hybr, hybb⟩ := hmb
  have hXya : X ≠ ya := fun h ↦ hXa (h ▸ hyaa)
  have hXyb : X ≠ yb := fun h ↦ hXb (h ▸ hybb)
  have hr_pa : LineInPlane r (planeOfLinePoint a hXa) :=
    (join_eq_of_mem hXya hXr hyar) ▸
      Plane.join_mem (point_mem_planeOfLinePoint a hXa)
        (lineInPlane_planeOfLinePoint a hXa ya hyaa) hXya
  have hr_pb : LineInPlane r (planeOfLinePoint b hXb) :=
    (join_eq_of_mem hXyb hXr hybr) ▸
      Plane.join_mem (point_mem_planeOfLinePoint b hXb)
        (lineInPlane_planeOfLinePoint b hXb yb hybb) hXyb
  obtain ⟨u, v, _, huv, _, _, hur, hvr, _⟩ := ProjectiveSpace.three_points_on_line (P := P) r
  have hu_mem : u ∈ uniqueTransversal hgen hXa hXb :=
    (mem_planeMeetLine_iff _).mpr ⟨hr_pa u hur, hr_pb u hur⟩
  have hv_mem : v ∈ uniqueTransversal hgen hXa hXb :=
    (mem_planeMeetLine_iff _).mpr ⟨hr_pa v hvr, hr_pb v hvr⟩
  exact Configuration.PartialLinear.eq_of_ne_point huv hur hvr hu_mem hv_mem

/-- Characterization of equality with `uniqueTransversal`. -/
lemma eq_uniqueTransversal_iff {a b : L} (hgen : GeneratingPair (P := P) a b)
    {X : P} (hXa : X ∉ a) (hXb : X ∉ b) {r : L} :
    r = uniqueTransversal hgen hXa hXb ↔
      X ∈ r ∧ LinesMeet (P := P) r a ∧ LinesMeet (P := P) r b :=
  ⟨fun h ↦ h ▸ ⟨mem_uniqueTransversal_self hgen hXa hXb,
      uniqueTransversal_linesMeet_left hgen hXa hXb,
      uniqueTransversal_linesMeet_right hgen hXa hXb⟩,
    fun hr ↦ (existsUnique_transversal hgen hXa hXb).unique hr
      ⟨mem_uniqueTransversal_self hgen hXa hXb,
        uniqueTransversal_linesMeet_left hgen hXa hXb,
        uniqueTransversal_linesMeet_right hgen hXa hXb⟩⟩

end UniqueTransversal

section GeneralPositionAndRuling

variable {P L : Type*} [Membership P L]

/-- Three lines are in *general position* if they are pairwise skew (each pair is generating). -/
def InGeneralPosition3 (a b c : L) : Prop :=
  GeneratingPair (P := P) a b ∧ GeneratingPair (P := P) a c ∧ GeneratingPair (P := P) b c

/-- Definitional unfolding of `InGeneralPosition3`. -/
lemma inGeneralPosition3_def (a b c : L) :
    InGeneralPosition3 (P := P) a b c =
      (GeneratingPair (P := P) a b ∧ GeneratingPair (P := P) a c ∧ GeneratingPair (P := P) b c) :=
  rfl

/-- Explicit characterization of `InGeneralPosition3`. -/
@[simp] lemma inGeneralPosition3_iff {a b c : L} :
    InGeneralPosition3 (P := P) a b c ↔
      GeneratingPair (P := P) a b ∧ GeneratingPair (P := P) a c ∧ GeneratingPair (P := P) b c :=
  Iff.rfl

/-- Swapping the second and third lines preserves `InGeneralPosition3`. -/
lemma InGeneralPosition3.perm_acb {a b c : L} (h : InGeneralPosition3 (P := P) a b c) :
    InGeneralPosition3 (P := P) a c b := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Swapping the first and second lines preserves `InGeneralPosition3`. -/
lemma InGeneralPosition3.perm_bac {a b c : L} (h : InGeneralPosition3 (P := P) a b c) :
    InGeneralPosition3 (P := P) b a c := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Cyclic permutation `(a, b, c) ↦ (b, c, a)` preserves `InGeneralPosition3`. -/
lemma InGeneralPosition3.perm_bca {a b c : L} (h : InGeneralPosition3 (P := P) a b c) :
    InGeneralPosition3 (P := P) b c a := ⟨h.2.2, h.1.symm, h.2.1.symm⟩

/-- The first and second lines of a triple in general position are distinct. -/
lemma InGeneralPosition3.ne_12 [ProjectiveSpace P L] {a b c : L}
    (h : InGeneralPosition3 (P := P) a b c) : a ≠ b := h.1.ne

/-- The first and third lines of a triple in general position are distinct. -/
lemma InGeneralPosition3.ne_13 [ProjectiveSpace P L] {a b c : L}
    (h : InGeneralPosition3 (P := P) a b c) : a ≠ c := h.2.1.ne

/-- The second and third lines of a triple in general position are distinct. -/
lemma InGeneralPosition3.ne_23 [ProjectiveSpace P L] {a b c : L}
    (h : InGeneralPosition3 (P := P) a b c) : b ≠ c := h.2.2.ne

/-- The *transversal ruling* `R(a, b, c)` of three lines `a, b, c` is the set of lines meeting
all three. -/
def TransversalRuling (a b c : L) : Set L :=
  {r : L | LinesMeet (P := P) r a ∧ LinesMeet (P := P) r b ∧ LinesMeet (P := P) r c}

/-- Definitional unfolding of `TransversalRuling`. -/
lemma transversalRuling_def (a b c : L) :
    TransversalRuling (P := P) a b c =
      {r : L | LinesMeet (P := P) r a ∧ LinesMeet (P := P) r b ∧ LinesMeet (P := P) r c} := rfl

/-- Characterization of membership in `TransversalRuling`. -/
@[simp] lemma mem_transversalRuling_iff {a b c r : L} :
    r ∈ TransversalRuling (P := P) a b c ↔
      LinesMeet (P := P) r a ∧ LinesMeet (P := P) r b ∧ LinesMeet (P := P) r c := Iff.rfl

/-- `TransversalRuling` is invariant under swapping the second and third arguments. -/
lemma transversalRuling_perm_acb (a b c : L) :
    TransversalRuling (P := P) a b c = TransversalRuling (P := P) a c b := by
  ext r; simp only [mem_transversalRuling_iff]; tauto

/-- `TransversalRuling` is invariant under swapping the first and second arguments. -/
lemma transversalRuling_perm_bac (a b c : L) :
    TransversalRuling (P := P) a b c = TransversalRuling (P := P) b a c := by
  ext r; simp only [mem_transversalRuling_iff]; tauto

/-- `TransversalRuling` is invariant under cyclic permutation `(a, b, c) ↦ (b, c, a)`. -/
lemma transversalRuling_perm_bca (a b c : L) :
    TransversalRuling (P := P) a b c = TransversalRuling (P := P) b c a := by
  ext r; simp only [mem_transversalRuling_iff]; tauto

/-- None of the three lines in general position belongs to their transversal ruling. -/
lemma not_mem_transversalRuling_first {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c) :
    a ∉ TransversalRuling (P := P) a b c :=
  fun hr ↦ hgp.1.not_linesMeet hr.2.1

/-- A point on `a` cannot lie on `b` when `a, b, c` are in general position. -/
lemma not_mem_second_of_mem_first {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) : X ∉ b := fun hXb ↦ hgp.1 X ⟨hXa, hXb⟩

/-- A point on `a` cannot lie on `c` when `a, b, c` are in general position. -/
lemma not_mem_third_of_mem_first {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) : X ∉ c := fun hXc ↦ hgp.2.1 X ⟨hXa, hXc⟩

/-- If `a', b', c'` lie in `TransversalRuling a b c`, then `a, b, c` lie in
`TransversalRuling a' b' c'`. -/
theorem mem_transversalRuling_symm {a b c a' b' c' : L}
    (ha' : a' ∈ TransversalRuling (P := P) a b c) (hb' : b' ∈ TransversalRuling (P := P) a b c)
    (hc' : c' ∈ TransversalRuling (P := P) a b c) :
    a ∈ TransversalRuling (P := P) a' b' c' ∧ b ∈ TransversalRuling (P := P) a' b' c' ∧
      c ∈ TransversalRuling (P := P) a' b' c' :=
  ⟨⟨ha'.1.symm, hb'.1.symm, hc'.1.symm⟩, ⟨ha'.2.1.symm, hb'.2.1.symm, hc'.2.1.symm⟩,
    ⟨ha'.2.2.symm, hb'.2.2.symm, hc'.2.2.symm⟩⟩

section TransversalRuling3D

variable [ProjectiveSpace3D P L]

/-- The unique rule in `TransversalRuling a b c` passing through a given point `X ∈ a`. -/
noncomputable def uniqueRuleThroughPoint {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) : L :=
  uniqueTransversal hgp.2.2 (not_mem_second_of_mem_first hgp hXa)
    (not_mem_third_of_mem_first hgp hXa)

/-- Definitional unfolding of `uniqueRuleThroughPoint`. -/
lemma uniqueRuleThroughPoint_def {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) :
    uniqueRuleThroughPoint hgp hXa = uniqueTransversal hgp.2.2
      (not_mem_second_of_mem_first hgp hXa) (not_mem_third_of_mem_first hgp hXa) := rfl

/-- `uniqueRuleThroughPoint hgp hXa` passes through `X`. -/
@[simp] lemma mem_uniqueRuleThroughPoint {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) : X ∈ uniqueRuleThroughPoint hgp hXa :=
  mem_uniqueTransversal_self hgp.2.2 _ _

/-- `uniqueRuleThroughPoint hgp hXa` lies in `TransversalRuling a b c`. -/
lemma uniqueRuleThroughPoint_mem_transversalRuling {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c) {X : P} (hXa : X ∈ a) :
    uniqueRuleThroughPoint hgp hXa ∈ TransversalRuling (P := P) a b c :=
  ⟨⟨X, mem_uniqueRuleThroughPoint hgp hXa, hXa⟩,
    uniqueTransversal_linesMeet_left hgp.2.2 _ _,
    uniqueTransversal_linesMeet_right hgp.2.2 _ _⟩

/-- Through every point `X ∈ a` there passes a unique rule in `TransversalRuling a b c`. -/
theorem existsUnique_rule_through_point {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) : ∃! r : L, r ∈ TransversalRuling (P := P) a b c ∧ X ∈ r := by
  refine ⟨uniqueRuleThroughPoint hgp hXa,
    ⟨uniqueRuleThroughPoint_mem_transversalRuling hgp hXa, mem_uniqueRuleThroughPoint hgp hXa⟩,
    fun r ⟨hr, hXr⟩ ↦ ?_⟩
  exact (eq_uniqueTransversal_iff hgp.2.2 _ _).mpr ⟨hXr, hr.2.1, hr.2.2⟩

/-- Characterization of equality with `uniqueRuleThroughPoint`. -/
lemma eq_uniqueRuleThroughPoint_iff {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X : P} (hXa : X ∈ a) {r : L} :
    r = uniqueRuleThroughPoint hgp hXa ↔ r ∈ TransversalRuling (P := P) a b c ∧ X ∈ r :=
  ⟨fun h ↦ h ▸ ⟨uniqueRuleThroughPoint_mem_transversalRuling hgp hXa,
      mem_uniqueRuleThroughPoint hgp hXa⟩,
    fun hr ↦ (existsUnique_rule_through_point hgp hXa).unique hr
      ⟨uniqueRuleThroughPoint_mem_transversalRuling hgp hXa,
        mem_uniqueRuleThroughPoint hgp hXa⟩⟩

/-- Distinct points on `a` determine distinct rules in `TransversalRuling a b c`. -/
lemma uniqueRuleThroughPoint_injective {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {X₁ X₂ : P} (hX₁ : X₁ ∈ a) (hX₂ : X₂ ∈ a)
    (heq : uniqueRuleThroughPoint hgp hX₁ = uniqueRuleThroughPoint hgp hX₂) :
    X₁ = X₂ := by
  by_contra hne
  have h1 : X₁ ∈ uniqueRuleThroughPoint hgp hX₁ := mem_uniqueRuleThroughPoint hgp hX₁
  have h2 : X₂ ∈ uniqueRuleThroughPoint hgp hX₁ := heq ▸ mem_uniqueRuleThroughPoint hgp hX₂
  have hreq : uniqueRuleThroughPoint hgp hX₁ = a :=
    (join_eq_of_mem hne h1 h2).symm.trans (join_eq_of_mem hne hX₁ hX₂)
  have hmem := uniqueRuleThroughPoint_mem_transversalRuling hgp hX₁
  rw [hreq] at hmem
  exact not_mem_transversalRuling_first hgp hmem

/-- A plane containing `a` cannot contain `b` when `a, b, c` are in general position. -/
lemma not_lineInPlane_second_of_first {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {α : Plane P L} (haα : LineInPlane a α) : ¬ LineInPlane b α :=
  fun hbα ↦ hgp.1.not_linesMeet (Plane.lines_meet haα hbα)

/-- A plane containing `a` cannot contain `c` when `a, b, c` are in general position. -/
lemma not_lineInPlane_third_of_first {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {α : Plane P L} (haα : LineInPlane a α) : ¬ LineInPlane c α :=
  fun hcα ↦ hgp.2.1.not_linesMeet (Plane.lines_meet haα hcα)

/-- The intersection points `b ∧ α` and `c ∧ α` of a plane `α ⊃ a` with `b` and `c` are
distinct. -/
lemma planeMeetPoint_second_ne_third {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    {α : Plane P L} (haα : LineInPlane a α) :
    planeMeetPoint (not_lineInPlane_second_of_first hgp haα) ≠
      planeMeetPoint (not_lineInPlane_third_of_first hgp haα) := by
  intro heq
  have hb := planeMeetPoint_mem_line (not_lineInPlane_second_of_first hgp haα)
  have hc := planeMeetPoint_mem_line (not_lineInPlane_third_of_first hgp haα)
  exact hgp.2.2 _ ⟨hb, heq ▸ hc⟩

/-- Dual plane parametrization of `TransversalRuling a b c` (Equation `eq:ParamPorPlanos`):
a line belongs to `R(a, b, c)` if and only if it is `(b ∧ α) ∨ (c ∧ α)` for some plane `α`
containing `a`. -/
theorem mem_transversalRuling_iff_exists_plane {a b c r : L}
    (hgp : InGeneralPosition3 (P := P) a b c) :
    r ∈ TransversalRuling (P := P) a b c ↔
      ∃ (α : Plane P L) (haα : LineInPlane a α),
        r = join (planeMeetPoint_second_ne_third hgp haα) := by
  constructor
  · intro hr
    have har : a ≠ r := fun h ↦ not_mem_transversalRuling_first hgp (h ▸ hr)
    let α := planeOfIntersectingLines har hr.1.symm
    have haα : LineInPlane a α := left_lineInPlane_planeOfIntersectingLines har hr.1.symm
    have hrα : LineInPlane r α := right_lineInPlane_planeOfIntersectingLines har hr.1.symm
    obtain ⟨xb, hxbr, hxbb⟩ := hr.2.1
    obtain ⟨xc, hxcr, hxcc⟩ := hr.2.2
    have hxb_eq : xb = planeMeetPoint (not_lineInPlane_second_of_first hgp haα) :=
      (eq_planeMeetPoint_iff _).mpr ⟨hxbb, hrα xb hxbr⟩
    have hxc_eq : xc = planeMeetPoint (not_lineInPlane_third_of_first hgp haα) :=
      (eq_planeMeetPoint_iff _).mpr ⟨hxcc, hrα xc hxcr⟩
    exact ⟨α, haα, (join_eq_of_mem (planeMeetPoint_second_ne_third hgp haα)
      (hxb_eq ▸ hxbr) (hxc_eq ▸ hxcr)).symm⟩
  · rintro ⟨α, haα, rfl⟩
    let hb := not_lineInPlane_second_of_first hgp haα
    let hc := not_lineInPlane_third_of_first hgp haα
    let hbc := planeMeetPoint_second_ne_third hgp haα
    have hrα : LineInPlane (join hbc) α :=
      Plane.join_mem (planeMeetPoint_mem_plane hb) (planeMeetPoint_mem_plane hc) hbc
    refine ⟨Plane.lines_meet hrα haα,
      ⟨planeMeetPoint hb, mem_join_left hbc, planeMeetPoint_mem_line hb⟩,
      ⟨planeMeetPoint hc, mem_join_right hbc, planeMeetPoint_mem_line hc⟩⟩

/-- Every rule `r ∈ TransversalRuling a b c` spans a unique plane `a ∨ r` with `a`. -/
theorem existsUnique_plane_of_mem_transversalRuling {a b c r : L}
    (hgp : InGeneralPosition3 (P := P) a b c) (hr : r ∈ TransversalRuling (P := P) a b c) :
    ∃! α : Plane P L, LineInPlane a α ∧ LineInPlane r α := by
  have har : a ≠ r := fun h ↦ not_mem_transversalRuling_first hgp (h ▸ hr)
  refine ⟨planeOfIntersectingLines har hr.1.symm,
    ⟨left_lineInPlane_planeOfIntersectingLines har hr.1.symm,
      right_lineInPlane_planeOfIntersectingLines har hr.1.symm⟩,
    fun α ⟨haα, hrα⟩ ↦ Plane.eq_of_intersecting_lines haα hrα har⟩

/-- Any two distinct rules in `TransversalRuling a b c` form a generating pair (are skew). -/
theorem pairwise_skew_of_mem_transversalRuling {a b c r₁ r₂ : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (hr₁ : r₁ ∈ TransversalRuling (P := P) a b c)
    (hr₂ : r₂ ∈ TransversalRuling (P := P) a b c)
    (hne : r₁ ≠ r₂) : GeneratingPair (P := P) r₁ r₂ := by
  intro p ⟨hp₁, hp₂⟩
  have hm : LinesMeet (P := P) r₁ r₂ := ⟨p, hp₁, hp₂⟩
  let π := planeOfIntersectingLines hne hm
  have hr₁π : LineInPlane r₁ π := left_lineInPlane_planeOfIntersectingLines hne hm
  have hr₂π : LineInPlane r₂ π := right_lineInPlane_planeOfIntersectingLines hne hm
  have hline_in : ∀ {l : L}, LinesMeet (P := P) r₁ l → LinesMeet (P := P) r₂ l →
      (∃ q : P, q ∈ r₁ ∧ q ∈ l ∧ q ≠ p) → LineInPlane l π := by
    intro l _ ⟨q₂, hq₂r₂, hq₂l⟩ ⟨q₁, hq₁r₁, hq₁l, hq₁p⟩
    have hq₁₂ : q₁ ≠ q₂ := fun heq ↦ hq₁p <|
      (eq_meetPoint_iff hne hm).mpr ⟨hq₁r₁, heq ▸ hq₂r₂⟩ |>.trans
        ((eq_meetPoint_iff hne hm).mpr ⟨hp₁, hp₂⟩).symm
    exact (join_eq_of_mem hq₁₂ hq₁l hq₂l) ▸
      Plane.join_mem (hr₁π q₁ hq₁r₁) (hr₂π q₂ hq₂r₂) hq₁₂
  obtain ⟨xa, hxa₁, hxaa⟩ := hr₁.1
  obtain ⟨xb, hxb₁, hxbb⟩ := hr₁.2.1
  obtain ⟨xc, hxc₁, hxcc⟩ := hr₁.2.2
  by_cases hxap : xa = p
  · have hxbp : xb ≠ p := fun h ↦ hgp.1 p ⟨hxap ▸ hxaa, h ▸ hxbb⟩
    have hxcp : xc ≠ p := fun h ↦ hgp.2.1 p ⟨hxap ▸ hxaa, h ▸ hxcc⟩
    exact hgp.2.2.not_linesMeet (Plane.lines_meet
      (hline_in hr₁.2.1 hr₂.2.1 ⟨xb, hxb₁, hxbb, hxbp⟩)
      (hline_in hr₁.2.2 hr₂.2.2 ⟨xc, hxc₁, hxcc, hxcp⟩))
  · by_cases hxbp : xb = p
    · have hxcp : xc ≠ p := fun h ↦ hgp.2.2 p ⟨hxbp ▸ hxbb, h ▸ hxcc⟩
      exact hgp.2.1.not_linesMeet (Plane.lines_meet
        (hline_in hr₁.1 hr₂.1 ⟨xa, hxa₁, hxaa, hxap⟩)
        (hline_in hr₁.2.2 hr₂.2.2 ⟨xc, hxc₁, hxcc, hxcp⟩))
    · exact hgp.1.not_linesMeet (Plane.lines_meet
        (hline_in hr₁.1 hr₂.1 ⟨xa, hxa₁, hxaa, hxap⟩)
        (hline_in hr₁.2.1 hr₂.2.1 ⟨xb, hxb₁, hxbb, hxbp⟩))

/-- Any three pairwise distinct rules in `TransversalRuling a b c` are in general position. -/
theorem inGeneralPosition3_of_mem_transversalRuling {a b c a' b' c' : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha' : a' ∈ TransversalRuling (P := P) a b c)
    (hb' : b' ∈ TransversalRuling (P := P) a b c)
    (hc' : c' ∈ TransversalRuling (P := P) a b c)
    (hab : a' ≠ b') (hac : a' ≠ c') (hbc : b' ≠ c') :
    InGeneralPosition3 (P := P) a' b' c' :=
  ⟨pairwise_skew_of_mem_transversalRuling hgp ha' hb' hab,
    pairwise_skew_of_mem_transversalRuling hgp ha' hc' hac,
    pairwise_skew_of_mem_transversalRuling hgp hb' hc' hbc⟩

/-- Every transversal ruling of three lines in general position contains at least three pairwise
distinct rules. -/
lemma exists_three_rules_in_transversalRuling {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c) :
    ∃ r₁ r₂ r₃ : L, r₁ ∈ TransversalRuling (P := P) a b c ∧
      r₂ ∈ TransversalRuling (P := P) a b c ∧ r₃ ∈ TransversalRuling (P := P) a b c ∧
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  obtain ⟨x₁, x₂, x₃, h₁₂, h₁₃, h₂₃, hx₁, hx₂, hx₃⟩ :=
    ProjectiveSpace.three_points_on_line (P := P) a
  refine ⟨uniqueRuleThroughPoint hgp hx₁, uniqueRuleThroughPoint hgp hx₂,
    uniqueRuleThroughPoint hgp hx₃, uniqueRuleThroughPoint_mem_transversalRuling hgp hx₁,
    uniqueRuleThroughPoint_mem_transversalRuling hgp hx₂,
    uniqueRuleThroughPoint_mem_transversalRuling hgp hx₃,
    fun h ↦ h₁₂ (uniqueRuleThroughPoint_injective hgp hx₁ hx₂ h),
    fun h ↦ h₁₃ (uniqueRuleThroughPoint_injective hgp hx₁ hx₃ h),
    fun h ↦ h₂₃ (uniqueRuleThroughPoint_injective hgp hx₂ hx₃ h)⟩

end TransversalRuling3D

end GeneralPositionAndRuling

/-- **Axiom 6 (Equipal Axiom)**: Three lines in general position belong to a unique ruling; that
is, any two transversal rulings containing `a, b, c` coincide. -/
class EquipalAxiom (P L : Type*) [Membership P L] [ProjectiveSpace3D P L] : Prop where
  /-- Any two transversal rulings extending three lines `a, b, c` in general position are equal. -/
  unique_ruling :
    ∀ {a b c a₁ b₁ c₁ a₂ b₂ c₂ : L},
      InGeneralPosition3 (P := P) a b c → InGeneralPosition3 (P := P) a₁ b₁ c₁ →
      InGeneralPosition3 (P := P) a₂ b₂ c₂ →
      a ∈ TransversalRuling (P := P) a₁ b₁ c₁ → b ∈ TransversalRuling (P := P) a₁ b₁ c₁ →
      c ∈ TransversalRuling (P := P) a₁ b₁ c₁ → a ∈ TransversalRuling (P := P) a₂ b₂ c₂ →
      b ∈ TransversalRuling (P := P) a₂ b₂ c₂ → c ∈ TransversalRuling (P := P) a₂ b₂ c₂ →
      TransversalRuling (P := P) a₁ b₁ c₁ = TransversalRuling (P := P) a₂ b₂ c₂

/-- A *doubly-ruled surface* in 3-dimensional projective space, consisting of two opposite
transversal rulings `ruling₁` and `ruling₂` whose rules meet pairwise. -/
@[ext]
structure RuledSurface (P L : Type*) [Membership P L] [ProjectiveSpace3D P L] where
  /-- First ruling of lines on the surface. -/
  ruling₁ : Set L
  /-- Second (opposite) ruling of lines on the surface. -/
  ruling₂ : Set L
  /-- `ruling₂` is the transversal ruling of three rules in `ruling₁` in general position. -/
  exists_gen₁ : ∃ a b c : L, InGeneralPosition3 (P := P) a b c ∧
    a ∈ ruling₁ ∧ b ∈ ruling₁ ∧ c ∈ ruling₁ ∧ ruling₂ = TransversalRuling (P := P) a b c
  /-- `ruling₁` is the transversal ruling of three rules in `ruling₂` in general position. -/
  exists_gen₂ : ∃ a' b' c' : L, InGeneralPosition3 (P := P) a' b' c' ∧
    a' ∈ ruling₂ ∧ b' ∈ ruling₂ ∧ c' ∈ ruling₂ ∧ ruling₁ = TransversalRuling (P := P) a' b' c'
  /-- Every rule in `ruling₁` meets every rule in `ruling₂`. -/
  opposite_meet : ∀ r₁ ∈ ruling₁, ∀ r₂ ∈ ruling₂, LinesMeet (P := P) r₁ r₂

section EquipalAndRuledSurfaces

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- Under `EquipalAxiom`, every rule in `TransversalRuling a b c` meets every rule in any
opposite ruling `TransversalRuling a' b' c'` containing `a, b, c`. -/
theorem linesMeet_of_opposite_rulings [EquipalAxiom P L] {a b c a' b' c' : L}
    (hgp : InGeneralPosition3 (P := P) a b c) (hgp' : InGeneralPosition3 (P := P) a' b' c')
    (ha : a ∈ TransversalRuling (P := P) a' b' c') (hb : b ∈ TransversalRuling (P := P) a' b' c')
    (hc : c ∈ TransversalRuling (P := P) a' b' c')
    {r r' : L} (hr : r ∈ TransversalRuling (P := P) a b c)
    (hr' : r' ∈ TransversalRuling (P := P) a' b' c') : LinesMeet (P := P) r r' := by
  obtain ⟨xa, hxr, hxa⟩ := hr.1
  obtain ⟨u, v, _, huv, _, _, hu, hv, _⟩ := ProjectiveSpace.three_points_on_line (P := P) a
  obtain ⟨y, hy, hyxa⟩ : ∃ y : P, y ∈ a ∧ y ≠ xa := by
    by_cases huxa : u = xa
    · exact ⟨v, hv, huxa ▸ Ne.symm huv⟩
    · exact ⟨u, hu, huxa⟩
  obtain ⟨z, hz, hzxa, hzy⟩ := exists_third_point_on_line (P := P) a xa y
  let r₁ := uniqueRuleThroughPoint hgp hxa
  let r₂ := uniqueRuleThroughPoint hgp hy
  let r₃ := uniqueRuleThroughPoint hgp hz
  have hr₁_eq : r₁ = r := ((eq_uniqueRuleThroughPoint_iff hgp hxa).mpr ⟨hr, hxr⟩).symm
  have hr₁_mem := uniqueRuleThroughPoint_mem_transversalRuling hgp hxa
  have hr₂_mem := uniqueRuleThroughPoint_mem_transversalRuling hgp hy
  have hr₃_mem := uniqueRuleThroughPoint_mem_transversalRuling hgp hz
  have h12 : r₁ ≠ r₂ := fun h ↦ hyxa (uniqueRuleThroughPoint_injective hgp hxa hy h).symm
  have h13 : r₁ ≠ r₃ := fun h ↦ hzxa (uniqueRuleThroughPoint_injective hgp hxa hz h).symm
  have h23 : r₂ ≠ r₃ := fun h ↦ hzy (uniqueRuleThroughPoint_injective hgp hy hz h).symm
  have hgp_r := inGeneralPosition3_of_mem_transversalRuling hgp hr₁_mem hr₂_mem hr₃_mem h12 h13 h23
  obtain ⟨ha_r, hb_r, hc_r⟩ := mem_transversalRuling_symm hr₁_mem hr₂_mem hr₃_mem
  have heq := EquipalAxiom.unique_ruling hgp hgp' hgp_r ha hb hc ha_r hb_r hc_r
  have hr'_in : r' ∈ TransversalRuling (P := P) r₁ r₂ r₃ := heq ▸ hr'
  exact (hr₁_eq ▸ hr'_in.1).symm

/-- Swap the two opposite rulings of a `RuledSurface`. -/
def RuledSurface.swap (S : RuledSurface P L) : RuledSurface P L where
  ruling₁ := S.ruling₂
  ruling₂ := S.ruling₁
  exists_gen₁ := S.exists_gen₂
  exists_gen₂ := S.exists_gen₁
  opposite_meet r₂ hr₂ r₁ hr₁ := (S.opposite_meet r₁ hr₁ r₂ hr₂).symm

/-- Construct the doubly-ruled surface determined by three lines `a, b, c` in general position
under `EquipalAxiom`. -/
noncomputable def ruledSurfaceOfThreeLines [EquipalAxiom P L] {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c) : RuledSurface P L :=
  let hex := exists_three_rules_in_transversalRuling hgp
  let a' := hex.choose
  let b' := hex.choose_spec.choose
  let c' := hex.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec
  have hgp' : InGeneralPosition3 (P := P) a' b' c' :=
    inGeneralPosition3_of_mem_transversalRuling hgp hspec.1 hspec.2.1 hspec.2.2.1
      hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2
  have habc' := mem_transversalRuling_symm hspec.1 hspec.2.1 hspec.2.2.1
  { ruling₁ := TransversalRuling (P := P) a' b' c'
    ruling₂ := TransversalRuling (P := P) a b c
    exists_gen₁ := ⟨a, b, c, hgp, habc'.1, habc'.2.1, habc'.2.2, rfl⟩
    exists_gen₂ := ⟨a', b', c', hgp', hspec.1, hspec.2.1, hspec.2.2.1, rfl⟩
    opposite_meet := fun _ hr₁ _ hr₂ ↦
      (linesMeet_of_opposite_rulings hgp hgp' habc'.1 habc'.2.1 habc'.2.2 hr₂ hr₁).symm }

/-- The first generator `a` lies in `(ruledSurfaceOfThreeLines hgp).ruling₁`. -/
lemma first_mem_ruledSurfaceOfThreeLines_ruling₁ [EquipalAxiom P L] {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c) : a ∈ (ruledSurfaceOfThreeLines hgp).ruling₁ :=
  (mem_transversalRuling_symm
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.1
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.2.1
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.2.2.1).1

/-- The second generator `b` lies in `(ruledSurfaceOfThreeLines hgp).ruling₁`. -/
lemma second_mem_ruledSurfaceOfThreeLines_ruling₁ [EquipalAxiom P L] {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c) : b ∈ (ruledSurfaceOfThreeLines hgp).ruling₁ :=
  (mem_transversalRuling_symm
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.1
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.2.1
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.2.2.1).2.1

/-- The third generator `c` lies in `(ruledSurfaceOfThreeLines hgp).ruling₁`. -/
lemma third_mem_ruledSurfaceOfThreeLines_ruling₁ [EquipalAxiom P L] {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c) : c ∈ (ruledSurfaceOfThreeLines hgp).ruling₁ :=
  (mem_transversalRuling_symm
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.1
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.2.1
    (exists_three_rules_in_transversalRuling hgp).choose_spec.choose_spec.choose_spec.2.2.1).2.2

/-- Underlying point set swept out by a doubly-ruled surface. -/
def RuledSurface.carrier (S : RuledSurface P L) : Set P := {X : P | ∃ r ∈ S.ruling₁, X ∈ r}

/-- Definitional unfolding of `RuledSurface.carrier`. -/
lemma RuledSurface.carrier_def (S : RuledSurface P L) :
    S.carrier = {X : P | ∃ r ∈ S.ruling₁, X ∈ r} := rfl

/-- Point membership in a doubly-ruled surface. -/
instance instMembershipPointRuledSurface :
    Membership P (RuledSurface P L) where
  mem S X := X ∈ S.carrier

/-- Characterization of point membership in a doubly-ruled surface via `ruling₁`. -/
@[simp] lemma mem_ruledSurface_iff {S : RuledSurface P L} {X : P} :
    X ∈ S ↔ ∃ r ∈ S.ruling₁, X ∈ r := Iff.rfl

/-- Any two distinct rules in `S.ruling₁` are skew. -/
lemma RuledSurface.pairwise_skew_ruling₁ (S : RuledSurface P L) {r₁ r₂ : L}
    (hr₁ : r₁ ∈ S.ruling₁) (hr₂ : r₂ ∈ S.ruling₁) (hne : r₁ ≠ r₂) :
    GeneratingPair (P := P) r₁ r₂ := by
  obtain ⟨a', b', c', hgp', _, _, _, h₁⟩ := S.exists_gen₂
  exact pairwise_skew_of_mem_transversalRuling hgp' (h₁ ▸ hr₁) (h₁ ▸ hr₂) hne

/-- Any two distinct rules in `S.ruling₂` are skew. -/
lemma RuledSurface.pairwise_skew_ruling₂ (S : RuledSurface P L) {r₁ r₂ : L}
    (hr₁ : r₁ ∈ S.ruling₂) (hr₂ : r₂ ∈ S.ruling₂) (hne : r₁ ≠ r₂) :
    GeneratingPair (P := P) r₁ r₂ := S.swap.pairwise_skew_ruling₁ hr₁ hr₂ hne

/-- The two opposite rulings `S.ruling₁` and `S.ruling₂` are disjoint. -/
lemma RuledSurface.ruling₁_disjoint_ruling₂ (S : RuledSurface P L) :
    Disjoint S.ruling₁ S.ruling₂ := by
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨a', b', c', hgp', _, _, _, h₁⟩ := S.exists_gen₂
  obtain ⟨u₁, u₂, _, hu₁, hu₂, _, hu₁₂, _, _⟩ := exists_three_rules_in_transversalRuling hgp'
  rw [← h₁] at hu₁ hu₂
  by_cases hru₁ : r = u₁
  · subst hru₁
    exact (S.pairwise_skew_ruling₁ hr₁ hu₂ hu₁₂).not_linesMeet (S.opposite_meet u₂ hu₂ r hr₂).symm
  · exact (S.pairwise_skew_ruling₁ hr₁ hu₁ hru₁).not_linesMeet (S.opposite_meet u₁ hu₁ r hr₂).symm

/-- Any three pairwise distinct rules in `S.ruling₁` have `TransversalRuling` equal to
`S.ruling₂`. -/
lemma RuledSurface.transversalRuling_eq_ruling₂ [EquipalAxiom P L] (S : RuledSurface P L)
    {r₁ r₂ r₃ : L} (hr₁ : r₁ ∈ S.ruling₁) (hr₂ : r₂ ∈ S.ruling₁) (hr₃ : r₃ ∈ S.ruling₁)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    TransversalRuling (P := P) r₁ r₂ r₃ = S.ruling₂ := by
  obtain ⟨a, b, c, hgp, ha, hb, hc, h₂⟩ := S.exists_gen₁
  obtain ⟨a', b', c', hgp', _, _, _, h₁⟩ := S.exists_gen₂
  have hgp_r := inGeneralPosition3_of_mem_transversalRuling hgp'
    (h₁ ▸ hr₁) (h₁ ▸ hr₂) (h₁ ▸ hr₃) h12 h13 h23
  obtain ⟨ha'r, hb'r, hc'r⟩ := mem_transversalRuling_symm (h₁ ▸ hr₁) (h₁ ▸ hr₂) (h₁ ▸ hr₃)
  obtain ⟨ha'g, hb'g, hc'g⟩ := mem_transversalRuling_symm (h₁ ▸ ha) (h₁ ▸ hb) (h₁ ▸ hc)
  rw [h₂]
  exact EquipalAxiom.unique_ruling hgp' hgp_r hgp ha'r hb'r hc'r ha'g hb'g hc'g

/-- Any three pairwise distinct rules in `S.ruling₂` have `TransversalRuling` equal to
`S.ruling₁`. -/
lemma RuledSurface.transversalRuling_eq_ruling₁ [EquipalAxiom P L] (S : RuledSurface P L)
    {r₁ r₂ r₃ : L} (hr₁ : r₁ ∈ S.ruling₂) (hr₂ : r₂ ∈ S.ruling₂) (hr₃ : r₃ ∈ S.ruling₂)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    TransversalRuling (P := P) r₁ r₂ r₃ = S.ruling₁ :=
  S.swap.transversalRuling_eq_ruling₂ hr₁ hr₂ hr₃ h12 h13 h23

/-- For any line `r`, there exist two distinct rules `u, v ∈ S.ruling₁` both distinct from `r`. -/
lemma RuledSurface.exists_pair_in_ruling₁ (S : RuledSurface P L) (r : L) :
    ∃ u v : L, u ∈ S.ruling₁ ∧ v ∈ S.ruling₁ ∧ r ≠ u ∧ r ≠ v ∧ u ≠ v := by
  obtain ⟨a', b', c', hgp', _, _, _, h₁⟩ := S.exists_gen₂
  obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ :=
    exists_three_rules_in_transversalRuling hgp'
  rw [← h₁] at hu₁ hu₂ hu₃
  by_cases hru₁ : r = u₁
  · subst hru₁; exact ⟨u₂, u₃, hu₂, hu₃, h12, h13, h23⟩
  · by_cases hru₂ : r = u₂
    · subst hru₂; exact ⟨u₁, u₃, hu₁, hu₃, Ne.symm h12, h23, h13⟩
    · exact ⟨u₁, u₂, hu₁, hu₂, hru₁, hru₂, h12⟩

/-- A point lies on the doubly-ruled surface `S` if and only if it lies on some rule of the
opposite ruling `S.ruling₂`. -/
theorem mem_ruledSurface_iff_exists_ruling₂ [EquipalAxiom P L] {S : RuledSurface P L} {X : P} :
    X ∈ S ↔ ∃ r₂ ∈ S.ruling₂, X ∈ r₂ := by
  constructor
  · rintro ⟨r₁, hr₁, hXr₁⟩
    obtain ⟨u, v, hu, hv, hru, hrv, huv⟩ := S.exists_pair_in_ruling₁ r₁
    have hgp : InGeneralPosition3 (P := P) r₁ u v :=
      ⟨S.pairwise_skew_ruling₁ hr₁ hu hru, S.pairwise_skew_ruling₁ hr₁ hv hrv,
        S.pairwise_skew_ruling₁ hu hv huv⟩
    let r₂ := uniqueRuleThroughPoint hgp hXr₁
    have hr₂_in : r₂ ∈ S.ruling₂ := by
      rw [← S.transversalRuling_eq_ruling₂ hr₁ hu hv hru hrv huv]
      exact uniqueRuleThroughPoint_mem_transversalRuling hgp hXr₁
    exact ⟨r₂, hr₂_in, mem_uniqueRuleThroughPoint hgp hXr₁⟩
  · rintro ⟨r₂, hr₂, hXr₂⟩
    obtain ⟨u, v, hu, hv, hru, hrv, huv⟩ := S.swap.exists_pair_in_ruling₁ r₂
    have hgp : InGeneralPosition3 (P := P) r₂ u v :=
      ⟨S.pairwise_skew_ruling₂ hr₂ hu hru, S.pairwise_skew_ruling₂ hr₂ hv hrv,
        S.pairwise_skew_ruling₂ hu hv huv⟩
    let r₁ := uniqueRuleThroughPoint hgp hXr₂
    have hr₁_in : r₁ ∈ S.ruling₁ := by
      rw [← S.transversalRuling_eq_ruling₁ hr₂ hu hv hru hrv huv]
      exact uniqueRuleThroughPoint_mem_transversalRuling hgp hXr₂
    exact ⟨r₁, hr₁_in, mem_uniqueRuleThroughPoint hgp hXr₂⟩

/-- Through every point `X ∈ S` there passes a unique rule in `S.ruling₁`. -/
theorem existsUnique_ruling₁_through_point (S : RuledSurface P L) {X : P} (hX : X ∈ S) :
    ∃! r₁ : L, r₁ ∈ S.ruling₁ ∧ X ∈ r₁ := by
  obtain ⟨r₁, hr₁, hXr₁⟩ := hX
  refine ⟨r₁, ⟨hr₁, hXr₁⟩, fun r' ⟨hr', hXr'⟩ ↦ ?_⟩
  by_contra hne
  exact S.pairwise_skew_ruling₁ hr' hr₁ hne X ⟨hXr', hXr₁⟩

/-- Through every point `X ∈ S` there passes a unique rule in `S.ruling₂`. -/
theorem existsUnique_ruling₂_through_point [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : ∃! r₂ : L, r₂ ∈ S.ruling₂ ∧ X ∈ r₂ := by
  obtain ⟨r₂, hr₂, hXr₂⟩ := mem_ruledSurface_iff_exists_ruling₂.mp hX
  refine ⟨r₂, ⟨hr₂, hXr₂⟩, fun r' ⟨hr', hXr'⟩ ↦ ?_⟩
  by_contra hne
  exact S.pairwise_skew_ruling₂ hr' hr₂ hne X ⟨hXr', hXr₂⟩

/-- The unique rule in `S.ruling₁` passing through `X ∈ S`. -/
noncomputable def RuledSurface.rule₁ (S : RuledSurface P L) {X : P} (hX : X ∈ S) : L :=
  (existsUnique_ruling₁_through_point S hX).choose

/-- `S.rule₁ hX` belongs to `S.ruling₁`. -/
@[simp] lemma RuledSurface.rule₁_mem_ruling₁ (S : RuledSurface P L) {X : P} (hX : X ∈ S) :
    S.rule₁ hX ∈ S.ruling₁ := (existsUnique_ruling₁_through_point S hX).choose_spec.1.1

/-- `X` lies on `S.rule₁ hX`. -/
@[simp] lemma RuledSurface.mem_rule₁ (S : RuledSurface P L) {X : P} (hX : X ∈ S) :
    X ∈ S.rule₁ hX := (existsUnique_ruling₁_through_point S hX).choose_spec.1.2

/-- The unique rule in `S.ruling₂` passing through `X ∈ S`. -/
noncomputable def RuledSurface.rule₂ [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : L := (existsUnique_ruling₂_through_point S hX).choose

/-- `S.rule₂ hX` belongs to `S.ruling₂`. -/
@[simp] lemma RuledSurface.rule₂_mem_ruling₂ [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : S.rule₂ hX ∈ S.ruling₂ :=
  (existsUnique_ruling₂_through_point S hX).choose_spec.1.1

/-- `X` lies on `S.rule₂ hX`. -/
@[simp] lemma RuledSurface.mem_rule₂ [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : X ∈ S.rule₂ hX :=
  (existsUnique_ruling₂_through_point S hX).choose_spec.1.2

/-- The two rules `S.rule₁ hX` and `S.rule₂ hX` through `X ∈ S` are distinct. -/
lemma RuledSurface.rule₁_ne_rule₂ [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : S.rule₁ hX ≠ S.rule₂ hX :=
  fun h ↦ Set.disjoint_left.mp S.ruling₁_disjoint_ruling₂
    (S.rule₁_mem_ruling₁ hX) (h ▸ S.rule₂_mem_ruling₂ hX)

/-- The two rules `S.rule₁ hX` and `S.rule₂ hX` through `X ∈ S` meet at `X`. -/
lemma RuledSurface.rule₁_meets_rule₂ [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : LinesMeet (P := P) (S.rule₁ hX) (S.rule₂ hX) :=
  ⟨X, S.mem_rule₁ hX, S.mem_rule₂ hX⟩

/-- The *tangent plane* to a doubly-ruled surface `S` at `X ∈ S`, spanned by the two rules
`S.rule₁ hX` and `S.rule₂ hX` through `X`. -/
noncomputable def tangentPlane [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : Plane P L :=
  planeOfIntersectingLines (S.rule₁_ne_rule₂ hX) (S.rule₁_meets_rule₂ hX)

/-- The first rule `S.rule₁ hX` lies in `tangentPlane S hX`. -/
lemma rule₁_lineInPlane_tangentPlane [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : LineInPlane (S.rule₁ hX) (tangentPlane S hX) :=
  left_lineInPlane_planeOfIntersectingLines _ _

/-- The second rule `S.rule₂ hX` lies in `tangentPlane S hX`. -/
lemma rule₂_lineInPlane_tangentPlane [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : LineInPlane (S.rule₂ hX) (tangentPlane S hX) :=
  right_lineInPlane_planeOfIntersectingLines _ _

/-- `X` lies in `tangentPlane S hX`. -/
lemma point_mem_tangentPlane [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) : X ∈ tangentPlane S hX :=
  rule₁_lineInPlane_tangentPlane S hX X (S.mem_rule₁ hX)

/-- Predicate asserting that `π` is a tangent plane to the doubly-ruled surface `S`. -/
def isTangentPlane [EquipalAxiom P L] (S : RuledSurface P L) (π : Plane P L) : Prop :=
  ∃ (X : P) (hX : X ∈ S), π = tangentPlane S hX

/-- Definitional unfolding of `isTangentPlane`. -/
lemma isTangentPlane_def [EquipalAxiom P L] (S : RuledSurface P L) (π : Plane P L) :
    isTangentPlane S π = ∃ (X : P) (hX : X ∈ S), π = tangentPlane S hX := rfl

/-- Explicit characterization of `isTangentPlane`. -/
@[simp] lemma isTangentPlane_iff [EquipalAxiom P L] {S : RuledSurface P L} {π : Plane P L} :
    isTangentPlane S π ↔ ∃ (X : P) (hX : X ∈ S), π = tangentPlane S hX := Iff.rfl

/-- Any line meeting a doubly-ruled surface `S` in at least three distinct points belongs to
`S.ruling₁` or `S.ruling₂`. -/
theorem line_mem_ruling_of_three_points [EquipalAxiom P L] {S : RuledSurface P L} {l : L}
    {X₁ X₂ X₃ : P} (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h23 : X₂ ≠ X₃)
    (hX₁S : X₁ ∈ S) (hX₂S : X₂ ∈ S) (hX₃S : X₃ ∈ S)
    (hX₁l : X₁ ∈ l) (hX₂l : X₂ ∈ l) (hX₃l : X₃ ∈ l) :
    l ∈ S.ruling₁ ∨ l ∈ S.ruling₂ := by
  let r₁ := S.rule₁ hX₁S
  by_cases hlr₁ : l = r₁
  · exact Or.inl (hlr₁ ▸ S.rule₁_mem_ruling₁ hX₁S)
  have hX₂_not_r₁ : X₂ ∉ r₁ := fun hX₂r₁ ↦
    hlr₁ ((join_eq_of_mem h12 hX₁l hX₂l).symm.trans (join_eq_of_mem h12 (S.mem_rule₁ hX₁S) hX₂r₁))
  have hX₃_not_r₁ : X₃ ∉ r₁ := fun hX₃r₁ ↦
    hlr₁ ((join_eq_of_mem h13 hX₁l hX₃l).symm.trans (join_eq_of_mem h13 (S.mem_rule₁ hX₁S) hX₃r₁))
  let u₂ := S.rule₁ hX₂S
  let u₃ := S.rule₁ hX₃S
  have h1u₂ : r₁ ≠ u₂ := fun h ↦ hX₂_not_r₁ (h ▸ S.mem_rule₁ hX₂S)
  have h1u₃ : r₁ ≠ u₃ := fun h ↦ hX₃_not_r₁ (h ▸ S.mem_rule₁ hX₃S)
  by_cases hu₂₃ : u₂ = u₃
  · have hl_eq : l = u₂ := (join_eq_of_mem h23 hX₂l hX₃l).symm.trans
      (join_eq_of_mem h23 (S.mem_rule₁ hX₂S) (hu₂₃ ▸ S.mem_rule₁ hX₃S))
    exact Or.inl (hl_eq ▸ S.rule₁_mem_ruling₁ hX₂S)
  · right
    rw [← S.transversalRuling_eq_ruling₂
      (S.rule₁_mem_ruling₁ hX₁S) (S.rule₁_mem_ruling₁ hX₂S) (S.rule₁_mem_ruling₁ hX₃S)
      h1u₂ h1u₃ hu₂₃]
    exact ⟨⟨X₁, hX₁l, S.mem_rule₁ hX₁S⟩, ⟨X₂, hX₂l, S.mem_rule₁ hX₂S⟩,
      ⟨X₃, hX₃l, S.mem_rule₁ hX₃S⟩⟩

end EquipalAndRuledSurfaces

end Papers.arxiv_2410_16667

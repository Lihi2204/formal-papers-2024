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

public import PaperLib.Combinatorics.Configuration.Tactical

/-!
# Synthetic Projective Space, Incidence Operations, and Flats

This module formalizes Axioms 1–4 of Section 6 of Abreu and Bracho
(`arXiv:2410.16667v1`) together with the basic line-joining, line-intersection, and flat-closure
calculus used throughout Sections 2–6:

- `ProjectiveSpace`: `Configuration.HasLines` enriched with Veblen–Young (Pasch) incidence,
  existence of skew lines, and at least three points per line, plus `ProjectiveSpace.ofAxioms`.
- `LinesMeet`, `LinesSkew`, `join`, `meetPoint`, `pasch`: core incidence operations and
  uniqueness characterizations.
- `IsFlat`, `planeCarrier`: subspaces closed under line-joining and carriers spanned by a line
  and a non-incident point, proving flatness, base-point replacement, line-intersection in a
  plane carrier, and base-line replacement from Veblen–Young alone.

## Main declarations

- `Papers.«arxiv-2410.16667».ProjectiveSpace`, `ProjectiveSpace.ofAxioms`, `join`, `meetPoint`,
  `pasch`
- `Papers.«arxiv-2410.16667».LinesMeet`, `LinesSkew`, `IsFlat`, `planeCarrier`,
  `isFlat_planeCarrier`, `lines_meet_in_planeCarrier`

## Source correspondence

- Section 6, Axioms 1–4 (`HarmonicCurves.tex`):
  `ProjectiveSpace`, `ProjectiveSpace.ofAxioms`.
- Section 6 (flats and 2-flats): `IsFlat`, `planeCarrier`, `isFlat_planeCarrier`,
  `lines_meet_in_planeCarrier`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section ProjectiveSpaceAxioms

/-- Synthetic projective space of dimension at least `3` satisfying Axioms 1–4:
unique joining lines (`Configuration.HasLines`), the Veblen–Young (Pasch) axiom, existence of
skew lines, and at least three points on every line. -/
class ProjectiveSpace (P L : Type*) [Membership P L] extends
    Configuration.HasLines P L where
  /-- Axiom 2 (Veblen–Young / Pasch): if four distinct points `a, b, c, d` have intersecting
  joins `a ∨ b` and `c ∨ d`, then `a ∨ c` and `b ∨ d` also intersect. -/
  veblen_young :
    ∀ {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (_had : a ≠ d)
      (_hbc : b ≠ c) (hbd : b ≠ d),
      (∃ x : P, x ∈ mkLine hab ∧ x ∈ mkLine hcd) →
        ∃ y : P, y ∈ mkLine hac ∧ y ∈ mkLine hbd
  /-- Axiom 3: there exist two skew lines (at least 3-dimensional). -/
  exists_skew_lines : ∃ l₁ l₂ : L, ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂)
  /-- Axiom 4: every line contains at least three distinct points. -/
  three_points_on_line :
    ∀ l : L, ∃ a b c : P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l

/-- Construct a `ProjectiveSpace` directly from raw Axioms 1–4 of Section 6, deducing
`Configuration.Nondegenerate` and `Configuration.HasLines`. -/
@[instance_reducible]
noncomputable def ProjectiveSpace.ofAxioms {P L : Type*} [Membership P L]
    (h_line : ∀ {a b : P}, a ≠ b → ∃! l : L, a ∈ l ∧ b ∈ l)
    (h_vy : ∀ {a b c d : P} {lab lcd lac lbd : L},
      a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      a ∈ lab → b ∈ lab → c ∈ lcd → d ∈ lcd →
      a ∈ lac → c ∈ lac → b ∈ lbd → d ∈ lbd →
      (∃ x : P, x ∈ lab ∧ x ∈ lcd) → ∃ y : P, y ∈ lac ∧ y ∈ lbd)
    (h_skew : ∃ l₁ l₂ : L, ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂))
    (h_three : ∀ l : L, ∃ a b c : P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l) :
    ProjectiveSpace P L := by
  classical
  have h_eq_or_eq : ∀ {p₁ p₂ : P} {l₁ l₂ : L},
      p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂ := by
    intro p₁ p₂ l₁ l₂ hp₁₁ hp₂₁ hp₁₂ hp₂₂
    by_cases hne : p₁ = p₂
    · exact Or.inl hne
    · exact Or.inr ((h_line hne).unique ⟨hp₁₁, hp₂₁⟩ ⟨hp₁₂, hp₂₂⟩)
  have h_nd : Configuration.Nondegenerate P L :=
    { exists_point := fun l ↦ by
        obtain ⟨l₁, l₂, hdisj⟩ := h_skew
        by_cases hl : l = l₁
        · obtain ⟨a, -, -, -, -, -, ha, -, -⟩ := h_three l₂
          exact ⟨a, fun hal ↦ hdisj a ⟨hl ▸ hal, ha⟩⟩
        · obtain ⟨a, b, -, hab, -, -, ha, hb, -⟩ := h_three l₁
          by_cases hal : a ∈ l
          · exact ⟨b, fun hbl ↦ hl ((h_eq_or_eq ha hb hal hbl).resolve_left hab).symm⟩
          · exact ⟨a, hal⟩
      exists_line := fun p ↦ by
        obtain ⟨l₁, l₂, hdisj⟩ := h_skew
        by_cases hp : p ∈ l₁
        · exact ⟨l₂, fun hp₂ ↦ hdisj p ⟨hp, hp₂⟩⟩
        · exact ⟨l₁, hp⟩
      eq_or_eq := h_eq_or_eq }
  have h_hl : Configuration.HasLines P L :=
    { toNondegenerate := h_nd
      mkLine := fun hne ↦ (h_line hne).choose
      mkLine_ax := fun hne ↦ (h_line hne).choose_spec.1 }
  exact
    { toHasLines := h_hl
      veblen_young := fun hab hcd hac had hbc hbd hm ↦
        h_vy hab hcd hac had hbc hbd
          (h_hl.mkLine_ax hab).1 (h_hl.mkLine_ax hab).2
          (h_hl.mkLine_ax hcd).1 (h_hl.mkLine_ax hcd).2
          (h_hl.mkLine_ax hac).1 (h_hl.mkLine_ax hac).2
          (h_hl.mkLine_ax hbd).1 (h_hl.mkLine_ax hbd).2 hm
      exists_skew_lines := h_skew
      three_points_on_line := h_three }

end ProjectiveSpaceAxioms

section LineAPI

variable {P L : Type*} [Membership P L]

/-- Two lines `l₁` and `l₂` meet (have a common point). -/
def LinesMeet (l₁ l₂ : L) : Prop := ∃ p : P, p ∈ l₁ ∧ p ∈ l₂

/-- Definitional unfolding of `LinesMeet`. -/
lemma linesMeet_def (l₁ l₂ : L) : LinesMeet (P := P) l₁ l₂ = ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := rfl

/-- Explicit characterization of `LinesMeet`. -/
@[simp] lemma linesMeet_iff {l₁ l₂ : L} :
    LinesMeet (P := P) l₁ l₂ ↔ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := Iff.rfl

/-- Symmetry of `LinesMeet`. -/
lemma LinesMeet.symm {l₁ l₂ : L} (h : LinesMeet (P := P) l₁ l₂) : LinesMeet (P := P) l₂ l₁ :=
  let ⟨p, hp₁, hp₂⟩ := h; ⟨p, hp₂, hp₁⟩

/-- Two lines `l₁` and `l₂` are skew (disjoint). -/
def LinesSkew (l₁ l₂ : L) : Prop := ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂)

/-- Definitional unfolding of `LinesSkew`. -/
lemma linesSkew_def (l₁ l₂ : L) : LinesSkew (P := P) l₁ l₂ = ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂) := rfl

/-- Explicit characterization of `LinesSkew`. -/
@[simp] lemma linesSkew_iff {l₁ l₂ : L} :
    LinesSkew (P := P) l₁ l₂ ↔ ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂) := Iff.rfl

/-- Symmetry of `LinesSkew`. -/
lemma LinesSkew.symm {l₁ l₂ : L} (h : LinesSkew (P := P) l₁ l₂) : LinesSkew (P := P) l₂ l₁ :=
  fun p ⟨hp₂, hp₁⟩ ↦ h p ⟨hp₁, hp₂⟩

end LineAPI

section HasLinesHelpers

variable {P L : Type*} [Membership P L] [Configuration.HasLines P L]

/-- Unique joining line `a ∨ b` of two distinct points `a ≠ b`. -/
noncomputable def join {a b : P} (h : a ≠ b) : L := Configuration.HasLines.mkLine h

/-- Definitional unfolding of `join`. -/
lemma join_def {a b : P} (h : a ≠ b) : join (L := L) h = Configuration.HasLines.mkLine h := rfl

/-- The first endpoint `a` lies on `join h`. -/
@[simp] lemma mem_join_left {a b : P} (h : a ≠ b) : a ∈ join (L := L) h :=
  (Configuration.HasLines.mkLine_ax h).1

/-- The second endpoint `b` lies on `join h`. -/
@[simp] lemma mem_join_right {a b : P} (h : a ≠ b) : b ∈ join (L := L) h :=
  (Configuration.HasLines.mkLine_ax h).2

/-- Proof irrelevance for `join`. -/
lemma join_irrel {a b : P} (h₁ h₂ : a ≠ b) : join (L := L) h₁ = join (L := L) h₂ := rfl

/-- Symmetry `join h = join (Ne.symm h)`. -/
lemma join_comm {a b : P} (h : a ≠ b) : join (L := L) h = join (L := L) (Ne.symm h) :=
  Configuration.PartialLinear.eq_of_ne_point h
    (mem_join_left h) (mem_join_right h) (mem_join_right (Ne.symm h)) (mem_join_left (Ne.symm h))

/-- A line `l` equals `join h` iff it contains both endpoints `a` and `b`. -/
lemma eq_join_iff {a b : P} (h : a ≠ b) {l : L} :
    l = join (L := L) h ↔ a ∈ l ∧ b ∈ l :=
  ⟨fun hl ↦ hl ▸ ⟨mem_join_left h, mem_join_right h⟩,
    fun ⟨ha, hb⟩ ↦ Configuration.PartialLinear.eq_of_ne_point h
      ha hb (mem_join_left h) (mem_join_right h)⟩

/-- `join h = l` iff `l` contains both endpoints `a` and `b`. -/
lemma join_eq_iff {a b : P} (h : a ≠ b) {l : L} :
    join (L := L) h = l ↔ a ∈ l ∧ b ∈ l :=
  eq_comm.trans (eq_join_iff h)

/-- If `a` and `b` lie on `l` and `a ≠ b`, then `join h = l`. -/
lemma join_eq_of_mem {a b : P} (h : a ≠ b) {l : L} (ha : a ∈ l) (hb : b ∈ l) :
    join (L := L) h = l :=
  (join_eq_iff h).mpr ⟨ha, hb⟩

/-- Two distinct lines meeting in a point intersect uniquely at that point. -/
lemma existsUnique_point_of_linesMeet {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : ∃! p : P, p ∈ l₁ ∧ p ∈ l₂ :=
  let ⟨p, hp₁, hp₂⟩ := hm
  ⟨p, ⟨hp₁, hp₂⟩, fun _ hq ↦
    Configuration.PartialLinear.eq_of_ne_line hne hq.1 hp₁ hq.2 hp₂⟩

/-- Unique intersection point `l₁ ∧ l₂` of two distinct intersecting lines. -/
noncomputable def meetPoint {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : P :=
  (existsUnique_point_of_linesMeet hne hm).choose

/-- Definitional unfolding of `meetPoint`. -/
lemma meetPoint_def {l₁ l₂ : L} (hne : l₁ ≠ l₂) (hm : LinesMeet (P := P) l₁ l₂) :
    meetPoint hne hm = (existsUnique_point_of_linesMeet hne hm).choose := rfl

/-- `meetPoint hne hm` lies on the first line `l₁`. -/
@[simp] lemma meetPoint_mem_left {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : meetPoint hne hm ∈ l₁ :=
  (existsUnique_point_of_linesMeet hne hm).choose_spec.1.1

/-- `meetPoint hne hm` lies on the second line `l₂`. -/
@[simp] lemma meetPoint_mem_right {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : meetPoint hne hm ∈ l₂ :=
  (existsUnique_point_of_linesMeet hne hm).choose_spec.1.2

/-- Characterization of equality with `meetPoint hne hm`. -/
lemma eq_meetPoint_iff {l₁ l₂ : L} (hne : l₁ ≠ l₂) (hm : LinesMeet (P := P) l₁ l₂)
    {p : P} : p = meetPoint hne hm ↔ p ∈ l₁ ∧ p ∈ l₂ :=
  ⟨fun h ↦ h ▸ ⟨meetPoint_mem_left hne hm, meetPoint_mem_right hne hm⟩,
    fun hp ↦ (existsUnique_point_of_linesMeet hne hm).choose_spec.2 p hp⟩

end HasLinesHelpers

section ProjectiveSpaceBasic

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

/-- Every line has at least one point. -/
lemma exists_point_on_line (l : L) : ∃ p : P, p ∈ l :=
  let ⟨a, _, _, _, _, _, ha, _, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
  ⟨a, ha⟩

/-- Every skew pair is distinct. -/
lemma LinesSkew.ne_of_space {l₁ l₂ : L} (h : LinesSkew (P := P) l₁ l₂) : l₁ ≠ l₂ := by
  rintro rfl
  obtain ⟨p, hp⟩ := exists_point_on_line (P := P) l₁
  exact h p ⟨hp, hp⟩

/-- Every line contains a point distinct from any given point `a`. -/
lemma exists_point_on_line_ne (l : L) (a : P) : ∃ b : P, b ∈ l ∧ b ≠ a := by
  obtain ⟨x, y, _, hxy, _, _, hx, hy, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
  by_cases hxa : x = a
  · exact ⟨y, hy, hxa ▸ Ne.symm hxy⟩
  · exact ⟨x, hx, hxa⟩

/-- Every line contains a point distinct from any two given points `a` and `b`. -/
lemma exists_third_point_on_line (l : L) (a b : P) : ∃ c : P, c ∈ l ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := ProjectiveSpace.three_points_on_line (P := P) l
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b
    · exact ⟨z, hz, Ne.symm hxz, hyb ▸ Ne.symm hyz⟩
    · exact ⟨y, hy, Ne.symm hxy, hyb⟩
  · by_cases hxb : x = b
    · subst hxb
      by_cases hya : y = a
      · exact ⟨z, hz, hya ▸ Ne.symm hyz, Ne.symm hxz⟩
      · exact ⟨y, hy, hya, Ne.symm hxy⟩
    · exact ⟨x, hx, hxa, hxb⟩

/-- General Pasch (Veblen–Young) lemma: whenever `a ≠ b`, `c ≠ d`, `a ≠ c`, `b ≠ d` and
`join hab` meets `join hcd`, the cross-joins `join hac` and `join hbd` also meet (allowing
`a = d` or `b = c`). -/
theorem pasch {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (hm : LinesMeet (join (L := L) hab) (join (L := L) hcd)) :
    LinesMeet (join (L := L) hac) (join (L := L) hbd) := by
  by_cases had : a = d
  · subst had; exact ⟨a, mem_join_left hac, mem_join_right hbd⟩
  · by_cases hbc : b = c
    · subst hbc; exact ⟨b, mem_join_right hac, mem_join_left hbd⟩
    · exact ProjectiveSpace.veblen_young hab hcd hac had hbc hbd hm

end ProjectiveSpaceBasic

section FlatsAndPlanes

variable {P L : Type*} [Membership P L]

/-- A subset `S ⊆ P` is a *flat* (linear subspace) if whenever two distinct points lie in `S`,
the entire line joining them is contained in `S`. -/
def IsFlat [Configuration.HasLines P L] (S : Set P) : Prop :=
  ∀ ⦃a b : P⦄, a ∈ S → b ∈ S → ∀ h : a ≠ b, ∀ x ∈ join (L := L) h, x ∈ S

/-- Definitional unfolding of `IsFlat`. -/
lemma isFlat_def [Configuration.HasLines P L] (S : Set P) :
    IsFlat (P := P) (L := L) S =
      ∀ ⦃a b : P⦄, a ∈ S → b ∈ S → ∀ h : a ≠ b, ∀ x ∈ join (L := L) h, x ∈ S := rfl

/-- Explicit characterization of `IsFlat`. -/
@[simp] lemma isFlat_iff [Configuration.HasLines P L] {S : Set P} :
    IsFlat (P := P) (L := L) S ↔
      ∀ ⦃a b : P⦄, a ∈ S → b ∈ S → ∀ h : a ≠ b, ∀ x ∈ join (L := L) h, x ∈ S := Iff.rfl

/-- Carrier set spanned by a line `l` and a point `p`: all points on `l` together with all
points on lines joining points of `l` to `p`. -/
def planeCarrier [Configuration.HasLines P L] (l : L) (p : P) : Set P :=
  {x : P | x ∈ l ∨ ∃ y ∈ l, ∃ h : y ≠ p, x ∈ join (L := L) h}

/-- Definitional unfolding of `planeCarrier`. -/
lemma planeCarrier_def [Configuration.HasLines P L] (l : L) (p : P) :
    planeCarrier l p = {x : P | x ∈ l ∨ ∃ y ∈ l, ∃ h : y ≠ p, x ∈ join (L := L) h} := rfl

section PlaneCarrierProps

variable [ProjectiveSpace P L]

/-- Every point of `l` belongs to `planeCarrier l p`. -/
lemma mem_planeCarrier_of_mem {l : L} (p : P) {x : P} (hx : x ∈ l) :
    x ∈ planeCarrier l p := Or.inl hx

/-- If `p ∉ l`, then `p ∈ planeCarrier l p`. -/
lemma mem_planeCarrier_self {l : L} {p : P} (hp : p ∉ l) : p ∈ planeCarrier l p := by
  obtain ⟨y, hy⟩ := exists_point_on_line (P := P) l
  have hyp : y ≠ p := fun h ↦ hp (h ▸ hy)
  exact Or.inr ⟨y, hy, hyp, mem_join_right hyp⟩

/-- Any point on a join `join hyp` from `y ∈ l` to `p` lies in `planeCarrier l p`. -/
lemma mem_planeCarrier_of_mem_join {l : L} {p y : P} (hy : y ∈ l) (hyp : y ≠ p)
    {x : P} (hx : x ∈ join (L := L) hyp) : x ∈ planeCarrier l p :=
  Or.inr ⟨y, hy, hyp, hx⟩

private lemma planeCarrier_step_line_point {l : L} {p : P} (hp : p ∉ l)
    {x₁ x₂ : P} (hx₁ : x₁ ∈ l) (hx₂ : x₂ ∈ planeCarrier l p) (hx₂l : x₂ ∉ l)
    (hne : x₁ ≠ x₂) {z : P} (hz : z ∈ join (L := L) hne) :
    z ∈ planeCarrier l p := by
  by_cases hzp : z = p
  · subst hzp; exact mem_planeCarrier_self hp
  by_cases hzx₁ : z = x₁
  · subst hzx₁; exact mem_planeCarrier_of_mem p hx₁
  by_cases hzx₂ : z = x₂
  · subst hzx₂; exact hx₂
  by_cases hx₂p : x₂ = p
  · subst hx₂p; exact mem_planeCarrier_of_mem_join hx₁ hne hz
  rcases hx₂ with hx₂_mem | ⟨y₂, hy₂, hy₂p, hx₂y₂p⟩
  · exact absurd hx₂_mem hx₂l
  · by_cases hx₁y₂ : x₁ = y₂
    · subst hx₁y₂
      have hjeq : join (L := L) hne = join hy₂p :=
        join_eq_of_mem hne (mem_join_left hy₂p) hx₂y₂p
      exact mem_planeCarrier_of_mem_join hy₂ hy₂p (hjeq ▸ hz)
    · by_cases hzl : z ∈ l
      · exact mem_planeCarrier_of_mem p hzl
      have hl : l = join (L := L) (Ne.symm hx₁y₂) := (eq_join_iff _).mpr ⟨hy₂, hx₁⟩
      have hzx₁' : z ≠ x₁ := hzx₁
      have hzp' : z ≠ p := hzp
      have hy₂p' : y₂ ≠ p := hy₂p
      have hm : LinesMeet (join (L := L) (Ne.symm hy₂p')) (join (L := L) hzx₁') := by
        refine ⟨x₂, ?_, ?_⟩
        · rw [← join_comm hy₂p']; exact hx₂y₂p
        · have heq : join (L := L) hzx₁' = join hne :=
            join_eq_of_mem hzx₁' hz (mem_join_left hne)
          rw [heq]; exact mem_join_right hne
      obtain ⟨w, hwpz, hwy₂x₁⟩ :=
        pasch (Ne.symm hy₂p') hzx₁' (Ne.symm hzp') (Ne.symm hx₁y₂) hm
      have hwl : w ∈ l := hl ▸ hwy₂x₁
      have hwp : w ≠ p := fun h ↦ hp (h ▸ hwl)
      have hjeq : join (L := L) (Ne.symm hwp) = join (Ne.symm hzp') :=
        join_eq_of_mem (Ne.symm hwp) (mem_join_left (Ne.symm hzp')) hwpz
      have hz_mem : z ∈ join (L := L) (Ne.symm hwp) := hjeq ▸ mem_join_right (Ne.symm hzp')
      exact mem_planeCarrier_of_mem_join hwl hwp (join_comm (L := L) hwp ▸ hz_mem)

/-- Whenever `p ∉ l`, `planeCarrier l p` is closed under taking lines (`IsFlat`). -/
theorem isFlat_planeCarrier {l : L} {p : P} (hp : p ∉ l) :
    IsFlat (P := P) (L := L) (planeCarrier l p) := by
  intro a b ha hb hab z hz
  by_cases ha_l : a ∈ l <;> by_cases hb_l : b ∈ l
  · exact mem_planeCarrier_of_mem p ((join_eq_of_mem hab ha_l hb_l) ▸ hz)
  · exact planeCarrier_step_line_point hp ha_l hb hb_l hab hz
  · have hba : join (L := L) hab = join (Ne.symm hab) := join_comm hab
    exact planeCarrier_step_line_point hp hb_l ha ha_l (Ne.symm hab) (hba ▸ hz)
  · by_cases hap : a = p
    · subst hap
      rcases hb with hbl | ⟨y₂, hy₂, hy₂p, hby₂p⟩
      · exact absurd hbl hb_l
      · have hjeq : join (L := L) hab = join (Ne.symm hy₂p) :=
          join_eq_of_mem hab (mem_join_left (Ne.symm hy₂p)) (join_comm (L := L) hy₂p ▸ hby₂p)
        rw [hjeq, ← join_comm (L := L) hy₂p] at hz
        exact mem_planeCarrier_of_mem_join hy₂ hy₂p hz
    by_cases hbp : b = p
    · subst hbp
      rcases ha with hal | ⟨y₁, hy₁, hy₁p, hay₁p⟩
      · exact absurd hal ha_l
      · have hjeq : join (L := L) hab = join hy₁p :=
          join_eq_of_mem hab hay₁p (mem_join_right hy₁p)
        exact mem_planeCarrier_of_mem_join hy₁ hy₁p (hjeq ▸ hz)
    rcases ha with hal | ⟨y₁, hy₁, hy₁p, hay₁p⟩
    · exact absurd hal ha_l
    rcases hb with hbl | ⟨y₂, hy₂, hy₂p, hby₂p⟩
    · exact absurd hbl hb_l
    by_cases hy₁₂ : y₁ = y₂
    · subst hy₁₂
      have hjeq : join (L := L) hab = join hy₁p :=
        join_eq_of_mem hab hay₁p hby₂p
      exact mem_planeCarrier_of_mem_join hy₁ hy₁p (hjeq ▸ hz)
    · have hay₁ : a ≠ y₁ := fun h ↦ ha_l (h ▸ hy₁)
      have hby₂ : b ≠ y₂ := fun h ↦ hb_l (h ▸ hy₂)
      have hm : LinesMeet (join (L := L) hay₁) (join (L := L) hby₂) := by
        refine ⟨p, ?_, ?_⟩
        · have h1 : join (L := L) hay₁ = join (L := L) hy₁p :=
            join_eq_of_mem hay₁ hay₁p (mem_join_left hy₁p)
          exact h1 ▸ mem_join_right hy₁p
        · have h2 : join (L := L) hby₂ = join (L := L) hy₂p :=
            join_eq_of_mem hby₂ hby₂p (mem_join_left hy₂p)
          exact h2 ▸ mem_join_right hy₂p
      obtain ⟨w, hwab, hwy₁₂⟩ := pasch hay₁ hby₂ hab hy₁₂ hm
      have hwl : w ∈ l := (join_eq_of_mem hy₁₂ hy₁ hy₂) ▸ hwy₁₂
      have hwb : w ≠ b := fun h ↦ hb_l (h ▸ hwl)
      have hjeq : join (L := L) hab = join hwb :=
        (join_eq_of_mem hwb hwab (mem_join_right hab)).symm
      exact planeCarrier_step_line_point hp hwl
        (mem_planeCarrier_of_mem_join hy₂ hy₂p hby₂p) hb_l hwb (hjeq ▸ hz)

/-- Replacing the base point `p ∉ l` by any other point `q ∈ planeCarrier l p \ l` leaves the
plane carrier unchanged. -/
lemma planeCarrier_replace_point {l : L} {p q : P} (hp : p ∉ l) (hq : q ∈ planeCarrier l p)
    (hql : q ∉ l) : planeCarrier l q = planeCarrier l p := by
  have hflat := isFlat_planeCarrier hp
  refine Set.Subset.antisymm ?_ ?_
  · rintro x (hxl | ⟨y, hy, hyq, hxy⟩)
    · exact mem_planeCarrier_of_mem p hxl
    · exact hflat (mem_planeCarrier_of_mem p hy) hq hyq x hxy
  · intro x hx
    by_cases hxl : x ∈ l
    · exact mem_planeCarrier_of_mem q hxl
    by_cases hxq : x = q
    · subst hxq; exact mem_planeCarrier_self hql
    rcases hx with hx' | ⟨y₁, hy₁, hy₁p, hxy₁p⟩
    · exact absurd hx' hxl
    rcases hq with hql' | ⟨y₂, hy₂, hy₂p, hqy₂p⟩
    · exact absurd hql' hql
    by_cases hy₁₂ : y₁ = y₂
    · subst hy₁₂
      have hjeq : join (L := L) hxq = join hy₁p :=
        join_eq_of_mem hxq hxy₁p hqy₂p
      have hy₁_ne_q : y₁ ≠ q := fun h ↦ hql (h ▸ hy₁)
      have hjeq2 : join (L := L) hy₁_ne_q = join hxq :=
        join_eq_of_mem hy₁_ne_q (hjeq ▸ mem_join_left hy₁p) (mem_join_right hxq)
      exact mem_planeCarrier_of_mem_join hy₁ hy₁_ne_q (hjeq2 ▸ mem_join_left hxq)
    · by_cases hxp : x = p
      · subst hxp
        have hy₂q : y₂ ≠ q := fun h ↦ hql (h ▸ hy₂)
        have hjeq : join (L := L) hy₂q = join hy₂p :=
          join_eq_of_mem hy₂q (mem_join_left hy₂p) hqy₂p
        exact mem_planeCarrier_of_mem_join hy₂ hy₂q (hjeq ▸ mem_join_right hy₂p)
      by_cases hqp : q = p
      · subst hqp; exact mem_planeCarrier_of_mem_join hy₁ hy₁p hxy₁p
      have hxy₁ : x ≠ y₁ := fun h ↦ hxl (h ▸ hy₁)
      have hqy₂ : q ≠ y₂ := fun h ↦ hql (h ▸ hy₂)
      have hm : LinesMeet (join (L := L) hxy₁) (join (L := L) hqy₂) := by
        refine ⟨p, ?_, ?_⟩
        · have h1 : join (L := L) hxy₁ = join (L := L) hy₁p :=
            join_eq_of_mem hxy₁ hxy₁p (mem_join_left hy₁p)
          exact h1 ▸ mem_join_right hy₁p
        · have h2 : join (L := L) hqy₂ = join (L := L) hy₂p :=
            join_eq_of_mem hqy₂ hqy₂p (mem_join_left hy₂p)
          exact h2 ▸ mem_join_right hy₂p
      obtain ⟨w, hwxq, hwy₁₂⟩ := pasch hxy₁ hqy₂ hxq hy₁₂ hm
      have hwl : w ∈ l := (join_eq_of_mem hy₁₂ hy₁ hy₂) ▸ hwy₁₂
      have hwq : w ≠ q := fun h ↦ hql (h ▸ hwl)
      have hjeq : join (L := L) hwq = join hxq :=
        (join_eq_iff hwq).mpr ⟨hwxq, mem_join_right hxq⟩
      exact mem_planeCarrier_of_mem_join hwl hwq (hjeq ▸ mem_join_left hxq)

/-- Any line contained in `planeCarrier l p` (`p ∉ l`) either equals `l` or meets `l`. -/
lemma line_meets_of_subset_planeCarrier {l : L} {p : P} (hp : p ∉ l) {m : L}
    (hm : ∀ x : P, x ∈ m → x ∈ planeCarrier l p) : LinesMeet l m := by
  by_cases hml : m = l
  · subst hml; obtain ⟨a, ha⟩ := exists_point_on_line (P := P) m; exact ⟨a, ha, ha⟩
  obtain ⟨a, ha, hal⟩ : ∃ a : P, a ∈ m ∧ a ∉ l := by
    obtain ⟨x, y, _, hxy, _, _, hx, hy, _⟩ := ProjectiveSpace.three_points_on_line (P := P) m
    by_cases hxl : x ∈ l
    · exact ⟨y, hy, fun hyl ↦ hml ((join_eq_of_mem hxy hx hy).symm.trans
        (join_eq_of_mem hxy hxl hyl))⟩
    · exact ⟨x, hx, hxl⟩
  obtain ⟨b, hb, hba⟩ := exists_point_on_line_ne (P := P) m a
  by_cases hbl : b ∈ l
  · exact ⟨b, hbl, hb⟩
  have ha_pl := hm a ha
  have hb_pl := hm b hb
  have heq : planeCarrier l a = planeCarrier l p := planeCarrier_replace_point hp ha_pl hal
  rw [← heq] at hb_pl
  rcases hb_pl with hbl' | ⟨y, hy, hya, hbya⟩
  · exact absurd hbl' hbl
  · have hjeq : join (L := L) hba = join hya :=
      join_eq_of_mem hba hbya (mem_join_right hya)
    have hym : y ∈ m := (join_eq_of_mem hba hb ha) ▸ (hjeq ▸ mem_join_left hya)
    exact ⟨y, hy, hym⟩

/-- Any two lines contained in `planeCarrier l p` (`p ∉ l`) intersect. -/
theorem lines_meet_in_planeCarrier {l : L} {p : P} (hp : p ∉ l) {m₁ m₂ : L}
    (hm₁ : ∀ x : P, x ∈ m₁ → x ∈ planeCarrier l p)
    (hm₂ : ∀ x : P, x ∈ m₂ → x ∈ planeCarrier l p) : LinesMeet m₁ m₂ := by
  by_cases hm₁₂ : m₁ = m₂
  · subst hm₁₂; obtain ⟨a, ha⟩ := exists_point_on_line (P := P) m₁; exact ⟨a, ha, ha⟩
  by_cases hm₁l : m₁ = l
  · subst hm₁l; exact line_meets_of_subset_planeCarrier hp hm₂
  by_cases hm₂l : m₂ = l
  · subst hm₂l; exact (line_meets_of_subset_planeCarrier hp hm₁).symm
  obtain ⟨w₁, hw₁l, hw₁m₁⟩ := line_meets_of_subset_planeCarrier hp hm₁
  obtain ⟨w₂, hw₂l, hw₂m₂⟩ := line_meets_of_subset_planeCarrier hp hm₂
  obtain ⟨x₁, hx₁m₁, hx₁l⟩ : ∃ x₁ : P, x₁ ∈ m₁ ∧ x₁ ∉ l := by
    obtain ⟨u, hu, huw₁⟩ := exists_point_on_line_ne (P := P) m₁ w₁
    exact ⟨u, hu, fun hul ↦ hm₁l ((join_eq_of_mem huw₁ hu hw₁m₁).symm.trans
      (join_eq_of_mem huw₁ hul hw₁l))⟩
  obtain ⟨x₂, hx₂m₂, hx₂l⟩ : ∃ x₂ : P, x₂ ∈ m₂ ∧ x₂ ∉ l := by
    obtain ⟨v, hv, hvw₂⟩ := exists_point_on_line_ne (P := P) m₂ w₂
    exact ⟨v, hv, fun hvl ↦ hm₂l ((join_eq_of_mem hvw₂ hv hw₂m₂).symm.trans
      (join_eq_of_mem hvw₂ hvl hw₂l))⟩
  by_cases hx₁₂ : x₁ = x₂
  · exact ⟨x₁, hx₁m₁, hx₁₂ ▸ hx₂m₂⟩
  have hx₂_pl : x₂ ∈ planeCarrier l x₁ := by
    rw [planeCarrier_replace_point hp (hm₁ x₁ hx₁m₁) hx₁l]; exact hm₂ x₂ hx₂m₂
  rcases hx₂_pl with hx₂l' | ⟨y, hyl, hyx₁, hx₂yx₁⟩
  · exact absurd hx₂l' hx₂l
  · by_cases hw₁₂ : w₁ = w₂
    · exact ⟨w₁, hw₁m₁, hw₁₂ ▸ hw₂m₂⟩
    by_cases hyw₂ : y = w₂
    · subst hyw₂
      have hx₂y : x₂ ≠ y := fun h ↦ hx₂l (h ▸ hyl)
      have hm₂_eq : m₂ = join (L := L) hx₂y := (eq_join_iff _).mpr ⟨hx₂m₂, hw₂m₂⟩
      have hjeq : join (L := L) hx₂y = join hyx₁ :=
        join_eq_of_mem hx₂y hx₂yx₁ (mem_join_left hyx₁)
      have hx₁_m₂ : x₁ ∈ m₂ := by
        rw [hm₂_eq, hjeq]; exact mem_join_right hyx₁
      exact ⟨x₁, hx₁m₁, hx₁_m₂⟩
    by_cases hyw₁ : y = w₁
    · subst hyw₁
      have hx₁y : x₁ ≠ y := Ne.symm hyx₁
      have hm₁_eq : m₁ = join (L := L) hx₁y := (eq_join_iff _).mpr ⟨hx₁m₁, hw₁m₁⟩
      have hx₂_m₁ : x₂ ∈ m₁ := by
        rw [hm₁_eq, join_comm (L := L) hx₁y]; exact hx₂yx₁
      exact ⟨x₂, hx₂_m₁, hx₂m₂⟩
    · have hw₁_ne_x₁ : w₁ ≠ x₁ := fun h ↦ hx₁l (h.symm ▸ hw₁l)
      have hw₂_ne_x₂ : w₂ ≠ x₂ := fun h ↦ hx₂l (h.symm ▸ hw₂l)
      have hm_meet : LinesMeet (join (L := L) hw₁₂) (join (L := L) hx₁₂) := by
        refine ⟨y, (join_eq_of_mem hw₁₂ hw₁l hw₂l) ▸ hyl, ?_⟩
        have hjeq : join (L := L) hx₁₂ = join hyx₁ :=
          join_eq_of_mem hx₁₂ (mem_join_right hyx₁) hx₂yx₁
        exact hjeq ▸ mem_join_left hyx₁
      obtain ⟨z, hzm₁, hzm₂⟩ := pasch hw₁₂ hx₁₂ hw₁_ne_x₁ hw₂_ne_x₂ hm_meet
      exact ⟨z, (join_eq_of_mem hw₁_ne_x₁ hw₁m₁ hx₁m₁) ▸ hzm₁,
        (join_eq_of_mem hw₂_ne_x₂ hw₂m₂ hx₂m₂) ▸ hzm₂⟩

/-- Replacing both base line and base point inside `planeCarrier l p` yields the same plane. -/
lemma planeCarrier_replace_line {l m : L} {p q : P} (hp : p ∉ l)
    (hm : ∀ x : P, x ∈ m → x ∈ planeCarrier l p)
    (hq : q ∈ planeCarrier l p) (hqm : q ∉ m) :
    planeCarrier m q = planeCarrier l p := by
  have hflat_lp := isFlat_planeCarrier hp
  refine Set.Subset.antisymm ?_ ?_
  · rintro x (hxm | ⟨y, hym, hyq, hxy⟩)
    · exact hm x hxm
    · exact hflat_lp (hm y hym) hq hyq x hxy
  · intro x hx
    by_cases hxm : x ∈ m
    · exact mem_planeCarrier_of_mem q hxm
    by_cases hxq : x = q
    · subst hxq; exact mem_planeCarrier_self hqm
    have hxq_sub : ∀ z ∈ join (L := L) hxq, z ∈ planeCarrier l p :=
      fun z hz ↦ hflat_lp hx hq hxq z hz
    obtain ⟨y, hy_xq, hy_m⟩ := lines_meet_in_planeCarrier hp hxq_sub hm
    have hyq : y ≠ q := fun h ↦ hqm (h ▸ hy_m)
    have hjeq : join (L := L) hyq = join hxq :=
      (join_eq_iff hyq).mpr ⟨hy_xq, mem_join_right hxq⟩
    exact mem_planeCarrier_of_mem_join hy_m hyq (hjeq ▸ mem_join_left hxq)

end PlaneCarrierProps

end FlatsAndPlanes

end Papers.arxiv_2410_16667

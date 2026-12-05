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

public import Papers.arxiv_2410_16667.RuledSurface
public import Papers.arxiv_2410_16667.SpaceReflections

/-!
# Three-Dimensional Polarity of Doubly-Ruled Surfaces

Formalizes the 3D polarity induced by a doubly-ruled surface from Section 5 of Abreu and Bracho
(`arXiv:2410.16667v1`, `HarmonicCurves.tex`, lines 327–393):
tangent-plane properties (`mem_tangentPlane_ruledSurface_iff`, `tangentPlane_inj`,
`not_lineInPlane_ruling_of_not_isTangentPlane`), six-line Dandelin configurations
(`DandelinConfig`), polar planes and points (`polarPlane3D_aux`, `polarPlane3D`, `polarPoint3D`),
harmonic-reflection invariance (`spaceHarmonicReflection_mem_ruledSurface_iff`), Theorem
`teo:Polaridad3D` (`ruledSurfacePolarityIso`, `ruledSurface_polarity`), and polar lines
(`polarLine3D`, `polarLine3D_involutive`, `mem_polarLine3D_iff`).

All declarations are proved using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16667».DandelinConfig`, `mem_tangentPlane_ruledSurface_iff`,
  `not_lineInPlane_ruling_of_not_isTangentPlane`, `tangentPlane_inj`
- `Papers.«arxiv-2410.16667».polarPlane3D_aux`, `polarPlane3D`, `polarPlane3D_eq_of_gen`,
  `polarPoint3D`, `mem_polarPlane3D_comm`
- `Papers.«arxiv-2410.16667».ruledSurfacePolarityIso`, `ruledSurface_polarity`,
  `spaceHarmonicReflection_mem_ruledSurface_iff`
- `Papers.«arxiv-2410.16667».polarLine3D`, `polarLine3D_involutive`, `mem_polarLine3D_iff`
-/

public section

namespace Papers.arxiv_2410_16667

section RuledSurfaceTangentProps

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma RuledSurface.mem_swap_iff [EquipalAxiom P L] {S : RuledSurface P L} {X : P} :
    X ∈ S.swap ↔ X ∈ S :=
  mem_ruledSurface_iff_exists_ruling₂.symm

private lemma eq_rule₁ {S : RuledSurface P L} {X : P} (hX : X ∈ S) {r : L}
    (hr : r ∈ S.ruling₁) (hXr : X ∈ r) : S.rule₁ hX = r :=
  (existsUnique_ruling₁_through_point S hX).unique
    ⟨S.rule₁_mem_ruling₁ hX, S.mem_rule₁ hX⟩ ⟨hr, hXr⟩

private lemma eq_rule₂ [EquipalAxiom P L] {S : RuledSurface P L} {X : P} (hX : X ∈ S) {r : L}
    (hr : r ∈ S.ruling₂) (hXr : X ∈ r) : S.rule₂ hX = r :=
  (existsUnique_ruling₂_through_point S hX).unique
    ⟨S.rule₂_mem_ruling₂ hX, S.mem_rule₂ hX⟩ ⟨hr, hXr⟩

private lemma RuledSurface.tangentPlane_swap [EquipalAxiom P L] (S : RuledSurface P L) {X : P}
    (hX : X ∈ S) : tangentPlane S.swap (S.mem_swap_iff.mpr hX) = tangentPlane S hX := by
  have hX' := S.mem_swap_iff.mpr hX
  have h1 := eq_rule₁ (S := S.swap) hX' (S.rule₂_mem_ruling₂ hX) (S.mem_rule₂ hX)
  have h2 := eq_rule₂ (S := S.swap) hX' (S.rule₁_mem_ruling₁ hX) (S.mem_rule₁ hX)
  exact (Plane.eq_of_intersecting_lines (h2 ▸ rule₂_lineInPlane_tangentPlane S.swap hX')
    (h1 ▸ rule₁_lineInPlane_tangentPlane S.swap hX') (S.rule₁_ne_rule₂ hX)).trans
    (Plane.eq_of_intersecting_lines (rule₁_lineInPlane_tangentPlane S hX)
      (rule₂_lineInPlane_tangentPlane S hX) (S.rule₁_ne_rule₂ hX)).symm

private lemma RuledSurface.isTangentPlane_swap_iff [EquipalAxiom P L] (S : RuledSurface P L)
    (μ : Plane P L) : isTangentPlane S.swap μ ↔ isTangentPlane S μ :=
  ⟨fun ⟨X, hX', h⟩ ↦ ⟨X, S.mem_swap_iff.mp hX', h ▸ S.tangentPlane_swap _⟩,
   fun ⟨X, hX, h⟩ ↦ ⟨X, S.mem_swap_iff.mpr hX, h ▸ (S.tangentPlane_swap hX).symm⟩⟩

/-- A point `Y ∈ S` lies in `tangentPlane S hX` iff `Y ∈ S.rule₁ hX ∨ Y ∈ S.rule₂ hX`. -/
theorem mem_tangentPlane_ruledSurface_iff [EquipalAxiom P L] {S : RuledSurface P L} {X Y : P}
    (hX : X ∈ S) (hY : Y ∈ S) :
    Y ∈ tangentPlane S hX ↔ Y ∈ S.rule₁ hX ∨ Y ∈ S.rule₂ hX := by
  refine ⟨fun hY_tan ↦ ?_, fun h ↦ h.elim (rule₁_lineInPlane_tangentPlane S hX Y)
    (rule₂_lineInPlane_tangentPlane S hX Y)⟩
  by_cases hr₁ : S.rule₁ hY = S.rule₁ hX
  · exact Or.inl (hr₁ ▸ S.mem_rule₁ hY)
  · obtain ⟨Z, hZY, hZX⟩ := S.opposite_meet (S.rule₁ hY) (S.rule₁_mem_ruling₁ hY)
      (S.rule₂ hX) (S.rule₂_mem_ruling₂ hX)
    by_cases hZY_eq : Z = Y
    · exact Or.inr (hZY_eq ▸ hZX)
    · have hrule_tan : LineInPlane (S.rule₁ hY) (tangentPlane S hX) :=
        (join_eq_of_mem hZY_eq hZY (S.mem_rule₁ hY)) ▸
          Plane.join_mem (rule₂_lineInPlane_tangentPlane S hX Z hZX) hY_tan hZY_eq
      exact False.elim ((S.pairwise_skew_ruling₁ (S.rule₁_mem_ruling₁ hY)
        (S.rule₁_mem_ruling₁ hX) hr₁).not_linesMeet
          (Plane.lines_meet hrule_tan (rule₁_lineInPlane_tangentPlane S hX)))

/-- Symmetry of tangent-plane incidence on `S`: for `X, Y ∈ S`,
`Y ∈ tangentPlane S hX ↔ X ∈ tangentPlane S hY`. -/
lemma mem_tangentPlane_ruledSurface_comm [EquipalAxiom P L] {S : RuledSurface P L} {X Y : P}
    (hX : X ∈ S) (hY : Y ∈ S) : Y ∈ tangentPlane S hX ↔ X ∈ tangentPlane S hY := by
  have imp : ∀ {A B : P} (hA : A ∈ S) (hB : B ∈ S),
      B ∈ tangentPlane S hA → A ∈ tangentPlane S hB := fun hA hB h ↦ by
    rw [mem_tangentPlane_ruledSurface_iff hA hB] at h
    rw [mem_tangentPlane_ruledSurface_iff hB hA]
    exact h.imp (fun h1 ↦ eq_rule₁ hB (S.rule₁_mem_ruling₁ hA) h1 ▸ S.mem_rule₁ hA)
      (fun h2 ↦ eq_rule₂ hB (S.rule₂_mem_ruling₂ hA) h2 ▸ S.mem_rule₂ hA)
  exact ⟨imp hX hY, imp hY hX⟩

/-- Distinct points on a doubly-ruled surface have distinct tangent planes. -/
theorem tangentPlane_inj [EquipalAxiom P L] {S : RuledSurface P L} {X₁ X₂ : P}
    (hX₁ : X₁ ∈ S) (hX₂ : X₂ ∈ S) (heq : tangentPlane S hX₁ = tangentPlane S hX₂) :
    X₁ = X₂ := by
  have h1 : S.rule₁ hX₁ = S.rule₁ hX₂ := by
    by_contra hne
    exact (S.pairwise_skew_ruling₁ (S.rule₁_mem_ruling₁ hX₁) (S.rule₁_mem_ruling₁ hX₂)
      hne).not_linesMeet (Plane.lines_meet (rule₁_lineInPlane_tangentPlane S hX₁)
        (heq ▸ rule₁_lineInPlane_tangentPlane S hX₂))
  have h2 : S.rule₂ hX₁ = S.rule₂ hX₂ := by
    by_contra hne
    exact (S.pairwise_skew_ruling₂ (S.rule₂_mem_ruling₂ hX₁) (S.rule₂_mem_ruling₂ hX₂)
      hne).not_linesMeet (Plane.lines_meet (rule₂_lineInPlane_tangentPlane S hX₁)
        (heq ▸ rule₂_lineInPlane_tangentPlane S hX₂))
  exact Configuration.PartialLinear.eq_of_ne_line (S.rule₁_ne_rule₂ hX₁)
    (S.mem_rule₁ hX₁) (h1 ▸ S.mem_rule₁ hX₂) (S.mem_rule₂ hX₁) (h2 ▸ S.mem_rule₂ hX₂)

private lemma isTangentPlane_of_lineInPlane_ruling₁ [EquipalAxiom P L] {S : RuledSurface P L}
    {μ : Plane P L} {r₁ : L} (hr₁ : r₁ ∈ S.ruling₁) (hr₁μ : LineInPlane r₁ μ) :
    isTangentPlane S μ := by
  obtain ⟨u, v, hu, hv, hru, hrv, huv⟩ := S.exists_pair_in_ruling₁ r₁
  have huμ : ¬ LineInPlane u μ :=
    fun hu' ↦ (S.pairwise_skew_ruling₁ hr₁ hu hru).not_linesMeet (Plane.lines_meet hr₁μ hu')
  have hvμ : ¬ LineInPlane v μ :=
    fun hv' ↦ (S.pairwise_skew_ruling₁ hr₁ hv hrv).not_linesMeet (Plane.lines_meet hr₁μ hv')
  let Yu := planeMeetPoint huμ; let Yv := planeMeetPoint hvμ
  have hYuYv : Yu ≠ Yv := fun h ↦ S.pairwise_skew_ruling₁ hu hv huv Yu
    ⟨planeMeetPoint_mem_line huμ, h ▸ planeMeetPoint_mem_line hvμ⟩
  let r₂ := join (L := L) hYuYv
  have hr₂μ : LineInPlane r₂ μ :=
    Plane.join_mem (planeMeetPoint_mem_plane huμ) (planeMeetPoint_mem_plane hvμ) hYuYv
  have hr₂r₁ := Plane.lines_meet hr₂μ hr₁μ
  have hr₂_in : r₂ ∈ S.ruling₂ := by
    rw [← S.transversalRuling_eq_ruling₂ hr₁ hu hv hru hrv huv]
    exact ⟨hr₂r₁, ⟨Yu, mem_join_left hYuYv, planeMeetPoint_mem_line huμ⟩,
      ⟨Yv, mem_join_right hYuYv, planeMeetPoint_mem_line hvμ⟩⟩
  obtain ⟨X, hXr₂, hXr₁⟩ := hr₂r₁
  have hX : X ∈ S := ⟨r₁, hr₁, hXr₁⟩
  exact ⟨X, hX, Plane.eq_of_intersecting_lines (eq_rule₁ hX hr₁ hXr₁ ▸ hr₁μ)
    (eq_rule₂ hX hr₂_in hXr₂ ▸ hr₂μ) (S.rule₁_ne_rule₂ hX)⟩

/-- If `μ` is not a tangent plane to `S`, then no rule in `S.ruling₁ ∪ S.ruling₂` lies in `μ`. -/
theorem not_lineInPlane_ruling_of_not_isTangentPlane [EquipalAxiom P L] {S : RuledSurface P L}
    {μ : Plane P L} (hμ : ¬ isTangentPlane S μ) {r : L}
    (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) : ¬ LineInPlane r μ :=
  hr.elim (fun hr₁ h ↦ hμ (isTangentPlane_of_lineInPlane_ruling₁ hr₁ h))
    (fun hr₂ h ↦ hμ ((S.isTangentPlane_swap_iff μ).mp
      (isTangentPlane_of_lineInPlane_ruling₁ (S := S.swap) hr₂ h)))

private lemma not_collinear_on_three_distinct_rules [EquipalAxiom P L] {S : RuledSurface P L}
    {r₁ r₂ r₃ s₁ s₂ : L} (hr₁ : r₁ ∈ S.ruling₁) (hr₂ : r₂ ∈ S.ruling₁) (hr₃ : r₃ ∈ S.ruling₁)
    (hs₁ : s₁ ∈ S.ruling₂) (hs₂ : s₂ ∈ S.ruling₂)
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) (hs₁₂ : s₁ ≠ s₂)
    {X₁ X₂ X₃ : P} (h1r : X₁ ∈ r₁) (h1s : X₁ ∈ s₁) (h2r : X₂ ∈ r₂) (h2s : X₂ ∈ s₂)
    (h3r : X₃ ∈ r₃) : ¬ Collinear (L := L) X₁ X₂ X₃ := by
  have h12 : X₁ ≠ X₂ := fun h ↦ (S.pairwise_skew_ruling₁ hr₁ hr₂ hr₁₂) X₁ ⟨h1r, h ▸ h2r⟩
  have h13 : X₁ ≠ X₃ := fun h ↦ (S.pairwise_skew_ruling₁ hr₁ hr₃ hr₁₃) X₁ ⟨h1r, h ▸ h3r⟩
  have h23 : X₂ ≠ X₃ := fun h ↦ (S.pairwise_skew_ruling₁ hr₂ hr₃ hr₂₃) X₂ ⟨h2r, h ▸ h3r⟩
  rintro ⟨l, hl₁, hl₂, hl₃⟩
  rcases line_mem_ruling_of_three_points h12 h13 h23 ⟨r₁, hr₁, h1r⟩ ⟨r₂, hr₂, h2r⟩
      ⟨r₃, hr₃, h3r⟩ hl₁ hl₂ hl₃ with hl_1 | hl_2
  · have hlr : l = r₁ := by by_contra h; exact S.pairwise_skew_ruling₁ hl_1 hr₁ h _ ⟨hl₁, h1r⟩
    exact (S.pairwise_skew_ruling₁ hr₁ hr₂ hr₁₂) X₂ ⟨hlr ▸ hl₂, h2r⟩
  · have hls : l = s₁ := by by_contra h; exact S.pairwise_skew_ruling₂ hl_2 hs₁ h _ ⟨hl₁, h1s⟩
    exact (S.pairwise_skew_ruling₂ hs₁ hs₂ hs₁₂) X₂ ⟨hls ▸ hl₂, h2s⟩

private lemma not_mem_tangentPlane_all_three [EquipalAxiom P L] {S : RuledSurface P L}
    {r₁ r₂ r₃ s₁ s₂ s₃ : L} (hr₁ : r₁ ∈ S.ruling₁) (hr₂ : r₂ ∈ S.ruling₁) (hr₃ : r₃ ∈ S.ruling₁)
    (hs₁ : s₁ ∈ S.ruling₂) (hs₂ : s₂ ∈ S.ruling₂) (hs₃ : s₃ ∈ S.ruling₂)
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃)
    (hs₁₂ : s₁ ≠ s₂) (hs₁₃ : s₁ ≠ s₃) (hs₂₃ : s₂ ≠ s₃)
    {X₁ X₂ X₃ Y : P} (hY : Y ∈ S) (h1r : X₁ ∈ r₁) (h1s : X₁ ∈ s₁)
    (h2r : X₂ ∈ r₂) (h2s : X₂ ∈ s₂) (h3r : X₃ ∈ r₃) (h3s : X₃ ∈ s₃) :
    ¬ (X₁ ∈ tangentPlane S hY ∧ X₂ ∈ tangentPlane S hY ∧ X₃ ∈ tangentPlane S hY) := by
  rintro ⟨ht1, ht2, ht3⟩
  rw [mem_tangentPlane_ruledSurface_iff hY ⟨r₁, hr₁, h1r⟩] at ht1
  rw [mem_tangentPlane_ruledSurface_iff hY ⟨r₂, hr₂, h2r⟩] at ht2
  rw [mem_tangentPlane_ruledSurface_iff hY ⟨r₃, hr₃, h3r⟩] at ht3
  have e₁ : ∀ {i : L} {Z : P}, i ∈ S.ruling₁ → Z ∈ i → Z ∈ S.rule₁ hY → S.rule₁ hY = i :=
    fun hi hZi hZY ↦ by
      by_contra h; exact S.pairwise_skew_ruling₁ (S.rule₁_mem_ruling₁ hY) hi h _ ⟨hZY, hZi⟩
  have e₂ : ∀ {i : L} {Z : P}, i ∈ S.ruling₂ → Z ∈ i → Z ∈ S.rule₂ hY → S.rule₂ hY = i :=
    fun hi hZi hZY ↦ by
      by_contra h; exact S.pairwise_skew_ruling₂ (S.rule₂_mem_ruling₂ hY) hi h _ ⟨hZY, hZi⟩
  rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2 <;> rcases ht3 with h3 | h3 <;>
    first
    | exact hr₁₂ ((e₁ hr₁ h1r h1).symm.trans (e₁ hr₂ h2r h2))
    | exact hr₁₃ ((e₁ hr₁ h1r h1).symm.trans (e₁ hr₃ h3r h3))
    | exact hr₂₃ ((e₁ hr₂ h2r h2).symm.trans (e₁ hr₃ h3r h3))
    | exact hs₁₂ ((e₂ hs₁ h1s h1).symm.trans (e₂ hs₂ h2s h2))
    | exact hs₁₃ ((e₂ hs₁ h1s h1).symm.trans (e₂ hs₃ h3s h3))
    | exact hs₂₃ ((e₂ hs₂ h2s h2).symm.trans (e₂ hs₃ h3s h3))

end RuledSurfaceTangentProps

section DandelinConfiguration

/-- A *Dandelin configuration* (`HarmonicCurves.tex`, lines 364–366): six lines in two triples
`(a, b, c)` and `(a', b', c')`, each in general position, touching iff of opposite types. -/
@[ext]
structure DandelinConfig (P L : Type*) [Membership P L] [ProjectiveSpace3D P L] where
  /-- First line of the first triple. -/
  a : L
  /-- Second line of the first triple. -/
  b : L
  /-- Third line of the first triple. -/
  c : L
  /-- First line of the second triple. -/
  a' : L
  /-- Second line of the second triple. -/
  b' : L
  /-- Third line of the second triple. -/
  c' : L
  /-- `(a, b, c)` are pairwise skew. -/
  gen₁ : InGeneralPosition3 (P := P) a b c
  /-- `(a', b', c')` are pairwise skew. -/
  gen₂ : InGeneralPosition3 (P := P) a' b' c'
  /-- `a` meets `a'`. -/
  meet_aa' : LinesMeet (P := P) a a'
  /-- `a` meets `b'`. -/
  meet_ab' : LinesMeet (P := P) a b'
  /-- `a` meets `c'`. -/
  meet_ac' : LinesMeet (P := P) a c'
  /-- `b` meets `a'`. -/
  meet_ba' : LinesMeet (P := P) b a'
  /-- `b` meets `b'`. -/
  meet_bb' : LinesMeet (P := P) b b'
  /-- `b` meets `c'`. -/
  meet_bc' : LinesMeet (P := P) b c'
  /-- `c` meets `a'`. -/
  meet_ca' : LinesMeet (P := P) c a'
  /-- `c` meets `b'`. -/
  meet_cb' : LinesMeet (P := P) c b'
  /-- `c` meets `c'`. -/
  meet_cc' : LinesMeet (P := P) c c'

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- Build a `DandelinConfig` from `a, b, c` in general position and three distinct lines in
`TransversalRuling a b c`. -/
def DandelinConfig.ofTransversal {a b c a' b' c' : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha' : a' ∈ TransversalRuling (P := P) a b c)
    (hb' : b' ∈ TransversalRuling (P := P) a b c)
    (hc' : c' ∈ TransversalRuling (P := P) a b c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') : DandelinConfig P L where
  a := a; b := b; c := c; a' := a'; b' := b'; c' := c'
  gen₁ := hgp
  gen₂ := inGeneralPosition3_of_mem_transversalRuling hgp ha' hb' hc' hab' hac' hbc'
  meet_aa' := ha'.1.symm; meet_ab' := hb'.1.symm; meet_ac' := hc'.1.symm
  meet_ba' := ha'.2.1.symm; meet_bb' := hb'.2.1.symm; meet_bc' := hc'.2.1.symm
  meet_ca' := ha'.2.2.symm; meet_cb' := hb'.2.2.symm; meet_cc' := hc'.2.2.symm

namespace DandelinConfig

/-- Indexed lookup for `(a, b, c)`. -/
def line₁ (D : DandelinConfig P L) : Fin 3 → L | 0 => D.a | 1 => D.b | 2 => D.c

/-- Definitional unfolding of `DandelinConfig.line₁`. -/
lemma line₁_def (D : DandelinConfig P L) :
    D.line₁ = fun i : Fin 3 ↦ match i with | 0 => D.a | 1 => D.b | 2 => D.c := by
  unfold line₁; rfl

@[simp] lemma line₁_zero (D : DandelinConfig P L) : D.line₁ 0 = D.a := by unfold line₁; rfl
@[simp] lemma line₁_one (D : DandelinConfig P L) : D.line₁ 1 = D.b := by unfold line₁; rfl
@[simp] lemma line₁_two (D : DandelinConfig P L) : D.line₁ 2 = D.c := by unfold line₁; rfl

/-- Indexed lookup for `(a', b', c')`. -/
def line₂ (D : DandelinConfig P L) : Fin 3 → L | 0 => D.a' | 1 => D.b' | 2 => D.c'

/-- Definitional unfolding of `DandelinConfig.line₂`. -/
lemma line₂_def (D : DandelinConfig P L) :
    D.line₂ = fun j : Fin 3 ↦ match j with | 0 => D.a' | 1 => D.b' | 2 => D.c' := by
  unfold line₂; rfl

@[simp] lemma line₂_zero (D : DandelinConfig P L) : D.line₂ 0 = D.a' := by unfold line₂; rfl
@[simp] lemma line₂_one (D : DandelinConfig P L) : D.line₂ 1 = D.b' := by unfold line₂; rfl
@[simp] lemma line₂_two (D : DandelinConfig P L) : D.line₂ 2 = D.c' := by unfold line₂; rfl

/-- Distinct indices in `D.line₁` give skew lines. -/
lemma line₁_skew (D : DandelinConfig P L) {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) :
    GeneratingPair (P := P) (D.line₁ i₁) (D.line₁ i₂) := by
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all only [ne_eq, not_true_eq_false]
  exacts [D.gen₁.1, D.gen₁.2.1, D.gen₁.1.symm, D.gen₁.2.2, D.gen₁.2.1.symm, D.gen₁.2.2.symm]

/-- Distinct indices in `D.line₂` give skew lines. -/
lemma line₂_skew (D : DandelinConfig P L) {j₁ j₂ : Fin 3} (h : j₁ ≠ j₂) :
    GeneratingPair (P := P) (D.line₂ j₁) (D.line₂ j₂) := by
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all only [ne_eq, not_true_eq_false]
  exacts [D.gen₂.1, D.gen₂.2.1, D.gen₂.1.symm, D.gen₂.2.2, D.gen₂.2.1.symm, D.gen₂.2.2.symm]

/-- Every line `D.line₁ i` meets every line `D.line₂ j`. -/
lemma line₁_meets_line₂ (D : DandelinConfig P L) (i j : Fin 3) :
    LinesMeet (P := P) (D.line₁ i) (D.line₂ j) := by
  fin_cases i <;> fin_cases j
  exacts [D.meet_aa', D.meet_ab', D.meet_ac', D.meet_ba', D.meet_bb', D.meet_bc', D.meet_ca',
    D.meet_cb', D.meet_cc']

/-- Lines of opposite types in a Dandelin configuration are distinct. -/
lemma line₁_ne_line₂ (D : DandelinConfig P L) (i j : Fin 3) : D.line₁ i ≠ D.line₂ j := by
  fin_cases i <;> intro h
  · change D.a = D.line₂ j at h
    exact D.gen₁.1.symm.not_linesMeet (by rw [h]; exact D.line₁_meets_line₂ 1 j)
  · change D.b = D.line₂ j at h
    exact D.gen₁.1.not_linesMeet (by rw [h]; exact D.line₁_meets_line₂ 0 j)
  · change D.c = D.line₂ j at h
    exact D.gen₁.2.1.not_linesMeet (by rw [h]; exact D.line₁_meets_line₂ 0 j)

/-- Two lines of the first triple meet iff their indices coincide. -/
lemma linesMeet_line₁_iff (D : DandelinConfig P L) {i₁ i₂ : Fin 3} :
    LinesMeet (P := P) (D.line₁ i₁) (D.line₁ i₂) ↔ i₁ = i₂ :=
  ⟨fun hm ↦ by by_contra h; exact (D.line₁_skew h).not_linesMeet hm, fun h ↦ by
    subst h; obtain ⟨x, hx⟩ := exists_point_on_line (P := P) (D.line₁ i₁); exact ⟨x, hx, hx⟩⟩

/-- Two lines of the second triple meet iff their indices coincide. -/
lemma linesMeet_line₂_iff (D : DandelinConfig P L) {j₁ j₂ : Fin 3} :
    LinesMeet (P := P) (D.line₂ j₁) (D.line₂ j₂) ↔ j₁ = j₂ :=
  ⟨fun hm ↦ by by_contra h; exact (D.line₂_skew h).not_linesMeet hm, fun h ↦ by
    subst h; obtain ⟨x, hx⟩ := exists_point_on_line (P := P) (D.line₂ j₁); exact ⟨x, hx, hx⟩⟩

/-- Each `D.line₁ i` lies in `TransversalRuling D.a' D.b' D.c'`. -/
lemma line₁_mem_transversalRuling (D : DandelinConfig P L) (i : Fin 3) :
    D.line₁ i ∈ TransversalRuling (P := P) D.a' D.b' D.c' :=
  ⟨D.line₁_meets_line₂ i 0, D.line₁_meets_line₂ i 1, D.line₁_meets_line₂ i 2⟩

/-- Each `D.line₂ j` lies in `TransversalRuling D.a D.b D.c`. -/
lemma line₂_mem_transversalRuling (D : DandelinConfig P L) (j : Fin 3) :
    D.line₂ j ∈ TransversalRuling (P := P) D.a D.b D.c :=
  ⟨(D.line₁_meets_line₂ 0 j).symm, (D.line₁_meets_line₂ 1 j).symm,
    (D.line₁_meets_line₂ 2 j).symm⟩

/-- One of the nine *basic points* `D.line₁ i ∧ D.line₂ j` of a Dandelin configuration. -/
noncomputable def basicPoint (D : DandelinConfig P L) (i j : Fin 3) : P :=
  meetPoint (D.line₁_ne_line₂ i j) (D.line₁_meets_line₂ i j)

/-- Definitional unfolding of `DandelinConfig.basicPoint`. -/
lemma basicPoint_def (D : DandelinConfig P L) (i j : Fin 3) :
    D.basicPoint i j = meetPoint (D.line₁_ne_line₂ i j) (D.line₁_meets_line₂ i j) := by
  unfold basicPoint; rfl

@[simp] lemma basicPoint_mem_line₁ (D : DandelinConfig P L) (i j : Fin 3) :
    D.basicPoint i j ∈ D.line₁ i := by rw [D.basicPoint_def]; exact meetPoint_mem_left _ _

@[simp] lemma basicPoint_mem_line₂ (D : DandelinConfig P L) (i j : Fin 3) :
    D.basicPoint i j ∈ D.line₂ j := by rw [D.basicPoint_def]; exact meetPoint_mem_right _ _

/-- Characterization of equality with `D.basicPoint i j`. -/
lemma eq_basicPoint_iff (D : DandelinConfig P L) {i j : Fin 3} {p : P} :
    p = D.basicPoint i j ↔ p ∈ D.line₁ i ∧ p ∈ D.line₂ j := by
  rw [D.basicPoint_def]; exact eq_meetPoint_iff _ _

/-- The nine basic points of a Dandelin configuration are pairwise distinct. -/
lemma basicPoint_inj (D : DandelinConfig P L) {i₁ j₁ i₂ j₂ : Fin 3}
    (h : D.basicPoint i₁ j₁ = D.basicPoint i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨D.linesMeet_line₁_iff.mp ⟨D.basicPoint i₁ j₁, D.basicPoint_mem_line₁ i₁ j₁,
    h ▸ D.basicPoint_mem_line₁ i₂ j₂⟩,
   D.linesMeet_line₂_iff.mp ⟨D.basicPoint i₁ j₁, D.basicPoint_mem_line₂ i₁ j₁,
    h ▸ D.basicPoint_mem_line₂ i₂ j₂⟩⟩

/-- One of the nine *basic tangent planes* `D.line₁ i ∨ D.line₂ j`. -/
noncomputable def basicTangentPlane (D : DandelinConfig P L) (i j : Fin 3) : Plane P L :=
  planeOfIntersectingLines (D.line₁_ne_line₂ i j) (D.line₁_meets_line₂ i j)

/-- Definitional unfolding of `DandelinConfig.basicTangentPlane`. -/
lemma basicTangentPlane_def (D : DandelinConfig P L) (i j : Fin 3) :
    D.basicTangentPlane i j =
      planeOfIntersectingLines (D.line₁_ne_line₂ i j) (D.line₁_meets_line₂ i j) := by
  unfold basicTangentPlane; rfl

lemma line₁_lineInPlane_basicTangentPlane (D : DandelinConfig P L) (i j : Fin 3) :
    LineInPlane (D.line₁ i) (D.basicTangentPlane i j) := by
  rw [D.basicTangentPlane_def]; exact left_lineInPlane_planeOfIntersectingLines _ _

lemma line₂_lineInPlane_basicTangentPlane (D : DandelinConfig P L) (i j : Fin 3) :
    LineInPlane (D.line₂ j) (D.basicTangentPlane i j) := by
  rw [D.basicTangentPlane_def]; exact right_lineInPlane_planeOfIntersectingLines _ _

lemma basicPoint_mem_basicTangentPlane (D : DandelinConfig P L) (i j : Fin 3) :
    D.basicPoint i j ∈ D.basicTangentPlane i j :=
  D.line₁_lineInPlane_basicTangentPlane i j _ (D.basicPoint_mem_line₁ i j)

/-- The doubly-ruled surface determined by a Dandelin configuration under `EquipalAxiom`. -/
noncomputable def surface [EquipalAxiom P L] (D : DandelinConfig P L) : RuledSurface P L :=
  ruledSurfaceOfThreeLines D.gen₁

/-- Definitional unfolding of `DandelinConfig.surface`. -/
lemma surface_def [EquipalAxiom P L] (D : DandelinConfig P L) :
    D.surface = ruledSurfaceOfThreeLines D.gen₁ := by unfold surface; rfl

@[simp] lemma line₁_mem_surface_ruling₁ [EquipalAxiom P L] (D : DandelinConfig P L) (i : Fin 3) :
    D.line₁ i ∈ D.surface.ruling₁ := by
  rw [D.surface_def]; fin_cases i
  exacts [first_mem_ruledSurfaceOfThreeLines_ruling₁ D.gen₁,
    second_mem_ruledSurfaceOfThreeLines_ruling₁ D.gen₁,
    third_mem_ruledSurfaceOfThreeLines_ruling₁ D.gen₁]

@[simp] lemma line₂_mem_surface_ruling₂ [EquipalAxiom P L] (D : DandelinConfig P L) (j : Fin 3) :
    D.line₂ j ∈ D.surface.ruling₂ := by
  rw [← D.surface.transversalRuling_eq_ruling₂ (D.line₁_mem_surface_ruling₁ 0)
    (D.line₁_mem_surface_ruling₁ 1) (D.line₁_mem_surface_ruling₁ 2)
    D.gen₁.ne_12 D.gen₁.ne_13 D.gen₁.ne_23]
  exact D.line₂_mem_transversalRuling j

lemma basicPoint_mem_surface [EquipalAxiom P L] (D : DandelinConfig P L) (i j : Fin 3) :
    D.basicPoint i j ∈ D.surface :=
  ⟨D.line₁ i, D.line₁_mem_surface_ruling₁ i, D.basicPoint_mem_line₁ i j⟩

/-- Each basic tangent plane equals `tangentPlane D.surface` at the corresponding basic point. -/
lemma basicTangentPlane_eq_tangentPlane [EquipalAxiom P L] (D : DandelinConfig P L)
    (i j : Fin 3) :
    D.basicTangentPlane i j = tangentPlane D.surface (D.basicPoint_mem_surface i j) := by
  have hX := D.basicPoint_mem_surface i j
  exact (Plane.eq_of_intersecting_lines
    (eq_rule₁ hX (D.line₁_mem_surface_ruling₁ i) (D.basicPoint_mem_line₁ i j) ▸
      rule₁_lineInPlane_tangentPlane D.surface hX)
    (eq_rule₂ hX (D.line₂_mem_surface_ruling₂ j) (D.basicPoint_mem_line₂ i j) ▸
      rule₂_lineInPlane_tangentPlane D.surface hX) (D.line₁_ne_line₂ i j)).symm

/-- The nine basic tangent planes of a Dandelin configuration are pairwise distinct. -/
lemma basicTangentPlane_inj [EquipalAxiom P L] (D : DandelinConfig P L) {i₁ j₁ i₂ j₂ : Fin 3}
    (h : D.basicTangentPlane i₁ j₁ = D.basicTangentPlane i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rw [D.basicTangentPlane_eq_tangentPlane i₁ j₁,
    D.basicTangentPlane_eq_tangentPlane i₂ j₂] at h
  exact D.basicPoint_inj (tangentPlane_inj _ _ h)

end DandelinConfig

end DandelinConfiguration

section PolarPlaneAuxAndInvolution

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma not_mem_ruling₁_of_not_mem {S : RuledSurface P L} {Q : P} (hQ : Q ∉ S)
    {r : L} (hr : r ∈ S.ruling₁) : Q ∉ r := fun hQr ↦ hQ ⟨r, hr, hQr⟩

private lemma not_mem_ruling₂_of_not_mem [EquipalAxiom P L] {S : RuledSurface P L} {Q : P}
    (hQ : Q ∉ S) {r : L} (hr : r ∈ S.ruling₂) : Q ∉ r :=
  fun hQr ↦ hQ (mem_ruledSurface_iff_exists_ruling₂.mpr ⟨r, hr, hQr⟩)

private lemma spaceHarmonicReflection_plane_congr {C : P} {μ₁ μ₂ : Plane P L}
    (h₁ : C ∉ μ₁) (h₂ : C ∉ μ₂) (hμ : μ₁ = μ₂) (X : P) :
    spaceHarmonicReflection h₁ X = spaceHarmonicReflection h₂ X := by
  subst hμ; rfl

private lemma spaceHarmonicReflectionLine_plane_congr {C : P} {μ₁ μ₂ : Plane P L}
    (h₁ : C ∉ μ₁) (h₂ : C ∉ μ₂) (hμ : μ₁ = μ₂) (l : L) :
    spaceHarmonicReflectionLine h₁ l = spaceHarmonicReflectionLine h₂ l := by
  subst hμ; rfl

private noncomputable def dualRuleOfTriple {S : RuledSurface P L} {Q : P} (hQ : Q ∉ S)
    {r₁ r₂ r₃ : L} (hgp : InGeneralPosition3 (P := P) r₁ r₂ r₃) (hr₁ : r₁ ∈ S.ruling₁) : L :=
  join (planeMeetPoint_second_ne_third hgp
    (lineInPlane_planeOfLinePoint r₁ (not_mem_ruling₁_of_not_mem hQ hr₁)))

private lemma dualRuleOfTriple_mem_ruling₂ [EquipalAxiom P L] {S : RuledSurface P L} {Q : P}
    (hQ : Q ∉ S) {r₁ r₂ r₃ : L} (hgp : InGeneralPosition3 (P := P) r₁ r₂ r₃)
    (hr₁ : r₁ ∈ S.ruling₁) (hr₂ : r₂ ∈ S.ruling₁) (hr₃ : r₃ ∈ S.ruling₁) :
    dualRuleOfTriple hQ hgp hr₁ ∈ S.ruling₂ := by
  rw [← S.transversalRuling_eq_ruling₂ hr₁ hr₂ hr₃ hgp.ne_12 hgp.ne_13 hgp.ne_23]
  exact (mem_transversalRuling_iff_exists_plane hgp).mpr
    ⟨planeOfLinePoint r₁ (not_mem_ruling₁_of_not_mem hQ hr₁), lineInPlane_planeOfLinePoint r₁ _,
      rfl⟩

private lemma dualRuleOfTriple_lineInPlane {S : RuledSurface P L} {Q : P} (hQ : Q ∉ S)
    {r₁ r₂ r₃ : L} (hgp : InGeneralPosition3 (P := P) r₁ r₂ r₃) (hr₁ : r₁ ∈ S.ruling₁) :
    LineInPlane (dualRuleOfTriple hQ hgp hr₁)
      (planeOfLinePoint r₁ (not_mem_ruling₁_of_not_mem hQ hr₁)) :=
  Plane.join_mem (planeMeetPoint_mem_plane _) (planeMeetPoint_mem_plane _) _

private lemma dualRuleOfTriple_ne_of_ne [EquipalAxiom P L] {S : RuledSurface P L} {Q : P}
    (hQ : Q ∉ S) {a₁ b₁ c₁ a₂ b₂ c₂ : L}
    (hgp₁ : InGeneralPosition3 (P := P) a₁ b₁ c₁)
    (hgp₂ : InGeneralPosition3 (P := P) a₂ b₂ c₂)
    (ha₁ : a₁ ∈ S.ruling₁) (ha₂ : a₂ ∈ S.ruling₁)
    (hb₁ : b₁ ∈ S.ruling₁) (hc₁ : c₁ ∈ S.ruling₁) (hne : a₁ ≠ a₂) :
    dualRuleOfTriple hQ hgp₁ ha₁ ≠ dualRuleOfTriple hQ hgp₂ ha₂ := by
  intro heq
  let r' := dualRuleOfTriple hQ hgp₁ ha₁
  have hQr' := not_mem_ruling₂_of_not_mem hQ (dualRuleOfTriple_mem_ruling₂ hQ hgp₁ ha₁ hb₁ hc₁)
  have hpl_eq :=
    (Plane.eq_of_line_point (dualRuleOfTriple_lineInPlane hQ hgp₁ ha₁)
      (point_mem_planeOfLinePoint a₁ _) hQr').trans
      (Plane.eq_of_line_point (heq ▸ dualRuleOfTriple_lineInPlane hQ hgp₂ ha₂)
        (point_mem_planeOfLinePoint a₂ _) hQr').symm
  exact (planeOfLinePoint_ne_of_generatingPair (S.pairwise_skew_ruling₁ ha₁ ha₂ hne)
    (not_mem_ruling₁_of_not_mem hQ ha₁) (not_mem_ruling₁_of_not_mem hQ ha₂)) hpl_eq

/-- The Dandelin configuration `(a, b, c; a', b', c')` associated to `Q ∉ S` and generators
`a, b, c ∈ S.ruling₁` (`HarmonicCurves.tex`, lines 331–345). -/
noncomputable def polarDandelinConfig [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    DandelinConfig P L :=
  DandelinConfig.ofTransversal hgp
    (by rw [S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
        exact dualRuleOfTriple_mem_ruling₂ hQ hgp ha hb hc)
    (by rw [S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
        exact dualRuleOfTriple_mem_ruling₂ hQ hgp.perm_bca hb hc ha)
    (by rw [S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
        exact dualRuleOfTriple_mem_ruling₂ hQ hgp.perm_bca.perm_bca hc ha hb)
    (dualRuleOfTriple_ne_of_ne hQ hgp hgp.perm_bca ha hb hb hc hgp.ne_12)
    (dualRuleOfTriple_ne_of_ne hQ hgp hgp.perm_bca.perm_bca ha hc hb hc hgp.ne_13)
    (dualRuleOfTriple_ne_of_ne hQ hgp.perm_bca hgp.perm_bca.perm_bca hb hc hc ha hgp.ne_23)

/-- The three diagonal basic points of `polarDandelinConfig` are non-collinear. -/
lemma polarDandelinConfig_not_collinear [EquipalAxiom P L] (S : RuledSurface P L)
    {Q : P} (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    let D := polarDandelinConfig S hQ hgp ha hb hc
    ¬ Collinear (L := L) (D.basicPoint 0 0) (D.basicPoint 1 1) (D.basicPoint 2 2) := by
  intro D
  have hr₂ : ∀ j, D.line₂ j ∈ S.ruling₂ := fun j ↦ by
    rw [← S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
    exact D.line₂_mem_transversalRuling j
  exact not_collinear_on_three_distinct_rules ha hb hc (hr₂ 0) (hr₂ 1)
    D.gen₁.ne_12 D.gen₁.ne_13 D.gen₁.ne_23 D.gen₂.ne_12
    (D.basicPoint_mem_line₁ 0 0) (D.basicPoint_mem_line₂ 0 0)
    (D.basicPoint_mem_line₁ 1 1) (D.basicPoint_mem_line₂ 1 1)
    (D.basicPoint_mem_line₁ 2 2)

/-- Auxiliary polar plane `A ∨ B ∨ C` of `Q ∉ S` relative to generators `a, b, c ∈ S.ruling₁`
(`HarmonicCurves.tex`, lines 338–345). -/
noncomputable def polarPlane3D_aux [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) : Plane P L :=
  planeOfThreePoints (polarDandelinConfig_not_collinear S hQ hgp ha hb hc)

/-- Definitional unfolding of `polarPlane3D_aux`. -/
lemma polarPlane3D_aux_def [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    polarPlane3D_aux S hQ hgp ha hb hc =
      planeOfThreePoints (polarDandelinConfig_not_collinear S hQ hgp ha hb hc) := by
  unfold polarPlane3D_aux; rfl

private lemma polarPlane3D_aux_perm_bca [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    polarPlane3D_aux S hQ hgp.perm_bca hb hc ha = polarPlane3D_aux S hQ hgp ha hb hc := by
  rw [polarPlane3D_aux_def]
  exact (Plane.eq_of_three_noncollinear
    (by rw [polarPlane3D_aux_def]; exact mem_planeOfThreePoints_second _)
    (by rw [polarPlane3D_aux_def]; exact mem_planeOfThreePoints_third _)
    (by rw [polarPlane3D_aux_def]; exact mem_planeOfThreePoints_first _)
    (polarDandelinConfig_not_collinear S hQ hgp.perm_bca hb hc ha)).symm

/-- `polarPlane3D_aux` is never a tangent plane of `S`. -/
theorem not_isTangentPlane_polarPlane3D_aux [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    ¬ isTangentPlane S (polarPlane3D_aux S hQ hgp ha hb hc) := by
  rintro ⟨X, hX, heq⟩
  rw [polarPlane3D_aux_def] at heq
  let D := polarDandelinConfig S hQ hgp ha hb hc
  have hr₂ : ∀ j, D.line₂ j ∈ S.ruling₂ := fun j ↦ by
    rw [← S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
    exact D.line₂_mem_transversalRuling j
  refine not_mem_tangentPlane_all_three ha hb hc (hr₂ 0) (hr₂ 1) (hr₂ 2)
    D.gen₁.ne_12 D.gen₁.ne_13 D.gen₁.ne_23 D.gen₂.ne_12 D.gen₂.ne_13 D.gen₂.ne_23 hX
    (D.basicPoint_mem_line₁ 0 0) (D.basicPoint_mem_line₂ 0 0)
    (D.basicPoint_mem_line₁ 1 1) (D.basicPoint_mem_line₂ 1 1)
    (D.basicPoint_mem_line₁ 2 2) (D.basicPoint_mem_line₂ 2 2)
    ⟨heq ▸ mem_planeOfThreePoints_first _, heq ▸ mem_planeOfThreePoints_second _,
     heq ▸ mem_planeOfThreePoints_third _⟩

private lemma basicPoint_11_not_mem_alpha [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    let D := polarDandelinConfig S hQ hgp ha hb hc
    D.basicPoint 1 1 ∉ planeOfLinePoint a (not_mem_ruling₁_of_not_mem hQ ha) := by
  intro D hBα
  let α := planeOfLinePoint a (not_mem_ruling₁_of_not_mem hQ ha)
  change D.basicPoint 1 1 ∈ α at hBα
  have hA_in : D.basicPoint 0 0 ∈ S := ⟨a, ha, D.basicPoint_mem_line₁ 0 0⟩
  have hB_in : D.basicPoint 1 1 ∈ S := ⟨b, hb, D.basicPoint_mem_line₁ 1 1⟩
  have hDa' : D.a' = dualRuleOfTriple hQ hgp ha := rfl
  have h1 := eq_rule₁ hA_in ha (D.basicPoint_mem_line₁ 0 0)
  have h2 := eq_rule₂ hA_in (dualRuleOfTriple_mem_ruling₂ hQ hgp ha hb hc)
    (D.basicPoint_mem_line₂ 0 0)
  have htan : tangentPlane S hA_in = α := (Plane.eq_of_intersecting_lines
    (h1 ▸ lineInPlane_planeOfLinePoint a _) (h2 ▸ dualRuleOfTriple_lineInPlane hQ hgp ha)
    (S.rule₁_ne_rule₂ hA_in)).symm
  rw [← htan, mem_tangentPlane_ruledSurface_iff hA_in hB_in] at hBα
  rcases hBα with hBa | hBa'
  · exact hgp.1 _ ⟨h1 ▸ hBa, D.basicPoint_mem_line₁ 1 1⟩
  · exact D.gen₂.1 _ ⟨(h2.trans hDa'.symm) ▸ hBa', D.basicPoint_mem_line₂ 1 1⟩

private lemma alphaQuadrangle_props [EquipalAxiom P L] (S : RuledSurface P L) {Q : P}
    (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    let D := polarDandelinConfig S hQ hgp ha hb hc
    let α := planeOfLinePoint a (not_mem_ruling₁_of_not_mem hQ ha)
    let π := polarPlane3D_aux S hQ hgp ha hb hc
    have hBC : D.basicPoint 1 1 ≠ D.basicPoint 2 2 :=
      (ne_of_not_collinear (polarDandelinConfig_not_collinear S hQ hgp ha hb hc)).2.2
    have hBC_not_α : ¬ LineInPlane (join (L := L) hBC) α :=
      fun hl ↦ basicPoint_11_not_mem_alpha S hQ hgp ha hb hc (hl _ (mem_join_left hBC))
    let R := planeMeetPoint hBC_not_α
    ∃ Qα : Quadrangle α,
      Qα.diagAB = a ∧ Qα.diagCD = D.a' ∧ Qα.center = D.basicPoint 0 0 ∧
      Qα.diagPoint₁ = Q ∧ Qα.diagPoint₂ = R ∧ R ∈ α ∧ R ∈ π := by
  intro D α π hBC hBC_not_α R
  have haα : LineInPlane a α := lineInPlane_planeOfLinePoint a _
  have ha'α : LineInPlane D.a' α := dualRuleOfTriple_lineInPlane hQ hgp ha
  let vA := D.basicPoint 0 1; let vB := D.basicPoint 0 2
  let vC := D.basicPoint 1 0; let vD := D.basicPoint 2 0
  have hvAB : vA ≠ vB := fun h ↦ D.line₂_skew (by decide : (1 : Fin 3) ≠ 2) _
    ⟨D.basicPoint_mem_line₂ 0 1, by dsimp [vA, vB] at h; rw [h]; exact D.basicPoint_mem_line₂ 0 2⟩
  have hvCD : vC ≠ vD := fun h ↦ D.line₁_skew (by decide : (1 : Fin 3) ≠ 2) _
    ⟨D.basicPoint_mem_line₁ 1 0, by dsimp [vC, vD] at h; rw [h]; exact D.basicPoint_mem_line₁ 2 0⟩
  have hjAB : join hvAB = a :=
    join_eq_of_mem hvAB (D.basicPoint_mem_line₁ 0 1) (D.basicPoint_mem_line₁ 0 2)
  have hjCD : join hvCD = D.a' :=
    join_eq_of_mem hvCD (D.basicPoint_mem_line₂ 1 0) (D.basicPoint_mem_line₂ 2 0)
  have hgpQ : GeneralPosition (L := L) vA vC vB vD := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨l, h1, h2, h3⟩
    · exact D.line₁_skew (by decide : (0 : Fin 3) ≠ 1) _
        ⟨show vC ∈ a by rw [← hjAB, join_eq_of_mem hvAB h1 h3]; exact h2,
         D.basicPoint_mem_line₁ 1 0⟩
    · exact D.line₂_skew (by decide : (0 : Fin 3) ≠ 1) _
        ⟨show vA ∈ D.a' by rw [← hjCD, join_eq_of_mem hvCD h2 h3]; exact h1,
         D.basicPoint_mem_line₂ 0 1⟩
    · exact D.line₁_skew (by decide : (0 : Fin 3) ≠ 2) _
        ⟨show vD ∈ a by rw [← hjAB, join_eq_of_mem hvAB h1 h2]; exact h3,
         D.basicPoint_mem_line₁ 2 0⟩
    · exact D.line₂_skew (by decide : (0 : Fin 3) ≠ 2) _
        ⟨show vB ∈ D.a' by rw [← hjCD, join_eq_of_mem hvCD h1 h3]; exact h2,
         D.basicPoint_mem_line₂ 0 2⟩
  let Qα : Quadrangle α := ⟨vA, vC, vB, vD, haα _ (D.basicPoint_mem_line₁ 0 1),
    ha'α _ (D.basicPoint_mem_line₂ 1 0), haα _ (D.basicPoint_mem_line₁ 0 2),
    ha'α _ (D.basicPoint_mem_line₂ 2 0), hgpQ⟩
  have hcenter : Qα.center = D.basicPoint 0 0 := D.eq_basicPoint_iff.mpr
    ⟨by rw [D.line₁_zero, show D.a = a from rfl, ← hjAB]; exact Qα.center_mem_diagAB,
     by rw [D.line₂_zero, ← hjCD]; exact Qα.center_mem_diagCD⟩
  let mem_side {u v p : P} (huv : u ≠ v) {δ : Plane P L} (hαδ : α ≠ δ)
      (huα : u ∈ α) (huδ : u ∈ δ) (hvα : v ∈ α) (hvδ : v ∈ δ)
      (hpα : p ∈ α) (hpδ : p ∈ δ) : p ∈ join huv :=
    (join_eq_of_mem huv ((mem_planeMeetLine_iff hαδ).mpr ⟨huα, huδ⟩)
      ((mem_planeMeetLine_iff hαδ).mpr ⟨hvα, hvδ⟩)).symm ▸
        (mem_planeMeetLine_iff hαδ).mpr ⟨hpα, hpδ⟩
  have hQ_ac : Q ∈ Qα.sideAC := mem_side Qα.vA_ne_vC
    (planeOfLinePoint_ne_of_generatingPair hgp.1 _ _) Qα.vA_mem
    (dualRuleOfTriple_lineInPlane hQ hgp.perm_bca hb _ (D.basicPoint_mem_line₂ 0 1))
    Qα.vC_mem (lineInPlane_planeOfLinePoint b _ _ (D.basicPoint_mem_line₁ 1 0))
    (point_mem_planeOfLinePoint a _) (point_mem_planeOfLinePoint b _)
  have hQ_bd : Q ∈ Qα.sideBD := mem_side Qα.vB_ne_vD
    (planeOfLinePoint_ne_of_generatingPair hgp.2.1 _ _) Qα.vB_mem
    (dualRuleOfTriple_lineInPlane hQ hgp.perm_bca.perm_bca hc _ (D.basicPoint_mem_line₂ 0 2))
    Qα.vD_mem (lineInPlane_planeOfLinePoint c _ _ (D.basicPoint_mem_line₁ 2 0))
    (point_mem_planeOfLinePoint a _) (point_mem_planeOfLinePoint c _)
  have hR_cb : R ∈ Qα.sideCB := mem_side Qα.vC_ne_vB
    (δ := planeOfIntersectingLines (D.line₁_ne_line₂ 1 2) (D.line₁_meets_line₂ 1 2))
    (fun h ↦ D.gen₁.1.not_linesMeet
      (Plane.lines_meet haα (h ▸ left_lineInPlane_planeOfIntersectingLines _ _)))
    Qα.vC_mem (left_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₁ 1 0))
    Qα.vB_mem (right_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₂ 0 2))
    (planeMeetPoint_mem_plane hBC_not_α) (Plane.join_mem
      (left_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₁ 1 1))
      (right_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₂ 2 2))
      hBC R (planeMeetPoint_mem_line hBC_not_α))
  have hR_da : R ∈ Qα.sideDA := mem_side Qα.vD_ne_vA
    (δ := planeOfIntersectingLines (D.line₁_ne_line₂ 2 1) (D.line₁_meets_line₂ 2 1))
    (fun h ↦ D.gen₁.2.1.not_linesMeet
      (Plane.lines_meet haα (h ▸ left_lineInPlane_planeOfIntersectingLines _ _)))
    Qα.vD_mem (left_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₁ 2 0))
    Qα.vA_mem (right_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₂ 0 1))
    (planeMeetPoint_mem_plane hBC_not_α) (Plane.join_mem
      (right_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₂ 1 1))
      (left_lineInPlane_planeOfIntersectingLines _ _ _ (D.basicPoint_mem_line₁ 2 2))
      hBC R (planeMeetPoint_mem_line hBC_not_α))
  have hRπ : R ∈ π := by
    dsimp only [π]; rw [polarPlane3D_aux_def]
    exact Plane.join_mem (mem_planeOfThreePoints_second _) (mem_planeOfThreePoints_third _)
      hBC R (planeMeetPoint_mem_line hBC_not_α)
  exact ⟨Qα, hjAB, hjCD, hcenter, (eq_meetPoint_iff _ _).mpr ⟨hQ_ac, hQ_bd⟩ |>.symm,
    (eq_meetPoint_iff _ _).mpr ⟨hR_cb, hR_da⟩ |>.symm, planeMeetPoint_mem_plane hBC_not_α, hRπ⟩

/-- Under `NonFano`, a point `Q ∉ S` does not lie on its auxiliary polar plane. -/
theorem not_mem_polarPlane3D_aux [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {Q : P} (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    Q ∉ polarPlane3D_aux S hQ hgp ha hb hc := by
  intro hQπ
  let D := polarDandelinConfig S hQ hgp ha hb hc
  let α := planeOfLinePoint a (not_mem_ruling₁_of_not_mem hQ ha)
  let π := polarPlane3D_aux S hQ hgp ha hb hc
  have hαπ : α ≠ π := fun h ↦ basicPoint_11_not_mem_alpha S hQ hgp ha hb hc (by
    change D.basicPoint 1 1 ∈ α; rw [h]; dsimp only [π]; rw [polarPlane3D_aux_def]
    exact mem_planeOfThreePoints_second _)
  obtain ⟨Qα, _, _, hcenter, hdp1, hdp2, hRα, hRπ⟩ := alphaQuadrangle_props S hQ hgp ha hb hc
  have hA_a : D.basicPoint 0 0 ∈ a := by
    have := D.basicPoint_mem_line₁ 0 0; rwa [D.line₁_zero] at this
  have hnc := Qα.not_collinear_diagPoints_center; rw [hdp1, hdp2, hcenter] at hnc
  exact hnc ⟨planeMeetLine hαπ,
    (mem_planeMeetLine_iff hαπ).mpr ⟨point_mem_planeOfLinePoint a _, hQπ⟩,
    (mem_planeMeetLine_iff hαπ).mpr ⟨hRα, hRπ⟩,
    (mem_planeMeetLine_iff hαπ).mpr ⟨lineInPlane_planeOfLinePoint a _ _ hA_a, by
      dsimp only [π]; rw [polarPlane3D_aux_def]; exact mem_planeOfThreePoints_first _⟩⟩

private lemma spaceHarmonicReflectionLine_aux_first [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    spaceHarmonicReflectionLine (not_mem_polarPlane3D_aux S hQ hgp ha hb hc) a =
      dualRuleOfTriple hQ hgp ha := by
  let D := polarDandelinConfig S hQ hgp ha hb hc
  let α := planeOfLinePoint a (not_mem_ruling₁_of_not_mem hQ ha)
  let π := polarPlane3D_aux S hQ hgp ha hb hc
  have hQπ : Q ∉ π := not_mem_polarPlane3D_aux S hQ hgp ha hb hc
  have hA_a : D.basicPoint 0 0 ∈ a := by
    have := D.basicPoint_mem_line₁ 0 0; rwa [D.line₁_zero] at this
  have hA_a' : D.basicPoint 0 0 ∈ D.a' := by
    have := D.basicPoint_mem_line₂ 0 0; rwa [D.line₂_zero] at this
  have hAπ : D.basicPoint 0 0 ∈ π := by
    dsimp only [π]; rw [polarPlane3D_aux_def]; exact mem_planeOfThreePoints_first _
  obtain ⟨Qα, hdiagAB, hdiagCD, hcenter, hdp1, hdp2, _, hRπ⟩ :=
    alphaQuadrangle_props S hQ hgp ha hb hc
  have hAQ : Qα.center ≠ Qα.diagPoint₁ := fun h ↦
    hQ ⟨a, ha, by rw [← hdp1, ← h, hcenter]; exact hA_a⟩
  have hAR : Qα.center ≠ Qα.diagPoint₂ :=
    (ne_of_not_collinear Qα.not_collinear_diagPoints_center).2.2.symm
  have hpencil : IsHarmonicPencil α a (join hAQ) D.a' (join hAR) := by
    have hp := Qα.isHarmonicPencil_diags hAQ hAR; rwa [hdiagAB, hdiagCD] at hp
  have hmem_a' : ∀ X ∈ a, spaceHarmonicReflection hQπ X ∈ D.a' := fun X hXa ↦ by
    by_cases hXA : X = D.basicPoint 0 0
    · subst hXA; rw [spaceHarmonicReflection_of_mem_plane hQπ hAπ]; exact hA_a'
    · have hXQ : X ≠ Q := fun h ↦ hQ ⟨a, ha, h ▸ hXa⟩
      let l := join (L := L) hXQ.symm
      have hlα : LineInPlane l α := Plane.join_mem (point_mem_planeOfLinePoint a _)
        (lineInPlane_planeOfLinePoint a _ X hXa) hXQ.symm
      have hAl : Qα.center ∉ l := fun hAl ↦ not_mem_ruling₁_of_not_mem hQ ha (by
        have hl_a : l = a := line_eq_of_two_mem (Ne.symm hXA) (hcenter ▸ hAl)
          (mem_join_right hXQ.symm) hA_a hXa
        exact hl_a ▸ mem_join_left hXQ.symm)
      have hcut := cut_harmonicPencil hpencil hlα (hcenter ▸ hA_a)
        (mem_join_left hAQ) (hcenter ▸ hA_a') (mem_join_left hAR) hAl
      have hne_a' : l ≠ D.a' := fun h ↦ hAl (by rw [hcenter, h]; exact hA_a')
      have hm_a' := Plane.lines_meet hlα hpencil.2.2.1
      have hne_AR : l ≠ join hAR := fun h ↦ hAl (h ▸ mem_join_left hAR)
      have hm_AR := Plane.lines_meet hlα hpencil.2.2.2.1
      let X'_cut := meetPoint hne_a' hm_a'; let M_cut := meetPoint hne_AR hm_AR
      have hX_eq : meetPoint (fun h : l = a ↦ hAl (by rw [hcenter, h]; exact hA_a))
          (Plane.lines_meet hlα hpencil.1) = X :=
        (eq_meetPoint_iff _ _).mpr ⟨mem_join_right hXQ.symm, hXa⟩ |>.symm
      have hQ_eq : meetPoint (fun h : l = join hAQ ↦ hAl (h ▸ mem_join_left hAQ))
          (Plane.lines_meet hlα hpencil.2.1) = Q :=
        (eq_meetPoint_iff _ _).mpr ⟨mem_join_left hXQ.symm,
          Eq.subst (motive := fun x ↦ x ∈ join hAQ) hdp1 (mem_join_right hAQ)⟩ |>.symm
      have hX_X' : X ≠ X'_cut := fun h ↦ D.line₁_ne_line₂ 0 0 (by
        rw [D.line₁_zero, D.line₂_zero, show D.a = a from rfl]
        exact line_eq_of_two_mem hXA hXa hA_a (h ▸ meetPoint_mem_right hne_a' hm_a') hA_a')
      have hQX' : Q ≠ X'_cut := fun h ↦ not_mem_ruling₂_of_not_mem hQ
        (dualRuleOfTriple_mem_ruling₂ hQ hgp ha hb hc)
        (Eq.subst (motive := fun x ↦ x ∈ dualRuleOfTriple hQ hgp ha) h.symm
          (meetPoint_mem_right hne_a' hm_a'))
      rw [hX_eq, hQ_eq] at hcut
      have hharm := (isHarmonicSet_swap_pairs hX_X' hXQ.symm hQX').mp hcut
      have hM_join : M_cut ∈ join (L := L) hXQ := by
        rw [join_comm hXQ]; exact meetPoint_mem_left hne_AR hm_AR
      have hMπ : M_cut ∈ π := Plane.join_mem (hcenter ▸ hAπ) (hdp2 ▸ hRπ) hAR
        M_cut (meetPoint_mem_right hne_AR hm_AR)
      rw [← (spaceHarmonicReflection_eq_iff hQπ hXQ hM_join hMπ).mpr hharm]
      exact meetPoint_mem_right hne_a' hm_a'
  obtain ⟨u, v, _, huv, _, _, hua, hva, _⟩ := ProjectiveSpace.three_points_on_line (P := P) a
  have huv' : spaceHarmonicReflection hQπ u ≠ spaceHarmonicReflection hQπ v := fun h ↦ huv (by
    rw [← spaceHarmonicReflection_involutive hQπ u, ← spaceHarmonicReflection_involutive hQπ v, h])
  exact line_eq_of_two_mem huv' ((mem_spaceHarmonicReflectionLine_iff hQπ a).mpr hua)
    ((mem_spaceHarmonicReflectionLine_iff hQπ a).mpr hva) (hmem_a' u hua) (hmem_a' v hva)

private lemma spaceHarmonicReflectionLine_aux_ruling [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    let hQπ := not_mem_polarPlane3D_aux S hQ hgp ha hb hc
    (∀ r ∈ S.ruling₁, spaceHarmonicReflectionLine hQπ r ∈ S.ruling₂) ∧
      (∀ r' ∈ S.ruling₂, spaceHarmonicReflectionLine hQπ r' ∈ S.ruling₁) := by
  intro hQπ
  let D := polarDandelinConfig S hQ hgp ha hb hc
  have ha_eq : spaceHarmonicReflectionLine hQπ a = D.a' :=
    spaceHarmonicReflectionLine_aux_first S hQ hgp ha hb hc
  have hb_eq : spaceHarmonicReflectionLine hQπ b = D.b' :=
    (spaceHarmonicReflectionLine_plane_congr hQπ _
      (polarPlane3D_aux_perm_bca S hQ hgp ha hb hc).symm b).trans
      (spaceHarmonicReflectionLine_aux_first S hQ hgp.perm_bca hb hc ha)
  have hc_eq : spaceHarmonicReflectionLine hQπ c = D.c' :=
    (spaceHarmonicReflectionLine_plane_congr hQπ _ ((polarPlane3D_aux_perm_bca S hQ hgp.perm_bca
      hb hc ha).trans (polarPlane3D_aux_perm_bca S hQ hgp ha hb hc)).symm c).trans
      (spaceHarmonicReflectionLine_aux_first S hQ hgp.perm_bca.perm_bca hc ha hb)
  have ha'_eq : spaceHarmonicReflectionLine hQπ D.a' = a := by
    rw [← ha_eq, spaceHarmonicReflectionLine_involutive]
  have hb'_eq : spaceHarmonicReflectionLine hQπ D.b' = b := by
    rw [← hb_eq, spaceHarmonicReflectionLine_involutive]
  have hc'_eq : spaceHarmonicReflectionLine hQπ D.c' = c := by
    rw [← hc_eq, spaceHarmonicReflectionLine_involutive]
  have hmeet : ∀ {l₁ l₂ : L}, LinesMeet (P := P) l₁ l₂ → LinesMeet (P := P)
      (spaceHarmonicReflectionLine hQπ l₁) (spaceHarmonicReflectionLine hQπ l₂) :=
    fun ⟨p, hp₁, hp₂⟩ ↦ ⟨spaceHarmonicReflection hQπ p,
      (mem_spaceHarmonicReflectionLine_iff hQπ _).mpr hp₁,
      (mem_spaceHarmonicReflectionLine_iff hQπ _).mpr hp₂⟩
  have hr₂ : ∀ j, D.line₂ j ∈ S.ruling₂ := fun j ↦ by
    rw [← S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
    exact D.line₂_mem_transversalRuling j
  refine ⟨fun r hr ↦ ?_, fun r' hr' ↦ ?_⟩
  · rw [← S.transversalRuling_eq_ruling₂ ha hb hc hgp.ne_12 hgp.ne_13 hgp.ne_23]
    exact ⟨by have m := hmeet (S.opposite_meet r hr D.a' (hr₂ 0)); rwa [ha'_eq] at m,
      by have m := hmeet (S.opposite_meet r hr D.b' (hr₂ 1)); rwa [hb'_eq] at m,
      by have m := hmeet (S.opposite_meet r hr D.c' (hr₂ 2)); rwa [hc'_eq] at m⟩
  · rw [← S.transversalRuling_eq_ruling₁ (hr₂ 0) (hr₂ 1) (hr₂ 2) D.gen₂.ne_12 D.gen₂.ne_13
      D.gen₂.ne_23]
    simp only [D.line₂_zero, D.line₂_one, D.line₂_two]
    exact ⟨ha_eq ▸ hmeet (S.opposite_meet a ha r' hr').symm,
      hb_eq ▸ hmeet (S.opposite_meet b hb r' hr').symm,
      hc_eq ▸ hmeet (S.opposite_meet c hc r' hr').symm⟩

/-- Invariance of `S` under `spaceHarmonicReflection` across `polarPlane3D_aux`. -/
theorem spaceHarmonicReflection_mem_ruledSurface_iff_aux [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) (X : P) :
    spaceHarmonicReflection (not_mem_polarPlane3D_aux S hQ hgp ha hb hc) X ∈ S ↔ X ∈ S := by
  let hQπ := not_mem_polarPlane3D_aux S hQ hgp ha hb hc
  have hfwd : ∀ Y : P, Y ∈ S → spaceHarmonicReflection hQπ Y ∈ S := by
    rintro Y ⟨r, hr₁, hYr⟩
    exact mem_ruledSurface_iff_exists_ruling₂.mpr
      ⟨spaceHarmonicReflectionLine hQπ r,
        (spaceHarmonicReflectionLine_aux_ruling S hQ hgp ha hb hc).1 r hr₁,
        (mem_spaceHarmonicReflectionLine_iff hQπ r).mpr hYr⟩
  exact ⟨fun hX' ↦ spaceHarmonicReflection_involutive hQπ X ▸ hfwd _ hX', hfwd X⟩

/-- **Core tangent-polar equivalence**: for `Q ∉ S`, `π = polarPlane3D_aux S hQ ...`, and any
`X ∈ S`, `Q ∈ tangentPlane S hX ↔ X ∈ π`. -/
theorem mem_polarPlane3D_aux_of_mem_iff [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁)
    {X : P} (hX : X ∈ S) :
    Q ∈ tangentPlane S hX ↔ X ∈ polarPlane3D_aux S hQ hgp ha hb hc := by
  let π := polarPlane3D_aux S hQ hgp ha hb hc
  have hQπ := not_mem_polarPlane3D_aux S hQ hgp ha hb hc
  have hρL := spaceHarmonicReflectionLine_aux_ruling S hQ hgp ha hb hc
  have hr₁_not_π := not_lineInPlane_ruling_of_not_isTangentPlane
    (not_isTangentPlane_polarPlane3D_aux S hQ hgp ha hb hc) (Or.inl (S.rule₁_mem_ruling₁ hX))
  constructor
  · intro hQ_tan
    let Z := planeMeetPoint hr₁_not_π
    have hZr₁ := planeMeetPoint_mem_line hr₁_not_π
    have hZπ := planeMeetPoint_mem_plane hr₁_not_π
    have hZ : Z ∈ S := ⟨S.rule₁ hX, S.rule₁_mem_ruling₁ hX, hZr₁⟩
    have hQr₁ := not_mem_ruling₁_of_not_mem hQ (S.rule₁_mem_ruling₁ hX)
    have hρr₁_tan : LineInPlane (spaceHarmonicReflectionLine hQπ (S.rule₁ hX))
        (tangentPlane S hX) :=
      (Plane.eq_of_line_point (rule₁_lineInPlane_tangentPlane S hX) hQ_tan hQr₁) ▸
        spaceHarmonicReflectionLine_in_planeOfLinePoint hQπ hQr₁
    have hZ_ρr₁ : Z ∈ spaceHarmonicReflectionLine hQπ (S.rule₁ hX) := by
      have hz := (mem_spaceHarmonicReflectionLine_iff hQπ (S.rule₁ hX)).mpr hZr₁
      rwa [spaceHarmonicReflection_of_mem_plane hQπ hZπ] at hz
    have htan := (Plane.eq_of_intersecting_lines
      (eq_rule₁ hZ (S.rule₁_mem_ruling₁ hX) hZr₁ ▸ rule₁_lineInPlane_tangentPlane S hX)
      (eq_rule₂ hZ (hρL.1 _ (S.rule₁_mem_ruling₁ hX)) hZ_ρr₁ ▸ hρr₁_tan)
      (S.rule₁_ne_rule₂ hZ)).symm
    exact (tangentPlane_inj hZ hX htan) ▸ hZπ
  · intro hXπ
    obtain ⟨Y, hYr₁, hYX⟩ := exists_point_on_line_ne (P := P) (S.rule₁ hX) X
    have hYπ : Y ∉ π := fun hYπ ↦ hr₁_not_π
      ((join_eq_of_mem hYX hYr₁ (S.mem_rule₁ hX)) ▸ Plane.join_mem hYπ hXπ hYX)
    have hYQ : Y ≠ Q := fun h ↦ hQ ⟨S.rule₁ hX, S.rule₁_mem_ruling₁ hX, h ▸ hYr₁⟩
    have hlπ : ¬ LineInPlane (join (L := L) hYQ) π := fun hl ↦ hQπ (hl Q (mem_join_right hYQ))
    have hY'Y : spaceHarmonicReflection hQπ Y ≠ Y :=
      (spaceHarmonicReflection_isHarmonicSet hQπ hYQ (planeMeetPoint_mem_line hlπ)
        (planeMeetPoint_mem_plane hlπ)).ne_of_ne_endpoints hYQ
          (fun h ↦ hYπ (h.symm ▸ planeMeetPoint_mem_plane hlπ))
    have hrule₂_eq : spaceHarmonicReflectionLine hQπ (S.rule₁ hX) = S.rule₂ hX := by
      refine (eq_rule₂ hX (hρL.1 _ (S.rule₁_mem_ruling₁ hX)) ?_).symm
      have hx := (mem_spaceHarmonicReflectionLine_iff hQπ (S.rule₁ hX)).mpr (S.mem_rule₁ hX)
      rwa [spaceHarmonicReflection_of_mem_plane hQπ hXπ] at hx
    have hY'_tan : spaceHarmonicReflection hQπ Y ∈ tangentPlane S hX :=
      rule₂_lineInPlane_tangentPlane S hX _
        (hrule₂_eq ▸ (mem_spaceHarmonicReflectionLine_iff hQπ (S.rule₁ hX)).mpr hYr₁)
    exact (join_eq_of_mem hY'Y (spaceHarmonicReflection_mem_join hQπ hYQ)
      (mem_join_left hYQ) ▸ Plane.join_mem hY'_tan
      (rule₁_lineInPlane_tangentPlane S hX Y hYr₁) hY'Y) Q (mem_join_right hYQ)

/-- `polarPlane3D_aux` is independent of the generating triple `(a, b, c)`. -/
theorem polarPlane3D_aux_indep [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {Q : P} (hQ : Q ∉ S) {a₁ b₁ c₁ a₂ b₂ c₂ : L}
    (hgp₁ : InGeneralPosition3 (P := P) a₁ b₁ c₁)
    (hgp₂ : InGeneralPosition3 (P := P) a₂ b₂ c₂)
    (ha₁ : a₁ ∈ S.ruling₁) (hb₁ : b₁ ∈ S.ruling₁) (hc₁ : c₁ ∈ S.ruling₁)
    (ha₂ : a₂ ∈ S.ruling₁) (hb₂ : b₂ ∈ S.ruling₁) (hc₂ : c₂ ∈ S.ruling₁) :
    polarPlane3D_aux S hQ hgp₁ ha₁ hb₁ hc₁ = polarPlane3D_aux S hQ hgp₂ ha₂ hb₂ hc₂ := by
  let D₁ := polarDandelinConfig S hQ hgp₁ ha₁ hb₁ hc₁
  have hmem : ∀ {X : P} (hX : X ∈ S), X ∈ polarPlane3D_aux S hQ hgp₁ ha₁ hb₁ hc₁ →
      X ∈ polarPlane3D_aux S hQ hgp₂ ha₂ hb₂ hc₂ := fun hX hX₁ ↦
    (mem_polarPlane3D_aux_of_mem_iff S hQ hgp₂ ha₂ hb₂ hc₂ hX).mp
      ((mem_polarPlane3D_aux_of_mem_iff S hQ hgp₁ ha₁ hb₁ hc₁ hX).mpr hX₁)
  rw [polarPlane3D_aux_def]
  exact (Plane.eq_of_three_noncollinear
    (hmem ⟨a₁, ha₁, D₁.basicPoint_mem_line₁ 0 0⟩ (mem_planeOfThreePoints_first _))
    (hmem ⟨b₁, hb₁, D₁.basicPoint_mem_line₁ 1 1⟩ (mem_planeOfThreePoints_second _))
    (hmem ⟨c₁, hc₁, D₁.basicPoint_mem_line₁ 2 2⟩ (mem_planeOfThreePoints_third _))
    (polarDandelinConfig_not_collinear S hQ hgp₁ ha₁ hb₁ hc₁)).symm

end PolarPlaneAuxAndInvolution

section PolarPlaneAndPoint3D

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- The **polar plane** of `Q` with respect to `S`: `tangentPlane S hQ` for `Q ∈ S`, and
`polarPlane3D_aux` for `Q ∉ S`. -/
noncomputable def polarPlane3D [EquipalAxiom P L] (S : RuledSurface P L) (Q : P) : Plane P L := by
  classical
  exact if hQ : Q ∈ S then tangentPlane S hQ
  else
    let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
    polarPlane3D_aux S hQ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1

/-- Definitional unfolding of `polarPlane3D`. -/
lemma polarPlane3D_def [EquipalAxiom P L] (S : RuledSurface P L) (Q : P) :
    polarPlane3D S Q =
      @dite _ (Q ∈ S) (Classical.propDecidable _)
        (fun hQ ↦ tangentPlane S hQ)
        (fun hQ ↦
          let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
          polarPlane3D_aux S hQ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1) := by
  rw [polarPlane3D]

/-- On `Q ∈ S`, `polarPlane3D S Q` equals `tangentPlane S hQ`. -/
lemma polarPlane3D_of_mem [EquipalAxiom P L] (S : RuledSurface P L) {Q : P} (hQ : Q ∈ S) :
    polarPlane3D S Q = tangentPlane S hQ := by
  rw [polarPlane3D_def]; split_ifs; rfl

/-- Outside `S`, `polarPlane3D S Q` equals `polarPlane3D_aux` on `S.exists_gen₁`. -/
lemma polarPlane3D_of_not_mem [EquipalAxiom P L] (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) :
    let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
    polarPlane3D S Q = polarPlane3D_aux S hQ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 := by
  rw [polarPlane3D_def]; split_ifs; rfl

/-- Independence of generating triple for `polarPlane3D`. -/
theorem polarPlane3D_eq_of_gen [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {Q : P} (hQ : Q ∉ S) {a b c : L} (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    polarPlane3D S Q = polarPlane3D_aux S hQ hgp ha hb hc := by
  rw [polarPlane3D_of_not_mem S hQ]
  exact polarPlane3D_aux_indep S hQ _ hgp _ _ _ ha hb hc

/-- For `Q ∉ S`, `Q ∉ polarPlane3D S Q`. -/
theorem not_mem_polarPlane3D_of_not_mem [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) : Q ∉ polarPlane3D S Q := by
  rw [polarPlane3D_of_not_mem S hQ]; exact not_mem_polarPlane3D_aux S hQ _ _ _ _

/-- For `Q ∉ S`, `polarPlane3D S Q` is not a tangent plane of `S`. -/
theorem not_isTangentPlane_polarPlane3D_of_not_mem [EquipalAxiom P L] (S : RuledSurface P L)
    {Q : P} (hQ : Q ∉ S) : ¬ isTangentPlane S (polarPlane3D S Q) := by
  rw [polarPlane3D_of_not_mem S hQ]; exact not_isTangentPlane_polarPlane3D_aux S hQ _ _ _ _

/-- A point lies in its own polar plane iff it lies on `S`. -/
lemma mem_polarPlane3D_self_iff [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (p : P) : p ∈ polarPlane3D S p ↔ p ∈ S := by
  by_cases hp : p ∈ S
  · simp [polarPlane3D_of_mem S hp, hp, point_mem_tangentPlane S hp]
  · simp [not_mem_polarPlane3D_of_not_mem S hp, hp]

private lemma spaceHarmonicReflectionLine_polarPlane3D_ruling [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) (hQπ : Q ∉ polarPlane3D S Q) :
    (∀ r ∈ S.ruling₁, spaceHarmonicReflectionLine hQπ r ∈ S.ruling₂) ∧
      (∀ r' ∈ S.ruling₂, spaceHarmonicReflectionLine hQπ r' ∈ S.ruling₁) :=
  have heq := polarPlane3D_of_not_mem S hQ
  have h1 := spaceHarmonicReflectionLine_aux_ruling S hQ _ _ _ _
  ⟨fun r hr ↦ (spaceHarmonicReflectionLine_plane_congr hQπ _ heq r).symm ▸ h1.1 r hr,
   fun r' hr' ↦ (spaceHarmonicReflectionLine_plane_congr hQπ _ heq r').symm ▸ h1.2 r' hr'⟩

/-- **Harmonic reflection invariance of `S`** (`HarmonicCurves.tex`, Theorem `teo:Polaridad3D`):
for `Q ∉ S`, `spaceHarmonicReflection` with center `Q` and mirror `polarPlane3D S Q` preserves
`S`. -/
theorem spaceHarmonicReflection_mem_ruledSurface_iff [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {Q : P} (hQ : Q ∉ S) (hQπ : Q ∉ polarPlane3D S Q) (X : P) :
    spaceHarmonicReflection hQπ X ∈ S ↔ X ∈ S := by
  rw [spaceHarmonicReflection_plane_congr hQπ _ (polarPlane3D_of_not_mem S hQ) X]
  exact spaceHarmonicReflection_mem_ruledSurface_iff_aux S hQ _ _ _ _ X

/-- For `X ∈ S` and any `Q`, `Q ∈ tangentPlane S hX ↔ X ∈ polarPlane3D S Q`. -/
theorem mem_polarPlane3D_of_mem_iff [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {X : P} (hX : X ∈ S) {Q : P} : Q ∈ tangentPlane S hX ↔ X ∈ polarPlane3D S Q := by
  by_cases hQ : Q ∈ S
  · rw [polarPlane3D_of_mem S hQ]; exact mem_tangentPlane_ruledSurface_comm hX hQ
  · rw [polarPlane3D_of_not_mem S hQ]; exact mem_polarPlane3D_aux_of_mem_iff S hQ _ _ _ _ hX

/-- Three non-collinear points of `S` whose tangent planes contain `Q` span `polarPlane3D S Q`. -/
theorem polarPlane3D_eq_of_three_mem [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {Q A B C : P} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hnc : ¬ Collinear (L := L) A B C)
    (hQA : Q ∈ tangentPlane S hA) (hQB : Q ∈ tangentPlane S hB) (hQC : Q ∈ tangentPlane S hC) :
    polarPlane3D S Q = planeOfThreePoints hnc :=
  Plane.eq_of_three_noncollinear ((mem_polarPlane3D_of_mem_iff S hA).mp hQA)
    ((mem_polarPlane3D_of_mem_iff S hB).mp hQB) ((mem_polarPlane3D_of_mem_iff S hC).mp hQC) hnc

private lemma mem_polarPlane3D_imp_of_not_mem [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {p q : P} (hp : p ∉ S) (hq : q ∉ S)
    (hqp : q ∈ polarPlane3D S p) : p ∈ polarPlane3D S q := by
  obtain ⟨a, b, c, hgp, ha, hb, hc, _⟩ := S.exists_gen₁
  let D := polarDandelinConfig S hq hgp ha hb hc
  have hπq : polarPlane3D S q = polarPlane3D_aux S hq hgp ha hb hc :=
    polarPlane3D_eq_of_gen S hq hgp ha hb hc
  have hex : ∃ X₀ : P, X₀ ∈ S ∧ X₀ ∈ polarPlane3D S q ∧ X₀ ∉ polarPlane3D S p := by
    by_contra hnone; push Not at hnone
    have heq_pl : polarPlane3D S p = polarPlane3D S q := by
      rw [hπq, polarPlane3D_aux_def]
      exact Plane.eq_of_three_noncollinear
        (hnone _ ⟨a, ha, D.basicPoint_mem_line₁ 0 0⟩
          (hπq ▸ polarPlane3D_aux_def S hq hgp ha hb hc ▸ mem_planeOfThreePoints_first _))
        (hnone _ ⟨b, hb, D.basicPoint_mem_line₁ 1 1⟩
          (hπq ▸ polarPlane3D_aux_def S hq hgp ha hb hc ▸ mem_planeOfThreePoints_second _))
        (hnone _ ⟨c, hc, D.basicPoint_mem_line₁ 2 2⟩
          (hπq ▸ polarPlane3D_aux_def S hq hgp ha hb hc ▸ mem_planeOfThreePoints_third _))
        (polarDandelinConfig_not_collinear S hq hgp ha hb hc)
    exact not_mem_polarPlane3D_of_not_mem S hq (heq_pl ▸ hqp)
  obtain ⟨X₀, hX₀S, hX₀πq, hX₀_not_πp⟩ := hex
  have hpπp := not_mem_polarPlane3D_of_not_mem S hp
  let X₀' := spaceHarmonicReflection hpπp X₀
  have hX₀'S : X₀' ∈ S := (spaceHarmonicReflection_mem_ruledSurface_iff S hp hpπp X₀).mpr hX₀S
  have hρ_rul := spaceHarmonicReflectionLine_polarPlane3D_ruling S hp hpπp
  have hX₀'_r1 := (eq_rule₂ hX₀'S (hρ_rul.1 _ (S.rule₁_mem_ruling₁ hX₀S))
    ((mem_spaceHarmonicReflectionLine_iff hpπp _).mpr (S.mem_rule₁ hX₀S))).symm
  have hX₀'_r2 := (eq_rule₁ hX₀'S (hρ_rul.2 _ (S.rule₂_mem_ruling₂ hX₀S))
    ((mem_spaceHarmonicReflectionLine_iff hpπp _).mpr (S.mem_rule₂ hX₀S))).symm
  obtain ⟨Y, hYr₁, hYX₀⟩ := exists_point_on_line_ne (P := P) (S.rule₁ hX₀S) X₀
  have hYq : Y ≠ q := fun h ↦ hq ⟨S.rule₁ hX₀S, S.rule₁_mem_ruling₁ hX₀S, h ▸ hYr₁⟩
  have hl_tan : LineInPlane (join (L := L) hYq) (tangentPlane S hX₀S) := Plane.join_mem
    (rule₁_lineInPlane_tangentPlane S hX₀S Y hYr₁)
    ((mem_polarPlane3D_of_mem_iff S hX₀S).mpr hX₀πq) hYq
  have hl_ne_r₂ : join (L := L) hYq ≠ S.rule₂ hX₀S :=
    fun h ↦ not_mem_ruling₂_of_not_mem hq (S.rule₂_mem_ruling₂ hX₀S) (h ▸ mem_join_right hYq)
  let hm := Plane.lines_meet hl_tan (rule₂_lineInPlane_tangentPlane S hX₀S)
  let Z := meetPoint hl_ne_r₂ hm
  have hZY : Z ≠ Y := fun h ↦ hYX₀ (Configuration.PartialLinear.eq_of_ne_line
    (S.rule₁_ne_rule₂ hX₀S) hYr₁ (S.mem_rule₁ hX₀S)
    (h ▸ meetPoint_mem_right _ _) (S.mem_rule₂ hX₀S))
  have hY'Z' : spaceHarmonicReflection hpπp Y ≠ spaceHarmonicReflection hpπp Z := fun h ↦ hZY (by
    rw [← spaceHarmonicReflection_involutive hpπp Z,
      ← spaceHarmonicReflection_involutive hpπp Y, h])
  have hcol' := spaceHarmonicReflection_collinear hpπp
    ⟨join hYq, mem_join_left hYq, meetPoint_mem_left hl_ne_r₂ hm, mem_join_right hYq⟩
  rw [spaceHarmonicReflection_of_mem_plane hpπp hqp] at hcol'
  obtain ⟨m, hY'm, hZ'm, hqm⟩ := hcol'
  have hX₀'_πq : X₀' ∈ polarPlane3D S q := (mem_polarPlane3D_of_mem_iff S hX₀'S).mp
    ((join_eq_of_mem hY'Z' hY'm hZ'm ▸ Plane.join_mem
      (rule₂_lineInPlane_tangentPlane S hX₀'S _
        (hX₀'_r1 ▸ (mem_spaceHarmonicReflectionLine_iff hpπp _).mpr hYr₁))
      (rule₁_lineInPlane_tangentPlane S hX₀'S _
        (hX₀'_r2 ▸ (mem_spaceHarmonicReflectionLine_iff hpπp _).mpr
          (meetPoint_mem_right hl_ne_r₂ hm))) hY'Z') q hqm)
  have hX₀p : X₀ ≠ p := fun h ↦ hp (h ▸ hX₀S)
  have hlπp : ¬ LineInPlane (join (L := L) hX₀p) (polarPlane3D S p) :=
    fun hl ↦ hpπp (hl p (mem_join_right hX₀p))
  have hX₀'_ne : X₀' ≠ X₀ := (spaceHarmonicReflection_isHarmonicSet hpπp hX₀p
    (planeMeetPoint_mem_line hlπp) (planeMeetPoint_mem_plane hlπp)).ne_of_ne_endpoints
    hX₀p (fun h ↦ hX₀_not_πp (h.symm ▸ planeMeetPoint_mem_plane hlπp))
  exact (join_eq_of_mem hX₀'_ne (spaceHarmonicReflection_mem_join hpπp hX₀p)
    (mem_join_left hX₀p) ▸ Plane.join_mem hX₀'_πq hX₀πq hX₀'_ne) p (mem_join_right hX₀p)

/-- **Symmetry of the 3D polar pairing**: `q ∈ polarPlane3D S p ↔ p ∈ polarPlane3D S q`. -/
theorem mem_polarPlane3D_comm [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {p q : P} : q ∈ polarPlane3D S p ↔ p ∈ polarPlane3D S q := by
  by_cases hp : p ∈ S
  · rw [polarPlane3D_of_mem S hp]; exact mem_polarPlane3D_of_mem_iff S hp
  · by_cases hq : q ∈ S
    · rw [polarPlane3D_of_mem S hq]; exact (mem_polarPlane3D_of_mem_iff S hq).symm
    · exact ⟨mem_polarPlane3D_imp_of_not_mem S hp hq, mem_polarPlane3D_imp_of_not_mem S hq hp⟩

private noncomputable def secPt [EquipalAxiom P L] {S : RuledSurface P L} {μ : Plane P L}
    (hμ : ¬ isTangentPlane S μ) {r : L} (hr : r ∈ S.ruling₁) : P :=
  planeMeetPoint (not_lineInPlane_ruling_of_not_isTangentPlane hμ (Or.inl hr))

private lemma secPt_mem_line [EquipalAxiom P L] {S : RuledSurface P L} {μ : Plane P L}
    (hμ : ¬ isTangentPlane S μ) {r : L} (hr : r ∈ S.ruling₁) : secPt hμ hr ∈ r :=
  planeMeetPoint_mem_line _

private lemma secPt_mem_plane [EquipalAxiom P L] {S : RuledSurface P L} {μ : Plane P L}
    (hμ : ¬ isTangentPlane S μ) {r : L} (hr : r ∈ S.ruling₁) : secPt hμ hr ∈ μ :=
  planeMeetPoint_mem_plane _

private lemma secPt_mem_surface [EquipalAxiom P L] {S : RuledSurface P L} {μ : Plane P L}
    (hμ : ¬ isTangentPlane S μ) {r : L} (hr : r ∈ S.ruling₁) : secPt hμ hr ∈ S :=
  ⟨r, hr, secPt_mem_line hμ hr⟩

private lemma secPt_rule₂_ne [EquipalAxiom P L] {S : RuledSurface P L} {μ : Plane P L}
    (hμ : ¬ isTangentPlane S μ) {r₁ r₂ : L} (hr₁ : r₁ ∈ S.ruling₁) (hr₂ : r₂ ∈ S.ruling₁)
    (hgp : GeneratingPair (P := P) r₁ r₂) :
    S.rule₂ (secPt_mem_surface hμ hr₁) ≠ S.rule₂ (secPt_mem_surface hμ hr₂) := fun h ↦
  have hne : secPt hμ hr₁ ≠ secPt hμ hr₂ :=
    fun heq ↦ hgp (secPt hμ hr₁) ⟨secPt_mem_line hμ hr₁, heq ▸ secPt_mem_line hμ hr₂⟩
  not_lineInPlane_ruling_of_not_isTangentPlane hμ (Or.inr (S.rule₂_mem_ruling₂ _))
    ((join_eq_of_mem hne (S.mem_rule₂ (secPt_mem_surface hμ hr₁))
      (by rw [h]; exact S.mem_rule₂ (secPt_mem_surface hμ hr₂))) ▸
        Plane.join_mem (secPt_mem_plane hμ hr₁) (secPt_mem_plane hμ hr₂) hne)

/-- For a non-tangent plane `μ` and three generators `a, b, c ∈ S.ruling₁` in general position,
the tangent planes at `a ∧ μ`, `b ∧ μ`, `c ∧ μ` meet in a unique point. -/
theorem existsUnique_common_tangentPlane [EquipalAxiom P L] (S : RuledSurface P L)
    {μ : Plane P L} (hμ : ¬ isTangentPlane S μ) {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    let haμ := not_lineInPlane_ruling_of_not_isTangentPlane hμ (Or.inl ha)
    let hbμ := not_lineInPlane_ruling_of_not_isTangentPlane hμ (Or.inl hb)
    let hcμ := not_lineInPlane_ruling_of_not_isTangentPlane hμ (Or.inl hc)
    let A := planeMeetPoint haμ; let B := planeMeetPoint hbμ; let C := planeMeetPoint hcμ
    have hA : A ∈ S := ⟨a, ha, planeMeetPoint_mem_line haμ⟩
    have hB : B ∈ S := ⟨b, hb, planeMeetPoint_mem_line hbμ⟩
    have hC : C ∈ S := ⟨c, hc, planeMeetPoint_mem_line hcμ⟩
    ∃! Q : P, Q ∈ tangentPlane S hA ∧ Q ∈ tangentPlane S hB ∧ Q ∈ tangentPlane S hC := by
  intro haμ hbμ hcμ A B C hA hB hC
  have hAB : A ≠ B :=
    fun h ↦ hgp.1 A ⟨planeMeetPoint_mem_line haμ, h ▸ planeMeetPoint_mem_line hbμ⟩
  have hαβ : tangentPlane S hA ≠ tangentPlane S hB := fun h ↦ hAB (tangentPlane_inj hA hB h)
  have hb'c' : S.rule₂ hB ≠ S.rule₂ hC := secPt_rule₂_ne hμ hb hc hgp.2.2
  have hne_ab' : a ≠ S.rule₂ hB :=
    fun h ↦ Set.disjoint_left.mp S.ruling₁_disjoint_ruling₂ ha (h ▸ S.rule₂_mem_ruling₂ hB)
  let U := meetPoint hne_ab' (S.opposite_meet a ha _ (S.rule₂_mem_ruling₂ hB))
  have hUa := meetPoint_mem_left hne_ab' (S.opposite_meet a ha _ (S.rule₂_mem_ruling₂ hB))
  have hUb' := meetPoint_mem_right hne_ab' (S.opposite_meet a ha _ (S.rule₂_mem_ruling₂ hB))
  have hU_not_γ : U ∉ tangentPlane S hC := fun hUγ ↦ by
    rw [mem_tangentPlane_ruledSurface_iff hC ⟨a, ha, hUa⟩,
      eq_rule₁ hC hc (planeMeetPoint_mem_line hcμ)] at hUγ
    exact hUγ.elim (fun hUc ↦ hgp.2.1 U ⟨hUa, hUc⟩)
      (fun hUc' ↦ S.pairwise_skew_ruling₂ (S.rule₂_mem_ruling₂ hB)
        (S.rule₂_mem_ruling₂ hC) hb'c' U ⟨hUb', hUc'⟩)
  exact existsUnique_point_of_three_planes hαβ (fun hl ↦ hU_not_γ (hl U ((mem_planeMeetLine_iff
    hαβ).mpr ⟨(eq_rule₁ hA ha (planeMeetPoint_mem_line haμ) ▸
        rule₁_lineInPlane_tangentPlane S hA) U hUa,
      rule₂_lineInPlane_tangentPlane S hB U hUb'⟩)))

/-- The **polar point** (pole) of `μ` with respect to `S`: the contact point when `μ` is tangent,
and the unique common point of the tangent planes at `a ∧ μ`, `b ∧ μ`, `c ∧ μ` otherwise. -/
noncomputable def polarPoint3D [EquipalAxiom P L] (S : RuledSurface P L) (μ : Plane P L) :
    P := by
  classical
  exact if hμ : isTangentPlane S μ then hμ.choose
  else
    let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
    (existsUnique_common_tangentPlane S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).choose

/-- Definitional unfolding of `polarPoint3D`. -/
lemma polarPoint3D_def [EquipalAxiom P L] (S : RuledSurface P L) (μ : Plane P L) :
    polarPoint3D S μ =
      @dite _ (isTangentPlane S μ) (Classical.propDecidable _)
        (fun hμ ↦ hμ.choose)
        (fun hμ ↦
          let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
          (existsUnique_common_tangentPlane S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).choose) := by
  rw [polarPoint3D]

/-- The polar point of `tangentPlane S hX` is `X`. -/
@[simp] lemma polarPoint3D_tangentPlane [EquipalAxiom P L] (S : RuledSurface P L) {X : P}
    (hX : X ∈ S) : polarPoint3D S (tangentPlane S hX) = X := by
  classical
  have hμ : isTangentPlane S (tangentPlane S hX) := ⟨X, hX, rfl⟩
  rw [polarPoint3D_def]; split_ifs
  exact tangentPlane_inj hμ.choose_spec.1 hX hμ.choose_spec.2.symm

private lemma nonTangent_section_not_collinear [EquipalAxiom P L] (S : RuledSurface P L)
    {μ : Plane P L} (hμ : ¬ isTangentPlane S μ) {a b c : L}
    (hgp : InGeneralPosition3 (P := P) a b c)
    (ha : a ∈ S.ruling₁) (hb : b ∈ S.ruling₁) (hc : c ∈ S.ruling₁) :
    S.rule₂ (secPt_mem_surface hμ ha) ≠ S.rule₂ (secPt_mem_surface hμ hb) ∧
      S.rule₂ (secPt_mem_surface hμ ha) ≠ S.rule₂ (secPt_mem_surface hμ hc) ∧
      S.rule₂ (secPt_mem_surface hμ hb) ≠ S.rule₂ (secPt_mem_surface hμ hc) ∧
      ¬ Collinear (L := L) (secPt hμ ha) (secPt hμ hb) (secPt hμ hc) :=
  ⟨secPt_rule₂_ne hμ ha hb hgp.1, secPt_rule₂_ne hμ ha hc hgp.2.1,
   secPt_rule₂_ne hμ hb hc hgp.2.2,
   not_collinear_on_three_distinct_rules ha hb hc (S.rule₂_mem_ruling₂ _)
     (S.rule₂_mem_ruling₂ _) hgp.ne_12 hgp.ne_13 hgp.ne_23 (secPt_rule₂_ne hμ ha hb hgp.1)
     (secPt_mem_line hμ ha) (S.mem_rule₂ _) (secPt_mem_line hμ hb) (S.mem_rule₂ _)
     (secPt_mem_line hμ hc)⟩

private lemma polarPoint3D_of_not_isTangentPlane_spec [EquipalAxiom P L] (S : RuledSurface P L)
    {μ : Plane P L} (hμ : ¬ isTangentPlane S μ) :
    let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
    polarPoint3D S μ ∈ tangentPlane S (secPt_mem_surface hμ hs.2.1) ∧
      polarPoint3D S μ ∈ tangentPlane S (secPt_mem_surface hμ hs.2.2.1) ∧
      polarPoint3D S μ ∈ tangentPlane S (secPt_mem_surface hμ hs.2.2.2.1) := by
  classical
  intro hs
  have hQ : polarPoint3D S μ =
      (existsUnique_common_tangentPlane S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).choose := by
    rw [polarPoint3D_def]; split_ifs; rfl
  exact hQ ▸ (existsUnique_common_tangentPlane S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).choose_spec.1

/-- The polar point of a non-tangent plane lies outside `S`. -/
theorem polarPoint3D_not_mem_of_not_isTangentPlane [EquipalAxiom P L] (S : RuledSurface P L)
    {μ : Plane P L} (hμ : ¬ isTangentPlane S μ) : polarPoint3D S μ ∉ S := by
  intro hQ
  let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
  have hspec := polarPoint3D_of_not_isTangentPlane_spec S hμ
  have hsec := nonTangent_section_not_collinear S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  exact not_mem_tangentPlane_all_three hs.2.1 hs.2.2.1 hs.2.2.2.1
    (S.rule₂_mem_ruling₂ _) (S.rule₂_mem_ruling₂ _) (S.rule₂_mem_ruling₂ _)
    hs.1.ne_12 hs.1.ne_13 hs.1.ne_23 hsec.1 hsec.2.1 hsec.2.2.1 hQ
    (secPt_mem_line hμ hs.2.1) (S.mem_rule₂ _)
    (secPt_mem_line hμ hs.2.2.1) (S.mem_rule₂ _)
    (secPt_mem_line hμ hs.2.2.2.1) (S.mem_rule₂ _)
    ⟨(mem_tangentPlane_ruledSurface_comm _ hQ).mp hspec.1,
     (mem_tangentPlane_ruledSurface_comm _ hQ).mp hspec.2.1,
     (mem_tangentPlane_ruledSurface_comm _ hQ).mp hspec.2.2⟩

/-- The polar plane of the polar point of `μ` recovers `μ`. -/
@[simp] theorem polarPlane3D_polarPoint3D [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (μ : Plane P L) : polarPlane3D S (polarPoint3D S μ) = μ := by
  by_cases hμ : isTangentPlane S μ
  · obtain ⟨X, hX, rfl⟩ := hμ; rw [polarPoint3D_tangentPlane S hX, polarPlane3D_of_mem S hX]
  · let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
    have hspec := polarPoint3D_of_not_isTangentPlane_spec S hμ
    have hsec := nonTangent_section_not_collinear S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    exact (polarPlane3D_eq_of_three_mem S _ _ _ hsec.2.2.2 hspec.1 hspec.2.1 hspec.2.2).trans
      (Plane.eq_of_three_noncollinear (secPt_mem_plane hμ hs.2.1) (secPt_mem_plane hμ hs.2.2.1)
        (secPt_mem_plane hμ hs.2.2.2.1) hsec.2.2.2).symm

/-- The polar point of the polar plane of `p` recovers `p`. -/
@[simp] theorem polarPoint3D_polarPlane3D [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (p : P) : polarPoint3D S (polarPlane3D S p) = p := by
  by_cases hp : p ∈ S
  · rw [polarPlane3D_of_mem S hp, polarPoint3D_tangentPlane S hp]
  · have hμ := not_isTangentPlane_polarPlane3D_of_not_mem S hp
    let hs := S.exists_gen₁.choose_spec.choose_spec.choose_spec
    exact (existsUnique_common_tangentPlane S hμ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).unique
      (polarPoint3D_of_not_isTangentPlane_spec S hμ)
      ⟨(mem_polarPlane3D_of_mem_iff S (secPt_mem_surface hμ hs.2.1)).mpr
         (secPt_mem_plane hμ hs.2.1),
       (mem_polarPlane3D_of_mem_iff S (secPt_mem_surface hμ hs.2.2.1)).mpr
         (secPt_mem_plane hμ hs.2.2.1),
       (mem_polarPlane3D_of_mem_iff S (secPt_mem_surface hμ hs.2.2.2.1)).mpr
         (secPt_mem_plane hμ hs.2.2.2.1)⟩

/-- `polarPlane3D S` is injective on points. -/
lemma polarPlane3D_inj [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) {p₁ p₂ : P}
    (h : polarPlane3D S p₁ = polarPlane3D S p₂) : p₁ = p₂ := by
  have := congrArg (polarPoint3D S) h; simpa using this

/-- `polarPlane3D S` maps distinct points to distinct planes. -/
lemma polarPlane3D_ne_of_ne [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) {p₁ p₂ : P}
    (h : p₁ ≠ p₂) : polarPlane3D S p₁ ≠ polarPlane3D S p₂ :=
  fun heq ↦ h (polarPlane3D_inj S heq)

/-- `polarPlane3D S p` is a tangent plane of `S` iff `p ∈ S`. -/
lemma isTangentPlane_polarPlane3D_iff [EquipalAxiom P L] (S : RuledSurface P L)
    {p : P} : isTangentPlane S (polarPlane3D S p) ↔ p ∈ S :=
  ⟨fun h ↦ by by_contra hp; exact not_isTangentPlane_polarPlane3D_of_not_mem S hp h,
   fun hp ↦ ⟨p, hp, polarPlane3D_of_mem S hp⟩⟩

/-- The incidence isomorphism between `(P, Plane P L)` and its dual induced by `S`. -/
noncomputable def ruledSurfacePolarityIso [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) :
    @Configuration.Iso P (Plane P L) (Configuration.Dual (Plane P L)) (Configuration.Dual P)
      instMembershipPointPlane
      (@Configuration.instMembershipDual P (Plane P L) instMembershipPointPlane) :=
  @Configuration.Iso.mk _ _ _ _ _ (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
    { toFun := fun p ↦ Configuration.Dual.toDual (polarPlane3D S p)
      invFun := fun μ ↦ polarPoint3D S (Configuration.Dual.ofDual μ)
      left_inv := polarPoint3D_polarPlane3D S
      right_inv := fun μ ↦ (congrArg Configuration.Dual.toDual
        (polarPlane3D_polarPoint3D S _)).trans (Configuration.Dual.toDual_ofDual μ) }
    { toFun := fun μ ↦ Configuration.Dual.toDual (polarPoint3D S μ)
      invFun := fun p ↦ polarPlane3D S (Configuration.Dual.ofDual p)
      left_inv := polarPlane3D_polarPoint3D S
      right_inv := fun p ↦ (congrArg Configuration.Dual.toDual
        (polarPoint3D_polarPlane3D S _)).trans (Configuration.Dual.toDual_ofDual p) }
    (fun {p μ} ↦ (@Configuration.Dual.mem_toDual _ _ instMembershipPointPlane
      (polarPoint3D S μ) (polarPlane3D S p)).trans
        ((mem_polarPlane3D_comm S).trans (by rw [polarPlane3D_polarPoint3D])))

/-- Definitional unfolding of `ruledSurfacePolarityIso`. -/
lemma ruledSurfacePolarityIso_def [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) :
    ruledSurfacePolarityIso S =
      @Configuration.Iso.mk _ _ _ _ _
        (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
        ⟨fun p ↦ Configuration.Dual.toDual (polarPlane3D S p),
         fun μ ↦ polarPoint3D S (Configuration.Dual.ofDual μ), polarPoint3D_polarPlane3D S,
         fun μ ↦ (congrArg Configuration.Dual.toDual
           (polarPlane3D_polarPoint3D S _)).trans (Configuration.Dual.toDual_ofDual μ)⟩
        ⟨fun μ ↦ Configuration.Dual.toDual (polarPoint3D S μ),
         fun p ↦ polarPlane3D S (Configuration.Dual.ofDual p), polarPlane3D_polarPoint3D S,
         fun p ↦ (congrArg Configuration.Dual.toDual
           (polarPoint3D_polarPlane3D S _)).trans (Configuration.Dual.toDual_ofDual p)⟩
        (fun {p μ} ↦ (@Configuration.Dual.mem_toDual _ _ instMembershipPointPlane
          (polarPoint3D S μ) (polarPlane3D S p)).trans
            ((mem_polarPlane3D_comm S).trans (by rw [polarPlane3D_polarPoint3D]))) := by
  unfold ruledSurfacePolarityIso; rfl

@[simp] lemma ruledSurfacePolarityIso_pointEquiv_apply [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (p : P) :
    @Configuration.Iso.pointEquiv _ _ _ _ _
      (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
      (ruledSurfacePolarityIso S) p = Configuration.Dual.toDual (polarPlane3D S p) := by
  unfold ruledSurfacePolarityIso; rfl

@[simp] lemma ruledSurfacePolarityIso_pointEquiv_symm_apply [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (μ : Configuration.Dual (Plane P L)) :
    (@Configuration.Iso.pointEquiv _ _ _ _ _
      (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
      (ruledSurfacePolarityIso S)).symm μ = polarPoint3D S (Configuration.Dual.ofDual μ) := by
  unfold ruledSurfacePolarityIso; rfl

@[simp] lemma ruledSurfacePolarityIso_lineEquiv_apply [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (μ : Plane P L) :
    @Configuration.Iso.lineEquiv _ _ _ _ _
      (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
      (ruledSurfacePolarityIso S) μ = Configuration.Dual.toDual (polarPoint3D S μ) := by
  unfold ruledSurfacePolarityIso; rfl

@[simp] lemma ruledSurfacePolarityIso_lineEquiv_symm_apply [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (p : Configuration.Dual P) :
    (@Configuration.Iso.lineEquiv _ _ _ _ _
      (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
      (ruledSurfacePolarityIso S)).symm p = polarPlane3D S (Configuration.Dual.ofDual p) := by
  unfold ruledSurfacePolarityIso; rfl

/-- `ruledSurfacePolarityIso S` is a polarity of projective 3-space. -/
theorem isPolarity_ruledSurfacePolarityIso [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) : Configuration.IsPolarity (ruledSurfacePolarityIso S) := by
  rw [Configuration.isPolarity_iff]; intro p; unfold ruledSurfacePolarityIso
  exact congrArg Configuration.Dual.toDual (polarPoint3D_polarPlane3D S p)

/-- The absolute points of `ruledSurfacePolarityIso S` are precisely the points of `S`. -/
theorem isAbsolutePoint_ruledSurfacePolarityIso_iff [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (p : P) :
    Configuration.IsAbsolutePoint (ruledSurfacePolarityIso S) p ↔ p ∈ S := by
  rw [Configuration.isAbsolutePoint_iff, ruledSurfacePolarityIso_pointEquiv_apply,
    Configuration.Dual.ofDual_toDual, mem_polarPlane3D_self_iff]

/-- The absolute planes of `ruledSurfacePolarityIso S` are precisely the tangent planes of `S`. -/
theorem isAbsoluteLine_ruledSurfacePolarityIso_iff [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) (μ : Plane P L) :
    Configuration.IsAbsoluteLine (ruledSurfacePolarityIso S) μ ↔ isTangentPlane S μ := by
  rw [Configuration.isAbsoluteLine_iff, ruledSurfacePolarityIso_lineEquiv_apply,
    Configuration.Dual.ofDual_toDual]
  constructor
  · intro hmem; by_contra hnot
    exact polarPoint3D_not_mem_of_not_isTangentPlane S hnot
      ((mem_polarPlane3D_self_iff S _).mp (by rwa [polarPlane3D_polarPoint3D]))
  · rintro ⟨X, hX, rfl⟩; rw [polarPoint3D_tangentPlane S hX]; exact point_mem_tangentPlane S hX

/-- **Theorem (`teo:Polaridad3D`, Polarity of ruled surfaces)** (`HarmonicCurves.tex`, lines
327–329): the tangent-plane pairing of `S` extends to a polarity `ruledSurfacePolarityIso S` whose
absolute points and planes are the points and tangent planes of `S`, and for `Q ∉ S`, `Q` lies
outside its polar plane and the spatial harmonic reflection across it preserves `S`. -/
theorem ruledSurface_polarity [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) :
    Configuration.IsPolarity (ruledSurfacePolarityIso S) ∧
      (∀ (X : P) (hX : X ∈ S), Configuration.Dual.ofDual (@Configuration.Iso.pointEquiv _ _ _ _ _
        (@Configuration.instMembershipDual _ _ instMembershipPointPlane)
        (ruledSurfacePolarityIso S) X) = tangentPlane S hX) ∧
      (∀ Q : P, Configuration.IsAbsolutePoint (ruledSurfacePolarityIso S) Q ↔ Q ∈ S) ∧
      (∀ μ : Plane P L,
        Configuration.IsAbsoluteLine (ruledSurfacePolarityIso S) μ ↔ isTangentPlane S μ) ∧
      (∀ Q : P, Q ∉ S → Q ∉ polarPlane3D S Q ∧ ∀ (hQπ : Q ∉ polarPlane3D S Q) (X : P),
        spaceHarmonicReflection hQπ X ∈ S ↔ X ∈ S) :=
  ⟨isPolarity_ruledSurfacePolarityIso S,
   fun X hX ↦ by
     rw [ruledSurfacePolarityIso_pointEquiv_apply, Configuration.Dual.ofDual_toDual,
       polarPlane3D_of_mem S hX],
   isAbsolutePoint_ruledSurfacePolarityIso_iff S, isAbsoluteLine_ruledSurfacePolarityIso_iff S,
   fun _ hQ ↦ ⟨not_mem_polarPlane3D_of_not_mem S hQ,
     fun hQπ X ↦ spaceHarmonicReflection_mem_ruledSurface_iff S hQ hQπ X⟩⟩

end PolarPlaneAndPoint3D

section PolarLine3D

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- The **polar line** of `l` with respect to `S` (`HarmonicCurves.tex`, line 392): the
intersection line of the polar planes of any two distinct points on `l`. -/
noncomputable def polarLine3D [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) (l : L) :
    L :=
  let h := ProjectiveSpace.three_points_on_line (P := P) l
  planeMeetLine (polarPlane3D_ne_of_ne S h.choose_spec.choose_spec.choose_spec.1)

/-- Definitional unfolding of `polarLine3D`. -/
lemma polarLine3D_def [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) (l : L) :
    polarLine3D S l = planeMeetLine (polarPlane3D_ne_of_ne S
      (ProjectiveSpace.three_points_on_line (P := P) l).choose_spec.choose_spec.choose_spec.1) := by
  unfold polarLine3D; rfl

/-- `p ∈ polarLine3D S l` iff `p` lies in the polar plane of every point on `l`. -/
@[simp] theorem mem_polarLine3D_iff [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {l : L} {p : P} : p ∈ polarLine3D S l ↔ ∀ x ∈ l, p ∈ polarPlane3D S x := by
  rw [polarLine3D_def]
  let h := ProjectiveSpace.three_points_on_line (P := P) l
  let x₁ := h.choose; let x₂ := h.choose_spec.choose
  let hs := h.choose_spec.choose_spec.choose_spec
  rw [mem_planeMeetLine_iff]
  refine ⟨fun ⟨hp₁, hp₂⟩ x hxl ↦ ?_, fun hall ↦ ⟨hall x₁ hs.2.2.2.1, hall x₂ hs.2.2.2.2.1⟩⟩
  rw [mem_polarPlane3D_comm] at hp₁ hp₂ ⊢
  exact ((join_eq_of_mem hs.1 hs.2.2.2.1 hs.2.2.2.2.1) ▸ Plane.join_mem hp₁ hp₂ hs.1) x hxl

/-- For any two distinct points `x₁ ≠ x₂` on `l`, `polarLine3D S l` equals
`planeMeetLine (polarPlane3D_ne_of_ne S hx₁₂)`. -/
lemma polarLine3D_eq_planeMeetLine [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {l : L} {x₁ x₂ : P} (hx₁₂ : x₁ ≠ x₂) (hx₁ : x₁ ∈ l) (hx₂ : x₂ ∈ l) :
    polarLine3D S l = planeMeetLine (polarPlane3D_ne_of_ne S hx₁₂) := by
  rw [eq_planeMeetLine_iff]; intro p; rw [mem_polarLine3D_iff]
  refine ⟨fun h ↦ ⟨h x₁ hx₁, h x₂ hx₂⟩, fun ⟨hp₁, hp₂⟩ x hxl ↦ ?_⟩
  rw [mem_polarPlane3D_comm] at hp₁ hp₂ ⊢
  exact ((join_eq_of_mem hx₁₂ hx₁ hx₂) ▸ Plane.join_mem hp₁ hp₂ hx₁₂) x hxl

/-- `p ∈ polarLine3D S l` iff `l` lies in `polarPlane3D S p`. -/
lemma mem_polarLine3D_iff_lineInPlane [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {l : L} {p : P} : p ∈ polarLine3D S l ↔ LineInPlane l (polarPlane3D S p) := by
  simp only [mem_polarLine3D_iff, lineInPlane_iff, mem_polarPlane3D_comm]

/-- `polarLine3D S` is an involution on lines. -/
@[simp] theorem polarLine3D_involutive [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    (l : L) : polarLine3D S (polarLine3D S l) = l := by
  obtain ⟨x₁, x₂, _, hx₁₂, _, _, hx₁l, hx₂l, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
  have hx : ∀ x ∈ l, x ∈ polarLine3D S (polarLine3D S l) := fun x hx ↦ by
    rw [mem_polarLine3D_iff]; intro y hy; rw [mem_polarLine3D_iff] at hy
    exact (mem_polarPlane3D_comm S).mp (hy x hx)
  exact line_eq_of_two_mem hx₁₂ (hx x₁ hx₁l) (hx x₂ hx₂l) hx₁l hx₂l

/-- `polarLine3D S` as an involutive permutation of lines. -/
noncomputable def polarLine3DEquiv [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) :
    Equiv.Perm L where
  toFun := polarLine3D S
  invFun := polarLine3D S
  left_inv := polarLine3D_involutive S
  right_inv := polarLine3D_involutive S

/-- Definitional unfolding of `polarLine3DEquiv`. -/
lemma polarLine3DEquiv_def [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L) :
    polarLine3DEquiv S =
      ⟨polarLine3D S, polarLine3D S, polarLine3D_involutive S, polarLine3D_involutive S⟩ := by
  unfold polarLine3DEquiv; rfl

@[simp] lemma polarLine3DEquiv_apply [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    (l : L) : polarLine3DEquiv S l = polarLine3D S l := by unfold polarLine3DEquiv; rfl

@[simp] lemma polarLine3DEquiv_symm_apply [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    (l : L) : (polarLine3DEquiv S).symm l = polarLine3D S l := by unfold polarLine3DEquiv; rfl

/-- `polarLine3D S l` lies in `polarPlane3D S p` iff `p ∈ l`. -/
lemma lineInPlane_polarLine3D_iff [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {l : L} {p : P} : LineInPlane (polarLine3D S l) (polarPlane3D S p) ↔ p ∈ l := by
  constructor
  · intro h; rw [← polarLine3D_involutive S l, mem_polarLine3D_iff]
    intro x hx; exact (mem_polarPlane3D_comm S).mp (h x hx)
  · intro hp x hx; rw [mem_polarLine3D_iff] at hx; exact hx p hp

/-- A line is self-polar under `polarLine3D S` iff it is a rule of `S`. -/
theorem polarLine3D_eq_self_iff [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {l : L} : polarLine3D S l = l ↔ l ∈ S.ruling₁ ∨ l ∈ S.ruling₂ := by
  constructor
  · intro heq
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hx₁, hx₂, hx₃⟩ :=
      ProjectiveSpace.three_points_on_line (P := P) l
    have mem_S : ∀ x ∈ l, x ∈ S := fun x hx ↦
      (mem_polarPlane3D_self_iff S x).mp ((mem_polarLine3D_iff S).mp (heq.symm ▸ hx) x hx)
    exact line_mem_ruling_of_three_points h12 h13 h23
      (mem_S x₁ hx₁) (mem_S x₂ hx₂) (mem_S x₃ hx₃) hx₁ hx₂ hx₃
  · intro hr
    obtain ⟨x₁, x₂, _, hx₁₂, _, _, hx₁l, hx₂l, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
    have hmem : ∀ y ∈ l, y ∈ polarLine3D S l := fun y hy ↦ (mem_polarLine3D_iff S).mpr fun x hx ↦ by
      rcases hr with hr₁ | hr₂
      · have hX : x ∈ S := ⟨l, hr₁, hx⟩
        rw [polarPlane3D_of_mem S hX]
        exact (eq_rule₁ hX hr₁ hx ▸ rule₁_lineInPlane_tangentPlane S hX) y hy
      · have hX := mem_ruledSurface_iff_exists_ruling₂.mpr ⟨l, hr₂, hx⟩
        rw [polarPlane3D_of_mem S hX]
        exact (eq_rule₂ hX hr₂ hx ▸ rule₂_lineInPlane_tangentPlane S hX) y hy
    exact line_eq_of_two_mem hx₁₂ (hmem x₁ hx₁l) (hmem x₂ hx₂l) hx₁l hx₂l

end PolarLine3D

end Papers.arxiv_2410_16667

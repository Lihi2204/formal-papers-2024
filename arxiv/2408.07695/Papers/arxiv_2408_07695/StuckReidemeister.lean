module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Bondarenko, Jose Ceniceros,
   Mohamed Elhamdadi, Brooke Jones, "Generalized Quandle Polynomials and Their Applications to
   Stuquandles, Stuck Links, and RNA Folding", arXiv:2408.07695,
   https://arxiv.org/abs/2408.07695. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2408_07695.Polynomial
public import Papers.arxiv_2408_07695.StuckDiagram

/-!
# Oriented Stuck Reidemeister Equivalence, Invariance, and RNA Arc Diagrams

This module formalizes the generating set of ten oriented stuck Reidemeister moves (Section 2,
Figure 3), invariance of the fundamental stuquandle, stuquandle counting invariant, and
substuquandle polynomial invariants (`Φ_{Sstqp}` and `ϕ_{Sstqp}`), oriented RNA arc diagrams with
self-closure and transformation `T` (Section 3, Figures 6–8, `Example 3.1`), and the stuck trefoil
presentation (`Example 4.10`, Figure 10) from Bondarenko, Ceniceros, Elhamdadi, and Jones
(`arXiv:2408.07695`).

## Main declarations

- `Papers.arxiv_2408_07695.StuckReidemeisterStep`,
  `Papers.arxiv_2408_07695.StuckLinkEquiv`: the ten generating oriented stuck Reidemeister moves
  plus arc relabeling/crossing permutation and the generated equivalence relation.
- `Papers.arxiv_2408_07695.StuckReidemeisterStep.fundamentalStuquandleEquiv`,
  `Papers.arxiv_2408_07695.StuckLinkEquiv.fundamentalStuquandleEquiv`,
  `Papers.arxiv_2408_07695.StuckLinkEquiv.coloringEquiv`,
  `Papers.arxiv_2408_07695.StuckLinkEquiv.countingInvariant_eq`,
  `Papers.arxiv_2408_07695.StuckLinkEquiv.substuquandlePolyMultiset_eq`,
  `Papers.arxiv_2408_07695.StuckLinkEquiv.substuquandlePolyForm_eq`: Reidemeister invariance of
  the fundamental stuquandle, coloring sets, counting invariant, and substuquandle polynomial
  invariants.
- `Papers.arxiv_2408_07695.RNAArcDiagram`,
  `Papers.arxiv_2408_07695.RNAArcDiagram.toStuckLinkDiagram`,
  `Papers.arxiv_2408_07695.example3_1ArcDiagram`,
  `Papers.arxiv_2408_07695.example3_1Diagram`,
  `Papers.arxiv_2408_07695.example3_1Diagram_equiv_canonical`: RNA arc diagrams, self-closure,
  transformation `T`, and `Example 3.1`.
- `Papers.arxiv_2408_07695.stuckTrefoilDiagram`,
  `Papers.arxiv_2408_07695.stuckTrefoil_fundamental_relations`: `Example 4.10` (`2_1^{k-}`).

## Source correspondence

`main.tex` (`arXiv:2408.07695`, Sections 2, 3, 4, and 6):
- Section 2 (`\label{RSK}`, Figure 3 `\label{stuckrmoves}`): `StuckReidemeisterStep`,
  `StuckLinkEquiv`, `StuckReidemeisterStep.fundamentalStuquandleEquiv`.
- Section 3 (`\label{sec3}`, Figures 6–8, Example `\label{RNAFoldingStuck}`): `RNAArcDiagram`,
  `RNAArcDiagram.toStuckLinkDiagram`, `example3_1ArcDiagram`, `example3_1Diagram`,
  `example3_1Diagram_equiv_canonical`.
- Section 4 (`\label{sec4}`, Example 4.10, Figure 10 `\label{trefoil}`): `stuckTrefoilDiagram`,
  `stuckTrefoil_isColoring_iff`, `stuckTrefoil_fundamental_relations`,
  `StuckLinkEquiv.countingInvariant_eq`.
- Section 6 (`\label{sec6}`, Definition 6.6): `StuckLinkEquiv.substuquandlePolyMultiset_eq`,
  `StuckLinkEquiv.substuquandlePolyForm_eq`.

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2408_07695

/-! ### Generating Set of Oriented Stuck Reidemeister Moves (Section 2, Figure 3) -/

/-- A single oriented stuck Reidemeister move or arc relabeling/crossing permutation between
stuck link diagrams, formalizing the ten generating moves of Figure 3 (`Ω1a`, `Ω1b`, `Ω2a`,
`Ω3a`, `Ω5a⁻`, `Ω5a⁺`, `Ω4a⁻`, `Ω4a⁺`, `Ω4e⁻`, `Ω4e⁺`) acting inside an arbitrary ambient
stuck link diagram `rest`. -/
inductive StuckReidemeisterStep : StuckLinkDiagram → StuckLinkDiagram → Prop where
  /-- Planar isotopy relabeling arcs by a bijection `e` and permuting the crossing list. -/
  | relabel {D₁ D₂ : StuckLinkDiagram} (e : D₁.Arc ≃ D₂.Arc)
      (hperm : D₂.crossings.Perm (D₁.crossings.map (StuckCrossing.map e))) :
      StuckReidemeisterStep D₁ D₂
  /-- Move `Ω1a` (Figure 3a): positive kink with incoming strand crossing over the loop. -/
  | omega1a {B : Type} (b₀ : B) (rest : List (StuckCrossing (B ⊕ Unit))) :
      StuckReidemeisterStep
        ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₀)))⟩
        ⟨B ⊕ Unit, .posClassical (.inl b₀) (.inl b₀) (.inr ()) :: rest⟩
  /-- Move `Ω1b` (Figure 3b): positive kink with reversed orientation (incoming strand crosses
  under first: `b₀ = u * b₀`, equivalently `u = b₀ \bar{*} b₀`). -/
  | omega1b {B : Type} (b₀ : B) (rest : List (StuckCrossing (B ⊕ Unit))) :
      StuckReidemeisterStep
        ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₀)))⟩
        ⟨B ⊕ Unit, .posClassical (.inl b₀) (.inr ()) (.inl b₀) :: rest⟩
  /-- Move `Ω2a` (Figure 3c): negative/positive classical bigon on parallel upward strands. -/
  | omega2a {B : Type} (b₁ b₂ : B) (rest : List (StuckCrossing (B ⊕ Unit))) :
      StuckReidemeisterStep
        ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₂)))⟩
        ⟨B ⊕ Fin 2,
          .negClassical (.inl b₁) (.inl b₂) (.inr 0) ::
          .posClassical (.inl b₁) (.inr 0) (.inr 1) ::
          rest.map (StuckCrossing.map (Sum.elim Sum.inl (fun _ ↦ Sum.inr 1)))⟩
  /-- Move `Ω3a` (Figure 3d): sliding horizontal over-strand `z` past a classical crossing. -/
  | omega3a {B : Type} (x y z x' y' : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Unit,
          [.negClassical (.inl z) (.inl x) (.inr ()),
           .posClassical (.inl z) (.inl y) (.inl y'),
           .posClassical (.inl y) (.inr ()) (.inl x')] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Unit,
          [.posClassical (.inl z) (.inl y) (.inl y'),
           .posClassical (.inl y') (.inl x) (.inr ()),
           .negClassical (.inl z) (.inr ()) (.inl x')] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
  /-- Move `Ω5a⁻` (Figure 3e): sliding a negative stuck crossing past a positive crossing. -/
  | omega5aNeg {B : Type} (x y u v : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Unit,
          [.negStuck (.inl x) (.inl y) (.inr ()) (.inl v),
           .posClassical (.inl v) (.inr ()) (.inl u)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Unit,
          [.posClassical (.inl x) (.inl y) (.inr ()),
           .negStuck (.inr ()) (.inl x) (.inl v) (.inl u)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
  /-- Move `Ω5a⁺` (Figure 3f): sliding a positive stuck crossing past a positive crossing. -/
  | omega5aPos {B : Type} (x y u v : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Unit,
          [.posStuck (.inl y) (.inl x) (.inr ()) (.inl v),
           .posClassical (.inl v) (.inr ()) (.inl u)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Unit,
          [.posClassical (.inl x) (.inl y) (.inr ()),
           .posStuck (.inl x) (.inr ()) (.inl v) (.inl u)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
  /-- Move `Ω4a⁻` (Figure 3g): sliding over-strand `x` across a negative stuck crossing. -/
  | omega4aNeg {B : Type} (x y z u v : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Fin 2,
          [.negClassical (.inl x) (.inl y) (.inr 0),
           .negStuck (.inl z) (.inr 0) (.inr 1) (.inl u),
           .posClassical (.inl x) (.inr 1) (.inl v)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Fin 2,
          [.posClassical (.inl x) (.inl z) (.inr 0),
           .negStuck (.inr 0) (.inl y) (.inl v) (.inr 1),
           .negClassical (.inl x) (.inr 1) (.inl u)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
  /-- Move `Ω4a⁺` (Figure 3h): sliding over-strand `y` across a positive stuck crossing. -/
  | omega4aPos {B : Type} (x y z u v : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Fin 2,
          [.negClassical (.inl y) (.inl x) (.inr 0),
           .posStuck (.inr 0) (.inl z) (.inr 1) (.inl u),
           .posClassical (.inl y) (.inr 1) (.inl v)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Fin 2,
          [.posClassical (.inl y) (.inl z) (.inr 0),
           .posStuck (.inl x) (.inr 0) (.inl v) (.inr 1),
           .negClassical (.inl y) (.inr 1) (.inl u)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
  /-- Move `Ω4e⁻` (Figure 3i): sliding under-strand `x → w` across a negative stuck crossing. -/
  | omega4eNeg {B : Type} (x y z u v w : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Unit,
          [.negStuck (.inl y) (.inl z) (.inl u) (.inl v),
           .negClassical (.inl u) (.inl x) (.inr ()),
           .posClassical (.inl z) (.inr ()) (.inl w)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Unit,
          [.negStuck (.inl y) (.inl z) (.inl u) (.inl v),
           .posClassical (.inl v) (.inl x) (.inr ()),
           .negClassical (.inl y) (.inr ()) (.inl w)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
  /-- Move `Ω4e⁺` (Figure 3j): sliding under-strand `y → w` across a positive stuck crossing. -/
  | omega4ePos {B : Type} (x y z u v w : B) (rest : List (StuckCrossing B)) :
      StuckReidemeisterStep
        ⟨B ⊕ Unit,
          [.posStuck (.inl x) (.inl z) (.inl u) (.inl v),
           .negClassical (.inl u) (.inl y) (.inr ()),
           .posClassical (.inl x) (.inr ()) (.inl w)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩
        ⟨B ⊕ Unit,
          [.posStuck (.inl x) (.inl z) (.inl u) (.inl v),
           .posClassical (.inl v) (.inl y) (.inr ()),
           .negClassical (.inl z) (.inr ()) (.inl w)] ++
          rest.map (StuckCrossing.map Sum.inl)⟩

/-- Oriented stuck link equivalence: the equivalence relation generated by planar isotopy
relabeling and the ten generating oriented stuck Reidemeister moves (Section 2). -/
def StuckLinkEquiv : StuckLinkDiagram → StuckLinkDiagram → Prop :=
  Relation.EqvGen StuckReidemeisterStep

/-- Definitional unfolding of `StuckLinkEquiv`. -/
theorem stuckLinkEquiv_def :
    StuckLinkEquiv = Relation.EqvGen StuckReidemeisterStep := by rfl

private theorem invAct_self_eq {X : Type*} [Quandle X] (x : X) : x ◃⁻¹ x = x := by
  calc x ◃⁻¹ x = x ◃⁻¹ (x ◃ x) := by rw [Quandle.fix]
    _ = x := Rack.invAct_act_eq x x

private theorem act_invAct_distrib {X : Type*} [Quandle X] (x y z : X) :
    y ◃ (z ◃⁻¹ x) = z ◃⁻¹ ((z ◃ y) ◃ x) := by
  have h : z ◃ (y ◃ (z ◃⁻¹ x)) = (z ◃ y) ◃ x := by
    rw [Rack.self_distrib, Rack.act_invAct_eq]
  calc y ◃ (z ◃⁻¹ x) = z ◃⁻¹ (z ◃ (y ◃ (z ◃⁻¹ x))) := (Rack.invAct_act_eq _ _).symm
    _ = z ◃⁻¹ ((z ◃ y) ◃ x) := by rw [h]

private def equivOfColorings {D₁ D₂ : StuckLinkDiagram}
    (c₁₂ : D₁.Coloring (FundamentalStuquandle D₂))
    (c₂₁ : D₂.Coloring (FundamentalStuquandle D₁))
    (h₁ : ∀ a : D₁.Arc,
      FundamentalStuquandle.lift c₂₁ (c₁₂.1 a) = FundamentalStuquandle.gen D₁ a)
    (h₂ : ∀ b : D₂.Arc,
      FundamentalStuquandle.lift c₁₂ (c₂₁.1 b) = FundamentalStuquandle.gen D₂ b) :
    StuquandleEquiv (FundamentalStuquandle D₁) (FundamentalStuquandle D₂) :=
  let φ := FundamentalStuquandle.lift c₁₂
  let ψ := FundamentalStuquandle.lift c₂₁
  { toFun := φ
    invFun := ψ
    left_inv := fun x ↦ by
      have hcomp : ψ.comp φ = StuquandleHom.id (FundamentalStuquandle D₁) :=
        FundamentalStuquandle.hom_ext fun a ↦ by
          rw [StuquandleHom.comp_apply, StuquandleHom.id_apply, FundamentalStuquandle.lift_gen]
          exact h₁ a
      simpa [StuquandleHom.comp_apply, StuquandleHom.id_apply] using DFunLike.congr_fun hcomp x
    right_inv := fun y ↦ by
      have hcomp : φ.comp ψ = StuquandleHom.id (FundamentalStuquandle D₂) :=
        FundamentalStuquandle.hom_ext fun b ↦ by
          rw [StuquandleHom.comp_apply, StuquandleHom.id_apply, FundamentalStuquandle.lift_gen]
          exact h₂ b
      simpa [StuquandleHom.comp_apply, StuquandleHom.id_apply] using DFunLike.congr_fun hcomp y
    map_act' := φ.map_act'
    map_R₁' := φ.map_R₁'
    map_R₂' := φ.map_R₂'
    map_R₃' := φ.map_R₃'
    map_R₄' := φ.map_R₄' }

private theorem satisfies_of_fun_eq {Arc X : Type*} [Stuquandle X] {c : StuckCrossing Arc}
    {f g : Arc → X} (h : c.Satisfies f) (hfg : ∀ a, f a = g a) : c.Satisfies g := by
  have : f = g := funext hfg
  rwa [← this]

private def equivOfLocalMove {B E : Type} {loc₁ loc₂ : List (StuckCrossing (B ⊕ E))}
    {rest : List (StuckCrossing B)}
    (e₁₂ : E → FundamentalStuquandle ⟨B ⊕ E, loc₂ ++ rest.map (StuckCrossing.map Sum.inl)⟩)
    (e₂₁ : E → FundamentalStuquandle ⟨B ⊕ E, loc₁ ++ rest.map (StuckCrossing.map Sum.inl)⟩)
    (hloc₁ : ∀ c ∈ loc₁, c.Satisfies
      (Sum.elim (fun b ↦ FundamentalStuquandle.gen
        ⟨B ⊕ E, loc₂ ++ rest.map (StuckCrossing.map Sum.inl)⟩ (Sum.inl b)) e₁₂))
    (hloc₂ : ∀ c ∈ loc₂, c.Satisfies
      (Sum.elim (fun b ↦ FundamentalStuquandle.gen
        ⟨B ⊕ E, loc₁ ++ rest.map (StuckCrossing.map Sum.inl)⟩ (Sum.inl b)) e₂₁))
    (he₁ : ∀ (φ : StuquandleHom
        (FundamentalStuquandle ⟨B ⊕ E, loc₂ ++ rest.map (StuckCrossing.map Sum.inl)⟩)
        (FundamentalStuquandle ⟨B ⊕ E, loc₁ ++ rest.map (StuckCrossing.map Sum.inl)⟩)),
      (∀ b : B, φ (FundamentalStuquandle.gen _ (Sum.inl b)) =
        FundamentalStuquandle.gen _ (Sum.inl b)) →
      ∀ i : E, φ (e₁₂ i) = FundamentalStuquandle.gen _ (Sum.inr i))
    (he₂ : ∀ (ψ : StuquandleHom
        (FundamentalStuquandle ⟨B ⊕ E, loc₁ ++ rest.map (StuckCrossing.map Sum.inl)⟩)
        (FundamentalStuquandle ⟨B ⊕ E, loc₂ ++ rest.map (StuckCrossing.map Sum.inl)⟩)),
      (∀ b : B, ψ (FundamentalStuquandle.gen _ (Sum.inl b)) =
        FundamentalStuquandle.gen _ (Sum.inl b)) →
      ∀ i : E, ψ (e₂₁ i) = FundamentalStuquandle.gen _ (Sum.inr i)) :
    StuquandleEquiv
      (FundamentalStuquandle ⟨B ⊕ E, loc₁ ++ rest.map (StuckCrossing.map Sum.inl)⟩)
      (FundamentalStuquandle ⟨B ⊕ E, loc₂ ++ rest.map (StuckCrossing.map Sum.inl)⟩) := by
  let D₁ : StuckLinkDiagram := ⟨B ⊕ E, loc₁ ++ rest.map (StuckCrossing.map Sum.inl)⟩
  let D₂ : StuckLinkDiagram := ⟨B ⊕ E, loc₂ ++ rest.map (StuckCrossing.map Sum.inl)⟩
  refine equivOfColorings
    (D₁ := D₁) (D₂ := D₂)
    ⟨Sum.elim (fun b ↦ FundamentalStuquandle.gen D₂ (Sum.inl b)) e₁₂, ?_⟩
    ⟨Sum.elim (fun b ↦ FundamentalStuquandle.gen D₁ (Sum.inl b)) e₂₁, ?_⟩ ?_ ?_
  · rw [StuckLinkDiagram.isColoring_iff]
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact hloc₁ c h
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h
      have hsat := (StuckCrossing.satisfies_map_iff Sum.inl c₀ (FundamentalStuquandle.gen D₂)).1
        ((StuckLinkDiagram.isColoring_iff _ _).1 (FundamentalStuquandle.gen_isColoring D₂) _
          (List.mem_append_right _ (List.mem_map.2 ⟨c₀, hc₀, rfl⟩)))
      exact (StuckCrossing.satisfies_map_iff Sum.inl c₀ _).2 hsat
  · rw [StuckLinkDiagram.isColoring_iff]
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact hloc₂ c h
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h
      have hsat := (StuckCrossing.satisfies_map_iff Sum.inl c₀ (FundamentalStuquandle.gen D₁)).1
        ((StuckLinkDiagram.isColoring_iff _ _).1 (FundamentalStuquandle.gen_isColoring D₁) _
          (List.mem_append_right _ (List.mem_map.2 ⟨c₀, hc₀, rfl⟩)))
      exact (StuckCrossing.satisfies_map_iff Sum.inl c₀ _).2 hsat
  · rintro (b | i)
    · simp [D₁, D₂]
    · exact he₁ _ (fun b ↦ by simp [D₁, D₂]) i
  · rintro (b | i)
    · simp [D₁, D₂]
    · exact he₂ _ (fun b ↦ by simp [D₁, D₂]) i

private def equivOfKink {B : Type} {b₀ : B} {kink : StuckCrossing (B ⊕ Unit)}
    {rest : List (StuckCrossing (B ⊕ Unit))}
    (hk₁ : kink.Satisfies
      (Sum.elim (FundamentalStuquandle.gen
          ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₀)))⟩)
        (fun _ ↦ FundamentalStuquandle.gen _ b₀)))
    (hk₂ : FundamentalStuquandle.gen ⟨B ⊕ Unit, kink :: rest⟩ (Sum.inr ()) =
      FundamentalStuquandle.gen ⟨B ⊕ Unit, kink :: rest⟩ (Sum.inl b₀)) :
    StuquandleEquiv
      (FundamentalStuquandle ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₀)))⟩)
      (FundamentalStuquandle ⟨B ⊕ Unit, kink :: rest⟩) := by
  let D₁ : StuckLinkDiagram := ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₀)))⟩
  let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, kink :: rest⟩
  refine equivOfColorings
    (D₁ := D₁) (D₂ := D₂)
    ⟨fun b ↦ FundamentalStuquandle.gen D₂ (Sum.inl b), ?_⟩
    ⟨Sum.elim (FundamentalStuquandle.gen D₁) (fun _ ↦ FundamentalStuquandle.gen D₁ b₀), ?_⟩
    (fun b ↦ by simp [D₁, D₂]) ?_
  · rw [StuckLinkDiagram.isColoring_iff]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [StuckCrossing.satisfies_map_iff]
    refine satisfies_of_fun_eq
      ((StuckLinkDiagram.isColoring_iff _ _).1 (FundamentalStuquandle.gen_isColoring D₂) c₀
        (List.mem_cons_of_mem _ hc₀)) ?_
    rintro (b | u)
    · rfl
    · cases u; exact hk₂
  · rw [StuckLinkDiagram.isColoring_iff]
    intro c hc
    rcases List.mem_cons.1 hc with h | hc
    · rw [h]; exact hk₁
    · have hsat := (StuckCrossing.satisfies_map_iff (Sum.elim id (fun _ ↦ b₀)) c _).1
        ((StuckLinkDiagram.isColoring_iff _ _).1 (FundamentalStuquandle.gen_isColoring D₁) _
          (List.mem_map.2 ⟨c, hc, rfl⟩))
      exact satisfies_of_fun_eq hsat (by rintro (b | ⟨⟩) <;> rfl)
  · rintro (b | u)
    · simp [D₁, D₂]
    · cases u
      change FundamentalStuquandle.lift _ (FundamentalStuquandle.gen D₁ b₀) = _
      rw [FundamentalStuquandle.lift_gen]
      exact hk₂.symm

namespace StuckReidemeisterStep

open FundamentalStuquandle (gen gen_isColoring gen_posClassical gen_negClassical
  gen_posStuck gen_negStuck)

/-- Every oriented stuck Reidemeister move or relabeling induces an isomorphism of fundamental
stuquandles. -/
theorem fundamentalStuquandleEquiv {D₁ D₂ : StuckLinkDiagram}
    (h : StuckReidemeisterStep D₁ D₂) :
    Nonempty (StuquandleEquiv (FundamentalStuquandle D₁) (FundamentalStuquandle D₂)) := by
  cases h with
  | @relabel D₁ D₂ e hperm =>
    refine ⟨equivOfColorings
      ⟨fun a ↦ gen D₂ (e a), ?_⟩ ⟨fun b ↦ gen D₁ (e.symm b), ?_⟩
      (fun a ↦ by simp) (fun b ↦ by simp)⟩
    · rw [StuckLinkDiagram.isColoring_iff]
      intro c hc
      exact (StuckCrossing.satisfies_map_iff e c _).1
        ((StuckLinkDiagram.isColoring_iff _ _).1 (gen_isColoring D₂) _
          (hperm.mem_iff.2 (List.mem_map.2 ⟨c, hc, rfl⟩)))
    · rw [StuckLinkDiagram.isColoring_iff]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hc)
      rw [StuckCrossing.satisfies_map_iff]
      exact satisfies_of_fun_eq
        ((StuckLinkDiagram.isColoring_iff _ _).1 (gen_isColoring D₁) c₀ hc₀) (fun a ↦ by simp)
  | @omega1a B b₀ rest =>
    refine ⟨equivOfKink ?_ ?_⟩
    · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
      exact Quandle.fix.symm
    · have hsat := gen_posClassical (.inl b₀) (.inl b₀) (.inr ())
        (D := ⟨B ⊕ Unit, .posClassical (.inl b₀) (.inl b₀) (.inr ()) :: rest⟩) (by simp)
      rwa [Quandle.fix] at hsat
  | @omega1b B b₀ rest =>
    refine ⟨equivOfKink ?_ ?_⟩
    · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
      exact Quandle.fix.symm
    · let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, .posClassical (.inl b₀) (.inr ()) (.inl b₀) :: rest⟩
      have hsat := gen_posClassical (.inl b₀) (.inr ()) (.inl b₀) (D := D₂) (by simp [D₂])
      calc gen D₂ (.inr ())
          = gen D₂ (.inl b₀) ◃⁻¹ (gen D₂ (.inl b₀) ◃ gen D₂ (.inr ())) :=
            (Rack.invAct_act_eq _ _).symm
        _ = gen D₂ (.inl b₀) ◃⁻¹ gen D₂ (.inl b₀) := by rw [← hsat]
        _ = gen D₂ (.inl b₀) := invAct_self_eq _
  | @omega2a B b₁ b₂ rest =>
    let D₁ : StuckLinkDiagram := ⟨B, rest.map (StuckCrossing.map (Sum.elim id (fun _ ↦ b₂)))⟩
    let D₂ : StuckLinkDiagram :=
      ⟨B ⊕ Fin 2, .negClassical (.inl b₁) (.inl b₂) (.inr 0) ::
        .posClassical (.inl b₁) (.inr 0) (.inr 1) ::
        rest.map (StuckCrossing.map (Sum.elim Sum.inl (fun _ ↦ Sum.inr 1)))⟩
    have hm := gen_negClassical (.inl b₁) (.inl b₂) (.inr 0) (D := D₂) (by simp [D₂])
    have hout : gen D₂ (.inr 1) = gen D₂ (.inl b₂) := by
      have h2 := gen_posClassical (.inl b₁) (.inr 0) (.inr 1) (D := D₂) (by simp [D₂])
      rw [h2, hm, Rack.act_invAct_eq]
    let g₂₁ : B ⊕ Fin 2 → FundamentalStuquandle D₁ := Sum.elim (gen D₁) fun i ↦
      if i = 0 then gen D₁ b₁ ◃⁻¹ gen D₁ b₂ else gen D₁ b₂
    refine ⟨equivOfColorings (D₁ := D₁) (D₂ := D₂)
      ⟨fun b ↦ gen D₂ (.inl b), ?_⟩ ⟨g₂₁, ?_⟩
      (fun b ↦ by simp [D₁, D₂, g₂₁]) ?_⟩
    · rw [StuckLinkDiagram.isColoring_iff]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      rw [StuckCrossing.satisfies_map_iff]
      have hsat := (StuckCrossing.satisfies_map_iff _ c₀ _).1
        ((StuckLinkDiagram.isColoring_iff _ _).1 (gen_isColoring D₂) _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨c₀, hc₀, rfl⟩))))
      refine satisfies_of_fun_eq hsat ?_
      rintro (b | ⟨⟩)
      · rfl
      · exact hout
    · rw [StuckLinkDiagram.isColoring_iff]
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp [g₂₁]
      · rcases List.mem_cons.1 hc with rfl | hc
        · simp [g₂₁, Rack.act_invAct_eq]
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
          rw [StuckCrossing.satisfies_map_iff]
          have hsat := (StuckCrossing.satisfies_map_iff _ c₀ _).1
            ((StuckLinkDiagram.isColoring_iff _ _).1 (gen_isColoring D₁) _
              (List.mem_map.2 ⟨c₀, hc₀, rfl⟩))
          exact satisfies_of_fun_eq hsat (by rintro (b | ⟨⟩) <;> simp [g₂₁])
    · rintro (b | i)
      · simp [D₁, D₂, g₂₁]
      · fin_cases i
        · change FundamentalStuquandle.lift _ (gen D₁ b₁ ◃⁻¹ gen D₁ b₂) = gen D₂ (.inr 0)
          rw [StuquandleHom.map_invAct, FundamentalStuquandle.lift_gen,
            FundamentalStuquandle.lift_gen]
          exact hm.symm
        · change FundamentalStuquandle.lift _ (gen D₁ b₂) = gen D₂ (.inr 1)
          rw [FundamentalStuquandle.lift_gen]
          exact hout.symm
  | @omega3a B x y z x' y' rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Unit, [.negClassical (.inl z) (.inl x) (.inr ()),
      .posClassical (.inl z) (.inl y) (.inl y'), .posClassical (.inl y) (.inr ()) (.inl x')] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, [.posClassical (.inl z) (.inl y) (.inl y'),
      .posClassical (.inl y') (.inl x) (.inr ()), .negClassical (.inl z) (.inr ()) (.inl x')] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    have h1m := gen_negClassical (.inl z) (.inl x) (.inr ()) (D := D₁) (by simp [D₁])
    have h1y := gen_posClassical (.inl z) (.inl y) (.inl y') (D := D₁) (by simp [D₁])
    have h1x := gen_posClassical (.inl y) (.inr ()) (.inl x') (D := D₁) (by simp [D₁])
    have h2y := gen_posClassical (.inl z) (.inl y) (.inl y') (D := D₂) (by simp [D₂])
    have h2n := gen_posClassical (.inl y') (.inl x) (.inr ()) (D := D₂) (by simp [D₂])
    have h2x := gen_negClassical (.inl z) (.inr ()) (.inl x') (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun _ ↦ gen D₂ (.inl z) ◃⁻¹ gen D₂ (.inl x))
      (fun _ ↦ gen D₁ (.inl y') ◃ gen D₁ (.inl x))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [D₂]
        · simpa [D₂] using h2y
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2x, h2n, h2y, act_invAct_distrib])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [D₁] using h1y
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_negClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h1x, h1m, h1y, act_invAct_distrib])
      (fun φ hφ u ↦ by cases u; rw [φ.map_invAct, hφ, hφ, h1m])
      (fun ψ hψ u ↦ by cases u; rw [ψ.map_act, hψ, hψ, h2n])⟩
  | @omega5aNeg B x y u v rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Unit, [.negStuck (.inl x) (.inl y) (.inr ()) (.inl v),
      .posClassical (.inl v) (.inr ()) (.inl u)] ++ rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, [.posClassical (.inl x) (.inl y) (.inr ()),
      .negStuck (.inr ()) (.inl x) (.inl v) (.inl u)] ++ rest.map (StuckCrossing.map Sum.inl)⟩
    have h1s := gen_negStuck (.inl x) (.inl y) (.inr ()) (.inl v) (D := D₁) (by simp [D₁])
    have h1u := gen_posClassical (.inl v) (.inr ()) (.inl u) (D := D₁) (by simp [D₁])
    have h2n := gen_posClassical (.inl x) (.inl y) (.inr ()) (D := D₂) (by simp [D₂])
    have h2s := gen_negStuck (.inr ()) (.inl x) (.inl v) (.inl u) (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun _ ↦ Stuquandle.R₃ (gen D₂ (.inl x)) (gen D₂ (.inl y)))
      (fun _ ↦ gen D₁ (.inl x) ◃ gen D₁ (.inl y))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp only [StuckCrossing.satisfies_negStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨rfl, by rw [h2s.1, h2n, Stuquandle.stu_ax₇]⟩
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2s.2, h2s.1, h2n, ← Stuquandle.stu_ax₇, Stuquandle.stu_ax₆])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_negStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨by rw [h1s.2, Stuquandle.stu_ax₇],
            by rw [h1u, h1s.1, h1s.2, Stuquandle.stu_ax₆]⟩)
      (fun φ hφ w ↦ by cases w; rw [φ.map_R₃, hφ, hφ, h1s.1])
      (fun ψ hψ w ↦ by cases w; rw [ψ.map_act, hψ, hψ, h2n])⟩
  | @omega5aPos B x y u v rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Unit, [.posStuck (.inl y) (.inl x) (.inr ()) (.inl v),
      .posClassical (.inl v) (.inr ()) (.inl u)] ++ rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, [.posClassical (.inl x) (.inl y) (.inr ()),
      .posStuck (.inl x) (.inr ()) (.inl v) (.inl u)] ++ rest.map (StuckCrossing.map Sum.inl)⟩
    have h1s := gen_posStuck (.inl y) (.inl x) (.inr ()) (.inl v) (D := D₁) (by simp [D₁])
    have h1u := gen_posClassical (.inl v) (.inr ()) (.inl u) (D := D₁) (by simp [D₁])
    have h2n := gen_posClassical (.inl x) (.inl y) (.inr ()) (D := D₂) (by simp [D₂])
    have h2s := gen_posStuck (.inl x) (.inr ()) (.inl v) (.inl u) (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun _ ↦ Singquandle.R₁ (gen D₂ (.inl y)) (gen D₂ (.inl x)))
      (fun _ ↦ gen D₁ (.inl x) ◃ gen D₁ (.inl y))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp only [StuckCrossing.satisfies_posStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨rfl, by rw [h2s.1, h2n, Singquandle.sing_ax₄]⟩
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2s.2, h2s.1, h2n, ← Singquandle.sing_ax₄, Singquandle.sing_ax₅])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_posStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨by rw [h1s.2, Singquandle.sing_ax₄],
            by rw [h1u, h1s.1, h1s.2, Singquandle.sing_ax₅]⟩)
      (fun φ hφ w ↦ by cases w; rw [φ.map_R₁, hφ, hφ, h1s.1])
      (fun ψ hψ w ↦ by cases w; rw [ψ.map_act, hψ, hψ, h2n])⟩
  | @omega4aNeg B x y z u v rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Fin 2, [.negClassical (.inl x) (.inl y) (.inr 0),
      .negStuck (.inl z) (.inr 0) (.inr 1) (.inl u), .posClassical (.inl x) (.inr 1) (.inl v)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Fin 2, [.posClassical (.inl x) (.inl z) (.inr 0),
      .negStuck (.inr 0) (.inl y) (.inl v) (.inr 1), .negClassical (.inl x) (.inr 1) (.inl u)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    have h1m0 := gen_negClassical (.inl x) (.inl y) (.inr 0) (D := D₁) (by simp [D₁])
    have h1s := gen_negStuck (.inl z) (.inr 0) (.inr 1) (.inl u) (D := D₁) (by simp [D₁])
    have h1v := gen_posClassical (.inl x) (.inr 1) (.inl v) (D := D₁) (by simp [D₁])
    have h2n0 := gen_posClassical (.inl x) (.inl z) (.inr 0) (D := D₂) (by simp [D₂])
    have h2s := gen_negStuck (.inr 0) (.inl y) (.inl v) (.inr 1) (D := D₂) (by simp [D₂])
    have h2u := gen_negClassical (.inl x) (.inr 1) (.inl u) (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun
        | ⟨0, _⟩ => gen D₂ (.inl x) ◃⁻¹ gen D₂ (.inl y)
        | ⟨1, _⟩ => Stuquandle.R₃ (gen D₂ (.inl z)) (gen D₂ (.inl x) ◃⁻¹ gen D₂ (.inl y)))
      (fun
        | ⟨0, _⟩ => gen D₁ (.inl x) ◃ gen D₁ (.inl z)
        | ⟨1, _⟩ => Stuquandle.R₄ (gen D₁ (.inl x) ◃ gen D₁ (.inl z)) (gen D₁ (.inl y)))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [D₂]
        · simp only [StuckCrossing.satisfies_negStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨rfl, by rw [h2u, h2s.2, h2n0, Stuquandle.stu_ax₉]⟩
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2s.1, h2n0, Stuquandle.stu_ax₈])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_negStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨by rw [h1v, h1s.1, h1m0, Stuquandle.stu_ax₈], rfl⟩
        · simp only [StuckCrossing.satisfies_negClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h1s.2, h1m0, Stuquandle.stu_ax₉])
      (fun φ hφ i ↦ by
        fin_cases i
        · dsimp only; rw [φ.map_invAct, hφ, hφ]; exact h1m0.symm
        · dsimp only; rw [φ.map_R₃, φ.map_invAct, hφ, hφ, hφ, ← h1m0]; exact h1s.1.symm)
      (fun ψ hψ i ↦ by
        fin_cases i
        · dsimp only; rw [ψ.map_act, hψ, hψ]; exact h2n0.symm
        · dsimp only; rw [ψ.map_R₄, ψ.map_act, hψ, hψ, hψ, ← h2n0]; exact h2s.2.symm)⟩
  | @omega4aPos B x y z u v rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Fin 2, [.negClassical (.inl y) (.inl x) (.inr 0),
      .posStuck (.inr 0) (.inl z) (.inr 1) (.inl u), .posClassical (.inl y) (.inr 1) (.inl v)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Fin 2, [.posClassical (.inl y) (.inl z) (.inr 0),
      .posStuck (.inl x) (.inr 0) (.inl v) (.inr 1), .negClassical (.inl y) (.inr 1) (.inl u)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    have h1m0 := gen_negClassical (.inl y) (.inl x) (.inr 0) (D := D₁) (by simp [D₁])
    have h1s := gen_posStuck (.inr 0) (.inl z) (.inr 1) (.inl u) (D := D₁) (by simp [D₁])
    have h1v := gen_posClassical (.inl y) (.inr 1) (.inl v) (D := D₁) (by simp [D₁])
    have h2n0 := gen_posClassical (.inl y) (.inl z) (.inr 0) (D := D₂) (by simp [D₂])
    have h2s := gen_posStuck (.inl x) (.inr 0) (.inl v) (.inr 1) (D := D₂) (by simp [D₂])
    have h2u := gen_negClassical (.inl y) (.inr 1) (.inl u) (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun
        | ⟨0, _⟩ => gen D₂ (.inl y) ◃⁻¹ gen D₂ (.inl x)
        | ⟨1, _⟩ => Singquandle.R₁ (gen D₂ (.inl y) ◃⁻¹ gen D₂ (.inl x)) (gen D₂ (.inl z)))
      (fun
        | ⟨0, _⟩ => gen D₁ (.inl y) ◃ gen D₁ (.inl z)
        | ⟨1, _⟩ => Singquandle.R₂ (gen D₁ (.inl x)) (gen D₁ (.inl y) ◃ gen D₁ (.inl z)))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [D₂]
        · simp only [StuckCrossing.satisfies_posStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨rfl, by rw [h2u, h2s.2, h2n0, Singquandle.sing_ax₂]⟩
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2s.1, h2n0, Singquandle.sing_ax₁])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_posStuck, Sum.elim_inl, Sum.elim_inr]
          exact ⟨by rw [h1v, h1s.1, h1m0, Singquandle.sing_ax₁], rfl⟩
        · simp only [StuckCrossing.satisfies_negClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h1s.2, h1m0, Singquandle.sing_ax₂])
      (fun φ hφ i ↦ by
        fin_cases i
        · dsimp only; rw [φ.map_invAct, hφ, hφ]; exact h1m0.symm
        · dsimp only; rw [φ.map_R₁, φ.map_invAct, hφ, hφ, hφ, ← h1m0]; exact h1s.1.symm)
      (fun ψ hψ i ↦ by
        fin_cases i
        · dsimp only; rw [ψ.map_act, hψ, hψ]; exact h2n0.symm
        · dsimp only; rw [ψ.map_R₂, ψ.map_act, hψ, hψ, hψ, ← h2n0]; exact h2s.2.symm)⟩
  | @omega4eNeg B x y z u v w rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Unit, [.negStuck (.inl y) (.inl z) (.inl u) (.inl v),
      .negClassical (.inl u) (.inl x) (.inr ()), .posClassical (.inl z) (.inr ()) (.inl w)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, [.negStuck (.inl y) (.inl z) (.inl u) (.inl v),
      .posClassical (.inl v) (.inl x) (.inr ()), .negClassical (.inl y) (.inr ()) (.inl w)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    have h1s := gen_negStuck (.inl y) (.inl z) (.inl u) (.inl v) (D := D₁) (by simp [D₁])
    have h1m := gen_negClassical (.inl u) (.inl x) (.inr ()) (D := D₁) (by simp [D₁])
    have h1w := gen_posClassical (.inl z) (.inr ()) (.inl w) (D := D₁) (by simp [D₁])
    have h2s := gen_negStuck (.inl y) (.inl z) (.inl u) (.inl v) (D := D₂) (by simp [D₂])
    have h2n := gen_posClassical (.inl v) (.inl x) (.inr ()) (D := D₂) (by simp [D₂])
    have h2w := gen_negClassical (.inl y) (.inr ()) (.inl w) (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun _ ↦ gen D₂ (.inl u) ◃⁻¹ gen D₂ (.inl x))
      (fun _ ↦ gen D₁ (.inl v) ◃ gen D₁ (.inl x))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [D₂] using h2s
        · simp [D₂]
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2w, h2n, h2s.1, h2s.2, Stuquandle.stu_ax₁₀])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [D₁] using h1s
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_negClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h1w, h1m, h1s.1, h1s.2, Stuquandle.stu_ax₁₀])
      (fun φ hφ r ↦ by cases r; rw [φ.map_invAct, hφ, hφ, h1m])
      (fun ψ hψ r ↦ by cases r; rw [ψ.map_act, hψ, hψ, h2n])⟩
  | @omega4ePos B x y z u v w rest =>
    let D₁ : StuckLinkDiagram := ⟨B ⊕ Unit, [.posStuck (.inl x) (.inl z) (.inl u) (.inl v),
      .negClassical (.inl u) (.inl y) (.inr ()), .posClassical (.inl x) (.inr ()) (.inl w)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    let D₂ : StuckLinkDiagram := ⟨B ⊕ Unit, [.posStuck (.inl x) (.inl z) (.inl u) (.inl v),
      .posClassical (.inl v) (.inl y) (.inr ()), .negClassical (.inl z) (.inr ()) (.inl w)] ++
      rest.map (StuckCrossing.map Sum.inl)⟩
    have h1s := gen_posStuck (.inl x) (.inl z) (.inl u) (.inl v) (D := D₁) (by simp [D₁])
    have h1m := gen_negClassical (.inl u) (.inl y) (.inr ()) (D := D₁) (by simp [D₁])
    have h1w := gen_posClassical (.inl x) (.inr ()) (.inl w) (D := D₁) (by simp [D₁])
    have h2s := gen_posStuck (.inl x) (.inl z) (.inl u) (.inl v) (D := D₂) (by simp [D₂])
    have h2n := gen_posClassical (.inl v) (.inl y) (.inr ()) (D := D₂) (by simp [D₂])
    have h2w := gen_negClassical (.inl z) (.inr ()) (.inl w) (D := D₂) (by simp [D₂])
    refine ⟨equivOfLocalMove
      (fun _ ↦ gen D₂ (.inl u) ◃⁻¹ gen D₂ (.inl y))
      (fun _ ↦ gen D₁ (.inl v) ◃ gen D₁ (.inl y))
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [D₂] using h2s
        · simp [D₂]
        · simp only [StuckCrossing.satisfies_posClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h2w, h2n, h2s.1, h2s.2, Singquandle.sing_ax₃])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simpa [D₁] using h1s
        · simp [D₁]
        · simp only [StuckCrossing.satisfies_negClassical, Sum.elim_inl, Sum.elim_inr]
          rw [h1w, h1m, h1s.1, h1s.2, Singquandle.sing_ax₃])
      (fun φ hφ r ↦ by cases r; rw [φ.map_invAct, hφ, hφ, h1m])
      (fun ψ hψ r ↦ by cases r; rw [ψ.map_act, hψ, hψ, h2n])⟩

end StuckReidemeisterStep

namespace StuckLinkEquiv

/-- Reflexivity of `StuckLinkEquiv`. -/
theorem refl (D : StuckLinkDiagram) : StuckLinkEquiv D D :=
  Relation.EqvGen.refl D

/-- Symmetry of `StuckLinkEquiv`. -/
theorem symm {D₁ D₂ : StuckLinkDiagram} (h : StuckLinkEquiv D₁ D₂) : StuckLinkEquiv D₂ D₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `StuckLinkEquiv`. -/
theorem trans {D₁ D₂ D₃ : StuckLinkDiagram} (h₁ : StuckLinkEquiv D₁ D₂)
    (h₂ : StuckLinkEquiv D₂ D₃) : StuckLinkEquiv D₁ D₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Equivalent stuck link diagrams have isomorphic fundamental stuquandles. -/
theorem fundamentalStuquandleEquiv {D₁ D₂ : StuckLinkDiagram} (h : StuckLinkEquiv D₁ D₂) :
    Nonempty (StuquandleEquiv (FundamentalStuquandle D₁) (FundamentalStuquandle D₂)) := by
  induction h with
  | rel _ _ hstep => exact hstep.fundamentalStuquandleEquiv
  | refl D => exact ⟨StuquandleEquiv.refl (FundamentalStuquandle D)⟩
  | symm _ _ _ ih => obtain ⟨e⟩ := ih; exact ⟨e.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂; exact ⟨e₁.trans e₂⟩

/-- Equivalent stuck link diagrams have bijective sets of `X`-colorings for every oriented
stuquandle `X`. -/
theorem coloringEquiv {D₁ D₂ : StuckLinkDiagram} (h : StuckLinkEquiv D₁ D₂)
    (X : Type*) [Stuquandle X] :
    Nonempty (D₁.Coloring X ≃ D₂.Coloring X) := by
  obtain ⟨e⟩ := h.fundamentalStuquandleEquiv
  refine ⟨(FundamentalStuquandle.homEquivColoring D₁ X).symm.trans ?_⟩
  refine Equiv.trans ?_ (FundamentalStuquandle.homEquivColoring D₂ X)
  exact
    { toFun := fun φ ↦ φ.comp e.symm.toStuquandleHom
      invFun := fun ψ ↦ ψ.comp e.toStuquandleHom
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext y; simp }

/-- Invariance of the stuquandle counting invariant `Col_X(D)` under oriented stuck Reidemeister
equivalence (Section 4). -/
theorem countingInvariant_eq {D₁ D₂ : StuckLinkDiagram} (h : StuckLinkEquiv D₁ D₂)
    (X : Type*) [Stuquandle X] [Fintype (D₁.Coloring X)] [Fintype (D₂.Coloring X)] :
    D₁.countingInvariant X = D₂.countingInvariant X := by
  rw [StuckLinkDiagram.countingInvariant_def, StuckLinkDiagram.countingInvariant_def]
  obtain ⟨e⟩ := h.coloringEquiv X
  exact Fintype.card_congr e

/-- Invariance of the substuquandle polynomial multiset invariant `Φ_{Sstqp}(D, T)` under oriented
stuck Reidemeister equivalence (Section 6, Definition 6.6). -/
theorem substuquandlePolyMultiset_eq {D₁ D₂ : StuckLinkDiagram} (h : StuckLinkEquiv D₁ D₂)
    (T : Type*) [Stuquandle T] [Fintype T]
    [Fintype (StuquandleHom (FundamentalStuquandle D₁) T)]
    [Fintype (StuquandleHom (FundamentalStuquandle D₂) T)] :
    substuquandlePolyMultiset (FundamentalStuquandle D₁) T =
      substuquandlePolyMultiset (FundamentalStuquandle D₂) T := by
  obtain ⟨e⟩ := h.fundamentalStuquandleEquiv
  exact substuquandlePolyMultiset_eq_of_equiv e

/-- Invariance of the substuquandle polynomial invariant `ϕ_{Sstqp}(D, T)` under oriented stuck
Reidemeister equivalence (Section 6, Definition 6.6). -/
theorem substuquandlePolyForm_eq {D₁ D₂ : StuckLinkDiagram} (h : StuckLinkEquiv D₁ D₂)
    (T : Type*) [Stuquandle T] [Fintype T]
    [Fintype (StuquandleHom (FundamentalStuquandle D₁) T)]
    [Fintype (StuquandleHom (FundamentalStuquandle D₂) T)] :
    substuquandlePolyForm (FundamentalStuquandle D₁) T =
      substuquandlePolyForm (FundamentalStuquandle D₂) T := by
  obtain ⟨e⟩ := h.fundamentalStuquandleEquiv
  exact substuquandlePolyForm_eq_of_equiv e

end StuckLinkEquiv

/-! ### Section 3: RNA Arc Diagrams, Self-Closure, and Transformation `T` -/

/-- An oriented RNA arc diagram with gray stripes (Section 3, Figures 5–8):
`numStrands` oriented strands, where strand `s` carries `strandSites s` bond attachment sites in
order along its orientation, together with a finite list of gray stripes connecting antiparallel
pairs `(overSite, underSite)` of attachment sites. -/
structure RNAArcDiagram where
  /-- Number of oriented RNA strands in the arc diagram. -/
  numStrands : ℕ
  /-- Number of gray-stripe attachment sites along each strand `s`. -/
  strandSites : Fin numStrands → ℕ
  /-- List of gray stripes, each pairing an over-site (receiving the thick bar under `T`) with
  an antiparallel under-site. -/
  stripes : List ((Σ s : Fin numStrands, Fin (strandSites s)) ×
    (Σ s : Fin numStrands, Fin (strandSites s)))

namespace RNAArcDiagram

/-- Closed-strand segment index on `D` after self-closure (connecting each strand's outgoing end
back to its incoming end; an unbonded strand with `0` sites still contributes `1` closed loop). -/
abbrev StrandSegment (D : RNAArcDiagram) : Type :=
  Σ s : Fin D.numStrands, Fin (max (D.strandSites s) 1)

/-- The outgoing strand segment immediately following attachment site `v` after self-closure. -/
def outSegment (D : RNAArcDiagram) (v : Σ s : Fin D.numStrands, Fin (D.strandSites s)) :
    D.StrandSegment :=
  ⟨v.1, ⟨v.2.1, lt_of_lt_of_le v.2.2 (le_max_left _ _)⟩⟩

/-- Definitional formula for `RNAArcDiagram.outSegment`. -/
theorem outSegment_def (D : RNAArcDiagram) (v : Σ s : Fin D.numStrands, Fin (D.strandSites s)) :
    D.outSegment v = ⟨v.1, ⟨v.2.1, lt_of_lt_of_le v.2.2 (le_max_left _ _)⟩⟩ := by rfl

/-- The incoming strand segment immediately preceding attachment site `v` after self-closure
(wrapping site `0` back to the last site `strandSites s - 1` via self-closure). -/
def inSegment (D : RNAArcDiagram) (v : Σ s : Fin D.numStrands, Fin (D.strandSites s)) :
    D.StrandSegment :=
  ⟨v.1, ⟨if v.2.1 = 0 then D.strandSites v.1 - 1 else v.2.1 - 1, by
    have hpos : 0 < D.strandSites v.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) v.2.2
    split_ifs
    · exact lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le _ _) v.2.2) (le_max_left _ _)⟩⟩

/-- Definitional formula for `RNAArcDiagram.inSegment`. -/
theorem inSegment_def (D : RNAArcDiagram) (v : Σ s : Fin D.numStrands, Fin (D.strandSites s)) :
    D.inSegment v = ⟨v.1, ⟨if v.2.1 = 0 then D.strandSites v.1 - 1 else v.2.1 - 1, by
      have hpos : 0 < D.strandSites v.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) v.2.2
      split_ifs
      · exact lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (le_max_left _ _)
      · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le _ _) v.2.2) (le_max_left _ _)⟩⟩ := by
  rfl

/-- The pair of crossings produced by applying transformation `T` (Figure 6, top) to the `k`-th
gray stripe `(overSite, underSite)` using internal semiarc `Sum.inr k`. -/
def stripeCrossings (D : RNAArcDiagram) (k : Fin D.stripes.length) :
    List (StuckCrossing (D.StrandSegment ⊕ Fin D.stripes.length)) :=
  let pair := D.stripes.get k
  let tIn := Sum.inl (D.inSegment pair.1)
  let tOut := Sum.inl (D.outSegment pair.1)
  let bIn := Sum.inl (D.inSegment pair.2)
  let bOut := Sum.inl (D.outSegment pair.2)
  let mid := Sum.inr k
  [.posClassical tOut bIn mid, .negStuck mid tIn bOut tOut]

/-- Definitional formula for `RNAArcDiagram.stripeCrossings`. -/
theorem stripeCrossings_def (D : RNAArcDiagram) (k : Fin D.stripes.length) :
    D.stripeCrossings k =
      [.posClassical (Sum.inl (D.outSegment (D.stripes.get k).1))
         (Sum.inl (D.inSegment (D.stripes.get k).2)) (Sum.inr k),
       .negStuck (Sum.inr k) (Sum.inl (D.inSegment (D.stripes.get k).1))
         (Sum.inl (D.outSegment (D.stripes.get k).2))
         (Sum.inl (D.outSegment (D.stripes.get k).1))] := by rfl

/-- Convert an oriented RNA arc diagram into an oriented stuck link diagram via self-closure and
transformation `T` (Section 3, Figures 6 and 8). -/
@[expose] def toStuckLinkDiagram (D : RNAArcDiagram) : StuckLinkDiagram where
  Arc := D.StrandSegment ⊕ Fin D.stripes.length
  crossings := (List.finRange D.stripes.length).flatMap D.stripeCrossings

/-- Crossing list of `RNAArcDiagram.toStuckLinkDiagram`. -/
theorem toStuckLinkDiagram_crossings (D : RNAArcDiagram) :
    D.toStuckLinkDiagram.crossings = (List.finRange D.stripes.length).flatMap D.stripeCrossings :=
  by rfl

end RNAArcDiagram

/-- Example 3.1 (Figure 8a): two antiparallel RNA strands connected by a single gray stripe. -/
@[expose] def example3_1ArcDiagram : RNAArcDiagram where
  numStrands := 2
  strandSites := fun _ ↦ 1
  stripes := [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- The stuck link diagram obtained from `example3_1ArcDiagram` by self-closure and
transformation `T` (Figure 8b, identical to Figure 16c). -/
@[expose] def example3_1Diagram : StuckLinkDiagram :=
  example3_1ArcDiagram.toStuckLinkDiagram

/-- Explicit 3-arc presentation of Figure 8b / Figure 16c on `Fin 3` (`0 = a`, `1 = b`, `2 = c`),
with one positive classical crossing `a = c * b` and one negative stuck crossing
`c = R₃(a, b)`, `b = R₄(a, b)`. -/
@[expose] def example3_1CanonicalDiagram : StuckLinkDiagram where
  Arc := Fin 3
  crossings := [.posClassical 1 2 0, .negStuck 0 1 2 1]

/-- `example3_1Diagram` (obtained by applying self-closure and `T` to `example3_1ArcDiagram`) is
equivalent via arc relabeling to `example3_1CanonicalDiagram` (Figure 8b / Figure 16c). -/
theorem example3_1Diagram_equiv_canonical :
    StuckLinkEquiv example3_1Diagram example3_1CanonicalDiagram := by
  let e : example3_1Diagram.Arc ≃ Fin 3 :=
    { toFun := fun
        | .inl ⟨⟨0, _⟩, _⟩ => 1
        | .inl ⟨⟨1, _⟩, _⟩ => 2
        | .inr _ => 0
      invFun := fun
        | ⟨0, _⟩ => .inr ⟨0, by decide⟩
        | ⟨1, _⟩ => .inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
        | ⟨2, _⟩ => .inl ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
      left_inv := by
        rintro (⟨s, i⟩ | k)
        · fin_cases s <;> fin_cases i <;> rfl
        · fin_cases k; rfl
      right_inv := by
        intro x; fin_cases x <;> rfl }
  refine Relation.EqvGen.rel _ _ (.relabel e (List.Perm.of_eq ?_))
  change [.posClassical (1 : Fin 3) 2 0, .negStuck 0 1 2 1] =
    [StuckCrossing.map e (.posClassical _ _ _), StuckCrossing.map e (.negStuck _ _ _ _)]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
  · symm; exact StuckCrossing.map_posClassical e _ _ _
  · symm; exact StuckCrossing.map_negStuck e _ _ _ _

/-! ### Example 4.10: Fundamental Stuquandle of the Stuck Trefoil `2_1^{k-}` (Figure 10) -/

/-- Example 4.10 (Figure 10): the stuck trefoil diagram `2_1^{k-}` with four arcs `a, b, c, d`
indexed by `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = d`), two negative classical crossings
(`a = d \bar{*} b`, `c = b \bar{*} a`), and one negative stuck crossing
(`b = R₃(a, c)`, `d = R₄(a, c)`). -/
@[expose] def stuckTrefoilDiagram : StuckLinkDiagram where
  Arc := Fin 4
  crossings := [.negClassical 1 3 0, .negClassical 0 1 2, .negStuck 0 2 1 3]

/-- Explicit characterization of colorings of the stuck trefoil `2_1^{k-}` (Example 4.10):
`a = d \bar{*} b`, `b = R₃(a, c)`, `c = b \bar{*} a`, `d = R₄(a, c)`. -/
theorem stuckTrefoil_isColoring_iff {X : Type*} [Stuquandle X] (col : Fin 4 → X) :
    stuckTrefoilDiagram.IsColoring col ↔
      col 0 = col 1 ◃⁻¹ col 3 ∧
      col 2 = col 0 ◃⁻¹ col 1 ∧
      col 1 = Stuquandle.R₃ (col 0) (col 2) ∧
      col 3 = Stuquandle.R₄ (col 0) (col 2) := by
  have h := StuckLinkDiagram.isColoring_iff stuckTrefoilDiagram col
  change stuckTrefoilDiagram.IsColoring col ↔
    ∀ c ∈ ([.negClassical 1 3 0, .negClassical 0 1 2, .negStuck 0 2 1 3] :
      List (StuckCrossing (Fin 4))), c.Satisfies col at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    StuckCrossing.satisfies_negClassical, StuckCrossing.satisfies_negStuck] at h
  exact h

/-- The four presentation relations in `FundamentalStuquandle stuckTrefoilDiagram` match
Example 4.10 verbatim: `a = d \bar{*} b`, `b = R₃(a, c)`, `c = b \bar{*} a`, `d = R₄(a, c)`. -/
theorem stuckTrefoil_fundamental_relations :
    let a := FundamentalStuquandle.gen stuckTrefoilDiagram (0 : Fin 4)
    let b := FundamentalStuquandle.gen stuckTrefoilDiagram (1 : Fin 4)
    let c := FundamentalStuquandle.gen stuckTrefoilDiagram (2 : Fin 4)
    let d := FundamentalStuquandle.gen stuckTrefoilDiagram (3 : Fin 4)
    a = b ◃⁻¹ d ∧ b = Stuquandle.R₃ a c ∧ c = a ◃⁻¹ b ∧ d = Stuquandle.R₄ a c := by
  have h := (stuckTrefoil_isColoring_iff _).1
    (FundamentalStuquandle.gen_isColoring stuckTrefoilDiagram)
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

end Papers.arxiv_2408_07695

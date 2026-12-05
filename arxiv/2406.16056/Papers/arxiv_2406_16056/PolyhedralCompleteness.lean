module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Laura Bussi, Vincenzo
   Ciancia, David Fernández-Duque, David Gabelaia, "Logics of polyhedral reachability",
   arXiv:2406.16056, https://arxiv.org/abs/2406.16056. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16056.Nerve
public import Papers.arxiv_2406_16056.CanonicalFiltration
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Cut Models and Polyhedral Completeness of `PLR`

This module formalizes Section 7 of *Logics of polyhedral reachability* (`arXiv:2406.16056`):
the cut-model construction `cut(ℳ)` turning a preorder Alexandroff model into a poset model
(`main.tex:821-827`), the Grzegorczyk-adequate closure `grzAdequateClosure` (`Σ̂`), a compiling
counterexample `cutModel_literal_sigma1_counterexample` showing that the literal `Σ₁` of
`main.tex:817` (under the paper's primitive `□`-grammar) omits `□ (φ → □ φ)` and fails
`lem:cutmodel` on `□ p`, Lemma `lem:diamGrz` (`main.tex:857-863`), the companion box-witness
lemma `lem_boxGrz`, Lemma `lem:path` (`main.tex:865-876`), Lemma `lem:cutmodel`
(`main.tex:880-912`), Proposition `propGrz` (`main.tex:918-924`), the Main Theorem on polyhedral
completeness of `PLR` (`main.tex:930-942`), and concrete polyhedral examples including the closed
triangle of `main.tex:420-425`.

## Main definitions

- `CutWorld` and `cutModel`: the posetification `cut(ℳ) = (W, = ∨ ≺, ⟦·⟧)` (`main.tex:821-825`).
- `grzAdequateClosure`: the finite Grzegorczyk-adequate closure `Σ̂` repairing `main.tex:817`.
- `literalGrzClosure`: the literal closure from `main.tex:817`, used for the counterexample.
- `triangleComplex`: the 2-simplex polyhedron example from `main.tex:420-425`.

## Main results

- `cutModel_literal_sigma1_counterexample`: counterexample to `lem:cutmodel` under literal `Σ₁`.
- `lem_diamGrz`: Lemma `lem:diamGrz` (`main.tex:857-859`).
- `lem_path`: Lemma `lem:path` (`main.tex:865-867`).
- `lem_cutmodel`: Lemma `lem:cutmodel` (`main.tex:880-883`).
- `plr_complete_finitePoset`: Proposition `propGrz` (`main.tex:918-920`).
- `plr_complete_tfae`: Main Theorem (`main.tex:930-942`), soundness and completeness of `PLR` for
  finite posets and polyhedral models.
- `triangle_faceMap_examples` and `polyhedral_reachability_witness`: concrete non-vacuity and
  example verifications.
-/

public section

namespace Papers.arxiv_2406_16056

open Set

/-! ### The Cut Model `cut(ℳ)` (`main.tex:821-827`) -/

section CutModel

/-- Type synonym of `W` equipped with the cut partial order `x ≼^{cut} y ↔ x = y ∨ x ≺ y`
(`main.tex:822`). -/
@[ext]
structure CutWorld (W : Type*) where
  /-- Underlying point in the preorder `W`. -/
  val : W

namespace CutWorld

variable {W : Type*}

instance [Preorder W] : PartialOrder (CutWorld W) where
  le x y := x.val = y.val ∨ x.val < y.val
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1 ▸ h2)
    · rcases h2 with h2 | h2
      · exact Or.inr (h2 ▸ h1)
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm _ _ h1 h2 := by
    rcases h1 with h1 | h1
    · exact CutWorld.ext h1
    · rcases h2 with h2 | h2
      · exact CutWorld.ext h2.symm
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)

theorem le_iff [Preorder W] {x y : CutWorld W} :
    x ≤ y ↔ x.val = y.val ∨ x.val < y.val := by rfl

theorem le_val_of_le [Preorder W] {x y : CutWorld W} (h : x ≤ y) : x.val ≤ y.val := by
  rcases le_iff.1 h with h | h
  · exact h ▸ le_rfl
  · exact le_of_lt h

theorem lt_of_val_lt [Preorder W] {x y : CutWorld W} (h : x.val < y.val) : x < y := by
  rw [lt_iff_le_not_ge]
  refine ⟨le_iff.2 (Or.inr h), fun hle => ?_⟩
  rcases le_iff.1 hle with heq | hlt
  · exact lt_irrefl _ (heq ▸ h)
  · exact lt_irrefl _ (lt_trans h hlt)

instance [Finite W] : Finite (CutWorld W) :=
  Finite.of_equiv W ⟨CutWorld.mk, CutWorld.val, fun _ => rfl, fun _ => rfl⟩

/-- Every reachability chain in `CutWorld W` projects to a reachability chain in `W`. -/
theorem preorderReachRel_val [Preorder W] {S : Set (CutWorld W)} {x y : CutWorld W}
    (h : PreorderReachRel S x y) : PreorderReachRel (CutWorld.val '' S) x.val y.val := by
  induction h with
  | base hu h1 h2 =>
    exact .base ⟨_, hu, rfl⟩ (le_val_of_le h1) (le_val_of_le h2)
  | trans hu _ _ ih₁ ih₂ =>
    exact .trans ⟨_, hu, rfl⟩ ih₁ ih₂

end CutWorld

/-- The **cut model** `cut(ℳ) = (W, ≼^{cut}, ⟦·⟧)` (`main.tex:821-825`). -/
def cutModel {W : Type*} [Preorder W] {α : Type*} (M : AlexandroffModel W α) :
    AlexandroffModel (CutWorld W) α where
  val p := CutWorld.val ⁻¹' M.val p

theorem mem_cutModel_val_iff {W : Type*} [Preorder W] {α : Type*}
    (M : AlexandroffModel W α) (x : CutWorld W) (p : α) :
    x ∈ (cutModel M).val p ↔ x.val ∈ M.val p := by rfl

end CutModel

/-! ### Repaired Grzegorczyk Closure `Σ̂` and Counterexample to Literal `Σ₁` (`main.tex:817`) -/

section GrzClosure

variable {α : Type*}

/-- Repaired Grzegorczyk-adequate closure `Σ̂` of a set of formulas `Δ`: closes `Δ` under
`□ (φ → □ φ)` for `□ φ ∈ Δ`, `◇ (¬ φ ∧ ◇ φ)` for `◇ φ ∈ Δ`, and both `◇ (φ ∧ ¬ ψ)` and
`◇ (¬ (φ ∧ ¬ ψ) ∧ ◇ (φ ∧ ¬ ψ))` for `γ(φ, ψ) ∈ Δ`, then takes `smallestAdequate`. -/
def grzAdequateClosure (Δ : Set (Formula α)) : Set (Formula α) :=
  smallestAdequate (Δ ∪
    {θ | ∃ φ : Formula α, φ.box ∈ Δ ∧ θ = (φ.imp φ.box).box} ∪
    {θ | ∃ φ : Formula α, φ.diamond ∈ Δ ∧ θ = (φ.neg.and φ.diamond).diamond} ∪
    {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ Δ ∧
      (θ = (φ.and ψ.neg).diamond ∨
       θ = ((φ.and ψ.neg).neg.and (φ.and ψ.neg).diamond).diamond)})

theorem subset_grzAdequateClosure (Δ : Set (Formula α)) : Δ ⊆ grzAdequateClosure Δ :=
  fun _ h => subset_smallestAdequate _ (Or.inl (Or.inl (Or.inl h)))

theorem isAdequate_grzAdequateClosure (Δ : Set (Formula α)) :
    IsAdequate (grzAdequateClosure Δ) :=
  isAdequate_smallestAdequate _

theorem box_imp_box_mem_grzAdequateClosure {Δ : Set (Formula α)} {φ : Formula α}
    (h : φ.box ∈ Δ) : (φ.imp φ.box).box ∈ grzAdequateClosure Δ :=
  subset_smallestAdequate _ (Or.inl (Or.inl (Or.inr ⟨φ, h, rfl⟩)))

theorem diam_grz_mem_grzAdequateClosure {Δ : Set (Formula α)} {φ : Formula α}
    (h : φ.diamond ∈ Δ) : (φ.neg.and φ.diamond).diamond ∈ grzAdequateClosure Δ :=
  subset_smallestAdequate _ (Or.inl (Or.inr ⟨φ, h, rfl⟩))

theorem reach_and_neg_diam_mem_grzAdequateClosure {Δ : Set (Formula α)} {φ ψ : Formula α}
    (h : φ.reach ψ ∈ Δ) : (φ.and ψ.neg).diamond ∈ grzAdequateClosure Δ :=
  subset_smallestAdequate _ (Or.inr ⟨φ, ψ, h, Or.inl rfl⟩)

theorem reach_and_neg_diam_grz_mem_grzAdequateClosure {Δ : Set (Formula α)} {φ ψ : Formula α}
    (h : φ.reach ψ ∈ Δ) :
    ((φ.and ψ.neg).neg.and (φ.and ψ.neg).diamond).diamond ∈ grzAdequateClosure Δ :=
  subset_smallestAdequate _ (Or.inr ⟨φ, ψ, h, Or.inr rfl⟩)

theorem grzAdequateClosure_finite {Δ : Set (Formula α)} (hΔ : Δ.Finite) :
    (grzAdequateClosure Δ).Finite := by
  let fBox : Formula α → Formula α := fun θ =>
    match θ with
    | .box φ => (φ.imp φ.box).box
    | _ => θ
  let fDiam : Formula α → Formula α := fun θ =>
    match θ with
    | .neg (.box (.neg φ)) => (φ.neg.and φ.diamond).diamond
    | _ => θ
  let fR₁ : Formula α → Formula α := fun θ =>
    match θ with
    | .reach φ ψ => (φ.and ψ.neg).diamond
    | _ => θ
  let fR₂ : Formula α → Formula α := fun θ =>
    match θ with
    | .reach φ ψ => ((φ.and ψ.neg).neg.and (φ.and ψ.neg).diamond).diamond
    | _ => θ
  refine smallestAdequate_finite (((hΔ.union ?_).union ?_).union ?_)
  · refine (hΔ.image fBox).subset ?_
    rintro θ ⟨φ, hφ, rfl⟩
    exact ⟨φ.box, hφ, rfl⟩
  · refine (hΔ.image fDiam).subset ?_
    rintro θ ⟨φ, hφ, rfl⟩
    exact ⟨φ.diamond, hφ, rfl⟩
  · refine ((hΔ.image fR₁).union (hΔ.image fR₂)).subset ?_
    rintro θ ⟨φ, ψ, hmem, rfl | rfl⟩
    · exact Or.inl ⟨φ.reach ψ, hmem, rfl⟩
    · exact Or.inr ⟨φ.reach ψ, hmem, rfl⟩

/-- The literal closure `Σ̂` defined from `Σ₁` in `main.tex:817` under the paper's primitive
`□`-grammar (`◇ φ := ¬ □ ¬ φ`), which omits `□ (φ → □ φ)` for `□ φ ∈ Σ`. -/
def literalGrzClosure (Δ : Set (Formula α)) : Set (Formula α) :=
  smallestAdequate (Δ ∪
    {θ | ∃ φ : Formula α, φ.diamond ∈ Δ ∧ θ = (φ.neg.and φ.diamond).diamond} ∪
    {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ Δ ∧ θ = (φ.and ψ.neg).diamond})

/-- Every world `w` in a finite poset model determines a maximal `PLR`-consistent theory
`Th(ℳ, w) = {φ | ℳ, w ⊨ φ}`. -/
def theoryOfFinitePoset {W : Type*} [PartialOrder W] [Finite W]
    (M : AlexandroffModel W α) (w : W) : Theory .PLR α where
  carrier := {φ | M.Sat w φ}
  consistent := by
    rw [consistent_iff]
    intro l hl hsub hprov
    have hneg : M.Sat w (Formula.conjList (l.head hl) l).neg :=
      (M.valid_iff _).1 (plr_sound hprov M) w
    have hpos : M.Sat w (Formula.conjList (l.head hl) l) := by
      have haux : ∀ (m : List (Formula α)) (d : Formula α), m ≠ [] →
          (∀ ψ ∈ m, M.Sat w ψ) → M.Sat w (Formula.conjList d m) := by
        intro m
        induction m with
        | nil => intro _ h _; exact absurd rfl h
        | cons ψ rest ih =>
          intro d _ hmem
          rcases rest with _ | ⟨χ, rest'⟩
          · rw [Formula.conjList_singleton]
            exact hmem ψ (by simp)
          · rw [Formula.conjList_cons_cons, M.sat_and]
            exact ⟨hmem ψ (by simp),
              ih d (List.cons_ne_nil _ _) (fun θ hθ => hmem θ (List.mem_cons_of_mem _ hθ))⟩
      exact haux l (l.head hl) hl hsub
    exact (M.sat_neg w _).1 hneg hpos
  maximal := by
    intro Γ hΓ hsub
    ext φ
    constructor
    · intro hφΓ
      by_contra hnot
      have hneg : φ.neg ∈ Γ := hsub ((M.sat_neg w φ).2 hnot)
      have hbot : Provable .PLR (Formula.conjList φ [φ, φ.neg]).neg :=
        .taut_of_eval fun v hn ha => by
          simp only [Formula.conjList_cons_cons, Formula.conjList_singleton, hn, ha]
          cases v φ <;> rfl
      exact (consistent_iff.1 hΓ) [φ, φ.neg] (List.cons_ne_nil _ _)
        (by intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
            rcases hψ with rfl | rfl <;> assumption) hbot
    · exact fun h => hsub h

/-- **Counterexample to Lemma `lem:cutmodel` under the literal `Σ₁` of `main.tex:817`**:
for `φ = □ p` and `Σ = smallestAdequate {□ p}`, the literal closure `literalGrzClosure Σ` adds no
new box formulas (as `Σ` contains neither `◇ ψ` nor `γ(ψ, χ)`), so cutting the cluster of the
`PLR`-theory `Th(0)` of the 2-point poset `(0 < 1, ⟦p⟧ = {0})` makes `□ p` true in the cut model
while it is false in the filtrated model. -/
theorem cutModel_literal_sigma1_counterexample :
    let p : Formula Unit := .atom ()
    let φ : Formula Unit := p.box
    let Δ : Set (Formula Unit) := smallestAdequate {φ}
    let Δhat : Set (Formula Unit) := literalGrzClosure Δ
    IsAdequate Δ ∧ Δ.Finite ∧ φ ∈ Δ ∧
    ∃ T : Theory .PLR Unit,
      ¬ ((filtratedModel .PLR Δhat).Sat (.mk T) φ ↔
         (cutModel (filtratedModel .PLR Δhat)).Sat (CutWorld.mk (.mk T)) φ) := by
  let p : Formula Unit := .atom ()
  let φ : Formula Unit := p.box
  let Δ : Set (Formula Unit) := smallestAdequate {φ}
  let Δhat : Set (Formula Unit) := literalGrzClosure Δ
  have hΔ : IsAdequate Δ := isAdequate_smallestAdequate {φ}
  have hΔ_fin : Δ.Finite := smallestAdequate_finite (Set.finite_singleton φ)
  have hφΔ : φ ∈ Δ := subset_smallestAdequate {φ} rfl
  -- Explicit 4-element adequate upper bound `{□ p, p, ¬ □ p, ¬ p}` on `Δ`.
  let B : Set (Formula Unit) := {p.box, p, p.box.neg, p.neg}
  have hB_adeq : IsAdequate B := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro θ hθ χ hχ
      rcases hθ with rfl | rfl | rfl | rfl
      · simp only [Formula.subformulas_box, Formula.subformulas_atom, p,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
        rcases hχ with rfl | rfl <;> simp [B, p]
      · simp only [Formula.subformulas_atom, p, Set.mem_singleton_iff] at hχ
        subst hχ; simp [B, p]
      · simp only [Formula.subformulas_neg, Formula.subformulas_box, Formula.subformulas_atom, p,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
        rcases hχ with rfl | rfl | rfl <;> simp [B, p]
      · simp only [Formula.subformulas_neg, Formula.subformulas_atom, p,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
        rcases hχ with rfl | rfl <;> simp [B, p]
    · intro θ hθ hnn
      rcases hθ with rfl | rfl | rfl | rfl
      · simp [B, p]
      · simp [B, p]
      · exact absurd hnn (Formula.isNotNeg_neg _)
      · exact absurd hnn (Formula.isNotNeg_neg _)
    · intro χ₁ χ₂ hmem
      rcases hmem with h | h | h | h <;> (dsimp only [p] at h; cases h)
    · intro χ₁ χ₂ hmem
      rcases hmem with h | h | h | h <;> (dsimp only [p] at h; cases h)
  have hΔ_sub_B : Δ ⊆ B :=
    smallestAdequate_minimal hB_adeq
      (by intro θ hθ; rw [Set.mem_singleton_iff.1 hθ]; simp [B, φ, p])
  have hΔhat_sub_B : Δhat ⊆ B := by
    refine smallestAdequate_minimal hB_adeq ?_
    rintro θ ((h | ⟨χ, hχ, rfl⟩) | ⟨χ₁, χ₂, hχ, rfl⟩)
    · exact hΔ_sub_B h
    · have hmemB := hΔ_sub_B hχ
      rcases hmemB with h | h | h | h
      · cases h
      · dsimp only [p] at h; cases h
      · exact absurd h (Formula.diamond_ne_neg_box_atom χ ())
      · exact absurd h (Formula.diamond_ne_neg_atom χ ())
    · have hmemB := hΔ_sub_B hχ
      rcases hmemB with h | h | h | h <;> (dsimp only [p] at h; cases h)
  have hbox_only : ∀ χ : Formula Unit, χ.box ∈ Δhat → χ = p := by
    intro χ hχ
    have hmemB := hΔhat_sub_B hχ
    rcases hmemB with h | h | h | h
    · exact Formula.box.inj h
    · dsimp only [p] at h; cases h
    · cases h
    · cases h
  have hΔhat : IsAdequate Δhat := isAdequate_smallestAdequate _
  have hΔhat_fin : Δhat.Finite := (Set.Finite.subset (by simp [B]) hΔhat_sub_B)
  have hφΔhat : φ ∈ Δhat := subset_smallestAdequate _ (Or.inl (Or.inl hφΔ))
  have hpΔhat : p ∈ Δhat := hΔhat.sub_closed hφΔhat (by
    rw [Formula.subformulas_box]; exact Set.mem_insert_of_mem _ p.self_mem_subformulas)
  -- Two-point finite poset `0 < 1` with `⟦p⟧ = {0}`.
  let M₂ : AlexandroffModel (Fin 2) Unit := ⟨fun _ => {0}⟩
  let T : Theory .PLR Unit := theoryOfFinitePoset M₂ 0
  have hpT : p ∈ T.carrier := by
    change M₂.Sat 0 p
    rw [M₂.sat_atom]
    rfl
  have hbox_notT : φ ∉ T.carrier := by
    intro h
    change M₂.Sat 0 p.box at h
    have h1 : M₂.Sat 1 p := (M₂.sat_box 0 p).1 h 1 (by decide)
    rw [M₂.sat_atom] at h1
    change (1 : Fin 2) = 0 at h1
    exact absurd h1 (by decide)
  have hfil_false : ¬ (filtratedModel .PLR Δhat).Sat (.mk T) φ := fun hsat =>
    hbox_notT ((filtratedModel_sat_iff hΔhat hΔhat_fin hφΔhat T).2 hsat)
  have hcut_true : (cutModel (filtratedModel .PLR Δhat)).Sat (CutWorld.mk (.mk T)) φ := by
    rw [AlexandroffModel.sat_box]
    intro x hTx
    rcases x with ⟨w⟩
    obtain ⟨U, rfl⟩ := FiltratedWorld.mk_surjective w
    rw [AlexandroffModel.sat_atom, mem_cutModel_val_iff, mem_filtratedModel_val_iff]
    refine ⟨?_, hpΔhat⟩
    rcases CutWorld.le_iff.1 hTx with heq | hlt
    · change (FiltratedWorld.mk T : FiltratedWorld .PLR Δhat) = FiltratedWorld.mk U at heq
      exact (FiltratedWorld.mem_iff_of_mk_eq heq hpΔhat).1 hpT
    · change (FiltratedWorld.mk T : FiltratedWorld .PLR Δhat) < FiltratedWorld.mk U at hlt
      have hnotle : ¬ (FiltratedWorld.mk U : FiltratedWorld .PLR Δhat) ≤ FiltratedWorld.mk T :=
        hlt.2
      rw [FiltratedWorld.mk_le_iff] at hnotle
      push Not at hnotle
      obtain ⟨χ, ⟨hχU, hχΔhat⟩, _⟩ := hnotle
      have hχp : χ = p := hbox_only χ hχΔhat
      subst hχp
      exact U.mem_of_provable_imp (.axT p) hχU
  refine ⟨hΔ, hΔ_fin, hφΔ, T, fun hiff => hfil_false (hiff.2 hcut_true)⟩

end GrzClosure

/-! ### Lemmas `lem:diamGrz`, `lem:path`, `lem:cutmodel`, and `PLR` Completeness -/

section PolyhedralCompleteness

variable {α : Type*}

/-- General Grzegorczyk diamond witness helper: if `◇ φ ∈ Δ̂` and `◇ (¬ φ ∧ ◇ φ) ∈ Δ̂` for a finite
adequate set `Δ̂`, and `◇ φ ∈ T`, `φ ∉ T`, then there is a strictly greater filtrated world
`S_{Δ̂} ≻_{Δ̂} T_{Δ̂}` satisfying `φ`. -/
theorem lem_diamGrz_of_mem {Δhat : Set (Formula α)} (hΔ : IsAdequate Δhat)
    (hΔ_fin : Δhat.Finite) {φ : Formula α}
    (hdiam : φ.diamond ∈ Δhat)
    (hgrz : (φ.neg.and φ.diamond).diamond ∈ Δhat)
    {T : Theory .PLR α} (hTdiam : φ.diamond ∈ T.carrier) (hTnot : φ ∉ T.carrier) :
    ∃ S : Theory .PLR α,
      (FiltratedWorld.mk T : FiltratedWorld .PLR Δhat) < FiltratedWorld.mk S ∧
      (filtratedModel .PLR Δhat).Sat (.mk S) φ := by
  have hφΔ : φ ∈ Δhat :=
    hΔ.sub_closed hdiam (Formula.mem_subformulas_diamond φ)
  have hbox_mem : (φ.neg.and φ.diamond).neg.box ∈ Δhat :=
    hΔ.sub_closed hgrz (Formula.box_neg_mem_subformulas_diamond _)
  have hgrzT : (φ.and (φ.neg.and φ.diamond).diamond.neg).diamond ∈ T.carrier :=
    T.mem_of_provable_imp (Provable.grz_diamond φ) hTdiam
  obtain ⟨S, hTS, handS⟩ := (T.diamond_mem_iff _).1 hgrzT
  obtain ⟨hφS, hndS⟩ := (S.and_mem_iff _ _).1 handS
  have hle : (FiltratedWorld.mk T : FiltratedWorld .PLR Δhat) ≤ FiltratedWorld.mk S :=
    FiltratedWorld.mk_mono hTS
  have hnotle : ¬ (FiltratedWorld.mk S : FiltratedWorld .PLR Δhat) ≤ FiltratedWorld.mk T := by
    intro hST
    have hboxS : (φ.neg.and φ.diamond).neg.box ∈ S.carrier := by
      rw [S.neg_mem_iff, S.diamond_mem_iff_not_box_neg] at hndS
      exact not_not.1 hndS
    have hboxT : (φ.neg.and φ.diamond).neg.box ∈ T.carrier :=
      (FiltratedWorld.mk_le_iff.1 hST) _ ⟨hboxS, hbox_mem⟩
    have hnegT : (φ.neg.and φ.diamond).neg ∈ T.carrier := T.mem_of_provable_imp (.axT _) hboxT
    have handT : φ.neg.and φ.diamond ∈ T.carrier :=
      (T.and_mem_iff _ _).2 ⟨(T.neg_mem_iff φ).2 hTnot, hTdiam⟩
    exact (T.neg_mem_iff _).1 hnegT handT
  exact ⟨S, lt_iff_le_not_ge.2 ⟨hle, hnotle⟩,
    (filtratedModel_sat_iff hΔ hΔ_fin hφΔ S).1 hφS⟩

/-- **Lemma `lem:diamGrz`** (`main.tex:857-863`): for finite adequate `Δ`,
`Δ̂ = grzAdequateClosure Δ`, and `◇ φ ∈ Δ`, if `◇ φ ∈ T` and `φ ∉ T`, then there exists `S ∈ W_c`
with `T_{Δ̂} ≺_{Δ̂} S_{Δ̂}` and `ℳ_{Δ̂}, S_{Δ̂} ⊨ φ`. -/
theorem lem_diamGrz {Δ : Set (Formula α)} (hΔ_fin : Δ.Finite) {φ : Formula α}
    (hφ : φ.diamond ∈ Δ) {T : Theory .PLR α}
    (hTdiam : φ.diamond ∈ T.carrier) (hTnot : φ ∉ T.carrier) :
    ∃ S : Theory .PLR α,
      (FiltratedWorld.mk T : FiltratedWorld .PLR (grzAdequateClosure Δ)) < FiltratedWorld.mk S ∧
      (filtratedModel .PLR (grzAdequateClosure Δ)).Sat (.mk S) φ :=
  lem_diamGrz_of_mem (isAdequate_grzAdequateClosure Δ) (grzAdequateClosure_finite hΔ_fin)
    (subset_grzAdequateClosure Δ hφ) (diam_grz_mem_grzAdequateClosure hφ) hTdiam hTnot

/-- Companion box-witness lemma for primitive `□`: for finite adequate `Δ`,
`Δ̂ = grzAdequateClosure Δ`, and `□ φ ∈ Δ`, if `□ φ ∉ T` and `φ ∈ T`, then there exists `S ∈ W_c`
with `T_{Δ̂} ≺_{Δ̂} S_{Δ̂}` and `ℳ_{Δ̂}, S_{Δ̂} ⊭ φ`. -/
theorem lem_boxGrz {Δ : Set (Formula α)} (hΔ_fin : Δ.Finite) {φ : Formula α}
    (hφ : φ.box ∈ Δ) {T : Theory .PLR α}
    (hTnotbox : φ.box ∉ T.carrier) (hTφ : φ ∈ T.carrier) :
    ∃ S : Theory .PLR α,
      (FiltratedWorld.mk T : FiltratedWorld .PLR (grzAdequateClosure Δ)) < FiltratedWorld.mk S ∧
      ¬ (filtratedModel .PLR (grzAdequateClosure Δ)).Sat (.mk S) φ := by
  let Δhat := grzAdequateClosure Δ
  have hΔhat : IsAdequate Δhat := isAdequate_grzAdequateClosure Δ
  have hΔhat_fin : Δhat.Finite := grzAdequateClosure_finite hΔ_fin
  have hbox_mem : (φ.imp φ.box).box ∈ Δhat := box_imp_box_mem_grzAdequateClosure hφ
  have hφΔ : φ ∈ Δhat := hΔhat.sub_closed (subset_grzAdequateClosure Δ hφ) (by
    rw [Formula.subformulas_box]; exact Set.mem_insert_of_mem _ φ.self_mem_subformulas)
  have hdiamT : ((φ.imp φ.box).box.and φ.neg).diamond ∈ T.carrier :=
    T.mem_of_provable_imp (Provable.grz_box_contra φ) ((T.neg_mem_iff _).2 hTnotbox)
  obtain ⟨S, hTS, handS⟩ := (T.diamond_mem_iff _).1 hdiamT
  obtain ⟨himpboxS, hnegφS⟩ := (S.and_mem_iff _ _).1 handS
  have hle : (FiltratedWorld.mk T : FiltratedWorld .PLR Δhat) ≤ FiltratedWorld.mk S :=
    FiltratedWorld.mk_mono hTS
  have hnotle : ¬ (FiltratedWorld.mk S : FiltratedWorld .PLR Δhat) ≤ FiltratedWorld.mk T := by
    intro hST
    have himpboxT : (φ.imp φ.box).box ∈ T.carrier :=
      (FiltratedWorld.mk_le_iff.1 hST) _ ⟨himpboxS, hbox_mem⟩
    have himpT : φ.imp φ.box ∈ T.carrier := T.mem_of_provable_imp (.axT _) himpboxT
    exact hTnotbox (T.mem_of_imp himpT hTφ)
  refine ⟨S, lt_iff_le_not_ge.2 ⟨hle, hnotle⟩, fun hsat => ?_⟩
  exact (S.neg_mem_iff φ).1 hnegφS ((filtratedModel_sat_iff hΔhat hΔhat_fin hφΔ S).2 hsat)

/-- Helper: if `w` is reachable from `p.pts ⟨1, _⟩` along an up-down path `p`, then `p.pts ⟨1, _⟩`
satisfies `γ(φ, ψ)`. -/
private lemma sat_reach_at_first_peak {W : Type*} [Preorder W] (M : AlexandroffModel W α)
    {φ ψ : Formula α} {w v : W} (p : UpDownPath w v)
    (hv : M.Sat v ψ) (hp : p.InteriorIn (M.eval φ)) :
    M.Sat (p.pts ⟨1, by have := p.halfLen_pos; omega⟩) (φ.reach ψ) := by
  let p' : UpDownPath (p.pts ⟨1, by have := p.halfLen_pos; omega⟩) v :=
    { halfLen := p.halfLen
      halfLen_pos := p.halfLen_pos
      pts := fun i => if i.1 = 0 then p.pts ⟨1, by have := p.halfLen_pos; omega⟩ else p.pts i
      start_eq := by simp
      end_eq := by
        have hne : 2 * p.halfLen ≠ 0 := by have := p.halfLen_pos; omega
        simp [hne, p.end_eq]
      first_le := by simp
      last_le := by
        have h1 : 2 * p.halfLen ≠ 0 := by have := p.halfLen_pos; omega
        have h2 : 2 * p.halfLen - 1 ≠ 0 := by have := p.halfLen_pos; omega
        simp [h1, h2, p.last_le]
      step_down := fun i hi0 hij => by
        have h1 : 2 * i ≠ 0 := by omega
        have h2 : 2 * i - 1 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact p.step_down i hi0 hij
      step_up := fun i hi0 hij => by
        have h1 : 2 * i ≠ 0 := by omega
        have h2 : 2 * i + 1 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact p.step_up i hi0 hij }
  have hp' : p'.InteriorIn (M.eval φ) := by
    rw [UpDownPath.interiorIn_iff_forall]
    intro i hi0 hi1
    have hne : i.1 ≠ 0 := by omega
    simpa [p', hne] using (UpDownPath.interiorIn_iff_forall p _).1 hp i hi0 hi1
  rw [M.sat_reach]
  refine ⟨v, ?_, hv⟩
  rw [M.reachRel_iff_preorderReachRel, preorderReachRel_iff_exists_upDownPath]
  exact ⟨p', hp'⟩

/-- Helper: `p.pts ⟨2 * p.halfLen - 1, _⟩` satisfies `γ(φ, ψ)` directly via `p.last_le`. -/
private lemma sat_reach_at_last_peak {W : Type*} [Preorder W] (M : AlexandroffModel W α)
    {φ ψ : Formula α} {w v : W} (p : UpDownPath w v)
    (hv : M.Sat v ψ) (hp : p.InteriorIn (M.eval φ)) :
    M.Sat (p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩) (φ.reach ψ) := by
  have hlast_φ : p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩ ∈ M.eval φ :=
    (UpDownPath.interiorIn_iff_forall p _).1 hp ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩
      (by dsimp; have := p.halfLen_pos; omega) (by dsimp; have := p.halfLen_pos; omega)
  have hv_le : v ≤ p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩ := by
    calc
      v = p.pts ⟨2 * p.halfLen, by omega⟩ := p.end_eq.symm
      _ ≤ p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩ := p.last_le
  rw [M.sat_reach]
  refine ⟨v, ?_, hv⟩
  rw [M.reachRel_iff_preorderReachRel]
  exact .base hlast_φ le_rfl hv_le

/-- **Lemma `lem:path`** (`main.tex:865-876`): for finite adequate `Δ`, `Δ̂ = grzAdequateClosure Δ`,
and `γ(φ, ψ) ∈ Δ`, if `ℳ_{Δ̂}, T_{Δ̂} ⊨ γ(φ, ψ)`, then there exists a witnessing up-down path
`(v_0, ..., v_{2j})` in `ℳ_{Δ̂}` (`v_0 = T_{Δ̂}`, `v_{2j} ⊨ ψ`, interior `⊆ ⟦φ⟧`) such that every
consecutive pair `(v_i, v_{i+1})` satisfies `v_i = v_{i+1}`, `v_i ≺_{Δ̂} v_{i+1}`, or
`v_{i+1} ≺_{Δ̂} v_i`. -/
theorem lem_path {Δ : Set (Formula α)} (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite)
    {φ ψ : Formula α} (hγ : φ.reach ψ ∈ Δ) {T : Theory .PLR α}
    (hsat : (filtratedModel .PLR (grzAdequateClosure Δ)).Sat (.mk T) (φ.reach ψ)) :
    ∃ (v : FiltratedWorld .PLR (grzAdequateClosure Δ)) (p : UpDownPath (.mk T) v),
      (filtratedModel .PLR (grzAdequateClosure Δ)).Sat v ψ ∧
      p.InteriorIn ((filtratedModel .PLR (grzAdequateClosure Δ)).eval φ) ∧
      ∀ i : ℕ, (hi : i < 2 * p.halfLen) →
        p.pts ⟨i, by omega⟩ = p.pts ⟨i + 1, by omega⟩ ∨
        p.pts ⟨i, by omega⟩ < p.pts ⟨i + 1, by omega⟩ ∨
        p.pts ⟨i + 1, by omega⟩ < p.pts ⟨i, by omega⟩ := by
  let Δhat := grzAdequateClosure Δ
  let Mhat := filtratedModel .PLR Δhat
  have hΔhat : IsAdequate Δhat := isAdequate_grzAdequateClosure Δ
  have hΔhat_fin : Δhat.Finite := grzAdequateClosure_finite hΔ_fin
  have hφΔ : φ ∈ Δ := hΔ.sub_closed hγ (by
    rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inl φ.self_mem_subformulas))
  have hψΔ : ψ ∈ Δ := hΔ.sub_closed hγ (by
    rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inr ψ.self_mem_subformulas))
  have hφΔhat : φ ∈ Δhat := subset_grzAdequateClosure Δ hφΔ
  have hψΔhat : ψ ∈ Δhat := subset_grzAdequateClosure Δ hψΔ
  have hdiam_and : (φ.and (φ.reach ψ)).diamond ∈ Δ := hΔ.reach_diam hγ
  have hdiam_and_hat : (φ.and (φ.reach ψ)).diamond ∈ Δhat :=
    subset_grzAdequateClosure Δ hdiam_and
  -- Local witness helper: from `U ⊭ φ` and `U_{Δ̂} ≤ w` with `w ⊨ φ ∧ γ(φ, ψ)`, get
  -- `S_{Δ̂} > U_{Δ̂}` satisfying `φ`.
  have hstep_grz : ∀ (U : Theory .PLR α), ¬ Mhat.Sat (.mk U) φ →
      ∀ (w : FiltratedWorld .PLR Δhat), FiltratedWorld.mk U ≤ w →
        Mhat.Sat w φ → Mhat.Sat w (φ.reach ψ) →
        ∃ S : Theory .PLR α,
          (FiltratedWorld.mk U : FiltratedWorld .PLR Δhat) < FiltratedWorld.mk S ∧
          Mhat.Sat (.mk S) φ := by
    intro U hUnot w hUw hwφ hwγ
    have hUdiam_sat : Mhat.Sat (.mk U) (φ.and (φ.reach ψ)).diamond := by
      rw [Mhat.sat_diamond]
      exact ⟨w, hUw, (Mhat.sat_and w _ _).2 ⟨hwφ, hwγ⟩⟩
    have hUdiam : (φ.and (φ.reach ψ)).diamond ∈ U.carrier :=
      (filtratedModel_sat_iff hΔhat hΔhat_fin hdiam_and_hat U).2 hUdiam_sat
    have hUnot_and : φ.and (φ.reach ψ) ∉ U.carrier := fun hand =>
      hUnot ((filtratedModel_sat_iff hΔhat hΔhat_fin hφΔhat U).1 ((U.and_mem_iff _ _).1 hand).1)
    obtain ⟨S, hUS, hSand⟩ := lem_diamGrz hΔ_fin hdiam_and hUdiam hUnot_and
    exact ⟨S, hUS, ((Mhat.sat_and (.mk S) _ _).1 hSand).1⟩
  -- Unpack an initial up-down path from `ℳ_{Δ̂}, T_{Δ̂} ⊨ γ(φ, ψ)`.
  rw [Mhat.sat_reach] at hsat
  obtain ⟨v, hrel, hvψ⟩ := hsat
  rw [Mhat.reachRel_iff_preorderReachRel, preorderReachRel_iff_exists_upDownPath] at hrel
  obtain ⟨p, hp⟩ := hrel
  -- Helper to assemble a length-2 witnessing path `(T_{Δ̂}, u, v')` with `T_{Δ̂} = u ∨ T_{Δ̂} < u`
  -- and `v' = u ∨ v' < u`.
  have hmake_single : ∀ {v' u : FiltratedWorld .PLR Δhat},
      Mhat.Sat v' ψ → Mhat.Sat u φ →
      (FiltratedWorld.mk T = u ∨ FiltratedWorld.mk T < u) →
      (v' = u ∨ v' < u) →
      ∃ (v'' : FiltratedWorld .PLR Δhat) (q : UpDownPath (.mk T) v''),
        Mhat.Sat v'' ψ ∧ q.InteriorIn (Mhat.eval φ) ∧
        ∀ i : ℕ, (hi : i < 2 * q.halfLen) →
          q.pts ⟨i, by omega⟩ = q.pts ⟨i + 1, by omega⟩ ∨
          q.pts ⟨i, by omega⟩ < q.pts ⟨i + 1, by omega⟩ ∨
          q.pts ⟨i + 1, by omega⟩ < q.pts ⟨i, by omega⟩ := by
    intro v' u hv' hu h1 h2
    have h1le : (FiltratedWorld.mk T : FiltratedWorld .PLR Δhat) ≤ u :=
      h1.elim (fun h => h ▸ le_rfl) le_of_lt
    have h2le : v' ≤ u := h2.elim (fun h => h ▸ le_rfl) le_of_lt
    let q : UpDownPath (.mk T) v' :=
      { halfLen := 1
        halfLen_pos := by omega
        pts
          | ⟨0, _⟩ => .mk T
          | ⟨1, _⟩ => u
          | ⟨2, _⟩ => v'
        start_eq := rfl
        end_eq := rfl
        first_le := h1le
        last_le := h2le
        step_down := fun _ hi0 hij => by omega
        step_up := fun _ hi0 hij => by omega }
    refine ⟨v', q, hv', ?_, ?_⟩
    · rw [UpDownPath.interiorIn_iff_forall]
      intro ⟨i, hi⟩ hi0 hi1
      have hi_eq : i = 1 := by dsimp [q] at hi0 hi1; omega
      subst hi_eq
      exact (Mhat.mem_eval u φ).2 hu
    · intro i hi
      have hi01 : i = 0 ∨ i = 1 := by dsimp [q] at hi; omega
      rcases hi01 with rfl | rfl
      · rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · rcases h2 with h2 | h2
        · exact Or.inl h2.symm
        · exact Or.inr (Or.inr h2)
  have hp1_φ : Mhat.Sat (p.pts ⟨1, by have := p.halfLen_pos; omega⟩) φ :=
    (Mhat.mem_eval _ φ).1 ((UpDownPath.interiorIn_iff_forall p _).1 hp
      ⟨1, by have := p.halfLen_pos; omega⟩ (by dsimp; omega)
      (by dsimp; have := p.halfLen_pos; omega))
  have hp1_γ : Mhat.Sat (p.pts ⟨1, by have := p.halfLen_pos; omega⟩) (φ.reach ψ) :=
    sat_reach_at_first_peak Mhat p hvψ hp
  have hpLast_φ : Mhat.Sat (p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩) φ :=
    (Mhat.mem_eval _ φ).1 ((UpDownPath.interiorIn_iff_forall p _).1 hp
      ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩
      (by dsimp; have := p.halfLen_pos; omega) (by dsimp; have := p.halfLen_pos; omega))
  have hpLast_γ : Mhat.Sat (p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩)
      (φ.reach ψ) :=
    sat_reach_at_last_peak Mhat p hvψ hp
  by_cases hj1 : p.halfLen = 1
  · -- Length-2 path `(v_0, v_1, v_2)` with `v_0 = T_{Δ̂}` and `v_2 = v`.
    let v₁ : FiltratedWorld .PLR Δhat := p.pts ⟨1, by omega⟩
    have h01 : FiltratedWorld.mk T ≤ v₁ := by
      calc
        FiltratedWorld.mk T = p.pts ⟨0, by omega⟩ := p.start_eq.symm
        _ ≤ p.pts ⟨1, by omega⟩ := p.first_le
    have h21 : v ≤ v₁ := by
      have hlast := p.last_le
      have heq1 : (⟨2 * p.halfLen - 1, by omega⟩ : Fin (2 * p.halfLen + 1)) =
          ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [p.end_eq, heq1] at hlast
      exact hlast
    have hv₁_φ : Mhat.Sat v₁ φ := hp1_φ
    have hv₁_γ : Mhat.Sat v₁ (φ.reach ψ) := hp1_γ
    by_cases hlt01 : FiltratedWorld.mk T < v₁
    · by_cases hlt21 : v < v₁
      · exact hmake_single hvψ hv₁_φ (Or.inr hlt01) (Or.inr hlt21)
      · have h12 : v₁ ≤ v := by
          by_contra hnot
          exact hlt21 (lt_iff_le_not_ge.2 ⟨h21, hnot⟩)
        have h02 : FiltratedWorld.mk T < v := lt_of_lt_of_le hlt01 h12
        by_cases hvφ : Mhat.Sat v φ
        · exact hmake_single hvψ hvφ (Or.inr h02) (Or.inl rfl)
        · obtain ⟨V, rfl⟩ := FiltratedWorld.mk_surjective v
          obtain ⟨S, hVS, hSφ⟩ := hstep_grz V hvφ v₁ h21 hv₁_φ hv₁_γ
          exact hmake_single hvψ hSφ (Or.inr (lt_trans h02 hVS)) (Or.inr hVS)
    · have h10 : v₁ ≤ FiltratedWorld.mk T := by
        by_contra hnot
        exact hlt01 (lt_iff_le_not_ge.2 ⟨h01, hnot⟩)
      by_cases hlt21 : v < v₁
      · have h20 : v < FiltratedWorld.mk T := lt_of_lt_of_le hlt21 h10
        by_cases hTφ : Mhat.Sat (.mk T) φ
        · exact hmake_single hvψ hTφ (Or.inl rfl) (Or.inr h20)
        · obtain ⟨S, hTS, hSφ⟩ := hstep_grz T hTφ v₁ h01 hv₁_φ hv₁_γ
          exact hmake_single hvψ hSφ (Or.inr hTS) (Or.inr (lt_trans h20 hTS))
      · -- Same-cluster case `T_{Δ̂} ~ v₁ ~ v`.
        have h12 : v₁ ≤ v := by
          by_contra hnot
          exact hlt21 (lt_iff_le_not_ge.2 ⟨h21, hnot⟩)
        have h20 : v ≤ FiltratedWorld.mk T := le_trans h21 h10
        have h02 : FiltratedWorld.mk T ≤ v := le_trans h01 h12
        by_cases hTφ : Mhat.Sat (.mk T) φ
        · by_cases hTψ : Mhat.Sat (.mk T) ψ
          · exact hmake_single hTψ hTφ (Or.inl rfl) (Or.inl rfl)
          · -- `T_{Δ̂} ⊨ φ ∧ ¬ ψ`, `v ⊨ ψ`, `v ≤ T_{Δ̂} ≤ v`: use `lem_diamGrz_of_mem` on `φ ∧ ¬ ψ`.
            obtain ⟨V, rfl⟩ := FiltratedWorld.mk_surjective v
            have hdiam_sat : Mhat.Sat (.mk V) (φ.and ψ.neg).diamond := by
              rw [Mhat.sat_diamond]
              exact ⟨.mk T, h20, (Mhat.sat_and (.mk T) _ _).2 ⟨hTφ, (Mhat.sat_neg _ _).2 hTψ⟩⟩
            have hdiam_mem : (φ.and ψ.neg).diamond ∈ Δhat :=
              reach_and_neg_diam_mem_grzAdequateClosure hγ
            have hgrz_mem : ((φ.and ψ.neg).neg.and (φ.and ψ.neg).diamond).diamond ∈ Δhat :=
              reach_and_neg_diam_grz_mem_grzAdequateClosure hγ
            have hVdiam : (φ.and ψ.neg).diamond ∈ V.carrier :=
              (filtratedModel_sat_iff hΔhat hΔhat_fin hdiam_mem V).2 hdiam_sat
            have hVnot : φ.and ψ.neg ∉ V.carrier := fun hand => by
              have hnegψ : ψ.neg ∈ V.carrier := ((V.and_mem_iff _ _).1 hand).2
              exact (V.neg_mem_iff ψ).1 hnegψ
                ((filtratedModel_sat_iff hΔhat hΔhat_fin hψΔhat V).2 hvψ)
            obtain ⟨S, hVS, hSand⟩ :=
              lem_diamGrz_of_mem hΔhat hΔhat_fin hdiam_mem hgrz_mem hVdiam hVnot
            have hSφ : Mhat.Sat (.mk S) φ := ((Mhat.sat_and (.mk S) _ _).1 hSand).1
            exact hmake_single hvψ hSφ (Or.inr (lt_of_le_of_lt h02 hVS)) (Or.inr hVS)
        · obtain ⟨S, hTS, hSφ⟩ := hstep_grz T hTφ v₁ h01 hv₁_φ hv₁_γ
          exact hmake_single hvψ hSφ (Or.inr hTS) (Or.inr (lt_of_le_of_lt h20 hTS))
  · -- Case `2 ≤ p.halfLen`: endpoints `1` and `2 * p.halfLen - 1` are distinct.
    have hj2 : 2 ≤ p.halfLen := by have := p.halfLen_pos; omega
    -- Choose replacement `u₁` for `p.pts ⟨1, _⟩`.
    have hu₁_exists : ∃ u₁ : FiltratedWorld .PLR Δhat,
        (FiltratedWorld.mk T = u₁ ∨ FiltratedWorld.mk T < u₁) ∧
        p.pts ⟨2, by omega⟩ < u₁ ∧ Mhat.Sat u₁ φ := by
      have h01 : FiltratedWorld.mk T ≤ p.pts ⟨1, by omega⟩ := by
        calc
          FiltratedWorld.mk T = p.pts ⟨0, by omega⟩ := p.start_eq.symm
          _ ≤ p.pts ⟨1, by omega⟩ := p.first_le
      have h21 : p.pts ⟨2, by omega⟩ < p.pts ⟨1, by omega⟩ := p.step_down 1 (by omega) (by omega)
      by_cases hlt01 : FiltratedWorld.mk T < p.pts ⟨1, by omega⟩
      · exact ⟨p.pts ⟨1, by omega⟩, Or.inr hlt01, h21, hp1_φ⟩
      · have h10 : p.pts ⟨1, by omega⟩ ≤ FiltratedWorld.mk T := by
          by_contra hnot
          exact hlt01 (lt_iff_le_not_ge.2 ⟨h01, hnot⟩)
        by_cases hTφ : Mhat.Sat (.mk T) φ
        · exact ⟨.mk T, Or.inl rfl, lt_of_lt_of_le h21 h10, hTφ⟩
        · obtain ⟨S, hTS, hSφ⟩ := hstep_grz T hTφ (p.pts ⟨1, by omega⟩) h01 hp1_φ hp1_γ
          exact ⟨.mk S, Or.inr hTS, lt_trans (lt_of_lt_of_le h21 h10) hTS, hSφ⟩
    obtain ⟨u₁, hu₁_rel, hu₁_gt, hu₁_φ⟩ := hu₁_exists
    -- Choose replacement `uLast` for `p.pts ⟨2 * p.halfLen - 1, _⟩`.
    have huLast_exists : ∃ uLast : FiltratedWorld .PLR Δhat,
        (v = uLast ∨ v < uLast) ∧
        p.pts ⟨2 * p.halfLen - 2, by omega⟩ < uLast ∧ Mhat.Sat uLast φ := by
      have hlast : v ≤ p.pts ⟨2 * p.halfLen - 1, by omega⟩ := by
        calc
          v = p.pts ⟨2 * p.halfLen, by omega⟩ := p.end_eq.symm
          _ ≤ p.pts ⟨2 * p.halfLen - 1, by omega⟩ := p.last_le
      have hprev : p.pts ⟨2 * p.halfLen - 2, by omega⟩ <
          p.pts ⟨2 * p.halfLen - 1, by omega⟩ := by
        have hstep := p.step_up (p.halfLen - 1) (by omega) (by omega)
        have heq1 : (⟨2 * (p.halfLen - 1), by omega⟩ : Fin (2 * p.halfLen + 1)) =
            ⟨2 * p.halfLen - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨2 * (p.halfLen - 1) + 1, by omega⟩ : Fin (2 * p.halfLen + 1)) =
            ⟨2 * p.halfLen - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq1, heq2] at hstep
      by_cases hltLast : v < p.pts ⟨2 * p.halfLen - 1, by omega⟩
      · exact ⟨p.pts ⟨2 * p.halfLen - 1, by omega⟩, Or.inr hltLast, hprev, hpLast_φ⟩
      · have hLast_le : p.pts ⟨2 * p.halfLen - 1, by omega⟩ ≤ v := by
          by_contra hnot
          exact hltLast (lt_iff_le_not_ge.2 ⟨hlast, hnot⟩)
        by_cases hvφ : Mhat.Sat v φ
        · exact ⟨v, Or.inl rfl, lt_of_lt_of_le hprev hLast_le, hvφ⟩
        · obtain ⟨V, hVeq⟩ := FiltratedWorld.mk_surjective v
          subst hVeq
          obtain ⟨U, hVU, hUφ⟩ :=
            hstep_grz V hvφ (p.pts ⟨2 * p.halfLen - 1, by omega⟩) hlast hpLast_φ hpLast_γ
          exact ⟨.mk U, Or.inr hVU, lt_trans (lt_of_lt_of_le hprev hLast_le) hVU, hUφ⟩
    obtain ⟨uLast, huLast_rel, huLast_gt, huLast_φ⟩ := huLast_exists
    let q : UpDownPath (.mk T) v :=
      { halfLen := p.halfLen
        halfLen_pos := p.halfLen_pos
        pts := fun i =>
          if i.1 = 1 then u₁
          else if i.1 = 2 * p.halfLen - 1 then uLast
          else p.pts i
        start_eq := by
          have h1 : (0 : ℕ) ≠ 1 := by omega
          have h2 : (0 : ℕ) ≠ 2 * p.halfLen - 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          exact p.start_eq
        end_eq := by
          have h1 : 2 * p.halfLen ≠ 1 := by omega
          have h2 : 2 * p.halfLen ≠ 2 * p.halfLen - 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          exact p.end_eq
        first_le := by
          have h01 : (0 : ℕ) ≠ 1 := by omega
          have h02 : (0 : ℕ) ≠ 2 * p.halfLen - 1 := by omega
          simp only [h01, h02, ↓reduceIte, p.start_eq]
          exact hu₁_rel.elim (fun h => h ▸ le_rfl) le_of_lt
        last_le := by
          have h1 : 2 * p.halfLen ≠ 1 := by omega
          have h2 : 2 * p.halfLen ≠ 2 * p.halfLen - 1 := by omega
          have h3 : 2 * p.halfLen - 1 ≠ 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte, p.end_eq]
          exact huLast_rel.elim (fun h => h ▸ le_rfl) le_of_lt
        step_down := fun i hi0 hij => by
          have he1 : 2 * i ≠ 1 := by omega
          have he2 : 2 * i ≠ 2 * p.halfLen - 1 := by omega
          have ho2 : 2 * i - 1 ≠ 2 * p.halfLen - 1 := by omega
          simp only [he1, he2, ho2, ↓reduceIte]
          by_cases hi1 : 2 * i - 1 = 1
          · simp only [hi1, ↓reduceIte]
            have hi_eq : i = 1 := by omega
            subst hi_eq
            exact hu₁_gt
          · simp only [hi1, ↓reduceIte]
            exact p.step_down i hi0 hij
        step_up := fun i hi0 hij => by
          have he1 : 2 * i ≠ 1 := by omega
          have he2 : 2 * i ≠ 2 * p.halfLen - 1 := by omega
          have ho1 : 2 * i + 1 ≠ 1 := by omega
          simp only [he1, he2, ho1, ↓reduceIte]
          by_cases hiLast : 2 * i + 1 = 2 * p.halfLen - 1
          · simp only [hiLast, ↓reduceIte]
            have heq : (⟨2 * i, by omega⟩ : Fin (2 * p.halfLen + 1)) =
                ⟨2 * p.halfLen - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]
            exact huLast_gt
          · simp only [hiLast, ↓reduceIte]
            exact p.step_up i hi0 hij }
    refine ⟨v, q, hvψ, ?_, ?_⟩
    · rw [UpDownPath.interiorIn_iff_forall]
      intro i hi0 hi1
      change (if i.1 = 1 then u₁ else if i.1 = 2 * p.halfLen - 1 then uLast else p.pts i) ∈
        Mhat.eval φ
      split_ifs
      · exact (Mhat.mem_eval u₁ φ).2 hu₁_φ
      · exact (Mhat.mem_eval uLast φ).2 huLast_φ
      · exact (UpDownPath.interiorIn_iff_forall p _).1 hp i hi0 hi1
    · intro i hi
      have hi' : i < 2 * p.halfLen := hi
      by_cases hi0 : i = 0
      · subst hi0
        have hq0 : q.pts ⟨0, by dsimp [q]; omega⟩ = .mk T := q.start_eq
        have hq1 : q.pts ⟨0 + 1, by dsimp [q]; omega⟩ = u₁ := by simp [q]
        rw [hq0, hq1]
        rcases hu₁_rel with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · by_cases hiEnd : i = 2 * p.halfLen - 1
        · subst hiEnd
          have h1 : 2 * p.halfLen - 1 ≠ 1 := by omega
          have hq1 : q.pts ⟨2 * p.halfLen - 1, by dsimp [q]; omega⟩ = uLast := by simp [q, h1]
          have hq2 : q.pts ⟨2 * p.halfLen - 1 + 1, by dsimp [q]; omega⟩ = v := by
            have heq : (⟨2 * p.halfLen - 1 + 1, by dsimp [q]; omega⟩ : Fin (2 * q.halfLen + 1)) =
                ⟨2 * q.halfLen, by omega⟩ := Fin.ext (by dsimp [q]; omega)
            rw [heq]
            exact q.end_eq
          rw [hq1, hq2]
          rcases huLast_rel with h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr h)
        · -- Interior edge `0 < i < 2 * p.halfLen - 1`: strict by `q.step_up` or `q.step_down`.
          rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hk0 : 0 < k := by omega
            have hkj : k < q.halfLen := by dsimp [q]; omega
            have hstep := q.step_up k hk0 hkj
            have he1 : (⟨2 * k, by omega⟩ : Fin (2 * q.halfLen + 1)) =
                ⟨i, by dsimp [q]; omega⟩ := Fin.ext (by dsimp; omega)
            have he2 : (⟨2 * k + 1, by omega⟩ : Fin (2 * q.halfLen + 1)) =
                ⟨i + 1, by dsimp [q]; omega⟩ := Fin.ext (by dsimp; omega)
            rw [he1, he2] at hstep
            exact Or.inr (Or.inl hstep)
          · have hk1 : 0 < k + 1 := by omega
            have hkj : k + 1 < q.halfLen := by dsimp [q]; omega
            have hstep := q.step_down (k + 1) hk1 hkj
            have he1 : (⟨2 * (k + 1), by omega⟩ : Fin (2 * q.halfLen + 1)) =
                ⟨i + 1, by dsimp [q]; omega⟩ := Fin.ext (by dsimp; omega)
            have he2 : (⟨2 * (k + 1) - 1, by omega⟩ : Fin (2 * q.halfLen + 1)) =
                ⟨i, by dsimp [q]; omega⟩ := Fin.ext (by dsimp; omega)
            rw [he1, he2] at hstep
            exact Or.inr (Or.inr hstep)

/-- **Lemma `lem:cutmodel`** (`main.tex:880-912`): for any finite adequate set `Δ`,
`Δ̂ = grzAdequateClosure Δ`, `φ ∈ Δ`, and `T ∈ W_c`, satisfaction of `φ` at `T_{Δ̂}` in `ℳ_{Δ̂}`
coincides with satisfaction of `φ` at `T_{Δ̂}` in the cut poset model `cut(ℳ_{Δ̂})`. -/
theorem lem_cutmodel {Δ : Set (Formula α)} (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite) :
    ∀ {φ : Formula α}, φ ∈ Δ → ∀ T : Theory .PLR α,
      (filtratedModel .PLR (grzAdequateClosure Δ)).Sat (.mk T) φ ↔
      (cutModel (filtratedModel .PLR (grzAdequateClosure Δ))).Sat (CutWorld.mk (.mk T)) φ := by
  let Δhat := grzAdequateClosure Δ
  let Mhat := filtratedModel .PLR Δhat
  let Mcut := cutModel Mhat
  have hΔhat : IsAdequate Δhat := isAdequate_grzAdequateClosure Δ
  have hΔhat_fin : Δhat.Finite := grzAdequateClosure_finite hΔ_fin
  intro φ
  induction φ with
  | atom p =>
    intro _ T
    rw [AlexandroffModel.sat_atom, AlexandroffModel.sat_atom, mem_cutModel_val_iff]
  | neg φ ih =>
    intro hneg T
    have hφ : φ ∈ Δ := hΔ.sub_closed hneg (by
      rw [Formula.subformulas_neg]; exact Set.mem_insert_of_mem _ φ.self_mem_subformulas)
    rw [AlexandroffModel.sat_neg, AlexandroffModel.sat_neg]
    exact not_congr (ih hφ T)
  | and φ ψ ih₁ ih₂ =>
    intro hand T
    have hφ : φ ∈ Δ := hΔ.sub_closed hand (by
      rw [Formula.subformulas_and]; exact Set.mem_insert_of_mem _ (Or.inl φ.self_mem_subformulas))
    have hψ : ψ ∈ Δ := hΔ.sub_closed hand (by
      rw [Formula.subformulas_and]; exact Set.mem_insert_of_mem _ (Or.inr ψ.self_mem_subformulas))
    rw [AlexandroffModel.sat_and, AlexandroffModel.sat_and]
    exact and_congr (ih₁ hφ T) (ih₂ hψ T)
  | box φ ih =>
    intro hbox T
    have hφ : φ ∈ Δ := hΔ.sub_closed hbox (by
      rw [Formula.subformulas_box]; exact Set.mem_insert_of_mem _ φ.self_mem_subformulas)
    have hbox_hat : φ.box ∈ Δhat := subset_grzAdequateClosure Δ hbox
    have hφ_hat : φ ∈ Δhat := subset_grzAdequateClosure Δ hφ
    rw [AlexandroffModel.sat_box, AlexandroffModel.sat_box]
    constructor
    · intro hall x hTx
      rcases x with ⟨w⟩
      obtain ⟨S, rfl⟩ := FiltratedWorld.mk_surjective w
      exact (ih hφ S).1 (hall (.mk S) (CutWorld.le_val_of_le hTx))
    · intro hall w hTw
      by_contra hnot_w
      have hnotbox_Mhat : ¬ Mhat.Sat (.mk T) φ.box := fun h => hnot_w ((Mhat.sat_box _ _).1 h w hTw)
      have hnotbox_T : φ.box ∉ T.carrier := fun h =>
        hnotbox_Mhat ((filtratedModel_sat_iff hΔhat hΔhat_fin hbox_hat T).1 h)
      by_cases hTφ : φ ∈ T.carrier
      · obtain ⟨S, hTS, hSnot⟩ := lem_boxGrz hΔ_fin hbox hnotbox_T hTφ
        have hcut_le : CutWorld.mk (.mk T : FiltratedWorld .PLR Δhat) ≤ CutWorld.mk (.mk S) :=
          CutWorld.le_iff.2 (Or.inr hTS)
        exact hSnot ((ih hφ S).2 (hall (CutWorld.mk (.mk S)) hcut_le))
      · have hTnot_sat : ¬ Mhat.Sat (.mk T) φ := fun h =>
          hTφ ((filtratedModel_sat_iff hΔhat hΔhat_fin hφ_hat T).2 h)
        exact hTnot_sat ((ih hφ T).2 (hall (CutWorld.mk (.mk T)) le_rfl))
  | reach φ ψ ih₁ ih₂ =>
    intro hγ T
    have hφ : φ ∈ Δ := hΔ.sub_closed hγ (by
      rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inl φ.self_mem_subformulas))
    have hψ : ψ ∈ Δ := hΔ.sub_closed hγ (by
      rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inr ψ.self_mem_subformulas))
    constructor
    · intro hsat
      obtain ⟨v, p, hvψ, hpφ, hedge⟩ := lem_path hΔ hΔ_fin hγ hsat
      have hfirst : (p.pts ⟨0, by have := p.halfLen_pos; omega⟩) =
          p.pts ⟨1, by have := p.halfLen_pos; omega⟩ ∨
          (p.pts ⟨0, by have := p.halfLen_pos; omega⟩) <
          p.pts ⟨1, by have := p.halfLen_pos; omega⟩ := by
        rcases hedge 0 (by have := p.halfLen_pos; omega) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd p.first_le h.2
      have hlast : (p.pts ⟨2 * p.halfLen, by omega⟩) =
          p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩ ∨
          (p.pts ⟨2 * p.halfLen, by omega⟩) <
          p.pts ⟨2 * p.halfLen - 1, by have := p.halfLen_pos; omega⟩ := by
        have hi := hedge (2 * p.halfLen - 1) (by have := p.halfLen_pos; omega)
        have heq : (⟨2 * p.halfLen - 1 + 1, by have := p.halfLen_pos; omega⟩ :
            Fin (2 * p.halfLen + 1)) = ⟨2 * p.halfLen, by omega⟩ :=
          Fin.ext (by dsimp; have := p.halfLen_pos; omega)
        rw [heq] at hi
        rcases hi with h | h | h
        · exact Or.inl h.symm
        · exact absurd p.last_le h.2
        · exact Or.inr h
      let pCut : UpDownPath (CutWorld.mk (.mk T : FiltratedWorld .PLR Δhat)) (CutWorld.mk v) :=
        { halfLen := p.halfLen
          halfLen_pos := p.halfLen_pos
          pts := fun i => CutWorld.mk (p.pts i)
          start_eq := congrArg CutWorld.mk p.start_eq
          end_eq := congrArg CutWorld.mk p.end_eq
          first_le := CutWorld.le_iff.2 hfirst
          last_le := CutWorld.le_iff.2 hlast
          step_down := fun i hi0 hij => CutWorld.lt_of_val_lt (p.step_down i hi0 hij)
          step_up := fun i hi0 hij => CutWorld.lt_of_val_lt (p.step_up i hi0 hij) }
      have hpCut : pCut.InteriorIn (Mcut.eval φ) := by
        rw [UpDownPath.interiorIn_iff_forall]
        intro i hi0 hi1
        have hw := (UpDownPath.interiorIn_iff_forall p _).1 hpφ i hi0 hi1
        obtain ⟨U, hU⟩ := FiltratedWorld.mk_surjective (p.pts i)
        rw [AlexandroffModel.mem_eval] at hw ⊢
        change Mcut.Sat (CutWorld.mk (p.pts i)) φ
        rw [← hU] at hw ⊢
        exact (ih₁ hφ U).1 hw
      obtain ⟨V, rfl⟩ := FiltratedWorld.mk_surjective v
      rw [Mcut.sat_reach]
      refine ⟨CutWorld.mk (.mk V), ?_, (ih₂ hψ V).1 hvψ⟩
      rw [Mcut.reachRel_iff_preorderReachRel, preorderReachRel_iff_exists_upDownPath]
      exact ⟨pCut, hpCut⟩
    · intro hsat
      rw [Mcut.sat_reach] at hsat
      obtain ⟨x, hrel, hxψ⟩ := hsat
      rcases x with ⟨v⟩
      obtain ⟨V, rfl⟩ := FiltratedWorld.mk_surjective v
      rw [Mcut.reachRel_iff_preorderReachRel] at hrel
      have hrel' := CutWorld.preorderReachRel_val hrel
      have hsub : CutWorld.val '' Mcut.eval φ ⊆ Mhat.eval φ := by
        rintro w ⟨⟨w'⟩, hw', rfl⟩
        obtain ⟨U, rfl⟩ := FiltratedWorld.mk_surjective w'
        rw [AlexandroffModel.mem_eval] at hw' ⊢
        exact (ih₁ hφ U).2 hw'
      rw [Mhat.sat_reach]
      refine ⟨.mk V, ?_, (ih₂ hψ V).2 hxψ⟩
      rw [Mhat.reachRel_iff_preorderReachRel]
      exact hrel'.mono hsub

private structure PosetCopy.{v} (k : ℕ) : Type v where
  idx : Fin k

/-- **Proposition `propGrz`** (`main.tex:918-924`): if `φ` is valid over all finite poset models,
then `PLR ⊢ φ`. -/
theorem plr_complete_finitePoset.{u, v} {α : Type u} {φ : Formula α}
    (hvalid : ∀ (W : Type v) [PartialOrder W] [Finite W] (M : AlexandroffModel W α), M.Valid φ) :
    Provable .PLR φ := by
  by_contra hnot
  have hnn : ¬ Provable .PLR φ.neg.neg := fun h => by
    have ht : Provable .PLR (φ.neg.neg.imp φ) := .taut_of_eval fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha, hn]; cases v φ <;> rfl
    exact hnot (.mp ht h)
  obtain ⟨T, hnegT⟩ := Theory.exists_mem_of_not_provable_neg (Λ := .PLR) hnn
  let Δ : Set (Formula α) := smallestAdequate {φ.neg}
  have hΔ : IsAdequate Δ := isAdequate_smallestAdequate {φ.neg}
  have hΔ_fin : Δ.Finite := smallestAdequate_finite (Set.finite_singleton φ.neg)
  have hmem : φ.neg ∈ Δ := subset_smallestAdequate {φ.neg} rfl
  let Δhat := grzAdequateClosure Δ
  have hΔhat : IsAdequate Δhat := isAdequate_grzAdequateClosure Δ
  have hΔhat_fin : Δhat.Finite := grzAdequateClosure_finite hΔ_fin
  have hmem_hat : φ.neg ∈ Δhat := subset_grzAdequateClosure Δ hmem
  have hsat_fil : (filtratedModel .PLR Δhat).Sat (.mk T) φ.neg :=
    (filtratedModel_sat_iff hΔhat hΔhat_fin hmem_hat T).1 hnegT
  have hsat_cut : (cutModel (filtratedModel .PLR Δhat)).Sat (CutWorld.mk (.mk T)) φ.neg :=
    (lem_cutmodel hΔ hΔ_fin hmem T).1 hsat_fil
  have hfinW : Finite (FiltratedWorld .PLR Δhat) := FiltratedWorld.finite hΔhat_fin
  have hfinCut : Finite (CutWorld (FiltratedWorld .PLR Δhat)) := inferInstance
  obtain ⟨k, ⟨e₀⟩⟩ := Finite.exists_equiv_fin (CutWorld (FiltratedWorld .PLR Δhat))
  let e : CutWorld (FiltratedWorld .PLR Δhat) ≃ PosetCopy.{v} k :=
    e₀.trans ⟨PosetCopy.mk, PosetCopy.idx, fun _ => rfl, fun _ => rfl⟩
  let _ : PartialOrder (PosetCopy.{v} k) := PartialOrder.lift e.symm e.symm.injective
  let _ : Finite (PosetCopy.{v} k) :=
    Finite.of_equiv (Fin k) ⟨PosetCopy.mk, PosetCopy.idx, fun _ => rfl, fun _ => rfl⟩
  let eOrd : CutWorld (FiltratedWorld .PLR Δhat) ≃o PosetCopy.{v} k :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp }
  let M' : AlexandroffModel (PosetCopy.{v} k) α :=
    ⟨fun p => e '' (cutModel (filtratedModel .PLR Δhat)).val p⟩
  have hval : ∀ p w, w ∈ (cutModel (filtratedModel .PLR Δhat)).val p ↔ eOrd w ∈ M'.val p :=
    fun p w => by simp [M', eOrd]
  have hvalid_M' : M'.Valid φ := hvalid (PosetCopy.{v} k) M'
  have hsat_pos' : M'.Sat (eOrd (CutWorld.mk (.mk T))) φ :=
    (M'.valid_iff φ).1 hvalid_M' (eOrd (CutWorld.mk (.mk T)))
  have hsat_pos : (cutModel (filtratedModel .PLR Δhat)).Sat (CutWorld.mk (.mk T)) φ :=
    (AlexandroffModel.sat_of_orderIso (cutModel (filtratedModel .PLR Δhat)) M' eOrd hval φ
      (CutWorld.mk (.mk T))).2 hsat_pos'
  exact ((cutModel (filtratedModel .PLR Δhat)).sat_neg (CutWorld.mk (.mk T)) φ).1 hsat_cut hsat_pos

/-- **Main Theorem (Polyhedral Soundness & Completeness of `PLR`)** (`main.tex:930-942`):
for any formula `φ ∈ ℒ_γ`, the following are equivalent:
1. `PLR ⊢ φ`;
2. `φ` is valid over the class of all finite poset models;
3. `φ` is valid over the class of all polyhedral models. -/
theorem plr_complete_tfae.{u, v} {α : Type u} (φ : Formula α) :
    List.TFAE [
      Provable .PLR φ,
      ∀ (W : Type v) [PartialOrder W] [Finite W] (M : AlexandroffModel W α), M.Valid φ,
      ∀ (n : ℕ) (X : PolyhedralModel n α), X.Valid φ
    ] := by
  tfae_have 1 → 2 := fun h W _ _ M => plr_sound h M
  tfae_have 2 → 3 := (valid_finitePoset_iff_polyhedral.{u, v} φ).1
  tfae_have 3 → 2 := (valid_finitePoset_iff_polyhedral.{u, v} φ).2
  tfae_have 2 → 1 := plr_complete_finitePoset.{u, v}
  tfae_finish

end PolyhedralCompleteness

/-! ### Triangle Example (`main.tex:420-425`) and Joint Non-Vacuity Witnesses -/

section ExamplesAndWitnesses

/-- Standard basis vertices `a, b, c ∈ ℝ³` spanning a closed 2-simplex (triangle). -/
noncomputable def triangleVerts (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ))

private lemma triangleVerts_linearIndependent : LinearIndependent ℝ triangleVerts := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcoord : (∑ j : Fin 3, g j • triangleVerts j) i = 0 := by rw [hg]; rfl
  have hsum : (∑ j : Fin 3, g j • triangleVerts j) i = ∑ j : Fin 3, g j * triangleVerts j i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
  rw [hsum] at hcoord
  rw [Finset.sum_eq_single i] at hcoord
  · have hsame : triangleVerts i i = 1 :=
      Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) i (1 : ℝ)
    rw [hsame, mul_one] at hcoord
    exact hcoord
  · intro j _ hji
    have hne : triangleVerts j i = 0 :=
      Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℝ) (Ne.symm hji) (1 : ℝ)
    rw [hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

private def triangleAbstract : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin 3)) where
  faces := {s | ∃ t : Finset (Fin 3), t.Nonempty ∧ t.image triangleVerts = s}
  isRelLowerSet_faces := by
    classical
    rintro s ⟨t, htne, rfl⟩
    refine ⟨htne.image triangleVerts, fun u hus hune => ?_⟩
    let sub : Finset (Fin 3) := t.filter (fun i => triangleVerts i ∈ u)
    have hsub_ne : sub.Nonempty := by
      obtain ⟨y, hyu⟩ := hune
      obtain ⟨i, hit, rfl⟩ := Finset.mem_image.1 (hus hyu)
      exact ⟨i, Finset.mem_filter.2 ⟨hit, hyu⟩⟩
    refine ⟨sub, hsub_ne, ?_⟩
    ext y
    simp only [Finset.mem_image, sub, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiu⟩, rfl⟩; exact hiu
    · intro hyu
      obtain ⟨i, hit, rfl⟩ := Finset.mem_image.1 (hus hyu)
      exact ⟨i, ⟨hit, hyu⟩, rfl⟩

/-- Closed triangle simplicial complex `K` on three vertices `a, b, c ∈ ℝ³` (`main.tex:420-425`):
its 7 faces are the 3 vertices, 3 edges, and the full triangle. -/
noncomputable def triangleComplex :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Geometry.SimplicialComplex.ofAffineIndependent triangleAbstract
    (triangleVerts_linearIndependent.affineIndependent.range.mono (by
      intro y hy
      simp only [triangleAbstract, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe] at hy
      obtain ⟨_, ⟨t, _, rfl⟩, hyt⟩ := hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hyt
      exact ⟨i, rfl⟩))

theorem triangleComplex_faces_finite : triangleComplex.faces.Finite := by
  have hsub : triangleComplex.faces ⊆ Set.range (fun t : Finset (Fin 3) => t.image triangleVerts) :=
    fun _ ⟨t, _, ht⟩ => ⟨t, ht⟩
  exact (Set.finite_range _).subset hsub

/-- **Example (`main.tex:420-425`)**: on the closed triangle `K = triangleComplex`, for any
polyhedral model `X` built on `triangleComplex`, the face map `ς` sends vertex `a` to `{a}`, the
midpoint `½(a + b)` to edge `overline{ab}`, and the barycenter `⅓(a + b + c)` to the full
triangle `|K|`. -/
theorem triangle_faceMap_examples (X : PolyhedralModel 3 (Fin 2))
    (hX : X.complex = triangleComplex) :
    let vA : EuclideanSpace ℝ (Fin 3) := triangleVerts 0
    let vB : EuclideanSpace ℝ (Fin 3) := triangleVerts 1
    let vC : EuclideanSpace ℝ (Fin 3) := triangleVerts 2
    let midAB : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • vA + (2 : ℝ)⁻¹ • vB
    let bary : EuclideanSpace ℝ (Fin 3) := (3 : ℝ)⁻¹ • vA + (3 : ℝ)⁻¹ • vB + (3 : ℝ)⁻¹ • vC
    ∃ (hA : vA ∈ X.complex.space) (hAB : midAB ∈ X.complex.space)
      (hBary : bary ∈ X.complex.space),
      (X.faceMap ⟨vA, hA⟩).1 = ({vA} : Finset (EuclideanSpace ℝ (Fin 3))) ∧
      (X.faceMap ⟨midAB, hAB⟩).1 = ({vA, vB} : Finset (EuclideanSpace ℝ (Fin 3))) ∧
      (X.faceMap ⟨bary, hBary⟩).1 =
        ({vA, vB, vC} : Finset (EuclideanSpace ℝ (Fin 3))) := by
  rcases X with ⟨K, hfin, val⟩
  dsimp only at hX
  subst hX
  let X : PolyhedralModel 3 (Fin 2) := ⟨triangleComplex, hfin, val⟩
  let vA := triangleVerts 0
  let vB := triangleVerts 1
  let vC := triangleVerts 2
  let midAB : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • vA + (2 : ℝ)⁻¹ • vB
  let bary : EuclideanSpace ℝ (Fin 3) := (3 : ℝ)⁻¹ • vA + (3 : ℝ)⁻¹ • vB + (3 : ℝ)⁻¹ • vC
  have hinj : Function.Injective triangleVerts := triangleVerts_linearIndependent.injective
  have hface_mem : ∀ s : Finset (Fin 3), s.Nonempty →
      s.image triangleVerts ∈ triangleComplex.faces :=
    fun s hs => ⟨s, hs, rfl⟩
  have hA_face : ({vA} : Finset _) ∈ triangleComplex.faces := by
    simpa [vA] using hface_mem {0} (Finset.singleton_nonempty 0)
  have hAB_face : ({vA, vB} : Finset _) ∈ triangleComplex.faces := by
    simpa [vA, vB] using hface_mem {0, 1} (by simp)
  have hABC_face : ({vA, vB, vC} : Finset _) ∈ triangleComplex.faces := by
    simpa [vA, vB, vC] using hface_mem {0, 1, 2} (by simp)
  have hAB_ne : vA ≠ vB := fun h => by
    have : (0 : Fin 3) = 1 := hinj h
    exact absurd this (by decide)
  have hAC_ne : vA ≠ vC := fun h => by
    have : (0 : Fin 3) = 2 := hinj h
    exact absurd this (by decide)
  have hBC_ne : vB ≠ vC := fun h => by
    have : (1 : Fin 3) = 2 := hinj h
    exact absurd this (by decide)
  have hA_int : vA ∈ simplexRelInterior ({vA} : Finset (EuclideanSpace ℝ (Fin 3))) := by
    rw [mem_simplexRelInterior_iff (triangleComplex.indep hA_face)]
    have hsum : ∑ _ : ({vA} : Finset (EuclideanSpace ℝ (Fin 3))), (1 : ℝ) = 1 := by simp
    refine ⟨fun _ => 1, fun _ => ⟨by norm_num, by norm_num⟩, hsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Finset.sum_coe_sort]
    simp
  have hAB_int : midAB ∈ simplexRelInterior ({vA, vB} : Finset (EuclideanSpace ℝ (Fin 3))) := by
    rw [mem_simplexRelInterior_iff (triangleComplex.indep hAB_face)]
    have hcard : ({vA, vB} : Finset (EuclideanSpace ℝ (Fin 3))).card = 2 :=
      Finset.card_pair hAB_ne
    have hsum : ∑ _ : ({vA, vB} : Finset (EuclideanSpace ℝ (Fin 3))), (2 : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard]
      norm_num
    refine ⟨fun _ => (2 : ℝ)⁻¹, fun _ => ⟨by norm_num, by norm_num⟩, hsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Finset.sum_coe_sort,
      Finset.sum_pair hAB_ne]
  have hBary_int :
      bary ∈ simplexRelInterior ({vA, vB, vC} : Finset (EuclideanSpace ℝ (Fin 3))) := by
    rw [mem_simplexRelInterior_iff (triangleComplex.indep hABC_face)]
    have hcard : ({vA, vB, vC} : Finset (EuclideanSpace ℝ (Fin 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne]), Finset.card_pair hBC_ne]
    have hsum : ∑ _ : ({vA, vB, vC} : Finset (EuclideanSpace ℝ (Fin 3))), (3 : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard]
      norm_num
    refine ⟨fun _ => (3 : ℝ)⁻¹, fun _ => ⟨by norm_num, by norm_num⟩, hsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Finset.sum_coe_sort,
      Finset.sum_insert (by simp [hAB_ne, hAC_ne]), Finset.sum_pair hBC_ne, ← add_assoc]
  have hA_sp : vA ∈ triangleComplex.space :=
    triangleComplex.convexHull_subset_space hA_face
      (simplexRelInterior_subset_convexHull _ hA_int)
  have hAB_sp : midAB ∈ triangleComplex.space :=
    triangleComplex.convexHull_subset_space hAB_face
      (simplexRelInterior_subset_convexHull _ hAB_int)
  have hBary_sp : bary ∈ triangleComplex.space :=
    triangleComplex.convexHull_subset_space hABC_face
      (simplexRelInterior_subset_convexHull _ hBary_int)
  refine ⟨hA_sp, hAB_sp, hBary_sp, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val ((X.faceMap_eq_iff ⟨vA, hA_sp⟩ ⟨_, hA_face⟩).2 hA_int)
  · exact congrArg Subtype.val ((X.faceMap_eq_iff ⟨midAB, hAB_sp⟩ ⟨_, hAB_face⟩).2 hAB_int)
  · exact congrArg Subtype.val ((X.faceMap_eq_iff ⟨bary, hBary_sp⟩ ⟨_, hABC_face⟩).2 hBary_int)

/-- **Joint non-vacuity witness** on the non-degenerate 2-simplex `triangleComplex`:
the reachability formula `γ(p₀, p₁)` is satisfiable at vertex `a` on one polyhedral valuation of
`triangleComplex` and falsified at `a` on another, and `PLR ⊢ γ(p₀, p₁) → ◇ p₀` is valid over all
polyhedra. -/
theorem polyhedral_reachability_witness :
    let φ : Formula (Fin 2) := (Formula.atom (0 : Fin 2)).reach (Formula.atom 1)
    (∃ (X : PolyhedralModel 3 (Fin 2)) (x : X.complex.space), X.Sat x φ) ∧
    (∃ (X : PolyhedralModel 3 (Fin 2)) (x : X.complex.space), ¬ X.Sat x φ) ∧
    (∀ (n : ℕ) (X : PolyhedralModel n (Fin 2)), X.Valid (φ.imp (Formula.atom 0).diamond)) := by
  let φ : Formula (Fin 2) := (Formula.atom (0 : Fin 2)).reach (Formula.atom 1)
  let X₀ : PolyhedralModel 3 (Fin 2) :=
    { complex := triangleComplex
      finite_faces := triangleComplex_faces_finite
      val := fun _ => ∅ }
  obtain ⟨hA_sp, _, hBary_sp, hA_eq, _, hBary_eq⟩ := triangle_faceMap_examples X₀ rfl
  let vA := triangleVerts 0
  let vB := triangleVerts 1
  let vC := triangleVerts 2
  let bary : EuclideanSpace ℝ (Fin 3) := (3 : ℝ)⁻¹ • vA + (3 : ℝ)⁻¹ • vB + (3 : ℝ)⁻¹ • vC
  let σA : triangleComplex.faces := X₀.faceMap ⟨vA, hA_sp⟩
  let σABC : triangleComplex.faces := X₀.faceMap ⟨bary, hBary_sp⟩
  have hle : σA ≤ σABC := by
    change σA.1 ⊆ σABC.1
    rw [hA_eq, hBary_eq]
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  refine ⟨?_, ?_, ?_⟩
  · -- Witness `X₁`: `p₀` and `p₁` hold on `σABC`, so `vA ⊨ γ(p₀, p₁)`.
    let X₁ : PolyhedralModel 3 (Fin 2) :=
      { complex := triangleComplex
        finite_faces := triangleComplex_faces_finite
        val := fun _ => {σABC} }
    have hfaceA : X₁.faceMap ⟨vA, hA_sp⟩ = σA :=
      (X₁.faceMap_eq_iff ⟨vA, hA_sp⟩ σA).2 (X₀.mem_relInterior_faceMap ⟨vA, hA_sp⟩)
    refine ⟨X₁, ⟨vA, hA_sp⟩, ?_⟩
    rw [X₁.sat_iff_kripkeCompanion ⟨vA, hA_sp⟩ φ, hfaceA]
    dsimp only [φ]
    rw [AlexandroffModel.sat_reach]
    refine ⟨σABC, ?_, by
      rw [AlexandroffModel.sat_atom, X₁.kripkeCompanion_val]
      exact Set.mem_singleton σABC⟩
    rw [AlexandroffModel.reachRel_iff_preorderReachRel]
    exact .base (by
      rw [AlexandroffModel.mem_eval, AlexandroffModel.sat_atom, X₁.kripkeCompanion_val]
      exact Set.mem_singleton σABC) hle le_rfl
  · -- Counter-witness `X₀`: `p₀` and `p₁` are empty, so `vA ⊭ γ(p₀, p₁)`.
    refine ⟨X₀, ⟨vA, hA_sp⟩, ?_⟩
    rw [X₀.sat_iff_kripkeCompanion ⟨vA, hA_sp⟩ φ]
    dsimp only [φ]
    rw [AlexandroffModel.sat_reach]
    rintro ⟨_, _, hsat⟩
    rw [AlexandroffModel.sat_atom, X₀.kripkeCompanion_val] at hsat
    exact hsat
  · -- Soundness of `PLR ⊢ γ(p₀, p₁) → ◇ p₀` across all polyhedra.
    have hprov : Provable .PLR (φ.imp (Formula.atom 0).diamond) := Provable.reach_imp_diamond _ _
    have hiff : Provable .PLR (φ.imp (Formula.atom 0).diamond) ↔
        ∀ (n : ℕ) (X : PolyhedralModel n (Fin 2)), X.Valid (φ.imp (Formula.atom 0).diamond) :=
      (plr_complete_tfae.{0, 0} (φ.imp (Formula.atom 0).diamond)).out 1 3
    exact hiff.1 hprov

end ExamplesAndWitnesses

end Papers.arxiv_2406_16056

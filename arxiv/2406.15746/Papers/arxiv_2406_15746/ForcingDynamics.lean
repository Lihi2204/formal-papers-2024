module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15746.Defs

/-!
# Partial-Colouring Extendability, Forcing Dynamics, and SOL Characterization

This module formalizes the extendability, immediate and eventual forcing dynamics, computable
parallel forcing closure, maximal-unforced-extension characterization (Proposition, lines
1160–1163), and second-order logic (`SOL`) formulation for $3$-colouring forcing from Section 3.5
(`Polynomials for partial colourings`, lines 932–970 and
1147–1199) of Graham Farr and Kerri Morgan, *Graph polynomials: some questions on the edge*
(`arXiv:2406.15746v1`), under standard Lean axioms.

## Main declarations

* `IsExtendable`, `isExtendable_iff_exists_coloring`, `IsExtendable.isPartialColoring`,
  `isExtendable_empty_iff`: extendability of partial $q$-assignments to proper $q$-colourings.
* `neighborColors`, `IsImmediatelyForced`, `forceStep`,
  `assign_eq_forceStep_of_isImmediatelyForced`,
  `exists_uniquely_determined_not_immediatelyForced`: immediate $q$-forcing, single-step forcing
  extensions $f; v$, uniqueness of forced colours, and non-reversibility witness.
* `ForcesTo`, `EventuallyForces`, `ForcesColoring`,
  `forcesColoring_iff_forall_eventuallyForces`,
  `forcesColoring_iff_no_nontotal_unforced_subextension`: eventual $q$-forcing derivations and
  the maximal-unforced-subextension characterization.
* `nbColorsOpt`, `stepOpt`, `forceClose`, `IsProperTotalOpt`,
  `forcesColoring_iff_isProperTotalOpt_forceClose`: computable parallel forcing closure on finite
  graphs.
* `PaperPrintedForcingCondition`, `PaperPrintedSOLCondition`,
  `paperPrintedSOLCondition_iff_paperPrintedForcingCondition`, `forcesColoring_three_iff_sol`,
  `exists_forcesColoring_with_nontotal_unforced_extension`,
  `exists_not_forcesColoring_without_nontotal_extension`: the SOL formulation of forced
  $3$-colourings and counterexamples to the unguarded reading of the Proposition on line 1160.

## Source correspondence

Source file: `gph-polys-qns-on-edge-v3.1.tex`
(Section 3.5, lines 932–970 and 1147–1199).

## Formalization Notes

* **Proposition and SOL formula (Section 3.5, lines 1160–1195 of `arXiv:2406.15746v1`)**:
  lines 1186 and 1188 write $E$ in place of the vertex set $V$, and the unguarded quantification
  over arbitrary extensions $g \ge f$ fails in both directions when $g$ is either improper or
  choices outside a forcing chain create deadlocked non-total proper extensions
  (`exists_not_forcesColoring_without_nontotal_extension`,
  `exists_forcesColoring_with_nontotal_unforced_extension`). Restricting $g$ to sub-extensions
  $f \le g \le h$ below a proper total $q$-colouring $h$ restores exact equivalence
  (`forcesColoring_iff_no_nontotal_unforced_subextension`, `forcesColoring_three_iff_sol`).
-/

@[expose] public section

open Set Function
open scoped symmDiff

namespace Papers.arxiv_2406_15746

universe u

/-! ### 1. Extendability, Immediate Forcing, Eventual Forcing, and Parallel Closure -/

section Forcing

variable {V : Type u} {q : ℕ}

/-- A partial $q$-assignment `f` of `G` is $q$-extendable if a total proper $q$-colouring extends
`f` (line 937). -/
def IsExtendable (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) : Prop :=
  ∃ g : PartialColorAssignment V q, f ≤ g ∧ g.IsTotal ∧ SimpleGraph.IsPartialColoring G g

/-- Unfolding characterization of `IsExtendable`. -/
theorem isExtendable_def (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) :
    IsExtendable G f ↔
      ∃ g : PartialColorAssignment V q, f ≤ g ∧ g.IsTotal ∧ SimpleGraph.IsPartialColoring G g :=
  Iff.rfl

/-- `IsExtendable G f` holds iff some `col : G.Coloring (Fin q)` extends `f`. -/
theorem isExtendable_iff_exists_coloring (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) :
    IsExtendable G f ↔ ∃ col : G.Coloring (Fin q), f ≤ PartialAssignment.total col := by
  refine ⟨fun ⟨g, hfg, htot, hgcol⟩ ↦ ?_, fun ⟨col, hcol⟩ ↦
    ⟨PartialAssignment.total col, hcol, PartialAssignment.isTotal_total col,
      SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ hadj _ _ ↦ col.valid hadj⟩⟩
  refine ⟨_root_.SimpleGraph.Coloring.mk (PartialAssignment.totalEquiv ⟨g, htot⟩)
    fun {u v} hadj ↦ SimpleGraph.isPartialColoring_iff_adj_ne.mp hgcol hadj
      (htot.symm ▸ mem_univ u) (htot.symm ▸ mem_univ v), ?_⟩
  convert hfg; exact PartialAssignment.ext_assign htot.symm fun _ _ ↦ rfl

/-- Every $q$-extendable partial assignment is a partial $q$-colouring of `G`. -/
theorem IsExtendable.isPartialColoring {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} (h : IsExtendable G f) : SimpleGraph.IsPartialColoring G f :=
  let ⟨_, hfg, _, hgcol⟩ := h; SimpleGraph.IsPartialColoring.of_le hgcol hfg

/-- If `f` is not a partial $q$-colouring of `G`, then `f` is not $q$-extendable (line 967). -/
theorem not_isExtendable_of_not_isPartialColoring {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} (hf : ¬ SimpleGraph.IsPartialColoring G f) :
    ¬ IsExtendable G f := fun h ↦ hf h.isPartialColoring

/-- The empty partial $q$-assignment is $q$-extendable iff `G` is $q$-colourable. -/
theorem isExtendable_empty_iff (G : _root_.SimpleGraph V) (q : ℕ) :
    IsExtendable G (PartialAssignment.empty : PartialColorAssignment V q) ↔
      Nonempty (G.Coloring (Fin q)) := by
  rw [isExtendable_iff_exists_coloring]
  exact ⟨fun ⟨col, _⟩ ↦ ⟨col⟩, fun ⟨col⟩ ↦ ⟨col, PartialAssignment.empty_le _⟩⟩

/-- Finite set of colours assigned by `f` to `G`-neighbours of `v` in `f.dom`. -/
noncomputable def neighborColors (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) (v : V) : Finset (Fin q) :=
  (Set.toFinite {c : Fin q |
    ∃ w : V, G.Adj v w ∧ ∃ hw : w ∈ f.dom, f.assign ⟨w, hw⟩ = c}).toFinset

/-- Membership characterization of `neighborColors G f v`. -/
@[simp, grind =]
theorem mem_neighborColors_iff {G : _root_.SimpleGraph V} {f : PartialColorAssignment V q} {v : V}
    {c : Fin q} :
    c ∈ neighborColors G f v ↔
      ∃ w : V, G.Adj v w ∧ ∃ hw : w ∈ f.dom, f.assign ⟨w, hw⟩ = c := Set.Finite.mem_toFinset _

/-- `neighborColors G f v` is monotone in `f` with respect to `≤`. -/
theorem neighborColors_mono {G : _root_.SimpleGraph V} {f g : PartialColorAssignment V q}
    (hfg : f ≤ g) (v : V) : neighborColors G f v ⊆ neighborColors G g v := fun _ hc ↦ by
  obtain ⟨w, ha, hw, hcw⟩ := mem_neighborColors_iff.mp hc
  exact mem_neighborColors_iff.mpr ⟨w, ha, hfg.1 hw, (hfg.2 ⟨w, hw⟩).trans hcw⟩

/-- `v ∉ f.dom` is immediately $q$-forced by `f` if `1 ≤ q` and its coloured neighbours display
`q - 1` distinct colours (lines 939–942). -/
def IsImmediatelyForced (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) (v : V) :
    Prop :=
  1 ≤ q ∧ v ∉ f.dom ∧ (neighborColors G f v).card = q - 1

/-- Unfolding characterization of `IsImmediatelyForced`. -/
theorem isImmediatelyForced_def (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q)
    (v : V) :
    IsImmediatelyForced G f v ↔ 1 ≤ q ∧ v ∉ f.dom ∧ (neighborColors G f v).card = q - 1 := Iff.rfl

/-- When `IsImmediatelyForced G f v`, a unique colour in `Fin q` avoids `neighborColors G f v`. -/
theorem existsUnique_notMem_neighborColors_of_isImmediatelyForced {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v) :
    ∃! c : Fin q, c ∉ neighborColors G f v := by
  obtain ⟨hq, _, hcard⟩ := hfv
  have hs : (Finset.univ \ neighborColors G f v).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard]; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs
  exact ⟨c, (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2, fun c' hc' ↦
    Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c', hc'⟩)⟩

/-- Single-step extension `f;v` extending `f` to `insert v f.dom` with the unique unused colour. -/
noncomputable def forceStep (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) (v : V) :
    PartialColorAssignment V q :=
  @dite _ (∃ c : Fin q, c ∉ neighborColors G f v) (Classical.propDecidable _)
    (fun h ↦ { dom := insert v f.dom
               assign := fun u ↦ @dite _ (u.1 ∈ f.dom) (Classical.propDecidable _)
                 (fun hu ↦ f.assign ⟨u.1, hu⟩) (fun _ ↦ h.choose) })
    (fun _ ↦ f)

/-- When `IsImmediatelyForced G f v`, `(forceStep G f v).dom = insert v f.dom`. -/
theorem dom_forceStep_of_forced {G : _root_.SimpleGraph V} {f : PartialColorAssignment V q}
    {v : V} (hfv : IsImmediatelyForced G f v) : (forceStep G f v).dom = insert v f.dom := by
  obtain ⟨c, hc, _⟩ := existsUnique_notMem_neighborColors_of_isImmediatelyForced hfv
  have hex : ∃ c : Fin q, c ∉ neighborColors G f v := ⟨c, hc⟩
  rw [forceStep, dite_eq_left hex]

/-- Every single-step forcing extension satisfies `f ≤ forceStep G f v`. -/
theorem le_forceStep (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) (v : V) :
    f ≤ forceStep G f v := by
  by_cases hex : ∃ c : Fin q, c ∉ neighborColors G f v
  · rw [forceStep, dite_eq_left hex]
    exact ⟨fun _ hu ↦ mem_insert_of_mem v hu, fun u ↦ dite_eq_left u.2⟩
  · rw [forceStep, dite_eq_right hex]

/-- On `u ∈ f.dom`, `forceStep G f v` agrees with `f`. -/
theorem forceStep_assign_of_mem_dom {G : _root_.SimpleGraph V} {f : PartialColorAssignment V q}
    {v : V} (hfv : IsImmediatelyForced G f v) {u : V} (hu : u ∈ f.dom) :
    (forceStep G f v).assign ⟨u, (dom_forceStep_of_forced hfv).symm ▸ Or.inr hu⟩ =
      f.assign ⟨u, hu⟩ := (le_forceStep G f v).2 ⟨u, hu⟩

/-- The colour assigned to `v` by `forceStep G f v` avoids `neighborColors G f v`. -/
theorem forceStep_assign_self_notMem_neighborColors {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v) :
    (forceStep G f v).assign ⟨v, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩ ∉
      neighborColors G f v := by
  obtain ⟨c, hc, _⟩ := existsUnique_notMem_neighborColors_of_isImmediatelyForced hfv
  have hex : ∃ c : Fin q, c ∉ neighborColors G f v := ⟨c, hc⟩
  have hstep : forceStep G f v =
      { dom := insert v f.dom
        assign := fun u ↦ @dite _ (u.1 ∈ f.dom) (Classical.propDecidable _)
          (fun hu ↦ f.assign ⟨u.1, hu⟩) (fun _ ↦ hex.choose) } := by
    rw [forceStep, dite_eq_left hex]
  have hopt := congr_arg (fun p ↦ PartialAssignment.toOptionEquiv V (Fin q) p v) hstep
  rw [PartialAssignment.toOptionEquiv_apply_of_mem
      ((dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl),
    PartialAssignment.toOptionEquiv_apply_of_mem (mem_insert v f.dom)] at hopt
  rw [(Option.some_injective _ hopt).trans (dite_eq_right hfv.2.1)]; exact hex.choose_spec

/-- Any colour `c ∉ neighborColors G f v` equals `(forceStep G f v).assign ⟨v, ...⟩`. -/
theorem forceStep_assign_self_eq_of_notMem {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v) {c : Fin q}
    (hc : c ∉ neighborColors G f v) :
    (forceStep G f v).assign ⟨v, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩ = c := by
  obtain ⟨_, _, huniq⟩ := existsUnique_notMem_neighborColors_of_isImmediatelyForced hfv
  exact (huniq _ (forceStep_assign_self_notMem_neighborColors hfv)).trans (huniq c hc).symm

/-- Single-step forcing preserves properness of partial colourings. -/
theorem isPartialColoring_forceStep {G : _root_.SimpleGraph V} {f : PartialColorAssignment V q}
    {v : V} (hf : SimpleGraph.IsPartialColoring G f) (hfv : IsImmediatelyForced G f v) :
    SimpleGraph.IsPartialColoring G (forceStep G f v) := by
  rw [SimpleGraph.isPartialColoring_iff_adj_ne] at hf ⊢
  intro x y hadj hx hy
  have hself := forceStep_assign_self_notMem_neighborColors hfv
  have hx' : x = v ∨ x ∈ f.dom := by simpa [dom_forceStep_of_forced hfv] using hx
  have hy' : y = v ∨ y ∈ f.dom := by simpa [dom_forceStep_of_forced hfv] using hy
  rcases hx' with rfl | hxf <;> rcases hy' with rfl | hyf
  · exact (G.loopless.irrefl _ hadj).elim
  · intro heq; apply hself
    rw [← (forceStep_assign_of_mem_dom hfv hyf).symm.trans heq.symm]
    exact mem_neighborColors_iff.mpr ⟨y, hadj, hyf, rfl⟩
  · intro heq; apply hself
    rw [← (forceStep_assign_of_mem_dom hfv hxf).symm.trans heq]
    exact mem_neighborColors_iff.mpr ⟨x, hadj.symm, hxf, rfl⟩
  · rw [forceStep_assign_of_mem_dom hfv hxf, forceStep_assign_of_mem_dom hfv hyf]
    exact hf hadj hxf hyf

/-- If `IsImmediatelyForced G f v` and proper `g` extends `f` with `v ∈ g.dom`, then
`forceStep G f v ≤ g`. -/
theorem forceStep_le_of_isPartialColoring {G : _root_.SimpleGraph V}
    {f g : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v) (hfg : f ≤ g)
    (hgcol : SimpleGraph.IsPartialColoring G g) (hv : v ∈ g.dom) : forceStep G f v ≤ g := by
  have hdom : (forceStep G f v).dom ⊆ g.dom := by
    rw [dom_forceStep_of_forced hfv]; exact insert_subset hv hfg.1
  refine ⟨hdom, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases (by simpa [dom_forceStep_of_forced hfv] using hx : x = v ∨ x ∈ f.dom) with rfl | hxf
  · refine (forceStep_assign_self_eq_of_notMem hfv fun hmem ↦ ?_).symm
    obtain ⟨w, hadj, hw, hcw⟩ := mem_neighborColors_iff.mp hmem
    exact SimpleGraph.isPartialColoring_iff_adj_ne.mp hgcol hadj (hdom hx) (hfg.1 hw)
      (hcw.symm.trans (hfg.2 ⟨w, hw⟩).symm)
  · rw [forceStep_assign_of_mem_dom hfv hxf]; exact hfg.2 ⟨x, hxf⟩

/-- **Uniqueness of immediately forced colours** (lines 952–953): in every proper $q$-colouring
extension `g` of `f`, an immediately forced vertex `v` takes `(forceStep G f v).assign`. -/
theorem assign_eq_forceStep_of_isImmediatelyForced {G : _root_.SimpleGraph V}
    {f g : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v) (hfg : f ≤ g)
    (hgtot : g.IsTotal) (hgcol : SimpleGraph.IsPartialColoring G g) :
    g.assign ⟨v, hgtot.symm ▸ mem_univ v⟩ =
      (forceStep G f v).assign ⟨v, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩ :=
  (forceStep_le_of_isPartialColoring hfv hfg hgcol (hgtot.symm ▸ mem_univ v)).2
    ⟨v, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩

/-- `G.Coloring (Fin q)` corollary of `assign_eq_forceStep_of_isImmediatelyForced`. -/
theorem coloring_eq_forceStep_of_isImmediatelyForced {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v)
    {col : G.Coloring (Fin q)} (hcol : f ≤ PartialAssignment.total col) :
    col v = (forceStep G f v).assign ⟨v, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩ :=
  assign_eq_forceStep_of_isImmediatelyForced hfv hcol (PartialAssignment.isTotal_total col)
    (SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ hadj _ _ ↦ col.valid hadj)

/-- **Counterexample to the converse of immediate forcing** (lines 953–954): on a $5$-vertex graph
with $q = 3$ and `f.dom = {0}`, vertex `3` takes colour `0` in all proper $3$-colouring extensions
of `f`, yet `¬ IsImmediatelyForced G f 3`. -/
theorem exists_uniquely_determined_not_immediatelyForced :
    ∃ (G : _root_.SimpleGraph (Fin 5)) (f : PartialColorAssignment (Fin 5) 3),
      f.dom.ncard = 1 ∧ IsExtendable G f ∧
      (∀ col : G.Coloring (Fin 3), f ≤ PartialAssignment.total col → col 3 = 0) ∧
      ¬ IsImmediatelyForced G f 3 := by
  let G : _root_.SimpleGraph (Fin 5) :=
    _root_.SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(3, 4)}
  let f : PartialColorAssignment (Fin 5) 3 := { dom := {0}, assign := fun _ ↦ 0 }
  refine ⟨G, f, by simp [f], (isExtendable_iff_exists_coloring _ _).mpr
    ⟨_root_.SimpleGraph.Coloring.mk ![0, 1, 2, 0, 1] fun {u v} h ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [G],
      ⟨fun _ _ ↦ mem_univ _, fun ⟨u, hu⟩ ↦ by
        simp only [f, mem_singleton_iff] at hu; subst hu; rfl⟩⟩,
    fun col hcol ↦ ?_, fun hforced ↦ ?_⟩
  · have hc0 : col 0 = 0 := hcol.2 ⟨0, by simp [f]⟩
    have h01 := col.valid (by simp [G] : G.Adj 0 1)
    have h02 := col.valid (by simp [G] : G.Adj 0 2)
    have h12 := col.valid (by simp [G] : G.Adj 1 2)
    have h13 := col.valid (by simp [G] : G.Adj 1 3)
    have h23 := col.valid (by simp [G] : G.Adj 2 3)
    generalize col 0 = c0, col 1 = c1, col 2 = c2, col 3 = c3 at hc0 h01 h02 h12 h13 h23
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> simp_all
  · have hemp : neighborColors G f 3 = ∅ := by
      ext c; simp only [mem_neighborColors_iff, f, mem_singleton_iff, Finset.notMem_empty,
        iff_false, not_exists, not_and]; rintro w hadj rfl _; simp [G] at hadj
    have := hforced.2.2; rw [hemp, Finset.card_empty] at this; omega

/-- Inductive reflexive-transitive closure of single-step forcing `h ↦ forceStep G h v`. -/
inductive ForcesTo (G : _root_.SimpleGraph V) :
    PartialColorAssignment V q → PartialColorAssignment V q → Prop
  | refl (f : PartialColorAssignment V q) : ForcesTo G f f
  | step {f g : PartialColorAssignment V q} {v : V}
      (hfg : ForcesTo G f g) (hv : IsImmediatelyForced G g v) :
      ForcesTo G f (forceStep G g v)

/-- Transitivity of `ForcesTo G`. -/
theorem ForcesTo.trans {G : _root_.SimpleGraph V} {f g h : PartialColorAssignment V q}
    (hfg : ForcesTo G f g) (hgh : ForcesTo G g h) : ForcesTo G f h := by
  induction hgh with
  | refl => exact hfg
  | step _ hv ih => exact ForcesTo.step ih hv

/-- If `ForcesTo G f g`, then `f ≤ g`. -/
theorem ForcesTo.le {G : _root_.SimpleGraph V} {f g : PartialColorAssignment V q}
    (hfg : ForcesTo G f g) : f ≤ g := by
  induction hfg with
  | refl => exact le_rfl
  | step _ _ ih => exact ih.trans (le_forceStep G _ _)

/-- Forcing derivations preserve properness of partial colourings. -/
theorem ForcesTo.isPartialColoring {G : _root_.SimpleGraph V} {f g : PartialColorAssignment V q}
    (hf : SimpleGraph.IsPartialColoring G f) (hfg : ForcesTo G f g) :
    SimpleGraph.IsPartialColoring G g := by
  induction hfg with
  | refl => exact hf
  | step _ hv ih => exact isPartialColoring_forceStep ih hv

/-- If `ForcesTo G f g` and proper `h` extends `f` with `g.dom ⊆ h.dom`, then `g ≤ h`. -/
theorem ForcesTo.le_of_isPartialColoring {G : _root_.SimpleGraph V}
    {f g h : PartialColorAssignment V q} (hfg : ForcesTo G f g) (hfh : f ≤ h)
    (hhcol : SimpleGraph.IsPartialColoring G h) (hdom : g.dom ⊆ h.dom) : g ≤ h := by
  induction hfg with
  | refl => exact hfh
  | @step g' v _ hv ih =>
    exact forceStep_le_of_isPartialColoring hv (ih ((le_forceStep G g' v).1.trans hdom)) hhcol
      (hdom ((dom_forceStep_of_forced hv).symm ▸ Or.inl rfl))

/-- Vertex `v` is eventually $q$-forced by `f` if some forcing derivation from `f` colours `v`. -/
def EventuallyForces (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) (v : V) : Prop :=
  ∃ g : PartialColorAssignment V q, ForcesTo G f g ∧ v ∈ g.dom

/-- Partial $q$-assignment `f` forces a $q$-colouring of `G` if a forcing derivation from `f`
reaches a total proper $q$-colouring of `G`. -/
def ForcesColoring (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) : Prop :=
  ∃ g : PartialColorAssignment V q, ForcesTo G f g ∧ g.IsTotal ∧ SimpleGraph.IsPartialColoring G g

/-- Unfolding characterization of `ForcesColoring`. -/
theorem forcesColoring_def (G : _root_.SimpleGraph V) (f : PartialColorAssignment V q) :
    ForcesColoring G f ↔
      ∃ g : PartialColorAssignment V q,
        ForcesTo G f g ∧ g.IsTotal ∧ SimpleGraph.IsPartialColoring G g := Iff.rfl

/-- Every partial assignment forcing a $q$-colouring is $q$-extendable. -/
theorem ForcesColoring.isExtendable {G : _root_.SimpleGraph V} {f : PartialColorAssignment V q}
    (hf : ForcesColoring G f) : IsExtendable G f :=
  let ⟨g, hfg, htot, hgcol⟩ := hf; ⟨g, hfg.le, htot, hgcol⟩

/-- Every partial assignment forcing a $q$-colouring is a partial $q$-colouring. -/
theorem ForcesColoring.isPartialColoring {G : _root_.SimpleGraph V} {f : PartialColorAssignment V q}
    (hf : ForcesColoring G f) : SimpleGraph.IsPartialColoring G f :=
  hf.isExtendable.isPartialColoring

/-- If `f` is not $q$-extendable, then `f` cannot force a $q$-colouring of `G` (lines 968–969). -/
theorem not_forcesColoring_of_not_isExtendable {G : _root_.SimpleGraph V}
    {f : PartialColorAssignment V q} (hf : ¬ IsExtendable G f) : ¬ ForcesColoring G f :=
  fun h ↦ hf h.isExtendable

/-- Properness equivalence: `ForcesColoring G f` iff `f` is proper and forces a total assignment. -/
theorem forcesColoring_iff_isPartialColoring_and_exists_total {G : _root_.SimpleGraph V}
    (f : PartialColorAssignment V q) :
    ForcesColoring G f ↔
      SimpleGraph.IsPartialColoring G f ∧
        ∃ g : PartialColorAssignment V q, ForcesTo G f g ∧ g.IsTotal :=
  ⟨fun ⟨g, hfg, htot, hgcol⟩ ↦ ⟨SimpleGraph.IsPartialColoring.of_le hgcol hfg.le, g, hfg, htot⟩,
   fun ⟨hf, g, hfg, htot⟩ ↦ ⟨g, hfg, htot, hfg.isPartialColoring hf⟩⟩

private theorem isImmediatelyForced_of_between {G : _root_.SimpleGraph V}
    {f g h : PartialColorAssignment V q} {v : V} (hfv : IsImmediatelyForced G f v)
    (hfg : f ≤ g) (hgh : g ≤ h) (hhcol : SimpleGraph.IsPartialColoring G h)
    (hv_g : v ∉ g.dom) (hv_h : v ∈ h.dom) : IsImmediatelyForced G g v := by
  refine ⟨hfv.1, hv_g, ?_⟩
  have h1 : q - 1 ≤ (neighborColors G g v).card :=
    hfv.2.2 ▸ Finset.card_le_card (neighborColors_mono hfg v)
  have hsub : neighborColors G g v ⊆ Finset.univ.erase (h.assign ⟨v, hv_h⟩) := fun c hc ↦ by
    obtain ⟨w, hadj, hw, hcw⟩ := mem_neighborColors_iff.mp hc
    refine Finset.mem_erase.mpr ⟨fun heq ↦ SimpleGraph.isPartialColoring_iff_adj_ne.mp hhcol
      hadj hv_h (hgh.1 hw) (((hgh.2 ⟨w, hw⟩).trans (hcw.trans heq)).symm), Finset.mem_univ c⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  omega

private theorem ForcesTo.exists_step_of_not_subset {G : _root_.SimpleGraph V}
    {f h : PartialColorAssignment V q} (hfh : ForcesTo G f h) {D : Set V}
    (hfD : f.dom ⊆ D) (nhhD : ¬ h.dom ⊆ D) :
    ∃ (g' : PartialColorAssignment V q) (v : V),
      ForcesTo G f g' ∧ IsImmediatelyForced G g' v ∧ g'.dom ⊆ D ∧ v ∉ D := by
  induction hfh with
  | refl => exact (nhhD hfD).elim
  | @step g' v hfg' hv ih =>
    by_cases hg'D : g'.dom ⊆ D
    · exact ⟨g', v, hfg', hv, hg'D, fun hvD ↦
        nhhD (by rw [dom_forceStep_of_forced hv]; exact insert_subset hvD hg'D)⟩
    · exact ih hg'D

private theorem forcesColoring_of_step_available {G : _root_.SimpleGraph V} [Finite V]
    {f h : PartialColorAssignment V q} (hfh : f ≤ h) (hhtot : h.IsTotal)
    (hhcol : SimpleGraph.IsPartialColoring G h)
    (hstep : ∀ g, ForcesTo G f g → g ≤ h → ¬ g.IsTotal →
      ∃ v ∉ g.dom, IsImmediatelyForced G g v) :
    ForcesColoring G f := by
  suffices ∀ (k : ℕ) (g : PartialColorAssignment V q),
      (Set.univ \ g.dom).ncard ≤ k → ForcesTo G f g → g ≤ h → ForcesColoring G f from
    this _ f le_rfl (ForcesTo.refl f) hfh
  intro k
  induction k with
  | zero =>
    intro g hk hfg hgh
    exact ⟨g, hfg, Subset.antisymm (subset_univ _)
      (Set.sdiff_eq_empty.mp ((ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hk))),
      SimpleGraph.IsPartialColoring.of_le hhcol hgh⟩
  | succ k ih =>
    intro g hk hfg hgh
    by_cases hgtot : g.IsTotal
    · exact ⟨g, hfg, hgtot, SimpleGraph.IsPartialColoring.of_le hhcol hgh⟩
    · obtain ⟨v, hvg, hv⟩ := hstep g hfg hgh hgtot
      have hdiff : Set.univ \ (forceStep G g v).dom = (Set.univ \ g.dom) \ {v} := by
        rw [dom_forceStep_of_forced hv]; ext x; simp [and_comm]
      have hvd : v ∈ Set.univ \ g.dom := ⟨mem_univ v, hvg⟩
      have hpos : 0 < (Set.univ \ g.dom).ncard := (ncard_pos (Set.toFinite _)).mpr ⟨v, hvd⟩
      have hle' : (Set.univ \ (forceStep G g v).dom).ncard ≤ k := by
        rw [hdiff, ncard_sdiff (singleton_subset_iff.mpr hvd) (Set.toFinite _), ncard_singleton]
        omega
      exact ih _ hle' (ForcesTo.step hfg hv)
        (forceStep_le_of_isPartialColoring hv hgh hhcol (hhtot.symm ▸ mem_univ v))

/-- On finite `V`, an extendable `f` forces a $q$-colouring iff every vertex is eventually
forced. -/
theorem forcesColoring_iff_forall_eventuallyForces {G : _root_.SimpleGraph V} [Finite V]
    {f : PartialColorAssignment V q} (hext : IsExtendable G f) :
    ForcesColoring G f ↔ ∀ v : V, EventuallyForces G f v := by
  refine ⟨fun ⟨g, hfg, htot, _⟩ v ↦ ⟨g, hfg, htot.symm ▸ mem_univ v⟩, fun hall ↦ ?_⟩
  rcases hext with ⟨h, hfh, hhtot, hhcol⟩
  refine forcesColoring_of_step_available hfh hhtot hhcol fun g hfg hgh hntot ↦ ?_
  obtain ⟨v₀, _, hv₀g⟩ := not_subset.mp fun hs ↦ hntot (Subset.antisymm (subset_univ _) hs)
  obtain ⟨k, hfk, hv₀k⟩ := hall v₀
  obtain ⟨g', v, hfg', hv, hg'g, hvg⟩ :=
    hfk.exists_step_of_not_subset hfg.le.1 fun hs ↦ hv₀g (hs hv₀k)
  have hg'h := hfg'.le_of_isPartialColoring hfh hhcol (hg'g.trans hgh.1)
  exact ⟨v, hvg, isImmediatelyForced_of_between hv
    ⟨hg'g, fun u ↦ (hgh.2 ⟨u.1, hg'g u.2⟩).symm.trans (hg'h.2 u)⟩ hgh hhcol hvg
    (hhtot.symm ▸ mem_univ v)⟩

/-- **Repaired Maximal-Unforced-Extension Characterization** (cf. Proposition, lines 1160–1175):
`f` forces a $q$-colouring of `G` iff there is a proper $q$-colouring `h` extending `f` with no
non-total sub-extension `g` (`f ≤ g ≤ h`) whose uncoloured vertices are all unforced. -/
theorem forcesColoring_iff_no_nontotal_unforced_subextension {G : _root_.SimpleGraph V} [Finite V]
    (f : PartialColorAssignment V q) :
    ForcesColoring G f ↔
      ∃ h : PartialColorAssignment V q,
        f ≤ h ∧ h.IsTotal ∧ SimpleGraph.IsPartialColoring G h ∧
        ¬ ∃ g : PartialColorAssignment V q,
          f ≤ g ∧ g ≤ h ∧ ¬ g.IsTotal ∧ ∀ v ∉ g.dom, ¬ IsImmediatelyForced G g v := by
  constructor
  · rintro ⟨h, hfh, hhtot, hhcol⟩
    refine ⟨h, hfh.le, hhtot, hhcol, fun ⟨g, hfg, hgh, hntot, hunf⟩ ↦ ?_⟩
    obtain ⟨g', v, hfg', hv, hg'g, hvg⟩ := hfh.exists_step_of_not_subset hfg.1
      fun hs ↦ hntot (Subset.antisymm (subset_univ _) (hhtot ▸ hs))
    have hg'h := hfg'.le_of_isPartialColoring hfh.le hhcol (hg'g.trans hgh.1)
    exact hunf v hvg (isImmediatelyForced_of_between hv
      ⟨hg'g, fun u ↦ (hgh.2 ⟨u.1, hg'g u.2⟩).symm.trans (hg'h.2 u)⟩ hgh hhcol hvg
      (hhtot.symm ▸ mem_univ v))
  · rintro ⟨h, hfh, hhtot, hhcol, hno⟩
    refine forcesColoring_of_step_available hfh hhtot hhcol fun g hfg hgh hntot ↦ ?_
    by_contra hall; push Not at hall; exact hno ⟨g, hfg.le, hgh, hntot, hall⟩

/-! #### Computable Parallel Forcing Closure (Decision Procedure on Finite Graphs) -/

/-- Computable `Finset` of neighbour colours of `v` under an `Option`-valued partial assignment
`φ : V → Option (Fin q)` on a finite graph `G`. -/
def nbColorsOpt [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) (v : V) : Finset (Fin q) :=
  Finset.univ.biUnion fun w ↦ if G.Adj v w then (φ w).toFinset else ∅

/-- Unfolding characterization of `nbColorsOpt`. -/
theorem nbColorsOpt_def [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) (v : V) :
    nbColorsOpt G φ v =
      Finset.univ.biUnion fun w ↦ if G.Adj v w then (φ w).toFinset else ∅ := rfl

/-- `nbColorsOpt G φ v` coincides with `neighborColors G` on `(toOptionEquiv V (Fin q)).symm φ`. -/
theorem nbColorsOpt_eq_neighborColors [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (φ : V → Option (Fin q)) (v : V) :
    nbColorsOpt G φ v =
      neighborColors G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) v := by
  ext c; simp only [nbColorsOpt, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_neighborColors_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, ha, hw, hc⟩ ↦ ⟨w, by
    rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim, Option.mem_toFinset]
    exact (Option.some_get hw).symm.trans (congr_arg some hc)⟩⟩
  split_ifs at hw with ha
  · have hφ : φ w = some c := Option.mem_toFinset.mp hw
    have hwd : w ∈ ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ).dom := by simp [hφ]
    exact ⟨w, ha, hwd, Option.some_injective _ ((Option.some_get hwd).trans hφ)⟩
  · simp at hw

/-- One synchronous parallel round of immediate $q$-forcing on `φ : V → Option (Fin q)`. -/
def stepOpt [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) (v : V) : Option (Fin q) :=
  match φ v with
  | some c => some c
  | none =>
    if 1 ≤ q ∧ (nbColorsOpt G φ v).card = q - 1 then
      (List.finRange q).find? fun c ↦ decide (c ∉ nbColorsOpt G φ v)
    else none

/-- Unfolding characterization of `stepOpt`. -/
theorem stepOpt_def [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) (v : V) :
    stepOpt G φ v =
      match φ v with
      | some c => some c
      | none =>
        if 1 ≤ q ∧ (nbColorsOpt G φ v).card = q - 1 then
          (List.finRange q).find? fun c ↦ decide (c ∉ nbColorsOpt G φ v)
        else none := rfl

/-- Iterated parallel forcing closure `(stepOpt G)^[|V|] φ` on a finite graph `G`. -/
def forceClose [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) : V → Option (Fin q) :=
  (stepOpt G)^[Fintype.card V] φ

/-- Unfolding characterization of `forceClose`. -/
theorem forceClose_def [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) :
    forceClose G φ = (stepOpt G)^[Fintype.card V] φ := rfl

/-- Predicate stating that `ψ : V → Option (Fin q)` is total and proper on `G`. -/
def IsProperTotalOpt (G : _root_.SimpleGraph V) {q : ℕ} (ψ : V → Option (Fin q)) : Prop :=
  (∀ v : V, (ψ v).isSome) ∧ ∀ u v : V, G.Adj u v → ψ u ≠ ψ v

/-- Unfolding characterization of `IsProperTotalOpt`. -/
theorem isProperTotalOpt_def (G : _root_.SimpleGraph V) {q : ℕ} (ψ : V → Option (Fin q)) :
    IsProperTotalOpt G ψ ↔ (∀ v : V, (ψ v).isSome) ∧ ∀ u v : V, G.Adj u v → ψ u ≠ ψ v := Iff.rfl

/-- Decidability of `IsProperTotalOpt G ψ` on finite graphs with decidable adjacency. -/
instance instDecidableIsProperTotalOpt [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (ψ : V → Option (Fin q)) : Decidable (IsProperTotalOpt G ψ) :=
  instDecidableAnd

private lemma stepOpt_of_forced [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} {φ : V → Option (Fin q)} {v : V}
    (hfv : IsImmediatelyForced G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) v) :
    stepOpt G φ v =
      some ((forceStep G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) v).assign
        ⟨v, (dom_forceStep_of_forced hfv).symm ▸ Or.inl rfl⟩) := by
  have hnone : φ v = none := by
    cases h : φ v with | none => rfl | some _ => exact (hfv.2.1 (by simp [h])).elim
  have hnb := nbColorsOpt_eq_neighborColors G φ v
  have hcond : 1 ≤ q ∧ (nbColorsOpt G φ v).card = q - 1 := ⟨hfv.1, hnb.symm ▸ hfv.2.2⟩
  have hst : stepOpt G φ v = (List.finRange q).find? fun c ↦ decide (c ∉ nbColorsOpt G φ v) := by
    simp [stepOpt, hnone, hcond]
  rw [hst]
  obtain ⟨c₀, hc₀, _⟩ := existsUnique_notMem_neighborColors_of_isImmediatelyForced hfv
  have hex : ∃ c ∈ List.finRange q, decide (c ∉ nbColorsOpt G φ v) = true :=
    ⟨c₀, List.mem_finRange c₀, decide_eq_true (hnb.symm ▸ hc₀)⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hPa : a ∉ neighborColors G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) v :=
    hnb ▸ of_decide_eq_true (List.find?_some (p := fun c ↦ decide (c ∉ nbColorsOpt G φ v)) ha)
  rw [ha, forceStep_assign_self_eq_of_notMem hfv hPa]

private lemma le_stepOpt [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (φ : V → Option (Fin q)) :
    (PartialAssignment.toOptionEquiv V (Fin q)).symm φ ≤
      (PartialAssignment.toOptionEquiv V (Fin q)).symm (stepOpt G φ) := by
  have hdom : ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ).dom ⊆
      ((PartialAssignment.toOptionEquiv V (Fin q)).symm (stepOpt G φ)).dom := fun v hv ↦ by
    cases h : φ v with | none => simp [h] at hv | some c => simp [stepOpt, h]
  refine ⟨hdom, fun ⟨v, hv⟩ ↦ Option.some_injective _ ?_⟩
  cases h : φ v with
  | none => simp [h] at hv
  | some c =>
    have hst : stepOpt G φ v = some c := by simp [stepOpt, h]
    exact (Option.some_get (hdom hv)).trans (hst.trans (h.symm.trans (Option.some_get hv).symm))

private lemma stepOpt_le_of_proper [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} {φ : V → Option (Fin q)} {h : PartialColorAssignment V q}
    (hle : (PartialAssignment.toOptionEquiv V (Fin q)).symm φ ≤ h) (hht : h.IsTotal)
    (hhc : SimpleGraph.IsPartialColoring G h) :
    (PartialAssignment.toOptionEquiv V (Fin q)).symm (stepOpt G φ) ≤ h := by
  refine ⟨fun _ _ ↦ hht.symm ▸ mem_univ _, fun ⟨v, hv⟩ ↦ ?_⟩
  cases hφ : φ v with
  | some c =>
    have hvd : v ∈ ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ).dom := by simp [hφ]
    have hst : stepOpt G φ v = some c := by simp [stepOpt, hφ]
    refine (hle.2 ⟨v, hvd⟩).trans (Option.some_injective _ ?_)
    exact (Option.some_get hvd).trans (hφ.trans (hst.symm.trans (Option.some_get hv).symm))
  | none =>
    have hnb := nbColorsOpt_eq_neighborColors G φ v
    have hcond : 1 ≤ q ∧ (nbColorsOpt G φ v).card = q - 1 := by
      by_contra hn; simp [stepOpt, hφ, hn] at hv
    have hfv : IsImmediatelyForced G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) v :=
      ⟨hcond.1, by simp [hφ], hnb ▸ hcond.2⟩
    have hst := stepOpt_of_forced G hfv
    have ha := assign_eq_forceStep_of_isImmediatelyForced hfv hle hht hhc
    exact ha.trans (Option.some_injective _ (hst.symm.trans (Option.some_get hv).symm))

/-- Parallel forcing stabilizes after at most `Fintype.card V` rounds. -/
theorem stepOpt_iterate_stationary [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (φ : V → Option (Fin q)) :
    ∀ m, Fintype.card V ≤ m → (stepOpt G)^[m] φ = forceClose G φ := by
  let e := PartialAssignment.toOptionEquiv V (Fin q)
  have hmono : ∀ k, (e.symm ((stepOpt G)^[k] φ)).dom ⊆ (e.symm ((stepOpt G)^[k + 1] φ)).dom :=
    fun k ↦ by rw [Function.iterate_succ_apply']; exact (le_stepOpt G _).1
  have hfix : ∀ k, (stepOpt G)^[k + 1] φ = (stepOpt G)^[k] φ →
      ∀ j, (stepOpt G)^[k + j] φ = (stepOpt G)^[k] φ := fun k hk j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' (stepOpt G) k φ, hk]
  have hgrow : ∀ k, (stepOpt G)^[k + 1] φ = (stepOpt G)^[k] φ ∨
      (e.symm ((stepOpt G)^[k] φ)).dom.ncard < (e.symm ((stepOpt G)^[k + 1] φ)).dom.ncard := by
    intro k
    by_cases hdom : (e.symm ((stepOpt G)^[k] φ)).dom = (e.symm ((stepOpt G)^[k + 1] φ)).dom
    · left; apply e.symm.injective
      have hle : e.symm ((stepOpt G)^[k] φ) ≤ e.symm ((stepOpt G)^[k + 1] φ) := by
        rw [Function.iterate_succ_apply']; exact le_stepOpt G _
      exact PartialAssignment.ext_assign hdom.symm fun v hv ↦ hle.2 ⟨v, hdom.symm ▸ hv⟩
    · right
      exact ncard_lt_ncard ⟨hmono k, fun hs ↦ hdom (Subset.antisymm (hmono k) hs)⟩ (Set.toFinite _)
  have hex : ∃ k ≤ Fintype.card V, (stepOpt G)^[k + 1] φ = (stepOpt G)^[k] φ := by
    by_contra hno; push Not at hno
    have hlb : ∀ k ≤ Fintype.card V + 1, k ≤ (e.symm ((stepOpt G)^[k] φ)).dom.ncard := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt := (hgrow k).resolve_left (hno k (by omega))
        have := ih (by omega); omega
    have hle : (e.symm ((stepOpt G)^[Fintype.card V + 1] φ)).dom.ncard ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← ncard_univ (α := V)]
      exact ncard_le_ncard (subset_univ _) (Set.toFinite _)
    have := hlb (Fintype.card V + 1) le_rfl; omega
  obtain ⟨k, hk, hfk⟩ := hex
  intro m hm
  have h1 := hfix k hfk (m - k); rw [Nat.add_sub_of_le (hk.trans hm)] at h1
  have h2 := hfix k hfk (Fintype.card V - k); rw [Nat.add_sub_of_le hk] at h2
  exact h1.trans h2.symm

/-- `ForcesColoring G` on `(toOptionEquiv V (Fin q)).symm φ` holds iff the parallel closure
`forceClose G φ` is total and proper (`IsProperTotalOpt G (forceClose G φ)`). -/
theorem forcesColoring_iff_isProperTotalOpt_forceClose [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (φ : V → Option (Fin q)) :
    ForcesColoring G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) ↔
      IsProperTotalOpt G (forceClose G φ) := by
  let e := PartialAssignment.toOptionEquiv V (Fin q)
  have hiter_le : ∀ k, e.symm φ ≤ e.symm ((stepOpt G)^[k] φ) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_stepOpt G _)
  constructor
  · intro hf
    rw [forcesColoring_iff_no_nontotal_unforced_subextension] at hf
    obtain ⟨h, hfh, hht, hhc, hno⟩ := hf
    have hle : ∀ k, e.symm ((stepOpt G)^[k] φ) ≤ h := fun k ↦ by
      induction k with
      | zero => exact hfh
      | succ k ih => rw [Function.iterate_succ_apply']; exact stepOpt_le_of_proper G ih hht hhc
    have htot : (e.symm (forceClose G φ)).IsTotal := by
      by_contra hnt
      have hfix : (stepOpt G)^[Fintype.card V + 1] φ = forceClose G φ :=
        stepOpt_iterate_stationary G φ (Fintype.card V + 1) (Nat.le_succ _)
      apply hno ⟨e.symm (forceClose G φ), hiter_le _, hle _, hnt, fun v hv hfv ↦ ?_⟩
      have hst := stepOpt_of_forced G hfv
      have hv' : (stepOpt G (forceClose G φ) v).isSome := by rw [hst]; rfl
      have : stepOpt G (forceClose G φ) = forceClose G φ := by
        simpa [forceClose, Function.iterate_succ_apply'] using hfix
      rw [this] at hv'; exact hv hv'
    have heq : e.symm (forceClose G φ) = h :=
      PartialAssignment.ext_assign (htot.trans hht.symm) fun v hv ↦ ((hle _).2 ⟨v, hv⟩).symm
    have hdom_all : ∀ v : V, v ∈ (e.symm (forceClose G φ)).dom := fun v ↦ htot.symm ▸ mem_univ v
    refine ⟨fun v ↦ hdom_all v, fun u v ha he ↦ ?_⟩
    have hne := SimpleGraph.isPartialColoring_iff_adj_ne.mp (heq.symm ▸ hhc) ha (hdom_all u)
      (hdom_all v)
    exact hne (Option.some_injective _ ((Option.some_get (hdom_all u)).trans
      (he.trans (Option.some_get (hdom_all v)).symm)))
  · rintro ⟨htot, hprop⟩
    let h := e.symm (forceClose G φ)
    have hht : h.IsTotal := Set.eq_univ_iff_forall.mpr htot
    have hhc : SimpleGraph.IsPartialColoring G h :=
      SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun u v ha hu hv he ↦
        hprop u v ha ((Option.some_get hu).symm.trans
          ((congr_arg some he).trans (Option.some_get hv)))
    have hle : ∀ k, e.symm ((stepOpt G)^[k] φ) ≤ h := fun k ↦ by
      induction k with
      | zero => exact hiter_le _
      | succ k ih => rw [Function.iterate_succ_apply']; exact stepOpt_le_of_proper G ih hht hhc
    refine forcesColoring_of_step_available (hiter_le _) hht hhc fun g hfg hgh hnt ↦ ?_
    have hex : ∃ k, (e.symm ((stepOpt G)^[k] φ)).dom ⊆ g.dom ∧
        ¬ (e.symm ((stepOpt G)^[k + 1] φ)).dom ⊆ g.dom := by
      by_contra hall; push Not at hall
      have hsub : ∀ k, (e.symm ((stepOpt G)^[k] φ)).dom ⊆ g.dom := fun k ↦ by
        induction k with | zero => exact hfg.le.1 | succ k ih => exact hall k ih
      exact hnt (Subset.antisymm (subset_univ _) (hht ▸ hsub (Fintype.card V)))
    obtain ⟨k, hsubk, hnsub⟩ := hex
    obtain ⟨v, hv1, hvg⟩ := not_subset.mp hnsub
    have hv0 : v ∉ (e.symm ((stepOpt G)^[k] φ)).dom := fun h0 ↦ hvg (hsubk h0)
    have hnone : (stepOpt G)^[k] φ v = none := by
      cases h' : (stepOpt G)^[k] φ v with
      | none => rfl
      | some c => exact (hv0 (by change (((stepOpt G)^[k] φ v).isSome = true); rw [h']; rfl)).elim
    have hcond : 1 ≤ q ∧ (nbColorsOpt G ((stepOpt G)^[k] φ) v).card = q - 1 := by
      by_contra hn; rw [Function.iterate_succ_apply'] at hv1; simp [e, stepOpt, hnone, hn] at hv1
    have hfv : IsImmediatelyForced G (e.symm ((stepOpt G)^[k] φ)) v :=
      ⟨hcond.1, hv0, (nbColorsOpt_eq_neighborColors G _ v) ▸ hcond.2⟩
    exact ⟨v, hvg, isImmediatelyForced_of_between hfv
      ⟨hsubk, fun u ↦ (hgh.2 ⟨u.1, hsubk u.2⟩).symm.trans ((hle k).2 u)⟩ hgh hhc hvg
      (hht.symm ▸ mem_univ v)⟩

end Forcing

/-! ### 2. SOL Characterization (`q = 3`) and Sharp Proposition Counterexamples -/

section SOLCharacterization

variable {V : Type u}

/-- The unguarded extension condition printed in Section 3.5, line 1162. -/
def PaperPrintedForcingCondition (G : _root_.SimpleGraph V) {q : ℕ}
    (f : PartialColorAssignment V q) : Prop :=
  ¬ ∃ g : PartialColorAssignment V q,
    f ≤ g ∧ ¬ g.IsTotal ∧ ∀ v ∉ g.dom, ¬ IsImmediatelyForced G g v

/-- The SOL disjoint-triple formula in Section 3.5, lines 1180–1195 (with `E` corrected to `V`). -/
def PaperPrintedSOLCondition (G : _root_.SimpleGraph V)
    (C : {C : Fin 3 → Set V // Pairwise (Disjoint on C)}) : Prop :=
  ¬ ∃ D : {D : Fin 3 → Set V // Pairwise (Disjoint on D)},
    (∀ i : Fin 3, C.1 i ⊆ D.1 i) ∧ (⋃ i : Fin 3, D.1 i) ≠ Set.univ ∧
    ∀ v ∈ Set.univ \ (⋃ i : Fin 3, D.1 i),
      (∀ i : Fin 3, ∃ w ∈ D.1 i, G.Adj v w) ∨
      ∃ i j : Fin 3, i < j ∧ ∀ w : V, G.Adj v w → w ∉ D.1 i ∪ D.1 j

private lemma fin3_card_ne_two_iff (S : Finset (Fin 3)) :
    S.card ≠ 2 ↔ (∀ i : Fin 3, i ∈ S) ∨ ∃ i j : Fin 3, i < j ∧ i ∉ S ∧ j ∉ S := by
  revert S; decide

private lemma not_forced_tuple_iff (G : _root_.SimpleGraph V)
    (D : {D : Fin 3 → Set V // Pairwise (Disjoint on D)}) :
    (∀ v ∉ ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm D).dom,
      ¬ IsImmediatelyForced G ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm D) v) ↔
    ∀ v ∈ Set.univ \ (⋃ i : Fin 3, D.1 i),
      (∀ i : Fin 3, ∃ w ∈ D.1 i, G.Adj v w) ∨
      ∃ i j : Fin 3, i < j ∧ ∀ w : V, G.Adj v w → w ∉ D.1 i ∪ D.1 j := by
  have hnb : ∀ (v : V) (i : Fin 3),
      i ∈ neighborColors G ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm D) v ↔
        ∃ w ∈ D.1 i, G.Adj v w := fun v i ↦ by
    rw [mem_neighborColors_iff]
    refine ⟨fun ⟨w, ha, hw, hc⟩ ↦ ⟨w, (PartialAssignment.colorClass_equivDisjointTuple_symm D i) ▸
      ⟨hw, hc⟩, ha⟩, fun ⟨w, hwD, ha⟩ ↦ ?_⟩
    obtain ⟨hw, hc⟩ := PartialAssignment.mem_colorClass_iff.mp
      ((PartialAssignment.colorClass_equivDisjointTuple_symm D i).symm ▸ hwD)
    exact ⟨w, ha, hw, hc⟩
  simp only [PartialAssignment.dom_equivDisjointTuple_symm, mem_sdiff, mem_univ, true_and,
    isImmediatelyForced_def, Nat.reduceLeDiff, true_and]
  refine forall₂_congr fun v hv ↦ ?_
  rw [not_and, imp_iff_right hv, ← Ne.eq_def, fin3_card_ne_two_iff]
  simp only [hnb, mem_union, not_or]
  refine or_congr Iff.rfl (exists₂_congr fun i j ↦ and_congr_right fun _ ↦ ?_)
  exact ⟨fun ⟨hi, hj⟩ w ha ↦ ⟨fun h ↦ hi ⟨w, h, ha⟩, fun h ↦ hj ⟨w, h, ha⟩⟩,
    fun h ↦ ⟨fun ⟨w, hw, ha⟩ ↦ (h w ha).1 hw, fun ⟨w, hw, ha⟩ ↦ (h w ha).2 hw⟩⟩

/-- Equivalence between `PaperPrintedSOLCondition` and `PaperPrintedForcingCondition` under
`PartialAssignment.equivDisjointTuple`. -/
theorem paperPrintedSOLCondition_iff_paperPrintedForcingCondition (G : _root_.SimpleGraph V)
    (C : {C : Fin 3 → Set V // Pairwise (Disjoint on C)}) :
    PaperPrintedSOLCondition G C ↔
      PaperPrintedForcingCondition G ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm C) := by
  let e := PartialAssignment.equivDisjointTuple V (Fin 3)
  refine not_congr ⟨fun ⟨D, hsub, hnu, hunf⟩ ↦ ⟨e.symm D,
    PartialAssignment.le_iff_forall_colorClass_subset.mpr fun i ↦ by simpa [e] using hsub i,
    by rwa [PartialAssignment.isTotal_iff, PartialAssignment.dom_equivDisjointTuple_symm],
    (not_forced_tuple_iff G D).mpr hunf⟩, fun ⟨g, hfg, hnt, hunf⟩ ↦ ?_⟩
  refine ⟨e g, fun i ↦ by
      simpa [e] using PartialAssignment.le_iff_forall_colorClass_subset.mp hfg i,
    by change (⋃ i, g.colorClass i) ≠ Set.univ; rw [g.iUnion_colorClass_eq_dom]
       exact PartialAssignment.isTotal_iff.not.mp hnt,
    (not_forced_tuple_iff G (e g)).mp (by simpa [e] using hunf)⟩

/-- **Repaired SOL Characterization for `q = 3`** (cf. Section 3.5, lines 1180–1195). -/
theorem forcesColoring_three_iff_sol (G : _root_.SimpleGraph V) [Finite V]
    (C : {C : Fin 3 → Set V // Pairwise (Disjoint on C)}) :
    ForcesColoring G ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm C) ↔
      ∃ H : {H : Fin 3 → Set V // Pairwise (Disjoint on H)},
        (∀ i : Fin 3, C.1 i ⊆ H.1 i) ∧ (⋃ i : Fin 3, H.1 i) = Set.univ ∧
        (∀ i : Fin 3, SimpleGraph.IsProperColorClass G (H.1 i)) ∧
        ¬ ∃ D : {D : Fin 3 → Set V // Pairwise (Disjoint on D)},
          (∀ i : Fin 3, C.1 i ⊆ D.1 i) ∧ (∀ i : Fin 3, D.1 i ⊆ H.1 i) ∧
          (⋃ i : Fin 3, D.1 i) ≠ Set.univ ∧
          ∀ v ∈ Set.univ \ (⋃ i : Fin 3, D.1 i),
            (∀ i : Fin 3, ∃ w ∈ D.1 i, G.Adj v w) ∨
            ∃ i j : Fin 3, i < j ∧ ∀ w : V, G.Adj v w → w ∉ D.1 i ∪ D.1 j := by
  let e := PartialAssignment.equivDisjointTuple V (Fin 3)
  rw [forcesColoring_iff_no_nontotal_unforced_subextension]
  refine ⟨fun ⟨h, hfh, hht, hhcol, hno⟩ ↦ ⟨e h,
    fun i ↦ by simpa [e] using PartialAssignment.le_iff_forall_colorClass_subset.mp hfh i,
    by change (⋃ i, h.colorClass i) = Set.univ; rw [h.iUnion_colorClass_eq_dom]; exact hht,
    fun i ↦ hhcol i, fun ⟨D, hCD, hDH, hnu, hunf⟩ ↦ hno ⟨e.symm D,
      PartialAssignment.le_iff_forall_colorClass_subset.mpr fun i ↦ by simpa [e] using hCD i,
      PartialAssignment.le_iff_forall_colorClass_subset.mpr fun i ↦ by simpa [e] using hDH i,
      by rwa [PartialAssignment.isTotal_iff, PartialAssignment.dom_equivDisjointTuple_symm],
      (not_forced_tuple_iff G D).mpr hunf⟩⟩,
    fun ⟨H, hCH, hHu, hHp, hno⟩ ↦ ⟨e.symm H,
      PartialAssignment.le_iff_forall_colorClass_subset.mpr fun i ↦ by simpa [e] using hCH i,
      by rwa [PartialAssignment.isTotal_iff, PartialAssignment.dom_equivDisjointTuple_symm],
      fun i ↦ by rw [PartialAssignment.colorClass_equivDisjointTuple_symm]; exact hHp i,
      fun ⟨g, hfg, hgh, hnt, hunf⟩ ↦ hno ⟨e g,
        fun i ↦ by simpa [e] using PartialAssignment.le_iff_forall_colorClass_subset.mp hfg i,
        fun i ↦ by simpa [e] using PartialAssignment.le_iff_forall_colorClass_subset.mp hgh i,
        by change (⋃ i, g.colorClass i) ≠ Set.univ; rw [g.iUnion_colorClass_eq_dom]
           exact PartialAssignment.isTotal_iff.not.mp hnt,
        (not_forced_tuple_iff G (e g)).mp (by simpa [e] using hunf)⟩⟩⟩

private def diamondGraphFour : _root_.SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦
    h (h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelDiamondGraphFour : DecidableRel diamondGraphFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

/-- **Counterexample to the forward implication of Proposition (line 1160)**: on the $4$-vertex
diamond $K_4 - \{0, 3\}$ with $q = 3$, `{0 ↦ 0, 1 ↦ 1}` forces a $3$-colouring, yet its proper
non-total extension `{0 ↦ 0, 1 ↦ 1, 3 ↦ 2}` forces no vertex outside `{0, 1, 3}`. -/
theorem exists_forcesColoring_with_nontotal_unforced_extension :
    ∃ (G : _root_.SimpleGraph (Fin 4)) (f : PartialColorAssignment (Fin 4) 3),
      ForcesColoring G f ∧ ¬ PaperPrintedForcingCondition G f := by
  let φf : Fin 4 → Option (Fin 3) := ![some 0, some 1, none, none]
  let φg : Fin 4 → Option (Fin 3) := ![some 0, some 1, none, some 2]
  let e := PartialAssignment.toOptionEquiv (Fin 4) (Fin 3)
  have hsub : (e.symm φf).dom ⊆ (e.symm φg).dom := fun v hv ↦ by
    fin_cases v <;> simp_all [e, φf, φg]
  have hfc : IsProperTotalOpt diamondGraphFour (forceClose diamondGraphFour φf) := by decide
  have hcard2 : (nbColorsOpt diamondGraphFour φg 2).card = 3 := by decide
  refine ⟨diamondGraphFour, e.symm φf,
    (forcesColoring_iff_isProperTotalOpt_forceClose diamondGraphFour φf).mpr hfc,
    fun hc ↦ hc ⟨e.symm φg, ⟨hsub, fun ⟨v, hv⟩ ↦ Option.some_injective _ ?_⟩,
      fun ht ↦ by
        have h2 : (2 : Fin 4) ∈ (e.symm φg).dom := ht.symm ▸ mem_univ 2
        simp [e, φg] at h2,
      fun v hv hfv ↦ ?_⟩⟩
  · have hfg_eq : φg v = φf v := by fin_cases v <;> simp_all [e, φf, φg]
    exact (Option.some_get (hsub hv)).trans (hfg_eq.trans (Option.some_get hv).symm)
  · have hnb := nbColorsOpt_eq_neighborColors diamondGraphFour φg v
    have hc := hfv.2.2; rw [← hnb] at hc
    fin_cases v
    · exact hv (by simp [e, φg])
    · exact hv (by simp [e, φg])
    · change (nbColorsOpt diamondGraphFour φg 2).card = 3 - 1 at hc; omega
    · exact hv (by simp [e, φg])

/-- **Counterexample to the backward implication of Proposition (line 1160)**: on $K_2$ with
$q = 2$, total improper `{0 ↦ 0, 1 ↦ 0}` has no non-total extension yet fails `ForcesColoring`. -/
theorem exists_not_forcesColoring_without_nontotal_extension :
    ∃ (G : _root_.SimpleGraph (Fin 2)) (f : PartialColorAssignment (Fin 2) 2),
      PaperPrintedForcingCondition G f ∧ ¬ ForcesColoring G f := by
  let f : PartialColorAssignment (Fin 2) 2 := { dom := Set.univ, assign := fun _ ↦ 0 }
  refine ⟨⊤, f, fun ⟨_, hfg, hnt, _⟩ ↦ hnt (Subset.antisymm (subset_univ _) hfg.1),
    fun hf ↦ SimpleGraph.isPartialColoring_iff_adj_ne.mp hf.isPartialColoring
      (by decide : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1) (mem_univ 0) (mem_univ 1) rfl⟩

end SOLCharacterization

end Papers.arxiv_2406_15746

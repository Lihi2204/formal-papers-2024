module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Papers.arxiv_2401_06095.DiagramSurgery
public import Papers.arxiv_2401_06095.StackingMonoid

/-!
# Free Chromatic Algebra, Chromatic Relations, and the Chromatic Algebra

This module formalizes the free chromatic algebra $\mathcal{F}_n$, the chromatic relations (1),
(2), and (3), the two-sided chromatic ideal $I_n$, the $n$th-order chromatic algebra
$\mathcal{C}_n = \mathcal{F}_n / I_n$, vanishing of diagrams with a $1$-valent inner vertex,
derived isolated-vertex and circle evaluations for $n \ge 1$, and the literal versus repaired $B_n$
comparison for Ethan Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic
Algebra* (`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `FreeChromaticAlgebra`, `freeDiagramElem`, `freeChromaticBasis`, and
  `not_module_finite_freeChromaticAlgebra`: the monoid algebra $\mathcal{F}_n =
  \mathbb{C}((Q))[\mathcal{G}_n]$, its diagram basis, and infinite-dimensionality for every $n$.
* `ChromaticRelStep`, `ChromaticAlgebra`, `chromaticQuotientAlgHom`, `chromaticIdeal`, and
  `diagramClass`: the chromatic relation generator, quotient algebra $\mathcal{C}_n$, quotient
  homomorphism, two-sided ideal $I_n$, and monoid map $\mathcal{G}_n \to \mathcal{C}_n$.
* `diagramClass_eq_zero_of_hasOneValentInnerVertex`: vanishing in $\mathcal{C}_n$ of any diagram
  containing a $1$-valent inner vertex.
* `diagramClass_addIsolatedVertex` and `diagramClass_addCircle`: for $n \ge 1$, adjoining an
  isolated zero-valent vertex preserves the class in $\mathcal{C}_n$, and adjoining a vertexless
  circle multiplies the class by $Q - 1$.
* `instInfiniteHasNoInnerEdges` and `not_linearIndependent_hasNoInnerEdges`: infiniteness and
  linear dependence in $\mathcal{C}_n$ ($n \ge 1$) of the literal no-inner-edges subtype.

## Source correspondence

* `arXiv:2401.06095v1`, Section 2.4:
  $\mathcal{F}_n$ and its infinite-dimensionality.
* `arXiv:2401.06095v1`, Section 3.1: chromatic relations
  (1), (2), and (3), ideal $I_n$, and quotient algebra $\mathcal{C}_n$.
* `arXiv:2401.06095v1`, Section 3.2: derived $1$-valent inner-vertex vanishing relation (4).
* `arXiv:2401.06095v1`, Section 3.3: comparison between `HasNoInnerEdges` and `IsBasisDiagram`.

## Formalization Notes

* Section 3.3 defines $B_n$ literally as diagrams without inner edges (`HasNoInnerEdges`), which is
  infinite (`instInfiniteHasNoInnerEdges`) and linearly dependent in $\mathcal{C}_n$ for $n \ge 1$
  (`not_linearIndependent_hasNoInnerEdges`) because adding a zero-valent isolated vertex preserves
  `HasNoInnerEdges` and the class in $\mathcal{C}_n$.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Free Chromatic Algebra $\mathcal{F}_n$ -/

/-- The free $n$th-order chromatic algebra $\mathcal{F}_n = \mathbb{C}((Q))[\mathcal{G}_n]$,
realized as the monoid algebra of `ChromaticDiagram n` over `ChromaticField`. -/
abbrev FreeChromaticAlgebra (n : ℕ) : Type 1 :=
  MonoidAlgebra ChromaticField (ChromaticDiagram n)

/-- Canonical multiplicative embedding $\mathcal{G}_n \to \mathcal{F}_n$ sending each chromatic
diagram `G` to `MonoidAlgebra.single G 1`. -/
noncomputable def freeDiagramElem (n : ℕ) : ChromaticDiagram n →* FreeChromaticAlgebra n :=
  MonoidAlgebra.of ChromaticField (ChromaticDiagram n)

theorem freeDiagramElem_apply (n : ℕ) (G : ChromaticDiagram n) :
    freeDiagramElem n G = MonoidAlgebra.single G 1 := by rfl

/-- Standard `ChromaticField`-linear basis of `FreeChromaticAlgebra n` indexed by
`ChromaticDiagram n`. -/
noncomputable def freeChromaticBasis (n : ℕ) :
    Module.Basis (ChromaticDiagram n) ChromaticField (FreeChromaticAlgebra n) :=
  MonoidAlgebra.basis (ChromaticDiagram n) ChromaticField

@[simp]
theorem freeChromaticBasis_apply (n : ℕ) (G : ChromaticDiagram n) :
    freeChromaticBasis n G = freeDiagramElem n G := by rfl

/-- The free chromatic algebra $\mathcal{F}_n$ is infinite-dimensional over $\mathbb{C}((Q))$ for
every order `n : ℕ`. -/
theorem not_module_finite_freeChromaticAlgebra (n : ℕ) :
    ¬ Module.Finite ChromaticField (FreeChromaticAlgebra n) := fun _ ↦ by
  have : Finite (ChromaticDiagram n) := Module.Finite.finite_basis (freeChromaticBasis n)
  exact not_finite (ChromaticDiagram n)

/-! ### 2. Chromatic Relations, Ideal $I_n$, and Quotient Algebra $\mathcal{C}_n$ -/

/-- One-step generator relation on `FreeChromaticAlgebra n` encoding the three chromatic relations:
(1) non-loop inner-edge contraction minus deletion $G = G / e - G \setminus e$,
(2) loop inner-edge evaluation $G = (Q - 1) (G \setminus e)$, and
(3) deleting a $2$-valent inner vertex (forming either a closed circle or a merged edge). -/
inductive ChromaticRelStep (n : ℕ) :
    FreeChromaticAlgebra n → FreeChromaticAlgebra n → Prop
  /-- Relation (1): for a non-loop inner edge `{d, d'}`, $G = G / e - G \setminus e$. -/
  | nonLoopEdge (G : PreDiagram n) (d d' : G.D)
      (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hnl : ¬ G.rot.SameCycle d d') :
      ChromaticRelStep n (freeDiagramElem n (ChromaticDiagram.mk G))
        (freeDiagramElem n (ChromaticDiagram.mk (G.contractNonLoopInnerEdge d d' hrev)) -
          freeDiagramElem n (ChromaticDiagram.mk (G.deleteNonLoopInnerEdge d d' hrev)))
  /-- Relation (2): for a loop inner edge `{d, d'}`, $G = (Q - 1) (G \setminus e)$. -/
  | loopEdge (G : PreDiagram n) (d d' : G.D)
      (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hloop : G.rot.SameCycle d d') :
      ChromaticRelStep n (freeDiagramElem n (ChromaticDiagram.mk G))
        ((chromaticQ - 1) •
          freeDiagramElem n (ChromaticDiagram.mk (G.deleteLoopInnerEdge d d' hrev)))
  /-- Relation (3) (loop case): deleting a $2$-valent inner vertex whose two darts form a
  self-loop yields a closed vertexless circle. -/
  | twoValentLoop (G : PreDiagram n) (d₁ d₂ : G.D) (hne : d₁ ≠ d₂)
      (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
      (hrev : G.edgeRev (Sum.inr d₁) = Sum.inr d₂) :
      ChromaticRelStep n (freeDiagramElem n (ChromaticDiagram.mk G))
        (freeDiagramElem n (ChromaticDiagram.mk (G.smoothTwoValentLoop d₁ d₂ hrev)))
  /-- Relation (3) (non-loop case): deleting a $2$-valent inner vertex merges its two incident
  edges. -/
  | twoValentEdge (G : PreDiagram n) (d₁ d₂ : G.D) (hne : d₁ ≠ d₂)
      (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
      (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
      ChromaticRelStep n (freeDiagramElem n (ChromaticDiagram.mk G))
        (freeDiagramElem n
          (ChromaticDiagram.mk (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop)))

/-- The $n$th-order chromatic algebra $\mathcal{C}_n = \mathcal{F}_n / I_n$ over
$\mathbb{C}((Q))$. -/
abbrev ChromaticAlgebra (n : ℕ) : Type 1 :=
  RingQuot (ChromaticRelStep n)

/-- Canonical surjective $\mathbb{C}((Q))$-algebra homomorphism $\mathcal{F}_n \to
\mathcal{C}_n$. -/
noncomputable def chromaticQuotientAlgHom (n : ℕ) :
    FreeChromaticAlgebra n →ₐ[ChromaticField] ChromaticAlgebra n :=
  RingQuot.mkAlgHom ChromaticField (ChromaticRelStep n)

theorem chromaticQuotientAlgHom_def (n : ℕ) :
    chromaticQuotientAlgHom n = RingQuot.mkAlgHom ChromaticField (ChromaticRelStep n) := by rfl

/-- Surjectivity of `chromaticQuotientAlgHom n`. -/
theorem chromaticQuotientAlgHom_surjective (n : ℕ) :
    Function.Surjective (chromaticQuotientAlgHom n) :=
  RingQuot.mkAlgHom_surjective ChromaticField (ChromaticRelStep n)

/-- The two-sided chromatic ideal $I_n \triangleleft \mathcal{F}_n$ generated by the chromatic
relations, realized via the ring congruence `RingQuot.ringCon (ChromaticRelStep n)`. -/
noncomputable def chromaticIdeal (n : ℕ) : TwoSidedIdeal (FreeChromaticAlgebra n) :=
  TwoSidedIdeal.ofRingCon (RingQuot.ringCon (ChromaticRelStep n))

/-- Two elements of $\mathcal{F}_n$ have equal images in $\mathcal{C}_n$ if and only if their
difference lies in `chromaticIdeal n`. -/
theorem chromaticQuotientAlgHom_eq_iff_sub_mem {n : ℕ} {x y : FreeChromaticAlgebra n} :
    chromaticQuotientAlgHom n x = chromaticQuotientAlgHom n y ↔ x - y ∈ chromaticIdeal n := by
  rw [← TwoSidedIdeal.rel_iff]
  change chromaticQuotientAlgHom n x = chromaticQuotientAlgHom n y ↔
    RingQuot.ringCon (ChromaticRelStep n) x y
  constructor
  · intro h
    let g : FreeChromaticAlgebra n →+* (RingQuot.ringCon (ChromaticRelStep n)).Quotient :=
      (RingQuot.ringCon (ChromaticRelStep n)).mk'
    have hg : ∀ ⦃a b⦄, ChromaticRelStep n a b → g a = g b :=
      fun _ _ hr ↦ Quotient.sound (Relation.EqvGen.rel _ _ (RingQuot.Rel.of hr))
    let f : ChromaticAlgebra n →+* (RingQuot.ringCon (ChromaticRelStep n)).Quotient :=
      RingQuot.lift ⟨g, hg⟩
    have hmk : ∀ z, chromaticQuotientAlgHom n z = RingQuot.mkRingHom (ChromaticRelStep n) z :=
      fun z ↦ DFunLike.congr_fun (RingQuot.mkAlgHom_coe ChromaticField (ChromaticRelStep n)) z
    have hf : ∀ z, f (chromaticQuotientAlgHom n z) = g z := fun z ↦
      (congrArg f (hmk z)).trans (RingQuot.lift_mkRingHom_apply g hg z)
    exact Quotient.exact ((hf x).symm.trans ((congrArg f h).trans (hf y)))
  · intro h
    induction h with
    | rel _ _ hab =>
      induction hab with
      | of hr => exact RingQuot.mkAlgHom_rel ChromaticField hr
      | add_left _ ih => simp only [map_add, ih]
      | mul_left _ ih => simp only [map_mul, ih]
      | mul_right _ ih => simp only [map_mul, ih]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Multiplicative homomorphism $\mathcal{G}_n \to \mathcal{C}_n$ sending each chromatic diagram to
its class in the chromatic algebra. -/
noncomputable def diagramClass (n : ℕ) : ChromaticDiagram n →* ChromaticAlgebra n :=
  (chromaticQuotientAlgHom n).toMonoidHom.comp (freeDiagramElem n)

theorem diagramClass_apply (n : ℕ) (G : ChromaticDiagram n) :
    diagramClass n G = chromaticQuotientAlgHom n (freeDiagramElem n G) := by rfl

theorem diagramClass_one (n : ℕ) : diagramClass n 1 = 1 := map_one _

@[simp]
theorem diagramClass_verticalIdentity (n : ℕ) :
    diagramClass n (ChromaticDiagram.verticalIdentity n) = 1 := map_one _

@[simp]
theorem diagramClass_mul {n : ℕ} (a b : ChromaticDiagram n) :
    diagramClass n (a * b) = diagramClass n a * diagramClass n b := map_mul _ a b

/-- Relation (1) in `ChromaticAlgebra n`: $G = G / e - G \setminus e$ for a non-loop inner edge. -/
theorem diagramClass_nonLoopInnerEdge {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hnl : ¬ G.rot.SameCycle d d') :
    diagramClass n (ChromaticDiagram.mk G) =
      diagramClass n (ChromaticDiagram.mk (G.contractNonLoopInnerEdge d d' hrev)) -
        diagramClass n (ChromaticDiagram.mk (G.deleteNonLoopInnerEdge d d' hrev)) := by
  rw [diagramClass_apply, diagramClass_apply, diagramClass_apply, ← map_sub]
  exact RingQuot.mkAlgHom_rel ChromaticField (ChromaticRelStep.nonLoopEdge G d d' hrev hnl)

/-- Relation (2) in `ChromaticAlgebra n`: $G = (Q - 1) (G \setminus e)$ for a loop inner edge. -/
theorem diagramClass_loopInnerEdge {n : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hloop : G.rot.SameCycle d d') :
    diagramClass n (ChromaticDiagram.mk G) =
      (chromaticQ - 1) •
        diagramClass n (ChromaticDiagram.mk (G.deleteLoopInnerEdge d d' hrev)) := by
  rw [diagramClass_apply, diagramClass_apply, ← map_smul]
  exact RingQuot.mkAlgHom_rel ChromaticField (ChromaticRelStep.loopEdge G d d' hrev hloop)

/-- Relation (3) (self-loop case) in `ChromaticAlgebra n`. -/
theorem diagramClass_smoothTwoValentLoop {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hrev : G.edgeRev (Sum.inr d₁) = Sum.inr d₂) :
    diagramClass n (ChromaticDiagram.mk G) =
      diagramClass n (ChromaticDiagram.mk (G.smoothTwoValentLoop d₁ d₂ hrev)) :=
  RingQuot.mkAlgHom_rel ChromaticField (ChromaticRelStep.twoValentLoop G d₁ d₂ hne hr₁ hr₂ hrev)

/-- Relation (3) (non-loop case) in `ChromaticAlgebra n`. -/
theorem diagramClass_smoothTwoValentEdge {n : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    diagramClass n (ChromaticDiagram.mk G) =
      diagramClass n (ChromaticDiagram.mk (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop)) :=
  RingQuot.mkAlgHom_rel ChromaticField (ChromaticRelStep.twoValentEdge G d₁ d₂ hne hr₁ hr₂ hnloop)

/-- Subdividing any edge by inserting a $2$-valent interior vertex preserves the class in
`ChromaticAlgebra n`. -/
@[simp]
theorem diagramClass_subdivideEdge {n : ℕ} (G : PreDiagram n) (u : Fin (2 * n) ⊕ G.D) :
    diagramClass n (ChromaticDiagram.mk (G.subdivideEdge u)) =
      diagramClass n (ChromaticDiagram.mk G) := by
  have hnloop : (G.subdivideEdge u).edgeRev (Sum.inr (Sum.inr false)) ≠ Sum.inr (Sum.inr true) := by
    change Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) ≠ Sum.inr (Sum.inr true)
    rcases u with k | x <;> simp
  rw [diagramClass_smoothTwoValentEdge (G.subdivideEdge u) (Sum.inr false) (Sum.inr true)
    (fun h ↦ Bool.noConfusion (Sum.inr.inj h)) rfl rfl hnloop]
  exact congrArg (diagramClass n) (ChromaticDiagram.sound (G.smoothSubdivideEdgeIso u))

/-! ### 3. Auxiliary Loop/Leaf Attachments and Digon Isotopies -/

private def loopTwoRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap true false
  edgeRev := Equiv.swap true false
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr
    ⟨fun b ↦ by cases b <;> rfl, fun b ↦ by cases b <;> decide⟩

private theorem isComponentPlanar_loopTwoRibbonGraph :
    IsComponentPlanar loopTwoRibbonGraph := by
  let M := loopTwoRibbonGraph
  have hsc : ∀ x : Bool, M.rot.SameCycle true x := fun
    | true => Perm.SameCycle.refl _ _
    | false => ⟨1, rfl⟩
  have hV : M.vertexCount = 1 := by
    rw [M.vertexCount_def, Fintype.card_eq_one_iff]
    exact ⟨M.vertexOf true, fun v ↦ by
      obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
      exact (M.vertexOf_eq_vertexOf_iff.mpr (hsc x)).symm⟩
  have hE : M.edgeCount = 1 := by
    have h2 := M.two_mul_edgeCount
    change 2 * M.edgeCount = Fintype.card Bool at h2; simp at h2; omega
  have hfp : M.facePerm = 1 := by
    ext b; rw [M.facePerm_eq_rot_inv_mul_edgeRev]; cases b <;> rfl
  have hF : M.faceCount = 2 := by
    rw [M.faceCount_def]
    refine Fintype.card_eq.mpr ⟨Equiv.ofBijective M.faceOf ⟨fun x y h ↦ ?_, M.faceOf_surjective⟩⟩
    obtain ⟨m, hm⟩ := M.faceOf_eq_faceOf_iff.mp h
    rw [hfp, one_zpow] at hm; exact hm
  have hC : M.componentCount = 1 := by
    rw [← M.isConnected_iff_componentCount_eq_one, M.isConnected_iff]
    refine ⟨⟨true⟩, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := (hsc x).symm.trans (hsc y)
    exact ⟨⟨M.rot ^ m, Subgroup.zpow_mem _ M.rot_mem_monodromyGroup m⟩, hm⟩
  rw [isComponentPlanar_iff, M.eulerChar_def, hV, hE, hF, hC]; rfl

private def edgeTwoRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := 1
  edgeRev := Equiv.swap true false
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr
    ⟨fun b ↦ by cases b <;> rfl, fun b ↦ by cases b <;> decide⟩

private theorem isComponentPlanar_edgeTwoRibbonGraph :
    IsComponentPlanar edgeTwoRibbonGraph := by
  let iso : loopTwoRibbonGraph.dual.Iso edgeTwoRibbonGraph :=
    { dart := Equiv.refl Bool
      map_rot := fun b ↦ by
        change loopTwoRibbonGraph.facePerm b = b
        rw [loopTwoRibbonGraph.facePerm_eq_rot_inv_mul_edgeRev]; cases b <;> rfl
      map_edgeRev := fun _ ↦ rfl }
  exact isComponentPlanar_loopTwoRibbonGraph.dual.of_iso iso

private abbrev sumBoolEdgeRev {n : ℕ} (G : PreDiagram n) :
    Perm (Fin (2 * n) ⊕ (G.D ⊕ Bool)) :=
  (Equiv.sumAssoc (Fin (2 * n)) G.D Bool).permCongr
    (G.edgeRev.sumCongr (Equiv.swap true false))

private theorem sumBoolEdgeRev_inl {n : ℕ} (G : PreDiagram n) (w : Fin (2 * n) ⊕ G.D) :
    sumBoolEdgeRev G (Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl w)) =
      Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev w)) := by
  dsimp only [sumBoolEdgeRev]; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

private theorem isPerfectMatching_sumBoolEdgeRev {n : ℕ} (G : PreDiagram n) :
    TauCeti.IsPerfectMatching (sumBoolEdgeRev G) := by
  have hB : TauCeti.IsPerfectMatching (Equiv.swap true false : Perm Bool) :=
    TauCeti.isPerfectMatching_iff.mpr ⟨fun b ↦ by cases b <;> rfl, fun b ↦ by cases b <;> decide⟩
  obtain ⟨hinv, hne⟩ := TauCeti.isPerfectMatching_iff.mp
    (isPerfectMatching_sumCongr G.isPerfectMatching_edgeRev hB)
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [sumBoolEdgeRev]
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hinv,
      Equiv.apply_symm_apply]
  · dsimp only [sumBoolEdgeRev] at hy; rw [Equiv.permCongr_apply] at hy
    exact hne _ ((Equiv.sumAssoc _ _ _).injective (hy.trans (Equiv.apply_symm_apply _ y).symm))

private theorem attachAtInner_isPlanar {n : ℕ} (G : PreDiagram n) (d₀ : G.D)
    (rotB : Perm Bool)
    (hB : IsComponentPlanar
      { D := Bool, fintypeD := inferInstance, decidableEqD := inferInstance,
        rot := rotB, edgeRev := Equiv.swap true false,
        isPerfectMatching_edgeRev := edgeTwoRibbonGraph.isPerfectMatching_edgeRev }) :
    (augRibbonGraphAux n (G.D ⊕ Bool)
      (Equiv.swap (Sum.inl d₀) (Sum.inr false) * G.rot.sumCongr rotB)
      (sumBoolEdgeRev G) (isPerfectMatching_sumBoolEdgeRev G)).eulerChar =
    2 * ((augRibbonGraphAux n (G.D ⊕ Bool)
      (Equiv.swap (Sum.inl d₀) (Sum.inr false) * G.rot.sumCongr rotB)
      (sumBoolEdgeRev G) (isPerfectMatching_sumBoolEdgeRev G)).componentCount : ℤ) := by
  let B : PaperLib.RibbonGraph.{0} :=
    { D := Bool, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := rotB, edgeRev := Equiv.swap true false,
      isPerfectMatching_edgeRev := edgeTwoRibbonGraph.isPerfectMatching_edgeRev }
  let S := sumRibbonGraph G.augRibbonGraph B
  have hcpS : IsComponentPlanar S :=
    (isComponentPlanar_sumRibbonGraph_iff G.augRibbonGraph B).mpr ⟨G.isPlanar, hB⟩
  have hne : S.componentOf (Sum.inl (Sum.inr d₀)) ≠ S.componentOf (Sum.inr false) := fun h ↦ by
    obtain ⟨g, hg⟩ := S.componentOf_eq_componentOf_iff.mp h
    have hleft : ∀ τ ∈ Subgroup.closure ({S.rot, S.edgeRev} : Set (Perm S.D)),
        ∀ z : S.D, z.isLeft = (τ z).isLeft := fun τ hτ ↦
      Subgroup.closure_induction (p := fun (τ : Perm S.D) _ ↦ ∀ z : S.D, z.isLeft = (τ z).isLeft)
        (fun ρ hρ z ↦ by rcases hρ with rfl | rfl <;> (rcases z with a | b <;> rfl))
        (fun _ ↦ rfl) (fun _ _ _ _ i₁ i₂ z ↦ (i₂ z).trans (i₁ _))
        (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
    have hl := hleft g.1 (S.monodromyGroup_def ▸ g.2) (Sum.inr false)
    rw [hg] at hl; exact Bool.noConfusion hl
  have hcpW := hcpS.withRotSwap_of_componentOf_ne hne
  let eA := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
  let iso : (withRotSwap S (Sum.inl (Sum.inr d₀)) (Sum.inr false)).Iso
      (augRibbonGraphAux n (G.D ⊕ Bool)
        (Equiv.swap (Sum.inl d₀) (Sum.inr false) * G.rot.sumCongr rotB)
        (sumBoolEdgeRev G) (isPerfectMatching_sumBoolEdgeRev G)) :=
    { dart := eA
      map_rot := fun z ↦ by
        rcases z with (k | x) | b
        · change eA (Equiv.swap (Sum.inl (Sum.inr d₀)) (Sum.inr false)
            (Sum.inl (Sum.inl ((finRotate (2 * n))⁻¹ k)))) = Sum.inl ((finRotate (2 * n))⁻¹ k)
          rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
        · by_cases hx : G.rot x = d₀
          · change eA (Equiv.swap (Sum.inl (Sum.inr d₀)) (Sum.inr false)
              (Sum.inl (Sum.inr (G.rot x)))) =
              Sum.inr (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inl (G.rot x)))
            rw [hx, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
          · change eA (Equiv.swap (Sum.inl (Sum.inr d₀)) (Sum.inr false)
              (Sum.inl (Sum.inr (G.rot x)))) =
              Sum.inr (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inl (G.rot x)))
            rw [Equiv.swap_apply_of_ne_of_ne (by simp [hx]) (by simp),
              Equiv.swap_apply_of_ne_of_ne (by simp [hx]) (by simp)]; rfl
        · by_cases hb : rotB b = false
          · change eA (Equiv.swap (Sum.inl (Sum.inr d₀)) (Sum.inr false) (Sum.inr (rotB b))) =
              Sum.inr (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inr (rotB b)))
            rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
          · change eA (Equiv.swap (Sum.inl (Sum.inr d₀)) (Sum.inr false) (Sum.inr (rotB b))) =
              Sum.inr (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inr (rotB b)))
            rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hb]),
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hb])]; rfl
      map_edgeRev := fun | Sum.inl (Sum.inl _) => rfl
                         | Sum.inl (Sum.inr _) => rfl
                         | Sum.inr _ => rfl }
  exact hcpW.of_iso iso

private abbrev attachSelfLoopAtInner {n : ℕ} (G : PreDiagram n) (d₀ : G.D) : PreDiagram n where
  D := G.D ⊕ Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap (Sum.inl d₀) (Sum.inr false) * G.rot.sumCongr (Equiv.swap true false)
  edgeRev := sumBoolEdgeRev G
  isPerfectMatching_edgeRev := isPerfectMatching_sumBoolEdgeRev G
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := attachAtInner_isPlanar G d₀ (Equiv.swap true false)
    isComponentPlanar_loopTwoRibbonGraph

private theorem attachSelfLoopAtInner_rot_inr_false {n : ℕ} (G : PreDiagram n) (d₀ : G.D) :
    (attachSelfLoopAtInner G d₀).rot (Sum.inr false) = Sum.inr true := by
  change Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inr (Equiv.swap true false false)) = _
  rw [Equiv.swap_apply_right]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private theorem attachSelfLoopAtInner_rot_inr_true {n : ℕ} (G : PreDiagram n) (d₀ : G.D) :
    (attachSelfLoopAtInner G d₀).rot (Sum.inr true) = Sum.inl d₀ := by
  change Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inr (Equiv.swap true false true)) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]

private abbrev attachLeafAtInner {n : ℕ} (G : PreDiagram n) (d₀ : G.D) : PreDiagram n where
  D := G.D ⊕ Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap (Sum.inl d₀) (Sum.inr false) * G.rot.sumCongr 1
  edgeRev := sumBoolEdgeRev G
  isPerfectMatching_edgeRev := isPerfectMatching_sumBoolEdgeRev G
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := attachAtInner_isPlanar G d₀ 1 isComponentPlanar_edgeTwoRibbonGraph

private theorem attachLeafAtInner_rot_inr_false {n : ℕ} (G : PreDiagram n) (d₀ : G.D) :
    (attachLeafAtInner G d₀).rot (Sum.inr false) = Sum.inl d₀ := by
  change Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inr false) = _
  exact Equiv.swap_apply_right _ _

private theorem attachLeafAtInner_rot_inr_true {n : ℕ} (G : PreDiagram n) (d₀ : G.D) :
    (attachLeafAtInner G d₀).rot (Sum.inr true) = Sum.inr true := by
  change Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inr true) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private abbrev adjoinSelfLoop {n : ℕ} (G : PreDiagram n) : PreDiagram n where
  D := G.D ⊕ Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := G.rot.sumCongr (Equiv.swap true false)
  edgeRev := sumBoolEdgeRev G
  isPerfectMatching_edgeRev := isPerfectMatching_sumBoolEdgeRev G
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := by
    let iso : (sumRibbonGraph G.augRibbonGraph loopTwoRibbonGraph).Iso
        (augRibbonGraphAux n (G.D ⊕ Bool) (G.rot.sumCongr (Equiv.swap true false))
          (sumBoolEdgeRev G) (isPerfectMatching_sumBoolEdgeRev G)) :=
      { dart := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
        map_rot := fun | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl | Sum.inr _ => rfl
        map_edgeRev := fun | Sum.inl (Sum.inl _) => rfl
                           | Sum.inl (Sum.inr _) => rfl
                           | Sum.inr _ => rfl }
    exact ((isComponentPlanar_sumRibbonGraph_iff G.augRibbonGraph loopTwoRibbonGraph).mpr
      ⟨G.isPlanar, isComponentPlanar_loopTwoRibbonGraph⟩).of_iso iso

/-! ### 4. Vanishing of $1$-Valent Inner Vertices and Isolated / Circle Evaluations -/

private noncomputable def digonContractIso {n : ℕ} (G : PreDiagram n) (d₀ : G.D)
    (hd₀ : G.rot d₀ = d₀) :
    let L := attachSelfLoopAtInner G d₀
    let G' := L.subdivideEdge (Sum.inr (Sum.inr false))
    (G'.contractNonLoopInnerEdge (Sum.inr true) (Sum.inl (Sum.inr true)) rfl).Iso L := by
  intro L G'
  let a : (G.D ⊕ Bool) ⊕ Bool := Sum.inr true
  let b : (G.D ⊕ Bool) ⊕ Bool := Sum.inl (Sum.inr true)
  have hne_xx : ∀ x : G.D, (Sum.inl (Sum.inl x) : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
      (Sum.inl (Sum.inl x) : (G.D ⊕ Bool) ⊕ Bool) ≠ b := fun _ ↦
    ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
     fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj h))⟩
  have hne_if : (Sum.inl (Sum.inr false) : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
      (Sum.inl (Sum.inr false) : (G.D ⊕ Bool) ⊕ Bool) ≠ b :=
    ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
     fun h ↦ Bool.noConfusion (Sum.inr.inj (Sum.inl.inj h))⟩
  have hne_rf : (Sum.inr false : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
      (Sum.inr false : (G.D ⊕ Bool) ⊕ Bool) ≠ b :=
    ⟨fun h ↦ Bool.noConfusion (Sum.inr.inj h),
     fun h ↦ Bool.noConfusion (congrArg Sum.isRight h)⟩
  have hempty : IsEmpty {u : Unit // G'.rot a = a ∧ G'.rot b = b} :=
    ⟨fun u ↦ Bool.noConfusion (Sum.inr.inj u.2.1)⟩
  let toL : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} → G.D ⊕ Bool := fun
    | ⟨Sum.inl x, _⟩ => x
    | ⟨Sum.inr false, _⟩ => Sum.inr true
    | ⟨Sum.inr true, hz⟩ => (hz.1 rfl).elim
  let fromL : G.D ⊕ Bool → {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} := fun
    | Sum.inl x => ⟨Sum.inl (Sum.inl x), hne_xx x⟩
    | Sum.inr false => ⟨Sum.inl (Sum.inr false), hne_if⟩
    | Sum.inr true => ⟨Sum.inr false, hne_rf⟩
  let dartEq : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} ≃ G.D ⊕ Bool :=
    { toFun := toL, invFun := fromL
      left_inv := fun
        | ⟨Sum.inl (Sum.inl _), _⟩ => rfl
        | ⟨Sum.inl (Sum.inr false), _⟩ => rfl
        | ⟨Sum.inl (Sum.inr true), hz⟩ => (hz.2 rfl).elim
        | ⟨Sum.inr false, _⟩ => rfl
        | ⟨Sum.inr true, hz⟩ => (hz.1 rfl).elim
      right_inv := fun | Sum.inl _ => rfl | Sum.inr false => rfl | Sum.inr true => rfl }
  refine
    { dartEquiv := dartEq
      isolatedEquiv := @Equiv.sumEmpty _ _ hempty
      circleEquiv := Equiv.refl _
      map_rot := fun z ↦ ?_
      map_edgeRev := fun y ↦ ?_ }
  · let z' : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} := z
    let keepD : (G.D ⊕ Bool) ⊕ Bool → Prop := fun x ↦ x ≠ a ∧ x ≠ b
    let rotG' : Perm ((G.D ⊕ Bool) ⊕ Bool) := L.rot.sumCongr (Equiv.swap true false)
    let σ : Perm ((G.D ⊕ Bool) ⊕ Bool) := Equiv.swap a b * rotG'
    change toL (σ.firstReturn keepD z') = L.rot (toL z')
    rcases z' with ⟨(x | bL) | bS, hz⟩
    · by_cases hxd : x = d₀
      · subst hxd
        have hlrot : L.rot (Sum.inl x) = Sum.inr false := by
          change Equiv.swap (Sum.inl x) (Sum.inr false) (Sum.inl (G.rot x)) = _
          rw [hd₀, Equiv.swap_apply_left]
        have hs1 : σ (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr false) := by
          dsimp only [σ, rotG']; rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, hlrot]
          exact Equiv.swap_apply_of_ne_of_ne hne_if.1 hne_if.2
        have hfr := σ.firstReturn_apply_of_apply keepD (x := ⟨Sum.inl (Sum.inl x), hz⟩)
          (hs1.symm ▸ hne_if)
        have hsub : (⟨σ (Sum.inl (Sum.inl x)), hs1.symm ▸ hne_if⟩ : {x // keepD x}) =
            ⟨Sum.inl (Sum.inr false), hne_if⟩ := Subtype.ext hs1
        rw [hfr, hsub]; exact hlrot.symm
      · have hlrot : L.rot (Sum.inl x) = Sum.inl (G.rot x) := by
          change Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inl (G.rot x)) = _
          have hne_rx : G.rot x ≠ d₀ := fun h ↦ hxd (G.rot.injective (h.trans hd₀.symm))
          exact Equiv.swap_apply_of_ne_of_ne (by simp [hne_rx]) (by simp)
        have hs1 : σ (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl (G.rot x)) := by
          dsimp only [σ, rotG']; rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, hlrot]
          exact Equiv.swap_apply_of_ne_of_ne (hne_xx (G.rot x)).1 (hne_xx (G.rot x)).2
        have hfr := σ.firstReturn_apply_of_apply keepD (x := ⟨Sum.inl (Sum.inl x), hz⟩)
          (hs1.symm ▸ hne_xx (G.rot x))
        have hsub : (⟨σ (Sum.inl (Sum.inl x)), hs1.symm ▸ hne_xx (G.rot x)⟩ : {x // keepD x}) =
            ⟨Sum.inl (Sum.inl (G.rot x)), hne_xx (G.rot x)⟩ := Subtype.ext hs1
        rw [hfr, hsub]; exact hlrot.symm
    · cases bL
      · have hs1 : σ (Sum.inl (Sum.inr false)) = a := by
          dsimp only [σ, rotG']
          rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl]
          have hrf : L.rot (Sum.inr false) = Sum.inr true :=
            attachSelfLoopAtInner_rot_inr_false G d₀
          rw [hrf]
          exact Equiv.swap_apply_right a b
        have hs2 : (σ ^ 2) (Sum.inl (Sum.inr false)) = Sum.inr false := by
          rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ, rotG']
          rw [Perm.mul_apply, Perm.sumCongr_apply]; change Equiv.swap a b (Sum.inr false) = _
          exact Equiv.swap_apply_of_ne_of_ne hne_rf.1 hne_rf.2
        have hfr : σ.firstReturn keepD ⟨Sum.inl (Sum.inr false), hz⟩ =
            ⟨Sum.inr false, hne_rf⟩ := Subtype.ext <| by
          rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepD _).mpr
            ⟨by omega, hs2.symm ▸ hne_rf, fun m hm0 hm2 ↦ by
              obtain rfl : m = 1 := by omega
              rw [pow_one, hs1]; exact fun hc ↦ hc.1 rfl⟩, hs2]
        rw [hfr]; exact (attachSelfLoopAtInner_rot_inr_false G d₀).symm
      · exact (hz.2 rfl).elim
    · cases bS
      · have hs1 : σ (Sum.inr false) = b := by
          dsimp only [σ, rotG']; rw [Perm.mul_apply, Perm.sumCongr_apply]
          exact Equiv.swap_apply_left a b
        have hs2 : (σ ^ 2) (Sum.inr false) = Sum.inl (Sum.inl d₀) := by
          rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ, rotG', b]
          rw [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl]
          have hrt : L.rot (Sum.inr true) = Sum.inl d₀ :=
            attachSelfLoopAtInner_rot_inr_true G d₀
          rw [hrt]
          exact Equiv.swap_apply_of_ne_of_ne (hne_xx d₀).1 (hne_xx d₀).2
        have hfr : σ.firstReturn keepD ⟨Sum.inr false, hz⟩ =
            ⟨Sum.inl (Sum.inl d₀), hne_xx d₀⟩ := Subtype.ext <| by
          rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepD _).mpr
            ⟨by omega, hs2.symm ▸ hne_xx d₀, fun m hm0 hm2 ↦ by
              obtain rfl : m = 1 := by omega
              rw [pow_one, hs1]; exact fun hc ↦ hc.2 rfl⟩, hs2]
        rw [hfr]; exact (attachSelfLoopAtInner_rot_inr_true G d₀).symm
      · exact (hz.1 rfl).elim
  · let eA := Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool
    let proj := (Equiv.refl (Fin (2 * n))).sumCongr dartEq
    let embL : Fin (2 * n) ⊕ (G.D ⊕ Bool) → Fin (2 * n) ⊕ ((G.D ⊕ Bool) ⊕ Bool) := fun
      | Sum.inl k => Sum.inl k
      | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl (Sum.inl x))
      | Sum.inr (Sum.inr false) => Sum.inr (Sum.inl (Sum.inr false))
      | Sum.inr (Sum.inr true) => Sum.inr (Sum.inr false)
    have hemb_inj : Function.Injective embL := fun u v h ↦ by
      rcases u with k₁ | (x₁ | (_ | _)) <;> rcases v with k₂ | (x₂ | (_ | _))
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · exact Bool.noConfusion (congrArg Sum.isLeft h)
      · exact Bool.noConfusion (congrArg Sum.isLeft h)
      · exact Bool.noConfusion (congrArg Sum.isLeft h)
      · exact Bool.noConfusion (congrArg Sum.isRight h)
      · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))
      · exact Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj (Sum.inr.inj h)))
      · exact Bool.noConfusion (congrArg Sum.isLeft (Sum.inr.inj h))
      · exact Bool.noConfusion (congrArg Sum.isRight h)
      · exact Bool.noConfusion (congrArg Sum.isRight (Sum.inl.inj (Sum.inr.inj h)))
      · rfl
      · exact Bool.noConfusion (congrArg Sum.isLeft (Sum.inr.inj h))
      · exact Bool.noConfusion (congrArg Sum.isRight h)
      · exact Bool.noConfusion (congrArg Sum.isRight (Sum.inr.inj h))
      · exact Bool.noConfusion (congrArg Sum.isRight (Sum.inr.inj h))
      · rfl
    have hemb_proj : ∀ z : Fin (2 * n) ⊕ {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b},
        embL (proj z) = embedSurviving z := by
      rintro (k | ⟨(x | bL) | bS, hz⟩)
      · rfl
      · rfl
      · cases bL
        · rfl
        · exact (hz.2 rfl).elim
      · cases bS
        · rfl
        · exact (hz.1 rfl).elim
    apply hemb_inj
    refine (hemb_proj _).trans ((G'.embedSurviving_innerDeleteEdgeRev a b rfl y).trans ?_)
    change G'.edgeRev (embedSurviving y) = embL (L.edgeRev (proj y))
    rcases y with k | ⟨(x | bL) | bS, hz⟩
    · change L.subdivideEdgeRev (Sum.inr (Sum.inr false)) (eA (Sum.inl (Sum.inl k))) =
        embL (L.edgeRev (Sum.inl k))
      rw [L.subdivideEdgeRev_inl_or_inr_inl,
        ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by cases h))]
      have hl : L.edgeRev (Sum.inl k) =
          Equiv.sumAssoc _ _ _ (Sum.inl (G.edgeRev (Sum.inl k))) := sumBoolEdgeRev_inl G (Sum.inl k)
      rw [hl]; rcases G.edgeRev (Sum.inl k) with k' | x' <;> rfl
    · change L.subdivideEdgeRev (Sum.inr (Sum.inr false)) (eA (Sum.inl (Sum.inr (Sum.inl x)))) =
        embL (L.edgeRev (Sum.inr (Sum.inl x)))
      rw [L.subdivideEdgeRev_inl_or_inr_inl,
        ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ by cases h))]
      have hl : L.edgeRev (Sum.inr (Sum.inl x)) =
          Equiv.sumAssoc _ _ _ (Sum.inl (G.edgeRev (Sum.inr x))) := sumBoolEdgeRev_inl G (Sum.inr x)
      rw [hl]; rcases G.edgeRev (Sum.inr x) with k' | x' <;> rfl
    · cases bL
      · rfl
      · exact (hz.2 rfl).elim
    · cases bS
      · rfl
      · exact (hz.1 rfl).elim

private noncomputable def digonDeleteSmoothIso {n : ℕ} (G : PreDiagram n) (d₀ : G.D)
    (hd₀ : G.rot d₀ = d₀) :
    let L := attachSelfLoopAtInner G d₀
    let G' := L.subdivideEdge (Sum.inr (Sum.inr false))
    let a : (G.D ⊕ Bool) ⊕ Bool := Sum.inr true
    let b : (G.D ⊕ Bool) ⊕ Bool := Sum.inl (Sum.inr true)
    let Gdel := G'.deleteNonLoopInnerEdge a b rfl
    let w₁ : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} :=
      ⟨Sum.inl (Sum.inl d₀),
       ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
        fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj h))⟩⟩
    let w₂ : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} :=
      ⟨Sum.inl (Sum.inr false),
       ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
        fun h ↦ Bool.noConfusion (Sum.inr.inj (Sum.inl.inj h))⟩⟩
    have hw_ne : w₁ ≠ w₂ :=
      fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj (congrArg Subtype.val h)))
    have hw_r1 : Gdel.rot w₁ = w₂ := Subtype.ext <| by
      let rotG' : Perm ((G.D ⊕ Bool) ⊕ Bool) := L.rot.sumCongr (Equiv.swap true false)
      have hs : rotG' w₁.1 = w₂.1 := by
        change Sum.inl (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inl (G.rot d₀))) = _
        rw [hd₀, Equiv.swap_apply_left]
      exact (congrArg Subtype.val (rotG'.firstReturn_apply_of_apply
        (fun x ↦ x ≠ a ∧ x ≠ b) (x := w₁) (hs ▸ w₂.2))).trans hs
    have hw_r2 : Gdel.rot w₂ = w₁ := Subtype.ext <| by
      let rotG' : Perm ((G.D ⊕ Bool) ⊕ Bool) := L.rot.sumCongr (Equiv.swap true false)
      have hs1 : rotG' w₂.1 = b := congrArg Sum.inl (attachSelfLoopAtInner_rot_inr_false G d₀)
      have hs2 : (rotG' ^ 2) w₂.1 = w₁.1 := by
        rw [pow_two, Perm.mul_apply, hs1]
        exact congrArg Sum.inl (attachSelfLoopAtInner_rot_inr_true G d₀)
      change (rotG'.firstReturn (fun x ↦ x ≠ a ∧ x ≠ b) w₂).1 = w₁.1
      rw [Perm.coe_firstReturn_apply,
        (rotG'.firstReturnTime_eq_iff (fun x ↦ x ≠ a ∧ x ≠ b) w₂).mpr
          ⟨by omega, hs2.symm ▸ w₁.2, fun m hm0 hm2 ↦ by
            obtain rfl : m = 1 := by omega
            rw [pow_one, hs1]; exact fun hc ↦ hc.2 rfl⟩, hs2]
    have hw_nloop : Gdel.edgeRev (Sum.inr w₁) ≠ Sum.inr w₂ := fun h ↦ by
      have hv := (G'.embedSurviving_innerDeleteEdgeRev a b rfl (Sum.inr w₁)).symm.trans
        (congrArg embedSurviving h)
      have hv' : L.subdivideEdgeRev (Sum.inr (Sum.inr false))
          (Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool (Sum.inl (Sum.inr (Sum.inl d₀)))) =
          Sum.inr (Sum.inl (Sum.inr false)) := hv
      dsimp only [L] at hv'
      rw [(attachSelfLoopAtInner G d₀).subdivideEdgeRev_inl_or_inr_inl,
        ite_eq_right_of_eq_false _ _ (eq_false
          (fun hc ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inr.inj hc)))),
        ite_eq_right_of_eq_false _ _ (eq_false (fun hc ↦ by cases hc))] at hv'
      have hs : (attachSelfLoopAtInner G d₀).edgeRev (Sum.inr (Sum.inl d₀)) =
          Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev (Sum.inr d₀))) :=
        sumBoolEdgeRev_inl G (Sum.inr d₀)
      have hv'' : Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool
          (Sum.inl (Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev (Sum.inr d₀))))) =
          Sum.inr (Sum.inl (Sum.inr false)) :=
        (congrArg (Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool ∘ Sum.inl) hs).symm.trans hv'
      rcases hge : G.edgeRev (Sum.inr d₀) with k' | x' <;> simp [hge] at hv''
    (Gdel.smoothTwoValentEdge w₁ w₂ hw_ne hw_r1 hw_r2 hw_nloop).Iso G := by
  intro L G' a b Gdel w₁ w₂ hw_ne hw_r1 hw_r2 hw_nloop
  have hne_xx : ∀ x : G.D, (Sum.inl (Sum.inl x) : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
      (Sum.inl (Sum.inl x) : (G.D ⊕ Bool) ⊕ Bool) ≠ b := fun _ ↦
    ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
     fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj h))⟩
  have hne_rf : (Sum.inr false : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
      (Sum.inr false : (G.D ⊕ Bool) ⊕ Bool) ≠ b :=
    ⟨fun h ↦ Bool.noConfusion (Sum.inr.inj h),
     fun h ↦ Bool.noConfusion (congrArg Sum.isRight h)⟩
  let DelD := {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b}
  let GsD := {z : DelD // z ≠ w₁ ∧ z ≠ w₂}
  let rotG' : Perm ((G.D ⊕ Bool) ⊕ Bool) := L.rot.sumCongr (Equiv.swap true false)
  have hempty : IsEmpty {c : Bool // if c then G'.rot a = a else G'.rot b = b} :=
    ⟨fun u ↦ by
      rcases u with ⟨c, hc⟩
      cases c
      · have hgb : rotG' b = Sum.inl (Sum.inl d₀) :=
          congrArg Sum.inl (attachSelfLoopAtInner_rot_inr_true G d₀)
        have hc' : rotG' b = b := hc
        exact Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj (hgb.symm.trans hc')))
      · exact Bool.noConfusion (Sum.inr.inj hc)⟩
  let Gs := Gdel.smoothTwoValentEdge w₁ w₂ hw_ne hw_r1 hw_r2 hw_nloop
  let leafD : DelD := ⟨Sum.inr false, hne_rf⟩
  let toG : GsD → G.D := fun
    | ⟨⟨Sum.inl (Sum.inl x), _⟩, _⟩ => x
    | ⟨⟨Sum.inl (Sum.inr false), _⟩, hz⟩ => (hz.2 rfl).elim
    | ⟨⟨Sum.inl (Sum.inr true), hz'⟩, _⟩ => (hz'.2 rfl).elim
    | ⟨⟨Sum.inr false, _⟩, _⟩ => d₀
    | ⟨⟨Sum.inr true, hz'⟩, _⟩ => (hz'.1 rfl).elim
  let fromG : G.D → GsD := fun x ↦
    if hx : x = d₀ then ⟨leafD,
      ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isRight (congrArg Subtype.val h)),
       fun h ↦ Bool.noConfusion (congrArg Sum.isRight (congrArg Subtype.val h))⟩⟩
    else ⟨⟨Sum.inl (Sum.inl x), hne_xx x⟩,
      ⟨fun h ↦ hx (Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))),
       fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj (congrArg Subtype.val h)))⟩⟩
  let dartEq : GsD ≃ G.D :=
    { toFun := toG, invFun := fromG
      left_inv := fun
        | ⟨⟨Sum.inl (Sum.inl x), _⟩, hz⟩ => by
          have hne_x : x ≠ d₀ := fun h ↦ hz.1 (Subtype.ext (congrArg (Sum.inl ∘ Sum.inl) h))
          dsimp only [toG, fromG]; exact dite_eq_right_of_eq_false (eq_false hne_x)
        | ⟨⟨Sum.inl (Sum.inr false), _⟩, hz⟩ => (hz.2 rfl).elim
        | ⟨⟨Sum.inl (Sum.inr true), hz'⟩, _⟩ => (hz'.2 rfl).elim
        | ⟨⟨Sum.inr false, _⟩, _⟩ => by
          dsimp only [toG, fromG]; exact dite_eq_left_of_eq_true (eq_true rfl)
        | ⟨⟨Sum.inr true, hz'⟩, _⟩ => (hz'.1 rfl).elim
      right_inv := fun x ↦ by
        dsimp only [fromG]
        split_ifs with hx
        · exact hx.symm
        · rfl }
  refine
    { dartEquiv := dartEq
      isolatedEquiv := @Equiv.sumEmpty _ _ hempty
      circleEquiv := Equiv.refl _
      map_rot := fun z ↦ ?_
      map_edgeRev := fun y ↦ ?_ }
  · let z' : GsD := z
    change toG (Gs.rot z') = G.rot (toG z')
    rcases z' with ⟨⟨(x | bL) | bS, hz'⟩, hz⟩
    · have hne_x : x ≠ d₀ := fun h ↦ hz.1 (Subtype.ext (congrArg (Sum.inl ∘ Sum.inl) h))
      have hne_rx : G.rot x ≠ d₀ := fun h ↦ hne_x (G.rot.injective (h.trans hd₀.symm))
      have hs1 : rotG' (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl (G.rot x)) := by
        change Sum.inl (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inl (G.rot x))) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [hne_rx]) (by simp)]
      have hfr : rotG'.firstReturn (fun u ↦ u ≠ a ∧ u ≠ b) ⟨Sum.inl (Sum.inl x), hz'⟩ =
          ⟨Sum.inl (Sum.inl (G.rot x)), hne_xx (G.rot x)⟩ := Subtype.ext <|
        (congrArg Subtype.val (rotG'.firstReturn_apply_of_apply (fun u ↦ u ≠ a ∧ u ≠ b)
          (x := ⟨Sum.inl (Sum.inl x), hz'⟩)
          (hs1.symm ▸ hne_xx (G.rot x)))).trans hs1
      have hsub : Gs.rot ⟨⟨Sum.inl (Sum.inl x), hz'⟩, hz⟩ =
          ⟨⟨Sum.inl (Sum.inl (G.rot x)), hne_xx (G.rot x)⟩,
            ⟨fun h ↦ hne_rx (Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))),
             fun h ↦ Bool.noConfusion
               (congrArg Sum.isLeft (Sum.inl.inj (congrArg Subtype.val h)))⟩⟩ :=
        Subtype.ext hfr
      exact congrArg toG hsub
    · cases bL
      · exact (hz.2 rfl).elim
      · exact (hz'.2 rfl).elim
    · cases bS
      · have hs1 : rotG' (Sum.inr false) = a := rfl
        have hs2 : (rotG' ^ 2) (Sum.inr false) = Sum.inr false := rfl
        have hfr : rotG'.firstReturn (fun u ↦ u ≠ a ∧ u ≠ b) ⟨Sum.inr false, hz'⟩ =
            ⟨Sum.inr false, hz'⟩ := Subtype.ext <| by
          rw [Perm.coe_firstReturn_apply,
            (rotG'.firstReturnTime_eq_iff (fun u ↦ u ≠ a ∧ u ≠ b) _).mpr
              ⟨by omega, hs2 ▸ hz', fun m hm0 hm2 ↦ by
                obtain rfl : m = 1 := by omega
                rw [pow_one, hs1]; exact fun hc ↦ hc.1 rfl⟩, hs2]
        have hsub : Gs.rot ⟨⟨Sum.inr false, hz'⟩, hz⟩ = ⟨⟨Sum.inr false, hz'⟩, hz⟩ :=
          Subtype.ext hfr
        exact (congrArg toG hsub).trans hd₀.symm
      · exact (hz'.1 rfl).elim
  · have hne_d₀ : G.edgeRev (Sum.inr d₀) ≠ Sum.inr d₀ := G.edgeRev_ne_self (Sum.inr d₀)
    let liftDel : Fin (2 * n) ⊕ G.D → Fin (2 * n) ⊕ DelD := fun
      | Sum.inl k => Sum.inl k
      | Sum.inr x => Sum.inr ⟨Sum.inl (Sum.inl x), hne_xx x⟩
    have hdel_ev : ∀ u : Fin (2 * n) ⊕ G.D,
        G'.innerDeleteEdgeRev a b rfl (liftDel u) = liftDel (G.edgeRev u) := fun u ↦ by
      apply embedSurviving_injective
      refine (G'.embedSurviving_innerDeleteEdgeRev a b rfl (liftDel u)).trans ?_
      have hemb : ∀ v : Fin (2 * n) ⊕ G.D,
          @embedSurviving n ((G.D ⊕ Bool) ⊕ Bool) a b (liftDel v) =
          Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool
            (Sum.inl (Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl v))) := by
        rintro (k | x) <;> rfl
      refine (congrArg G'.edgeRev (hemb u)).trans (Eq.trans ?_ (hemb (G.edgeRev u)).symm)
      dsimp only [G', L]
      change (attachSelfLoopAtInner G d₀).subdivideEdgeRev _ _ = _
      have hu1 : Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) ≠ Sum.inr (Sum.inr false) := by
        rcases u with k | x <;> simp
      have hu2 : Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl u) ≠
          (attachSelfLoopAtInner G d₀).edgeRev (Sum.inr (Sum.inr false)) := by
        rcases u with k | x <;> intro hc <;> cases hc
      rw [(attachSelfLoopAtInner G d₀).subdivideEdgeRev_inl_or_inr_inl,
        ite_eq_right_of_eq_false _ _ (eq_false hu1),
        ite_eq_right_of_eq_false _ _ (eq_false hu2), sumBoolEdgeRev_inl]
    have hw₁_ev : Gdel.edgeRev (Sum.inr w₁) =
        liftDel (G.edgeRev (Sum.inr d₀)) := hdel_ev (Sum.inr d₀)
    have hw₂_ev : Gdel.edgeRev (Sum.inr w₂) = Sum.inr leafD :=
      embedSurviving_injective (G'.embedSurviving_innerDeleteEdgeRev a b rfl (Sum.inr w₂))
    let proj := (Equiv.refl (Fin (2 * n))).sumCongr dartEq
    let embG : Fin (2 * n) ⊕ G.D → Fin (2 * n) ⊕ DelD := fun u ↦
      if u = Sum.inr d₀ then Sum.inr leafD else liftDel u
    have hemb_inj : Function.Injective embG := fun u v h ↦ by
      dsimp only [embG] at h
      by_cases hu : u = Sum.inr d₀
      · rw [hu, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
        by_cases hv : v = Sum.inr d₀
        · exact hu.trans hv.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
          rcases v with k | x
          · cases h
          · cases Subtype.ext_iff.mp (Sum.inr.inj h)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)] at h
        by_cases hv : v = Sum.inr d₀
        · rw [hv, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
          rcases u with k | x
          · cases h
          · cases Subtype.ext_iff.mp (Sum.inr.inj h)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
          rcases u with k₁ | x₁ <;> rcases v with k₂ | x₂
          · exact congrArg Sum.inl (Sum.inl.inj h)
          · cases h
          · cases h
          · exact congrArg Sum.inr
              (Sum.inl.inj (Sum.inl.inj (Subtype.ext_iff.mp (Sum.inr.inj h))))
    let y' : Fin (2 * n) ⊕ GsD := y
    have hemb_proj : ∀ z : Fin (2 * n) ⊕ GsD, embG (proj z) = embedSurviving z := by
      rintro (k | ⟨⟨(x | bL) | bS, hz'⟩, hz⟩)
      · change (if (Sum.inl k : Fin (2 * n) ⊕ G.D) = Sum.inr d₀ then _ else _) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ by cases h)]; rfl
      · have hne_x : (Sum.inr x : Fin (2 * n) ⊕ G.D) ≠ Sum.inr d₀ :=
          fun h ↦ hz.1 (Subtype.ext (congrArg (Sum.inl ∘ Sum.inl) (Sum.inr.inj h)))
        change (if (Sum.inr x : Fin (2 * n) ⊕ G.D) = Sum.inr d₀ then _ else _) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne_x)]; rfl
      · cases bL
        · exact (hz.2 rfl).elim
        · exact (hz'.2 rfl).elim
      · cases bS
        · change (if (Sum.inr d₀ : Fin (2 * n) ⊕ G.D) = Sum.inr d₀ then _ else _) = _
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rfl
        · exact (hz'.1 rfl).elim
    apply hemb_inj
    refine (hemb_proj _).trans
      ((Gdel.embedSurviving_smoothEdgeRev w₁ w₂ hw_ne hw_nloop y').trans ?_)
    by_cases h1 : proj y' = G.edgeRev (Sum.inr d₀)
    · have he1 : embedSurviving y' = Gdel.edgeRev (Sum.inr w₁) := by
        rw [← hemb_proj y', h1, hw₁_ev]
        exact ite_eq_right_of_eq_false _ _ (eq_false hne_d₀)
      have hrhs : embG (G.edgeRev (proj y')) = Gdel.edgeRev (Sum.inr w₂) := by
        rw [h1, G.edgeRev_edgeRev, hw₂_ev]
        exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
      exact (ite_eq_left_of_eq_true _ _ (eq_true he1)).trans hrhs.symm
    · by_cases h2 : proj y' = Sum.inr d₀
      · have he2 : embedSurviving y' = Gdel.edgeRev (Sum.inr w₂) := by
          rw [← hemb_proj y', h2, hw₂_ev]
          exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
        have hne12 : embedSurviving y' ≠ Gdel.edgeRev (Sum.inr w₁) := by
          rw [he2]
          exact fun h ↦ hw_ne (Sum.inr.inj (Gdel.edgeRev.injective h.symm))
        have hrhs : embG (G.edgeRev (proj y')) = Gdel.edgeRev (Sum.inr w₁) := by
          rw [h2, hw₁_ev]
          exact ite_eq_right_of_eq_false _ _ (eq_false hne_d₀)
        exact (ite_eq_right_of_eq_false _ _ (eq_false hne12)).trans
          ((ite_eq_left_of_eq_true _ _ (eq_true he2)).trans hrhs.symm)
      · have he_lift : embedSurviving y' = liftDel (proj y') := by
          rw [← hemb_proj y']
          exact ite_eq_right_of_eq_false _ _ (eq_false h2)
        have hne1 : embedSurviving y' ≠ Gdel.edgeRev (Sum.inr w₁) := by
          rw [he_lift, hw₁_ev]
          rcases hpy : proj y' with k₁ | x₁ <;>
            rcases hev : G.edgeRev (Sum.inr d₀) with k₂ | x₂
          · intro h; exact h1 ((hpy.trans (congrArg Sum.inl (Sum.inl.inj h))).trans hev.symm)
          · intro h; cases h
          · intro h; cases h
          · intro h
            have hx : x₁ = x₂ :=
              Sum.inl.inj (Sum.inl.inj (Subtype.ext_iff.mp (Sum.inr.inj h)))
            exact h1 ((hpy.trans (congrArg Sum.inr hx)).trans hev.symm)
        have hne2 : embedSurviving y' ≠ Gdel.edgeRev (Sum.inr w₂) := by
          rw [he_lift, hw₂_ev]
          rcases proj y' with k | x
          · intro h; cases h
          · intro h; cases Subtype.ext_iff.mp (Sum.inr.inj h)
        have hne_ev : G.edgeRev (proj y') ≠ Sum.inr d₀ := fun h ↦ h1 <| by
          have := congrArg G.edgeRev h; rw [G.edgeRev_edgeRev] at this; exact this
        have hrhs : embG (G.edgeRev (proj y')) = Gdel.edgeRev (embedSurviving y') :=
          (ite_eq_right_of_eq_false _ _ (eq_false hne_ev)).trans
            ((hdel_ev (proj y')).symm.trans (congrArg Gdel.edgeRev he_lift.symm))
        exact (ite_eq_right_of_eq_false _ _ (eq_false hne1)).trans
          ((ite_eq_right_of_eq_false _ _ (eq_false hne2)).trans hrhs.symm)

/-- If a chromatic diagram `G` contains a $1$-valent inner vertex, then its image in the
chromatic algebra $\mathcal{C}_n$ vanishes (`diagramClass n G = 0`). -/
theorem diagramClass_eq_zero_of_hasOneValentInnerVertex {n : ℕ} {G : ChromaticDiagram n}
    (h1 : G.hasOneValentInnerVertex) : diagramClass n G = 0 := by
  induction G using ChromaticDiagram.ind with
  | h G =>
    obtain ⟨d₀, hd₀⟩ := (ChromaticDiagram.hasOneValentInnerVertex_mk G).mp h1
    let L := attachSelfLoopAtInner G d₀
    let G' := L.subdivideEdge (Sum.inr (Sum.inr false))
    let a : (G.D ⊕ Bool) ⊕ Bool := Sum.inr true
    let b : (G.D ⊕ Bool) ⊕ Bool := Sum.inl (Sum.inr true)
    let rotG' : Perm ((G.D ⊕ Bool) ⊕ Bool) := L.rot.sumCongr (Equiv.swap true false)
    have hnl_ab : ¬ G'.rot.SameCycle a b := by
      intro hsc
      rcases hsc with ⟨m, hm⟩
      have hm' : (rotG' ^ m) a = b := hm
      have hpow : ∀ k : ℤ, ((rotG' ^ k) a).isRight = true := fun k ↦ by
        induction k using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
          dsimp only [rotG']
          rcases h : (rotG' ^ (k : ℤ)) a with x | y
          · rw [h] at ih; cases ih
          · rfl
        | pred k ih =>
          rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          dsimp only [rotG']
          rw [Perm.sumCongr_inv]
          rcases h : (rotG' ^ (-(k : ℤ))) a with x | y
          · rw [h] at ih; cases ih
          · rfl
      have hmr := hpow m
      rw [hm'] at hmr; exact Bool.noConfusion hmr
    have hrel1 := diagramClass_nonLoopInnerEdge G' a b rfl hnl_ab
    have hG'_eq_L : diagramClass n (ChromaticDiagram.mk G') =
        diagramClass n (ChromaticDiagram.mk L) := diagramClass_subdivideEdge L _
    have hcon_eq : diagramClass n (ChromaticDiagram.mk (G'.contractNonLoopInnerEdge a b rfl)) =
        diagramClass n (ChromaticDiagram.mk L) :=
      congrArg (diagramClass n) (ChromaticDiagram.sound (digonContractIso G d₀ hd₀))
    let Gdel := G'.deleteNonLoopInnerEdge a b rfl
    let w₁ : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} :=
      ⟨Sum.inl (Sum.inl d₀),
       ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
        fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj h))⟩⟩
    let w₂ : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} :=
      ⟨Sum.inl (Sum.inr false),
       ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
        fun h ↦ Bool.noConfusion (Sum.inr.inj (Sum.inl.inj h))⟩⟩
    have hw_ne : w₁ ≠ w₂ :=
      fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inl.inj (congrArg Subtype.val h)))
    have hw_r1 : Gdel.rot w₁ = w₂ := Subtype.ext <| by
      have hs : rotG' w₁.1 = w₂.1 := by
        change Sum.inl (Equiv.swap (Sum.inl d₀) (Sum.inr false) (Sum.inl (G.rot d₀))) = _
        rw [hd₀, Equiv.swap_apply_left]
      exact (congrArg Subtype.val (rotG'.firstReturn_apply_of_apply
        (fun x ↦ x ≠ a ∧ x ≠ b) (x := w₁) (hs ▸ w₂.2))).trans hs
    have hw_r2 : Gdel.rot w₂ = w₁ := Subtype.ext <| by
      have hs1 : rotG' w₂.1 = b := congrArg Sum.inl (attachSelfLoopAtInner_rot_inr_false G d₀)
      have hs2 : (rotG' ^ 2) w₂.1 = w₁.1 := by
        rw [pow_two, Perm.mul_apply, hs1]
        exact congrArg Sum.inl (attachSelfLoopAtInner_rot_inr_true G d₀)
      change (rotG'.firstReturn (fun x ↦ x ≠ a ∧ x ≠ b) w₂).1 = w₁.1
      rw [Perm.coe_firstReturn_apply,
        (rotG'.firstReturnTime_eq_iff (fun x ↦ x ≠ a ∧ x ≠ b) w₂).mpr
          ⟨by omega, hs2.symm ▸ w₁.2, fun m hm0 hm2 ↦ by
            obtain rfl : m = 1 := by omega
            rw [pow_one, hs1]; exact fun hc ↦ hc.2 rfl⟩, hs2]
    have hw_nloop : Gdel.edgeRev (Sum.inr w₁) ≠ Sum.inr w₂ := fun h ↦ by
      have hv := (G'.embedSurviving_innerDeleteEdgeRev a b rfl (Sum.inr w₁)).symm.trans
        (congrArg embedSurviving h)
      have hv' : L.subdivideEdgeRev (Sum.inr (Sum.inr false))
          (Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool (Sum.inl (Sum.inr (Sum.inl d₀)))) =
          Sum.inr (Sum.inl (Sum.inr false)) := hv
      dsimp only [L] at hv'
      rw [(attachSelfLoopAtInner G d₀).subdivideEdgeRev_inl_or_inr_inl,
        ite_eq_right_of_eq_false _ _ (eq_false
          (fun hc ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inr.inj hc)))),
        ite_eq_right_of_eq_false _ _ (eq_false (fun hc ↦ by cases hc))] at hv'
      have hs : (attachSelfLoopAtInner G d₀).edgeRev (Sum.inr (Sum.inl d₀)) =
          Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev (Sum.inr d₀))) :=
        sumBoolEdgeRev_inl G (Sum.inr d₀)
      have hv'' : Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool
          (Sum.inl (Equiv.sumAssoc (Fin (2 * n)) G.D Bool (Sum.inl (G.edgeRev (Sum.inr d₀))))) =
          Sum.inr (Sum.inl (Sum.inr false)) :=
        (congrArg (Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool ∘ Sum.inl) hs).symm.trans hv'
      rcases hge : G.edgeRev (Sum.inr d₀) with k' | x' <;> simp [hge] at hv''
    have hdel_eq : diagramClass n (ChromaticDiagram.mk Gdel) =
        diagramClass n (ChromaticDiagram.mk G) :=
      (diagramClass_smoothTwoValentEdge Gdel w₁ w₂ hw_ne hw_r1 hw_r2 hw_nloop).trans
        (congrArg (diagramClass n) (ChromaticDiagram.sound (digonDeleteSmoothIso G d₀ hd₀)))
    have hself : diagramClass n (ChromaticDiagram.mk L) =
        diagramClass n (ChromaticDiagram.mk L) - diagramClass n (ChromaticDiagram.mk G) :=
      hG'_eq_L.symm.trans (hrel1.trans (congrArg₂ Sub.sub hcon_eq hdel_eq))
    exact sub_eq_self.mp hself.symm

private noncomputable def lollipopContractIso {n : ℕ} (G : PreDiagram n)
    (u : Fin (2 * n) ⊕ G.D) :
    let G₁ := G.subdivideEdge u
    let H := attachLeafAtInner G₁ (Sum.inr false)
    (H.contractNonLoopInnerEdge (Sum.inr false) (Sum.inr true) rfl).Iso G₁ := by
  intro G₁ H
  let a : (G.D ⊕ Bool) ⊕ Bool := Sum.inr false
  let b : (G.D ⊕ Bool) ⊕ Bool := Sum.inr true
  have hne_inl : ∀ x : G.D ⊕ Bool, (Sum.inl x : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
      (Sum.inl x : (G.D ⊕ Bool) ⊕ Bool) ≠ b := fun _ ↦
    ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
     fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h)⟩
  let rotH : Perm ((G.D ⊕ Bool) ⊕ Bool) :=
    Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false) *
      (G.rot.sumCongr (Equiv.swap true false)).sumCongr 1
  have hra : rotH a = Sum.inl (Sum.inr false) := attachLeafAtInner_rot_inr_false G₁ _
  have hra_ne : rotH a ≠ a := fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (hra.symm.trans h))
  have hrb : rotH b = b := attachLeafAtInner_rot_inr_true G₁ _
  have hhr_f : rotH (Sum.inl (Sum.inr false)) = Sum.inl (Sum.inr true) := by
    dsimp only [rotH]; rw [Perm.mul_apply]; change Equiv.swap _ _ (Sum.inl (Sum.inr true)) = _
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hhr_t : rotH (Sum.inl (Sum.inr true)) = a := by
    dsimp only [rotH]; rw [Perm.mul_apply]; change Equiv.swap _ _ (Sum.inl (Sum.inr false)) = _
    exact Equiv.swap_apply_left _ _
  have hempty : IsEmpty {v : Unit // H.rot a = a ∧ H.rot b = b} :=
    ⟨fun v ↦ hra_ne v.2.1⟩
  let dartEq : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} ≃ G.D ⊕ Bool :=
    { toFun := fun
        | ⟨Sum.inl x, _⟩ => x
        | ⟨Sum.inr false, hz⟩ => (hz.1 rfl).elim
        | ⟨Sum.inr true, hz⟩ => (hz.2 rfl).elim
      invFun := fun x ↦ ⟨Sum.inl x, hne_inl x⟩
      left_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr false, hz⟩ => (hz.1 rfl).elim
        | ⟨Sum.inr true, hz⟩ => (hz.2 rfl).elim
      right_inv := fun _ ↦ rfl }
  refine
    { dartEquiv := dartEq
      isolatedEquiv := @Equiv.sumEmpty _ _ hempty
      circleEquiv := Equiv.refl _
      map_rot := fun z ↦ ?_
      map_edgeRev := fun y ↦ ?_ }
  · let z' : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} := z
    let keepD : (G.D ⊕ Bool) ⊕ Bool → Prop := fun w ↦ w ≠ a ∧ w ≠ b
    let σ : Perm ((G.D ⊕ Bool) ⊕ Bool) := Equiv.swap a b * rotH
    change dartEq (σ.firstReturn keepD z') = (G.rot.sumCongr (Equiv.swap true false)) (dartEq z')
    rcases z' with ⟨x | bH, hz⟩
    · rcases x with xG | bG
      · have hs1 : σ (Sum.inl (Sum.inl xG)) = Sum.inl (Sum.inl (G.rot xG)) := by
          dsimp only [σ, rotH]; rw [Perm.mul_apply, Perm.mul_apply]
          have hs_in : Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false)
              (Sum.inl (Sum.inl (G.rot xG)) : (G.D ⊕ Bool) ⊕ Bool) =
              Sum.inl (Sum.inl (G.rot xG)) :=
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
          change Equiv.swap a b (Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false)
            (Sum.inl (Sum.inl (G.rot xG)))) = _
          rw [hs_in]
          exact Equiv.swap_apply_of_ne_of_ne (hne_inl _).1 (hne_inl _).2
        have hfr := σ.firstReturn_apply_of_apply keepD (x := ⟨Sum.inl (Sum.inl xG), hz⟩)
          (hs1.symm ▸ hne_inl _)
        have hsub : (⟨σ (Sum.inl (Sum.inl xG)), hs1.symm ▸ hne_inl _⟩ : {w // keepD w}) =
            ⟨Sum.inl (Sum.inl (G.rot xG)), hne_inl _⟩ := Subtype.ext hs1
        rw [hfr, hsub]; rfl
      · cases bG
        · have hs1 : σ (Sum.inl (Sum.inr false)) = Sum.inl (Sum.inr true) := by
            dsimp only [σ]; rw [Perm.mul_apply, hhr_f]
            exact Equiv.swap_apply_of_ne_of_ne (hne_inl _).1 (hne_inl _).2
          have hfr := σ.firstReturn_apply_of_apply keepD (x := ⟨Sum.inl (Sum.inr false), hz⟩)
            (hs1.symm ▸ hne_inl _)
          have hsub : (⟨σ (Sum.inl (Sum.inr false)), hs1.symm ▸ hne_inl _⟩ : {w // keepD w}) =
              ⟨Sum.inl (Sum.inr true), hne_inl _⟩ := Subtype.ext hs1
          rw [hfr, hsub]; rfl
        · have hs1 : σ (Sum.inl (Sum.inr true)) = b := by
            dsimp only [σ]; rw [Perm.mul_apply, hhr_t]; exact Equiv.swap_apply_left a b
          have hs2 : (σ ^ 2) (Sum.inl (Sum.inr true)) = a := by
            rw [pow_two, Perm.mul_apply, hs1]; dsimp only [σ]; rw [Perm.mul_apply, hrb]
            exact Equiv.swap_apply_right a b
          have hs3 : (σ ^ 3) (Sum.inl (Sum.inr true)) = Sum.inl (Sum.inr false) := by
            rw [pow_succ', Perm.mul_apply, hs2]; dsimp only [σ]; rw [Perm.mul_apply, hra]
            exact Equiv.swap_apply_of_ne_of_ne (hne_inl _).1 (hne_inl _).2
          have hfr : σ.firstReturn keepD ⟨Sum.inl (Sum.inr true), hz⟩ =
              ⟨Sum.inl (Sum.inr false), hne_inl _⟩ := Subtype.ext <| by
            rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff keepD _).mpr
              ⟨by omega, hs3.symm ▸ hne_inl _, fun m hm0 hm3 ↦ by
                rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
                · rw [pow_one, hs1]; exact fun hc ↦ hc.2 rfl
                · rw [hs2]; exact fun hc ↦ hc.1 rfl⟩, hs3]
          rw [hfr]; rfl
    · cases bH
      · exact (hz.1 rfl).elim
      · exact (hz.2 rfl).elim
  · let y' : Fin (2 * n) ⊕ {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} := y
    let eA := Equiv.sumAssoc (Fin (2 * n)) (G.D ⊕ Bool) Bool
    let proj := (Equiv.refl (Fin (2 * n))).sumCongr dartEq
    have hemb : ∀ z : Fin (2 * n) ⊕ {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b},
        eA (Sum.inl (proj z)) = embedSurviving z := by
      rintro (k | ⟨x | bH, hz⟩)
      · rfl
      · rfl
      · cases bH
        · exact (hz.1 rfl).elim
        · exact (hz.2 rfl).elim
    apply (fun v₁ v₂ (h : eA (Sum.inl v₁) = eA (Sum.inl v₂)) ↦ Sum.inl.inj (eA.injective h))
    exact (hemb _).trans
      ((H.embedSurviving_innerDeleteEdgeRev a b rfl y').trans
        ((congrArg H.edgeRev (hemb y').symm).trans (sumBoolEdgeRev_inl G₁ (proj y'))))

/-- For `1 ≤ n`, adjoining a zero-valent isolated inner vertex to a chromatic diagram preserves its
class in the chromatic algebra $\mathcal{C}_n$. -/
theorem diagramClass_addIsolatedVertex {n : ℕ} (hn : 1 ≤ n) (G : ChromaticDiagram n) :
    diagramClass n G.addIsolatedVertex = diagramClass n G := by
  induction G using ChromaticDiagram.ind with
  | h G =>
    rw [ChromaticDiagram.addIsolatedVertex_mk]
    let b₀ : Fin (2 * n) := bottomPt n ⟨0, hn⟩
    let G₁ := G.subdivideEdge (Sum.inl b₀)
    have hG₁ : diagramClass n (ChromaticDiagram.mk G₁) = diagramClass n (ChromaticDiagram.mk G) :=
      diagramClass_subdivideEdge G (Sum.inl b₀)
    let isoSub : G₁.addIsolatedVertex.Iso
        (G.addIsolatedVertex.subdivideEdge (Sum.inl b₀)) :=
      { dartEquiv := Equiv.refl _, isolatedEquiv := Equiv.refl _, circleEquiv := Equiv.refl _,
        map_rot := fun _ ↦ rfl
        map_edgeRev := fun x ↦ by
          have hid : ∀ w : Fin (2 * n) ⊕ (G.D ⊕ Bool),
              ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.refl (G.D ⊕ Bool))) w = w := by
            rintro (_ | _) <;> rfl
          have hev : G₁.addIsolatedVertex.edgeRev x =
              (G.addIsolatedVertex.subdivideEdge (Sum.inl b₀)).edgeRev x := by
            rcases x with k | (d | (_ | _))
            · exact (G.subdivideEdgeRev_inl_or_inr_inl (Sum.inl b₀) (Sum.inl k)).trans
                (G.addIsolatedVertex.subdivideEdgeRev_inl_or_inr_inl (Sum.inl b₀) (Sum.inl k)).symm
            · exact (G.subdivideEdgeRev_inl_or_inr_inl (Sum.inl b₀) (Sum.inr d)).trans
                (G.addIsolatedVertex.subdivideEdgeRev_inl_or_inr_inl (Sum.inl b₀) (Sum.inr d)).symm
            · exact (G.subdivideEdgeRev_inr_false (Sum.inl b₀)).trans
                (G.addIsolatedVertex.subdivideEdgeRev_inr_false (Sum.inl b₀)).symm
            · exact (G.subdivideEdgeRev_inr_true (Sum.inl b₀)).trans
                (G.addIsolatedVertex.subdivideEdgeRev_inr_true (Sum.inl b₀)).symm
          exact (hid _).trans
            (hev.trans (congrArg (G.addIsolatedVertex.subdivideEdge (Sum.inl b₀)).edgeRev
              (hid x)).symm) }
    have hG₁_add : diagramClass n (ChromaticDiagram.mk G₁.addIsolatedVertex) =
        diagramClass n (ChromaticDiagram.mk G.addIsolatedVertex) :=
      (congrArg (diagramClass n) (ChromaticDiagram.sound isoSub)).trans
        (diagramClass_subdivideEdge G.addIsolatedVertex (Sum.inl b₀))
    let H := attachLeafAtInner G₁ (Sum.inr false)
    let a : (G.D ⊕ Bool) ⊕ Bool := Sum.inr false
    let b : (G.D ⊕ Bool) ⊕ Bool := Sum.inr true
    have hne_inl : ∀ x : G.D ⊕ Bool, (Sum.inl x : (G.D ⊕ Bool) ⊕ Bool) ≠ a ∧
        (Sum.inl x : (G.D ⊕ Bool) ⊕ Bool) ≠ b := fun _ ↦
      ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
       fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h)⟩
    let rotH : Perm ((G.D ⊕ Bool) ⊕ Bool) :=
      Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false) *
        (G.rot.sumCongr (Equiv.swap true false)).sumCongr 1
    have hra : rotH a = Sum.inl (Sum.inr false) := attachLeafAtInner_rot_inr_false G₁ _
    have hrb : rotH b = b := attachLeafAtInner_rot_inr_true G₁ _
    have hra_ne : rotH a ≠ a := fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (hra.symm.trans h))
    have h1H : (ChromaticDiagram.mk H).hasOneValentInnerVertex :=
      (ChromaticDiagram.hasOneValentInnerVertex_mk H).mpr ⟨b, hrb⟩
    have hH0 := diagramClass_eq_zero_of_hasOneValentInnerVertex h1H
    have hnl_ab : ¬ H.rot.SameCycle a b := fun hsc ↦
      Bool.noConfusion (Sum.inr.inj (hsc.symm.eq_of_left hrb))
    have hrel1 := diagramClass_nonLoopInnerEdge H a b rfl hnl_ab
    let isoCon := lollipopContractIso G (Sum.inl b₀)
    let isoUnit : {c : Bool // if c then H.rot a = a else H.rot b = b} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨false, hrb⟩,
        left_inv := fun z ↦ Subtype.ext (by
          rcases z with ⟨_ | _, hc⟩
          · rfl
          · exact (hra_ne hc).elim),
        right_inv := fun () ↦ rfl }
    let isoDel : (H.deleteNonLoopInnerEdge a b rfl).Iso G₁.addIsolatedVertex :=
      { dartEquiv := isoCon.dartEquiv
        isolatedEquiv := (Equiv.refl G₁.isolatedVertices).sumCongr isoUnit
        circleEquiv := Equiv.refl _
        map_rot := fun z ↦ by
          let z' : {x : (G.D ⊕ Bool) ⊕ Bool // x ≠ a ∧ x ≠ b} := z
          change isoCon.dartEquiv (rotH.firstReturn (fun w ↦ w ≠ a ∧ w ≠ b) z') =
            (G.rot.sumCongr (Equiv.swap true false)) (isoCon.dartEquiv z')
          rcases z' with ⟨(xG | bG) | bH, hz⟩
          · have hs1 : rotH (Sum.inl (Sum.inl xG)) = Sum.inl (Sum.inl (G.rot xG)) := by
              dsimp only [rotH]; rw [Perm.mul_apply]
              change Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false)
                (Sum.inl (Sum.inl (G.rot xG))) = _
              exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
            have hfr := rotH.firstReturn_apply_of_apply (fun w ↦ w ≠ a ∧ w ≠ b)
              (x := ⟨Sum.inl (Sum.inl xG), hz⟩) (hs1.symm ▸ hne_inl _)
            have hsub : (⟨rotH (Sum.inl (Sum.inl xG)), hs1.symm ▸ hne_inl _⟩ :
                {w // w ≠ a ∧ w ≠ b}) = ⟨Sum.inl (Sum.inl (G.rot xG)), hne_inl _⟩ :=
              Subtype.ext hs1
            rw [hfr, hsub]; rfl
          · cases bG
            · have hs1 : rotH (Sum.inl (Sum.inr false)) = Sum.inl (Sum.inr true) := by
                dsimp only [rotH]; rw [Perm.mul_apply]
                change Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false)
                  (Sum.inl (Sum.inr true)) = _
                exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
              have hfr := rotH.firstReturn_apply_of_apply (fun w ↦ w ≠ a ∧ w ≠ b)
                (x := ⟨Sum.inl (Sum.inr false), hz⟩) (hs1.symm ▸ hne_inl _)
              have hsub : (⟨rotH (Sum.inl (Sum.inr false)), hs1.symm ▸ hne_inl _⟩ :
                  {w // w ≠ a ∧ w ≠ b}) = ⟨Sum.inl (Sum.inr true), hne_inl _⟩ :=
                Subtype.ext hs1
              rw [hfr, hsub]; rfl
            · have hs1 : rotH (Sum.inl (Sum.inr true)) = a := by
                dsimp only [rotH]; rw [Perm.mul_apply]
                change Equiv.swap (Sum.inl (Sum.inr false)) (Sum.inr false)
                  (Sum.inl (Sum.inr false)) = _
                exact Equiv.swap_apply_left _ _
              have hs2 : (rotH ^ 2) (Sum.inl (Sum.inr true)) = Sum.inl (Sum.inr false) := by
                rw [pow_two, Perm.mul_apply, hs1, hra]
              have hfr : rotH.firstReturn (fun w ↦ w ≠ a ∧ w ≠ b) ⟨Sum.inl (Sum.inr true), hz⟩ =
                  ⟨Sum.inl (Sum.inr false), hne_inl _⟩ := Subtype.ext <| by
                rw [Perm.coe_firstReturn_apply,
                  (rotH.firstReturnTime_eq_iff (fun w ↦ w ≠ a ∧ w ≠ b) _).mpr
                    ⟨by omega, hs2.symm ▸ hne_inl _, fun m hm0 hm2 ↦ by
                      obtain rfl : m = 1 := by omega
                      rw [pow_one, hs1]; exact fun hc ↦ hc.1 rfl⟩, hs2]
              rw [hfr]; rfl
          · cases bH
            · exact (hz.1 rfl).elim
            · exact (hz.2 rfl).elim
        map_edgeRev := isoCon.map_edgeRev }
    have hcon_cls : diagramClass n (ChromaticDiagram.mk (H.contractNonLoopInnerEdge a b rfl)) =
        diagramClass n (ChromaticDiagram.mk G) :=
      (congrArg (diagramClass n) (ChromaticDiagram.sound isoCon)).trans hG₁
    have hdel_cls : diagramClass n (ChromaticDiagram.mk (H.deleteNonLoopInnerEdge a b rfl)) =
        diagramClass n (ChromaticDiagram.mk G.addIsolatedVertex) :=
      (congrArg (diagramClass n) (ChromaticDiagram.sound isoDel)).trans hG₁_add
    have hzero : (0 : ChromaticAlgebra n) =
        diagramClass n (ChromaticDiagram.mk G) -
          diagramClass n (ChromaticDiagram.mk G.addIsolatedVertex) :=
      hH0.symm.trans (hrel1.trans (congrArg₂ Sub.sub hcon_cls hdel_cls))
    exact (sub_eq_zero.mp hzero.symm).symm

/-- For `1 ≤ n`, adjoining a closed vertexless circle to a chromatic diagram multiplies its class
in the chromatic algebra $\mathcal{C}_n$ by `chromaticQ - 1`. -/
theorem diagramClass_addCircle {n : ℕ} (hn : 1 ≤ n) (G : ChromaticDiagram n) :
    diagramClass n G.addCircle = (chromaticQ - 1) • diagramClass n G := by
  induction G using ChromaticDiagram.ind with
  | h G =>
    rw [ChromaticDiagram.addCircle_mk]
    let S := adjoinSelfLoop G
    let d₁ : G.D ⊕ Bool := Sum.inr true
    let d₂ : G.D ⊕ Bool := Sum.inr false
    have hne_inl : ∀ x : G.D, (Sum.inl x : G.D ⊕ Bool) ≠ d₁ ∧
        (Sum.inl x : G.D ⊕ Bool) ≠ d₂ := fun _ ↦
      ⟨fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h),
       fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h)⟩
    let rotS : Perm (G.D ⊕ Bool) := G.rot.sumCongr (Equiv.swap true false)
    have hne : d₁ ≠ d₂ := fun h ↦ Bool.noConfusion (Sum.inr.inj h)
    have hr₁ : S.rot d₁ = d₂ := rfl
    have hr₂ : S.rot d₂ = d₁ := rfl
    have hloop : S.rot.SameCycle d₁ d₂ := ⟨1, rfl⟩
    have hrel3 := diagramClass_smoothTwoValentLoop S d₁ d₂ hne hr₁ hr₂ rfl
    have hrel2 := diagramClass_loopInnerEdge S d₁ d₂ rfl hloop
    let dartEq : {x : G.D ⊕ Bool // x ≠ d₁ ∧ x ≠ d₂} ≃ G.D :=
      { toFun := fun
          | ⟨Sum.inl x, _⟩ => x
          | ⟨Sum.inr true, hz⟩ => (hz.1 rfl).elim
          | ⟨Sum.inr false, hz⟩ => (hz.2 rfl).elim
        invFun := fun x ↦ ⟨Sum.inl x, hne_inl x⟩
        left_inv := fun
          | ⟨Sum.inl _, _⟩ => rfl
          | ⟨Sum.inr true, hz⟩ => (hz.1 rfl).elim
          | ⟨Sum.inr false, hz⟩ => (hz.2 rfl).elim
        right_inv := fun _ ↦ rfl }
    have hrot_eq : ∀ z : {x : G.D ⊕ Bool // x ≠ d₁ ∧ x ≠ d₂},
        dartEq ((rotS.firstReturn (fun x ↦ x ≠ d₁ ∧ x ≠ d₂)) z) = G.rot (dartEq z) := fun
      | ⟨Sum.inl x, hz⟩ => by
        have hs1 : rotS (Sum.inl x) = Sum.inl (G.rot x) := rfl
        have hfr := rotS.firstReturn_apply_of_apply (fun w ↦ w ≠ d₁ ∧ w ≠ d₂)
          (x := ⟨Sum.inl x, hz⟩) (hs1.symm ▸ hne_inl (G.rot x))
        have hsub : (⟨rotS (Sum.inl x), hs1.symm ▸ hne_inl (G.rot x)⟩ :
            {w // w ≠ d₁ ∧ w ≠ d₂}) = ⟨Sum.inl (G.rot x), hne_inl (G.rot x)⟩ :=
          Subtype.ext hs1
        rw [hfr, hsub]; rfl
      | ⟨Sum.inr true, hz⟩ => (hz.1 rfl).elim
      | ⟨Sum.inr false, hz⟩ => (hz.2 rfl).elim
    have hedge_eq : ∀ y : Fin (2 * n) ⊕ {x : G.D ⊕ Bool // x ≠ d₁ ∧ x ≠ d₂},
        ((Equiv.refl (Fin (2 * n))).sumCongr dartEq) (S.innerDeleteEdgeRev d₁ d₂ rfl y) =
          G.edgeRev (((Equiv.refl (Fin (2 * n))).sumCongr dartEq) y) := fun y ↦ by
      let eA := Equiv.sumAssoc (Fin (2 * n)) G.D Bool
      let proj := (Equiv.refl (Fin (2 * n))).sumCongr dartEq
      have hemb : ∀ z : Fin (2 * n) ⊕ {x : G.D ⊕ Bool // x ≠ d₁ ∧ x ≠ d₂},
          eA (Sum.inl (proj z)) = embedSurviving z := by
        rintro (k | ⟨x | b, hz⟩)
        · rfl
        · rfl
        · cases b
          · exact (hz.2 rfl).elim
          · exact (hz.1 rfl).elim
      apply (fun v₁ v₂ (h : eA (Sum.inl v₁) = eA (Sum.inl v₂)) ↦ Sum.inl.inj (eA.injective h))
      exact (hemb _).trans
        ((S.embedSurviving_innerDeleteEdgeRev d₁ d₂ rfl y).trans
          ((congrArg S.edgeRev (hemb y).symm).trans (sumBoolEdgeRev_inl G (proj y))))
    let isoCir : (S.smoothTwoValentLoop d₁ d₂ rfl).Iso G.addCircle :=
      { dartEquiv := dartEq, isolatedEquiv := Equiv.refl _, circleEquiv := Equiv.refl _,
        map_rot := hrot_eq, map_edgeRev := hedge_eq }
    let isoUnit : {u : Unit // S.rot d₁ = d₂ ∧ S.rot d₂ = d₁} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨(), ⟨hr₁, hr₂⟩⟩,
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun () ↦ rfl }
    let isoLoop : (S.deleteLoopInnerEdge d₁ d₂ rfl).Iso G.addIsolatedVertex :=
      { dartEquiv := dartEq
        isolatedEquiv := (Equiv.refl G.isolatedVertices).sumCongr isoUnit
        circleEquiv := Equiv.refl _
        map_rot := hrot_eq
        map_edgeRev := hedge_eq }
    rw [← congrArg (diagramClass n) (ChromaticDiagram.sound isoCir), ← hrel3, hrel2,
      congrArg (diagramClass n) (ChromaticDiagram.sound isoLoop),
      ← ChromaticDiagram.addIsolatedVertex_mk, diagramClass_addIsolatedVertex hn]

/-! ### 5. Literal `HasNoInnerEdges` vs. Repaired Basis Carrier $B_n$ -/

/-- The literal no-inner-edges subtype `{G : ChromaticDiagram n // G.HasNoInnerEdges}` is infinite
for every order `n : ℕ`. -/
instance instInfiniteHasNoInnerEdges (n : ℕ) :
    Infinite {G : ChromaticDiagram n // G.HasNoInnerEdges} := by
  have hno : ∀ m : ℕ, (ChromaticDiagram.addIsolatedVertex^[m]
      (ChromaticDiagram.verticalIdentity n)).HasNoInnerEdges := fun m ↦ by
    induction m with
    | zero => exact (ChromaticDiagram.isBasisDiagram_verticalIdentity n).hasNoInnerEdges
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      induction hG : ChromaticDiagram.addIsolatedVertex^[m]
          (ChromaticDiagram.verticalIdentity n) using ChromaticDiagram.ind with
      | h G =>
        rw [hG] at ih
        rw [ChromaticDiagram.addIsolatedVertex_mk, ChromaticDiagram.hasNoInnerEdges_mk_iff]
        exact (ChromaticDiagram.hasNoInnerEdges_mk_iff G).mp ih
  refine Infinite.of_injective
    (fun m : ℕ ↦ ⟨ChromaticDiagram.addIsolatedVertex^[m] (ChromaticDiagram.verticalIdentity n),
      hno m⟩)
    fun m₁ m₂ hm ↦ ?_
  have hcount : ∀ m : ℕ,
      (ChromaticDiagram.addIsolatedVertex^[m]
        (ChromaticDiagram.verticalIdentity n)).isolatedVertexCount = m := fun m ↦ by
    induction m with
    | zero => exact (ChromaticDiagram.isBasisDiagram_verticalIdentity n).isolatedVertexCount_eq_zero
    | succ m ih =>
      rw [Function.iterate_succ_apply', ChromaticDiagram.isolatedVertexCount_addIsolatedVertex, ih]
  simpa [hcount] using
    congrArg (fun x : {G : ChromaticDiagram n // G.HasNoInnerEdges} ↦ x.1.isolatedVertexCount) hm

/-- For `1 ≤ n`, the literal no-inner-edges family `{G : ChromaticDiagram n // G.HasNoInnerEdges}`
is not linearly independent in `ChromaticAlgebra n` over `ChromaticField`. -/
theorem not_linearIndependent_hasNoInnerEdges {n : ℕ} (hn : 1 ≤ n) :
    ¬ LinearIndependent ChromaticField
      (fun x : {G : ChromaticDiagram n // G.HasNoInnerEdges} ↦ diagramClass n x.1) := by
  intro hli
  let x₀ : {G : ChromaticDiagram n // G.HasNoInnerEdges} :=
    ⟨ChromaticDiagram.verticalIdentity n,
      (ChromaticDiagram.isBasisDiagram_verticalIdentity n).hasNoInnerEdges⟩
  let x₁ : {G : ChromaticDiagram n // G.HasNoInnerEdges} :=
    ⟨(ChromaticDiagram.verticalIdentity n).addIsolatedVertex, by
      induction hG : ChromaticDiagram.verticalIdentity n using ChromaticDiagram.ind with
      | h G =>
        have h0 := hG ▸ (ChromaticDiagram.isBasisDiagram_verticalIdentity n).hasNoInnerEdges
        rw [ChromaticDiagram.addIsolatedVertex_mk, ChromaticDiagram.hasNoInnerEdges_mk_iff]
        exact (ChromaticDiagram.hasNoInnerEdges_mk_iff G).mp h0⟩
  have hne : x₁ ≠ x₀ := fun h ↦ by
    have hc :=
      congrArg (fun x : {G : ChromaticDiagram n // G.HasNoInnerEdges} ↦ x.1.isolatedVertexCount) h
    have hc1 : x₁.1.isolatedVertexCount = 1 := by
      dsimp only [x₁]
      rw [ChromaticDiagram.isolatedVertexCount_addIsolatedVertex,
        (ChromaticDiagram.isBasisDiagram_verticalIdentity n).isolatedVertexCount_eq_zero]
    have hc0 : x₀.1.isolatedVertexCount = 0 :=
      (ChromaticDiagram.isBasisDiagram_verticalIdentity n).isolatedVertexCount_eq_zero
    rw [hc1, hc0] at hc
    exact one_ne_zero hc
  have heq : diagramClass n x₁.1 = diagramClass n x₀.1 :=
    diagramClass_addIsolatedVertex hn (ChromaticDiagram.verticalIdentity n)
  exact hne (hli.injective heq)

end Papers.arxiv_2401_06095

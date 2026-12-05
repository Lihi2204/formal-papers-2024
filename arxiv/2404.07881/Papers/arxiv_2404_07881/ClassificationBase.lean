module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.HermiteVector
public import Papers.arxiv_2404_07881.HermiteScalar
public import Papers.arxiv_2404_07881.AsymptoticNormality

import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quotient-Level Factorization and Asymptotic Gaussian Polynomials (`lem:scalar-to-vector`)

Provides the quotient-level root/floating factorization (`lem:scalar-to-vector`), full Hermite
expansion of rooted forests, and the asymptotic Gaussian polynomial space (`ZInfVectorPoly`,
`ZInfScalarPoly`, `gaussianExpect`, `evalDiagPoly`) used by `Classification.lean` to prove
Theorems `thm:classification` and `all-moments` from Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881`).
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Polynomial

/-! ### Section 1: Quotient-Level Root/Floating Factorization (`lem:scalar-to-vector`) -/

private lemma simpleGraphOfEdges_reachable_iff_iso {α β : VectorDiagram}
    (f : VectorDiagram.Iso α β) (u v : Fin (α.numNonRoot + 1)) :
    (simpleGraphOfEdges β.allEdges).Reachable (f.toEquiv u) (f.toEquiv v) ↔
      (simpleGraphOfEdges α.allEdges).Reachable u v := by
  have hadj : ∀ x y : Fin (α.numNonRoot + 1),
      (simpleGraphOfEdges β.allEdges).Adj (f.toEquiv x) (f.toEquiv y) ↔
        (simpleGraphOfEdges α.allEdges).Adj x y := by
    intro x y
    have hall : α.allEdges.map (Sym2.map f.toEquiv) = β.allEdges := by
      simp [VectorDiagram.allEdges_eq, f.map_edges1, f.map_edges2]
    simp only [simpleGraphOfEdges_adj_eq, f.toEquiv.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [← hall, Multiset.mem_map]
    constructor
    · rintro ⟨e, he, hEq⟩
      have hEq' : e = s(x, y) :=
        Sym2.map.injective f.toEquiv.injective (hEq.trans (Sym2.map_mk f.toEquiv x y).symm)
      rwa [← hEq']
    · intro h; exact ⟨s(x, y), h, rfl⟩
  let eG : simpleGraphOfEdges α.allEdges ≃g simpleGraphOfEdges β.allEdges :=
    { toEquiv := f.toEquiv
      map_rel_iff' := fun {x y} ↦ hadj x y }
  constructor
  · rintro ⟨p⟩
    exact ⟨p.map eG.symm.toHom |>.copy (f.toEquiv.symm_apply_apply u)
      (f.toEquiv.symm_apply_apply v)⟩
  · rintro ⟨p⟩; exact ⟨p.map eG.toHom⟩

/-- A `VectorDiagram.Iso` restricts to an isomorphism of root components. -/
noncomputable def VectorDiagram.Iso.rootComponentIso {α β : VectorDiagram}
    (f : VectorDiagram.Iso α β) :
    VectorDiagram.Iso α.rootComponent β.rootComponent := by
  classical
  have hmem : ∀ v : Fin (α.numNonRoot + 1),
      f.toEquiv v ∈ β.rootComponentSet ↔ v ∈ α.rootComponentSet := by
    intro v
    change f.toEquiv v ∈ compOf β.allEdges 0 ↔ v ∈ compOf α.allEdges 0
    rw [mem_compOf_iff, mem_compOf_iff, ← f.map_root]
    exact simpleGraphOfEdges_reachable_iff_iso f 0 v
  let eSub : { v : Fin (α.numNonRoot + 1) // v ∈ α.rootComponentSet } ≃
      { v : Fin (β.numNonRoot + 1) // v ∈ β.rootComponentSet } :=
    { toFun := fun v ↦ ⟨f.toEquiv v.1, (hmem v.1).mpr v.2⟩
      invFun := fun v ↦ ⟨f.toEquiv.symm v.1, (hmem _).mp (by simp [v.2])⟩
      left_inv := fun v ↦ Subtype.ext (f.toEquiv.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (f.toEquiv.apply_symm_apply v.1) }
  let eTot : Fin (α.rootComponentSet.card - 1 + 1) ≃ Fin (β.rootComponentSet.card - 1 + 1) :=
    (α.rootCompEquiv.symm.trans eSub).trans β.rootCompEquiv
  have hpt : ∀ v : { v // v ∈ α.rootComponentSet },
      eTot (α.rootCompEquiv v) = β.rootCompEquiv ⟨f.toEquiv v.1, (hmem v.1).mpr v.2⟩ := fun v ↦ by
    change β.rootCompEquiv (eSub (α.rootCompEquiv.symm (α.rootCompEquiv v))) = _
    rw [α.rootCompEquiv.symm_apply_apply]; rfl
  have hmap_edges : ∀ (Eα : Multiset (Sym2 (Fin (α.numNonRoot + 1))))
      (Eβ : Multiset (Sym2 (Fin (β.numNonRoot + 1)))),
      Eα.map (Sym2.map f.toEquiv) = Eβ →
      ((edgesIn α.rootComponentSet Eα).map (Sym2.map
        (fun v ↦ if hv : v ∈ α.rootComponentSet then α.rootCompEquiv ⟨v, hv⟩ else 0))).map
          (Sym2.map eTot) =
      (edgesIn β.rootComponentSet Eβ).map (Sym2.map
        (fun v ↦ if hv : v ∈ β.rootComponentSet then β.rootCompEquiv ⟨v, hv⟩ else 0)) := by
    intro Eα Eβ hE
    rw [← hE, ← edgesIn_map_equiv f.toEquiv (fun v ↦ (hmem v).symm),
      Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    have hall := (mem_edgesIn_iff.mp he).2
    induction e using Sym2.ind with | _ x y =>
    have hx : x ∈ α.rootComponentSet := hall x (Sym2.mem_mk_left x y)
    have hy : y ∈ α.rootComponentSet := hall y (Sym2.mem_mk_right x y)
    have hfx : f.toEquiv x ∈ β.rootComponentSet := (hmem x).mpr hx
    have hfy : f.toEquiv y ∈ β.rootComponentSet := (hmem y).mpr hy
    simp only [Function.comp_apply, Sym2.map_mk, hx, hy, hfx, hfy, ↓reduceDIte,
      hpt ⟨x, hx⟩, hpt ⟨y, hy⟩]
  exact {
    toEquiv := eTot
    map_root := by
      change eTot (0 : Fin (α.rootComponentSet.card - 1 + 1)) =
        (0 : Fin (β.rootComponentSet.card - 1 + 1))
      have h0α : (0 : Fin (α.rootComponentSet.card - 1 + 1)) =
          α.rootCompEquiv ⟨0, mem_compOf_self α.allEdges 0⟩ := α.rootCompEquiv_zero.symm
      have h0β : (0 : Fin (β.rootComponentSet.card - 1 + 1)) =
          β.rootCompEquiv ⟨0, mem_compOf_self β.allEdges 0⟩ := β.rootCompEquiv_zero.symm
      rw [h0α, hpt, h0β]
      congr 1; exact Subtype.ext f.map_root
    map_edges1 := hmap_edges α.edges1 β.edges1 f.map_edges1
    map_edges2 := hmap_edges α.edges2 β.edges2 f.map_edges2 }

/-- A `VectorDiagram.Iso` restricts to an isomorphism of floating scalar parts. -/
noncomputable def VectorDiagram.Iso.floatingPartIso {α β : VectorDiagram}
    (f : VectorDiagram.Iso α β) :
    ScalarDiagram.Iso α.floatingPart β.floatingPart := by
  classical
  have hmem : ∀ v : Fin (α.numNonRoot + 1),
      f.toEquiv v ∈ β.floatingVertsSet ↔ v ∈ α.floatingVertsSet := by
    intro v
    simp only [VectorDiagram.floatingVertsSet_eq, VectorDiagram.rootComponentSet_eq,
      Finset.mem_sdiff, Finset.mem_univ, true_and, mem_compOf_iff]
    rw [← f.map_root]
    exact not_congr (simpleGraphOfEdges_reachable_iff_iso f 0 v)
  let eSub : { v : Fin (α.numNonRoot + 1) // v ∈ α.floatingVertsSet } ≃
      { v : Fin (β.numNonRoot + 1) // v ∈ β.floatingVertsSet } :=
    { toFun := fun v ↦ ⟨f.toEquiv v.1, (hmem v.1).mpr v.2⟩
      invFun := fun v ↦ ⟨f.toEquiv.symm v.1, (hmem _).mp (by simp [v.2])⟩
      left_inv := fun v ↦ Subtype.ext (f.toEquiv.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (f.toEquiv.apply_symm_apply v.1) }
  let eTot : Fin α.floatingVertsSet.card ≃ Fin β.floatingVertsSet.card :=
    (α.floatVertsEquiv.symm.trans eSub).trans β.floatVertsEquiv
  have hpt : ∀ v : { v // v ∈ α.floatingVertsSet },
      eTot (α.floatVertsEquiv v) = β.floatVertsEquiv ⟨f.toEquiv v.1, (hmem v.1).mpr v.2⟩ :=
        fun v ↦ by
    change β.floatVertsEquiv (eSub (α.floatVertsEquiv.symm (α.floatVertsEquiv v))) = _
    rw [α.floatVertsEquiv.symm_apply_apply]; rfl
  have hne_iff : α.floatingVertsSet.Nonempty ↔ β.floatingVertsSet.Nonempty :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨f.toEquiv v, (hmem v).mpr hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨f.toEquiv.symm w, (hmem _).mp (by simp [hw])⟩⟩
  have hmap_edges : ∀ (Eα : Multiset (Sym2 (Fin (α.numNonRoot + 1))))
      (Eβ : Multiset (Sym2 (Fin (β.numNonRoot + 1)))),
      Eα.map (Sym2.map f.toEquiv) = Eβ →
      (if hne : α.floatingVertsSet.Nonempty then
        (edgesIn α.floatingVertsSet Eα).map (Sym2.map
          (fun v ↦ if hv : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, hv⟩
            else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩))
      else 0).map (Sym2.map eTot) =
      if hne : β.floatingVertsSet.Nonempty then
        (edgesIn β.floatingVertsSet Eβ).map (Sym2.map
          (fun v ↦ if hv : v ∈ β.floatingVertsSet then β.floatVertsEquiv ⟨v, hv⟩
            else β.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩))
      else 0 := by
    intro Eα Eβ hE
    by_cases hneα : α.floatingVertsSet.Nonempty
    · have hneβ : β.floatingVertsSet.Nonempty := hne_iff.mp hneα
      rw [dite_eq_left hneα, dite_eq_left hneβ, ← hE,
        ← edgesIn_map_equiv f.toEquiv (fun v ↦ (hmem v).symm),
        Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun e he ↦ ?_
      have hall := (mem_edgesIn_iff.mp he).2
      induction e using Sym2.ind with | _ x y =>
      have hx : x ∈ α.floatingVertsSet := hall x (Sym2.mem_mk_left x y)
      have hy : y ∈ α.floatingVertsSet := hall y (Sym2.mem_mk_right x y)
      have hfx : f.toEquiv x ∈ β.floatingVertsSet := (hmem x).mpr hx
      have hfy : f.toEquiv y ∈ β.floatingVertsSet := (hmem y).mpr hy
      simp only [Function.comp_apply, Sym2.map_mk, hx, hy, hfx, hfy, ↓reduceDIte,
        hpt ⟨x, hx⟩, hpt ⟨y, hy⟩]
    · have hneβ : ¬β.floatingVertsSet.Nonempty := fun h ↦ hneα (hne_iff.mpr h)
      rw [dite_eq_right hneα, dite_eq_right hneβ]
      rfl
  exact {
    toEquiv := eTot
    map_edges1 := hmap_edges α.edges1 β.edges1 f.map_edges1
    map_edges2 := hmap_edges α.edges2 β.edges2 f.map_edges2 }

theorem ScalarDiagram.Iso.numIsolatedComponents_eq {α β : ScalarDiagram}
    (f : ScalarDiagram.Iso α β) :
    α.numIsolatedComponents = β.numIsolatedComponents := by
  classical
  have hadj : ∀ x y : Fin α.numVerts,
      (simpleGraphOfEdges β.allEdges).Adj (f.toEquiv x) (f.toEquiv y) ↔
        (simpleGraphOfEdges α.allEdges).Adj x y := by
    intro x y
    have hall : α.allEdges.map (Sym2.map f.toEquiv) = β.allEdges := by
      simp [ScalarDiagram.allEdges_eq, f.map_edges1, f.map_edges2]
    simp only [simpleGraphOfEdges_adj_eq, f.toEquiv.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [← hall, Multiset.mem_map]
    constructor
    · rintro ⟨e, he, hEq⟩
      have hEq' : e = s(x, y) :=
        Sym2.map.injective f.toEquiv.injective (hEq.trans (Sym2.map_mk f.toEquiv x y).symm)
      rwa [← hEq']
    · intro h; exact ⟨s(x, y), h, rfl⟩
  let eG : simpleGraphOfEdges α.allEdges ≃g simpleGraphOfEdges β.allEdges :=
    { toEquiv := f.toEquiv
      map_rel_iff' := fun {x y} ↦ hadj x y }
  have hcomp_img : ∀ v : Fin α.numVerts,
      (compOf α.allEdges v).image f.toEquiv = compOf β.allEdges (f.toEquiv v) := by
    intro v
    ext w
    simp only [Finset.mem_image, mem_compOf_iff]
    constructor
    · rintro ⟨u, ⟨p⟩, rfl⟩; exact ⟨p.map eG.toHom⟩
    · rintro ⟨p⟩
      refine ⟨f.toEquiv.symm w, ⟨p.map eG.symm.toHom |>.copy
        (f.toEquiv.symm_apply_apply v) rfl⟩, f.toEquiv.apply_symm_apply w⟩
  have hiso_iff : ∀ v : Fin α.numVerts, f.toEquiv v ∈ β.isolatedSet ↔ v ∈ α.isolatedSet := by
    intro v
    simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    have hall : α.allEdges.map (Sym2.map f.toEquiv) = β.allEdges := by
      simp [ScalarDiagram.allEdges_eq, f.map_edges1, f.map_edges2]
    constructor
    · intro hβ e he hve
      have he' : Sym2.map f.toEquiv e ∈ β.allEdges := by
        rw [← hall]; exact Multiset.mem_map_of_mem _ he
      have hve' : f.toEquiv v ∈ Sym2.map f.toEquiv e := Sym2.mem_map.mpr ⟨v, hve, rfl⟩
      rcases hβ _ he' hve' with hd | hc2
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
        exact f.toEquiv.injective hd
      · right
        rw [← hall,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective f.toEquiv.injective)] at hc2
        exact hc2
    · intro hα e he hve
      rw [← hall, Multiset.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      have hve₀ : v ∈ e₀ := by
        induction e₀ using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hve ⊢
        rcases hve with h | h
        · exact Or.inl (f.toEquiv.injective h)
        · exact Or.inr (f.toEquiv.injective h)
      rcases hα e₀ he₀ hve₀ with hd | hc2
      · left
        induction e₀ using Sym2.ind with | _ x y =>
        simp only [Sym2.mk_isDiag_iff, Sym2.map_mk] at hd ⊢
        rw [hd]
      · right
        rw [← hall, Multiset.count_map_eq_count' _ _ (Sym2.map.injective f.toEquiv.injective)]
        exact hc2
  change ((componentsFinset α.allEdges).filter (fun S ↦ S ⊆ α.isolatedSet)).card =
    ((componentsFinset β.allEdges).filter (fun S ↦ S ⊆ β.isolatedSet)).card
  refine Finset.card_bij (fun S _ ↦ S.image f.toEquiv) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_)
    (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, componentsFinset_eq, Finset.mem_image, Finset.mem_univ, true_and]
      at hS ⊢
    rcases hS with ⟨⟨v, rfl⟩, hsub⟩
    refine ⟨⟨f.toEquiv v, (hcomp_img v).symm⟩, ?_⟩
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact (hiso_iff u).mpr (hsub hu)
  · ext x
    have hx : f.toEquiv x ∈ S₁.image f.toEquiv ↔ f.toEquiv x ∈ S₂.image f.toEquiv := by rw [hEq]
    simpa [Finset.mem_image, f.toEquiv.injective.eq_iff] using hx
  · simp only [Finset.mem_filter, componentsFinset_eq, Finset.mem_image, Finset.mem_univ, true_and]
      at hT
    rcases hT with ⟨⟨w, rfl⟩, hsub⟩
    refine ⟨compOf α.allEdges (f.toEquiv.symm w), ?_, ?_⟩
    · simp only [Finset.mem_filter, componentsFinset_eq, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨⟨f.toEquiv.symm w, rfl⟩, fun u hu ↦ ?_⟩
      refine (hiso_iff u).mp (hsub ?_)
      have h1 : f.toEquiv u ∈ (compOf α.allEdges (f.toEquiv.symm w)).image f.toEquiv :=
        Finset.mem_image_of_mem _ hu
      rwa [hcomp_img, f.toEquiv.apply_symm_apply] at h1
    · rw [hcomp_img, f.toEquiv.apply_symm_apply]

/-- Combinatorial exponent of a `FourierDiagram`. -/
def FourierDiagram.combExponent (α : FourierDiagram) : ℤ :=
  (α.numNonRoot : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedCard : ℤ)

theorem FourierDiagram.combExponent_mk (a : VectorDiagram) :
    (FourierDiagram.mk a).combExponent = a.combExponent := by
  rfl

/-- Combinatorial exponent of a `ScalarFourierDiagram`. -/
def ScalarFourierDiagram.combExponent (α : ScalarFourierDiagram) : ℤ :=
  (α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedCard : ℤ)

theorem ScalarFourierDiagram.combExponent_mk (a : ScalarDiagram) :
    (ScalarFourierDiagram.mk a).combExponent = a.combExponent := by
  rfl

/-- Number of isolated connected components of a `ScalarFourierDiagram`. -/
noncomputable def ScalarFourierDiagram.numIsolatedComponents (α : ScalarFourierDiagram) : ℕ :=
  Quotient.liftOn α ScalarDiagram.numIsolatedComponents
    (fun _ _ ⟨f⟩ ↦ f.numIsolatedComponents_eq)

theorem ScalarFourierDiagram.numIsolatedComponents_mk (a : ScalarDiagram) :
    (ScalarFourierDiagram.mk a).numIsolatedComponents = a.numIsolatedComponents := by
  rfl

theorem ScalarFourierDiagram.numComponents_mk (a : ScalarDiagram) :
    (ScalarFourierDiagram.mk a).numComponents = a.numComponents := by
  rfl

/-- Root connected component of a `FourierDiagram`. -/
noncomputable def FourierDiagram.rootComponent (α : FourierDiagram) : FourierDiagram :=
  Quotient.liftOn α (fun a ↦ FourierDiagram.mk a.rootComponent)
    (fun _ _ ⟨f⟩ ↦ Quotient.sound ⟨f.rootComponentIso⟩)

/-- Floating scalar part of a `FourierDiagram`. -/
noncomputable def FourierDiagram.floatingPart (α : FourierDiagram) : ScalarFourierDiagram :=
  Quotient.liftOn α (fun a ↦ ScalarFourierDiagram.mk a.floatingPart)
    (fun _ _ ⟨f⟩ ↦ Quotient.sound ⟨f.floatingPartIso⟩)

theorem FourierDiagram.rootComponent_mk (a : VectorDiagram) :
    (FourierDiagram.mk a).rootComponent = FourierDiagram.mk a.rootComponent := by
  rfl

theorem FourierDiagram.floatingPart_mk (a : VectorDiagram) :
    (FourierDiagram.mk a).floatingPart = ScalarFourierDiagram.mk a.floatingPart := by
  rfl

/-- Number of isolated floating connected components of a `FourierDiagram`. -/
noncomputable def FourierDiagram.numFloatingIsolatedComponents (α : FourierDiagram) : ℕ :=
  α.floatingPart.numIsolatedComponents

theorem FourierDiagram.numFloatingComponents_mk (a : VectorDiagram) :
    (FourierDiagram.mk a).numFloatingComponents = a.numFloatingComponents := by
  rfl

theorem FourierDiagram.numFloatingIsolatedComponents_mk (a : VectorDiagram) :
    (FourierDiagram.mk a).numFloatingIsolatedComponents = a.numFloatingIsolatedComponents := by
  rfl

private lemma edgesIn_le {V : Type*} (S : Finset V) (M : Multiset (Sym2 V)) :
    edgesIn S M ≤ M := by
  classical
  rw [Multiset.le_iff_count]
  intro e
  by_cases h : ∀ v ∈ e, v ∈ S
  · rw [count_edgesIn_of_mem h]
  · have hc : (edgesIn S M).count e = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ h (mem_edgesIn_iff.mp hm).2
    omega

private lemma edgesIn_eq_self {V : Type*} (S : Finset V) (M : Multiset (Sym2 V))
    (h : ∀ v : V, v ∈ S) : edgesIn S M = M := by
  classical
  ext e
  exact count_edgesIn_of_mem (fun v _ ↦ h v)

/-- Root connected component of a rooted forest $\alpha \in \mathcal{F}$, which is a rooted tree
$\alpha_{\smallrootpic} \in \mathcal{T}$. -/
noncomputable def RootedForest.rootComponent (α : RootedForest) : RootedTree :=
  ⟨α.1.rootComponent, by
    rcases α with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ a =>
      have hprop : a.rootComponent.IsProper := by
        let mapR (v : Fin (a.numNonRoot + 1)) : Fin ((a.rootComponentSet.card - 1) + 1) :=
          if hv : v ∈ a.rootComponentSet then a.rootCompEquiv ⟨v, hv⟩ else 0
        refine ⟨?_, ?_, ?_⟩
        · change (edgesIn a.rootComponentSet a.edges2).map (Sym2.map mapR) = 0
          rw [hq.1.1]; simp [edgesIn_eq]
        · change ((edgesIn a.rootComponentSet a.edges1).map (Sym2.map mapR)).Nodup
          have hnd : (edgesIn a.rootComponentSet a.edges1).Nodup :=
            Multiset.nodup_of_le (edgesIn_le _ _) hq.1.2.1
          rw [Multiset.nodup_map_iff_inj_on hnd]
          intro e₁ he₁ e₂ he₂ hEq
          have hall₁ := (mem_edgesIn_iff.mp he₁).2
          have hall₂ := (mem_edgesIn_iff.mp he₂).2
          induction e₁ using Sym2.ind with | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with | _ x₂ y₂ =>
          have hx₁ := hall₁ x₁ (Sym2.mem_mk_left _ _)
          have hy₁ := hall₁ y₁ (Sym2.mem_mk_right _ _)
          have hx₂ := hall₂ x₂ (Sym2.mem_mk_left _ _)
          have hy₂ := hall₂ y₂ (Sym2.mem_mk_right _ _)
          simp only [Sym2.map_mk, mapR, hx₁, hy₁, hx₂, hy₂, ↓reduceDIte, Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' := congrArg Subtype.val (a.rootCompEquiv.injective h1)
            have h2' := congrArg Subtype.val (a.rootCompEquiv.injective h2)
            dsimp only at h1' h2'; rw [h1', h2']
          · have h1' := congrArg Subtype.val (a.rootCompEquiv.injective h1)
            have h2' := congrArg Subtype.val (a.rootCompEquiv.injective h2)
            dsimp only at h1' h2'; rw [h1', h2', Sym2.eq_swap]
        · intro e he hd
          dsimp only [VectorDiagram.rootComponent_edges1] at he
          obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
          obtain ⟨he₀_mem, hall⟩ := mem_edgesIn_iff.mp he₀
          induction e₀ using Sym2.ind with | _ x y =>
          have hx := hall x (Sym2.mem_mk_left _ _)
          have hy := hall y (Sym2.mem_mk_right _ _)
          simp only [Sym2.map_mk, hx, hy, ↓reduceDIte] at hd
          have hxy : x = y := congrArg Subtype.val
            (a.rootCompEquiv.injective (Sym2.mk_isDiag_iff.mp hd))
          exact hq.1.2.2 s(x, y) he₀_mem (by simp [hxy])
      refine ⟨hprop, a.rootComponent_isConnected, ?_⟩
      intro v p hp
      let hom : a.rootComponent.underlyingGraph →g a.underlyingGraph :=
        { toFun := fun x ↦ (a.rootCompEquiv.symm x).1
          map_rel' := fun {x y} hxy ↦ by
            refine ⟨fun h ↦ hxy.1 (a.rootCompEquiv.symm.injective (Subtype.ext h)), ?_⟩
            rcases Multiset.mem_add.mp hxy.2 with h1 | h2
            · dsimp only [VectorDiagram.rootComponent_edges1] at h1
              obtain ⟨e₀, he₀, hEq⟩ := Multiset.mem_map.mp h1
              obtain ⟨he₀_mem, hall⟩ := mem_edgesIn_iff.mp he₀
              induction e₀ using Sym2.ind with | _ u w =>
              have hu := hall u (Sym2.mem_mk_left _ _)
              have hw := hall w (Sym2.mem_mk_right _ _)
              simp only [Sym2.map_mk, hu, hw, ↓reduceDIte] at hEq
              have hEq' :
                  s(u, w) = s((a.rootCompEquiv.symm x).1, (a.rootCompEquiv.symm y).1) := by
                rcases Sym2.eq_iff.mp hEq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · rw [← h1', ← h2', a.rootCompEquiv.symm_apply_apply,
                    a.rootCompEquiv.symm_apply_apply]
                · rw [← h1', ← h2', a.rootCompEquiv.symm_apply_apply,
                    a.rootCompEquiv.symm_apply_apply, Sym2.eq_swap]
              exact Multiset.mem_add.mpr (Or.inl (hEq' ▸ he₀_mem))
            · rw [hprop.1] at h2; exact False.elim (Multiset.notMem_zero _ h2) }
      exact hq.2 (p.map hom) (hp.map (fun x y h ↦
        a.rootCompEquiv.symm.injective (Subtype.ext h)))⟩

/-- Floating scalar part of a rooted forest $\alpha \in \mathcal{F}$, which is an unlabeled forest
$\alpha_{\textnormal{float}} \in \mathcal{F}_{\mathrm{scalar}}$. -/
noncomputable def RootedForest.floatingPart (α : RootedForest) : UnlabeledForest :=
  ⟨α.1.floatingPart, by
    rcases α with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ a =>
      have hprop : a.floatingPart.IsProper := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [VectorDiagram.floatingPart_edges2]
          split_ifs with hne
          · rw [hq.1.1]; simp [edgesIn_eq]; rfl
          · rfl
        · dsimp only [VectorDiagram.floatingPart_edges1]
          split_ifs with hne
          · have hnd : (edgesIn a.floatingVertsSet a.edges1).Nodup :=
              Multiset.nodup_of_le (edgesIn_le _ _) hq.1.2.1
            refine (Multiset.nodup_map_iff_inj_on hnd).mpr fun e₁ he₁ e₂ he₂ hEq ↦ ?_
            have hall₁ := (mem_edgesIn_iff.mp he₁).2
            have hall₂ := (mem_edgesIn_iff.mp he₂).2
            induction e₁ using Sym2.ind with | _ x₁ y₁ =>
            induction e₂ using Sym2.ind with | _ x₂ y₂ =>
            have hpt : ∀ (v : Fin (a.numNonRoot + 1)) (hv : v ∈ a.floatingVertsSet),
                (if h : v ∈ a.floatingVertsSet then a.floatVertsEquiv ⟨v, h⟩
                  else a.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩) =
                a.floatVertsEquiv ⟨v, hv⟩ := fun _ hv ↦ dite_eq_left hv
            have hEq' : s(a.floatVertsEquiv ⟨x₁, hall₁ x₁ (Sym2.mem_mk_left _ _)⟩,
                a.floatVertsEquiv ⟨y₁, hall₁ y₁ (Sym2.mem_mk_right _ _)⟩) =
                s(a.floatVertsEquiv ⟨x₂, hall₂ x₂ (Sym2.mem_mk_left _ _)⟩,
                a.floatVertsEquiv ⟨y₂, hall₂ y₂ (Sym2.mem_mk_right _ _)⟩) := by
              refine (congrArg₂ (fun u w ↦ s(u, w))
                (hpt x₁ (hall₁ x₁ (Sym2.mem_mk_left _ _)))
                (hpt y₁ (hall₁ y₁ (Sym2.mem_mk_right _ _)))).symm.trans (hEq.trans ?_)
              exact congrArg₂ (fun u w ↦ s(u, w))
                (hpt x₂ (hall₂ x₂ (Sym2.mem_mk_left _ _)))
                (hpt y₂ (hall₂ y₂ (Sym2.mem_mk_right _ _)))
            rcases Sym2.eq_iff.mp hEq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' := congrArg Subtype.val (a.floatVertsEquiv.injective h1)
              have h2' := congrArg Subtype.val (a.floatVertsEquiv.injective h2)
              dsimp only at h1' h2'; rw [h1', h2']
            · have h1' := congrArg Subtype.val (a.floatVertsEquiv.injective h1)
              have h2' := congrArg Subtype.val (a.floatVertsEquiv.injective h2)
              dsimp only at h1' h2'; rw [h1', h2', Sym2.eq_swap]
          · exact Multiset.nodup_zero
        · intro e he hd
          dsimp only [VectorDiagram.floatingPart_edges1] at he
          split_ifs at he with hne
          · obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
            obtain ⟨he₀_mem, hall⟩ := mem_edgesIn_iff.mp he₀
            induction e₀ using Sym2.ind with | _ x y =>
            have hx := hall x (Sym2.mem_mk_left _ _)
            have hy := hall y (Sym2.mem_mk_right _ _)
            simp only [Sym2.map_mk, hx, hy, ↓reduceDIte] at hd
            have hxy : x = y := congrArg Subtype.val
              (a.floatVertsEquiv.injective (Sym2.mk_isDiag_iff.mp hd))
            exact hq.1.2.2 s(x, y) he₀_mem (by simp [hxy])
          · exact False.elim (Multiset.notMem_zero _ he)
      refine ⟨hprop, ?_⟩
      intro v p hp
      let hom : a.floatingPart.underlyingGraph →g a.underlyingGraph :=
        { toFun := fun x ↦ (a.floatVertsEquiv.symm x).1
          map_rel' := fun {x y} hxy ↦ by
            refine ⟨fun h ↦ hxy.1 (a.floatVertsEquiv.symm.injective (Subtype.ext h)), ?_⟩
            rcases Multiset.mem_add.mp hxy.2 with h1 | h2
            · dsimp only [VectorDiagram.floatingPart_edges1] at h1
              split_ifs at h1 with hne
              · obtain ⟨e₀, he₀, hEq⟩ := Multiset.mem_map.mp h1
                obtain ⟨he₀_mem, hall⟩ := mem_edgesIn_iff.mp he₀
                induction e₀ using Sym2.ind with | _ u w =>
                have hu := hall u (Sym2.mem_mk_left _ _)
                have hw := hall w (Sym2.mem_mk_right _ _)
                simp only [Sym2.map_mk, hu, hw, ↓reduceDIte] at hEq
                have hEq' :
                    s(u, w) = s((a.floatVertsEquiv.symm x).1, (a.floatVertsEquiv.symm y).1) := by
                  rcases Sym2.eq_iff.mp hEq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                  · rw [← h1', ← h2', a.floatVertsEquiv.symm_apply_apply,
                      a.floatVertsEquiv.symm_apply_apply]
                  · rw [← h1', ← h2', a.floatVertsEquiv.symm_apply_apply,
                      a.floatVertsEquiv.symm_apply_apply, Sym2.eq_swap]
                exact Multiset.mem_add.mpr (Or.inl (hEq' ▸ he₀_mem))
              · exact False.elim (Multiset.notMem_zero _ h1)
            · rw [hprop.1] at h2; exact False.elim (Multiset.notMem_zero _ h2) }
      exact hq.2 (p.map hom) (hp.map (fun x y h ↦
        a.floatVertsEquiv.symm.injective (Subtype.ext h)))⟩

theorem RootedForest.rootComponent_val (α : RootedForest) :
    (RootedForest.rootComponent α).1 = α.1.rootComponent := by
  rfl

theorem RootedForest.floatingPart_val (α : RootedForest) :
    (RootedForest.floatingPart α).1 = α.1.floatingPart := by
  rfl

theorem ScalarDiagram.numIsolatedComponents_eq_zero_of_isForest {a : ScalarDiagram}
    (ha : a.IsForest) : a.numIsolatedComponents = 0 := by
  classical
  change ((componentsFinset a.allEdges).filter (fun S ↦ S ⊆ a.isolatedSet)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hsub
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
  have hv_iso : v ∈ a.isolatedSet := hsub (mem_compOf_self a.allEdges v)
  obtain ⟨e, he, hve⟩ := a.no_isolated v
  have hall : a.allEdges = a.edges1 := by simp [ScalarDiagram.allEdges_eq, ha.1.1]
  have he1 : e ∈ a.edges1 := by rwa [← hall]
  rcases (Finset.mem_filter.mp hv_iso).2 e he hve with hd | hc2
  · exact ha.1.2.2 e he1 hd
  · rw [hall] at hc2
    have hle := Multiset.nodup_iff_count_le_one.mp ha.1.2.1 e
    omega

/-- **Quotient-level root/floating factorization** (`app-classification.tex`, Lemma
`lem:scalar-to-vector`): for every rooted forest $\alpha \in \mathcal{F}$ with $c$ floating
components,
$$n^{-c/2} Z_\alpha \simeq_\infty \bigl(n^{-c/2} Z_{\alpha_{\textnormal{float}}}\bigr)
  \cdot Z_{\alpha_{\smallrootpic}}.$$ -/
theorem rootedForest_eqInf_root_mul_floating (α : RootedForest) :
    let c := (RootedForest.floatingPart α).1.numComponents
    VectorDiagramEqInf
      (fun n A i ↦ (n : ℝ) ^ (-(c : ℝ) / 2) * α.1.evalVector A i)
      (fun n A i ↦ ((n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar A) *
        (RootedForest.rootComponent α).1.evalVector A i) := by
  rcases α with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a =>
    have hfor_f : a.floatingPart.IsForest :=
      (RootedForest.floatingPart ⟨FourierDiagram.mk a, hq⟩).2
    have hcI : a.numFloatingIsolatedComponents = 0 :=
      ScalarDiagram.numIsolatedComponents_eq_zero_of_isForest hfor_f
    have h := VectorDiagram.evalVector_eqInf_root_mul_floating a
    have hc_eq : (RootedForest.floatingPart ⟨FourierDiagram.mk a, hq⟩).1.numComponents =
        a.numFloatingComponents + a.numFloatingIsolatedComponents := by
      rw [hcI, add_zero]; rfl
    change VectorDiagramEqInf
      (fun n A i ↦ (n : ℝ) ^
        (-((RootedForest.floatingPart ⟨FourierDiagram.mk a, hq⟩).1.numComponents : ℝ) / 2) *
          a.evalVector A i)
      (fun n A i ↦ ((n : ℝ) ^
        (-((RootedForest.floatingPart ⟨FourierDiagram.mk a, hq⟩).1.numComponents : ℝ) / 2) *
          a.floatingPart.evalScalar A) * a.rootComponent.evalVector A i)
    rw [hc_eq]; exact h

/-- **Full Hermite classification of rooted forests** (`results-statement.tex`,
Theorem `thm:classification` + `app-classification.tex`, `all-moments`):
for any rooted forest $\alpha \in \mathcal{F}$ with $c$ floating components,
$$n^{-c/2} Z_\alpha \simeq_\infty
  \Bigl(\prod_{\sigma} h_{d_\sigma}(Z_\sigma; |\mathrm{Aut}(\sigma)|)\Bigr)
  \cdot \Bigl(\prod_{\tau} h_{d_\tau}(n^{-1/2} Z_\tau; |\mathrm{Aut}(\tau)|)\Bigr).$$ -/
theorem rootedForest_eqInf_prod_genHermite (α : RootedForest) :
    let c := (RootedForest.floatingPart α).1.numComponents
    VectorDiagramEqInf
      (fun n A i ↦ (n : ℝ) ^ (-(c : ℝ) / 2) * α.1.evalVector A i)
      (fun n A i ↦
        (∏ σ ∈ (RootedForest.rootComponent α).branches.toFinset,
          (genHermitePoly ((RootedForest.rootComponent α).branches.count σ)
            (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i)) *
        (∏ τ ∈ (RootedForest.floatingPart α).components.toFinset,
          (genHermitePoly ((RootedForest.floatingPart α).components.count τ)
            (τ.1.autCard : ℝ)).eval ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A))) := by
  intro c
  have h1 := rootedForest_eqInf_root_mul_floating α
  have hcomm : VectorDiagramEqInf
      (fun n A i ↦ ((n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar A) *
        (RootedForest.rootComponent α).1.evalVector A i)
      (fun n A i ↦ (RootedForest.rootComponent α).1.evalVector A i *
        ((n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar A)) := by
    have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        ((n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar A) *
          (RootedForest.rootComponent α).1.evalVector A i) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (RootedForest.rootComponent α).1.evalVector A i *
            ((n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar A)) := by
      funext n A i; ring
    rw [heq]; exact VectorDiagramEqInf.refl _
  have hR := rootedTree_eqInf_prod_genHermite (RootedForest.rootComponent α)
  have hF := unlabeledForest_eqInf_prod_genHermite (RootedForest.floatingPart α)
  have hordR : IsOrderAtMostOneVectorExpr
      (fun _ A i ↦ (RootedForest.rootComponent α).1.evalVector A i) := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep (RootedForest.rootComponent α).1
    have ha_tree : a.IsTree := by have h := (RootedForest.rootComponent α).2; rwa [← ha] at h
    refine ⟨[(fun _ ↦ 1, a)], ?_, fun n _ A _ i ↦ ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact ⟨0, coeffDecayHalf_const 1, by
        simpa using VectorDiagram.connected_combExponent_le_zero ha_tree.2.1⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      rw [← ha]; rfl
  have hordF : IsOrderAtMostOneScalarExpr
      (fun n A ↦ ∏ τ ∈ (RootedForest.floatingPart α).components.toFinset,
        (genHermitePoly ((RootedForest.floatingPart α).components.count τ)
          (τ.1.autCard : ℝ)).eval ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A)) := by
    have hordF0 : IsOrderAtMostOneScalarExpr
        (fun n A ↦ (n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar A) := by
      obtain ⟨b, hb⟩ := Quotient.exists_rep (RootedForest.floatingPart α).1
      have hb_for : b.IsForest := by have h := (RootedForest.floatingPart α).2; rwa [← hb] at h
      have hb_c : b.numComponents = c := congrArg ScalarFourierDiagram.numComponents hb
      have hb_cI : b.numIsolatedComponents = 0 :=
        ScalarDiagram.numIsolatedComponents_eq_zero_of_isForest hb_for
      refine ⟨[(fun n ↦ (n : ℝ) ^ (-(c : ℝ) / 2), b)], ?_, fun n _ A _ ↦ ?_⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
        refine ⟨c, ⟨1, zero_le_one, fun n _ ↦ by
          rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩, ?_⟩
        have hle := ScalarDiagram.combExponent_le_components b
        dsimp only; rw [hb_c, hb_cI] at hle; omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [← hb]; rfl
    obtain ⟨L₀, hL0, heq0⟩ := hordF0
    obtain ⟨L₁, hL1, heq1⟩ := hF.symm
    refine ⟨L₁ ++ L₀, fun t ht ↦ ?_, fun n hn A hA ↦ ?_⟩
    · rcases List.mem_append.mp ht with h1 | h0
      · exact (hL1 t h1).to_orderAtMostOne
      · exact hL0 t h0
    · rw [List.map_append, List.sum_append, ← heq1 n hn A hA, ← heq0 n hn A hA]; ring
  exact h1.trans (hcomm.trans (vectorDiagramEqInf_mul_scalar hR hF hordR hordF))

/-! ### Section 2: Asymptotic Gaussian Polynomial Space (`ZInfVectorPoly`, `ZInfScalarPoly`) -/

/-- Variance of each independent Gaussian generator in the asymptotic diagram space:
`|\mathrm{Aut}(\sigma)|` for $\sigma \in \mathcal{S}$ at coordinate $i$, and
`|\mathrm{Aut}(\tau)|` for $\tau \in \mathcal{T}_{\mathrm{scalar}}$. -/
@[expose] noncomputable def gaussVarOf {ι : Type*} : (OneBranchTree × ι) ⊕ UnlabeledTree → ℝ≥0
  | Sum.inl (σ, _) => (σ.1.autCard : ℝ≥0)
  | Sum.inr τ => (τ.1.autCard : ℝ≥0)

/-- The asymptotic Gaussian expectation functional $\mathbb{E}_\infty[\cdot]$ on polynomials in the
independent centered Gaussians $(Z^\infty_{\sigma, i})_{\sigma \in \mathcal{S}, i \in \iota}$ and
$(Z^\infty_\tau)_{\tau \in \mathcal{T}_{\mathrm{scalar}}}$. -/
noncomputable def gaussianExpect {ι : Type*}
    (p : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ) : ℝ :=
  ∑ d ∈ p.support, p.coeff d *
    ∏ v ∈ d.support, ∫ z : ℝ, z ^ (d v) ∂gaussianReal 0 (gaussVarOf v)

theorem gaussianExpect_zero {ι : Type*} :
    gaussianExpect (0 : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ) = 0 := by
  simp [gaussianExpect]

theorem gaussianExpect_C {ι : Type*} (c : ℝ) :
    gaussianExpect (MvPolynomial.C c : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ) =
      c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [gaussianExpect]
  · simp [gaussianExpect, MvPolynomial.support_C, hc]

theorem gaussianExpect_monomial {ι : Type*}
    (d : ((OneBranchTree × ι) ⊕ UnlabeledTree) →₀ ℕ) (c : ℝ) :
    gaussianExpect (MvPolynomial.monomial d c) =
      c * ∏ v ∈ d.support, ∫ z : ℝ, z ^ (d v) ∂gaussianReal 0 (gaussVarOf v) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [gaussianExpect]
  · simp [gaussianExpect, MvPolynomial.support_monomial, hc]

theorem gaussianExpect_add {ι : Type*}
    (p q : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ) :
    gaussianExpect (p + q) = gaussianExpect p + gaussianExpect q := by
  classical
  unfold gaussianExpect
  have h1 : ∀ r : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ,
      r.support ⊆ p.support ∪ q.support →
      ∑ d ∈ r.support, r.coeff d *
        ∏ v ∈ d.support, ∫ z : ℝ, z ^ (d v) ∂gaussianReal 0 (gaussVarOf v) =
      ∑ d ∈ p.support ∪ q.support, r.coeff d *
        ∏ v ∈ d.support, ∫ z : ℝ, z ^ (d v) ∂gaussianReal 0 (gaussVarOf v) := by
    intro r hr
    refine Finset.sum_subset hr fun d _ hd ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [h1 (p + q) MvPolynomial.support_add, h1 p Finset.subset_union_left,
    h1 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc : (p + q).coeff d = p.coeff d + q.coeff d :=
    congrArg (fun f : (_ →₀ ℕ) →₀ ℝ ↦ f d) (AddMonoidAlgebra.coeff_add p q)
  rw [hc, add_mul]

theorem gaussianExpect_smul {ι : Type*} (c : ℝ)
    (p : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ) :
    gaussianExpect (c • p) = c * gaussianExpect p := by
  classical
  unfold gaussianExpect
  rw [Finset.mul_sum]
  have hsub : (c • p).support ⊆ p.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [Finset.sum_subset hsub (fun d _ hd ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul])]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

theorem gaussianExpect_sum {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ) :
    gaussianExpect (∑ a ∈ s, f a) = ∑ a ∈ s, gaussianExpect (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianExpect_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, gaussianExpect_add, ih, Finset.sum_insert ha]

/-- **Genuine probability-measure realization of `gaussianExpect`**: for any polynomial `p` and
any finite set `S` containing `MvPolynomial.vars p`, `gaussianExpect p` equals the Lebesgue
integral of `p` over the product Gaussian probability measure
`Measure.pi (fun v : S ↦ gaussianReal 0 (gaussVarOf v.1))`. -/
theorem gaussianExpect_eq_integral_pi {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ)
    (S : Finset ((OneBranchTree × ι) ⊕ UnlabeledTree))
    (hS : MvPolynomial.vars p ⊆ S) :
    let μS : Measure (S → ℝ) := Measure.pi (fun v : S ↦ gaussianReal 0 (gaussVarOf v.1))
    gaussianExpect p =
      ∫ ω : S → ℝ, MvPolynomial.aeval (fun v ↦ if hv : v ∈ S then ω ⟨v, hv⟩ else 0) p ∂μS := by
  classical
  intro μS
  have hint_mon : ∀ (d : ((OneBranchTree × ι) ⊕ UnlabeledTree) →₀ ℕ) (c : ℝ),
      (∀ v ∈ d.support, v ∈ S) →
      Integrable (fun ω : S → ℝ ↦
        MvPolynomial.aeval (fun v ↦ if hv : v ∈ S then ω ⟨v, hv⟩ else 0)
          (MvPolynomial.monomial d c)) μS ∧
      ∫ ω : S → ℝ,
        MvPolynomial.aeval (fun v ↦ if hv : v ∈ S then ω ⟨v, hv⟩ else 0)
          (MvPolynomial.monomial d c) ∂μS =
        gaussianExpect (MvPolynomial.monomial d c) := by
    intro d c hdS
    have hfun : (fun ω : S → ℝ ↦
        MvPolynomial.aeval (fun v ↦ if hv : v ∈ S then ω ⟨v, hv⟩ else 0)
          (MvPolynomial.monomial d c)) =
        (fun ω : S → ℝ ↦ c * ∏ v : S, (ω v) ^ (d v.1)) := by
      funext ω
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
      congr 1
      rw [Finsupp.prod]
      symm
      calc ∏ v : S, ω v ^ d v.1
          = ∏ v ∈ S.attach, ω v ^ d v.1 := rfl
        _ = ∏ v ∈ S, (if hv : v ∈ S then ω ⟨v, hv⟩ else 0) ^ d v := by
            rw [← Finset.prod_attach S (fun v ↦ (if hv : v ∈ S then ω ⟨v, hv⟩ else 0) ^ d v)]
            refine Finset.prod_congr rfl fun v _ ↦ by simp [v.2]
        _ = ∏ v ∈ d.support, (if hv : v ∈ S then ω ⟨v, hv⟩ else 0) ^ d v := by
            refine (Finset.prod_subset hdS fun v _ hv ↦ ?_).symm
            rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    rw [hfun]
    have hEachInt : ∀ v : S, Integrable (fun z : ℝ ↦ z ^ d v.1) (gaussianReal 0 (gaussVarOf v.1)) :=
      fun v ↦ integrable_pow_gaussianReal_var (d v.1) (gaussVarOf v.1)
    have hprodInt : Integrable (fun ω : S → ℝ ↦ ∏ v : S, ω v ^ d v.1) μS :=
      Integrable.fintype_prod hEachInt
    refine ⟨hprodInt.const_mul c, ?_⟩
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (μ := fun v : S ↦ gaussianReal 0 (gaussVarOf v.1)) (f := fun v z ↦ z ^ d v.1),
      gaussianExpect_monomial]
    congr 1
    calc ∏ v : S, ∫ z : ℝ, z ^ d v.1 ∂gaussianReal 0 (gaussVarOf v.1)
        = ∏ v ∈ S, ∫ z : ℝ, z ^ d v ∂gaussianReal 0 (gaussVarOf v) := by
          rw [← Finset.prod_attach S
            (fun v ↦ ∫ z : ℝ, z ^ d v ∂gaussianReal 0 (gaussVarOf v))]; rfl
      _ = ∏ v ∈ d.support, ∫ z : ℝ, z ^ d v ∂gaussianReal 0 (gaussVarOf v) := by
          refine (Finset.prod_subset hdS fun v _ hv ↦ ?_).symm
          rw [Finsupp.notMem_support_iff.mp hv]
          simp
  have hp_eq : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  have hS_supp : ∀ d ∈ p.support, ∀ v ∈ d.support, v ∈ S := fun d hd v hv ↦
    hS ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)
  conv_lhs => rw [hp_eq]
  rw [gaussianExpect_sum]
  have hsum_eval : ∀ ω : S → ℝ,
      MvPolynomial.aeval (fun v ↦ if hv : v ∈ S then ω ⟨v, hv⟩ else 0) p =
      ∑ d ∈ p.support,
        MvPolynomial.aeval (fun v ↦ if hv : v ∈ S then ω ⟨v, hv⟩ else 0)
          (MvPolynomial.monomial d (p.coeff d)) := by
    intro ω; conv_lhs => rw [hp_eq]; rw [map_sum]
  simp_rw [hsum_eval]
  rw [integral_finsetSum p.support (fun d hd ↦ (hint_mon d (p.coeff d) (hS_supp d hd)).1)]
  exact Finset.sum_congr rfl fun d hd ↦ (hint_mon d (p.coeff d) (hS_supp d hd)).2.symm

/-- Asymptotic limiting polynomial $Z^\infty_{\tau, i}$ for a rooted tree $\tau \in \mathcal{T}$. -/
@[expose] noncomputable def ZInfRootedTreePoly {ι : Type*} (τ : RootedTree) (i : ι) :
    MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ :=
  ∏ σ ∈ τ.branches.toFinset,
    Polynomial.aeval (MvPolynomial.X (Sum.inl (σ, i)))
      (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))

theorem ZInfRootedTreePoly_eq {ι : Type*} (τ : RootedTree) (i : ι) :
    ZInfRootedTreePoly τ i =
      ∏ σ ∈ τ.branches.toFinset,
        Polynomial.aeval (MvPolynomial.X (Sum.inl (σ, i)))
          (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)) := rfl

/-- Asymptotic limiting polynomial $Z^\infty_\rho$ for an unlabeled forest
$\rho \in \mathcal{F}_{\mathrm{scalar}}$. -/
@[expose] noncomputable def ZInfUnlabeledForestPoly {ι : Type*} (ρ : UnlabeledForest) :
    MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ :=
  ∏ τ ∈ ρ.components.toFinset,
    Polynomial.aeval (MvPolynomial.X (Sum.inr τ))
      (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ))

theorem ZInfUnlabeledForestPoly_eq {ι : Type*} (ρ : UnlabeledForest) :
    ZInfUnlabeledForestPoly (ι := ι) ρ =
      ∏ τ ∈ ρ.components.toFinset,
        Polynomial.aeval (MvPolynomial.X (Sum.inr τ))
          (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)) := rfl

private lemma exists_reducedTreeForest (α : FourierDiagram)
    (hord : α.combExponent =
      (α.numFloatingComponents + α.numFloatingIsolatedComponents : ℤ)) :
    ∃ (τ : RootedTree) (ρ : UnlabeledForest),
      VectorDiagramEqInf
        (fun n A i ↦
          (n : ℝ) ^ (-((α.numFloatingComponents + α.numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
            α.evalVector A i)
        (fun n A i ↦ τ.1.evalVector A i *
          ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)) := by
  let a := Quotient.out α
  have ha : FourierDiagram.mk a = α := Quotient.out_eq α
  have hord_a : a.combExponent =
      (a.numFloatingComponents + a.numFloatingIsolatedComponents : ℤ) := by
    simpa [← ha, FourierDiagram.combExponent_mk, FourierDiagram.numFloatingComponents_mk,
      FourierDiagram.numFloatingIsolatedComponents_mk] using hord
  obtain ⟨τ, ρ, hτ, hρ, _, heq⟩ := a.eqInf_tree_mul_forest_of_orderOne hord_a
  refine ⟨⟨FourierDiagram.mk τ, hτ⟩, ⟨ScalarFourierDiagram.mk ρ, hρ⟩, ?_⟩
  rw [← ha, FourierDiagram.numFloatingComponents_mk,
    FourierDiagram.numFloatingIsolatedComponents_mk]
  exact heq

private lemma exists_reducedScalarForest (β : ScalarFourierDiagram)
    (hord : β.combExponent = (β.numComponents + β.numIsolatedComponents : ℤ)) :
    ∃ ρ : UnlabeledForest,
      ScalarDiagramEqInf
        (fun n A ↦
          (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
            β.evalScalar A)
        (fun n A ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A) := by
  let b := Quotient.out β
  have hb : ScalarFourierDiagram.mk b = β := Quotient.out_eq β
  have hord_b : b.combExponent = (b.numComponents + b.numIsolatedComponents : ℤ) := by
    simpa [← hb, ScalarFourierDiagram.combExponent_mk, ScalarFourierDiagram.numComponents_mk,
      ScalarFourierDiagram.numIsolatedComponents_mk] using hord
  obtain ⟨ρ, hρ, _, heq⟩ := b.eqInf_forest_of_orderOne hord_b
  refine ⟨⟨ScalarFourierDiagram.mk ρ, hρ⟩, ?_⟩
  rw [← hb, ScalarFourierDiagram.numComponents_mk,
    ScalarFourierDiagram.numIsolatedComponents_mk]
  exact heq

/-- Canonical reduced `(RootedTree, UnlabeledForest)` associated with an arbitrary vector
diagram $\alpha \in \mathcal{A}$: returns `some (α.rootComponent, α.floatingPart)` when
$\alpha \in \mathcal{F}$, returns the reduced order-1 forest `(τ, ρ)` from
`eqInf_tree_mul_forest_of_orderOne` when $\alpha$ has combinatorial order 1 under
$n^{-(c + c_I)/2}$, and returns `none` when $\alpha$ is combinatorially negligible. -/
noncomputable def reducedTreeForest (α : FourierDiagram) :
    Option (RootedTree × UnlabeledForest) :=
  @dite _ α.IsForest (Classical.dec _)
    (fun hfor ↦ some (RootedForest.rootComponent ⟨α, hfor⟩, RootedForest.floatingPart ⟨α, hfor⟩))
    (fun _ ↦
      if hord : α.combExponent =
          (α.numFloatingComponents + α.numFloatingIsolatedComponents : ℤ) then
        some (Classical.choose (exists_reducedTreeForest α hord),
          Classical.choose (Classical.choose_spec (exists_reducedTreeForest α hord)))
      else none)

/-- Canonical reduced `UnlabeledForest` associated with an arbitrary scalar diagram
$\beta \in \mathcal{A}_{\mathrm{scalar}}$. -/
noncomputable def reducedScalarForest (β : ScalarFourierDiagram) : Option UnlabeledForest :=
  @dite _ β.IsForest (Classical.dec _)
    (fun hfor ↦ some ⟨β, hfor⟩)
    (fun _ ↦
      if hord : β.combExponent = (β.numComponents + β.numIsolatedComponents : ℤ) then
        some (Classical.choose (exists_reducedScalarForest β hord))
      else none)

/-- Asymptotic limiting polynomial $Z^\infty_{\alpha, i}$ for any vector diagram
$\alpha \in \mathcal{A}$ (`app-classification.tex`, Theorem `all-moments`). -/
@[expose] noncomputable def ZInfVectorPoly {ι : Type*} (α : FourierDiagram) (i : ι) :
    MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ :=
  match reducedTreeForest α with
  | some (τ, ρ) => ZInfRootedTreePoly τ i * ZInfUnlabeledForestPoly ρ
  | none => 0

theorem ZInfVectorPoly_eq {ι : Type*} (α : FourierDiagram) (i : ι) :
    ZInfVectorPoly α i =
      match reducedTreeForest α with
      | some (τ, ρ) => ZInfRootedTreePoly τ i * ZInfUnlabeledForestPoly ρ
      | none => 0 := rfl

/-- Asymptotic limiting polynomial $Z^\infty_\beta$ for any scalar diagram
$\beta \in \mathcal{A}_{\mathrm{scalar}}$ (`app-classification.tex`, Theorem `all-moments`). -/
@[expose] noncomputable def ZInfScalarPoly {ι : Type*} (β : ScalarFourierDiagram) :
    MvPolynomial ((OneBranchTree × ι) ⊕ UnlabeledTree) ℝ :=
  match reducedScalarForest β with
  | some ρ => ZInfUnlabeledForestPoly ρ
  | none => 0

theorem ZInfScalarPoly_eq {ι : Type*} (β : ScalarFourierDiagram) :
    ZInfScalarPoly (ι := ι) β =
      match reducedScalarForest β with
      | some ρ => ZInfUnlabeledForestPoly ρ
      | none => 0 := rfl

theorem ZInfScalarPoly_unlabeledForest {ι : Type*} (ρ : UnlabeledForest) :
    ZInfScalarPoly (ι := ι) ρ.1 = ZInfUnlabeledForestPoly ρ := by
  simp [ZInfScalarPoly, reducedScalarForest, ρ.2]

theorem ZInfScalarPoly_unlabeledTree {ι : Type*} (τ : UnlabeledTree) :
    ZInfScalarPoly (ι := ι) τ.1 = MvPolynomial.X (Sum.inr τ) := by
  classical
  have hfor : τ.1.IsForest := by
    rcases τ with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ b => exact ⟨hq.1, hq.2.isAcyclic⟩
  let ρ : UnlabeledForest := ⟨τ.1, hfor⟩
  have h1 := ZInfScalarPoly_unlabeledForest (ι := ι) ρ
  rw [h1]
  unfold ZInfUnlabeledForestPoly
  have hc : ρ.components = {τ} := UnlabeledForest.components_single τ
  rw [hc]
  simp

theorem ZInfVectorPoly_rootedForest {ι : Type*} (α : RootedForest) (i : ι) :
    ZInfVectorPoly α.1 i =
      ZInfRootedTreePoly (RootedForest.rootComponent α) i *
        ZInfUnlabeledForestPoly (RootedForest.floatingPart α) := by
  simp [ZInfVectorPoly, reducedTreeForest, α.2]

theorem ZInfVectorPoly_oneBranch {ι : Type*} (σ : OneBranchTree) (i : ι) :
    ZInfVectorPoly σ.1 i = MvPolynomial.X (Sum.inl (σ, i)) := by
  classical
  have htree : σ.1.IsTree := by
    rcases σ with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ a => exact hq.1
  have hfor : σ.1.IsForest := by
    rcases σ with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ a => exact ⟨hq.1.1, hq.1.2.isAcyclic⟩
  let α : RootedForest := ⟨σ.1, hfor⟩
  rw [ZInfVectorPoly_rootedForest α i]
  have hroot : RootedForest.rootComponent α = ⟨σ.1, htree⟩ := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := Quotient.exists_rep σ.1
    have ha_tree : a.IsTree := by rwa [← ha] at htree
    change α.1.rootComponent = σ.1
    change σ.1.rootComponent = σ.1
    rw [← ha]
    refine Quotient.sound ⟨?_⟩
    have hall : ∀ v : Fin (a.numNonRoot + 1), v ∈ a.rootComponentSet := fun v ↦
      mem_compOf_iff.mpr (ha_tree.2.1 0 v)
    let eSub : { v // v ∈ a.rootComponentSet } ≃ Fin (a.numNonRoot + 1) :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hall v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTot : Fin ((a.rootComponentSet.card - 1) + 1) ≃ Fin (a.numNonRoot + 1) :=
      a.rootCompEquiv.symm.trans eSub
    have hmap : ∀ E : Multiset (Sym2 (Fin (a.numNonRoot + 1))),
        ((edgesIn a.rootComponentSet E).map (Sym2.map
          (fun v ↦ if hv : v ∈ a.rootComponentSet then a.rootCompEquiv ⟨v, hv⟩ else 0))).map
            (Sym2.map eTot) = E := by
      intro E
      have hedge_all : edgesIn a.rootComponentSet E = E := edgesIn_eq_self _ _ hall
      rw [hedge_all, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' E]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hall x, hall y, ↓reduceDIte]
      have hpt : ∀ z, eTot (a.rootCompEquiv ⟨z, hall z⟩) = z := fun z ↦ by
        change (a.rootCompEquiv.symm (a.rootCompEquiv ⟨z, hall z⟩)).1 = z
        rw [a.rootCompEquiv.symm_apply_apply]
      rw [hpt x, hpt y]
    exact {
      toEquiv := eTot
      map_root := by
        change (a.rootCompEquiv.symm 0).1 = 0
        have h0 := a.rootCompEquiv_zero
        have : a.rootCompEquiv.symm 0 = ⟨0, hall 0⟩ := by
          apply a.rootCompEquiv.injective; rw [a.rootCompEquiv.apply_symm_apply]; exact h0.symm
        rw [this]
      map_edges1 := hmap a.edges1
      map_edges2 := hmap a.edges2 }
  have hfloat : (RootedForest.floatingPart α).components = 0 := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep σ.1
    have ha_tree : a.IsTree := by rwa [← ha] at htree
    have hempty : (RootedForest.floatingPart α).1 = ScalarFourierDiagram.empty := by
      change σ.1.floatingPart = ScalarFourierDiagram.empty
      rw [← ha]
      refine Quotient.sound ⟨?_⟩
      have h0 : a.floatingVertsSet = ∅ := by
        ext v
        simp only [VectorDiagram.floatingVertsSet_eq, VectorDiagram.rootComponentSet_eq,
          Finset.mem_sdiff,
          Finset.mem_univ, true_and, mem_compOf_iff, Finset.notMem_empty, iff_false, not_not]
        exact ha_tree.2.1 0 v
      have hc0 : a.floatingPart.numVerts = 0 := by
        change a.floatingVertsSet.card = 0; rw [h0, Finset.card_empty]
      let e0 : Fin a.floatingPart.numVerts ≃ Fin 0 := finCongr hc0
      exact {
        toEquiv := e0
        map_edges1 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
          induction e using Sym2.ind with | _ x _ => exact Fin.elim0 x
        map_edges2 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
          induction e using Sym2.ind with | _ x _ => exact Fin.elim0 x }
    have hcard : (RootedForest.floatingPart α).components.card = 0 := by
      rw [UnlabeledForest.components_card, hempty]
      change (componentsFinset ScalarDiagram.empty.allEdges).card = 0
      rw [componentsFinset_eq, Finset.card_eq_zero, Finset.image_eq_empty,
        Finset.univ_eq_empty_iff]
      exact Fin.isEmpty
    exact Multiset.card_eq_zero.mp hcard
  have hbr : RootedTree.branches ⟨σ.1, htree⟩ = {σ} := by
    have hsingle : graftOneBranchMultiset ({σ} : Multiset OneBranchTree) = ⟨σ.1, htree⟩ := by
      have hL : (([σ] : List OneBranchTree) : Multiset OneBranchTree) = {σ} := rfl
      rw [← hL, graftOneBranchMultiset_coe]
      apply Subtype.ext
      rw [graftOneBranchFamily_val]
      let f : Fin [σ].length → VectorDiagram := fun r ↦ Quotient.out ([σ].get r).1
      let a : VectorDiagram := f 0
      have ha : FourierDiagram.mk a = σ.1 := Quotient.out_eq σ.1
      rw [← ha]
      symm
      refine Quotient.sound ⟨?_⟩
      have hbij : Function.Bijective (graftFamilyIncl f 0) :=
        (Fintype.bijective_iff_injective_and_card (graftFamilyIncl f 0)).mpr
          ⟨(graftFamilyIncl f 0).injective, by simp⟩
      let eA : Fin (a.numNonRoot + 1) ≃ Fin ((VectorDiagram.graftFamily f).numNonRoot + 1) :=
        Equiv.ofBijective (graftFamilyIncl f 0) hbij
      exact {
        toEquiv := eA
        map_root := graftFamilyIncl_zero f 0
        map_edges1 := by
          change (f 0).edges1.map (Sym2.map (graftFamilyIncl f 0)) =
            ∑ r : Fin 1, (f r).edges1.map (Sym2.map (graftFamilyIncl f r))
          rw [Fin.sum_univ_one]
        map_edges2 := by
          change (f 0).edges2.map (Sym2.map (graftFamilyIncl f 0)) =
            ∑ r : Fin 1, (f r).edges2.map (Sym2.map (graftFamilyIncl f r))
          rw [Fin.sum_univ_one] }
    rw [← hsingle, branches_graftOneBranchMultiset]
  rw [hroot, ZInfUnlabeledForestPoly, hfloat]
  simp [ZInfRootedTreePoly, hbr]

/-- Evaluate a polynomial in the asymptotic Gaussian generators on the actual random-matrix
diagrams $(Z_{\sigma, i}(A), n^{-1/2} Z_\tau(A))$. -/
@[expose] noncomputable def evalDiagPoly (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ) : ℝ :=
  MvPolynomial.aeval (fun v ↦ match v with
    | Sum.inl (σ, i) => σ.1.evalVector A i
    | Sum.inr τ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar A) p

theorem evalDiagPoly_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ) :
    evalDiagPoly n A p =
      MvPolynomial.aeval (fun v ↦ match v with
        | Sum.inl (σ, i) => σ.1.evalVector A i
        | Sum.inr τ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar A) p := rfl

private lemma rpow_neg_one_div_two_eq (n : ℕ) :
    (n : ℝ) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  congr 1; ring

private lemma evalDiagPoly_aeval_poly (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : (OneBranchTree × Fin n) ⊕ UnlabeledTree) (q : Polynomial ℝ) :
    evalDiagPoly n A (Polynomial.aeval (MvPolynomial.X v) q) =
      q.eval (match v with
        | Sum.inl (σ, i) => σ.1.evalVector A i
        | Sum.inr τ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar A) := by
  unfold evalDiagPoly
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp [Polynomial.aeval_def]

/-- Every vector diagram $\alpha \in \mathcal{A}$ normalized by $n^{-(c + c_I)/2}$ is
$\simeq_\infty$-equivalent to the diagram evaluation of its asymptotic limiting polynomial
`ZInfVectorPoly α`. -/
theorem vectorDiagram_eqInf_evalDiagPoly (α : FourierDiagram) :
    let m := α.numFloatingComponents + α.numFloatingIsolatedComponents
    VectorDiagramEqInf
      (fun n A i ↦ (n : ℝ) ^ (-(m : ℝ) / 2) * α.evalVector A i)
      (fun n A i ↦ evalDiagPoly n A (ZInfVectorPoly α i)) := by
  classical
  intro m
  have hpoly_tree : ∀ (τ : RootedTree) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      evalDiagPoly n A (ZInfRootedTreePoly τ i) =
        ∏ σ ∈ τ.branches.toFinset,
          (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval
            (σ.1.evalVector A i) := by
    intro τ n A i
    unfold ZInfRootedTreePoly
    rw [evalDiagPoly, map_prod]
    exact Finset.prod_congr rfl fun σ _ ↦ evalDiagPoly_aeval_poly n A (Sum.inl (σ, i)) _
  have hpoly_for : ∀ (ρ : UnlabeledForest) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      evalDiagPoly n A (ZInfUnlabeledForestPoly ρ) =
        ∏ τ ∈ ρ.components.toFinset,
          (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) := by
    intro ρ n A
    unfold ZInfUnlabeledForestPoly
    rw [evalDiagPoly, map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    change evalDiagPoly n A (Polynomial.aeval (MvPolynomial.X (Sum.inr τ)) _) = _
    rw [evalDiagPoly_aeval_poly n A (Sum.inr τ), rpow_neg_one_div_two_eq]
  unfold ZInfVectorPoly reducedTreeForest
  split_ifs with hfor hord
  · let αF : RootedForest := ⟨α, hfor⟩
    have hcI : α.numFloatingIsolatedComponents = 0 := by
      obtain ⟨a, ha⟩ := Quotient.exists_rep α
      have ha' : FourierDiagram.mk a = α := ha
      have hfloat_for : a.floatingPart.IsForest := by
        have h := (RootedForest.floatingPart αF).2
        change (α.floatingPart).IsForest at h
        rw [← ha'] at h
        exact h
      rw [← ha', FourierDiagram.numFloatingIsolatedComponents_mk]
      exact ScalarDiagram.numIsolatedComponents_eq_zero_of_isForest hfloat_for
    have hm : m = (RootedForest.floatingPart αF).1.numComponents := by
      change α.numFloatingComponents + α.numFloatingIsolatedComponents = _
      rw [hcI, add_zero]
      obtain ⟨a, ha⟩ := Quotient.exists_rep α
      have ha' : FourierDiagram.mk a = α := ha
      change α.numFloatingComponents = (α.floatingPart).numComponents
      rw [← ha', FourierDiagram.numFloatingComponents_mk]
      rfl
    have hmain := rootedForest_eqInf_prod_genHermite αF
    have hEq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        evalDiagPoly n A (ZInfRootedTreePoly (RootedForest.rootComponent αF) i *
          ZInfUnlabeledForestPoly (RootedForest.floatingPart αF))) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (∏ σ ∈ (RootedForest.rootComponent αF).branches.toFinset,
            (genHermitePoly ((RootedForest.rootComponent αF).branches.count σ)
              (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i)) *
          (∏ τ ∈ (RootedForest.floatingPart αF).components.toFinset,
            (genHermitePoly ((RootedForest.floatingPart αF).components.count τ)
              (τ.1.autCard : ℝ)).eval ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A))) := by
      funext n A i
      rw [evalDiagPoly, map_mul]
      exact congrArg₂ (· * ·) (hpoly_tree (RootedForest.rootComponent αF) n A i)
        (hpoly_for (RootedForest.floatingPart αF) n A)
    rw [hm, hEq]
    exact hmain
  · let τ := Classical.choose (exists_reducedTreeForest α hord)
    let ρ := Classical.choose (Classical.choose_spec (exists_reducedTreeForest α hord))
    have hred : VectorDiagramEqInf
        (fun n A i ↦ (n : ℝ) ^ (-(m : ℝ) / 2) * α.evalVector A i)
        (fun n A i ↦ τ.1.evalVector A i *
          ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)) :=
      Classical.choose_spec (Classical.choose_spec (exists_reducedTreeForest α hord))
    have hR := rootedTree_eqInf_prod_genHermite τ
    have hF := unlabeledForest_eqInf_prod_genHermite ρ
    have hordR : IsOrderAtMostOneVectorExpr (fun _ A i ↦ τ.1.evalVector A i) := by
      obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
      have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
      refine ⟨[(fun _ ↦ 1, a)], ?_, fun n _ A _ i ↦ ?_⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
        exact ⟨0, coeffDecayHalf_const 1, by
          simpa using VectorDiagram.connected_combExponent_le_zero ha_tree.2.1⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
        rw [← ha]; rfl
    have hordF : IsOrderAtMostOneScalarExpr
        (fun n A ↦ ∏ u ∈ ρ.components.toFinset,
          (genHermitePoly (ρ.components.count u) (u.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * u.1.evalScalar A)) := by
      obtain ⟨b, hb⟩ := Quotient.exists_rep ρ.1
      have hb_for : b.IsForest := by have h := ρ.2; rwa [← hb] at h
      have hb_c : b.numComponents = ρ.1.numComponents :=
        congrArg ScalarFourierDiagram.numComponents hb
      have hb_cI : b.numIsolatedComponents = 0 :=
        ScalarDiagram.numIsolatedComponents_eq_zero_of_isForest hb_for
      have hordF0 : IsOrderAtMostOneScalarExpr
          (fun n A ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A) := by
        refine ⟨[(fun n ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2), b)], ?_, fun n _ A _ ↦ ?_⟩
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
          refine ⟨ρ.1.numComponents, ⟨1, zero_le_one, fun n _ ↦ by
            rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩, ?_⟩
          have hle := ScalarDiagram.combExponent_le_components b
          dsimp only; rw [hb_c, hb_cI] at hle; omega
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [← hb]; rfl
      obtain ⟨L₀, hL0, heq0⟩ := hordF0
      obtain ⟨L₁, hL1, heq1⟩ := hF.symm
      refine ⟨L₁ ++ L₀, fun t ht ↦ ?_, fun n hn A hA ↦ ?_⟩
      · rcases List.mem_append.mp ht with h1 | h0
        · exact (hL1 t h1).to_orderAtMostOne
        · exact hL0 t h0
      · rw [List.map_append, List.sum_append, ← heq1 n hn A hA, ← heq0 n hn A hA]; ring
    have hmul := vectorDiagramEqInf_mul_scalar hR hF hordR hordF
    have hEq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        evalDiagPoly n A (ZInfRootedTreePoly τ i * ZInfUnlabeledForestPoly ρ)) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (∏ σ ∈ τ.branches.toFinset,
            (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval
              (σ.1.evalVector A i)) *
          (∏ u ∈ ρ.components.toFinset,
            (genHermitePoly (ρ.components.count u) (u.1.autCard : ℝ)).eval
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * u.1.evalScalar A))) := by
      funext n A i
      rw [evalDiagPoly, map_mul]
      exact congrArg₂ (· * ·) (hpoly_tree τ n A i) (hpoly_for ρ n A)
    change VectorDiagramEqInf _
      (fun n A i ↦ evalDiagPoly n A (ZInfRootedTreePoly τ i * ZInfUnlabeledForestPoly ρ))
    rw [hEq]
    exact hred.trans hmul
  · obtain ⟨a, ha⟩ := Quotient.exists_rep α
    have ha' : FourierDiagram.mk a = α := ha
    have hle : a.combExponent ≤
        (a.numFloatingComponents + a.numFloatingIsolatedComponents : ℤ) :=
      a.classify_full.1
    have hne : a.combExponent ≠
        (a.numFloatingComponents + a.numFloatingIsolatedComponents : ℤ) := by
      simpa [← ha', FourierDiagram.combExponent_mk, FourierDiagram.numFloatingComponents_mk,
        FourierDiagram.numFloatingIsolatedComponents_mk] using hord
    have hm_eq : m = a.numFloatingComponents + a.numFloatingIsolatedComponents := by
      change α.numFloatingComponents + α.numFloatingIsolatedComponents = _
      rw [← ha', FourierDiagram.numFloatingComponents_mk,
        FourierDiagram.numFloatingIsolatedComponents_mk]
    refine ⟨[(fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2), a)], ?_, fun n _ A _ i ↦ ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨m, ⟨1, zero_le_one, fun n _ ↦ by
        rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩, ?_⟩
      dsimp only; omega
    · simp only [evalDiagPoly, map_zero, sub_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [← ha']; rfl

/-- Every scalar diagram $\beta \in \mathcal{A}_{\mathrm{scalar}}$ normalized by
$n^{-(c + c_I)/2}$ is $\simeq_\infty$-equivalent to the diagram evaluation of its asymptotic
limiting polynomial `ZInfScalarPoly β`. -/
theorem scalarDiagram_eqInf_evalDiagPoly (β : ScalarFourierDiagram) :
    let m := β.numComponents + β.numIsolatedComponents
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ) ^ (-(m : ℝ) / 2) * β.evalScalar A)
      (fun n A ↦ evalDiagPoly n A (ZInfScalarPoly β)) := by
  classical
  intro m
  have hpoly_for : ∀ (ρ : UnlabeledForest) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      evalDiagPoly n A (ZInfUnlabeledForestPoly ρ) =
        ∏ τ ∈ ρ.components.toFinset,
          (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) := by
    intro ρ n A
    unfold ZInfUnlabeledForestPoly
    rw [evalDiagPoly, map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    change evalDiagPoly n A (Polynomial.aeval (MvPolynomial.X (Sum.inr τ)) _) = _
    rw [evalDiagPoly_aeval_poly n A (Sum.inr τ), rpow_neg_one_div_two_eq]
  unfold ZInfScalarPoly reducedScalarForest
  split_ifs with hfor hord
  · let ρ : UnlabeledForest := ⟨β, hfor⟩
    have hcI : β.numIsolatedComponents = 0 := by
      obtain ⟨b, hb⟩ := Quotient.exists_rep β
      have hb' : ScalarFourierDiagram.mk b = β := hb
      rw [← hb', ScalarFourierDiagram.numIsolatedComponents_mk]
      exact ScalarDiagram.numIsolatedComponents_eq_zero_of_isForest (by rwa [← hb'] at hfor)
    have hm : m = ρ.1.numComponents := by
      change β.numComponents + β.numIsolatedComponents = _
      rw [hcI, add_zero]
    have hmain := unlabeledForest_eqInf_prod_genHermite ρ
    have hEq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        evalDiagPoly n A (ZInfUnlabeledForestPoly ρ)) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦ ∏ τ ∈ ρ.components.toFinset,
          (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A)) := by
      funext n A; exact hpoly_for ρ n A
    rw [hm, hEq]
    exact hmain
  · let ρ := Classical.choose (exists_reducedScalarForest β hord)
    have hred : ScalarDiagramEqInf
        (fun n A ↦ (n : ℝ) ^ (-(m : ℝ) / 2) * β.evalScalar A)
        (fun n A ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A) :=
      Classical.choose_spec (exists_reducedScalarForest β hord)
    have hF := unlabeledForest_eqInf_prod_genHermite ρ
    have hEq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        evalDiagPoly n A (ZInfUnlabeledForestPoly ρ)) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦ ∏ τ ∈ ρ.components.toFinset,
          (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A)) := by
      funext n A; exact hpoly_for ρ n A
    change ScalarDiagramEqInf _ (fun n A ↦ evalDiagPoly n A (ZInfUnlabeledForestPoly ρ))
    rw [hEq]
    exact hred.trans hF
  · obtain ⟨b, hb⟩ := Quotient.exists_rep β
    have hb' : ScalarFourierDiagram.mk b = β := hb
    have hle := ScalarDiagram.combExponent_le_components b
    have hne : b.combExponent ≠ (b.numComponents + b.numIsolatedComponents : ℤ) := by
      simpa [← hb', ScalarFourierDiagram.combExponent_mk, ScalarFourierDiagram.numComponents_mk,
        ScalarFourierDiagram.numIsolatedComponents_mk] using hord
    have hm_eq : m = b.numComponents + b.numIsolatedComponents := by
      change β.numComponents + β.numIsolatedComponents = _
      rw [← hb', ScalarFourierDiagram.numComponents_mk,
        ScalarFourierDiagram.numIsolatedComponents_mk]
    refine ⟨[(fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2), b)], ?_, fun n _ A _ ↦ ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨m, ⟨1, zero_le_one, fun n _ ↦ by
        rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩, ?_⟩
      dsimp only; omega
    · simp only [evalDiagPoly, map_zero, sub_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [← hb']; rfl

end Papers.arxiv_2404_07881

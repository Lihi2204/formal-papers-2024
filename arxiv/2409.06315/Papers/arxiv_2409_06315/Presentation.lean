module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06315.SlabPresentation
public import Papers.arxiv_2409_06315.FiniteGenPresentation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group

/-!
# General-Weight Kernel Presentations, Bestvina--Brady Corollaries, Example, and Errata 1 & 3

This module completes the formalization of Casals-Ruiz--Kazachkov--Roy (`arXiv:2409.06315`) on top
of `SlabPresentation` and `FiniteGenPresentation` under standard Lean axioms:

1. **General signed-weight presentation and finite-presentation theorems** (`thm:presentation` and
   `thm:finite_presentation` in both graph and flag-complex `IsOneAcyclicDominating` forms),
   obtained from `slabCyclePresentationEquiv`, `slabFinitePresentationEquiv`, and
   `isFinitelyPresented_ker_of_nonneg` via the sign-flipping automorphism `signFlipEquiv`,
   preserving the explicit `SlabRetractionFrame`, `slabCycleRelators`, and `slabFiniteRelators`
   presentations for arbitrary signed weights.
2. **Bestvina--Brady corollaries** (cf. Dicks--Leary Theorem 1, Proposition 2, and Corollary 3):
   explicit presentations on the single-layer generators `x_{0, i} = a_i a_{v₀}^{-1}` (with
   basepoint relation `x_{0, v₀} = 1` and `τ`-rewritten cycle/triangle relators).
3. **Papadima--Suciu $6$-vertex example (`fig:exam`)**: the graph `psGraph` on `Fin 6`, proof that
   its triangle $2$-complex is simply connected (`isRelSimplyConnected_psGraph`), and explicit
   isomorphism from the $5$-generator spanning-tree presentation
   `⟨e₁..e₅ | [e₁, e₂], [e₂, e₃], [e₃, e₄], [e₅, e₂⁻¹ e₃]⟩` onto `bestvinaBradySubgroup psGraph`.
4. **Erratum 1 completion**: `not_isFinitelyPresented_c4ErratumKer`, proving that
   `c4ErratumChar.ker` on `(cycleGraph 4, {0, 1, 2})` is not finitely presented even though the
   living subgraph is a tree (hence simply connected) and edge-dominating.
5. **Erratum 3 counterexamples**: proof that closed weighted walks telescope identically to `1` in
   `FreeGroup V` (`weightedWalkFG_closed_eq_one`), so `τ(w_s · (closed weighted walk) · w_s⁻¹) = 1`,
   and explicit proof on `(K₂, (1, 2))` that the literal `R₁, R₂, R₃` presentation surjects onto the
   non-abelian free group `FreeGroup Bool` and is therefore not isomorphic to `k2OneTwoChar.ker`.
6. **Joint non-vacuity witnesses**, including a non-complete $5$-vertex graph with a dead-dead
   edge, signed non-unit coprime weights `(-2, 3, 5, 0, 0)`, and a provably non-abelian finitely
   presented kernel.

## Main declarations

* `signedFlipChar`, `absWeight`, `vertexWeight_signedFlipChar`, `livingVerts_signedFlipChar`,
  `exists_slabRetractionFrame_signed`, `signedSlabCyclePresentationEquiv`,
  `signedSlabFinitePresentationEquiv`: explicit signed-weight slab cycle and finite presentations.
* `exists_cycle_presentation_ker`, `exists_cycle_presentation_ker_of_isOneAcyclicDominating`:
  general signed-weight cycle presentation theorems (`thm:presentation`).
* `exists_finite_presentation_ker`, `exists_finite_presentation_ker_of_isOneAcyclicDominating`,
  `isFinitelyPresented_ker`, `isFinitelyPresented_ker_of_isOneAcyclicDominating`:
  general signed-weight finite presentations and finite presentability (`thm:finite_presentation`).
* `bestvinaBradyCycleRelators`, `bestvinaBradyCycleEquiv`, `bestvinaBradyTriangleRelators`,
  `bestvinaBradyTriangleEquiv`: Bestvina--Brady corollaries (cf. Dicks--Leary Thm 1, Prop 2 &
  Cor 3).
* `psGraph`, `isRelSimplyConnected_psGraph`, `psRelators`, `psBestvinaBradyEquiv`: Papadima--Suciu
  example (`fig:exam`).
* `not_isFinitelyPresented_c4ErratumKer`: Erratum 1 non-finite-presentability theorem.
* `weightedEdgeFG`, `weightedWalkFG`, `weightedWalkFG_closed_eq_one`, `literalK2Relators`,
  `not_mulEquiv_literalK2_ker`: Erratum 3 counterexamples.
* `k3MixedChar`, `witness_k3_mixed_isFinitelyPresented`, `nonAbelianWitnessGraph`,
  `nonAbelianWitnessChar`, `witness_nonAbelian_signed_isFinitelyPresented`:
  joint non-vacuity witnesses.

## Source correspondence

All anchors refer to `main.tex`:

* `\label{thm:presentation}` (lines 797--915): `signedSlabCyclePresentationEquiv`,
  `exists_cycle_presentation_ker`, `exists_cycle_presentation_ker_of_isOneAcyclicDominating`.
* `\label{thm:finite_presentation}` (lines 179--195, 930--950):
  `signedSlabFinitePresentationEquiv`, `exists_finite_presentation_ker`,
  `exists_finite_presentation_ker_of_isOneAcyclicDominating`, `isFinitelyPresented_ker`,
  `isFinitelyPresented_ker_of_isOneAcyclicDominating`.
* Bestvina--Brady corollaries (lines 199--205, 920--926, 954--960): `bestvinaBradyCycleEquiv`,
  `bestvinaBradyTriangleEquiv`.
* Example `\label{fig:exam}` (lines 280--332): `psGraph`, `isRelSimplyConnected_psGraph`,
  `psRelators`, `psBestvinaBradyEquiv`.
-/

public section

namespace Papers.arxiv_2409_06315

open SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### 1. General Signed-Weight Presentation and Finite-Presentation Theorems -/

section GeneralWeightPresentations

universe u

variable {V : Type u}

/-- Nonnegative-weight character obtained by precomposing `φ` with the sign-flipping automorphism
`signFlipEquiv Γ φ`. -/
noncomputable def signedFlipChar (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) :
    Γ.RightAngledArtinGroup →* Multiplicative ℤ :=
  φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)

/-- Nonnegative integer vertex weight `|vertexWeight Γ φ v| : ℕ`. -/
noncomputable def absWeight (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (v : V) : ℕ :=
  (vertexWeight Γ φ v).natAbs

/-- Vertex weights of `signedFlipChar Γ φ` equal `(absWeight Γ φ v : ℤ)`. -/
@[simp] theorem vertexWeight_signedFlipChar (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (v : V) :
    vertexWeight Γ (signedFlipChar Γ φ) v = (absWeight Γ φ v : ℤ) := by
  rw [signedFlipChar, absWeight, vertexWeight_comp_signFlipEquiv, Int.natCast_natAbs]

/-- `signedFlipChar Γ φ` has the exact same living vertex set as `φ`. -/
@[simp] theorem livingVerts_signedFlipChar (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) :
    livingVerts Γ (signedFlipChar Γ φ) = livingVerts Γ φ :=
  livingVerts_comp_signFlipEquiv Γ φ

private def livingGraphSignFlipEquiv (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) :
    livingGraph Γ φ ≃g livingGraph Γ (signedFlipChar Γ φ) where
  toFun u := ⟨u.1, (livingVerts_signedFlipChar Γ φ).symm ▸ u.2⟩
  invFun u := ⟨u.1, (livingVerts_signedFlipChar Γ φ) ▸ u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [livingGraph_adj]

private lemma isRelSimplyConnected_of_iso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂)
    (h : G₁.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) :
    G₂.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3) := by
  have hhom : ∀ {x y : W₁} {w₁ w₂ : G₁.Walk x y},
      w₁.RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ 3) w₂ →
      (w₁.map e.toHom).RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ 3) (w₂.map e.toHom) := by
    intro x y w₁ w₂ hr
    induction hr with
    | refl _ => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel_backtrack p hadj q =>
      have heq : (p.append (.cons hadj (.cons hadj.symm q))).map e.toHom =
          (p.map e.toHom).append (.cons (e.map_rel_iff.mpr hadj)
            (.cons (e.map_rel_iff.mpr hadj).symm (q.map e.toHom))) := by
        simp [Walk.map_append]
      rw [heq, Walk.map_append]
      exact .cancel_backtrack (p.map e.toHom) (e.map_rel_iff.mpr hadj) (q.map e.toHom)
    | cell p hc q =>
      have hc' : (Walk.map e.toHom _).IsCycle ∧ (Walk.map e.toHom _).length ≤ 3 :=
        ⟨hc.1.map e.injective, by simpa using hc.2⟩
      simpa [Walk.map_append] using Walk.RelHomotopic.cell (p.map e.toHom) hc' (q.map e.toHom)
  have hconn₂ : G₂.Connected := e.connected_iff.mp h.connected
  obtain ⟨u₀⟩ := hconn₂.nonempty
  refine SimpleGraph.isRelSimplyConnected_of_connected_basepoint _ _ hconn₂ u₀ fun c ↦ ?_
  let c₁ : G₁.Walk (e.symm u₀) (e.symm u₀) := c.map e.symm.toHom
  have hmap : c₁.map e.toHom =
      c.copy (e.apply_symm_apply u₀).symm (e.apply_symm_apply u₀).symm := by
    change (c.map e.symm.toHom).map e.toHom = _
    rw [Walk.map_map]
    have hcomp : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
      ext x; exact e.apply_symm_apply x
    have hcopy : ∀ {f : G₂ →g G₂} (hf : f = SimpleGraph.Hom.id),
        c.map f = c.copy (by rw [hf]; rfl) (by rw [hf]; rfl) := by
      intro f hf; subst hf; simp
    exact hcopy hcomp
  have h1 : (c₁.map e.toHom).RelHomotopic (fun d ↦ d.IsCycle ∧ d.length ≤ 3) .nil := by
    simpa using hhom (h.relHomotopic_nil c₁)
  have hc_eq : (c₁.map e.toHom).copy (e.apply_symm_apply u₀) (e.apply_symm_apply u₀) = c := by
    rw [hmap]; simp
  have h2 : ∀ {x : W₂} (hx : x = u₀) (w : G₂.Walk x x),
      w.RelHomotopic (fun d ↦ d.IsCycle ∧ d.length ≤ 3) .nil →
      (w.copy hx hx).RelHomotopic (fun d ↦ d.IsCycle ∧ d.length ≤ 3) .nil := by
    intro x hx w hw; subst hx; exact hw
  rw [← hc_eq]
  exact h2 (e.apply_symm_apply u₀) (c₁.map e.toHom) h1

/-- Existence of a `SlabRetractionFrame` for the sign-flipped character `(signedFlipChar Γ φ,
absWeight Γ φ)` whenever `φ` is surjective, `livingGraph Γ φ` is connected, and `livingVerts Γ φ`
is $0$-dominating. -/
theorem exists_slabRetractionFrame_signed [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (hsurj : Function.Surjective φ)
    (hconn : (livingGraph Γ φ).Connected) (hdom0 : IsZeroDominating Γ (livingVerts Γ φ)) :
    Nonempty (SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ)) :=
  exists_slabRetractionFrame Γ (signedFlipChar Γ φ)
    (hsurj.comp (signFlipEquiv Γ φ).surjective) (vertexWeight_signedFlipChar Γ φ)
    ((livingGraphSignFlipEquiv Γ φ).connected_iff.mp hconn)
    (by simpa [livingVerts_signedFlipChar] using hdom0)

/-- Explicit signed-weight cycle presentation of `φ.ker`: for any `SlabRetractionFrame` on
`(signedFlipChar Γ φ, absWeight Γ φ)` and `1`-domination of `livingVerts Γ φ`, `φ.ker` is
isomorphic to `PresentedGroup (slabCycleRelators D)` on the finite slab edge set
`SlabEdge (absWeight Γ φ) 0 (3 * maxWeight (absWeight Γ φ))` modulo the finite base slab relators
and retracted closed-walk push relators. -/
noncomputable def signedSlabCyclePresentationEquiv [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (D : SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ))
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) :
    PresentedGroup (slabCycleRelators D) ≃* φ.ker :=
  (slabCyclePresentationEquiv D (by simpa [livingVerts_signedFlipChar] using hdom)).trans
    (kerEquivSignFlipKer Γ φ).symm

/-- Explicit signed-weight finite presentation of `φ.ker`: when `livingGraph Γ φ` is relatively
simply connected with respect to triangles and `livingVerts Γ φ` is $1$-dominating, `φ.ker` is
isomorphic to `PresentedGroup (slabFiniteRelators D)` on the finite slab edge set modulo the finite
base slab relator set `slabFiniteRelators D`. -/
noncomputable def signedSlabFinitePresentationEquiv [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (D : SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ))
    (hdom : IsOneDominating Γ (livingVerts Γ φ))
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) :
    PresentedGroup (slabFiniteRelators D) ≃* φ.ker :=
  (slabFinitePresentationEquiv D (by simpa [livingVerts_signedFlipChar] using hdom)
    (isRelSimplyConnected_of_iso (livingGraphSignFlipEquiv Γ φ) hsimp)).trans
    (kerEquivSignFlipKer Γ φ).symm

/-- General signed-weight cycle presentation theorem: for any finite graph `Γ` and surjective
character `φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ` whose living subgraph `livingGraph Γ φ`
is connected and whose living vertex set is $1$-dominating in `Γ`, there exists a
`SlabRetractionFrame` on `(signedFlipChar Γ φ, absWeight Γ φ)` such that `φ.ker` is isomorphic to
`PresentedGroup (slabCycleRelators D)` (generated by finitely many slab edges modulo the finite
base slab relators together with retracted closed-walk relators in `livingGraph`). -/
theorem exists_cycle_presentation_ker [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (hsurj : Function.Surjective φ)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsOneDominating Γ (livingVerts Γ φ)) :
    ∃ D : SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ),
      Nonempty (PresentedGroup (slabCycleRelators D) ≃* φ.ker) := by
  obtain ⟨D⟩ := exists_slabRetractionFrame_signed Γ φ hsurj hconn
    (isZeroDominating_of_isOneDominating hdom)
  exact ⟨D, ⟨signedSlabCyclePresentationEquiv D hdom⟩⟩

/-- Simplicial flag-complex form of the signed-weight cycle presentation theorem: if `Γ` is a
finite graph, `φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ` is surjective, and the living flag
subcomplex `Γ.supportedCliqueComplex (livingVerts Γ φ)` is $0$-acyclic and $1$-acyclic-dominating
in `Γ.cliqueComplex`, then `φ.ker` admits an explicit `slabCycleRelators` presentation. -/
theorem exists_cycle_presentation_ker_of_isOneAcyclicDominating [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
    (hsurj : Function.Surjective φ)
    (hacyc : IsZeroAcyclic (Γ.supportedCliqueComplex (livingVerts Γ φ)))
    (hdom : IsOneAcyclicDominating (Γ.supportedCliqueComplex (livingVerts Γ φ))
      Γ.cliqueComplex.toPreAbstractSimplicialComplex) :
    ∃ D : SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ),
      Nonempty (PresentedGroup (slabCycleRelators D) ≃* φ.ker) := by
  have hconn : (livingGraph Γ φ).Connected := by
    rw [livingGraph_def]
    exact (isZeroAcyclic_supportedCliqueComplex_iff Γ (livingVerts Γ φ)).mp hacyc
  exact exists_cycle_presentation_ker Γ φ hsurj hconn
    (isOneAcyclicDominating_cliqueComplex_iff.mp hdom)

/-- General signed-weight explicit finite presentation theorem: if `Γ` is a finite graph,
`φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ` is surjective, `livingGraph Γ φ` is relatively
simply connected with respect to triangles, and `livingVerts Γ φ` is $1$-dominating in `Γ`, then
there exists a `SlabRetractionFrame` on `(signedFlipChar Γ φ, absWeight Γ φ)` whose finite base
relator set `slabFiniteRelators D` presents `φ.ker`. -/
theorem exists_finite_presentation_ker [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (hsurj : Function.Surjective φ)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) :
    ∃ D : SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ),
      (slabFiniteRelators D).Finite ∧
        Nonempty (PresentedGroup (slabFiniteRelators D) ≃* φ.ker) := by
  obtain ⟨D⟩ := exists_slabRetractionFrame_signed Γ φ hsurj hsimp.connected
    (isZeroDominating_of_isOneDominating hdom)
  exact ⟨D, finite_slabFiniteRelators D, ⟨signedSlabFinitePresentationEquiv D hdom hsimp⟩⟩

/-- Simplicial flag-complex form of the signed-weight explicit finite presentation theorem. -/
theorem exists_finite_presentation_ker_of_isOneAcyclicDominating [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
    (hsurj : Function.Surjective φ)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    (hdom : IsOneAcyclicDominating (Γ.supportedCliqueComplex (livingVerts Γ φ))
      Γ.cliqueComplex.toPreAbstractSimplicialComplex) :
    ∃ D : SlabRetractionFrame Γ (signedFlipChar Γ φ) (absWeight Γ φ),
      (slabFiniteRelators D).Finite ∧
        Nonempty (PresentedGroup (slabFiniteRelators D) ≃* φ.ker) :=
  exists_finite_presentation_ker Γ φ hsurj hsimp (isOneAcyclicDominating_cliqueComplex_iff.mp hdom)

/-- Finite presentability of rational character kernels (arbitrary signed weights): if `Γ` is a
finite graph, `φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ` is surjective, `livingGraph Γ φ` is
relatively simply connected with respect to triangles, and `livingVerts Γ φ` is $1$-dominating in
`Γ`, then `φ.ker` is finitely presented. -/
theorem isFinitelyPresented_ker [Finite V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (hsurj : Function.Surjective φ)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) :
    Group.IsFinitelyPresented φ.ker := by
  have hsurj' : Function.Surjective (signedFlipChar Γ φ) :=
    hsurj.comp (signFlipEquiv Γ φ).surjective
  have hnonneg' : ∀ v, 0 ≤ vertexWeight Γ (signedFlipChar Γ φ) v :=
    vertexWeight_comp_signFlipEquiv_nonneg Γ φ
  have hsimp' : (livingGraph Γ (signedFlipChar Γ φ)).IsRelSimplyConnected
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) :=
    isRelSimplyConnected_of_iso (livingGraphSignFlipEquiv Γ φ) hsimp
  have hdom' : IsOneDominating Γ (livingVerts Γ (signedFlipChar Γ φ)) := by
    simpa [livingVerts_signedFlipChar] using hdom
  have : Group.IsFinitelyPresented
      (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)).ker :=
    isFinitelyPresented_ker_of_nonneg Γ (signedFlipChar Γ φ) hsurj' hnonneg' hsimp' hdom'
  exact Group.IsFinitelyPresented.equiv (kerEquivSignFlipKer Γ φ).symm

/-- Simplicial flag-complex form of finite presentability for kernels of rational characters:
uses Meier--Meinert--VanWyk $1$-acyclic-domination directly on `Γ.cliqueComplex`. -/
theorem isFinitelyPresented_ker_of_isOneAcyclicDominating [Finite V] [DecidableEq V]
    (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
    (hsurj : Function.Surjective φ)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    (hdom : IsOneAcyclicDominating (Γ.supportedCliqueComplex (livingVerts Γ φ))
      Γ.cliqueComplex.toPreAbstractSimplicialComplex) :
    Group.IsFinitelyPresented φ.ker :=
  isFinitelyPresented_ker Γ φ hsurj hsimp
    (isOneAcyclicDominating_cliqueComplex_iff.mp hdom)

end GeneralWeightPresentations

/-! ### 2. Bestvina--Brady Corollaries (cf. Dicks--Leary Theorem 1, Proposition 2 & Corollary 3) -/

section BestvinaBradyCorollaries

variable {V : Type*}

/-- Projection of `FreeGroup (ℤ × V)` to the single-layer generator group `FreeGroup V` sending
`(0, v) ↦ v` and `(m, v) ↦ 1` for `m ≠ 0` (matching the `n_i = 1`, `w = a_{v₀}` specialization). -/
def zeroLayerProj : FreeGroup (ℤ × V) →* FreeGroup V :=
  FreeGroup.lift fun p ↦ if p.1 = 0 then FreeGroup.of p.2 else 1

/-- Single-layer rewrite of a degree-$0$ edge word `a_u * a_v⁻¹` under `reidemeisterRewriteFG` for
constant weight `1`: `τ(a_u a_v⁻¹) = x_{0, u} * x_{0, v}⁻¹`. -/
theorem reidemeisterRewriteFG_edge_const_one (u v : V) :
    reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ)) (FreeGroup.of u * (FreeGroup.of v)⁻¹) =
      FreeGroup.of (0, u) * (FreeGroup.of (0, v))⁻¹ := by
  have hmk : FreeGroup.of u * (FreeGroup.of v)⁻¹ = FreeGroup.mk [(u, true), (v, false)] := by
    change FreeGroup.mk [(u, true)] * (FreeGroup.mk [(v, true)])⁻¹ = _
    have hinv : (FreeGroup.mk [(v, true)])⁻¹ = FreeGroup.mk [(v, false)] := by
      simp [FreeGroup.inv_mk, FreeGroup.invRev]
    rw [hinv, FreeGroup.mul_mk]; rfl
  rw [hmk, reidemeisterRewriteFG_mk, reidemeisterRewrite_def]
  simp only [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_cons_false,
    TauCeti.Schreier.rewrite_nil, charPerm_apply, charPerm_symm_apply, zero_add, sub_self]
  change FreeGroup.mk ([(((0 : ℤ), u), true)] ++ [(((0 : ℤ), v), false)]) = _
  rw [← FreeGroup.mul_mk]
  simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

/-- Single-layer projection of `τ((a_u a_v⁻¹)^q)` for constant weight `1` equals
`(u * v⁻¹)^q` in `FreeGroup V`. -/
theorem zeroLayerProj_reidemeisterRewriteFG_edge_zpow (u v : V) (q : ℤ) :
    zeroLayerProj (reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ))
        ((FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q)) =
      (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q := by
  have hker : FreeGroup.of u * (FreeGroup.of v)⁻¹ ∈ (charLift (fun _ : V ↦ (1 : ℤ))).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, charLift_of, charLift_of, mul_inv_cancel]
  have hpow : reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ))
      ((FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q) =
      (reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ)) (FreeGroup.of u * (FreeGroup.of v)⁻¹)) ^ q := by
    simpa [reidemeisterRewriteKerHom_apply] using
      map_zpow (reidemeisterRewriteKerHom (fun _ : V ↦ (1 : ℤ))) ⟨_, hker⟩ q
  rw [hpow, reidemeisterRewriteFG_edge_const_one, map_zpow, map_mul, map_inv]
  simp [zeroLayerProj]

/-- Free-group word of a directed cycle `w` raised to `q : ℤ` on edge words `e_{u, v} = u * v⁻¹`,
rewritten through `zeroLayerProj ∘ reidemeisterRewriteFG 1` (equals `walkCycleWord w q`). -/
def freeCycleEdgeWord {Γ : SimpleGraph V} :
    ∀ {u v : V}, Γ.Walk u v → ℤ → FreeGroup V
  | _, _, .nil, _ => 1
  | u, _, .cons (v := v) _ p, q => (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q * freeCycleEdgeWord p q

theorem zeroLayerProj_reidemeisterRewriteFG_freeCycleEdgeWord {Γ : SimpleGraph V} {u v : V}
    (w : Γ.Walk u v) (q : ℤ) :
    zeroLayerProj (reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ)) (freeCycleEdgeWord w q)) =
      walkCycleWord w q := by
  induction w with
  | nil => simp [freeCycleEdgeWord, walkCycleWord_nil]
  | @cons u v _ _ p ih =>
    have he : (FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ q ∈
        (charLift (fun _ : V ↦ (1 : ℤ))).ker := by
      refine Subgroup.zpow_mem _ ?_ q
      rw [MonoidHom.mem_ker, map_mul, map_inv, charLift_of, charLift_of, mul_inv_cancel]
    rw [freeCycleEdgeWord, reidemeisterRewriteFG_mul _ he, map_mul,
      zeroLayerProj_reidemeisterRewriteFG_edge_zpow, ih, walkCycleWord_cons]

/-- Relators of the Bestvina--Brady directed-cycle presentation: basepoint relation
`x_{0, v₀} = 1` together with `τ`-rewritten directed-cycle words
`zeroLayerProj (τ(e_{i_1, i_2}^q ⋯ e_{i_{k-1}, i_k}^q))`. -/
def bestvinaBradyCycleRelators (Γ : SimpleGraph V) (v₀ : V) : Set (FreeGroup V) :=
  {r | r = FreeGroup.of v₀ ∨ ∃ (u : V) (w : Γ.Walk u u) (q : ℤ),
    r = zeroLayerProj (reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ)) (freeCycleEdgeWord w q))}

theorem bestvinaBradyCycleRelators_eq (Γ : SimpleGraph V) (v₀ : V) :
    bestvinaBradyCycleRelators Γ v₀ = dicksLearyCycleRelators Γ v₀ := by
  ext r
  simp only [bestvinaBradyCycleRelators, Set.mem_ofPred_eq, mem_dicksLearyCycleRelators_iff,
    zeroLayerProj_reidemeisterRewriteFG_freeCycleEdgeWord]

/-- For any connected graph `Γ` and base vertex `v₀ : V`, `bestvinaBradySubgroup Γ` admits the
`τ`-rewritten directed-cycle presentation
`PresentedGroup (bestvinaBradyCycleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ` sending
`x_{0, i} ↦ a_i a_{v₀}^{-1}`. -/
noncomputable def bestvinaBradyCycleEquiv {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ : V) :
    PresentedGroup (bestvinaBradyCycleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ := by
  rw [bestvinaBradyCycleRelators_eq]
  exact dicksLearyCycleEquiv hconn v₀

/-- Relators of the Bestvina--Brady finite triangle presentation: basepoint relation
`x_{0, v₀} = 1` together with `τ`-rewritten directed $3$-cycle words
`zeroLayerProj (τ(e_{u, v}^q e_{v, w}^q e_{w, u}^q))` for `q = ±1`. -/
def bestvinaBradyTriangleRelators (Γ : SimpleGraph V) (v₀ : V) : Set (FreeGroup V) :=
  {r | r = FreeGroup.of v₀ ∨
    ∃ (u v w : V) (q : ℤ) (h₁ : Γ.Adj u v) (h₂ : Γ.Adj v w) (h₃ : Γ.Adj w u),
      (q = 1 ∨ q = -1) ∧
      r = zeroLayerProj (reidemeisterRewriteFG (fun _ : V ↦ (1 : ℤ))
        (freeCycleEdgeWord (.cons h₁ (.cons h₂ (.cons h₃ .nil))) q))}

theorem bestvinaBradyTriangleRelators_eq (Γ : SimpleGraph V) (v₀ : V) :
    bestvinaBradyTriangleRelators Γ v₀ = dicksLearyTriangleRelators Γ v₀ := by
  ext r
  simp only [bestvinaBradyTriangleRelators, Set.mem_ofPred_eq, mem_dicksLearyTriangleRelators_iff,
    zeroLayerProj_reidemeisterRewriteFG_freeCycleEdgeWord, walkCycleWord_cons, walkCycleWord_nil,
    mul_one, mul_assoc]
  constructor
  · rintro (rfl | ⟨u, v, w, q, h₁, h₂, h₃, hq, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, v, w, q, h₁, h₂, h₃, hq, by group⟩
  · rintro (rfl | ⟨u, v, w, q, h₁, h₂, h₃, hq, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, v, w, q, h₁, h₂, h₃, hq, by group⟩

/-- When `Γ` is triangle-simply-connected, `bestvinaBradySubgroup Γ` admits the finite `τ`-rewritten
$3$-cycle presentation `PresentedGroup (bestvinaBradyTriangleRelators Γ v₀) ≃*
bestvinaBradySubgroup Γ` sending `x_{0, i} ↦ a_i a_{v₀}^{-1}`. -/
noncomputable def bestvinaBradyTriangleEquiv {Γ : SimpleGraph V}
    (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) (v₀ : V) :
    PresentedGroup (bestvinaBradyTriangleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ := by
  rw [bestvinaBradyTriangleRelators_eq]
  exact dicksLearyTriangleEquiv h v₀

end BestvinaBradyCorollaries

/-! ### 3. Papadima--Suciu 6-Vertex Example -/

section PapadimaSuciuExample

private def psAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
  (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
  (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
  (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

/-- The $6$-vertex simplicial graph of the Papadima--Suciu example, with vertices `0 ↦ x₁`,
`1 ↦ x₂`, `2 ↦ x₃`, `3 ↦ x₄`, `4 ↦ x₅`, `5 ↦ x₆` and nine edges forming four triangles:
`(x₁, x₂, x₅)`, `(x₂, x₅, x₄)`, `(x₂, x₃, x₄)`, and `(x₅, x₄, x₆)`. -/
def psGraph : SimpleGraph (Fin 6) where
  Adj := psAdj
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [psAdj]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [psAdj] at h⟩

lemma psGraph_adj_iff (u v : Fin 6) :
    psGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
      (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

private lemma ps_adj_01 : psGraph.Adj 0 1 := by simp [psGraph_adj_iff]
private lemma ps_adj_14 : psGraph.Adj 1 4 := by simp [psGraph_adj_iff]
private lemma ps_adj_13 : psGraph.Adj 1 3 := by simp [psGraph_adj_iff]
private lemma ps_adj_12 : psGraph.Adj 1 2 := by simp [psGraph_adj_iff]
private lemma ps_adj_35 : psGraph.Adj 3 5 := by simp [psGraph_adj_iff]
private lemma ps_adj_04 : psGraph.Adj 0 4 := by simp [psGraph_adj_iff]
private lemma ps_adj_43 : psGraph.Adj 4 3 := by simp [psGraph_adj_iff]
private lemma ps_adj_45 : psGraph.Adj 4 5 := by simp [psGraph_adj_iff]
private lemma ps_adj_23 : psGraph.Adj 2 3 := by simp [psGraph_adj_iff]

/-- Tree walk in the spanning tree `T = {0-1, 1-4, 1-3, 1-2, 3-5}` of `psGraph` from `1` (`x₂`)
to any vertex `u : Fin 6`. -/
private def psTreeWalk : (u : Fin 6) → psGraph.Walk 1 u
  | ⟨0, _⟩ => .cons ps_adj_01.symm .nil
  | ⟨1, _⟩ => .nil
  | ⟨2, _⟩ => .cons ps_adj_12 .nil
  | ⟨3, _⟩ => .cons ps_adj_13 .nil
  | ⟨4, _⟩ => .cons ps_adj_14 .nil
  | ⟨5, _⟩ => .cons ps_adj_13 (.cons ps_adj_35 .nil)

private lemma ps_triangle_homotopic {x y z : Fin 6}
    (h1 : psGraph.Adj x y) (h2 : psGraph.Adj y z) (h3 : psGraph.Adj z x) :
    (Walk.cons h1 (.cons h2 (.cons h3 .nil))).RelHomotopic
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil := by
  let t : psGraph.Walk x x := .cons h1 (.cons h2 (.cons h3 .nil))
  have ht : t.IsCycle ∧ t.length ≤ 3 := by
    refine ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [t]⟩, by simp [t]⟩
    exact Walk.IsPath.mk' (by simp [t, h2.ne, h3.ne, h1.ne.symm])
  simpa [t] using Walk.RelHomotopic.cell (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil ht .nil

private lemma ps_edge_homotopic_tree (u v : Fin 6) (h : psGraph.Adj u v) :
    ((psTreeWalk u).append (.cons h (psTreeWalk v).reverse)).RelHomotopic
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil := by
  have hcancel : ∀ {a b : Fin 6} (hab : psGraph.Adj a b),
      (Walk.cons hab (.cons hab.symm .nil)).RelHomotopic
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil := fun hab ↦ by
    simpa using Walk.RelHomotopic.cancel_backtrack
      (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil hab .nil
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcancel ps_adj_01.symm
  · exact hcancel ps_adj_01.symm
  · exact hcancel ps_adj_14
  · exact hcancel ps_adj_14
  · exact hcancel ps_adj_13
  · exact hcancel ps_adj_13
  · exact hcancel ps_adj_12
  · exact hcancel ps_adj_12
  · have h1 : ((psTreeWalk 3).append (.cons ps_adj_35 (psTreeWalk 5).reverse)).RelHomotopic
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) (Walk.cons ps_adj_13 (.cons ps_adj_13.symm .nil)) := by
      simpa [psTreeWalk, Walk.append_assoc] using
        Walk.RelHomotopic.cancel_backtrack (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (.cons ps_adj_13 .nil) ps_adj_35 (.cons ps_adj_13.symm .nil)
    exact h1.trans (hcancel ps_adj_13)
  · have h1 : ((psTreeWalk 5).append (.cons ps_adj_35.symm (psTreeWalk 3).reverse)).RelHomotopic
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) (Walk.cons ps_adj_13 (.cons ps_adj_13.symm .nil)) := by
      simpa [psTreeWalk, Walk.append_assoc] using
        Walk.RelHomotopic.cancel_backtrack (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (.cons ps_adj_13 .nil) ps_adj_35 (.cons ps_adj_13.symm .nil)
    exact h1.trans (hcancel ps_adj_13)
  · exact ps_triangle_homotopic ps_adj_01.symm ps_adj_04 ps_adj_14.symm
  · exact ps_triangle_homotopic ps_adj_14 ps_adj_04.symm ps_adj_01
  · exact ps_triangle_homotopic ps_adj_14 ps_adj_43 ps_adj_13.symm
  · exact ps_triangle_homotopic ps_adj_13 ps_adj_43.symm ps_adj_14.symm
  · have htri :
        (Walk.cons ps_adj_45 (.cons ps_adj_35.symm (.cons ps_adj_43.symm .nil))).RelHomotopic
          (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil :=
      ps_triangle_homotopic ps_adj_45 ps_adj_35.symm ps_adj_43.symm
    have hstep1 :
        ((psTreeWalk 4).append (.cons ps_adj_45 (psTreeWalk 5).reverse)).RelHomotopic
          (fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (Walk.cons ps_adj_14 (.cons ps_adj_45 (.cons ps_adj_35.symm
            (.cons ps_adj_43.symm (.cons ps_adj_43 (.cons ps_adj_13.symm .nil)))))) := by
      simpa [psTreeWalk, Walk.append_assoc] using
        (Walk.RelHomotopic.cancel_backtrack (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (.cons ps_adj_14 (.cons ps_adj_45 (.cons ps_adj_35.symm .nil)))
          ps_adj_43.symm (.cons ps_adj_13.symm .nil)).symm
    have hstep2 :
        (Walk.cons ps_adj_14 (.cons ps_adj_45 (.cons ps_adj_35.symm
          (.cons ps_adj_43.symm (.cons ps_adj_43 (.cons ps_adj_13.symm .nil)))))).RelHomotopic
          (fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (Walk.cons ps_adj_14 (.cons ps_adj_43 (.cons ps_adj_13.symm .nil))) := by
      simpa [Walk.append_assoc] using
        (Walk.RelHomotopic.append_left (Walk.cons ps_adj_14 .nil)
          (Walk.RelHomotopic.append_right htri (.cons ps_adj_43 (.cons ps_adj_13.symm .nil))))
    exact (hstep1.trans hstep2).trans (ps_triangle_homotopic ps_adj_14 ps_adj_43 ps_adj_13.symm)
  · have htri : (Walk.cons ps_adj_35 (.cons ps_adj_45.symm (.cons ps_adj_43 .nil))).RelHomotopic
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil :=
      ps_triangle_homotopic ps_adj_35 ps_adj_45.symm ps_adj_43
    have hstep1 :
        ((psTreeWalk 5).append (.cons ps_adj_45.symm (psTreeWalk 4).reverse)).RelHomotopic
          (fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (Walk.cons ps_adj_13 (.cons ps_adj_35 (.cons ps_adj_45.symm
            (.cons ps_adj_43 (.cons ps_adj_43.symm (.cons ps_adj_14.symm .nil)))))) := by
      simpa [psTreeWalk, Walk.append_assoc] using
        (Walk.RelHomotopic.cancel_backtrack (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (.cons ps_adj_13 (.cons ps_adj_35 (.cons ps_adj_45.symm .nil)))
          ps_adj_43 (.cons ps_adj_14.symm .nil)).symm
    have hstep2 :
        (Walk.cons ps_adj_13 (.cons ps_adj_35 (.cons ps_adj_45.symm
          (.cons ps_adj_43 (.cons ps_adj_43.symm (.cons ps_adj_14.symm .nil)))))).RelHomotopic
          (fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (Walk.cons ps_adj_13 (.cons ps_adj_43.symm (.cons ps_adj_14.symm .nil))) := by
      simpa [Walk.append_assoc] using
        (Walk.RelHomotopic.append_left (Walk.cons ps_adj_13 .nil)
          (Walk.RelHomotopic.append_right htri (.cons ps_adj_43.symm (.cons ps_adj_14.symm .nil))))
    exact (hstep1.trans hstep2).trans
      (ps_triangle_homotopic ps_adj_13 ps_adj_43.symm ps_adj_14.symm)
  · exact ps_triangle_homotopic ps_adj_12 ps_adj_23 ps_adj_13.symm
  · exact ps_triangle_homotopic ps_adj_13 ps_adj_23.symm ps_adj_12.symm

private lemma walk_append_reverse_relHomotopic {W : Type*} {G : SimpleGraph W}
    {C : ∀ {v}, G.Walk v v → Prop} {u v : W} (p : G.Walk u v) :
    (p.append p.reverse).RelHomotopic C .nil := by
  induction p with
  | nil => exact .refl .nil
  | @cons u x v h q ih =>
    have h1 : (Walk.cons h (q.append (q.reverse.append (.cons h.symm .nil)))).RelHomotopic C
        (Walk.cons h (.cons h.symm .nil)) := by
      have hmid := Walk.RelHomotopic.append_right ih (Walk.cons h.symm .nil)
      simpa [Walk.append_assoc] using Walk.RelHomotopic.append_left (Walk.cons h .nil) hmid
    have h2 : (Walk.cons h (.cons h.symm .nil)).RelHomotopic C .nil := by
      simpa using Walk.RelHomotopic.cancel_backtrack (C := C) .nil h .nil
    simpa [Walk.reverse_cons, Walk.append_assoc] using h1.trans h2

/-- The triangle $2$-complex of `psGraph` is simply connected. -/
theorem isRelSimplyConnected_psGraph :
    psGraph.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3) := by
  have hconn : psGraph.Connected :=
    ⟨fun u v ↦ ⟨(psTreeWalk u).reverse.append (psTreeWalk v)⟩⟩
  refine SimpleGraph.isRelSimplyConnected_of_connected_basepoint _ _ hconn 1 fun w ↦ ?_
  suffices h : ∀ {u w : Fin 6} (p : psGraph.Walk u w) (hw : w = 1),
      ((psTreeWalk u).append (p.copy rfl hw)).RelHomotopic
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) .nil by
    simpa [psTreeWalk] using h w rfl
  intro u w p
  induction p with
  | nil =>
    intro hw; subst hw
    exact walk_append_reverse_relHomotopic (psTreeWalk 1)
  | @cons u v w hadj q ih =>
    intro hw; subst hw
    specialize ih rfl
    simp only [Walk.copy_rfl_rfl] at ih ⊢
    have hrev :
        ((psTreeWalk u).append (.cons hadj q)).RelHomotopic
          (fun c ↦ c.IsCycle ∧ c.length ≤ 3)
          (((psTreeWalk u).append (.cons hadj (psTreeWalk v).reverse)).append
            ((psTreeWalk v).append q)) := by
      have hmid := (walk_append_reverse_relHomotopic (C := fun c ↦ c.IsCycle ∧ c.length ≤ 3)
        (psTreeWalk v).reverse).symm
      rw [Walk.reverse_reverse] at hmid
      have hraw := Walk.RelHomotopic.append_left ((psTreeWalk u).append (.cons hadj .nil))
        (Walk.RelHomotopic.append_right hmid q)
      have hl : ((psTreeWalk u).append (.cons hadj .nil)).append (Walk.nil.append q) =
          (psTreeWalk u).append (.cons hadj q) := by
        rw [Walk.nil_append, ← Walk.append_assoc]; rfl
      have hr : ((psTreeWalk u).append (.cons hadj .nil)).append
          (((psTreeWalk v).reverse.append (psTreeWalk v)).append q) =
          ((psTreeWalk u).append (.cons hadj (psTreeWalk v).reverse)).append
            ((psTreeWalk v).append q) := by
        simp only [Walk.append_assoc]
        rw [← Walk.append_assoc (psTreeWalk u) (Walk.cons hadj Walk.nil)]; rfl
      rwa [hl, hr] at hraw
    have hstep := Walk.RelHomotopic.append_right (ps_edge_homotopic_tree u v hadj)
      ((psTreeWalk v).append q)
    simpa using (hrev.trans hstep).trans ih

/-- The four relators `[e₁, e₂]`, `[e₂, e₃]`, `[e₃, e₄]`, and `[e₅, e₂⁻¹ e₃]` on the five
spanning-tree edges `Fin 5` (`0 ↦ e₁`, `1 ↦ e₂`, `2 ↦ e₃`, `3 ↦ e₄`, `4 ↦ e₅`) of the
Papadima--Suciu example. -/
def psRelators : Set (FreeGroup (Fin 5)) :=
  { FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 2)⁻¹,
    FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹,
    FreeGroup.of 4 * ((FreeGroup.of 1)⁻¹ * FreeGroup.of 2) * (FreeGroup.of 4)⁻¹ *
      ((FreeGroup.of 1)⁻¹ * FreeGroup.of 2)⁻¹ }

private lemma commute_of_commutator_eq_one {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : Commute a b := by
  rw [commute_iff_eq]
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h, one_mul]

private lemma triangle_zpow_eq_one_of_commute {G : Type*} [Group G] {x y z : G}
    (hcomm : Commute (x * y⁻¹) (y * z⁻¹)) (q : ℤ) :
    (x * y⁻¹) ^ q * (y * z⁻¹) ^ q * (z * x⁻¹) ^ q = 1 := by
  have hd : z * x⁻¹ = (x * y⁻¹ * (y * z⁻¹))⁻¹ := by group
  rw [hd, ← hcomm.mul_zpow, inv_zpow, mul_inv_cancel]

private lemma commute_triple_cyclic {G : Type*} [Group G] {x y z : G}
    (h : Commute (x * y⁻¹) (y * z⁻¹)) : Commute (y * z⁻¹) (z * x⁻¹) := by
  have hd : z * x⁻¹ = (x * y⁻¹ * (y * z⁻¹))⁻¹ := by group
  rw [hd]
  exact (h.symm.mul_right (Commute.refl _)).inv_right

private lemma commute_triple_swap {G : Type*} [Group G] {x y z : G}
    (h : Commute (x * y⁻¹) (y * z⁻¹)) : Commute (x * z⁻¹) (z * y⁻¹) := by
  have h1 : x * z⁻¹ = (x * y⁻¹) * (y * z⁻¹) := by group
  have h2 : z * y⁻¹ = (y * z⁻¹)⁻¹ := by group
  rw [h1, h2]
  exact (h.mul_left (Commute.refl _)).inv_right

private lemma commute_triple_all_perms {G : Type*} [Group G] {a b c : G}
    (h : Commute (a * b⁻¹) (b * c⁻¹)) :
    Commute (a * b⁻¹) (b * c⁻¹) ∧ Commute (b * c⁻¹) (c * a⁻¹) ∧ Commute (c * a⁻¹) (a * b⁻¹) ∧
    Commute (a * c⁻¹) (c * b⁻¹) ∧ Commute (c * b⁻¹) (b * a⁻¹) ∧ Commute (b * a⁻¹) (a * c⁻¹) := by
  have h2 := commute_triple_cyclic h
  have h3 := commute_triple_cyclic h2
  have h4 := commute_triple_swap h
  have h5 := commute_triple_cyclic h4
  have h6 := commute_triple_cyclic h5
  exact ⟨h, h2, h3, h4, h5, h6⟩

/-- Explicit isomorphism from the $5$-generator spanning-tree presentation
`⟨e₁, e₂, e₃, e₄, e₅ | [e₁, e₂], [e₂, e₃], [e₃, e₄], [e₅, e₂⁻¹ e₃]⟩` onto
`bestvinaBradySubgroup psGraph`, matching the oriented tree edges
`e₁ = x₁x₂⁻¹`, `e₂ = x₂x₅⁻¹`, `e₃ = x₂x₄⁻¹`, `e₄ = x₂x₃⁻¹`, `e₅ = x₄x₆⁻¹`. -/
noncomputable def psBestvinaBradyEquiv :
    PresentedGroup psRelators ≃* bestvinaBradySubgroup psGraph := by
  let eDL := dicksLearyTriangleEquiv isRelSimplyConnected_psGraph 1
  let fwdGen : Fin 5 → PresentedGroup (dicksLearyTriangleRelators psGraph 1) := fun i ↦
    match i with
    | ⟨0, _⟩ => PresentedGroup.of 0
    | ⟨1, _⟩ => (PresentedGroup.of 4)⁻¹
    | ⟨2, _⟩ => (PresentedGroup.of 3)⁻¹
    | ⟨3, _⟩ => (PresentedGroup.of 2)⁻¹
    | ⟨4, _⟩ => PresentedGroup.of 3 * (PresentedGroup.of 5)⁻¹
  have hcomm_tri : ∀ (u v w : Fin 6), psGraph.Adj u v → psGraph.Adj v w → psGraph.Adj w u →
      Commute (PresentedGroup.of (rels := dicksLearyTriangleRelators psGraph 1) u *
          (PresentedGroup.of v)⁻¹)
        (PresentedGroup.of v * (PresentedGroup.of w)⁻¹) := fun u v w h1 h2 h3 ↦ by
    have hneg : PresentedGroup.mk (dicksLearyTriangleRelators psGraph 1)
        ((FreeGroup.of u * (FreeGroup.of v)⁻¹) ^ (-1 : ℤ) *
          (FreeGroup.of v * (FreeGroup.of w)⁻¹) ^ (-1 : ℤ) *
          (FreeGroup.of w * (FreeGroup.of u)⁻¹) ^ (-1 : ℤ)) = 1 :=
      PresentedGroup.one_of_mem
        (mem_dicksLearyTriangleRelators_iff.mpr (Or.inr ⟨u, v, w, -1, h1, h2, h3, Or.inr rfl, rfl⟩))
    set a : PresentedGroup (dicksLearyTriangleRelators psGraph 1) :=
      PresentedGroup.of u * (PresentedGroup.of v)⁻¹
    set b : PresentedGroup (dicksLearyTriangleRelators psGraph 1) :=
      PresentedGroup.of v * (PresentedGroup.of w)⁻¹
    have hab : PresentedGroup.of (rels := dicksLearyTriangleRelators psGraph 1) w *
        (PresentedGroup.of u)⁻¹ = (a * b)⁻¹ := by dsimp [a, b]; group
    have hneg' : a⁻¹ * b⁻¹ * (a * b) = 1 := by
      simpa [a, b, hab, PresentedGroup.of] using hneg
    rw [commute_iff_eq]
    calc a * b = b * a * (a⁻¹ * b⁻¹ * (a * b)) := by group
      _ = b * a := by rw [hneg', mul_one]
  have hv1 : PresentedGroup.of (rels := dicksLearyTriangleRelators psGraph 1) 1 = 1 :=
    dicksLearyTriangleRelators_of_base psGraph 1
  let fwd : PresentedGroup psRelators →* PresentedGroup (dicksLearyTriangleRelators psGraph 1) :=
    PresentedGroup.toGroup (f := fwdGen) fun r hr ↦ by
      have hc014 := hcomm_tri 0 1 4 ps_adj_01 ps_adj_14 ps_adj_04.symm
      have hc413 := hcomm_tri 4 1 3 ps_adj_14.symm ps_adj_13 ps_adj_43.symm
      have hc312 := hcomm_tri 3 1 2 ps_adj_13.symm ps_adj_12 ps_adj_23
      have hc435 := hcomm_tri 4 3 5 ps_adj_43 ps_adj_35 ps_adj_45.symm
      rw [hv1, inv_one, mul_one, one_mul] at hc014 hc413 hc312
      rcases hr with rfl | rfl | rfl | rfl
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fwdGen]
        rw [hc014.eq]; group
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fwdGen]
        rw [hc413.inv_left.eq]; group
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fwdGen]
        rw [hc312.inv_left.eq]; group
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, fwdGen]
        have heq := hc435.symm.eq
        set g3 : PresentedGroup (dicksLearyTriangleRelators psGraph 1) := PresentedGroup.of 3
        set g4 : PresentedGroup (dicksLearyTriangleRelators psGraph 1) := PresentedGroup.of 4
        set g5 : PresentedGroup (dicksLearyTriangleRelators psGraph 1) := PresentedGroup.of 5
        calc
          g3 * g5⁻¹ * ((g4⁻¹)⁻¹ * g3⁻¹) * (g3 * g5⁻¹)⁻¹ * ((g4⁻¹)⁻¹ * g3⁻¹)⁻¹
            = (g3 * g5⁻¹ * (g4 * g3⁻¹)) * (g4 * g3⁻¹ * (g3 * g5⁻¹))⁻¹ := by group
          _ = 1 := by rw [heq, mul_inv_cancel]
  let invGen : Fin 6 → PresentedGroup psRelators := fun v ↦
    match v with
    | ⟨0, _⟩ => PresentedGroup.of 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => (PresentedGroup.of 3)⁻¹
    | ⟨3, _⟩ => (PresentedGroup.of 2)⁻¹
    | ⟨4, _⟩ => (PresentedGroup.of 1)⁻¹
    | ⟨5, _⟩ => (PresentedGroup.of 4)⁻¹ * (PresentedGroup.of 2)⁻¹
  have h01 : Commute (PresentedGroup.of (rels := psRelators) 0) (PresentedGroup.of 1) :=
    commute_of_commutator_eq_one (by
      simpa [PresentedGroup.of, map_mul, map_inv] using
        PresentedGroup.one_of_mem (rels := psRelators) (Set.mem_insert _ _))
  have h12 : Commute (PresentedGroup.of (rels := psRelators) 1) (PresentedGroup.of 2) :=
    commute_of_commutator_eq_one (by
      simpa [PresentedGroup.of, map_mul, map_inv] using
        PresentedGroup.one_of_mem (rels := psRelators)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h23 : Commute (PresentedGroup.of (rels := psRelators) 2) (PresentedGroup.of 3) :=
    commute_of_commutator_eq_one (by
      simpa [PresentedGroup.of, map_mul, map_inv] using
        PresentedGroup.one_of_mem (rels := psRelators)
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h4 : Commute (PresentedGroup.of (rels := psRelators) 4)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 2) :=
    commute_of_commutator_eq_one (by
      simpa [PresentedGroup.of, map_mul, map_inv] using
        PresentedGroup.one_of_mem (rels := psRelators)
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  -- Four base triangles: `(0,1,4)`, `(4,1,3)`, `(3,1,2)`, `(4,3,5)`.
  have ht014 : Commute (invGen 0 * (invGen 1)⁻¹) (invGen 1 * (invGen 4)⁻¹) := by
    simpa [invGen] using h01
  have ht413 : Commute (invGen 4 * (invGen 1)⁻¹) (invGen 1 * (invGen 3)⁻¹) := by
    simpa [invGen] using h12.inv_left
  have ht312 : Commute (invGen 3 * (invGen 1)⁻¹) (invGen 1 * (invGen 2)⁻¹) := by
    simpa [invGen] using h23.inv_left
  have ht435 : Commute (invGen 4 * (invGen 3)⁻¹) (invGen 3 * (invGen 5)⁻¹) := by
    have h1 : invGen 4 * (invGen 3)⁻¹ = (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 2 := by
      simp [invGen]
    have h2 : invGen 3 * (invGen 5)⁻¹ = PresentedGroup.of 4 := by
      simp [invGen]
    rw [h1, h2]; exact h4.symm
  have hp014 := commute_triple_all_perms ht014
  have hp413 := commute_triple_all_perms ht413
  have hp312 := commute_triple_all_perms ht312
  have hp435 := commute_triple_all_perms ht435
  have hcomm_inv : ∀ (u v w : Fin 6), psGraph.Adj u v → psGraph.Adj v w → psGraph.Adj w u →
      Commute (invGen u * (invGen v)⁻¹) (invGen v * (invGen w)⁻¹) := fun u v w h1 h2 h3 ↦ by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ |
        ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ |
        ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;>
      first
      | exact absurd h2a (by decide)
      | exact hp014.1 | exact hp014.2.1 | exact hp014.2.2.1
      | exact hp014.2.2.2.1 | exact hp014.2.2.2.2.1 | exact hp014.2.2.2.2.2
      | exact hp413.1 | exact hp413.2.1 | exact hp413.2.2.1
      | exact hp413.2.2.2.1 | exact hp413.2.2.2.2.1 | exact hp413.2.2.2.2.2
      | exact hp312.1 | exact hp312.2.1 | exact hp312.2.2.1
      | exact hp312.2.2.2.1 | exact hp312.2.2.2.2.1 | exact hp312.2.2.2.2.2
      | exact hp435.1 | exact hp435.2.1 | exact hp435.2.2.1
      | exact hp435.2.2.2.1 | exact hp435.2.2.2.2.1 | exact hp435.2.2.2.2.2
      | simp [psGraph_adj_iff] at h3
  let inv : PresentedGroup (dicksLearyTriangleRelators psGraph 1) →* PresentedGroup psRelators :=
    PresentedGroup.toGroup (f := invGen) fun r hr ↦ by
      rcases mem_dicksLearyTriangleRelators_iff.mp hr with rfl | ⟨u, v, w, q, h1, h2, h3, _, rfl⟩
      · simp [invGen]
      · simp only [map_mul, map_zpow, map_inv, FreeGroup.lift_apply_of]
        exact triangle_zpow_eq_one_of_commute (hcomm_inv u v w h1 h2 h3) q
  let ePS : PresentedGroup psRelators ≃* PresentedGroup (dicksLearyTriangleRelators psGraph 1) :=
    MonoidHom.toMulEquiv fwd inv
      (PresentedGroup.ext fun i ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        have hfwd : fwd (PresentedGroup.of i) = fwdGen i := PresentedGroup.toGroup.of _
        rw [hfwd]
        fin_cases i <;> simp [fwdGen, inv, invGen, PresentedGroup.toGroup.of])
      (PresentedGroup.ext fun v ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        have hinv : inv (PresentedGroup.of v) = invGen v := PresentedGroup.toGroup.of _
        rw [hinv]
        fin_cases v <;> simp [invGen, fwd, fwdGen, PresentedGroup.toGroup.of])
  exact ePS.trans eDL

end PapadimaSuciuExample

/-! ### 4. Erratum 1 Completion and Erratum 3 Counterexamples -/

section ErrataOneAndThree

/-- On `cycleGraph 4` with living set `{0, 1, 2}` and character `c4ErratumChar`
(`0, 1, 2 ↦ 1`, `3 ↦ 0`), `IsZeroDominating`, `IsEdgeDominating`, and simple connectedness of the
living subgraph (`IsRelSimplyConnected`) all hold, yet `c4ErratumChar.ker` is **not** finitely
presented (it is isomorphic to `bestvinaBradySubgroup (cycleGraph 4)` via `c4ErratumKerEquiv`),
confirming that `IsOneDominating` (connectedness of each dead vertex's restricted link) cannot be
weakened to edge-domination. -/
theorem not_isFinitelyPresented_c4ErratumKer :
    ¬ Group.IsFinitelyPresented c4ErratumChar.ker := by
  intro hfp
  have hchar : ((cycleGraph 4).raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
      (fun _ ↦ Commute.all _ _)) = canonicalChar (cycleGraph 4) := by
    apply (cycleGraph 4).raag_hom_ext; intro v; simp
  have hbb : Group.IsFinitelyPresented (bestvinaBradySubgroup (cycleGraph 4)) := by
    rw [bestvinaBradySubgroup_def, ← hchar]
    exact Group.IsFinitelyPresented.equiv c4ErratumKerEquiv
  exact not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four hbb

variable {V : Type*}

/-- Free-group weighted edge word `a_u^(m / n_u) * a_v^(-(m / n_v))` in `FreeGroup V`. -/
def weightedEdgeFG (n : V → ℕ) (u v : V) (m : ℤ) : FreeGroup V :=
  (FreeGroup.of u) ^ (m / (n u : ℤ)) * (FreeGroup.of v) ^ (-(m / (n v : ℤ)))

/-- Free-group weighted walk word obtained by multiplying `weightedEdgeFG n u v m` along a walk in
`livingGraph Γ φ`. -/
def weightedWalkFG {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (n : V → ℕ) : ∀ {u v : livingVerts Γ φ}, (livingGraph Γ φ).Walk u v → ℤ → FreeGroup V
  | _, _, .nil, _ => 1
  | u, _, .cons (v := v) _ p, m => weightedEdgeFG n u.1 v.1 m * weightedWalkFG n p m

/-- In `FreeGroup V`, any weighted walk word `weightedWalkFG n p m` telescopes directly to
`weightedEdgeFG n u.1 v.1 m`, so every closed weighted walk `p : u → u` equals `1` identically in
`FreeGroup V` — hence `τ(w_s · C · w_s⁻¹) = 1` identically in `FreeGroup (ℤ × V)` and contributes
zero relations to `R₁`. -/
theorem weightedWalkFG_eq_weightedEdgeFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u v : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) (m : ℤ) :
    weightedWalkFG n p m = weightedEdgeFG n u.1 v.1 m := by
  induction p with
  | nil => simp [weightedWalkFG, weightedEdgeFG]
  | @cons u x v _ q ih =>
    rw [weightedWalkFG, ih, weightedEdgeFG, weightedEdgeFG, weightedEdgeFG]
    group

theorem weightedWalkFG_closed_eq_one {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u u) (m : ℤ) :
    weightedWalkFG n p m = 1 := by
  rw [weightedWalkFG_eq_weightedEdgeFG, weightedEdgeFG]
  group

theorem reidemeisterRewriteFG_conj_weightedWalkFG_closed {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {ℓ : ℕ} (a : Fin ℓ → V)
    (r : Fin ℓ → ℤ) (s m : ℤ) {u : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u u) :
    reidemeisterRewriteFG (fun v ↦ (n v : ℤ))
      (transversalFG a r s * weightedWalkFG n p m * (transversalFG a r s)⁻¹) = 1 := by
  rw [weightedWalkFG_closed_eq_one, mul_one, mul_inv_cancel, reidemeisterRewriteFG_one]

/-- Literal `R₁, R₂, R₃` relator set on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with weights `n = ![1, 2]`,
transversal `a = ![0]`, `r = ![1]`, and `N = 2` (so `R₁` is trivial and `R₂` is restricted to
`|s| < 2`, i.e., `s ∈ {-1, 0, 1}`). -/
def literalK2Relators : Set (FreeGroup (ℤ × Fin 2)) :=
  {r | (∃ (t : ℤ) (v : Fin 2),
      r = (FreeGroup.of (t, v))⁻¹ *
        reidemeisterRewriteFG (fun i : Fin 2 ↦ ((![1, 2] i : ℕ) : ℤ))
          (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) t *
            FreeGroup.of v *
            (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ)
              (t + ((![1, 2] v : ℕ) : ℤ)))⁻¹)) ∨
    (∃ (s : ℤ) (u v : Fin 2), s.natAbs < 2 ∧ (⊤ : SimpleGraph (Fin 2)).Adj u v ∧
      r = reidemeisterRewriteFG (fun i : Fin 2 ↦ ((![1, 2] i : ℕ) : ℤ))
        (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) s *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) s)⁻¹))}

private lemma mk_zpowWord_eq_zpow {α : Type*} (x : α) (k : ℤ) :
    FreeGroup.mk (zpowWord x k) = (FreeGroup.of x) ^ k := by
  induction k using Int.induction_on with
  | zero =>
    rw [zpowWord_def]; simp [FreeGroup.one_eq_mk]
  | succ k ih =>
    have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, zpowWord_def]
    have hnn : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [decide_eq_true hnn, Int.natAbs_natCast, List.replicate_succ]
    change FreeGroup.mk ([(x, true)] ++ List.replicate k (x, true)) = _
    rw [← FreeGroup.mul_mk]
    have htail : FreeGroup.mk (List.replicate k (x, true)) = (FreeGroup.of x) ^ (k : ℤ) := by
      have hk : zpowWord x (k : ℤ) = List.replicate k (x, true) := by
        rw [zpowWord_def, decide_eq_true (Int.natCast_nonneg k), Int.natAbs_natCast]
      rw [← hk, ih]
    rw [htail, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, zpow_add_one]
    change FreeGroup.of x * (FreeGroup.of x) ^ (k : ℤ) = (FreeGroup.of x) ^ (k : ℤ) * FreeGroup.of x
    exact (Commute.zpow_right (Commute.refl _) (k : ℤ)).eq
  | pred k ih =>
    have h1 : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, zpowWord_def]
    have hneg : ¬ ((0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ)) := by omega
    rw [decide_eq_false hneg, Int.natAbs_neg, Int.natAbs_natCast, List.replicate_succ]
    change FreeGroup.mk ([(x, false)] ++ List.replicate k (x, false)) = _
    rw [← FreeGroup.mul_mk]
    have htail : FreeGroup.mk (List.replicate k (x, false)) = (FreeGroup.of x) ^ (-(k : ℤ)) := by
      cases k with
      | zero => simp [FreeGroup.one_eq_mk]
      | succ m =>
        have hnm : ¬ ((0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ)) := by omega
        have hz : zpowWord x (-((m + 1 : ℕ) : ℤ)) = List.replicate (m + 1) (x, false) := by
          rw [zpowWord_def, decide_eq_false hnm, Int.natAbs_neg, Int.natAbs_natCast]
        rw [← hz, ih]
    have hinv : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [hinv, htail, show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub_one]
    exact (Commute.zpow_right (Commute.refl (FreeGroup.of x)) (-(k : ℤ))).inv_left.eq

private lemma transversalFG_k2 (m : ℤ) :
    transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) m = (FreeGroup.of (0 : Fin 2)) ^ m := by
  rw [transversalFG_def, transversalWord_def]
  have hfl : (List.finRange 1).flatMap (fun i ↦ zpowWord ((![0] : Fin 1 → Fin 2) i)
      (m * (![1] : Fin 1 → ℤ) i)) = zpowWord (0 : Fin 2) m := by
    simp [List.finRange]
  rw [hfl, mk_zpowWord_eq_zpow]

/-- On `K₂` with weights `(1, 2)` and transversal `w_m = a_0^m`, `k2OneTwoChar.ker` is abelian,
whereas the literal `R₁, R₂, R₃` presentation `PresentedGroup literalK2Relators` (with `R₁ = {1}`
and `R₂` restricted to `|s| < N = 2`) surjects onto the non-abelian free group `FreeGroup Bool`
and is therefore **not** isomorphic to `k2OneTwoChar.ker`. -/
theorem not_mulEquiv_literalK2_ker :
    IsEmpty (PresentedGroup literalK2Relators ≃* k2OneTwoChar.ker) := by
  let n : Fin 2 → ℤ := fun i ↦ ((![1, 2] i : ℕ) : ℤ)
  let fBool : ℤ × Fin 2 → FreeGroup Bool := fun p ↦
    if p.2 = 0 then 1 else if p.1 ≤ 2 then FreeGroup.of false else FreeGroup.of true
  let ψ : FreeGroup (ℤ × Fin 2) →* FreeGroup Bool := FreeGroup.lift fBool
  have hshift : ∀ (m : ℤ) (w : TauCeti.PresentationWord (Fin 2)),
      (∀ p ∈ w, p.1 = 0) →
      ψ (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) m w)) = 1 := by
    intro m w hw
    induction w generalizing m with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons hd tl ih =>
      have h0 : hd.1 = 0 := hw hd (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 = 0 := fun p hp ↦ hw p (List.mem_cons_of_mem _ hp)
      cases hb : hd.2
      · rw [show hd = (0, false) from Prod.ext h0 hb, TauCeti.Schreier.rewrite_cons_false]
        change ψ (FreeGroup.mk ([(_, false)] ++ _)) = 1
        rw [← FreeGroup.mul_mk, map_mul, ih _ htl, mul_one]
        have hinv : FreeGroup.mk [(((charPerm n 0).symm m, (0 : Fin 2)), false)] =
            (FreeGroup.of ((charPerm n 0).symm m, (0 : Fin 2)))⁻¹ := by
          simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
        rw [hinv, map_inv]; simp [ψ, fBool]
      · rw [show hd = (0, true) from Prod.ext h0 hb, TauCeti.Schreier.rewrite_cons_true]
        change ψ (FreeGroup.mk ([(_, true)] ++ _)) = 1
        rw [← FreeGroup.mul_mk, map_mul, ih _ htl, mul_one]
        change ψ (FreeGroup.of (m, 0)) = 1
        simp [ψ, fBool]
  have htrace0 : ∀ (k : ℤ),
      TauCeti.Schreier.trace (charPerm n) (0 : ℤ) (zpowWord (0 : Fin 2) k) = k := by
    intro k
    have hc : charLift n (FreeGroup.mk (zpowWord (0 : Fin 2) k)) = Multiplicative.ofAdd k := by
      rw [mk_zpowWord_eq_zpow, map_zpow, charLift_of]
      have hn0 : n 0 = 1 := rfl
      rw [hn0, ← ofAdd_zsmul]; simp
    rw [trace_charPerm, hc]; simp
  have hmem0 : ∀ (k : ℤ) (p : Fin 2 × Bool), p ∈ zpowWord (0 : Fin 2) k → p.1 = 0 := by
    intro k p hp; rw [zpowWord_def] at hp
    exact congrArg Prod.fst (List.eq_of_mem_replicate hp)
  have hψ_rw_conj0 : ∀ (s : ℤ) (v : Fin 2),
      ψ (reidemeisterRewriteFG n
          ((FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of v *
            ((FreeGroup.of (0 : Fin 2)) ^ (s + n v))⁻¹)) =
        fBool (s, v) := by
    intro s v
    have hword : (FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of v *
        ((FreeGroup.of (0 : Fin 2)) ^ (s + n v))⁻¹ =
        FreeGroup.mk (zpowWord 0 s ++ [(v, true)] ++ zpowWord 0 (-(s + n v))) := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_zpowWord_eq_zpow, mk_zpowWord_eq_zpow,
        zpow_neg]
      rfl
    rw [hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_def,
      TauCeti.Schreier.rewrite_append, TauCeti.Schreier.rewrite_append,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      hshift _ _ (hmem0 s), one_mul, htrace0 s,
      TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_nil,
      hshift _ _ (hmem0 _), mul_one]
    change ψ (FreeGroup.of (s, v)) = fBool (s, v)
    simp [ψ]
  have hψ_kill : ∀ r ∈ literalK2Relators, ψ r = 1 := by
    intro r hr
    rcases hr with ⟨t, v, rfl⟩ | ⟨s, u, v, hs, hadj, rfl⟩
    · rw [map_mul, map_inv, transversalFG_k2, transversalFG_k2, hψ_rw_conj0 t v]
      simp [ψ]
    · have hcomm_eq : ∀ (x y : Fin 2),
          FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ ∈
            (charLift n).ker := fun x y ↦ by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, charLift_of,
          charLift_of]
        rw [mul_comm (Multiplicative.ofAdd (n x)) (Multiplicative.ofAdd (n y))]
        group
      have hcalc : ∀ (s : ℤ), s.natAbs < 2 →
          ψ (reidemeisterRewriteFG n
            ((FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹)) = 1 := by
        intro s hs
        have hdecomp :
            (FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹ =
            ((FreeGroup.of (0 : Fin 2)) ^ (s + 1) * FreeGroup.of 1 *
              ((FreeGroup.of (0 : Fin 2)) ^ (s + 1 + n 1))⁻¹) *
            ((FreeGroup.of (0 : Fin 2)) ^ (s + n 1) * FreeGroup.of 0 *
              ((FreeGroup.of (0 : Fin 2)) ^ (s + n 1 + n 0))⁻¹)⁻¹ *
            ((FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of 1 *
              ((FreeGroup.of (0 : Fin 2)) ^ (s + n 1))⁻¹)⁻¹ := by
          have hn0 : n 0 = 1 := rfl
          have hn1 : n 1 = 2 := rfl
          rw [hn0, hn1]
          have h1 : (FreeGroup.of (0 : Fin 2)) ^ (s + 1) =
              (FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of 0 := zpow_add_one _ s
          have h2 : (FreeGroup.of (0 : Fin 2)) ^ (s + 1 + 2) =
              (FreeGroup.of (0 : Fin 2)) ^ (s + 2) * FreeGroup.of 0 := by
            rw [show s + 1 + 2 = (s + 2) + 1 by omega, zpow_add_one]
          have h3 : (FreeGroup.of (0 : Fin 2)) ^ (s + 2 + 1) =
              (FreeGroup.of (0 : Fin 2)) ^ (s + 2) * FreeGroup.of 0 := zpow_add_one _ (s + 2)
          rw [h1, h2, h3]
          group
        have hk : ∀ (t : ℤ) (w : Fin 2),
            (FreeGroup.of (0 : Fin 2)) ^ t * FreeGroup.of w *
              ((FreeGroup.of (0 : Fin 2)) ^ (t + n w))⁻¹ ∈ (charLift n).ker := fun t w ↦ by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_zpow, map_zpow, charLift_of,
            charLift_of]
          have hn0 : n 0 = 1 := rfl
          rw [hn0, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add]
          simp
        rw [hdecomp,
          reidemeisterRewriteFG_mul n (Subgroup.mul_mem _ (hk _ _) (Subgroup.inv_mem _ (hk _ _))),
          reidemeisterRewriteFG_mul n (hk _ _), reidemeisterRewriteFG_inv n (hk _ _),
          reidemeisterRewriteFG_inv n (hk _ _), map_mul, map_mul, map_inv, map_inv,
          hψ_rw_conj0, hψ_rw_conj0, hψ_rw_conj0]
        have hs1 : s + 1 ≤ 2 := by omega
        have hs0 : s ≤ 2 := by omega
        simp [fBool, hs1, hs0]
      rw [transversalFG_k2]
      fin_cases u <;> fin_cases v
      · exact absurd hadj (by decide)
      · exact hcalc s hs
      · have hinv_comm :
            (FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹ =
            ((FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹)⁻¹ := by group
        have hker_c :
            (FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹ ∈ (charLift n).ker :=
          (MonoidHom.normal_ker (charLift n)).conj_mem _ (hcomm_eq 0 1) _
        change ψ (reidemeisterRewriteFG n ((FreeGroup.of (0 : Fin 2)) ^ s *
            (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) *
            ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹)) = 1
        rw [hinv_comm, reidemeisterRewriteFG_inv n hker_c, map_inv, hcalc s hs, inv_one]
      · exact absurd hadj (by decide)
  let qHom : PresentedGroup literalK2Relators →* FreeGroup Bool :=
    PresentedGroup.toGroup (f := fBool) hψ_kill
  refine ⟨fun e ↦ ?_⟩
  have hk2_comm : ∀ x y : k2OneTwoChar.ker, x * y = y * x := fun x y ↦ by
    apply Subtype.ext
    have hcomm_raag : ∀ a b : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup, a * b = b * a := by
      let ab : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup →*
          Multiplicative (Fin 2 →₀ ℤ) := (⊤ : SimpleGraph (Fin 2)).toFinsuppInt
      let invAb : Multiplicative (Fin 2 →₀ ℤ) →* (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup :=
        { toFun := fun z ↦
            (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ (Multiplicative.toAdd z 0) *
              (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ (Multiplicative.toAdd z 1)
          map_one' := by simp
          map_mul' := fun z₁ z₂ ↦ by
            have hc : Commute ((⊤ : SimpleGraph (Fin 2)).raagGen 0)
                ((⊤ : SimpleGraph (Fin 2)).raagGen 1) :=
              (⊤ : SimpleGraph (Fin 2)).commute_raagGen_of_adj (by decide)
            simp only [toAdd_mul, Finsupp.add_apply, zpow_add]
            have hc' := hc.zpow_zpow (Multiplicative.toAdd z₂ 0) (Multiplicative.toAdd z₁ 1)
            calc (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₁ 0 *
                  (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₂ 0 *
                  ((⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₁ 1 *
                    (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₂ 1)
                = (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₁ 0 *
                    ((⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₂ 0 *
                      (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₁ 1) *
                    (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₂ 1 := by group
              _ = _ := by rw [hc'.eq]; group }
      have hleft : invAb.comp ab = MonoidHom.id _ := by
        apply (⊤ : SimpleGraph (Fin 2)).raag_hom_ext; intro v
        fin_cases v <;> simp [invAb, ab]
      intro a b
      calc a * b = invAb (ab (a * b)) := (DFunLike.congr_fun hleft (a * b)).symm
        _ = invAb (ab a * ab b) := by rw [map_mul]
        _ = invAb (ab b * ab a) := by rw [mul_comm (ab a) (ab b)]
        _ = invAb (ab (b * a)) := by rw [← map_mul]
        _ = b * a := DFunLike.congr_fun hleft (b * a)
    exact hcomm_raag x.1 y.1
  let g₁ : PresentedGroup literalK2Relators := PresentedGroup.of (2, 1)
  let g₂ : PresentedGroup literalK2Relators := PresentedGroup.of (3, 1)
  have hcomm_lit : g₁ * g₂ = g₂ * g₁ := by
    apply e.injective
    rw [map_mul, map_mul, hk2_comm]
  have hbool := congrArg qHom hcomm_lit
  simp only [map_mul, qHom, g₁, g₂, PresentedGroup.toGroup.of, fBool] at hbool
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, show (2 : ℤ) ≤ 2 by decide,
    show ¬ ((3 : ℤ) ≤ 2) by decide] at hbool
  have hne : FreeGroup.of false * FreeGroup.of true ≠ FreeGroup.of true * FreeGroup.of false := by
    intro h
    have hred := congrArg FreeGroup.toWord h
    change FreeGroup.reduce [(false, true), (true, true)] =
      FreeGroup.reduce [(true, true), (false, true)] at hred
    have h1 : FreeGroup.reduce [(false, true), (true, true)] = [(false, true), (true, true)] := rfl
    have h2 : FreeGroup.reduce [(true, true), (false, true)] = [(true, true), (false, true)] := rfl
    rw [h1, h2] at hred
    exact absurd (congrArg List.head? hred) (by decide)
  exact hne hbool

end ErrataOneAndThree

/-! ### 5. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Mixed living/dead character on `K₃ = ⊤ : SimpleGraph (Fin 3)` sending `0 ↦ 2`, `1 ↦ 3`,
`2 ↦ 0` (coprime positive living weights `2, 3` plus one dead vertex `2`). -/
noncomputable def k3MixedChar :
    (⊤ : SimpleGraph (Fin 3)).RightAngledArtinGroup →* Multiplicative ℤ :=
  (⊤ : SimpleGraph (Fin 3)).raagLift
    (fun i ↦ Multiplicative.ofAdd (![(2 : ℤ), 3, 0] i))
    (fun {_ _} _ ↦ Commute.all _ _)

@[simp] theorem k3MixedChar_raagGen (i : Fin 3) :
    k3MixedChar ((⊤ : SimpleGraph (Fin 3)).raagGen i) =
      Multiplicative.ofAdd (![(2 : ℤ), 3, 0] i) := by
  rw [k3MixedChar]
  exact (⊤ : SimpleGraph (Fin 3)).raagLift_raagGen _ (fun {_ _} _ ↦ Commute.all _ _) i

/-- Joint non-vacuity witness for `isFinitelyPresented_ker` on a genuine mixed living/dead graph
`(K₃, (2, 3, 0))` with non-unit coprime living weights and a dead vertex. -/
theorem witness_k3_mixed_isFinitelyPresented :
    Function.Surjective k3MixedChar ∧
      (∀ v, 0 ≤ vertexWeight (⊤ : SimpleGraph (Fin 3)) k3MixedChar v) ∧
      (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar).Nonempty ∧
      livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar ≠ Set.univ ∧
      IsOneDominating (⊤ : SimpleGraph (Fin 3))
        (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar) ∧
      Group.IsFinitelyPresented k3MixedChar.ker := by
  have hsurj : Function.Surjective k3MixedChar := fun y ↦ by
    refine ⟨((⊤ : SimpleGraph (Fin 3)).raagGen 1 * ((⊤ : SimpleGraph (Fin 3)).raagGen 0)⁻¹) ^
      Multiplicative.toAdd y, ?_⟩
    rw [map_zpow, map_mul, map_inv, k3MixedChar_raagGen, k3MixedChar_raagGen]
    change (Multiplicative.ofAdd (3 : ℤ) * (Multiplicative.ofAdd (2 : ℤ))⁻¹) ^
      Multiplicative.toAdd y = y
    rw [← ofAdd_neg, ← ofAdd_add, show (3 : ℤ) + -(2 : ℤ) = 1 by decide, ← ofAdd_zsmul]
    simp
  have hnonneg : ∀ v, 0 ≤ vertexWeight (⊤ : SimpleGraph (Fin 3)) k3MixedChar v := fun v ↦ by
    fin_cases v <;> simp [vertexWeight_def]
  have hmem0 : (0 : Fin 3) ∈ livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hmem1 : (1 : Fin 3) ∈ livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hnot2 : (2 : Fin 3) ∉ livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hne_univ : livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar ≠ Set.univ := fun h ↦
    hnot2 (h ▸ Set.mem_univ (2 : Fin 3))
  have hdom : IsOneDominating (⊤ : SimpleGraph (Fin 3))
      (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar) := by
    rw [isOneDominating_iff]
    intro v hv
    have hv2 : v = 2 := by
      fin_cases v <;> first | rfl | exact (hv hmem0).elim | exact (hv hmem1).elim
    subst hv2
    refine ⟨?_, fun w _ hw ↦ by
      have hw2 : w = 2 := by
        fin_cases w <;> first | rfl | exact (hw hmem0).elim | exact (hw hmem1).elim
      exact ⟨0, hmem0, by decide, hw2 ▸ (by decide)⟩⟩
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨0, hmem0, by decide⟩⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact ⟨Walk.cons (fun h ↦ hxy (Subtype.ext h)) .nil⟩
  have hsimp : (livingGraph (⊤ : SimpleGraph (Fin 3)) k3MixedChar).IsRelSimplyConnected
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) := by
    have htop : livingGraph (⊤ : SimpleGraph (Fin 3)) k3MixedChar = ⊤ := by
      ext u v
      simp only [livingGraph_adj, top_adj, ne_eq, Subtype.ext_iff]
    let _ : Nonempty (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar) := ⟨⟨0, hmem0⟩⟩
    rw [htop]
    exact isRelSimplyConnected_top
  exact ⟨hsurj, hnonneg, ⟨0, hmem0⟩, hne_univ, hdom,
    isFinitelyPresented_ker _ _ hsurj hsimp hdom⟩

private def nonAbelianWitnessAdj (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 3 && j == 4) || (i == 4 && j == 3) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 3 && j == 1) || (i == 1 && j == 3) ||
  (i == 4 && j == 1) || (i == 1 && j == 4) ||
  (i == 4 && j == 2) || (i == 2 && j == 4)

/-- Non-complete $5$-vertex graph with living path `0 - 1 - 2`, dead-dead edge `3 - 4`, and cross
edges `(3, 0), (3, 1), (4, 1), (4, 2)`. Its RAAG is non-abelian (`¬ Adj 0 2`, `¬ Adj 2 3`), while
the living subgraph is a tree and `{0, 1, 2}` is $1$-dominating (with dead-dead edge `3 - 4`
sharing living neighbor `1`). -/
def nonAbelianWitnessGraph : SimpleGraph (Fin 5) where
  Adj i j := nonAbelianWitnessAdj i j = true
  symm := ⟨fun i j ↦ by revert i j; decide⟩
  loopless := ⟨fun i ↦ by revert i; decide⟩

/-- Signed non-unit coprime character on `nonAbelianWitnessGraph` sending `0 ↦ -2`, `1 ↦ 3`,
`2 ↦ 5`, `3 ↦ 0`, and `4 ↦ 0`. -/
noncomputable def nonAbelianWitnessChar :
    nonAbelianWitnessGraph.RightAngledArtinGroup →* Multiplicative ℤ :=
  nonAbelianWitnessGraph.raagLift
    (fun i ↦ Multiplicative.ofAdd (![(-2 : ℤ), 3, 5, 0, 0] i))
    (fun {_ _} _ ↦ Commute.all _ _)

@[simp] theorem nonAbelianWitnessChar_raagGen (i : Fin 5) :
    nonAbelianWitnessChar (nonAbelianWitnessGraph.raagGen i) =
      Multiplicative.ofAdd (![(-2 : ℤ), 3, 5, 0, 0] i) := by
  rw [nonAbelianWitnessChar]
  exact nonAbelianWitnessGraph.raagLift_raagGen _ (fun {_ _} _ ↦ Commute.all _ _) i

/-- Joint non-vacuity witness on a non-complete, non-abelian RAAG with mixed signed non-unit
coprime weights `(-2, 3, 5, 0, 0)` and a dead-dead edge `3 - 4`, simultaneously witnessing:
non-completeness, surjectivity, non-commutativity of the kernel, negative living weight,
existence of a dead-dead edge, triangle simple connectedness of `livingGraph`, `IsOneDominating`
and `IsOneAcyclicDominating`, inhabitation of `SlabRetractionFrame`, finite generation, and finite
presentability of `nonAbelianWitnessChar.ker`. -/
theorem witness_nonAbelian_signed_isFinitelyPresented :
    nonAbelianWitnessGraph ≠ ⊤ ∧
      Function.Surjective nonAbelianWitnessChar ∧
      ¬ IsMulCommutative nonAbelianWitnessChar.ker ∧
      vertexWeight nonAbelianWitnessGraph nonAbelianWitnessChar 0 < 0 ∧
      (nonAbelianWitnessGraph.Adj 3 4 ∧
        (3 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar ∧
        (4 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar) ∧
      (livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar).IsRelSimplyConnected
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) ∧
      IsOneDominating nonAbelianWitnessGraph
        (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar) ∧
      IsOneAcyclicDominating
        (nonAbelianWitnessGraph.supportedCliqueComplex
          (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar))
        nonAbelianWitnessGraph.cliqueComplex.toPreAbstractSimplicialComplex ∧
      Nonempty (SlabRetractionFrame nonAbelianWitnessGraph
        (signedFlipChar nonAbelianWitnessGraph nonAbelianWitnessChar)
        (absWeight nonAbelianWitnessGraph nonAbelianWitnessChar)) ∧
      Group.FG nonAbelianWitnessChar.ker ∧
      Group.IsFinitelyPresented nonAbelianWitnessChar.ker := by
  let : DecidableRel nonAbelianWitnessGraph.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (nonAbelianWitnessAdj i j = true))
  have hne_top : nonAbelianWitnessGraph ≠ ⊤ := fun h ↦
    absurd (h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 2))
      (by decide : ¬ nonAbelianWitnessGraph.Adj 0 2)
  have hsurj : Function.Surjective nonAbelianWitnessChar := fun y ↦ by
    refine ⟨(nonAbelianWitnessGraph.raagGen 1 * nonAbelianWitnessGraph.raagGen 0) ^
      Multiplicative.toAdd y, ?_⟩
    rw [map_zpow, map_mul, nonAbelianWitnessChar_raagGen, nonAbelianWitnessChar_raagGen]
    change (Multiplicative.ofAdd (3 : ℤ) * Multiplicative.ofAdd (-2 : ℤ)) ^
      Multiplicative.toAdd y = y
    rw [← ofAdd_add, show (3 : ℤ) + (-2 : ℤ) = 1 by decide, ← ofAdd_zsmul]
    simp
  have hnoncomm : ¬ IsMulCommutative nonAbelianWitnessChar.ker := by
    intro hcomm
    let toFreeBool : nonAbelianWitnessGraph.RightAngledArtinGroup →* FreeGroup Bool :=
      nonAbelianWitnessGraph.raagLift
        (fun i : Fin 5 ↦ if i = 3 then FreeGroup.of false
          else if i = 2 then FreeGroup.of true else 1)
        (fun {u v} hadj ↦ by
          fin_cases u <;> fin_cases v <;>
            first
            | exact absurd hadj (by decide)
            | simp [Commute, SemiconjBy])
    let x : nonAbelianWitnessChar.ker := ⟨nonAbelianWitnessGraph.raagGen 3, by
      rw [MonoidHom.mem_ker, nonAbelianWitnessChar_raagGen]; rfl⟩
    let y : nonAbelianWitnessChar.ker :=
      ⟨nonAbelianWitnessGraph.raagGen 2 ^ (2 : ℤ) *
          nonAbelianWitnessGraph.raagGen 0 ^ (5 : ℤ), by
        rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow, nonAbelianWitnessChar_raagGen,
          nonAbelianWitnessChar_raagGen]
        change Multiplicative.ofAdd (5 : ℤ) ^ (2 : ℤ) *
          Multiplicative.ofAdd (-2 : ℤ) ^ (5 : ℤ) = 1
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        rfl⟩
    have hxy := congrArg (fun g : nonAbelianWitnessChar.ker ↦ toFreeBool g.1)
      (hcomm.is_comm.comm x y)
    have hx : toFreeBool x.1 = FreeGroup.of false := by
      simp [toFreeBool, x]
    have hy : toFreeBool y.1 = FreeGroup.of true * FreeGroup.of true := by
      simp [toFreeBool, y, sq]
    simp only [Subgroup.coe_mul, map_mul, hx, hy] at hxy
    have hred := congrArg FreeGroup.toWord hxy
    change FreeGroup.reduce [(false, true), (true, true), (true, true)] =
      FreeGroup.reduce [(true, true), (true, true), (false, true)] at hred
    have h1 : FreeGroup.reduce [(false, true), (true, true), (true, true)] =
        [(false, true), (true, true), (true, true)] := rfl
    have h2 : FreeGroup.reduce [(true, true), (true, true), (false, true)] =
        [(true, true), (true, true), (false, true)] := rfl
    rw [h1, h2] at hred
    exact absurd (congrArg List.head? hred) (by decide)
  have hmem0 : (0 : Fin 5) ∈ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hmem1 : (1 : Fin 5) ∈ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hmem2 : (2 : Fin 5) ∈ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hnot3 : (3 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hnot4 : (4 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have htree : (livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar).IsTree := by
    let e : pathGraph 3 ≃g livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar :=
      { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by
          fin_cases i
          · exact hmem0
          · exact hmem1
          · exact hmem2⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, by
          fin_cases v
          · simp
          · simp
          · simp
          · exact (hnot3 hv).elim
          · exact (hnot4 hv).elim⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨v, hv⟩ ↦ by
          fin_cases v
          · rfl
          · rfl
          · rfl
          · exact (hnot3 hv).elim
          · exact (hnot4 hv).elim
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            (simp only [Equiv.coe_fn_mk, livingGraph_adj, pathGraph_adj]; decide) }
    exact e.isTree_iff.mp (isTree_pathGraph_add_one 2)
  have hsimp : (livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar).IsRelSimplyConnected
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) :=
    isRelSimplyConnected_of_isTree htree _
  have hdom : IsOneDominating nonAbelianWitnessGraph
      (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar) := by
    rw [isOneDominating_iff]
    intro v hv
    have hv34 : v = 3 ∨ v = 4 := by
      fin_cases v
      · exact (hv hmem0).elim
      · exact (hv hmem1).elim
      · exact (hv hmem2).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hv34 with rfl | rfl
    · refine ⟨@Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨0, hmem0, by decide⟩⟩, fun w hadj hw ↦ ?_⟩
      · have hx01 : x.1 = 0 ∨ x.1 = 1 := by
          rcases x with ⟨x, hxL, hxA⟩
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxA (by decide)
          · exact (hnot3 hxL).elim
          · exact (hnot4 hxL).elim
        have hy01 : y.1 = 0 ∨ y.1 = 1 := by
          rcases y with ⟨y, hyL, hyA⟩
          fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hyA (by decide)
          · exact (hnot3 hyL).elim
          · exact (hnot4 hyL).elim
        rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
        · rw [Subtype.ext (hx0.trans hy0.symm)]
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx0, hy1]; decide) .nil⟩
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx1, hy0]; decide) .nil⟩
        · rw [Subtype.ext (hx1.trans hy1.symm)]
      · have hw4 : w = 4 := by
          fin_cases w
          · exact (hw hmem0).elim
          · exact (hw hmem1).elim
          · exact (hw hmem2).elim
          · exact absurd hadj (by decide)
          · rfl
        exact ⟨1, hmem1, by decide, hw4 ▸ (by decide)⟩
    · refine ⟨@Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨1, hmem1, by decide⟩⟩, fun w hadj hw ↦ ?_⟩
      · have hx12 : x.1 = 1 ∨ x.1 = 2 := by
          rcases x with ⟨x, hxL, hxA⟩
          fin_cases x
          · exact absurd hxA (by decide)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnot3 hxL).elim
          · exact (hnot4 hxL).elim
        have hy12 : y.1 = 1 ∨ y.1 = 2 := by
          rcases y with ⟨y, hyL, hyA⟩
          fin_cases y
          · exact absurd hyA (by decide)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnot3 hyL).elim
          · exact (hnot4 hyL).elim
        rcases hx12 with hx1 | hx2 <;> rcases hy12 with hy1 | hy2
        · rw [Subtype.ext (hx1.trans hy1.symm)]
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx1, hy2]; decide) .nil⟩
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx2, hy1]; decide) .nil⟩
        · rw [Subtype.ext (hx2.trans hy2.symm)]
      · have hw3 : w = 3 := by
          fin_cases w
          · exact (hw hmem0).elim
          · exact (hw hmem1).elim
          · exact (hw hmem2).elim
          · rfl
          · exact absurd hadj (by decide)
        exact ⟨1, hmem1, by decide, hw3 ▸ (by decide)⟩
  have hdomAcyc : IsOneAcyclicDominating
      (nonAbelianWitnessGraph.supportedCliqueComplex
        (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar))
      nonAbelianWitnessGraph.cliqueComplex.toPreAbstractSimplicialComplex :=
    isOneAcyclicDominating_cliqueComplex_iff.mpr hdom
  have hframe := exists_slabRetractionFrame_signed nonAbelianWitnessGraph nonAbelianWitnessChar
    hsurj hsimp.connected (isZeroDominating_of_isOneDominating hdom)
  have hfg : Group.FG nonAbelianWitnessChar.ker :=
    (ker_fg_iff_connected_and_isZeroDominating hsurj).mpr
      ⟨hsimp.connected, isZeroDominating_of_isOneDominating hdom⟩
  have hfp : Group.IsFinitelyPresented nonAbelianWitnessChar.ker :=
    isFinitelyPresented_ker _ _ hsurj hsimp hdom
  exact ⟨hne_top, hsurj, hnoncomm, by simp [vertexWeight_def], ⟨by decide, hnot3, hnot4⟩,
    hsimp, hdom, hdomAcyc, hframe, hfg, hfp⟩

end NonVacuityWitnesses

end Papers.arxiv_2409_06315

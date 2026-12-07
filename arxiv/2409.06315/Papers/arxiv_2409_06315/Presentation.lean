module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06315.SlabPresentation
public import Papers.arxiv_2409_06315.FiniteGenPresentation

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.PresentedGroup

/-!
# General-Weight Kernel Presentations, Bestvina--Brady Corollaries, and Example 2.4

This module formalizes the general signed-weight presentation theorems, Bestvina--Brady
corollaries, and Papadima--Suciu example of Casals-Ruiz--Kazachkov--Roy (`arXiv:2409.06315v1`) on
top of `SlabPresentation` and `FiniteGenPresentation` under standard Lean axioms (see
`Papers.arxiv_2409_06315.Witnesses` for the Discrepancy 1 & 3 counterexamples and joint non-vacuity
witnesses):

1. **General signed-weight presentation and finite-presentation theorems** (Theorems 3.14 & 3.16
   in both graph and flag-complex `IsOneAcyclicDominating` forms),
   obtained from `slabCyclePresentationEquiv`, `slabFinitePresentationEquiv`, and
   `isFinitelyPresented_ker_of_nonneg` via the sign-flipping automorphism `signFlipEquiv`,
   preserving the explicit `SlabRetractionFrame`, `slabCycleRelators`, and `slabFiniteRelators`
   presentations for arbitrary signed weights.
2. **Bestvina--Brady corollaries** (cf. Dicks--Leary Theorem 1, Proposition 2, and Corollary 3):
   explicit presentations on the single-layer generators `x_{0, i} = a_i a_{v₀}^{-1}` (with
   basepoint relation `x_{0, v₀} = 1` and `τ`-rewritten cycle/triangle relators).
3. **Papadima--Suciu $6$-vertex example (Example 2.4)**: the graph `psGraph` on `Fin 6`, proof that
   its triangle $2$-complex is simply connected (`isRelSimplyConnected_psGraph`), and explicit
   isomorphism from the $5$-generator spanning-tree presentation
   `⟨e₁..e₅ | [e₁, e₂], [e₂, e₃], [e₃, e₄], [e₅, e₂⁻¹ e₃]⟩` onto `bestvinaBradySubgroup psGraph`.

## Main declarations

* `signedFlipChar`, `absWeight`, `vertexWeight_signedFlipChar`, `livingVerts_signedFlipChar`,
  `exists_slabRetractionFrame_signed`, `signedSlabCyclePresentationEquiv`,
  `signedSlabFinitePresentationEquiv`: explicit signed-weight slab cycle and finite presentations.
* `exists_cycle_presentation_ker`, `exists_cycle_presentation_ker_of_isOneAcyclicDominating`:
  general signed-weight cycle presentation theorems (Theorem 3.14).
* `exists_finite_presentation_ker`, `exists_finite_presentation_ker_of_isOneAcyclicDominating`,
  `isFinitelyPresented_ker`, `isFinitelyPresented_ker_of_isOneAcyclicDominating`:
  general signed-weight finite presentations and finite presentability (Theorem 3.16).
* `bestvinaBradyCycleRelators`, `bestvinaBradyCycleEquiv`, `bestvinaBradyTriangleRelators`,
  `bestvinaBradyTriangleEquiv`: Bestvina--Brady corollaries (cf. Dicks--Leary Thm 1, Prop 2 &
  Cor 3).
* `psGraph`, `isRelSimplyConnected_psGraph`, `psRelators`, `psBestvinaBradyEquiv`: Papadima--Suciu
  example (Example 2.4).

## Source correspondence

All anchors refer to `main.tex`:

* Theorem 3.14 (lines 797--915): `signedSlabCyclePresentationEquiv`,
  `exists_cycle_presentation_ker`, `exists_cycle_presentation_ker_of_isOneAcyclicDominating`.
* Theorem 3.16 (lines 179--195, 930--950):
  `signedSlabFinitePresentationEquiv`, `exists_finite_presentation_ker`,
  `exists_finite_presentation_ker_of_isOneAcyclicDominating`, `isFinitelyPresented_ker`,
  `isFinitelyPresented_ker_of_isOneAcyclicDominating`.
* Bestvina--Brady corollaries (lines 199--205, 920--926, 954--960): `bestvinaBradyCycleEquiv`,
  `bestvinaBradyTriangleEquiv`.
* Example 2.4 (lines 280--332): `psGraph`, `isRelSimplyConnected_psGraph`,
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
    PresentedGroup (bestvinaBradyCycleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ :=
  (PresentedGroup.equivOfNormalClosureEq
    (congrArg Subgroup.normalClosure (bestvinaBradyCycleRelators_eq Γ v₀))).trans
    (dicksLearyCycleEquiv hconn v₀)

/-- Generator map of `bestvinaBradyCycleEquiv`: `x_{0, i} ↦ a_i a_{v₀}⁻¹`. -/
@[simp] theorem bestvinaBradyCycleEquiv_of {Γ : SimpleGraph V} (hconn : Γ.Connected) (v₀ i : V) :
    bestvinaBradyCycleEquiv hconn v₀ (PresentedGroup.of i) =
      ⟨edgeElem Γ i v₀, edgeElem_mem_bestvinaBradySubgroup Γ i v₀⟩ := by
  simp [bestvinaBradyCycleEquiv, dicksLearyCycleEquiv_of]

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
    PresentedGroup (bestvinaBradyTriangleRelators Γ v₀) ≃* bestvinaBradySubgroup Γ :=
  (PresentedGroup.equivOfNormalClosureEq
    (congrArg Subgroup.normalClosure (bestvinaBradyTriangleRelators_eq Γ v₀))).trans
    (dicksLearyTriangleEquiv h v₀)

/-- Generator map of `bestvinaBradyTriangleEquiv`: `x_{0, i} ↦ a_i a_{v₀}⁻¹`. -/
@[simp] theorem bestvinaBradyTriangleEquiv_of {Γ : SimpleGraph V}
    (h : Γ.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) (v₀ i : V) :
    bestvinaBradyTriangleEquiv h v₀ (PresentedGroup.of i) =
      ⟨edgeElem Γ i v₀, edgeElem_mem_bestvinaBradySubgroup Γ i v₀⟩ := by
  simp [bestvinaBradyTriangleEquiv, dicksLearyTriangleEquiv_of]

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

end Papers.arxiv_2409_06315

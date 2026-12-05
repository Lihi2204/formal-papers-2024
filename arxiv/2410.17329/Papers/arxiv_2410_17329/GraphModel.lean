module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan. M. Lawrie, Gregor. Tanner,
   Gregory. J. Chaplain, "A Non-diffracting Resonant Angular Filter", arXiv:2410.17329 (v1),
   https://arxiv.org/abs/2410.17329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Metric Graph Geometry and Kirchhoff--Neumann Vertex Scattering

This module formalizes the beyond-nearest-neighbour (BNN) metric graph carrier, Helmholtz edge
wavefunctions, and Kirchhoff--Neumann vertex scattering operator from Section 2
(`\label{sec: Filter Formulation}`) of Lawrie, Tanner, and Chaplain (`arXiv:2410.17329v1`).

## Main declarations

- `EdgeDir`, `LeadDir`, `bnnFilterGraph`, `bnnFilterGraph_vertexDegree`: the infinite periodic
  metric graph on vertex lattice $\mathbb{Z}$ with BNN span $\mu$, bond length $\ell_\mu > 0$,
  and semi-infinite left/right leads at every vertex.
- `edgeWave`, `filterField`, `filterField_continuousOn_edge`, `edgeWave_helmholtz`: Bloch
  plane-wave solutions of $(\partial_z^2 + k^2)\psi_{m,e}(z) = 0$ and global assembly via
  `MetricGraph.mkFun`.
- `IsKirchhoffNeumann`, `vertexScatteringMatrix`, `vertexScatteringMatrix_mem_unitaryGroup`,
  `isKirchhoffNeumann_iff_mulVec`, `vertexScattering_block_iff`: Kirchhoff--Neumann vertex
  conditions, the unitary $4 \times 4$ matrix $\mathbf{S}_{pq} = \frac{1}{2} - \delta_{pq}$,
  and its $2 \times 2$ lead/bond block decomposition.

## Source correspondence

- `main.tex` (`\label{sec: Filter Formulation}`,
  `arXiv:2410.17329v1`):
  - Graph geometry & $\mathcal{S} = \{l, r, d, u\}$: `EdgeDir`, `LeadDir`, `bnnFilterGraph`,
    `bnnFilterGraph_vertexDegree`.
  - `\eqref{Helmholtz}`--`\eqref{edge solution}`: `edgeWave`, `edgeWave_helmholtz`, `filterField`.
  - `\eqref{vertex continuity}`--`\eqref{block scattering 2}`: `IsKirchhoffNeumann`,
    `vertexScatteringMatrix`, `isKirchhoffNeumann_iff_mulVec`, `vertexScattering_block_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2410_17329

open Complex Matrix

/-! ### 1. Metric Graph Representation of the BNN Interface -/

/-- The four edge directions $\mathcal{S} = \{l, r, d, u\}$ incident at each interface vertex:
left (`l`) and right (`r`) semi-infinite leads, and downward (`d`) and upward (`u`) BNN bonds. -/
inductive EdgeDir : Type
  | l
  | r
  | d
  | u
  deriving DecidableEq, Repr

/-- The two transverse lead directions $\{l, r\}$ (also indexing the two-component lead and bond
amplitude blocks). -/
inductive LeadDir : Type
  | l
  | r
  deriving DecidableEq, Repr

/-- Equivalence between `EdgeDir` and `Fin 4`. -/
def edgeDirEquivFin4 : EdgeDir ≃ Fin 4 where
  toFun
    | .l => 0
    | .r => 1
    | .d => 2
    | .u => 3
  invFun
    | ⟨0, _⟩ => .l
    | ⟨1, _⟩ => .r
    | ⟨2, _⟩ => .d
    | ⟨3, _⟩ => .u
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between `LeadDir` and `Fin 2`. -/
def leadDirEquivFin2 : LeadDir ≃ Fin 2 where
  toFun
    | .l => 0
    | .r => 1
  invFun
    | ⟨0, _⟩ => .l
    | ⟨1, _⟩ => .r
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeEdgeDir : Fintype EdgeDir := Fintype.ofEquiv (Fin 4) edgeDirEquivFin4.symm

instance instFintypeLeadDir : Fintype LeadDir := Fintype.ofEquiv (Fin 2) leadDirEquivFin2.symm

@[simp]
lemma card_edgeDir : Fintype.card EdgeDir = 4 := Fintype.card_congr edgeDirEquivFin4

@[simp]
lemma card_leadDir : Fintype.card LeadDir = 2 := Fintype.card_congr leadDirEquivFin2

lemma sum_edgeDir (f : EdgeDir → ℂ) :
    ∑ e : EdgeDir, f e = f .l + f .r + f .d + f .u := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [Fintype.sum_equiv edgeDirEquivFin4 f (fun i ↦ f (edgeDirEquivFin4.symm i))
    (fun e ↦ by simp)]
  rw [huniv]
  simp [edgeDirEquivFin4, add_assoc]

lemma sum_leadDir (f : LeadDir → ℂ) :
    ∑ s : LeadDir, f s = f .l + f .r := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Fintype.sum_equiv leadDirEquivFin2 f (fun i ↦ f (leadDirEquivFin2.symm i))
    (fun s ↦ by simp)]
  rw [huniv]
  simp [leadDirEquivFin2]

/-- The infinite periodic metric graph of the beyond-nearest-neighbour (BNN) angular filter:
vertices are indexed by $m \in \mathbb{Z}$, bounded edge $m \in \mathbb{Z}$ of length $\ell_\mu > 0$
connects vertex $m$ (`src`) to vertex $m + \mu$ (`tgt`), and rays $(m, s) \in \mathbb{Z} \times
\mathrm{LeadDir}$ attach left and right semi-infinite leads at vertex $m$. -/
def bnnFilterGraph (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) : MetricGraph ℤ ℤ (ℤ × LeadDir) :=
  MetricGraph.ofEdgeLen
    (fun m : ℤ ↦ m)
    (fun m : ℤ ↦ m + (μ : ℤ))
    (fun _ : ℤ ↦ ℓμ)
    (fun _ ↦ hℓμ)
    (fun r : ℤ × LeadDir ↦ r.1)

lemma bnnFilterGraph_def (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) :
    bnnFilterGraph μ ℓμ hℓμ =
      MetricGraph.ofEdgeLen (fun m : ℤ ↦ m) (fun m : ℤ ↦ m + (μ : ℤ))
        (fun _ : ℤ ↦ ℓμ) (fun _ ↦ hℓμ) (fun r : ℤ × LeadDir ↦ r.1) := rfl

@[simp]
lemma bnnFilterGraph_src (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) (m : ℤ) :
    (bnnFilterGraph μ ℓμ hℓμ).src m = m := rfl

@[simp]
lemma bnnFilterGraph_tgt (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) (m : ℤ) :
    (bnnFilterGraph μ ℓμ hℓμ).tgt m = m + (μ : ℤ) := rfl

@[simp]
lemma bnnFilterGraph_edgeLen (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) (m : ℤ) :
    (bnnFilterGraph μ ℓμ hℓμ).edgeLen m = ℓμ := rfl

@[simp]
lemma bnnFilterGraph_rayOrigin (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) (r : ℤ × LeadDir) :
    (bnnFilterGraph μ ℓμ hℓμ).rayOrigin r = r.1 := rfl

/-- Explicit bijection between the incident half-edges at vertex $m$ in `bnnFilterGraph` and the
four-element direction set `EdgeDir = {l, r, d, u}`. -/
def bnnIncidHalfEdgeEquiv (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) (m : ℤ) :
    (bnnFilterGraph μ ℓμ hℓμ).IncidHalfEdge m ≃ EdgeDir where
  toFun
    | .outEdge _ _ => .u
    | .inEdge _ _ => .d
    | .ray (_, .l) _ => .l
    | .ray (_, .r) _ => .r
  invFun
    | .u => .outEdge m rfl
    | .d => .inEdge (m - (μ : ℤ)) (sub_add_cancel m (μ : ℤ))
    | .l => .ray (m, .l) rfl
    | .r => .ray (m, .r) rfl
  left_inv h := by
    rcases h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨⟨m', s⟩, hr⟩
    · dsimp at he; subst he; rfl
    · dsimp at he
      have heq : e = m - (μ : ℤ) := eq_sub_of_add_eq he
      subst heq; rfl
    · dsimp at hr; subst hr; cases s <;> rfl
  right_inv dir := by cases dir <;> rfl

/-- Every vertex $m \in \mathbb{Z}$ of `bnnFilterGraph` has finite valency $4$. -/
theorem bnnFilterGraph_vertexDegree (μ : ℕ) (ℓμ : ℝ) (hℓμ : 0 < ℓμ) (m : ℤ) :
    (bnnFilterGraph μ ℓμ hℓμ).vertexDegree m = 4 := by
  have hfin : Finite ((bnnFilterGraph μ ℓμ hℓμ).IncidHalfEdge m) :=
    Finite.of_equiv EdgeDir (bnnIncidHalfEdgeEquiv μ ℓμ hℓμ m).symm
  let : Fintype ((bnnFilterGraph μ ℓμ hℓμ).IncidHalfEdge m) := Fintype.ofFinite _
  rw [MetricGraph.vertexDegree_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (bnnIncidHalfEdgeEquiv μ ℓμ hℓμ m), card_edgeDir]

/-! ### 2. 1D Helmholtz Equation and Bloch Edge Wavefunctions -/

/-- Bloch-periodic counter-propagating plane-wave solution on edge direction $e$ at vertex $m$:
$$\psi_{m,e}(z) = e^{i\kappa_y m \ell}\left(b_e^{\mathrm{out}} e^{ikz} + b_e^{\mathrm{in}}
e^{-ikz}\right).$$ -/
noncomputable def edgeWave (ℓ κy k : ℝ) (bOut bIn : ℂ) (m : ℤ) (z : ℝ) : ℂ :=
  exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
    (bOut * exp (I * (k : ℂ) * (z : ℂ)) + bIn * exp (-I * (k : ℂ) * (z : ℂ)))

lemma edgeWave_def (ℓ κy k : ℝ) (bOut bIn : ℂ) (m : ℤ) (z : ℝ) :
    edgeWave ℓ κy k bOut bIn m z =
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * exp (I * (k : ℂ) * (z : ℂ)) + bIn * exp (-I * (k : ℂ) * (z : ℂ))) := rfl

@[simp]
lemma edgeWave_zero (ℓ κy k : ℝ) (bOut bIn : ℂ) (m : ℤ) :
    edgeWave ℓ κy k bOut bIn m 0 = exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * (bOut + bIn) := by
  simp [edgeWave_def]

/-- Global complex wavefunction on `(bnnFilterGraph μ ℓμ hℓμ).Point` assembled via
`MetricGraph.mkFun` from vertex values, upward BNN bond profiles, and left/right lead profiles. -/
noncomputable def filterField (μ : ℕ) (ℓ ℓμ κy k : ℝ) (hℓμ : 0 < ℓμ)
    (bOut bIn : EdgeDir → ℂ) : (bnnFilterGraph μ ℓμ hℓμ).Point → ℂ :=
  (bnnFilterGraph μ ℓμ hℓμ).mkFun
    (fun m ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) m 0)
    (fun m z ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) m z)
    (fun r z ↦ edgeWave ℓ κy k (bOut (match r.2 with | .l => .l | .r => .r))
      (bIn (match r.2 with | .l => .l | .r => .r)) r.1 z)

lemma filterField_def (μ : ℕ) (ℓ ℓμ κy k : ℝ) (hℓμ : 0 < ℓμ)
    (bOut bIn : EdgeDir → ℂ) (x : (bnnFilterGraph μ ℓμ hℓμ).Point) :
    filterField μ ℓ ℓμ κy k hℓμ bOut bIn x =
      (bnnFilterGraph μ ℓμ hℓμ).mkFun
        (fun m ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) m 0)
        (fun m z ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) m z)
        (fun r z ↦ edgeWave ℓ κy k (bOut (match r.2 with | .l => .l | .r => .r))
          (bIn (match r.2 with | .l => .l | .r => .r)) r.1 z) x := rfl

@[simp]
lemma filterField_vertex (μ : ℕ) (ℓ ℓμ κy k : ℝ) (hℓμ : 0 < ℓμ)
    (bOut bIn : EdgeDir → ℂ) (m : ℤ) :
    filterField μ ℓ ℓμ κy k hℓμ bOut bIn (.vertex m) =
      edgeWave ℓ κy k (bOut .u) (bIn .u) m 0 := rfl

@[simp]
lemma filterField_edge (μ : ℕ) (ℓ ℓμ κy k : ℝ) (hℓμ : 0 < ℓμ)
    (bOut bIn : EdgeDir → ℂ) (m : ℤ) (t : Set.Ioo (0 : ℝ) ((bnnFilterGraph μ ℓμ hℓμ).edgeLen m)) :
    filterField μ ℓ ℓμ κy k hℓμ bOut bIn (.edge m t) =
      edgeWave ℓ κy k (bOut .u) (bIn .u) m t.1 := rfl

@[simp]
lemma filterField_ray (μ : ℕ) (ℓ ℓμ κy k : ℝ) (hℓμ : 0 < ℓμ)
    (bOut bIn : EdgeDir → ℂ) (m : ℤ) (s : LeadDir) (t : Set.Ioi (0 : ℝ)) :
    filterField μ ℓ ℓμ κy k hℓμ bOut bIn (.ray (m, s) t) =
      edgeWave ℓ κy k (bOut (match s with | .l => .l | .r => .r))
        (bIn (match s with | .l => .l | .r => .r)) m t.1 := rfl

/-- If `IsKirchhoffNeumann` holds at the reference vertex and the Bloch bond relation matches
opposite bond endpoints (`bond_endpoint_matching_of_bloch`), then `filterField` agrees with the
local edge and ray wavefunctions everywhere on closed bounded edges `[0, ℓμ]` and closed rays
`[0, +∞)`. -/
theorem filterField_eqOn_closedEdges_and_rays {μ : ℕ} {ℓ ℓμ κy k : ℝ} (hℓμ : 0 < ℓμ)
    {bOut bIn : EdgeDir → ℂ}
    (hcont : ∀ e e' : EdgeDir,
      edgeWave ℓ κy k (bOut e) (bIn e) 0 0 = edgeWave ℓ κy k (bOut e') (bIn e') 0 0)
    (hend : ∀ m : ℤ, edgeWave ℓ κy k (bOut .u) (bIn .u) m ℓμ =
      edgeWave ℓ κy k (bOut .d) (bIn .d) (m + (μ : ℤ)) 0) :
    (∀ m : ℤ, ∀ z ∈ Set.Icc (0 : ℝ) ℓμ,
      filterField μ ℓ ℓμ κy k hℓμ bOut bIn ((bnnFilterGraph μ ℓμ hℓμ).edgeMap m z) =
        edgeWave ℓ κy k (bOut .u) (bIn .u) m z) ∧
    (∀ m : ℤ, ∀ s : LeadDir, ∀ z : ℝ, 0 ≤ z →
      filterField μ ℓ ℓμ κy k hℓμ bOut bIn ((bnnFilterGraph μ ℓμ hℓμ).rayMap (m, s) z) =
        edgeWave ℓ κy k (bOut (match s with | .l => .l | .r => .r))
          (bIn (match s with | .l => .l | .r => .r)) m z) := by
  have hvert : ∀ m : ℤ, ∀ e e' : EdgeDir,
      edgeWave ℓ κy k (bOut e) (bIn e) m 0 = edgeWave ℓ κy k (bOut e') (bIn e') m 0 := by
    intro m e e'
    have h0 := hcont e e'
    simp only [edgeWave_zero, Int.cast_zero, mul_zero, zero_mul, exp_zero, one_mul] at h0 ⊢
    rw [h0]
  refine ⟨fun m z hz ↦ ?_, fun m s z hz ↦ ?_⟩
  · refine (bnnFilterGraph μ ℓμ hℓμ).mkFun_edgeMap
      (fun v ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) v 0)
      (fun e t ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) e t)
      (fun r t ↦ edgeWave ℓ κy k (bOut (match r.2 with | .l => .l | .r => .r))
        (bIn (match r.2 with | .l => .l | .r => .r)) r.1 t)
      m rfl ?_ hz
    calc
      edgeWave ℓ κy k (bOut .u) (bIn .u) m ((bnnFilterGraph μ ℓμ hℓμ).edgeLen m)
        = edgeWave ℓ κy k (bOut .u) (bIn .u) m ℓμ := rfl
      _ = edgeWave ℓ κy k (bOut .d) (bIn .d) (m + (μ : ℤ)) 0 := hend m
      _ = edgeWave ℓ κy k (bOut .u) (bIn .u) (m + (μ : ℤ)) 0 := hvert (m + (μ : ℤ)) .d .u
  · refine (bnnFilterGraph μ ℓμ hℓμ).mkFun_rayMap
      (fun v ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) v 0)
      (fun e t ↦ edgeWave ℓ κy k (bOut .u) (bIn .u) e t)
      (fun r t ↦ edgeWave ℓ κy k (bOut (match r.2 with | .l => .l | .r => .r))
        (bIn (match r.2 with | .l => .l | .r => .r)) r.1 t)
      (m, s) ?_ hz
    cases s
    · exact hvert m .l .u
    · exact hvert m .r .u

private lemma hasDerivAt_cexp_mul (c : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (c * (t : ℂ))) (c * exp (c * (z : ℂ))) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c z := by
    have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z :=
      hasDerivAt_id z |>.ofReal_comp
    simpa using hofReal.const_mul c
  have hcomp := (Complex.hasDerivAt_exp (c * (z : ℂ))).comp z h1
  simpa [Function.comp_def, mul_comm] using hcomp

/-- First derivative of the Bloch edge wavefunction with respect to the edge coordinate $z$. -/
theorem edgeWave_hasDerivAt (ℓ κy k : ℝ) (bOut bIn : ℂ) (m : ℤ) (z : ℝ) :
    HasDerivAt (edgeWave ℓ κy k bOut bIn m)
      (I * (k : ℂ) * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * exp (I * (k : ℂ) * (z : ℂ)) - bIn * exp (-I * (k : ℂ) * (z : ℂ)))) z := by
  rw [show edgeWave ℓ κy k bOut bIn m = fun t : ℝ ↦
      exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * exp (I * (k : ℂ) * (t : ℂ)) + bIn * exp (-I * (k : ℂ) * (t : ℂ))) from
    funext (edgeWave_def ℓ κy k bOut bIn m)]
  have hpos := (hasDerivAt_cexp_mul (I * (k : ℂ)) z).const_mul bOut
  have hneg := (hasDerivAt_cexp_mul (-I * (k : ℂ)) z).const_mul bIn
  convert (hpos.add hneg).const_mul (exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ))) using 1
  ring

/-- Outgoing derivative $\partial_z \psi_{m,e}(0)$ at the vertex $z = 0$. -/
theorem edgeWave_deriv_zero (ℓ κy k : ℝ) (bOut bIn : ℂ) (m : ℤ) :
    deriv (edgeWave ℓ κy k bOut bIn m) 0 =
      I * (k : ℂ) * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * (bOut - bIn) := by
  rw [(edgeWave_hasDerivAt ℓ κy k bOut bIn m 0).deriv]
  simp

/-- Every Bloch plane-wave edge function satisfies the 1D Helmholtz equation
$$\left(\frac{\partial^2}{\partial z^2} + k^2\right)\psi_{m,e}(z) = 0.$$ -/
theorem edgeWave_helmholtz (ℓ κy k : ℝ) (bOut bIn : ℂ) (m : ℤ) (z : ℝ) :
    deriv (deriv (edgeWave ℓ κy k bOut bIn m)) z +
      ((k : ℂ) ^ 2) * edgeWave ℓ κy k bOut bIn m z = 0 := by
  have h1 : deriv (edgeWave ℓ κy k bOut bIn m) = fun t : ℝ ↦
      I * (k : ℂ) * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * exp (I * (k : ℂ) * (t : ℂ)) - bIn * exp (-I * (k : ℂ) * (t : ℂ))) :=
    funext fun t ↦ (edgeWave_hasDerivAt ℓ κy k bOut bIn m t).deriv
  have hpos := (hasDerivAt_cexp_mul (I * (k : ℂ)) z).const_mul bOut
  have hneg := (hasDerivAt_cexp_mul (-I * (k : ℂ)) z).const_mul bIn
  have h2 : HasDerivAt (deriv (edgeWave ℓ κy k bOut bIn m))
      (I * (k : ℂ) * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * (I * (k : ℂ) * exp (I * (k : ℂ) * (z : ℂ))) -
          bIn * (-I * (k : ℂ) * exp (-I * (k : ℂ) * (z : ℂ))))) z := by
    rw [h1]
    exact (hpos.sub hneg).const_mul _
  rw [h2.deriv, edgeWave_def]
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  calc
    I * (k : ℂ) * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * (I * (k : ℂ) * exp (I * (k : ℂ) * (z : ℂ))) -
          bIn * (-I * (k : ℂ) * exp (-I * (k : ℂ) * (z : ℂ)))) +
      (k : ℂ) ^ 2 * (exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
        (bOut * exp (I * (k : ℂ) * (z : ℂ)) + bIn * exp (-I * (k : ℂ) * (z : ℂ))))
      = (I ^ 2 + 1) * (k : ℂ) ^ 2 * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
          (bOut * exp (I * (k : ℂ) * (z : ℂ)) + bIn * exp (-I * (k : ℂ) * (z : ℂ))) := by ring
    _ = 0 := by rw [hI2]; ring

/-! ### 3. Kirchhoff--Neumann Vertex Conditions and Vertex Scattering Matrix -/

/-- Kirchhoff--Neumann vertex boundary conditions at the reference vertex $m = 0$:
1. Continuity across all incident edges: $\psi_{0,e}(0) = \psi_{0,e'}(0)$ for all $e, e' \in
   \mathcal{S}$.
2. Outgoing flux conservation: $\sum_{e \in \mathcal{S}} \partial_z \psi_{0,e}(0) = 0$. -/
def IsKirchhoffNeumann (ℓ κy k : ℝ) (bOut bIn : EdgeDir → ℂ) : Prop :=
  (∀ e e' : EdgeDir,
    edgeWave ℓ κy k (bOut e) (bIn e) 0 0 = edgeWave ℓ κy k (bOut e') (bIn e') 0 0) ∧
  (∑ e : EdgeDir, deriv (edgeWave ℓ κy k (bOut e) (bIn e) 0) 0 = 0)

lemma isKirchhoffNeumann_def (ℓ κy k : ℝ) (bOut bIn : EdgeDir → ℂ) :
    IsKirchhoffNeumann ℓ κy k bOut bIn ↔
      (∀ e e' : EdgeDir,
        edgeWave ℓ κy k (bOut e) (bIn e) 0 0 = edgeWave ℓ κy k (bOut e') (bIn e') 0 0) ∧
      (∑ e : EdgeDir, deriv (edgeWave ℓ κy k (bOut e) (bIn e) 0) 0 = 0) := Iff.rfl

/-- If `IsKirchhoffNeumann` holds at the reference vertex $m = 0$, then continuity and flux
conservation hold at every vertex $m \in \mathbb{Z}$ by Bloch periodicity. -/
theorem IsKirchhoffNeumann.at_vertex {ℓ κy k : ℝ} {bOut bIn : EdgeDir → ℂ}
    (hKN : IsKirchhoffNeumann ℓ κy k bOut bIn) (m : ℤ) :
    (∀ e e' : EdgeDir,
      edgeWave ℓ κy k (bOut e) (bIn e) m 0 = edgeWave ℓ κy k (bOut e') (bIn e') m 0) ∧
    (∑ e : EdgeDir, deriv (edgeWave ℓ κy k (bOut e) (bIn e) m) 0 = 0) := by
  refine ⟨fun e e' ↦ ?_, ?_⟩
  · have h0 := hKN.1 e e'
    simp only [edgeWave_zero] at h0 ⊢
    simp only [Int.cast_zero, mul_zero, zero_mul, exp_zero, one_mul] at h0
    rw [h0]
  · have h0 := hKN.2
    simp only [edgeWave_deriv_zero] at h0 ⊢
    simp only [Int.cast_zero, mul_zero, zero_mul, exp_zero, mul_one] at h0
    calc
      ∑ e : EdgeDir, I * (k : ℂ) * exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) * (bOut e - bIn e)
        = exp (I * (κy : ℂ) * (m : ℂ) * (ℓ : ℂ)) *
            ∑ e : EdgeDir, I * (k : ℂ) * (bOut e - bIn e) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          ring
      _ = 0 := by rw [h0, mul_zero]

/-- The $4 \times 4$ Kirchhoff--Neumann vertex scattering matrix
$$\mathbf{S}_{pq} = \frac{1}{2} - \delta_{pq} \qquad (p, q \in \mathcal{S}).$$ -/
noncomputable def vertexScatteringMatrix : Matrix EdgeDir EdgeDir ℂ :=
  Matrix.of fun p q ↦ (1 / 2 : ℂ) - if p = q then 1 else 0

lemma vertexScatteringMatrix_def :
    vertexScatteringMatrix = Matrix.of fun p q : EdgeDir ↦ (1 / 2 : ℂ) - if p = q then 1 else 0 :=
  rfl

@[simp]
lemma vertexScatteringMatrix_apply (p q : EdgeDir) :
    vertexScatteringMatrix p q = (1 / 2 : ℂ) - if p = q then 1 else 0 := rfl

/-- The vertex scattering matrix $\mathbf{S}$ is symmetric: $\mathbf{S}^T = \mathbf{S}$. -/
theorem vertexScatteringMatrix_isSymm : vertexScatteringMatrix.IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, vertexScatteringMatrix_apply]
  by_cases h : p = q
  · subst h; rfl
  · have h' : q ≠ p := Ne.symm h
    simp [h, h']

/-- The vertex scattering matrix $\mathbf{S}$ is an involution: $\mathbf{S}^2 = I_4$. -/
theorem vertexScatteringMatrix_sq : vertexScatteringMatrix * vertexScatteringMatrix = 1 := by
  ext p q
  rw [Matrix.mul_apply, sum_edgeDir]
  cases p <;> cases q <;> simp [vertexScatteringMatrix_apply] <;> norm_num

private lemma star_vertexScatteringMatrix_eq :
    star vertexScatteringMatrix = vertexScatteringMatrix := by
  ext p q
  simp only [Matrix.star_apply, vertexScatteringMatrix_apply]
  by_cases h : p = q
  · subst h; norm_num
  · have h' : q ≠ p := Ne.symm h
    simp [h, h']

/-- Current conservation / self-adjointness: the vertex scattering matrix $\mathbf{S}$ belongs
to the $4 \times 4$ unitary group $U(4)$. -/
theorem vertexScatteringMatrix_mem_unitaryGroup :
    vertexScatteringMatrix ∈ Matrix.unitaryGroup EdgeDir ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  calc
    vertexScatteringMatrix * star vertexScatteringMatrix
      = vertexScatteringMatrix * vertexScatteringMatrix := by rw [star_vertexScatteringMatrix_eq]
    _ = 1 := vertexScatteringMatrix_sq

/-- For any nonzero wavenumber $k \neq 0$, a Bloch edge wavefunction satisfies the
Kirchhoff--Neumann vertex boundary conditions if and only if $\mathbf{b}^{\mathrm{out}} =
\mathbf{S}\mathbf{b}^{\mathrm{in}}$. -/
theorem isKirchhoffNeumann_iff_mulVec {ℓ κy k : ℝ} (hk : k ≠ 0) (bOut bIn : EdgeDir → ℂ) :
    IsKirchhoffNeumann ℓ κy k bOut bIn ↔ bOut = vertexScatteringMatrix *ᵥ bIn := by
  have hik : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  constructor
  · rintro ⟨hcont, hflux⟩
    have hc : ∀ e e' : EdgeDir, bOut e + bIn e = bOut e' + bIn e' := by
      intro e e'
      have h := hcont e e'
      simpa [edgeWave_zero] using h
    have hf : ∑ e : EdgeDir, (bOut e - bIn e) = 0 := by
      have h : I * (k : ℂ) * ∑ e : EdgeDir, (bOut e - bIn e) = 0 := by
        rw [Finset.mul_sum]
        simpa [edgeWave_deriv_zero] using hflux
      exact (mul_eq_zero.mp h).resolve_left hik
    rw [sum_edgeDir] at hf
    have hlr := hc .l .r
    have hld := hc .l .d
    have hlu := hc .l .u
    ext e
    cases e <;> simp only [Matrix.mulVec, dotProduct, sum_edgeDir,
      vertexScatteringMatrix_apply, reduceCtorEq, ↓reduceIte]
    · linear_combination (1 / 4 : ℂ) * hf + (1 / 4 : ℂ) * hlr +
        (1 / 4 : ℂ) * hld + (1 / 4 : ℂ) * hlu
    · linear_combination (1 / 4 : ℂ) * hf - (3 / 4 : ℂ) * hlr +
        (1 / 4 : ℂ) * hld + (1 / 4 : ℂ) * hlu
    · linear_combination (1 / 4 : ℂ) * hf + (1 / 4 : ℂ) * hlr -
        (3 / 4 : ℂ) * hld + (1 / 4 : ℂ) * hlu
    · linear_combination (1 / 4 : ℂ) * hf + (1 / 4 : ℂ) * hlr +
        (1 / 4 : ℂ) * hld - (3 / 4 : ℂ) * hlu
  · rintro rfl
    have hl : (vertexScatteringMatrix *ᵥ bIn) .l =
        (1 / 2 : ℂ) * (-bIn .l + bIn .r + bIn .d + bIn .u) := by
      simp [Matrix.mulVec, dotProduct, sum_edgeDir, vertexScatteringMatrix_apply]; ring
    have hr : (vertexScatteringMatrix *ᵥ bIn) .r =
        (1 / 2 : ℂ) * (bIn .l - bIn .r + bIn .d + bIn .u) := by
      simp [Matrix.mulVec, dotProduct, sum_edgeDir, vertexScatteringMatrix_apply]; ring
    have hd : (vertexScatteringMatrix *ᵥ bIn) .d =
        (1 / 2 : ℂ) * (bIn .l + bIn .r - bIn .d + bIn .u) := by
      simp [Matrix.mulVec, dotProduct, sum_edgeDir, vertexScatteringMatrix_apply]; ring
    have hu : (vertexScatteringMatrix *ᵥ bIn) .u =
        (1 / 2 : ℂ) * (bIn .l + bIn .r + bIn .d - bIn .u) := by
      simp [Matrix.mulVec, dotProduct, sum_edgeDir, vertexScatteringMatrix_apply]; ring
    refine ⟨fun e e' ↦ ?_, ?_⟩
    · simp only [edgeWave_zero]
      cases e <;> cases e' <;> simp only [hl, hr, hd, hu] <;> ring
    · simp only [edgeWave_deriv_zero, sum_edgeDir, hl, hr, hd, hu]
      ring

/-- Lead block $(b_l, b_r)$ extracted from a four-edge amplitude vector. -/
def leadBlock (b : EdgeDir → ℂ) : LeadDir → ℂ
  | .l => b .l
  | .r => b .r

lemma leadBlock_def (b : EdgeDir → ℂ) (s : LeadDir) :
    leadBlock b s = match s with | .l => b .l | .r => b .r := by
  cases s <;> rfl

@[simp]
lemma leadBlock_l (b : EdgeDir → ℂ) : leadBlock b .l = b .l := rfl

@[simp]
lemma leadBlock_r (b : EdgeDir → ℂ) : leadBlock b .r = b .r := rfl

/-- BNN bond block $(b_d, b_u)$ extracted from a four-edge amplitude vector. -/
def bondBlock (b : EdgeDir → ℂ) : LeadDir → ℂ
  | .l => b .d
  | .r => b .u

lemma bondBlock_def (b : EdgeDir → ℂ) (s : LeadDir) :
    bondBlock b s = match s with | .l => b .d | .r => b .u := by
  cases s <;> rfl

@[simp]
lemma bondBlock_l (b : EdgeDir → ℂ) : bondBlock b .l = b .d := rfl

@[simp]
lemma bondBlock_r (b : EdgeDir → ℂ) : bondBlock b .r = b .u := rfl

/-- Reassemble a four-edge amplitude vector from its lead block $(b_l, b_r)$ and bond block
$(b_d, b_u)$. -/
def assembleBlocks (bLead bBond : LeadDir → ℂ) : EdgeDir → ℂ
  | .l => bLead .l
  | .r => bLead .r
  | .d => bBond .l
  | .u => bBond .r

lemma assembleBlocks_def (bLead bBond : LeadDir → ℂ) (e : EdgeDir) :
    assembleBlocks bLead bBond e = match e with
      | .l => bLead .l | .r => bLead .r | .d => bBond .l | .u => bBond .r := by
  cases e <;> rfl

@[simp]
lemma leadBlock_assembleBlocks (bLead bBond : LeadDir → ℂ) :
    leadBlock (assembleBlocks bLead bBond) = bLead := by
  ext s; cases s <;> rfl

@[simp]
lemma bondBlock_assembleBlocks (bLead bBond : LeadDir → ℂ) :
    bondBlock (assembleBlocks bLead bBond) = bBond := by
  ext s; cases s <;> rfl

@[simp]
lemma assembleBlocks_leadBlock_bondBlock (b : EdgeDir → ℂ) :
    assembleBlocks (leadBlock b) (bondBlock b) = b := by
  ext e; cases e <;> rfl

/-- Diagonal reflection-difference $2 \times 2$ block $\frac{1}{2}\begin{pmatrix} -1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
noncomputable def diagBlockMatrix : Matrix LeadDir LeadDir ℂ :=
  Matrix.of fun i j ↦ if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)

lemma diagBlockMatrix_def :
    diagBlockMatrix = Matrix.of fun i j : LeadDir ↦ if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ) :=
  rfl

@[simp]
lemma diagBlockMatrix_apply (i j : LeadDir) :
    diagBlockMatrix i j = if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ) := rfl

/-- Off-diagonal all-halves $2 \times 2$ coupling block $\frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1
\end{pmatrix}$. -/
noncomputable def offDiagBlockMatrix : Matrix LeadDir LeadDir ℂ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℂ)

lemma offDiagBlockMatrix_def :
    offDiagBlockMatrix = Matrix.of fun _ _ : LeadDir ↦ (1 / 2 : ℂ) := rfl

@[simp]
lemma offDiagBlockMatrix_apply (i j : LeadDir) :
    offDiagBlockMatrix i j = (1 / 2 : ℂ) := rfl

/-- Block decomposition of the vertex scattering relation $\mathbf{b}^{\mathrm{out}} =
\mathbf{S}\mathbf{b}^{\mathrm{in}}$ into lead and bond subsystems. -/
theorem vertexScattering_block_iff (bOut bIn : EdgeDir → ℂ) :
    bOut = vertexScatteringMatrix *ᵥ bIn ↔
      leadBlock bOut =
        diagBlockMatrix *ᵥ leadBlock bIn + offDiagBlockMatrix *ᵥ bondBlock bIn ∧
      bondBlock bOut =
        offDiagBlockMatrix *ᵥ leadBlock bIn + diagBlockMatrix *ᵥ bondBlock bIn := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩ <;> ext s <;> cases s <;>
      simp [Matrix.mulVec, dotProduct, sum_edgeDir, sum_leadDir] <;> ring
  · rintro ⟨h1, h2⟩
    have h1l := congr_fun h1 .l
    have h1r := congr_fun h1 .r
    have h2l := congr_fun h2 .l
    have h2r := congr_fun h2 .r
    ext e
    cases e <;>
      simp only [Pi.add_apply, leadBlock_l, leadBlock_r, bondBlock_l, bondBlock_r,
        diagBlockMatrix_apply, offDiagBlockMatrix_apply, Matrix.mulVec, dotProduct, sum_edgeDir,
        sum_leadDir, vertexScatteringMatrix_apply, reduceCtorEq, ↓reduceIte]
        at h1l h1r h2l h2r ⊢
    · rw [h1l]; ring
    · rw [h1r]; ring
    · rw [h2l]; ring
    · rw [h2r]; ring

end Papers.arxiv_2410_17329

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Preliminaries, Incidence Operators, Connectedness, and Weighted Seminorms

This module formalizes the foundational domain, incidence, norm, Rayleigh-quotient, Dirichlet
connectedness, and edge/node measure and mass definitions and identities from Sections 2–4
(`\label{notation_section}`, `Main.tex:207-260, 301-387, 616`) of Deidda–Segala–Putti, *Graph
$p$-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy Functions*
(`arXiv:2405.07056`, `Main.tex`).

## Main declarations

- **Domains**: `InternalNode`, `extendZero`, `restrictInternal`,
  `extendZero_injective`, `restrictInternal_extendZero`, `extendZero_restrictInternal`.
- **Incidence & norms**: `fullIncidence`, `fullIncidenceMatrix`,
  `orientedIncidence`, `orientedIncidenceMatrix`, `orientedIncidenceMatrix_mulVec_eq`,
  `edgeGradAbs`, `gradLpNormPow`, `nodeLpNormPow`, `pRayleigh`,
  `gradLpNormPow_eq_orientedIncidence`, `gradLpNormPow_eq_half_fullIncidence`.
- **Connectedness (`Main.tex:301-303`)**: `IsDirichletConnected`, `HasBoundaryEdge`,
  `hasBoundaryEdge_of_connected`, `gradLpNormPow_eq_zero_iff`,
  `exists_fin_three_isDirichletConnected_nonempty_gradLpNormPow_eq_zero`.
- **Edge/node measures & masses (`Main.tex:362, 387, 616`)**: `IsNonnegEdgeMeasure`,
  `IsPosEdgeMeasure`, `IsNonnegNodeWeight`, `IsPosNodeWeight`, `weightedGradNormSq`,
  `weightedNodeNormSq`, `edgeMass`, `nodeMass`.

## Source correspondence

- `Main.tex:207-260`: domains, full and oriented incidence matrices, and $p$-Rayleigh quotient.
- `Main.tex:271, 301-305`: Dirichlet connectedness and kernel rigidity of the discrete gradient.
- `Main.tex:362, 387, 616`: nonnegative/positive edge and node measures, weighted quadratic
  seminorms, and power-law mass functionals.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2405_07056

/-! ### 1. Domains, Zero Extensions, and Internal Restrictions -/

section Domains
variable {V : Type*}

/-- The subtype of internal nodes `V \ B` outside a Dirichlet boundary set `B : Set V`. -/
abbrev InternalNode (B : Set V) : Type _ := {u : V // u ∉ B}

/-- Zero extension of `f : InternalNode B → ℝ` to `V` (setting `0` on `B`), i.e. `f̄ ∈ ℋ₀(V)`. -/
noncomputable def extendZero (B : Set V) (f : InternalNode B → ℝ) (v : V) : ℝ := by
  classical exact if h : v ∈ B then 0 else f ⟨v, h⟩

lemma extendZero_def (B : Set V) (f : InternalNode B → ℝ) (v : V) :
    extendZero B f v = by classical exact if h : v ∈ B then 0 else f ⟨v, h⟩ := by rfl

@[simp, grind =] lemma extendZero_apply_mem {B : Set V} (f : InternalNode B → ℝ) {v : V}
    (hv : v ∈ B) : extendZero B f v = 0 := by classical simp [extendZero_def, hv]

@[simp, grind =] lemma extendZero_apply_notMem {B : Set V} (f : InternalNode B → ℝ) {v : V}
    (hv : v ∉ B) : extendZero B f v = f ⟨v, hv⟩ := by classical simp [extendZero_def, hv]

lemma extendZero_apply_coe {B : Set V} (f : InternalNode B → ℝ) (u : InternalNode B) :
    extendZero B f u.1 = f u := extendZero_apply_notMem f u.2

@[simp] lemma extendZero_zero (B : Set V) : extendZero B 0 = 0 := by
  ext v; by_cases hv : v ∈ B <;> simp [hv]

@[simp] lemma extendZero_add (B : Set V) (f g : InternalNode B → ℝ) :
    extendZero B (f + g) = extendZero B f + extendZero B g := by
  ext v; by_cases hv : v ∈ B <;> simp [hv]

@[simp] lemma extendZero_neg (B : Set V) (f : InternalNode B → ℝ) :
    extendZero B (-f) = -extendZero B f := by ext v; by_cases hv : v ∈ B <;> simp [hv]

@[simp] lemma extendZero_sub (B : Set V) (f g : InternalNode B → ℝ) :
    extendZero B (f - g) = extendZero B f - extendZero B g := by
  ext v; by_cases hv : v ∈ B <;> simp [hv]

@[simp] lemma extendZero_smul (B : Set V) (c : ℝ) (f : InternalNode B → ℝ) :
    extendZero B (c • f) = c • extendZero B f := by ext v; by_cases hv : v ∈ B <;> simp [hv]

lemma extendZero_abs (B : Set V) (f : InternalNode B → ℝ) (v : V) :
    |extendZero B f v| = extendZero B (fun u ↦ |f u|) v := by by_cases hv : v ∈ B <;> simp [hv]

/-- Zero extension `extendZero B` is injective on `InternalNode B → ℝ`. -/
theorem extendZero_injective (B : Set V) : Function.Injective (extendZero B) := fun f g hfg ↦ by
  ext u; have hu := congrFun hfg u.1; rwa [extendZero_apply_coe, extendZero_apply_coe] at hu

@[simp] lemma extendZero_eq_zero_iff {B : Set V} {f : InternalNode B → ℝ} :
    extendZero B f = 0 ↔ f = 0 :=
  ⟨fun h ↦ extendZero_injective B (h.trans (extendZero_zero B).symm), fun h ↦ h ▸ extendZero_zero B⟩

/-- Restriction of `g : V → ℝ` to the internal nodes `InternalNode B`. -/
def restrictInternal (B : Set V) (g : V → ℝ) (u : InternalNode B) : ℝ := g u.1

lemma restrictInternal_def (B : Set V) (g : V → ℝ) (u : InternalNode B) :
    restrictInternal B g u = g u.1 := by rfl

@[simp, grind =] lemma restrictInternal_apply (B : Set V) (g : V → ℝ) (u : InternalNode B) :
    restrictInternal B g u = g u.1 := by rfl

@[simp, grind =] lemma restrictInternal_extendZero (B : Set V) (f : InternalNode B → ℝ) :
    restrictInternal B (extendZero B f) = f := by ext u; simp [extendZero_apply_coe]

lemma extendZero_restrictInternal (B : Set V) {g : V → ℝ} (hg : ∀ b ∈ B, g b = 0) :
    extendZero B (restrictInternal B g) = g := by ext v; by_cases hv : v ∈ B <;> simp [hv, hg]

end Domains

/-! ### 2. Weighted Incidence Operators, Discrete Norms, and $p$-Rayleigh Quotient -/

section IncidenceAndNorms
variable {V : Type*}

/-- Full weighted incidence operator `(K f)(u, v) = ω u v * (f v - f u)` on `V × V`. -/
def fullIncidence (ω : V → V → ℝ) (f : V → ℝ) (e : V × V) : ℝ := ω e.1 e.2 * (f e.2 - f e.1)

lemma fullIncidence_def (ω : V → V → ℝ) (f : V → ℝ) (e : V × V) :
    fullIncidence ω f e = ω e.1 e.2 * (f e.2 - f e.1) := by rfl

@[simp, grind =] lemma fullIncidence_apply (ω : V → V → ℝ) (f : V → ℝ) (e : V × V) :
    fullIncidence ω f e = ω e.1 e.2 * (f e.2 - f e.1) := by rfl

@[simp] lemma fullIncidence_zero (ω : V → V → ℝ) : fullIncidence ω 0 = 0 := by ext e; simp

lemma fullIncidence_add (ω : V → V → ℝ) (f g : V → ℝ) (e : V × V) :
    fullIncidence ω (f + g) e = fullIncidence ω f e + fullIncidence ω g e := by
  simp only [fullIncidence_def, Pi.add_apply]; ring

lemma fullIncidence_smul (ω : V → V → ℝ) (c : ℝ) (f : V → ℝ) (e : V × V) :
    fullIncidence ω (c • f) e = c * fullIncidence ω f e := by
  simp only [fullIncidence_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Full weighted incidence matrix `K` of `G` indexed by directed edges and vertices `V`. -/
noncomputable def fullIncidenceMatrix (G : SimpleGraph V) (ω : V → V → ℝ) :
    Matrix {p : V × V // G.Adj p.1 p.2} V ℝ := by
  classical
  exact Matrix.of fun e w ↦
    ω e.1.1 e.1.2 * ((if w = e.1.2 then 1 else 0) - (if w = e.1.1 then 1 else 0))

lemma fullIncidenceMatrix_def (G : SimpleGraph V) (ω : V → V → ℝ) :
    fullIncidenceMatrix G ω = by
      classical
      exact Matrix.of fun e w ↦
        ω e.1.1 e.1.2 * ((if w = e.1.2 then 1 else 0) - (if w = e.1.1 then 1 else 0)) := by rfl

@[simp, grind =] lemma fullIncidenceMatrix_apply (G : SimpleGraph V) (ω : V → V → ℝ)
    (e : {p : V × V // G.Adj p.1 p.2}) (w : V) [DecidableEq V] :
    fullIncidenceMatrix G ω e w =
      ω e.1.1 e.1.2 * ((if w = e.1.2 then 1 else 0) - (if w = e.1.1 then 1 else 0)) := by
  classical simp only [fullIncidenceMatrix_def, Matrix.of_apply]; split_ifs <;> rfl

/-- Multiplying `fullIncidenceMatrix G ω` by `g : V → ℝ` evaluates `fullIncidence ω g`. -/
theorem fullIncidenceMatrix_mulVec_eq [Fintype V] (G : SimpleGraph V) (ω : V → V → ℝ)
    (g : V → ℝ) (e : {p : V × V // G.Adj p.1 p.2}) :
    (fullIncidenceMatrix G ω *ᵥ g) e = fullIncidence ω g e.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, fullIncidence_def]
  have hexp : ∀ w : V, ω e.1.1 e.1.2 * ((if w = e.1.2 then (1 : ℝ) else 0) -
      (if w = e.1.1 then 1 else 0)) * g w =
      ω e.1.1 e.1.2 * ((if w = e.1.2 then g w else 0) - (if w = e.1.1 then g w else 0)) :=
    fun w ↦ by split_ifs <;> ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Oriented weighted incidence operator `(∇ f)(e)` on arcs `e : {p : V × V // D.Adj p.1 p.2}`. -/
noncomputable def orientedIncidence (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) (f : InternalNode B → ℝ) (e : {p : V × V // D.Adj p.1 p.2}) : ℝ := by
  classical exact if G.Adj e.1.1 e.1.2 then fullIncidence ω (extendZero B f) e.1 else 0

lemma orientedIncidence_def (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) (f : InternalNode B → ℝ) (e : {p : V × V // D.Adj p.1 p.2}) :
    orientedIncidence G B ω D f e = by
      classical
      exact if G.Adj e.1.1 e.1.2 then fullIncidence ω (extendZero B f) e.1 else 0 := by rfl

@[simp, grind =] lemma orientedIncidence_apply_of_isOrientationOf {G : SimpleGraph V} {B : Set V}
    {ω : V → V → ℝ} {D : Digraph V} (hD : D.IsOrientationOf G) (f : InternalNode B → ℝ)
    (e : {p : V × V // D.Adj p.1 p.2}) :
    orientedIncidence G B ω D f e = fullIncidence ω (extendZero B f) e.1 := by
  classical simp [orientedIncidence_def, hD.adj_of_adj e.2]

/-- Oriented weighted Dirichlet incidence matrix `∇` of `(G, B)` for a digraph `D`. -/
noncomputable def orientedIncidenceMatrix (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (D : Digraph V) : Matrix {p : V × V // D.Adj p.1 p.2} (InternalNode B) ℝ := by
  classical
  exact Matrix.of fun e u ↦ if G.Adj e.1.1 e.1.2 then
    ω e.1.1 e.1.2 * ((if u.1 = e.1.2 then 1 else 0) - (if u.1 = e.1.1 then 1 else 0)) else 0

lemma orientedIncidenceMatrix_def (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (D : Digraph V) :
    orientedIncidenceMatrix G B ω D = by
      classical
      exact Matrix.of fun e u ↦ if G.Adj e.1.1 e.1.2 then
        ω e.1.1 e.1.2 * ((if u.1 = e.1.2 then 1 else 0) - (if u.1 = e.1.1 then 1 else 0)) else 0 :=
  by rfl

@[simp, grind =] lemma orientedIncidenceMatrix_apply (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (D : Digraph V) (e : {p : V × V // D.Adj p.1 p.2}) (u : InternalNode B)
    [DecidableEq V] [DecidableRel G.Adj] :
    orientedIncidenceMatrix G B ω D e u = if G.Adj e.1.1 e.1.2 then
      ω e.1.1 e.1.2 * ((if u.1 = e.1.2 then 1 else 0) - (if u.1 = e.1.1 then 1 else 0)) else 0 := by
  classical simp only [orientedIncidenceMatrix_def, Matrix.of_apply]; split_ifs <;> rfl

/-- Matrix multiplication by `orientedIncidenceMatrix G B ω D` computes `orientedIncidence`. -/
theorem orientedIncidenceMatrix_mulVec_eq (G : SimpleGraph V) (B : Set V)
    [Fintype (InternalNode B)] (ω : V → V → ℝ) (D : Digraph V) (f : InternalNode B → ℝ) :
    orientedIncidenceMatrix G B ω D *ᵥ f = orientedIncidence G B ω D f := by
  classical
  ext e
  simp only [Matrix.mulVec, dotProduct, orientedIncidenceMatrix_apply, orientedIncidence_def,
    fullIncidence_def]
  split_ifs with hadj
  · have hsum (w : V) :
        (∑ u : InternalNode B, (if u.1 = w then (1 : ℝ) else 0) * f u) = extendZero B f w := by
      by_cases hw : w ∈ B
      · rw [extendZero_apply_mem f hw]
        exact Finset.sum_eq_zero fun u _ ↦ by simp [show u.1 ≠ w from fun h ↦ u.2 (h ▸ hw)]
      · rw [extendZero_apply_notMem f hw, Finset.sum_eq_single ⟨w, hw⟩]
        · simp
        · intro u _ hne; simp [show u.1 ≠ w from fun h ↦ hne (Subtype.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hexp : ∀ u : InternalNode B, ω e.1.1 e.1.2 * ((if u.1 = e.1.2 then (1 : ℝ) else 0) -
        (if u.1 = e.1.1 then 1 else 0)) * f u = ω e.1.1 e.1.2 *
        ((if u.1 = e.1.2 then (1 : ℝ) else 0) * f u -
          (if u.1 = e.1.1 then (1 : ℝ) else 0) * f u) :=
      fun _ ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
  · simp

/-- Orientation-free absolute weighted edge difference on `e : G.edgeSet` via `Sym2.lift`. -/
noncomputable def edgeGradAbs (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (f : InternalNode B → ℝ) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun u v ↦ |((ω u v + ω v u) / 2) * (extendZero B f v - extendZero B f u)|,
    fun u v ↦ by dsimp only; rw [add_comm (ω u v) (ω v u), ← neg_sub, mul_neg, abs_neg]⟩ e.1

lemma edgeGradAbs_def (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (f : InternalNode B → ℝ) (e : G.edgeSet) :
    edgeGradAbs G B ω f e = Sym2.lift ⟨fun u v ↦ |((ω u v + ω v u) / 2) *
      (extendZero B f v - extendZero B f u)|, fun u v ↦ by
        dsimp only; rw [add_comm (ω u v) (ω v u), ← neg_sub, mul_neg, abs_neg]⟩ e.1 := by rfl

lemma edgeGradAbs_nonneg (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (f : InternalNode B → ℝ) (e : G.edgeSet) : 0 ≤ edgeGradAbs G B ω f e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v => exact abs_nonneg _

lemma edgeGradAbs_mk_of_symm (G : SimpleGraph V) (B : Set V) {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) (f : InternalNode B → ℝ) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    edgeGradAbs G B ω f ⟨s(u, v), h⟩ = |ω u v * (extendZero B f v - extendZero B f u)| := by
  rw [edgeGradAbs_def, Sym2.lift_mk]; dsimp only; rw [← hω u v]; ring_nf

lemma edgeGradAbs_mk_of_pos (G : SimpleGraph V) (B : Set V) {ω : V → V → ℝ}
    (hω : G.IsPosEdgeWeight ω) (f : InternalNode B → ℝ) {u v : V} (h : G.Adj u v) :
    edgeGradAbs G B ω f ⟨s(u, v), G.mem_edgeSet.mpr h⟩ =
      ω u v * |extendZero B f u - extendZero B f v| := by
  rw [edgeGradAbs_mk_of_symm G B hω.symm f, abs_mul, abs_of_pos (hω.pos h), abs_sub_comm]

@[simp] lemma edgeGradAbs_zero (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (e : G.edgeSet) :
    edgeGradAbs G B ω 0 e = 0 := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v => simp [edgeGradAbs_def]

@[simp] lemma edgeGradAbs_neg (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (f : InternalNode B → ℝ) (e : G.edgeSet) :
    edgeGradAbs G B ω (-f) e = edgeGradAbs G B ω f e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    simp only [edgeGradAbs_def, Sym2.lift_mk, extendZero_neg, Pi.neg_apply]
    rw [show -extendZero B f v - -extendZero B f u = -(extendZero B f v - extendZero B f u) by
      ring, mul_neg, abs_neg]

lemma edgeGradAbs_smul (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (c : ℝ)
    (f : InternalNode B → ℝ) (e : G.edgeSet) :
    edgeGradAbs G B ω (c • f) e = |c| * edgeGradAbs G B ω f e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    simp only [edgeGradAbs_def, Sym2.lift_mk, extendZero_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, mul_left_comm, abs_mul]

lemma edgeGradAbs_abs_le (G : SimpleGraph V) (B : Set V) {ω : V → V → ℝ}
    (hω : G.IsPosEdgeWeight ω) (f : InternalNode B → ℝ) (e : G.edgeSet) :
    edgeGradAbs G B ω (fun u ↦ |f u|) e ≤ edgeGradAbs G B ω f e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := (G.mem_edgeSet).mp hs
    rw [edgeGradAbs_mk_of_pos G B hω _ hadj, edgeGradAbs_mk_of_pos G B hω f hadj]
    refine mul_le_mul_of_nonneg_left ?_ (hω.nonneg hadj)
    rw [← extendZero_abs, ← extendZero_abs]; exact abs_abs_sub_abs_le _ _

/-- The $p$-th power of the discrete gradient norm `‖∇ f‖_p^p = ∑ e ∈ E(G), (edgeGradAbs e)^p`. -/
noncomputable def gradLpNormPow [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) : ℝ :=
  ∑ e : G.edgeSet, (edgeGradAbs G B ω f e) ^ p

lemma gradLpNormPow_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) :
    gradLpNormPow G B ω p f = ∑ e : G.edgeSet, (edgeGradAbs G B ω f e) ^ p := by rfl

lemma gradLpNormPow_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) :
    0 ≤ gradLpNormPow G B ω p f :=
  Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f e) p

lemma gradLpNormPow_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {p : ℝ} (hp : p ≠ 0) : gradLpNormPow G B ω p 0 = 0 := by
  simp [gradLpNormPow_def, Real.zero_rpow hp]

@[simp] lemma gradLpNormPow_neg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) :
    gradLpNormPow G B ω p (-f) = gradLpNormPow G B ω p f := by simp [gradLpNormPow_def]

lemma gradLpNormPow_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p c : ℝ) (f : InternalNode B → ℝ) :
    gradLpNormPow G B ω p (c • f) = |c| ^ p * gradLpNormPow G B ω p f := by
  simp only [gradLpNormPow_def, edgeGradAbs_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ Real.mul_rpow (abs_nonneg c) (edgeGradAbs_nonneg G B ω f e)

/-- Taking pointwise absolute values does not increase the discrete gradient norm power. -/
theorem gradLpNormPow_abs_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 0 ≤ p)
    (f : InternalNode B → ℝ) : gradLpNormPow G B ω p (fun u ↦ |f u|) ≤ gradLpNormPow G B ω p f :=
  Finset.sum_le_sum fun e _ ↦
    Real.rpow_le_rpow (edgeGradAbs_nonneg G B ω _ e) (edgeGradAbs_abs_le G B hω f e) hp

/-- Orientation invariance of `gradLpNormPow`: for any orientation `D` of `G` and symmetric `ω`,
`gradLpNormPow` equals `∑ e, |orientedIncidence G B ω D f e| ^ p`. -/
theorem gradLpNormPow_eq_orientedIncidence [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {D : Digraph V} (hD : D.IsOrientationOf G) [DecidableRel D.Adj] (p : ℝ)
    (f : InternalNode B → ℝ) :
    gradLpNormPow G B ω p f =
      ∑ e : {q : V × V // D.Adj q.1 q.2}, |orientedIncidence G B ω D f e| ^ p := by
  rw [gradLpNormPow_def]; symm
  refine Finset.sum_bij (fun (e : {q : V × V // D.Adj q.1 q.2}) _ ↦
      (⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr (hD.adj_of_adj e.2)⟩ : G.edgeSet))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro e₁ _ e₂ _ heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact absurd (h1 ▸ h2 ▸ e₂.2) (hD.isOriented.not_adj_symm e₁.2)
  · rintro ⟨s, hs⟩ _; induction s using Sym2.ind with | _ u v =>
      rcases hD.adj_or_adj_of_adj ((G.mem_edgeSet).mp hs) with huv | hvu
      · exact ⟨⟨(u, v), huv⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(v, u), hvu⟩, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
  · intro e _; rw [orientedIncidence_apply_of_isOrientationOf hD, fullIncidence_apply,
      edgeGradAbs_mk_of_symm G B hω f]

/-- Full-incidence representation of `gradLpNormPow`: one-half the sum of
`|fullIncidence ω (extendZero B f) e| ^ p` over directed edges of `G`. -/
theorem gradLpNormPow_eq_half_fullIncidence [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    (p : ℝ) (f : InternalNode B → ℝ) :
    gradLpNormPow G B ω p f =
      (1 / 2 : ℝ) * ∑ e : {q : V × V // G.Adj q.1 q.2},
        |fullIncidence ω (extendZero B f) e.1| ^ p := by
  classical
  let φ : G.Dart → G.edgeSet := fun d ↦ ⟨d.edge, G.mem_edgeSet.mpr d.edge_mem⟩
  let g : G.edgeSet → ℝ := fun e ↦ (edgeGradAbs G B ω f e) ^ p
  have hdart : (∑ d : G.Dart, g (φ d)) = ∑ e : G.edgeSet, (2 : ℝ) * g e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hcard : (Finset.univ.filter fun d : G.Dart ↦ φ d = e).card = 2 := by
      convert G.dart_edge_fiber_card e.1 e.2 using 2; ext d; simp [φ, Subtype.ext_iff]
    rw [Finset.sum_congr rfl (g := fun _ ↦ g e) fun d hd ↦
      congrArg g (Finset.mem_filter.mp hd).2, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_ofNat]
  have hbij : (∑ e : {q : V × V // G.Adj q.1 q.2}, |fullIncidence ω (extendZero B f) e.1| ^ p) =
      ∑ d : G.Dart, g (φ d) := by
    refine Finset.sum_bij (fun e _ ↦ (⟨e.1, e.2⟩ : G.Dart)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Dart.toProd h))
      (fun d _ ↦ ⟨⟨d.toProd, d.adj⟩, Finset.mem_univ _, rfl⟩) fun e _ ↦ ?_
    dsimp [g, φ]; exact (congrArg (· ^ p) (edgeGradAbs_mk_of_symm G B hω f _)).symm
  rw [hbij, hdart, ← Finset.mul_sum, gradLpNormPow_def]; ring

/-- Double-sum adjacency representation of `gradLpNormPow` for symmetric edge weights `ω`. -/
theorem gradLpNormPow_eq_half_sum_adj [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    (p : ℝ) (f : InternalNode B → ℝ) :
    gradLpNormPow G B ω p f = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.Adj u v then |ω u v * (extendZero B f u - extendZero B f v)| ^ p else 0 := by
  rw [gradLpNormPow_eq_half_fullIncidence G B hω p f]; congr 1
  rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective
    (fun e : {q : V × V // G.Adj q.1 q.2} ↦ |fullIncidence ω (extendZero B f) e.1| ^ p)
    (fun q ↦ if G.Adj q.1 q.2 then
      |ω q.1 q.2 * (extendZero B f q.1 - extendZero B f q.2)| ^ p else 0)
    (fun q hq ↦ by simp [show ¬ G.Adj q.1 q.2 from fun hadj ↦ hq ⟨⟨q, hadj⟩, rfl⟩])
    (fun e ↦ by simp only [e.2, ite_true, fullIncidence_apply]; rw [← neg_sub, mul_neg, abs_neg]),
    Fintype.sum_prod_type]

/-- The $p$-th power of the discrete $\ell^p$-norm on internal nodes: `∑ u, |f u|^p`. -/
noncomputable def nodeLpNormPow [Fintype V] (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) : ℝ := by
  classical exact ∑ u : InternalNode B, |f u| ^ p

lemma nodeLpNormPow_def [Fintype V] (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) :
    nodeLpNormPow B p f = by classical exact ∑ u : InternalNode B, |f u| ^ p := by rfl

lemma nodeLpNormPow_eq_sum [Fintype V] (B : Set V) [Fintype (InternalNode B)] (p : ℝ)
    (f : InternalNode B → ℝ) : nodeLpNormPow B p f = ∑ u : InternalNode B, |f u| ^ p := by
  rw [nodeLpNormPow_def]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

lemma nodeLpNormPow_nonneg [Fintype V] (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) :
    0 ≤ nodeLpNormPow B p f := by
  classical
  rw [nodeLpNormPow_eq_sum]
  exact Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (abs_nonneg (f u)) p

lemma nodeLpNormPow_zero [Fintype V] (B : Set V) {p : ℝ} (hp : p ≠ 0) :
    nodeLpNormPow B p 0 = 0 := by
  classical
  rw [nodeLpNormPow_eq_sum]; simp [Real.zero_rpow hp]

@[simp] lemma nodeLpNormPow_neg [Fintype V] (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) :
    nodeLpNormPow B p (-f) = nodeLpNormPow B p f := by
  classical
  simp only [nodeLpNormPow_eq_sum, Pi.neg_apply, abs_neg]

@[simp] lemma nodeLpNormPow_abs [Fintype V] (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) :
    nodeLpNormPow B p (fun u ↦ |f u|) = nodeLpNormPow B p f := by
  classical
  simp only [nodeLpNormPow_eq_sum, abs_abs]

lemma nodeLpNormPow_smul [Fintype V] (B : Set V) (p c : ℝ) (f : InternalNode B → ℝ) :
    nodeLpNormPow B p (c • f) = |c| ^ p * nodeLpNormPow B p f := by
  classical
  simp only [nodeLpNormPow_eq_sum, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Real.mul_rpow (abs_nonneg c) (abs_nonneg (f u))

lemma nodeLpNormPow_eq_zero_iff [Fintype V] {B : Set V} {p : ℝ} (hp : 0 < p)
    {f : InternalNode B → ℝ} : nodeLpNormPow B p f = 0 ↔ f = 0 := by
  classical
  rw [nodeLpNormPow_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Real.rpow_nonneg (abs_nonneg (f u)) p]
  refine ⟨fun h ↦ by ext u; simpa [hp.ne'] using h u (Finset.mem_univ u), fun h u _ ↦ ?_⟩
  rw [h, Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne']

lemma nodeLpNormPow_pos_iff [Fintype V] {B : Set V} {p : ℝ} (hp : 0 < p)
    {f : InternalNode B → ℝ} : 0 < nodeLpNormPow B p f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (nodeLpNormPow_nonneg B p f), ne_comm, ne_eq,
    nodeLpNormPow_eq_zero_iff hp]

/-- The $p$-Rayleigh quotient `ℛ_p(f) = ‖∇ f‖_p^p / ‖f‖_p^p` (`0` when `f = 0`). -/
noncomputable def pRayleigh [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) : ℝ :=
  gradLpNormPow G B ω p f / nodeLpNormPow B p f

lemma pRayleigh_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) :
    pRayleigh G B ω p f = gradLpNormPow G B ω p f / nodeLpNormPow B p f := by rfl

lemma pRayleigh_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) : 0 ≤ pRayleigh G B ω p f :=
  div_nonneg (gradLpNormPow_nonneg G B ω p f) (nodeLpNormPow_nonneg B p f)

@[simp] lemma pRayleigh_neg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f : InternalNode B → ℝ) :
    pRayleigh G B ω p (-f) = pRayleigh G B ω p f := by simp [pRayleigh_def]

lemma pRayleigh_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) {c : ℝ} (hc : c ≠ 0) (f : InternalNode B → ℝ) :
    pRayleigh G B ω p (c • f) = pRayleigh G B ω p f := by
  rw [pRayleigh_def, pRayleigh_def, gradLpNormPow_smul, nodeLpNormPow_smul,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne']

lemma pRayleigh_abs_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 0 ≤ p)
    (f : InternalNode B → ℝ) : pRayleigh G B ω p (fun u ↦ |f u|) ≤ pRayleigh G B ω p f := by
  rw [pRayleigh_def, pRayleigh_def, nodeLpNormPow_abs]
  exact div_le_div_of_nonneg_right (gradLpNormPow_abs_le G B hω hp f) (nodeLpNormPow_nonneg B p f)

end IncidenceAndNorms

/-! ### 3. Dirichlet Connectedness, Boundary Connectivity, and Kernel Rigidity -/

section Connectedness
variable {V : Type*}

/-- A graph `G` with Dirichlet boundary `B : Set V` is Dirichlet-connected (`Main.tex:301-303`) if
`G.induce Bᶜ` is connected. -/
def IsDirichletConnected (G : SimpleGraph V) (B : Set V) : Prop := (G.induce Bᶜ).Connected

lemma isDirichletConnected_def (G : SimpleGraph V) (B : Set V) :
    IsDirichletConnected G B = (G.induce Bᶜ).Connected := by rfl

@[simp, grind =] lemma isDirichletConnected_iff (G : SimpleGraph V) (B : Set V) :
    IsDirichletConnected G B ↔ (G.induce Bᶜ).Connected := by rfl

lemma IsDirichletConnected.nonempty {G : SimpleGraph V} {B : Set V}
    (h : IsDirichletConnected G B) : Nonempty (InternalNode B) := SimpleGraph.Connected.nonempty h

lemma IsDirichletConnected.reachable {G : SimpleGraph V} {B : Set V}
    (h : IsDirichletConnected G B) (u v : InternalNode B) : (G.induce Bᶜ).Reachable u v :=
  h.preconnected u v

/-- Predicate asserting that `G` has an edge joining an internal node `u ∉ B` to `b ∈ B`. -/
def HasBoundaryEdge (G : SimpleGraph V) (B : Set V) : Prop := ∃ u ∉ B, ∃ b ∈ B, G.Adj u b

lemma hasBoundaryEdge_def (G : SimpleGraph V) (B : Set V) :
    HasBoundaryEdge G B = ∃ u ∉ B, ∃ b ∈ B, G.Adj u b := by rfl

@[simp, grind =] lemma hasBoundaryEdge_iff (G : SimpleGraph V) (B : Set V) :
    HasBoundaryEdge G B ↔ ∃ u ∉ B, ∃ b ∈ B, G.Adj u b := by rfl

/-- Any connected graph `G` with nonempty boundary `B` and nonempty internal node set has an edge
joining an internal node to `B`. -/
theorem hasBoundaryEdge_of_connected {G : SimpleGraph V} {B : Set V} (hG : G.Connected)
    (hconn : IsDirichletConnected G B) (hB : B.Nonempty) : HasBoundaryEdge G B := by
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨w⟩ := hG.preconnected u₀.1 b₀
  have hwalk : ∀ {x z : V}, G.Walk x z → x ∉ B → z ∈ B → HasBoundaryEdge G B := fun w' ↦ by
    induction w' with
    | @nil x => intro hx hxb; exact absurd hxb hx
    | @cons x y z hadj rest ih =>
      intro hx hz
      by_cases hy : y ∈ B
      · exact ⟨x, hx, y, hy, hadj⟩
      · exact ih hy hz
  exact hwalk w u₀.2 hb₀

/-- Kernel rigidity (`ker(∇) = ⊥`, `Main.tex:271`): under `IsDirichletConnected`,
`IsPosEdgeWeight`, `HasBoundaryEdge`, and `0 < p`, `gradLpNormPow G B ω p f = 0 ↔ f = 0`. -/
theorem gradLpNormPow_eq_zero_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Set V} {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) (hbd : HasBoundaryEdge G B) {p : ℝ} (hp : 0 < p)
    {f : InternalNode B → ℝ} : gradLpNormPow G B ω p f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ gradLpNormPow_zero G B ω hp.ne'⟩
  rw [gradLpNormPow_def, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
    Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f e) p] at h0
  have hedge_eq : ∀ {x y : V}, G.Adj x y → extendZero B f x = extendZero B f y :=
    fun {x y} hadj ↦ by
      have hmem := h0 ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ (Finset.mem_univ _)
      rw [Real.rpow_eq_zero (edgeGradAbs_nonneg G B ω f _) hp.ne',
        edgeGradAbs_mk_of_pos G B hω f hadj, mul_eq_zero, abs_eq_zero] at hmem
      exact sub_eq_zero.mp (hmem.resolve_left (hω.pos hadj).ne')
  obtain ⟨u₀, hu₀, b₀, hb₀, hadj0⟩ := hbd
  have hu0_zero : f ⟨u₀, hu₀⟩ = 0 := by
    rw [← extendZero_apply_notMem f hu₀, hedge_eq hadj0, extendZero_apply_mem f hb₀]
  ext u; obtain ⟨w⟩ := hconn.reachable ⟨u₀, hu₀⟩ u
  have hwalk : ∀ {a b : InternalNode B}, (G.induce Bᶜ).Walk a b → f a = f b := fun w' ↦ by
    induction w' with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      have hadjG : G.Adj x.1 y.1 := hadj
      rw [← extendZero_apply_coe f x, hedge_eq hadjG, extendZero_apply_coe, ih]
  rw [← hwalk w, hu0_zero, Pi.zero_apply]

/-- Sharpness witness on `Fin 3`: `B.Nonempty ∧ IsDirichletConnected G B` without
`HasBoundaryEdge G B` admits nonzero `f` with `gradLpNormPow G B ω p f = 0`. -/
theorem exists_fin_three_isDirichletConnected_nonempty_gradLpNormPow_eq_zero :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (B : Set (Fin 3))
      (ω : Fin 3 → Fin 3 → ℝ) (f : InternalNode B → ℝ),
      B.Nonempty ∧ IsDirichletConnected G B ∧ ¬ HasBoundaryEdge G B ∧
        G.IsPosEdgeWeight ω ∧ f ≠ 0 ∧ ∀ p : ℝ, 0 < p → gradLpNormPow G B ω p f = 0 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))
  let B : Set (Fin 3) := {0}; let ω : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let f : InternalNode B → ℝ := fun _ ↦ 1
  have hconn : IsDirichletConnected G B := by
    refine Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨⟨1, by simp [B]⟩⟩) fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    have ha' : a = 1 ∨ a = 2 := by fin_cases a <;> simp_all [B]
    have hb' : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all [B]
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    · exact Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    · exact Reachable.refl _
  have hnobd : ¬ HasBoundaryEdge G B := by
    rintro ⟨_, _, b, hb, hadj⟩; have hb0 : b = 0 := hb; subst hb0
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const one_pos
  have hf_ne : f ≠ 0 := fun h ↦ by have h1 := congrFun h ⟨1, by simp [B]⟩; norm_num [f] at h1
  refine ⟨G, instDec, B, ω, f, ⟨0, rfl⟩, hconn, hnobd, hω, hf_ne, fun p hp ↦ ?_⟩
  rw [gradLpNormPow_def]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := (G.mem_edgeSet).mp hs; rw [edgeGradAbs_mk_of_pos G B hω f hadj]
    have huB : u ∉ B := by rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [B]
    have hvB : v ∉ B := by rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [B]
    simp [extendZero_apply_notMem _ huB, extendZero_apply_notMem _ hvB, f, Real.zero_rpow hp.ne']

end Connectedness

/-! ### 4. Edge/Node Measures, Weighted Quadratic Seminorms, and Mass Functionals -/

section WeightedSeminormsAndMasses
variable {V : Type*}

/-- Nonnegative edge measure predicate `μ ∈ ℳ⁺(E)` (`Main.tex:362`): `0 ≤ μ e` for all edges `e`. -/
def IsNonnegEdgeMeasure (G : SimpleGraph V) (μ : G.edgeSet → ℝ) : Prop :=
  ∀ e : G.edgeSet, 0 ≤ μ e

lemma isNonnegEdgeMeasure_def (G : SimpleGraph V) (μ : G.edgeSet → ℝ) :
    IsNonnegEdgeMeasure G μ = ∀ e : G.edgeSet, 0 ≤ μ e := by rfl

@[simp, grind =] lemma isNonnegEdgeMeasure_iff (G : SimpleGraph V) (μ : G.edgeSet → ℝ) :
    IsNonnegEdgeMeasure G μ ↔ ∀ e : G.edgeSet, 0 ≤ μ e := by rfl

/-- Strictly positive edge measure predicate `μ ∈ Int(ℳ⁺(E))`: `0 < μ e` for all edges `e`. -/
def IsPosEdgeMeasure (G : SimpleGraph V) (μ : G.edgeSet → ℝ) : Prop :=
  ∀ e : G.edgeSet, 0 < μ e

lemma isPosEdgeMeasure_def (G : SimpleGraph V) (μ : G.edgeSet → ℝ) :
    IsPosEdgeMeasure G μ = ∀ e : G.edgeSet, 0 < μ e := by rfl

@[simp, grind =] lemma isPosEdgeMeasure_iff (G : SimpleGraph V) (μ : G.edgeSet → ℝ) :
    IsPosEdgeMeasure G μ ↔ ∀ e : G.edgeSet, 0 < μ e := by rfl

lemma IsPosEdgeMeasure.isNonnegEdgeMeasure {G : SimpleGraph V} {μ : G.edgeSet → ℝ}
    (hμ : IsPosEdgeMeasure G μ) : IsNonnegEdgeMeasure G μ := fun e ↦ (hμ e).le

/-- Nonnegative internal-node measure predicate `ν ∈ ℳ⁺(V \ B)` (`Main.tex:362`). -/
def IsNonnegNodeWeight (B : Set V) (ν : InternalNode B → ℝ) : Prop :=
  ∀ u : InternalNode B, 0 ≤ ν u

lemma isNonnegNodeWeight_def (B : Set V) (ν : InternalNode B → ℝ) :
    IsNonnegNodeWeight B ν = ∀ u : InternalNode B, 0 ≤ ν u := by rfl

@[simp, grind =] lemma isNonnegNodeWeight_iff (B : Set V) (ν : InternalNode B → ℝ) :
    IsNonnegNodeWeight B ν ↔ ∀ u : InternalNode B, 0 ≤ ν u := by rfl

/-- Strictly positive internal-node measure predicate `ν ∈ Int(ℳ⁺(V \ B))` (`Main.tex:1280`). -/
def IsPosNodeWeight (B : Set V) (ν : InternalNode B → ℝ) : Prop :=
  ∀ u : InternalNode B, 0 < ν u

lemma isPosNodeWeight_def (B : Set V) (ν : InternalNode B → ℝ) :
    IsPosNodeWeight B ν = ∀ u : InternalNode B, 0 < ν u := by rfl

@[simp, grind =] lemma isPosNodeWeight_iff (B : Set V) (ν : InternalNode B → ℝ) :
    IsPosNodeWeight B ν ↔ ∀ u : InternalNode B, 0 < ν u := by rfl

lemma IsPosNodeWeight.isNonnegNodeWeight {B : Set V} {ν : InternalNode B → ℝ}
    (hν : IsPosNodeWeight B ν) : IsNonnegNodeWeight B ν := fun u ↦ (hν u).le

/-- Weighted squared discrete gradient seminorm `‖∇ f‖_{2,μ}^2 = ∑ e, μ e * (edgeGradAbs e)^2`
(`Main.tex:387`). -/
noncomputable def weightedGradNormSq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) : ℝ :=
  ∑ e : G.edgeSet, μ e * (edgeGradAbs G B ω f e) ^ 2

lemma weightedGradNormSq_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) :
    weightedGradNormSq G B ω μ f = ∑ e : G.edgeSet, μ e * (edgeGradAbs G B ω f e) ^ 2 := by rfl

lemma weightedGradNormSq_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (f : InternalNode B → ℝ) : 0 ≤ weightedGradNormSq G B ω μ f :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (hμ e) (sq_nonneg _)

@[simp] lemma weightedGradNormSq_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) : weightedGradNormSq G B ω μ 0 = 0 := by
  simp [weightedGradNormSq_def]

@[simp] lemma weightedGradNormSq_neg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) :
    weightedGradNormSq G B ω μ (-f) = weightedGradNormSq G B ω μ f := by
  simp [weightedGradNormSq_def]

lemma weightedGradNormSq_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (c : ℝ) (f : InternalNode B → ℝ) :
    weightedGradNormSq G B ω μ (c • f) = c ^ 2 * weightedGradNormSq G B ω μ f := by
  simp only [weightedGradNormSq_def, edgeGradAbs_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_pow, sq_abs]; ring

/-- Weighted squared node seminorm `‖f‖_{2,ν}^2 = ∑ u, ν u * (f u)^2` (`Main.tex:387`). -/
noncomputable def weightedNodeNormSq [Fintype V] (B : Set V) (ν f : InternalNode B → ℝ) : ℝ := by
  classical exact ∑ u : InternalNode B, ν u * (f u) ^ 2

lemma weightedNodeNormSq_def [Fintype V] (B : Set V) (ν f : InternalNode B → ℝ) :
    weightedNodeNormSq B ν f = by classical exact ∑ u : InternalNode B, ν u * (f u) ^ 2 := by rfl

lemma weightedNodeNormSq_eq_sum [Fintype V] (B : Set V) [Fintype (InternalNode B)]
    (ν f : InternalNode B → ℝ) : weightedNodeNormSq B ν f = ∑ u : InternalNode B, ν u * (f u) ^ 2 :=
  by rw [weightedNodeNormSq_def]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

lemma weightedNodeNormSq_nonneg [Fintype V] {B : Set V} {ν : InternalNode B → ℝ}
    (hν : IsNonnegNodeWeight B ν) (f : InternalNode B → ℝ) : 0 ≤ weightedNodeNormSq B ν f := by
  classical
  rw [weightedNodeNormSq_eq_sum]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hν u) (sq_nonneg _)

@[simp] lemma weightedNodeNormSq_zero [Fintype V] (B : Set V) (ν : InternalNode B → ℝ) :
    weightedNodeNormSq B ν 0 = 0 := by classical simp [weightedNodeNormSq_eq_sum]

@[simp] lemma weightedNodeNormSq_neg [Fintype V] (B : Set V) (ν f : InternalNode B → ℝ) :
    weightedNodeNormSq B ν (-f) = weightedNodeNormSq B ν f := by
  classical simp [weightedNodeNormSq_eq_sum]

@[simp] lemma weightedNodeNormSq_abs [Fintype V] (B : Set V) (ν f : InternalNode B → ℝ) :
    weightedNodeNormSq B ν (fun u ↦ |f u|) = weightedNodeNormSq B ν f := by
  classical simp [weightedNodeNormSq_eq_sum, sq_abs]

lemma weightedNodeNormSq_smul [Fintype V] (B : Set V) (ν : InternalNode B → ℝ) (c : ℝ)
    (f : InternalNode B → ℝ) :
    weightedNodeNormSq B ν (c • f) = c ^ 2 * weightedNodeNormSq B ν f := by
  classical
  simp only [weightedNodeNormSq_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Edge mass functional `M_{E,p}(μ) = ((p - 2) / p) * ∑ e, |μ e| ^ (p / (p - 2))` (`Main.tex:616`,
agreeing with `μ e ^ (p / (p - 2))` for `μ ∈ ℳ⁺(E)`). -/
noncomputable def edgeMass [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (μ : G.edgeSet → ℝ) : ℝ :=
  ((p - 2) / p) * ∑ e : G.edgeSet, |μ e| ^ (p / (p - 2))

lemma edgeMass_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (μ : G.edgeSet → ℝ) :
    edgeMass G p μ = ((p - 2) / p) * ∑ e : G.edgeSet, |μ e| ^ (p / (p - 2)) := by rfl

/-- Node mass functional `M_{V,p}(ν) = ((p - 2) / p) * ∑ u, |ν u| ^ (p / (p - 2))` (`Main.tex:616`,
agreeing with `ν u ^ (p / (p - 2))` for `ν ∈ ℳ⁺(V \ B)`). -/
noncomputable def nodeMass [Fintype V] (B : Set V) (p : ℝ) (ν : InternalNode B → ℝ) : ℝ := by
  classical exact ((p - 2) / p) * ∑ u : InternalNode B, |ν u| ^ (p / (p - 2))

lemma nodeMass_def [Fintype V] (B : Set V) (p : ℝ) (ν : InternalNode B → ℝ) :
    nodeMass B p ν =
      by classical exact ((p - 2) / p) * ∑ u : InternalNode B, |ν u| ^ (p / (p - 2)) := by rfl

lemma nodeMass_eq_sum [Fintype V] (B : Set V) [Fintype (InternalNode B)] (p : ℝ)
    (ν : InternalNode B → ℝ) :
    nodeMass B p ν = ((p - 2) / p) * ∑ u : InternalNode B, |ν u| ^ (p / (p - 2)) := by
  rw [nodeMass_def]; congr 1; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end WeightedSeminormsAndMasses

end Papers.arxiv_2405_07056

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import PaperLib.Combinatorics.RibbonGraph.Hypermap
public import Mathlib.Data.ZMod.Basic

import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Real Dessins d'Enfant and the Cycle Rule

This module formalizes combinatorial real dessins d'enfant on finite planar ribbon graphs
(`TauCeti.RibbonGraph`), vertex degree parity, the cycle rule (`p → q → r → p`), global half-valency
balance across `p`/`q`/`r` vertices, real vertex chains along `ℝP¹`, simple dessins with respect to
a real open interval, and dessin isomorphisms (`arXiv:2409.01651v1`, Section 3), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2409_01651.DessinLabel`: the three target vertex labels `p` (`0`), `q` (`∞`),
  and `r` (`1`).
* `Papers.arxiv_2409_01651.CombinatorialDessin`: conjugation-symmetric real dessins d'enfant on
  a finite planar `TauCeti.RibbonGraph`, with `even_vertexDegree`, `cycle_rule`,
  `sum_half_vertexDegree_p_eq_q`, and `sum_half_vertexDegree_q_eq_r`.
* `Papers.arxiv_2409_01651.CombinatorialDessin.IsSpecial`,
  `Papers.arxiv_2409_01651.CombinatorialDessin.IsRealVertex`,
  `Papers.arxiv_2409_01651.CombinatorialDessin.IsNode`,
  `Papers.arxiv_2409_01651.CombinatorialDessin.AreNeighbors`: special, real, node, and neighbor
  predicates.
* `Papers.arxiv_2409_01651.CombinatorialDessin.RealInterval`,
  `Papers.arxiv_2409_01651.CombinatorialDessin.IsSimpleDessin`,
  `Papers.arxiv_2409_01651.CombinatorialDessin.IsSimpleWrt`: real open-interval vertex chains and
  simple dessins.
* `Papers.arxiv_2409_01651.CombinatorialDessin.DessinIso`: structure-preserving isomorphisms of
  combinatorial real dessins.

## Formalization Notes

* For general coprime real polynomials $A, B \in \mathbb{R}[X]$, the topological preimage
  $\varphi^{-1}(\mathbb{RP}^1) \subseteq \mathbb{CP}^1$ need not be connected when $\varphi$ has
  non-real critical values; `CombinatorialDessin` models a connected planar ribbon graph (such
  as the connected component containing $\mathbb{RP}^1$ after removing slit edges), for which every
  complement component is an open disk and obeys the cycle rule. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

universe u v

/-! ### 1. Target Labels and `ZMod 3` Edge-Type Calculus -/

/-- The three distinguished vertex labels `p` (`0`), `q` (`∞`), and `r` (`1`) of a real dessin. -/
inductive DessinLabel : Type
  | p
  | q
  | r
  deriving DecidableEq, Repr

instance instFintypeDessinLabel : Fintype DessinLabel where
  elems := {.p, .q, .r}
  complete x := by cases x <;> simp

namespace DessinLabel

/-- Cyclic residue `0, 1, 2 : ZMod 3` corresponding to `p, q, r` along `p → q → r → p`. -/
@[expose] def toZMod3 : DessinLabel → ZMod 3
  | .p => 0
  | .q => 1
  | .r => 2

@[simp] theorem toZMod3_p : toZMod3 .p = 0 := rfl
@[simp] theorem toZMod3_q : toZMod3 .q = 1 := rfl
@[simp] theorem toZMod3_r : toZMod3 .r = 2 := rfl

theorem toZMod3_injective : Function.Injective toZMod3 := by
  intro a b h; cases a <;> cases b <;> revert h <;> decide

/-- Expected `ZMod 3` segment type (`0` for `p → q`, `1` for `q → r`, `2` for `r → p`) of a dart
incident to a vertex labeled `L` with orientation flag `isFwd`. -/
@[expose] def outEdgeType (L : DessinLabel) (isFwd : Bool) : ZMod 3 :=
  if isFwd then L.toZMod3 else L.toZMod3 - 1

@[simp] theorem outEdgeType_p_true : outEdgeType .p true = 0 := rfl
@[simp] theorem outEdgeType_p_false : outEdgeType .p false = 2 := by decide
@[simp] theorem outEdgeType_q_true : outEdgeType .q true = 1 := rfl
@[simp] theorem outEdgeType_q_false : outEdgeType .q false = 0 := by decide
@[simp] theorem outEdgeType_r_true : outEdgeType .r true = 2 := rfl
@[simp] theorem outEdgeType_r_false : outEdgeType .r false = 1 := by decide

theorem outEdgeType_true (L : DessinLabel) : L.outEdgeType true = L.toZMod3 := rfl
theorem outEdgeType_false (L : DessinLabel) : L.outEdgeType false = L.toZMod3 - 1 := rfl

end DessinLabel

/-! ### 2. Combinatorial Real Dessins d'Enfant and the Cycle Rule -/

/-- A combinatorial real dessin d'enfant on a finite planar ribbon graph `G`, equipped with an
orientation-reversing complex conjugation involution `conjD`, upper-hemisphere face indicator
`inUpper`, single real circle (`ℝP¹`), face-consistent pullback orientation `isFwd`, optional
`p`/`q`/`r` vertex labeling `label`, and compatible `ZMod 3` segment types `edgeType`. -/
structure CombinatorialDessin : Type (u + 1) where
  /-- Underlying finite planar ribbon graph. -/
  G : RibbonGraph.{u}
  /-- Connectedness and genus zero (`χ = 2`). -/
  isPlanar : G.IsPlanar
  /-- Dart involution induced by complex conjugation. -/
  conjD : Perm G.D
  /-- Complex conjugation on darts is involutive. -/
  conjD_involutive : Function.Involutive conjD
  /-- Complex conjugation commutes with edge reversal. -/
  conjD_edgeRev : ∀ d : G.D, conjD (G.edgeRev d) = G.edgeRev (conjD d)
  /-- Complex conjugation inverts the cyclic vertex rotation. -/
  conjD_rot : ∀ d : G.D, conjD (G.rot d) = G.rot⁻¹ (conjD d)
  /-- Whether the face to the left of `d` (`G.faceOf d`) lies in the upper source hemisphere. -/
  inUpper : G.D → Bool
  /-- `inUpper` is constant around every face boundary. -/
  inUpper_facePerm : ∀ d : G.D, inUpper (G.facePerm d) = inUpper d
  /-- Complex conjugation exchanges upper and lower faces. -/
  inUpper_edgeRev_conjD : ∀ d : G.D, inUpper (G.edgeRev (conjD d)) = !inUpper d
  /-- Real darts (`conjD`-fixed) are precisely those separating opposite hemispheres. -/
  real_dart_iff : ∀ d : G.D, conjD d = d ↔ inUpper (G.edgeRev d) ≠ inUpper d
  /-- Nonemptiness of the real locus `ℝP¹`. -/
  realEast_nonempty : ∃ d : G.D, conjD d = d ∧ inUpper d = true
  /-- Single real circle condition: any two eastward real darts are connected along `ℝP¹`. -/
  realCircle : ∀ d₁ d₂ : G.D, conjD d₁ = d₁ → inUpper d₁ = true →
    conjD d₂ = d₂ → inUpper d₂ = true →
    Relation.ReflTransGen (fun a b : G.D ↦
      conjD a = a ∧ inUpper a = true ∧ conjD b = b ∧ inUpper b = true ∧
      G.vertexOf (G.edgeRev a) = G.vertexOf b) d₁ d₂
  /-- Pullback edge orientation induced by `0 → ∞ → 1 → 0`. -/
  isFwd : G.D → Bool
  /-- `isFwd` is an edge orientation that is constant along every face boundary. -/
  faceConsistent_isFwd : G.IsFaceConsistent isFwd
  /-- Complex conjugation preserves edge orientation. -/
  conjD_isFwd : ∀ d : G.D, isFwd (conjD d) = isFwd d
  /-- Optional vertex label in `{p, q, r}`. -/
  label : G.Vertex → Option DessinLabel
  /-- Complex conjugation preserves vertex labels. -/
  conjD_label : ∀ d : G.D, label (G.vertexOf (conjD d)) = label (G.vertexOf d)
  /-- Segment type in `ZMod 3` (`0` for `p → q`, `1` for `q → r`, `2` for `r → p`). -/
  edgeType : G.D → ZMod 3
  /-- Both darts of an unoriented edge have the same segment type. -/
  edgeType_edgeRev : ∀ d : G.D, edgeType (G.edgeRev d) = edgeType d
  /-- Conjugate darts have the same segment type. -/
  edgeType_conjD : ∀ d : G.D, edgeType (conjD d) = edgeType d
  /-- Outgoing dart segment types at labeled vertices follow `DessinLabel.outEdgeType`. -/
  edgeType_label : ∀ (d : G.D) (L : DessinLabel),
    label (G.vertexOf d) = some L → edgeType d = L.outEdgeType (isFwd d)
  /-- Outgoing dart segment types are constant around unlabeled vertices. -/
  edgeType_unlabeled : ∀ d : G.D, label (G.vertexOf d) = none → edgeType (G.rot d) = edgeType d
  /-- Every face boundary visits at least one labeled vertex. -/
  face_has_labeled : ∀ f : G.Face, ∃ d : G.D, G.faceOf d = f ∧ label (G.vertexOf d) ≠ none

theorem eq_of_sameCycle {α β : Type*} {σ : Perm α} {f : α → β}
    (hf : ∀ x, f (σ x) = f x) {a b : α} (h : σ.SameCycle a b) : f a = f b := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hf]; exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
    have hs := hf (σ⁻¹ ((σ ^ (-k : ℤ)) a))
    rw [Perm.inv_def, σ.apply_symm_apply] at hs
    exact ih.trans hs

theorem semiconj_zpow {α β : Type*} {σ : Perm α} {τ : Perm β} {g : α → β}
    (hg : ∀ x, g (σ x) = τ (g x)) (m : ℤ) (x : α) :
    g ((σ ^ m) x) = (τ ^ m) (g x) := by
  have hginv (y : α) : g (σ⁻¹ y) = τ⁻¹ (g y) := by
    apply τ.injective
    have h := hg (σ⁻¹ y)
    rw [Perm.inv_def, σ.apply_symm_apply] at h
    simpa [Perm.inv_def] using h.symm
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hg, ih, zpow_add, zpow_one,
      Perm.mul_apply]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, hginv,
      ih, zpow_add, zpow_neg_one, Perm.mul_apply]

namespace CombinatorialDessin

variable (Γ : CombinatorialDessin.{u})

@[simp] theorem conjD_apply_apply (d : Γ.G.D) : Γ.conjD (Γ.conjD d) = d :=
  Γ.conjD_involutive d

theorem conjD_rot_inv (d : Γ.G.D) : Γ.conjD (Γ.G.rot⁻¹ d) = Γ.G.rot (Γ.conjD d) := by
  apply Γ.conjD.injective
  rw [Γ.conjD_apply_apply, Γ.conjD_rot, Γ.conjD_apply_apply]

private theorem conjD_rot_pow (d : Γ.G.D) (n : ℕ) :
    Γ.conjD ((Γ.G.rot ^ n) d) = (Γ.G.rot⁻¹ ^ n) (Γ.conjD d) := by
  simpa only [← zpow_natCast] using semiconj_zpow Γ.conjD_rot n d

theorem conjD_rot_zpow (d : Γ.G.D) (m : ℤ) :
    Γ.conjD ((Γ.G.rot ^ m) d) = (Γ.G.rot ^ (-m)) (Γ.conjD d) := by
  rw [zpow_neg, ← inv_zpow]
  exact semiconj_zpow Γ.conjD_rot m d

theorem isEdgeOrientation_isFwd : Γ.G.IsEdgeOrientation Γ.isFwd :=
  Γ.faceConsistent_isFwd.1

theorem isFwd_edgeRev (d : Γ.G.D) : Γ.isFwd (Γ.G.edgeRev d) = !Γ.isFwd d :=
  Γ.faceConsistent_isFwd.1 d

theorem isFwd_facePerm (d : Γ.G.D) : Γ.isFwd (Γ.G.facePerm d) = Γ.isFwd d :=
  Γ.faceConsistent_isFwd.2 d

theorem isFwd_rot (d : Γ.G.D) : Γ.isFwd (Γ.G.rot d) = !Γ.isFwd d :=
  Γ.faceConsistent_isFwd.rot_eq d

/-- Every vertex of a combinatorial dessin has even valency. -/
theorem even_vertexDegree (v : Γ.G.Vertex) : Even (Γ.G.vertexDegree v) :=
  (Γ.G.isFaceBipartite_iff_exists_isFaceConsistent.mpr ⟨Γ.isFwd, Γ.faceConsistent_isFwd⟩
    ).even_vertexDegree v

private theorem vertexOf_facePerm_eq_edgeRev (d : Γ.G.D) :
    Γ.G.vertexOf (Γ.G.facePerm d) = Γ.G.vertexOf (Γ.G.edgeRev d) := by
  rw [Γ.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  simpa using (Γ.G.vertexOf_rot (Γ.G.rot⁻¹ (Γ.G.edgeRev d))).symm

/-- Stepping along `G.facePerm` updates `edgeType` according to the label of the corner vertex
`G.vertexOf (G.edgeRev d)`. -/
theorem edgeType_step (d : Γ.G.D) (hfwd : Γ.isFwd d = true) :
    match Γ.label (Γ.G.vertexOf (Γ.G.edgeRev d)) with
    | none => Γ.edgeType (Γ.G.facePerm d) = Γ.edgeType d
    | some .p => Γ.edgeType d = 2 ∧ Γ.edgeType (Γ.G.facePerm d) = 0
    | some .q => Γ.edgeType d = 0 ∧ Γ.edgeType (Γ.G.facePerm d) = 1
    | some .r => Γ.edgeType d = 1 ∧ Γ.edgeType (Γ.G.facePerm d) = 2 := by
  have hv := Γ.vertexOf_facePerm_eq_edgeRev d
  have hrev_fwd : Γ.isFwd (Γ.G.edgeRev d) = false := by rw [Γ.isFwd_edgeRev, hfwd]; rfl
  have hfp_fwd : Γ.isFwd (Γ.G.facePerm d) = true := by rw [Γ.isFwd_facePerm, hfwd]
  cases hL : Γ.label (Γ.G.vertexOf (Γ.G.edgeRev d)) with
  | none =>
    have hrot : Γ.G.rot (Γ.G.facePerm d) = Γ.G.edgeRev d := by
      rw [Γ.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
        Γ.G.rot.apply_symm_apply]
    have hunl := Γ.edgeType_unlabeled (Γ.G.facePerm d) ((congrArg Γ.label hv).trans hL)
    rwa [hrot, Γ.edgeType_edgeRev, eq_comm] at hunl
  | some L =>
    have h1 := Γ.edgeType_label (Γ.G.edgeRev d) L hL
    have h2 := Γ.edgeType_label (Γ.G.facePerm d) L ((congrArg Γ.label hv).trans hL)
    rw [Γ.edgeType_edgeRev, hrev_fwd] at h1; rw [hfp_fwd] at h2
    cases L <;> exact ⟨h1, h2⟩

theorem edgeType_step_false (d : Γ.G.D) (hfwd : Γ.isFwd d = false) :
    match Γ.label (Γ.G.vertexOf (Γ.G.edgeRev d)) with
    | none => Γ.edgeType (Γ.G.facePerm d) = Γ.edgeType d
    | some .p => Γ.edgeType d = 0 ∧ Γ.edgeType (Γ.G.facePerm d) = 2
    | some .q => Γ.edgeType d = 1 ∧ Γ.edgeType (Γ.G.facePerm d) = 0
    | some .r => Γ.edgeType d = 2 ∧ Γ.edgeType (Γ.G.facePerm d) = 1 := by
  have hv := Γ.vertexOf_facePerm_eq_edgeRev d
  have hrev_fwd : Γ.isFwd (Γ.G.edgeRev d) = true := by rw [Γ.isFwd_edgeRev, hfwd]; rfl
  have hfp_fwd : Γ.isFwd (Γ.G.facePerm d) = false := by rw [Γ.isFwd_facePerm, hfwd]
  cases hL : Γ.label (Γ.G.vertexOf (Γ.G.edgeRev d)) with
  | none =>
    have hrot : Γ.G.rot (Γ.G.facePerm d) = Γ.G.edgeRev d := by
      rw [Γ.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
        Γ.G.rot.apply_symm_apply]
    have hunl := Γ.edgeType_unlabeled (Γ.G.facePerm d) ((congrArg Γ.label hv).trans hL)
    rwa [hrot, Γ.edgeType_edgeRev, eq_comm] at hunl
  | some L =>
    have h1 := Γ.edgeType_label (Γ.G.edgeRev d) L hL
    have h2 := Γ.edgeType_label (Γ.G.facePerm d) L ((congrArg Γ.label hv).trans hL)
    rw [Γ.edgeType_edgeRev, hrev_fwd] at h1; rw [hfp_fwd] at h2
    cases L <;> exact ⟨h1, h2⟩

/-- Number of corners of face `f` at vertices labeled `L`. -/
@[expose] def cornerCount (f : Γ.G.Face) (L : DessinLabel) : ℕ :=
  (univ.filter fun d : Γ.G.D ↦ Γ.G.faceOf d = f ∧ Γ.label (Γ.G.vertexOf d) = some L).card

theorem cornerCount_def (f : Γ.G.Face) (L : DessinLabel) :
    Γ.cornerCount f L =
      (univ.filter fun d : Γ.G.D ↦ Γ.G.faceOf d = f ∧ Γ.label (Γ.G.vertexOf d) = some L).card :=
  rfl

/-- **Cycle rule for combinatorial dessins.** Every face `f` has equal, nonzero counts of `p`,
`q`, and `r` corners. -/
theorem cycle_rule (f : Γ.G.Face) :
    0 < Γ.cornerCount f .p ∧
      Γ.cornerCount f .p = Γ.cornerCount f .q ∧
      Γ.cornerCount f .q = Γ.cornerCount f .r := by
  let S := univ.filter fun d : Γ.G.D ↦ Γ.G.faceOf d = f
  obtain ⟨d₀, hd₀f, hd₀l⟩ := Γ.face_has_labeled f
  have hconst : ∀ d ∈ S, Γ.isFwd d = Γ.isFwd d₀ := fun d hd ↦
    eq_of_sameCycle Γ.isFwd_facePerm
      (Γ.G.faceOf_eq_faceOf_iff.mp ((mem_filter.mp hd).2.trans hd₀f.symm))
  have hfp_mem {d : Γ.G.D} (hd : d ∈ S) : Γ.G.facePerm d ∈ S :=
    mem_filter.mpr ⟨mem_univ _, (Γ.G.faceOf_facePerm d).trans (mem_filter.mp hd).2⟩
  have hfp_inv_mem {u : Γ.G.D} (hu : u ∈ S) : Γ.G.facePerm⁻¹ u ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := Γ.G.faceOf_facePerm (Γ.G.facePerm⁻¹ u)
    rw [Perm.inv_def, Γ.G.facePerm.apply_symm_apply] at h
    exact h.symm.trans (mem_filter.mp hu).2
  have hshift_card (L : DessinLabel) :
      (S.filter fun d ↦ Γ.label (Γ.G.vertexOf (Γ.G.facePerm d)) = some L).card =
        Γ.cornerCount f L := by
    rw [cornerCount_def]
    refine card_bij (fun d _ ↦ Γ.G.facePerm d)
      (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hfp_mem (mem_filter.mp hd).1)).2,
        (mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h ↦ Γ.G.facePerm.injective h) fun u hu ↦
        ⟨Γ.G.facePerm⁻¹ u, mem_filter.mpr ⟨hfp_inv_mem (mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hu).2.1⟩), by
          simpa [Perm.inv_def, Γ.G.facePerm.apply_symm_apply] using (mem_filter.mp hu).2.2⟩,
          by rw [Perm.inv_def, Γ.G.facePerm.apply_symm_apply]⟩
  let ind (t : ZMod 3) (d : Γ.G.D) : ℤ := if Γ.edgeType d = t then 1 else 0
  have hdiff (t : ZMod 3) (Lpos Lneg : DessinLabel)
      (hstep_val : ∀ d ∈ S, ind t (Γ.G.facePerm d) - ind t d =
        (if Γ.label (Γ.G.vertexOf (Γ.G.facePerm d)) = some Lpos then 1 else 0) -
        (if Γ.label (Γ.G.vertexOf (Γ.G.facePerm d)) = some Lneg then 1 else 0)) :
      Γ.cornerCount f Lpos = Γ.cornerCount f Lneg := by
    have h0 : ∑ d ∈ S, (ind t (Γ.G.facePerm d) - ind t d) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact sum_bij (fun d _ ↦ Γ.G.facePerm d) (fun _ hd ↦ hfp_mem hd)
        (fun _ _ _ _ h ↦ Γ.G.facePerm.injective h)
        (fun u hu ↦ ⟨Γ.G.facePerm⁻¹ u, hfp_inv_mem hu,
          by rw [Perm.inv_def, Γ.G.facePerm.apply_symm_apply]⟩) (fun _ _ ↦ rfl)
    rw [sum_congr rfl hstep_val, sum_sub_distrib] at h0
    simp only [sum_boole, hshift_card] at h0; omega
  have hpq_qr : Γ.cornerCount f .p = Γ.cornerCount f .q ∧
      Γ.cornerCount f .q = Γ.cornerCount f .r := by
    cases hfd₀ : Γ.isFwd d₀ with
    | true =>
      refine ⟨hdiff 0 .p .q fun d hd ↦ ?_, hdiff 1 .q .r fun d hd ↦ ?_⟩ <;>
      · have hs := Γ.edgeType_step d ((hconst d hd).trans hfd₀)
        rw [← Γ.vertexOf_facePerm_eq_edgeRev d] at hs
        cases hL : Γ.label (Γ.G.vertexOf (Γ.G.facePerm d)) with
        | none => rw [hL] at hs; simp [ind, hs]
        | some L => cases L <;> rw [hL] at hs <;> dsimp only [ind] <;> rw [hs.1, hs.2] <;> decide
    | false =>
      refine ⟨(hdiff 0 .q .p fun d hd ↦ ?_).symm, (hdiff 1 .r .q fun d hd ↦ ?_).symm⟩ <;>
      · have hs := Γ.edgeType_step_false d ((hconst d hd).trans hfd₀)
        rw [← Γ.vertexOf_facePerm_eq_edgeRev d] at hs
        cases hL : Γ.label (Γ.G.vertexOf (Γ.G.facePerm d)) with
        | none => rw [hL] at hs; simp [ind, hs]
        | some L => cases L <;> rw [hL] at hs <;> dsimp only [ind] <;> rw [hs.1, hs.2] <;> decide
  refine ⟨?_, hpq_qr.1, hpq_qr.2⟩
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hd₀l
  have hpos : 0 < Γ.cornerCount f L := card_pos.mpr ⟨d₀, mem_filter.mpr ⟨mem_univ _, hd₀f, hL⟩⟩
  cases L <;> omega

/-! ### 3. Real Vertices, Unique East/West Real Darts, and the Real Circle -/

/-- A vertex `v` is **special** if it is labeled by `p` or `q`. -/
@[expose] def IsSpecial (v : Γ.G.Vertex) : Prop :=
  Γ.label v = some .p ∨ Γ.label v = some .q

theorem IsSpecial_def (v : Γ.G.Vertex) :
    Γ.IsSpecial v ↔ Γ.label v = some .p ∨ Γ.label v = some .q := Iff.rfl

/-- A vertex `v` is **real** if it lies on `ℝP¹`, i.e. is incident to a `conjD`-fixed dart. -/
@[expose] def IsRealVertex (v : Γ.G.Vertex) : Prop :=
  ∃ d : Γ.G.D, Γ.conjD d = d ∧ Γ.G.vertexOf d = v

theorem IsRealVertex_def (v : Γ.G.Vertex) :
    Γ.IsRealVertex v ↔ ∃ d : Γ.G.D, Γ.conjD d = d ∧ Γ.G.vertexOf d = v := Iff.rfl

/-- A vertex `v` is a **node** if its valency is at least `3` (hence `≥ 4`, as degrees are even). -/
@[expose] def IsNode (v : Γ.G.Vertex) : Prop :=
  3 ≤ Γ.G.vertexDegree v

theorem IsNode_def (v : Γ.G.Vertex) : Γ.IsNode v ↔ 3 ≤ Γ.G.vertexDegree v := Iff.rfl

/-- Two nodes `a` and `b` are **neighbors** if they are joined by a non-real edge of `Γ`. -/
@[expose] def AreNeighbors (a b : Γ.G.Vertex) : Prop :=
  Γ.IsNode a ∧ Γ.IsNode b ∧
    ∃ d : Γ.G.D, Γ.conjD d ≠ d ∧ Γ.G.vertexOf d = a ∧ Γ.G.vertexOf (Γ.G.edgeRev d) = b

theorem AreNeighbors_def (a b : Γ.G.Vertex) :
    Γ.AreNeighbors a b ↔ Γ.IsNode a ∧ Γ.IsNode b ∧
      ∃ d : Γ.G.D, Γ.conjD d ≠ d ∧ Γ.G.vertexOf d = a ∧ Γ.G.vertexOf (Γ.G.edgeRev d) = b :=
  Iff.rfl

theorem AreNeighbors.symm {Γ : CombinatorialDessin.{u}} {a b : Γ.G.Vertex}
    (h : Γ.AreNeighbors a b) : Γ.AreNeighbors b a := by
  obtain ⟨ha, hb, d, hd, hda, hdb⟩ := h
  refine ⟨hb, ha, Γ.G.edgeRev d, fun hc ↦ hd ?_, hdb, by rw [Γ.G.edgeRev_apply_apply]; exact hda⟩
  rw [Γ.conjD_edgeRev] at hc; exact Γ.G.edgeRev.injective hc

theorem inUpper_edgeRev_rot (d : Γ.G.D) :
    Γ.inUpper (Γ.G.edgeRev (Γ.G.rot d)) = Γ.inUpper d := by
  have h := Γ.inUpper_facePerm (Γ.G.edgeRev (Γ.G.rot d))
  have hfp : Γ.G.facePerm (Γ.G.edgeRev (Γ.G.rot d)) = d := by
    rw [Γ.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Γ.G.edgeRev_apply_apply,
      Perm.inv_def, Γ.G.rot.symm_apply_apply]
  rw [hfp] at h; exact h.symm

private theorem inUpper_rot_eq_iff (d : Γ.G.D) :
    Γ.inUpper (Γ.G.rot d) = Γ.inUpper d ↔ Γ.conjD (Γ.G.rot d) ≠ Γ.G.rot d := by
  rw [ne_eq, Γ.real_dart_iff, not_not, Γ.inUpper_edgeRev_rot, eq_comm]

theorem inUpper_rot_eq_not_of_conjD_eq {d : Γ.G.D} (h : Γ.conjD (Γ.G.rot d) = Γ.G.rot d) :
    Γ.inUpper (Γ.G.rot d) = !Γ.inUpper d := by
  have hne : Γ.inUpper (Γ.G.rot d) ≠ Γ.inUpper d := fun heq ↦ (Γ.inUpper_rot_eq_iff d).mp heq h
  cases h1 : Γ.inUpper (Γ.G.rot d) <;> cases h2 : Γ.inUpper d <;> simp_all

private theorem conjD_fixed_in_rot_orbit {d₀ : Γ.G.D} (hd₀ : Γ.conjD d₀ = d₀)
    {j : ℕ} (hj : j < Γ.G.vertexDegree (Γ.G.vertexOf d₀)) :
    Γ.conjD ((Γ.G.rot ^ j) d₀) = (Γ.G.rot ^ j) d₀ ↔
      j = 0 ∨ 2 * j = Γ.G.vertexDegree (Γ.G.vertexOf d₀) := by
  let n := Γ.G.vertexDegree (Γ.G.vertexOf d₀)
  have hstep : Γ.conjD ((Γ.G.rot ^ j) d₀) = (Γ.G.rot ^ j) d₀ ↔
      Function.IsPeriodicPt Γ.G.rot (2 * j) d₀ := by
    rw [Γ.conjD_rot_pow, hd₀, inv_pow, Perm.inv_def, Equiv.symm_apply_eq, ← Perm.mul_apply,
      ← pow_add, ← two_mul, eq_comm, Perm.coe_pow]; rfl
  rw [hstep, Function.isPeriodicPt_iff_minimalPeriod_dvd,
    ← Γ.G.vertexDegree_vertexOf_eq_minimalPeriod d₀]
  change n ∣ 2 * j ↔ j = 0 ∨ 2 * j = n
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, by omega⟩) (fun h2 ↦ ⟨1, by omega⟩)⟩
  have : c < 2 := by nlinarith
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Every real vertex is incident to a unique eastward real dart (`conjD d = d ∧ inUpper d = true`)
and a unique westward real dart (`conjD d = d ∧ inUpper d = false`). -/
theorem existsUnique_realDart_of_isRealVertex {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) (b : Bool) :
    ∃! d : Γ.G.D, Γ.conjD d = d ∧ Γ.inUpper d = b ∧ Γ.G.vertexOf d = v := by
  obtain ⟨d₀, hd₀, rfl⟩ := hv
  obtain ⟨k, hk⟩ := Γ.even_vertexDegree (Γ.G.vertexOf d₀)
  have hk_pos : 0 < k := by have := Γ.G.vertexDegree_pos (Γ.G.vertexOf d₀); omega
  have hin_pow : ∀ j < k, Γ.inUpper ((Γ.G.rot ^ j) d₀) = Γ.inUpper d₀ := by
    intro j hjlt; induction j with
    | zero => rfl
    | succ m ih =>
      have hnf : Γ.conjD ((Γ.G.rot ^ (m + 1)) d₀) ≠ (Γ.G.rot ^ (m + 1)) d₀ := fun hc ↦ by
        rcases (Γ.conjD_fixed_in_rot_orbit hd₀ (by omega)).mp hc with h0 | h2 <;> omega
      rw [pow_succ', Perm.mul_apply] at hnf ⊢
      exact ((Γ.inUpper_rot_eq_iff _).mpr hnf).trans (ih (by omega))
  have hk_fix : Γ.conjD ((Γ.G.rot ^ k) d₀) = (Γ.G.rot ^ k) d₀ :=
    (Γ.conjD_fixed_in_rot_orbit hd₀ (by omega)).mpr (Or.inr (by omega))
  have hk_in : Γ.inUpper ((Γ.G.rot ^ k) d₀) = !Γ.inUpper d₀ := by
    have h1 : (Γ.G.rot ^ k) d₀ = Γ.G.rot ((Γ.G.rot ^ (k - 1)) d₀) := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [h1, Γ.inUpper_rot_eq_not_of_conjD_eq (h1 ▸ hk_fix), hin_pow (k - 1) (by omega)]
  have hv_pow (j : ℕ) : Γ.G.vertexOf ((Γ.G.rot ^ j) d₀) = Γ.G.vertexOf d₀ := by
    induction j with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, Γ.G.vertexOf_rot, ih]
  have huniq : ∀ d : Γ.G.D, Γ.conjD d = d → Γ.G.vertexOf d = Γ.G.vertexOf d₀ →
      d = d₀ ∨ d = (Γ.G.rot ^ k) d₀ := fun d hd hdv ↦ by
    obtain ⟨i, hi⟩ := (Γ.G.vertexCycleEquiv d₀).surjective ⟨d, hdv⟩
    have hd_eq : d = (Γ.G.rot ^ i.val) d₀ :=
      (congrArg Subtype.val hi).symm.trans (Γ.G.vertexCycleEquiv_apply_val d₀ i)
    rcases (Γ.conjD_fixed_in_rot_orbit hd₀ i.2).mp (hd_eq ▸ hd) with hi0 | hik
    · exact Or.inl (by rw [hd_eq, hi0, pow_zero, Perm.one_apply])
    · exact Or.inr (by rw [hd_eq, (by omega : i.val = k)])
  by_cases hb : Γ.inUpper d₀ = b
  · refine ⟨d₀, ⟨hd₀, hb, rfl⟩, fun d ⟨h1, h2, h3⟩ ↦ ?_⟩
    rcases huniq d h1 h3 with rfl | rfl
    · rfl
    · rw [hk_in, hb] at h2; cases b <;> simp at h2
  · have hb' : (!(Γ.inUpper d₀)) = b := by cases h0 : Γ.inUpper d₀ <;> cases b <;> simp_all
    refine ⟨(Γ.G.rot ^ k) d₀, ⟨hk_fix, hk_in.trans hb', hv_pow k⟩, fun d ⟨h1, h2, h3⟩ ↦ ?_⟩
    rcases huniq d h1 h3 with rfl | rfl
    · exact absurd h2 hb
    · rfl

/-- Subtype of eastward real darts (`conjD d = d ∧ inUpper d = true`) along `ℝP¹`. -/
abbrev RealEastDart : Type u :=
  {d : Γ.G.D // Γ.conjD d = d ∧ Γ.inUpper d = true}

/-- The unique eastward real dart at a real vertex `v`. -/
noncomputable def eastDartOf {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) : Γ.RealEastDart :=
  ⟨(Γ.existsUnique_realDart_of_isRealVertex hv true).choose,
    (Γ.existsUnique_realDart_of_isRealVertex hv true).choose_spec.1.1,
    (Γ.existsUnique_realDart_of_isRealVertex hv true).choose_spec.1.2.1⟩

@[simp] theorem vertexOf_eastDartOf {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) :
    Γ.G.vertexOf (Γ.eastDartOf hv).1 = v :=
  (Γ.existsUnique_realDart_of_isRealVertex hv true).choose_spec.1.2.2

theorem eastDartOf_eq_iff {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) (d : Γ.RealEastDart) :
    Γ.eastDartOf hv = d ↔ Γ.G.vertexOf d.1 = v :=
  ⟨fun h ↦ h ▸ Γ.vertexOf_eastDartOf hv, fun hdv ↦ Subtype.ext
    ((Γ.existsUnique_realDart_of_isRealVertex hv true).unique
      (Γ.existsUnique_realDart_of_isRealVertex hv true).choose_spec.1 ⟨d.2.1, d.2.2, hdv⟩)⟩

/-- The unique westward real dart at a real vertex `v`. -/
noncomputable def westDartOf {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) :
    {d : Γ.G.D // Γ.conjD d = d ∧ Γ.inUpper d = false} :=
  ⟨(Γ.existsUnique_realDart_of_isRealVertex hv false).choose,
    (Γ.existsUnique_realDart_of_isRealVertex hv false).choose_spec.1.1,
    (Γ.existsUnique_realDart_of_isRealVertex hv false).choose_spec.1.2.1⟩

@[simp] theorem vertexOf_westDartOf {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) :
    Γ.G.vertexOf (Γ.westDartOf hv).1 = v :=
  (Γ.existsUnique_realDart_of_isRealVertex hv false).choose_spec.1.2.2

/-- Permutation stepping from each eastward real dart `d` to the unique eastward real dart at
`G.vertexOf (G.edgeRev d)`. -/
noncomputable def nextReal : Perm Γ.RealEastDart where
  toFun d := Γ.eastDartOf ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.1], rfl⟩
  invFun d :=
    let w := Γ.westDartOf ⟨d.1, d.2.1, rfl⟩
    ⟨Γ.G.edgeRev w.1, by rw [Γ.conjD_edgeRev, w.2.1], by
      have hne := (Γ.real_dart_iff w.1).mp w.2.1; rw [w.2.2] at hne
      cases h : Γ.inUpper (Γ.G.edgeRev w.1) <;> simp_all⟩
  left_inv d := by
    apply Subtype.ext; dsimp only
    let e' := Γ.eastDartOf (⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.1], rfl⟩ :
      Γ.IsRealVertex (Γ.G.vertexOf (Γ.G.edgeRev d.1)))
    have hrev_in : Γ.inUpper (Γ.G.edgeRev d.1) = false := by
      have hne := (Γ.real_dart_iff d.1).mp d.2.1; rw [d.2.2] at hne
      cases h : Γ.inUpper (Γ.G.edgeRev d.1) <;> simp_all
    have hvd : Γ.IsRealVertex (Γ.G.vertexOf e'.1) := ⟨e'.1, e'.2.1, rfl⟩
    have hw_eq : (Γ.westDartOf hvd).1 = Γ.G.edgeRev d.1 :=
      (Γ.existsUnique_realDart_of_isRealVertex hvd false).unique
        (Γ.existsUnique_realDart_of_isRealVertex hvd false).choose_spec.1
        ⟨by rw [Γ.conjD_edgeRev, d.2.1], hrev_in, (Γ.vertexOf_eastDartOf _).symm⟩
    change Γ.G.edgeRev (Γ.westDartOf hvd).1 = d.1; rw [hw_eq, Γ.G.edgeRev_apply_apply]
  right_inv d := by
    let hv : Γ.IsRealVertex (Γ.G.vertexOf d.1) := ⟨d.1, d.2.1, rfl⟩
    let w := Γ.westDartOf hv
    have hve : Γ.IsRealVertex (Γ.G.vertexOf (Γ.G.edgeRev (Γ.G.edgeRev w.1))) :=
      ⟨Γ.G.edgeRev (Γ.G.edgeRev w.1), by rw [Γ.G.edgeRev_apply_apply, w.2.1], rfl⟩
    change Γ.eastDartOf hve = d
    rw [Γ.eastDartOf_eq_iff, Γ.G.edgeRev_apply_apply]
    exact (Γ.vertexOf_westDartOf hv).symm

@[simp] theorem vertexOf_nextReal (d : Γ.RealEastDart) :
    Γ.G.vertexOf (Γ.nextReal d).1 = Γ.G.vertexOf (Γ.G.edgeRev d.1) :=
  Γ.vertexOf_eastDartOf ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.1], rfl⟩

/-- Any two eastward real darts lie in the same cycle of `nextReal`. -/
theorem nextReal_sameCycle (d₁ d₂ : Γ.RealEastDart) : Γ.nextReal.SameCycle d₁ d₂ := by
  let R (x y : Γ.G.D) : Prop :=
    Γ.conjD x = x ∧ Γ.inUpper x = true ∧ Γ.conjD y = y ∧ Γ.inUpper y = true ∧
      Γ.G.vertexOf (Γ.G.edgeRev x) = Γ.G.vertexOf y
  have haux : ∀ a b : Γ.G.D, Relation.ReflTransGen R a b →
      ∀ (ha : Γ.conjD a = a ∧ Γ.inUpper a = true) (hb : Γ.conjD b = b ∧ Γ.inUpper b = true),
        Γ.nextReal.SameCycle (⟨a, ha⟩ : Γ.RealEastDart) (⟨b, hb⟩ : Γ.RealEastDart) := fun a b h ↦ by
    induction h with
    | refl => intro ha _; exact SameCycle.refl _ (⟨a, ha⟩ : Γ.RealEastDart)
    | @tail m c _ hstep ih =>
      intro ha hc
      have hm : Γ.conjD m = m ∧ Γ.inUpper m = true := ⟨hstep.1, hstep.2.1⟩
      have hnx : Γ.nextReal (⟨m, hm⟩ : Γ.RealEastDart) = (⟨c, hc⟩ : Γ.RealEastDart) :=
        (Γ.eastDartOf_eq_iff ⟨Γ.G.edgeRev m, by rw [Γ.conjD_edgeRev, hm.1], rfl⟩
          (⟨c, hc⟩ : Γ.RealEastDart)).mpr hstep.2.2.2.2.symm
      exact (ih ha hm).trans ⟨1, by simpa using hnx⟩
  exact haux d₁.1 d₂.1 (Γ.realCircle d₁.1 d₂.1 d₁.2.1 d₁.2.2 d₂.2.1 d₂.2.2) d₁.2 d₂.2

/-- Directed step relation on real vertices moving eastward along `ℝP¹`. -/
@[expose] def NextRealVertex (u v : Γ.G.Vertex) : Prop :=
  ∃ d : Γ.G.D, Γ.conjD d = d ∧ Γ.inUpper d = true ∧
    Γ.G.vertexOf d = u ∧ Γ.G.vertexOf (Γ.G.edgeRev d) = v

theorem NextRealVertex_def (u v : Γ.G.Vertex) :
    Γ.NextRealVertex u v ↔ ∃ d : Γ.G.D, Γ.conjD d = d ∧ Γ.inUpper d = true ∧
      Γ.G.vertexOf d = u ∧ Γ.G.vertexOf (Γ.G.edgeRev d) = v := Iff.rfl

theorem NextRealVertex.isRealVertex_left {Γ : CombinatorialDessin.{u}} {u v : Γ.G.Vertex}
    (h : Γ.NextRealVertex u v) : Γ.IsRealVertex u :=
  let ⟨d, hd, _, hdu, _⟩ := h; ⟨d, hd, hdu⟩

theorem NextRealVertex.isRealVertex_right {Γ : CombinatorialDessin.{u}} {u v : Γ.G.Vertex}
    (h : Γ.NextRealVertex u v) : Γ.IsRealVertex v :=
  let ⟨d, hd, _, _, hdv⟩ := h; ⟨Γ.G.edgeRev d, by rw [Γ.conjD_edgeRev, hd], hdv⟩

/-- A strict open interval `J ⊂ ℝP¹` represented by the ordered chain of real vertices of `Γ`
lying in `J` along `NextRealVertex`. -/
structure RealInterval where
  /-- Ordered list of real vertices in the interval. -/
  verts : List Γ.G.Vertex
  /-- Every vertex in `verts` lies on `ℝP¹`. -/
  all_real : ∀ v ∈ verts, Γ.IsRealVertex v
  /-- Vertices in the open interval do not wrap around `ℝP¹`. -/
  nodup : verts.Nodup
  /-- Consecutive vertices in `verts` are joined by eastward real edges. -/
  isChain : verts.IsChain Γ.NextRealVertex

@[ext] theorem RealInterval.ext {Γ : CombinatorialDessin.{u}} {J₁ J₂ : Γ.RealInterval}
    (h : J₁.verts = J₂.verts) : J₁ = J₂ := by
  cases J₁; cases J₂; cases h; rfl

/-- A combinatorial dessin is **simple** if (i) every non-special node has valency `4` and is not
labeled by `r`, and (ii) every real non-special node has a real node neighbor. -/
@[expose] def IsSimpleDessin : Prop :=
  (∀ v : Γ.G.Vertex, Γ.IsNode v → ¬ Γ.IsSpecial v →
    Γ.G.vertexDegree v = 4 ∧ Γ.label v ≠ some .r) ∧
  (∀ v : Γ.G.Vertex, Γ.IsRealVertex v → Γ.IsNode v → ¬ Γ.IsSpecial v →
    ∃ w : Γ.G.Vertex, Γ.IsRealVertex w ∧ Γ.IsNode w ∧ Γ.AreNeighbors v w)

theorem IsSimpleDessin_def :
    Γ.IsSimpleDessin ↔
      (∀ v : Γ.G.Vertex, Γ.IsNode v → ¬ Γ.IsSpecial v →
        Γ.G.vertexDegree v = 4 ∧ Γ.label v ≠ some .r) ∧
      (∀ v : Γ.G.Vertex, Γ.IsRealVertex v → Γ.IsNode v → ¬ Γ.IsSpecial v →
        ∃ w : Γ.G.Vertex, Γ.IsRealVertex w ∧ Γ.IsNode w ∧ Γ.AreNeighbors v w) := Iff.rfl

/-- A combinatorial dessin `Γ` is **simple with respect to `J`** (with multiplicity parameter
`m > 0`) if `Γ` is simple and every special vertex outside `V_real \ J` has valency `2 * m`. -/
@[expose] def IsSimpleWrt (J : Γ.RealInterval) (m : ℕ) : Prop :=
  Γ.IsSimpleDessin ∧ 0 < m ∧
    ∀ v : Γ.G.Vertex, Γ.IsSpecial v → (¬ Γ.IsRealVertex v ∨ v ∈ J.verts) →
      Γ.G.vertexDegree v = 2 * m

theorem IsSimpleWrt_def (J : Γ.RealInterval) (m : ℕ) :
    Γ.IsSimpleWrt J m ↔
      Γ.IsSimpleDessin ∧ 0 < m ∧
        ∀ v : Γ.G.Vertex, Γ.IsSpecial v → (¬ Γ.IsRealVertex v ∨ v ∈ J.verts) →
          Γ.G.vertexDegree v = 2 * m := Iff.rfl

/-- Finite set of all special vertices (`p` or `q`) of `Γ`. -/
@[expose] def specialVertices : Finset Γ.G.Vertex :=
  univ.filter fun v : Γ.G.Vertex ↦ Γ.label v = some .p ∨ Γ.label v = some .q

theorem specialVertices_def :
    Γ.specialVertices =
      univ.filter fun v : Γ.G.Vertex ↦ Γ.label v = some .p ∨ Γ.label v = some .q := rfl

@[simp] theorem mem_specialVertices_iff (v : Γ.G.Vertex) :
    v ∈ Γ.specialVertices ↔ Γ.IsSpecial v := by simp [specialVertices, IsSpecial]

/-- Finite set of all vertices of `Γ` carrying label `L`. -/
@[expose] def labeledVertices (L : DessinLabel) : Finset Γ.G.Vertex :=
  univ.filter fun v : Γ.G.Vertex ↦ Γ.label v = some L

theorem labeledVertices_def (L : DessinLabel) :
    Γ.labeledVertices L = univ.filter fun v : Γ.G.Vertex ↦ Γ.label v = some L := rfl

@[simp] theorem mem_labeledVertices_iff (L : DessinLabel) (v : Γ.G.Vertex) :
    v ∈ Γ.labeledVertices L ↔ Γ.label v = some L := by simp [labeledVertices]

/-- Finite set of `r`-labeled real vertices inside a real interval `J`. -/
@[expose] def RealInterval.rVertices {Γ : CombinatorialDessin.{u}} (J : Γ.RealInterval) :
    Finset Γ.G.Vertex :=
  J.verts.toFinset.filter fun v ↦ Γ.label v = some .r

theorem RealInterval.rVertices_def {Γ : CombinatorialDessin.{u}} (J : Γ.RealInterval) :
    J.rVertices = J.verts.toFinset.filter fun v ↦ Γ.label v = some .r := rfl

@[simp] theorem RealInterval.mem_rVertices_iff {Γ : CombinatorialDessin.{u}}
    (J : Γ.RealInterval) (v : Γ.G.Vertex) :
    v ∈ J.rVertices ↔ v ∈ J.verts ∧ Γ.label v = some .r := by simp [RealInterval.rVertices]

/-- Multiplicity-weighted count of `L`-labeled vertices of `Γ` relative to an exceptional real set
`exc`: vertices in `exc` count with weight `1`, and vertices outside `exc` count with weight
`vertexDegree v / (2 * m)`. -/
@[expose] def weightedLabelCount (exc : Finset Γ.G.Vertex) (m : ℕ) (L : DessinLabel) : ℕ :=
  (exc.filter fun v ↦ Γ.label v = some L).card +
    ∑ v ∈ Γ.labeledVertices L \ exc, (Γ.G.vertexDegree v / (2 * m))

theorem weightedLabelCount_def (exc : Finset Γ.G.Vertex) (m : ℕ) (L : DessinLabel) :
    Γ.weightedLabelCount exc m L =
      (exc.filter fun v ↦ Γ.label v = some L).card +
        ∑ v ∈ Γ.labeledVertices L \ exc, (Γ.G.vertexDegree v / (2 * m)) := rfl

/-- Structure-preserving isomorphism between two combinatorial real dessins. -/
structure DessinIso (Γ₁ Γ₂ : CombinatorialDessin.{u}) where
  /-- Underlying ribbon-graph isomorphism. -/
  iso : Γ₁.G.Iso Γ₂.G
  /-- Intertwines complex conjugation on darts. -/
  map_conjD : ∀ d : Γ₁.G.D, iso.dart (Γ₁.conjD d) = Γ₂.conjD (iso.dart d)
  /-- Preserves the upper-hemisphere indicator. -/
  map_inUpper : ∀ d : Γ₁.G.D, Γ₂.inUpper (iso.dart d) = Γ₁.inUpper d
  /-- Preserves the edge orientation. -/
  map_isFwd : ∀ d : Γ₁.G.D, Γ₂.isFwd (iso.dart d) = Γ₁.isFwd d
  /-- Preserves vertex labels. -/
  map_label : ∀ v : Γ₁.G.Vertex, Γ₂.label (iso.vertexEquiv v) = Γ₁.label v
  /-- Preserves `ZMod 3` segment types. -/
  map_edgeType : ∀ d : Γ₁.G.D, Γ₂.edgeType (iso.dart d) = Γ₁.edgeType d

namespace DessinIso

variable {Γ₁ Γ₂ : CombinatorialDessin.{u}}

theorem isSpecial_iff (e : DessinIso Γ₁ Γ₂) (v : Γ₁.G.Vertex) :
    Γ₂.IsSpecial (e.iso.vertexEquiv v) ↔ Γ₁.IsSpecial v := by simp only [IsSpecial, e.map_label]

theorem isRealVertex_iff (e : DessinIso Γ₁ Γ₂) (v : Γ₁.G.Vertex) :
    Γ₂.IsRealVertex (e.iso.vertexEquiv v) ↔ Γ₁.IsRealVertex v :=
  ⟨fun ⟨d₂, hd₂, hv⟩ ↦ ⟨e.iso.dart.symm d₂,
      e.iso.dart.injective (by rw [e.map_conjD, e.iso.dart.apply_symm_apply, hd₂]),
      e.iso.vertexEquiv.injective (by
        rw [e.iso.vertexEquiv_vertexOf, e.iso.dart.apply_symm_apply, hv])⟩,
   fun ⟨d₁, hd₁, h⟩ ↦ ⟨e.iso.dart d₁, by rw [← e.map_conjD, hd₁],
      by rw [← e.iso.vertexEquiv_vertexOf, h]⟩⟩

theorem isNode_iff (e : DessinIso Γ₁ Γ₂) (v : Γ₁.G.Vertex) :
    Γ₂.IsNode (e.iso.vertexEquiv v) ↔ Γ₁.IsNode v := by
  simp only [IsNode, e.iso.vertexDegree_eq]

theorem areNeighbors_iff (e : DessinIso Γ₁ Γ₂) (a b : Γ₁.G.Vertex) :
    Γ₂.AreNeighbors (e.iso.vertexEquiv a) (e.iso.vertexEquiv b) ↔ Γ₁.AreNeighbors a b := by
  simp only [AreNeighbors, e.isNode_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨d₂, hd₂, ha, hb⟩ ↦ ?_,
    fun ⟨d₁, hd₁, ha, hb⟩ ↦ ⟨e.iso.dart d₁,
      fun h ↦ hd₁ (e.iso.dart.injective ((e.map_conjD d₁).trans h)),
      by rw [← e.iso.vertexEquiv_vertexOf, ha],
      by rw [← e.iso.map_edgeRev, ← e.iso.vertexEquiv_vertexOf, hb]⟩⟩
  refine ⟨e.iso.dart.symm d₂, fun h ↦ hd₂ ?_, e.iso.vertexEquiv.injective ?_,
    e.iso.vertexEquiv.injective ?_⟩
  · rw [← e.iso.dart.apply_symm_apply d₂, ← e.map_conjD, h, e.iso.dart.apply_symm_apply]
  · rw [e.iso.vertexEquiv_vertexOf, e.iso.dart.apply_symm_apply, ha]
  · rw [e.iso.vertexEquiv_vertexOf, e.iso.map_edgeRev, e.iso.dart.apply_symm_apply, hb]

theorem nextRealVertex_iff (e : DessinIso Γ₁ Γ₂) (u v : Γ₁.G.Vertex) :
    Γ₂.NextRealVertex (e.iso.vertexEquiv u) (e.iso.vertexEquiv v) ↔ Γ₁.NextRealVertex u v :=
  ⟨fun ⟨d₂, hc, hi, hu, hv⟩ ↦ ⟨e.iso.dart.symm d₂,
      e.iso.dart.injective (by rw [e.map_conjD, e.iso.dart.apply_symm_apply, hc]),
      by rw [← e.map_inUpper, e.iso.dart.apply_symm_apply, hi],
      e.iso.vertexEquiv.injective (by
        rw [e.iso.vertexEquiv_vertexOf, e.iso.dart.apply_symm_apply, hu]),
      e.iso.vertexEquiv.injective (by
        rw [e.iso.vertexEquiv_vertexOf, e.iso.map_edgeRev, e.iso.dart.apply_symm_apply, hv])⟩,
   fun ⟨d₁, hc, hi, hu, hv⟩ ↦ ⟨e.iso.dart d₁, by rw [← e.map_conjD, hc], by rw [e.map_inUpper, hi],
      by rw [← e.iso.vertexEquiv_vertexOf, hu],
      by rw [← e.iso.map_edgeRev, ← e.iso.vertexEquiv_vertexOf, hv]⟩⟩

/-- Transport a real open interval along a dessin isomorphism. -/
@[expose] def mapInterval (e : DessinIso Γ₁ Γ₂) (J : Γ₁.RealInterval) : Γ₂.RealInterval where
  verts := J.verts.map e.iso.vertexEquiv
  all_real _ hv :=
    let ⟨u, hu, h⟩ := List.mem_map.mp hv; h ▸ (e.isRealVertex_iff u).mpr (J.all_real u hu)
  nodup := J.nodup.map e.iso.vertexEquiv.injective
  isChain := List.isChain_map_of_isChain e.iso.vertexEquiv
    (fun _ _ h ↦ (e.nextRealVertex_iff _ _).mpr h) J.isChain

@[simp] theorem mapInterval_verts (e : DessinIso Γ₁ Γ₂) (J : Γ₁.RealInterval) :
    (e.mapInterval J).verts = J.verts.map e.iso.vertexEquiv := rfl

theorem isSimpleWrt_iff (e : DessinIso Γ₁ Γ₂) (J : Γ₁.RealInterval) (m : ℕ) :
    Γ₁.IsSimpleWrt J m ↔ Γ₂.IsSimpleWrt (e.mapInterval J) m := by
  have heq : ∀ P : Γ₂.G.Vertex → Prop, (∀ v₂, P v₂) ↔ ∀ v₁, P (e.iso.vertexEquiv v₁) :=
    fun P ↦ ⟨fun h v₁ ↦ h _, fun h v₂ ↦ by simpa using h (e.iso.vertexEquiv.symm v₂)⟩
  simp only [IsSimpleWrt, IsSimpleDessin]
  refine and_congr (and_congr ?_ ?_) (and_congr_right fun _ ↦ ?_)
  · rw [heq]; refine forall_congr' fun v ↦ ?_
    simp only [e.isNode_iff, e.isSpecial_iff, e.iso.vertexDegree_eq, e.map_label]
  · rw [heq]; refine forall_congr' fun v ↦ ?_
    simp only [e.isRealVertex_iff, e.isNode_iff, e.isSpecial_iff]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨w, h1, h2, h3⟩ ↦ ⟨e.iso.vertexEquiv w, (e.isRealVertex_iff w).mpr h1,
          (e.isNode_iff w).mpr h2, (e.areNeighbors_iff v w).mpr h3⟩,
       fun ⟨w₂, h1, h2, h3⟩ ↦ ⟨e.iso.vertexEquiv.symm w₂,
          (e.isRealVertex_iff _).mp (by rwa [e.iso.vertexEquiv.apply_symm_apply]),
          (e.isNode_iff _).mp (by rwa [e.iso.vertexEquiv.apply_symm_apply]),
          (e.areNeighbors_iff v _).mp (by rwa [e.iso.vertexEquiv.apply_symm_apply])⟩⟩
  · rw [heq]; refine forall_congr' fun v ↦ ?_
    have hmem : e.iso.vertexEquiv v ∈ (e.mapInterval J).verts ↔ v ∈ J.verts := by
      simp [mapInterval, e.iso.vertexEquiv.injective.eq_iff]
    simp only [e.isSpecial_iff, e.isRealVertex_iff, hmem, e.iso.vertexDegree_eq]

theorem card_labeledVertices_eq (e : DessinIso Γ₁ Γ₂) (L : DessinLabel) :
    (Γ₂.labeledVertices L).card = (Γ₁.labeledVertices L).card := by
  refine card_bij (fun v _ ↦ e.iso.vertexEquiv.symm v)
    (fun v hv ↦ by
      rw [mem_labeledVertices_iff] at hv ⊢
      have hm := e.map_label (e.iso.vertexEquiv.symm v)
      rw [e.iso.vertexEquiv.apply_symm_apply] at hm
      exact hm.symm.trans hv)
    (fun _ _ _ _ h ↦ e.iso.vertexEquiv.symm.injective h)
    fun v hv ↦ ⟨e.iso.vertexEquiv v, ?_, e.iso.vertexEquiv.symm_apply_apply v⟩
  rw [mem_labeledVertices_iff] at hv ⊢; rw [e.map_label, hv]

theorem card_specialVertices_eq (e : DessinIso Γ₁ Γ₂) :
    Γ₂.specialVertices.card = Γ₁.specialVertices.card := by
  refine card_bij (fun v _ ↦ e.iso.vertexEquiv.symm v)
    (fun v hv ↦ by
      rw [mem_specialVertices_iff] at hv ⊢
      exact (e.isSpecial_iff _).mp (by rwa [e.iso.vertexEquiv.apply_symm_apply]))
    (fun _ _ _ _ h ↦ e.iso.vertexEquiv.symm.injective h)
    fun v hv ↦ ⟨e.iso.vertexEquiv v, ?_, e.iso.vertexEquiv.symm_apply_apply v⟩
  rw [mem_specialVertices_iff] at hv ⊢; exact (e.isSpecial_iff v).mpr hv

theorem card_rVertices_eq (e : DessinIso Γ₁ Γ₂) (J : Γ₁.RealInterval) :
    (e.mapInterval J).rVertices.card = J.rVertices.card := by
  refine card_bij (fun v _ ↦ e.iso.vertexEquiv.symm v)
    (fun v hv ↦ by
      rcases (RealInterval.mem_rVertices_iff _ v).mp hv with ⟨hm, hL⟩
      rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
      rw [e.iso.vertexEquiv.symm_apply_apply]
      exact (RealInterval.mem_rVertices_iff J u).mpr ⟨hu, (e.map_label u).symm.trans hL⟩)
    (fun _ _ _ _ h ↦ e.iso.vertexEquiv.symm.injective h)
    fun u hu ↦ by
      rcases (RealInterval.mem_rVertices_iff J u).mp hu with ⟨huJ, hL⟩
      exact ⟨e.iso.vertexEquiv u, (RealInterval.mem_rVertices_iff _ _).mpr
        ⟨List.mem_map.mpr ⟨u, huJ, rfl⟩, (e.map_label u).trans hL⟩,
        e.iso.vertexEquiv.symm_apply_apply u⟩

theorem sum_rVertices_vertexDegree_eq (e : DessinIso Γ₁ Γ₂) (J : Γ₁.RealInterval) :
    (∑ v ∈ (e.mapInterval J).rVertices, Γ₂.G.vertexDegree v) =
      ∑ u ∈ J.rVertices, Γ₁.G.vertexDegree u := by
  refine sum_bij (fun v _ ↦ e.iso.vertexEquiv.symm v)
    (fun v hv ↦ by
      rcases (RealInterval.mem_rVertices_iff _ v).mp hv with ⟨hm, hL⟩
      rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
      rw [e.iso.vertexEquiv.symm_apply_apply]
      exact (RealInterval.mem_rVertices_iff J u).mpr ⟨hu, (e.map_label u).symm.trans hL⟩)
    (fun _ _ _ _ h ↦ e.iso.vertexEquiv.symm.injective h)
    (fun u hu ↦ by
      rcases (RealInterval.mem_rVertices_iff J u).mp hu with ⟨huJ, hL⟩
      exact ⟨e.iso.vertexEquiv u, (RealInterval.mem_rVertices_iff _ _).mpr
        ⟨List.mem_map.mpr ⟨u, huJ, rfl⟩, (e.map_label u).trans hL⟩,
        e.iso.vertexEquiv.symm_apply_apply u⟩)
    fun v _ ↦ by
      have hd := e.iso.vertexDegree_eq (e.iso.vertexEquiv.symm v)
      rwa [e.iso.vertexEquiv.apply_symm_apply] at hd

theorem weightedLabelCount_eq (e : DessinIso Γ₁ Γ₂) (exc : Finset Γ₁.G.Vertex)
    (m : ℕ) (L : DessinLabel) :
    Γ₂.weightedLabelCount (exc.map e.iso.vertexEquiv.toEmbedding) m L =
      Γ₁.weightedLabelCount exc m L := by
  simp only [weightedLabelCount]
  congr 1
  · refine card_bij (fun v _ ↦ e.iso.vertexEquiv.symm v)
      (fun v hv ↦ by
        rcases mem_filter.mp hv with ⟨hm, hL⟩
        rcases mem_map.mp hm with ⟨u, hu, rfl⟩
        rw [Equiv.coe_toEmbedding, e.iso.vertexEquiv.symm_apply_apply]
        exact mem_filter.mpr ⟨hu, (e.map_label u).symm.trans hL⟩)
      (fun _ _ _ _ h ↦ e.iso.vertexEquiv.symm.injective h)
      fun u hu ↦ by
        rcases mem_filter.mp hu with ⟨huE, hL⟩
        exact ⟨e.iso.vertexEquiv u, mem_filter.mpr
          ⟨mem_map_of_mem _ huE, (e.map_label u).trans hL⟩,
          e.iso.vertexEquiv.symm_apply_apply u⟩
  · refine sum_bij (fun v _ ↦ e.iso.vertexEquiv.symm v)
      (fun v hv ↦ by
        rcases mem_sdiff.mp hv with ⟨hL, hne⟩
        rw [mem_labeledVertices_iff] at hL
        refine mem_sdiff.mpr ⟨(mem_labeledVertices_iff _ _ _).mpr ?_, fun hc ↦ hne ?_⟩
        · have hm := e.map_label (e.iso.vertexEquiv.symm v)
          rw [e.iso.vertexEquiv.apply_symm_apply] at hm
          exact hm.symm.trans hL
        · have hm := mem_map_of_mem e.iso.vertexEquiv.toEmbedding hc
          simpa using hm)
      (fun _ _ _ _ h ↦ e.iso.vertexEquiv.symm.injective h)
      (fun u hu ↦ by
        rcases mem_sdiff.mp hu with ⟨hL, hne⟩
        rw [mem_labeledVertices_iff] at hL
        refine ⟨e.iso.vertexEquiv u, mem_sdiff.mpr
          ⟨(mem_labeledVertices_iff _ _ _).mpr ((e.map_label u).trans hL), fun hc ↦ hne ?_⟩,
          e.iso.vertexEquiv.symm_apply_apply u⟩
        rcases mem_map.mp hc with ⟨w, hw, heq⟩
        exact (e.iso.vertexEquiv.injective heq) ▸ hw)
      fun v _ ↦ by
        have hd := e.iso.vertexDegree_eq (e.iso.vertexEquiv.symm v)
        rw [e.iso.vertexEquiv.apply_symm_apply] at hd; rw [hd]

end DessinIso

private theorem card_vertexOf_isFwd_eq_half (v : Γ.G.Vertex) (b : Bool) :
    (univ.filter fun d : Γ.G.D ↦ Γ.G.vertexOf d = v ∧ Γ.isFwd d = b).card =
      Γ.G.vertexDegree v / 2 := by
  let A (c : Bool) := univ.filter fun d : Γ.G.D ↦ Γ.G.vertexOf d = v ∧ Γ.isFwd d = c
  have hbij : (A true).card = (A false).card :=
    card_bij (fun d _ ↦ Γ.G.rot d)
      (fun d hd ↦ by
        rcases mem_filter.mp hd with ⟨_, hv, hf⟩
        exact mem_filter.mpr ⟨mem_univ _, (Γ.G.vertexOf_rot d).trans hv,
          by rw [Γ.isFwd_rot, hf]; rfl⟩)
      (fun _ _ _ _ h ↦ Γ.G.rot.injective h)
      fun u hu ↦ by
        rcases mem_filter.mp hu with ⟨_, hv, hf⟩
        refine ⟨Γ.G.rot⁻¹ u, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
          by rw [Perm.inv_def, Γ.G.rot.apply_symm_apply]⟩
        · have hr := Γ.G.vertexOf_rot (Γ.G.rot⁻¹ u)
          rw [Perm.inv_def, Γ.G.rot.apply_symm_apply] at hr; exact hr.symm.trans hv
        · have hr := Γ.isFwd_rot (Γ.G.rot⁻¹ u)
          rw [Perm.inv_def, Γ.G.rot.apply_symm_apply, hf] at hr
          cases h : Γ.isFwd (Γ.G.rot⁻¹ u) <;> simp_all
  have hsum : (A true).card + (A false).card = Γ.G.vertexDegree v := by
    rw [Γ.G.vertexDegree_def]
    have hsp := card_filter_add_card_filter_not
      (s := univ.filter fun d : Γ.G.D ↦ Γ.G.vertexOf d = v) (fun d ↦ Γ.isFwd d = true)
    have h1 : ((univ.filter fun d : Γ.G.D ↦ Γ.G.vertexOf d = v).filter
        fun d ↦ Γ.isFwd d = true) = A true := by ext d; simp [A]
    have h2 : ((univ.filter fun d : Γ.G.D ↦ Γ.G.vertexOf d = v).filter
        fun d ↦ ¬ Γ.isFwd d = true) = A false := by ext d; simp [A]
    rw [h1, h2] at hsp; exact hsp
  dsimp only [A] at hbij hsum
  cases b <;> omega

private theorem sum_half_vertexDegree_of_edgeType (t : ZMod 3) (Lpos Lneg : DessinLabel)
    (hpos : ∀ L : DessinLabel, (L.outEdgeType true = t) ↔ L = Lpos)
    (hneg : ∀ L : DessinLabel, (L.outEdgeType false = t) ↔ L = Lneg) :
    (∑ v ∈ Γ.labeledVertices Lpos, (Γ.G.vertexDegree v / 2)) =
      ∑ v ∈ Γ.labeledVertices Lneg, (Γ.G.vertexDegree v / 2) := by
  let D (b : Bool) := univ.filter fun d : Γ.G.D ↦ Γ.edgeType d = t ∧ Γ.isFwd d = b
  have hD_eq : (D true).card = (D false).card :=
    card_bij (fun d _ ↦ Γ.G.edgeRev d)
      (fun d hd ↦ by
        rcases mem_filter.mp hd with ⟨_, ht, hf⟩
        exact mem_filter.mpr ⟨mem_univ _, (Γ.edgeType_edgeRev d).trans ht,
          by rw [Γ.isFwd_edgeRev, hf]; rfl⟩)
      (fun _ _ _ _ h ↦ Γ.G.edgeRev.injective h)
      fun u hu ↦ by
        rcases mem_filter.mp hu with ⟨_, ht, hf⟩
        refine ⟨Γ.G.edgeRev u, mem_filter.mpr ⟨mem_univ _, (Γ.edgeType_edgeRev u).trans ht, ?_⟩,
          Γ.G.edgeRev_apply_apply u⟩
        rw [Γ.isFwd_edgeRev, hf]; rfl
  let fib (v : Γ.G.Vertex) (b : Bool) :=
    (univ.filter fun d : Γ.G.D ↦ (Γ.edgeType d = t ∧ Γ.isFwd d = b) ∧ Γ.G.vertexOf d = v).card
  have hfib_sum (b : Bool) : (D b).card = ∑ v : Γ.G.Vertex, fib v b := by
    have hf := card_eq_sum_card_fiberwise (s := D b) (t := univ) (f := Γ.G.vertexOf)
      (fun _ _ ↦ mem_univ _)
    rw [hf]; refine sum_congr rfl fun v _ ↦ congrArg card ?_
    ext d; simp [D]
  have hfib_diff (v : Γ.G.Vertex) :
      (fib v true : ℤ) - (fib v false : ℤ) =
        (if Γ.label v = some Lpos then ((Γ.G.vertexDegree v / 2 : ℕ) : ℤ) else 0) -
        (if Γ.label v = some Lneg then ((Γ.G.vertexDegree v / 2 : ℕ) : ℤ) else 0) := by
    cases hL : Γ.label v with
    | none =>
      obtain ⟨d₀, hd₀⟩ := Γ.G.vertexOf_surjective v
      have hconst : ∀ d : Γ.G.D, Γ.G.vertexOf d = v → Γ.edgeType d = Γ.edgeType d₀ :=
        fun d hdv ↦ by
          let g (x : Γ.G.D) : ZMod 3 :=
            if Γ.G.vertexOf x = v then Γ.edgeType x else Γ.edgeType d₀
          have hgr (x : Γ.G.D) : g (Γ.G.rot x) = g x := by
            dsimp only [g]; rw [Γ.G.vertexOf_rot]
            split_ifs with hx
            · exact Γ.edgeType_unlabeled x (hx.symm ▸ hL)
            · rfl
          have heq := eq_of_sameCycle hgr
            (Γ.G.vertexOf_eq_vertexOf_iff.mp (hdv.trans hd₀.symm))
          simpa [g, hdv, hd₀] using heq
      have hcard_b (b : Bool) : fib v b =
          if Γ.edgeType d₀ = t then Γ.G.vertexDegree v / 2 else 0 := by
        by_cases ht : Γ.edgeType d₀ = t
        · simp only [ht, ↓reduceIte, ← Γ.card_vertexOf_isFwd_eq_half v b]
          refine congrArg card (ext fun d ↦ ?_)
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨⟨_, hf⟩, hv⟩ ↦ ⟨hv, hf⟩, fun ⟨hv, hf⟩ ↦ ⟨⟨(hconst d hv).trans ht, hf⟩, hv⟩⟩
        · simp only [ht, ↓reduceIte]
          dsimp only [fib]; rw [card_eq_zero, filter_eq_empty_iff]
          rintro d _ ⟨⟨hdt, _⟩, hv⟩; exact ht ((hconst d hv).symm.trans hdt)
      simp [hcard_b true, hcard_b false]
    | some L =>
      have hcard_b (b : Bool) : fib v b =
          if L.outEdgeType b = t then Γ.G.vertexDegree v / 2 else 0 := by
        by_cases ht : L.outEdgeType b = t
        · simp only [ht, ↓reduceIte, ← Γ.card_vertexOf_isFwd_eq_half v b]
          refine congrArg card (ext fun d ↦ ?_)
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨⟨_, hf⟩, hv⟩ ↦ ⟨hv, hf⟩, fun ⟨hv, hf⟩ ↦ ⟨⟨?_, hf⟩, hv⟩⟩
          rw [Γ.edgeType_label d L (hv.symm ▸ hL), hf, ht]
        · simp only [ht, ↓reduceIte]
          dsimp only [fib]; rw [card_eq_zero, filter_eq_empty_iff]
          rintro d _ ⟨⟨hdt, hf⟩, hv⟩
          rw [Γ.edgeType_label d L (hv.symm ▸ hL), hf] at hdt; exact ht hdt
      simp only [hcard_b true, hcard_b false, Option.some.injEq, hpos L, hneg L]
      by_cases h1 : L = Lpos <;> by_cases h2 : L = Lneg <;> simp [h1, h2]
  have hzero : (∑ v : Γ.G.Vertex, ((fib v true : ℤ) - (fib v false : ℤ))) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← hfib_sum true, ← hfib_sum false,
      hD_eq, sub_self]
  rw [sum_congr rfl fun v _ ↦ hfib_diff v, sum_sub_distrib] at hzero
  have hsum_L (L : DessinLabel) :
      (∑ v : Γ.G.Vertex, if Γ.label v = some L then ((Γ.G.vertexDegree v / 2 : ℕ) : ℤ) else 0) =
        ∑ v ∈ Γ.labeledVertices L, ((Γ.G.vertexDegree v / 2 : ℕ) : ℤ) := by
    rw [labeledVertices, sum_filter]
  rw [hsum_L Lpos, hsum_L Lneg, sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum] at hzero
  exact Int.ofNat.inj hzero

/-- Global half-valency balance between `p`-vertices and `q`-vertices in any combinatorial real
dessin: $\sum_{v \in V_p} \deg(v) / 2 = \sum_{v \in V_q} \deg(v) / 2$. -/
theorem sum_half_vertexDegree_p_eq_q :
    (∑ v ∈ Γ.labeledVertices .p, (Γ.G.vertexDegree v / 2)) =
      ∑ v ∈ Γ.labeledVertices .q, (Γ.G.vertexDegree v / 2) :=
  Γ.sum_half_vertexDegree_of_edgeType 0 .p .q
    (fun L ↦ by cases L <;> decide) (fun L ↦ by cases L <;> decide)

/-- Global half-valency balance between `q`-vertices and `r`-vertices in any combinatorial real
dessin: $\sum_{v \in V_q} \deg(v) / 2 = \sum_{v \in V_r} \deg(v) / 2$. -/
theorem sum_half_vertexDegree_q_eq_r :
    (∑ v ∈ Γ.labeledVertices .q, (Γ.G.vertexDegree v / 2)) =
      ∑ v ∈ Γ.labeledVertices .r, (Γ.G.vertexDegree v / 2) :=
  Γ.sum_half_vertexDegree_of_edgeType 1 .q .r
    (fun L ↦ by cases L <;> decide) (fun L ↦ by cases L <;> decide)

end CombinatorialDessin

end Papers.arxiv_2409_01651

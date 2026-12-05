/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.EdgeEnds
public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Characterization
public import Papers.arxiv_2409_03113.Defs
public import Papers.arxiv_2409_03113.SeparationMulti
public import Papers.arxiv_2409_03113.SeparationMultiResults
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Set.Finite.Basic
import Papers.arxiv_2409_03113.SeparationFamilyBase

/-!
# Two-Ended Eulerian Trail Lower Bound (Section 5.2, Theorem 5.5)

Formalizes the $\Delta_2^0$-hardness realization construction from Theorem 5.5
(`\label{thm:hardness-e_2-2fin}`, `main.tex` `L2023–2215`) on
`NatMultiGraph` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given any $\Delta_2^0$ set `X : Set ℕ` with Shoenfield approximation `f` and padded approximation
`x e s := if s = 0 then 0 else f e (s - 1)`, we construct the uniformly highly computable
connected two-ended even multigraph family `eulerTwoEndsMulti x e` on `ℤ` (encoded into `ℕ`) such
that `(eulerTwoEndsMulti x e).toGraph.HasTwoWayEulerianTrail ↔ e ∈ X`.

## Main declarations

* `eulerTwoEndsDirMultZ`, `eulerTwoEndsMultZ`, `eulerTwoEndsMulti`: two-ended multigraph family on
  `ℤ` driven by a computable $\{0, 1\}$-approximation `x`.
* `isUniformlyHighlyComputableMulti_eulerTwoEndsMulti`: uniform high computability of
  `eulerTwoEndsMulti x`.
* `connected_eulerTwoEndsMulti`, `isEven_eulerTwoEndsMulti`, `ends_eulerTwoEndsMulti_eq_two`:
  connectedness, evenness, and two-endedness of every `eulerTwoEndsMulti x e`.
* `hasTwoWayEulerianTrail_eulerTwoEndsMulti_iff`: exact characterization
  `(eulerTwoEndsMulti x e).toGraph.HasTwoWayEulerianTrail ↔ e ∈ X`.
* `exists_twoEnded_twoWayEulerian_iff_mem_of_isDelta_two`: $\Delta_2^0$ realization lower bound
  of Theorem 5.5.

## Source correspondence

* `main.tex`:
  - Section 5.2 (Theorem 5.5 `\label{thm:hardness-e_2-2fin}`, `L2023–2215`):
    `eulerTwoEndsDirMultZ`, `eulerTwoEndsMultZ`, `eulerTwoEndsMulti`,
    `isUniformlyHighlyComputableMulti_eulerTwoEndsMulti`, `connected_eulerTwoEndsMulti`,
    `isEven_eulerTwoEndsMulti`, `ends_eulerTwoEndsMulti_eq_two`,
    `hasTwoWayEulerianTrail_eulerTwoEndsMulti_iff`,
    `exists_twoEnded_twoWayEulerian_iff_mem_of_isDelta_two`.

## Formalization Notes

None.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Two-Ended Realization Family `eulerTwoEndsMulti` -/

section TwoEndsConstruction

/-- Directed edge multiplicity before symmetrization on `ℤ` for the Theorem 5.5 construction. -/
def eulerTwoEndsDirMultZ (x : ℕ → ℕ → ℕ) (e : ℕ) (u v : ℤ) : ℕ :=
  if u = 0 then
    if v = 1 ∨ v = -1 then 2 else 0
  else if 0 < u then
    let s := u.toNat
    if v = u + 1 then if x e s = 0 then 2 else 1
    else if v = -u - 1 then if x e s = x e (s - 1) then 0 else if x e s = 0 then 2 else 1
    else if v = -u then if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1
    else 0
  else
    let s := (-u).toNat
    if v = u - 1 then if x e s = x e (s - 1) then (if x e s = 0 then 2 else 1) else 0
    else 0

theorem eulerTwoEndsDirMultZ_def (x : ℕ → ℕ → ℕ) (e : ℕ) (u v : ℤ) :
    eulerTwoEndsDirMultZ x e u v =
      if u = 0 then
        if v = 1 ∨ v = -1 then 2 else 0
      else if 0 < u then
        let s := u.toNat
        if v = u + 1 then if x e s = 0 then 2 else 1
        else if v = -u - 1 then if x e s = x e (s - 1) then 0 else if x e s = 0 then 2 else 1
        else if v = -u then if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1
        else 0
      else
        let s := (-u).toNat
        if v = u - 1 then if x e s = x e (s - 1) then (if x e s = 0 then 2 else 1) else 0
        else 0 := (rfl)

/-- Symmetrized edge multiplicity on `ℤ` for the Theorem 5.5 two-ended multigraph family. -/
def eulerTwoEndsMultZ (x : ℕ → ℕ → ℕ) (e : ℕ) (u v : ℤ) : ℕ :=
  eulerTwoEndsDirMultZ x e u v + eulerTwoEndsDirMultZ x e v u

theorem eulerTwoEndsMultZ_def (x : ℕ → ℕ → ℕ) (e : ℕ) (u v : ℤ) :
    eulerTwoEndsMultZ x e u v =
      eulerTwoEndsDirMultZ x e u v + eulerTwoEndsDirMultZ x e v u := (rfl)

theorem eulerTwoEndsMultZ_symm (x : ℕ → ℕ → ℕ) (e : ℕ) (u v : ℤ) :
    eulerTwoEndsMultZ x e u v = eulerTwoEndsMultZ x e v u :=
  Nat.add_comm _ _

/-- Two-ended multigraph family `(G_e)_{e ∈ ℕ}` from Theorem 5.5. -/
def eulerTwoEndsMulti (x : ℕ → ℕ → ℕ) (e : ℕ) : NatMultiGraph where
  verts := Set.univ
  mult u v := eulerTwoEndsMultZ x e (Denumerable.ofNat ℤ u) (Denumerable.ofNat ℤ v)
  mult_symm _ _ := eulerTwoEndsMultZ_symm x e _ _
  mem_of_mult_pos _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

@[simp]
theorem eulerTwoEndsMulti_verts (x : ℕ → ℕ → ℕ) (e : ℕ) :
    (eulerTwoEndsMulti x e).verts = Set.univ := (rfl)

@[simp]
theorem eulerTwoEndsMulti_mult (x : ℕ → ℕ → ℕ) (e u v : ℕ) :
    (eulerTwoEndsMulti x e).mult u v =
      eulerTwoEndsMultZ x e (Denumerable.ofNat ℤ u) (Denumerable.ofNat ℤ v) := (rfl)

end TwoEndsConstruction

/-! ### 2. Structural Lemmas, Uniform High Computability, Connectedness, Evenness -/

section StructureAndComputability

private def dirMultCore (xs xs1 : ℕ) (u v : ℤ) : ℕ :=
  if u = 0 then
    if v = 1 ∨ v = -1 then 2 else 0
  else if 0 < u then
    if v = u + 1 then if xs = 0 then 2 else 1
    else if v = -u - 1 then if xs = xs1 then 0 else if xs = 0 then 2 else 1
    else if v = -u then if xs = xs1 then 0 else if xs = 1 then 2 else 1
    else 0
  else
    if v = u - 1 then if xs = xs1 then (if xs = 0 then 2 else 1) else 0
    else 0

private lemma eulerTwoEndsDirMultZ_eq_core (x : ℕ → ℕ → ℕ) (e : ℕ) (u v : ℤ) :
    eulerTwoEndsDirMultZ x e u v =
      dirMultCore (x e u.natAbs) (x e (u.natAbs - 1)) u v := by
  dsimp only [eulerTwoEndsDirMultZ, dirMultCore]
  by_cases hu0 : u = 0
  · simp [hu0]
  · by_cases huPos : 0 < u
    · have h1 : u.toNat = u.natAbs := by omega
      simp [hu0, huPos, h1]
    · have h1 : (-u).toNat = u.natAbs := by omega
      simp [hu0, huPos, h1]

private lemma primrec_dirMultCore :
    Primrec fun p : (ℕ × ℕ) × (ℤ × ℤ) ↦ dirMultCore p.1.1 p.1.2 p.2.1 p.2.2 := by
  let hxs : Primrec fun p : (ℕ × ℕ) × (ℤ × ℤ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  let hxs1 : Primrec fun p : (ℕ × ℕ) × (ℤ × ℤ) ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  let hu : Primrec fun p : (ℕ × ℕ) × (ℤ × ℤ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  let hv : Primrec fun p : (ℕ × ℕ) × (ℤ × ℤ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  let c0 := pEq hu (Primrec.const (0 : ℤ))
  let cPos := primrec_int_le_bool.comp (Primrec.const (1 : ℤ)) hu
  let cV0 := pOr (pEq hv (Primrec.const (1 : ℤ))) (pEq hv (Primrec.const (-1 : ℤ)))
  let b0 := Primrec.cond cV0 (Primrec.const 2) (Primrec.const 0)
  let cXs0 := pEq hxs (Primrec.const 0)
  let cXs1 := pEq hxs (Primrec.const 1)
  let cSame := pEq hxs hxs1
  let e21 := Primrec.cond cXs0 (Primrec.const 2) (Primrec.const 1)
  let e12 := Primrec.cond cXs1 (Primrec.const 2) (Primrec.const 1)
  let huAdd1 := Computability.primrec_int_add.comp hu (Primrec.const (1 : ℤ))
  let huSub1 := Computability.primrec_int_sub.comp hu (Primrec.const (1 : ℤ))
  let hNegU := Computability.primrec_int_neg.comp hu
  let hNegUSub1 := Computability.primrec_int_sub.comp hNegU (Primrec.const (1 : ℤ))
  let bPos := Primrec.cond (pEq hv huAdd1) e21
    (Primrec.cond (pEq hv hNegUSub1) (Primrec.cond cSame (Primrec.const 0) e21)
      (Primrec.cond (pEq hv hNegU) (Primrec.cond cSame (Primrec.const 0) e12) (Primrec.const 0)))
  let bNeg := Primrec.cond (pEq hv huSub1)
    (Primrec.cond cSame e21 (Primrec.const 0)) (Primrec.const 0)
  refine (Primrec.cond c0 b0 (Primrec.cond cPos bPos bNeg)).of_eq fun ⟨⟨xs, xs1⟩, u, v⟩ ↦ ?_
  have hlt : decide ((1 : ℤ) ≤ u) = decide ((0 : ℤ) < u) := by
    by_cases h : (0 : ℤ) < u <;> simp [h] <;> omega
  dsimp only [dirMultCore, c0, cPos, cV0, b0, cXs0, cXs1, cSame, e21, e12, huAdd1, huSub1, hNegU,
    hNegUSub1, bPos, bNeg, hxs, hxs1, hu, hv, pEq, pOr]
  simp only [Bool.cond_eq_ite, Bool.or_eq_true, decide_eq_true_eq, hlt]

private lemma computable_eulerTwoEndsMultZ {x : ℕ → ℕ → ℕ}
    (hx : Computable fun p : ℕ × ℕ ↦ x p.1 p.2) :
    Computable fun p : ℕ × ℤ × ℤ ↦ eulerTwoEndsMultZ x p.1 p.2.1 p.2.2 := by
  have hdir : Computable fun p : ℕ × ℤ × ℤ ↦ eulerTwoEndsDirMultZ x p.1 p.2.1 p.2.2 := by
    have hna : Computable fun p : ℕ × ℤ × ℤ ↦ p.2.1.natAbs :=
      Computability.primrec_int_natAbs.to_comp.comp (Computable.fst.comp Computable.snd)
    have hxs := hx.comp ((Computable.fst).pair hna)
    have hxs1 := hx.comp ((Computable.fst).pair (Primrec.pred.to_comp.comp hna))
    exact (primrec_dirMultCore.to_comp.comp ((hxs.pair hxs1).pair Computable.snd)).of_eq fun p ↦ by
      rw [eulerTwoEndsDirMultZ_eq_core, Nat.pred_eq_sub_one]
  have hrev : Computable fun p : ℕ × ℤ × ℤ ↦ eulerTwoEndsDirMultZ x p.1 p.2.2 p.2.1 :=
    hdir.comp (Computable.fst.pair ((Computable.snd.comp Computable.snd).pair
      (Computable.fst.comp Computable.snd)))
  exact (Primrec.nat_add.to_comp.comp hdir hrev).of_eq fun _ ↦ rfl

private lemma eulerTwoEndsMultZ_self (x : ℕ → ℕ → ℕ) (e : ℕ) (z : ℤ) :
    eulerTwoEndsMultZ x e z z = 0 := by
  dsimp only [eulerTwoEndsMultZ, eulerTwoEndsDirMultZ]
  split_ifs <;> omega

private lemma eulerTwoEndsMultZ_eq_zero_of_not_mem (x : ℕ → ℕ → ℕ) (e : ℕ) {z w : ℤ}
    (h1 : w ≠ z - 1) (h2 : w ≠ z + 1) (h3 : w ≠ -z) (h4 : w ≠ -z - 1) :
    eulerTwoEndsMultZ x e z w = 0 := by
  dsimp only [eulerTwoEndsMultZ, eulerTwoEndsDirMultZ]
  split_ifs <;> omega

private lemma degree_eulerTwoEndsMulti_eq_sum_cands (x : ℕ → ℕ → ℕ) (e : ℕ) (u : ℕ) :
    (eulerTwoEndsMulti x e).toGraph.degree u =
      ∑ w ∈ ({Denumerable.ofNat ℤ u - 1, Denumerable.ofNat ℤ u + 1,
        -Denumerable.ofNat ℤ u, -Denumerable.ofNat ℤ u - 1} : Finset ℤ),
        eulerTwoEndsMultZ x e (Denumerable.ofNat ℤ u) w := by
  let M := eulerTwoEndsMulti x e
  let z := Denumerable.ofNat ℤ u
  let S : Finset ℤ := {z - 1, z + 1, -z, -z - 1}
  let T : Finset ℕ := S.image encode
  let B : ℕ := T.sup id + 1
  have hB : ∀ v ≥ B, M.mult u v = 0 := fun v hv ↦ by
    have hvT : v ∉ T := fun hmem ↦ by
      have hle : v ≤ T.sup id := Finset.le_sup (f := id) hmem
      omega
    have hwS : Denumerable.ofNat ℤ v ∉ S := fun hmem ↦
      hvT (Finset.mem_image.mpr ⟨Denumerable.ofNat ℤ v, hmem, Denumerable.encode_ofNat v⟩)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hwS
    exact eulerTwoEndsMultZ_eq_zero_of_not_mem x e hwS.1 hwS.2.1 hwS.2.2.1 hwS.2.2.2
  have hT_sub : T ⊆ Finset.range B := fun v hv ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hv))
  have hloop : M.mult u u = 0 := eulerTwoEndsMultZ_self x e z
  rw [M.degree_toGraph_eq_sum u hB]
  have hsum_eq : (∑ v ∈ Finset.range B, (if v = u then 2 else 1) * M.mult u v) =
      ∑ v ∈ Finset.range B, M.mult u v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hvu
    · subst hvu; simp [hloop]
    · exact one_mul _
  rw [hsum_eq, ← Finset.sum_subset hT_sub fun v _ hvT ↦ ?_]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ encode_injective h]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [M, z]
    rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode]
  · have hwS : Denumerable.ofNat ℤ v ∉ S := fun hmem ↦
      hvT (Finset.mem_image.mpr ⟨Denumerable.ofNat ℤ v, hmem, Denumerable.encode_ofNat v⟩)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hwS
    exact eulerTwoEndsMultZ_eq_zero_of_not_mem x e hwS.1 hwS.2.1 hwS.2.2.1 hwS.2.2.2

private lemma list_foldl_add_eq_sum (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  suffices h : ∀ a : ℕ, l.foldl (· + ·) a = a + l.sum from by simpa using h 0
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp [List.foldl_cons, ih, Nat.add_assoc]

private lemma computable_degree_eulerTwoEndsMulti {x : ℕ → ℕ → ℕ}
    (hx : Computable fun p : ℕ × ℕ ↦ x p.1 p.2) :
    Computable fun p : ℕ × ℕ ↦ (eulerTwoEndsMulti x p.1).toGraph.degree p.2 := by
  let cands : ℤ → List ℤ := fun z ↦ listDedup [z - 1, z + 1, -z, -z - 1]
  have hcands : Primrec cands := by
    have hz := Primrec.id (α := ℤ)
    have h1 := Computability.primrec_int_sub.comp hz (Primrec.const (1 : ℤ))
    have h2 := Computability.primrec_int_add.comp hz (Primrec.const (1 : ℤ))
    have h3 := Computability.primrec_int_neg.comp hz
    have h4 := Computability.primrec_int_sub.comp h3 (Primrec.const (1 : ℤ))
    exact primrec_listDedup.comp (pList4 h1 h2 h3 h4)
  have hmap : Computable fun p : ℕ × ℕ ↦
      (cands (Denumerable.ofNat ℤ p.2)).map
        (fun w ↦ eulerTwoEndsMultZ x p.1 (Denumerable.ofNat ℤ p.2) w) :=
    Computable.list_map
      (hcands.to_comp.comp ((Computable.ofNat ℤ).comp Computable.snd))
      ((computable_eulerTwoEndsMultZ hx).comp
        ((Computable.fst.comp Computable.fst).pair
          (((Computable.ofNat ℤ).comp (Computable.snd.comp Computable.fst)).pair
            Computable.snd))).to₂
  have hsum : Computable fun l : List ℕ ↦ l.sum :=
    (Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).to_comp.of_eq fun l ↦ by
      dsimp only [id_eq]
      exact list_foldl_add_eq_sum l
  refine (hsum.comp hmap).of_eq fun ⟨e, u⟩ ↦ ?_
  rw [degree_eulerTwoEndsMulti_eq_sum_cands]
  set z := Denumerable.ofNat ℤ u
  obtain ⟨hnd, hmem⟩ := listDedup_props [z - 1, z + 1, -z, -z - 1]
  have htoFin : (cands z).toFinset = {z - 1, z + 1, -z, -z - 1} := by
    ext w; simp [cands, hmem]
  rw [← htoFin, ← List.sum_toFinset _ hnd]

private lemma incidenceSet_finite_eulerTwoEndsMulti (x : ℕ → ℕ → ℕ) (e u : ℕ) :
    ((eulerTwoEndsMulti x e).toGraph.incidenceSet u).Finite := by
  let M := eulerTwoEndsMulti x e
  let z := Denumerable.ofNat ℤ u
  let S : Finset ℤ := {z - 1, z + 1, -z, -z - 1}
  let T : Finset ℕ := S.image encode
  let B : ℕ := T.sup id + 1
  have hB : ∀ v ≥ B, M.mult u v = 0 := fun v hv ↦ by
    have hvT : v ∉ T := fun hmem ↦ by
      have hle : v ≤ T.sup id := Finset.le_sup (f := id) hmem
      omega
    have hwS : Denumerable.ofNat ℤ v ∉ S := fun hmem ↦
      hvT (Finset.mem_image.mpr ⟨Denumerable.ofNat ℤ v, hmem, Denumerable.encode_ofNat v⟩)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hwS
    exact eulerTwoEndsMultZ_eq_zero_of_not_mem x e hwS.1 hwS.2.1 hwS.2.2.1 hwS.2.2.2
  let F : Finset MultiEdge :=
    (Finset.range B).biUnion fun w ↦
      (Finset.range (M.mult u w)).map
        ⟨fun k ↦ (s(u, w), k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  refine F.finite_toSet.subset fun ⟨s, k⟩ hinc ↦ ?_
  rw [M.incidenceSet_toGraph_eq, Set.mem_iUnion] at hinc
  obtain ⟨w, k', hk', hpair⟩ := hinc
  rcases Prod.mk.inj hpair with ⟨hs, hk⟩
  subst hs hk
  refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w, Finset.mem_range.mpr ?_,
    Finset.mem_map.mpr ⟨k', Finset.mem_range.mpr hk', rfl⟩⟩)
  by_contra hge
  have hz0 := hB w (Nat.le_of_not_lt hge)
  rw [hz0] at hk'
  exact absurd hk' (Nat.not_lt_zero _)

/-- The family `eulerTwoEndsMulti x` is uniformly highly computable whenever `x` is computable. -/
theorem isUniformlyHighlyComputableMulti_eulerTwoEndsMulti {x : ℕ → ℕ → ℕ}
    (hx : Computable fun p : ℕ × ℕ ↦ x p.1 p.2) :
    IsUniformlyHighlyComputableMulti (eulerTwoEndsMulti x) := by
  refine (isUniformlyHighlyComputableMulti_def _).mpr ⟨?_, ?_, ?_, ?_⟩
  · exact ComputablePred.computable_iff.mpr
      ⟨fun _ ↦ true, Computable.const true, funext fun _ ↦ propext (by simp)⟩
  · exact (computable_eulerTwoEndsMultZ hx).comp
      ((Computable.fst).pair
        (((Computable.ofNat ℤ).comp (Computable.fst.comp Computable.snd)).pair
          ((Computable.ofNat ℤ).comp (Computable.snd.comp Computable.snd))))
  · exact computable_degree_eulerTwoEndsMulti hx
  · intro e u _; exact incidenceSet_finite_eulerTwoEndsMulti x e u

private lemma eulerTwoEndsMulti_reachable_of_mult_pos {x : ℕ → ℕ → ℕ} {e : ℕ} {u v : ℤ}
    (hpos : 0 < eulerTwoEndsMultZ x e u v) :
    (eulerTwoEndsMulti x e).toGraph.Reachable (encode u) (encode v) := by
  refine Graph.IsLink.reachable (e := (s(encode u, encode v), 0)) ?_
  rw [NatMultiGraph.toGraph_isLink, eulerTwoEndsMulti_mult, Denumerable.ofNat_encode,
    Denumerable.ofNat_encode]
  exact ⟨rfl, hpos⟩

private lemma dirMultZ_zero (x : ℕ → ℕ → ℕ) (e : ℕ) (v : ℤ) :
    eulerTwoEndsDirMultZ x e 0 v = if v = 1 ∨ v = -1 then 2 else 0 := by
  rw [eulerTwoEndsDirMultZ, ite_eq_left rfl]

private lemma dirMultZ_zero_eq_two (x : ℕ → ℕ → ℕ) (e : ℕ) {v : ℤ} (hv : v = 1 ∨ v = -1) :
    eulerTwoEndsDirMultZ x e 0 v = 2 := by
  rw [dirMultZ_zero, ite_eq_left hv]

private lemma dirMultZ_zero_eq_zero (x : ℕ → ℕ → ℕ) (e : ℕ) {v : ℤ} (h1 : v ≠ 1) (h2 : v ≠ -1) :
    eulerTwoEndsDirMultZ x e 0 v = 0 := by
  rw [dirMultZ_zero, ite_eq_right (fun h ↦ h.elim h1 h2)]

private lemma dirMultZ_pos (x : ℕ → ℕ → ℕ) (e : ℕ) {u : ℤ} (hu : 0 < u) (v : ℤ) :
    eulerTwoEndsDirMultZ x e u v =
      if v = u + 1 then if x e u.toNat = 0 then 2 else 1
      else if v = -u - 1 then
        if x e u.toNat = x e (u.toNat - 1) then 0 else if x e u.toNat = 0 then 2 else 1
      else if v = -u then
        if x e u.toNat = x e (u.toNat - 1) then 0 else if x e u.toNat = 1 then 2 else 1
      else 0 := by
  rw [eulerTwoEndsDirMultZ, ite_eq_right hu.ne', ite_eq_left hu]

private lemma dirMultZ_pos_succ (x : ℕ → ℕ → ℕ) (e : ℕ) {u : ℤ} (hu : 0 < u) :
    eulerTwoEndsDirMultZ x e u (u + 1) = if x e u.toNat = 0 then 2 else 1 := by
  rw [dirMultZ_pos _ _ hu, ite_eq_left rfl]

private lemma dirMultZ_pos_neg_sub (x : ℕ → ℕ → ℕ) (e : ℕ) {u : ℤ} (hu : 0 < u) :
    eulerTwoEndsDirMultZ x e u (-u - 1) =
      if x e u.toNat = x e (u.toNat - 1) then 0 else if x e u.toNat = 0 then 2 else 1 := by
  rw [dirMultZ_pos _ _ hu, ite_eq_right (by omega), ite_eq_left rfl]

private lemma dirMultZ_pos_neg (x : ℕ → ℕ → ℕ) (e : ℕ) {u : ℤ} (hu : 0 < u) :
    eulerTwoEndsDirMultZ x e u (-u) =
      if x e u.toNat = x e (u.toNat - 1) then 0 else if x e u.toNat = 1 then 2 else 1 := by
  rw [dirMultZ_pos _ _ hu, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma dirMultZ_pos_eq_zero (x : ℕ → ℕ → ℕ) (e : ℕ) {u v : ℤ} (hu : 0 < u)
    (h1 : v ≠ u + 1) (h2 : v ≠ -u - 1) (h3 : v ≠ -u) :
    eulerTwoEndsDirMultZ x e u v = 0 := by
  rw [dirMultZ_pos _ _ hu, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma dirMultZ_neg (x : ℕ → ℕ → ℕ) (e : ℕ) {u : ℤ} (hu : u < 0) (v : ℤ) :
    eulerTwoEndsDirMultZ x e u v =
      if v = u - 1 then
        if x e (-u).toNat = x e ((-u).toNat - 1) then
          (if x e (-u).toNat = 0 then 2 else 1)
        else 0
      else 0 := by
  rw [eulerTwoEndsDirMultZ, ite_eq_right hu.ne, ite_eq_right hu.not_gt]

private lemma dirMultZ_neg_pred (x : ℕ → ℕ → ℕ) (e : ℕ) {u : ℤ} (hu : u < 0) :
    eulerTwoEndsDirMultZ x e u (u - 1) =
      if x e (-u).toNat = x e ((-u).toNat - 1) then
        (if x e (-u).toNat = 0 then 2 else 1)
      else 0 := by
  rw [dirMultZ_neg _ _ hu, ite_eq_left rfl]

private lemma dirMultZ_neg_eq_zero (x : ℕ → ℕ → ℕ) (e : ℕ) {u v : ℤ} (hu : u < 0)
    (h1 : v ≠ u - 1) :
    eulerTwoEndsDirMultZ x e u v = 0 := by
  rw [dirMultZ_neg _ _ hu, ite_eq_right h1]

private lemma eulerTwoEndsMultZ_pos_succ (x : ℕ → ℕ → ℕ) (e k : ℕ) :
    0 < eulerTwoEndsMultZ x e (k : ℤ) ((k + 1 : ℕ) : ℤ) := by
  rw [eulerTwoEndsMultZ]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    rw [dirMultZ_zero_eq_two _ _ (.inl rfl)]
    omega
  | succ k' =>
    rw [show ((k' + 1 + 1 : ℕ) : ℤ) = ((k' + 1 : ℕ) : ℤ) + 1 by push_cast; omega]
    rw [dirMultZ_pos_succ _ _ (by omega : (0 : ℤ) < (k' + 1 : ℕ))]
    split_ifs <;> omega

private lemma eulerTwoEndsMultZ_pos_neg_same (x : ℕ → ℕ → ℕ) (e m : ℕ) (hm : 1 ≤ m)
    (hsame : x e m = x e (m - 1)) :
    0 < eulerTwoEndsMultZ x e (-(m : ℤ)) (-((m + 1 : ℕ) : ℤ)) := by
  rw [eulerTwoEndsMultZ,
    show (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 by push_cast; omega,
    dirMultZ_neg_pred _ _ (by omega : -(m : ℤ) < 0)]
  have hto : (-(-(m : ℤ))).toNat = m := by omega
  rw [hto, ite_eq_left hsame]
  split_ifs <;> omega

private lemma eulerTwoEndsMultZ_pos_neg_diff (x : ℕ → ℕ → ℕ) (e m : ℕ) (hm : 1 ≤ m)
    (hdiff : x e m ≠ x e (m - 1)) :
    0 < eulerTwoEndsMultZ x e (m : ℤ) (-((m + 1 : ℕ) : ℤ)) := by
  rw [eulerTwoEndsMultZ,
    show (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 by push_cast; omega,
    dirMultZ_pos_neg_sub _ _ (by omega : (0 : ℤ) < (m : ℤ))]
  have hto : (m : ℤ).toNat = m := by omega
  rw [hto, ite_eq_right hdiff]
  split_ifs <;> omega

private lemma eulerTwoEndsMultZ_pos_neg_eq_zero_of_same (x : ℕ → ℕ → ℕ) (e : ℕ) {a : ℤ}
    (ha : 0 < a) (hsame : x e a.toNat = x e (a.toNat - 1)) :
    eulerTwoEndsMultZ x e a (-a) = 0 := by
  rw [eulerTwoEndsMultZ, dirMultZ_pos_neg _ _ ha, ite_eq_left hsame,
    dirMultZ_neg_eq_zero _ _ (by omega) (by omega)]

private lemma eulerTwoEndsMultZ_pos_neg_sub_eq_zero_of_same (x : ℕ → ℕ → ℕ) (e : ℕ) {a : ℤ}
    (ha : 0 < a) (hsame : x e a.toNat = x e (a.toNat - 1)) :
    eulerTwoEndsMultZ x e a (-a - 1) = 0 := by
  rw [eulerTwoEndsMultZ, dirMultZ_pos_neg_sub _ _ ha, ite_eq_left hsame,
    dirMultZ_neg_eq_zero _ _ (by omega) (by omega)]

/-- Every multigraph `(eulerTwoEndsMulti x e).toGraph` is connected. -/
theorem connected_eulerTwoEndsMulti (x : ℕ → ℕ → ℕ) (e : ℕ) :
    (eulerTwoEndsMulti x e).toGraph.Connected := by
  let M := eulerTwoEndsMulti x e
  let G := M.toGraph
  have hvG : ∀ u : ℕ, u ∈ V(G) := fun u ↦ by
    rw [M.vertexSet_toGraph, eulerTwoEndsMulti_verts]; exact Set.mem_univ u
  have hreach : ∀ k : ℕ, G.Reachable (encode (0 : ℤ)) (encode (k : ℤ)) ∧
      G.Reachable (encode (0 : ℤ)) (encode (-(k : ℤ))) := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero]
      exact ⟨Graph.Reachable.refl (hvG _), Graph.Reachable.refl (hvG _)⟩
    | succ k ih =>
      have hpos : G.Reachable (encode (0 : ℤ)) (encode ((k + 1 : ℕ) : ℤ)) :=
        ih.1.trans (eulerTwoEndsMulti_reachable_of_mult_pos (eulerTwoEndsMultZ_pos_succ x e k))
      have hneg : G.Reachable (encode (0 : ℤ)) (encode (-((k + 1 : ℕ) : ℤ))) := by
        cases k with
        | zero =>
          refine ih.2.trans (eulerTwoEndsMulti_reachable_of_mult_pos ?_)
          simp only [Nat.cast_zero, neg_zero, zero_add, Nat.cast_one]
          rw [eulerTwoEndsMultZ, dirMultZ_zero_eq_two _ _ (.inr rfl)]
          omega
        | succ k' =>
          let m : ℕ := k' + 1
          by_cases hsame : x e m = x e (m - 1)
          · exact ih.2.trans (eulerTwoEndsMulti_reachable_of_mult_pos
              (eulerTwoEndsMultZ_pos_neg_same x e m (by omega) hsame))
          · exact ih.1.trans (eulerTwoEndsMulti_reachable_of_mult_pos
              (eulerTwoEndsMultZ_pos_neg_diff x e m (by omega) hsame))
      exact ⟨hpos, hneg⟩
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨encode (0 : ℤ), hvG _⟩,
    fun a b _ _ ↦ ?_⟩
  have hreachZ : ∀ z : ℤ, G.Reachable (encode (0 : ℤ)) (encode z) := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · rw [← Int.toNat_of_nonneg hz]; exact (hreach z.toNat).1
    · rw [show z = -(((-z).toNat : ℕ) : ℤ) by omega]; exact (hreach (-z).toNat).2
  have ha := hreachZ (Denumerable.ofNat ℤ a)
  have hb := hreachZ (Denumerable.ofNat ℤ b)
  rw [Denumerable.encode_ofNat] at ha hb
  exact ha.symm.trans hb

/-- Every vertex of `(eulerTwoEndsMulti x e).toGraph` has even degree whenever `x e 0 = 0` and
`x e s ∈ {0, 1}` for all `s`. -/
theorem isEven_eulerTwoEndsMulti (x : ℕ → ℕ → ℕ) (e : ℕ) (hx0 : x e 0 = 0)
    (hx01 : ∀ s, x e s = 0 ∨ x e s = 1) :
    (eulerTwoEndsMulti x e).toGraph.IsEven := by
  rw [Graph.isEven_def]
  intro u _
  refine ⟨incidenceSet_finite_eulerTwoEndsMulti x e u, ?_⟩
  rw [degree_eulerTwoEndsMulti_eq_sum_cands]
  generalize Denumerable.ofNat ℤ u = z
  have heven_aux : ∀ a b : ℕ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      Even ((if a = 0 then 2 else 1) + (if b = 0 then 2 else 1) +
        (if b = a then 0 else if b = 0 then 2 else 1) +
        (if b = a then 0 else if b = 1 then 2 else 1)) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  have heven_neg : ∀ a b : ℕ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      Even ((if b = a then (if b = 0 then 2 else 1) else 0) +
        (if a = 0 then 2 else 1) +
        (if b = a then 0 else if b = 1 then 2 else 1)) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  rcases lt_trichotomy z (-1) with hzlt | rfl | hzgt
  · have h1 : z - 1 ∉ ({z + 1, -z, -z - 1} : Finset ℤ) := by simp; omega
    have h2 : z + 1 ∉ ({-z, -z - 1} : Finset ℤ) := by simp; omega
    have h3 : -z ∉ ({-z - 1} : Finset ℤ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    set s := (-z).toNat
    have hsge : 2 ≤ s := by omega
    have hto1 : (-(z + 1)).toNat = s - 1 := by omega
    have hto2 : (-z - 1).toNat = s - 1 := by omega
    have hto3 : (-z).toNat = s := rfl
    have hm1 : eulerTwoEndsMultZ x e z (z - 1) =
        if x e s = x e (s - 1) then (if x e s = 0 then 2 else 1) else 0 := by
      rw [eulerTwoEndsMultZ, dirMultZ_neg_pred _ _ (by omega : z < 0),
        dirMultZ_neg_eq_zero _ _ (by omega : z - 1 < 0) (by omega), add_zero, hto3]
    have hm2 : eulerTwoEndsMultZ x e z (z + 1) =
        if x e (s - 1) = x e (s - 2) then (if x e (s - 1) = 0 then 2 else 1) else 0 := by
      have ha := dirMultZ_neg_pred x e (by omega : z + 1 < 0)
      rw [show (z + 1) - 1 = z by omega] at ha
      rw [eulerTwoEndsMultZ, dirMultZ_neg_eq_zero _ _ (by omega : z < 0) (by omega),
        ha, zero_add, hto1, show s - 1 - 1 = s - 2 by omega]
    have hm3 : eulerTwoEndsMultZ x e z (-z) =
        if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1 := by
      have ha := dirMultZ_pos_neg x e (by omega : 0 < -z)
      rw [neg_neg] at ha
      rw [eulerTwoEndsMultZ, dirMultZ_neg_eq_zero _ _ (by omega : z < 0) (by omega),
        ha, zero_add, hto3]
    have hm4 : eulerTwoEndsMultZ x e z (-z - 1) =
        if x e (s - 1) = x e (s - 2) then 0 else if x e (s - 1) = 0 then 2 else 1 := by
      have ha := dirMultZ_pos_neg_sub x e (by omega : 0 < -z - 1)
      rw [show -(-z - 1) - 1 = z by omega] at ha
      rw [eulerTwoEndsMultZ, dirMultZ_neg_eq_zero _ _ (by omega : z < 0) (by omega),
        ha, zero_add, hto2, show s - 1 - 1 = s - 2 by omega]
    rw [hm1, hm2, hm3, hm4]
    by_cases hprev : x e (s - 1) = x e (s - 2)
    · have h := heven_neg (x e (s - 1)) (x e s) (hx01 (s - 1)) (hx01 s)
      rw [show ((if x e s = x e (s - 1) then if x e s = 0 then 2 else 1 else 0) +
          if x e (s - 1) = 0 then 2 else 1) +
          (if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1) =
          (if x e s = x e (s - 1) then if x e s = 0 then 2 else 1 else 0) +
          ((if x e (s - 1) = x e (s - 2) then if x e (s - 1) = 0 then 2 else 1 else 0) +
          ((if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1) +
          if x e (s - 1) = x e (s - 2) then 0 else if x e (s - 1) = 0 then 2 else 1)) by
        simp only [hprev, ↓reduceIte]; omega] at h
      exact h
    · have h := heven_neg (x e (s - 1)) (x e s) (hx01 (s - 1)) (hx01 s)
      rw [show ((if x e s = x e (s - 1) then if x e s = 0 then 2 else 1 else 0) +
          if x e (s - 1) = 0 then 2 else 1) +
          (if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1) =
          (if x e s = x e (s - 1) then if x e s = 0 then 2 else 1 else 0) +
          ((if x e (s - 1) = x e (s - 2) then if x e (s - 1) = 0 then 2 else 1 else 0) +
          ((if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1) +
          if x e (s - 1) = x e (s - 2) then 0 else if x e (s - 1) = 0 then 2 else 1)) by
        simp only [hprev, ↓reduceIte]; omega] at h
      exact h
  · have hset : ({(-1 : ℤ) - 1, -1 + 1, -(-1), -(-1) - 1} : Finset ℤ) = {-2, 0, 1} := by
      ext w; simp; omega
    rw [hset]
    have h1 : (-2 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
    have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    have hm1 : eulerTwoEndsMultZ x e (-1) (-2) = if x e 1 = 0 then 2 else 0 := by
      have ha := dirMultZ_neg_pred x e (by omega : (-1 : ℤ) < 0)
      rw [show (-1 : ℤ) - 1 = -2 by decide] at ha
      rw [eulerTwoEndsMultZ, ha,
        dirMultZ_neg_eq_zero _ _ (by omega : (-2 : ℤ) < 0) (by decide), add_zero]
      change (if x e 1 = x e 0 then if x e 1 = 0 then 2 else 1 else 0) = _
      rw [hx0]; split_ifs <;> omega
    have hm2 : eulerTwoEndsMultZ x e (-1) 0 = 2 := by
      rw [eulerTwoEndsMultZ, dirMultZ_neg_eq_zero _ _ (by omega : (-1 : ℤ) < 0) (by decide),
        dirMultZ_zero_eq_two _ _ (.inr rfl), zero_add]
    have hm3 : eulerTwoEndsMultZ x e (-1) 1 = if x e 1 = 0 then 0 else 2 := by
      have ha := dirMultZ_pos_neg x e (by omega : (0 : ℤ) < 1)
      rw [eulerTwoEndsMultZ, dirMultZ_neg_eq_zero _ _ (by omega : (-1 : ℤ) < 0) (by decide),
        ha, zero_add]
      change (if x e 1 = x e 0 then 0 else if x e 1 = 1 then 2 else 1) = _
      rw [hx0]; rcases hx01 1 with h | h <;> simp [h]
    rw [hm1, hm2, hm3]
    rcases hx01 1 with h | h <;> rw [h] <;> decide
  · rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
    · omega
    · have hset : ({(0 : ℤ) - 1, 0 + 1, -0, -0 - 1} : Finset ℤ) = {-1, 0, 1} := by
        ext w; simp; omega
      rw [hset]
      have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
      have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      have hm1 : eulerTwoEndsMultZ x e 0 (-1) = 2 := by
        rw [eulerTwoEndsMultZ, dirMultZ_zero_eq_two _ _ (.inr rfl),
          dirMultZ_neg_eq_zero _ _ (by omega : (-1 : ℤ) < 0) (by decide), add_zero]
      have hm2 : eulerTwoEndsMultZ x e 0 0 = 0 := eulerTwoEndsMultZ_self x e 0
      have hm3 : eulerTwoEndsMultZ x e 0 1 = 2 := by
        rw [eulerTwoEndsMultZ, dirMultZ_zero_eq_two _ _ (.inl rfl),
          dirMultZ_pos_eq_zero _ _ (by omega : (0 : ℤ) < 1) (by decide) (by decide) (by decide),
          add_zero]
      rw [hm1, hm2, hm3]; decide
    · rcases eq_or_lt_of_le (by omega : 1 ≤ z) with rfl | hzge2
      · have h1 : (1 - 1 : ℤ) ∉ ({1 + 1, -1, -1 - 1} : Finset ℤ) := by decide
        have h2 : (1 + 1 : ℤ) ∉ ({-1, -1 - 1} : Finset ℤ) := by decide
        have h3 : (-1 : ℤ) ∉ ({-1 - 1} : Finset ℤ) := by decide
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
        have hm1 : eulerTwoEndsMultZ x e 1 0 = 2 := by
          rw [eulerTwoEndsMultZ,
            dirMultZ_pos_eq_zero _ _ (by omega : (0 : ℤ) < 1) (by decide) (by decide) (by decide),
            dirMultZ_zero_eq_two _ _ (.inl rfl), zero_add]
        have hm2 : eulerTwoEndsMultZ x e 1 2 = if x e 1 = 0 then 2 else 1 := by
          have ha := dirMultZ_pos_succ x e (by omega : (0 : ℤ) < 1)
          rw [show (1 : ℤ) + 1 = 2 by decide] at ha
          rw [eulerTwoEndsMultZ, ha,
            dirMultZ_pos_eq_zero _ _ (by omega : (0 : ℤ) < 2) (by decide) (by decide) (by decide),
            add_zero]; rfl
        have hm3 : eulerTwoEndsMultZ x e 1 (-1) = if x e 1 = 0 then 0 else 2 := by
          rw [eulerTwoEndsMultZ, dirMultZ_pos_neg _ _ (by omega : (0 : ℤ) < 1),
            dirMultZ_neg_eq_zero _ _ (by omega : (-1 : ℤ) < 0) (by decide), add_zero]
          change (if x e 1 = x e 0 then 0 else if x e 1 = 1 then 2 else 1) = _
          rw [hx0]; rcases hx01 1 with h | h <;> simp [h]
        have hm4 : eulerTwoEndsMultZ x e 1 (-2) = if x e 1 = 0 then 0 else 1 := by
          have ha := dirMultZ_pos_neg_sub x e (by omega : (0 : ℤ) < 1)
          rw [show -(1 : ℤ) - 1 = -2 by decide] at ha
          rw [eulerTwoEndsMultZ, ha,
            dirMultZ_neg_eq_zero _ _ (by omega : (-2 : ℤ) < 0) (by decide), add_zero]
          change (if x e 1 = x e 0 then 0 else if x e 1 = 0 then 2 else 1) = _
          rw [hx0]; rcases hx01 1 with h | h <;> simp [h]
        have hm1' : eulerTwoEndsMultZ x e 1 (1 - 1) = 2 := hm1
        have hm2' : eulerTwoEndsMultZ x e 1 (1 + 1) = if x e 1 = 0 then 2 else 1 := hm2
        have hm4' : eulerTwoEndsMultZ x e 1 (-1 - 1) = if x e 1 = 0 then 0 else 1 := hm4
        rw [hm1', hm2', hm3, hm4']
        rcases hx01 1 with h | h <;> rw [h] <;> decide
      · have h1 : z - 1 ∉ ({z + 1, -z, -z - 1} : Finset ℤ) := by simp; omega
        have h2 : z + 1 ∉ ({-z, -z - 1} : Finset ℤ) := by simp; omega
        have h3 : -z ∉ ({-z - 1} : Finset ℤ) := by simp; omega
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
        set s := z.toNat
        have hto1 : (z - 1).toNat = s - 1 := by omega
        have hm1 : eulerTwoEndsMultZ x e z (z - 1) = if x e (s - 1) = 0 then 2 else 1 := by
          have ha := dirMultZ_pos_succ x e (by omega : 0 < z - 1)
          rw [show (z - 1) + 1 = z by omega] at ha
          rw [eulerTwoEndsMultZ,
            dirMultZ_pos_eq_zero _ _ hzpos (by omega) (by omega) (by omega),
            ha, zero_add, hto1]
        have hm2 : eulerTwoEndsMultZ x e z (z + 1) = if x e s = 0 then 2 else 1 := by
          rw [eulerTwoEndsMultZ, dirMultZ_pos_succ _ _ hzpos,
            dirMultZ_pos_eq_zero _ _ (by omega : 0 < z + 1) (by omega) (by omega) (by omega),
            add_zero]
        have hm3 : eulerTwoEndsMultZ x e z (-z) =
            if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1 := by
          rw [eulerTwoEndsMultZ, dirMultZ_pos_neg _ _ hzpos,
            dirMultZ_neg_eq_zero _ _ (by omega : -z < 0) (by omega), add_zero]
        have hm4 : eulerTwoEndsMultZ x e z (-z - 1) =
            if x e s = x e (s - 1) then 0 else if x e s = 0 then 2 else 1 := by
          rw [eulerTwoEndsMultZ, dirMultZ_pos_neg_sub _ _ hzpos,
            dirMultZ_neg_eq_zero _ _ (by omega : -z - 1 < 0) (by omega), add_zero]
        rw [hm1, hm2, hm3, hm4]
        have h := heven_aux (x e (s - 1)) (x e s) (hx01 (s - 1)) (hx01 s)
        rw [show ((if x e (s - 1) = 0 then 2 else 1) + (if x e s = 0 then 2 else 1) +
            (if x e s = x e (s - 1) then 0 else if x e s = 0 then 2 else 1) +
            if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1) =
            (if x e (s - 1) = 0 then 2 else 1) + ((if x e s = 0 then 2 else 1) +
            ((if x e s = x e (s - 1) then 0 else if x e s = 1 then 2 else 1) +
            if x e s = x e (s - 1) then 0 else if x e s = 0 then 2 else 1)) by omega] at h
        exact h

end StructureAndComputability

/-! ### 3. Two-Endedness and Stabilization Characterization -/

section TwoEndsAndCharacterization

private lemma no_cross_edge_of_stable {x : ℕ → ℕ → ℕ} {e sStar : ℕ} (hsStar : 1 ≤ sStar)
    (hstab : ∀ s ≥ sStar, x e s = x e sStar) {a b : ℤ} (ha : (sStar : ℤ) + 1 ≤ a)
    (hb : b ≤ -((sStar : ℤ) + 1)) :
    eulerTwoEndsMultZ x e a b = 0 := by
  have h1 : x e a.natAbs = x e (a.natAbs - 1) := by
    have ha1 : sStar ≤ a.natAbs - 1 := by omega
    have ha0 : sStar ≤ a.natAbs := by omega
    rw [hstab a.natAbs ha0, hstab (a.natAbs - 1) ha1]
  have h2 : x e b.natAbs = x e (b.natAbs - 1) := by
    have hb1 : sStar ≤ b.natAbs - 1 := by omega
    have hb0 : sStar ≤ b.natAbs := by omega
    rw [hstab b.natAbs hb0, hstab (b.natAbs - 1) hb1]
  rw [eulerTwoEndsMultZ, eulerTwoEndsDirMultZ_eq_core, eulerTwoEndsDirMultZ_eq_core]
  dsimp only [dirMultCore]
  split_ifs <;> omega

/-- Every multigraph `eulerTwoEndsMulti x e` has `ends = 2` whenever `x e ·` stabilizes. -/
theorem ends_eulerTwoEndsMulti_eq_two (x : ℕ → ℕ → ℕ) (e : ℕ)
    (hstab : ∃ S, ∀ s ≥ S, x e s = x e S) :
    (eulerTwoEndsMulti x e).ends = 2 := by
  classical
  let M := eulerTwoEndsMulti x e
  let G := M.toGraph
  let Gs := G.toSimpleGraph
  have hvG : ∀ u : ℕ, u ∈ V(G) := fun u ↦ by
    rw [M.vertexSet_toGraph, eulerTwoEndsMulti_verts]; exact Set.mem_univ u
  have hloc : ∀ v ∈ V(G), (G.incidenceSet v).Finite :=
    fun v _ ↦ incidenceSet_finite_eulerTwoEndsMulti x e v
  have _ : Gs.LocallyFinite := fun v ↦ (multi_toSimpleGraph_neighborSet_finite hloc v).fintype
  have hconn : G.Connected := connected_eulerTwoEndsMulti x e
  have hconnS : Gs.Connected := Graph.connected_iff_toSimpleGraph_connected.mp hconn
  have _ : Fact Gs.Preconnected := ⟨hconnS.preconnected⟩
  obtain ⟨S, hS⟩ := hstab
  let sStar := S + 1
  have hsStar : 1 ≤ sStar := by omega
  have hstab' : ∀ s ≥ sStar, x e s = x e sStar := fun s hs ↦
    (hS s (by omega)).trans (hS sStar (by omega)).symm
  let K₀ : Finset V(G) :=
    (Finset.Icc (-(sStar : ℤ)) (sStar : ℤ)).image fun z ↦ ⟨encode z, hvG _⟩
  let rP : Gs.Ray :=
    ⟨fun n ↦ ⟨encode ((sStar + 1 + n : ℕ) : ℤ), hvG _⟩,
     fun a b heq ↦ by have := encode_injective (congrArg Subtype.val heq); omega,
     fun n ↦ by
       refine ⟨fun heq ↦ by
         have := encode_injective (congrArg Subtype.val heq); omega,
         (s(encode ((sStar + 1 + n : ℕ) : ℤ), encode ((sStar + 1 + (n + 1) : ℕ) : ℤ)), 0), ?_⟩
       rw [NatMultiGraph.toGraph_isLink, eulerTwoEndsMulti_mult, Denumerable.ofNat_encode,
         Denumerable.ofNat_encode]
       exact ⟨rfl, eulerTwoEndsMultZ_pos_succ x e (sStar + 1 + n)⟩⟩
  let rN : Gs.Ray :=
    ⟨fun n ↦ ⟨encode (-((sStar + 1 + n : ℕ) : ℤ)), hvG _⟩,
     fun a b heq ↦ by have := encode_injective (congrArg Subtype.val heq); omega,
     fun n ↦ by
       refine ⟨fun heq ↦ by
         have := encode_injective (congrArg Subtype.val heq); omega,
         (s(encode (-((sStar + 1 + n : ℕ) : ℤ)), encode (-((sStar + 1 + (n + 1) : ℕ) : ℤ))), 0),
         ?_⟩
       rw [NatMultiGraph.toGraph_isLink, eulerTwoEndsMulti_mult, Denumerable.ofNat_encode,
         Denumerable.ofNat_encode]
       exact ⟨rfl, eulerTwoEndsMultZ_pos_neg_same x e (sStar + 1 + n) (by omega)
         ((hstab' _ (by omega)).trans (hstab' _ (by omega)).symm)⟩⟩
  have hdisj : Disjoint (Set.range rP.1) (Set.range rN.1) := by
    rw [Set.disjoint_iff]
    rintro v ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    have := encode_injective (congrArg Subtype.val hm)
    omega
  have hpart : (K₀ : Set V(G))ᶜ = Set.range rP.1 ∪ Set.range rN.1 := by
    ext ⟨v, hv⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe, K₀, Finset.mem_image, Finset.mem_Icc,
      Subtype.mk.injEq, Set.mem_union, Set.mem_range, rP, rN]
    set z := Denumerable.ofNat ℤ v
    have hveq : encode z = v := Denumerable.encode_ofNat v
    constructor
    · intro hnot
      by_cases hle : -(sStar : ℤ) ≤ z ∧ z ≤ (sStar : ℤ)
      · exact False.elim (hnot ⟨z, hle, hveq⟩)
      · rw [not_and_or, not_le, not_le] at hle
        rcases hle with hlt | hgt
        · right; refine ⟨(-z).toNat - (sStar + 1), ?_⟩
          rw [← hveq]; congr 2; omega
        · left; refine ⟨z.toNat - (sStar + 1), ?_⟩
          rw [← hveq]; congr 2; omega
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩) ⟨w, hw, hweq⟩
      · have := encode_injective (hn.trans hweq.symm); omega
      · have := encode_injective (hn.trans hweq.symm); omega
  have hnoedge : ∀ n m, ¬ Gs.Adj (rP.1 n) (rN.1 m) := fun n m hadj ↦ by
    obtain ⟨_, e', hl⟩ := hadj
    change G.IsLink e' _ _ at hl
    dsimp only [rP, rN] at hl
    rw [NatMultiGraph.toGraph_isLink, eulerTwoEndsMulti_mult, Denumerable.ofNat_encode,
      Denumerable.ofNat_encode] at hl
    have hz := no_cross_edge_of_stable hsStar hstab'
      (a := ((sStar + 1 + n : ℕ) : ℤ)) (b := -((sStar + 1 + m : ℕ) : ℤ))
      (by omega) (by omega)
    omega
  rw [NatMultiGraph.ends_def, Graph.edgeEndCount_eq_endCount_of_locallyFinite hloc,
    Graph.endCount_def]
  exact endCount_eq_two_of_rays Gs K₀ rP rN hdisj hpart hnoedge

private lemma reachable_le_deleteEdges_double {x : ℕ → ℕ → ℕ} {e s₀ : ℕ}
    (hzero : ∀ s ≥ s₀ - 1, x e s = 0)
    (F : Set MultiEdge)
    (hF : F = {(s(encode (s₀ : ℤ), encode ((s₀ : ℤ) + 1)), 0),
      (s(encode (s₀ : ℤ), encode ((s₀ : ℤ) + 1)), 1)}) :
    ∀ z : ℤ, z ≤ (s₀ : ℤ) →
      ((eulerTwoEndsMulti x e).toGraph.deleteEdges F).Reachable (encode (0 : ℤ)) (encode z) := by
  let M := eulerTwoEndsMulti x e
  let H := M.toGraph.deleteEdges F
  have hvH : ∀ u : ℕ, u ∈ V(H) := fun u ↦ by
    rw [mem_delM_verts, eulerTwoEndsMulti_verts]; exact Set.mem_univ u
  have hadj_del : ∀ a b : ℤ, a ≤ (s₀ : ℤ) → b ≤ (s₀ : ℤ) →
      0 < eulerTwoEndsMultZ x e a b → H.Reachable (encode a) (encode b) := by
    intro a b ha hb hpos
    refine Graph.IsLink.reachable (e := (s(encode a, encode b), 0)) ?_
    refine (M.deleteEdges_isLink_iff F).mpr ⟨rfl, ?_, ?_⟩
    · rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode]
      exact hpos
    · rw [hF]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        first
        | (have := encode_injective h1a; omega)
        | (have := encode_injective h1b; omega)
  have haux : ∀ k : ℕ, (k ≤ s₀ → H.Reachable (encode (0 : ℤ)) (encode (k : ℤ))) ∧
      H.Reachable (encode (0 : ℤ)) (encode (-(k : ℤ))) := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero]
      exact ⟨fun _ ↦ Graph.Reachable.refl (hvH _), Graph.Reachable.refl (hvH _)⟩
    | succ k ih =>
      have hpos : k + 1 ≤ s₀ → H.Reachable (encode (0 : ℤ)) (encode ((k + 1 : ℕ) : ℤ)) := by
        intro hk
        exact (ih.1 (by omega)).trans (hadj_del (k : ℤ) ((k + 1 : ℕ) : ℤ) (by omega) (by omega)
          (eulerTwoEndsMultZ_pos_succ x e k))
      have hneg : H.Reachable (encode (0 : ℤ)) (encode (-((k + 1 : ℕ) : ℤ))) := by
        cases k with
        | zero =>
          refine ih.2.trans (hadj_del (0 : ℤ) (-1 : ℤ) (by omega) (by omega) ?_)
          rw [eulerTwoEndsMultZ, dirMultZ_zero_eq_two _ _ (.inr rfl)]
          omega
        | succ k' =>
          let m : ℕ := k' + 1
          by_cases hm_big : s₀ ≤ m
          · have hsame : x e m = x e (m - 1) := by
              rw [hzero m (by omega), hzero (m - 1) (by omega)]
            exact ih.2.trans (hadj_del (-(m : ℤ)) (-((m + 1 : ℕ) : ℤ)) (by omega) (by omega)
              (eulerTwoEndsMultZ_pos_neg_same x e m (by omega) hsame))
          · have hm_lt : m < s₀ := Nat.lt_of_not_le hm_big
            by_cases hsame : x e m = x e (m - 1)
            · exact ih.2.trans (hadj_del (-(m : ℤ)) (-((m + 1 : ℕ) : ℤ)) (by omega) (by omega)
                (eulerTwoEndsMultZ_pos_neg_same x e m (by omega) hsame))
            · exact (ih.1 (by omega)).trans (hadj_del (m : ℤ) (-((m + 1 : ℕ) : ℤ))
                (by omega) (by omega) (eulerTwoEndsMultZ_pos_neg_diff x e m (by omega) hsame))
      exact ⟨hpos, hneg⟩
  intro z hz
  rcases le_or_gt 0 z with h0 | h0
  · rw [← Int.toNat_of_nonneg h0]; exact (haux z.toNat).1 (by omega)
  · rw [show z = -(((-z).toNat : ℕ) : ℤ) by omega]; exact (haux (-z).toNat).2

private lemma not_hasTwoWayEulerianTrail_of_not_mem {x : ℕ → ℕ → ℕ} {e : ℕ}
    (hzero : ∃ S, ∀ s ≥ S, x e s = 0) :
    ¬ (eulerTwoEndsMulti x e).toGraph.HasTwoWayEulerianTrail := by
  intro htwo
  let M := eulerTwoEndsMulti x e
  let G := M.toGraph
  have hconn : G.Connected := connected_eulerTwoEndsMulti x e
  have hsat := (G.satisfiesEulerTwo_def.mp (htwo.satisfiesEulerTwo hconn)).2.2.2.2
  obtain ⟨S, hS⟩ := hzero
  let s₀ := S + 2
  have hzero' : ∀ s ≥ s₀ - 1, x e s = 0 := fun s hs ↦ hS s (by omega)
  let u₀ := encode (s₀ : ℤ)
  let v₀ := encode ((s₀ : ℤ) + 1)
  have huv_ne : u₀ ≠ v₀ := fun h ↦ by have := encode_injective h; omega
  let e₀ : MultiEdge := (s(u₀, v₀), 0)
  let e₁ : MultiEdge := (s(u₀, v₀), 1)
  have he₀₁ : e₀ ≠ e₁ := by simp [e₀, e₁]
  let F : Set MultiEdge := {e₀, e₁}
  have hmult2 : M.mult u₀ v₀ = 2 := by
    dsimp only [M, u₀, v₀]
    rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode,
      eulerTwoEndsMultZ, dirMultZ_pos_succ _ _ (by omega : (0 : ℤ) < (s₀ : ℤ)),
      dirMultZ_pos_eq_zero _ _ (by omega : (0 : ℤ) < (s₀ : ℤ) + 1)
        (by omega) (by omega) (by omega), add_zero]
    have hto : (s₀ : ℤ).toNat = s₀ := by omega
    rw [hto, hzero' s₀ (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hF_sub : F ⊆ E(G) := by
    rintro p (rfl | rfl) <;> exact (M.mem_edgeSet_toGraph).mpr (by rw [hmult2]; decide)
  have hF_fin : F.Finite := (Set.finite_singleton e₁).insert e₀
  have hF_even : (G.edgeInduce F).IsEven := by
    rw [Graph.isEven_def]
    intro y hy
    have hyuv : y = u₀ ∨ y = v₀ := by
      obtain ⟨p, hpF, w, hlink⟩ := (G.mem_vertexSet_edgeInduce_iff F).mp hy
      have hp1 : p.1 = s(u₀, v₀) := by rcases hpF with rfl | rfl <;> rfl
      rw [(M.toGraph_isLink.mp hlink).1] at hp1
      rcases Sym2.eq_iff.mp hp1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hincEq : (G.edgeInduce F).incidenceSet y = F := by
      rw [Graph.incidenceSet_edgeInduce_eq_inter, Set.inter_eq_right]
      rintro p hpF
      have hp1 : p.1 = s(u₀, v₀) := by rcases hpF with rfl | rfl <;> rfl
      have hp2 : p.2 < 2 := by rcases hpF with rfl | rfl <;> norm_num [e₀, e₁]
      rcases hyuv with rfl | rfl
      · exact (G.mem_incidenceSet u₀ p).mpr ⟨v₀, M.toGraph_isLink.mpr ⟨hp1, hmult2 ▸ hp2⟩⟩
      · exact (G.mem_incidenceSet v₀ p).mpr ⟨u₀, M.toGraph_isLink.mpr
          ⟨hp1.trans Sym2.eq_swap, by rw [M.mult_symm, hmult2]; exact hp2⟩⟩
    have hloop : (G.edgeInduce F).loopSet y = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      rw [Graph.mem_loopSet, ← Graph.isLink_self_iff, Graph.edgeInduce_isLink] at hp
      have hp1 : p.1 = s(u₀, v₀) := by rcases hp.1 with rfl | rfl <;> rfl
      have hs : s(y, y) = s(u₀, v₀) := (M.toGraph_isLink.mp hp.2).1.symm.trans hp1
      rcases Sym2.eq_iff.mp hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact huv_ne h
      · exact huv_ne h.symm
    have hfinI : ((G.edgeInduce F).incidenceSet y).Finite := hincEq.symm ▸ hF_fin
    refine ⟨hfinI, ?_⟩
    rw [(G.edgeInduce F).degree_eq_ncard_add_ncard hfinI, hincEq, hloop, Set.ncard_empty, add_zero,
      Set.ncard_pair he₀₁]
    exact ⟨1, rfl⟩
  have h1 := hsat F hF_sub hF_fin hF_even
  let Spos : Set ℕ := encode '' {z : ℤ | (s₀ : ℤ) + 1 ≤ z}
  have hCutEmpty : (G.deleteEdges F).edgeCut Spos = ∅ := by
    rw [Graph.edgeCut_deleteEdges]
    refine Set.eq_empty_of_forall_notMem fun p ⟨hpCut, hpF⟩ ↦ ?_
    obtain ⟨x₁, x₂, hl, hx₁, hx₂⟩ := Graph.mem_edgeCut_iff.mp hpCut
    obtain ⟨a, ha, rfl⟩ := hx₁
    dsimp only [Set.mem_ofPred_eq] at ha
    have hx₂' : Denumerable.ofNat ℤ x₂ < (s₀ : ℤ) + 1 := by
      by_contra hge
      exact hx₂ ⟨Denumerable.ofNat ℤ x₂, not_lt.mp hge, Denumerable.encode_ofNat x₂⟩
    set b := Denumerable.ofNat ℤ x₂
    have hmultPos : 0 < eulerTwoEndsMultZ x e a b := by
      have h := (M.toGraph_isLink.mp hl).2
      rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode] at h
      exact lt_of_le_of_lt (Nat.zero_le _) h
    have heq_ab : a = (s₀ : ℤ) + 1 ∧ b = (s₀ : ℤ) := by
      have ha_pos : 0 < a := by omega
      have hsame : x e a.toNat = x e (a.toNat - 1) := by
        rw [hzero' a.toNat (by omega), hzero' (a.toNat - 1) (by omega)]
      by_contra hne
      apply Nat.ne_of_gt hmultPos
      by_cases hb1 : b = a - 1
      · exfalso; apply hne; exact ⟨by omega, by omega⟩
      by_cases hb2 : b = a + 1
      · omega
      by_cases hb3 : b = -a
      · rw [hb3]; exact eulerTwoEndsMultZ_pos_neg_eq_zero_of_same x e ha_pos hsame
      by_cases hb4 : b = -a - 1
      · rw [hb4]; exact eulerTwoEndsMultZ_pos_neg_sub_eq_zero_of_same x e ha_pos hsame
      exact eulerTwoEndsMultZ_eq_zero_of_not_mem x e hb1 hb2 hb3 hb4
    have hp1 : p.1 = s(u₀, v₀) := by
      have h := (M.toGraph_isLink.mp hl).1
      rw [show x₂ = encode b from (Denumerable.encode_ofNat (α := ℤ) x₂).symm,
        heq_ab.1, heq_ab.2] at h
      exact h.trans Sym2.eq_swap
    have hp2 : p.2 < 2 := by
      have h := (M.toGraph_isLink.mp hl).2
      have hb_eq : x₂ = u₀ := by
        rw [← Denumerable.encode_ofNat (α := ℤ) x₂]
        change encode b = u₀
        rw [heq_ab.2]
      rw [hb_eq, show encode a = v₀ by rw [heq_ab.1], M.mult_symm, hmult2] at h
      exact h
    apply hpF
    rcases (by omega : p.2 = 0 ∨ p.2 = 1) with hp0 | hp1'
    · left; exact Prod.ext hp1 hp0
    · right; exact Prod.ext hp1 hp1'
  have hvH : ∀ u : ℕ, u ∈ V(G.deleteEdges F) := fun u ↦ by
    rw [mem_delM_verts, eulerTwoEndsMulti_verts]; exact Set.mem_univ u
  let C0 := (G.deleteEdges F).connectedComponentOf (encode (0 : ℤ)) (hvH _)
  let C1 := (G.deleteEdges F).connectedComponentOf v₀ (hvH _)
  have hne01 : C0 ≠ C1 := fun heq ↦ by
    have hr : (G.deleteEdges F).Reachable (encode (0 : ℤ)) v₀ :=
      ((G.deleteEdges F).connectedComponentOf_eq_connectedComponentOf_iff
        (hvH _) (hvH _)).mp heq
    have h0S : encode (0 : ℤ) ∈ Spos := hr.symm.mem_of_edgeCut_eq_empty hCutEmpty
      ⟨(s₀ : ℤ) + 1, show (s₀ : ℤ) + 1 ≤ (s₀ : ℤ) + 1 from le_rfl, rfl⟩
    obtain ⟨z, hz, hze⟩ := h0S
    dsimp only [Set.mem_ofPred_eq] at hz
    have := encode_injective hze
    omega
  have hC0_inf : E(C0.1).Infinite := by
    have hsub : (fun k : ℕ ↦ encode (-(k : ℤ))) '' Set.univ ⊆ V(C0.1) := by
      rintro _ ⟨k, -, rfl⟩
      exact ((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff (hvH _)).mpr
        (reachable_le_deleteEdges_double hzero' F rfl (-(k : ℤ)) (by omega))
    have hinj : Function.Injective (fun k : ℕ ↦ encode (-(k : ℤ))) :=
      fun a b h ↦ by have := encode_injective h; omega
    exact C0.2.connected.infinite_edgeSet_of_infinite_vertexSet
      ((Set.infinite_univ.image hinj.injOn).mono hsub)
  have hC1_inf : E(C1.1).Infinite := by
    have hreach1 : ∀ k : ℕ,
        (G.deleteEdges F).Reachable v₀ (encode (((s₀ + 1 + k : ℕ) : ℤ))) := fun k ↦ by
      induction k with
      | zero => simpa [v₀] using Graph.Reachable.refl (G := G.deleteEdges F) (hvH v₀)
      | succ k ih =>
        refine ih.trans (Graph.IsLink.reachable (e := (s(encode ((s₀ + 1 + k : ℕ) : ℤ),
          encode ((s₀ + 1 + (k + 1) : ℕ) : ℤ)), 0)) ?_)
        refine (M.deleteEdges_isLink_iff F).mpr ⟨rfl, ?_, ?_⟩
        · rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode]
          exact eulerTwoEndsMultZ_pos_succ x e (s₀ + 1 + k)
        · dsimp only [F, e₀, e₁]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
            first
            | (have := encode_injective h1a; omega)
            | (have := encode_injective h1b; omega)
    have hsub : (fun k : ℕ ↦ encode (((s₀ + 1 + k : ℕ) : ℤ))) '' Set.univ ⊆ V(C1.1) := by
      rintro _ ⟨k, -, rfl⟩
      exact ((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff (hvH _)).mpr
        (hreach1 k)
    have hinj : Function.Injective (fun k : ℕ ↦ encode (((s₀ + 1 + k : ℕ) : ℤ))) :=
      fun a b h ↦ by have := encode_injective h; omega
    exact C1.2.connected.infinite_edgeSet_of_infinite_vertexSet
      ((Set.infinite_univ.image hinj.injOn).mono hsub)
  have hinj2 : Function.Injective
      (fun b : Bool ↦ if b then (⟨C0, hC0_inf⟩ : {C : (G.deleteEdges F).ConnectedComponent //
        E(C.1).Infinite}) else ⟨C1, hC1_inf⟩) := by
    intro b₁ b₂ heq; cases b₁ <;> cases b₂
    · rfl
    · exact absurd (Subtype.mk.inj heq).symm hne01
    · exact absurd (Subtype.mk.inj heq) hne01
    · rfl
  have hge2 : (2 : ℕ∞) ≤ G.infCompCount F := by
    rw [Graph.infCompCount_def]
    calc (2 : ℕ∞) = ENat.card Bool := by simp
      _ ≤ _ := ENat.card_le_card_of_injective hinj2
  rw [h1] at hge2
  exact absurd hge2 (by decide)

private lemma edgeCut_pos_bridge {x : ℕ → ℕ → ℕ} {e sStar : ℕ} (hsStar : 1 ≤ sStar)
    (h1 : ∀ s ≥ sStar, x e s = 1) (t : ℕ) :
    (eulerTwoEndsMulti x e).toGraph.edgeCut (encode '' {z : ℤ | (sStar + t + 1 : ℤ) ≤ z}) =
      {(s(encode ((sStar + t : ℕ) : ℤ), encode ((sStar + t + 1 : ℕ) : ℤ)), 0)} := by
  let M := eulerTwoEndsMulti x e
  let ep : MultiEdge := (s(encode ((sStar + t : ℕ) : ℤ), encode ((sStar + t + 1 : ℕ) : ℤ)), 0)
  have hmult1 : M.mult (encode ((sStar + t : ℕ) : ℤ)) (encode ((sStar + t + 1 : ℕ) : ℤ)) = 1 := by
    dsimp only [M]
    rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode,
      eulerTwoEndsMultZ,
      show ((sStar + t + 1 : ℕ) : ℤ) = ((sStar + t : ℕ) : ℤ) + 1 by push_cast; omega,
      dirMultZ_pos_succ _ _ (by omega : (0 : ℤ) < ((sStar + t : ℕ) : ℤ)),
      dirMultZ_pos_eq_zero _ _ (by omega : (0 : ℤ) < ((sStar + t : ℕ) : ℤ) + 1)
        (by omega) (by omega) (by omega), add_zero]
    have hto : ((sStar + t : ℕ) : ℤ).toNat = sStar + t := by omega
    rw [hto, h1 (sStar + t) (by omega), ite_eq_right (by decide)]
  ext p
  simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, hl, huS, hvS⟩
    obtain ⟨a, ha, rfl⟩ := huS
    dsimp only [Set.mem_ofPred_eq] at ha
    have hb : Denumerable.ofNat ℤ v < (sStar + t + 1 : ℤ) := by
      by_contra hge
      exact hvS ⟨Denumerable.ofNat ℤ v, not_lt.mp hge, Denumerable.encode_ofNat v⟩
    set b := Denumerable.ofNat ℤ v
    have hpos : 0 < eulerTwoEndsMultZ x e a b := by
      have h := (M.toGraph_isLink.mp hl).2
      rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode] at h
      exact lt_of_le_of_lt (Nat.zero_le _) h
    have hab : a = (sStar + t + 1 : ℕ) ∧ b = (sStar + t : ℕ) := by
      have ha_pos : 0 < a := by omega
      have hsame : x e a.toNat = x e (a.toNat - 1) := by
        rw [h1 a.toNat (by omega), h1 (a.toNat - 1) (by omega)]
      by_contra hne
      apply Nat.ne_of_gt hpos
      by_cases hb1 : b = a - 1
      · exfalso; apply hne; exact ⟨by omega, by omega⟩
      by_cases hb2 : b = a + 1
      · omega
      by_cases hb3 : b = -a
      · rw [hb3]; exact eulerTwoEndsMultZ_pos_neg_eq_zero_of_same x e ha_pos hsame
      by_cases hb4 : b = -a - 1
      · rw [hb4]; exact eulerTwoEndsMultZ_pos_neg_sub_eq_zero_of_same x e ha_pos hsame
      exact eulerTwoEndsMultZ_eq_zero_of_not_mem x e hb1 hb2 hb3 hb4
    have hp1 : p.1 = ep.1 := by
      have h := (M.toGraph_isLink.mp hl).1
      rw [show v = encode b from (Denumerable.encode_ofNat (α := ℤ) v).symm,
        hab.1, hab.2] at h
      exact h.trans Sym2.eq_swap
    have hp2 : p.2 = 0 := by
      have h := (M.toGraph_isLink.mp hl).2
      have hv_eq : v = encode ((sStar + t : ℕ) : ℤ) := by
        rw [← Denumerable.encode_ofNat (α := ℤ) v]
        change encode b = encode ((sStar + t : ℕ) : ℤ)
        rw [hab.2]
      rw [hv_eq, show encode a = encode ((sStar + t + 1 : ℕ) : ℤ) by rw [hab.1],
        M.mult_symm, hmult1] at h
      omega
    exact Prod.ext hp1 hp2
  · rintro rfl
    refine ⟨encode ((sStar + t + 1 : ℕ) : ℤ), encode ((sStar + t : ℕ) : ℤ), ?_,
      ⟨(sStar + t + 1 : ℕ), by dsimp only [Set.mem_ofPred_eq]; omega, rfl⟩, ?_⟩
    · exact M.toGraph_isLink.mpr
        ⟨Sym2.eq_swap, by rw [M.mult_symm, hmult1]; exact Nat.zero_lt_one⟩
    · rintro ⟨w, hw, hweq⟩
      dsimp only [Set.mem_ofPred_eq] at hw
      have := encode_injective hweq
      omega

private lemma edgeCut_neg_bridge {x : ℕ → ℕ → ℕ} {e sStar : ℕ} (hsStar : 1 ≤ sStar)
    (hprev : x e (sStar - 1) = 0) (h1 : ∀ s ≥ sStar, x e s = 1) (t : ℕ) :
    (eulerTwoEndsMulti x e).toGraph.edgeCut (encode '' {z : ℤ | z ≤ -(sStar + t + 1 : ℤ)}) =
      {if t = 0 then (s(encode (sStar : ℤ), encode (-((sStar + 1 : ℕ) : ℤ))), 0)
       else (s(encode (-((sStar + t : ℕ) : ℤ)), encode (-((sStar + t + 1 : ℕ) : ℤ))), 0)} := by
  let M := eulerTwoEndsMulti x e
  let ep : MultiEdge :=
    if t = 0 then (s(encode (sStar : ℤ), encode (-((sStar + 1 : ℕ) : ℤ))), 0)
    else (s(encode (-((sStar + t : ℕ) : ℤ)), encode (-((sStar + t + 1 : ℕ) : ℤ))), 0)
  have hmult1_0 : t = 0 →
      M.mult (encode (sStar : ℤ)) (encode (-((sStar + 1 : ℕ) : ℤ))) = 1 := fun _ ↦ by
    dsimp only [M]
    rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode,
      eulerTwoEndsMultZ, show (-((sStar + 1 : ℕ) : ℤ)) = -(sStar : ℤ) - 1 by push_cast; omega,
      dirMultZ_pos_neg_sub _ _ (by omega : (0 : ℤ) < (sStar : ℤ)),
      dirMultZ_neg_eq_zero _ _ (by omega : -(sStar : ℤ) - 1 < 0) (by omega), add_zero]
    have hto : (sStar : ℤ).toNat = sStar := by omega
    rw [hto, h1 sStar le_rfl, hprev, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hmult1_pos : t ≠ 0 →
      M.mult (encode (-((sStar + t : ℕ) : ℤ))) (encode (-((sStar + t + 1 : ℕ) : ℤ))) = 1 :=
    fun ht ↦ by
    dsimp only [M]
    rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode,
      eulerTwoEndsMultZ,
      show (-((sStar + t + 1 : ℕ) : ℤ)) = -((sStar + t : ℕ) : ℤ) - 1 by push_cast; omega,
      dirMultZ_neg_pred _ _ (by omega : -((sStar + t : ℕ) : ℤ) < 0),
      dirMultZ_neg_eq_zero _ _ (by omega : -((sStar + t : ℕ) : ℤ) - 1 < 0) (by omega), add_zero]
    have hto : (-(-((sStar + t : ℕ) : ℤ))).toNat = sStar + t := by omega
    have hsame : x e (sStar + t) = x e (sStar + t - 1) :=
      (h1 _ (by omega)).trans (h1 _ (by omega)).symm
    rw [hto, ite_eq_left hsame, h1 (sStar + t) (by omega), ite_eq_right (by decide)]
  ext p
  simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, hl, huS, hvS⟩
    obtain ⟨a, ha, rfl⟩ := huS
    dsimp only [Set.mem_ofPred_eq] at ha
    have hb : -(sStar + t + 1 : ℤ) < Denumerable.ofNat ℤ v := by
      by_contra hle
      exact hvS ⟨Denumerable.ofNat ℤ v, not_lt.mp hle, Denumerable.encode_ofNat v⟩
    set b := Denumerable.ofNat ℤ v
    have hpos : 0 < eulerTwoEndsMultZ x e a b := by
      have h := (M.toGraph_isLink.mp hl).2
      rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode] at h
      exact lt_of_le_of_lt (Nat.zero_le _) h
    have hab : (t = 0 ∧ a = -((sStar + 1 : ℕ) : ℤ) ∧ b = (sStar : ℤ)) ∨
        (t ≠ 0 ∧ a = -((sStar + t + 1 : ℕ) : ℤ) ∧ b = -((sStar + t : ℕ) : ℤ)) := by
      by_cases hb1 : b = a - 1
      · omega
      by_cases hb2 : b = a + 1
      · have hne0 : t ≠ 0 := fun ht0 ↦ by
          have hb_eq : b = -(sStar : ℤ) := by omega
          have hzero : eulerTwoEndsMultZ x e a b = 0 := by
            rw [show a = b - 1 by omega, eulerTwoEndsMultZ,
              dirMultZ_neg_eq_zero _ _ (by omega : b - 1 < 0) (by omega),
              dirMultZ_neg_pred _ _ (by omega : b < 0), zero_add]
            have hto : (-b).toNat = sStar := by omega
            rw [hto, h1 sStar le_rfl, hprev, ite_eq_right (by decide)]
          omega
        exact .inr ⟨hne0, by omega, by omega⟩
      by_cases hb3 : b = -a
      · exfalso
        have hb_pos : 0 < b := by omega
        have hsame : x e b.toNat = x e (b.toNat - 1) := by
          rw [h1 b.toNat (by omega), h1 (b.toNat - 1) (by omega)]
        have hzero : eulerTwoEndsMultZ x e a b = 0 := by
          rw [eulerTwoEndsMultZ_symm, show a = -b by omega]
          exact eulerTwoEndsMultZ_pos_neg_eq_zero_of_same x e hb_pos hsame
        omega
      by_cases hb4 : b = -a - 1
      · by_cases hbs : b = (sStar : ℤ)
        · exact .inl ⟨by omega, by omega, hbs⟩
        · exfalso
          have hb_pos : 0 < b := by omega
          have hsame : x e b.toNat = x e (b.toNat - 1) := by
            rw [h1 b.toNat (by omega), h1 (b.toNat - 1) (by omega)]
          have hzero : eulerTwoEndsMultZ x e a b = 0 := by
            rw [eulerTwoEndsMultZ_symm, show a = -b - 1 by omega]
            exact eulerTwoEndsMultZ_pos_neg_sub_eq_zero_of_same x e hb_pos hsame
          omega
      · exfalso
        exact Nat.ne_of_gt hpos (eulerTwoEndsMultZ_eq_zero_of_not_mem x e hb1 hb2 hb3 hb4)
    rcases hab with ⟨ht0, ha_eq, hb_eq⟩ | ⟨ht0, ha_eq, hb_eq⟩
    · have hp1 : p.1 = ep.1 := by
        have h := (M.toGraph_isLink.mp hl).1
        rw [show v = encode b from (Denumerable.encode_ofNat (α := ℤ) v).symm,
          ha_eq, hb_eq] at h
        simpa [ep, ht0] using h.trans Sym2.eq_swap
      have hp2 : p.2 = ep.2 := by
        have h := (M.toGraph_isLink.mp hl).2
        have hv_eq : v = encode (sStar : ℤ) := by
          rw [← Denumerable.encode_ofNat (α := ℤ) v]
          change encode b = encode (sStar : ℤ)
          rw [hb_eq]
        rw [hv_eq, show encode a = encode (-((sStar + 1 : ℕ) : ℤ)) by rw [ha_eq],
          M.mult_symm, hmult1_0 ht0] at h
        have hp20 : p.2 = 0 := by omega
        simp [ep, ht0, hp20]
      exact Prod.ext hp1 hp2
    · have hp1 : p.1 = ep.1 := by
        have h := (M.toGraph_isLink.mp hl).1
        rw [show v = encode b from (Denumerable.encode_ofNat (α := ℤ) v).symm,
          ha_eq, hb_eq] at h
        simpa [ep, ht0] using h.trans Sym2.eq_swap
      have hp2 : p.2 = ep.2 := by
        have h := (M.toGraph_isLink.mp hl).2
        have hv_eq : v = encode (-((sStar + t : ℕ) : ℤ)) := by
          rw [← Denumerable.encode_ofNat (α := ℤ) v]
          change encode b = encode (-((sStar + t : ℕ) : ℤ))
          rw [hb_eq]
        rw [hv_eq, show encode a = encode (-((sStar + t + 1 : ℕ) : ℤ)) by rw [ha_eq],
          M.mult_symm, hmult1_pos ht0] at h
        have hp20 : p.2 = 0 := by omega
        simp [ep, ht0, hp20]
      exact Prod.ext hp1 hp2
  · rintro rfl
    by_cases ht0 : t = 0
    · refine ⟨encode (-((sStar + 1 : ℕ) : ℤ)), encode (sStar : ℤ), ?_,
        ⟨-((sStar + 1 : ℕ) : ℤ), by dsimp only [Set.mem_ofPred_eq]; omega, rfl⟩, ?_⟩
      · simp only [ht0, ↓reduceIte]
        exact M.toGraph_isLink.mpr
          ⟨Sym2.eq_swap, by rw [M.mult_symm, hmult1_0 ht0]; exact Nat.zero_lt_one⟩
      · rintro ⟨w, hw, hweq⟩
        dsimp only [Set.mem_ofPred_eq] at hw
        have := encode_injective hweq
        omega
    · refine ⟨encode (-((sStar + t + 1 : ℕ) : ℤ)), encode (-((sStar + t : ℕ) : ℤ)), ?_,
        ⟨-((sStar + t + 1 : ℕ) : ℤ), by dsimp only [Set.mem_ofPred_eq]; omega, rfl⟩, ?_⟩
      · simp only [ht0, ↓reduceIte]
        exact M.toGraph_isLink.mpr
          ⟨Sym2.eq_swap, by rw [M.mult_symm, hmult1_pos ht0]; exact Nat.zero_lt_one⟩
      · rintro ⟨w, hw, hweq⟩
        dsimp only [Set.mem_ofPred_eq] at hw
        have := encode_injective hweq
        omega

private lemma hasTwoWayEulerianTrail_of_one_limit {x : ℕ → ℕ → ℕ} {e : ℕ}
    (hx0 : x e 0 = 0) (hx01 : ∀ s, x e s = 0 ∨ x e s = 1)
    (hone : ∃ S, ∀ s ≥ S, x e s = 1) :
    (eulerTwoEndsMulti x e).toGraph.HasTwoWayEulerianTrail := by
  classical
  let M := eulerTwoEndsMulti x e
  let G := M.toGraph
  have hconn : G.Connected := connected_eulerTwoEndsMulti x e
  have hloc : ∀ v ∈ V(G), (G.incidenceSet v).Finite :=
    fun v _ ↦ incidenceSet_finite_eulerTwoEndsMulti x e v
  have hEven : G.IsEven := isEven_eulerTwoEndsMulti x e hx0 hx01
  obtain ⟨S, hS⟩ := hone
  let zeros : Finset ℕ := (Finset.range (S + 2)).filter (fun t ↦ x e t = 0)
  have h0_mem : 0 ∈ zeros := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx0⟩
  let m : ℕ := zeros.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ zeros := Finset.max'_mem zeros ⟨0, h0_mem⟩
  have hm_lt : m < S + 1 := by
    have hlt2 : m < S + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    by_contra hge
    have heq : m = S + 1 := by omega
    have hx_eq : x e (S + 1) = 0 := heq ▸ (Finset.mem_filter.mp hm_mem).2
    have hx_one : x e (S + 1) = 1 := hS (S + 1) (by omega)
    omega
  let sStar : ℕ := m + 1
  have hsStar : 1 ≤ sStar := by omega
  have hprev : x e (sStar - 1) = 0 := (Finset.mem_filter.mp hm_mem).2
  have h1 : ∀ s ≥ sStar, x e s = 1 := fun s hs ↦ by
    by_cases hlt : s < S + 2
    · have hnot : s ∉ zeros := fun hmem ↦ by
        have hle := Finset.le_max' zeros s hmem
        omega
      simp only [zeros, Finset.mem_filter, Finset.mem_range, hlt, true_and] at hnot
      rcases hx01 s with h0 | h1'
      · exact absurd h0 hnot
      · exact h1'
    · exact hS s (by omega)
  have hend : G.edgeEndCount = 2 := by
    rw [← M.ends_def]
    exact ends_eulerTwoEndsMulti_eq_two x e ⟨sStar,
      fun s hs ↦ (h1 s hs).trans (h1 sStar le_rfl).symm⟩
  rw [Graph.hasTwoWayEulerianTrail_iff_of_locallyFinite hconn hloc, hend]
  refine ⟨Set.to_countable _, hEven, .inr rfl, fun F hFE hFfin hFeven ↦ ?_⟩
  let HF := G.edgeInduce F
  have _ : Finite V(HF) := (G.finite_vertexSet_edgeInduce hFfin).to_subtype
  have _ : Finite E(HF) := (G.finite_edgeSet_edgeInduce hFfin).to_subtype
  have hnotF_of_cut : ∀ (T : Set ℕ) (ep : MultiEdge), G.edgeCut T = {ep} → ep ∉ F := by
    intro T ep hcut hepF
    have hsub : {ep} ⊆ E(G) ∩ F :=
      Set.singleton_subset_iff.mpr ⟨G.edgeCut_subset_edgeSet (hcut ▸ Set.mem_singleton ep), hepF⟩
    have hcutHF : HF.edgeCut T = {ep} := by
      rw [Graph.IsSubgraph.edgeCut_eq_inter (G.edgeInduce_le F), Graph.edgeSet_edgeInduce,
        hcut, Set.inter_eq_right.mpr hsub]
    have hev := HF.isEven_iff_forall_even_ncard_edgeCut.mp hFeven T
    rw [hcutHF, Set.ncard_singleton] at hev
    exact Nat.not_even_one hev
  let ePos : ℕ → MultiEdge := fun t ↦
    (s(encode ((sStar + t : ℕ) : ℤ), encode ((sStar + t + 1 : ℕ) : ℤ)), 0)
  let eNeg : ℕ → MultiEdge := fun t ↦
    if t = 0 then (s(encode (sStar : ℤ), encode (-((sStar + 1 : ℕ) : ℤ))), 0)
    else (s(encode (-((sStar + t : ℕ) : ℤ)), encode (-((sStar + t + 1 : ℕ) : ℤ))), 0)
  have hePos_notF : ∀ t, ePos t ∉ F := fun t ↦
    hnotF_of_cut _ (ePos t) (edgeCut_pos_bridge hsStar h1 t)
  have heNeg_notF : ∀ t, eNeg t ∉ F := fun t ↦
    hnotF_of_cut _ (eNeg t) (edgeCut_neg_bridge hsStar hprev h1 t)
  let v₀ := encode (sStar : ℤ)
  let H := G.deleteEdges F
  have hvH : ∀ u : ℕ, u ∈ V(H) := fun u ↦ by
    rw [mem_delM_verts, eulerTwoEndsMulti_verts]; exact Set.mem_univ u
  have hreachPos : ∀ t : ℕ, H.Reachable v₀ (encode ((sStar + t : ℕ) : ℤ)) := fun t ↦ by
    induction t with
    | zero => simpa [v₀] using Graph.Reachable.refl (G := H) (hvH v₀)
    | succ t ih =>
      refine ih.trans (Graph.IsLink.reachable (e := ePos t) ?_)
      refine (M.deleteEdges_isLink_iff F).mpr ⟨rfl, ?_, hePos_notF t⟩
      rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode]
      exact eulerTwoEndsMultZ_pos_succ x e (sStar + t)
  have hreachNeg : ∀ t : ℕ, H.Reachable v₀ (encode (-((sStar + 1 + t : ℕ) : ℤ))) := fun t ↦ by
    induction t with
    | zero =>
      refine Graph.IsLink.reachable (e := eNeg 0) ?_
      refine (M.deleteEdges_isLink_iff F).mpr ⟨by simp [eNeg, v₀], ?_, heNeg_notF 0⟩
      rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode]
      refine eulerTwoEndsMultZ_pos_neg_diff x e sStar hsStar ?_
      rw [h1 sStar le_rfl, hprev]; decide
    | succ t ih =>
      refine ih.trans (Graph.IsLink.reachable (e := eNeg (t + 1)) ?_)
      have heNeg_eq : eNeg (t + 1) = (s(encode (-((sStar + 1 + t : ℕ) : ℤ)),
          encode (-((sStar + 1 + (t + 1) : ℕ) : ℤ))), 0) := by
        simp only [eNeg, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show sStar + (t + 1) = sStar + 1 + t by omega,
          show sStar + 1 + t + 1 = sStar + 1 + (t + 1) by omega]
      refine (M.deleteEdges_isLink_iff F).mpr ⟨by simp [heNeg_eq], ?_, heNeg_notF (t + 1)⟩
      rw [eulerTwoEndsMulti_mult, Denumerable.ofNat_encode, Denumerable.ofNat_encode]
      exact eulerTwoEndsMultZ_pos_neg_same x e (sStar + 1 + t) (by omega)
        ((h1 _ (by omega)).trans (h1 _ (by omega)).symm)
  let C₀ := H.connectedComponentOf v₀ (hvH _)
  have hDiffFin : (V(H) \ V(C₀.1)).Finite := by
    refine ((Finset.Icc (-(sStar : ℤ)) (sStar : ℤ)).image encode).finite_toSet.subset fun u hu ↦ ?_
    rw [Set.mem_sdiff] at hu
    set z := Denumerable.ofNat ℤ u
    have hueq : encode z = u := Denumerable.encode_ofNat u
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ?_, hueq⟩)
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    apply hu.2
    rw [H.mem_vertexSet_connectedComponentOf_iff (hvH _), ← hueq]
    rcases hnot with hlt | hgt
    · have hz_eq : z = -((sStar + 1 + ((-z).toNat - (sStar + 1)) : ℕ) : ℤ) := by omega
      rw [hz_eq]
      exact hreachNeg _
    · have hz_eq : z = ((sStar + (z.toNat - sStar) : ℕ) : ℤ) := by omega
      rw [hz_eq]
      exact hreachPos _
  have hC₀_inf : E(C₀.1).Infinite := by
    have hsub : (fun t : ℕ ↦ encode ((sStar + t : ℕ) : ℤ)) '' Set.univ ⊆ V(C₀.1) := by
      rintro _ ⟨t, -, rfl⟩
      exact (H.mem_vertexSet_connectedComponentOf_iff (hvH _)).mpr (hreachPos t)
    have hinj : Function.Injective (fun t : ℕ ↦ encode ((sStar + t : ℕ) : ℤ)) :=
      fun a b h ↦ by have := encode_injective h; omega
    exact C₀.2.connected.infinite_edgeSet_of_infinite_vertexSet
      ((Set.infinite_univ.image hinj.injOn).mono hsub)
  have hlocH : ∀ x ∈ V(H), (H.incidenceSet x).Finite := fun x hx ↦
    (hloc x (Graph.vertexSet_deleteEdges _ _ ▸ hx)).subset fun _ he ↦
      (G.mem_incidenceSet x _).mpr (((H.mem_incidenceSet x _).mp he).mono Graph.deleteEdges_le)
  have _ : Subsingleton {C : H.ConnectedComponent // E(C.1).Infinite} := by
    have heq : ∀ C : H.ConnectedComponent, E(C.1).Infinite → C = C₀ := fun C hCinf ↦ by
      by_contra hne
      exact Graph.infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite (fun u hu ↦
        (hlocH u (C.2.le.vertexSet_mono hu)).subset fun _ he ↦
          (H.mem_incidenceSet u _).mpr (((C.1.mem_incidenceSet u _).mp he).mono C.2.le))
        hCinf (hDiffFin.subset fun v hv ↦ ⟨C.2.le.vertexSet_mono hv,
          fun hv0 ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem hv hv0)⟩)
    exact ⟨fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ Subtype.ext ((heq C₁ h₁).trans (heq C₂ h₂).symm)⟩
  have hEinf : E(G).Infinite :=
    hconn.infinite_edgeSet_of_infinite_vertexSet
      (by dsimp only [G, M]; rw [M.vertexSet_toGraph,
        eulerTwoEndsMulti_verts]; exact Set.infinite_univ)
  exact le_antisymm (by rw [Graph.infCompCount_def]; exact ENat.card_le_one)
    (hconn.one_le_infCompCount hEinf hFfin)

/-- Exact characterization of two-way Eulerian trails in `eulerTwoEndsMulti x e` when `x` is a
padded $\{0, 1\}$-approximation to `X : Set ℕ`. -/
theorem hasTwoWayEulerianTrail_eulerTwoEndsMulti_iff {X : Set ℕ} {x : ℕ → ℕ → ℕ} {e : ℕ}
    (hx0 : x e 0 = 0) (hx01 : ∀ s, x e s = 0 ∨ x e s = 1)
    (hlim : ∃ S, ∀ s ≥ S, (x e s = 1 ↔ e ∈ X)) :
    (eulerTwoEndsMulti x e).toGraph.HasTwoWayEulerianTrail ↔ e ∈ X := by
  obtain ⟨S, hS⟩ := hlim
  constructor
  · intro htwo
    by_contra heX
    refine not_hasTwoWayEulerianTrail_of_not_mem ⟨S, fun s hs ↦ ?_⟩ htwo
    rcases hx01 s with h0 | h1
    · exact h0
    · exact absurd ((hS s hs).mp h1) heX
  · intro heX
    exact hasTwoWayEulerianTrail_of_one_limit hx0 hx01 ⟨S, fun s hs ↦ (hS s hs).mpr heX⟩

/-- **Theorem 5.5 (`\label{thm:hardness-e_2-2fin}`, $\Delta_2^0$ lower bound)**: Every $\Delta_2^0$
set `X : Set ℕ` is realized as `{e | (F e).toGraph.HasTwoWayEulerianTrail}` for a uniformly highly
computable family `(F e)_{e ∈ ℕ}` of connected two-ended multigraphs with countable edge sets. -/
theorem exists_twoEnded_twoWayEulerian_iff_mem_of_isDelta_two {X : Set ℕ}
    (hX : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ X)) :
    ∃ F : ℕ → NatMultiGraph,
      IsUniformlyHighlyComputableMulti F ∧
      (∀ e, (F e).toGraph.Connected) ∧
      (∀ e, E((F e).toGraph).Countable) ∧
      (∀ e, (F e).ends = 2) ∧
      (∀ e, (F e).toGraph.HasTwoWayEulerianTrail ↔ e ∈ X) := by
  obtain ⟨f, hfcomp, hf01, hflim⟩ := (shoenfield_limit_lemma X).mp hX
  let x : ℕ → ℕ → ℕ := fun e s ↦ if s = 0 then 0 else f e (s - 1)
  have hx_comp : Computable fun p : ℕ × ℕ ↦ x p.1 p.2 := by
    have hb : Computable fun p : ℕ × ℕ ↦ decide (p.2 = 0) :=
      (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide.to_comp
    have hf' : Computable fun p : ℕ × ℕ ↦ f p.1 (p.2 - 1) :=
      (hfcomp.comp (Primrec.pred.to_comp.comp Computable.snd) Computable.fst).of_eq
        fun p ↦ by simp [Nat.pred_eq_sub_one]
    refine (Computable.cond hb (Computable.const 0) hf').of_eq fun ⟨e, s⟩ ↦ ?_
    simp [x, Bool.cond_eq_ite]
  refine ⟨eulerTwoEndsMulti x, isUniformlyHighlyComputableMulti_eulerTwoEndsMulti hx_comp,
    fun e ↦ connected_eulerTwoEndsMulti x e, fun _ ↦ Set.to_countable _,
    fun e ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨_, S, hS⟩ := hflim e
    refine ends_eulerTwoEndsMulti_eq_two x e ⟨S + 1, fun s hs ↦ ?_⟩
    have h1 := hS (s - 1) (by omega)
    have h2 := hS S (le_rfl)
    have hs0 : s ≠ 0 := by omega
    have hS0 : S + 1 ≠ 0 := by omega
    simp only [x, hs0, hS0, ↓reduceIte, Nat.add_sub_cancel]
    rcases hf01 e (s - 1) with ha0 | ha1 <;> rcases hf01 e S with hb0 | hb1
    · rw [ha0, hb0]
    · exact absurd (h1.mpr (h2.mp hb1)) (by omega)
    · exact absurd (h2.mpr (h1.mp ha1)) (by omega)
    · rw [ha1, hb1]
  · obtain ⟨_, S, hS⟩ := hflim e
    refine hasTwoWayEulerianTrail_eulerTwoEndsMulti_iff (by simp [x]) (fun s ↦ ?_)
      ⟨S + 1, fun s hs ↦ ?_⟩
    · by_cases hs0 : s = 0
      · simp [x, hs0]
      · simp [x, hs0, hf01 e (s - 1)]
    · have hs0 : s ≠ 0 := by omega
      simpa [x, hs0] using hS (s - 1) (by omega)

/-- **Theorem 5.5 (`\label{thm:hardness-e_2-2fin}`, full characterization)**:
1. For every uniformly highly computable family `(F e)` of connected two-ended multigraphs with
   countable edge sets, `{e | (F e).toGraph.HasTwoWayEulerianTrail}` is $\Delta_2^0$.
2. Conversely, every $\Delta_2^0$ set `X : Set ℕ` is realized as
   `{e | (F e).toGraph.HasTwoWayEulerianTrail}` for such a family `(F e)`. -/
theorem theorem_5_5_two_way_eulerian_two_ends :
    (∀ (F : ℕ → NatMultiGraph), IsUniformlyHighlyComputableMulti F →
      (∀ e, (F e).toGraph.Connected) → (∀ e, E((F e).toGraph).Countable) →
      (∀ e, (F e).ends = 2) →
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2
        (fun e ↦ (F e).toGraph.HasTwoWayEulerianTrail)) ∧
    (∀ (X : Set ℕ), TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ X) →
      ∃ F : ℕ → NatMultiGraph,
        IsUniformlyHighlyComputableMulti F ∧
        (∀ e, (F e).toGraph.Connected) ∧
        (∀ e, E((F e).toGraph).Countable) ∧
        (∀ e, (F e).ends = 2) ∧
        (∀ e, (F e).toGraph.HasTwoWayEulerianTrail ↔ e ∈ X)) :=
  ⟨fun _ hF hconn hcount hends ↦
      isDelta_two_twoWayEulerian_of_ends_eq_two hF hconn hcount hends,
    fun _ hX ↦ exists_twoEnded_twoWayEulerian_iff_mem_of_isDelta_two hX⟩

end TwoEndsAndCharacterization

end Papers.arxiv_2409_03113


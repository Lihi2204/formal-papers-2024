module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Bökler, Markus Chimani, Henning
   Jasper, Mirko H. Wagner, "Exact Minimum Weight Spanners via Column Generation",
   arXiv:2406.19164 (v1), https://arxiv.org/abs/2406.19164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19164.PolyhedralComparison

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subdivided `K_5` Graph, Distances, `D_5` Automorphisms, and Non-Mandatory Arcs

Construction and structural properties of the 10-vertex graph `subdividedK5` obtained from
`K_5` by subdividing every edge of a Hamiltonian 5-cycle once, under standard Lean axioms:

1. **Graph and edge partition**: `subdividedK5Adj`, `subdividedK5`, `subdividedK5_adj`,
   `cEdges` (the 10 cycle edges), `chordEdges` (the 5 chord edges), `subdividedK5_edgeFinset_eq`,
   `cEdges_card`, `chordEdges_card`, and `disjoint_cEdges_chordEdges`.
2. **Connectivity and exact distances**: `hasWalkExact`, `subdividedK5Dist`,
   `subdividedK5_preconnected`, `subdividedK5_dist_eq`, and `subdividedK5_weightedDist_eq`.
3. **Dihedral `D_5` automorphism group**: `subK5RotFun`, `subK5ReflFun`, `subK5Rot`,
   `subK5Refl`, `subK5RotPow`, `subK5D5`, and invariance of `cEdges` and `chordEdges` under
   `D_5`.
4. **Absence of mandatory arcs at `α = 5`**: `subdividedK5_no_mandatory_dirs`.

## Source correspondence

Formalizes the subdivided-`K_5` witness graph in Section 4 (lines 410–415) of
`paper.tex` (`arXiv:2406.19164v1`).
-/

public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

/-! ### Graph definition and edge-set partition -/

section GraphAndEdges

/-- Computable adjacency relation on `Fin 10` for `K_5` with one Hamiltonian cycle `C`
subdivided: vertices `0..4` form the `K_5` nodes (`0-5-1-6-2-7-3-8-4-9-0` is the 10-cycle `C`,
and `{i, (i + 2) % 5}` are the 5 chords). -/
@[expose] def subdividedK5Adj (u v : Fin 10) : Bool :=
  if u.val < 5 then
    if v.val < 5 then
      (u.val + 2) % 5 == v.val || (v.val + 2) % 5 == u.val
    else
      v.val == u.val + 5 || v.val == (u.val + 4) % 5 + 5
  else
    if v.val < 5 then
      u.val == v.val + 5 || u.val == (v.val + 4) % 5 + 5
    else false

private lemma subdividedK5Adj_symm :
    ∀ u v : Fin 10, subdividedK5Adj u v = subdividedK5Adj v u := by decide

private lemma subdividedK5Adj_loopless :
    ∀ u : Fin 10, subdividedK5Adj u u = false := by decide

/-- `subdividedK5 : SimpleGraph (Fin 10)`: unweighted `K_5` with Hamiltonian cycle
`0-5-1-6-2-7-3-8-4-9-0` subdivided once. -/
def subdividedK5 : SimpleGraph (Fin 10) where
  Adj u v := subdividedK5Adj u v = true
  symm := ⟨fun u v h ↦ by rwa [← subdividedK5Adj_symm u v]⟩
  loopless := ⟨fun u h ↦ by simp [subdividedK5Adj_loopless u] at h⟩

/-- Adjacency characterization for `subdividedK5`. -/
@[simp]
lemma subdividedK5_adj (u v : Fin 10) :
    subdividedK5.Adj u v ↔ subdividedK5Adj u v = true := Iff.rfl

/-- Decidability of adjacency in `subdividedK5`. -/
scoped instance instDecidableAdjSubdividedK5 : DecidableRel subdividedK5.Adj :=
  fun u v ↦ decidable_of_iff (subdividedK5Adj u v = true) (subdividedK5_adj u v).symm

/-- The 10 cycle edges `C` of `subdividedK5`: `0-5-1-6-2-7-3-8-4-9-0`. -/
@[expose] def cEdges : Finset (Sym2 (Fin 10)) :=
  {s(0, 5), s(5, 1), s(1, 6), s(6, 2), s(2, 7), s(7, 3), s(3, 8), s(8, 4), s(4, 9), s(9, 0)}

/-- Definitional expansion of `cEdges`. -/
lemma cEdges_def :
    cEdges = ({s(0, 5), s(5, 1), s(1, 6), s(6, 2), s(2, 7),
      s(7, 3), s(3, 8), s(8, 4), s(4, 9), s(9, 0)} : Finset (Sym2 (Fin 10))) := rfl

/-- The 5 chord edges `E \ C` of `subdividedK5`: `{i, (i + 2) % 5}`. -/
@[expose] def chordEdges : Finset (Sym2 (Fin 10)) :=
  {s(0, 2), s(1, 3), s(2, 4), s(3, 0), s(4, 1)}

/-- Definitional expansion of `chordEdges`. -/
lemma chordEdges_def :
    chordEdges = ({s(0, 2), s(1, 3), s(2, 4), s(3, 0), s(4, 1)} : Finset (Sym2 (Fin 10))) := rfl

/-- Exact partitioning of `subdividedK5.edgeFinset` into `cEdges` and `chordEdges`. -/
lemma subdividedK5_edgeFinset_eq : subdividedK5.edgeFinset = cEdges ∪ chordEdges := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, subdividedK5_adj, Finset.mem_union, cEdges,
      chordEdges, Finset.mem_insert, Finset.mem_singleton, subdividedK5Adj]
    fin_cases a <;> fin_cases b <;> decide

/-- `cEdges` contains exactly 10 cycle edges. -/
lemma cEdges_card : cEdges.card = 10 := by decide

/-- `chordEdges` contains exactly 5 chord edges. -/
lemma chordEdges_card : chordEdges.card = 5 := by decide

/-- The cycle edge set `cEdges` and chord edge set `chordEdges` are disjoint. -/
lemma disjoint_cEdges_chordEdges : Disjoint cEdges chordEdges := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  decide

end GraphAndEdges

/-! ### Connectivity and exact pairwise distances -/

section Distances

/-- Boolean check for a walk of exact length `k` from `u` to `v` in `subdividedK5`. -/
@[expose] def hasWalkExact : ℕ → Fin 10 → Fin 10 → Bool
  | 0, u, v => u == v
  | k + 1, u, v => (List.finRange 10).any fun z ↦ subdividedK5Adj u z && hasWalkExact k z v

/-- Exact pairwise distance table on `subdividedK5` (diameter 3). -/
@[expose] def subdividedK5Dist (u v : Fin 10) : ℕ :=
  if u == v then 0
  else if hasWalkExact 1 u v then 1
  else if hasWalkExact 2 u v then 2
  else 3

private lemma exists_walk_of_hasWalkExact :
    ∀ (hk : ℕ) (u v : Fin 10), hasWalkExact hk u v = true →
      ∃ p : subdividedK5.Walk u v, p.length = hk
  | 0, u, v, h => by
    have huv : u = v := by simpa [hasWalkExact] using h
    subst huv
    exact ⟨Walk.nil, rfl⟩
  | k + 1, u, v, h => by
    simp only [hasWalkExact, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨z, _, huz, hzv⟩ := h
    obtain ⟨q, hq⟩ := exists_walk_of_hasWalkExact k z v hzv
    exact ⟨Walk.cons ((subdividedK5_adj u z).mpr huz) q, by simp [hq]⟩

private lemma hasWalkExact_one_of_adj {u v : Fin 10} (h : subdividedK5.Adj u v) :
    hasWalkExact 1 u v = true := by
  simp only [hasWalkExact, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨v, List.mem_finRange v, (subdividedK5_adj u v).mp h, rfl⟩

private lemma hasWalkExact_two_of_adj {u z v : Fin 10}
    (h1 : subdividedK5.Adj u z) (h2 : subdividedK5.Adj z v) :
    hasWalkExact 2 u v = true := by
  simp only [hasWalkExact, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨z, List.mem_finRange z, (subdividedK5_adj u z).mp h1,
    v, List.mem_finRange v, (subdividedK5_adj z v).mp h2, rfl⟩

private lemma subdividedK5Dist_walk_exact :
    ∀ u v : Fin 10, hasWalkExact (subdividedK5Dist u v) u v = true := by decide

/-- `subdividedK5` is preconnected. -/
theorem subdividedK5_preconnected : subdividedK5.Preconnected := fun u v ↦
  ⟨(exists_walk_of_hasWalkExact (subdividedK5Dist u v) u v
    (subdividedK5Dist_walk_exact u v)).choose⟩

/-- Exact equality `subdividedK5.dist u v = subdividedK5Dist u v` for all `u, v : Fin 10`. -/
theorem subdividedK5_dist_eq (u v : Fin 10) :
    subdividedK5.dist u v = subdividedK5Dist u v := by
  obtain ⟨p₀, hp₀⟩ := exists_walk_of_hasWalkExact (subdividedK5Dist u v) u v
    (subdividedK5Dist_walk_exact u v)
  have hle : subdividedK5.dist u v ≤ subdividedK5Dist u v :=
    hp₀ ▸ subdividedK5.dist_le p₀
  obtain ⟨p, hp⟩ := (subdividedK5_preconnected u v).exists_walk_length_eq_dist
  have hge : subdividedK5Dist u v ≤ p.length := by
    match hlen : p.length with
    | 0 =>
      have huv : u = v := p.eq_of_length_eq_zero hlen
      simp [subdividedK5Dist, huv]
    | 1 =>
      match p with
      | .nil => simp at hlen
      | .cons huv .nil =>
        have h1 := hasWalkExact_one_of_adj huv
        dsimp only [subdividedK5Dist]
        split_ifs <;> omega
      | .cons _ (.cons _ _) => simp at hlen
    | 2 =>
      match p with
      | .nil => simp at hlen
      | .cons _ .nil => simp at hlen
      | .cons h1 (.cons h2 .nil) =>
        have hw2 := hasWalkExact_two_of_adj h1 h2
        dsimp only [subdividedK5Dist]
        split_ifs <;> omega
      | .cons _ (.cons _ (.cons _ _)) => simp at hlen
    | _ + 3 =>
      dsimp only [subdividedK5Dist]
      split_ifs <;> omega
  exact le_antisymm hle (hp ▸ hge)

/-- Exact evaluation of `subdividedK5.weightedDist (fun _ _ ↦ 1) u v`. -/
theorem subdividedK5_weightedDist_eq (u v : Fin 10) :
    subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) u v = (subdividedK5Dist u v : ℝ) := by
  rw [weightedDist_const_one_eq_dist (subdividedK5_preconnected u v), subdividedK5_dist_eq]

end Distances

/-! ### Dihedral `D_5` automorphisms and edge-class invariance -/

section Automorphisms

/-- `D_5` rotation map shifting both `0..4` and `5..9` cyclically by `+1 mod 5`. -/
@[expose] def subK5RotFun (u : Fin 10) : Fin 10 :=
  if u.val < 5 then ⟨(u.val + 1) % 5, by omega⟩
  else ⟨(u.val + 1) % 5 + 5, by omega⟩

private def subK5RotInvFun (u : Fin 10) : Fin 10 :=
  if u.val < 5 then ⟨(u.val + 4) % 5, by omega⟩
  else ⟨(u.val + 4) % 5 + 5, by omega⟩

private lemma subK5Rot_left_inv : ∀ u : Fin 10, subK5RotInvFun (subK5RotFun u) = u := by decide
private lemma subK5Rot_right_inv : ∀ u : Fin 10, subK5RotFun (subK5RotInvFun u) = u := by decide
private lemma subK5Rot_adj_iff :
    ∀ u v : Fin 10, subdividedK5Adj (subK5RotFun u) (subK5RotFun v) = subdividedK5Adj u v := by
  decide

/-- Cyclic rotation automorphism of `subdividedK5`. -/
def subK5Rot : subdividedK5 ≃g subdividedK5 where
  toFun := subK5RotFun
  invFun := subK5RotInvFun
  left_inv := subK5Rot_left_inv
  right_inv := subK5Rot_right_inv
  map_rel_iff' := by
    intro a b
    simp [subdividedK5_adj, subK5Rot_adj_iff]

/-- Evaluation of `subK5Rot` on vertices. -/
@[simp]
lemma subK5Rot_apply (u : Fin 10) : subK5Rot u = subK5RotFun u := by rfl

/-- Reflection map across `{0, 5, 1}` swapping `0 ↔ 1`, `2 ↔ 4`, `3 ↔ 3`, `5 ↔ 5`, `6 ↔ 9`,
`7 ↔ 8`. -/
@[expose] def subK5ReflFun (u : Fin 10) : Fin 10 :=
  if u.val < 5 then ⟨(6 - u.val) % 5, by omega⟩
  else ⟨(10 - u.val) % 5 + 5, by omega⟩

private lemma subK5Refl_involutive :
    ∀ u : Fin 10, subK5ReflFun (subK5ReflFun u) = u := by decide

private lemma subK5Refl_adj_iff :
    ∀ u v : Fin 10, subdividedK5Adj (subK5ReflFun u) (subK5ReflFun v) = subdividedK5Adj u v := by
  decide

/-- Reflection automorphism of `subdividedK5` mapping `(0, 5) ↦ (1, 5)`. -/
def subK5Refl : subdividedK5 ≃g subdividedK5 where
  toFun := subK5ReflFun
  invFun := subK5ReflFun
  left_inv := subK5Refl_involutive
  right_inv := subK5Refl_involutive
  map_rel_iff' := by
    intro a b
    simp [subdividedK5_adj, subK5Refl_adj_iff]

/-- Evaluation of `subK5Refl` on vertices. -/
@[simp]
lemma subK5Refl_apply (u : Fin 10) : subK5Refl u = subK5ReflFun u := by rfl

/-- Evaluation of `subK5Refl.symm` on vertices. -/
@[simp]
lemma subK5Refl_symm_apply (u : Fin 10) : subK5Refl.symm u = subK5ReflFun u := by rfl

/-- `n`-fold cyclic rotation automorphism of `subdividedK5`. -/
def subK5RotPow : ℕ → (subdividedK5 ≃g subdividedK5)
  | 0 => RelIso.refl _
  | n + 1 => (subK5RotPow n).trans subK5Rot

/-- Evaluation of `subK5RotPow n` on vertices as `n`-fold iteration of `subK5RotFun`. -/
@[simp]
lemma subK5RotPow_apply (n : ℕ) (u : Fin 10) :
    subK5RotPow n u = (subK5RotFun^[n]) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change subK5Rot (subK5RotPow n u) = (subK5RotFun^[n + 1]) u
    rw [subK5Rot_apply, ih, Function.iterate_succ_apply']

/-- Dihedral `D_5` automorphism of `subdividedK5`: optional reflection followed by `r` cyclic
rotations. -/
def subK5D5 (refl : Bool) (r : Fin 5) : subdividedK5 ≃g subdividedK5 :=
  if refl then subK5Refl.trans (subK5RotPow r.val) else subK5RotPow r.val

/-- Evaluation of `subK5D5 refl r` on vertices. -/
@[simp]
lemma subK5D5_apply (refl : Bool) (r : Fin 5) (u : Fin 10) :
    subK5D5 refl r u =
      if refl then (subK5RotFun^[r.val]) (subK5ReflFun u) else (subK5RotFun^[r.val]) u := by
  cases refl <;> simp [subK5D5]

/-- `cEdges` is invariant under the cyclic rotation `subK5Rot`. -/
lemma map_subK5Rot_mem_cEdges (e : Sym2 (Fin 10)) :
    Sym2.map subK5Rot e ∈ cEdges ↔ e ∈ cEdges := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, subK5Rot_apply, cEdges, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

/-- `cEdges` is invariant under the reflection `subK5Refl`. -/
lemma map_subK5Refl_mem_cEdges (e : Sym2 (Fin 10)) :
    Sym2.map subK5Refl e ∈ cEdges ↔ e ∈ cEdges := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, subK5Refl_apply, cEdges, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

/-- `chordEdges` is invariant under the cyclic rotation `subK5Rot`. -/
lemma map_subK5Rot_mem_chordEdges (e : Sym2 (Fin 10)) :
    Sym2.map subK5Rot e ∈ chordEdges ↔ e ∈ chordEdges := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, subK5Rot_apply, chordEdges, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

/-- `chordEdges` is invariant under the reflection `subK5Refl`. -/
lemma map_subK5Refl_mem_chordEdges (e : Sym2 (Fin 10)) :
    Sym2.map subK5Refl e ∈ chordEdges ↔ e ∈ chordEdges := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, subK5Refl_apply, chordEdges, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

/-- `cEdges` is invariant under `subK5RotPow n`. -/
lemma map_subK5RotPow_mem_cEdges (n : ℕ) (e : Sym2 (Fin 10)) :
    Sym2.map (subK5RotPow n) e ∈ cEdges ↔ e ∈ cEdges := by
  induction n with
  | zero =>
    have hid : Sym2.map (subK5RotPow 0) e = e := by
      induction e using Sym2.ind with | _ a b => rfl
    rw [hid]
  | succ n ih =>
    have hcomp : Sym2.map (subK5RotPow (n + 1)) e =
        Sym2.map subK5Rot (Sym2.map (subK5RotPow n) e) := by
      induction e using Sym2.ind with | _ a b => rfl
    rw [hcomp, map_subK5Rot_mem_cEdges, ih]

/-- `chordEdges` is invariant under `subK5RotPow n`. -/
lemma map_subK5RotPow_mem_chordEdges (n : ℕ) (e : Sym2 (Fin 10)) :
    Sym2.map (subK5RotPow n) e ∈ chordEdges ↔ e ∈ chordEdges := by
  induction n with
  | zero =>
    have hid : Sym2.map (subK5RotPow 0) e = e := by
      induction e using Sym2.ind with | _ a b => rfl
    rw [hid]
  | succ n ih =>
    have hcomp : Sym2.map (subK5RotPow (n + 1)) e =
        Sym2.map subK5Rot (Sym2.map (subK5RotPow n) e) := by
      induction e using Sym2.ind with | _ a b => rfl
    rw [hcomp, map_subK5Rot_mem_chordEdges, ih]

/-- `cEdges` is invariant under every dihedral automorphism `subK5D5 refl r`. -/
lemma map_subK5D5_mem_cEdges (refl : Bool) (r : Fin 5) (e : Sym2 (Fin 10)) :
    Sym2.map (subK5D5 refl r) e ∈ cEdges ↔ e ∈ cEdges := by
  cases refl
  · exact map_subK5RotPow_mem_cEdges r.val e
  · have hcomp : Sym2.map (subK5D5 true r) e =
        Sym2.map (subK5RotPow r.val) (Sym2.map subK5Refl e) := by
      induction e using Sym2.ind with | _ a b => rfl
    rw [hcomp, map_subK5RotPow_mem_cEdges, map_subK5Refl_mem_cEdges]

/-- `chordEdges` is invariant under every dihedral automorphism `subK5D5 refl r`. -/
lemma map_subK5D5_mem_chordEdges (refl : Bool) (r : Fin 5) (e : Sym2 (Fin 10)) :
    Sym2.map (subK5D5 refl r) e ∈ chordEdges ↔ e ∈ chordEdges := by
  cases refl
  · exact map_subK5RotPow_mem_chordEdges r.val e
  · have hcomp : Sym2.map (subK5D5 true r) e =
        Sym2.map (subK5RotPow r.val) (Sym2.map subK5Refl e) := by
      induction e using Sym2.ind with | _ a b => rfl
    rw [hcomp, map_subK5RotPow_mem_chordEdges, map_subK5Refl_mem_chordEdges]

end Automorphisms

/-! ### Absence of mandatory directed arcs at `α = 5` -/

section NoMandatoryArcs

private lemma walk_const_one_weight {V₀ : Type*} {G : SimpleGraph V₀} :
    ∀ {a b : V₀} (p : G.Walk a b), p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ)
  | _, _, .nil => by simp
  | _, _, .cons _ q => by simp [Walk.weight_cons, walk_const_one_weight q]; ring

private def edgeAtIdx (idx : Fin 15) : Fin 10 × Fin 10 :=
  match idx with
  | 0 => (0, 5) | 1 => (5, 1) | 2 => (1, 6) | 3 => (6, 2) | 4 => (2, 7)
  | 5 => (7, 3) | 6 => (3, 8) | 7 => (8, 4) | 8 => (4, 9) | 9 => (9, 0)
  | 10 => (0, 2) | 11 => (1, 3) | 12 => (2, 4) | 13 => (3, 0) | 14 => (4, 1)

private lemma exists_edgeAtIdx (i j : Fin 10) (h : subdividedK5.Adj i j) :
    ∃ idx : Fin 15, s(i, j) = s((edgeAtIdx idx).1, (edgeAtIdx idx).2) := by
  have he : s(i, j) ∈ cEdges ∪ chordEdges := by
    rw [← subdividedK5_edgeFinset_eq, mem_edgeFinset]
    exact h
  simp only [Finset.mem_union, cEdges, chordEdges, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with (h | h | h | h | h | h | h | h | h | h) | (h | h | h | h | h)
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩
  · exact ⟨6, h⟩
  · exact ⟨7, h⟩
  · exact ⟨8, h⟩
  · exact ⟨9, h⟩
  · exact ⟨10, h⟩
  · exact ⟨11, h⟩
  · exact ⟨12, h⟩
  · exact ⟨13, h⟩
  · exact ⟨14, h⟩

private def hasWalkAvoiding (a b : Fin 10) : ℕ → Fin 10 → Fin 10 → Bool
  | 0, u, v => u == v
  | k + 1, u, v => (List.finRange 10).any fun z ↦
      subdividedK5Adj u z && !((u == a && z == b) || (u == b && z == a)) &&
        hasWalkAvoiding a b k z v

private lemma exists_walk_of_hasWalkAvoiding (a b : Fin 10) :
    ∀ (hk : ℕ) (u v : Fin 10), hasWalkAvoiding a b hk u v = true →
      ∃ p : subdividedK5.Walk u v, p.length = hk ∧ s(a, b) ∉ p.edges
  | 0, u, v, h => by
    have huv : u = v := by simpa [hasWalkAvoiding] using h
    subst huv
    exact ⟨Walk.nil, rfl, by simp⟩
  | k + 1, u, v, h => by
    simp only [hasWalkAvoiding, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_iff_eq] at h
    obtain ⟨z, _, ⟨huz, hnot⟩, hzv⟩ := h
    obtain ⟨q, hq_len, hq_not⟩ := exists_walk_of_hasWalkAvoiding a b k z v hzv
    have hne : s(u, z) ≠ s(a, b) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl (beq_eq_false_iff_ne.mp (hnot.1 rfl))
      · exact absurd rfl (beq_eq_false_iff_ne.mp (hnot.2 rfl))
    refine ⟨Walk.cons ((subdividedK5_adj u z).mpr huz) q, by simp [hq_len], ?_⟩
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, hq_not⟩

private lemma hasAlt5_at_zero :
    ∀ v : Fin 10, ∀ idx : Fin 15, v ≠ 0 →
      (List.finRange 5).any (fun k ↦
        hasWalkAvoiding (edgeAtIdx idx).1 (edgeAtIdx idx).2 (k + 1) 0 v) = true := by decide

private lemma hasAlt5_at_five :
    ∀ v : Fin 10, ∀ idx : Fin 15, v ≠ 5 →
      (List.finRange 5).any (fun k ↦
        hasWalkAvoiding (edgeAtIdx idx).1 (edgeAtIdx idx).2 (k + 1) 5 v) = true := by decide

private lemma orb_zero_or_five :
    ∀ u : Fin 10, ∃ r : Fin 5, u = (subK5RotFun^[r.val]) 0 ∨ u = (subK5RotFun^[r.val]) 5 := by
  decide

private lemma map_walk_iso_edges {G : SimpleGraph (Fin 10)} (φ : G ≃g G) :
    ∀ {a b : Fin 10} (q : G.Walk a b),
      (q.map φ.toHom).edges = q.edges.map (Sym2.map φ)
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [Walk.map_cons, Walk.edges_cons, map_walk_iso_edges φ q]

private lemma map_walk_iso_length {G : SimpleGraph (Fin 10)} (φ : G ≃g G) :
    ∀ {a b : Fin 10} (q : G.Walk a b), (q.map φ.toHom).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [Walk.map_cons, map_walk_iso_length φ q]

/-- **No mandatory edges on `subdividedK5` at `α = 5`**: for every distinct pair
`k ∈ allTerminalPairs (Fin 10)` and every directed edge `(i, j)`, there exists a stretch-feasible
simple `k.out.1`–`k.out.2`-path avoiding `(i, j)`, so
`¬ IsABMandatoryEdgeDir subdividedK5 (fun _ _ ↦ 1) 5 k i j`. -/
theorem subdividedK5_no_mandatory_dirs (k : Sym2 (Fin 10)) (hk : k ∈ allTerminalPairs (Fin 10))
    (i j : Fin 10) : ¬ IsABMandatoryEdgeDir subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 k i j := by
  rintro ⟨hij, hmand⟩
  have hk_ne : k.out.1 ≠ k.out.2 := by
    have hnd : ¬ k.IsDiag := (mem_allTerminalPairs k).mp hk
    have hkeq : s(k.out.1, k.out.2) = k := Quot.out_eq k
    intro heq
    apply hnd
    rw [← hkeq, heq]
    simp
  obtain ⟨r, hr⟩ := orb_zero_or_five k.out.1
  let φ : subdividedK5 ≃g subdividedK5 := subK5RotPow r.val
  let u₀ : Fin 10 := φ.symm k.out.1
  let v₀ : Fin 10 := φ.symm k.out.2
  have hu₀ : u₀ = 0 ∨ u₀ = 5 := by
    rcases hr with h0 | h5
    · left; change φ.symm k.out.1 = 0; rw [h0, ← subK5RotPow_apply]; exact φ.left_inv 0
    · right; change φ.symm k.out.1 = 5; rw [h5, ← subK5RotPow_apply]; exact φ.left_inv 5
  have hv₀_ne : v₀ ≠ u₀ := fun h ↦ hk_ne (φ.symm.injective h.symm)
  have hij_symm : subdividedK5.Adj (φ.symm i) (φ.symm j) := φ.symm.map_rel_iff.mpr hij
  obtain ⟨idx, hidx⟩ := exists_edgeAtIdx (φ.symm i) (φ.symm j) hij_symm
  have halt : ∃ m : Fin 5,
      hasWalkAvoiding (edgeAtIdx idx).1 (edgeAtIdx idx).2 (m.val + 1) u₀ v₀ = true := by
    rcases hu₀ with h0 | h5
    · rw [h0] at hv₀_ne ⊢
      simpa [List.any_eq_true, List.mem_finRange] using hasAlt5_at_zero v₀ idx hv₀_ne
    · rw [h5] at hv₀_ne ⊢
      simpa [List.any_eq_true, List.mem_finRange] using hasAlt5_at_five v₀ idx hv₀_ne
  obtain ⟨m, hm⟩ := halt
  obtain ⟨q₀, hq₀_len, hq₀_not⟩ :=
    exists_walk_of_hasWalkAvoiding (edgeAtIdx idx).1 (edgeAtIdx idx).2 (m.val + 1) u₀ v₀ hm
  let q : subdividedK5.Walk k.out.1 k.out.2 :=
    (q₀.map φ.toHom).copy (φ.apply_symm_apply k.out.1) (φ.apply_symm_apply k.out.2)
  have hq_not : s(i, j) ∉ q.edges := by
    rw [Walk.edges_copy, map_walk_iso_edges φ q₀, List.mem_map]
    rintro ⟨e, he, heq⟩
    have hpre : e = Sym2.map φ.symm s(i, j) := by
      have := congrArg (Sym2.map φ.symm) heq
      simpa [Sym2.map_map] using this
    rw [Sym2.map_mk, hidx] at hpre
    exact hq₀_not (hpre ▸ he)
  let p : subdividedK5.Path k.out.1 k.out.2 := ⟨q.bypass, q.bypass_isPath⟩
  have hp_wt : p.val.weight (fun _ _ ↦ (1 : ℝ)) ≤
      5 * subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) k.out.1 k.out.2 := by
    rw [walk_const_one_weight, subdividedK5_weightedDist_eq]
    have hd_pos : 1 ≤ subdividedK5Dist k.out.1 k.out.2 := by
      rw [← subdividedK5_dist_eq]
      by_contra hlt
      have h0 : subdividedK5.dist k.out.1 k.out.2 = 0 := by omega
      exact hk_ne ((subdividedK5_preconnected k.out.1 k.out.2).dist_eq_zero_iff.mp h0)
    have hq_len : q.length = m.val + 1 := by
      simp [q, Walk.length_copy, map_walk_iso_length φ q₀, hq₀_len]
    have hp_len : p.val.length ≤ 5 := by
      calc p.val.length ≤ q.length := q.length_bypass_le_length
        _ = m.val + 1 := hq_len
        _ ≤ 5 := by omega
    have hle_nat : p.val.length ≤ 5 * subdividedK5Dist k.out.1 k.out.2 := by omega
    exact_mod_cast hle_nat
  have hdir : dirEdgeInWalk i j p.val := hmand p hp_wt
  exact hq_not (q.edges_bypass_subset_edges (dirEdgeInWalk_mem_edges hdir))

end NoMandatoryArcs

end Papers.arxiv_2406_19164

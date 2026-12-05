module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Gadgets for Holyer's `K_3`-Edge Partition NP-Hardness (`arXiv:2404.10023`, §3)

This module formalizes the three finite combinatorial gadgets used in our unconditional
polynomial-time reduction `ThreeSATThree ≤_p TriangleEdgePartition` (proving Holyer's 1981
theorem without external axioms, in support of Theorem `\ref{NP-hard UCIVS}` and Corollary
`\ref{NP-hard UCEVS}`):
1. **Variable/wire torus gadget `T_{9,6}`** (`54` vertices, `162` edges, `108` triangles =
   `54` up-triangles `U(r, c)` + `54` down-triangles `D(r, c)`), with `6` interface port
   triangles (`3` positive `U`-ports and `3` negative `D`-ports) pairwise at graph distance `≥ 2`,
   forcing a strict 2-state truth assignment (`U`-state = `true`, `D`-state = `false`).
2. **3-literal clause gadget `K_9`** (`9` vertices, `36` edges, ports `t₀ = {0,1,2}`,
   `t₁ = {3,4,5}`, `t₂ = {0,6,7}`): partitionable with any subset of ports removed EXCEPT
   `(t₀, t₁, t₂)` all removed (5-line degree argument at vertex `0`).
3. **2-literal clause gadget `K_{2,2,2}`** (`6` vertices, `12` edges, vertex-disjoint ports
   `t₀ = {0,2,4}`, `t₁ = {1,3,5}`): removing both ports leaves the triangle-free `6`-cycle `C_6`,
   while removing at most one port admits an explicit `3`- or `4`-triangle partition.
-/

public section

namespace Papers.arxiv_2404_10023

open Finset

/-! ### Section 1: The `9 × 6` Triangulated Torus Gadget `T_{9,6}` -/

/-- Vertex type of the `9 × 6` triangulated torus `T_{9,6}` (`54` vertices). -/
abbrev TorusV : Type := Fin 9 × Fin 6

/-- Next row mod 9. -/
@[expose] def next9 (r : Fin 9) : Fin 9 := ⟨(r.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩

/-- Previous row mod 9. -/
@[expose] def prev9 (r : Fin 9) : Fin 9 := ⟨(r.1 + 8) % 9, Nat.mod_lt _ (by omega)⟩

/-- Next column mod 6. -/
@[expose] def next6 (c : Fin 6) : Fin 6 := ⟨(c.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩

/-- Previous column mod 6. -/
@[expose] def prev6 (c : Fin 6) : Fin 6 := ⟨(c.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩

/-- Directed grid step on `T_{9,6}`: down `(1,0)`, right `(0,1)`, or diagonal `(1,1)`. -/
@[expose] def torusStep (u v : TorusV) : Bool :=
  (v.1 == next9 u.1 && v.2 == u.2) ||
  (v.1 == u.1 && v.2 == next6 u.2) ||
  (v.1 == next9 u.1 && v.2 == next6 u.2)

/-- Undirected adjacency predicate on `T_{9,6}`. -/
@[expose] def torusAdjBool (u v : TorusV) : Bool :=
  (u != v) && (torusStep u v || torusStep v u)

/-- The `9 × 6` triangulated torus simple graph `T_{9,6}`. -/
@[expose] def torusGraph : SimpleGraph TorusV where
  Adj u v := torusAdjBool u v = true
  symm := ⟨fun u v h => by
    simp only [torusAdjBool, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by simp [torusAdjBool] at h⟩

instance : DecidableRel torusGraph.Adj :=
    fun u v => inferInstanceAs (Decidable (torusAdjBool u v = true))

/-- Encode a torus vertex `(r, c)` as an index in `{0, ..., 53}`. -/
@[expose] def torusToNat (u : TorusV) : ℕ := 6 * u.1.1 + u.2.1

/-- Decode an index `i < 54` to a torus vertex `(i / 6, i % 6)`. -/
@[expose] def natToTorus (i : ℕ) (hi : i < 54) : TorusV :=
  (⟨i / 6, by omega⟩, ⟨i % 6, Nat.mod_lt _ (by omega)⟩)

/-- Up-triangle `U(r, c) = {(r, c), (r + 1, c), (r + 1, c + 1)}` on `T_{9,6}`. -/
@[expose] def triU (r : Fin 9) (c : Fin 6) : Finset TorusV :=
  {(r, c), (next9 r, c), (next9 r, next6 c)}

/-- Down-triangle `D(r, c) = {(r, c), (r, c + 1), (r + 1, c + 1)}` on `T_{9,6}`. -/
@[expose] def triD (r : Fin 9) (c : Fin 6) : Finset TorusV :=
  {(r, c), (r, next6 c), (next9 r, next6 c)}

/-- The 6 interface port triangles of `T_{9,6}`:
- `pol = true`, `slot ∈ {0, 1, 2}`: `U(3 * slot, 0)`
- `pol = false`, `slot ∈ {0, 1, 2}`: `D(3 * slot, 3)`. -/
@[expose] def torusPortTri (pol : Bool) (slot : Fin 3) : Finset TorusV :=
  if pol then
    triU ⟨3 * slot.1, by omega⟩ ⟨0, by omega⟩
  else
    triD ⟨3 * slot.1, by omega⟩ ⟨3, by omega⟩

/-- The ordered 3-tuple of vertices of port `(pol, slot)` on `T_{9,6}`. -/
@[expose] def torusPortVerts (pol : Bool) (slot : Fin 3) : TorusV × TorusV × TorusV :=
  let r : Fin 9 := ⟨3 * slot.1, by omega⟩
  if pol then
    ((r, ⟨0, by omega⟩), (next9 r, ⟨0, by omega⟩), (next9 r, ⟨1, by omega⟩))
  else
    ((r, ⟨3, by omega⟩), (r, ⟨4, by omega⟩), (next9 r, ⟨4, by omega⟩))

theorem torusPortTri_eq_verts (pol : Bool) (slot : Fin 3) :
    let t := torusPortVerts pol slot
    torusPortTri pol slot = {t.1, t.2.1, t.2.2} := by
  cases pol <;> fin_cases slot <;> decide

/-- Boolean test: is `(u, v)` an edge of some port triangle of `T_{9,6}`? -/
@[expose] def isTorusPortEdge (u v : TorusV) : Bool :=
  (List.finRange 3).any fun slot =>
    (decide (u ∈ torusPortTri true slot) && decide (v ∈ torusPortTri true slot)) ||
    (decide (u ∈ torusPortTri false slot) && decide (v ∈ torusPortTri false slot))

/-- Boolean test: is `(r, c)` one of the 3 positive `U`-ports? -/
@[expose] def isUPortCell (r : Fin 9) (c : Fin 6) : Bool :=
  (c.1 == 0) && (r.1 == 0 || r.1 == 3 || r.1 == 6)

/-- Boolean test: is `(r, c)` one of the 3 negative `D`-ports? -/
@[expose] def isDPortCell (r : Fin 9) (c : Fin 6) : Bool :=
  (c.1 == 3) && (r.1 == 0 || r.1 == 3 || r.1 == 6)

/-- Every `triU r c` is a `3`-clique in `torusGraph`. -/
theorem triU_isNClique (r : Fin 9) (c : Fin 6) : torusGraph.IsNClique 3 (triU r c) := by
  revert r c; decide

/-- Every `triD r c` is a `3`-clique in `torusGraph`. -/
theorem triD_isNClique (r : Fin 9) (c : Fin 6) : torusGraph.IsNClique 3 (triD r c) := by
  revert r c; decide

/-- Distinct `U`-triangles are edge-disjoint. -/
theorem triU_edge_disjoint {r₁ r₂ : Fin 9} {c₁ c₂ : Fin 6}
    (hne : (r₁, c₁) ≠ (r₂, c₂)) : (triU r₁ c₁ ∩ triU r₂ c₂).card ≤ 1 := by
  revert r₁ c₁ r₂ c₂ hne; decide

/-- Distinct `D`-triangles are edge-disjoint. -/
theorem triD_edge_disjoint {r₁ r₂ : Fin 9} {c₁ c₂ : Fin 6}
    (hne : (r₁, c₁) ≠ (r₂, c₂)) : (triD r₁ c₁ ∩ triD r₂ c₂).card ≤ 1 := by
  revert r₁ c₁ r₂ c₂ hne; decide

/-- `triU` is injective on `Fin 9 × Fin 6`. -/
theorem triU_injective : Function.Injective (fun p : TorusV => triU p.1 p.2) := by
  intro a b h
  revert a b h; decide

/-- `triD` is injective on `Fin 9 × Fin 6`. -/
theorem triD_injective : Function.Injective (fun p : TorusV => triD p.1 p.2) := by
  intro a b h
  revert a b h; decide

/-- The 6 port triangles are pairwise vertex-disjoint and have zero torus edges between them
(i.e. pairwise at graph distance `≥ 2`). -/
theorem torus_ports_dist_ge_two :
    ∀ (p₁ p₂ : Bool) (s₁ s₂ : Fin 3), (p₁, s₁) ≠ (p₂, s₂) →
      ∀ u ∈ torusPortTri p₁ s₁, ∀ v ∈ torusPortTri p₂ s₂,
        u ≠ v ∧ ¬ torusGraph.Adj u v := by
  decide

/-- The 6 neighbors of a vertex `u = (r, c)` on `T_{9,6}`. -/
private def torusNbrs (u : TorusV) : List TorusV :=
  [(next9 u.1, u.2), (u.1, next6 u.2), (next9 u.1, next6 u.2),
   (prev9 u.1, u.2), (u.1, prev6 u.2), (prev9 u.1, prev6 u.2)]

/-- Explicit `U`-triangle cell containing an oriented torus edge `(u, v)`. -/
@[expose] def stepToU (u v : TorusV) : TorusV :=
  if v.1 == u.1 && v.2 == next6 u.2 then (prev9 u.1, u.2) else u

/-- Explicit `D`-triangle cell containing an oriented torus edge `(u, v)`. -/
@[expose] def stepToD (u v : TorusV) : TorusV :=
  if v.1 == next9 u.1 && v.2 == u.2 then (u.1, prev6 u.2) else u

/-- `U`-triangle cell containing torus edge `(u, v)`. -/
@[expose] def edgeToU (u v : TorusV) : TorusV :=
  if torusStep u v then stepToU u v else stepToU v u

/-- `D`-triangle cell containing torus edge `(u, v)`. -/
@[expose] def edgeToD (u v : TorusV) : TorusV :=
  if torusStep u v then stepToD u v else stepToD v u

private theorem mem_torusNbrs_of_adj (u v : TorusV) (huv : torusGraph.Adj u v) :
    v ∈ torusNbrs u := by
  revert u v huv; decide

private theorem torus_edge_in_U_and_D :
    ∀ u : TorusV, ∀ v ∈ torusNbrs u,
      u ∈ triU (edgeToU u v).1 (edgeToU u v).2 ∧ v ∈ triU (edgeToU u v).1 (edgeToU u v).2 ∧
      u ∈ triD (edgeToD u v).1 (edgeToD u v).2 ∧ v ∈ triD (edgeToD u v).1 (edgeToD u v).2 := by
  decide

private theorem torus_nbrs_tri_mem :
    ∀ u : TorusV, ∀ v ∈ torusNbrs u, ∀ w ∈ torusNbrs u,
      torusGraph.Adj v w →
        w ∈ triU (edgeToU u v).1 (edgeToU u v).2 ∨
        w ∈ triD (edgeToD u v).1 (edgeToD u v).2 := by
  intro ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide

/-- Every `3`-clique of `torusGraph` is either a `triU r c` or a `triD r c`. -/
theorem torus_triangle_eq_U_or_D {Q : Finset TorusV} (hQ : torusGraph.IsNClique 3 Q) :
    (∃ r c, Q = triU r c) ∨ (∃ r c, Q = triD r c) := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hQ.2
  have hadj_uv : torusGraph.Adj u v := hQ.1 (by simp) (by simp) huv
  have hadj_uw : torusGraph.Adj u w := hQ.1 (by simp) (by simp) huw
  have hadj_vw : torusGraph.Adj v w := hQ.1 (by simp) (by simp) hvw
  have hv_mem := mem_torusNbrs_of_adj u v hadj_uv
  have hw_mem := mem_torusNbrs_of_adj u w hadj_uw
  obtain ⟨huU, hvU, huD, hvD⟩ := torus_edge_in_U_and_D u v hv_mem
  have hcard3 : ({u, v, w} : Finset TorusV).card = 3 := hQ.2
  rcases torus_nbrs_tri_mem u v hv_mem w hw_mem hadj_vw with hwU | hwD
  · left
    refine ⟨(edgeToU u v).1, (edgeToU u v).2, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard3, (triU_isNClique _ _).2]
  · right
    refine ⟨(edgeToD u v).1, (edgeToD u v).2, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard3, (triD_isNClique _ _).2]

/-- Non-port `triU`s share no edges with any `U`-port and cover all `D`-port edges. -/
theorem torus_nonport_U_covers :
    (∀ u v : TorusV, torusGraph.Adj u v → isTorusPortEdge u v = false →
      isUPortCell (edgeToU u v).1 (edgeToU u v).2 = false ∧
      u ∈ triU (edgeToU u v).1 (edgeToU u v).2 ∧ v ∈ triU (edgeToU u v).1 (edgeToU u v).2) ∧
    (∀ s : Fin 3, ∀ u ∈ torusPortTri false s, ∀ v ∈ torusPortTri false s, u ≠ v →
      isUPortCell (edgeToU u v).1 (edgeToU u v).2 = false ∧
      u ∈ triU (edgeToU u v).1 (edgeToU u v).2 ∧ v ∈ triU (edgeToU u v).1 (edgeToU u v).2) ∧
    (∀ s : Fin 3, ∀ r c, isUPortCell r c = false →
      (triU r c ∩ torusPortTri true s).card ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Symmetric covering property for non-port `triD`s. -/
theorem torus_nonport_D_covers :
    (∀ u v : TorusV, torusGraph.Adj u v → isTorusPortEdge u v = false →
      isDPortCell (edgeToD u v).1 (edgeToD u v).2 = false ∧
      u ∈ triD (edgeToD u v).1 (edgeToD u v).2 ∧ v ∈ triD (edgeToD u v).1 (edgeToD u v).2) ∧
    (∀ s : Fin 3, ∀ u ∈ torusPortTri true s, ∀ v ∈ torusPortTri true s, u ≠ v →
      isDPortCell (edgeToD u v).1 (edgeToD u v).2 = false ∧
      u ∈ triD (edgeToD u v).1 (edgeToD u v).2 ∧ v ∈ triD (edgeToD u v).1 (edgeToD u v).2) ∧
    (∀ s : Fin 3, ∀ r c, isDPortCell r c = false →
      (triD r c ∩ torusPortTri false s).card ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Propagation helper: if a `triU r₁ c₁` shares a non-port edge with `triD rD cD`, then any
edge-disjoint family `P` of torus triangles covering all non-port edges satisfies:
`triU r₁ c₁ ∈ P → triD rD cD ∉ P`, and `triD rD cD ∉ P → triU r₂ c₂ ∈ P`. -/
private theorem torus_propag_U {P : Finset (Finset TorusV)}
    (hcl : ∀ Q ∈ P, torusGraph.IsNClique 3 Q)
    (hdisj : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1)
    (hcov : ∀ u v : TorusV, torusGraph.Adj u v → isTorusPortEdge u v = false →
      ∃ Q ∈ P, u ∈ Q ∧ v ∈ Q)
    {r₁ r₂ rD : Fin 9} {c₁ c₂ cD : Fin 6} {u v : TorusV}
    (hinter : (triU r₁ c₁ ∩ triD rD cD).card = 2)
    (huv : torusGraph.Adj u v) (hnp : isTorusPortEdge u v = false)
    (huD : u ∈ triD rD cD) (hvD : v ∈ triD rD cD)
    (hu2 : u ∈ triU r₂ c₂) (hv2 : v ∈ triU r₂ c₂)
    (h1 : triU r₁ c₁ ∈ P) : triU r₂ c₂ ∈ P := by
  have hD_not : triD rD cD ∉ P := by
    intro hDin
    have hne : triU r₁ c₁ ≠ triD rD cD := by
      intro heq
      have h3 : (triU r₁ c₁).card = 3 := (triU_isNClique r₁ c₁).2
      rw [heq, Finset.inter_self] at hinter
      have h3' : (triD rD cD).card = 3 := (triD_isNClique rD cD).2
      omega
    have hle := hdisj _ h1 _ hDin hne
    omega
  obtain ⟨Q, hQP, huQ, hvQ⟩ := hcov u v huv hnp
  rcases torus_triangle_eq_U_or_D (hcl Q hQP) with ⟨r', c', rfl⟩ | ⟨r', c', rfl⟩
  · have heq : (r', c') = (r₂, c₂) := by
      by_contra hne
      have hle := triU_edge_disjoint hne
      have hsub : ({u, v} : Finset TorusV) ⊆ triU r' c' ∩ triU r₂ c₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨huQ, hu2⟩
        · exact Finset.mem_inter.mpr ⟨hvQ, hv2⟩
      have h2 : 2 ≤ (triU r' c' ∩ triU r₂ c₂).card := by
        calc 2 = ({u, v} : Finset TorusV).card := (Finset.card_pair huv.ne).symm
          _ ≤ (triU r' c' ∩ triU r₂ c₂).card := Finset.card_le_card hsub
      omega
    cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2
    exact hQP
  · have heq : (r', c') = (rD, cD) := by
      by_contra hne
      have hle := triD_edge_disjoint hne
      have hsub : ({u, v} : Finset TorusV) ⊆ triD r' c' ∩ triD rD cD := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨huQ, huD⟩
        · exact Finset.mem_inter.mpr ⟨hvQ, hvD⟩
      have h2 : 2 ≤ (triD r' c' ∩ triD rD cD).card := by
        calc 2 = ({u, v} : Finset TorusV).card := (Finset.card_pair huv.ne).symm
          _ ≤ (triD r' c' ∩ triD rD cD).card := Finset.card_le_card hsub
      omega
    cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2
    exact absurd hQP hD_not

private theorem torus_propag_D {P : Finset (Finset TorusV)}
    (hcl : ∀ Q ∈ P, torusGraph.IsNClique 3 Q)
    (hdisj : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1)
    (hcov : ∀ u v : TorusV, torusGraph.Adj u v → isTorusPortEdge u v = false →
      ∃ Q ∈ P, u ∈ Q ∧ v ∈ Q)
    {r₁ r₂ rU : Fin 9} {c₁ c₂ cU : Fin 6} {u v : TorusV}
    (hinter : (triD r₁ c₁ ∩ triU rU cU).card = 2)
    (huv : torusGraph.Adj u v) (hnp : isTorusPortEdge u v = false)
    (huU : u ∈ triU rU cU) (hvU : v ∈ triU rU cU)
    (hu2 : u ∈ triD r₂ c₂) (hv2 : v ∈ triD r₂ c₂)
    (h1 : triD r₁ c₁ ∈ P) : triD r₂ c₂ ∈ P := by
  have hU_not : triU rU cU ∉ P := by
    intro hUin
    have hne : triD r₁ c₁ ≠ triU rU cU := by
      intro heq
      have h3 : (triD r₁ c₁).card = 3 := (triD_isNClique r₁ c₁).2
      rw [heq, Finset.inter_self] at hinter
      have h3' : (triU rU cU).card = 3 := (triU_isNClique rU cU).2
      omega
    have hle := hdisj _ h1 _ hUin hne
    omega
  obtain ⟨Q, hQP, huQ, hvQ⟩ := hcov u v huv hnp
  rcases torus_triangle_eq_U_or_D (hcl Q hQP) with ⟨r', c', rfl⟩ | ⟨r', c', rfl⟩
  · have heq : (r', c') = (rU, cU) := by
      by_contra hne
      have hle := triU_edge_disjoint hne
      have hsub : ({u, v} : Finset TorusV) ⊆ triU r' c' ∩ triU rU cU := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨huQ, huU⟩
        · exact Finset.mem_inter.mpr ⟨hvQ, hvU⟩
      have h2 : 2 ≤ (triU r' c' ∩ triU rU cU).card := by
        calc 2 = ({u, v} : Finset TorusV).card := (Finset.card_pair huv.ne).symm
          _ ≤ (triU r' c' ∩ triU rU cU).card := Finset.card_le_card hsub
      omega
    cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2
    exact absurd hQP hU_not
  · have heq : (r', c') = (r₂, c₂) := by
      by_contra hne
      have hle := triD_edge_disjoint hne
      have hsub : ({u, v} : Finset TorusV) ⊆ triD r' c' ∩ triD r₂ c₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨huQ, hu2⟩
        · exact Finset.mem_inter.mpr ⟨hvQ, hv2⟩
      have h2 : 2 ≤ (triD r' c' ∩ triD r₂ c₂).card := by
        calc 2 = ({u, v} : Finset TorusV).card := (Finset.card_pair huv.ne).symm
          _ ≤ (triD r' c' ∩ triD r₂ c₂).card := Finset.card_le_card hsub
      omega
    cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2
    exact hQP

private theorem torus_U_stepR (r : Fin 9) :
    (triU r ⟨1, by omega⟩ ∩ triD (next9 r) ⟨1, by omega⟩).card = 2 ∧
    torusGraph.Adj (next9 r, ⟨1, by omega⟩) (next9 (next9 r), next6 ⟨1, by omega⟩) ∧
    isTorusPortEdge (next9 r, ⟨1, by omega⟩) (next9 (next9 r), next6 ⟨1, by omega⟩) = false ∧
    (next9 r, ⟨1, by omega⟩) ∈ triD (next9 r) ⟨1, by omega⟩ ∧
    (next9 (next9 r), next6 ⟨1, by omega⟩) ∈ triD (next9 r) ⟨1, by omega⟩ ∧
    (next9 r, ⟨1, by omega⟩) ∈ triU (next9 r) ⟨1, by omega⟩ ∧
    (next9 (next9 r), next6 ⟨1, by omega⟩) ∈ triU (next9 r) ⟨1, by omega⟩ := by
  fin_cases r <;> decide

private theorem torus_U_stepC (r : Fin 9) (c : Fin 6) (hr : r.1 % 3 ≠ 0) :
    (triU r c ∩ triD r c).card = 2 ∧
    torusGraph.Adj (r, next6 c) (next9 r, next6 c) ∧
    isTorusPortEdge (r, next6 c) (next9 r, next6 c) = false ∧
    (r, next6 c) ∈ triD r c ∧ (next9 r, next6 c) ∈ triD r c ∧
    (r, next6 c) ∈ triU r (next6 c) ∧ (next9 r, next6 c) ∈ triU r (next6 c) := by
  revert r c hr; decide

private theorem torus_U_step0 (r : Fin 9) (c : Fin 6) (hnp : isUPortCell r c = false)
    (hr : r.1 % 3 = 0) :
    (triU (next9 r) c ∩ triD (next9 r) c).card = 2 ∧
    torusGraph.Adj (next9 r, c) (next9 r, next6 c) ∧
    isTorusPortEdge (next9 r, c) (next9 r, next6 c) = false ∧
    (next9 r, c) ∈ triD (next9 r) c ∧ (next9 r, next6 c) ∈ triD (next9 r) c ∧
    (next9 r, c) ∈ triU r c ∧ (next9 r, next6 c) ∈ triU r c := by
  revert r c hnp hr; decide

private theorem torus_D_stepR (r : Fin 9) :
    (triD r ⟨1, by omega⟩ ∩ triU r ⟨1, by omega⟩).card = 2 ∧
    torusGraph.Adj (next9 r, ⟨1, by omega⟩) (next9 r, next6 ⟨1, by omega⟩) ∧
    isTorusPortEdge (next9 r, ⟨1, by omega⟩) (next9 r, next6 ⟨1, by omega⟩) = false ∧
    (next9 r, ⟨1, by omega⟩) ∈ triU r ⟨1, by omega⟩ ∧
    (next9 r, next6 ⟨1, by omega⟩) ∈ triU r ⟨1, by omega⟩ ∧
    (next9 r, ⟨1, by omega⟩) ∈ triD (next9 r) ⟨1, by omega⟩ ∧
    (next9 r, next6 ⟨1, by omega⟩) ∈ triD (next9 r) ⟨1, by omega⟩ := by
  fin_cases r <;> decide

private theorem torus_D_stepC (r : Fin 9) (c : Fin 6) (hr : r.1 % 3 ≠ 0) :
    (triD r c ∩ triU r (next6 c)).card = 2 ∧
    torusGraph.Adj (r, next6 c) (next9 r, next6 (next6 c)) ∧
    isTorusPortEdge (r, next6 c) (next9 r, next6 (next6 c)) = false ∧
    (r, next6 c) ∈ triU r (next6 c) ∧ (next9 r, next6 (next6 c)) ∈ triU r (next6 c) ∧
    (r, next6 c) ∈ triD r (next6 c) ∧ (next9 r, next6 (next6 c)) ∈ triD r (next6 c) := by
  revert r c hr; decide

private theorem torus_D_step0 (r : Fin 9) (c : Fin 6) (hnp : isDPortCell r c = false)
    (hr : r.1 % 3 = 0) :
    (triD (prev9 r) c ∩ triU (prev9 r) c).card = 2 ∧
    torusGraph.Adj (r, c) (r, next6 c) ∧
    isTorusPortEdge (r, c) (r, next6 c) = false ∧
    (r, c) ∈ triU (prev9 r) c ∧ (r, next6 c) ∈ triU (prev9 r) c ∧
    (r, c) ∈ triD r c ∧ (r, next6 c) ∈ triD r c := by
  revert r c hnp hr; decide

/-- **2-State Rigidity Theorem for `T_{9,6}`**:
Any family `P` of pairwise edge-disjoint triangles in `torusGraph` covering all non-port edges
is either in **`U`-state** (`val = true`: all 51 non-port `triU`s belong to `P`, so all `D`-ports
are consumed by `P`) or in **`D`-state** (`val = false`: all 51 non-port `triD`s belong to `P`, so
all `U`-ports are consumed by `P`). -/
theorem torus_two_state {P : Finset (Finset TorusV)}
    (hcl : ∀ Q ∈ P, torusGraph.IsNClique 3 Q)
    (hdisj : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1)
    (hcov : ∀ u v : TorusV, torusGraph.Adj u v → isTorusPortEdge u v = false →
      ∃ Q ∈ P, u ∈ Q ∧ v ∈ Q) :
    (∀ r c, isUPortCell r c = false → triU r c ∈ P) ∨
    (∀ r c, isDPortCell r c = false → triD r c ∈ P) := by
  have hseed_adj : torusGraph.Adj (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨2,
    by omega⟩) := by
    decide
  have hseed_np : isTorusPortEdge (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨2, by omega⟩) =
      false := by decide
  obtain ⟨Q₀, hQ₀P, hu0, hv0⟩ := hcov _ _ hseed_adj hseed_np
  have hQ₀_cases : Q₀ = triU ⟨0, by omega⟩ ⟨1, by omega⟩ ∨
    Q₀ = triD ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rcases torus_triangle_eq_U_or_D (hcl Q₀ hQ₀P) with ⟨r, c, rfl⟩ | ⟨r, c, rfl⟩
    · left
      have hall : ∀ (r : Fin 9) (c : Fin 6),
          (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ triU r c →
          (⟨1, by omega⟩, ⟨2, by omega⟩) ∈ triU r c →
          (r, c) = (⟨0, by omega⟩, ⟨1, by omega⟩) := by decide
      have hrc := hall r c hu0 hv0
      cases Prod.mk.inj hrc |>.1; cases Prod.mk.inj hrc |>.2; rfl
    · right
      have hall : ∀ (r : Fin 9) (c : Fin 6),
          (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ triD r c →
          (⟨1, by omega⟩, ⟨2, by omega⟩) ∈ triD r c →
          (r, c) = (⟨0, by omega⟩, ⟨1, by omega⟩) := by decide
      have hrc := hall r c hu0 hv0
      cases Prod.mk.inj hrc |>.1; cases Prod.mk.inj hrc |>.2; rfl
  rcases hQ₀_cases with rfl | rfl
  · left
    have hcol1 : ∀ r : Fin 9, triU r ⟨1, by omega⟩ ∈ P := by
      have step : ∀ r : Fin 9, triU r ⟨1, by omega⟩ ∈ P → triU (next9 r) ⟨1, by omega⟩ ∈ P := by
        intro r hr
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := torus_U_stepR r
        exact torus_propag_U hcl hdisj hcov h1 h2 h3 h4 h5 h6 h7 hr
      have h0 : triU ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ P := hQ₀P
      have h1 : triU ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨0, by omega⟩ h0
      have h2 : triU ⟨2, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨1, by omega⟩ h1
      have h3 : triU ⟨3, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨2, by omega⟩ h2
      have h4 : triU ⟨4, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨3, by omega⟩ h3
      have h5 : triU ⟨5, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨4, by omega⟩ h4
      have h6 : triU ⟨6, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨5, by omega⟩ h5
      have h7 : triU ⟨7, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨6, by omega⟩ h6
      have h8 : triU ⟨8, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨7, by omega⟩ h7
      intro r; fin_cases r <;> assumption
    have hgoodR : ∀ r : Fin 9, r.1 % 3 ≠ 0 → ∀ c : Fin 6, triU r c ∈ P := by
      intro r hr
      have step : ∀ c : Fin 6, triU r c ∈ P → triU r (next6 c) ∈ P := by
        intro c hc
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := torus_U_stepC r c hr
        exact torus_propag_U hcl hdisj hcov h1 h2 h3 h4 h5 h6 h7 hc
      have hc1 : triU r ⟨1, by omega⟩ ∈ P := hcol1 r
      have hc2 : triU r ⟨2, by omega⟩ ∈ P := step ⟨1, by omega⟩ hc1
      have hc3 : triU r ⟨3, by omega⟩ ∈ P := step ⟨2, by omega⟩ hc2
      have hc4 : triU r ⟨4, by omega⟩ ∈ P := step ⟨3, by omega⟩ hc3
      have hc5 : triU r ⟨5, by omega⟩ ∈ P := step ⟨4, by omega⟩ hc4
      have hc0 : triU r ⟨0, by omega⟩ ∈ P := by simpa [next6] using step ⟨5, by omega⟩ hc5
      intro c; fin_cases c <;> assumption
    intro r c hnp
    by_cases hr : r.1 % 3 = 0
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := torus_U_step0 r c hnp hr
      have hnext : (next9 r).1 % 3 ≠ 0 := by
        dsimp [next9]; omega
      exact torus_propag_U hcl hdisj hcov h1 h2 h3 h4 h5 h6 h7 (hgoodR (next9 r) hnext c)
    · exact hgoodR r hr c
  · right
    have hcol1 : ∀ r : Fin 9, triD r ⟨1, by omega⟩ ∈ P := by
      have step : ∀ r : Fin 9, triD r ⟨1, by omega⟩ ∈ P → triD (next9 r) ⟨1, by omega⟩ ∈ P := by
        intro r hr
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := torus_D_stepR r
        exact torus_propag_D hcl hdisj hcov h1 h2 h3 h4 h5 h6 h7 hr
      have h0 : triD ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ P := hQ₀P
      have h1 : triD ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨0, by omega⟩ h0
      have h2 : triD ⟨2, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨1, by omega⟩ h1
      have h3 : triD ⟨3, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨2, by omega⟩ h2
      have h4 : triD ⟨4, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨3, by omega⟩ h3
      have h5 : triD ⟨5, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨4, by omega⟩ h4
      have h6 : triD ⟨6, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨5, by omega⟩ h5
      have h7 : triD ⟨7, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨6, by omega⟩ h6
      have h8 : triD ⟨8, by omega⟩ ⟨1, by omega⟩ ∈ P := step ⟨7, by omega⟩ h7
      intro r; fin_cases r <;> assumption
    have hgoodR : ∀ r : Fin 9, r.1 % 3 ≠ 0 → ∀ c : Fin 6, triD r c ∈ P := by
      intro r hr
      have step : ∀ c : Fin 6, triD r c ∈ P → triD r (next6 c) ∈ P := by
        intro c hc
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := torus_D_stepC r c hr
        exact torus_propag_D hcl hdisj hcov h1 h2 h3 h4 h5 h6 h7 hc
      have hc1 : triD r ⟨1, by omega⟩ ∈ P := hcol1 r
      have hc2 : triD r ⟨2, by omega⟩ ∈ P := step ⟨1, by omega⟩ hc1
      have hc3 : triD r ⟨3, by omega⟩ ∈ P := step ⟨2, by omega⟩ hc2
      have hc4 : triD r ⟨4, by omega⟩ ∈ P := step ⟨3, by omega⟩ hc3
      have hc5 : triD r ⟨5, by omega⟩ ∈ P := step ⟨4, by omega⟩ hc4
      have hc0 : triD r ⟨0, by omega⟩ ∈ P := by simpa [next6] using step ⟨5, by omega⟩ hc5
      intro c; fin_cases c <;> assumption
    intro r c hnp
    by_cases hr : r.1 % 3 = 0
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := torus_D_step0 r c hnp hr
      have hprev : (prev9 r).1 % 3 ≠ 0 := by
        dsimp [prev9]; omega
      exact torus_propag_D hcl hdisj hcov h1 h2 h3 h4 h5 h6 h7 (hgoodR (prev9 r) hprev c)
    · exact hgoodR r hr c

/-- Explicit non-port `U`-triangle family (`51` triangles) for `val = true`. -/
@[expose] def torusNonPortU : Finset (Finset TorusV) :=
  ((Finset.univ : Finset TorusV).filter fun p => isUPortCell p.1 p.2 = false).image
    fun p => triU p.1 p.2

/-- Explicit non-port `D`-triangle family (`51` triangles) for `val = false`. -/
@[expose] def torusNonPortD : Finset (Finset TorusV) :=
  ((Finset.univ : Finset TorusV).filter fun p => isDPortCell p.1 p.2 = false).image
    fun p => triD p.1 p.2

/-- Explicit family of `U`-triangles for `val = true`, plus an arbitrary subset of `U`-ports
specified by `keep : Fin 3 → Bool`. -/
@[expose] def torusStateFamily (val : Bool) (keep : Fin 3 → Bool) : Finset (Finset TorusV) :=
  if val then
    torusNonPortU ∪
      ((Finset.univ : Finset (Fin 3)).filter fun s => keep s = true).image
        fun s => torusPortTri true s
  else
    torusNonPortD ∪
      ((Finset.univ : Finset (Fin 3)).filter fun s => keep s = true).image
        fun s => torusPortTri false s

/-- Every member of `torusStateFamily val keep` is a `3`-clique in `torusGraph`, and distinct
members are edge-disjoint. -/
theorem torusStateFamily_valid (val : Bool) (keep : Fin 3 → Bool) :
    (∀ Q ∈ torusStateFamily val keep, torusGraph.IsNClique 3 Q) ∧
    (∀ Q₁ ∈ torusStateFamily val keep, ∀ Q₂ ∈ torusStateFamily val keep,
      Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1) := by
  have hportU : ∀ s : Fin 3, torusPortTri true s = triU ⟨3 * s.1, by omega⟩ ⟨0, by omega⟩ :=
    fun _ => rfl
  have hportD : ∀ s : Fin 3, torusPortTri false s = triD ⟨3 * s.1, by omega⟩ ⟨3, by omega⟩ :=
    fun _ => rfl
  cases val
  · refine ⟨?_, ?_⟩
    · intro Q hQ
      simp only [torusStateFamily, Bool.false_eq_true, ↓reduceIte, torusNonPortD, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      rcases hQ with ⟨p, _, rfl⟩ | ⟨s, _, rfl⟩
      · exact triD_isNClique p.1 p.2
      · rw [hportD]; exact triD_isNClique _ _
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      simp only [torusStateFamily, Bool.false_eq_true, ↓reduceIte, torusNonPortD, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ₁ hQ₂
      have hex : ∀ Q, (∃ p : TorusV, isDPortCell p.1 p.2 = false ∧ triD p.1 p.2 = Q) ∨
          (∃ s : Fin 3, keep s = true ∧ torusPortTri false s = Q) →
            ∃ p : TorusV, triD p.1 p.2 = Q := by
        rintro Q (⟨p, _, h⟩ | ⟨s, _, h⟩)
        · exact ⟨p, h⟩
        · exact ⟨(⟨3 * s.1, by omega⟩, ⟨3, by omega⟩), h⟩
      obtain ⟨p₁, rfl⟩ := hex Q₁ hQ₁
      obtain ⟨p₂, rfl⟩ := hex Q₂ hQ₂
      exact triD_edge_disjoint fun h => hne (by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        rw [h1, h2])
  · refine ⟨?_, ?_⟩
    · intro Q hQ
      simp only [torusStateFamily, ↓reduceIte, torusNonPortU, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      rcases hQ with ⟨p, _, rfl⟩ | ⟨s, _, rfl⟩
      · exact triU_isNClique p.1 p.2
      · rw [hportU]; exact triU_isNClique _ _
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      simp only [torusStateFamily, ↓reduceIte, torusNonPortU, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ₁ hQ₂
      have hex : ∀ Q, (∃ p : TorusV, isUPortCell p.1 p.2 = false ∧ triU p.1 p.2 = Q) ∨
          (∃ s : Fin 3, keep s = true ∧ torusPortTri true s = Q) →
            ∃ p : TorusV, triU p.1 p.2 = Q := by
        rintro Q (⟨p, _, h⟩ | ⟨s, _, h⟩)
        · exact ⟨p, h⟩
        · exact ⟨(⟨3 * s.1, by omega⟩, ⟨0, by omega⟩), h⟩
      obtain ⟨p₁, rfl⟩ := hex Q₁ hQ₁
      obtain ⟨p₂, rfl⟩ := hex Q₂ hQ₂
      exact triU_edge_disjoint fun h => hne (by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        rw [h1, h2])

/-- Coverage of `torusStateFamily val keep`:
- covers ALL non-port torus edges,
- covers ALL edges of opposite-polarity ports (`pol = !val`),
- covers ALL edges of same-polarity ports with `keep s = true`,
- shares NO edge with any same-polarity port with `keep s = false`. -/
theorem torusStateFamily_covers (val : Bool) (keep : Fin 3 → Bool) :
    (∀ u v : TorusV, torusGraph.Adj u v → isTorusPortEdge u v = false →
      ∃ Q ∈ torusStateFamily val keep, u ∈ Q ∧ v ∈ Q) ∧
    (∀ s : Fin 3, ∀ u ∈ torusPortTri (!val) s, ∀ v ∈ torusPortTri (!val) s, u ≠ v →
      ∃ Q ∈ torusStateFamily val keep, u ∈ Q ∧ v ∈ Q) ∧
    (∀ s : Fin 3, keep s = true → torusPortTri val s ∈ torusStateFamily val keep) ∧
    (∀ s : Fin 3, keep s = false → ∀ Q ∈ torusStateFamily val keep,
      (Q ∩ torusPortTri val s).card ≤ 1) := by
  cases val
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v huv hnp
      obtain ⟨hnc, hu, hv⟩ := torus_nonport_D_covers.1 u v huv hnp
      exact ⟨triD (edgeToD u v).1 (edgeToD u v).2, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨edgeToD u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, rfl⟩), hu, hv⟩
    · intro s u hu v hv hne
      obtain ⟨hnc, hu', hv'⟩ := torus_nonport_D_covers.2.1 s u hu v hv hne
      exact ⟨triD (edgeToD u v).1 (edgeToD u v).2, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨edgeToD u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, rfl⟩), hu', hv'⟩
    · intro s hs
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    · intro s hs Q hQ
      simp only [torusStateFamily, Bool.false_eq_true, ↓reduceIte, torusNonPortD, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      rcases hQ with ⟨p, hnc, rfl⟩ | ⟨s', hs', rfl⟩
      · exact torus_nonport_D_covers.2.2 s p.1 p.2 hnc
      · have hne : s' ≠ s := fun h => by rw [h, hs] at hs'; cases hs'
        exact triD_edge_disjoint (fun h => hne (Fin.ext (by
          have := congrArg (fun p : TorusV => p.1.1) h; dsimp at this; omega)))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v huv hnp
      obtain ⟨hnc, hu, hv⟩ := torus_nonport_U_covers.1 u v huv hnp
      exact ⟨triU (edgeToU u v).1 (edgeToU u v).2, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨edgeToU u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, rfl⟩), hu, hv⟩
    · intro s u hu v hv hne
      obtain ⟨hnc, hu', hv'⟩ := torus_nonport_U_covers.2.1 s u hu v hv hne
      exact ⟨triU (edgeToU u v).1 (edgeToU u v).2, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨edgeToU u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, rfl⟩), hu', hv'⟩
    · intro s hs
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    · intro s hs Q hQ
      simp only [torusStateFamily, ↓reduceIte, torusNonPortU, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      rcases hQ with ⟨p, hnc, rfl⟩ | ⟨s', hs', rfl⟩
      · exact torus_nonport_U_covers.2.2 s p.1 p.2 hnc
      · have hne : s' ≠ s := fun h => by rw [h, hs] at hs'; cases hs'
        exact triU_edge_disjoint (fun h => hne (Fin.ext (by
          have := congrArg (fun p : TorusV => p.1.1) h; dsimp at this; omega)))

/-! ### Helper: Fast Boolean Certificate Checker for `K_3`-Edge Partitions on `Fin n` -/

private def triHasVert {n : ℕ} (t : Fin n × Fin n × Fin n) (x : Fin n) : Bool :=
  (x == t.1) || (x == t.2.1) || (x == t.2.2)

private def triToFinset {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

private def checkK3Part {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : List (Fin n × Fin n × Fin n)) : Bool :=
  (L.all fun t =>
    decide (t.1.1 < t.2.1.1) && decide (t.2.1.1 < t.2.2.1) &&
    decide (G.Adj t.1 t.2.1) && decide (G.Adj t.1 t.2.2) && decide (G.Adj t.2.1 t.2.2)) &&
  ((List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      !decide (u.1 < v.1 && G.Adj u v) ||
      ((L.filter fun t => triHasVert t u && triHasVert t v).length == 1))

private theorem mem_triToFinset_iff {n : ℕ} (t : Fin n × Fin n × Fin n) (x : Fin n) :
    x ∈ triToFinset t ↔ triHasVert t x = true := by
  simp [triToFinset, triHasVert, or_assoc]

private theorem isKdEdgePartition_of_checkK3Part {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : List (Fin n × Fin n × Fin n))
    (hchk : checkK3Part G L = true) :
    IsKdEdgePartition G 3 (L.map triToFinset).toFinset := by
  simp only [checkK3Part, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq] at hchk
  obtain ⟨hcliq, hedge⟩ := hchk
  have ht_cl : ∀ t ∈ L, G.IsNClique 3 (triToFinset t) := by
    intro t ht
    obtain ⟨⟨⟨⟨h12, h23⟩, ha12⟩, ha13⟩, ha23⟩ := hcliq t ht
    have hne12 : t.1 ≠ t.2.1 := fun h => by rw [h] at h12; omega
    have hne13 : t.1 ≠ t.2.2 := fun h => by rw [h] at h12; omega
    have hne23 : t.2.1 ≠ t.2.2 := fun h => by rw [h] at h23; omega
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, triToFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ha12
      · exact ha13
      · exact ha12.symm
      · exact absurd rfl hxy
      · exact ha23
      · exact ha13.symm
      · exact ha23.symm
      · exact absurd rfl hxy
    · rw [triToFinset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hne23]
      · simp [hne12, hne13]
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rw [List.mem_toFinset, List.mem_map] at hQ
    obtain ⟨t, ht, rfl⟩ := hQ
    exact ht_cl t ht
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at ha hb
    rw [List.mem_toFinset, List.mem_map] at hQ₁ hQ₂
    obtain ⟨t₁, ht₁, rfl⟩ := hQ₁
    obtain ⟨t₂, ht₂, rfl⟩ := hQ₂
    have hadj : G.Adj a b := (ht_cl t₁ ht₁).1 ha.1 hb.1 hab
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := by
      have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      omega
    have hpair_uniq : ∀ u v : Fin n, u.1 < v.1 → G.Adj u v →
        triHasVert t₁ u = true → triHasVert t₁ v = true →
        triHasVert t₂ u = true → triHasVert t₂ v = true → t₁ = t₂ := by
      intro u v huv hadjuv hu1 hv1 hu2 hv2
      have hfl := hedge u (List.mem_finRange u) v (List.mem_finRange v)
      rcases hfl with hnot | hlen1
      · exact absurd ⟨huv, hadjuv⟩ hnot
      · have h1 : t₁ ∈ L.filter (fun t => triHasVert t u && triHasVert t v) :=
          List.mem_filter.mpr ⟨ht₁, by simp [hu1, hv1]⟩
        have h2 : t₂ ∈ L.filter (fun t => triHasVert t u && triHasVert t v) :=
          List.mem_filter.mpr ⟨ht₂, by simp [hu2, hv2]⟩
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
        rw [hx, List.mem_singleton] at h1 h2
        exact h1.trans h2.symm
    have ht_eq : t₁ = t₂ := by
      rcases hlt_or with hlt | hlt
      · exact hpair_uniq a b hlt hadj ((mem_triToFinset_iff _ _).mp ha.1)
          ((mem_triToFinset_iff _ _).mp hb.1) ((mem_triToFinset_iff _ _).mp ha.2)
          ((mem_triToFinset_iff _ _).mp hb.2)
      · exact hpair_uniq b a hlt hadj.symm ((mem_triToFinset_iff _ _).mp hb.1)
          ((mem_triToFinset_iff _ _).mp ha.1) ((mem_triToFinset_iff _ _).mp hb.2)
          ((mem_triToFinset_iff _ _).mp ha.2)
    exact hne (congrArg triToFinset ht_eq)
  · intro u v huv
    have hlt_or : u.1 < v.1 ∨ v.1 < u.1 := by
      have : u.1 ≠ v.1 := fun h => huv.ne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hfl := hedge u (List.mem_finRange u) v (List.mem_finRange v)
      rcases hfl with hnot | hlen1
      · exact absurd ⟨hlt, huv⟩ hnot
      · obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlen1
        have htmem : t ∈ L.filter (fun t => triHasVert t u && triHasVert t v) := by
          rw [ht]; exact List.mem_singleton_self t
        rw [List.mem_filter, Bool.and_eq_true] at htmem
        exact ⟨triToFinset t, List.mem_toFinset.mpr (List.mem_map_of_mem htmem.1),
          (mem_triToFinset_iff _ _).mpr htmem.2.1, (mem_triToFinset_iff _ _).mpr htmem.2.2⟩
    · have hfl := hedge v (List.mem_finRange v) u (List.mem_finRange u)
      rcases hfl with hnot | hlen1
      · exact absurd ⟨hlt, huv.symm⟩ hnot
      · obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlen1
        have htmem : t ∈ L.filter (fun t => triHasVert t v && triHasVert t u) := by
          rw [ht]; exact List.mem_singleton_self t
        rw [List.mem_filter, Bool.and_eq_true] at htmem
        exact ⟨triToFinset t, List.mem_toFinset.mpr (List.mem_map_of_mem htmem.1),
          (mem_triToFinset_iff _ _).mpr htmem.2.2, (mem_triToFinset_iff _ _).mpr htmem.2.1⟩

/-! ### Section 2: The 3-Literal Clause Gadget `K_9` -/

/-- Port triangles of `K_9`: `t₀ = {0,1,2}`, `t₁ = {3,4,5}`, `t₂ = {0,6,7}`. -/
@[expose] def k9Port (i : Fin 3) : Finset (Fin 9) :=
  match i with
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {3, 4, 5}
  | ⟨2, _⟩ => {0, 6, 7}

/-- `K_9` minus the port triangles indicated by `(b₀, b₁, b₂)` (`true` = port removed / consumed
by variable gadget, `false` = port remains available for `K_9`). -/
@[expose] def k9MinusPorts (b₀ b₁ b₂ : Bool) : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧
    ¬ (b₀ = true ∧ u ∈ k9Port 0 ∧ v ∈ k9Port 0) ∧
    ¬ (b₁ = true ∧ u ∈ k9Port 1 ∧ v ∈ k9Port 1) ∧
    ¬ (b₂ = true ∧ u ∈ k9Port 2 ∧ v ∈ k9Port 2)
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1.symm, fun ⟨a, b, c⟩ => h2 ⟨a, c, b⟩, fun ⟨a, b, c⟩ => h3 ⟨a, c, b⟩,
      fun ⟨a, b, c⟩ => h4 ⟨a, c, b⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance (b₀ b₁ b₂ : Bool) : DecidableRel (k9MinusPorts b₀ b₁ b₂).Adj := by
  intro u v; unfold k9MinusPorts; infer_instance

/-- **Impossibility of `(1, 1, 1)` on `K_9`** (5-line proof):
In `K_9 \ (t₀ ∪ t₁ ∪ t₂)`, vertex `0`'s only remaining neighbors are `{3, 4, 5, 8}` (`4` edges),
and `{3, 4, 5}` is an independent set (`t₁` was removed). Hence every triangle containing `0` must
use edge `(0, 8)`, so at most `1` edge-disjoint triangle can cover edges incident to `0`
(covering `≤ 2 < 4` edges). -/
theorem k9MinusPorts_all_true_not_partitionable :
    ¬ ∃ P : Finset (Finset (Fin 9)), IsKdEdgePartition (k9MinusPorts true true true) 3 P := by
  rintro ⟨P, hP⟩
  have h03 : (k9MinusPorts true true true).Adj 0 3 := by decide
  have h04 : (k9MinusPorts true true true).Adj 0 4 := by decide
  obtain ⟨Q₃, hQ₃, h0Q₃, h3Q₃⟩ := hP.covers_edges 0 3 h03
  obtain ⟨Q₄, hQ₄, h0Q₄, h4Q₄⟩ := hP.covers_edges 0 4 h04
  have h8_mem : ∀ Q ∈ P, (0 : Fin 9) ∈ Q → (8 : Fin 9) ∈ Q := by
    intro Q hQP h0Q
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hP.isNClique Q hQP).2
    have hcases : ∀ x y : Fin 9, x ≠ y → (k9MinusPorts true true true).Adj 0 x →
        (k9MinusPorts true true true).Adj 0 y → (k9MinusPorts true true true).Adj x y →
        x = 8 ∨ y = 8 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0Q ⊢
    rcases h0Q with rfl | rfl | rfl
    · have h0b := (hP.isNClique _ hQP).1 (by simp) (by simp) hab
      have h0c := (hP.isNClique _ hQP).1 (by simp) (by simp) hac
      have hbc' := (hP.isNClique _ hQP).1 (by simp) (by simp) hbc
      rcases hcases b c hbc h0b h0c hbc' with rfl | rfl <;> simp
    · have h0a := (hP.isNClique _ hQP).1 (by simp) (by simp) hab.symm
      have h0c := (hP.isNClique _ hQP).1 (by simp) (by simp) hbc
      have hac' := (hP.isNClique _ hQP).1 (by simp) (by simp) hac
      rcases hcases a c hac h0a h0c hac' with rfl | rfl <;> simp
    · have h0a := (hP.isNClique _ hQP).1 (by simp) (by simp) hac.symm
      have h0b := (hP.isNClique _ hQP).1 (by simp) (by simp) hbc.symm
      have hab' := (hP.isNClique _ hQP).1 (by simp) (by simp) hab
      rcases hcases a b hab h0a h0b hab' with rfl | rfl <;> simp
  have h8Q₃ : (8 : Fin 9) ∈ Q₃ := h8_mem Q₃ hQ₃ h0Q₃
  have h8Q₄ : (8 : Fin 9) ∈ Q₄ := h8_mem Q₄ hQ₄ h0Q₄
  have hQeq : Q₃ = Q₄ := by
    by_contra hne
    have hle := hP.edge_disjoint Q₃ hQ₃ Q₄ hQ₄ hne
    have hsub : ({0, 8} : Finset (Fin 9)) ⊆ Q₃ ∩ Q₄ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (Q₃ ∩ Q₄).card := by
      calc 2 = ({0, 8} : Finset (Fin 9)).card := by decide
        _ ≤ (Q₃ ∩ Q₄).card := Finset.card_le_card hsub
    omega
  subst hQeq
  have h34 : (k9MinusPorts true true true).Adj 3 4 :=
    (hP.isNClique Q₃ hQ₃).1 h3Q₃ h4Q₄ (by decide)
  exact absurd h34 (by decide)

private def k9List_110 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 3, 6), (0, 4, 7), (0, 5, 8), (1, 3, 7), (1, 4, 8),
   (1, 5, 6), (2, 3, 8), (2, 4, 6), (2, 5, 7), (6, 7, 8)]

private def k9List_101 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 3, 4), (0, 5, 8), (1, 3, 5), (1, 4, 6), (1, 7, 8),
   (2, 3, 7), (2, 4, 8), (2, 5, 6), (3, 6, 8), (4, 5, 7)]

private def k9List_011 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 3), (0, 2, 4), (0, 5, 8), (1, 2, 8), (1, 4, 6),
   (1, 5, 7), (2, 3, 7), (2, 5, 6), (3, 6, 8), (4, 7, 8)]

/-- **Completeness of `K_9`**: for every `(b₀, b₁, b₂) ≠ (true, true, true)`,
`k9MinusPorts b₀ b₁ b₂` admits a `K_3`-edge partition. -/
theorem k9MinusPorts_partitionable {b₀ b₁ b₂ : Bool}
    (h : ¬ (b₀ = true ∧ b₁ = true ∧ b₂ = true)) :
    ∃ P : Finset (Finset (Fin 9)), IsKdEdgePartition (k9MinusPorts b₀ b₁ b₂) 3 P := by
  cases b₀ <;> cases b₁ <;> cases b₂
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ ((0, 1, 2) :: (3, 4, 5) :: k9List_110) (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ ((0, 1, 2) :: k9List_101) (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ ((0, 1, 2) :: k9List_110) (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ k9List_011 (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ ((3, 4, 5) :: k9List_110) (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ k9List_101 (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _ k9List_110 (by decide)⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ h

/-! ### Section 3: The 2-Literal Clause Gadget `K_{2,2,2}` -/

/-- Port triangles of `K_{2,2,2}`: `t₀ = {0, 2, 4}`, `t₁ = {1, 3, 5}` (vertex-disjoint!). -/
@[expose] def k222Port (i : Fin 2) : Finset (Fin 6) :=
  match i with
  | ⟨0, _⟩ => {0, 2, 4}
  | ⟨1, _⟩ => {1, 3, 5}

/-- `K_{2,2,2}` (octahedron: non-edges `{0,3}`, `{1,4}`, `{2,5}`) minus ports indicated by
`(b₀, b₁)`. -/
@[expose] def k222MinusPorts (b₀ b₁ : Bool) : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.1 + 3) % 6 ≠ v.1 ∧
    ¬ (b₀ = true ∧ u ∈ k222Port 0 ∧ v ∈ k222Port 0) ∧
    ¬ (b₁ = true ∧ u ∈ k222Port 1 ∧ v ∈ k222Port 1)
  symm := ⟨fun u v ⟨h1, h2, h3, h4⟩ =>
    ⟨h1.symm, by omega, fun ⟨a, b, c⟩ => h3 ⟨a, c, b⟩, fun ⟨a, b, c⟩ => h4 ⟨a, c, b⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance (b₀ b₁ : Bool) : DecidableRel (k222MinusPorts b₀ b₁).Adj := by
  intro u v; unfold k222MinusPorts; infer_instance

/-- **Impossibility of `(1, 1)` on `K_{2,2,2}`**: removing both ports leaves the `6`-cycle
`0-1-2-3-4-5-0`, which is triangle-free and has edges. -/
theorem k222MinusPorts_both_true_not_partitionable :
    ¬ ∃ P : Finset (Finset (Fin 6)), IsKdEdgePartition (k222MinusPorts true true) 3 P := by
  rintro ⟨P, hP⟩
  have h01 : (k222MinusPorts true true).Adj 0 1 := by decide
  obtain ⟨Q, hQP, _, _⟩ := hP.covers_edges 0 1 h01
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hP.isNClique Q hQP).2
  have h1 := (hP.isNClique _ hQP).1 (by simp) (by simp) hab
  have h2 := (hP.isNClique _ hQP).1 (by simp) (by simp) hac
  have h3 := (hP.isNClique _ hQP).1 (by simp) (by simp) hbc
  have htf : ∀ x y z : Fin 6, ¬ ((k222MinusPorts true true).Adj x y ∧
      (k222MinusPorts true true).Adj x z ∧ (k222MinusPorts true true).Adj y z) := by decide
  exact htf a b c ⟨h1, h2, h3⟩

/-- **Completeness of `K_{2,2,2}`**: for every `(b₀, b₁) ≠ (true, true)`,
`k222MinusPorts b₀ b₁` admits an explicit `K_3`-edge partition. -/
theorem k222MinusPorts_partitionable {b₀ b₁ : Bool} (h : ¬ (b₀ = true ∧ b₁ = true)) :
    ∃ P : Finset (Finset (Fin 6)), IsKdEdgePartition (k222MinusPorts b₀ b₁) 3 P := by
  cases b₀ <;> cases b₁
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _
      [(0, 1, 2), (2, 3, 4), (0, 4, 5), (1, 3, 5)] (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _
      [(0, 1, 2), (2, 3, 4), (0, 4, 5)] (by decide)⟩
  · exact ⟨_, isKdEdgePartition_of_checkK3Part _
      [(0, 1, 5), (1, 2, 3), (3, 4, 5)] (by decide)⟩
  · exact absurd ⟨rfl, rfl⟩ h

/-! ### Public Definitional API Lemmas -/

theorem torusToNat_def (u : TorusV) : torusToNat u = 6 * u.1.1 + u.2.1 := rfl

theorem natToTorus_def (i : ℕ) (hi : i < 54) :
    natToTorus i hi = (⟨i / 6, by omega⟩, ⟨i % 6, Nat.mod_lt _ (by omega)⟩) := rfl

theorem isTorusPortEdge_def (u v : TorusV) :
    isTorusPortEdge u v = (List.finRange 3).any (fun slot =>
      (decide (u ∈ torusPortTri true slot) && decide (v ∈ torusPortTri true slot)) ||
      (decide (u ∈ torusPortTri false slot) && decide (v ∈ torusPortTri false slot))) := rfl

end Papers.arxiv_2404_10023

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular
public import Papers.arxiv_2408_14557.SpectralBounds

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Concrete Witness Graphs from Figures 1, 4, 5, and 6

Finite witness graphs from Figures 1, 4, 5, and 6 of `arXiv:2408.14557v1` (`Sec. 1 & 6`) under
standard Lean axioms: `egr(20, 4, 4, 1)`/`vgr(20, 4, 4, 2)` (Fig. 1), `vgr(42, 3, 8, 8)` &
`vgr(48, 3, 8, 9)` (Fig. 4), `G(13, 5)` `vgr(26, 3, 7, 7)` (Fig. 5), `vgr(25, 4, 5, 8)` (Fig. 6).
-/

public section
open scoped Finset

namespace Papers.arxiv_2408_14557
open SimpleGraph

/-! ### 1. Vertex Signature and Double Counting -/

private lemma neighborFinset_iso_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (u : V) :
    H.neighborFinset (φ u) = (G.neighborFinset u).map φ.toEquiv.toEmbedding := by
  ext w; simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv]
  exact ⟨fun hw ↦ ⟨φ.symm w, φ.map_rel_iff.mp (by simpa using hw), φ.apply_symm_apply w⟩,
    fun ⟨_, hv, hvw⟩ ↦ hvw ▸ φ.map_rel_iff.mpr hv⟩

/-- The girth-cycle signature of `u` in `G`: the multiset of
`G.edgeCycleCountOfLength g s(u, v)` over all neighbors `v` of `u`. -/
@[expose] noncomputable def vertexSignature {V : Type*} (G : SimpleGraph V) [Fintype V]
    [G.LocallyFinite] (g : ℕ) (u : V) : Multiset ℕ :=
  (G.neighborFinset u).val.map fun v ↦ G.edgeCycleCountOfLength g s(u, v)

/-- Definitional expansion of `vertexSignature`. -/
theorem vertexSignature_def {V : Type*} (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    (g : ℕ) (u : V) :
    vertexSignature G g u =
      (G.neighborFinset u).val.map fun v ↦ G.edgeCycleCountOfLength g s(u, v) := rfl

/-- Graph isomorphisms preserve `vertexSignature`. -/
theorem iso_vertexSignature_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (g : ℕ) (u : V) :
    vertexSignature H g (φ u) = vertexSignature G g u := by
  rw [vertexSignature_def, vertexSignature_def, neighborFinset_iso_map, Finset.map_val,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ by
    simpa [Sym2.map_mk] using φ.edgeCycleCountOfLength_eq g s(u, v)

private lemma two_mul_vertexCycleCount_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : ℕ) (u : V) :
    2 * vertexCycleCount G g u =
      ∑ v ∈ G.neighborFinset u, G.edgeCycleCountOfLength g s(u, v) := by
  classical
  have hγ : ∀ γ ∈ vertexCyclesOfLength G g u,
      ∑ v ∈ G.neighborFinset u, (if s(u, v) ∈ γ.edges then (1 : ℕ) else 0) = 2 := fun γ hγ ↦ by
    rw [← Finset.card_filter,
      ← γ.card_edges_incident_of_mem ((mem_vertexCyclesOfLength G g u γ).mp hγ).2]
    refine Finset.card_bij (fun v _ ↦ s(u, v))
      (fun _ hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, Sym2.mem_mk_left u _⟩)
      (fun v₁ hv₁ _ _ heq ↦ (Sym2.eq_iff.mp heq).elim And.right fun h ↦
        (((mem_neighborFinset G u v₁).mp (Finset.mem_filter.mp hv₁).1).ne h.2.symm).elim)
      (fun e he ↦ by
        rw [Finset.mem_filter] at he; induction e using Sym2.ind with | _ x y =>
        have hadj : G.Adj x y := by rw [← mem_edgeSet]; exact γ.edges_subset_edgeSet he.1
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨y, Finset.mem_filter.mpr ⟨(mem_neighborFinset G u y).mpr hadj, he.1⟩, rfl⟩
        · exact ⟨x, Finset.mem_filter.mpr
            ⟨(mem_neighborFinset G u x).mpr hadj.symm, Sym2.eq_swap ▸ he.1⟩, Sym2.eq_swap⟩)
  rw [vertexCycleCount_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_congr rfl hγ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.card_filter, edgeCycleCountOfLength_def]; congr 1; ext γ
  simp only [Finset.mem_filter, mem_vertexCyclesOfLength, mem_edgeCyclesOfLength]
  exact ⟨fun ⟨h, he⟩ ↦ ⟨h.1, he⟩, fun ⟨hl, he⟩ ↦ ⟨⟨hl, s(u, v), he, Sym2.mem_mk_left u v⟩, he⟩⟩

/-! ### 2. Fast Locally Non-Backtracking Walk Bridge -/

private def listGraph {n : ℕ} (nbrs : Fin n → List (Fin n))
    (hs : (List.finRange n).all (fun u ↦ (nbrs u).all (fun v ↦ decide (u ∈ nbrs v))) = true)
    (hi : (List.finRange n).all (fun u ↦ !(decide (u ∈ nbrs u))) = true) :
    SimpleGraph (Fin n) where
  Adj u v := v ∈ nbrs u
  symm := ⟨fun u _ huv ↦ of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hs u (List.mem_finRange u)) _ huv)⟩
  loopless := ⟨fun u hu ↦ by
    have h := List.all_eq_true.mp hi u (List.mem_finRange u)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h hu⟩

private def countNBTEnds {V : Type*} [DecidableEq V] (nbrs : V → List V) (target forbid : V) :
    ℕ → V → V → ℕ
  | 0, prev, curr => if curr = target ∧ prev ≠ forbid then 1 else 0
  | m + 1, prev, curr => ((nbrs curr).filter (· ≠ prev)).foldl
      (fun acc nxt ↦ acc + countNBTEnds nbrs target forbid m curr nxt) 0

private def hasNoShortNBT {V : Type*} [DecidableEq V] (nbrs : V → List V) (g : ℕ) (u : V) : Bool :=
  (List.range g).all fun ℓ ↦
    if ℓ < 3 then true else (nbrs u).all fun v ↦ countNBTEnds nbrs u v (ℓ - 1) u v == 0

private def vertCountNBT {V : Type*} [DecidableEq V] (nbrs : V → List V) (g : ℕ) (u : V) : ℕ :=
  (nbrs u).foldl (fun acc v ↦ acc + countNBTEnds nbrs u v (g - 1) u v) 0

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with | nil => simp | cons x xs ih => simp [ih, Nat.add_assoc]

private def walkIsNBTFrom {V : Type*} {G : SimpleGraph V} : ∀ {a b : V}, V → G.Walk a b → Prop
  | _, _, _, .nil => True | a, _, prev, .cons (v := nxt) _ q => nxt ≠ prev ∧ walkIsNBTFrom a q

private def walkLastVert {V : Type*} {G : SimpleGraph V} : ∀ {a b : V}, V → G.Walk a b → V
  | _, _, prev, .nil => prev | a, _, _, .cons _ q => walkLastVert a q

private lemma walkIsNBTFrom_append {V : Type*} {G : SimpleGraph V} :
    ∀ {a b c : V} {prev : V} {q₁ : G.Walk a b} {q₂ : G.Walk b c},
      walkIsNBTFrom prev (q₁.append q₂) → walkIsNBTFrom prev q₁ ∧ ∃ p', walkIsNBTFrom p' q₂
  | _, _, _, prev, .nil, _, h => ⟨trivial, prev, h⟩
  | _, _, _, _, .cons _ _, _, h => let ⟨h₁, h₂⟩ := walkIsNBTFrom_append h.2; ⟨⟨h.1, h₁⟩, h₂⟩

private lemma exists_closed_subwalk_of_not_nodup_support {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b), ¬ q.support.Nodup →
      ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
        0 < q₂.length ∧ q = q₁.append (q₂.append q₃)
  | _, _, .nil, h => by simp at h
  | x, _, .cons h r, hnodup => by
    classical
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ :=
        exists_closed_subwalk_of_not_nodup_support r fun hr ↦ hnodup ⟨hxr, hr⟩
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

private lemma exists_isCycle_le_of_walkIsNBTFrom {V : Type*} {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ {u prev : V} (p : G.Walk u u), p.length = n → 0 < p.length →
      walkIsNBTFrom prev p → ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length ≤ p.length := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro u prev p hlen hpos hnb; cases p with | nil => simp at hpos | cons h₁ q =>
  by_cases hnodup : q.support.Nodup
  · refine ⟨u, .cons h₁ q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [Walk.tail_cons, Walk.IsPath.mk' hnodup], ?_⟩, le_rfl⟩
    cases q with | nil => exact (G.irrefl h₁).elim | cons _ r =>
    cases r with | nil => exact (hnb.2.1 rfl).elim | cons _ _ => simp
  · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup_support q hnodup
    obtain ⟨_, p', hp'⟩ := walkIsNBTFrom_append hnb.2
    obtain ⟨a, c, hc, hcle⟩ := ih q₂.length (by subst hlen; simp; omega)
      q₂ rfl hq₂pos (walkIsNBTFrom_append hp').1
    exact ⟨a, c, hc, hcle.trans (by simp; omega)⟩

private lemma isCycle_cons_of_nbt {V : Type*} {G : SimpleGraph V} {u v : V} {g : ℕ}
    (hg3 : 3 ≤ g) (hg : (g : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {p : G.Walk v u}
    (hlen : p.length = g - 1) (hnb : walkIsNBTFrom u p) : (Walk.cons huv p).IsCycle := by
  have hp : p.IsPath := by
    rw [Walk.isPath_def]; by_contra hnodup
    obtain ⟨z, q₁, q₂, q₃, hq₂pos, hpeq⟩ := exists_closed_subwalk_of_not_nodup_support p hnodup
    obtain ⟨_, p', hp'⟩ := walkIsNBTFrom_append (hpeq ▸ hnb)
    obtain ⟨_, c, hc, hcle⟩ :=
      exists_isCycle_le_of_walkIsNBTFrom q₂.length q₂ rfl hq₂pos (walkIsNBTFrom_append hp').1
    have := congrArg Walk.length hpeq; simp only [Walk.length_append] at this
    exact not_lt_of_ge (ENat.natCast_le_natCast.mp (hg.trans hc.egirth_le_length)) (by omega)
  refine (Walk.cons_isCycle_iff p huv).mpr ⟨hp, fun hmem ↦ ?_⟩
  have := hp.getVert_injOn (x₁ := 0) (x₂ := p.length - 1) (by simp) (by simp)
    (by simpa [Walk.penultimate] using (hp.mk_end_mem_edges_iff.mp hmem).1)
  omega

private lemma walkIsNBTFrom_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} {p : G.Walk a b}, p.IsPath →
      ∀ {prev : V}, (¬ p.Nil → p.snd ≠ prev) → walkIsNBTFrom prev p
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons _ q, hp, _, hprev => ⟨by simpa using hprev (by simp),
    walkIsNBTFrom_of_isPath hp.of_cons fun hq heq ↦ ((Walk.cons_isPath_iff _ _).mp hp).2
      (heq ▸ List.mem_of_mem_tail (q.snd_mem_tail_support hq))⟩

private lemma walkLastVert_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (prev : V) {p : G.Walk a b}, ¬ p.Nil → walkLastVert prev p ∈ p.support
  | _, _, _, .nil, h => by simp at h | _, _, _, .cons _ .nil, _ => by simp [walkLastVert]
  | a, _, _, .cons _ (.cons _ _), _ =>
    List.mem_cons_of_mem _ (walkLastVert_mem_support a (by simp))

private lemma nbt_of_isCycle_cons {V : Type*} {G : SimpleGraph V} {u v : V} {huv : G.Adj u v}
    {p : G.Walk v u} (hc : (Walk.cons huv p).IsCycle) :
    walkIsNBTFrom u p ∧ walkLastVert u p ≠ v := by
  have h3 := hc.three_le_length; have hp := ((Walk.cons_isCycle_iff p huv).mp hc).1
  cases p with | nil => simp at h3 | cons _ r => cases r with | nil => simp at h3 | cons h₂ s =>
  refine ⟨walkIsNBTFrom_of_isPath hp fun _ heq ↦ ?_, fun heq ↦
    ((Walk.cons_isPath_iff _ _).mp hp).2 (heq ▸ walkLastVert_mem_support v (by simp))⟩
  have h := hp.of_cons.getVert_injOn (x₁ := 0) (x₂ := (Walk.cons h₂ s).length)
    (by simp) (by simp) (by simpa using heq)
  simp at h

private noncomputable def nbtFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (target forbid : V) (m : ℕ) (prev curr : V) :
    Finset (G.Walk curr target) := by
  classical exact (G.finsetWalkLength m curr target).filter fun p ↦
    walkIsNBTFrom prev p ∧ walkLastVert prev p ≠ forbid

private lemma mem_nbtFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {target forbid : V} {m : ℕ} {prev curr : V}
    {p : G.Walk curr target} : p ∈ nbtFinset G target forbid m prev curr ↔
      p.length = m ∧ walkIsNBTFrom prev p ∧ walkLastVert prev p ≠ forbid := by
  classical simp [nbtFinset, mem_finsetWalkLength_iff]

private lemma card_nbtFinset_eq_countNBTEnds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (nbrs : V → List V)
    (hnodup : ∀ u, (nbrs u).Nodup) (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u) (target forbid : V) :
    ∀ (m : ℕ) (prev curr : V),
      #(nbtFinset G target forbid m prev curr) = countNBTEnds nbrs target forbid m prev curr
  | 0, prev, curr => by
    rw [countNBTEnds]; split_ifs with h
    · obtain ⟨rfl, hpf⟩ := h; rw [Finset.card_eq_one]
      exact ⟨.nil, Finset.ext fun p ↦ by
        cases p <;> simp [mem_nbtFinset, walkLastVert, walkIsNBTFrom, hpf]⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro (_ | ⟨_, _⟩) hp
      · exact h ⟨rfl, (mem_nbtFinset.mp hp).2.2⟩
      · exact Nat.succ_ne_zero _ (mem_nbtFinset.mp hp).1
  | m + 1, prev, curr => by
    let nexts := ((nbrs curr).filter (· ≠ prev)).toFinset
    have hcard : #(nbtFinset G target forbid (m + 1) prev curr) =
        #(nexts.sigma fun nxt ↦ nbtFinset G target forbid m curr nxt) := by
      refine Finset.card_bij (fun p hp ↦ match p with
        | .nil => absurd (mem_nbtFinset.mp hp).1 (by simp)
        | .cons (v := nxt) _ q => ⟨nxt, q⟩) ?_ ?_ ?_
      · rintro (_ | ⟨h', q⟩) hp
        · exact absurd (mem_nbtFinset.mp hp).1 (by simp)
        · rw [mem_nbtFinset] at hp; exact Finset.mem_sigma.mpr ⟨by
            simp [nexts, (hadj curr _).mp h', hp.2.1.1],
            mem_nbtFinset.mpr ⟨by simpa using hp.1, hp.2.1.2, hp.2.2⟩⟩
      · rintro (_ | ⟨_, _⟩) h₁ (_ | ⟨_, _⟩) h₂ heq
        · exact absurd (mem_nbtFinset.mp h₁).1 (Nat.zero_ne_add_one m)
        · exact absurd (mem_nbtFinset.mp h₁).1 (Nat.zero_ne_add_one m)
        · exact absurd (mem_nbtFinset.mp h₂).1 (Nat.zero_ne_add_one m)
        · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp heq; cases hq; rfl
      · rintro ⟨nxt, q⟩ hm; rw [Finset.mem_sigma, mem_nbtFinset] at hm
        simp only [nexts, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hm
        exact ⟨.cons ((hadj curr nxt).mpr hm.1.1) q,
          mem_nbtFinset.mpr ⟨by simp [hm.2.1], ⟨hm.1.2, hm.2.2.1⟩, hm.2.2.2⟩, rfl⟩
    rw [hcard, Finset.card_sigma, countNBTEnds, foldl_add_eq_sum, Nat.zero_add,
      List.sum_toFinset _ ((hnodup curr).filter _)]
    exact congrArg _ (List.map_congr_left fun nxt _ ↦
      card_nbtFinset_eq_countNBTEnds nbrs hnodup hadj target forbid m curr nxt)

private lemma edgeCycleCount_eq_countNBTEnds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (nbrs : V → List V) (hnodup : ∀ u, (nbrs u).Nodup)
    (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u) {g : ℕ} (hg3 : 3 ≤ g) (hg : G.egirth = (g : ℕ∞))
    {u v : V} (huv : G.Adj u v) :
    G.edgeCycleCountOfLength g s(u, v) = countNBTEnds nbrs u v (g - 1) u v := by
  classical
  let mk : ∀ p ∈ nbtFinset G u v (g - 1) u v, (Walk.cons huv p).IsCycle := fun p hp ↦
    isCycle_cons_of_nbt hg3 hg.ge huv (mem_nbtFinset.mp hp).1 (mem_nbtFinset.mp hp).2.1
  rw [← card_nbtFinset_eq_countNBTEnds nbrs hnodup hadj u v (g - 1) u v,
    edgeCycleCountOfLength_def, eq_comm]
  refine Finset.card_bij (fun p hp ↦ SimpleCycle.ofWalk (Walk.cons huv p) (mk p hp)) ?_ ?_ ?_
  · intro p hp; rw [mem_edgeCyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨by have h := (mem_nbtFinset.mp hp).1; rw [Walk.length_cons, h]; omega,
      by simp [Walk.edges_cons]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hw, hrot⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff _ (mk p₁ hp₁) _ (mk p₂ hp₂)).mp heq
    rw [Walk.rotate, Walk.dropUntil_first, Walk.takeUntil_first, Walk.append_nil] at hrot
    rcases hrot with hEq | hRev
    · cases hEq; rfl
    · have hs := congrArg Walk.snd hRev; rw [Walk.snd_cons, Walk.snd_reverse] at hs
      exact ((mk p₁ hp₁).snd_ne_penultimate (by simpa using hs)).elim
  · intro γ hγ; rw [mem_edgeCyclesOfLength] at hγ; obtain ⟨_, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk, SimpleCycle.mem_edges_ofWalk_iff] at hγ
    have hus := c₀.fst_mem_support_of_mem_edges hγ.2
    let c₁ := c₀.rotate u hus; have hc₁ := hc₀.rotate hus
    have hor := hc₁.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges
      ((c₀.rotate_edges u hus).mem_iff.mpr hγ.2)
    obtain ⟨c, hc, hcs, hcl, hce⟩ : ∃ c : G.Walk u u, ∃ hc : c.IsCycle,
        c.snd = v ∧ c.length = g ∧ SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ :=
      if h : c₁.snd = v then ⟨c₁, hc₁, h, (Walk.length_rotate c₀ u hus).trans hγ.1,
        SimpleCycle.ofWalk_rotate c₀ hc₀ hus⟩
      else ⟨c₁.reverse, hc₁.reverse, by rw [Walk.snd_reverse]; exact (hor.resolve_left
        (Ne.symm h)).symm, by simp [c₁, hγ.1],
        (SimpleCycle.ofWalk_reverse _ _).trans (SimpleCycle.ofWalk_rotate c₀ hc₀ hus)⟩
    cases hc_eq : c with | nil => exact (hc.ne_nil hc_eq).elim | @cons _ w _ _ p =>
    have hwv : w = v := by simpa [hc_eq] using hcs
    subst hwv; subst hc_eq; obtain ⟨hnb, hlast⟩ := nbt_of_isCycle_cons hc
    exact ⟨p, mem_nbtFinset.mpr ⟨by rw [← hcl, Walk.length_cons]; omega, hnb, hlast⟩, hce⟩

private lemma no_short_isCycle_of_hasNoShortNBT {n : ℕ} {G : SimpleGraph (Fin n)}
    (nbrs : Fin n → List (Fin n)) (hnodup : ∀ u, (nbrs u).Nodup)
    (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u) {g : ℕ} {u : Fin n}
    (hno : hasNoShortNBT nbrs g u = true) {c : G.Walk u u} (hc : c.IsCycle) : g ≤ c.length := by
  classical
  by_contra! hlt; have h3 := hc.three_le_length
  cases hc_eq : c with | nil => exact hc.ne_nil hc_eq | @cons _ v _ huv p =>
  obtain ⟨hnb, hlast⟩ := nbt_of_isCycle_cons (hc_eq ▸ hc)
  have hpos : 0 < countNBTEnds nbrs u v (c.length - 1) u v := by
    rw [← card_nbtFinset_eq_countNBTEnds nbrs hnodup hadj u v (c.length - 1) u v]
    exact Finset.card_pos.mpr ⟨p, mem_nbtFinset.mpr
      ⟨by rw [hc_eq, Walk.length_cons]; omega, hnb, hlast⟩⟩
  have hℓ := List.all_eq_true.mp hno c.length (List.mem_range.mpr hlt)
  split_ifs at hℓ with hlt3
  · omega
  · have hv := List.all_eq_true.mp hℓ v ((hadj u v).mp huv); simp only [beq_iff_eq] at hv; omega

private lemma egirth_le_of_countNBTEnds_pos {n : ℕ} {G : SimpleGraph (Fin n)}
    (nbrs : Fin n → List (Fin n)) (hnodup : ∀ u, (nbrs u).Nodup)
    (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u) {g : ℕ} (hg3 : 3 ≤ g)
    (hge : (g : ℕ∞) ≤ G.egirth) {r₀ v : Fin n} (hv : v ∈ nbrs r₀)
    (hpos : 0 < countNBTEnds nbrs r₀ v (g - 1) r₀ v) : G.egirth ≤ (g : ℕ∞) := by
  classical
  rw [← card_nbtFinset_eq_countNBTEnds nbrs hnodup hadj r₀ v (g - 1) r₀ v] at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos; rw [mem_nbtFinset] at hp
  have hadj₀ : G.Adj r₀ v := (hadj r₀ v).mpr hv
  have hlen : (Walk.cons hadj₀ p).length = g := by rw [Walk.length_cons, hp.1]; omega
  exact (isCycle_cons_of_nbt hg3 hge hadj₀ hp.1 hp.2.1).egirth_le_length.trans_eq (by rw [hlen])

private def autPow {V : Type*} {G : SimpleGraph V} (σ : G ≃g G) : ℕ → (G ≃g G)
  | 0 => RelIso.refl _ | m + 1 => (autPow σ m).trans σ

private lemma autPow_apply {V : Type*} {G : SimpleGraph V} (σ : G ≃g G) (m : ℕ) (x : V) :
    (autPow σ m) x = (σ^[m]) x := by
  induction m with
  | zero => rfl
  | succ m ih => change σ ((autPow σ m) x) = _; rw [ih, Function.iterate_succ_apply']

private lemma neighborFinset_eq_toFinset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (nbrs : V → List V) (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u) (u : V) :
    G.neighborFinset u = (nbrs u).toFinset :=
  Finset.ext fun v ↦ by rw [mem_neighborFinset, List.mem_toFinset, hadj]

private lemma isVGRWith_of_bijection {n k g lam : ℕ} {G : SimpleGraph (Fin n)}
    (nbrs : Fin n → List (Fin n)) (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u)
    (hnodup : ∀ u, (nbrs u).Nodup) (hg3 : 3 ≤ g) (hlam : 0 < lam) (f gfn : Fin n → Fin n)
    (reps : List (Fin n)) (hne : reps ≠ []) (repOf : Fin n → Fin n) (powOf : Fin n → ℕ)
    (hiso : (List.finRange n).all (fun u ↦ f (gfn u) == u && gfn (f u) == u &&
      (nbrs u).all (fun v ↦ decide (f v ∈ nbrs (f u))) &&
      (nbrs u).all (fun v ↦ decide (gfn v ∈ nbrs (gfn u))) &&
      decide (repOf u ∈ reps) && (f^[powOf u]) (repOf u) == u) = true)
    (hcheck : reps.all (fun r ↦ (nbrs r).length == k && hasNoShortNBT nbrs g r &&
      vertCountNBT nbrs g r == 2 * lam) = true) : IsVGRWith G n k g lam := by
  classical
  have hp : ∀ x, f (gfn x) = x ∧ gfn (f x) = x ∧ (∀ v ∈ nbrs x, f v ∈ nbrs (f x)) ∧
      (∀ v ∈ nbrs x, gfn v ∈ nbrs (gfn x)) ∧ repOf x ∈ reps ∧
      (f^[powOf x]) (repOf x) = x := fun x ↦ by
    have hx := List.all_eq_true.mp hiso x (List.mem_finRange x)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hx
    exact ⟨hx.1.1.1.1.1, hx.1.1.1.1.2, hx.1.1.1.2, hx.1.1.2, hx.1.2, hx.2⟩
  let σ : G ≃g G := ⟨⟨f, gfn, fun x ↦ (hp x).2.1, fun x ↦ (hp x).1⟩, fun {u v} ↦ by
    rw [hadj, hadj]
    exact ⟨fun hm ↦ by simpa [(hp u).2.1, (hp v).2.1] using (hp (f u)).2.2.2.1 (f v) hm,
      (hp u).2.2.1 v⟩⟩
  have horb : ∀ u, ∃ r ∈ reps, ∃ φ : G ≃g G, φ r = u := fun u ↦
    ⟨repOf u, (hp u).2.2.2.2.1, autPow σ (powOf u), by rw [autPow_apply]; exact (hp u).2.2.2.2.2⟩
  have hrep : ∀ r ∈ reps, (nbrs r).length = k ∧ hasNoShortNBT nbrs g r = true ∧
      vertCountNBT nbrs g r = 2 * lam := fun r hr ↦ by
    have hb := List.all_eq_true.mp hcheck r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact ⟨hb.1.1, hb.1.2, hb.2⟩
  have hreg : G.IsRegularOfDegree k := fun u ↦ by
    obtain ⟨r, hr, φ, rfl⟩ := horb u
    rw [φ.degree_eq r, ← card_neighborFinset_eq_degree, neighborFinset_eq_toFinset nbrs hadj,
      List.toFinset_card_of_nodup (hnodup r), (hrep r hr).1]
  have hg_ge : (g : ℕ∞) ≤ G.egirth := le_egirth.mpr fun u c hc ↦ by
    obtain ⟨r, hr, φ, rfl⟩ := horb u
    exact Nat.cast_le.mpr (by
      simpa using no_short_isCycle_of_hasNoShortNBT nbrs hnodup hadj (hrep r hr).2.1
        ((Walk.isCycle_copy (c.map φ.symm.toHom) (φ.symm_apply_apply r)).mpr
          (hc.map φ.symm.injective)))
  have hg_eq : G.egirth = (g : ℕ∞) := le_antisymm (by
    obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil reps hne; by_contra! hgt
    have hs := (hrep r₀ hr₀).2.2
    rw [vertCountNBT, foldl_add_eq_sum, Nat.zero_add, List.sum_eq_zero_iff.mpr fun _ hx ↦ by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; by_contra h0
      exact not_lt_of_ge (egirth_le_of_countNBTEnds_pos nbrs hnodup hadj hg3 hg_ge hv
        (Nat.pos_of_ne_zero h0)) hgt] at hs
    omega) hg_ge
  have hcnt : ∀ u : Fin n, vertexCycleCount G g u = lam := fun u ↦ by
    obtain ⟨r, hr, φ, rfl⟩ := horb u; rw [iso_vertexCycleCount_eq φ g r]
    have h2 := two_mul_vertexCycleCount_eq_sum G g r
    rw [neighborFinset_eq_toFinset nbrs hadj, List.sum_toFinset _ (hnodup r),
      List.map_congr_left fun v hv ↦ edgeCycleCount_eq_countNBTEnds nbrs hnodup hadj hg3 hg_eq
        ((hadj r v).mpr hv), ← Nat.zero_add (List.map _ _).sum, ← foldl_add_eq_sum] at h2
    have := (hrep r hr).2.2; change 2 * vertexCycleCount G g r = vertCountNBT nbrs g r at h2; omega
  exact (isVGRWith_iff G n k g lam).mpr ⟨Fintype.card_fin n, hreg, hg_eq, hcnt⟩

private lemma vertexSignature_of_nbt {n g : ℕ} {G : SimpleGraph (Fin n)} [G.LocallyFinite]
    (nbrs : Fin n → List (Fin n)) (hnodup : ∀ u, (nbrs u).Nodup)
    (hadj : ∀ u v, G.Adj u v ↔ v ∈ nbrs u) (hg3 : 3 ≤ g) (hg : G.egirth = (g : ℕ∞))
    (u : Fin n) :
    vertexSignature G g u = ↑((nbrs u).map fun v ↦ countNBTEnds nbrs u v (g - 1) u v) := by
  classical
  rw [vertexSignature_def, neighborFinset_eq_toFinset nbrs hadj, List.toFinset_val,
    List.dedup_eq_self.mpr (hnodup u), Multiset.map_coe]
  exact congrArg ((↑·) : List ℕ → Multiset ℕ) (List.map_congr_left fun v hv ↦
    edgeCycleCount_eq_countNBTEnds nbrs hnodup hadj hg3 hg ((hadj u v).mpr hv))

private def periodicNbrs (n d : ℕ) [NeZero n] (offs : ℕ → List ℕ) (u : Fin n) : List (Fin n) :=
  (offs (u.val % d)).map fun s ↦ ⟨(u.val + s) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-! ### 3. Figure 1: Asymmetric `egr(20, 4, 4, 1)` and `vgr(20, 4, 4, 2)` -/

/-- Neighbor list of each vertex in the asymmetric `egr(20, 4, 4, 1)` graph (`Fig. 1`). -/
@[expose] def fig1Neighbors (u : Fin 20) : List (Fin 20) := match u.val with
  | 0 => [2, 4, 5, 16] | 1 => [3, 5, 6, 13] | 2 => [0, 6, 7, 19] | 3 => [1, 7, 8, 17]
  | 4 => [0, 9, 15, 18] | 5 => [0, 1, 9, 10] | 6 => [1, 2, 10, 11] | 7 => [2, 3, 11, 12]
  | 8 => [3, 9, 12, 14] | 9 => [4, 5, 8, 11] | 10 => [5, 6, 15, 18] | 11 => [6, 7, 9, 14]
  | 12 => [7, 8, 15, 16] | 13 => [1, 14, 17, 18] | 14 => [8, 11, 13, 19] | 15 => [4, 10, 12, 17]
  | 16 => [0, 12, 17, 19] | 17 => [3, 13, 15, 16] | 18 => [4, 10, 13, 19] | _ => [2, 14, 16, 18]

private lemma fig1_nodup : ∀ u : Fin 20, (fig1Neighbors u).Nodup := by decide

/-- The asymmetric `egr(20, 4, 4, 1)` graph on `Fin 20` from Figure 1 of `arXiv:2408.14557v1`. -/
def fig1AsymmetricGraph : SimpleGraph (Fin 20) := listGraph fig1Neighbors (by decide) (by decide)

/-- Decidable adjacency on `fig1AsymmetricGraph`. -/
instance instDecidableRelFig1AsymmetricGraphAdj : DecidableRel fig1AsymmetricGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ fig1Neighbors u))

/-- Adjacency characterization for `fig1AsymmetricGraph`. -/
@[simp, grind =] theorem fig1AsymmetricGraph_adj (u v : Fin 20) :
    fig1AsymmetricGraph.Adj u v ↔ v ∈ fig1Neighbors u := Iff.rfl

/-- `fig1AsymmetricGraph` is edge-girth-regular `egr(20, 4, 4, 1)`. -/
theorem isEdgeGirthRegular_fig1AsymmetricGraph :
    fig1AsymmetricGraph.IsEdgeGirthRegular 20 4 4 1 := by
  have hc : (List.finRange 20).all (fun u ↦ (fig1Neighbors u).length == 4 &&
      hasNoShortNBT fig1Neighbors 4 u &&
      (fig1Neighbors u).all fun v ↦ countNBTEnds fig1Neighbors u v 3 u v == 1) = true := by decide
  have hp := fun u ↦ by
    have hu := List.all_eq_true.mp hc u (List.mem_finRange u)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hu; exact hu
  have hg_ge : (4 : ℕ∞) ≤ fig1AsymmetricGraph.egirth := le_egirth.mpr fun u c hcy ↦
    Nat.cast_le.mpr (no_short_isCycle_of_hasNoShortNBT fig1Neighbors fig1_nodup
      (fun _ _ ↦ Iff.rfl) (hp u).1.2 hcy)
  have hg_eq : fig1AsymmetricGraph.egirth = 4 := le_antisymm (egirth_le_of_countNBTEnds_pos
    fig1Neighbors fig1_nodup (fun _ _ ↦ Iff.rfl) (by decide) hg_ge
    (by decide : (2 : Fin 20) ∈ fig1Neighbors 0)
    (by rw [(hp 0).2 2 (by decide)]; decide)) hg_ge
  refine (isEdgeGirthRegular_iff _ 20 4 4 1).mpr ⟨Fintype.card_fin 20, fun u ↦ ?_, hg_eq, ?_⟩
  · rw [← card_neighborFinset_eq_degree, neighborFinset_eq_toFinset fig1Neighbors
      (fun _ _ ↦ Iff.rfl), List.toFinset_card_of_nodup (fig1_nodup u), (hp u).1.1]
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, fig1AsymmetricGraph_adj] at he
    rw [edgeCycleCount_eq_countNBTEnds fig1Neighbors fig1_nodup (fun _ _ ↦ Iff.rfl)
      (by decide) hg_eq he]; exact (hp u).2 v he

/-- `fig1AsymmetricGraph` is vertex-girth-regular `vgr(20, 4, 4, 2)`. -/
theorem isVGRWith_fig1AsymmetricGraph : IsVGRWith fig1AsymmetricGraph 20 4 4 2 := by
  have h := isEdgeGirthRegular_fig1AsymmetricGraph
  refine (isVGRWith_iff _ 20 4 4 2).mpr ⟨h.card_eq, h.isRegularOfDegree, h.egirth_eq, fun u ↦ ?_⟩
  have h2 := two_mul_vertexCycleCount_eq_sum fig1AsymmetricGraph 4 u
  rw [Finset.sum_congr rfl fun v hv ↦ h.edgeCycleCountOfLength_eq ((mem_edgeSet _).mpr
      ((mem_neighborFinset _ _ _).mp hv)), Finset.sum_const, smul_eq_mul,
    card_neighborFinset_eq_degree, h.degree_eq u] at h2; omega

private def fig1D5Val (i : Fin 20) : ℕ := match i.val with
  | 0 | 1 | 2 | 13 | 14 | 15 | 19 => 18 | 3 | 7 | 8 | 12 => 22 | 9 => 16 | _ => 20

private def listD5 (i : Fin 20) : ℕ :=
  (fig1Neighbors i).foldl (fun a j ↦ a + (fig1Neighbors j).foldl (fun b k ↦ b +
    (fig1Neighbors k).foldl (fun c l ↦ c + (fig1Neighbors l).foldl
      (fun d m ↦ d + if m ∈ fig1Neighbors i then 1 else 0) 0) 0) 0) 0

private def listC1 (i : Fin 20) : ℕ :=
  fig1D5Val i * 100 + (fig1Neighbors i).foldl (fun a j ↦ a + fig1D5Val j) 0

private def listC2 (i : Fin 20) : ℕ :=
  listC1 i * 100 + (fig1Neighbors i).foldl (fun a j ↦ a + listC1 j ^ 2) 0

private lemma foldl_fig1_iso (φ : fig1AsymmetricGraph ≃g fig1AsymmetricGraph)
    (f : Fin 20 → ℕ) (i : Fin 20) :
    (fig1Neighbors (φ i)).foldl (fun a j ↦ a + f j) 0 =
      (fig1Neighbors i).foldl (fun a j ↦ a + f (φ j)) 0 := by
  have hsum : ∀ x (g : Fin 20 → ℕ), (fig1Neighbors x).foldl (fun a j ↦ a + g j) 0 =
      ∑ j ∈ fig1AsymmetricGraph.neighborFinset x, g j := fun x g ↦ by
    rw [neighborFinset_eq_toFinset fig1Neighbors (fun _ _ ↦ Iff.rfl),
      List.sum_toFinset _ (fig1_nodup x), foldl_add_eq_sum, Nat.zero_add]
  rw [hsum, hsum, neighborFinset_iso_map, Finset.sum_map]; rfl

/-- Every graph automorphism of `fig1AsymmetricGraph` is the identity `RelIso.refl _`. -/
theorem aut_eq_refl_fig1AsymmetricGraph
    (φ : fig1AsymmetricGraph ≃g fig1AsymmetricGraph) : φ = RelIso.refl _ := by
  have hd5 : ∀ x, listD5 x = fig1D5Val x := fun x ↦ beq_iff_eq.mp (List.all_eq_true.mp
    (by decide : (List.finRange 20).all (fun i ↦ listD5 i == fig1D5Val i) = true)
    x (List.mem_finRange x))
  have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange 20)).mp
    (by decide : ((List.finRange 20).map listC2).Nodup)
  have hval : ∀ x, fig1D5Val (φ x) = fig1D5Val x := fun x ↦ (hd5 (φ x)).symm.trans
    ((by simp only [listD5, foldl_fig1_iso φ, ← fig1AsymmetricGraph_adj, φ.map_rel_iff] :
      listD5 (φ x) = listD5 x).trans (hd5 x))
  have hc1 : ∀ x, listC1 (φ x) = listC1 x := fun x ↦ by simp only [listC1, hval, foldl_fig1_iso φ]
  have hc2 : ∀ x, listC2 (φ x) = listC2 x := fun x ↦ by simp only [listC2, hc1, foldl_fig1_iso φ]
  exact RelIso.ext fun i ↦ hinj (φ i) (List.mem_finRange _) i (List.mem_finRange _) (hc2 i)

/-- `fig1AsymmetricGraph` has a trivial automorphism group (`Subsingleton`). -/
theorem subsingleton_aut_fig1AsymmetricGraph :
    Subsingleton (fig1AsymmetricGraph ≃g fig1AsymmetricGraph) :=
  ⟨fun φ ψ ↦ (aut_eq_refl_fig1AsymmetricGraph φ).trans (aut_eq_refl_fig1AsymmetricGraph ψ).symm⟩

/-- `fig1AsymmetricGraph` is not edge-transitive. -/
theorem not_isEdgeTransitive_fig1AsymmetricGraph : ¬ fig1AsymmetricGraph.IsEdgeTransitive := by
  intro het; obtain ⟨φ, hφ⟩ := het (by decide : fig1AsymmetricGraph.Adj 0 2)
    (by decide : fig1AsymmetricGraph.Adj 0 4)
  rw [aut_eq_refl_fig1AsymmetricGraph φ] at hφ
  exact (by decide : s((0 : Fin 20), 2) ≠ s(0, 4)) hφ

/-- `fig1AsymmetricGraph` is not vertex-transitive. -/
theorem not_vertexTransitive_fig1AsymmetricGraph :
    ¬ (∀ u v : Fin 20, ∃ φ : fig1AsymmetricGraph ≃g fig1AsymmetricGraph, φ u = v) := by
  intro hvt; obtain ⟨φ, hφ⟩ := hvt 0 1
  rw [aut_eq_refl_fig1AsymmetricGraph φ] at hφ; exact (by decide : (0 : Fin 20) ≠ 1) hφ

/-! ### 4. Figure 4: `vgr(42, 3, 8, 8)` (Non-Bipartite) and `vgr(48, 3, 8, 9)` (Bipartite) -/

private def fig4_42Offs (r : ℕ) : List ℕ :=
  match r % 3 with | 0 => [1, 8, 41] | 1 => [1, 21, 41] | _ => [1, 34, 41]

/-- The extremal `vgr(42, 3, 8, 8)` graph on `Fin 42` from Figure 4 (left). -/
def fig4Graph42 : SimpleGraph (Fin 42) :=
  listGraph (periodicNbrs 42 3 fig4_42Offs) (by decide) (by decide)

/-- Adjacency characterization for `fig4Graph42`. -/
@[simp, grind =] theorem fig4Graph42_adj (u v : Fin 42) :
    fig4Graph42.Adj u v ↔
      ∃ s ∈ (match u.val % 3 with | 0 => [1, 8, 41] | 1 => [1, 21, 41] | _ => [1, 34, 41]),
        v.val = (u.val + s) % 42 := by
  change v ∈ periodicNbrs 42 3 fig4_42Offs u ↔ _
  simp only [periodicNbrs, fig4_42Offs, Nat.mod_mod, List.mem_map, Fin.ext_iff, eq_comm]; rfl

/-- Decidable adjacency on `fig4Graph42`. -/
instance instDecidableRelFig4Graph42Adj : DecidableRel fig4Graph42.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig4Graph42_adj u v)

/-- `fig4Graph42` is vertex-girth-regular `vgr(42, 3, 8, 8)`. -/
theorem isVGRWith_fig4Graph42 : IsVGRWith fig4Graph42 42 3 8 8 :=
  isVGRWith_of_bijection (periodicNbrs 42 3 fig4_42Offs) (fun _ _ ↦ Iff.rfl) (by decide)
    (by decide) (by decide) (fun x ↦ ⟨(x.val + 3) % 42, by omega⟩)
    (fun x ↦ ⟨(x.val + 39) % 42, by omega⟩) [0, 1, 2] (by decide)
    (fun u ↦ ⟨u.val % 3, by omega⟩) (fun u ↦ u.val / 3) (by decide) (by decide)

/-- Upper bound `n(3, 8, 8) ≤ 42` witnessed by `fig4Graph42`. -/
theorem vgrMinOrder_three_eight_eight_le : vgrMinOrder 3 8 8 ≤ 42 :=
  isVGRWith_fig4Graph42.vgrMinOrder_le

/-- `fig4Graph42` is not bipartite (via the odd `9`-cycle `0 - 1 - 2 - 3 - 4 - 5 - 6 - 7 - 8 - 0`),
demonstrating that even-girth VGR graphs need not be bipartite. -/
theorem not_isBipartite_fig4Graph42 : ¬ fig4Graph42.IsBipartite := fun hbip ↦ by
  let w : fig4Graph42.Walk 0 0 := .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
    (.cons (v := 3) (by decide) (.cons (v := 4) (by decide) (.cons (v := 5) (by decide)
      (.cons (v := 6) (by decide) (.cons (v := 7) (by decide) (.cons (v := 8) (by decide)
        (.cons (v := 0) (by decide) .nil))))))))
  exact (by decide : ¬ Even (9 : ℕ))
    (isBipartite_iff_forall_walk_even_length.mp hbip 0 w)

private def fig4_48Offs (r : ℕ) : List ℕ :=
  match r % 4 with | 0 => [1, 29, 47] | 1 => [1, 19, 47] | 2 => [1, 41, 47] | _ => [1, 7, 47]

/-- The extremal bipartite `vgr(48, 3, 8, 9)` graph on `Fin 48` from Figure 4 (right). -/
def fig4Graph48 : SimpleGraph (Fin 48) :=
  listGraph (periodicNbrs 48 4 fig4_48Offs) (by decide) (by decide)

/-- Adjacency characterization for `fig4Graph48`. -/
@[simp, grind =] theorem fig4Graph48_adj (u v : Fin 48) :
    fig4Graph48.Adj u v ↔
      ∃ s ∈ (match u.val % 4 with
          | 0 => [1, 29, 47] | 1 => [1, 19, 47] | 2 => [1, 41, 47] | _ => [1, 7, 47]),
        v.val = (u.val + s) % 48 := by
  change v ∈ periodicNbrs 48 4 fig4_48Offs u ↔ _
  simp only [periodicNbrs, fig4_48Offs, Nat.mod_mod, List.mem_map, Fin.ext_iff, eq_comm]; rfl

/-- Decidable adjacency on `fig4Graph48`. -/
instance instDecidableRelFig4Graph48Adj : DecidableRel fig4Graph48.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig4Graph48_adj u v)

/-- `fig4Graph48` is vertex-girth-regular `vgr(48, 3, 8, 9)`. -/
theorem isVGRWith_fig4Graph48 : IsVGRWith fig4Graph48 48 3 8 9 :=
  isVGRWith_of_bijection (periodicNbrs 48 4 fig4_48Offs) (fun _ _ ↦ Iff.rfl) (by decide)
    (by decide) (by decide) (fun x ↦ ⟨(x.val + 4) % 48, by omega⟩)
    (fun x ↦ ⟨(x.val + 44) % 48, by omega⟩) [0, 1, 2, 3] (by decide)
    (fun u ↦ ⟨u.val % 4, by omega⟩) (fun u ↦ u.val / 4) (by decide) (by decide)

/-- `fig4Graph48` is bipartite via vertex parity `i ↦ i.val % 2`. -/
theorem isBipartite_fig4Graph48 : fig4Graph48.IsBipartite := by
  have hp : (List.finRange 48).all (fun u ↦ (periodicNbrs 48 4 fig4_48Offs u).all
      (fun v ↦ u.val % 2 != v.val % 2)) = true := by decide
  exact ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, by omega⟩) fun {u v} huv ↦ by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hp u (List.mem_finRange u)) v huv
    simp only [bne_iff_ne, ne_eq, Fin.ext_iff] at h ⊢; exact h⟩

/-- Upper bound `n(3, 8, 9) ≤ 48` witnessed by `fig4Graph48`. -/
theorem vgrMinOrder_three_eight_nine_le : vgrMinOrder 3 8 9 ≤ 48 :=
  isVGRWith_fig4Graph48.vgrMinOrder_le

/-! ### 5. Figure 5: Generalized Petersen Graph `G(13, 5)` (`vgr(26, 3, 7, 7)`) -/

private def genPetersen13_5Neighbors (u : Fin 26) : List (Fin 26) :=
  if hu : u.val < 13 then
    [⟨(u.val + 1) % 13, by omega⟩, ⟨(u.val + 12) % 13, by omega⟩, ⟨u.val + 13, by omega⟩]
  else
    [⟨13 + (u.val - 13 + 5) % 13, by omega⟩, ⟨13 + (u.val - 13 + 8) % 13, by omega⟩,
      ⟨u.val - 13, by omega⟩]

/-- The generalized Petersen graph `G(13, 5)` on `Fin 26` from Figure 5 (`arXiv:2408.14557v1`). -/
def genPetersen13_5 : SimpleGraph (Fin 26) :=
  listGraph genPetersen13_5Neighbors (by decide) (by decide)

/-- Adjacency characterization for `genPetersen13_5`. -/
@[simp, grind =] theorem genPetersen13_5_adj (u v : Fin 26) :
    genPetersen13_5.Adj u v ↔
      if u.val < 13 then
        v.val = (u.val + 1) % 13 ∨ v.val = (u.val + 12) % 13 ∨ v.val = u.val + 13
      else
        v.val = 13 + (u.val - 13 + 5) % 13 ∨
          v.val = 13 + (u.val - 13 + 8) % 13 ∨ v.val = u.val - 13 := by
  change v ∈ genPetersen13_5Neighbors u ↔ _
  split_ifs with hu <;> simp [genPetersen13_5Neighbors, hu, Fin.ext_iff]

/-- Decidable adjacency on `genPetersen13_5`. -/
instance instDecidableRelGenPetersen13_5Adj : DecidableRel genPetersen13_5.Adj :=
  fun u v ↦ decidable_of_iff' _ (genPetersen13_5_adj u v)

/-- `genPetersen13_5` is vertex-girth-regular `vgr(26, 3, 7, 7)`. -/
theorem isVGRWith_genPetersen13_5 : IsVGRWith genPetersen13_5 26 3 7 7 :=
  isVGRWith_of_bijection genPetersen13_5Neighbors (fun _ _ ↦ Iff.rfl) (by decide)
    (by decide) (by decide)
    (fun u ↦ if u.val < 13 then ⟨(u.val + 1) % 13, by omega⟩
      else ⟨13 + (u.val - 13 + 1) % 13, by omega⟩)
    (fun u ↦ if u.val < 13 then ⟨(u.val + 12) % 13, by omega⟩
      else ⟨13 + (u.val - 13 + 12) % 13, by omega⟩)
    [0, 13] (by decide) (fun u ↦ if u.val < 13 then 0 else 13) (fun u ↦ u.val % 13)
    (by decide) (by decide)

/-- Upper bound `n(3, 7, 7) ≤ 26` witnessed by `genPetersen13_5`. -/
theorem vgrMinOrder_three_seven_seven_le : vgrMinOrder 3 7 7 ≤ 26 :=
  isVGRWith_genPetersen13_5.vgrMinOrder_le

/-! ### 6. Figure 6: Non-Signature-Regular `vgr(25, 4, 5, 8)` Graph -/

private def fig6_25Offs (r : ℕ) : List ℕ :=
  match r % 5 with
  | 0 => [1, 17, 21, 24] | 1 => [1, 4, 12, 24] | 2 => [1, 8, 17, 24]
  | 3 => [1, 13, 21, 24] | _ => [1, 4, 8, 24]

/-- The non-signature-regular `vgr(25, 4, 5, 8)` graph on `Fin 25` from Figure 6. -/
def fig6Graph25 : SimpleGraph (Fin 25) :=
  listGraph (periodicNbrs 25 5 fig6_25Offs) (by decide) (by decide)

/-- Adjacency characterization for `fig6Graph25`. -/
@[simp, grind =] theorem fig6Graph25_adj (u v : Fin 25) :
    fig6Graph25.Adj u v ↔
      ∃ s ∈ (match u.val % 5 with
          | 0 => [1, 17, 21, 24] | 1 => [1, 4, 12, 24] | 2 => [1, 8, 17, 24]
          | 3 => [1, 13, 21, 24] | _ => [1, 4, 8, 24]),
        v.val = (u.val + s) % 25 := by
  change v ∈ periodicNbrs 25 5 fig6_25Offs u ↔ _
  simp only [periodicNbrs, fig6_25Offs, Nat.mod_mod, List.mem_map, Fin.ext_iff, eq_comm]; rfl

/-- Decidable adjacency on `fig6Graph25`. -/
instance instDecidableRelFig6Graph25Adj : DecidableRel fig6Graph25.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig6Graph25_adj u v)

/-- `fig6Graph25` is vertex-girth-regular `vgr(25, 4, 5, 8)`. -/
theorem isVGRWith_fig6Graph25 : IsVGRWith fig6Graph25 25 4 5 8 :=
  isVGRWith_of_bijection (periodicNbrs 25 5 fig6_25Offs) (fun _ _ ↦ Iff.rfl) (by decide)
    (by decide) (by decide) (fun x ↦ ⟨(x.val + 5) % 25, by omega⟩)
    (fun x ↦ ⟨(x.val + 20) % 25, by omega⟩) [0, 1, 2, 3, 4] (by decide)
    (fun u ↦ ⟨u.val % 5, by omega⟩) (fun u ↦ u.val / 5) (by decide) (by decide)

/-- Upper bound `n(4, 5, 8) ≤ 25` witnessed by `fig6Graph25`. -/
theorem vgrMinOrder_four_five_eight_le : vgrMinOrder 4 5 8 ≤ 25 :=
  isVGRWith_fig6Graph25.vgrMinOrder_le

private lemma vertexSignature_fig6Graph25_eq (u : Fin 25) :
    vertexSignature fig6Graph25 5 u =
      if u.val % 5 = 2 then ({4, 4, 4, 4} : Multiset ℕ) else ({5, 4, 4, 3} : Multiset ℕ) := by
  have hall : (List.finRange 25).all (fun x ↦
      ((↑((periodicNbrs 25 5 fig6_25Offs x).map
        fun v ↦ countNBTEnds (periodicNbrs 25 5 fig6_25Offs) x v 4 x v) : Multiset ℕ) ==
        if x.val % 5 = 2 then ({4, 4, 4, 4} : Multiset ℕ)
        else ({5, 4, 4, 3} : Multiset ℕ))) = true := by decide
  rw [vertexSignature_of_nbt (periodicNbrs 25 5 fig6_25Offs) (by decide) (fun _ _ ↦ Iff.rfl)
    (by decide : 3 ≤ 5) isVGRWith_fig6Graph25.egirth_eq u]
  exact beq_iff_eq.mp (List.all_eq_true.mp hall u (List.mem_finRange u))

private lemma fig6_card_sig (target : Multiset ℕ) (b : Bool) (m : ℕ)
    (h1 : ({4, 4, 4, 4} : Multiset ℕ) = target ↔ true = b)
    (h2 : ({5, 4, 4, 3} : Multiset ℕ) = target ↔ false = b)
    (hm : ((Finset.univ : Finset (Fin 25)).filter (fun u ↦ decide (u.val % 5 = 2) = b)).card = m) :
    ((Finset.univ : Finset (Fin 25)).filter
      (fun u ↦ vertexSignature fig6Graph25 5 u = target)).card = m := by
  rw [← hm]; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexSignature_fig6Graph25_eq]
  split_ifs with h <;> [simpa [h] using h1; simpa [h] using h2]

/-- Exactly `20` vertices of `fig6Graph25` have signature `{5, 4, 4, 3}`. -/
theorem card_signature_5443_fig6Graph25 :
    ((Finset.univ : Finset (Fin 25)).filter
      (fun u ↦ vertexSignature fig6Graph25 5 u = ({5, 4, 4, 3} : Multiset ℕ))).card = 20 :=
  fig6_card_sig {5, 4, 4, 3} false 20 (by decide) (by decide) (by decide)

/-- Exactly `5` vertices of `fig6Graph25` have signature `{4, 4, 4, 4}`. -/
theorem card_signature_4444_fig6Graph25 :
    ((Finset.univ : Finset (Fin 25)).filter
      (fun u ↦ vertexSignature fig6Graph25 5 u = ({4, 4, 4, 4} : Multiset ℕ))).card = 5 :=
  fig6_card_sig {4, 4, 4, 4} true 5 (by decide) (by decide) (by decide)

/-- `fig6Graph25` has vertices with distinct girth-cycle signatures (`0` and `2`). -/
theorem exists_ne_vertexSignature_fig6Graph25 :
    ∃ u v : Fin 25, vertexSignature fig6Graph25 5 u ≠ vertexSignature fig6Graph25 5 v :=
  ⟨0, 2, by rw [vertexSignature_fig6Graph25_eq 0, vertexSignature_fig6Graph25_eq 2]; decide⟩

/-- `fig6Graph25` is not edge-girth-regular for any `l : ℕ`. -/
theorem not_isEdgeGirthRegular_fig6Graph25 (l : ℕ) :
    ¬ fig6Graph25.IsEdgeGirthRegular 25 4 5 l := fun hegr ↦
  let ⟨u, v, hne⟩ := exists_ne_vertexSignature_fig6Graph25
  have hsig : ∀ w : Fin 25, vertexSignature fig6Graph25 5 w = Multiset.replicate 4 l := fun w ↦ by
    rw [vertexSignature_def, Multiset.map_congr rfl fun x hx ↦
        hegr.edgeCycleCountOfLength_eq ((mem_edgeSet _).mpr ((mem_neighborFinset _ _ _).mp hx)),
      Multiset.map_const', Finset.card_val, card_neighborFinset_eq_degree, hegr.degree_eq w]
  hne ((hsig u).trans (hsig v).symm)

/-- `fig6Graph25` is not vertex-transitive. -/
theorem not_vertexTransitive_fig6Graph25 :
    ¬ (∀ u v : Fin 25, ∃ φ : fig6Graph25 ≃g fig6Graph25, φ u = v) := fun hvt ↦
  let ⟨u, v, hne⟩ := exists_ne_vertexSignature_fig6Graph25; let ⟨φ, hφ⟩ := hvt u v
  hne ((iso_vertexSignature_eq φ 5 u).symm.trans (congrArg _ hφ))

end Papers.arxiv_2408_14557

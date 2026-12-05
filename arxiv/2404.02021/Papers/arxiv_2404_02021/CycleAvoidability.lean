module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.Avoidability
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pair Densities of Tight Cycles and Links of Cycles

This module formalizes Section 2.4 of Conlon, Fox, Gunby, He,
Mubayi, Suk, and Verstraëte, *On Off-Diagonal Hypergraph Ramsey Numbers* (`arXiv:2404.02021`):

1. **Tight cycles $C_n^{(3)}$ (`Proposition 2.6`, `Lemma 2.8`)**: `tightCycleWalk`, Lemma 2.8
   (`tightCycleWalk_no_long_cycle_and_no_reverse`), walk divisibility by `3`
   (`closedWalk_three_dvd_of_no_long_cycle_and_no_reverse`), and exact `mpair (tightCycle 3 n hn)`
   including the Case-1 `n = 4` counterexample (`2 / 3 ≠ 1 / 2`) and repair for `n = 3` and `n ≥ 5`.
2. **Links of cycles $L_n^{(3)}$ (`Proposition 2.9`, `Lemma 2.10`)**: `linkCycleWalk`,
   `linkCycleWalkGraph`, bipartiteness (`linkCycleWalk_bipartite`), and exact `mpair (linkCycle n)`.

All results use only standard Lean axioms.
-/

namespace Papers.arxiv_2404_02021

open TauCeti.UniformHypergraph Finset

public section

/-! ## Shared Cyclic, Order, and Berge-Acyclicity Helpers -/

private def cycAdd {n : ℕ} (a : Fin n) (k : ℕ) : Fin n := ⟨(a.1 + k) % n, Nat.mod_lt _ a.pos⟩
private def cycSucc {n : ℕ} (i : Fin n) : Fin n := cycAdd i 1

private lemma cycAdd_zero {n : ℕ} (a : Fin n) : cycAdd a 0 = a :=
  Fin.ext (by simp [cycAdd, Nat.mod_eq_of_lt a.2])

private lemma cycAdd_add {n : ℕ} (a : Fin n) (k₁ k₂ : ℕ) :
    cycAdd (cycAdd a k₁) k₂ = cycAdd a (k₁ + k₂) :=
  Fin.ext (by simp [cycAdd, Nat.mod_add_mod, add_assoc])

private lemma cycAdd_self {n : ℕ} (a : Fin n) : cycAdd a n = a :=
  Fin.ext (by simp [cycAdd, Nat.mod_eq_of_lt a.2])

private lemma cycSucc_eq {n : ℕ} (i : Fin n) : cycSucc i = cycAdd i 1 := rfl
private lemma cycSucc_val {n : ℕ} (i : Fin n) : (cycSucc i).1 = (i.1 + 1) % n := rfl

private lemma cycAdd_eq_cycAdd_imp {n : ℕ} {a : Fin n} {j k : ℕ}
    (h : cycAdd a j = cycAdd a k) : j % n = k % n := by
  have hv := congrArg Fin.val h; dsimp [cycAdd] at hv
  exact Nat.ModEq.add_left_cancel' a.1 hv

private lemma cycAdd_eq_self_of_lt {n : ℕ} {a : Fin n} {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    cycAdd a d ≠ a := fun h ↦ by
  have hm := cycAdd_eq_cycAdd_imp (h.trans (cycAdd_zero a).symm)
  rw [Nat.mod_eq_of_lt hdn, Nat.zero_mod] at hm; omega

private lemma cycSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycSucc i ≠ i :=
  cycAdd_eq_self_of_lt (by omega) (by omega)

private lemma cycSucc_cycSucc_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycSucc (cycSucc i) ≠ i := by
  rw [cycSucc_eq, cycSucc_eq, cycAdd_add]; exact cycAdd_eq_self_of_lt (by omega) (by omega)

private lemma cyclicArcFinset_three_eq {n : ℕ} (i : Fin n) :
    cyclicArcFinset n 3 i = {i, cycSucc i, cycAdd i 2} := by
  ext x; simp only [mem_cyclicArcFinset_iff, mem_insert, mem_singleton, Fin.ext_iff,
    cycSucc_val, cycAdd]
  refine ⟨fun ⟨j, hj, hEq⟩ ↦ ?_, ?_⟩
  · rw [← hEq]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · left; simp [Nat.mod_eq_of_lt i.2]
    · right; left; rfl
    · right; right; rfl
  · rintro (h | h | h)
    · exact ⟨0, by omega, by simpa [Nat.mod_eq_of_lt i.2] using h.symm⟩
    · exact ⟨1, by omega, h.symm⟩
    · exact ⟨2, by omega, h.symm⟩

private lemma finset_three_eq_orderEmb {V : Type*} [LinearOrder V] [DecidableEq V]
    (e : Finset V) (he : #e = 3) :
    e = {e.orderEmbOfFin he 0, e.orderEmbOfFin he 1, e.orderEmbOfFin he 2} := by
  ext x; simp only [mem_insert, mem_singleton]
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl) <;> exact orderEmbOfFin_mem e he _⟩
  rcases (range_orderEmbOfFin e he ▸ hx : x ∈ Set.range (e.orderEmbOfFin he)) with ⟨j, rfl⟩
  fin_cases j <;> simp

private lemma orderEmb_lt {V : Type*} (ord : LinearOrder V) {k : ℕ} {s : Finset V}
    (hs : #s = k) {i j : Fin k} (hij : i < j) :
    @LT.lt V ord.toLT (@Finset.orderEmbOfFin V ord s k hs i)
      (@Finset.orderEmbOfFin V ord s k hs j) :=
  (@OrderEmbedding.lt_iff_lt (Fin k) V _ ord.toPreorder
    (@Finset.orderEmbOfFin V ord s k hs) i j).mpr hij

private lemma sorted_triple_eq_ord {V : Type*} [LinearOrder V] [DecidableEq V]
    {a b c x y z : V} (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (heq : ({a, b, c} : Finset V) = {x, y, z}) : a = x ∧ b = y ∧ c = z := by
  have h1 : a ∈ ({x, y, z} : Finset V) := heq ▸ by simp
  have h2 : b ∈ ({x, y, z} : Finset V) := heq ▸ by simp
  have h3 : c ∈ ({x, y, z} : Finset V) := heq ▸ by simp
  have h4 : x ∈ ({a, b, c} : Finset V) := heq.symm ▸ by simp
  have h5 : z ∈ ({a, b, c} : Finset V) := heq.symm ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2 h3 h4 h5
  have hax : a = x := by
    rcases h1 with h | h | h <;> first | exact h | (exfalso; rcases h4 with g | g | g <;> order)
  have hcz : c = z := by
    rcases h3 with h | h | h <;> first | exact h | (exfalso; rcases h5 with g | g | g <;> order)
  exact ⟨hax, by rcases h2 with h | h | h <;> first | exact h | (exfalso; order), hcz⟩

private lemma mem_shadow_pair_of_triple {V : Type*} [DecidableEq V]
    {K : TauCeti.UniformHypergraph 3 V} {e : Finset V} (he : e ∈ K.edges)
    {a b : V} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : ({a, b} : Finset V) ∈ K.shadow :=
  (mem_shadow_iff (by omega)).mpr ⟨card_pair hab, e, he, fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; exact hx.elim (· ▸ ha) (· ▸ hb)⟩

private lemma oriented_triple_eq_of_finset_eq {W : Type*} [DecidableEq W]
    {G : OrientedThreeGraph W} {t₁ t₂ : W × W × W}
    (ht₁ : t₁ ∈ G.edges) (ht₂ : t₂ ∈ G.edges)
    (heq : ({t₁.1, t₁.2.1, t₁.2.2} : Finset W) = {t₂.1, t₂.2.1, t₂.2.2}) : t₁ = t₂ := by
  rcases t₁ with ⟨a, b, c⟩; rcases t₂ with ⟨x, y, z⟩
  obtain ⟨_, _, _⟩ := G.distinct_coords (a, b, c) ht₁
  obtain ⟨_, _, _⟩ := G.distinct_coords (x, y, z) ht₂
  obtain ⟨_, _, _, _, _⟩ := G.no_other_perm a b c ht₁
  have hx : x ∈ ({a, b, c} : Finset W) := heq ▸ by simp
  have hy : y ∈ ({a, b, c} : Finset W) := heq ▸ by simp
  have hz : z ∈ ({a, b, c} : Finset W) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

private lemma two_edge_inter_eq_of_isBergeAcyclic {V : Type*}
    {K : TauCeti.UniformHypergraph 3 V} (hA : IsBergeAcyclic K)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ K.edges) (he₂ : e₂ ∈ K.edges)
    {a b : V} (hab : a ≠ b) (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) :
    e₁ = e₂ := by
  classical
  by_contra hne; apply (isBergeAcyclic_iff.mp hA); rw [hasBergeCycle_iff]
  refine ⟨2, le_rfl, ![a, b], ![e₁, e₂], fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by fin_cases i <;> [exact ⟨ha₁, hb₁⟩; exact ⟨hb₂, ha₂⟩]⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hab | exact absurd hij.symm hab
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne

private lemma three_edge_triangle_eq_of_isBergeAcyclic {V : Type*}
    {K : TauCeti.UniformHypergraph 3 V} (hA : IsBergeAcyclic K)
    {e₁ e₂ e₃ : Finset V} (he₁ : e₁ ∈ K.edges) (he₂ : e₂ ∈ K.edges) (he₃ : e₃ ∈ K.edges)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (hb₂ : b ∈ e₂) (hc₂ : c ∈ e₂)
    (hc₃ : c ∈ e₃) (ha₃ : a ∈ e₃) : e₁ = e₂ ∧ e₂ = e₃ := by
  by_cases h12 : e₁ = e₂
  · subst h12; exact ⟨rfl, two_edge_inter_eq_of_isBergeAcyclic hA he₁ he₃ hac ha₁ hc₂ ha₃ hc₃⟩
  · by_cases h23 : e₂ = e₃
    · subst h23
      exact absurd (two_edge_inter_eq_of_isBergeAcyclic hA he₁ he₂ hab ha₁ hb₁ ha₃ hb₂) h12
    · by_cases h13 : e₁ = e₃
      · subst h13
        exact absurd (two_edge_inter_eq_of_isBergeAcyclic hA he₁ he₂ hbc hb₁ hc₃ hb₂ hc₂) h12
      · exfalso; apply (isBergeAcyclic_iff.mp hA); rw [hasBergeCycle_iff]
        refine ⟨3, by omega, ![a, b, c], ![e₁, e₂, e₃], fun i j hij ↦ ?_, fun i j hij ↦ ?_,
          fun i ↦ by fin_cases i <;> assumption,
          fun i ↦ by fin_cases i <;> [exact ⟨ha₁, hb₁⟩; exact ⟨hb₂, hc₂⟩; exact ⟨hc₃, ha₃⟩]⟩
        · fin_cases i <;> fin_cases j <;>
            first
            | rfl | exact absurd hij hab | exact absurd hij.symm hab
            | exact absurd hij hbc | exact absurd hij.symm hbc
            | exact absurd hij hac | exact absurd hij.symm hac
        · fin_cases i <;> fin_cases j <;>
            first
            | rfl | exact absurd hij h12 | exact absurd hij.symm h12
            | exact absurd hij h23 | exact absurd hij.symm h23
            | exact absurd hij h13 | exact absurd hij.symm h13

private lemma isBergeAcyclic_image_of_graph {V W : Type*} [LinearOrder V] [DecidableEq V]
    [DecidableEq W] {H : TauCeti.UniformHypergraph 3 V} {G : OrientedThreeGraph W}
    {f : Finset V → W} (hf : IsPairHom H G f) (hG : IsBergeAcyclic G.toUniformHypergraph) :
    IsBergeAcyclic (imageHypergraph H G f hf) := by
  rw [isBergeAcyclic_iff] at hG ⊢; intro hcyc; apply hG
  rcases hasBergeCycle_iff.mp hcyc with ⟨t, ht, v, e, hv, heInj, heMem, hinc⟩
  exact hasBergeCycle_iff.mpr ⟨t, ht, v, e, hv, heInj,
    fun i ↦ (pairHom_map_subHypergraph H G f hf).1 (heMem i), hinc⟩

private lemma injective_of_min_cyc_diff {α : Type*} {m d : ℕ} (g : Fin m → α) (a : Fin m)
    (hmin : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ b : Fin m, g b ≠ g (cycAdd b d')) :
    Function.Injective (fun r : Fin d ↦ g (cycAdd a r.1)) := by
  intro r₁ r₂ hEq; by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · refine hmin (r₂.1 - r₁.1) (by omega) (by omega) (cycAdd a r₁.1) ?_
    rw [cycAdd_add, show r₁.1 + (r₂.1 - r₁.1) = r₂.1 by omega]; exact hEq
  · refine hmin (r₁.1 - r₂.1) (by omega) (by omega) (cycAdd a r₂.1) ?_
    rw [cycAdd_add, show r₂.1 + (r₁.1 - r₂.1) = r₁.1 by omega]; exact hEq.symm

private lemma isValidPairMap_id_ord {V : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : IsValidPairMap H id := by
  rw [isValidPairMap_iff]; simp only [id_eq]
  have hm : ∀ {a b c d : V}, ({a, b} : Finset V) = {c, d} → a = c ∨ a = d := fun {a _ c d} h ↦ by
    have : a ∈ ({c, d} : Finset V) := h ▸ mem_insert_self a _; simpa using this
  refine ⟨fun u v w huv hvw _ ↦ ⟨fun h ↦ by rcases hm h with rfl | rfl <;> order,
    fun h ↦ by rcases hm h with rfl | rfl <;> order,
    fun h ↦ by rcases hm h.symm with rfl | rfl <;> order⟩,
    fun u₁ v₁ w₁ u₂ v₂ w₂ h1 h2 h3 h4 he₁ he₂ hset ↦ ?_⟩
  have hsub : ∀ {a b : V}, ({a, b} : Finset V) ∈
      ({({u₂, v₂} : Finset V), {v₂, w₂}, {w₂, u₂}} : Set _) →
      ({a, b} : Finset V) ⊆ {u₂, v₂, w₂} := fun hp x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h <;> rw [h] at hx <;>
      (simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)
  have hs1 := hsub (hset ▸ by simp : ({u₁, v₁} : Finset V) ∈ _)
  have hs2 := hsub (hset ▸ by simp : ({v₁, w₁} : Finset V) ∈ _)
  have hsets : ({u₁, v₁, w₁} : Finset V) = {u₂, v₂, w₂} :=
    eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> [exact hs1 (by simp); exact hs1 (by simp);
        exact hs2 (by simp)]) (by rw [H.edge_card _ he₁, H.edge_card _ he₂])
  obtain ⟨rfl, rfl, rfl⟩ := sorted_triple_eq_ord h1 h2 h3 h4 hsets; rfl

private def orientedThreeGraphOfId {V : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : OrientedThreeGraph (Finset V) where
  edges := pairHomEdges H id
  distinct_coords t ht := by
    rw [pairHomEdges_def] at ht; rcases mem_image.mp ht with ⟨⟨e, he⟩, _, rfl⟩
    let hc := H.edge_card e he; let p := e.orderEmbOfFin hc; rw [pairHomEdgeOfFinset_def]
    exact (isValidPairMap_iff.mp (isValidPairMap_id_ord H)).1 (p 0) (p 1) (p 2)
      (p.strictMono (by decide)) (p.strictMono (by decide)) ((finset_three_eq_orderEmb e hc) ▸ he)
  no_other_perm a b c habc := by
    rw [pairHomEdges_def] at habc; rcases mem_image.mp habc with ⟨⟨e₁, he₁⟩, _, h1⟩
    let hc₁ := H.edge_card e₁ he₁; let p₁ := e₁.orderEmbOfFin hc₁
    have heq₁ := finset_three_eq_orderEmb e₁ hc₁; rw [pairHomEdgeOfFinset_def] at h1
    rcases Prod.mk.inj h1 with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    have hd := (isValidPairMap_iff.mp (isValidPairMap_id_ord H)).1 (p₁ 0) (p₁ 1) (p₁ 2)
      (p₁.strictMono (by decide)) (p₁.strictMono (by decide)) (heq₁ ▸ he₁)
    have hc : ∀ t ∈ pairHomEdges H id,
        ({({p₁ 0, p₁ 1} : Finset V), {p₁ 1, p₁ 2}, {p₁ 2, p₁ 0}} : Set _) = {t.1, t.2.1, t.2.2} →
        (({p₁ 0, p₁ 1} : Finset V), {p₁ 1, p₁ 2}, {p₁ 2, p₁ 0}) = t := fun t ht hset ↦ by
      rw [pairHomEdges_def] at ht; rcases mem_image.mp ht with ⟨⟨e₂, he₂⟩, _, rfl⟩
      let hc₂ := H.edge_card e₂ he₂; let p₂ := e₂.orderEmbOfFin hc₂
      rw [pairHomEdgeOfFinset_def] at hset ⊢
      exact (isValidPairMap_iff.mp (isValidPairMap_id_ord H)).2 (p₁ 0) (p₁ 1) (p₁ 2)
        (p₂ 0) (p₂ 1) (p₂ 2) (p₁.strictMono (by decide)) (p₁.strictMono (by decide))
        (p₂.strictMono (by decide)) (p₂.strictMono (by decide)) (heq₁ ▸ he₁)
        ((finset_three_eq_orderEmb e₂ hc₂) ▸ he₂) hset
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
      intro h
      have heq := hc _ h (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      simp only [Prod.mk.injEq] at heq; obtain ⟨h1, h2, h3⟩ := hd; grind)

private lemma mpair_le_of_shadow_ratio {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {q : ℚ} (hq : 0 < q)
    (hbound : ∀ (S : Finset (Finset V)) (hS : S ⊆ H.edges), S.Nonempty →
      (#S : ℚ) ≤ q * (#(subHypergraph H S hS).shadow : ℚ)) : mpair H ≤ q := by
  have hid : IsPairHom H (orientedThreeGraphOfId H) id :=
    isPairHom_iff.mpr fun u v w huv hvw he ↦ by
    change ({u, v}, {v, w}, {w, u}) ∈ pairHomEdges H id
    rw [pairHomEdges_def]; refine mem_image.mpr ⟨⟨{u, v, w}, he⟩, mem_attach _ _, ?_⟩
    let hc := H.edge_card {u, v, w} he; let p := ({u, v, w} : Finset V).orderEmbOfFin hc
    obtain ⟨e0, e1, e2⟩ := sorted_triple_eq_ord (p.strictMono (by decide))
      (p.strictMono (by decide)) huv hvw (finset_three_eq_orderEmb {u, v, w} hc).symm
    rw [pairHomEdgeOfFinset_def]; change (id {p 0, p 1}, id {p 1, p 2}, id {p 2, p 0}) = _
    simp only [id_eq, e0, e1, e2]
  refine (mpair_le_mpairOrd H).trans ((mpairOrd_le_pairHomMaxDensity hid).trans ?_)
  rw [pairHomMaxDensity_def]; split_ifs with hne
  · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
    rcases mem_image.mp hr with ⟨⟨S, hS⟩, _, rfl⟩
    have hSsub := mem_powerset.mp (mem_erase.mp hS).2
    have hSne := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
    set H' := subHypergraph H S hSsub
    have hE : #(pairHomEdges H' id) ≤ #S := by
      rw [pairHomEdges_def]; exact card_image_le.trans (by simp [H'])
    have hV : #(pairHomVerts H' id) = #H'.shadow := by rw [pairHomVerts_def, Finset.image_id]
    have hshPos : 0 < #H'.shadow := by
      rcases hSne with ⟨e, he⟩; let p := e.orderEmbOfFin (H.edge_card e (hSsub he))
      exact card_pos.mpr ⟨e.erase (p 0),
        TauCeti.UniformHypergraph.erase_mem_shadow (by simpa [H'] using he)
          (orderEmbOfFin_mem e _ 0)⟩
    have hVpos : (0 : ℚ) < #(pairHomVerts H' id) := by exact_mod_cast hV ▸ hshPos
    rw [div_le_iff₀ hVpos, hV]
    exact (show (#(pairHomEdges H' id) : ℚ) ≤ #S by exact_mod_cast hE).trans (hbound S hSsub hSne)
  · exact hq.le

private def fwdEdge {W : Type*} (t : W × W × W) (u v : W × Bool) : Prop :=
  (u = (t.1, true) ∧ v = (t.2.1, true)) ∨ (u = (t.2.1, true) ∧ v = (t.2.2, false)) ∨
  (u = (t.2.2, false) ∧ v = (t.1, true))

private def bwdEdge {W : Type*} (t : W × W × W) (u v : W × Bool) : Prop :=
  (u = (t.1, false) ∧ v = (t.2.2, true)) ∨ (u = (t.2.2, true) ∧ v = (t.2.1, false)) ∨
  (u = (t.2.1, false) ∧ v = (t.1, false))

private def linkMatch {W : Type*} (t : W × W × W) (u v : W × Bool) : Prop :=
  (u = (t.1, true) ∧ v = (t.2.2, true)) ∨ (v = (t.1, true) ∧ u = (t.2.2, true)) ∨
  (u = (t.1, false) ∧ v = (t.2.1, true)) ∨ (v = (t.1, false) ∧ u = (t.2.1, true)) ∨
  (u = (t.2.1, false) ∧ v = (t.2.2, false)) ∨ (v = (t.2.1, false) ∧ u = (t.2.2, false))

private lemma image_edge_of_triple {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (G : OrientedThreeGraph W) (f : Finset V → W)
    (hf : IsPairHom H G f) {x y z : V} (he : ({x, y, z} : Finset V) ∈ H.edges) :
    ∃ t ∈ G.edges, ({t.1, t.2.1, t.2.2} : Finset W) ∈ (imageHypergraph H G f hf).edges ∧
      (∀ a b c : V, a < b → b < c → ({a, b, c} : Finset V) = {x, y, z} →
        (f {a, b}, f {b, c}, f {c, a}) = t) := by
  let hc := H.edge_card {x, y, z} he; let p := ({x, y, z} : Finset V).orderEmbOfFin hc
  have hdef : pairHomEdgeOfFinset f {x, y, z} hc = (f {p 0, p 1}, f {p 1, p 2}, f {p 2, p 0}) :=
    pairHomEdgeOfFinset_def f {x, y, z} hc
  have ht0G : pairHomEdgeOfFinset f {x, y, z} hc ∈ G.edges := by
    rw [hdef]; exact (isPairHom_iff.mp hf) (p 0) (p 1) (p 2) (p.strictMono (by decide))
      (p.strictMono (by decide)) ((finset_three_eq_orderEmb {x, y, z} hc) ▸ he)
  have ht0K : ({(pairHomEdgeOfFinset f {x, y, z} hc).1, (pairHomEdgeOfFinset f {x, y, z} hc).2.1,
      (pairHomEdgeOfFinset f {x, y, z} hc).2.2} : Finset W) ∈ (imageHypergraph H G f hf).edges := by
    rw [imageHypergraph_edges]; exact mem_image.mpr ⟨⟨{x, y, z}, he⟩, mem_attach _ _, rfl⟩
  refine ⟨pairHomEdgeOfFinset f {x, y, z} hc, ht0G, ht0K, fun a b c hab hbc heq ↦ ?_⟩
  obtain ⟨e0, e1, e2⟩ := sorted_triple_eq_ord (p.strictMono (by decide))
    (p.strictMono (by decide)) hab hbc ((finset_three_eq_orderEmb {x, y, z} hc).symm.trans heq.symm)
  rw [hdef, e0, e1, e2]

private lemma pairHom_step_cases {V W : Type*} [LinearOrder V] [DecidableEq V]
    (f : Finset V → W) {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {t : W × W × W}
    (ht : ∀ a b c : V, a < b → b < c → ({a, b, c} : Finset V) = {x, y, z} →
      (f {a, b}, f {b, c}, f {c, a}) = t) :
    (fwdEdge t (f {x, y}, decide (x < y)) (f {y, z}, decide (y < z)) ∨
      bwdEdge t (f {x, y}, decide (x < y)) (f {y, z}, decide (y < z))) ∧
    linkMatch t (f {x, y}, decide (x < y)) (f {x, z}, decide (x < z)) := by
  have decT : ∀ {a b : V}, a < b → decide (a < b) = true := fun h ↦ decide_eq_true h
  have decF : ∀ {a b : V}, b < a → decide (a < b) = false := fun h ↦ decide_eq_false h.asymm
  have hs1 : ({x, z, y} : Finset V) = {x, y, z} := by rw [pair_comm z y]
  have hs2 : ({z, x, y} : Finset V) = {x, y, z} := by ext u; simp [mem_insert]; tauto
  have hs3 : ({y, x, z} : Finset V) = {x, y, z} := by ext u; simp [mem_insert]; tauto
  have hs4 : ({y, z, x} : Finset V) = {x, y, z} := by ext u; simp [mem_insert]; tauto
  have hs5 : ({z, y, x} : Finset V) = {x, y, z} := by ext u; simp [mem_insert]; tauto
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  · rw [← ht x y z h1 h2 rfl, decT h1, decT h2, decT h3, pair_comm x z]
    exact ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd (h1.trans h2) h3.asymm
  · rw [← ht x z y h3 h2 hs1, decT h1, decF h2, decT h3, pair_comm y x, pair_comm y z]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [← ht z x y h3 h1 hs2, decT h1, decF h2, decF h3, pair_comm x z]
    exact ⟨Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  · rw [← ht y x z h1 h3 hs3, decF h1, decT h2, decT h3, pair_comm x y, pair_comm z y]
    exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rw [← ht y z x h2 h3 hs4, decF h1, decT h2, decF h3, pair_comm z x]
    exact ⟨Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
      rfl⟩))))⟩
  · exact absurd (h2.trans h1) h3.asymm
  · rw [← ht z y x h2 h1 hs5, decF h1, decF h2, decF h3, pair_comm x y, pair_comm y z]
    exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      rfl⟩))))⟩

private lemma exists_short_shadow_rep_of_isBergeAcyclic {W : Type*}
    {K : TauCeti.UniformHypergraph 3 W} (hA : IsBergeAcyclic K)
    {m : ℕ} (hm : 3 ≤ m) (c : Fin m → W × Bool) (e : Fin m → Finset W)
    (heMem : ∀ r, e r ∈ K.edges)
    (hstep : ∀ r, (c r).1 ≠ (c (cycSucc r)).1 ∧ (c r).1 ∈ e r ∧ (c (cycSucc r)).1 ∈ e r) :
    ∃ a : Fin m, e a = e (cycSucc a) ∧
      (m = 3 ∨ (c a).1 = (c (cycAdd a 2)).1 ∨
        (3 < m ∧ (c a).1 = (c (cycAdd a 3)).1 ∧ e (cycSucc a) = e (cycAdd a 2))) := by
  classical
  have hsh : ∀ r : Fin m, ({(c r).1, (c (cycSucc r)).1} : Finset W) ∈ K.shadow := fun r ↦
    mem_shadow_pair_of_triple (heMem r) (hstep r).1 (hstep r).2.1 (hstep r).2.2
  by_cases hinj1 : Function.Injective (fun r : Fin m ↦ (c r).1)
  · by_cases hm4 : 4 ≤ m
    · exact absurd (hasBergeCycle_of_shadow_cycle_ge_four hm4 (fun r ↦ (c r).1) hinj1 hsh)
        (isBergeAcyclic_iff.mp hA)
    · have hmeq : m = 3 := by omega
      let r₀ : Fin m := ⟨0, by omega⟩; let r₁ : Fin m := cycSucc r₀; let r₂ : Fin m := cycSucc r₁
      have hr2s : cycSucc r₂ = r₀ := Fin.ext (by simp [r₀, r₁, r₂, cycSucc_val, hmeq])
      have hne02 : (c r₀).1 ≠ (c r₂).1 := hinj1.ne fun h ↦ by
        have := congrArg Fin.val h; simp [r₀, r₁, r₂, cycSucc_val, hmeq] at this
      have he01 := (three_edge_triangle_eq_of_isBergeAcyclic hA (heMem r₀) (heMem r₁) (heMem r₂)
        (hstep r₀).1 (hstep r₁).1 hne02 (hstep r₀).2.1 (hstep r₀).2.2 (hstep r₁).2.1
        (hstep r₁).2.2 (hstep r₂).2.1 (by have h := (hstep r₂).2.2; rwa [hr2s] at h)).1
      exact ⟨r₀, he01, Or.inl hmeq⟩
  · have hrep : ∃ d : ℕ, 1 ≤ d ∧ d < m ∧ ∃ a : Fin m, (c a).1 = (c (cycAdd a d)).1 := by
      rw [Function.Injective] at hinj1; push Not at hinj1; rcases hinj1 with ⟨r₁, r₂, hEq, hne⟩
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hcyc : cycAdd r₁ (r₂.1 - r₁.1) = r₂ :=
          Fin.ext (by simp [cycAdd, Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt r₂.2])
        exact ⟨r₂.1 - r₁.1, by omega, by omega, r₁, by rw [hcyc]; exact hEq⟩
      · have hcyc : cycAdd r₂ (r₁.1 - r₂.1) = r₁ :=
          Fin.ext (by simp [cycAdd, Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt r₁.2])
        exact ⟨r₁.1 - r₂.1, by omega, by omega, r₂, by rw [hcyc]; exact hEq.symm⟩
    classical
    let d := Nat.find hrep; obtain ⟨hd1, hdm, a, haEq⟩ := Nat.find_spec hrep
    have hmin : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ b : Fin m, (c b).1 ≠ (c (cycAdd b d')).1 :=
      fun d' hd1' hlt' b hEq' ↦ Nat.find_min hrep hlt' ⟨hd1', hlt'.trans hdm, b, hEq'⟩
    have hd_ne1 : d ≠ 1 := fun h1 ↦ (hstep a).1 (by rwa [cycSucc_eq, ← h1])
    by_cases hd4 : 4 ≤ d
    · exfalso; refine (isBergeAcyclic_iff.mp hA) (hasBergeCycle_of_shadow_cycle_ge_four hd4
        (fun r : Fin d ↦ (c (cycAdd a r.1)).1)
        (injective_of_min_cyc_diff (fun r ↦ (c r).1) a hmin) fun r ↦ ?_)
      have hsub := hsh (cycAdd a r.1); rw [cycSucc_eq, cycAdd_add] at hsub
      by_cases hr : r.1 + 1 < d
      · simpa [Nat.mod_eq_of_lt hr] using hsub
      · have hmod : (r.1 + 1) % d = 0 := by rw [show r.1 + 1 = d by omega, Nat.mod_self]
        rw [show cycAdd a (r.1 + 1) = cycAdd a d by congr 1; omega, ← haEq] at hsub
        simpa [hmod, cycAdd_zero] using hsub
    · rcases (by omega : d = 2 ∨ d = 3) with hd2 | hd3
      · have hr₁ : cycSucc (cycSucc a) = cycAdd a 2 := by rw [cycSucc_eq, cycSucc_eq, cycAdd_add]
        have ha2 : (c a).1 = (c (cycAdd a 2)).1 := hd2 ▸ haEq
        have he_eq := two_edge_inter_eq_of_isBergeAcyclic hA (heMem a) (heMem (cycSucc a))
          (hstep a).1 (hstep a).2.1 (hstep a).2.2
          (by rw [ha2, ← hr₁]; exact (hstep (cycSucc a)).2.2) (hstep (cycSucc a)).2.1
        exact ⟨a, he_eq, Or.inr (Or.inl ha2)⟩
      · have hr₁ : cycSucc (cycSucc a) = cycAdd a 2 := by rw [cycSucc_eq, cycSucc_eq, cycAdd_add]
        have hr₂ : cycSucc (cycAdd a 2) = cycAdd a 3 := by rw [cycSucc_eq, cycAdd_add]
        have ha3 : (c a).1 = (c (cycAdd a 3)).1 := hd3 ▸ haEq
        have hne02 : (c a).1 ≠ (c (cycAdd a 2)).1 := hmin 2 (by omega) (by omega) a
        obtain ⟨he01, he12⟩ := three_edge_triangle_eq_of_isBergeAcyclic hA (heMem a)
          (heMem (cycSucc a)) (heMem (cycAdd a 2)) (hstep a).1
          (hr₁ ▸ (hstep (cycSucc a)).1) hne02 (hstep a).2.1 (hstep a).2.2
          (hstep (cycSucc a)).2.1 (hr₁ ▸ (hstep (cycSucc a)).2.2) (hstep (cycAdd a 2)).2.1
          (by rw [ha3, ← hr₂]; exact (hstep (cycAdd a 2)).2.2)
        exact ⟨a, he01, Or.inr (Or.inr ⟨by omega, ha3, he12⟩)⟩

/-! ## Section 1: Tight Cycles and Signed Walk Lemma 2.8 -/

/-- The cyclic signed walk `tightCycleWalk ord f` of length `n` on `Fin k × Bool` sending
`i : Fin n` to `(f {i, i + 1}, decide (i < i + 1))` with respect to `ord`. -/
def tightCycleWalk {n k : ℕ} (ord : LinearOrder (Fin n)) (f : Finset (Fin n) → Fin k)
    (i : Fin n) : Fin k × Bool :=
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
  (f {i, j}, @decide (@LT.lt (Fin n) ord.toLT i j) (ord.toDecidableLT i j))

lemma tightCycleWalk_def {n k : ℕ} (ord : LinearOrder (Fin n)) (f : Finset (Fin n) → Fin k) :
    tightCycleWalk ord f = fun i : Fin n ↦
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
      (f {i, j}, @decide (@LT.lt (Fin n) ord.toLT i j) (ord.toDecidableLT i j)) := by rfl

@[simp]
lemma tightCycleWalk_apply {n k : ℕ} (ord : LinearOrder (Fin n)) (f : Finset (Fin n) → Fin k)
    (i : Fin n) :
    tightCycleWalk ord f i =
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
      (f {i, j}, @decide (@LT.lt (Fin n) ord.toLT i j) (ord.toDecidableLT i j)) := by rfl

private lemma tightCycle_step_spec {n k : ℕ} (hn : 3 ≤ n) (ord : LinearOrder (Fin n))
    (G : OrientedThreeGraph (Fin k)) (f : Finset (Fin n) → Fin k)
    (hf : @IsPairHom (Fin n) (Fin k) ord _ (tightCycle 3 n hn) G f) (i : Fin n) :
    ∃ t ∈ G.edges, ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∈
        (@imageHypergraph (Fin n) (Fin k) ord _ _ (tightCycle 3 n hn) G f hf).edges ∧
      (fwdEdge t (tightCycleWalk ord f i) (tightCycleWalk ord f (cycSucc i)) ∨
        bwdEdge t (tightCycleWalk ord f i) (tightCycleWalk ord f (cycSucc i))) := by
  have he : ({i, cycSucc i, cycSucc (cycSucc i)} : Finset (Fin n)) ∈ (tightCycle 3 n hn).edges :=
    (mem_tightCycle_edges_iff hn).mpr ⟨i, by rw [cyclicArcFinset_three_eq i, cycSucc_eq,
      cycSucc_eq, cycAdd_add]⟩
  obtain ⟨t, htG, htK, htOrd⟩ := @image_edge_of_triple (Fin n) (Fin k) ord _ _
    (tightCycle 3 n hn) G f hf i (cycSucc i) (cycSucc (cycSucc i)) he
  exact ⟨t, htG, htK, (@pairHom_step_cases (Fin n) (Fin k) ord _ f i (cycSucc i)
    (cycSucc (cycSucc i)) (cycSucc_ne_self (by omega) i).symm
    (cycSucc_ne_self (by omega) (cycSucc i)).symm (cycSucc_cycSucc_ne_self hn i).symm t htOrd).1⟩

private lemma tightStep_fst_ne {W : Type*} [DecidableEq W] {t : W × W × W}
    (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) {u v : W × Bool}
    (h : fwdEdge t u v ∨ bwdEdge t u v) :
    u.1 ≠ v.1 ∧ u.1 ∈ ({t.1, t.2.1, t.2.2} : Finset W) ∧
      v.1 ∈ ({t.1, t.2.1, t.2.2} : Finset W) := by
  rcases hd with ⟨h12, h23, h13⟩
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp [h12, h12.symm, h23, h23.symm, h13, h13.symm]

private lemma tightStep_two_ne_fst {W : Type*} {t : W × W × W}
    (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) {u v w : W × Bool}
    (h1 : fwdEdge t u v ∨ bwdEdge t u v) (h2 : fwdEdge t v w ∨ bwdEdge t v w) : u.1 ≠ w.1 := by
  rcases hd with ⟨h12, h23, h13⟩
  rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  · rcases h2 with (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) | (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;>
      simp_all [h12.symm, h23.symm, h13.symm]

private lemma tightStep_three_eq {W : Type*} {t : W × W × W}
    (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) {u v w z : W × Bool}
    (h1 : fwdEdge t u v ∨ bwdEdge t u v) (h2 : fwdEdge t v w ∨ bwdEdge t v w)
    (h3 : fwdEdge t w z ∨ bwdEdge t w z) (hz : z.1 = u.1) : z = u := by
  rcases hd with ⟨h12, h23, h13⟩
  have h12' := h12.symm; have h23' := h23.symm; have h13' := h13.symm
  rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  · rcases h2 with (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) | (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;>
      first
      | (simp_all; done)
      | (rcases h3 with (⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩) | (⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩) <;>
          simp_all)

/-- **Lemma 2.8 (`\label{walktriangleslemma}`, `main.tex:405-436`)**:
When `imageHypergraph (tightCycle 3 n hn) G f hf` is Berge-acyclic, `tightCycleWalk ord f` has
no simple cycle of length `≥ 4` and no directed edge traversed in both directions. -/
theorem tightCycleWalk_no_long_cycle_and_no_reverse {n k : ℕ} (hn : 3 ≤ n)
    (ord : LinearOrder (Fin n)) (G : OrientedThreeGraph (Fin k)) (f : Finset (Fin n) → Fin k)
    (hf : @IsPairHom (Fin n) (Fin k) ord _ (tightCycle 3 n hn) G f)
    (hA : IsBergeAcyclic (@imageHypergraph (Fin n) (Fin k) ord _ _ (tightCycle 3 n hn) G f hf)) :
    (∀ (m : ℕ), 4 ≤ m → ∀ (c : Fin m → Fin k × Bool), Function.Injective c →
      (∀ r : Fin m, ∃ i : Fin n, tightCycleWalk ord f i = c r ∧
        tightCycleWalk ord f ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ =
          c ⟨(r.1 + 1) % m, Nat.mod_lt _ r.pos⟩) → False) ∧
    (∀ (u v : Fin k × Bool),
      (∃ i : Fin n, tightCycleWalk ord f i = u ∧
        tightCycleWalk ord f ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ = v) →
      ¬ ∃ j : Fin n, tightCycleWalk ord f j = v ∧
        tightCycleWalk ord f ⟨(j.1 + 1) % n, Nat.mod_lt _ j.pos⟩ = u) := by
  classical
  let K := @imageHypergraph (Fin n) (Fin k) ord _ _ (tightCycle 3 n hn) G f hf
  have hstep : ∀ u v : Fin k × Bool,
      (∃ i : Fin n, tightCycleWalk ord f i = u ∧ tightCycleWalk ord f (cycSucc i) = v) →
      ∃ t ∈ G.edges, ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∈ K.edges ∧
        (fwdEdge t u v ∨ bwdEdge t u v) ∧ u.1 ≠ v.1 ∧
        u.1 ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∧
        v.1 ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin k)) := by
    rintro u v ⟨i, rfl, rfl⟩
    obtain ⟨t, htG, htK, hfb⟩ := tightCycle_step_spec hn ord G f hf i
    obtain ⟨hne, hu, hv⟩ := tightStep_fst_ne (G.distinct_coords t htG) hfb
    exact ⟨t, htG, htK, hfb, hne, hu, hv⟩
  refine ⟨fun m hm c hcInj hsteps ↦ ?_, fun u v h1 h2 ↦ ?_⟩
  · let t : Fin m → Fin k × Fin k × Fin k := fun r ↦ (hstep _ _ (hsteps r)).choose
    have ht : ∀ r, t r ∈ G.edges ∧ ({(t r).1, (t r).2.1, (t r).2.2} : Finset (Fin k)) ∈ K.edges ∧
        (fwdEdge (t r) (c r) (c (cycSucc r)) ∨ bwdEdge (t r) (c r) (c (cycSucc r))) ∧
        (c r).1 ≠ (c (cycSucc r)).1 ∧
        (c r).1 ∈ ({(t r).1, (t r).2.1, (t r).2.2} : Finset (Fin k)) ∧
        (c (cycSucc r)).1 ∈ ({(t r).1, (t r).2.1, (t r).2.2} : Finset (Fin k)) :=
      fun r ↦ (hstep _ _ (hsteps r)).choose_spec
    let e : Fin m → Finset (Fin k) := fun r ↦ {(t r).1, (t r).2.1, (t r).2.2}
    obtain ⟨a, hae, hcase⟩ := exists_short_shadow_rep_of_isBergeAcyclic hA (by omega : 3 ≤ m) c e
      (fun r ↦ (ht r).2.1) (fun r ↦ ⟨(ht r).2.2.2.1, (ht r).2.2.2.2.1, (ht r).2.2.2.2.2⟩)
    have ht01 : t a = t (cycSucc a) :=
      oriented_triple_eq_of_finset_eq (ht a).1 (ht (cycSucc a)).1 hae
    have hr1 : cycSucc (cycSucc a) = cycAdd a 2 := by rw [cycSucc_eq, cycSucc_eq, cycAdd_add]
    rcases hcase with hm3 | h2 | ⟨_, h3, hae2⟩
    · omega
    · have hfb1 := (ht (cycSucc a)).2.2.1; rw [← ht01, hr1] at hfb1
      exact tightStep_two_ne_fst (G.distinct_coords (t a) (ht a).1) (ht a).2.2.1 hfb1 h2
    · have ht12 : t (cycSucc a) = t (cycAdd a 2) :=
        oriented_triple_eq_of_finset_eq (ht (cycSucc a)).1 (ht (cycAdd a 2)).1 hae2
      have hr2 : cycSucc (cycAdd a 2) = cycAdd a 3 := by rw [cycSucc_eq, cycAdd_add]
      have hfb1 := (ht (cycSucc a)).2.2.1; rw [← ht01, hr1] at hfb1
      have hfb2 := (ht (cycAdd a 2)).2.2.1; rw [← ht12, ← ht01, hr2] at hfb2
      have hEqc := tightStep_three_eq (G.distinct_coords (t a) (ht a).1)
        (ht a).2.2.1 hfb1 hfb2 h3.symm
      exact cycAdd_eq_self_of_lt (by omega : 1 ≤ 3) (by omega : 3 < m) (hcInj hEqc)
  · obtain ⟨t₁, ht₁G, ht₁K, hfb₁, hne₁, hu₁, hv₁⟩ := hstep u v h1
    obtain ⟨t₂, ht₂G, ht₂K, hfb₂, _, hv₂, hu₂⟩ := hstep v u h2
    have he_eq := two_edge_inter_eq_of_isBergeAcyclic hA ht₁K ht₂K hne₁ hu₁ hv₁ hu₂ hv₂
    rw [← oriented_triple_eq_of_finset_eq ht₁G ht₂G he_eq] at hfb₂
    exact tightStep_two_ne_fst (G.distinct_coords t₁ ht₁G) hfb₁ hfb₂ rfl

/-- Any closed walk of length `n` with no self-loops, no edge traversed in both directions, and
no simple cycle of length `≥ 4` has length divisible by `3` (`main.tex:438`). -/
theorem closedWalk_three_dvd_of_no_long_cycle_and_no_reverse {α : Type*} {n : ℕ} (w : Fin n → α)
    (hnoLoop : ∀ i : Fin n, w i ≠ w ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩)
    (hnoRev : ∀ u v : α,
      (∃ i : Fin n, w i = u ∧ w ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ = v) →
      ¬ ∃ j : Fin n, w j = v ∧ w ⟨(j.1 + 1) % n, Nat.mod_lt _ j.pos⟩ = u)
    (hnoLong : ∀ (m : ℕ), 4 ≤ m → ∀ (c : Fin m → α), Function.Injective c →
      (∀ r : Fin m, ∃ i : Fin n, w i = c r ∧
        w ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ = c ⟨(r.1 + 1) % m, Nat.mod_lt _ r.pos⟩) →
      False) : 3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact dvd_zero 3
    · have hPex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ ∃ a : Fin n, w a = w (cycAdd a d) :=
        ⟨n, hn, le_rfl, ⟨0, hn⟩, congrArg w (cycAdd_self (⟨0, hn⟩ : Fin n)).symm⟩
      classical
      let d := Nat.find hPex; obtain ⟨hd1, hdn, a, haEq⟩ := Nat.find_spec hPex
      have hmin : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ b : Fin n, w b ≠ w (cycAdd b d') :=
        fun d' hd1' hlt' b hEq' ↦ Nat.find_min hPex hlt' ⟨hd1', hlt'.le.trans hdn, b, hEq'⟩
      have hd_ne1 : d ≠ 1 := fun h1 ↦ hnoLoop a (by
        change w a = w (cycAdd a 1); rw [← h1]; exact haEq)
      have hd_ne2 : d ≠ 2 := fun h2 ↦ hnoRev (w a) (w (cycSucc a)) ⟨a, rfl, rfl⟩
        ⟨cycSucc a, rfl, (by
          change w (cycAdd (cycAdd a 1) 1) = w a
          rw [cycAdd_add, show (1 + 1 : ℕ) = 2 by rfl, ← h2]; exact haEq.symm)⟩
      have hd_lt4 : d < 4 := by
        by_contra hd4; push Not at hd4
        refine hnoLong d (by omega) (fun r : Fin d ↦ w (cycAdd a r.1))
          (injective_of_min_cyc_diff w a hmin) fun r ↦ ⟨cycAdd a r.1, rfl, ?_⟩
        change w (cycAdd (cycAdd a r.1) 1) = w (cycAdd a (cycSucc r).1); rw [cycAdd_add]
        by_cases hr : r.1 + 1 < d
        · rw [cycSucc_val, Nat.mod_eq_of_lt hr]
        · rw [cycSucc_val, show r.1 + 1 = d by omega, Nat.mod_self, cycAdd_zero, ← haEq]
      have hd3 : d = 3 := by omega
      have hn3 : 3 ≤ n := hd3 ▸ hdn
      rcases Nat.eq_or_lt_of_le hn3 with rfl | hn3'
      · exact dvd_refl 3
      · let n' := n - 3; have hn'pos : 0 < n' := by omega
        let w' : Fin n' → α := fun r ↦ w (cycAdd a (3 + r.1))
        have ha3 : w a = w (cycAdd a 3) := hd3 ▸ haEq
        have hw'step : ∀ r : Fin n', ∃ i : Fin n, w i = w' r ∧ w (cycSucc i) = w' (cycSucc r) :=
          fun r ↦ ⟨cycAdd a (3 + r.1), rfl, by
            change w (cycAdd (cycAdd a (3 + r.1)) 1) = w (cycAdd a (3 + (cycSucc r).1))
            rw [cycAdd_add]
            by_cases hr : r.1 + 1 < n'
            · rw [cycSucc_val, Nat.mod_eq_of_lt hr, add_assoc]
            · rw [cycSucc_val, show r.1 + 1 = n' by omega, Nat.mod_self, add_zero,
                show 3 + r.1 + 1 = n by omega, cycAdd_self, ha3]⟩
        exact (Nat.dvd_sub_iff_left hn3 (dvd_refl 3)).mp (ih n' (by omega) w'
          (fun r ↦ by
            obtain ⟨i, hi1, hi2⟩ := hw'step r
            change w' r ≠ w' (cycSucc r); rw [← hi1, ← hi2]; exact hnoLoop i)
          (fun u v ⟨r₁, hr₁1, hr₁2⟩ ⟨r₂, hr₂1, hr₂2⟩ ↦ by
            obtain ⟨i₁, hi₁1, hi₁2⟩ := hw'step r₁; obtain ⟨i₂, hi₂1, hi₂2⟩ := hw'step r₂
            exact hnoRev u v ⟨i₁, hi₁1.trans hr₁1, hi₁2.trans hr₁2⟩
              ⟨i₂, hi₂1.trans hr₂1, hi₂2.trans hr₂2⟩)
          (fun m hm c hc hs ↦ hnoLong m hm c hc fun r ↦ by
            obtain ⟨r', hr'1, hr'2⟩ := hs r; obtain ⟨i, hi1, hi2⟩ := hw'step r'
            exact ⟨i, hi1.trans hr'1, hi2.trans hr'2⟩))

/-- **Proposition 2.6 counterexample at `n = 4`**: `mpair (tightCycle 3 4 _) = 2 / 3`. -/
theorem mpair_tightCycle_four :
    mpair (TauCeti.UniformHypergraph.tightCycle 3 4 (by decide)) = 2 / 3 := by
  let C4 := TauCeti.UniformHypergraph.tightCycle 3 4 (by decide)
  have hcomp_erase : ∀ {e : Finset (Fin 4)} {x : Fin 4}, #e = 3 → x ∉ e → e = Finset.univ.erase x :=
    fun {e x} he hxe ↦ by
      have hx1 : #(Finset.univ \ e) = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_fin, he]
      obtain ⟨y, hy⟩ := card_eq_one.mp hx1
      have hxy : x = y := mem_singleton.mp (hy ▸ mem_sdiff.mpr ⟨mem_univ _, hxe⟩)
      subst hxy; ext z; have hz := Finset.ext_iff.mp hy z
      simp only [mem_sdiff, mem_univ, true_and, mem_singleton, mem_erase] at hz ⊢; tauto
  have hallC4 : ∀ e : Finset (Fin 4), #e = 3 → e ∈ C4.edges := fun e he ↦ by
    obtain ⟨x, hx⟩ :=
      card_pos.mp (by rw [card_sdiff_of_subset (subset_univ e), card_fin, he]; omega :
      0 < #(Finset.univ \ e))
    have harc : ∀ a : Fin 4, Finset.univ.erase a = cyclicArcFinset 4 3 (cycSucc a) := fun a ↦ by
      fin_cases a <;> (rw [cyclicArcFinset_three_eq]; ext y; revert y; decide)
    exact (mem_tightCycle_edges_iff (by decide)).mpr
      ⟨cycSucc x, (hcomp_erase he (mem_sdiff.mp hx).2).trans (harc x)⟩
  have hle : mpair C4 ≤ 2 / 3 := by
    refine mpair_le_of_shadow_ratio (by norm_num) fun S hS hSne ↦ ?_
    have hnum : 3 * #S ≤ 2 * #(subHypergraph C4 S hS).shadow := by
      by_cases hS2 : #S ≤ 2
      · rcases hSne with ⟨e, he⟩
        have he3 : #(e.powersetCard 2) = 3 := by
          rw [card_powersetCard, C4.edge_card e (hS he)]; decide
        have := card_le_card (show e.powersetCard 2 ⊆ (subHypergraph C4 S hS).shadow from
          fun A hA ↦ (mem_shadow_iff (by omega)).mpr
            ⟨(mem_powersetCard.mp hA).2, e, by simpa using he, (mem_powersetCard.mp hA).1⟩)
        omega
      · have hS4 : #S ≤ 4 := (card_le_card (show S ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 3
          from fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, C4.edge_card e (hS he)⟩)).trans
            (by rw [card_powersetCard, card_fin]; decide)
        have hsh6 : 6 ≤ #(subHypergraph C4 S hS).shadow := by
          refine (show 6 = #((Finset.univ : Finset (Fin 4)).powersetCard 2) by
            rw [card_powersetCard, card_fin]; decide).trans_le (card_le_card fun A hA ↦ ?_)
          obtain ⟨_, hAc⟩ := mem_powersetCard.mp hA
          have hmiss : #(S.filter fun e ↦ ¬ A ⊆ e) ≤ 2 :=
            (card_le_card (show (S.filter fun e ↦ ¬ A ⊆ e) ⊆ A.image Finset.univ.erase from
              fun e he ↦ by
                obtain ⟨heS, hnA⟩ := mem_filter.mp he
                obtain ⟨x, hxA, hxe⟩ := Finset.not_subset.mp hnA
                exact mem_image.mpr ⟨x, hxA,
                  (hcomp_erase (C4.edge_card e (hS heS)) hxe).symm⟩)).trans
              (card_image_le.trans hAc.le)
          have hhit : (S.filter fun e ↦ A ⊆ e).Nonempty := by
            rw [← card_pos]; have := card_filter_add_card_filter_not (s := S) (fun e ↦ A ⊆ e); omega
          rcases hhit with ⟨e, he⟩; obtain ⟨heS, hAe⟩ := mem_filter.mp he
          exact (mem_shadow_iff (by omega)).mpr ⟨hAc, e, by simpa using heS, hAe⟩
        omega
    have hQ : (3 : ℚ) * (#S : ℚ) ≤ 2 * (#(subHypergraph C4 S hS).shadow : ℚ) := by
      exact_mod_cast hnum
    linarith
  have hge : (2 / 3 : ℚ) ≤ mpair C4 := by
    obtain ⟨lo, hlo⟩ := exists_linearOrder_mpairOrd_eq_mpair C4
    obtain ⟨m, G, f, hf, _, hdens⟩ := @exists_pairHom_pairHomMaxDensity_eq_mpairOrd (Fin 4) lo _ C4
    rw [← hlo, ← hdens]
    have hC4mem : C4.edges ∈ C4.edges.powerset.erase ∅ := mem_erase.mpr
      ⟨(edges_tightCycle_nonempty (by decide) (by decide)).ne_empty, mem_powerset.mpr Subset.rfl⟩
    have hratio : (#(@pairHomEdges (Fin 4) (Fin m) lo _ _ C4 f) : ℚ) /
        (#(pairHomVerts C4 f) : ℚ) ≤ @pairHomMaxDensity (Fin 4) (Fin m) lo _ _ C4 f := by
      rw [@pairHomMaxDensity_def (Fin 4) (Fin m) lo _ _ C4 f]
      simp only [show (C4.edges.powerset.erase ∅).Nonempty from ⟨C4.edges, hC4mem⟩, ↓reduceDIte]
      have hsub : subHypergraph C4 C4.edges Subset.rfl = C4 := by ext; rw [subHypergraph_edges]
      exact Finset.le_max' _ _ (mem_image.mpr ⟨⟨C4.edges, hC4mem⟩, mem_attach _ _, by simp [hsub]⟩)
    let p := @Finset.orderEmbOfFin (Fin 4) lo Finset.univ 4 (by simp)
    have hlt : ∀ {i j : Fin 4}, i < j → @LT.lt (Fin 4) lo.toLT (p i) (p j) :=
      fun hij ↦ orderEmb_lt lo (by simp) hij
    have hne_p : ∀ {i j : Fin 4}, i ≠ j → p i ≠ p j := fun hij ↦ p.injective.ne hij
    have he3 : ∀ {i j k : Fin 4}, i ≠ j → j ≠ k → i ≠ k →
        ({p i, p j, p k} : Finset (Fin 4)) ∈ C4.edges := fun hij hjk hik ↦
      hallC4 _ (by rw [card_insert_of_notMem (by simp [hne_p hij, hne_p hik]),
        card_pair (hne_p hjk)])
    have he012 := he3 (show (0 : Fin 4) ≠ 1 by decide) (show (1 : Fin 4) ≠ 2 by decide) (by decide)
    have he013 := he3 (show (0 : Fin 4) ≠ 1 by decide) (show (1 : Fin 4) ≠ 3 by decide) (by decide)
    have he023 := he3 (show (0 : Fin 4) ≠ 2 by decide) (show (2 : Fin 4) ≠ 3 by decide) (by decide)
    have he123 := he3 (show (1 : Fin 4) ≠ 2 by decide) (show (2 : Fin 4) ≠ 3 by decide) (by decide)
    have hhom := (@isPairHom_iff (Fin 4) (Fin m) lo _ C4 G f).mp hf
    have hg012 := hhom (p 0) (p 1) (p 2) (hlt (by decide)) (hlt (by decide)) he012
    have hg123 := hhom (p 1) (p 2) (p 3) (hlt (by decide)) (hlt (by decide)) he123
    have hmem_pe : ∀ {a b c : Fin 4}, @LT.lt (Fin 4) lo.toLT a b → @LT.lt (Fin 4) lo.toLT b c →
        ({a, b, c} : Finset (Fin 4)) ∈ C4.edges →
        (f {a, b}, f {b, c}, f {c, a}) ∈ @pairHomEdges (Fin 4) (Fin m) lo _ _ C4 f :=
      fun {a b c} hab hbc he ↦ by
        rw [@pairHomEdges_def (Fin 4) (Fin m) lo _ _ C4 f]
        refine mem_image.mpr ⟨⟨{a, b, c}, he⟩, mem_attach _ _, ?_⟩
        let hc := C4.edge_card {a, b, c} he; let q :=
          @Finset.orderEmbOfFin (Fin 4) lo {a, b, c} 3 hc
        obtain ⟨e0, e1, e2⟩ := @sorted_triple_eq_ord (Fin 4) lo _ (q 0) (q 1) (q 2) a b c
          (orderEmb_lt lo hc (by decide)) (orderEmb_lt lo hc (by decide)) hab hbc
          (@finset_three_eq_orderEmb (Fin 4) lo _ {a, b, c} hc).symm
        rw [@pairHomEdgeOfFinset_def (Fin 4) (Fin m) lo _ f {a, b, c} hc]
        change (f {q 0, q 1}, f {q 1, q 2}, f {q 2, q 0}) = _; rw [e0, e1, e2]
    let t1 := (f {p 0, p 1}, f {p 1, p 2}, f {p 2, p 0})
    let t2 := (f {p 0, p 1}, f {p 1, p 3}, f {p 3, p 0})
    let t3 := (f {p 0, p 2}, f {p 2, p 3}, f {p 3, p 0})
    let t4 := (f {p 1, p 2}, f {p 2, p 3}, f {p 3, p 1})
    have ht1 := hmem_pe (hlt (by decide)) (hlt (by decide)) he012
    have ht2 := hmem_pe (hlt (by decide)) (hlt (by decide)) he013
    have ht3 := hmem_pe (hlt (by decide)) (hlt (by decide)) he023
    have ht4 := hmem_pe (hlt (by decide)) (hlt (by decide)) he123
    obtain ⟨d1a, d1b, d1c⟩ := G.distinct_coords t1 hg012
    obtain ⟨d4a, d4b, d4c⟩ := G.distinct_coords t4 hg123
    have h12 : t1 ≠ t2 := fun h ↦ d4c (by
      have := (Prod.mk.inj (Prod.mk.inj h).2).1
      change f {p 1, p 2} = f {p 3, p 1}; rwa [pair_comm (p 3) (p 1)])
    have h13 : t1 ≠ t3 := fun h ↦ d4a (Prod.mk.inj (Prod.mk.inj h).2).1
    have h14 : t1 ≠ t4 := fun h ↦ d1a (Prod.mk.inj h).1
    have h23 : t2 ≠ t3 := fun h ↦ d1c (by
      have := (Prod.mk.inj h).1
      change f {p 0, p 1} = f {p 2, p 0}; rwa [pair_comm (p 2) (p 0)])
    have h24 : t2 ≠ t4 := fun h ↦ d4b.symm (by
      have := (Prod.mk.inj (Prod.mk.inj h).2).1
      change f {p 3, p 1} = f {p 2, p 3}; rwa [pair_comm (p 3) (p 1)])
    have h34 : t3 ≠ t4 := fun h ↦ d1b.symm (by
      have := (Prod.mk.inj h).1
      change f {p 2, p 0} = f {p 1, p 2}; rwa [pair_comm (p 2) (p 0)])
    have hE4 : (4 : ℚ) ≤ #(@pairHomEdges (Fin 4) (Fin m) lo _ _ C4 f) := by
      exact_mod_cast (show 4 = #({t1, t2, t3, t4} : Finset _) by
        simp [card_insert_of_notMem, h12, h13, h14, h23, h24,
          h34]).le.trans (card_le_card fun x hx ↦ by
        simp only [mem_insert,
          mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    have hV6 : (#(pairHomVerts C4 f) : ℚ) ≤ 6 := by
      exact_mod_cast (pairHomVerts_def C4 f ▸ card_image_le.trans
        (C4.card_shadow_le.trans (by rw [Fintype.card_fin]; decide)))
    have hVpos : (0 : ℚ) < #(pairHomVerts C4 f) := by
      rw [pairHomVerts_def]
      have hsh : C4.shadow.Nonempty :=
        ⟨{p 0, p 1}, mem_shadow_pair_of_triple he012 (hne_p (by decide)) (by simp) (by simp)⟩
      exact_mod_cast (hsh.image f).card_pos
    exact (show (2 / 3 : ℚ) ≤
      _ by rw [div_le_div_iff₀ (by positivity) hVpos]; linarith).trans hratio
  exact le_antisymm hle hge

/-- **Proposition 2.6 counterexample at `n = 4`**: `mpair (tightCycle 3 4 _) ≠ 1 / 2`. -/
theorem mpair_tightCycle_four_ne_one_half :
    mpair (TauCeti.UniformHypergraph.tightCycle 3 4 (by decide)) ≠ 1 / 2 := by
  rw [mpair_tightCycle_four]; norm_num

/-- **Proposition 2.6 (`\label{tightcycleprop}`, `3 ∣ n`)**:
For every `n ≥ 3` with `3 ∣ n`, `mpair (tightCycle 3 n hn) = 1 / 3`. -/
theorem mpair_tightCycle_eq_one_third_of_dvd {n : ℕ} (hn : 3 ≤ n) (hdvd : 3 ∣ n) :
    mpair (TauCeti.UniformHypergraph.tightCycle 3 n hn) = 1 / 3 := by
  refine (is123Inducible_iff_mpair_eq_one_third (edges_tightCycle_nonempty (by omega) hn)).mp ?_
  let key : Fin n → ℕ := fun v ↦ (v.1 % 3) * n + v.1
  have hkey_lt : ∀ a b : Fin n, a.1 % 3 < b.1 % 3 → key a < key b := fun a b hab ↦ by
    have h1 : (a.1 % 3 + 1) * n ≤ (b.1 % 3) * n := Nat.mul_le_mul_right n hab
    have h2 : key a < (a.1 % 3 + 1) * n := by
      dsimp [key]; rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left a.2 _
    have h3 : (b.1 % 3) * n ≤ key b := Nat.le_add_right _ _
    omega
  have hkey_inj : Function.Injective key := fun u v hEq ↦ by
    have hmod : u.1 % 3 = v.1 % 3 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> have := hkey_lt _ _ h <;> omega
    exact Fin.ext (by dsimp [key] at hEq; rw [hmod] at hEq; omega)
  let ord : LinearOrder (Fin n) := LinearOrder.lift' key hkey_inj
  let c : Finset (Fin n) → Fin 3 := fun A ↦
    if ∃ u ∈ A, u.1 % 3 = 0 then (if ∃ v ∈ A, v.1 % 3 = 1 then 0 else 2) else 1
  refine is123Inducible_iff.mpr ⟨ord, c, fun u v w huv hvw he ↦ ?_⟩
  rcases (mem_tightCycle_edges_iff hn).mp he with ⟨i, hi⟩
  have h0 : i ∈ ({u, v, w} : Finset (Fin n)) := hi ▸ mem_cyclicArcFinset_self (by omega) i
  have h1 : cycSucc i ∈ ({u, v, w} : Finset (Fin n)) := by
    rw [hi, cyclicArcFinset_three_eq i]; simp
  have h2 : cycAdd i 2 ∈ ({u, v, w} : Finset (Fin n)) := by
    rw [hi, cyclicArcFinset_three_eq i]; simp
  have hm1 : (cycSucc i).1 % 3 = (i.1 + 1) % 3 := by
    rw [cycSucc_val]; exact Nat.mod_mod_of_dvd _ hdvd
  have hm2 : (cycAdd i 2).1 % 3 = (i.1 + 2) % 3 := by
    dsimp [cycAdd]; exact Nat.mod_mod_of_dvd _ hdvd
  obtain ⟨x, hx, hx0, y, hy, hy1, z, hz, hz2⟩ :
      ∃ x ∈ ({u, v, w} : Finset (Fin n)), x.1 % 3 = 0 ∧
      ∃ y ∈ ({u, v, w} : Finset (Fin n)), y.1 % 3 = 1 ∧
      ∃ z ∈ ({u, v, w} : Finset (Fin n)), z.1 % 3 = 2 := by
    rcases Nat.lt_trichotomy (i.1 % 3) 1 with hlt0 | heq1 | hgt1
    · exact ⟨i, h0, by omega, cycSucc i, h1, by omega, cycAdd i 2, h2, by omega⟩
    · exact ⟨cycAdd i 2, h2, by omega, i, h0, heq1, cycSucc i, h1, by omega⟩
    · have := Nat.mod_lt i.1 (by decide : 0 < 3)
      exact ⟨cycSucc i, h1, by omega, cycAdd i 2, h2, by omega, i, h0, by omega⟩
  have hcard3 : #({x, y, z} : Finset (Fin n)) = 3 := by
    rw [card_insert_of_notMem (by simp [show x ≠ y by intro h; subst h; omega,
        show x ≠ z by intro h; subst h; omega]),
      card_pair (show y ≠ z by intro h; subst h; omega)]
  have heqs : ({u, v, w} : Finset (Fin n)) = {x, y, z} :=
    (eq_of_subset_of_card_le (fun a ha ↦ by
      simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
      (by rw [(tightCycle 3 n hn).edge_card {u, v, w} he, hcard3])).symm
  obtain ⟨hau, hbv, hcw⟩ := @sorted_triple_eq_ord (Fin n) ord _ u v w x y z
    huv hvw (hkey_lt x y (by omega)) (hkey_lt y z (by omega)) heqs
  rw [hau, hbv, hcw]; refine ⟨by simp [c, hx0, hy1], by simp [c, hy1, hz2], by simp [c, hx0, hz2]⟩

/-- **Proposition 2.6 lower bound (`¬ 3 ∣ n`)**:
For every `n ≥ 3` with `¬ 3 ∣ n`, `(1 / 2 : ℚ) ≤ mpair (tightCycle 3 n hn)`. -/
theorem one_half_le_mpair_tightCycle_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ 3 ∣ n) :
    (1 / 2 : ℚ) ≤ mpair (TauCeti.UniformHypergraph.tightCycle 3 n hn) := by
  by_contra hlt; push Not at hlt
  have hnotAv : ¬ IsAvoidable (TauCeti.UniformHypergraph.tightCycle 3 n hn) :=
    fun hAv ↦ hlt.not_ge ((isAvoidable_iff_one_half_le_mpair _).mp hAv)
  rw [isAvoidable_iff] at hnotAv; push Not at hnotAv
  obtain ⟨ord, k, G, f, hf, hnotCyc⟩ := hnotAv
  have hA := isBergeAcyclic_image_of_graph hf (isBergeAcyclic_iff.mpr hnotCyc)
  obtain ⟨hnoLong, hnoRev⟩ := tightCycleWalk_no_long_cycle_and_no_reverse hn ord G f hf hA
  have hnoLoop : ∀ i : Fin n, tightCycleWalk ord f i ≠
      tightCycleWalk ord f ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := fun i hEq ↦ by
    obtain ⟨t, htG, _, hfb⟩ := tightCycle_step_spec hn ord G f hf i
    exact (tightStep_fst_ne (G.distinct_coords t htG) hfb).1 (congrArg Prod.fst hEq)
  exact hndvd (closedWalk_three_dvd_of_no_long_cycle_and_no_reverse
    (tightCycleWalk ord f) hnoLoop hnoRev hnoLong)

/-- **Proposition 2.6 (`\label{tightcycleprop}`, `n ≥ 5`, `¬ 3 ∣ n`)**:
For every `n ≥ 5` with `¬ 3 ∣ n`, `mpair (tightCycle 3 n hn) = 1 / 2`. -/
theorem mpair_tightCycle_eq_one_half_of_not_dvd {n : ℕ} (hn : 5 ≤ n) (hndvd : ¬ 3 ∣ n) :
    mpair (TauCeti.UniformHypergraph.tightCycle 3 n (by omega)) = 1 / 2 := by
  refine le_antisymm ?_ (one_half_le_mpair_tightCycle_of_not_dvd (by omega) hndvd)
  let Cn := TauCeti.UniformHypergraph.tightCycle 3 n (by omega)
  refine mpair_le_of_shadow_ratio (by norm_num) fun S hS hSne ↦ ?_
  let H' := subHypergraph Cn S hS
  have hS_ex : ∀ e ∈ S, ∃ i : Fin n, e = {i, cycSucc i, cycAdd i 2} := fun e he ↦ by
    rcases (mem_tightCycle_edges_iff (by omega)).mp (hS he) with ⟨i, rfl⟩
    exact ⟨i, cyclicArcFinset_three_eq i⟩
  let P1 : Finset (Finset (Fin n)) := H'.shadow.filter fun A ↦ ∃ i : Fin n, A = {i, cycSucc i}
  let P2 : Finset (Finset (Fin n)) := H'.shadow.filter fun A ↦ ∃ i : Fin n, A = {i, cycAdd i 2}
  have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun A hA1 hA2 ↦ by
    obtain ⟨_, i, rfl⟩ := mem_filter.mp hA1; obtain ⟨_, j, hEq⟩ := mem_filter.mp hA2
    have hi : i ∈ ({j, cycAdd j 2} : Finset (Fin n)) := hEq ▸ by simp
    have hsi : cycSucc i ∈ ({j, cycAdd j 2} : Finset (Fin n)) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hi hsi
    rcases hi with rfl | rfl <;> rcases hsi with h | h
    · exact cycSucc_ne_self (by omega) i h
    · have := cycAdd_eq_cycAdd_imp (show cycAdd i 1 = cycAdd i 2 from h)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · have := cycAdd_eq_cycAdd_imp (show cycAdd j 3 = cycAdd j 0 by
        rw [cycAdd_zero, show (3 : ℕ) = 2 + 1 by rfl, ← cycAdd_add]; exact h)
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this; omega
    · exact cycSucc_ne_self (by omega) (cycAdd j 2) h
  have hP2 : #S ≤ #P2 := by
    let g : Finset (Fin n) → Finset (Fin n) := fun e ↦
      if he : e ∈ Cn.edges then {((mem_tightCycle_edges_iff (by omega)).mp he).choose,
        cycAdd ((mem_tightCycle_edges_iff (by omega)).mp he).choose 2} else ∅
    refine card_le_card_of_injOn g (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · have heCn : e ∈ Cn.edges := hS (mem_coe.mp he)
      let i := ((mem_tightCycle_edges_iff (by omega)).mp heCn).choose
      have hg : g e = {i, cycAdd i 2} := by dsimp only [g]; split_ifs; rfl
      have he3 : e = {i, cycSucc i, cycAdd i 2} := by
        rw [((mem_tightCycle_edges_iff (by omega)).mp heCn).choose_spec, cyclicArcFinset_three_eq i]
      rw [mem_coe, hg, mem_filter]
      exact ⟨mem_shadow_pair_of_triple (by simpa [H'] using mem_coe.mp he)
        (cycAdd_eq_self_of_lt (by omega : 1 ≤ 2) (by omega : 2 < n)).symm
        (by rw [he3]; simp) (by rw [he3]; simp), i, rfl⟩
    · have he₁Cn : e₁ ∈ Cn.edges := hS (mem_coe.mp he₁)
      have he₂Cn : e₂ ∈ Cn.edges := hS (mem_coe.mp he₂)
      let i₁ := ((mem_tightCycle_edges_iff (by omega)).mp he₁Cn).choose
      let i₂ := ((mem_tightCycle_edges_iff (by omega)).mp he₂Cn).choose
      have hg₁ : g e₁ = {i₁, cycAdd i₁ 2} := by dsimp only [g]; split_ifs; rfl
      have hg₂ : g e₂ = {i₂, cycAdd i₂ 2} := by dsimp only [g]; split_ifs; rfl
      rw [hg₁, hg₂] at hEq
      have hi₁ : i₁ ∈ ({i₂, cycAdd i₂ 2} : Finset (Fin n)) := hEq ▸ by simp
      have hsi₁ : cycAdd i₁ 2 ∈ ({i₂, cycAdd i₂ 2} : Finset (Fin n)) := hEq ▸ by simp
      simp only [mem_insert, mem_singleton] at hi₁ hsi₁
      have heq_idx : i₁ = i₂ := by
        rcases hi₁ with hi1 | hi1
        · exact hi1
        · rw [hi1] at hsi₁; rcases hsi₁ with h | h
          · exact absurd (by rwa [cycAdd_add] at h)
              (cycAdd_eq_self_of_lt (by omega : 1 ≤ 4) (by omega : 4 < n))
          · exact absurd h (cycAdd_eq_self_of_lt (by omega : 1 ≤ 2) (by omega : 2 < n))
      have hspec₁ : e₁ = cyclicArcFinset n 3 i₁ :=
        ((mem_tightCycle_edges_iff (by omega)).mp he₁Cn).choose_spec
      have hspec₂ : e₂ = cyclicArcFinset n 3 i₂ :=
        ((mem_tightCycle_edges_iff (by omega)).mp he₂Cn).choose_spec
      rw [hspec₁, hspec₂, heq_idx]
  have hP1 : #S ≤ #P1 := by
    have hsum1 : 2 * #S ≤ ∑ e ∈ S, #(P1.filter (· ⊆ e)) := by
      calc 2 * #S = ∑ _e ∈ S, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ S, #(P1.filter (· ⊆ e)) := sum_le_sum fun e he ↦ by
          obtain ⟨i, he3⟩ := hS_ex e he; have heH' : e ∈ H'.edges := by simpa [H'] using he
          have h2eq : cycSucc (cycSucc i) = cycAdd i 2 := by rw [cycSucc_eq, cycSucc_eq, cycAdd_add]
          have ha : ({i, cycSucc i} : Finset (Fin n)) ∈ P1.filter (· ⊆ e) := mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_shadow_pair_of_triple heH' (cycSucc_ne_self (by omega) i).symm
              (by rw [he3]; simp) (by rw [he3]; simp), i, rfl⟩,
              by rw [he3]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto⟩
          have hb : ({cycSucc i, cycAdd i 2} : Finset (Fin n)) ∈ P1.filter (· ⊆ e) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shadow_pair_of_triple heH'
              (h2eq ▸ (cycSucc_ne_self (by omega) (cycSucc i)).symm)
              (by rw [he3]; simp) (by rw [he3]; simp), cycSucc i, by rw [h2eq]⟩,
              by rw [he3]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto⟩
          have hne : ({i, cycSucc i} : Finset (Fin n)) ≠ {cycSucc i, cycAdd i 2} := fun h ↦ by
            have hi : i ∈ ({cycSucc i, cycAdd i 2} : Finset (Fin n)) := h ▸ by simp
            simp only [mem_insert, mem_singleton] at hi
            exact hi.elim (cycSucc_ne_self (by omega) i).symm
              (cycAdd_eq_self_of_lt (by omega : 1 ≤ 2) (by omega : 2 < n)).symm
          exact (card_pair hne).symm.le.trans (card_le_card fun x hx ↦ by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    have hswap : ∑ e ∈ S, #(P1.filter (· ⊆ e)) = ∑ A ∈ P1, #(S.filter (A ⊆ ·)) := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hsum2 : ∑ A ∈ P1, #(S.filter (A ⊆ ·)) ≤ 2 * #P1 := by
      calc ∑ A ∈ P1, #(S.filter (A ⊆ ·)) ≤ ∑ _A ∈ P1, 2 := sum_le_sum fun A hA ↦ by
            obtain ⟨_, i, rfl⟩ := mem_filter.mp hA
            refine (card_le_card (show S.filter ({i, cycSucc i} ⊆ ·) ⊆
                {cyclicArcFinset n 3 i, cyclicArcFinset n 3 (cycAdd i (n - 1))} from
              fun e he ↦ by
                obtain ⟨heS, hAsub⟩ := mem_filter.mp he; obtain ⟨j, hj⟩ := hS_ex e heS
                have hi : i ∈ ({j, cycSucc j, cycAdd j 2} : Finset (Fin n)) := hj ▸ hAsub (by simp)
                have hsi : cycSucc i ∈ ({j, cycSucc j, cycAdd j 2} : Finset (Fin n)) :=
                  hj ▸ hAsub (by simp)
                simp only [mem_insert, mem_singleton] at hi hsi
                have hj_cases : j = i ∨ j = cycAdd i (n - 1) := by
                  rcases hi with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (by rw [cycSucc_eq, cycAdd_add,
                      show 1 + (n - 1) = n by omega, cycAdd_self])
                  · exfalso; rcases hsi with h | h | h
                    · have := cycAdd_eq_cycAdd_imp (show cycAdd j 3 = cycAdd j 0 by
                        rw [cycAdd_zero, show (3 : ℕ) = 2 + 1 by rfl, ← cycAdd_add]; exact h)
                      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this; omega
                    · have := cycAdd_eq_cycAdd_imp (show cycAdd j 3 = cycAdd j 1 by
                        rw [show (3 : ℕ) = 2 + 1 by rfl, ← cycAdd_add]; exact h)
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
                    · exact cycSucc_ne_self (by omega) (cycAdd j 2) h
                rw [hj, ← cyclicArcFinset_three_eq j]
                rcases hj_cases with rfl | rfl <;> simp)).trans card_le_two
        _ = 2 * #P1 := by simp [mul_comm]
    omega
  have h2S : 2 * #S ≤ #H'.shadow := (two_mul _).trans_le ((add_le_add hP1 hP2).trans
    ((card_union_of_disjoint hdisj).symm.trans_le
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))))
  have hQ : (2 : ℚ) * (#S : ℚ) ≤ (#H'.shadow : ℚ) := by exact_mod_cast h2S
  linarith

/-! ## Section 2: Links of Cycles and Bipartite Walk Lemma 2.10 -/

/-- The cyclic signed walk `linkCycleWalk ord h` of length `n` on `Fin k × Bool` sending
`i : Fin n` to `(h {none, some i}, decide (none < some i))` with respect to `ord`. -/
def linkCycleWalk {n k : ℕ} (ord : LinearOrder (Option (Fin n)))
    (h : Finset (Option (Fin n)) → Fin k) (i : Fin n) : Fin k × Bool :=
  (h {none, some i}, @decide (@LT.lt (Option (Fin n)) ord.toLT none (some i))
    (ord.toDecidableLT none (some i)))

lemma linkCycleWalk_def {n k : ℕ} (ord : LinearOrder (Option (Fin n)))
    (h : Finset (Option (Fin n)) → Fin k) :
    linkCycleWalk ord h = fun i : Fin n ↦
      (h {none, some i}, @decide (@LT.lt (Option (Fin n)) ord.toLT none (some i))
        (ord.toDecidableLT none (some i))) := by rfl

@[simp]
lemma linkCycleWalk_apply {n k : ℕ} (ord : LinearOrder (Option (Fin n)))
    (h : Finset (Option (Fin n)) → Fin k) (i : Fin n) :
    linkCycleWalk ord h i =
      (h {none, some i}, @decide (@LT.lt (Option (Fin n)) ord.toLT none (some i))
        (ord.toDecidableLT none (some i))) := by rfl

/-- The undirected graph on `Fin k × Bool` spanned by consecutive steps
`{linkCycleWalk ord h i, linkCycleWalk ord h (i + 1)}` of the link-cycle signed walk. -/
def linkCycleWalkGraph {n k : ℕ} (ord : LinearOrder (Option (Fin n)))
    (h : Finset (Option (Fin n)) → Fin k) : SimpleGraph (Fin k × Bool) where
  Adj u v := u ≠ v ∧ ∃ i : Fin n,
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
    (u = linkCycleWalk ord h i ∧ v = linkCycleWalk ord h j) ∨
    (v = linkCycleWalk ord h i ∧ u = linkCycleWalk ord h j)
  symm := ⟨fun _ _ ⟨hne, i, h12⟩ ↦ ⟨hne.symm, i, h12.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma linkCycleWalkGraph_adj {n k : ℕ} (ord : LinearOrder (Option (Fin n)))
    (h : Finset (Option (Fin n)) → Fin k) (u v : Fin k × Bool) :
    (linkCycleWalkGraph ord h).Adj u v ↔ u ≠ v ∧ ∃ i : Fin n,
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
      (u = linkCycleWalk ord h i ∧ v = linkCycleWalk ord h j) ∨
      (v = linkCycleWalk ord h i ∧ u = linkCycleWalk ord h j) := by rfl

private lemma cycleGraph_adj_cycSucc {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (cycSucc i) := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
  rw [SimpleGraph.cycleGraph_adj']; right
  have h1 : cycSucc i = i + 1 := Fin.ext (by rw [cycSucc_val, Fin.val_add, h1v])
  rw [h1, add_sub_cancel_left, h1v]

private lemma mem_linkCycle_edges_iff {n : ℕ} (hn : 3 ≤ n) {e : Finset (Option (Fin n))} :
    e ∈ (linkCycle n).edges ↔ ∃ i : Fin n, e = {none, some i, some (cycSucc i)} := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
  rw [linkCycle_def, mem_edges_linkHypergraph]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨i, cycSucc i, cycleGraph_adj_cycSucc (by omega) i, hi⟩⟩
  rintro ⟨u, v, hadj, rfl⟩; rw [SimpleGraph.cycleGraph_adj'] at hadj
  have heq1 : ∀ x y : Fin n, (x - y).1 = 1 → x = cycSucc y := fun x y hxy ↦ Fin.ext (by
    have hsub : x = 1 + y := eq_add_of_sub_eq (Fin.ext (by rw [hxy, h1v]))
    rw [hsub, add_comm, cycSucc_val, Fin.val_add, h1v])
  rcases hadj with h | h
  · exact ⟨v, by rw [heq1 u v h, pair_comm (some (cycSucc v)) (some v)]⟩
  · exact ⟨u, by rw [heq1 v u h]⟩

private lemma linkCycle_edge_inj {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (h : ({none, some i, some (cycSucc i)} : Finset (Option (Fin n))) =
      {none, some j, some (cycSucc j)}) : i = j := by
  have h1 : ({some i, some (cycSucc i)} : Finset (Option (Fin n))) =
      {some j, some (cycSucc j)} := by
    have hni : (none : Option (Fin n)) ∉ ({some i, some (cycSucc i)} : Finset (Option (Fin n))) :=
      by simp
    have hnj : (none : Option (Fin n)) ∉ ({some j, some (cycSucc j)} : Finset (Option (Fin n))) :=
      by simp
    have he := congrArg (·.erase none) h
    rwa [erase_insert hni, erase_insert hnj] at he
  have hi : some i ∈ ({some j, some (cycSucc j)} : Finset (Option (Fin n))) := h1 ▸ by simp
  have hsi : some (cycSucc i) ∈ ({some j, some (cycSucc j)} : Finset (Option (Fin n))) :=
    h1 ▸ by simp
  simp only [mem_insert, mem_singleton, Option.some.injEq] at hi hsi
  rcases hi with rfl | rfl
  · rfl
  · exact hsi.elim (fun h ↦ absurd h (cycSucc_cycSucc_ne_self hn j))
      (fun h ↦ absurd h (cycSucc_ne_self (by omega) (cycSucc j)))

private lemma linkCycle_step_match {n k : ℕ} (hn : 3 ≤ n) (ord : LinearOrder (Option (Fin n)))
    (G : OrientedThreeGraph (Fin k)) (h : Finset (Option (Fin n)) → Fin k)
    (hh : @IsPairHom (Option (Fin n)) (Fin k) ord _ (linkCycle n) G h) (i : Fin n) :
    ∃ t ∈ G.edges, ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∈
        (@imageHypergraph (Option (Fin n)) (Fin k) ord _ _ (linkCycle n) G h hh).edges ∧
      linkMatch t (linkCycleWalk ord h i) (linkCycleWalk ord h (cycSucc i)) := by
  have he : ({none, some i, some (cycSucc i)} : Finset (Option (Fin n))) ∈ (linkCycle n).edges :=
    (mem_linkCycle_edges_iff hn).mpr ⟨i, rfl⟩
  obtain ⟨t, htG, htK, htOrd⟩ := @image_edge_of_triple (Option (Fin n)) (Fin k) ord _ _
    (linkCycle n) G h hh none (some i) (some (cycSucc i)) he
  exact ⟨t, htG, htK, (@pairHom_step_cases (Option (Fin n)) (Fin k) ord _ h none (some i)
    (some (cycSucc i)) (by simp)
    (Option.some_injective _ |>.ne (cycSucc_ne_self (by omega) i).symm) (by simp) t htOrd).2⟩

private lemma linkMatch_symm {W : Type*} {t : W × W × W} {u v : W × Bool}
    (hm : linkMatch t u v) : linkMatch t v u := by
  unfold linkMatch at hm ⊢; tauto

private lemma linkMatch_fst_ne {W : Type*} [DecidableEq W] {t : W × W × W}
    (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) {u v : W × Bool} (hm : linkMatch t u v) :
    u.1 ≠ v.1 ∧ u.1 ∈ ({t.1, t.2.1, t.2.2} : Finset W) ∧
      v.1 ∈ ({t.1, t.2.1, t.2.2} : Finset W) := by
  rcases hd with ⟨h12, h23, h13⟩
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [h12, h12.symm, h23, h23.symm, h13, h13.symm]

private lemma linkMatch_unique {W : Type*} {t : W × W × W}
    (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) {u v w : W × Bool}
    (h1 : linkMatch t u v) (h2 : linkMatch t v w) : u = w := by
  rcases hd with ⟨h12, h23, h13⟩
  have h12' := h12.symm; have h23' := h23.symm; have h13' := h13.symm
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rcases h2 with ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ <;>
      simp_all

/-- **Lemma 2.10 (`\label{lem:linkbipartite}`, `main.tex:455-485`)**:
When `imageHypergraph (linkCycle n) G h hh` is Berge-acyclic, `linkCycleWalkGraph ord h` is
acyclic and hence bipartite. -/
theorem linkCycleWalk_bipartite {n k : ℕ} (hn : 3 ≤ n)
    (ord : LinearOrder (Option (Fin n))) (G : OrientedThreeGraph (Fin k))
    (h : Finset (Option (Fin n)) → Fin k)
    (hh : @IsPairHom (Option (Fin n)) (Fin k) ord _ (linkCycle n) G h)
    (hA : IsBergeAcyclic (@imageHypergraph (Option (Fin n)) (Fin k) ord _ _ (linkCycle n) G h hh)) :
    (linkCycleWalkGraph ord h).IsBipartite := by
  classical
  let K := @imageHypergraph (Option (Fin n)) (Fin k) ord _ _ (linkCycle n) G h hh
  have hadj_info : ∀ u v : Fin k × Bool, (linkCycleWalkGraph ord h).Adj u v →
      ∃ t ∈ G.edges, ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∈ K.edges ∧ linkMatch t u v ∧
        u.1 ≠ v.1 ∧ u.1 ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∧
        v.1 ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin k)) := fun u v hadj ↦ by
    rcases (linkCycleWalkGraph_adj ord h u v).mp hadj with ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨t, htG, htK, hm⟩ := linkCycle_step_match hn ord G h hh i
      obtain ⟨hne, hu, hv⟩ := linkMatch_fst_ne (G.distinct_coords t htG) hm
      exact ⟨t, htG, htK, hm, hne, hu, hv⟩
    · obtain ⟨t, htG, htK, hm⟩ := linkCycle_step_match hn ord G h hh i
      have hm' := linkMatch_symm hm
      obtain ⟨hne, hu, hv⟩ := linkMatch_fst_ne (G.distinct_coords t htG) hm'
      exact ⟨t, htG, htK, hm', hne, hu, hv⟩
  refine SimpleGraph.IsAcyclic.isBipartite fun {u₀} p hp ↦ ?_
  have hm3 : 3 ≤ p.length := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  let m := p.length
  let c : Fin m → Fin k × Bool := fun r ↦ p.getVert r.1
  have hcInj : Function.Injective c := fun r₁ r₂ hEq ↦ Fin.ext
    (hp.getVert_injOn' (by change r₁.1 ≤ p.length - 1; have := r₁.2; omega)
      (by change r₂.1 ≤ p.length - 1; have := r₂.2; omega) hEq)
  have hcAdj : ∀ r : Fin m, (linkCycleWalkGraph ord h).Adj (c r) (c (cycSucc r)) := fun r ↦ by
    dsimp [c, cycSucc, cycAdd]; by_cases hr : r.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hr]; exact p.adj_getVert_succ (by omega : r.1 < p.length)
    · rw [show r.1 + 1 = m by omega, Nat.mod_self, p.getVert_zero]
      have hlast : (linkCycleWalkGraph ord h).Adj (p.getVert r.1) (p.getVert p.length) := by
        convert p.adj_getVert_succ (by omega : r.1 < p.length) using 2; omega
      rwa [p.getVert_length] at hlast
  let t : Fin m → Fin k × Fin k × Fin k := fun r ↦ (hadj_info _ _ (hcAdj r)).choose
  have ht : ∀ r, t r ∈ G.edges ∧ ({(t r).1, (t r).2.1, (t r).2.2} : Finset (Fin k)) ∈ K.edges ∧
      linkMatch (t r) (c r) (c (cycSucc r)) ∧ (c r).1 ≠ (c (cycSucc r)).1 ∧
      (c r).1 ∈ ({(t r).1, (t r).2.1, (t r).2.2} : Finset (Fin k)) ∧
      (c (cycSucc r)).1 ∈ ({(t r).1, (t r).2.1, (t r).2.2} : Finset (Fin k)) :=
    fun r ↦ (hadj_info _ _ (hcAdj r)).choose_spec
  obtain ⟨a, hae, _⟩ := exists_short_shadow_rep_of_isBergeAcyclic hA hm3 c
    (fun r ↦ {(t r).1, (t r).2.1, (t r).2.2}) (fun r ↦ (ht r).2.1)
    (fun r ↦ ⟨(ht r).2.2.2.1, (ht r).2.2.2.2.1, (ht r).2.2.2.2.2⟩)
  have ht01 : t a = t (cycSucc a) := oriented_triple_eq_of_finset_eq (ht a).1 (ht (cycSucc a)).1 hae
  have hm1 := (ht (cycSucc a)).2.2.1; rw [← ht01] at hm1
  have hEqc := linkMatch_unique (G.distinct_coords (t a) (ht a).1) (ht a).2.2.1 hm1
  have h2eq : cycAdd a 2 = cycSucc (cycSucc a) := by rw [cycSucc_eq, cycSucc_eq, cycAdd_add]
  exact cycAdd_eq_self_of_lt (by omega : 1 ≤ 2) (by omega : 2 < m) (h2eq.trans (hcInj hEqc).symm)

/-- **Proposition 2.9 (`\label{linkcycleprop}`, `2 ∣ n`)**:
For every `n ≥ 3` with `2 ∣ n`, `mpair (linkCycle n) = 1 / 3`. -/
theorem mpair_linkCycle_eq_one_third_of_even {n : ℕ} (hn : 3 ≤ n) (heven : 2 ∣ n) :
    mpair (linkCycle n) = 1 / 3 := by
  have hne : (linkCycle n).edges.Nonempty :=
    ⟨_, (mem_linkCycle_edges_iff hn).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  refine (is123Inducible_iff_mpair_eq_one_third hne).mp ?_
  let key : Option (Fin n) → ℕ
    | none => 0
    | some i => if i.1 % 2 = 0 then n + i.1 + 1 else 2 * n + i.1 + 1
  have hkey_inj : Function.Injective key := fun a b hEq ↦ by
    rcases a with _ | i <;> rcases b with _ | j
    · rfl
    · dsimp [key] at hEq; split_ifs at hEq
    · dsimp [key] at hEq; split_ifs at hEq
    · dsimp [key] at hEq; congr 1; apply Fin.ext
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> simp [hi, hj] at hEq <;> omega
  let ord : LinearOrder (Option (Fin n)) := LinearOrder.lift' key hkey_inj
  let c : Finset (Option (Fin n)) → Fin 3 := fun A ↦
    if none ∈ A then (if ∃ i : Fin n, some i ∈ A ∧ i.1 % 2 = 0 then 0 else 2) else 1
  refine is123Inducible_iff.mpr ⟨ord, c, fun u v w huv hvw he ↦ ?_⟩
  rcases (mem_linkCycle_edges_iff hn).mp he with ⟨i, hi⟩
  have hm1 : (cycSucc i).1 % 2 = (i.1 + 1) % 2 := by
    rw [cycSucc_val]; exact Nat.mod_mod_of_dvd _ heven
  obtain ⟨x, y, hexy, hx0, hy1⟩ :
      ∃ x y : Fin n, ({u, v, w} : Finset (Option (Fin n))) = {none, some x, some y} ∧
        x.1 % 2 = 0 ∧ y.1 % 2 = 1 := by
    have := Nat.mod_lt i.1 (by decide : 0 < 2)
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi0 | hi1
    · exact ⟨i, cycSucc i, hi, hi0, by omega⟩
    · exact ⟨cycSucc i, i, by rw [hi, pair_comm (some i)], by omega, hi1⟩
  have hlt1 : @LT.lt (Option (Fin n)) ord.toLT none (some x) := by
    change key none < key (some x); simp [key, hx0]
  have hlt2 : @LT.lt (Option (Fin n)) ord.toLT (some x) (some y) := by
    change key (some x) < key (some y); simp [key, hx0, hy1]; omega
  obtain ⟨rfl, rfl, rfl⟩ := @sorted_triple_eq_ord (Option (Fin n)) ord _ u v w none (some x)
    (some y) huv hvw hlt1 hlt2 hexy
  refine ⟨by simp [c, hx0], by simp [c], by simp [c, hy1]⟩

/-- **Proposition 2.9 (`\label{linkcycleprop}`, `¬ 2 ∣ n`)**:
For every `n ≥ 3` with `¬ 2 ∣ n`, `mpair (linkCycle n) = 1 / 2`. -/
theorem mpair_linkCycle_eq_one_half_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : ¬ 2 ∣ n) :
    mpair (linkCycle n) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let loOpt : LinearOrder (Option (Fin n)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    refine @mpair_le_of_shadow_ratio (Option (Fin n)) _ loOpt _ (linkCycle n) (1 / 2)
      (by norm_num) fun S hS hSne ↦ ?_
    let H' := subHypergraph (linkCycle n) S hS
    have hS_ex : ∀ e ∈ S, ∃ i : Fin n, e = {none, some i, some (cycSucc i)} :=
      fun e he ↦ (mem_linkCycle_edges_iff hn).mp (hS he)
    let P1 : Finset (Finset (Option (Fin n))) :=
      H'.shadow.filter fun A ↦ ∃ i : Fin n, A = {none, some i}
    let P2 : Finset (Finset (Option (Fin n))) :=
      H'.shadow.filter fun A ↦ ∃ i : Fin n, A = {some i, some (cycSucc i)}
    have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun A hA1 hA2 ↦ by
      obtain ⟨_, i, rfl⟩ := mem_filter.mp hA1; obtain ⟨_, j, hEq⟩ := mem_filter.mp hA2
      have : (none : Option (Fin n)) ∈ ({some j, some (cycSucc j)} : Finset (Option (Fin n))) :=
        hEq ▸ by simp
      simp at this
    have hP2 : #S ≤ #P2 := by
      let g : Finset (Option (Fin n)) → Finset (Option (Fin n)) := fun e ↦
        if he : e ∈ (linkCycle n).edges then
          {some ((mem_linkCycle_edges_iff hn).mp he).choose,
           some (cycSucc ((mem_linkCycle_edges_iff hn).mp he).choose)}
        else ∅
      refine card_le_card_of_injOn g (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
      · have heL : e ∈ (linkCycle n).edges := hS (mem_coe.mp he)
        let i := ((mem_linkCycle_edges_iff hn).mp heL).choose
        have hg : g e = {some i, some (cycSucc i)} := by dsimp only [g]; split_ifs; rfl
        have he3 : e = {none, some i, some (cycSucc i)} :=
          ((mem_linkCycle_edges_iff hn).mp heL).choose_spec
        rw [mem_coe, hg, mem_filter]
        exact ⟨mem_shadow_pair_of_triple (by simpa [H'] using mem_coe.mp he)
          (Option.some_injective _ |>.ne (cycSucc_ne_self (by omega) i).symm)
          (by rw [he3]; simp) (by rw [he3]; simp), i, rfl⟩
      · have he₁L : e₁ ∈ (linkCycle n).edges := hS (mem_coe.mp he₁)
        have he₂L : e₂ ∈ (linkCycle n).edges := hS (mem_coe.mp he₂)
        let i₁ := ((mem_linkCycle_edges_iff hn).mp he₁L).choose
        let i₂ := ((mem_linkCycle_edges_iff hn).mp he₂L).choose
        have hg₁ : g e₁ = {some i₁, some (cycSucc i₁)} := by dsimp only [g]; split_ifs; rfl
        have hg₂ : g e₂ = {some i₂, some (cycSucc i₂)} := by dsimp only [g]; split_ifs; rfl
        rw [hg₁, hg₂] at hEq
        have h3eq : ({none, some i₁, some (cycSucc i₁)} : Finset (Option (Fin n))) =
            {none, some i₂, some (cycSucc i₂)} := congrArg (insert none) hEq
        have hspec₁ : e₁ = {none, some i₁, some (cycSucc i₁)} :=
          ((mem_linkCycle_edges_iff hn).mp he₁L).choose_spec
        have hspec₂ : e₂ = {none, some i₂, some (cycSucc i₂)} :=
          ((mem_linkCycle_edges_iff hn).mp he₂L).choose_spec
        rw [hspec₁, hspec₂, linkCycle_edge_inj hn h3eq]
    have hP1 : #S ≤ #P1 := by
      have hsum1 : 2 * #S ≤ ∑ e ∈ S, #(P1.filter (· ⊆ e)) := by
        calc 2 * #S = ∑ _e ∈ S, 2 := by simp [mul_comm]
          _ ≤ ∑ e ∈ S, #(P1.filter (· ⊆ e)) := sum_le_sum fun e he ↦ by
            obtain ⟨i, he3⟩ := hS_ex e he; have heH' : e ∈ H'.edges := by simpa [H'] using he
            have ha : ({none, some i} : Finset (Option (Fin n))) ∈ P1.filter (· ⊆ e) :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shadow_pair_of_triple heH' (by simp)
                (by rw [he3]; simp) (by rw [he3]; simp), i, rfl⟩,
                by rw [he3]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto⟩
            have hb : ({none, some (cycSucc i)} : Finset (Option (Fin n))) ∈ P1.filter (· ⊆ e) :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shadow_pair_of_triple heH' (by simp)
                (by rw [he3]; simp) (by rw [he3]; simp), cycSucc i, rfl⟩,
                by rw [he3]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto⟩
            have hne : ({none, some i} : Finset (Option (Fin n))) ≠ {none, some (cycSucc i)} :=
              fun h ↦ by
                have hmem : some i ∈ ({none, some (cycSucc i)} : Finset (Option (Fin n))) :=
                  h ▸ by simp
                simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq,
                  false_or] at hmem
                exact cycSucc_ne_self (by omega) i hmem.symm
            exact (card_pair hne).symm.le.trans (card_le_card fun x hx ↦ by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      have hswap : ∑ e ∈ S, #(P1.filter (· ⊆ e)) = ∑ A ∈ P1, #(S.filter (A ⊆ ·)) := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      have hsum2 : ∑ A ∈ P1, #(S.filter (A ⊆ ·)) ≤ 2 * #P1 := by
        calc ∑ A ∈ P1, #(S.filter (A ⊆ ·)) ≤ ∑ _A ∈ P1, 2 := sum_le_sum fun A hA ↦ by
              obtain ⟨_, i, rfl⟩ := mem_filter.mp hA
              refine (card_le_card (show S.filter ({none, some i} ⊆ ·) ⊆
                  {{none, some i, some (cycSucc i)},
                   {none, some (cycAdd i (n - 1)), some i}} from fun e he ↦ by
                obtain ⟨heS, hAsub⟩ := mem_filter.mp he; obtain ⟨j, hj⟩ := hS_ex e heS
                have hi : (some i : Option (Fin n)) ∈ {none, some j, some (cycSucc j)} :=
                  hj ▸ hAsub (by simp)
                simp only [mem_insert, mem_singleton, reduceCtorEq, Option.some.injEq,
                  false_or] at hi
                rw [hj]; rcases hi with rfl | rfl
                · simp
                · have hj2 : cycAdd (cycSucc j) (n - 1) = j := by
                    rw [cycSucc_eq, cycAdd_add, show 1 + (n - 1) = n by omega, cycAdd_self]
                  rw [mem_insert, mem_singleton]; right; rw [hj2])).trans card_le_two
          _ = 2 * #P1 := by simp [mul_comm]
      omega
    have h2S : 2 * #S ≤ #H'.shadow := (two_mul _).trans_le ((add_le_add hP1 hP2).trans
      ((card_union_of_disjoint hdisj).symm.trans_le
        (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))))
    have hQ : (2 : ℚ) * (#S : ℚ) ≤ (#H'.shadow : ℚ) := by exact_mod_cast h2S
    linarith
  · by_contra hlt; push Not at hlt
    have hnotAv : ¬ IsAvoidable (linkCycle n) :=
      fun hAv ↦ hlt.not_ge ((isAvoidable_iff_one_half_le_mpair _).mp hAv)
    rw [isAvoidable_iff] at hnotAv; push Not at hnotAv
    obtain ⟨ord, k, G, h, hh, hnotCyc⟩ := hnotAv
    have hA := isBergeAcyclic_image_of_graph hh (isBergeAcyclic_iff.mpr hnotCyc)
    obtain ⟨col⟩ := linkCycleWalk_bipartite hn ord G h hh hA
    have hadj : ∀ i : Fin n, col (linkCycleWalk ord h i) ≠ col (linkCycleWalk ord h (cycSucc i)) :=
      fun i ↦ col.valid (by
        obtain ⟨t, htG, _, hm⟩ := linkCycle_step_match hn ord G h hh i
        have hne : linkCycleWalk ord h i ≠ linkCycleWalk ord h (cycSucc i) := fun hEq ↦
          (linkMatch_fst_ne (G.distinct_coords t htG) hm).1 (congrArg Prod.fst hEq)
        exact ⟨hne, i, Or.inl ⟨rfl, rfl⟩⟩)
    let c0 := col (linkCycleWalk ord h ⟨0, by omega⟩)
    have hpar : ∀ m : ℕ, ∀ hm : m < n,
        col (linkCycleWalk ord h ⟨m, hm⟩) = if m % 2 = 0 then c0 else 1 - c0 := by
      intro m; induction m with
      | zero => intro hm; simp [c0]
      | succ m ih =>
        intro hm
        have hstep := hadj ⟨m, by omega⟩
        have hsc : cycSucc (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ :=
          Fin.ext (by simp [cycSucc_val, Nat.mod_eq_of_lt hm])
        rw [hsc, ih (by omega)] at hstep
        have hne1 : ∀ a b : Fin 2, a ≠ b → b = 1 - a := by decide
        have hne2 : ∀ a b : Fin 2, 1 - a ≠ b → b = a := by decide
        by_cases h0 : m % 2 = 0
        · simp only [h0, ↓reduceIte] at hstep
          simp only [show ¬ (m + 1) % 2 = 0 by omega, ↓reduceIte]
          exact hne1 _ _ hstep
        · simp only [h0, ↓reduceIte] at hstep
          simp only [show (m + 1) % 2 = 0 by omega, ↓reduceIte]
          exact hne2 _ _ hstep
    have hlast := hadj ⟨n - 1, by omega⟩
    have hsc_last : cycSucc (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [cycSucc_val, show n - 1 + 1 = n by omega, Nat.mod_self])
    rw [hsc_last, hpar (n - 1) (by omega)] at hlast
    change (if (n - 1) % 2 = 0 then c0 else 1 - c0) ≠ c0 at hlast
    have hn1_odd : (n - 1) % 2 ≠ 0 := fun h0 ↦ hlast (by simp [h0])
    exact hodd ⟨(n + 1) / 2, by omega⟩

end
end Papers.arxiv_2404_02021

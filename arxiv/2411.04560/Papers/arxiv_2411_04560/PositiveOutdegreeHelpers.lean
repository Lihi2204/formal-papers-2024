module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.Preliminaries
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Graph, Cycle-Enumeration, and Spine Helpers for Positive-Outdegree Necessity

Provides auxiliary lemmas on cuts, vertex degrees, cycle enumerations, concatenated `Fin`
embeddings, $\mathcal{F}_1$-spine degree bounds, and prepending a cycle component to an
$\mathcal{F}_1$-spine to obtain membership in $\mathcal{F}_3$, all proved under standard Lean
axioms in support of the positive-outdegree necessity proof in
`Papers.arxiv_2411_04560.MainTheorem`.

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`),
  Section 3 (Figure 7 and the positive-outdegree case of Theorem `t:main`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open SimpleGraph

/-- In a connected simple graph, any cut separating a vertex `a ∈ A` from `b ∉ A` is crossed by
an edge. -/
lemma exists_adj_across_cut {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} {a b : V} (ha : a ∈ A) (hb : b ∉ A) : ∃ u ∈ A, ∃ v ∉ A, G.Adj u v := by
  classical
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x y _ hxy _ ih => exact if hy : y ∈ A then ih hy hb else ⟨x, ha, y, hy, hxy⟩

/-- An injection between neighbor sets implies an inequality of vertex degrees. -/
lemma vertexDegree_le_of_inj {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {u : U} {v : V} [Finite (G.neighborSet v)]
    (f : H.neighborSet u → G.neighborSet v) (hf : Function.Injective f) :
    vertexDegree H u ≤ vertexDegree G v := by
  rw [vertexDegree_def, vertexDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

/-- A bijection between neighbor sets implies equality of vertex degrees. -/
lemma vertexDegree_eq_of_equiv {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {u : U} {v : V} (e : H.neighborSet u ≃ G.neighborSet v) :
    vertexDegree H u = vertexDegree G v := by
  rw [vertexDegree_def, vertexDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr e,
    Nat.card_coe_set_eq]

private lemma vertexDegree_le_two_of_subset_pair {U : Type*} [Finite U] {H : SimpleGraph U}
    {x a b : U} (hsub : H.neighborSet x ⊆ {a, b}) : vertexDegree H x ≤ 2 := by
  rw [vertexDegree_def]; exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))

/-- Consecutive vertices along an embedded path `w : Fin (k + 1) ↪ A` are adjacent. -/
lemma spine_path_adj {A : Type*} {H : SimpleGraph A} {k : ℕ} {w : Fin (k + 1) ↪ A}
    (hpath : ∀ i : Fin k, H.Adj (w i.castSucc) (w i.succ)) {a b : Fin (k + 1)}
    (hab : a.1 + 1 = b.1) : H.Adj (w a) (w b) := by
  have h := hpath ⟨a.1, by omega⟩
  rwa [show (⟨a.1, by omega⟩ : Fin k).castSucc = a from Fin.ext rfl,
    show (⟨a.1, by omega⟩ : Fin k).succ = b from Fin.ext (by simp [hab])] at h

/-- Adjacent indices in `Fin (k + 1)` satisfy the $\mathcal{F}_1$-spine edge disjunction. -/
lemma f1Edges_of_adj_index {A : Type*} {k : ℕ} (w : Fin (k + 1) ↪ A) (last : A)
    {a b : Fin (k + 1)} {u v : A} (hu : w a = u) (hv : w b = v)
    (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :
    u = last ∨ v = last ∨ ∃ i : Fin k,
      (u = w i.castSucc ∧ v = w i.succ) ∨ (u = w i.succ ∧ v = w i.castSucc) := by
  subst hu; subst hv
  rcases h with h1 | h2
  · exact Or.inr (Or.inr ⟨⟨a.1, by omega⟩,
      Or.inl ⟨congrArg w (Fin.ext rfl), congrArg w (Fin.ext h1.symm)⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨b.1, by omega⟩,
      Or.inr ⟨congrArg w (Fin.ext h2.symm), congrArg w (Fin.ext rfl)⟩⟩)

private lemma isDisjointUnionOfCycles_of_iso {V₁ V₂ : Type*}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂)
    (h : IsDisjointUnionOfCycles H₁) : IsDisjointUnionOfCycles H₂ := by
  rw [isDisjointUnionOfCycles_iff] at h ⊢; intro y
  have hbij : H₁.neighborSet (e.symm y) ≃ H₂.neighborSet y :=
    { toFun := fun z ↦ ⟨e z.1, by simpa using (e.map_adj_iff).mpr z.2⟩
      invFun := fun z ↦ ⟨e.symm z.1, (e.symm.map_adj_iff).mpr z.2⟩
      left_inv := fun z ↦ by ext1; simp, right_inv := fun z ↦ by ext1; simp }
  rw [← vertexDegree_eq_of_equiv hbij]; exact h (e.symm y)

/-- A finite connected $2$-regular simple graph with an edge `x ~ y` can be cyclically enumerated
as `p : Fin (q + 1) ≃ U` with `2 ≤ q`, `p 0 = x`, and `p (Fin.last q) = y`. -/
lemma exists_cycle_equiv_of_connected_two_regular
    {U : Type*} [Finite U] {H : SimpleGraph U} (hconn : H.Connected)
    (hreg : IsDisjointUnionOfCycles H) {x y : U} (hxy : H.Adj x y) :
    ∃ (q : ℕ) (p : Fin (q + 1) ≃ U), 2 ≤ q ∧ p 0 = x ∧ p (Fin.last q) = y ∧
      ∀ a b : Fin (q + 1), H.Adj (p a) (p b) ↔
        b.1 = (a.1 + 1) % (q + 1) ∨ a.1 = (b.1 + 1) % (q + 1) := by
  classical
  cases nonempty_fintype U
  obtain ⟨D, hDor, hDdeg, hDyx⟩ := hreg.exists_cyclic_orientation_adj hxy.symm
  choose f hf using fun u : U ↦ outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hDdeg u).2
  have hf_adj : ∀ u : U, D.Adj u (f u) :=
    fun u ↦ D.mem_outNeighborSet_iff.mp (hf u ▸ Set.mem_singleton (f u))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    obtain ⟨_, hw⟩ := inDegree_eq_one_iff_exists_unique_inNeighbor.mp (hDdeg (f a)).1
    have ha : a ∈ D.inNeighborSet (f a) := hf_adj a
    have hb : b ∈ D.inNeighborSet (f a) := hab ▸ hf_adj b
    rw [hw, Set.mem_singleton_iff] at ha hb; exact ha.trans hb.symm
  let e : Equiv.Perm U :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hey : e y = x := by
    have hx : x ∈ D.outNeighborSet y := hDyx
    rw [hf y, Set.mem_singleton_iff] at hx; exact hx.symm
  have hadj_iff : ∀ a b : U, H.Adj a b ↔ b = e a ∨ a = e b := fun a b ↦
    ⟨fun hab ↦ (hDor.adj_or_adj_of_adj hab).elim
      (fun h1 ↦ Or.inl (by have hm : b ∈ D.outNeighborSet a := h1; rwa [hf a] at hm))
      (fun h2 ↦ Or.inr (by have hm : a ∈ D.outNeighborSet b := h2; rwa [hf b] at hm)),
    fun hor ↦ hor.elim (· ▸ hDor.adj_of_adj (hf_adj a)) (· ▸ (hDor.adj_of_adj (hf_adj b)).symm)⟩
  have hex_ret : ∃ m : ℕ, (e^[m + 1]) x = x := by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card U + 1) ↦ (e^[k.1]) x) (by simp)
    have hstep : ∀ a b : ℕ, a < b → (e^[a]) x = (e^[b]) x → (e^[b - a - 1 + 1]) x = x :=
      fun a b hab h1 ↦ (e.injective.iterate a) (by
        rw [show b = a + (b - a - 1 + 1) by omega, Function.iterate_add_apply] at h1
        exact h1.symm)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    exacts [⟨j.1 - i.1 - 1, hstep i.1 j.1 hlt heq⟩, ⟨i.1 - j.1 - 1, hstep j.1 i.1 hgt heq.symm⟩]
  let q := Nat.find hex_ret
  have hq_eq : (e^[q + 1]) x = x := Nat.find_spec hex_ret
  have hq2 : 2 ≤ q := by
    by_contra hlt; rcases (show q = 0 ∨ q = 1 by omega) with h0 | h1
    · have hfx : f x = x := by simpa [h0, e] using hq_eq
      have hxx : D.Adj x x := by have h := hf_adj x; rwa [hfx] at h
      exact hDor.isLoopless.not_adj_self x hxx
    · have hff : f (f x) = x := by
        simpa [h1, show (1 : ℕ) + 1 = 2 by rfl, Function.iterate_succ_apply', e] using hq_eq
      have hfx_x : D.Adj (f x) x := by have h := hf_adj (f x); rwa [hff] at h
      exact hDor.isOriented.not_adj_symm (hf_adj x) hfx_x
  let p_fn : Fin (q + 1) → U := fun a ↦ (e^[a.1]) x
  have hp_inj : Function.Injective p_fn := fun a b hab ↦ by
    have hlt : ∀ i j : Fin (q + 1), i.1 < j.1 → p_fn i = p_fn j → False := fun i j hij heq ↦ by
      have h1 := congrArg (e^[q + 1 - j.1]) heq; dsimp [p_fn] at h1
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show q + 1 - j.1 + j.1 = q + 1 by omega, hq_eq,
        show q + 1 - j.1 + i.1 = (q - j.1 + i.1) + 1 by omega] at h1
      exact Nat.find_min hex_ret (by omega) h1
    rcases lt_trichotomy a.1 b.1 with h1 | h2 | h3
    exacts [False.elim (hlt a b h1 hab), Fin.ext h2, False.elim (hlt b a h3 hab.symm)]
  have hsurj : Function.Surjective p_fn := by
    let C : Set U := Set.range p_fn
    have hC_e : ∀ u ∈ C, e u ∈ C := by
      rintro u ⟨a, rfl⟩; by_cases ha : a.1 < q
      · exact ⟨⟨a.1 + 1, by omega⟩, Function.iterate_succ_apply' e a.1 x⟩
      · refine ⟨0, ?_⟩
        change x = e ((e^[a.1]) x)
        rw [show a.1 = q by omega, ← Function.iterate_succ_apply' e q x, hq_eq]
    have hC_symm : ∀ u v : U, u ∈ C → e v = u → v ∈ C := by
      rintro u v ⟨a, ha⟩ hvu; change (e^[a.1]) x = u at ha; by_cases ha0 : a.1 = 0
      · refine ⟨Fin.last q, e.injective ?_⟩; change e ((e^[q]) x) = e v
        rw [← Function.iterate_succ_apply' e q x, hq_eq, hvu, ← ha, ha0,
          Function.iterate_zero_apply]
      · refine ⟨⟨a.1 - 1, by omega⟩, e.injective ?_⟩; change e ((e^[a.1 - 1]) x) = e v
        rw [← Function.iterate_succ_apply' e (a.1 - 1) x, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0), ha, hvu]
    intro u; obtain ⟨w⟩ := hconn x u
    suffices ∀ {a b : U} (q' : H.Walk a b), a ∈ C → b ∈ C from this w ⟨0, rfl⟩
    intro a b q'; induction q' with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro haC; rcases (hadj_iff a b).mp hab with rfl | hba
      exacts [ih (hC_e a haC), ih (hC_symm a b haC hba.symm)]
  let p : Fin (q + 1) ≃ U := Equiv.ofBijective p_fn ⟨hp_inj, hsurj⟩
  have hp_last : p (Fin.last q) = y := e.injective (by
    change e ((e^[q]) x) = e y; rw [← Function.iterate_succ_apply' e q x, hq_eq, hey])
  have he_step : ∀ c : Fin (q + 1),
      e (p c) = p ⟨(c.1 + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ := fun c ↦ by
    change e ((e^[c.1]) x) = (e^[(c.1 + 1) % (q + 1)]) x
    rw [← Function.iterate_succ_apply' e c.1 x]
    by_cases hc : c.1 < q
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [show c.1 = q by omega, Nat.mod_self, Function.iterate_zero_apply, hq_eq]
  refine ⟨q, p, hq2, rfl, hp_last, fun a b ↦ ?_⟩
  rw [hadj_iff (p a) (p b), he_step a, he_step b]
  exact ⟨fun hor ↦ hor.elim (fun h ↦ Or.inl (congrArg Fin.val (p.injective h)))
      (fun h ↦ Or.inr (congrArg Fin.val (p.injective h))),
    fun hor ↦ hor.elim (fun h ↦ Or.inl (congrArg p (Fin.ext h)))
      (fun h ↦ Or.inr (congrArg p (Fin.ext h)))⟩

private lemma deleteEdges_cycle_adj_iff {U : Type*} {H : SimpleGraph U} {q : ℕ} (hq : 2 ≤ q)
    (p : Fin (q + 1) ≃ U) (hadj_iff : ∀ a b : Fin (q + 1),
      H.Adj (p a) (p b) ↔ b.1 = (a.1 + 1) % (q + 1) ∨ a.1 = (b.1 + 1) % (q + 1))
    (a b : Fin (q + 1)) :
    (H.deleteEdges {s(p 0, p (Fin.last q))}).Adj (p a) (p b) ↔
      a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hadj_iff a b, Sym2.eq_iff]
  have aux : ∀ i j : Fin (q + 1), j.1 = (i.1 + 1) % (q + 1) →
      ¬ (p i = p 0 ∧ p j = p (Fin.last q)) → ¬ (p i = p (Fin.last q) ∧ p j = p 0) →
      i.1 + 1 = j.1 := fun i j hj _ h2 ↦ by
    by_cases hi : i.1 < q
    · rw [Nat.mod_eq_of_lt (by omega)] at hj; exact hj.symm
    · have hiq : i = Fin.last q := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      have hj0 : j = 0 := Fin.ext (by
        rw [hj, show i.1 + 1 = q + 1 by have := i.2; omega, Nat.mod_self]; rfl)
      exact False.elim (h2 ⟨congrArg p hiq, congrArg p hj0⟩)
  refine ⟨fun ⟨hor, hne⟩ ↦ hor.elim (fun hb ↦ Or.inl (aux a b hb (fun h ↦ hne (Or.inl h))
      (fun h ↦ hne (Or.inr h)))) (fun ha ↦ Or.inr (aux b a ha
      (fun h ↦ hne (Or.inr ⟨h.2, h.1⟩)) (fun h ↦ hne (Or.inl ⟨h.2, h.1⟩)))), fun hor ↦ ?_⟩
  rcases hor with hab | hba
  · refine ⟨Or.inl (by rw [← hab, Nat.mod_eq_of_lt (by have := b.2; omega)]), ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      · have ha := congrArg Fin.val (p.injective h1)
        have hb := congrArg Fin.val (p.injective h2)
        simp only [Fin.val_zero, Fin.val_last] at ha hb; omega
  · refine ⟨Or.inr (by rw [← hba, Nat.mod_eq_of_lt (by have := a.2; omega)]), ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      · have ha := congrArg Fin.val (p.injective h1)
        have hb := congrArg Fin.val (p.injective h2)
        simp only [Fin.val_zero, Fin.val_last] at ha hb; omega

/-- Cyclically enumerates a cycle component `c₁` of `R` so that the designated vertex `v₁ ∈ c₁`
is placed at `Fin.last q₁`. -/
lemma exists_c1_cycle_ending_at {V : Type*} [Finite V] {R : SimpleGraph V}
    {c₁ : R.ConnectedComponent} (hc₁_cyc : IsDisjointUnionOfCycles c₁.toSimpleGraph)
    {v₁ : V} (hv₁ : v₁ ∈ c₁) :
    ∃ (q₁ : ℕ) (p : Fin (q₁ + 1) ≃ c₁), 2 ≤ q₁ ∧ p (Fin.last q₁) = ⟨v₁, hv₁⟩ ∧
      ∀ a b : Fin (q₁ + 1), c₁.toSimpleGraph.Adj (p a) (p b) ↔
        b.1 = (a.1 + 1) % (q₁ + 1) ∨ a.1 = (b.1 + 1) % (q₁ + 1) := by
  have hne : (c₁.toSimpleGraph.neighborSet ⟨v₁, hv₁⟩).Nonempty := Set.nonempty_of_ncard_ne_zero
    (by rw [← vertexDegree_def, isDisjointUnionOfCycles_iff.mp hc₁_cyc ⟨v₁, hv₁⟩]; omega)
  obtain ⟨q₁, p, hq₁, _, hp_last, hp_adj⟩ := exists_cycle_equiv_of_connected_two_regular
    c₁.connected_toSimpleGraph hc₁_cyc hne.some_mem.symm
  exact ⟨q₁, p, hq₁, hp_last, hp_adj⟩

/-- Concatenates two disjointly-imaged embeddings `f : Fin (n + 1) ↪ A` and `g : Fin (m + 1) ↪ A`
into a single embedding `Fin (n + 1 + m + 1) ↪ A`. -/
def concatFinEmb {A : Type*} {n m : ℕ} (f : Fin (n + 1) ↪ A) (g : Fin (m + 1) ↪ A)
    (hdisj : ∀ a b, f a ≠ g b) : Fin (n + 1 + m + 1) ↪ A where
  toFun i := if hi : i.1 ≤ n then f ⟨i.1, by omega⟩ else g ⟨i.1 - (n + 1), by omega⟩
  inj' a b hab := by
    dsimp at hab; split_ifs at hab with ha hb
    · exact Fin.ext (by simpa using congrArg Fin.val (f.injective hab))
    · exact False.elim (hdisj _ _ hab)
    · exact False.elim (hdisj _ _ hab.symm)
    · have h := congrArg Fin.val (g.injective hab); dsimp at h; exact Fin.ext (by omega)

/-- Evaluation of `concatFinEmb` on indices `i.1 ≤ n`. -/
lemma concatFinEmb_eq_left {A : Type*} {n m : ℕ} (f : Fin (n + 1) ↪ A)
    (g : Fin (m + 1) ↪ A) (hdisj : ∀ a b, f a ≠ g b) (i : Fin (n + 1 + m + 1)) (hi : i.1 ≤ n) :
    concatFinEmb f g hdisj i = f ⟨i.1, by omega⟩ := by
  change (if hi : i.1 ≤ n then f ⟨i.1, by omega⟩ else g ⟨i.1 - (n + 1), by omega⟩) = _
  split_ifs; rfl

/-- Evaluation of `concatFinEmb` on indices `n < i.1`. -/
lemma concatFinEmb_eq_right {A : Type*} {n m : ℕ} (f : Fin (n + 1) ↪ A)
    (g : Fin (m + 1) ↪ A) (hdisj : ∀ a b, f a ≠ g b) (i : Fin (n + 1 + m + 1)) (hi : n < i.1) :
    concatFinEmb f g hdisj i = g ⟨i.1 - (n + 1), by omega⟩ := by
  change (if hi : i.1 ≤ n then f ⟨i.1, by omega⟩ else g ⟨i.1 - (n + 1), by omega⟩) = _
  split_ifs <;> first | rfl | omega

/-- Evaluation of `concatFinEmb` at an embedded index from the left block. -/
lemma concatFinEmb_left {A : Type*} {n m : ℕ} (f : Fin (n + 1) ↪ A)
    (g : Fin (m + 1) ↪ A) (hdisj : ∀ a b, f a ≠ g b) (a : Fin (n + 1))
    (ha : a.1 < n + 1 + m + 1) : concatFinEmb f g hdisj ⟨a.1, ha⟩ = f a :=
  concatFinEmb_eq_left f g hdisj ⟨a.1, ha⟩ (Nat.le_of_lt_succ a.2)

/-- Evaluation of `concatFinEmb` at a shifted index from the right block. -/
lemma concatFinEmb_right {A : Type*} {n m : ℕ} (f : Fin (n + 1) ↪ A)
    (g : Fin (m + 1) ↪ A) (hdisj : ∀ a b, f a ≠ g b) (b : Fin (m + 1))
    (hb : n + 1 + b.1 < n + 1 + m + 1) : concatFinEmb f g hdisj ⟨n + 1 + b.1, hb⟩ = g b :=
  (concatFinEmb_eq_right f g hdisj ⟨n + 1 + b.1, hb⟩
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))).trans
    (congrArg g (Fin.ext (by simp)))

/-- The range of `concatFinEmb f g hdisj` is the union of `Set.range f` and `Set.range g`. -/
lemma mem_range_concatFinEmb_iff {A : Type*} {n m : ℕ} (f : Fin (n + 1) ↪ A)
    (g : Fin (m + 1) ↪ A) (hdisj : ∀ a b, f a ≠ g b) (x : A) :
    x ∈ Set.range (concatFinEmb f g hdisj) ↔ x ∈ Set.range f ∨ x ∈ Set.range g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; by_cases hi : i.1 ≤ n
    · exact Or.inl ⟨⟨i.1, by omega⟩, (concatFinEmb_eq_left f g hdisj i hi).symm⟩
    · have := i.2; exact Or.inr
        ⟨⟨i.1 - (n + 1), by omega⟩, (concatFinEmb_eq_right f g hdisj i (by omega)).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · have := a.2; exact ⟨⟨a.1, by omega⟩, concatFinEmb_left f g hdisj a (by omega)⟩
    · have := b.2; exact ⟨⟨n + 1 + b.1, by omega⟩, concatFinEmb_right f g hdisj b (by omega)⟩

private lemma concatFinEmb_isPath {A : Type*} {H : SimpleGraph A} {n m : ℕ}
    (f : Fin (n + 1) ↪ A) (g : Fin (m + 1) ↪ A) (hdisj : ∀ a b, f a ≠ g b)
    (hf : ∀ i : Fin n, H.Adj (f i.castSucc) (f i.succ))
    (hmid : H.Adj (f (Fin.last n)) (g 0))
    (hg : ∀ i : Fin m, H.Adj (g i.castSucc) (g i.succ)) :
    ∀ i : Fin (n + 1 + m),
      H.Adj (concatFinEmb f g hdisj i.castSucc) (concatFinEmb f g hdisj i.succ) := fun i ↦ by
  have hi_lt := i.2
  by_cases hi1 : i.1 < n
  · rw [concatFinEmb_eq_left f g hdisj _ (by simp only [Fin.val_castSucc]; omega),
      concatFinEmb_eq_left f g hdisj _ (by simp only [Fin.val_succ]; omega)]
    have h := hf ⟨i.1, hi1⟩
    rwa [show (⟨i.1, hi1⟩ : Fin n).castSucc = ⟨i.castSucc.1, by simp; omega⟩ from Fin.ext rfl,
      show (⟨i.1, hi1⟩ : Fin n).succ = ⟨i.succ.1, by simp; omega⟩ from Fin.ext (by simp)] at h
  · by_cases hi2 : i.1 = n
    · rw [concatFinEmb_eq_left f g hdisj _ (by simp only [Fin.val_castSucc]; omega),
        concatFinEmb_eq_right f g hdisj _ (by simp only [Fin.val_succ]; omega)]
      rw [show (⟨i.castSucc.1, by simp; omega⟩ : Fin (n + 1)) = Fin.last n from
          Fin.ext (by simp [Fin.val_castSucc, hi2]),
        show (⟨i.succ.1 - (n + 1), by simp; omega⟩ : Fin (m + 1)) = 0 from
          Fin.ext (by simp [Fin.val_succ, hi2])]
      exact hmid
    · rw [concatFinEmb_eq_right f g hdisj _ (by simp only [Fin.val_castSucc]; omega),
        concatFinEmb_eq_right f g hdisj _ (by simp only [Fin.val_succ]; omega)]
      have h := hg ⟨i.1 - (n + 1), by omega⟩
      rwa [show (⟨i.1 - (n + 1), by omega⟩ : Fin m).castSucc =
          ⟨i.castSucc.1 - (n + 1), by simp; omega⟩ from Fin.ext rfl,
        show (⟨i.1 - (n + 1), by omega⟩ : Fin m).succ =
          ⟨i.succ.1 - (n + 1), by simp; omega⟩ from Fin.ext (by simp; omega)] at h

/-- The spine target map `f1TargetOf k w oc` is injective on `{x : V | x ≠ w 0}`. -/
lemma f1TargetOf_injOn {V : Type*} {k : ℕ} (w : Fin (k + 1) ↪ V)
    (oc : Digraph {x : V | x ∉ Set.range w})
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) :
    Set.InjOn (f1TargetOf k w oc) {x : V | x ≠ w 0} := by
  intro x₁ hx₁ x₂ hx₂ heq
  by_cases h1 : x₁ ∈ Set.range w <;> by_cases h2 : x₂ ∈ Set.range w
  · obtain ⟨i₁, rfl⟩ := h1; obtain ⟨i₂, rfl⟩ := h2
    have hi1 : 0 < i₁.1 := Nat.pos_of_ne_zero fun h ↦ hx₁ (congrArg w (Fin.ext h))
    have hi2 : 0 < i₂.1 := Nat.pos_of_ne_zero fun h ↦ hx₂ (congrArg w (Fin.ext h))
    rw [f1TargetOf_apply_spine k w oc i₁ hi1, f1TargetOf_apply_spine k w oc i₂ hi2] at heq
    have hval := congrArg Fin.val (w.injective heq); dsimp at hval
    exact congrArg w (Fin.ext (by omega))
  · obtain ⟨i₁, rfl⟩ := h1
    have hi1 : 0 < i₁.1 := Nat.pos_of_ne_zero fun h ↦ hx₁ (congrArg w (Fin.ext h))
    obtain ⟨y₂, hy₂⟩ := Set.ncard_eq_one.mp (hoc_deg ⟨x₂, h2⟩).2
    rw [f1TargetOf_apply_spine k w oc i₁ hi1, f1TargetOf_apply_outside h2 hy₂] at heq
    exact False.elim (y₂.2 ⟨⟨i₁.1 - 1, by omega⟩, heq⟩)
  · obtain ⟨i₂, rfl⟩ := h2
    have hi2 : 0 < i₂.1 := Nat.pos_of_ne_zero fun h ↦ hx₂ (congrArg w (Fin.ext h))
    obtain ⟨y₁, hy₁⟩ := Set.ncard_eq_one.mp (hoc_deg ⟨x₁, h1⟩).2
    rw [f1TargetOf_apply_outside h1 hy₁, f1TargetOf_apply_spine k w oc i₂ hi2] at heq
    exact False.elim (y₁.2 ⟨⟨i₂.1 - 1, by omega⟩, heq.symm⟩)
  · obtain ⟨y₁, hy₁⟩ := Set.ncard_eq_one.mp (hoc_deg ⟨x₁, h1⟩).2
    obtain ⟨y₂, hy₂⟩ := Set.ncard_eq_one.mp (hoc_deg ⟨x₂, h2⟩).2
    rw [f1TargetOf_apply_outside h1 hy₁, f1TargetOf_apply_outside h2 hy₂] at heq
    have hy_eq : y₁ = y₂ := Subtype.ext heq; subst hy_eq
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hoc_deg y₁).1
    have h1m : (⟨x₁, h1⟩ : {x : V | x ∉ Set.range w}) ∈ oc.inNeighborSet y₁ :=
      oc.mem_outNeighborSet_iff.mp (hy₁ ▸ Set.mem_singleton y₁)
    have h2m : (⟨x₂, h2⟩ : {x : V | x ∉ Set.range w}) ∈ oc.inNeighborSet y₁ :=
      oc.mem_outNeighborSet_iff.mp (hy₂ ▸ Set.mem_singleton y₁)
    rw [hu, Set.mem_singleton_iff] at h1m h2m; exact congrArg Subtype.val (h1m.trans h2m.symm)

/-- In a graph `R` with an $\mathcal{F}_1$-spine `w`, every vertex `x ≠ w (Fin.last k)` has degree
at most `3`, with equality if and only if `x ≠ w 0`, `x ≠ w (k - 1)`, and
`R.Adj (w (Fin.last k)) x`. -/
lemma isF1Spine_vertexDegree_le_three_and_eq_three_iff {V : Type*} [Finite V]
    {R : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V}
    (hsp : IsF1Spine R k w) {x : V} (hx_last : x ≠ w (Fin.last k)) :
    vertexDegree R x ≤ 3 ∧ (vertexDegree R x = 3 ↔
      x ≠ w 0 ∧ x ≠ w ⟨k - 1, by have := (isF1Spine_iff.mp hsp).1; omega⟩ ∧
        R.Adj (w (Fin.last k)) x) := by
  classical
  obtain ⟨hk, hdeg0, _, hpath, hedges, hcyc⟩ := isF1Spine_iff.mp hsp
  by_cases hxr : x ∈ Set.range w
  · obtain ⟨a, rfl⟩ := hxr
    have ha_lt : a.1 < k :=
      lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (Fin.val_ne_of_ne fun h ↦ hx_last (congrArg w h))
    by_cases ha0 : a = 0
    · subst ha0; refine ⟨by omega, ⟨fun h ↦ by omega, fun h ↦ False.elim (h.1 rfl)⟩⟩
    · have ha_pos : 0 < a.1 := Fin.pos_iff_ne_zero.mpr ha0
      let ap : Fin (k + 1) := ⟨a.1 - 1, by omega⟩; let an : Fin (k + 1) := ⟨a.1 + 1, by omega⟩
      have hadj_p : R.Adj (w a) (w ap) := (spine_path_adj hpath (by simp [ap]; omega)).symm
      have hadj_n : R.Adj (w a) (w an) := spine_path_adj hpath rfl
      have hsub_all : R.neighborSet (w a) ⊆ {w ap, w an, w (Fin.last k)} := fun y hay ↦ by
        rcases hedges (w a) ⟨a, rfl⟩ y hay with h1 | rfl | ⟨i, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact False.elim (hx_last h1)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · have hi := congrArg Fin.val (w.injective h1); rw [Fin.val_castSucc] at hi
          exact Set.mem_insert_of_mem _
            (Set.mem_insert_iff.mpr (Or.inl (congrArg w (Fin.ext (by simp [an, hi])))))
        · have hi := congrArg Fin.val (w.injective h1); rw [Fin.val_succ] at hi
          exact Set.mem_insert_iff.mpr (Or.inl (congrArg w (Fin.ext (by simp [ap, hi]))))
      have hle3 : vertexDegree R (w a) ≤ 3 := by
        rw [vertexDegree_def]; exact (Set.ncard_le_ncard hsub_all (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
            (by rw [Set.ncard_singleton]))))
      refine ⟨hle3, ⟨fun hdeg3 ↦ ?_, fun ⟨_, hpred, hadj_last⟩ ↦ ?_⟩⟩
      · have hpred : w a ≠ w ⟨k - 1, by omega⟩ := fun hpred ↦ by
          have ha_eq : a.1 = k - 1 := congrArg Fin.val (w.injective hpred)
          have hle2 := vertexDegree_le_two_of_subset_pair (H := R) (x := w a)
            (a := w ap) (b := w (Fin.last k)) fun y hy ↦ by
              rcases hsub_all hy with rfl | rfl | rfl
              · exact Set.mem_insert _ _
              · rw [show an = Fin.last k from Fin.ext (by simp [an, ha_eq]; omega)]
                exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
              · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
          omega
        have hadj_last : R.Adj (w (Fin.last k)) (w a) := by
          by_contra hnot; have hle2 := vertexDegree_le_two_of_subset_pair (H := R) (x := w a)
            (a := w ap) (b := w an) fun y hy ↦ by
              rcases hsub_all hy with rfl | rfl | rfl
              exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _),
                False.elim (hnot hy.symm)]
          omega
        exact ⟨fun h ↦ ha0 (w.injective h), hpred, hadj_last⟩
      · have hne_pred : a.1 ≠ k - 1 := fun h ↦ hpred (congrArg w (Fin.ext h))
        have hne1 : w ap ≠ w an := fun h ↦ by
          have := congrArg Fin.val (w.injective h); simp [ap, an] at this
        have hne2 : w ap ≠ w (Fin.last k) := fun h ↦ by
          have := congrArg Fin.val (w.injective h); simp [ap] at this; omega
        have hne3 : w an ≠ w (Fin.last k) := fun h ↦ by
          have := congrArg Fin.val (w.injective h); simp [an] at this; omega
        have hge3 := Set.ncard_le_ncard (show ({w ap, w an, w (Fin.last k)} : Set V) ⊆
          R.neighborSet (w a) from fun y hy ↦ by
            rcases hy with rfl | rfl | rfl; exacts [hadj_p, hadj_n, hadj_last.symm])
          (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]), Set.ncard_insert_of_notMem
          (by simpa using hne3), Set.ncard_singleton, ← vertexDegree_def] at hge3; omega
  · let A : Set V := {y : V | R.Adj x y ∧ y ∉ Set.range w}
    have hA_card : A.ncard = 2 := by
      have hbij : A ≃ (R.induce {z : V | z ∉ Set.range w}).neighborSet ⟨x, hxr⟩ :=
        { toFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩, invFun := fun y ↦ ⟨y.1.1, y.2, y.1.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_coe_set_eq, ← vertexDegree_def]
      exact isDisjointUnionOfCycles_iff.mp hcyc ⟨x, hxr⟩
    have hsub_all : R.neighborSet x ⊆ insert (w (Fin.last k)) A := fun y hay ↦ by
      by_cases hyr : y ∈ Set.range w
      · rcases hedges y hyr x hay.symm with rfl | h1 | ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
        exacts [Set.mem_insert _ _, False.elim (hxr ⟨Fin.last k, h1.symm⟩),
          False.elim (hxr ⟨i.succ, rfl⟩), False.elim (hxr ⟨i.castSucc, rfl⟩)]
      · exact Set.mem_insert_of_mem _ ⟨hay, hyr⟩
    have hle3 : vertexDegree R x ≤ 3 := by
      rw [vertexDegree_def]; exact (Set.ncard_le_ncard hsub_all (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [hA_card]))
    refine ⟨hle3, ⟨fun hdeg3 ↦ ?_, fun ⟨_, _, hadj_last⟩ ↦ ?_⟩⟩
    · refine ⟨fun h ↦ hxr ⟨0, h.symm⟩, fun h ↦ hxr ⟨⟨k - 1, by omega⟩, h.symm⟩, ?_⟩
      by_contra hnot; have hle2 := Set.ncard_le_ncard (show R.neighborSet x ⊆ A from fun y hy ↦
        (hsub_all hy).elim (fun h ↦ False.elim (hnot (h ▸ hy).symm)) id) (Set.toFinite _)
      rw [hA_card, ← vertexDegree_def] at hle2; omega
    · have hw_not_A : w (Fin.last k) ∉ A := fun h ↦ h.2 ⟨Fin.last k, rfl⟩
      have hsup : insert (w (Fin.last k)) A ⊆ R.neighborSet x := fun y hy ↦
        hy.elim (fun h ↦ h ▸ hadj_last.symm) fun h ↦ h.1
      rw [vertexDegree_def, Set.eq_of_subset_of_subset hsub_all hsup,
        Set.ncard_insert_of_notMem hw_not_A, hA_card]

/-- Any neighbor `x` of the spine endpoint `w (Fin.last k)` other than its predecessor `w (k - 1)`
is distinct from `w (Fin.last k)` and `w 0` and has degree `3`. -/
lemma isF1Spine_adj_last_ne_pred_prop {V : Type*} [Finite V]
    {R : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V}
    (hsp : IsF1Spine R k w) {x : V} (hx_adj : R.Adj (w (Fin.last k)) x)
    (hx_pred : x ≠ w ⟨k - 1, by have := (isF1Spine_iff.mp hsp).1; omega⟩) :
    x ≠ w (Fin.last k) ∧ x ≠ w 0 ∧ vertexDegree R x = 3 := by
  have hx_last : x ≠ w (Fin.last k) := (R.ne_of_adj hx_adj).symm
  have hx0 : x ≠ w 0 := by
    rintro rfl; obtain ⟨hk, hdeg0, _, hpath, _, _⟩ := isF1Spine_iff.mp hsp
    have hval1 : (1 : Fin (k + 1)).1 = 1 :=
      show (1 : ℕ) % (k + 1) = 1 from Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)
    have h1 : R.Adj (w 0) (w 1) := spine_path_adj hpath (by rw [Fin.val_zero, hval1])
    by_cases hne : w 1 = w (Fin.last k)
    · have hval := (congrArg Fin.val (w.injective hne)).trans (Fin.val_last k)
      rw [hval1] at hval; exact hx_pred (congrArg w (Fin.ext (by simp [← hval])))
    · have hle := Set.ncard_le_ncard (show ({w 1, w (Fin.last k)} : Set V) ⊆ R.neighborSet (w 0)
        from by rintro z (rfl | rfl) <;> [exact h1; exact hx_adj.symm]) (Set.toFinite _)
      rw [Set.ncard_pair hne, ← vertexDegree_def, hdeg0] at hle; omega
  exact ⟨hx_last, hx0,
    (isF1Spine_vertexDegree_le_three_and_eq_three_iff hsp hx_last).2.mpr ⟨hx0, hx_pred, hx_adj⟩⟩

/-- When `w₀ (Fin.last k₀)` has neighborhood `{w₀ (k₀ - 1), u₀}`, any edge leaving `Set.range w₀`
must land on `u₀`. -/
lemma adj_range_to_compl_eq_u0 {V : Type*} {H : SimpleGraph V} {k₀ : ℕ}
    {w₀ : Fin (k₀ + 1) ↪ V} (hsp₀ : IsF1Spine H k₀ w₀) {u₀ a b : V}
    (hns : H.neighborSet (w₀ (Fin.last k₀)) =
      {w₀ ⟨k₀ - 1, by have := (isF1Spine_iff.mp hsp₀).1; omega⟩, u₀})
    (ha : a ∈ Set.range w₀) (hb : b ∉ Set.range w₀) (hab : H.Adj a b) : b = u₀ := by
  have hk₀ := (isF1Spine_iff.mp hsp₀).1
  rcases (isF1Spine_iff.mp hsp₀).2.2.2.2.1 a ha b hab with rfl | hlast | ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · have hmem : b ∈ H.neighborSet (w₀ (Fin.last k₀)) := hab
    rw [hns, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem.resolve_left fun h ↦ hb ⟨⟨k₀ - 1, by omega⟩, h.symm⟩
  exacts [False.elim (hb ⟨Fin.last k₀, hlast.symm⟩), False.elim (hb ⟨i.succ, rfl⟩),
    False.elim (hb ⟨i.castSucc, rfl⟩)]

/-- Deleting an edge inside a component `c₁ ≠ c₀` preserves a lower bound of `2` on vertex degrees
in `c₀`. -/
lemma c1_deleteEdge_deg_ge2 {V : Type*} [Finite V] {G R : SimpleGraph V} (hRG : R ≤ G)
    {c₀ c₁ : R.ConnectedComponent} (hc₁_ne : c₁ ≠ c₀) {p₀ v₁ : V} (hp₀ : p₀ ∈ c₁) (hv₁ : v₁ ∈ c₁)
    (z : c₀) (hz2 : 2 ≤ vertexDegree c₀.toSimpleGraph z) :
    2 ≤ vertexDegree (G.deleteEdges {s(p₀, v₁)}) z.1 :=
  hz2.trans (vertexDegree_le_of_inj
    (fun y ↦ ⟨y.1.1, SimpleGraph.deleteEdges_adj.mpr
      ⟨hRG ((c₀.toSimpleGraph_adj z.2 y.1.2).mp y.2), by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        exacts [hc₁_ne (hp₀.symm.trans (h1 ▸ z.2)), hc₁_ne (hv₁.symm.trans (h2 ▸ z.2))]⟩⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

/-- Prepending a broken cycle component `c₁` (opened at edge `{p 0, v₁}`) to an
$\mathcal{F}_1$-spine `t` in `c₀` starting at `s` yields a spanning $\mathcal{F}_1$-subgraph
`G.deleteEdges {s(p 0, v₁)}` and places `G` in $\mathcal{F}_3$. -/
lemma f3_of_prepend_c1_cycle {V : Type*} {G R : SimpleGraph V} {s : V}
    (hconn : G.Connected) (hRG : R ≤ G)
    (hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = s ∨ v = s)
    (c₀ c₁ : R.ConnectedComponent) (hc₀₁ : c₁ ≠ c₀) (hs : s ∈ c₀)
    (hpart : ∀ x : V, x ∈ c₀ ∨ x ∈ c₁) {v₁ : V} (hv₁ : v₁ ∈ c₁) (hGs_v₁ : G.Adj s v₁)
    (hc₁_s : ∀ x : V, x ∈ c₁ → G.Adj s x → x = v₁) {q₁ : ℕ} (hq₁ : 2 ≤ q₁)
    (p : Fin (q₁ + 1) ≃ c₁) (hp_last : p (Fin.last q₁) = ⟨v₁, hv₁⟩)
    (hp_adj : ∀ a b : Fin (q₁ + 1), c₁.toSimpleGraph.Adj (p a) (p b) ↔
      b.1 = (a.1 + 1) % (q₁ + 1) ∨ a.1 = (b.1 + 1) % (q₁ + 1))
    {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (t : Fin (k₂ + 1) ↪ c₀) (ht0 : t 0 = ⟨s, hs⟩)
    (ht_path : ∀ i : Fin k₂, c₀.toSimpleGraph.Adj (t i.castSucc) (t i.succ))
    (ht_deg_last : 2 ≤ vertexDegree (G.deleteEdges {s((p 0).1, v₁)}) (t (Fin.last k₂)).1)
    (ht_edges : ∀ u ∈ Set.range t, ∀ v : c₀, c₀.toSimpleGraph.Adj u v →
      u = t (Fin.last k₂) ∨ v = t (Fin.last k₂) ∨
      ∃ i : Fin k₂, (u = t i.castSucc ∧ v = t i.succ) ∨ (u = t i.succ ∧ v = t i.castSucc))
    (hs_c₀_extra : ∀ v : c₀, G.Adj s v.1 → ¬ R.Adj s v.1 → v = t (Fin.last k₂))
    (ht_cyc : IsDisjointUnionOfCycles (c₀.toSimpleGraph.induce {z : c₀ | z ∉ Set.range t})) :
    InFamilyF3 G := by
  have : Nonempty V := hconn.nonempty
  let p₀ : V := (p 0).1; have hp₀_c₁ : p₀ ∈ c₁ := (p 0).2
  have hp₀_ne_v₁ : p₀ ≠ v₁ := fun h ↦ by
    have h1 := p.injective (Subtype.ext (h.trans (congrArg Subtype.val hp_last).symm))
    have := congrArg Fin.val h1; simp at this; omega
  have hc₁_ne_c₀ : ∀ {a b : V}, a ∈ c₁ → b ∈ c₀ → a ≠ b :=
    fun ha hb h ↦ hc₀₁ (ha.symm.trans (h ▸ hb))
  let pEmb : Fin (q₁ + 1) ↪ V := ⟨fun a ↦ (p a).1, fun _ _ h ↦ p.injective (Subtype.ext h)⟩
  let tEmb : Fin (k₂ + 1) ↪ V := ⟨fun b ↦ (t b).1, fun _ _ h ↦ t.injective (Subtype.ext h)⟩
  have hdisj : ∀ a b, pEmb a ≠ tEmb b := fun a b ↦ hc₁_ne_c₀ (p a).2 (t b).2
  let k' : ℕ := q₁ + 1 + k₂; let w' : Fin (k' + 1) ↪ V := concatFinEmb pEmb tEmb hdisj
  have hw'_p : ∀ (a : Fin (q₁ + 1)) (ha : a.1 < k' + 1), w' ⟨a.1, ha⟩ = (p a).1 :=
    concatFinEmb_left pEmb tEmb hdisj
  have hw'_t : ∀ (b : Fin (k₂ + 1)) (hb : q₁ + 1 + b.1 < k' + 1),
      w' ⟨q₁ + 1 + b.1, hb⟩ = (t b).1 := concatFinEmb_right pEmb tEmb hdisj
  have hw'0 : w' 0 = p₀ := hw'_p 0 (by dsimp [k']; omega)
  have hw'last : w' (Fin.last k') = (t (Fin.last k₂)).1 := by
    rw [show Fin.last k' = ⟨q₁ + 1 + (Fin.last k₂).1, by dsimp [k']; omega⟩ from
      Fin.ext (by simp [k']), hw'_t]
  let R' : SimpleGraph V := G.deleteEdges {s(p₀, v₁)}
  have hc₁_to_R' : ∀ a b : Fin (q₁ + 1), a.1 + 1 = b.1 → R'.Adj (p a).1 (p b).1 := fun a b hab ↦ by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hRG ((c₁.toSimpleGraph_adj (p a).2 (p b).2).mp
      ((hp_adj a b).mpr (Or.inl (by rw [← hab, Nat.mod_eq_of_lt (by omega)])))), ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := p.injective (Subtype.ext h1)
      have := p.injective (Subtype.ext (h2.trans (congrArg Subtype.val hp_last).symm))
      subst_vars; simp at hab; omega
    · have := p.injective (Subtype.ext (h1.trans (congrArg Subtype.val hp_last).symm))
      have := p.injective (Subtype.ext h2); subst_vars; simp at hab
  have hc₀_to_R' : ∀ u v : c₀, c₀.toSimpleGraph.Adj u v → R'.Adj u.1 v.1 := fun u v huv ↦ by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hRG ((c₀.toSimpleGraph_adj u.2 v.2).mp huv), ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    exacts [hc₁_ne_c₀ hp₀_c₁ u.2 h1.symm, hc₁_ne_c₀ hv₁ u.2 h2.symm]
  have hmid : R'.Adj (pEmb (Fin.last q₁)) (tEmb 0) := by
    change R'.Adj (p (Fin.last q₁)).1 (t 0).1; rw [hp_last, ht0]
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hGs_v₁.symm, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩)
    exacts [hp₀_ne_v₁ h.symm, hc₁_ne_c₀ hp₀_c₁ hs h.symm]
  have hw'_path : ∀ i : Fin k', R'.Adj (w' i.castSucc) (w' i.succ) :=
    concatFinEmb_isPath pEmb tEmb hdisj (fun i ↦ hc₁_to_R' i.castSucc i.succ rfl) hmid
      fun i ↦ hc₀_to_R' _ _ (ht_path i)
  have hR'_reach_w' : ∀ i : Fin (k' + 1), R'.Reachable (w' 0) (w' i) := fun i ↦ by
    suffices h : ∀ (m : ℕ) (hm : m ≤ k'), R'.Reachable (w' 0) (w' ⟨m, Nat.lt_succ_of_le hm⟩) from
      h i.1 (Nat.le_of_lt_succ i.2)
    intro m; induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih => intro hm; exact (ih (by omega)).trans (hw'_path ⟨m, by omega⟩).reachable
  have hR'_conn : R'.Connected := Connected.mk fun x y ↦ by
    suffices h0 : ∀ z : V, R'.Reachable (w' 0) z from (h0 x).symm.trans (h0 y)
    intro z; rcases hpart z with hz | hz
    · have hwalk : ∀ {a b : c₀}, c₀.toSimpleGraph.Reachable a b → R'.Reachable a.1 b.1 := by
        intro a b ⟨q⟩; induction q with
        | nil => exact Reachable.refl _
        | @cons a b _ hab _ ih => exact (hc₀_to_R' a b hab).reachable.trans ih
      refine (hR'_reach_w' ⟨q₁ + 1 + (0 : Fin (k₂ + 1)).1, by dsimp [k']; omega⟩).trans ?_
      rw [hw'_t, ht0]; exact hwalk (c₀.connected_toSimpleGraph ⟨s, hs⟩ ⟨z, hz⟩)
    · obtain ⟨a, ha⟩ := p.surjective ⟨z, hz⟩
      rw [show z = w' ⟨a.1, by have := a.2; dsimp [k']; omega⟩ by
        rw [hw'_p]; exact (congrArg Subtype.val ha).symm]; exact hR'_reach_w' _
  have hdeg0 : vertexDegree R' (w' 0) = 1 := by
    rw [hw'0]; let p₁ : V := (p ⟨1, by omega⟩).1
    have hns : R'.neighborSet p₀ = {p₁} := by
      ext z; rw [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun ⟨hGz, hne_del⟩ ↦ ?_, fun hzp ↦ ?_⟩
      · rw [Sym2.eq_iff] at hne_del
        have hne_v₁ : z ≠ v₁ := fun hzv ↦ hne_del (Or.inl ⟨rfl, hzv⟩)
        have hzs : z ≠ s := fun hzs ↦ hp₀_ne_v₁ (hc₁_s p₀ hp₀_c₁ (hzs ▸ hGz.symm))
        have hRp₀_z : R.Adj p₀ z := by
          by_contra hnot; exact (hdiff p₀ z hGz hnot).elim (fun h1 ↦ hc₁_ne_c₀ hp₀_c₁ hs h1) hzs
        have hzc₁ : z ∈ c₁ := (ConnectedComponent.sound hRp₀_z.reachable).symm.trans hp₀_c₁
        obtain ⟨b, hb⟩ := p.surjective ⟨z, hzc₁⟩
        rcases (hp_adj 0 b).mp (hb ▸ (c₁.toSimpleGraph_adj hp₀_c₁ hzc₁).mpr hRp₀_z) with
          hb1 | h0b
        · rw [show b = ⟨1, by omega⟩ from Fin.ext (by
            simpa [Nat.mod_eq_of_lt (by omega : 1 < q₁ + 1)] using hb1)] at hb
          exact (congrArg Subtype.val hb).symm
        · have hbq : b = Fin.last q₁ := Fin.ext (by
            by_contra hne_q; have hb2 := b.2; simp only [Fin.val_last] at hne_q
            have hlt : b.1 + 1 < q₁ + 1 := by omega
            rw [Nat.mod_eq_of_lt hlt] at h0b; simp at h0b)
          rw [hbq, hp_last] at hb; exact False.elim (hne_v₁ (congrArg Subtype.val hb).symm)
      · subst hzp; have h01 := hw'_path ⟨0, by dsimp [k']; omega⟩
        rw [show (⟨0, by dsimp [k']; omega⟩ : Fin k').castSucc = 0 from Fin.ext rfl,
          show (⟨0, by dsimp [k']; omega⟩ : Fin k').succ = ⟨1, by dsimp [k']; omega⟩ from
            Fin.ext rfl, hw'0, hw'_p ⟨1, by omega⟩ _] at h01
        exact SimpleGraph.deleteEdges_adj.mp h01
    rw [vertexDegree_def, hns, Set.ncard_singleton]
  have hedges' : ∀ u ∈ Set.range w', ∀ v : V, R'.Adj u v →
      u = w' (Fin.last k') ∨ v = w' (Fin.last k') ∨ ∃ i : Fin k',
        (u = w' i.castSucc ∧ v = w' i.succ) ∨ (u = w' i.succ ∧ v = w' i.castSucc) := by
    rintro _ ⟨a, rfl⟩ v huv; obtain ⟨hGuv, hne_del⟩ := SimpleGraph.deleteEdges_adj.mp huv
    have ha_lt := a.2; dsimp [k'] at ha_lt
    by_cases ha : a.1 ≤ q₁
    · let a' : Fin (q₁ + 1) := ⟨a.1, by omega⟩
      have haw' : w' a = (p a').1 := concatFinEmb_eq_left pEmb tEmb hdisj a ha
      rw [haw'] at hGuv hne_del
      by_cases hvs : v = s
      · subst hvs
        have hap := p.injective (Subtype.ext ((hc₁_s (p a').1 (p a').2 hGuv.symm).trans
          (congrArg Subtype.val hp_last).symm))
        have haval : a.1 = q₁ := (congrArg Fin.val hap).trans (Fin.val_last q₁)
        exact f1Edges_of_adj_index w' _ rfl
          ((hw'_t 0 (by dsimp [k']; omega)).trans (congrArg Subtype.val ht0))
          (Or.inl (by simp [haval]))
      · have hRuv : R.Adj (p a').1 v := by
          by_contra hnot
          exact (hdiff (p a').1 v hGuv hnot).elim (fun h1 ↦ hc₁_ne_c₀ (p a').2 hs h1) hvs
        have hvc₁ : v ∈ c₁ := (ConnectedComponent.sound hRuv.reachable).symm.trans (p a').2
        obtain ⟨b, hb⟩ := p.surjective ⟨v, hvc₁⟩
        have hb_lt : b.1 < k' + 1 := by have := b.2; dsimp [k']; omega
        have hdel : ((c₁.toSimpleGraph).deleteEdges {s(p 0, p (Fin.last q₁))}).Adj (p a') (p b) :=
          SimpleGraph.deleteEdges_adj.mpr
            ⟨hb ▸ (c₁.toSimpleGraph_adj (p a').2 hvc₁).mpr hRuv, by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hne_del ⊢; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hne_del (Or.inl ⟨congrArg Subtype.val h1,
                  (congrArg Subtype.val hb).symm.trans
                    ((congrArg Subtype.val h2).trans (congrArg Subtype.val hp_last))⟩)
              · exact hne_del (Or.inr
                  ⟨(congrArg Subtype.val h1).trans (congrArg Subtype.val hp_last),
                    (congrArg Subtype.val hb).symm.trans (congrArg Subtype.val h2)⟩)⟩
        exact f1Edges_of_adj_index w' _ rfl ((hw'_p b hb_lt).trans (congrArg Subtype.val hb))
          ((deleteEdges_cycle_adj_iff hq₁ p hp_adj a' b).mp hdel)
    · let a' : Fin (k₂ + 1) := ⟨a.1 - (q₁ + 1), by omega⟩
      have haw' : w' a = (t a').1 := concatFinEmb_eq_right pEmb tEmb hdisj a (by omega)
      rw [haw'] at hGuv; rcases hpart v with hvc₀ | hvc₁
      · by_cases hRuv : R.Adj (t a').1 v
        · rcases ht_edges (t a') ⟨a', rfl⟩ ⟨v, hvc₀⟩
              ((c₀.toSimpleGraph_adj (t a').2 hvc₀).mpr hRuv) with
            h1 | h2 | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inl (haw'.trans (hw'last ▸ congrArg Subtype.val h1))
          · exact Or.inr (Or.inl (hw'last ▸ congrArg Subtype.val h2))
          · have ha_eq : a.1 = q₁ + 1 + j.1 := by
              have := congrArg Fin.val (t.injective h1); dsimp [a'] at this; omega
            have hj_lt : q₁ + 1 + j.succ.1 < k' + 1 := by have := j.succ.2; dsimp [k']; omega
            exact f1Edges_of_adj_index w' _ rfl
              ((hw'_t j.succ hj_lt).trans (congrArg Subtype.val h2.symm))
              (Or.inl (by simp [ha_eq]; omega))
          · have ha_eq : a.1 = q₁ + 1 + j.1 + 1 := by
              have := congrArg Fin.val (t.injective h1); dsimp [a'] at this; omega
            have hj_lt : q₁ + 1 + j.castSucc.1 < k' + 1 := by
              have := j.castSucc.2; dsimp [k']; omega
            exact f1Edges_of_adj_index w' _ rfl
              ((hw'_t j.castSucc hj_lt).trans (congrArg Subtype.val h2.symm))
              (Or.inr (by simp [ha_eq]))
        · rcases hdiff (t a').1 v hGuv hRuv with h1 | h2
          · exact Or.inr (Or.inl (hw'last ▸ congrArg Subtype.val
              (hs_c₀_extra ⟨v, hvc₀⟩ (h1 ▸ hGuv) (h1 ▸ hRuv))))
          · exact Or.inl (haw'.trans (hw'last ▸ congrArg Subtype.val
              (hs_c₀_extra (t a') (h2 ▸ hGuv.symm) (fun h ↦ hRuv (h2 ▸ h.symm)))))
      · have hnotR : ¬ R.Adj (t a').1 v := fun h ↦
          hc₁_ne_c₀ hvc₁ ((ConnectedComponent.sound h.reachable).symm.trans (t a').2) rfl
        rcases hdiff (t a').1 v hGuv hnotR with h1 | h2
        · have ha_eq : a.1 = q₁ + 1 := by
            have := congrArg Fin.val (t.injective ((Subtype.ext h1).trans ht0.symm))
            dsimp [a'] at this; omega
          exact f1Edges_of_adj_index w' _ rfl
            ((hw'_p (Fin.last q₁) (by dsimp [k']; omega)).trans
              (congrArg Subtype.val hp_last) |>.trans (hc₁_s v hvc₁ (h1 ▸ hGuv)).symm)
            (Or.inr (by simp [ha_eq]))
        · exact False.elim (hc₁_ne_c₀ hvc₁ hs h2)
  have hcyc' : IsDisjointUnionOfCycles (R'.induce {x : V | x ∉ Set.range w'}) := by
    let e : (c₀.toSimpleGraph.induce {z : c₀ | z ∉ Set.range t}) ≃g
        (R'.induce {x : V | x ∉ Set.range w'}) :=
      { toFun := fun z ↦ ⟨z.1.1, by
          change z.1.1 ∉ Set.range (concatFinEmb pEmb tEmb hdisj)
          rw [mem_range_concatFinEmb_iff]; rintro (⟨a, ha⟩ | ⟨b, hb⟩)
          exacts [hc₁_ne_c₀ (p a).2 z.1.2 ha, z.2 ⟨b, Subtype.ext hb⟩]⟩
        invFun := fun x ↦
          have hx₀ : x.1 ∈ c₀ := (hpart x.1).resolve_right fun hxc₁ ↦ by
            obtain ⟨a, ha⟩ := p.surjective ⟨x.1, hxc₁⟩
            exact x.2 ((mem_range_concatFinEmb_iff pEmb tEmb hdisj x.1).mpr
              (Or.inl ⟨a, congrArg Subtype.val ha⟩))
          ⟨⟨x.1, hx₀⟩, fun ⟨j, hj⟩ ↦ x.2 ((mem_range_concatFinEmb_iff pEmb tEmb hdisj x.1).mpr
            (Or.inr ⟨j, congrArg Subtype.val hj⟩))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          change R'.Adj a.1.1 b.1.1 ↔ c₀.toSimpleGraph.Adj a.1 b.1
          refine ⟨fun hab ↦ ?_, fun hab ↦ hc₀_to_R' a.1 b.1 hab⟩
          have has : a.1.1 ≠ s :=
            fun h ↦ a.2 ⟨0, Subtype.ext ((congrArg Subtype.val ht0).trans h.symm)⟩
          have hbs : b.1.1 ≠ s :=
            fun h ↦ b.2 ⟨0, Subtype.ext ((congrArg Subtype.val ht0).trans h.symm)⟩
          exact (c₀.toSimpleGraph_adj a.1.2 b.1.2).mpr (by
            by_contra hnot
            exact (hdiff a.1.1 b.1.1 (SimpleGraph.deleteEdges_adj.mp hab).1 hnot).elim has hbs) }
    exact isDisjointUnionOfCycles_of_iso e ht_cyc
  have hsp' : IsF1Spine R' k' w' := isF1Spine_iff.mpr
    ⟨by dsimp [k']; omega, hdeg0, hw'last ▸ ht_deg_last, hw'_path, hedges', hcyc'⟩
  have hdiff' : ∀ u v : V, G.Adj u v → ¬ R'.Adj u v → u = w' 0 ∨ v = w' 0 := fun u v huv hnot ↦ by
    rw [SimpleGraph.deleteEdges_adj, not_and, not_not, Set.mem_singleton_iff, Sym2.eq_iff] at hnot
    exact (hnot huv).elim (fun ⟨rfl, _⟩ ↦ Or.inl hw'0.symm) (fun ⟨_, rfl⟩ ↦ Or.inr hw'0.symm)
  have hadded : {v : V | ¬ R'.Adj (w' 0) v ∧ G.Adj (w' 0) v} = {v₁} := by
    ext v; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hw'0, SimpleGraph.deleteEdges_adj,
      not_and, not_not, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun ⟨hnot, hGv⟩ ↦ (hnot hGv).elim (fun ⟨_, rfl⟩ ↦ rfl) fun ⟨h1, _⟩ ↦
      False.elim (hp₀_ne_v₁ h1), fun hveq ↦ ?_⟩
    rw [hveq]; refine ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, ?_⟩
    have h := hRG ((c₁.toSimpleGraph_adj (p 0).2 (p (Fin.last q₁)).2).mp
      ((hp_adj 0 (Fin.last q₁)).mpr (Or.inr (by simp))))
    rwa [hp_last] at h
  refine inFamilyF3_iff.mpr ⟨hconn, R', k', w', inFamilyF1_iff.mpr ⟨hR'_conn, k', w', hsp'⟩,
    hsp', G.deleteEdges_le _, hdiff', Or.inl ?_⟩
  rw [hadded, Set.ncard_singleton]

end Papers.arxiv_2411_04560

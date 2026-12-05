module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11721.Basic
public import Papers.arxiv_2403_11721.Circulants
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Compiled-Source Discrepancy Disproofs for `arXiv:2403.11721v1`

This module constructs compiling counterexamples on genuine `SimpleGraph` carriers for the seven
compiled-source discrepancies in `arXiv:2403.11721v1` (`main.tex` and Figures `fig1.eps`,
`figd.eps`):

1. `main.tex:181` (`erratum_C9_145_not_six_regular` .. `erratum_C17_145_iso`): `C_n(1, 4, 5)` has
   degree `4` at `n = 9`, degree `5` at `n = 10`, and isomorphism/chromatic-number collapses at
   `n = 11, 13, 14, 17`.
2. `main.tex:226-238`, `fig1.eps` (`erratum_fig1_C6_C11_not_packing`): edge `v_2 v_{15}` collides
   between the red and raw `fig1.eps` blue factors of `C_6 ∪ C_{11}`.
3. `main.tex:295` (`erratum_L295_black_not_two_regular`, `erratum_L295_black_iso_empty`,
   `erratum_L295_black_gen_iso_empty`): `v_3 (a_i) v_9` leaves `v_4` of degree `1`.
4. `main.tex:313` (`erratum_L313_not_three_degenerate`, `erratum_L313_ordering_fails_t2`):
   `H - a_1` is not `3`-degenerate for `t = 3`, and the stated ordering fails at `t = 2`.
5. `main.tex:356`, `figd.eps` (`erratum_L356_blue_not_two_regular`, `erratum_L356_blue_iso_empty`):
   mismatched blue attachments leave degrees `1` at `v_3, v_9` and `3` at `v_{11}, v_5`.
6. `main.tex:373` (`erratum_L373_red_edge_absent`, `erratum_L373_red_iso_twoFactor`): edge
   `v_9 v_{17}` is absent from the repaired red factor of `2C_3 ∪ C_{11+4t}` for all `t ≥ 1`.
7. `main.tex:205-212`, Table 2 (`erratum_L205_no_packing_split`): the four `k = 3` 2-factors
   `C_3 ∪ 2C_5`, `C_3 ∪ C_5 ∪ C_6`, `C_3 ∪ 2C_6`, and `C_4 ∪ 2C_6` are omitted from the twelve
   listed exceptions and Table 2, and admit no bipartition into two three-packable sub-2-factors.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset

section SharedHelpers

private lemma isRegularOfDegree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {d : ℕ} (e : G ≃g H)
    (hG : G.IsRegularOfDegree d) : H.IsRegularOfDegree d := fun w ↦ by
  rw [← e.apply_symm_apply w, e.degree_eq]
  exact hG (e.symm w)

private lemma mod_succ_ne {m : ℕ} (hm : 2 ≤ m) {x y : Fin m} (h : (x.val + 1) % m = y.val) :
    x ≠ y := by
  rintro rfl
  rcases Nat.lt_or_eq_of_le (show x.val + 1 ≤ m from x.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [heq, Nat.mod_self] at h; omega

private lemma cycleGraph_adj_iff_mod {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    (SimpleGraph.cycleGraph m).Adj a b ↔
      ((a.val + 1) % m = b.val ∨ (b.val + 1) % m = a.val) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hlt : ∀ x y : Fin (k + 3), (y - x).val = 1 ↔ (x.val + 1) % (k + 3) = y.val := by
    intro x y
    have ho : (1 : Fin (k + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k + 3)
    have h1 : (y - x).val = 1 ↔ y = x + 1 :=
      ⟨fun h ↦ (eq_add_of_sub_eq (Fin.ext (h.trans ho.symm))).trans (add_comm _ _),
       fun h ↦ by subst h; simp⟩
    rw [h1, Fin.ext_iff, Fin.val_add, ho, eq_comm]
  rw [hlt a b, hlt b a, or_comm]

private lemma cycleGraph_adj_iff_succ_mod {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    (SimpleGraph.cycleGraph m).Adj a b ↔
      a ≠ b ∧ (⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = b ∨
        ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = a) := by
  rw [cycleGraph_adj_iff_mod hm a b]
  refine ⟨fun h ↦ ⟨h.elim (mod_succ_ne (by omega)) fun h' ↦ (mod_succ_ne (by omega) h').symm,
      h.imp Fin.ext Fin.ext⟩,
    fun ⟨_, h⟩ ↦ h.imp (congrArg Fin.val) (congrArg Fin.val)⟩

private def hasUndirPair {V : Type*} [DecidableEq V] (es : List (V × V)) (u v : V) :
    Bool :=
  es.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma hasUndirPair_symm {V : Type*} [DecidableEq V] (es : List (V × V)) (u v : V) :
    hasUndirPair es u v = hasUndirPair es v u := by
  simp [hasUndirPair, Bool.or_comm]

private lemma hasUndirPair_iff {V : Type*} [DecidableEq V] (es : List (V × V)) (u v : V) :
    hasUndirPair es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [hasUndirPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by rintro ⟨⟨_, _⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [h],
    fun h ↦ h.elim (fun h' ↦ ⟨(u, v), h', Or.inl ⟨rfl, rfl⟩⟩)
      (fun h' ↦ ⟨(v, u), h', Or.inr ⟨rfl, rfl⟩⟩)⟩

private def edgeListGraph {V : Type*} [DecidableEq V] (es : List (V × V)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ hasUndirPair es u v = true
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [hasUndirPair_symm]; exact h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma edgeListGraph_adj {V : Type*} [DecidableEq V] {es : List (V × V)} {u v : V} :
    (edgeListGraph es).Adj u v ↔ u ≠ v ∧ hasUndirPair es u v = true := Iff.rfl

private def cycleStepBool {V : Type*} [DecidableEq V] (L : List V) (u v : V) : Bool :=
  (List.finRange L.length).any fun i ↦
    let j : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩
    (L[i] == u && L[j] == v) || (L[i] == v && L[j] == u)

private lemma cycleStepBool_symm {V : Type*} [DecidableEq V] (L : List V) (u v : V) :
    cycleStepBool L u v = cycleStepBool L v u := by
  simp only [cycleStepBool, Bool.or_comm]

private lemma cycleStepBool_iff {V : Type*} [DecidableEq V] (L : List V) (u v : V) :
    cycleStepBool L u v = true ↔ ∃ i : Fin L.length,
      let j : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩
      (L[i] = u ∧ L[j] = v) ∨ (L[i] = v ∧ L[j] = u) := by
  simp [cycleStepBool]

private def cyclesGraph {V : Type*} [DecidableEq V] (cs : List (List V)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ cs.any (fun L ↦ cycleStepBool L u v) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    simp only [List.any_eq_true] at h ⊢
    obtain ⟨L, hL, hc⟩ := h
    exact ⟨L, hL, by rwa [cycleStepBool_symm]⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma cyclesGraph_adj {V : Type*} [DecidableEq V] {cs : List (List V)} {u v : V} :
    (cyclesGraph cs).Adj u v ↔ u ≠ v ∧ cs.any (fun L ↦ cycleStepBool L u v) = true := Iff.rfl

private lemma cycleStepBool_iff_cycleGraph {V : Type*} [DecidableEq V] {L : List V}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) (i j : Fin L.length) :
    (L[i] ≠ L[j] ∧ cycleStepBool L L[i] L[j] = true) ↔
      (SimpleGraph.cycleGraph L.length).Adj i j := by
  rw [cycleGraph_adj_iff_mod hlen i j]
  simp only [cycleStepBool, List.any_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, true_and, ne_eq]
  constructor
  · rintro ⟨_, p, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
    · exact Or.inl (by
        rw [Fin.ext (hnd.getElem_inj_iff.mp hp1.symm), hnd.getElem_inj_iff.mp hp2.symm])
    · exact Or.inr (by
        rw [Fin.ext (hnd.getElem_inj_iff.mp hp1.symm), hnd.getElem_inj_iff.mp hp2.symm])
  · rintro (h1 | h1)
    · have hj : (⟨(i.val + 1) % L.length, Nat.mod_lt _ i.pos⟩ : Fin L.length) = j := Fin.ext h1
      exact ⟨fun hL ↦ mod_succ_ne (by omega) h1 (Fin.ext (hnd.getElem_inj_iff.mp hL)),
        ⟨i, Or.inl ⟨rfl, congrArg (L[·]) hj⟩⟩⟩
    · have hi : (⟨(j.val + 1) % L.length, Nat.mod_lt _ j.pos⟩ : Fin L.length) = i := Fin.ext h1
      exact ⟨fun hL ↦ (mod_succ_ne (by omega) h1).symm (Fin.ext (hnd.getElem_inj_iff.mp hL)),
        ⟨j, Or.inr ⟨rfl, congrArg (L[·]) hi⟩⟩⟩

private lemma cycleStepBool_mem {V : Type*} [DecidableEq V] {L : List V} {u v : V}
    (h : cycleStepBool L u v = true) : u ∈ L ∧ v ∈ L := by
  simp only [cycleStepBool, List.any_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, true_and] at h
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩

private noncomputable def isoTwoFactorPairOfLists {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (c₁ c₂ : List V)
    (hc1 : c₁.length = a) (hc2 : c₂.length = b) (hnd : (c₁ ++ c₂).Nodup)
    (hcard : a + b = Fintype.card V) :
    twoFactor [a, b] ≃g cyclesGraph [c₁, c₂] := by
  subst hc1 hc2
  obtain ⟨hc1nd, hc2nd, hdisj⟩ := List.nodup_append.mp hnd
  let f : Fin c₁.length ⊕ Fin c₂.length → V := Sum.elim (fun i ↦ c₁[i]) (fun j ↦ c₂[j])
  have hinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · exact congrArg Sum.inl (Fin.ext (hc1nd.getElem_inj_iff.mp heq))
    · exact absurd heq (hdisj _ (List.getElem_mem _) _ (List.getElem_mem _))
    · exact absurd heq.symm (hdisj _ (List.getElem_mem _) _ (List.getElem_mem _))
    · exact congrArg Sum.inr (Fin.ext (hc2nd.getElem_inj_iff.mp heq))
  have heq_adj : ∀ x y, (SimpleGraph.cycleGraph c₁.length ⊕g SimpleGraph.cycleGraph c₂.length).Adj
      x y ↔ (cyclesGraph [c₁, c₂]).Adj (f x) (f y) := by
    rintro (i₁ | j₁) (i₂ | j₂)
    · dsimp only [f, Sum.elim_inl]
      rw [sum_adj_inl, ← cycleStepBool_iff_cycleGraph hc1nd ha i₁ i₂, cyclesGraph_adj,
        List.any_cons, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      exact and_congr_right fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id fun h2 ↦
        absurd rfl (hdisj _ (List.getElem_mem i₁.isLt) _ (cycleStepBool_mem h2).1)⟩
    · simp only [sum_adj, f, Sum.elim_inl, Sum.elim_inr, cyclesGraph_adj, List.any_cons,
        List.any_nil, Bool.or_false, Bool.or_eq_true, false_iff]
      rintro ⟨_, h1 | h2⟩
      · exact hdisj _ (cycleStepBool_mem h1).2 _ (List.getElem_mem j₂.isLt) rfl
      · exact hdisj _ (List.getElem_mem i₁.isLt) _ (cycleStepBool_mem h2).1 rfl
    · simp only [sum_adj, f, Sum.elim_inl, Sum.elim_inr, cyclesGraph_adj, List.any_cons,
        List.any_nil, Bool.or_false, Bool.or_eq_true, false_iff]
      rintro ⟨_, h1 | h2⟩
      · exact hdisj _ (cycleStepBool_mem h1).1 _ (List.getElem_mem j₁.isLt) rfl
      · exact hdisj _ (List.getElem_mem i₂.isLt) _ (cycleStepBool_mem h2).2 rfl
    · dsimp only [f, Sum.elim_inr]
      rw [sum_adj_inr, ← cycleStepBool_iff_cycleGraph hc2nd hb j₁ j₂, cyclesGraph_adj,
        List.any_cons, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      exact and_congr_right fun _ ↦ ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦
        absurd rfl (hdisj _ (cycleStepBool_mem h1).1 _ (List.getElem_mem j₁.isLt))) id⟩
  exact (twoFactorPairIso c₁.length c₂.length).trans
    { toEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard]⟩)
      map_rel_iff' {x y} := (heq_adj x y).symm }

end SharedHelpers

section Erratum1Circulants

private lemma circulantZMod_mul_iso {n : ℕ} (S₁ S₂ : Finset ℕ) (c d : ZMod n)
    (hcd : c * d = 1)
    (hjump : ∀ x : ZMod n,
      ((∃ g ∈ S₂, (g : ZMod n) = c * x) ∨ (∃ g ∈ S₂, (g : ZMod n) = -(c * x))) ↔
      ((∃ g ∈ S₁, (g : ZMod n) = x) ∨ (∃ g ∈ S₁, (g : ZMod n) = -x))) :
    Nonempty (circulantZMod n S₁ ≃g circulantZMod n S₂) := by
  have hdc : d * c = 1 := by rw [mul_comm]; exact hcd
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun x ↦ c * x, invFun := fun y ↦ d * y
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, hdc, one_mul]
      right_inv := fun y ↦ by dsimp only; rw [← mul_assoc, hcd, one_mul] }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  change (circulantZMod n S₂).Adj (c * u) (c * v) ↔ (circulantZMod n S₁).Adj u v
  rw [circulantZMod_adj, circulantZMod_adj,
    show (c * u ≠ c * v) ↔ u ≠ v from e.injective.eq_iff.ne]
  refine and_congr_right fun _ ↦ ?_
  have h1 := hjump (u - v)
  rw [mul_sub, show -(c * u - c * v) = c * v - c * u by ring] at h1
  rwa [show -((u - v : ZMod n)) = v - u by ring] at h1

private lemma card_indep_mul_four_le_oneTwoThree {n : ℕ} (hn : 4 ≤ n) (I : Finset (ZMod n))
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ (circulantZMod n {1, 2, 3}).Adj u v) : I.card * 4 ≤ n := by
  have : NeZero n := ⟨by omega⟩
  let f : ZMod n × Fin 4 → ZMod n := fun p ↦ p.1 + (p.2.val : ZMod n)
  have hle := Finset.card_le_card_of_injOn (s := I ×ˢ (Finset.univ : Finset (Fin 4))) f
    (fun _ _ ↦ Finset.mem_univ _) (by
      rintro ⟨u, a⟩ hua ⟨v, b⟩ hvb heq
      have hu : u ∈ I := (Finset.mem_product.mp hua).1
      have hv : v ∈ I := (Finset.mem_product.mp hvb).1
      dsimp only [f] at heq
      have hfin_eq : ∀ {j₁ j₂ : Fin 4}, (j₁.val : ZMod n) = (j₂.val : ZMod n) → j₁ = j₂ := by
        intro j₁ j₂ hj
        have hv1 := congrArg ZMod.val hj
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hn),
          Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hn)] at hv1
        exact Fin.ext hv1
      by_cases huv : u = v
      · subst huv; exact Prod.ext rfl (hfin_eq (add_left_cancel heq))
      · exfalso
        rcases lt_trichotomy a.val b.val with hab | hab | hba
        · have hdiff : u - v = ((b.val - a.val : ℕ) : ZMod n) := by
            rw [Nat.cast_sub (le_of_lt hab)]
            calc u - v = (u + (a.val : ZMod n)) - (v + (a.val : ZMod n)) := by ring
              _ = (b.val : ZMod n) - (a.val : ZMod n) := by rw [heq]; ring
          have hmem : b.val - a.val ∈ ({1, 2, 3} : Finset ℕ) := by simp; omega
          exact hI u hu v hv
            (circulantZMod_adj.mpr ⟨huv, Or.inl ⟨b.val - a.val, hmem, hdiff.symm⟩⟩)
        · exact huv (add_right_cancel (by rw [Fin.ext hab] at heq; exact heq))
        · have hdiff : v - u = ((a.val - b.val : ℕ) : ZMod n) := by
            rw [Nat.cast_sub (le_of_lt hba)]
            calc v - u = (v + (b.val : ZMod n)) - (u + (b.val : ZMod n)) := by ring
              _ = (a.val : ZMod n) - (b.val : ZMod n) := by rw [← heq]; ring
          have hmem : a.val - b.val ∈ ({1, 2, 3} : Finset ℕ) := by simp; omega
          exact hI v hv u hu
            (circulantZMod_adj.mpr ⟨Ne.symm huv, Or.inl ⟨a.val - b.val, hmem, hdiff.symm⟩⟩))
  simpa [Finset.card_product, ZMod.card] using hle

private lemma not_colorable_of_indep_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k b : ℕ}
    (hb : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ b)
    (hlt : k * b < Fintype.card V) : ¬ G.Colorable k := by
  rintro ⟨c⟩
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin k)))
    (f := fun v ↦ c v) (fun _ _ ↦ Finset.mem_univ _)
  have hle : (Finset.univ : Finset V).card ≤ ∑ _ : Fin k, b := by
    rw [hsum]
    refine Finset.sum_le_sum fun r _ ↦ hb _ fun u hu v hv hadj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  simp only [Finset.card_univ, Finset.sum_const, smul_eq_mul, Fintype.card_fin] at hle
  omega

private lemma indep_le_four_C17_134 (I : Finset (ZMod 17))
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ (circulantZMod 17 {1, 3, 4}).Adj u v) : I.card ≤ 4 := by
  by_contra hgt
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let J : Finset (ZMod 17) := I.image (· - x₀)
  have hJcard : 5 ≤ J.card := by
    rw [Finset.card_image_of_injective I sub_left_injective]; omega
  have hJ0 : (0 : ZMod 17) ∈ J := Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
  have hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ (circulantZMod 17 {1, 3, 4}).Adj u v := by
    rintro _ hu _ hv hadj
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    simp only [sub_eq_add_neg] at hadj
    rw [circulantZMod_def, SimpleGraph.circulantGraph_adj_translate, ← circulantZMod_def] at hadj
    exact hI u' hu' v' hv' hadj
  let S₁ : Finset (ZMod 17) := {2, 5, 6}
  let S₂ : Finset (ZMod 17) := {7, 8, 11}
  let S₃ : Finset (ZMod 17) := {9, 10}
  let S₄ : Finset (ZMod 17) := {12, 15}
  let G := circulantZMod 17 {1, 3, 4}
  have hcov : ∀ x : ZMod 17, x = 0 ∨ G.Adj 0 x ∨ x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃ ∨ x ∈ S₄ := by
    decide
  have hle1 : ∀ S ∈ [S₁, S₂, S₃, S₄], (J ∩ S).card ≤ 1 := by
    have hcl : ∀ S ∈ [S₁, S₂, S₃, S₄], ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
      intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> decide
    intro S hS; refine Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦
      hJ u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
        (hcl S hS u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv)
  have hsub : J ⊆ {0} ∪ ((J ∩ S₁) ∪ (J ∩ S₂) ∪ (J ∩ S₃) ∪ (J ∩ S₄)) := fun x hx ↦ by
    rcases hcov x with rfl | hadj | h1 | h2 | h3 | h4
    · simp
    · exact (hJ 0 hJ0 x hx hadj).elim
    · simp [hx, h1]
    · simp [hx, h2]
    · simp [hx, h3]
    · simp [hx, h4]
  have hsum_le : J.card ≤ 1 + (J ∩ S₁).card + (J ∩ S₂).card + (J ∩ S₃).card + (J ∩ S₄).card := by
    have hu := Finset.card_le_card hsub
    have := Finset.card_union_le ({0} : Finset (ZMod 17))
      ((J ∩ S₁) ∪ (J ∩ S₂) ∪ (J ∩ S₃) ∪ (J ∩ S₄))
    have := Finset.card_union_le ((J ∩ S₁) ∪ (J ∩ S₂) ∪ (J ∩ S₃)) (J ∩ S₄)
    have := Finset.card_union_le ((J ∩ S₁) ∪ (J ∩ S₂)) (J ∩ S₃)
    have := Finset.card_union_le (J ∩ S₁) (J ∩ S₂)
    simp only [Finset.card_singleton] at *; omega
  have c1 := hle1 S₁ (by simp); have c2 := hle1 S₂ (by simp)
  have c3 := hle1 S₃ (by simp); have c4 := hle1 S₄ (by simp)
  obtain ⟨y1, hy1⟩ := Finset.card_eq_one.mp (by omega : (J ∩ S₁).card = 1)
  obtain ⟨y2, hy2⟩ := Finset.card_eq_one.mp (by omega : (J ∩ S₂).card = 1)
  obtain ⟨y3, hy3⟩ := Finset.card_eq_one.mp (by omega : (J ∩ S₃).card = 1)
  obtain ⟨y4, hy4⟩ := Finset.card_eq_one.mp (by omega : (J ∩ S₄).card = 1)
  obtain ⟨hy1J, hy1S⟩ := Finset.mem_inter.mp (hy1 ▸ Finset.mem_singleton_self y1)
  obtain ⟨hy2J, hy2S⟩ := Finset.mem_inter.mp (hy2 ▸ Finset.mem_singleton_self y2)
  obtain ⟨hy3J, hy3S⟩ := Finset.mem_inter.mp (hy3 ▸ Finset.mem_singleton_self y3)
  obtain ⟨hy4J, hy4S⟩ := Finset.mem_inter.mp (hy4 ▸ Finset.mem_singleton_self y4)
  have hcross : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ c ∈ S₃, ∀ d ∈ S₄,
      G.Adj a b ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj c d := by decide
  rcases hcross y1 hy1S y2 hy2S y3 hy3S y4 hy4S with h | h | h | h | h | h
  · exact hJ y1 hy1J y2 hy2J h
  · exact hJ y1 hy1J y3 hy3J h
  · exact hJ y1 hy1J y4 hy4J h
  · exact hJ y2 hy2J y3 hy3J h
  · exact hJ y2 hy2J y4 hy4J h
  · exact hJ y3 hy3J y4 hy4J h

public section

/-- `C_9(1, 4, 5)` has degree `4` at `0`. -/
theorem erratum_C9_145_not_six_regular : (circulantZMod 9 {1, 4, 5}).degree 0 = 4 := by decide

/-- `C_9(1, 4, 5)` is `4`-regular and therefore not `6`-regular. -/
theorem erratum_C9_145_isRegularOfDegree_four :
    (circulantZMod 9 {1, 4, 5}).IsRegularOfDegree 4 ∧
      ¬ (circulantZMod 9 {1, 4, 5}).IsRegularOfDegree 6 := by
  have hreg : (circulantZMod 9 {1, 4, 5}).IsRegularOfDegree 4 := fun v ↦ by fin_cases v <;> decide
  exact ⟨hreg, fun h6 ↦ by have := h6 0; have := hreg 0; omega⟩

/-- `C_{10}(1, 4, 5)` has degree `5` at `0`. -/
theorem erratum_C10_145_not_six_regular : (circulantZMod 10 {1, 4, 5}).degree 0 = 5 := by decide

/-- `C_{10}(1, 4, 5)` is `5`-regular and therefore not `6`-regular. -/
theorem erratum_C10_145_isRegularOfDegree_five :
    (circulantZMod 10 {1, 4, 5}).IsRegularOfDegree 5 ∧
      ¬ (circulantZMod 10 {1, 4, 5}).IsRegularOfDegree 6 := by
  have hreg : (circulantZMod 10 {1, 4, 5}).IsRegularOfDegree 5 := fun v ↦ by fin_cases v <;> decide
  exact ⟨hreg, fun h6 ↦ by have := h6 0; have := hreg 0; omega⟩

/-- `C_{11}(1, 4, 5)` is isomorphic to `C_{11}(1, 2, 3)` via `x ↦ 2 * x` on `ZMod 11`, and is
not `5`-colorable. -/
theorem erratum_C11_145_iso_C11_123 :
    Nonempty (circulantZMod 11 {1, 4, 5} ≃g circulantZMod 11 {1, 2, 3}) ∧
      ¬ (circulantZMod 11 {1, 4, 5}).Colorable 5 := by
  have hiso : Nonempty (circulantZMod 11 {1, 4, 5} ≃g circulantZMod 11 {1, 2, 3}) :=
    circulantZMod_mul_iso {1, 4, 5} {1, 2, 3} 2 6 (by decide) (by decide)
  refine ⟨hiso, fun hcol ↦ ?_⟩
  obtain ⟨e⟩ := hiso
  exact not_colorable_of_indep_le (k := 5) (b := 2) (fun I hI ↦ by
    have := card_indep_mul_four_le_oneTwoThree (n := 11) (by omega) I hI; omega)
    (by simp) (hcol.of_hom e.symm.toHom)

/-- The chromatic number of `C_{11}(1, 4, 5)` equals `6`. -/
theorem erratum_C11_145_chromaticNumber :
    (circulantZMod 11 {1, 4, 5}).chromaticNumber = 6 := by
  obtain ⟨⟨e⟩, hnot5⟩ := erratum_C11_145_iso_C11_123
  let col : ZMod 11 → Fin 6 := fun x ↦ if h : x.val < 10 then ⟨x.val % 5, by omega⟩ else 5
  have hcol6 : (circulantZMod 11 {1, 2, 3}).Colorable 6 := ⟨Coloring.mk col (by decide)⟩
  exact (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (n := 5)).mpr
    ⟨hcol6.of_hom e.toHom, hnot5⟩

/-- `C_{13}(1, 4, 5)` is isomorphic to `C_{13}(1, 2, 3)` via `x ↦ 3 * x`, and `C_{13}(1, 4, 5)` is
not `4`-colorable. -/
theorem erratum_C13_145_iso :
    Nonempty (circulantZMod 13 {1, 4, 5} ≃g circulantZMod 13 {1, 2, 3}) ∧
      ¬ (circulantZMod 13 {1, 4, 5}).Colorable 4 := by
  have hiso : Nonempty (circulantZMod 13 {1, 4, 5} ≃g circulantZMod 13 {1, 2, 3}) :=
    circulantZMod_mul_iso {1, 4, 5} {1, 2, 3} 3 9 (by decide) (by decide)
  refine ⟨hiso, fun hcol ↦ ?_⟩
  obtain ⟨e⟩ := hiso
  exact not_colorable_of_indep_le (k := 4) (b := 3) (fun I hI ↦ by
    have := card_indep_mul_four_le_oneTwoThree (n := 13) (by omega) I hI; omega)
    (by simp) (hcol.of_hom e.symm.toHom)

/-- `C_{14}(1, 4, 5)` is isomorphic to `C_{14}(1, 2, 3)` via `x ↦ 3 * x`, and `C_{14}(1, 4, 5)` is
not `4`-colorable. -/
theorem erratum_C14_145_iso :
    Nonempty (circulantZMod 14 {1, 4, 5} ≃g circulantZMod 14 {1, 2, 3}) ∧
      ¬ (circulantZMod 14 {1, 4, 5}).Colorable 4 := by
  have hiso : Nonempty (circulantZMod 14 {1, 4, 5} ≃g circulantZMod 14 {1, 2, 3}) :=
    circulantZMod_mul_iso {1, 4, 5} {1, 2, 3} 3 5 (by decide) (by decide)
  refine ⟨hiso, fun hcol ↦ ?_⟩
  obtain ⟨e⟩ := hiso
  exact not_colorable_of_indep_le (k := 4) (b := 3) (fun I hI ↦ by
    have := card_indep_mul_four_le_oneTwoThree (n := 14) (by omega) I hI; omega)
    (by simp) (hcol.of_hom e.symm.toHom)

/-- `C_{17}(1, 4, 5)` is isomorphic to `C_{17}(1, 3, 4)` via `x ↦ 4 * x`, and `C_{17}(1, 4, 5)` is
not `4`-colorable. -/
theorem erratum_C17_145_iso :
    Nonempty (circulantZMod 17 {1, 4, 5} ≃g circulantZMod 17 {1, 3, 4}) ∧
      ¬ (circulantZMod 17 {1, 4, 5}).Colorable 4 := by
  have hiso : Nonempty (circulantZMod 17 {1, 4, 5} ≃g circulantZMod 17 {1, 3, 4}) :=
    circulantZMod_mul_iso {1, 4, 5} {1, 3, 4} 4 13 (by decide) (by decide)
  refine ⟨hiso, fun hcol ↦ ?_⟩
  obtain ⟨e⟩ := hiso
  exact not_colorable_of_indep_le (k := 4) (b := 4) indep_le_four_C17_134
    (by simp) (hcol.of_hom e.symm.toHom)

end

end Erratum1Circulants

section Erratum2Fig1

private def fig1Cycles : Fin 3 → List (List (Fin 17))
  | 0 => [[11, 16, 15, 14, 13, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]
  | 1 => [[0, 3, 12, 15, 6, 9], [1, 13, 16, 5, 8, 4, 11, 2, 10, 7, 14]]
  | 2 => [[1, 14, 11, 13, 15, 10], [0, 16, 3, 5, 7, 4, 6, 8, 12, 9, 2]]

public section

/-- Three `2`-factors on `Fin 17` (`v_k ↦ k - 1`) corresponding to the colliding `C₆ ∪ C₁₁`
factors. -/
def fig1Raw (i : Fin 3) : SimpleGraph (Fin 17) :=
  cyclesGraph (fig1Cycles i)

/-- Adjacency characterization of `fig1Raw`. -/
@[simp]
lemma fig1Raw_adj (i : Fin 3) (u v : Fin 17) :
    (fig1Raw i).Adj u v ↔
      u ≠ v ∧
        ∃ L ∈ (![[[11, 16, 15, 14, 13, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]],
                 [[0, 3, 12, 15, 6, 9], [1, 13, 16, 5, 8, 4, 11, 2, 10, 7, 14]],
                 [[1, 14, 11, 13, 15, 10], [0, 16, 3, 5, 7, 4, 6, 8, 12, 9, 2]]] :
          Fin 3 → List (List (Fin 17))) i,
          ∃ k : Fin L.length,
            let j : Fin L.length := ⟨(k.val + 1) % L.length, Nat.mod_lt _ k.pos⟩
            (L[k] = u ∧ L[j] = v) ∨ (L[k] = v ∧ L[j] = u) := by
  fin_cases i <;>
    simp [fig1Raw, fig1Cycles, cyclesGraph_adj, cycleStepBool_iff]

/-- Decidable adjacency for `fig1Raw i`. -/
instance instDecidableRelFig1RawAdj (i : Fin 3) : DecidableRel (fig1Raw i).Adj :=
  fun u v ↦ decidable_of_iff _ (fig1Raw_adj i u v).symm

/-- Each factor of `fig1Raw` is isomorphic to `twoFactor [6, 11]`. -/
theorem erratum_fig1_C6_C11_factors_iso (i : Fin 3) :
    Nonempty (twoFactor [6, 11] ≃g fig1Raw i) := by
  fin_cases i
  · exact ⟨isoTwoFactorPairOfLists (a := 6) (b := 11) (by decide) (by decide)
      [11, 16, 15, 14, 13, 12] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
      (by decide) (by decide) (by decide) (by simp)⟩
  · exact ⟨isoTwoFactorPairOfLists (a := 6) (b := 11) (by decide) (by decide)
      [0, 3, 12, 15, 6, 9] [1, 13, 16, 5, 8, 4, 11, 2, 10, 7, 14]
      (by decide) (by decide) (by decide) (by simp)⟩
  · exact ⟨isoTwoFactorPairOfLists (a := 6) (b := 11) (by decide) (by decide)
      [1, 14, 11, 13, 15, 10] [0, 16, 3, 5, 7, 4, 6, 8, 12, 9, 2]
      (by decide) (by decide) (by decide) (by simp)⟩

/-- Edge `(1, 14)` belongs to both `fig1Raw 1` and `fig1Raw 2`. -/
theorem erratum_fig1_C6_C11_edge_collision :
    (fig1Raw 1).Adj 1 14 ∧ (fig1Raw 2).Adj 1 14 := by decide

/-- `fig1Raw` is not a three-packing of `twoFactor [6, 11]`. -/
theorem erratum_fig1_C6_C11_not_packing : ¬ IsThreePacking (twoFactor [6, 11]) fig1Raw := by
  intro hp
  have hdisj : Disjoint (fig1Raw 1) (fig1Raw 2) := hp.disjoint (by decide)
  exact SimpleGraph.disjoint_left.mp hdisj 1 14
    erratum_fig1_C6_C11_edge_collision.1 erratum_fig1_C6_C11_edge_collision.2

end

end Erratum2Fig1

section Erratum3L295

private def blackL295GenCross (t : ℕ) (x : Fin 14) (k : Fin 4) (i : Fin t) : Prop :=
  (x = 2 ∧ k = 0 ∧ i.val = 0) ∨ (x = 8 ∧ k = 0 ∧ i.val + 1 = t) ∨
  (x = 4 ∧ k = 1 ∧ i.val = 0) ∨ (x = 3 ∧ k = 1 ∧ i.val + 1 = t) ∨
  (x = 9 ∧ k = 2 ∧ i.val = 0) ∨ (x = 8 ∧ k = 2 ∧ i.val + 1 = t) ∨
  (x = 7 ∧ k = 3 ∧ i.val = 0) ∨ (x = 8 ∧ k = 3 ∧ i.val + 1 = t)

public section

/-- Black graph for `t = 1` on `Fin 18` (`0..13` for `v_1..v_{14}`, `14..17` for `a_1..d_1`)
with the first subdivided path ending at vertex `8`. -/
def blackL295 : SimpleGraph (Fin 18) :=
  edgeListGraph
    [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7), (9, 10), (10, 0),
     (11, 12), (12, 13), (13, 11),
     (2, 14), (14, 8), (4, 15), (15, 3), (9, 16), (16, 8), (7, 17), (17, 8)]

/-- Adjacency characterization of `blackL295`. -/
@[simp]
lemma blackL295_adj (u v : Fin 18) :
    blackL295.Adj u v ↔
      u ≠ v ∧
        ((u, v) ∈ [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7), (9, 10), (10, 0),
          (11, 12), (12, 13), (13, 11), (2, 14), (14, 8), (4, 15), (15, 3),
          (9, 16), (16, 8), (7, 17), (17, 8)] ∨
         (v, u) ∈ [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7), (9, 10), (10, 0),
          (11, 12), (12, 13), (13, 11), (2, 14), (14, 8), (4, 15), (15, 3),
          (9, 16), (16, 8), (7, 17), (17, 8)]) := by
  simp [blackL295, edgeListGraph_adj, hasUndirPair_iff]

/-- Decidable adjacency for `blackL295`. -/
instance instDecidableRelBlackL295Adj : DecidableRel blackL295.Adj :=
  fun u v ↦ decidable_of_iff _ (blackL295_adj u v).symm

/-- `blackL295` has degree `1` at `3` and degree `3` at `8`, so it is not `2`-regular. -/
theorem erratum_L295_black_not_two_regular :
    blackL295.degree 3 = 1 ∧ blackL295.degree 8 = 3 ∧ ¬ blackL295.IsRegularOfDegree 2 := by
  have h3 : blackL295.degree 3 = 1 := by decide
  have h8 : blackL295.degree 8 = 3 := by decide
  exact ⟨h3, h8, fun hreg ↦ by have := hreg 3; omega⟩

/-- No graph isomorphism exists between `twoFactor [3, 15]` and `blackL295`. -/
theorem erratum_L295_black_iso_empty : IsEmpty (twoFactor [3, 15] ≃g blackL295) := ⟨fun e ↦ by
  have hreg2 : (twoFactor [3, 15]).IsRegularOfDegree 2 :=
    twoFactor_isRegularOfDegree_two fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  exact erratum_L295_black_not_two_regular.2.2 (isRegularOfDegree_of_iso e hreg2)⟩

/-- Black graph for arbitrary `t : ℕ` on `Fin 14 ⊕ (Fin 4 × Fin t)` with the `k = 0` chain ending
at vertex `8`. -/
def blackL295Gen (t : ℕ) : SimpleGraph (Fin 14 ⊕ (Fin 4 × Fin t)) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y =>
      x ≠ y ∧ hasUndirPair [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7), (9, 10), (10, 0),
        (11, 12), (12, 13), (13, 11)] x y = true
    | Sum.inl x, Sum.inr (k, i) => blackL295GenCross t x k i
    | Sum.inr (k, i), Sum.inl x => blackL295GenCross t x k i
    | Sum.inr (k₁, i₁), Sum.inr (k₂, i₂) =>
      k₁ = k₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val)
  symm := ⟨fun u v h ↦ by
    rcases u with x | ⟨k₁, i₁⟩ <;> rcases v with y | ⟨k₂, i₂⟩
    · exact ⟨h.1.symm, by rw [hasUndirPair_symm]; exact h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | ⟨k, i⟩
    · exact h.1 rfl
    · omega⟩

/-- Adjacency between original vertices in `blackL295Gen t`. -/
@[simp]
lemma blackL295Gen_adj_inl_inl (t : ℕ) (x y : Fin 14) :
    (blackL295Gen t).Adj (Sum.inl x) (Sum.inl y) ↔
      x ≠ y ∧
        ((x, y) ∈ [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7), (9, 10), (10, 0),
          (11, 12), (12, 13), (13, 11)] ∨
         (y, x) ∈ [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7), (9, 10), (10, 0),
          (11, 12), (12, 13), (13, 11)]) := by
  simp [blackL295Gen, hasUndirPair_iff]

/-- Cross-adjacency from `Fin 14` to `Fin 4 × Fin t` in `blackL295Gen t`. -/
@[simp]
lemma blackL295Gen_adj_inl_inr (t : ℕ) (x : Fin 14) (ki : Fin 4 × Fin t) :
    (blackL295Gen t).Adj (Sum.inl x) (Sum.inr ki) ↔
      (x = 2 ∧ ki.1 = 0 ∧ ki.2.val = 0) ∨ (x = 8 ∧ ki.1 = 0 ∧ ki.2.val + 1 = t) ∨
      (x = 4 ∧ ki.1 = 1 ∧ ki.2.val = 0) ∨ (x = 3 ∧ ki.1 = 1 ∧ ki.2.val + 1 = t) ∨
      (x = 9 ∧ ki.1 = 2 ∧ ki.2.val = 0) ∨ (x = 8 ∧ ki.1 = 2 ∧ ki.2.val + 1 = t) ∨
      (x = 7 ∧ ki.1 = 3 ∧ ki.2.val = 0) ∨ (x = 8 ∧ ki.1 = 3 ∧ ki.2.val + 1 = t) := Iff.rfl

/-- Cross-adjacency from `Fin 4 × Fin t` to `Fin 14` in `blackL295Gen t`. -/
@[simp]
lemma blackL295Gen_adj_inr_inl (t : ℕ) (ki : Fin 4 × Fin t) (x : Fin 14) :
    (blackL295Gen t).Adj (Sum.inr ki) (Sum.inl x) ↔
      (x = 2 ∧ ki.1 = 0 ∧ ki.2.val = 0) ∨ (x = 8 ∧ ki.1 = 0 ∧ ki.2.val + 1 = t) ∨
      (x = 4 ∧ ki.1 = 1 ∧ ki.2.val = 0) ∨ (x = 3 ∧ ki.1 = 1 ∧ ki.2.val + 1 = t) ∨
      (x = 9 ∧ ki.1 = 2 ∧ ki.2.val = 0) ∨ (x = 8 ∧ ki.1 = 2 ∧ ki.2.val + 1 = t) ∨
      (x = 7 ∧ ki.1 = 3 ∧ ki.2.val = 0) ∨ (x = 8 ∧ ki.1 = 3 ∧ ki.2.val + 1 = t) := Iff.rfl

/-- Adjacency between new subdivision vertices in `blackL295Gen t`. -/
@[simp]
lemma blackL295Gen_adj_inr_inr (t : ℕ) (a b : Fin 4 × Fin t) :
    (blackL295Gen t).Adj (Sum.inr a) (Sum.inr b) ↔
      a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val) := Iff.rfl

/-- Decidable adjacency for `blackL295Gen t`. -/
instance instDecidableRelBlackL295GenAdj (t : ℕ) : DecidableRel (blackL295Gen t).Adj
  | Sum.inl x, Sum.inl y => decidable_of_iff _ (blackL295Gen_adj_inl_inl t x y).symm
  | Sum.inl x, Sum.inr ki => decidable_of_iff _ (blackL295Gen_adj_inl_inr t x ki).symm
  | Sum.inr ki, Sum.inl x => decidable_of_iff _ (blackL295Gen_adj_inr_inl t ki x).symm
  | Sum.inr a, Sum.inr b => decidable_of_iff _ (blackL295Gen_adj_inr_inr t a b).symm

/-- For every `t ≥ 1`, `blackL295Gen t` fails `2`-regularity (degree `1` at `Sum.inl 3`) and is
non-isomorphic to `twoFactor [3, 11 + 4 * t]`. -/
theorem erratum_L295_black_gen_iso_empty {t : ℕ} (ht : 1 ≤ t) :
    ¬ (blackL295Gen t).IsRegularOfDegree 2 ∧
      IsEmpty (twoFactor [3, 11 + 4 * t] ≃g blackL295Gen t) := by
  have hdeg1 : (blackL295Gen t).degree (Sum.inl 3) = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨Sum.inr (1, ⟨t - 1, by omega⟩), ?_, fun w hw ↦ ?_⟩
    · change blackL295GenCross t 3 1 ⟨t - 1, by omega⟩
      simp [blackL295GenCross]; omega
    · rcases w with y | ⟨k, i⟩
      · have hy := hw.2
        have hfalse : ∀ z : Fin 14, hasUndirPair [(0, 1), (1, 2), (4, 5), (5, 6), (6, 7),
            (9, 10), (10, 0), (11, 12), (12, 13), (13, 11)] 3 z = false := by decide
        rw [hfalse y] at hy; contradiction
      · change blackL295GenCross t 3 k i at hw
        fin_cases k <;> simp [blackL295GenCross] at hw
        exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  have hnot2 : ¬ (blackL295Gen t).IsRegularOfDegree 2 := fun hreg ↦ by
    have := hreg (Sum.inl 3); omega
  refine ⟨hnot2, ⟨fun e ↦ ?_⟩⟩
  have hreg2 : (twoFactor [3, 11 + 4 * t]).IsRegularOfDegree 2 :=
    twoFactor_isRegularOfDegree_two fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  exact hnot2 (isRegularOfDegree_of_iso e hreg2)

end

end Erratum3L295

section Erratum4L313

private def figaSubgraphEdges (t : ℕ) :
    List (Fin (8 + 4 * t) × Fin (8 + 4 * t)) :=
  let chain : Fin (8 + 4 * t) → Fin (8 + 4 * t) → List (Fin (8 + 4 * t)) →
      List (Fin (8 + 4 * t) × Fin (8 + 4 * t)) := fun hd tl vs ↦ (hd :: vs).zip (vs ++ [tl])
  let a : Fin t → Fin (8 + 4 * t) := fun i ↦ ⟨8 + i.val, by omega⟩
  let b : Fin t → Fin (8 + 4 * t) := fun i ↦ ⟨8 + t + i.val, by omega⟩
  let c : Fin t → Fin (8 + 4 * t) := fun i ↦ ⟨8 + 2 * t + i.val, by omega⟩
  let d : Fin t → Fin (8 + 4 * t) := fun i ↦ ⟨8 + 3 * t + i.val, by omega⟩
  let rng := List.finRange t
  [(⟨0, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨5, by omega⟩),
   (⟨1, by omega⟩, ⟨4, by omega⟩), (⟨2, by omega⟩, ⟨3, by omega⟩),
   (⟨3, by omega⟩, ⟨5, by omega⟩), (⟨4, by omega⟩, ⟨6, by omega⟩),
   (⟨4, by omega⟩, ⟨7, by omega⟩), (⟨6, by omega⟩, ⟨7, by omega⟩)] ++
    chain ⟨0, by omega⟩ ⟨1, by omega⟩ (rng.map a) ++
    chain ⟨2, by omega⟩ ⟨1, by omega⟩ (rng.map b) ++
    chain ⟨5, by omega⟩ ⟨4, by omega⟩ (rng.map c) ++
    chain ⟨3, by omega⟩ ⟨4, by omega⟩ (rng.map d) ++
    chain ⟨5, by omega⟩ ⟨1, by omega⟩ (rng.flatMap fun i ↦ [a i, c i]) ++
    chain ⟨2, by omega⟩ ⟨4, by omega⟩ (rng.flatMap fun i ↦ [d i, b i]) ++
    chain ⟨0, by omega⟩ ⟨6, by omega⟩ (rng.flatMap fun i ↦ [b i, a i]) ++
    chain ⟨3, by omega⟩ ⟨7, by omega⟩ (rng.flatMap fun i ↦ [c i, d i])

private def figaSubgraph (t : ℕ) : SimpleGraph (Fin (8 + 4 * t)) :=
  edgeListGraph (figaSubgraphEdges t)

public section

/-- Induced `20`-vertex subgraph of the `t = 3` extended `C₃ ∪ C₂₃` packing (`8` is vertex `a_1`).
-/
def figaSubgraph3 : SimpleGraph (Fin 20) := figaSubgraph 3

/-- Adjacency characterization of `figaSubgraph3`. -/
@[simp]
lemma figaSubgraph3_adj (u v : Fin 20) :
    figaSubgraph3.Adj u v ↔
      u ≠ v ∧
        let chain : Fin 20 → Fin 20 → List (Fin 20) → List (Fin 20 × Fin 20) :=
          fun hd tl vs ↦ (hd :: vs).zip (vs ++ [tl])
        let es : List (Fin 20 × Fin 20) :=
          [(0, 2), (0, 5), (1, 4), (2, 3), (3, 5), (4, 6), (4, 7), (6, 7)] ++
            chain 0 1 ((List.finRange 3).map fun i ↦ ⟨8 + i.val, by omega⟩) ++
            chain 2 1 ((List.finRange 3).map fun i ↦ ⟨11 + i.val, by omega⟩) ++
            chain 5 4 ((List.finRange 3).map fun i ↦ ⟨14 + i.val, by omega⟩) ++
            chain 3 4 ((List.finRange 3).map fun i ↦ ⟨17 + i.val, by omega⟩) ++
            chain 5 1 ((List.finRange 3).flatMap fun i ↦
              [⟨8 + i.val, by omega⟩, ⟨14 + i.val, by omega⟩]) ++
            chain 2 4 ((List.finRange 3).flatMap fun i ↦
              [⟨17 + i.val, by omega⟩, ⟨11 + i.val, by omega⟩]) ++
            chain 0 6 ((List.finRange 3).flatMap fun i ↦
              [⟨11 + i.val, by omega⟩, ⟨8 + i.val, by omega⟩]) ++
            chain 3 7 ((List.finRange 3).flatMap fun i ↦
              [⟨14 + i.val, by omega⟩, ⟨17 + i.val, by omega⟩])
        (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [figaSubgraph3, figaSubgraph, figaSubgraphEdges, edgeListGraph_adj, hasUndirPair_iff]

/-- Decidable adjacency for `figaSubgraph3`. -/
instance instDecidableRelFigaSubgraph3Adj : DecidableRel figaSubgraph3.Adj :=
  fun u v ↦ decidable_of_iff _ (figaSubgraph3_adj u v).symm

/-- Induced `16`-vertex subgraph of the `t = 2` extended `C₃ ∪ C₁₉` packing (`8` is vertex `a_1`).
-/
def figaSubgraph2 : SimpleGraph (Fin 16) := figaSubgraph 2

/-- Adjacency characterization of `figaSubgraph2`. -/
@[simp]
lemma figaSubgraph2_adj (u v : Fin 16) :
    figaSubgraph2.Adj u v ↔
      u ≠ v ∧
        let chain : Fin 16 → Fin 16 → List (Fin 16) → List (Fin 16 × Fin 16) :=
          fun hd tl vs ↦ (hd :: vs).zip (vs ++ [tl])
        let es : List (Fin 16 × Fin 16) :=
          [(0, 2), (0, 5), (1, 4), (2, 3), (3, 5), (4, 6), (4, 7), (6, 7)] ++
            chain 0 1 ((List.finRange 2).map fun i ↦ ⟨8 + i.val, by omega⟩) ++
            chain 2 1 ((List.finRange 2).map fun i ↦ ⟨10 + i.val, by omega⟩) ++
            chain 5 4 ((List.finRange 2).map fun i ↦ ⟨12 + i.val, by omega⟩) ++
            chain 3 4 ((List.finRange 2).map fun i ↦ ⟨14 + i.val, by omega⟩) ++
            chain 5 1 ((List.finRange 2).flatMap fun i ↦
              [⟨8 + i.val, by omega⟩, ⟨12 + i.val, by omega⟩]) ++
            chain 2 4 ((List.finRange 2).flatMap fun i ↦
              [⟨14 + i.val, by omega⟩, ⟨10 + i.val, by omega⟩]) ++
            chain 0 6 ((List.finRange 2).flatMap fun i ↦
              [⟨10 + i.val, by omega⟩, ⟨8 + i.val, by omega⟩]) ++
            chain 3 7 ((List.finRange 2).flatMap fun i ↦
              [⟨12 + i.val, by omega⟩, ⟨14 + i.val, by omega⟩])
        (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [figaSubgraph2, figaSubgraph, figaSubgraphEdges, edgeListGraph_adj, hasUndirPair_iff]

/-- Decidable adjacency for `figaSubgraph2`. -/
instance instDecidableRelFigaSubgraph2Adj : DecidableRel figaSubgraph2.Adj :=
  fun u v ↦ decidable_of_iff _ (figaSubgraph2_adj u v).symm

/-- Deleting vertex `8` from `figaSubgraph3` leaves a graph that is not `3`-degenerate, because a
`10`-vertex induced subset has minimum induced degree at least `4`. -/
theorem erratum_L313_not_three_degenerate :
    ¬ (figaSubgraph3.induce {v : Fin 20 | v ≠ 8}).IsDegenerate 3 := by
  intro hdeg
  have hsub := SimpleGraph.isSubgraphDegenerate_iff.mp hdeg.isSubgraphDegenerate
  let core20 : Finset (Fin 20) := {9, 10, 12, 13, 15, 16, 18, 19, 1, 4}
  have hmin : ∀ x ∈ core20, 4 ≤ (core20.filter fun w ↦ figaSubgraph3.Adj x w).card := by decide
  let S : Set {v : Fin 20 | v ≠ 8} := {v | v.1 ∈ core20}
  have hSfin : S.Finite := Set.toFinite S
  have hSne : S.Nonempty := ⟨⟨9, by decide⟩, by decide⟩
  obtain ⟨v, hv, hcard⟩ := hsub S hSfin hSne
  have hv20 : v.1 ∈ core20 := hv
  let inj : Fin 20 → Prop := fun w ↦ w ∈ core20 ∧ figaSubgraph3.Adj v.1 w
  have himg : Subtype.val '' {w ∈ S | (figaSubgraph3.induce {v : Fin 20 | v ≠ 8}).Adj v w} =
      ((core20.filter fun w ↦ figaSubgraph3.Adj v.1 w) : Set (Fin 20)) := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, induce_adj, Finset.mem_coe, Finset.mem_filter, S]
    refine ⟨by rintro ⟨⟨w, _⟩, ⟨hw, hadj⟩, rfl⟩; exact ⟨hw, hadj⟩, ?_⟩
    rintro ⟨hw, hadj⟩
    have h8 : w ≠ 8 := fun h ↦ by subst h; exact (by decide : (8 : Fin 20) ∉ core20) hw
    exact ⟨⟨w, h8⟩, ⟨hw, hadj⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset] at hcard
  have := hmin v.1 hv20
  omega

end

private noncomputable def equivOfListNodup {α : Type*} [Fintype α]
    (L : List α) (hnd : L.Nodup) (hlen : L.length = Fintype.card α) : Fin L.length ≃ α :=
  Equiv.ofBijective (fun i ↦ L[i])
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h), by rw [Fintype.card_fin, hlen]⟩)

private def l313ListT2 : List {v : Fin 16 | v ≠ 8} :=
  [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩,
   ⟨2, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩,
   ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩]

private lemma l313ListT2_nodup : l313ListT2.Nodup := by decide
private lemma l313ListT2_rev_nodup : l313ListT2.reverse.Nodup :=
  List.nodup_reverse.mpr l313ListT2_nodup

public section

/-- Elimination ordering on `Fin 15 ≃ {v : Fin 16 | v ≠ 8}` (`t = 2`). -/
noncomputable def ordL313Elim : Fin 15 ≃ {v : Fin 16 | v ≠ 8} :=
  (Fin.castOrderIso (by decide : 15 = l313ListT2.reverse.length)).toEquiv.trans
    (equivOfListNodup l313ListT2.reverse l313ListT2_rev_nodup (by decide))

/-- Explicit vertex sequence for `ordL313Elim`. -/
@[simp]
lemma ordL313Elim_apply (i : Fin 15) :
    (ordL313Elim i).1 =
      (![1, 11, 9, 10, 4, 15, 13, 14, 12, 2, 3, 5, 0, 7, 6] : Fin 15 → Fin 16) i := by
  fin_cases i <;> rfl

/-- Forward ordering on `Fin 15 ≃ {v : Fin 16 | v ≠ 8}` (`t = 2`). -/
noncomputable def ordL313Fwd : Fin 15 ≃ {v : Fin 16 | v ≠ 8} :=
  (Fin.castOrderIso (by decide : 15 = l313ListT2.length)).toEquiv.trans
    (equivOfListNodup l313ListT2 l313ListT2_nodup (by decide))

/-- Explicit vertex sequence for `ordL313Fwd`. -/
@[simp]
lemma ordL313Fwd_apply (i : Fin 15) :
    (ordL313Fwd i).1 =
      (![6, 7, 0, 5, 3, 2, 12, 14, 13, 15, 4, 10, 9, 11, 1] : Fin 15 → Fin 16) i := by
  fin_cases i <;> rfl

/-- Both `ordL313Elim` (at index `6`) and `ordL313Fwd` (at index `14`) fail the `3`-degeneracy
ordering condition on `figaSubgraph2` with vertex `8` removed. -/
theorem erratum_L313_ordering_fails_t2 :
    ¬ (figaSubgraph2.induce {v : Fin 16 | v ≠ 8}).IsDegeneracyOrdering 3 ordL313Elim ∧
      ¬ (figaSubgraph2.induce {v : Fin 16 | v ≠ 8}).IsDegeneracyOrdering 3 ordL313Fwd := by
  let G2 := figaSubgraph2.induce {v : Fin 16 | v ≠ 8}
  refine ⟨fun hord ↦ ?_, fun hord ↦ ?_⟩
  · let W : Finset (Fin 15) := {0, 2, 4, 5}
    have hW : ∀ j ∈ W, j < (6 : Fin 15) ∧
        figaSubgraph2.Adj (l313ListT2.reverse[j.val]).1 (l313ListT2.reverse[6]).1 := by decide
    have hsub :
        (W : Set (Fin 15)) ⊆ {j : Fin 15 | j < 6 ∧ G2.Adj (ordL313Elim j) (ordL313Elim 6)} :=
      fun j hj ↦ hW j hj
    have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hord 6)
    rw [Set.ncard_coe_finset] at hc
    have h4 : W.card = 4 := by decide
    omega
  · let W : Finset (Fin 15) := {8, 10, 12, 13}
    have hW : ∀ j ∈ W, j < (14 : Fin 15) ∧
        figaSubgraph2.Adj (l313ListT2[j.val]).1 (l313ListT2[14]).1 := by decide
    have hsub :
        (W : Set (Fin 15)) ⊆ {j : Fin 15 | j < 14 ∧ G2.Adj (ordL313Fwd j) (ordL313Fwd 14)} :=
      fun j hj ↦ hW j hj
    have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hord 14)
    rw [Set.ncard_coe_finset] at hc
    have h4 : W.card = 4 := by decide
    omega

end

end Erratum4L313

section Erratum5L356

public section

/-- Graph on `Fin 21` (`0..16` for `v_1..v_{17}`, `17..20` for `a_1, b_1, c_1, d_1`) with
mismatched blue path attachments `(10, 18, 17, 3)` and `(4, 19, 20, 9)`. -/
def blueL356 : SimpleGraph (Fin 21) :=
  edgeListGraph
    [(0, 11), (11, 15), (15, 0), (6, 12), (12, 16), (16, 6),
     (1, 10), (10, 2), (9, 3), (8, 4), (4, 7), (7, 5), (5, 14), (14, 13), (13, 1),
     (10, 18), (18, 17), (17, 3), (4, 19), (19, 20), (20, 9)]

/-- Adjacency characterization of `blueL356`. -/
@[simp]
lemma blueL356_adj (u v : Fin 21) :
    blueL356.Adj u v ↔
      u ≠ v ∧
        ((u, v) ∈ [(0, 11), (11, 15), (15, 0), (6, 12), (12, 16), (16, 6),
          (1, 10), (10, 2), (9, 3), (8, 4), (4, 7), (7, 5), (5, 14), (14, 13), (13, 1),
          (10, 18), (18, 17), (17, 3), (4, 19), (19, 20), (20, 9)] ∨
         (v, u) ∈ [(0, 11), (11, 15), (15, 0), (6, 12), (12, 16), (16, 6),
          (1, 10), (10, 2), (9, 3), (8, 4), (4, 7), (7, 5), (5, 14), (14, 13), (13, 1),
          (10, 18), (18, 17), (17, 3), (4, 19), (19, 20), (20, 9)]) := by
  simp [blueL356, edgeListGraph_adj, hasUndirPair_iff]

/-- Decidable adjacency for `blueL356`. -/
instance instDecidableRelBlueL356Adj : DecidableRel blueL356.Adj :=
  fun u v ↦ decidable_of_iff _ (blueL356_adj u v).symm

/-- `blueL356` has degrees `1` at `2, 8` and degrees `3` at `10, 4`, so it is not `2`-regular. -/
theorem erratum_L356_blue_not_two_regular :
    blueL356.degree 2 = 1 ∧ blueL356.degree 10 = 3 ∧
      blueL356.degree 4 = 3 ∧ blueL356.degree 8 = 1 ∧
      ¬ blueL356.IsRegularOfDegree 2 := by
  have d2 : blueL356.degree 2 = 1 := by decide
  have d10 : blueL356.degree 10 = 3 := by decide
  have d4 : blueL356.degree 4 = 3 := by decide
  have d8 : blueL356.degree 8 = 1 := by decide
  exact ⟨d2, d10, d4, d8, fun hreg ↦ by have := hreg 2; omega⟩

/-- No graph isomorphism exists between `twoFactor [3, 3, 15]` and `blueL356`. -/
theorem erratum_L356_blue_iso_empty : IsEmpty (twoFactor [3, 3, 15] ≃g blueL356) := ⟨fun e ↦ by
  have hreg2 : (twoFactor [3, 3, 15]).IsRegularOfDegree 2 :=
    twoFactor_isRegularOfDegree_two fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  exact erratum_L356_blue_not_two_regular.2.2.2.2 (isRegularOfDegree_of_iso e hreg2)⟩

end

end Erratum5L356

section Erratum6L373

private def repairedRed4tCross (t : ℕ) (x : Fin 17) (k : Fin 4) (i : Fin t) : Prop :=
  (x = 8 ∧ k = 0 ∧ i.val = 0) ∨ (x = 16 ∧ k = 2 ∧ i.val + 1 = t) ∨
  (x = 4 ∧ k = 1 ∧ i.val = 0) ∨ (x = 11 ∧ k = 3 ∧ i.val + 1 = t)

public section

/-- Red graph on `Fin 17 ⊕ (Fin 4 × Fin t)` obtained from the `2C₃ ∪ C₁₁` red factor by
deleting edges `(8, 16)` and `(4, 11)` and inserting subdivided paths along `Fin 4 × Fin t`. -/
def repairedRed4t (t : ℕ) : SimpleGraph (Fin 17 ⊕ (Fin 4 × Fin t)) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => x ≠ y ∧ hasUndirPair
        [(3, 13), (13, 15), (15, 3), (9, 12), (12, 14), (14, 9),
         (0, 6), (6, 1), (1, 5), (5, 2), (2, 4), (11, 16), (8, 10), (10, 7), (7, 0)] x y = true
    | Sum.inl x, Sum.inr (k, i) => repairedRed4tCross t x k i
    | Sum.inr (k, i), Sum.inl x => repairedRed4tCross t x k i
    | Sum.inr (k₁, i₁), Sum.inr (k₂, i₂) =>
      (k₁ = 1 ∧ k₂ = 3 ∧ i₁ = i₂) ∨ (k₁ = 3 ∧ k₂ = 1 ∧ i₁ = i₂) ∨
      (k₁ = 3 ∧ k₂ = 1 ∧ i₁.val + 1 = i₂.val) ∨ (k₁ = 1 ∧ k₂ = 3 ∧ i₂.val + 1 = i₁.val) ∨
      (k₁ = 2 ∧ k₂ = 0 ∧ i₁ = i₂) ∨ (k₁ = 0 ∧ k₂ = 2 ∧ i₁ = i₂) ∨
      (k₁ = 0 ∧ k₂ = 2 ∧ i₁.val = i₂.val + 1) ∨ (k₁ = 2 ∧ k₂ = 0 ∧ i₂.val = i₁.val + 1)
  symm := ⟨fun u v h ↦ by
    rcases u with x | ⟨k₁, i₁⟩ <;> rcases v with y | ⟨k₂, i₂⟩
    · exact ⟨h.1.symm, by rw [hasUndirPair_symm]; exact h.2⟩
    · exact h
    · exact h
    · rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | ⟨k, i⟩
    · exact h.1 rfl
    · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2
      · omega
      · omega⟩

/-- Adjacency between original vertices in `repairedRed4t t`. -/
@[simp]
lemma repairedRed4t_adj_inl_inl (t : ℕ) (x y : Fin 17) :
    (repairedRed4t t).Adj (Sum.inl x) (Sum.inl y) ↔
      x ≠ y ∧
        ((x, y) ∈ [(3, 13), (13, 15), (15, 3), (9, 12), (12, 14), (14, 9), (0, 6), (6, 1),
          (1, 5), (5, 2), (2, 4), (11, 16), (8, 10), (10, 7), (7, 0)] ∨
         (y, x) ∈ [(3, 13), (13, 15), (15, 3), (9, 12), (12, 14), (14, 9), (0, 6), (6, 1),
          (1, 5), (5, 2), (2, 4), (11, 16), (8, 10), (10, 7), (7, 0)]) := by
  simp [repairedRed4t, hasUndirPair_iff]

/-- Cross-adjacency from `Fin 17` to `Fin 4 × Fin t` in `repairedRed4t t`. -/
@[simp]
lemma repairedRed4t_adj_inl_inr (t : ℕ) (x : Fin 17) (ki : Fin 4 × Fin t) :
    (repairedRed4t t).Adj (Sum.inl x) (Sum.inr ki) ↔
      (x = 8 ∧ ki.1 = 0 ∧ ki.2.val = 0) ∨ (x = 16 ∧ ki.1 = 2 ∧ ki.2.val + 1 = t) ∨
      (x = 4 ∧ ki.1 = 1 ∧ ki.2.val = 0) ∨ (x = 11 ∧ ki.1 = 3 ∧ ki.2.val + 1 = t) := Iff.rfl

/-- Cross-adjacency from `Fin 4 × Fin t` to `Fin 17` in `repairedRed4t t`. -/
@[simp]
lemma repairedRed4t_adj_inr_inl (t : ℕ) (ki : Fin 4 × Fin t) (x : Fin 17) :
    (repairedRed4t t).Adj (Sum.inr ki) (Sum.inl x) ↔
      (x = 8 ∧ ki.1 = 0 ∧ ki.2.val = 0) ∨ (x = 16 ∧ ki.1 = 2 ∧ ki.2.val + 1 = t) ∨
      (x = 4 ∧ ki.1 = 1 ∧ ki.2.val = 0) ∨ (x = 11 ∧ ki.1 = 3 ∧ ki.2.val + 1 = t) := Iff.rfl

/-- Adjacency between new subdivision vertices in `repairedRed4t t`. -/
@[simp]
lemma repairedRed4t_adj_inr_inr (t : ℕ) (a b : Fin 4 × Fin t) :
    (repairedRed4t t).Adj (Sum.inr a) (Sum.inr b) ↔
      (a.1 = 1 ∧ b.1 = 3 ∧ a.2 = b.2) ∨ (a.1 = 3 ∧ b.1 = 1 ∧ a.2 = b.2) ∨
      (a.1 = 3 ∧ b.1 = 1 ∧ a.2.val + 1 = b.2.val) ∨
      (a.1 = 1 ∧ b.1 = 3 ∧ b.2.val + 1 = a.2.val) ∨
      (a.1 = 2 ∧ b.1 = 0 ∧ a.2 = b.2) ∨ (a.1 = 0 ∧ b.1 = 2 ∧ a.2 = b.2) ∨
      (a.1 = 0 ∧ b.1 = 2 ∧ a.2.val = b.2.val + 1) ∨
      (a.1 = 2 ∧ b.1 = 0 ∧ b.2.val = a.2.val + 1) := Iff.rfl

/-- Decidable adjacency for `repairedRed4t t`. -/
instance instDecidableRelRepairedRed4tAdj (t : ℕ) : DecidableRel (repairedRed4t t).Adj
  | Sum.inl x, Sum.inl y => decidable_of_iff _ (repairedRed4t_adj_inl_inl t x y).symm
  | Sum.inl x, Sum.inr ki => decidable_of_iff _ (repairedRed4t_adj_inl_inr t x ki).symm
  | Sum.inr ki, Sum.inl x => decidable_of_iff _ (repairedRed4t_adj_inr_inl t ki x).symm
  | Sum.inr a, Sum.inr b => decidable_of_iff _ (repairedRed4t_adj_inr_inr t a b).symm

/-- Vertices `Sum.inl 8` and `Sum.inl 16` are non-adjacent in `repairedRed4t t`. -/
theorem erratum_L373_red_edge_absent {t : ℕ} :
    ¬ (repairedRed4t t).Adj (Sum.inl 8) (Sum.inl 16) := by
  rw [repairedRed4t_adj_inl_inl]
  decide

end

private def redPermFun (t : ℕ) (ht : 1 ≤ t) :
    Fin 17 ⊕ (Fin 4 × Fin t) → Fin 17 ⊕ (Fin 4 × Fin t)
  | Sum.inl x =>
    ![Sum.inl 6, Sum.inl 5, Sum.inl 4, Sum.inl 13, Sum.inr (1, ⟨0, ht⟩), Sum.inl 2,
      Sum.inl 1, Sum.inl 0, Sum.inl 10, Sum.inl 12, Sum.inl 7, Sum.inl 16, Sum.inl 14,
      Sum.inl 15, Sum.inl 9, Sum.inl 3,
      Sum.inr (2, ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)] x
  | Sum.inr (0, i) => if i.val = 0 then Sum.inl 8 else Sum.inr (2, ⟨i.val - 1, by omega⟩)
  | Sum.inr (1, i) => Sum.inr (3, i)
  | Sum.inr (2, i) => Sum.inr (0, i)
  | Sum.inr (3, i) => if h : i.val + 1 < t then Sum.inr (1, ⟨i.val + 1, h⟩) else Sum.inl 11

private lemma redPermFun_inl_inr (t : ℕ) (ht : 1 ≤ t) (x : Fin 17) (k : Fin 4) (i : Fin t) :
    redPermFun t ht (Sum.inl x) = Sum.inr (k, i) ↔
      (x = 4 ∧ k = 1 ∧ i.val = 0) ∨ (x = 16 ∧ k = 2 ∧ i.val + 1 = t) := by
  fin_cases x <;> simp [redPermFun, Fin.ext_iff] <;> omega

private lemma fin4_eq_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma redPermFun_inr_inl (t : ℕ) (ht : 1 ≤ t) (x : Fin 17) (k : Fin 4) (i : Fin t) :
    redPermFun t ht (Sum.inr (k, i)) = Sum.inl x ↔
      (x = 8 ∧ k = 0 ∧ i.val = 0) ∨ (x = 11 ∧ k = 3 ∧ i.val + 1 = t) := by
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
    dsimp only [redPermFun] <;>
    (try split_ifs) <;>
    simp [Fin.ext_iff, n10, n13, n20, n23] <;> omega

private def redInlAdjBool (x y : Fin 17) : Bool :=
  decide (x ≠ y) && hasUndirPair
    [(3, 13), (13, 15), (15, 3), (9, 12), (12, 14), (14, 9),
     (0, 6), (6, 1), (1, 5), (5, 2), (2, 4), (11, 16), (8, 10), (10, 7), (7, 0)] x y

private def redInlStepOpt (x : Fin 17) : Option (Fin 17) :=
  ![some 6, some 5, some 4, some 13, none, some 2, some 1, some 0, some 10, some 12,
    some 7, some 16, some 14, some 15, some 9, some 3, none] x

private lemma redInlAdjBool_iff :
    ∀ x y : Fin 17, redInlAdjBool x y = true ↔
      x ≠ y ∧ (redInlStepOpt x = some y ∨ redInlStepOpt y = some x) := by
  decide

private lemma redPermFun_inl_eq_inl (t : ℕ) (ht : 1 ≤ t) (x y : Fin 17) :
    redPermFun t ht (Sum.inl x) = Sum.inl y ↔ redInlStepOpt x = some y := by
  fin_cases x <;> fin_cases y <;> simp [redPermFun, redInlStepOpt]

private lemma redPermFun_adj_iff (t : ℕ) (ht : 1 ≤ t) (u v : Fin 17 ⊕ (Fin 4 × Fin t)) :
    (repairedRed4t t).Adj u v ↔
      u ≠ v ∧ (redPermFun t ht u = v ∨ redPermFun t ht v = u) := by
  rcases u with x | ⟨k₁, i₁⟩ <;> rcases v with y | ⟨k₂, i₂⟩
  · change (x ≠ y ∧ hasUndirPair _ x y = true) ↔ _
    have h1 : (x ≠ y ∧ hasUndirPair
        [(3, 13), (13, 15), (15, 3), (9, 12), (12, 14), (14, 9),
         (0, 6), (6, 1), (1, 5), (5, 2), (2, 4), (11, 16), (8, 10), (10, 7), (7, 0)]
        x y = true) ↔ redInlAdjBool x y = true := by
      simp [redInlAdjBool]
    rw [h1, redInlAdjBool_iff x y]
    simp [Sum.inl.injEq, redPermFun_inl_eq_inl]
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    change repairedRed4tCross t x k₂ i₂ ↔ _
    rw [repairedRed4tCross, redPermFun_inl_inr, redPermFun_inr_inl]
    tauto
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    change repairedRed4tCross t y k₁ i₁ ↔ _
    rw [repairedRed4tCross, redPermFun_inr_inl, redPermFun_inl_inr]
    tauto
  · have hne4 : ∀ a b : Fin 4, a ≠ b → (a = b ↔ False) := fun _ _ h ↦ iff_false_intro h
    have n01 := hne4 0 1 (by decide); have n02 := hne4 0 2 (by decide)
    have n03 := hne4 0 3 (by decide); have n12 := hne4 1 2 (by decide)
    have n13 := hne4 1 3 (by decide); have n23 := hne4 2 3 (by decide)
    have n10 := hne4 1 0 (by decide); have n20 := hne4 2 0 (by decide)
    have n30 := hne4 3 0 (by decide); have n21 := hne4 2 1 (by decide)
    have n31 := hne4 3 1 (by decide); have n32 := hne4 3 2 (by decide)
    rcases fin4_eq_cases k₁ with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_cases k₂ with rfl | rfl | rfl | rfl <;>
      dsimp only [repairedRed4t, redPermFun] <;>
      (try split_ifs) <;>
      simp only [n01, n02, n03, n12, n13, n23, n10, n20, n30, n21, n31, n32,
        true_and, false_and, and_false, or_self,
        false_or, or_false, Sum.inr.injEq, Prod.mk.injEq, ne_eq] <;>
      simp [Fin.ext_iff] <;> omega

private def redLongMap (t : ℕ) (k : Fin (11 + 4 * t)) : Fin 17 ⊕ (Fin 4 × Fin t) :=
  if h1 : k.val < 6 then
    ![Sum.inl 0, Sum.inl 6, Sum.inl 1, Sum.inl 5, Sum.inl 2, Sum.inl 4] ⟨k.val, h1⟩
  else if h2 : k.val < 6 + 2 * t then
    let m := k.val - 6
    Sum.inr (if m % 2 = 0 then 1 else 3, ⟨m / 2, by omega⟩)
  else if h3 : k.val < 8 + 2 * t then
    if k.val = 6 + 2 * t then Sum.inl 11 else Sum.inl 16
  else if h4 : k.val < 8 + 4 * t then
    let m := k.val - (8 + 2 * t)
    Sum.inr (if m % 2 = 0 then 2 else 0, ⟨t - 1 - m / 2, by omega⟩)
  else
    ![Sum.inl 8, Sum.inl 10, Sum.inl 7] ⟨k.val - (8 + 4 * t), by omega⟩

private def redLongInv (t : ℕ) : Fin 17 ⊕ (Fin 4 × Fin t) → Option ℕ
  | Sum.inl x =>
    ![some 0, some 2, some 4, none, some 5, some 3, some 1, some (10 + 4 * t),
      some (8 + 4 * t), none, some (9 + 4 * t), some (6 + 2 * t), none, none, none,
      none, some (7 + 2 * t)] x
  | Sum.inr (0, i) => some (8 + 2 * t + 2 * (t - 1 - i.val) + 1)
  | Sum.inr (1, i) => some (6 + 2 * i.val)
  | Sum.inr (2, i) => some (8 + 2 * t + 2 * (t - 1 - i.val))
  | Sum.inr (3, i) => some (6 + 2 * i.val + 1)

private lemma redLongMap_seg1 {t : ℕ} {k : Fin (11 + 4 * t)} (h : k.val < 6) :
    redLongMap t k =
      ![Sum.inl 0, Sum.inl 6, Sum.inl 1, Sum.inl 5, Sum.inl 2, Sum.inl 4] ⟨k.val, h⟩ := by
  simp [redLongMap, h]

private lemma redLongMap_seg2 {t : ℕ} {k : Fin (11 + 4 * t)} (h1 : 6 ≤ k.val)
    (h2 : k.val < 6 + 2 * t) :
    redLongMap t k =
      Sum.inr (if (k.val - 6) % 2 = 0 then 1 else 3, ⟨(k.val - 6) / 2, by omega⟩) := by
  have hn1 : ¬ k.val < 6 := by omega
  simp [redLongMap, hn1, h2]

private lemma redLongMap_seg3a {t : ℕ} {k : Fin (11 + 4 * t)} (hk : k.val = 6 + 2 * t) :
    redLongMap t k = Sum.inl 11 := by
  dsimp only [redLongMap]; split_ifs <;> first | rfl | omega

private lemma redLongMap_seg3b {t : ℕ} {k : Fin (11 + 4 * t)} (hk : k.val = 7 + 2 * t) :
    redLongMap t k = Sum.inl 16 := by
  dsimp only [redLongMap]; split_ifs <;> first | rfl | omega

private lemma redLongMap_seg4 {t : ℕ} {k : Fin (11 + 4 * t)} (h1 : 8 + 2 * t ≤ k.val)
    (h2 : k.val < 8 + 4 * t) :
    redLongMap t k =
      Sum.inr (if (k.val - (8 + 2 * t)) % 2 = 0 then 2 else 0,
        ⟨t - 1 - (k.val - (8 + 2 * t)) / 2, by omega⟩) := by
  have hn1 : ¬ k.val < 6 := by omega
  have hn2 : ¬ k.val < 6 + 2 * t := by omega
  have hn3 : ¬ k.val < 8 + 2 * t := by omega
  simp [redLongMap, hn1, hn2, hn3, h2]

private lemma redLongMap_seg5 {t : ℕ} {k : Fin (11 + 4 * t)} (h1 : 8 + 4 * t ≤ k.val) :
    redLongMap t k =
      ![Sum.inl 8, Sum.inl 10, Sum.inl 7] ⟨k.val - (8 + 4 * t), by omega⟩ := by
  have hn1 : ¬ k.val < 6 := by omega
  have hn2 : ¬ k.val < 6 + 2 * t := by omega
  have hn3 : ¬ k.val < 8 + 2 * t := by omega
  have hn4 : ¬ k.val < 8 + 4 * t := by omega
  simp [redLongMap, hn1, hn2, hn3, hn4]

private lemma redLongInv_left (t : ℕ) (k : Fin (11 + 4 * t)) :
    redLongInv t (redLongMap t k) = some k.val := by
  by_cases h1 : k.val < 6
  · rw [redLongMap_seg1 h1]
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 by
        omega) with hk | hk | hk | hk | hk | hk <;> simp [hk, redLongInv]
  · by_cases h2 : k.val < 6 + 2 * t
    · rw [redLongMap_seg2 (by omega) h2]
      by_cases hev : (k.val - 6) % 2 = 0
      · simp [hev, redLongInv]; omega
      · simp [hev, redLongInv]; omega
    · by_cases h3a : k.val = 6 + 2 * t
      · rw [redLongMap_seg3a h3a]; simp [redLongInv, h3a]
      · by_cases h3b : k.val = 7 + 2 * t
        · rw [redLongMap_seg3b h3b]; simp [redLongInv, h3b]
        · by_cases h4 : k.val < 8 + 4 * t
          · rw [redLongMap_seg4 (by omega) h4]
            by_cases hev : (k.val - (8 + 2 * t)) % 2 = 0
            · simp [hev, redLongInv]; omega
            · simp [hev, redLongInv]; omega
          · rw [redLongMap_seg5 (by omega)]
            rcases (show k.val = 8 + 4 * t ∨ k.val = 9 + 4 * t ∨ k.val = 10 + 4 * t by omega)
              with hk | hk | hk
            · have hi : (⟨k.val - (8 + 4 * t), by omega⟩ : Fin 3) = 0 := by ext; simp [hk]
              rw [hi]; simp [redLongInv, hk]
            · have hi : (⟨k.val - (8 + 4 * t), by omega⟩ : Fin 3) = 1 := by
                ext; dsimp; omega
              rw [hi]; simp [redLongInv, hk]
            · have hi : (⟨k.val - (8 + 4 * t), by omega⟩ : Fin 3) = 2 := by
                ext; dsimp; omega
              rw [hi]; simp [redLongInv, hk]

private lemma redLongMap_inj (t : ℕ) : Function.Injective (redLongMap t) := fun a b h ↦
  Fin.ext (Option.some.inj ((redLongInv_left t a).symm.trans
    ((congrArg (redLongInv t) h).trans (redLongInv_left t b))))

private lemma redLongMap_step (t : ℕ) (ht : 1 ≤ t) (k : Fin (11 + 4 * t)) :
    redPermFun t ht (redLongMap t k) =
      redLongMap t ⟨(k.val + 1) % (11 + 4 * t), Nat.mod_lt _ (by omega)⟩ := by
  by_cases hlast : k.val + 1 = 11 + 4 * t
  · have hk : k.val = 10 + 4 * t := by omega
    have hz : (⟨(k.val + 1) % (11 + 4 * t), Nat.mod_lt _ (by omega)⟩ : Fin (11 + 4 * t)) = 0 := by
      ext; exact (by rw [hlast, Nat.mod_self] : (k.val + 1) % (11 + 4 * t) = 0)
    rw [hz, redLongMap_seg5 (by omega),
      redLongMap_seg1 (show (0 : Fin (11 + 4 * t)).val < 6 by simp)]
    have hi : (⟨k.val - (8 + 4 * t), by omega⟩ : Fin 3) = 2 := by ext; dsimp; omega
    rw [hi]; rfl
  let k1 : Fin (11 + 4 * t) := ⟨k.val + 1, by omega⟩
  have hk1_eq : (⟨(k.val + 1) % (11 + 4 * t), Nat.mod_lt _ (by omega)⟩ : Fin (11 + 4 * t)) = k1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hk1_eq]
  have hk1v : k1.val = k.val + 1 := rfl
  by_cases h1 : k.val < 5
  · rw [redLongMap_seg1 (by omega), redLongMap_seg1 (by dsimp [k1]; omega)]
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 by omega) with
      hk | hk | hk | hk | hk
    · have hi0 : (⟨k.val, by omega⟩ : Fin 6) = 0 := by ext; simp [hk]
      have hi1 : (⟨k1.val, by dsimp [k1]; omega⟩ : Fin 6) = 1 := by ext; dsimp [k1]; omega
      rw [hi0, hi1]; rfl
    · have hi0 : (⟨k.val, by omega⟩ : Fin 6) = 1 := by ext; simp [hk]
      have hi1 : (⟨k1.val, by dsimp [k1]; omega⟩ : Fin 6) = 2 := by ext; dsimp [k1]; omega
      rw [hi0, hi1]; rfl
    · have hi0 : (⟨k.val, by omega⟩ : Fin 6) = 2 := by ext; simp [hk]
      have hi1 : (⟨k1.val, by dsimp [k1]; omega⟩ : Fin 6) = 3 := by ext; dsimp [k1]; omega
      rw [hi0, hi1]; rfl
    · have hi0 : (⟨k.val, by omega⟩ : Fin 6) = 3 := by ext; simp [hk]
      have hi1 : (⟨k1.val, by dsimp [k1]; omega⟩ : Fin 6) = 4 := by ext; dsimp [k1]; omega
      rw [hi0, hi1]; rfl
    · have hi0 : (⟨k.val, by omega⟩ : Fin 6) = 4 := by ext; simp [hk]
      have hi1 : (⟨k1.val, by dsimp [k1]; omega⟩ : Fin 6) = 5 := by ext; dsimp [k1]; omega
      rw [hi0, hi1]; rfl
  · by_cases h2 : k.val = 5
    · rw [redLongMap_seg1 (by omega), redLongMap_seg2 (by dsimp [k1]; omega) (by dsimp [k1]; omega)]
      have hi5 : (⟨k.val, by omega⟩ : Fin 6) = 5 := by ext; dsimp; omega
      rw [hi5]; simp [redPermFun, hk1v, h2]
    · by_cases h3 : k.val < 6 + 2 * t
      · rw [redLongMap_seg2 (by omega) h3]
        by_cases hev : (k.val - 6) % 2 = 0
        · rw [redLongMap_seg2 (by dsimp [k1]; omega) (by dsimp [k1]; omega)]
          have hodd : (k1.val - 6) % 2 ≠ 0 := by rw [hk1v]; omega
          have hdiv : (k1.val - 6) / 2 = (k.val - 6) / 2 := by rw [hk1v]; omega
          simp only [hev, ↓reduceIte, redPermFun, hodd, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
            true_and]
          exact hdiv.symm
        · by_cases hlt : k.val + 1 < 6 + 2 * t
          · rw [redLongMap_seg2 (by dsimp [k1]; omega) (by rw [hk1v]; exact hlt)]
            have hev' : (k1.val - 6) % 2 = 0 := by rw [hk1v]; omega
            have hdiv : (k.val - 6) / 2 + 1 = (k1.val - 6) / 2 := by rw [hk1v]; omega
            simp only [hev, ↓reduceIte, redPermFun, hev']
            split_ifs <;> [exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hdiv)); omega]
          · have hk6 : k1.val = 6 + 2 * t := by rw [hk1v]; omega
            rw [redLongMap_seg3a hk6]
            have hnot : ¬ (k.val - 6) / 2 + 1 < t := by omega
            simp [hev, redPermFun, hnot]
      · by_cases h4 : k.val = 6 + 2 * t
        · rw [redLongMap_seg3a h4, redLongMap_seg3b (by rw [hk1v]; omega)]; rfl
        · by_cases h5 : k.val = 7 + 2 * t
          · rw [redLongMap_seg3b h5, redLongMap_seg4 (by rw [hk1v]; omega) (by rw [hk1v]; omega)]
            have hz : k1.val - (8 + 2 * t) = 0 := by rw [hk1v]; omega
            simp [redPermFun, hz]
          · by_cases h6 : k.val < 8 + 4 * t
            · rw [redLongMap_seg4 (by omega) h6]
              by_cases hev : (k.val - (8 + 2 * t)) % 2 = 0
              · rw [redLongMap_seg4 (by rw [hk1v]; omega) (by rw [hk1v]; omega)]
                have hodd : (k1.val - (8 + 2 * t)) % 2 ≠ 0 := by rw [hk1v]; omega
                simp only [hev, ↓reduceIte, redPermFun, hodd, Sum.inr.injEq, Prod.mk.injEq,
                  Fin.ext_iff, true_and]
                rw [hk1v]; omega
              · by_cases hlt : k.val + 1 < 8 + 4 * t
                · rw [redLongMap_seg4 (by rw [hk1v]; omega) (by rw [hk1v]; exact hlt)]
                  have hev' : (k1.val - (8 + 2 * t)) % 2 = 0 := by rw [hk1v]; omega
                  have hsub : t - 1 - (k.val - (8 + 2 * t)) / 2 - 1 =
                      t - 1 - (k1.val - (8 + 2 * t)) / 2 := by rw [hk1v]; omega
                  simp only [hev, ↓reduceIte, redPermFun, hev']
                  split_ifs <;> [omega; exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hsub))]
                · have hk8 : k1.val = 8 + 4 * t := by rw [hk1v]; omega
                  rw [redLongMap_seg5 (by rw [hk1v]; omega)]
                  have hz : t - 1 - (k.val - (8 + 2 * t)) / 2 = 0 := by omega
                  have hi : (⟨k1.val - (8 + 4 * t), by omega⟩ : Fin 3) = 0 := by
                    ext; dsimp; omega
                  simp [hev, redPermFun, hz, hi]
            · rw [redLongMap_seg5 (by omega), redLongMap_seg5 (by rw [hk1v]; omega)]
              rcases (show k.val = 8 + 4 * t ∨ k.val = 9 + 4 * t by omega) with hk | hk
              · have hi₁ : (⟨k.val - (8 + 4 * t), by omega⟩ : Fin 3) = 0 := by ext; dsimp; omega
                have hi₂ : (⟨k1.val - (8 + 4 * t), by omega⟩ : Fin 3) = 1 := by
                  ext; dsimp [k1]; omega
                rw [hi₁, hi₂]; rfl
              · have hi₁ : (⟨k.val - (8 + 4 * t), by omega⟩ : Fin 3) = 1 := by ext; dsimp; omega
                have hi₂ : (⟨k1.val - (8 + 4 * t), by omega⟩ : Fin 3) = 2 := by
                  ext; dsimp [k1]; omega
                rw [hi₁, hi₂]; rfl

public section

/-- For every `t ≥ 1`, `repairedRed4t t` is isomorphic to `twoFactor [3, 3, 11 + 4 * t]`. -/
theorem erratum_L373_red_iso_twoFactor {t : ℕ} (ht : 1 ≤ t) :
    Nonempty (twoFactor [3, 3, 11 + 4 * t] ≃g repairedRed4t t) := by
  let σ₁ : Fin 3 → Fin 17 ⊕ (Fin 4 × Fin t) := ![Sum.inl 3, Sum.inl 13, Sum.inl 15]
  let σ₂ : Fin 3 → Fin 17 ⊕ (Fin 4 × Fin t) := ![Sum.inl 9, Sum.inl 12, Sum.inl 14]
  let f : Fin 3 ⊕ (Fin 3 ⊕ Fin (11 + 4 * t)) → Fin 17 ⊕ (Fin 4 × Fin t) :=
    Sum.elim σ₁ (Sum.elim σ₂ (redLongMap t))
  have hdisj_σ : ∀ (σ : Fin 3 → Fin 17 ⊕ (Fin 4 × Fin t)),
      (∀ i, redLongInv t (σ i) = none) → ∀ i k, σ i ≠ redLongMap t k := by
    intro σ hσ i k h
    have hnone := hσ i
    rw [h, redLongInv_left] at hnone
    cases hnone
  have hinj : Function.Injective f := by
    rintro (a | (a | a)) (b | (b | b)) h
    · fin_cases a <;> fin_cases b <;> simp [f, σ₁] at h ⊢
    · fin_cases a <;> fin_cases b <;> simp [f, σ₁, σ₂] at h
    · exact absurd h (hdisj_σ σ₁ (fun i ↦ by fin_cases i <;> rfl) a b)
    · fin_cases a <;> fin_cases b <;> simp [f, σ₁, σ₂] at h
    · fin_cases a <;> fin_cases b <;> simp [f, σ₂] at h ⊢
    · exact absurd h (hdisj_σ σ₂ (fun i ↦ by fin_cases i <;> rfl) a b)
    · exact absurd h.symm (hdisj_σ σ₁ (fun i ↦ by fin_cases i <;> rfl) b a)
    · exact absurd h.symm (hdisj_σ σ₂ (fun i ↦ by fin_cases i <;> rfl) b a)
    · exact congrArg (Sum.inr ∘ Sum.inr) (redLongMap_inj t h)
  have hstep : ∀ x, redPermFun t ht (f x) = f (match x with
      | Sum.inl i => Sum.inl (i + 1)
      | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (i + 1))
      | Sum.inr (Sum.inr k) =>
        Sum.inr (Sum.inr ⟨(k.val + 1) % (11 + 4 * t), Nat.mod_lt _ (by omega)⟩)) := by
    rintro (i | (i | k))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · exact redLongMap_step t ht k
  let eEquiv : Fin 3 ⊕ (Fin 3 ⊕ Fin (11 + 4 * t)) ≃ Fin 17 ⊕ (Fin 4 × Fin t) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp; omega⟩)
  let eSum : (SimpleGraph.cycleGraph 3 ⊕g
      (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph (11 + 4 * t))) ≃g
      repairedRed4t t :=
    { toEquiv := eEquiv
      map_rel_iff' {x y} := by
        change (repairedRed4t t).Adj (f x) (f y) ↔ _
        rw [redPermFun_adj_iff t ht (f x) (f y), hstep x, hstep y, hinj.eq_iff.ne]
        rcases x with i₁ | (i₁ | k₁) <;> rcases y with i₂ | (i₂ | k₂)
        · simp only [sum_adj_inl, cycleGraph_three_eq_top, top_adj, hinj.eq_iff, Sum.inl.injEq]
          fin_cases i₁ <;> fin_cases i₂ <;> simp
        · simp [hinj.eq_iff]
        · simp [hinj.eq_iff]
        · simp [hinj.eq_iff]
        · simp only [sum_adj_inr, sum_adj_inl, cycleGraph_three_eq_top, top_adj,
            hinj.eq_iff, Sum.inr.injEq, Sum.inl.injEq]
          fin_cases i₁ <;> fin_cases i₂ <;> simp
        · simp [hinj.eq_iff]
        · simp [hinj.eq_iff]
        · simp [hinj.eq_iff]
        · have h11 : 3 ≤ 11 + 4 * t := by omega
          rw [sum_adj_inr, sum_adj_inr, cycleGraph_adj_iff_succ_mod h11 k₁ k₂]
          simp [hinj.eq_iff] }
  exact ⟨(Iso.sumCongr Iso.refl (twoFactorPairIso 3 (11 + 4 * t))).trans eSum⟩

end

end Erratum6L373

section Erratum7L205

public section

/-- None of `C₃ ∪ 2C₅`, `C₃ ∪ C₅ ∪ C₆`, `C₃ ∪ 2C₆`, and `C₄ ∪ 2C₆` admits a split into two
nonempty sub-2-factors that both have three-copy packings. -/
theorem erratum_L205_no_packing_split {L L₁ L₂ : List ℕ}
    (hL : L = [3, 5, 5] ∨ L = [3, 5, 6] ∨ L = [3, 6, 6] ∨ L = [4, 6, 6])
    (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []) (hperm : (L₁ ++ L₂).Perm L) :
    ¬ (HasThreePacking (twoFactor L₁) ∧ HasThreePacking (twoFactor L₂)) := by
  rintro ⟨hp₁, hp₂⟩
  have hlen : L₁.length + L₂.length = 3 := by
    have h₁ := hperm.length_eq
    rw [List.length_append] at h₁
    rcases hL with rfl | rfl | rfl | rfl <;> exact h₁
  have hpos₁ : 0 < L₁.length := List.length_pos_of_ne_nil hne₁
  have hpos₂ : 0 < L₂.length := List.length_pos_of_ne_nil hne₂
  have hmem : ∀ c ∈ L, 3 ≤ c ∧ c ≤ 6 := fun c hc ↦ by
    rcases hL with rfl | rfl | rfl | rfl <;> simp at hc <;> omega
  have hsingle : ∀ (c : ℕ), [c].Perm L₁ ∨ [c].Perm L₂ → c ∈ L → False := by
    intro c hpc hcL
    have hc_b := hmem c hcL
    have hno : ¬ HasThreePacking (twoFactor [c]) :=
      not_hasThreePacking_cycle_three_to_six hc_b.1 hc_b.2
    rcases hpc with hp | hp
    · obtain ⟨e⟩ := twoFactor_iso_of_perm hp
      exact hno ((hasThreePacking_congr e).mpr hp₁)
    · obtain ⟨e⟩ := twoFactor_iso_of_perm hp
      exact hno ((hasThreePacking_congr e).mpr hp₂)
  rcases (show L₁.length = 1 ∨ L₂.length = 1 by omega) with hl1 | hl2
  · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hl1
    rw [hc] at hperm
    exact hsingle c (Or.inl (hc ▸ List.Perm.refl _)) (hperm.subset (by simp))
  · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hl2
    rw [hc] at hperm
    exact hsingle c (Or.inr (hc ▸ List.Perm.refl _)) (hperm.subset (by simp))

end

end Erratum7L205

end Papers.arxiv_2403_11721

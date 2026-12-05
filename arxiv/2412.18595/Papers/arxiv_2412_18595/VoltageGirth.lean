module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import Papers.arxiv_2412_18595.BlockDecomposition
public import Papers.arxiv_2412_18595.Operations

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Girth Cubic Voltage Covers, Schmeichel's Theorem, and Degree Reduction

This module formalizes the first two stages of the proof of Section 4, Theorem 4.1
(`\label{notbounded}`, `ml1p.tex` L680–693) of `arXiv:2412.18595v1` (*The basis number of 1-planar
graphs*) under standard Lean axioms:

1. **Iterated $\mathbb{Z}_2^E$ voltage covers and Schmeichel's theorem (`ml1p.tex` L687)**:
   * `zmodTwoVoltageCover`, `zmodTwoVoltageProj`, `degree_zmodTwoVoltageCover`,
     `isRegularOfDegree_zmodTwoVoltageCover`, and girth doubling
     `two_mul_egirth_le_zmodTwoVoltageCover`.
   * `CubicVoltageLevel`, `cubicVoltageTower`, `CubicHighGirthVert`, `cubicHighGirthGraph`,
     `isRegularOfDegree_cubicHighGirthGraph`, `egirth_cubicHighGirthGraph_ge`,
     `two_pow_lt_basisNumber_of_isRegularOfDegree_three`,
     `two_pow_lt_basisNumber_cubicHighGirthGraph`, and `schmeichel_exists_basisNumber_ge`.
2. **Vertex-splitting degree reduction to $\Delta(G') \le 3$ (`ml1p.tex` L689–690)**:
   * `basisNumber_le_one_of_maxDegree_le_two`, `splitVertex`, and
     `exists_maxDegree_le_three_basisNumber_ge`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4,
Theorem 4.1 `\label{notbounded}`, L687–690).

-/

public section

open Function Set SimpleGraph
open scoped Sym2

namespace Papers.arxiv_2412_18595

universe u

/-! ### 1. Iterated $\mathbb{Z}_2^E$ Voltage Covers and Schmeichel's Theorem (`ml1p.tex` L687) -/

section VoltageCover

/-- The **$\mathbb{Z}_2^E$ voltage cover** of a finite simple graph `H : SimpleGraph W`, with
vertex set `W × (H.edgeFinset → ZMod 2)`, connecting `(u, x)` and `(v, y)` whenever `H.Adj u v`
and `y = x + Pi.single ⟨s(u, v), _⟩ 1`. -/
@[expose]
def zmodTwoVoltageCover {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : SimpleGraph (W × (H.edgeFinset → ZMod 2)) where
  Adj p q := ∃ h : H.Adj p.1 q.1,
    q.2 = p.2 + Pi.single (M := fun _ ↦ ZMod 2) ⟨s(p.1, q.1), H.mem_edgeFinset.mpr h⟩ 1
  symm := ⟨fun p q ⟨h, hq⟩ ↦ by
    refine ⟨h.symm, ?_⟩
    have hedge : (⟨s(q.1, p.1), H.mem_edgeFinset.mpr h.symm⟩ : H.edgeFinset) =
        ⟨s(p.1, q.1), H.mem_edgeFinset.mpr h⟩ := Subtype.ext Sym2.eq_swap
    rw [hedge, hq]
    ext e
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
  loopless := ⟨fun p ⟨h, _⟩ ↦ h.ne rfl⟩

/-- Decidability of adjacency in `zmodTwoVoltageCover H`. -/
instance instDecidableRelZmodTwoVoltageCoverAdj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : DecidableRel (zmodTwoVoltageCover H).Adj :=
  fun p q ↦
    if h : H.Adj p.1 q.1 then
      decidable_of_iff
        (q.2 = p.2 + Pi.single (M := fun _ ↦ ZMod 2) ⟨s(p.1, q.1), H.mem_edgeFinset.mpr h⟩ 1)
        ⟨fun heq ↦ ⟨h, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩
    else
      isFalse fun ⟨h', _⟩ ↦ h h'

/-- Projection graph homomorphism `zmodTwoVoltageCover H →g H` forgetting the fiber coordinate. -/
@[expose]
def zmodTwoVoltageProj {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : zmodTwoVoltageCover H →g H where
  toFun := Prod.fst
  map_rel' h := h.1

@[simp]
theorem zmodTwoVoltageProj_apply {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (p : W × (H.edgeFinset → ZMod 2)) :
    zmodTwoVoltageProj H p = p.1 := rfl

/-- `zmodTwoVoltageCover H` preserves the degree of every vertex `(u, x)`. -/
theorem degree_zmodTwoVoltageCover {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (u : W) (x : H.edgeFinset → ZMod 2) :
    (zmodTwoVoltageCover H).degree (u, x) = H.degree u := by
  rw [← (zmodTwoVoltageCover H).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (H.mem_neighborFinset _ _).mpr
      (((zmodTwoVoltageCover H).mem_neighborFinset _ _).mp hp).1)
    (fun p₁ hp₁ p₂ hp₂ hfst ↦ ?_)
    (fun v hv ↦ ?_)
  · obtain ⟨h₁, heq₁⟩ := ((zmodTwoVoltageCover H).mem_neighborFinset _ _).mp hp₁
    obtain ⟨h₂, heq₂⟩ := ((zmodTwoVoltageCover H).mem_neighborFinset _ _).mp hp₂
    refine Prod.ext hfst ?_
    have hedge : (⟨s(u, p₁.1), H.mem_edgeFinset.mpr h₁⟩ : H.edgeFinset) =
        ⟨s(u, p₂.1), H.mem_edgeFinset.mpr h₂⟩ := Subtype.ext (congrArg (s(u, ·)) hfst)
    rw [heq₁, heq₂, hedge]
  · have huv : H.Adj u v := (H.mem_neighborFinset _ _).mp hv
    exact ⟨(v, x + Pi.single ⟨s(u, v), H.mem_edgeFinset.mpr huv⟩ (1 : ZMod 2)),
      ((zmodTwoVoltageCover H).mem_neighborFinset _ _).mpr ⟨huv, rfl⟩, rfl⟩

/-- `zmodTwoVoltageCover H` preserves `d`-regularity. -/
theorem isRegularOfDegree_zmodTwoVoltageCover {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) :
    (zmodTwoVoltageCover H).IsRegularOfDegree d :=
  fun ⟨u, x⟩ ↦ (degree_zmodTwoVoltageCover H u x).trans (hreg u)

private lemma zmodTwoVoltageCover_eq_of_backtrack {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {p r s : W × (H.edgeFinset → ZMod 2)}
    (h₁ : (zmodTwoVoltageCover H).Adj p r) (h₂ : (zmodTwoVoltageCover H).Adj r s)
    (heq : s(p.1, r.1) = s(r.1, s.1)) : p = s := by
  obtain ⟨hadj₁, hr₂⟩ := h₁
  obtain ⟨hadj₂, hs₂⟩ := h₂
  have hp1 : p.1 = s.1 := by
    rcases Sym2.eq_iff.mp heq with ⟨hpr, _⟩ | ⟨hps, _⟩
    · exact (hadj₁.ne hpr).elim
    · exact hps
  refine Prod.ext hp1 ?_
  have hedge : (⟨s(r.1, s.1), H.mem_edgeFinset.mpr hadj₂⟩ : H.edgeFinset) =
      ⟨s(p.1, r.1), H.mem_edgeFinset.mpr hadj₁⟩ := by
    apply Subtype.ext
    change s(r.1, s.1) = s(p.1, r.1)
    rw [hp1, Sym2.eq_swap]
  rw [hs₂, hr₂, hedge]
  ext e
  simp only [Pi.add_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma zmodTwoVoltageCover_isChain_edges_map {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : W × (H.edgeFinset → ZMod 2)} (w : (zmodTwoVoltageCover H).Walk p q),
      (∀ i : ℕ, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2)) →
      List.IsChain (· ≠ ·) (w.map (zmodTwoVoltageProj H)).edges
  | _, _, .nil, _ => .nil
  | _, _, .cons _ .nil, _ => .singleton _
  | _, _, .cons (u := p) (v := r) h₁ (.cons (v := s) h₂ rest), hvert => by
    have hrec : List.IsChain (· ≠ ·)
        ((SimpleGraph.Walk.cons h₂ rest).map (zmodTwoVoltageProj H)).edges :=
      zmodTwoVoltageCover_isChain_edges_map (.cons h₂ rest) fun i hi ↦ by
        have hstep := hvert (i + 1) (by
          simp only [SimpleGraph.Walk.length_cons] at hi ⊢
          omega)
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hstep
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons] at hrec
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons]
    refine List.IsChain.cons_cons ?_ hrec
    intro heq
    have hps : p = s := zmodTwoVoltageCover_eq_of_backtrack h₁ h₂ heq
    have h02 := hvert 0 (by simp)
    exact h02 (by simpa using hps)

private lemma getElem_support_eq_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.support.length),
      w.support[i] = w.getVert i
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, i + 1, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ rest, i + 1, hi => by
    simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ,
      SimpleGraph.Walk.getVert_cons_succ]
    exact getElem_support_eq_getVert rest i (by simpa using hi)

private lemma isCycle_getVert_ne_add_two {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (i : ℕ) (hi : i + 2 ≤ c.length) :
    c.getVert i ≠ c.getVert (i + 2) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have htail_len : c.support.tail.length = c.length := by simp
  have htail_get : ∀ k : ℕ, (hk : k < c.length) →
      c.support.tail[k]'(by omega) = c.getVert (k + 1) := fun k hk ↦ by
    cases c with
    | nil => simp at hk
    | cons _ rest =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.getVert_cons_succ]
      exact getElem_support_eq_getVert rest k (by
        rw [rest.length_support]
        simp only [SimpleGraph.Walk.length_cons] at hk
        omega)
  by_cases hi0 : i = 0
  · subst hi0
    have h0_eq : c.getVert 0 = c.getVert c.length := by simp
    rw [h0_eq]
    have h1 : c.support.tail[c.length - 1]'(by omega) = c.getVert c.length := by
      have := htail_get (c.length - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ c.length)] at this
    have h2 : c.support.tail[1]'(by omega) = c.getVert 2 := htail_get 1 (by omega)
    rw [← h1, ← h2]
    intro heq
    have hidx := (hc.support_nodup.getElem_inj_iff
      (i := c.length - 1) (j := 1) (hi := by omega) (hj := by omega)).mp heq
    omega
  · have h1 : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      have := htail_get (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
    have h2 : c.support.tail[i + 1]'(by omega) = c.getVert (i + 2) :=
      htail_get (i + 1) (by omega)
    rw [← h1, ← h2]
    intro heq
    have hidx := (hc.support_nodup.getElem_inj_iff
      (i := i - 1) (j := i + 1) (hi := by omega) (hj := by omega)).mp heq
    omega

private lemma zmodTwoVoltageCover_snd_walk {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : W × (H.edgeFinset → ZMod 2)} (w : (zmodTwoVoltageCover H).Walk p q)
      (e : H.edgeFinset),
      q.2 e = p.2 e + (((w.map (zmodTwoVoltageProj H)).edges.count e.1 : ℕ) : ZMod 2)
  | _, _, .nil, _ => by simp
  | _, _, .cons (u := p) (v := r) h rest, e => by
    have hadj : H.Adj p.1 r.1 := h.1
    have hr2 : r.2 = p.2 + Pi.single (M := fun _ ↦ ZMod 2)
        ⟨s(p.1, r.1), H.mem_edgeFinset.mpr hadj⟩ 1 := h.2
    rw [zmodTwoVoltageCover_snd_walk rest e, hr2, SimpleGraph.Walk.map_cons,
      SimpleGraph.Walk.edges_cons, Pi.add_apply]
    change p.2 e +
        Pi.single (M := fun _ ↦ ZMod 2) ⟨s(p.1, r.1), H.mem_edgeFinset.mpr hadj⟩ 1 e +
        (((rest.map (zmodTwoVoltageProj H)).edges.count e.1 : ℕ) : ZMod 2) =
      p.2 e +
        (((s(p.1, r.1) :: (rest.map (zmodTwoVoltageProj H)).edges).count e.1 : ℕ) : ZMod 2)
    by_cases he : e = ⟨s(p.1, r.1), H.mem_edgeFinset.mpr hadj⟩
    · rw [he, Pi.single_eq_same]
      change p.2 ⟨s(p.1, r.1), H.mem_edgeFinset.mpr hadj⟩ + 1 +
          (((rest.map (zmodTwoVoltageProj H)).edges.count s(p.1, r.1) : ℕ) : ZMod 2) =
        p.2 ⟨s(p.1, r.1), H.mem_edgeFinset.mpr hadj⟩ +
          (((s(p.1, r.1) :: (rest.map (zmodTwoVoltageProj H)).edges).count s(p.1, r.1) : ℕ) :
            ZMod 2)
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · have he1 : s(p.1, r.1) ≠ e.1 := fun hEq ↦ he (Subtype.ext hEq.symm)
      rw [Pi.single_eq_of_ne he, List.count_cons_of_ne he1, add_zero]

private lemma sum_toFinset_count_eq_length {α : Type*} [DecidableEq α] :
    ∀ l : List α, (∑ x ∈ l.toFinset, l.count x) = l.length
  | [] => by simp
  | a :: l => by
    by_cases ha : a ∈ l.toFinset
    · have hto : (a :: l).toFinset = l.toFinset := by
        ext x; simp only [List.toFinset_cons, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun hxa ↦ hxa ▸ ha) id, Or.inr⟩
      have hrest : (∑ x ∈ l.toFinset.erase a, (a :: l).count x) =
          ∑ x ∈ l.toFinset.erase a, l.count x :=
        Finset.sum_congr rfl fun x hx ↦ List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm
      have hsum_l : l.count a + ∑ x ∈ l.toFinset.erase a, l.count x = l.length := by
        rw [Finset.add_sum_erase l.toFinset (fun x ↦ l.count x) ha]
        exact sum_toFinset_count_eq_length l
      rw [hto, ← Finset.add_sum_erase _ _ ha, List.count_cons_self, hrest, List.length_cons]
      omega
    · rw [List.toFinset_cons, Finset.sum_insert ha, List.count_cons_self,
        List.count_eq_zero.mpr (List.mem_toFinset.not.mp ha)]
      have hrest : (∑ x ∈ l.toFinset, (a :: l).count x) = ∑ x ∈ l.toFinset, l.count x :=
        Finset.sum_congr rfl fun x hx ↦
          List.count_cons_of_ne fun hax ↦ ha (by rwa [hax])
      rw [hrest, sum_toFinset_count_eq_length l, List.length_cons]
      omega

/-- **Girth doubling for the $\mathbb{Z}_2^E$ voltage cover**:
`2 * H.egirth ≤ (zmodTwoVoltageCover H).egirth`. -/
theorem two_mul_egirth_le_zmodTwoVoltageCover {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.egirth ≤ (zmodTwoVoltageCover H).egirth := by
  rw [SimpleGraph.le_egirth]
  intro p₀ C' hC'
  let W₀ : H.Walk p₀.1 p₀.1 := C'.map (zmodTwoVoltageProj H)
  have hchain : List.IsChain (· ≠ ·) W₀.edges :=
    zmodTwoVoltageCover_isChain_edges_map C' (isCycle_getVert_ne_add_two hC')
  let H' : SimpleGraph W := H ⊓ SimpleGraph.fromEdgeSet {e | e ∈ W₀.edges}
  have hle : H' ≤ H := inf_le_left
  have hp_mem : ∀ e ∈ W₀.edges, e ∈ H'.edgeSet := fun e he ↦ by
    have heH : e ∈ H.edgeSet := W₀.edges_subset_edgeSet he
    induction e using Sym2.ind with | _ a b =>
    exact ⟨heH, he, H.ne_of_adj heH⟩
  let W' : H'.Walk p₀.1 p₀.1 := W₀.transfer H' hp_mem
  have hnot_acyc : ¬ H'.IsAcyclic := fun hA ↦ by
    have hpath : W'.IsPath :=
      (hA.isPath_iff_isChain W').mpr (by simpa [W'] using hchain)
    have hnil : W'.Nil := hpath.nil_iff_eq.mpr rfl
    have hlen0 : W'.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
    have hlen3 : 3 ≤ W'.length := by
      have h1 : W'.length = W₀.length := W₀.length_transfer hp_mem
      have h2 : W₀.length = C'.length := C'.length_map (zmodTwoVoltageProj H)
      rw [h1, h2]
      exact hC'.three_le_length
    omega
  obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  have heg_le_c : H.egirth ≤ (c.length : ℕ∞) := by
    simpa using (hc.mapLe hle).egirth_le_length
  have hc_sub : c.edges.toFinset ⊆ W₀.edges.toFinset := fun e he ↦ by
    have heH' : e ∈ H'.edgeSet := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
    induction e using Sym2.ind with | _ a b =>
    exact List.mem_toFinset.mpr heH'.2.1
  have hc_len : c.length ≤ W₀.edges.toFinset.card := by
    have hcard : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
    rw [← hcard]
    exact Finset.card_le_card hc_sub
  have heg_le_S : H.egirth ≤ (W₀.edges.toFinset.card : ℕ∞) :=
    heg_le_c.trans (ENat.natCast_le_natCast.mpr hc_len)
  have htwo_mul_S : 2 * W₀.edges.toFinset.card ≤ C'.length := by
    have hge2 : ∀ e ∈ W₀.edges.toFinset, 2 ≤ W₀.edges.count e := fun e he ↦ by
      have he_mem : e ∈ W₀.edges := List.mem_toFinset.mp he
      have he_pos : 0 < W₀.edges.count e := List.count_pos_iff.mpr he_mem
      have heH : e ∈ H.edgeFinset := H.mem_edgeFinset.mpr (W₀.edges_subset_edgeSet he_mem)
      have hsnd : p₀.2 ⟨e, heH⟩ = p₀.2 ⟨e, heH⟩ + ((W₀.edges.count e : ℕ) : ZMod 2) :=
        zmodTwoVoltageCover_snd_walk C' ⟨e, heH⟩
      have hcast0 : ((W₀.edges.count e : ℕ) : ZMod 2) = 0 := by
        have h := congrArg (fun z ↦ z - p₀.2 ⟨e, heH⟩) hsnd
        simpa only [sub_self, add_sub_cancel_left] using h.symm
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff_even (n := W₀.edges.count e)).mp hcast0
      omega
    calc 2 * W₀.edges.toFinset.card
        = ∑ _e ∈ W₀.edges.toFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ W₀.edges.toFinset, W₀.edges.count e := Finset.sum_le_sum hge2
      _ = W₀.edges.length := sum_toFinset_count_eq_length W₀.edges
      _ = C'.length := by rw [SimpleGraph.Walk.length_edges]; exact C'.length_map _
  calc 2 * H.egirth
      ≤ 2 * (W₀.edges.toFinset.card : ℕ∞) := by gcongr
    _ = ((2 * W₀.edges.toFinset.card : ℕ) : ℕ∞) := by norm_cast
    _ ≤ (C'.length : ℕ∞) := ENat.natCast_le_natCast.mpr htwo_mul_S

/-- Bundled level of the iterated $\mathbb{Z}_2^E$ voltage-cover tower starting from $K_4$. -/
structure CubicVoltageLevel where
  /-- Vertex type. -/
  V : Type
  /-- Finiteness of `V`. -/
  instFintype : Fintype V
  /-- Decidable equality on `V`. -/
  instDecEq : DecidableEq V
  /-- Nonemptiness of `V`. -/
  instNonempty : Nonempty V
  /-- Graph on `V`. -/
  G : SimpleGraph V
  /-- Decidable adjacency of `G`. -/
  instDecAdj : DecidableRel G.Adj

/-- Recursive tower of iterated $\mathbb{Z}_2^E$ voltage covers starting from $K_4$. -/
@[expose]
def cubicVoltageTower : ℕ → CubicVoltageLevel
  | 0 =>
    { V := Fin 4
      instFintype := inferInstance
      instDecEq := inferInstance
      instNonempty := ⟨0⟩
      G := completeGraph (Fin 4)
      instDecAdj := inferInstance }
  | r + 1 =>
    let T := cubicVoltageTower r
    let _ := T.instFintype
    let _ := T.instDecEq
    let _ := T.instNonempty
    let _ := T.instDecAdj
    { V := T.V × (T.G.edgeFinset → ZMod 2)
      instFintype := inferInstance
      instDecEq := inferInstance
      instNonempty := ⟨(Classical.arbitrary T.V, 0)⟩
      G := zmodTwoVoltageCover T.G
      instDecAdj := inferInstance }

/-- Vertex type of the `r`-th iterated $\mathbb{Z}_2^E$ voltage cover of $K_4$. -/
abbrev CubicHighGirthVert (r : ℕ) : Type := (cubicVoltageTower r).V

/-- Finite vertex instance on `CubicHighGirthVert r`. -/
instance instFintypeCubicHighGirthVert (r : ℕ) : Fintype (CubicHighGirthVert r) :=
  (cubicVoltageTower r).instFintype

/-- Decidable vertex equality on `CubicHighGirthVert r`. -/
instance instDecidableEqCubicHighGirthVert (r : ℕ) : DecidableEq (CubicHighGirthVert r) :=
  (cubicVoltageTower r).instDecEq

/-- Nonemptiness of `CubicHighGirthVert r`. -/
instance instNonemptyCubicHighGirthVert (r : ℕ) : Nonempty (CubicHighGirthVert r) :=
  (cubicVoltageTower r).instNonempty

/-- The `r`-th iterated $\mathbb{Z}_2^E$ voltage cover of $K_4$, a `3`-regular graph of extended
girth at least `3 * 2 ^ r`. -/
abbrev cubicHighGirthGraph (r : ℕ) : SimpleGraph (CubicHighGirthVert r) :=
  (cubicVoltageTower r).G

/-- Decidable adjacency on `cubicHighGirthGraph r`. -/
instance instDecidableRelCubicHighGirthGraphAdj (r : ℕ) :
    DecidableRel (cubicHighGirthGraph r).Adj :=
  (cubicVoltageTower r).instDecAdj

/-- `cubicHighGirthGraph r` is `3`-regular for every `r : ℕ`. -/
theorem isRegularOfDegree_cubicHighGirthGraph (r : ℕ) :
    (cubicHighGirthGraph r).IsRegularOfDegree 3 := by
  induction r with
  | zero =>
    intro v
    rw [← (cubicHighGirthGraph 0).card_neighborFinset_eq_degree]
    have hset : (cubicHighGirthGraph 0).neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [Finset.mem_erase, ne_comm]
      rfl
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    rfl
  | succ r ih =>
    exact isRegularOfDegree_zmodTwoVoltageCover ih

/-- Extended girth lower bound `3 * 2 ^ r ≤ (cubicHighGirthGraph r).egirth`. -/
theorem egirth_cubicHighGirthGraph_ge (r : ℕ) :
    ((3 * 2 ^ r : ℕ) : ℕ∞) ≤ (cubicHighGirthGraph r).egirth := by
  induction r with
  | zero =>
    simpa using (cubicHighGirthGraph 0).three_le_egirth
  | succ r ih =>
    have hmul : ((3 * 2 ^ (r + 1) : ℕ) : ℕ∞) = 2 * ((3 * 2 ^ r : ℕ) : ℕ∞) := by
      norm_cast
      ring
    rw [hmul]
    calc 2 * ((3 * 2 ^ r : ℕ) : ℕ∞)
        ≤ 2 * (cubicHighGirthGraph r).egirth := by gcongr
      _ ≤ (cubicHighGirthGraph (r + 1)).egirth :=
            two_mul_egirth_le_zmodTwoVoltageCover (cubicHighGirthGraph r)

/-- Any nonempty finite `3`-regular graph `H` of extended girth at least `3 * 2 ^ r` satisfies
`2 ^ r < basisNumber H`. -/
theorem two_pow_lt_basisNumber_of_isRegularOfDegree_three {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    (hreg : H.IsRegularOfDegree 3) (hg : ((3 * 2 ^ r : ℕ) : ℕ∞) ≤ H.egirth) :
    2 ^ r < basisNumber H := by
  let _ : DecidableEq W := Classical.decEq W
  obtain ⟨B, hB⟩ := exists_isKBasis_basisNumber H
  have hdeg_sum : 2 * H.edgeFinset.card = 3 * Fintype.card W := by
    have hs := H.sum_degrees_eq_twice_card_edges
    have hreg_sum : (∑ v : W, H.degree v) = 3 * Fintype.card W := by
      simp [hreg.degree_eq, mul_comm]
    rw [hreg_sum] at hs
    exact hs.symm
  have hcomp_pos : 1 ≤ Nat.card H.ConnectedComponent := by
    obtain ⟨v₀⟩ := ‹Nonempty W›
    let _ : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk v₀⟩
    exact Nat.card_pos
  have hcyc_id := H.cyclomaticNumber_add_card_verts
  have htwo_cyc : Fintype.card W + 2 ≤ 2 * H.cyclomaticNumber := by omega
  have hgirth_mul := girth_mul_cyclomaticNumber_le_of_isKBasis hg hB
  have hcard_pos : 0 < Fintype.card W := Fintype.card_pos
  have hpow_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hineq : 3 * 2 ^ r * (Fintype.card W + 2) ≤ 3 * basisNumber H * Fintype.card W := by
    calc 3 * 2 ^ r * (Fintype.card W + 2)
        ≤ 3 * 2 ^ r * (2 * H.cyclomaticNumber) := Nat.mul_le_mul_left _ htwo_cyc
      _ = 2 * ((3 * 2 ^ r) * H.cyclomaticNumber) := by ring
      _ ≤ 2 * (basisNumber H * H.edgeFinset.card) := Nat.mul_le_mul_left 2 hgirth_mul
      _ = basisNumber H * (2 * H.edgeFinset.card) := by ring
      _ = 3 * basisNumber H * Fintype.card W := by rw [hdeg_sum]; ring
  by_contra! hle
  have hcontra : 3 * basisNumber H * Fintype.card W < 3 * 2 ^ r * (Fintype.card W + 2) := by
    have h1 : 3 * basisNumber H * Fintype.card W ≤ 3 * 2 ^ r * Fintype.card W := by
      nlinarith
    nlinarith
  omega

/-- Exponential basis-number growth along `cubicHighGirthGraph r`:
`2 ^ r < basisNumber (cubicHighGirthGraph r)`. -/
theorem two_pow_lt_basisNumber_cubicHighGirthGraph (r : ℕ) :
    2 ^ r < basisNumber (cubicHighGirthGraph r) :=
  two_pow_lt_basisNumber_of_isRegularOfDegree_three
    (isRegularOfDegree_cubicHighGirthGraph r)
    (egirth_cubicHighGirthGraph_ge r)

/-- Existence of finite connected simple graphs of arbitrarily large basis number (via cubic
graphs of arbitrarily high edge-girth, following Schmeichel 1981): for every `ℓ : ℕ`, there exists
a finite connected simple graph `G` with `ℓ ≤ basisNumber G`. -/
theorem schmeichel_exists_basisNumber_ge (ℓ : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ ℓ ≤ basisNumber G := by
  let H := cubicHighGirthGraph ℓ
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hne : (Finset.univ : Finset H.ConnectedComponent).Nonempty :=
    ⟨H.connectedComponentMk (Classical.arbitrary _), Finset.mem_univ _⟩
  obtain ⟨C, _, hC_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun D : H.ConnectedComponent ↦ basisNumber (H.induce D.supp))
  let _ : Fintype C.supp := Fintype.ofFinite C.supp
  let _ : DecidableRel (H.induce C.supp).Adj := Classical.decRel _
  refine ⟨C.supp, inferInstance, inferInstance, H.induce C.supp, inferInstance,
    C.connected_toSimpleGraph, ?_⟩
  have hsup := (basisNumber_eq_sup_connectedComponent H).trans hC_eq
  have hlt : ℓ < basisNumber H := Nat.lt_two_pow_self.trans
    (two_pow_lt_basisNumber_cubicHighGirthGraph ℓ)
  omega

end VoltageCover

/-! ### 2. Vertex-Splitting Degree Reduction to $\Delta(G') \le 3$ (`ml1p.tex` L689–690) -/

section DegreeReduction

private lemma basisNumber_le_one_of_connected_degree_le_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ w : W, H.degree w ≤ 2) : basisNumber H ≤ 1 := by
  let _ : DecidableEq W := Classical.decEq W
  have hsum : 2 * H.edgeFinset.card ≤ 2 * Fintype.card W := by
    calc 2 * H.edgeFinset.card
        = ∑ w : W, H.degree w := H.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _w : W, 2 := Finset.sum_le_sum fun w _ ↦ hdeg w
      _ = 2 * Fintype.card W := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcyc_id := hconn.cyclomaticNumber_add_card_verts
  have hcyc_le : H.cyclomaticNumber ≤ 1 := by omega
  obtain ⟨B, hB⟩ := exists_isKBasis_basisNumber H
  have hcard : B.card ≤ 1 := hB.1.card_eq ▸ hcyc_le
  exact basisNumber_le_iff_exists_isKBasis.mpr
    ⟨B, hB.1, fun e ↦ (Finset.card_filter_le B _).trans hcard⟩

/-- Any finite simple graph with `G.maxDegree ≤ 2` has `basisNumber G ≤ 1` (every connected
component has cyclomatic number at most `1`). -/
theorem basisNumber_le_one_of_maxDegree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 2) :
    basisNumber G ≤ 1 := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [basisNumber_eq_sup_connectedComponent G]
  refine Finset.sup_le fun C _ ↦ ?_
  let _ : Fintype C.supp := Fintype.ofFinite C.supp
  let _ : DecidableRel (G.induce C.supp).Adj := Classical.decRel _
  refine basisNumber_le_one_of_connected_degree_le_two C.connected_toSimpleGraph fun x ↦ ?_
  have hdeg_le : (G.induce C.supp).degree x ≤ G.degree x.1 := by
    rw [← (G.induce C.supp).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hsub : ((G.induce C.supp).neighborFinset x).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ G.neighborFinset x.1 := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      exact (G.mem_neighborFinset _ _).mpr (((G.induce C.supp).mem_neighborFinset _ _).mp hz)
    simpa using Finset.card_le_card hsub
  exact hdeg_le.trans ((G.degree_le_maxDegree x.1).trans hmax)

/-- Single-vertex splitting of `v : V` in `G : SimpleGraph V` along a neighbor subset
`N₀ ⊆ G.neighborFinset v`: `Sum.inl v` retains `N₀` and is joined by a new edge to `Sum.inr ()`,
which receives `G.neighborFinset v \ N₀`. -/
@[expose]
def splitVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (N₀ : Finset V) : SimpleGraph (V ⊕ Unit) where
  Adj
    | .inl a, .inl b => (a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨ (a = v ∧ b ∈ N₀ ∧ b ≠ v) ∨
        (b = v ∧ a ∈ N₀ ∧ a ≠ v)
    | .inl a, .inr () => a = v ∨ a ∈ G.neighborFinset v \ N₀
    | .inr (), .inl b => b = v ∨ b ∈ G.neighborFinset v \ N₀
    | .inr (), .inr () => False
  symm := ⟨by
    rintro (a | ⟨⟩) (b | ⟨⟩) h
    · rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hbv⟩ | ⟨hb, ha, hav⟩
      · exact Or.inl ⟨hb, ha, hab.symm⟩
      · exact Or.inr (Or.inr ⟨ha, hb, hbv⟩)
      · exact Or.inr (Or.inl ⟨hb, ha, hav⟩)
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | ⟨⟩) h
    · rcases h with ⟨_, _, haa⟩ | ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩
      · exact haa.ne rfl
      · exact hne rfl
      · exact hne rfl
    · exact h⟩

/-- Decidability of adjacency in `splitVertex G v N₀`. -/
instance instDecidableRelSplitVertexAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (N₀ : Finset V) :
    DecidableRel (splitVertex G v N₀).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  | .inl _, .inr () => inferInstanceAs (Decidable (_ ∨ _))
  | .inr (), .inl _ => inferInstanceAs (Decidable (_ ∨ _))
  | .inr (), .inr () => isFalse id

private def splitVertex_contract_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {N₀ : Finset V}
    (hsub : N₀ ⊆ G.neighborFinset v) :
    contractSimpleEdge (splitVertex G v N₀) (Sum.inl v) (Sum.inr ()) ≃g G := by
  let eV : {x : V ⊕ Unit // x ≠ Sum.inr ()} ≃ V :=
    { toFun | ⟨.inl a, _⟩ => a | ⟨.inr (), hne⟩ => (hne rfl).elim
      invFun := fun a ↦ ⟨Sum.inl a, Sum.inl_ne_inr⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with | inl a => rfl | inr u => cases u; exact (hx rfl).elim
      right_inv := fun _ ↦ rfl }
  refine
    { toEquiv := eV
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨a | ⟨⟩, hx⟩
        · rcases y with ⟨b | ⟨⟩, hy⟩
          · change G.Adj a b ↔
              (⟨Sum.inl a, hx⟩ : {x : V ⊕ Unit // x ≠ Sum.inr ()}) ≠ ⟨Sum.inl b, hy⟩ ∧
              ((splitVertex G v N₀).Adj (Sum.inl a) (Sum.inl b) ∨
                ((Sum.inl a : V ⊕ Unit) = Sum.inl v ∧
                  (splitVertex G v N₀).Adj (Sum.inr ()) (Sum.inl b)) ∨
                ((Sum.inl b : V ⊕ Unit) = Sum.inl v ∧
                  (splitVertex G v N₀).Adj (Sum.inr ()) (Sum.inl a)))
            simp only [ne_eq, Subtype.mk.injEq, Sum.inl.injEq, splitVertex,
              Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
            constructor
            · intro hadj; refine ⟨hadj.ne, ?_⟩
              by_cases hav : a = v
              · subst hav
                by_cases hbN : b ∈ N₀
                · exact Or.inl (Or.inr (Or.inl ⟨rfl, hbN, hadj.ne.symm⟩))
                · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨hadj, hbN⟩⟩)
              · by_cases hbv : b = v
                · subst hbv
                  by_cases haN : a ∈ N₀
                  · exact Or.inl (Or.inr (Or.inr ⟨rfl, haN, hadj.ne⟩))
                  · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hadj.symm, haN⟩⟩)
                · exact Or.inl (Or.inl ⟨hav, hbv, hadj⟩)
            · rintro ⟨hab, (⟨_, _, hadj⟩ | ⟨rfl, hbN, _⟩ | ⟨rfl, haN, _⟩) |
                ⟨rfl, rfl | ⟨hadj, _⟩⟩ | ⟨rfl, rfl | ⟨hadj, _⟩⟩⟩
              · exact hadj
              · exact (G.mem_neighborFinset _ _).mp (hsub hbN)
              · exact ((G.mem_neighborFinset _ _).mp (hsub haN)).symm
              · exact (hab rfl).elim
              · exact hadj
              · exact (hab rfl).elim
              · exact hadj.symm
          · exact (hy rfl).elim
        · exact (hx rfl).elim }

private lemma basisNumber_le_splitVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {N₀ : Finset V}
    (hsub : N₀ ⊆ G.neighborFinset v) :
    basisNumber G ≤ basisNumber (splitVertex G v N₀) := by
  have hadj : (splitVertex G v N₀).Adj (Sum.inl v) (Sum.inr ()) := Or.inl rfl
  have hno : ∀ x : V ⊕ Unit,
      ¬ ((splitVertex G v N₀).Adj (Sum.inl v) x ∧ (splitVertex G v N₀).Adj (Sum.inr ()) x) := by
    rintro (a | ⟨⟩) ⟨h1, h2⟩
    · have haN : a ∈ N₀ := by
        rcases h1 with ⟨hne, _⟩ | ⟨_, haN, _⟩ | ⟨rfl, _, hne⟩
        · exact (hne rfl).elim
        · exact haN
        · exact (hne rfl).elim
      rcases h2 with rfl | haDiff
      · exact (G.notMem_neighborFinset_self a) (hsub haN)
      · exact (Finset.mem_sdiff.mp haDiff).2 haN
    · exact h2
  rw [← basisNumber_congr (splitVertex_contract_iso G hsub)]
  exact basisNumber_contractSimpleEdge_le hadj hno

private lemma degree_splitVertex_inl_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a : V} {N₀ : Finset V}
    (hsub : N₀ ⊆ G.neighborFinset v) (hav : a ≠ v) :
    (splitVertex G v N₀).degree (Sum.inl a) = G.degree a := by
  rw [← (splitVertex G v N₀).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ match y with | .inl b => b | .inr () => v)
    (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_) (fun b hb ↦ ?_)
  · have hadj := ((splitVertex G v N₀).mem_neighborFinset _ _).mp hy
    rcases y with b | ⟨⟩
    · rcases hadj with ⟨_, _, hab⟩ | ⟨rfl, _⟩ | ⟨rfl, haN, _⟩
      · exact (G.mem_neighborFinset _ _).mpr hab
      · exact (hav rfl).elim
      · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (hsub haN)).symm
    · rcases hadj with rfl | haDiff
      · exact (hav rfl).elim
      · exact (G.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp haDiff).1).symm
  · have h₁ := ((splitVertex G v N₀).mem_neighborFinset _ _).mp hy₁
    have h₂ := ((splitVertex G v N₀).mem_neighborFinset _ _).mp hy₂
    rcases y₁ with b₁ | ⟨⟩ <;> rcases y₂ with b₂ | ⟨⟩
    · exact congrArg Sum.inl hEq
    · dsimp only at hEq; subst hEq
      have haN : a ∈ N₀ := by
        rcases h₁ with ⟨_, hne, _⟩ | ⟨rfl, _⟩ | ⟨_, haN, _⟩
        · exact (hne rfl).elim
        · exact (hav rfl).elim
        · exact haN
      rcases h₂ with rfl | haDiff
      · exact (hav rfl).elim
      · exact ((Finset.mem_sdiff.mp haDiff).2 haN).elim
    · dsimp only at hEq; subst hEq
      have haN : a ∈ N₀ := by
        rcases h₂ with ⟨_, hne, _⟩ | ⟨rfl, _⟩ | ⟨_, haN, _⟩
        · exact (hne rfl).elim
        · exact (hav rfl).elim
        · exact haN
      rcases h₁ with rfl | haDiff
      · exact (hav rfl).elim
      · exact ((Finset.mem_sdiff.mp haDiff).2 haN).elim
    · rfl
  · have hab : G.Adj a b := (G.mem_neighborFinset _ _).mp hb
    by_cases hbv : b = v
    · subst hbv
      by_cases haN : a ∈ N₀
      · exact ⟨Sum.inl b, ((splitVertex G b N₀).mem_neighborFinset _ _).mpr
          (Or.inr (Or.inr ⟨rfl, haN, hav⟩)), rfl⟩
      · exact ⟨Sum.inr (), ((splitVertex G b N₀).mem_neighborFinset _ _).mpr
          (Or.inr (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hab.symm, haN⟩)), rfl⟩
    · exact ⟨Sum.inl b, ((splitVertex G v N₀).mem_neighborFinset _ _).mpr
        (Or.inl ⟨hav, hbv, hab⟩), rfl⟩

private lemma degree_splitVertex_inl_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {N₀ : Finset V}
    (hsub : N₀ ⊆ G.neighborFinset v) :
    (splitVertex G v N₀).degree (Sum.inl v) = N₀.card + 1 := by
  rw [← (splitVertex G v N₀).card_neighborFinset_eq_degree]
  have hset : (splitVertex G v N₀).neighborFinset (Sum.inl v) =
      insert (Sum.inr ()) (N₀.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext y; rw [SimpleGraph.mem_neighborFinset]
    rcases y with b | ⟨⟩
    · simp only [splitVertex, ne_eq, not_true_eq_false, false_and, true_and, false_or,
        Finset.mem_insert, reduceCtorEq, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right]
      constructor
      · rintro (⟨hbN, _⟩ | ⟨rfl, hbN, _⟩) <;> exact hbN
      · intro hbN
        exact Or.inl ⟨hbN, fun hbv ↦ G.notMem_neighborFinset_self v (hbv ▸ hsub hbN)⟩
    · simp [splitVertex]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

private lemma degree_splitVertex_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {N₀ : Finset V}
    (hsub : N₀ ⊆ G.neighborFinset v) :
    (splitVertex G v N₀).degree (Sum.inr ()) = G.degree v - N₀.card + 1 := by
  rw [← (splitVertex G v N₀).card_neighborFinset_eq_degree]
  have hset : (splitVertex G v N₀).neighborFinset (Sum.inr ()) =
      insert (Sum.inl v) ((G.neighborFinset v \ N₀).map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext y; rw [SimpleGraph.mem_neighborFinset]
    rcases y with b | ⟨⟩ <;> simp [splitVertex]
  have hnotMem : (Sum.inl v : V ⊕ Unit) ∉
      (G.neighborFinset v \ N₀).map ⟨(Sum.inl : V → V ⊕ Unit), Sum.inl_injective⟩ := by
    simp [G.notMem_neighborFinset_self v]
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_map,
    Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, add_comm]

private lemma exists_maxDegree_le_three_aux :
    ∀ (m : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∑ x : V, (G.degree x - 3)) = m →
      ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V')
        (G' : SimpleGraph V') (_ : DecidableRel G'.Adj),
        G'.maxDegree ≤ 3 ∧ basisNumber G ≤ basisNumber G'
  | 0, V, _, G, _, hsum => by
    classical
    refine ⟨V, inferInstance, inferInstance, G, inferInstance,
      G.maxDegree_le_of_forall_degree_le 3 fun x ↦ ?_, le_rfl⟩
    have hx0 : G.degree x - 3 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum x (Finset.mem_univ x)
    omega
  | m + 1, V, _, G, _, hsum => by
    classical
    have hex : ∃ v : V, G.degree v - 3 ≠ 0 := by
      by_contra! hall
      have : (∑ x : V, (G.degree x - 3)) = 0 := Finset.sum_eq_zero fun x _ ↦ hall x
      omega
    obtain ⟨v, hv⟩ := hex
    obtain ⟨N₀, hsub, hcard2⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) (n := 2)
      (by rw [G.card_neighborFinset_eq_degree]; omega)
    let G₁ := splitVertex G v N₀
    have hpot : (∑ y : V ⊕ Unit, (G₁.degree y - 3)) = m := by
      have hU : (∑ u : Unit, (G₁.degree (Sum.inr u) - 3)) = G₁.degree (Sum.inr ()) - 3 := by
        simp
      rw [Fintype.sum_sum_type, hU]
      have hinl : (∑ a : V, (G₁.degree (Sum.inl a) - 3)) + (G.degree v - 3) =
          ∑ a : V, (G.degree a - 3) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
          ← Finset.sum_erase_add Finset.univ (fun a : V ↦ G.degree a - 3) (Finset.mem_univ v)]
        have hcongr : (∑ x ∈ Finset.univ.erase v, (G₁.degree (Sum.inl x) - 3)) =
            ∑ x ∈ Finset.univ.erase v, (G.degree x - 3) :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [degree_splitVertex_inl_of_ne G hsub (Finset.ne_of_mem_erase hx)]
        rw [hcongr, degree_splitVertex_inl_self G hsub, hcard2]; omega
      have hinr : G₁.degree (Sum.inr ()) - 3 = G.degree v - 4 := by
        rw [degree_splitVertex_inr G hsub, hcard2]; omega
      omega
    let eU : V ⊕ Unit ≃ V ⊕ PUnit.{u + 1} :=
      Equiv.sumCongr (Equiv.refl V) Equiv.punitEquivPUnit.symm
    let G₁' : SimpleGraph (V ⊕ PUnit.{u + 1}) := G₁.map eU.toEmbedding
    let hiso : G₁ ≃g G₁' := SimpleGraph.Iso.map eU G₁
    have hpot' : (∑ y : V ⊕ PUnit.{u + 1}, (G₁'.degree y - 3)) = m := by
      rw [← hpot]
      refine Fintype.sum_equiv eU.symm _ _ fun y ↦ ?_
      have hdeg := hiso.degree_eq (eU.symm y)
      have heval : hiso (eU.symm y) = y := eU.apply_symm_apply y
      rw [heval] at hdeg
      exact congrArg (· - 3) hdeg
    obtain ⟨V', _, _, G', _, hmax, hb⟩ := exists_maxDegree_le_three_aux m G₁' hpot'
    exact ⟨V', inferInstance, inferInstance, G', inferInstance, hmax,
      (basisNumber_le_splitVertex G hsub).trans ((basisNumber_congr hiso).le.trans hb)⟩

/-- **Vertex-splitting degree reduction**: for any finite simple graph `G`, repeatedly splitting
vertices of degree `≥ 4` into edges yields a finite simple graph `G'` in the same universe with
`G'.maxDegree ≤ 3` and `basisNumber G ≤ basisNumber G'` (and `G'.maxDegree = 3` whenever
`2 ≤ basisNumber G`). -/
theorem exists_maxDegree_le_three_basisNumber_ge {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V')
      (G' : SimpleGraph V') (_ : DecidableRel G'.Adj),
      G'.maxDegree ≤ 3 ∧ basisNumber G ≤ basisNumber G' ∧
        (2 ≤ basisNumber G → G'.maxDegree = 3) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨V', _, _, G', _, hmax, hb⟩ :=
    exists_maxDegree_le_three_aux (∑ x : V, (G.degree x - 3)) G rfl
  refine ⟨V', inferInstance, inferInstance, G', inferInstance, hmax, hb, fun h2 ↦ ?_⟩
  by_contra hne3
  have hb1 := basisNumber_le_one_of_maxDegree_le_two G' (by omega)
  omega

end DegreeReduction

end Papers.arxiv_2412_18595

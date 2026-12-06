module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Jonathan Chung, Vijay Ganesh,
   Albert Oliveras, "Extended Resolution Clause Learning via Dual Implication Points",
   arXiv:2406.14190, https://arxiv.org/abs/2406.14190, DOI:
   https://doi.org/10.46298/lmcs-22(2:23)2026. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Data.Finset.Card
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FinCases

/-!
# Two-Vertex Dominators (TVDs) in Directed Graphs

This module formalizes the graph-theoretic framework of Section 4.1 (`sec:algorithm`,
`main.tex:533-658`) of *Extended Resolution Clause Learning via Dual Implication Points*
(`arXiv:2406.14190`), built directly on `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`),
`Digraph.IsDipath`, `Digraph.InternallyDisjoint`, and `Digraph.IsVertexCut`
(`CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity`), and directed Menger's theorem
(`CslibFrontier.Algorithms.Lean.MaxFlow.Menger`).

## Main definitions

* `Papers.arxiv_2406_14190.internalVertices`: the internal vertices of a path (`main.tex:560`).
* `Papers.arxiv_2406_14190.PathsVertexDisjoint`: two paths sharing no internal vertices
  (`main.tex:561-562`).
* `Papers.arxiv_2406_14190.PathAvoids`: a path internally vertex-disjoint from both `πₐ` and
  `π_b` (`main.tex:563-564`).
* `Papers.arxiv_2406_14190.IsTVD`: a two-vertex dominator `{a, b}` separating `s` from `t`
  (`main.tex:540-543`).
* `Papers.arxiv_2406_14190.IsBypassed`: bypassed node on `πₐ` (`defiC`, `main.tex:616-621`).
* `Papers.arxiv_2406_14190.HasCrossingSeparator`: crossing separator between `a_i` and `b_j`
  (`defi`, `main.tex:623-629`).
* `Papers.arxiv_2406_14190.tvdIndicesLeft`, `Papers.arxiv_2406_14190.tvdIndicesRight`:
  the subsequences `a'_1, …, a'_{ℓ'}` and `b'_1, …, b'_{k'}` of internal nodes participating in at
  least one TVD (`main.tex:646-652`).

## Main results

* `Papers.arxiv_2406_14190.menger_three_paths_or_tvd`: Menger's theorem dichotomy for 2-connected
  terminals `s, t` (`main.tex:535-543`).
* `Papers.arxiv_2406_14190.tvd_mem_internal_paths`: every TVD `{u, v}` intersects the internal
  vertices of both internally vertex-disjoint `s`–`t` paths `πₐ` and `π_b`.
* `Papers.arxiv_2406_14190.tvd_iff_no_crossingSeparator_and_not_bypassed`: TVD property
  theorem (Section 4.1, `main.tex:631-636`) for arbitrary (possibly cyclic) directed graphs.
* `Papers.arxiv_2406_14190.tvd_interval_left`, `Papers.arxiv_2406_14190.tvd_interval_right`:
  the compact linear-size interval representation of all TVDs (`main.tex:644-658`).
* `Papers.arxiv_2406_14190.twoParallelPathsDigraph_isTVD`: explicit family with `m * n` TVDs on
  `m + n + 2` vertices (`main.tex:645-646`).
-/

public section

namespace Papers.arxiv_2406_14190

open Cslib.Algorithms.Lean.MaxFlow

section BasicDefs

variable {V : Type*}

/-- The internal vertices of a path `p`: all vertices other than its first and last vertices
(`main.tex:560-561`). -/
@[expose, nolint defsWithUnderscore] def internalVertices (p : List V) : List V :=
  p.tail.dropLast

/-- Two paths are vertex-disjoint if they share no internal vertices (`main.tex:561-562`). -/
@[expose, nolint defsWithUnderscore] def PathsVertexDisjoint (p q : List V) : Prop :=
  (internalVertices p).Disjoint (internalVertices q)

/-- A path `π` avoids `πₐ` and `π_b` if it is vertex-disjoint from both (`main.tex:563-564`). -/
@[expose, nolint defsWithUnderscore] def PathAvoids (πₐ π_b π : List V) : Prop :=
  PathsVertexDisjoint π πₐ ∧ PathsVertexDisjoint π π_b

/-- A single-edge path `[u, v]` has no internal vertices, hence avoids any pair of paths. -/
theorem pathAvoids_pair (πₐ π_b : List V) (u v : V) : PathAvoids πₐ π_b [u, v] :=
  ⟨fun _ h => by simp [internalVertices] at h, fun _ h => by simp [internalVertices] at h⟩

/-- A vertex `u` is a one-vertex dominator from `s` to `t` in `G` if every simple directed
`s`–`t` path passes through `u`. -/
@[expose, nolint defsWithUnderscore] def IsOneVertexDominator (G : Digraph V) (s t u : V) : Prop :=
  ∀ p, G.IsDipath s t p → u ∈ p

/-- A pair `{a, b}` of distinct vertices outside `{s, t}` is a Two-Vertex Dominator (TVD) from
`s` to `t` in `G` if every simple directed `s`–`t` path passes through `a` or `b`
(`main.tex:540-543`). -/
@[expose, nolint defsWithUnderscore] def IsTVD (G : Digraph V) (s t a b : V) : Prop :=
  a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t ∧ a ≠ b ∧ ∀ p, G.IsDipath s t p → a ∈ p ∨ b ∈ p

/-- Symmetry of the TVD relation in the pair `{a, b}`. -/
theorem IsTVD.symm {G : Digraph V} {s t a b : V} (h : IsTVD G s t a b) :
    IsTVD G s t b a :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.1.symm, fun p hp => (h.2.2.2.2.2 p hp).symm⟩

/-- Equivalence between `IsTVD G s t a b` and `{a, b}` being a 2-element `Digraph.IsVertexCut`. -/
theorem isTVD_iff_isVertexCut_pair [DecidableEq V] {G : Digraph V} {s t a b : V} :
    IsTVD G s t a b ↔ a ≠ b ∧ G.IsVertexCut s t {a, b} := by
  constructor
  · rintro ⟨has, hat, hbs, hbt, hab, hcut⟩
    refine ⟨hab, ?_, ?_, fun p hp => ?_⟩
    · simp [Ne.symm has, Ne.symm hbs]
    · simp [Ne.symm hat, Ne.symm hbt]
    · rcases hcut p hp with ha | hb
      · exact ⟨a, ha, by simp⟩
      · exact ⟨b, hb, by simp⟩
  · rintro ⟨hab, hs, ht, hcut⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs ht
    refine ⟨Ne.symm hs.1, Ne.symm ht.1, Ne.symm hs.2, Ne.symm ht.2, hab, fun p hp => ?_⟩
    obtain ⟨v, hvp, hvab⟩ := hcut p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvab
    rcases hvab with rfl | rfl
    · exact Or.inl hvp
    · exact Or.inr hvp

/-- A node `πₐ[i]` on `πₐ` is bypassed if there are indices `j < i < j'` and a simple directed
path `π` from `πₐ[j]` to `πₐ[j']` avoiding `πₐ` and `π_b` (`defiC`, `main.tex:616-621`). -/
@[expose, nolint defsWithUnderscore]
def IsBypassed (G : Digraph V) (πₐ π_b : List V) (i : ℕ) : Prop :=
  ∃ (j j' : ℕ) (hj : j < πₐ.length) (hj' : j' < πₐ.length),
    j < i ∧ i < j' ∧ ∃ π, G.IsDipath πₐ[j] πₐ[j'] π ∧ PathAvoids πₐ π_b π

/-- Two nodes `πₐ[i]` and `π_b[j]` have a crossing separator if there are `πₐ[i']` and `π_b[j']`
joined by a simple directed path `π` avoiding `πₐ` and `π_b` with either (a) `i' < i`, `j' > j`,
`π` from `πₐ[i']` to `π_b[j']`, or (b) `i' > i`, `j' < j`, `π` from `π_b[j']` to `πₐ[i']`
(`defi`, `main.tex:623-629`). -/
@[expose, nolint defsWithUnderscore]
def HasCrossingSeparator (G : Digraph V) (πₐ π_b : List V) (i j : ℕ) : Prop :=
  (∃ (i' j' : ℕ) (hi' : i' < πₐ.length) (hj' : j' < π_b.length),
    i' < i ∧ j < j' ∧ ∃ π, G.IsDipath πₐ[i'] π_b[j'] π ∧ PathAvoids πₐ π_b π) ∨
  (∃ (i' j' : ℕ) (hi' : i' < πₐ.length) (hj' : j' < π_b.length),
    i < i' ∧ j' < j ∧ ∃ π, G.IsDipath π_b[j'] πₐ[i'] π ∧ PathAvoids πₐ π_b π)

end BasicDefs

section ListAndPathHelpers

variable {V : Type*}

private theorem nodup_getElem_eq_iff {p : List V} (hp : p.Nodup) {i j : ℕ}
    (hi : i < p.length) (hj : j < p.length) (h : p[i] = p[j]) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hp
  have hfin : (⟨i, hi⟩ : Fin p.length) = ⟨j, hj⟩ := hinj h
  exact congrArg Fin.val hfin

private theorem mem_internalVertices_iff {p : List V} {v : V} :
    v ∈ internalVertices p ↔
      ∃ (i : ℕ) (hi : i < p.length), 0 < i ∧ i + 1 < p.length ∧ p[i] = v := by
  unfold internalVertices
  constructor
  · intro hv
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
    have hlen : p.tail.dropLast.length = p.length - 2 := by
      rw [List.length_dropLast, List.length_tail]
      omega
    have hk' : k + 1 < p.length - 1 := by omega
    refine ⟨k + 1, by omega, by omega, by omega, ?_⟩
    rw [List.getElem_dropLast] at hget
    rw [List.getElem_tail] at hget
    exact hget
  · rintro ⟨i, hi, hi0, hi1, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i - 1, ?_, ?_⟩
    · rw [List.length_dropLast, List.length_tail]; omega
    · rw [List.getElem_dropLast, List.getElem_tail]
      congr 1; omega

private theorem internalVertices_subset (p : List V) :
    ∀ v ∈ internalVertices p, v ∈ p := fun v hv => by
  obtain ⟨i, hi, -, -, rfl⟩ := mem_internalVertices_iff.mp hv
  exact List.getElem_mem hi

private theorem getElem_zero_of_isDipath {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) (h0 : 0 < p.length) : p[0] = s := by
  have h := hp.2.1
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at h
  exact Option.some.inj h

private theorem getElem_last_of_isDipath {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) (hpos : 0 < p.length) : p[p.length - 1] = t := by
  have h := hp.2.2.1
  have hlt : p.length - 1 < p.length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at h
  exact Option.some.inj h

private theorem length_pos_of_isDipath {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) : 0 < p.length := by
  rcases p with _ | ⟨x, xs⟩
  · simp [Digraph.IsDipath] at hp
  · simp

private theorem mem_internalVertices_of_nodup_of_ne {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) {v : V} (hv : v ∈ p) (hvs : v ≠ s) (hvt : v ≠ t) :
    v ∈ internalVertices p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  refine mem_internalVertices_iff.mpr ⟨i, hi, ?_, ?_, rfl⟩
  · by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    exact hvs (getElem_zero_of_isDipath hp hi)
  · by_contra h1
    have hi1 : i = p.length - 1 := by omega
    subst hi1
    exact hvt (getElem_last_of_isDipath hp (length_pos_of_isDipath hp))

private theorem ne_endpoints_of_mem_internalVertices {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) {v : V} (hv : v ∈ internalVertices p) : v ≠ s ∧ v ≠ t := by
  obtain ⟨i, hi, hi0, hi1, rfl⟩ := mem_internalVertices_iff.mp hv
  have hpos := length_pos_of_isDipath hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← getElem_zero_of_isDipath hp hpos] at h
    have := nodup_getElem_eq_iff hp.1 hi hpos h
    omega
  · rw [← getElem_last_of_isDipath hp hpos] at h
    have := nodup_getElem_eq_iff hp.1 hi (by omega) h
    omega

/-- Two `s`–`t` dipaths are internally vertex-disjoint (`PathsVertexDisjoint`) if and only if
they satisfy `Digraph.InternallyDisjoint`. -/
theorem pathsVertexDisjoint_iff_internallyDisjoint {G : Digraph V} {s t : V} {πₐ π_b : List V}
    (hπₐ : G.IsDipath s t πₐ) (hπ_b : G.IsDipath s t π_b) :
    PathsVertexDisjoint πₐ π_b ↔
      Digraph.InternallyDisjoint s t (fun i : Fin 2 => if i = 0 then πₐ else π_b) := by
  constructor
  · intro hdisj i j hij v hvi hvj
    by_contra hst
    rw [not_or] at hst
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, Fin.one_eq_zero_iff] at hvi hvj
      exact hdisj (mem_internalVertices_of_nodup_of_ne hπₐ hvi hst.1 hst.2)
        (mem_internalVertices_of_nodup_of_ne hπ_b hvj hst.1 hst.2)
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, ↓reduceIte, Fin.zero_eta] at hvi hvj
      exact hdisj (mem_internalVertices_of_nodup_of_ne hπₐ hvj hst.1 hst.2)
        (mem_internalVertices_of_nodup_of_ne hπ_b hvi hst.1 hst.2)
    · exact hij rfl
  · intro hdisj v hva hvb
    have hst := ne_endpoints_of_mem_internalVertices hπₐ hva
    rcases hdisj (i := 0) (j := 1) (by decide) v (internalVertices_subset πₐ v hva)
      (internalVertices_subset π_b v hvb) with rfl | rfl
    · exact hst.1 rfl
    · exact hst.2 rfl

/-- Loop erasure: any directed walk (`IsChain G.Adj`) from `s` to `t` contains a simple directed
path (`G.IsDipath s t`) whose vertices are a subset of the walk's vertices. -/
theorem exists_isDipath_of_isChain {G : Digraph V} {s t : V} :
    ∀ {w : List V}, w.head? = some s → w.getLast? = some t → w.IsChain G.Adj →
      ∃ p : List V, G.IsDipath s t p ∧ ∀ v ∈ p, v ∈ w := by
  classical
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro hhead hlast hchain
    by_cases hnd : w.Nodup
    · exact ⟨w, ⟨hnd, hhead, hlast, hchain⟩, fun _ hv => hv⟩
    · have hnotinj : ¬ Function.Injective (fun idx : Fin w.length => w[idx.1]) := by
        rwa [← List.nodup_iff_injective_getElem]
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)
      obtain ⟨a, b, ha, hb, hab, heq⟩ :
          ∃ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a < b ∧ w[a] = w[b] := by
        rcases hlt_or with h | h
        · exact ⟨i.1, j.1, i.2, j.2, h, hij_eq⟩
        · exact ⟨j.1, i.1, j.2, i.2, h, hij_eq.symm⟩
      let w' : List V := w.take a ++ w.drop b
      have hw'_len : w'.length < n := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        omega
      have hw'_sub : ∀ v ∈ w', v ∈ w := by
        intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      have hw'_head : w'.head? = some s := by
        cases a with
        | zero =>
          simp only [w', List.take_zero, List.nil_append, List.head?_drop]
          rw [← hhead, List.head?_eq_getElem?]
          simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq]
          exact heq.symm
        | succ a' =>
          have htake_ne : w.take (a' + 1) ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [List.length_take, List.length_nil] at this
            omega
          rw [List.head?_append_of_ne_nil _ htake_ne]
          rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega : 0 < a' + 1)]
          rwa [List.head?_eq_getElem?] at hhead
      have hw'_last : w'.getLast? = some t := by
        have hdrop_ne : w.drop b ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_drop, List.length_nil] at this
          omega
        rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
        rw [List.getLast?_drop, ite_eq_right_iff.mpr fun h => by omega]
        exact hlast
      have hw'_chain : w'.IsChain G.Adj := by
        rw [Digraph.isChain_iff_forall_mem_zip_tail] at hchain ⊢
        intro e he
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
        simp only [List.length_zip, List.length_tail, w', List.length_append, List.length_take,
          List.length_drop] at hk
        have hlen_w' : w'.length = a + (w.length - b) := by
          simp only [w', List.length_append, List.length_take, List.length_drop]; omega
        have hk1 : k < w'.length := by omega
        have hk2 : k + 1 < w'.length := by omega
        have he_eq : e = (w'[k], w'[k + 1]) := by
          rw [← hget, List.getElem_zip, List.getElem_tail]
        rw [he_eq]
        have get_w' : ∀ m (hm : m < w'.length),
            w'[m] = if h : m < a then w[m]'(by omega) else w[b + (m - a)]'(by omega) := by
          intro m hm
          simp only [w']
          by_cases hma : m < a
          · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
            simp [hma]
          · rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
            simp only [hma, ↓reduceDIte, List.length_take,
              Nat.min_eq_left (by omega : a ≤ w.length)]
        have adj_step : ∀ m (hm : m + 1 < w.length), G.Adj w[m] w[m + 1] := by
          intro m hm
          have hmem : (w[m], w[m + 1]) ∈ w.zip w.tail := by
            refine List.mem_iff_getElem.mpr ⟨m, ?_, ?_⟩
            · simp only [List.length_zip, List.length_tail]; omega
            · rw [List.getElem_zip, List.getElem_tail]
          exact hchain _ hmem
        rw [get_w' k hk1, get_w' (k + 1) hk2]
        by_cases hka : k + 1 < a
        · have hklt : k < a := by omega
          simp only [hklt, hka, ↓reduceDIte]
          exact adj_step k (by omega)
        · by_cases hklt : k < a
          · have hkeq : k + 1 = a := by omega
            simp only [hklt, hka, ↓reduceDIte]
            have hidx : b + (k + 1 - a) = b := by omega
            simp only [hidx]
            rw [← heq]
            have hstep := adj_step k (by omega)
            simpa [hkeq] using hstep
          · simp only [hklt, hka, ↓reduceDIte]
            have hstep := adj_step (b + (k - a)) (by omega)
            have hidx : b + (k + 1 - a) = b + (k - a) + 1 := by omega
            simpa [hidx] using hstep
      obtain ⟨p, hp, hpsub⟩ := ih w'.length hw'_len rfl hw'_head hw'_last hw'_chain
      exact ⟨p, hp, fun v hv => hw'_sub v (hpsub v hv)⟩

/-- Extract the subpath of a simple directed path `p` between indices `i ≤ j`. -/
private theorem isDipath_subpath {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i ≤ j) :
    let q := (p.drop i).take (j - i + 1)
    G.IsDipath p[i] p[j] q ∧ q.length = j - i + 1 ∧
      ∀ (m : ℕ) (hm : m < j - i + 1), q[m]'(by
        simp only [q, List.length_take, List.length_drop]; omega) = p[i + m]'(by omega) := by
  intro q
  have hqlen : q.length = j - i + 1 := by
    simp only [q, List.length_take, List.length_drop]; omega
  have hqget : ∀ (m : ℕ) (hm : m < j - i + 1),
      q[m]'(by omega) = p[i + m]'(by omega) := by
    intro m hm
    simp only [q, List.getElem_take, List.getElem_drop]
  have hqnd : q.Nodup := (hp.1.drop).take
  have hqhead : q.head? = some p[i] := by
    rw [List.head?_eq_getElem?]
    simp only [List.getElem?_eq_getElem (by omega : 0 < q.length), Option.some.injEq]
    simpa using hqget 0 (by omega)
  have hqlast : q.getLast? = some p[j] := by
    rw [List.getLast?_eq_getElem?]
    have hlt : q.length - 1 < q.length := by omega
    simp only [List.getElem?_eq_getElem hlt, Option.some.injEq]
    have h1 := hqget (j - i) (by omega)
    have hidx1 : q.length - 1 = j - i := by omega
    have hidx2 : i + (j - i) = j := by omega
    simpa [hidx1, hidx2] using h1
  have hqchain : q.IsChain G.Adj := by
    have hpchain := Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2
    rw [Digraph.isChain_iff_forall_mem_zip_tail]
    intro e he
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_zip, List.length_tail] at hm
    have he_eq : e = (q[m]'(by omega), q[m + 1]'(by omega)) := by
      rw [← hget, List.getElem_zip, List.getElem_tail]
    rw [he_eq, hqget m (by omega), hqget (m + 1) (by omega)]
    have hmem : (p[i + m]'(by omega), p[i + (m + 1)]'(by omega)) ∈ p.zip p.tail := by
      refine List.mem_iff_getElem.mpr ⟨i + m, ?_, ?_⟩
      · simp only [List.length_zip, List.length_tail]; omega
      · rw [List.getElem_zip, List.getElem_tail]
        congr 1
    exact hpchain _ hmem
  exact ⟨⟨hqnd, hqhead, hqlast, hqchain⟩, hqlen, hqget⟩

/-- Concatenation of two walks (`IsChain G.Adj`) sharing a junction vertex `u` is a walk. -/
theorem isChain_append_tail {G : Digraph V} {s u t : V} {p q : List V}
    (hp_head : p.head? = some s) (hp_last : p.getLast? = some u) (hp_chain : p.IsChain G.Adj)
    (hq_head : q.head? = some u) (hq_last : q.getLast? = some t) (hq_chain : q.IsChain G.Adj) :
    let w := p ++ q.tail
    w.head? = some s ∧ w.getLast? = some t ∧ w.IsChain G.Adj ∧
      ∀ v ∈ w, v ∈ p ∨ v ∈ q := by
  intro w
  rcases p with _ | ⟨x, xs⟩
  · simp at hp_head
  rcases q with _ | ⟨y, ys⟩
  · simp at hq_head
  obtain rfl : x = s := by simpa using hp_head
  obtain rfl : y = u := by simpa using hq_head
  refine ⟨by simp [w], ?_, ?_, fun v hv => ?_⟩
  · cases ys with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
      subst hq_last
      simpa [w] using hp_last
    | cons z zs =>
      simp only [w, List.tail_cons]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z zs)]
      simpa using hq_last
  · cases ys with
    | nil => simpa [w] using hp_chain
    | cons z zs =>
      simp only [w, List.tail_cons]
      rw [List.isChain_append]
      refine ⟨hp_chain, (List.isChain_cons_cons.mp hq_chain).2, ?_⟩
      intro a ha b hb
      rw [hp_last] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      exact (List.isChain_cons_cons.mp hq_chain).1
  · rcases List.mem_append.mp hv with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem y h2)

end ListAndPathHelpers

section MengerAndMainTheorem

variable {V : Type*}

/-- **Menger's theorem dichotomy for TVDs** (`main.tex:535-543`): in a finite digraph `G` with
distinct non-adjacent terminals `s, t` that have two internally vertex-disjoint `s`–`t` paths,
either there exist three pairwise internally vertex-disjoint `s`–`t` paths or there exists a
two-vertex dominator `{a, b}` separating `s` from `t`. -/
theorem menger_three_paths_or_tvd [Finite V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) (hadj : ¬ G.Adj s t)
    (h2 : ∃ P : Fin 2 → List V, (∀ i, G.IsDipath s t (P i)) ∧ Digraph.InternallyDisjoint s t P) :
    (∃ P : Fin 3 → List V, Function.Injective P ∧ (∀ i, G.IsDipath s t (P i)) ∧
        Digraph.InternallyDisjoint s t P) ∨
      ∃ a b, IsTVD G s t a b := by
  classical
  by_cases h3 : ∃ P : Fin 3 → List V,
      (∀ i, G.IsDipath s t (P i)) ∧ Digraph.InternallyDisjoint s t P
  · left
    obtain ⟨P, hP, hdisj⟩ := h3
    refine ⟨P, ?_, hP, hdisj⟩
    intro i j hij
    by_contra hne
    have hPi := hP i
    have hlen : 3 ≤ (P i).length := by
      have hpos := length_pos_of_isDipath hPi
      have h0 := getElem_zero_of_isDipath hPi hpos
      have hlast := getElem_last_of_isDipath hPi hpos
      by_contra hlt
      have hle : (P i).length ≤ 2 := by omega
      rcases hlen2 : P i with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simp [hlen2] at hpos
      · simp only [hlen2, List.length_singleton, List.getElem_cons_zero] at h0 hlast
        exact hst (h0.symm.trans hlast)
      · simp only [hlen2, List.length_cons] at hle
        have hys : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hys
        have hchain := hPi.2.2.2
        rw [hlen2, List.isChain_cons_cons] at hchain
        simp only [hlen2, List.getElem_cons_zero] at h0
        simp only [hlen2, List.length_cons, List.length_nil, Nat.reduceAdd,
          List.getElem_cons_succ, List.getElem_cons_zero] at hlast
        exact hadj (h0 ▸ hlast ▸ hchain.1)
    have hmem_int : (P i)[1]'(by omega) ∈ internalVertices (P i) :=
      mem_internalVertices_iff.mpr ⟨1, by omega, by omega, by omega, rfl⟩
    have hne_end := ne_endpoints_of_mem_internalVertices hPi hmem_int
    have hmem_i : (P i)[1]'(by omega) ∈ P i := List.getElem_mem (by omega)
    have hmem_j : (P i)[1]'(by omega) ∈ P j := hij ▸ hmem_i
    rcases hdisj hne _ hmem_i hmem_j with h | h
    · exact hne_end.1 h
    · exact hne_end.2 h
  · right
    have hnot : ¬ ∀ T : Finset V, G.IsVertexCut s t T → 3 ≤ T.card := by
      rwa [← exists_internallyDisjoint_iff_forall_isVertexCut G s t 3]
    push Not at hnot
    obtain ⟨T, hTcut, hTlt⟩ := hnot
    obtain ⟨P2, hP2, hdisj2⟩ := h2
    have hTge : 2 ≤ T.card :=
      Digraph.card_le_card_of_internallyDisjoint_of_isVertexCut hP2 hdisj2 hTcut
    have hTcard : T.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
    exact ⟨a, b, isTVD_iff_isVertexCut_pair.mpr ⟨hab, hTcut⟩⟩

/-- Every TVD `{u, v}` for `s, t` has one vertex among the internal vertices of `πₐ` and the
other among the internal vertices of `π_b`, for any internally vertex-disjoint `s`–`t` paths
`πₐ` and `π_b`. -/
theorem tvd_mem_internal_paths {G : Digraph V} {s t u v : V} {πₐ π_b : List V}
    (hπₐ : G.IsDipath s t πₐ) (hπ_b : G.IsDipath s t π_b)
    (hdisj : PathsVertexDisjoint πₐ π_b) (htvd : IsTVD G s t u v) :
    (u ∈ internalVertices πₐ ∧ v ∈ internalVertices π_b) ∨
      (u ∈ internalVertices π_b ∧ v ∈ internalVertices πₐ) := by
  obtain ⟨hus, hut, hvs, hvt, -, hcut⟩ := htvd
  rcases hcut πₐ hπₐ with hua | hva <;> rcases hcut π_b hπ_b with hub | hvb
  · exfalso
    exact hdisj (mem_internalVertices_of_nodup_of_ne hπₐ hua hus hut)
      (mem_internalVertices_of_nodup_of_ne hπ_b hub hus hut)
  · exact Or.inl ⟨mem_internalVertices_of_nodup_of_ne hπₐ hua hus hut,
      mem_internalVertices_of_nodup_of_ne hπ_b hvb hvs hvt⟩
  · exact Or.inr ⟨mem_internalVertices_of_nodup_of_ne hπ_b hub hus hut,
      mem_internalVertices_of_nodup_of_ne hπₐ hva hvs hvt⟩
  · exfalso
    exact hdisj (mem_internalVertices_of_nodup_of_ne hπₐ hva hvs hvt)
      (mem_internalVertices_of_nodup_of_ne hπ_b hvb hvs hvt)

/-- **TVD property theorem (Section 4.1)** (`main.tex:631-636`): Given two internally
vertex-disjoint simple directed `s`–`t` paths `πₐ = (a_0, …, a_ℓ)` and `π_b = (b_0, …, b_k)` in an
arbitrary (acyclic or cyclic) directed graph `G`, for `0 < i < ℓ` and `0 < j < k`, the internal
vertices `a_i` and `b_j` form a two-vertex dominator (TVD) if and only if they have no crossing
separator and neither `a_i` nor `b_j` is bypassed. -/
theorem tvd_iff_no_crossingSeparator_and_not_bypassed {G : Digraph V} {s t : V}
    {πₐ π_b : List V} (hπₐ : G.IsDipath s t πₐ) (hπ_b : G.IsDipath s t π_b)
    (hdisj : PathsVertexDisjoint πₐ π_b)
    {i j : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < πₐ.length)
    (hj0 : 0 < j) (hj1 : j + 1 < π_b.length) :
    IsTVD G s t (πₐ[i]'(by omega)) (π_b[j]'(by omega)) ↔
      ¬ HasCrossingSeparator G πₐ π_b i j ∧
      ¬ IsBypassed G πₐ π_b i ∧
      ¬ IsBypassed G π_b πₐ j := by
  have hi : i < πₐ.length := by omega
  have hj : j < π_b.length := by omega
  have hai_int : πₐ[i] ∈ internalVertices πₐ :=
    mem_internalVertices_iff.mpr ⟨i, hi, hi0, hi1, rfl⟩
  have hbj_int : π_b[j] ∈ internalVertices π_b :=
    mem_internalVertices_iff.mpr ⟨j, hj, hj0, hj1, rfl⟩
  have hai_ne := ne_endpoints_of_mem_internalVertices hπₐ hai_int
  have hbj_ne := ne_endpoints_of_mem_internalVertices hπ_b hbj_int
  have hne_ab : πₐ[i] ≠ π_b[j] := fun h => hdisj hai_int (h ▸ hbj_int)
  have splice_avoids :
      ∀ {u v : V} {p1 mid p2 : List V},
        G.IsDipath s u p1 → G.IsDipath u v mid → G.IsDipath v t p2 →
        πₐ[i] ∉ p1 → π_b[j] ∉ p1 →
        πₐ[i] ∉ mid → π_b[j] ∉ mid →
        πₐ[i] ∉ p2 → π_b[j] ∉ p2 →
        ∃ p, G.IsDipath s t p ∧ πₐ[i] ∉ p ∧ π_b[j] ∉ p := by
    intro u v p1 mid p2 hp1 hmid hp2 ha1 hb1 ham hbm ha2 hb2
    obtain ⟨w1_head, w1_last, w1_chain, w1_sub⟩ :=
      isChain_append_tail hp1.2.1 hp1.2.2.1 hp1.2.2.2 hmid.2.1 hmid.2.2.1 hmid.2.2.2
    obtain ⟨w_head, w_last, w_chain, w_sub⟩ :=
      isChain_append_tail w1_head w1_last w1_chain hp2.2.1 hp2.2.2.1 hp2.2.2.2
    obtain ⟨p, hp, hpsub⟩ := exists_isDipath_of_isChain w_head w_last w_chain
    refine ⟨p, hp, fun ha => ?_, fun hb => ?_⟩
    · rcases w_sub _ (hpsub _ ha) with h12 | h3
      · rcases w1_sub _ h12 with h1 | h2
        · exact ha1 h1
        · exact ham h2
      · exact ha2 h3
    · rcases w_sub _ (hpsub _ hb) with h12 | h3
      · rcases w1_sub _ h12 with h1 | h2
        · exact hb1 h1
        · exact hbm h2
      · exact hb2 h3
  have not_mem_subpath_of_lt : ∀ {q : List V} (hq : q.Nodup) {a b k : ℕ}
      (ha : a < q.length) (hb : b < q.length) (hab : a ≤ b) (hk : k < q.length),
      (k < a ∨ b < k) → q[k] ∉ (q.drop a).take (b - a + 1) := by
    intro q hq a b k ha hb hab hk hrange hmem
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take, List.length_drop] at hm
    rw [List.getElem_take, List.getElem_drop] at hget
    have hinj := nodup_getElem_eq_iff hq (by omega) hk hget
    omega
  have not_mem_other_path : ∀ {q₁ q₂ : List V} (hq₁ : G.IsDipath s t q₁)
      (hq₂ : G.IsDipath s t q₂) (hd : PathsVertexDisjoint q₁ q₂)
      {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < q₁.length), q₁[k]'(by omega) ∉ q₂ := by
    intro q₁ q₂ hq₁ hq₂ hd k hk0 hk1 hmem
    have hint : q₁[k]'(by omega) ∈ internalVertices q₁ :=
      mem_internalVertices_iff.mpr ⟨k, by omega, hk0, hk1, rfl⟩
    have hne := ne_endpoints_of_mem_internalVertices hq₁ hint
    exact hd hint (mem_internalVertices_of_nodup_of_ne hq₂ hmem hne.1 hne.2)
  have not_mem_avoiding : ∀ {u v : V} {π : List V}
      (hπ : G.IsDipath u v π) (hav : PathAvoids πₐ π_b π),
      u ≠ πₐ[i] → v ≠ πₐ[i] → u ≠ π_b[j] → v ≠ π_b[j] →
      πₐ[i] ∉ π ∧ π_b[j] ∉ π := by
    intro u v π hπ hav hua hva hub hvb
    refine ⟨fun hm => hav.1 (mem_internalVertices_of_nodup_of_ne hπ hm hua.symm hva.symm) hai_int,
      fun hm => hav.2 (mem_internalVertices_of_nodup_of_ne hπ hm hub.symm hvb.symm) hbj_int⟩
  constructor
  · intro htvd
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨i', j', hi', hj', hi'lt, hj'gt, π, hπ, hav⟩ |
          ⟨i', j', hi', hj', hi'gt, hj'lt, π, hπ, hav⟩)
      · have hpref := isDipath_subpath hπₐ (length_pos_of_isDipath hπₐ) hi' (Nat.zero_le i')
        have hsuff := isDipath_subpath hπ_b hj' (by omega : π_b.length - 1 < π_b.length) (by omega)
        rw [getElem_zero_of_isDipath hπₐ (length_pos_of_isDipath hπₐ)] at hpref
        rw [getElem_last_of_isDipath hπ_b (length_pos_of_isDipath hπ_b)] at hsuff
        have hua : πₐ[i'] ≠ πₐ[i] := fun h => by
          have := nodup_getElem_eq_iff hπₐ.1 hi' hi h; omega
        have hva : π_b[j'] ≠ πₐ[i] := fun h =>
          not_mem_other_path hπₐ hπ_b hdisj hi0 hi1 (h ▸ List.getElem_mem hj')
        have hub : πₐ[i'] ≠ π_b[j] := fun h =>
          not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1 (h ▸ List.getElem_mem hi')
        have hvb : π_b[j'] ≠ π_b[j] := fun h => by
          have := nodup_getElem_eq_iff hπ_b.1 hj' hj h; omega
        have hm := not_mem_avoiding hπ hav hua hva hub hvb
        have hb1 : π_b[j] ∉ (πₐ.drop 0).take (i' - 0 + 1) := fun h =>
          not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1
            (List.mem_of_mem_drop (List.mem_of_mem_take h))
        have ha2 : πₐ[i] ∉ (π_b.drop j').take (π_b.length - 1 - j' + 1) := fun h =>
          not_mem_other_path hπₐ hπ_b hdisj hi0 hi1
            (List.mem_of_mem_drop (List.mem_of_mem_take h))
        obtain ⟨p, hp, hap, hbp⟩ := splice_avoids hpref.1 hπ hsuff.1
          (not_mem_subpath_of_lt hπₐ.1 (length_pos_of_isDipath hπₐ) hi' (Nat.zero_le _) hi
            (Or.inr hi'lt))
          hb1 hm.1 hm.2 ha2
          (not_mem_subpath_of_lt hπ_b.1 hj' (by omega) (by omega) hj (Or.inl hj'gt))
        rcases htvd.2.2.2.2.2 p hp with ha | hb
        · exact hap ha
        · exact hbp hb
      · have hpref := isDipath_subpath hπ_b (length_pos_of_isDipath hπ_b) hj' (Nat.zero_le j')
        have hsuff := isDipath_subpath hπₐ hi' (by omega : πₐ.length - 1 < πₐ.length) (by omega)
        rw [getElem_zero_of_isDipath hπ_b (length_pos_of_isDipath hπ_b)] at hpref
        rw [getElem_last_of_isDipath hπₐ (length_pos_of_isDipath hπₐ)] at hsuff
        have hua : π_b[j'] ≠ πₐ[i] := fun h =>
          not_mem_other_path hπₐ hπ_b hdisj hi0 hi1 (h ▸ List.getElem_mem hj')
        have hva : πₐ[i'] ≠ πₐ[i] := fun h => by
          have := nodup_getElem_eq_iff hπₐ.1 hi' hi h; omega
        have hub : π_b[j'] ≠ π_b[j] := fun h => by
          have := nodup_getElem_eq_iff hπ_b.1 hj' hj h; omega
        have hvb : πₐ[i'] ≠ π_b[j] := fun h =>
          not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1 (h ▸ List.getElem_mem hi')
        have hm := not_mem_avoiding hπ hav hua hva hub hvb
        have ha1 : πₐ[i] ∉ (π_b.drop 0).take (j' - 0 + 1) := fun h =>
          not_mem_other_path hπₐ hπ_b hdisj hi0 hi1
            (List.mem_of_mem_drop (List.mem_of_mem_take h))
        have hb2 : π_b[j] ∉ (πₐ.drop i').take (πₐ.length - 1 - i' + 1) := fun h =>
          not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1
            (List.mem_of_mem_drop (List.mem_of_mem_take h))
        obtain ⟨p, hp, hap, hbp⟩ := splice_avoids hpref.1 hπ hsuff.1 ha1
          (not_mem_subpath_of_lt hπ_b.1 (length_pos_of_isDipath hπ_b) hj' (Nat.zero_le _) hj
            (Or.inr hj'lt))
          hm.1 hm.2
          (not_mem_subpath_of_lt hπₐ.1 hi' (by omega) (by omega) hi (Or.inl hi'gt))
          hb2
        rcases htvd.2.2.2.2.2 p hp with ha | hb
        · exact hap ha
        · exact hbp hb
    · rintro ⟨m, m', hm, hm', hmlt, hm'gt, π, hπ, hav⟩
      have hpref := isDipath_subpath hπₐ (length_pos_of_isDipath hπₐ) hm (Nat.zero_le m)
      have hsuff := isDipath_subpath hπₐ hm' (by omega : πₐ.length - 1 < πₐ.length) (by omega)
      rw [getElem_zero_of_isDipath hπₐ (length_pos_of_isDipath hπₐ)] at hpref
      rw [getElem_last_of_isDipath hπₐ (length_pos_of_isDipath hπₐ)] at hsuff
      have hua : πₐ[m] ≠ πₐ[i] := fun h => by
        have := nodup_getElem_eq_iff hπₐ.1 hm hi h; omega
      have hva : πₐ[m'] ≠ πₐ[i] := fun h => by
        have := nodup_getElem_eq_iff hπₐ.1 hm' hi h; omega
      have hub : πₐ[m] ≠ π_b[j] := fun h =>
        not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1 (h ▸ List.getElem_mem hm)
      have hvb : πₐ[m'] ≠ π_b[j] := fun h =>
        not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1 (h ▸ List.getElem_mem hm')
      have hm_av := not_mem_avoiding hπ hav hua hva hub hvb
      have hb1 : π_b[j] ∉ (πₐ.drop 0).take (m - 0 + 1) := fun h =>
        not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1
          (List.mem_of_mem_drop (List.mem_of_mem_take h))
      have hb2 : π_b[j] ∉ (πₐ.drop m').take (πₐ.length - 1 - m' + 1) := fun h =>
        not_mem_other_path hπ_b hπₐ hdisj.symm hj0 hj1
          (List.mem_of_mem_drop (List.mem_of_mem_take h))
      obtain ⟨p, hp, hap, hbp⟩ := splice_avoids hpref.1 hπ hsuff.1
        (not_mem_subpath_of_lt hπₐ.1 (length_pos_of_isDipath hπₐ) hm (Nat.zero_le _) hi
          (Or.inr hmlt))
        hb1 hm_av.1 hm_av.2
        (not_mem_subpath_of_lt hπₐ.1 hm' (by omega) (by omega) hi (Or.inl hm'gt))
        hb2
      rcases htvd.2.2.2.2.2 p hp with ha | hb
      · exact hap ha
      · exact hbp hb
    · rintro ⟨m, m', hm, hm', hmlt, hm'gt, π, hπ, hav⟩
      have hpref := isDipath_subpath hπ_b (length_pos_of_isDipath hπ_b) hm (Nat.zero_le m)
      have hsuff := isDipath_subpath hπ_b hm' (by omega : π_b.length - 1 < π_b.length) (by omega)
      rw [getElem_zero_of_isDipath hπ_b (length_pos_of_isDipath hπ_b)] at hpref
      rw [getElem_last_of_isDipath hπ_b (length_pos_of_isDipath hπ_b)] at hsuff
      have hua : π_b[m] ≠ πₐ[i] := fun h =>
        not_mem_other_path hπₐ hπ_b hdisj hi0 hi1 (h ▸ List.getElem_mem hm)
      have hva : π_b[m'] ≠ πₐ[i] := fun h =>
        not_mem_other_path hπₐ hπ_b hdisj hi0 hi1 (h ▸ List.getElem_mem hm')
      have hub : π_b[m] ≠ π_b[j] := fun h => by
        have := nodup_getElem_eq_iff hπ_b.1 hm hj h; omega
      have hvb : π_b[m'] ≠ π_b[j] := fun h => by
        have := nodup_getElem_eq_iff hπ_b.1 hm' hj h; omega
      have hm_av := not_mem_avoiding hπ ⟨hav.2, hav.1⟩ hua hva hub hvb
      have ha1 : πₐ[i] ∉ (π_b.drop 0).take (m - 0 + 1) := fun h =>
        not_mem_other_path hπₐ hπ_b hdisj hi0 hi1
          (List.mem_of_mem_drop (List.mem_of_mem_take h))
      have ha2 : πₐ[i] ∉ (π_b.drop m').take (π_b.length - 1 - m' + 1) := fun h =>
        not_mem_other_path hπₐ hπ_b hdisj hi0 hi1
          (List.mem_of_mem_drop (List.mem_of_mem_take h))
      obtain ⟨p, hp, hap, hbp⟩ := splice_avoids hpref.1 hπ hsuff.1 ha1
        (not_mem_subpath_of_lt hπ_b.1 (length_pos_of_isDipath hπ_b) hm (Nat.zero_le _) hj
          (Or.inr hmlt))
        hm_av.1 hm_av.2 ha2
        (not_mem_subpath_of_lt hπ_b.1 hm' (by omega) (by omega) hj (Or.inl hm'gt))
      rcases htvd.2.2.2.2.2 p hp with ha | hb
      · exact hap ha
      · exact hbp hb
  · rintro ⟨hnocross, hnobypa, hnobypb⟩
    refine ⟨hai_ne.1, hai_ne.2, hbj_ne.1, hbj_ne.2, hne_ab, fun p hp => ?_⟩
    by_contra hmiss
    rw [not_or] at hmiss
    obtain ⟨hap, hbp⟩ := hmiss
    classical
    let inL : V → Prop := fun v =>
      (∃ (m : ℕ) (hm : m < πₐ.length), m < i ∧ πₐ[m] = v) ∨
      (∃ (m : ℕ) (hm : m < π_b.length), m < j ∧ π_b[m] = v)
    let inR : V → Prop := fun v =>
      (∃ (m : ℕ) (hm : m < πₐ.length), i < m ∧ πₐ[m] = v) ∨
      (∃ (m : ℕ) (hm : m < π_b.length), j < m ∧ π_b[m] = v)
    have hdisj_LR : ∀ v, ¬ (inL v ∧ inR v) := by
      intro v ⟨hL, hR⟩
      rcases hL with ⟨m1, hm1, h1lt, rfl⟩ | ⟨m1, hm1, h1lt, rfl⟩ <;>
        rcases hR with ⟨m2, hm2, h2gt, heq⟩ | ⟨m2, hm2, h2gt, heq⟩
      · have := nodup_getElem_eq_iff hπₐ.1 hm1 hm2 heq.symm; omega
      · by_cases hm1_0 : m1 = 0
        · subst hm1_0
          have hs_eq : s = π_b[m2] := (getElem_zero_of_isDipath hπₐ hm1).symm.trans heq.symm
          have := nodup_getElem_eq_iff hπ_b.1 (length_pos_of_isDipath hπ_b) hm2
            ((getElem_zero_of_isDipath hπ_b _).trans hs_eq)
          omega
        · by_cases hm2_end : m2 = π_b.length - 1
          · subst hm2_end
            have ht_eq : πₐ[m1] = t := heq.symm.trans (getElem_last_of_isDipath hπ_b (by omega))
            have := nodup_getElem_eq_iff hπₐ.1 hm1 (by omega)
              (ht_eq.trans (getElem_last_of_isDipath hπₐ (by omega)).symm)
            omega
          · exact hdisj
              (mem_internalVertices_iff.mpr ⟨m1, hm1, by omega, by omega, rfl⟩)
              (mem_internalVertices_iff.mpr ⟨m2, hm2, by omega, by omega, heq⟩)
      · by_cases hm1_0 : m1 = 0
        · subst hm1_0
          have hs_eq : s = πₐ[m2] := (getElem_zero_of_isDipath hπ_b hm1).symm.trans heq.symm
          have := nodup_getElem_eq_iff hπₐ.1 (length_pos_of_isDipath hπₐ) hm2
            ((getElem_zero_of_isDipath hπₐ _).trans hs_eq)
          omega
        · by_cases hm2_end : m2 = πₐ.length - 1
          · subst hm2_end
            have ht_eq : π_b[m1] = t := heq.symm.trans (getElem_last_of_isDipath hπₐ (by omega))
            have := nodup_getElem_eq_iff hπ_b.1 hm1 (by omega)
              (ht_eq.trans (getElem_last_of_isDipath hπ_b (by omega)).symm)
            omega
          · exact hdisj
              (mem_internalVertices_iff.mpr ⟨m2, hm2, by omega, by omega, heq⟩)
              (mem_internalVertices_iff.mpr ⟨m1, hm1, by omega, by omega, rfl⟩)
      · have := nodup_getElem_eq_iff hπ_b.1 hm1 hm2 heq.symm; omega
    have hp_pos := length_pos_of_isDipath hp
    have hR_last : inR (p[p.length - 1]'(by omega)) := by
      rw [getElem_last_of_isDipath hp hp_pos]
      exact Or.inl ⟨πₐ.length - 1, by omega, by omega, getElem_last_of_isDipath hπₐ (by omega)⟩
    have hL_zero : inL (p[0]'hp_pos) := by
      rw [getElem_zero_of_isDipath hp hp_pos]
      exact Or.inl ⟨0, length_pos_of_isDipath hπₐ, hi0, getElem_zero_of_isDipath hπₐ _⟩
    let R_idxs : Finset (Fin p.length) := Finset.univ.filter fun idx => inR p[idx.1]
    have hR_ne : R_idxs.Nonempty :=
      ⟨⟨p.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_last⟩⟩
    let rFin : Fin p.length := R_idxs.min' hR_ne
    have hr_R : inR p[rFin.1] := (Finset.mem_filter.mp (Finset.min'_mem R_idxs hR_ne)).2
    have hr_min : ∀ k : Fin p.length, inR p[k.1] → rFin.1 ≤ k.1 := fun k hk =>
      Finset.min'_le R_idxs k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hr_pos : 0 < rFin.1 := by
      by_contra h0
      have hr0 : rFin.1 = 0 := by omega
      have hr_R0 : inR (p[0]'hp_pos) := by simpa [hr0] using hr_R
      exact hdisj_LR p[0] ⟨hL_zero, hr_R0⟩
    let L_idxs : Finset (Fin p.length) :=
      Finset.univ.filter fun idx => idx.1 < rFin.1 ∧ inL p[idx.1]
    have hL_ne : L_idxs.Nonempty :=
      ⟨⟨0, hp_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_pos, hL_zero⟩⟩
    let lFin : Fin p.length := L_idxs.max' hL_ne
    have hl_mem := Finset.mem_filter.mp (Finset.max'_mem L_idxs hL_ne)
    have hlr : lFin.1 < rFin.1 := hl_mem.2.1
    have hl_L : inL p[lFin.1] := hl_mem.2.2
    have hl_max : ∀ k : Fin p.length, k.1 < rFin.1 → inL p[k.1] → k.1 ≤ lFin.1 := fun k hkr hkL =>
      Finset.le_max' L_idxs k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr, hkL⟩)
    have hsub := isDipath_subpath hp lFin.2 rFin.2 (Nat.le_of_lt hlr)
    set π := (p.drop lFin.1).take (rFin.1 - lFin.1 + 1)
    have hπlen : π.length = rFin.1 - lFin.1 + 1 := hsub.2.1
    have hav : PathAvoids πₐ π_b π := by
      have hint_neither : ∀ v ∈ internalVertices π, ¬ inL v ∧ ¬ inR v := by
        intro v hv
        obtain ⟨m, hm, hm0, hm1, rfl⟩ := mem_internalVertices_iff.mp hv
        have hm' : m < rFin.1 - lFin.1 + 1 := by omega
        rw [hsub.2.2 m hm']
        have hidx_lt : lFin.1 + m < rFin.1 := by omega
        have hidx_gt : lFin.1 < lFin.1 + m := by omega
        have hidx_len : lFin.1 + m < p.length := by omega
        refine ⟨fun hL => ?_, fun hR => ?_⟩
        · have hle := hl_max ⟨lFin.1 + m, hidx_len⟩ hidx_lt hL
          dsimp only at hle
          omega
        · have hle := hr_min ⟨lFin.1 + m, hidx_len⟩ hR
          dsimp only at hle
          omega
      refine ⟨fun v hvπ hvₐ => ?_, fun v hvπ hv_b => ?_⟩
      · obtain ⟨k, hk, -, -, rfl⟩ := mem_internalVertices_iff.mp hvₐ
        have hne := hint_neither πₐ[k] hvπ
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · exact hne.1 (Or.inl ⟨k, hk, hlt, rfl⟩)
        · exact hap (List.mem_of_mem_drop (List.mem_of_mem_take (internalVertices_subset π _ hvπ)))
        · exact hne.2 (Or.inl ⟨k, hk, hgt, rfl⟩)
      · obtain ⟨k, hk, -, -, rfl⟩ := mem_internalVertices_iff.mp hv_b
        have hne := hint_neither π_b[k] hvπ
        rcases lt_trichotomy k j with hlt | rfl | hgt
        · exact hne.1 (Or.inr ⟨k, hk, hlt, rfl⟩)
        · exact hbp (List.mem_of_mem_drop (List.mem_of_mem_take (internalVertices_subset π _ hvπ)))
        · exact hne.2 (Or.inr ⟨k, hk, hgt, rfl⟩)
    rcases hl_L with ⟨m1, hm1, h1lt, h1eq⟩ | ⟨m1, hm1, h1lt, h1eq⟩ <;>
      rcases hr_R with ⟨m2, hm2, h2gt, h2eq⟩ | ⟨m2, hm2, h2gt, h2eq⟩
    · exact hnobypa ⟨m1, m2, hm1, hm2, h1lt, h2gt, π, h1eq ▸ h2eq ▸ hsub.1, hav⟩
    · exact hnocross (Or.inl ⟨m1, m2, hm1, hm2, h1lt, h2gt, π, h1eq ▸ h2eq ▸ hsub.1, hav⟩)
    · exact hnocross (Or.inr ⟨m2, m1, hm2, hm1, h2gt, h1lt, π, h1eq ▸ h2eq ▸ hsub.1, hav⟩)
    · exact hnobypb ⟨m1, m2, hm1, hm2, h1lt, h2gt, π, h1eq ▸ h2eq ▸ hsub.1, ⟨hav.2, hav.1⟩⟩

/-- Subsequence of internal indices `i` (`0 < i < πₐ.length - 1`) of `πₐ` such that `πₐ[i]`
participates in at least one TVD with an internal vertex of `π_b` (`a'_1, …, a'_{ℓ'}` in
`main.tex:646-650`). -/
@[nolint defsWithUnderscore]
noncomputable def tvdIndicesLeft (G : Digraph V) (s t : V) (πₐ π_b : List V) : List ℕ :=
  (List.range πₐ.length).filter fun i =>
    @decide (∃ (hi0 : 0 < i) (hi1 : i + 1 < πₐ.length) (j : ℕ) (hj0 : 0 < j)
      (hj1 : j + 1 < π_b.length), IsTVD G s t (πₐ[i]'(by omega)) (π_b[j]'(by omega)))
      (Classical.propDecidable _)

/-- Subsequence of internal indices `j` (`0 < j < π_b.length - 1`) of `π_b` such that `π_b[j]`
participates in at least one TVD with an internal vertex of `πₐ` (`b'_1, …, b'_{k'}` in
`main.tex:651-652`). -/
@[nolint defsWithUnderscore]
noncomputable def tvdIndicesRight (G : Digraph V) (s t : V) (πₐ π_b : List V) : List ℕ :=
  (List.range π_b.length).filter fun j =>
    @decide (∃ (hj0 : 0 < j) (hj1 : j + 1 < π_b.length) (i : ℕ) (hi0 : 0 < i)
      (hi1 : i + 1 < πₐ.length), IsTVD G s t (πₐ[i]'(by omega)) (π_b[j]'(by omega)))
      (Classical.propDecidable _)

private theorem tvdIndicesLeft_sorted (G : Digraph V) (s t : V) (πₐ π_b : List V) :
    (tvdIndicesLeft G s t πₐ π_b).Pairwise (· < ·) := by
  classical
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem tvdIndicesRight_sorted (G : Digraph V) (s t : V) (πₐ π_b : List V) :
    (tvdIndicesRight G s t πₐ π_b).Pairwise (· < ·) := by
  classical
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Every entry of `tvdIndicesLeft` is a valid internal index of `πₐ` with a TVD partner
on `π_b`. -/
theorem tvdIndicesLeft_bounds {G : Digraph V} {s t : V} {πₐ π_b : List V} {i : ℕ}
    (hi : i ∈ tvdIndicesLeft G s t πₐ π_b) :
    0 < i ∧ ∃ (hi1 : i + 1 < πₐ.length) (j : ℕ), 0 < j ∧ ∃ (hj1 : j + 1 < π_b.length),
      IsTVD G s t (πₐ[i]'(by omega)) (π_b[j]'(by omega)) := by
  classical
  simp only [tvdIndicesLeft, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  obtain ⟨_, hi0, hi1, j, hj0, hj1, htvd⟩ := hi
  exact ⟨hi0, hi1, j, hj0, hj1, htvd⟩

/-- Every entry of `tvdIndicesRight` is a valid internal index of `π_b` with a TVD partner
on `πₐ`. -/
theorem tvdIndicesRight_bounds {G : Digraph V} {s t : V} {πₐ π_b : List V} {j : ℕ}
    (hj : j ∈ tvdIndicesRight G s t πₐ π_b) :
    0 < j ∧ ∃ (hj1 : j + 1 < π_b.length) (i : ℕ), 0 < i ∧ ∃ (hi1 : i + 1 < πₐ.length),
      IsTVD G s t (πₐ[i]'(by omega)) (π_b[j]'(by omega)) := by
  classical
  simp only [tvdIndicesRight, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  obtain ⟨_, hj0, hj1, i, hi0, hi1, htvd⟩ := hj
  exact ⟨hj0, hj1, i, hi0, hi1, htvd⟩

/-- **Interval convexity in `j`** (key step for `main.tex:652-655`): if `πₐ[i]` forms a TVD with
`π_b[j₁]` and `π_b[j₃]`, and `π_b[j₂]` (`j₁ ≤ j₂ ≤ j₃`) is not bypassed, then `πₐ[i]` forms a TVD
with `π_b[j₂]`. -/
theorem tvd_between_right {G : Digraph V} {s t : V} {πₐ π_b : List V}
    (hπₐ : G.IsDipath s t πₐ) (hπ_b : G.IsDipath s t π_b)
    (hdisj : PathsVertexDisjoint πₐ π_b)
    {i j₁ j₂ j₃ : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < πₐ.length)
    (hj₁0 : 0 < j₁) (hj₁₂ : j₁ ≤ j₂) (hj₂₃ : j₂ ≤ j₃) (hj₃1 : j₃ + 1 < π_b.length)
    (h1 : IsTVD G s t (πₐ[i]'(by omega)) (π_b[j₁]'(by omega)))
    (h3 : IsTVD G s t (πₐ[i]'(by omega)) (π_b[j₃]'(by omega)))
    (hnb2 : ¬ IsBypassed G π_b πₐ j₂) :
    IsTVD G s t (πₐ[i]'(by omega)) (π_b[j₂]'(by omega)) := by
  have hc1 := (tvd_iff_no_crossingSeparator_and_not_bypassed hπₐ hπ_b hdisj
    hi0 hi1 hj₁0 (by omega)).mp h1
  have hc3 := (tvd_iff_no_crossingSeparator_and_not_bypassed hπₐ hπ_b hdisj
    hi0 hi1 (by omega) hj₃1).mp h3
  refine (tvd_iff_no_crossingSeparator_and_not_bypassed hπₐ hπ_b hdisj
    hi0 hi1 (by omega) (by omega)).mpr ⟨?_, hc1.2.1, hnb2⟩
  rintro (⟨i', j', hi', hj', hi'lt, hj'gt, π, hπ, hav⟩ |
      ⟨i', j', hi', hj', hi'gt, hj'lt, π, hπ, hav⟩)
  · exact hc1.1 (Or.inl ⟨i', j', hi', hj', hi'lt, by omega, π, hπ, hav⟩)
  · exact hc3.1 (Or.inr ⟨i', j', hi', hj', hi'gt, by omega, π, hπ, hav⟩)

/-- **Compact interval representation — left-to-right** (`main.tex:644-654`): for every node
`a'_p` in the subsequence of internal nodes of `πₐ` participating in at least one TVD, there exist
`m ≤ n` such that the nodes `b'_q` forming a TVD pair with `a'_p` are precisely those with
`m ≤ q ≤ n`. -/
theorem tvd_interval_left {G : Digraph V} {s t : V} {πₐ π_b : List V}
    (hπₐ : G.IsDipath s t πₐ) (hπ_b : G.IsDipath s t π_b)
    (hdisj : PathsVertexDisjoint πₐ π_b)
    {p : ℕ} (hp : p < (tvdIndicesLeft G s t πₐ π_b).length) :
    ∃ m n : ℕ, m ≤ n ∧ n < (tvdIndicesRight G s t πₐ π_b).length ∧
      ∀ (q : ℕ) (hq : q < (tvdIndicesRight G s t πₐ π_b).length),
        (IsTVD G s t
          (πₐ[(tvdIndicesLeft G s t πₐ π_b)[p]]'(by
            obtain ⟨_, hi1, _⟩ := tvdIndicesLeft_bounds (List.getElem_mem hp); omega))
          (π_b[(tvdIndicesRight G s t πₐ π_b)[q]]'(by
            obtain ⟨_, hj1, _⟩ := tvdIndicesRight_bounds (List.getElem_mem hq); omega))) ↔
        (m ≤ q ∧ q ≤ n) := by
  classical
  obtain ⟨hi0, hi1, j₀, hj₀0, hj₀1, htvd₀⟩ := tvdIndicesLeft_bounds (List.getElem_mem hp)
  have hj₀_mem : j₀ ∈ tvdIndicesRight G s t πₐ π_b := by
    simp only [tvdIndicesRight, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hj₀0, hj₀1, (tvdIndicesLeft G s t πₐ π_b)[p], hi0, hi1, htvd₀⟩
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := List.mem_iff_getElem.mp hj₀_mem
  let S : Finset (Fin (tvdIndicesRight G s t πₐ π_b).length) := Finset.univ.filter fun q =>
    IsTVD G s t (πₐ[(tvdIndicesLeft G s t πₐ π_b)[p]]'(by omega))
      (π_b[(tvdIndicesRight G s t πₐ π_b)[q.1]]'(by
        obtain ⟨_, hq1, _⟩ := tvdIndicesRight_bounds (List.getElem_mem q.2); omega))
  have hS_ne : S.Nonempty := by
    refine ⟨⟨q₀, hq₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [hq₀_eq] using htvd₀
  let mFin := S.min' hS_ne
  let nFin := S.max' hS_ne
  refine ⟨mFin.1, nFin.1, Finset.min'_le S nFin (Finset.max'_mem S hS_ne), nFin.2, fun q hq => ?_⟩
  constructor
  · intro htvd
    have hqS : ⟨q, hq⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htvd⟩
    exact ⟨Finset.min'_le S ⟨q, hq⟩ hqS, Finset.le_max' S ⟨q, hq⟩ hqS⟩
  · rintro ⟨hmq, hqn⟩
    have hm_tvd := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hn_tvd := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hsorted := tvdIndicesRight_sorted G s t πₐ π_b
    have hmono : ∀ {x y : ℕ} (hx : x < (tvdIndicesRight G s t πₐ π_b).length)
        (hy : y < (tvdIndicesRight G s t πₐ π_b).length),
        x ≤ y → (tvdIndicesRight G s t πₐ π_b)[x] ≤ (tvdIndicesRight G s t πₐ π_b)[y] := by
      intro x y hx hy hxy
      rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hsorted x y hx hy hlt)
    obtain ⟨hq0, hq1, iq, hiq0, hiq1, htvd_q⟩ := tvdIndicesRight_bounds (List.getElem_mem hq)
    have hnb_q : ¬ IsBypassed G π_b πₐ (tvdIndicesRight G s t πₐ π_b)[q] :=
      ((tvd_iff_no_crossingSeparator_and_not_bypassed hπₐ hπ_b hdisj hiq0 hiq1 hq0 hq1).mp
        htvd_q).2.2
    obtain ⟨hm0, _, _⟩ := tvdIndicesRight_bounds (List.getElem_mem mFin.2)
    obtain ⟨_, hn1, _⟩ := tvdIndicesRight_bounds (List.getElem_mem nFin.2)
    exact tvd_between_right hπₐ hπ_b hdisj hi0 hi1 hm0
      (hmono mFin.2 hq hmq) (hmono hq nFin.2 hqn) hn1 hm_tvd hn_tvd hnb_q

/-- **Compact interval representation — right-to-left** (`main.tex:655-657`): dually, for every
node `b'_q` in the subsequence of internal nodes of `π_b` participating in at least one TVD, there
exist `m ≤ n` such that the nodes `a'_p` forming a TVD pair with `b'_q` are precisely those with
`m ≤ p ≤ n`. -/
theorem tvd_interval_right {G : Digraph V} {s t : V} {πₐ π_b : List V}
    (hπₐ : G.IsDipath s t πₐ) (hπ_b : G.IsDipath s t π_b)
    (hdisj : PathsVertexDisjoint πₐ π_b)
    {q : ℕ} (hq : q < (tvdIndicesRight G s t πₐ π_b).length) :
    ∃ m n : ℕ, m ≤ n ∧ n < (tvdIndicesLeft G s t πₐ π_b).length ∧
      ∀ (p : ℕ) (hp : p < (tvdIndicesLeft G s t πₐ π_b).length),
        (IsTVD G s t
          (πₐ[(tvdIndicesLeft G s t πₐ π_b)[p]]'(by
            obtain ⟨_, hi1, _⟩ := tvdIndicesLeft_bounds (List.getElem_mem hp); omega))
          (π_b[(tvdIndicesRight G s t πₐ π_b)[q]]'(by
            obtain ⟨_, hj1, _⟩ := tvdIndicesRight_bounds (List.getElem_mem hq); omega))) ↔
        (m ≤ p ∧ p ≤ n) := by
  have hswapL : tvdIndicesLeft G s t π_b πₐ = tvdIndicesRight G s t πₐ π_b := by
    classical
    unfold tvdIndicesLeft tvdIndicesRight
    congr 1
    ext j
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨hj0, hj1, i, hi0, hi1, htvd⟩
      exact ⟨hj0, hj1, i, hi0, hi1, htvd.symm⟩
    · rintro ⟨hj0, hj1, i, hi0, hi1, htvd⟩
      exact ⟨hj0, hj1, i, hi0, hi1, htvd.symm⟩
  have hswapR : tvdIndicesRight G s t π_b πₐ = tvdIndicesLeft G s t πₐ π_b := by
    classical
    unfold tvdIndicesLeft tvdIndicesRight
    congr 1
    ext i
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨hi0, hi1, j, hj0, hj1, htvd⟩
      exact ⟨hi0, hi1, j, hj0, hj1, htvd.symm⟩
    · rintro ⟨hi0, hi1, j, hj0, hj1, htvd⟩
      exact ⟨hi0, hi1, j, hj0, hj1, htvd.symm⟩
  have hres := tvd_interval_left hπ_b hπₐ hdisj.symm (p := q) (by simpa [hswapL] using hq)
  obtain ⟨m, n, hmn, hnl, hiff⟩ := hres
  refine ⟨m, n, hmn, by simpa [hswapR] using hnl, fun p hp => ?_⟩
  have h1 := hiff p (by simpa [hswapR] using hp)
  have heqL : (tvdIndicesLeft G s t π_b πₐ)[q]'(by simpa [hswapL] using hq) =
      (tvdIndicesRight G s t πₐ π_b)[q]'hq := by simp [hswapL]
  have heqR : (tvdIndicesRight G s t π_b πₐ)[p]'(by simpa [hswapR] using hp) =
      (tvdIndicesLeft G s t πₐ π_b)[p]'hp := by simp [hswapR]
  rw [← h1]
  simp only [heqL, heqR]
  exact ⟨IsTVD.symm, IsTVD.symm⟩

end MengerAndMainTheorem

section QuadraticAndCyclicWitnesses

/-- Two parallel paths `s → a_0 → … → a_{m-1} → t` and `s → b_0 → … → b_{n-1} → t`,
realizing `m * n` distinct TVDs on `m + n + 2` vertices (`main.tex:645-646`). -/
@[expose, nolint defsWithUnderscore]
def twoParallelPathsDigraph (m n : ℕ) : Digraph (Bool ⊕ Fin m ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl false, .inr (.inl i) => i.1 = 0
    | .inr (.inl i), .inr (.inl i') => i.1 + 1 = i'.1
    | .inr (.inl i), .inl true => i.1 + 1 = m
    | .inl false, .inr (.inr j) => j.1 = 0
    | .inr (.inr j), .inr (.inr j') => j.1 + 1 = j'.1
    | .inr (.inr j), .inl true => j.1 + 1 = n
    | _, _ => False

/-- In `twoParallelPathsDigraph m n`, every pair `(a_i, b_j)` is a TVD, establishing that a
digraph on `m + n + 2` vertices can have `m * n` (quadratically many) TVDs (`main.tex:645-646`). -/
theorem twoParallelPathsDigraph_isTVD {m n : ℕ} (i : Fin m) (j : Fin n) :
    IsTVD (twoParallelPathsDigraph m n) (.inl false) (.inl true)
      (.inr (.inl i)) (.inr (.inr j)) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, fun p hp => ?_⟩
  have hpos := length_pos_of_isDipath hp
  have h0 := getElem_zero_of_isDipath hp hpos
  have hlast := getElem_last_of_isDipath hp hpos
  have hlen2 : 2 ≤ p.length := by
    by_contra hlt
    have h1 : p[0] = p[p.length - 1]'(by omega) := by congr 1; omega
    rw [h0, hlast] at h1
    simp at h1
  have hadj_step : ∀ k (hk : k + 1 < p.length),
      (twoParallelPathsDigraph m n).Adj p[k] p[k + 1] := fun k hk => by
    have hmem : (p[k], p[k + 1]) ∈ p.zip p.tail := by
      refine List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩
      · simp only [List.length_zip, List.length_tail]; omega
      · rw [List.getElem_zip, List.getElem_tail]
    exact Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2 _ hmem
  have hfirst := hadj_step 0 (by omega)
  rw [h0] at hfirst
  rcases hp1 : p[1]'(by omega) with b | (i0 | j0)
  · simp [hp1, twoParallelPathsDigraph] at hfirst
  · simp only [hp1, twoParallelPathsDigraph] at hfirst
    have hbranch : ∀ k (hk : k < m), ∃ hklen : k + 1 < p.length,
        p[k + 1]'hklen = Sum.inr (Sum.inl ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨by omega, ?_⟩
        rw [hp1]
        congr 2
        exact Fin.ext hfirst
      | succ k ih =>
        intro hk
        obtain ⟨hklen, hkval⟩ := ih (by omega)
        have hlt_last : k + 1 < p.length - 1 := by
          by_contra hge
          have heq : p.length - 1 = k + 1 := by omega
          have hcontra : p[k + 1]'hklen = Sum.inl true := by
            simpa [heq] using hlast
          rw [hkval] at hcontra
          simp at hcontra
        have hstep := hadj_step (k + 1) (by omega)
        rw [hkval] at hstep
        rcases hnext : p[k + 2]'(by omega) with b' | (i' | j')
        · cases b'
          · simp [hnext, twoParallelPathsDigraph] at hstep
          · simp [hnext, twoParallelPathsDigraph] at hstep; omega
        · simp only [hnext, twoParallelPathsDigraph] at hstep
          refine ⟨by omega, ?_⟩
          rw [hnext]
          congr 2
          exact Fin.ext hstep.symm
        · simp [hnext, twoParallelPathsDigraph] at hstep
    obtain ⟨hlen_i, hval_i⟩ := hbranch i.1 i.2
    exact Or.inl (hval_i ▸ List.getElem_mem hlen_i)
  · simp only [hp1, twoParallelPathsDigraph] at hfirst
    have hbranch : ∀ k (hk : k < n), ∃ hklen : k + 1 < p.length,
        p[k + 1]'hklen = Sum.inr (Sum.inr ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨by omega, ?_⟩
        rw [hp1]
        congr 2
        exact Fin.ext hfirst
      | succ k ih =>
        intro hk
        obtain ⟨hklen, hkval⟩ := ih (by omega)
        have hlt_last : k + 1 < p.length - 1 := by
          by_contra hge
          have heq : p.length - 1 = k + 1 := by omega
          have hcontra : p[k + 1]'hklen = Sum.inl true := by
            simpa [heq] using hlast
          rw [hkval] at hcontra
          simp at hcontra
        have hstep := hadj_step (k + 1) (by omega)
        rw [hkval] at hstep
        rcases hnext : p[k + 2]'(by omega) with b' | (i' | j')
        · cases b'
          · simp [hnext, twoParallelPathsDigraph] at hstep
          · simp [hnext, twoParallelPathsDigraph] at hstep; omega
        · simp [hnext, twoParallelPathsDigraph] at hstep
        · simp only [hnext, twoParallelPathsDigraph] at hstep
          refine ⟨by omega, ?_⟩
          rw [hnext]
          congr 2
          exact Fin.ext hstep.symm
    obtain ⟨hlen_j, hval_j⟩ := hbranch j.1 j.2
    exact Or.inr (hval_j ▸ List.getElem_mem hlen_j)

/-- Concrete cyclic digraph non-vacuity witness for `tvd_iff_no_crossingSeparator_and_not_bypassed`
(`main.tex:639-640`): a 6-vertex digraph containing the directed cycle `2 → 1 → 2` in which
`{1, 3}` is a valid TVD between `0` and `5`. -/
@[expose, nolint defsWithUnderscore] def cyclicTvdWitnessDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨
    (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

/-- Decidability of adjacency in `cyclicTvdWitnessDigraph`. -/
@[nolint defsWithUnderscore]
local instance instDecidableRelCyclicTvdWitness :
    DecidableRel cyclicTvdWitnessDigraph.Adj := fun u v => by
  unfold cyclicTvdWitnessDigraph
  infer_instance

/-- Non-vacuity witness confirming TVD property theorem (Section 4.1) holds on a genuine cyclic
digraph (`main.tex:639-640`). -/
theorem cyclicTvdWitness_valid :
    cyclicTvdWitnessDigraph.Adj 1 2 ∧ cyclicTvdWitnessDigraph.Adj 2 1 ∧
    cyclicTvdWitnessDigraph.IsDipath 0 5 [0, 1, 2, 5] ∧
    cyclicTvdWitnessDigraph.IsDipath 0 5 [0, 3, 4, 5] ∧
    PathsVertexDisjoint ([0, 1, 2, 5] : List (Fin 6)) ([0, 3, 4, 5] : List (Fin 6)) ∧
    IsTVD cyclicTvdWitnessDigraph 0 5 1 3 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, rfl, rfl, by decide⟩
  · exact ⟨by decide, rfl, rfl, by decide⟩
  · intro v; revert v; decide
  · refine ⟨by decide, by decide, by decide, by decide, by decide, fun p hp => ?_⟩
    rcases p with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp [Digraph.IsDipath] at hp
    · obtain ⟨-, hhead, hlast, -⟩ := hp
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
      exact absurd (hhead.symm.trans hlast) (by decide)
    · obtain ⟨_, hhead, -, hchain⟩ := hp
      obtain rfl : x = 0 := by simpa using hhead
      have hadj : cyclicTvdWitnessDigraph.Adj 0 y := (List.isChain_cons_cons.mp hchain).1
      simp only [cyclicTvdWitnessDigraph] at hadj
      rcases hadj with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (by simp)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact Or.inr (by simp)
      · exact absurd h (by decide)
      · exact absurd h (by decide)

end QuadraticAndCyclicWitnesses

end Papers.arxiv_2406_14190

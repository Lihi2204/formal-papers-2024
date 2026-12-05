module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Section 3.1 (`obs:obs1`): Sibling-Leaf Amalgamation Parity Configuration

This module formalizes `obs:obs1` (`main.tex:786-802`) of `arXiv:2407.00237`, including a Case-1
counterexample showing that the literal Equation (2) fails without the `a ≠ b` guard and the sharp
repaired direct- and via-path merge equations for amalgamations of sibling leaves along a 3-clique.

## Main results

* `Papers.arxiv_2407_00237.counterexample_obs_sibling_merge_literal`: 5-vertex Case-1
  counterexample to Equation (2) of `obs:obs1` when `a = b` is not excluded.
* `Papers.arxiv_2407_00237.parityConfig_sibling_merge_dir` and
  `Papers.arxiv_2407_00237.parityConfig_sibling_merge_via`: sharp repaired sibling-leaf merge
  equations (`obs:obs1`, `a ≠ b`).
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

/-! ### 1. Sibling-leaf merge (`obs:obs1`, `main.tex:786-802`) -/

section SiblingMerge

/-- Vertex type of the amalgamation of a family of digraphs `{L a}_{a : ι}` along three shared
terminals `v a : Fin 3 → V a`: shared terminals `Sum.inl i` and per-piece interiors
`Sum.inr ⟨a, x⟩` where `x ∉ range (v a)`. -/
abbrev SiblingVert {ι : Type*} (V : ι → Type*) (v : ∀ a, Fin 3 → V a) : Type _ :=
  Fin 3 ⊕ Σ a : ι, {x : V a // ∀ i : Fin 3, x ≠ v a i}

/-- Canonical injection of piece `a`'s vertex set `V a` into `SiblingVert V v`. -/
noncomputable def siblingEmbed {ι : Type*} {V : ι → Type*} (v : ∀ a, Fin 3 → V a)
    (a : ι) (x : V a) : SiblingVert V v := by
  classical
  exact if h : ∃ i : Fin 3, x = v a i then Sum.inl h.choose
  else Sum.inr ⟨a, ⟨x, fun i hi ↦ h ⟨i, hi⟩⟩⟩

theorem siblingEmbed_term {ι : Type*} {V : ι → Type*} {v : ∀ a, Fin 3 → V a}
    (hv : ∀ a, Function.Injective (v a)) (a : ι) (i : Fin 3) :
    siblingEmbed v a (v a i) = Sum.inl i := by
  classical
  have hex : ∃ j : Fin 3, v a i = v a j := ⟨i, rfl⟩
  simp only [siblingEmbed, hex, ↓reduceDIte]
  exact congrArg Sum.inl (hv a hex.choose_spec).symm

theorem siblingEmbed_injective {ι : Type*} {V : ι → Type*} {v : ∀ a, Fin 3 → V a}
    (a : ι) : Function.Injective (siblingEmbed v a) := by
  classical
  intro x y hxy
  by_cases hx : ∃ i, x = v a i <;> by_cases hy : ∃ j, y = v a j
  · simp only [siblingEmbed, hx, hy, ↓reduceDIte, Sum.inl.injEq] at hxy
    exact hx.choose_spec.trans (by rw [hxy]; exact hy.choose_spec.symm)
  · simp only [siblingEmbed, hx, hy, ↓reduceDIte] at hxy
    cases hxy
  · simp only [siblingEmbed, hx, hy, ↓reduceDIte] at hxy
    cases hxy
  · simp only [siblingEmbed, hx, hy, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
      true_and, Subtype.mk.injEq] at hxy
    exact hxy

/-- Directed union (amalgamation along the 3 shared terminals) of sibling leaves `{L a}`. -/
noncomputable def dirSiblingSum {ι : Type*} {V : ι → Type*} (L : ∀ a, Digraph (V a))
    (v : ∀ a, Fin 3 → V a) : Digraph (SiblingVert V v) where
  Adj x y := ∃ a : ι, ∃ p q : V a, (L a).Adj p q ∧
    siblingEmbed v a p = x ∧ siblingEmbed v a q = y

/-- A 5-vertex digraph with a single bad pair `(0, 1)` on `(0, 1, 2)`, providing a Case-1
counterexample to Equation (2) of `obs:obs1` (`main.tex:799-801`) when `a = b` is not excluded. -/
@[expose] def obs1CounterexampleDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

/-- Case-1 counterexample to literal Equation (2) of `obs:obs1` (`main.tex:799-801`): for a single
piece (`ℓ = 1`), `0 ∈ Dir(v₀, v₁)` and `1 ∈ Dir(v₁, v₂)`, so allowing `a = b` yields
`0 + 1 = 1 ∈ (Dir ⊞ Dir) \ Dir(v₀, v₂)`, yet `1 ∉ Via(v₀, v₁, v₂)` because the two direct paths
share internal vertex `3`. -/
theorem counterexample_obs_sibling_merge_literal :
    let v : Fin 3 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
    let P := parityConfigOf obs1CounterexampleDigraph v
    (0 : ZMod 2) ∈ P.dir 0 1 ∧ (1 : ZMod 2) ∈ P.dir 1 2 ∧
    (1 : ZMod 2) ∉ P.dir 0 2 ∧ (1 : ZMod 2) ∉ P.via 0 1 2 := by
  intro v P
  have h01 : (0 : ZMod 2) ∈ P.dir 0 1 := by
    rw [mem_parityConfigOf_dir _ _ (by decide)]
    refine ⟨by decide, [0, 3, 1], ?_, by decide⟩
    rw [isDipath_deleteVertex_iff (by decide)]
    refine ⟨⟨by decide, rfl, rfl, ?_⟩, by decide⟩
    simp [obs1CounterexampleDigraph]
  have h12 : (1 : ZMod 2) ∈ P.dir 1 2 := by
    rw [mem_parityConfigOf_dir _ _ (by decide)]
    refine ⟨by decide, [1, 4, 3, 2], ?_, by decide⟩
    rw [isDipath_deleteVertex_iff (by decide)]
    refine ⟨⟨by decide, rfl, rfl, ?_⟩, by decide⟩
    simp [obs1CounterexampleDigraph]
  have hno02 : (1 : ZMod 2) ∉ P.dir 0 2 := by
    rw [mem_parityConfigOf_dir _ _ (by decide)]
    rintro ⟨_, Q, hQ, hpar⟩
    rw [isDipath_deleteVertex_iff (by decide)] at hQ
    obtain ⟨hQd, hno1⟩ := hQ
    rcases Q with _ | ⟨a, rest⟩
    · exact absurd rfl (isDipath_ne_nil hQd)
    have ha : a = 0 := Option.some.inj hQd.2.1; subst ha
    rcases rest with _ | ⟨b, rest'⟩
    · exact absurd (Option.some.inj hQd.2.2.1 : (0 : Fin 5) = 2) (by decide)
    have hch1 := List.isChain_cons_cons.mp hQd.2.2.2
    have hb : b = 3 := by rcases hch1.1 with h | h | h | h | h <;> simp_all
    subst hb
    rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (by simpa [v] using hQd.2.2.1 : (3 : Fin 5) = 2) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc : c = 1 ∨ c = 2 := by rcases hch2.1 with h | h | h | h | h <;> simp_all
    rcases hc with rfl | rfl
    · exact hno1 (by simp [v, thirdFin3_eq_ite])
    · rcases rest'' with _ | ⟨d, _⟩
      · exact absurd hpar (by decide)
      · have hch3 := List.isChain_cons_cons.mp hch2.2
        rcases hch3.1 with h | h | h | h | h <;> simp_all
  have hno_via : (1 : ZMod 2) ∉ P.via 0 1 2 := by
    rw [mem_parityConfigOf_via _ _ (by decide) (by decide) (by decide)]
    rintro ⟨⟨_, _, _, Q, hQd, h1mem, _⟩, _⟩
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, hdisj, _, _⟩ := isDipath_split_at hQd h1mem
    -- `Q₁ : 0 → 1` must pass through `3`, and `Q₂ : 1 → 2` must also pass through `3`.
    have h3_in_Q1 : (3 : Fin 5) ∈ Q₁ := by
      rcases Q₁ with _ | ⟨a, rest⟩
      · exact absurd rfl (isDipath_ne_nil hQ₁)
      have ha : a = 0 := Option.some.inj hQ₁.2.1; subst ha
      rcases rest with _ | ⟨b, _⟩
      · exact absurd (Option.some.inj hQ₁.2.2.1 : (0 : Fin 5) = 1) (by decide)
      have hb : b = 3 := by
        rcases (List.isChain_cons_cons.mp hQ₁.2.2.2).1 with h | h | h | h | h <;> simp_all
      subst hb; simp
    have h3_in_Q2 : (3 : Fin 5) ∈ Q₂ := by
      rcases Q₂ with _ | ⟨a, rest⟩
      · exact absurd rfl (isDipath_ne_nil hQ₂)
      have ha : a = 1 := Option.some.inj hQ₂.2.1; subst ha
      rcases rest with _ | ⟨b, rest'⟩
      · exact absurd (Option.some.inj hQ₂.2.2.1 : (1 : Fin 5) = 2) (by decide)
      have hch1 := List.isChain_cons_cons.mp hQ₂.2.2.2
      have hb : b = 4 := by rcases hch1.1 with h | h | h | h | h <;> simp_all
      subst hb
      rcases rest' with _ | ⟨c, _⟩
      · exact absurd (by simpa [v] using hQ₂.2.2.1 : (4 : Fin 5) = 2) (by decide)
      have hc : c = 3 := by
        rcases (List.isChain_cons_cons.mp hch1.2).1 with h | h | h | h | h <;> simp_all
      subst hc; simp
    exact absurd (hdisj 3 h3_in_Q1 h3_in_Q2) (by decide)
  exact ⟨h01, h12, hno02, hno_via⟩

/-- Helper: any simple dipath in `dirSiblingSum L v` between distinct terminals `Sum.inl i` and
`Sum.inl j` avoiding `Sum.inl (thirdFin3 i j)` lies entirely inside a single piece `L a`. -/
private lemma sibling_direct_path_in_single_piece {ι : Type*} {V : ι → Type*}
    {L : ∀ a, Digraph (V a)} {v : ∀ a, Fin 3 → V a} (hv : ∀ a, Function.Injective (v a))
    {i j : Fin 3} (hij : i ≠ j) {P : List (SiblingVert V v)}
    (hP : (dirSiblingSum L v).IsDipath (Sum.inl i) (Sum.inl j) P)
    (hno : Sum.inl (thirdFin3 i j) ∉ P) :
    ∃ a : ι, ∃ Q : List (V a), (L a).IsDipath (v a i) (v a j) Q ∧
      v a (thirdFin3 i j) ∉ Q ∧ P = Q.map (siblingEmbed v a) := by
  classical
  -- `P` has length `≥ 2` since `i ≠ j`.
  rcases P with _ | ⟨x0, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have hx0 : x0 = Sum.inl i := Option.some.inj hP.2.1; subst hx0
  rcases rest with _ | ⟨x1, rest'⟩
  · exact absurd (Sum.inl.inj (Option.some.inj hP.2.2.1)) hij
  have hch1 := List.isChain_cons_cons.mp hP.2.2.2
  obtain ⟨a, p0, p1, hadj0, hp0, hp1⟩ := hch1.1
  have hp0_eq : p0 = v a i :=
    siblingEmbed_injective a (hp0.trans (siblingEmbed_term hv a i).symm)
  subst hp0_eq
  -- By induction along `x1 :: rest'`, every remaining vertex is in piece `a` and does not hit any
  -- terminal before the final vertex `Sum.inl j`.
  have htail : ∀ (l : List (SiblingVert V v)) (cur : V a),
      l.Nodup → (Sum.inl i ∉ l) → (Sum.inl (thirdFin3 i j) ∉ l) →
      l.head? = some (siblingEmbed v a cur) → l.getLast? = some (Sum.inl j) →
      l.IsChain (dirSiblingSum L v).Adj →
      ∃ Q : List (V a), (L a).IsDipath cur (v a j) Q ∧
        v a i ∉ Q ∧ v a (thirdFin3 i j) ∉ Q ∧ l = Q.map (siblingEmbed v a) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hh; simp at hh
    | cons y ys ih =>
      intro cur hnd hnoi hnok hh hl hch
      have hy : y = siblingEmbed v a cur := Option.some.inj hh
      subst y
      have hcur_nei : cur ≠ v a i := fun h ↦ hnoi (by simp [h, siblingEmbed_term hv])
      have hcur_nek : cur ≠ v a (thirdFin3 i j) :=
        fun h ↦ hnok (by simp [h, siblingEmbed_term hv])
      cases ys with
      | nil =>
        have heq : siblingEmbed v a cur = Sum.inl j := by simpa using hl
        have hcur_j : cur = v a j :=
          siblingEmbed_injective a (heq.trans (siblingEmbed_term hv a j).symm)
        subst hcur_j
        refine ⟨[v a j], isDipath_singleton (L a) (v a j), by simp [hcur_nei.symm],
          by simp [hcur_nek.symm], by simp⟩
      | cons z zs =>
        have hcur_nej : cur ≠ v a j := by
          intro h
          rw [h, siblingEmbed_term hv] at hnd
          have hjmem : Sum.inl j ∈ z :: zs := List.mem_of_getLast? (by simpa using hl)
          exact (List.nodup_cons.mp hnd).1 hjmem
        have hcur_inr : ∀ k : Fin 3, cur ≠ v a k := by
          intro k
          have hk3 : k = i ∨ k = j ∨ k = thirdFin3 i j := by
            fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
          rcases hk3 with rfl | rfl | rfl
          · exact hcur_nei
          · exact hcur_nej
          · exact hcur_nek
        have hstep := List.isChain_cons_cons.mp hch
        obtain ⟨b, q0, q1, hqadj, hq0, hq1⟩ := hstep.1
        have hnot_ex_a : ¬ ∃ k : Fin 3, cur = v a k := fun ⟨k, hk⟩ ↦ hcur_inr k hk
        have hcur_val : siblingEmbed v a cur = Sum.inr ⟨a, ⟨cur, hcur_inr⟩⟩ := by
          simp [siblingEmbed, hnot_ex_a]
        rw [hcur_val] at hq0
        have hba : b = a := by
          by_cases hex : ∃ k : Fin 3, q0 = v b k
          · simp [siblingEmbed, hex] at hq0
          · simp only [siblingEmbed, hex, ↓reduceDIte, Sum.inr.injEq] at hq0
            exact congrArg Sigma.fst hq0
        subst hba
        have hq0_cur : q0 = cur :=
          siblingEmbed_injective b (hq0.trans hcur_val.symm)
        subst q0
        have hnd' := List.nodup_cons.mp hnd
        obtain ⟨Q, hQ, hQnoi, hQnok, hQeq⟩ := ih q1 hnd'.2
          (fun h ↦ hnoi (List.mem_cons_of_mem _ h))
          (fun h ↦ hnok (List.mem_cons_of_mem _ h))
          (by simp [hq1]) (by simpa using hl) hstep.2
        have hcur_notQ : cur ∉ Q := by
          intro hm
          apply hnd'.1
          rw [hQeq]
          exact List.mem_map_of_mem hm
        refine ⟨cur :: Q, ?_, ?_, ?_, by simp [hQeq]⟩
        · refine ⟨List.nodup_cons.mpr ⟨hcur_notQ, hQ.1⟩, rfl, ?_, ?_⟩
          · cases hQ_eq : Q with
            | nil => exact absurd hQ_eq (isDipath_ne_nil hQ)
            | cons w ws => simpa [hQ_eq] using hQ.2.2.1
          · cases hQ_eq : Q with
            | nil => exact absurd hQ_eq (isDipath_ne_nil hQ)
            | cons w ws =>
              have hw : w = q1 := Option.some.inj (by simpa [hQ_eq] using hQ.2.1)
              subst hw
              exact List.isChain_cons_cons.mpr ⟨hqadj, hQ_eq ▸ hQ.2.2.2⟩
        · simp [hcur_nei.symm, hQnoi]
        · simp [hcur_nek.symm, hQnok]
  have hnd := List.nodup_cons.mp hP.1
  obtain ⟨Q, hQ, hQnoi, hQnok, hQeq⟩ := htail (x1 :: rest') p1 hnd.2 hnd.1
    (fun h ↦ hno (List.mem_cons_of_mem _ h))
    (by simp [hp1]) (by simpa using hP.2.2.1) hch1.2
  refine ⟨a, v a i :: Q, ?_, ?_, ?_⟩
  · refine ⟨List.nodup_cons.mpr ⟨hQnoi, hQ.1⟩, rfl, ?_, ?_⟩
    · cases hQ_eq : Q with
      | nil => exact absurd hQ_eq (isDipath_ne_nil hQ)
      | cons w ws => simpa [hQ_eq] using hQ.2.2.1
    · cases hQ_eq : Q with
      | nil => exact absurd hQ_eq (isDipath_ne_nil hQ)
      | cons w ws =>
        have hw : w = p1 := Option.some.inj (by simpa [hQ_eq] using hQ.2.1)
        subst hw
        exact List.isChain_cons_cons.mpr ⟨hadj0, hQ_eq ▸ hQ.2.2.2⟩
  · simp [(hv a).ne (thirdFin3_ne hij).1, hQnok]
  · simp [siblingEmbed_term hv, hQeq]

/-- Repaired `obs:obs1` (`main.tex:797-798`), direct-path equation: the direct parities of a
sibling-leaf amalgamation equal the union of direct parities across all pieces `a : ι`. -/
theorem parityConfig_sibling_merge_dir {ι : Type*} {V : ι → Type*}
    (L : ∀ a, Digraph (V a)) (v : ∀ a, Fin 3 → V a) (hv : ∀ a, Function.Injective (v a))
    {i j : Fin 3} (hij : i ≠ j) {p : ZMod 2} :
    p ∈ (parityConfigOf (dirSiblingSum L v) Sum.inl).dir i j ↔
      ∃ a : ι, p ∈ (parityConfigOf (L a) (v a)).dir i j := by
  rw [mem_parityConfigOf_dir _ _ hij]
  constructor
  · rintro ⟨_, P, hP, hpar⟩
    rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (Sum.inl.inj h).symm)] at hP
    obtain ⟨a, Q, hQ, hno, hPeq⟩ := sibling_direct_path_in_single_piece hv hij hP.1 hP.2
    refine ⟨a, ?_⟩
    rw [mem_parityConfigOf_dir _ _ hij]
    refine ⟨hij, Q, ?_, ?_⟩
    · rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv a h).symm)]
      exact ⟨hQ, hno⟩
    · rw [← hpar, hPeq, pathParity_map]
  · rintro ⟨a, hp⟩
    rw [mem_parityConfigOf_dir _ _ hij] at hp
    obtain ⟨_, Q, hQ, hpar⟩ := hp
    rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv a h).symm)] at hQ
    refine ⟨hij, Q.map (siblingEmbed v a), ?_, by rw [pathParity_map, hpar]⟩
    rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (Sum.inl.inj h).symm)]
    refine ⟨?_, ?_⟩
    · have hmap := isDipath_map (H := dirSiblingSum L v) (siblingEmbed v a)
        (siblingEmbed_injective a) (fun x y h ↦ ⟨a, x, y, h, rfl, rfl⟩) hQ.1
      rwa [siblingEmbed_term hv, siblingEmbed_term hv] at hmap
    · intro hmem
      obtain ⟨x, hxQ, hxeq⟩ := List.mem_map.mp hmem
      have hxv : x = v a (thirdFin3 i j) :=
        siblingEmbed_injective a (hxeq.trans (siblingEmbed_term hv a (thirdFin3 i j)).symm)
      exact hQ.2 (hxv ▸ hxQ)

/-- Repaired `obs:obs1` (`main.tex:799-801`), via-path equation with the required `a ≠ b` guard:
a parity `p` lies in `Via(v_i, v_k, v_j)` of the sibling-leaf amalgamation iff it is NOT a direct
parity and either comes from a single piece's `Via` (or same-piece non-direct path) or sums a
direct path `v_i → v_k` in piece `a` with a direct path `v_k → v_j` in a **distinct** piece
`b ≠ a`. -/
theorem parityConfig_sibling_merge_via {ι : Type*} {V : ι → Type*}
    (L : ∀ a, Digraph (V a)) (v : ∀ a, Fin 3 → V a) (hv : ∀ a, Function.Injective (v a))
    {i k j : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p : ZMod 2} :
    p ∈ (parityConfigOf (dirSiblingSum L v) Sum.inl).via i k j ↔
      p ∉ (parityConfigOf (dirSiblingSum L v) Sum.inl).dir i j ∧
      ((∃ a : ι, p ∈ (parityConfigOf (L a) (v a)).via i k j) ∨
       (∃ a b : ι, a ≠ b ∧
         p ∈ parityBoxplus ((parityConfigOf (L a) (v a)).dir i k)
           ((parityConfigOf (L b) (v b)).dir k j))) := by
  have hk_third : thirdFin3 i j = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
  have hj_third : thirdFin3 i k = j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
  have hi_third : thirdFin3 k j = i := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
  rw [mem_parityConfigOf_via _ _ hij hik hjk, mem_parityConfigOf_dir _ _ hij]
  constructor
  · rintro ⟨⟨_, _, _, P, hP, hkmem, hpar⟩, hnodir⟩
    refine ⟨hnodir, ?_⟩
    obtain ⟨P₁, P₂, hP₁, hP₂, _, hdisj, _, hparsum⟩ := isDipath_split_at hP hkmem
    have hno_j_P1 : Sum.inl (thirdFin3 i k) ∉ P₁ := by
      rw [hj_third]
      intro hj1
      have hjk' : (Sum.inl j : SiblingVert V v) = Sum.inl k :=
        hdisj _ hj1 (isDipath_end_mem hP₂)
      exact hjk (Sum.inl.inj hjk')
    have hno_i_P2 : Sum.inl (thirdFin3 k j) ∉ P₂ := by
      rw [hi_third]
      intro hi2
      have hik' : (Sum.inl i : SiblingVert V v) = Sum.inl k :=
        hdisj _ (isDipath_start_mem hP₁) hi2
      exact hik (Sum.inl.inj hik')
    obtain ⟨a, Q₁, hQ₁, hno1, hP1eq⟩ := sibling_direct_path_in_single_piece hv hik hP₁ hno_j_P1
    obtain ⟨b, Q₂, hQ₂, hno2, hP2eq⟩ := sibling_direct_path_in_single_piece hv hjk.symm hP₂ hno_i_P2
    by_cases hab : a = b
    · subst hab
      left
      refine ⟨a, ?_⟩
      rw [mem_parityConfigOf_via _ _ hij hik hjk]
      refine ⟨⟨hij, hik, hjk, Q₁ ++ Q₂.tail, ?_, ?_, ?_⟩, ?_⟩
      · have hdisjQ : ∀ x, x ∈ Q₁ → x ∈ Q₂ → x = v a k := by
          intro x hx1 hx2
          have hmem1 : siblingEmbed v a x ∈ P₁ := by rw [hP1eq]; exact List.mem_map_of_mem hx1
          have hmem2 : siblingEmbed v a x ∈ P₂ := by rw [hP2eq]; exact List.mem_map_of_mem hx2
          exact siblingEmbed_injective a
            ((hdisj _ hmem1 hmem2).trans (siblingEmbed_term hv a k).symm)
        exact (isDipath_append_of_inter_eq hQ₁ hQ₂ hdisjQ).1
      · exact List.mem_append_left _ (isDipath_end_mem hQ₁)
      · have hdisjQ : ∀ x, x ∈ Q₁ → x ∈ Q₂ → x = v a k := by
          intro x hx1 hx2
          have hmem1 : siblingEmbed v a x ∈ P₁ := by rw [hP1eq]; exact List.mem_map_of_mem hx1
          have hmem2 : siblingEmbed v a x ∈ P₂ := by rw [hP2eq]; exact List.mem_map_of_mem hx2
          exact siblingEmbed_injective a
            ((hdisj _ hmem1 hmem2).trans (siblingEmbed_term hv a k).symm)
        rw [(isDipath_append_of_inter_eq hQ₁ hQ₂ hdisjQ).2, ← pathParity_map (siblingEmbed v a) Q₁,
          ← pathParity_map (siblingEmbed v a) Q₂, ← hP1eq, ← hP2eq, ← hparsum, hpar]
      · intro hdir_a
        apply hnodir
        rw [← mem_parityConfigOf_dir _ _ hij]
        exact (parityConfig_sibling_merge_dir L v hv hij).mpr
          ⟨a, (mem_parityConfigOf_dir _ _ hij).mpr hdir_a⟩
    · right
      refine ⟨a, b, hab, ?_⟩
      rw [mem_parityBoxplus]
      refine ⟨pathParity Q₁, ?_, pathParity Q₂, ?_, ?_⟩
      · rw [mem_parityConfigOf_dir _ _ hik]
        refine ⟨hik, Q₁, ?_, rfl⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hik).1 (hv a h).symm)]
        exact ⟨hQ₁, hno1⟩
      · rw [mem_parityConfigOf_dir _ _ hjk.symm]
        refine ⟨hjk.symm, Q₂, ?_, rfl⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hjk.symm).1 (hv b h).symm)]
        exact ⟨hQ₂, hno2⟩
      · rw [← pathParity_map (siblingEmbed v a) Q₁, ← pathParity_map (siblingEmbed v b) Q₂,
          ← hP1eq, ← hP2eq, ← hparsum, hpar]
  · rintro ⟨hnodir, (⟨a, hvia_a⟩ | ⟨a, b, hab, hbox⟩)⟩
    · rw [mem_parityConfigOf_via _ _ hij hik hjk] at hvia_a
      obtain ⟨⟨_, _, _, Q, hQ, hkQ, hpar⟩, _⟩ := hvia_a
      refine ⟨⟨hij, hik, hjk, Q.map (siblingEmbed v a), ?_, ?_, by rw [pathParity_map, hpar]⟩,
        hnodir⟩
      · have hmap := isDipath_map (H := dirSiblingSum L v) (siblingEmbed v a)
          (siblingEmbed_injective a) (fun x y h ↦ ⟨a, x, y, h, rfl, rfl⟩) hQ
        rwa [siblingEmbed_term hv, siblingEmbed_term hv] at hmap
      · rw [← siblingEmbed_term hv a k]
        exact List.mem_map_of_mem hkQ
    · rw [mem_parityBoxplus] at hbox
      obtain ⟨p₁, hp₁, p₂, hp₂, hpsum⟩ := hbox
      rw [mem_parityConfigOf_dir _ _ hik] at hp₁
      rw [mem_parityConfigOf_dir _ _ hjk.symm] at hp₂
      obtain ⟨_, Q₁, hQ₁, hp1eq⟩ := hp₁
      obtain ⟨_, Q₂, hQ₂, hp2eq⟩ := hp₂
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hik).1 (hv a h).symm)] at hQ₁
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hjk.symm).1 (hv b h).symm)] at hQ₂
      have hP₁ := isDipath_map (H := dirSiblingSum L v) (siblingEmbed v a)
        (siblingEmbed_injective a) (fun x y h ↦ ⟨a, x, y, h, rfl, rfl⟩) hQ₁.1
      rw [siblingEmbed_term hv, siblingEmbed_term hv] at hP₁
      have hP₂ := isDipath_map (H := dirSiblingSum L v) (siblingEmbed v b)
        (siblingEmbed_injective b) (fun x y h ↦ ⟨b, x, y, h, rfl, rfl⟩) hQ₂.1
      rw [siblingEmbed_term hv, siblingEmbed_term hv] at hP₂
      have hdisj : ∀ x, x ∈ Q₁.map (siblingEmbed v a) → x ∈ Q₂.map (siblingEmbed v b) →
          x = Sum.inl k := by
        intro x hx1 hx2
        obtain ⟨q₁, hq1Q, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨q₂, hq2Q, hqeq⟩ := List.mem_map.mp hx2
        classical
        by_cases h1 : ∃ t : Fin 3, q₁ = v a t
        · obtain ⟨t, rfl⟩ := h1
          rw [siblingEmbed_term hv] at hqeq ⊢
          have hq2t : q₂ = v b t :=
            siblingEmbed_injective b (hqeq.trans (siblingEmbed_term hv b t).symm)
          have ht3 : t = i ∨ t = j ∨ t = k := by
            fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;> simp_all
          rcases ht3 with rfl | rfl | rfl
          · exfalso; exact hQ₂.2 (by rw [hi_third]; exact hq2t ▸ hq2Q)
          · exfalso; exact hQ₁.2 (by rw [hj_third]; exact hq1Q)
          · rfl
        · exfalso
          by_cases h2 : ∃ t : Fin 3, q₂ = v b t
          · simp [siblingEmbed, h1, h2] at hqeq
          · simp only [siblingEmbed, h1, h2, ↓reduceDIte, Sum.inr.injEq] at hqeq
            exact hab (congrArg Sigma.fst hqeq).symm
      have hcat := isDipath_append_of_inter_eq hP₁ hP₂ hdisj
      refine ⟨⟨hij, hik, hjk, Q₁.map (siblingEmbed v a) ++ (Q₂.map (siblingEmbed v b)).tail,
        hcat.1, List.mem_append_left _ (isDipath_end_mem hP₁), ?_⟩, hnodir⟩
      rw [hcat.2, pathParity_map, pathParity_map, hp1eq, hp2eq, hpsum]

end SiblingMerge

end Papers.arxiv_2407_00237

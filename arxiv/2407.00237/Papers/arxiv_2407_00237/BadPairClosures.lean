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
# Appendix A.4: Algebraic Validity, Bad-Pair Closures, Extension Lemma, and `obs:bad_pairs_struct`

This module formalizes Appendix A.4 (`main.tex:1790-1985`) of `arXiv:2407.00237`, including Case-1
counterexamples and sharp repairs for the closure subconfiguration claim (`main.tex:1846-1850`) and
the closure extension lemma (`main.tex:1872-1885`), together with all four parts of
`obs:bad_pairs_struct` (`main.tex:1918-1939`) and the upper bound of at most `6` bad pairs
(`main.tex:1954-1956`).

## Main results

* `Papers.arxiv_2407_00237.isAlgebraicallyValid_of_isRealizable`: every realizable 3-terminal
  parity configuration satisfies `IsAlgebraicallyValid`.
* `Papers.arxiv_2407_00237.counterexample_claim_closure_subconfig_literal` and
  `Papers.arxiv_2407_00237.closure_subconfig_repaired`: Case-1 counterexample and sharp repair
  for the closure subconfiguration claim (`main.tex:1846-1850`).
* `Papers.arxiv_2407_00237.counterexample_lemma_closure_extension_literal`,
  `Papers.arxiv_2407_00237.extendWithDirs`, and
  `Papers.arxiv_2407_00237.parityConfig_extend_closure`: Case-1 counterexample and repaired
  extension lemma (`main.tex:1872-1885`).
* `Papers.arxiv_2407_00237.obs_bad_pairs_struct` and
  `Papers.arxiv_2407_00237.card_badPairs_le_six`: `obs:bad_pairs_struct` (`main.tex:1918-1939`)
  and the `≤ 6` bad-pair bound (`main.tex:1954-1956`).
-/

public section

namespace Papers.arxiv_2407_00237

/-! ### 1. Realizable configurations satisfy `IsAlgebraicallyValid` -/

section AlgebraicValidity

private lemma zmod2_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a + 1 = b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private lemma zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private lemma zmod2_sum_eq_cases {a b c d : ZMod 2} (h : a + b = c + d) :
    (c = a ∧ d = b) ∨ (c = a + 1 ∧ d = b + 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd h (by decide)

/-- Every realizable 3-terminal parity configuration satisfies `IsAlgebraicallyValid`
(`main.tex:725-733`, `1805-1820`). -/
theorem isAlgebraicallyValid_of_isRealizable {P : ParityConfig} (h : IsRealizable P) :
    IsAlgebraicallyValid P := by
  classical
  obtain ⟨V, L, v, hv, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i k j hij hik hjk
    rw [Finset.disjoint_left]
    intro p hpv hpd
    rw [mem_parityConfigOf_via _ _ hij hik hjk] at hpv
    rw [mem_parityConfigOf_dir _ _ hij] at hpd
    exact hpv.2 hpd
  · intro i k j hij hik hjk p hp
    rw [mem_parityConfigOf_via _ _ hij hik hjk] at hp
    obtain ⟨⟨_, _, _, Q, hQ, hkQ, hpar⟩, _⟩ := hp
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, hdisj, _, hpsum⟩ := isDipath_split_at hQ hkQ
    rw [mem_parityBoxplus]
    have hj_third : thirdFin3 i k = j := by
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [thirdFin3_eq_ite]
    have hi_third : thirdFin3 k j = i := by
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [thirdFin3_eq_ite]
    refine ⟨pathParity Q₁, ?_, pathParity Q₂, ?_, by rw [← hpsum, hpar]⟩
    · rw [mem_parityConfigOf_dir _ _ hik]
      refine ⟨hik, Q₁, ?_, rfl⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hik).1 (hv h).symm)]
      refine ⟨hQ₁, fun hj1 ↦ hjk (hv (hdisj _ (hj_third ▸ hj1) (isDipath_end_mem hQ₂)))⟩
    · rw [mem_parityConfigOf_dir _ _ hjk.symm]
      refine ⟨hjk.symm, Q₂, ?_, rfl⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hjk.symm).1 (hv h).symm)]
      refine ⟨hQ₂, fun hi2 ↦ hik (hv (hdisj _ (isDipath_start_mem hQ₁) (hi_third ▸ hi2)))⟩
  · intro i j k x y ⟨hij, hjk, hik, hx, hy, hnodir, hnovia⟩
    rw [mem_parityConfigOf_dir _ _ hij] at hx
    rw [mem_parityConfigOf_dir _ _ hjk] at hy
    obtain ⟨_, P₁, hP₁, hxpar⟩ := hx
    obtain ⟨_, P₂, hP₂, hypar⟩ := hy
    rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv h).symm)] at hP₁
    rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hjk).1 (hv h).symm)] at hP₂
    have hj_third : thirdFin3 i k = j := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
    -- `P₁` and `P₂` must share a vertex `z ≠ v j`; otherwise `P₁ ++ P₂.tail` is a `Via` path.
    have hinter : ∃ m : ℕ, ∃ hm : m < P₁.length, P₁[m] ∈ P₂ ∧ P₁[m] ≠ v j := by
      by_contra hno
      push Not at hno
      have hdisj : ∀ z, z ∈ P₁ → z ∈ P₂ → z = v j := by
        intro z hz1 hz2
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hz1
        exact hno m hm hz2
      have hcat := isDipath_append_of_inter_eq hP₁.1 hP₂.1 hdisj
      apply hnovia
      rw [mem_parityConfigOf_via _ _ hik hij hjk.symm]
      refine ⟨⟨hik, hij, hjk.symm, P₁ ++ P₂.tail, hcat.1,
        List.mem_append_left _ (isDipath_end_mem hP₁.1), by rw [hcat.2, hxpar, hypar]⟩, ?_⟩
      rwa [← mem_parityConfigOf_dir _ _ hik]
    let m := Nat.find hinter
    obtain ⟨hm_lt, hzm_P2, hzm_nej⟩ := Nat.find_spec hinter
    set z := P₁[m]
    have hm_min : ∀ r < m, ∀ hr : r < P₁.length, P₁[r] ∈ P₂ → P₁[r] = v j := by
      intro r hr hrlt hmem
      by_contra hne
      exact Nat.find_min hinter hr ⟨hrlt, hmem, hne⟩
    obtain ⟨Q₁, Q₁b, hQ₁, _, hP1cat, _, _, _⟩ := isDipath_split_at hP₁.1 (List.getElem_mem hm_lt)
    obtain ⟨Q₂a, Q₂, hQ₂a, hQ₂, _, hP2disj, hP2mem, _⟩ := isDipath_split_at hP₂.1 hzm_P2
    have hP1len : P₁.length = Q₁.length + Q₁b.tail.length := by rw [← hP1cat, List.length_append]
    have hQ1_idx : ∀ (r : Fin Q₁.length), P₁[r.val]'(by omega) = Q₁[r.val] := fun r ↦ by
      have h : P₁[r.val]? = Q₁[r.val]? := by rw [← hP1cat, List.getElem?_append_left r.isLt]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem r.isLt] at h
      exact Option.some.inj h
    have hQ1_len : Q₁.length - 1 = m := by
      have h1 := isDipath_one_le_length hQ₁
      have hlast : P₁[Q₁.length - 1]'(by omega) = z := by
        rw [hQ1_idx ⟨Q₁.length - 1, by omega⟩]
        have hl := hQ₁.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
        exact Option.some.inj hl
      have hfin : (⟨Q₁.length - 1, by omega⟩ : Fin P₁.length) = ⟨m, hm_lt⟩ :=
        (List.nodup_iff_injective_getElem.mp hP₁.1.1) hlast
      exact congrArg Fin.val hfin
    have hQ1_noj : v j ∉ Q₁ := by
      intro hjQ1
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hjQ1
      have hP1r : P₁[r]'(by omega) = v j := (hQ1_idx ⟨r, hr⟩).trans hreq
      have hlast1 : P₁[P₁.length - 1]'(by have := isDipath_one_le_length hP₁.1; omega) = v j := by
        have hl := hP₁.1.2.2.1
        rw [List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by have := isDipath_one_le_length hP₁.1; omega)] at hl
        exact Option.some.inj hl
      have hfin : (⟨r, by omega⟩ : Fin P₁.length) =
          ⟨P₁.length - 1, by have := isDipath_one_le_length hP₁.1; omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hP₁.1.1) (hP1r.trans hlast1.symm)
      have hr_eq : r = P₁.length - 1 := congrArg Fin.val hfin
      have hrm : r = Q₁.length - 1 := by omega
      have hQ1_last_lt : Q₁.length - 1 < Q₁.length := by
        have := isDipath_one_le_length hQ₁; omega
      have hl := hQ₁.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hQ1_last_lt] at hl
      have hqeq : Q₁[Q₁.length - 1]'hQ1_last_lt = Q₁[r]'hr := by congr 1; exact hrm.symm
      exact hzm_nej ((Option.some.inj hl).symm.trans (hqeq.trans hreq))
    have hQ2_noj : v j ∉ Q₂ := fun hjQ2 ↦
      hzm_nej (hP2disj (v j) (isDipath_start_mem hQ₂a) hjQ2).symm
    have hdisjQ : ∀ w, w ∈ Q₁ → w ∈ Q₂ → w = z := by
      intro w hw1 hw2
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hw1
      by_cases hrl : r = Q₁.length - 1
      · have hQ1_last_lt : Q₁.length - 1 < Q₁.length := by
          have := isDipath_one_le_length hQ₁; omega
        have hl := hQ₁.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hQ1_last_lt] at hl
        have hqeq : Q₁[r]'hr = Q₁[Q₁.length - 1]'hQ1_last_lt := by congr 1
        exact hqeq.trans (Option.some.inj hl)
      · exfalso
        have hrm : r < m := by omega
        have hP1r_P2 : P₁[r]'(by omega) ∈ P₂ := by
          rw [hQ1_idx ⟨r, hr⟩]
          exact (hP2mem _).mpr (Or.inr hw2)
        have hEqj := hm_min r hrm (by omega) hP1r_P2
        rw [hQ1_idx ⟨r, hr⟩] at hEqj
        exact hQ1_noj (hEqj ▸ List.getElem_mem hr)
    have hcat := isDipath_append_of_inter_eq hQ₁ hQ₂ hdisjQ
    have hcat_noj : v (thirdFin3 i k) ∉ Q₁ ++ Q₂.tail := by
      rw [hj_third]
      intro hmem
      simp only [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact hQ1_noj h1
      · exact hQ2_noj (List.mem_of_mem_tail h2)
    have hdir_cat : pathParity (Q₁ ++ Q₂.tail) ∈ (parityConfigOf L v).dir i k := by
      rw [mem_parityConfigOf_dir _ _ hik]
      refine ⟨hik, Q₁ ++ Q₂.tail, ?_, rfl⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hik).1 (hv h).symm)]
      exact ⟨hcat.1, hcat_noj⟩
    have hne : pathParity (Q₁ ++ Q₂.tail) ≠ x + y := fun heq ↦ hnodir (heq ▸ hdir_cat)
    exact zmod2_eq_add_one_of_ne hne ▸ hdir_cat

end AlgebraicValidity

/-! ### 2. Closure counterexamples and repaired claim / extension lemma (`main.tex:1846-1885`) -/

section ClosureTheory

/-- Explicit `ParityConfig` refuting the literal subconfiguration claim (`main.tex:1846-1850`):
`closureLiteral P_sub` places `0 ∈ via 2 0 1` because `(0, 0)` is a good pair of `badKernel P_sub`,
even though `0 ∈ P_sub.dir 2 1` and therefore `0 ∉ P_sub.via 2 0 1`. -/
@[expose] def closureSubconfigCounterexample : ParityConfig where
  dir i j :=
    match i, j with
    | 0, 1 => {0}
    | 1, 2 => {0}
    | 2, 0 => {0}
    | 0, 2 => {1}
    | 1, 0 => {1}
    | 2, 1 => {0}
    | _, _ => ∅
  via i k j :=
    match i, k, j with
    | 0, 2, 1 => {1}
    | 2, 1, 0 => {1}
    | _, _, _ => ∅
  dir_diag i := by fin_cases i <;> rfl
  via_non_distinct i k j h := by fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all

/-- Case-1 counterexample to the literal claim at `main.tex:1846-1850`:
`closureSubconfigCounterexample` is algebraically valid, yet `closureLiteral` fails `Subconfig`
at `via 2 0 1`. -/
theorem counterexample_claim_closure_subconfig_literal :
    IsAlgebraicallyValid closureSubconfigCounterexample ∧
    ¬ Subconfig (closureLiteral closureSubconfigCounterexample) closureSubconfigCounterexample ∧
    (0 : ZMod 2) ∈ (closureLiteral closureSubconfigCounterexample).via 2 0 1 ∧
    (0 : ZMod 2) ∉ closureSubconfigCounterexample.via 2 0 1 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  rintro ⟨_, hvia⟩
  have h0 : (0 : ZMod 2) ∈ (closureLiteral closureSubconfigCounterexample).via 2 0 1 := by decide
  have h1 : (0 : ZMod 2) ∉ closureSubconfigCounterexample.via 2 0 1 := by decide
  exact h1 (hvia 2 0 1 h0)

/-- Sharp repair of the claim at `main.tex:1846-1850`: for every algebraically valid `P`,
`(closureRepaired P).dir i j ⊆ P.dir i j` and
`(closureRepaired P).via i k j ⊆ P.dir i j ∪ P.via i k j`. -/
theorem closure_subconfig_repaired {P : ParityConfig} (hP : IsAlgebraicallyValid P) :
    (∀ i j, (closureRepaired P).dir i j ⊆ P.dir i j) ∧
    (∀ i k j, (closureRepaired P).via i k j ⊆ P.dir i j ∪ P.via i k j) := by
  have hdir : ∀ i j, (closureRepaired P).dir i j ⊆ P.dir i j := by
    intro i j p hp
    rw [mem_closureRepaired_dir, mem_badKernel_dir] at hp
    rcases hp with ⟨hpP, _⟩ | ⟨k, x, y, hbp, rfl⟩
    · exact hpP
    · exact hP.2.2 i k j x y hbp
  refine ⟨hdir, ?_⟩
  intro i k j p hp
  rw [mem_closureRepaired_via] at hp
  obtain ⟨hnd, ⟨x, hx, y, hy, hnotbad, rfl⟩, _⟩ := hp
  push Not at hnd
  have hxP : x ∈ P.dir i k := hdir i k hx
  have hyP : y ∈ P.dir k j := hdir k j hy
  by_contra hnotmem
  simp only [Finset.mem_union, not_or] at hnotmem
  exact hnotbad ⟨hnd.2.1, hnd.2.2.symm, hnd.1, hxP, hyP, hnotmem.1, hnotmem.2⟩

/-- Explicit `ParityConfig` refuting the literal closure extension lemma (`main.tex:1872-1885`):
`closureLiteral P_ext` already equals `P_ext` on every `dir` entry (so the extension adds zero
edges!), yet misses all four `via` entries `via 0 2 1, via 1 0 2, via 2 0 1, via 1 2 0`, whereas
`closureRepaired P_ext = P_ext`. -/
@[expose] def closureExtensionCounterexample : ParityConfig where
  dir i j :=
    match i, j with
    | 0, 1 => {0}
    | 1, 2 => {0}
    | 0, 2 => {1}
    | 2, 1 => {0}
    | 1, 0 => {0}
    | 2, 0 => {1}
    | _, _ => ∅
  via i k j :=
    match i, k, j with
    | 0, 2, 1 => {1}
    | 1, 0, 2 => {1}
    | 2, 0, 1 => {1}
    | 1, 2, 0 => {1}
    | _, _, _ => ∅
  dir_diag i := by fin_cases i <;> rfl
  via_non_distinct i k j h := by fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all

/-- Case-1 counterexample to the literal closure extension lemma (`main.tex:1872-1885`):
`closureLiteral` matches `dir` everywhere yet omits `1 ∈ via 0 2 1`, whereas `closureRepaired`
captures `closureExtensionCounterexample` exactly. -/
theorem counterexample_lemma_closure_extension_literal :
    IsAlgebraicallyValid closureExtensionCounterexample ∧
    (∀ i j, (closureLiteral closureExtensionCounterexample).dir i j =
      closureExtensionCounterexample.dir i j) ∧
    (1 : ZMod 2) ∈ closureExtensionCounterexample.via 0 2 1 ∧
    (1 : ZMod 2) ∉ (closureLiteral closureExtensionCounterexample).via 0 2 1 ∧
    closureRepaired closureExtensionCounterexample = closureExtensionCounterexample := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · refine ParityConfig.ext (funext fun i ↦ funext fun j ↦ ?_)
      (funext fun i ↦ funext fun k ↦ funext fun j ↦ ?_)
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases k <;> fin_cases j <;> decide

/-- Fresh subdivision-vertex type for adding even direct paths `(i, j)` in `extendWithDirs`. -/
abbrev ExtraEvenVert (extra : Fin 3 → Fin 3 → Finset (ZMod 2)) : Type :=
  {e : Fin 3 × Fin 3 // e.1 ≠ e.2 ∧ (0 : ZMod 2) ∈ extra e.1 e.2}

/-- Extending a 3-terminal digraph `(L, v)` by adding direct arcs `v i → v j` for odd parities
`1 ∈ extra i j` and fresh degree-2 vertices `v i → w_{i,j} → v j` for even parities
`0 ∈ extra i j` (`main.tex:1872-1885`). -/
@[expose] def extendWithDirs {V : Type*} (L : Digraph V) (v : Fin 3 → V)
    (extra : Fin 3 → Fin 3 → Finset (ZMod 2)) : Digraph (V ⊕ ExtraEvenVert extra) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b =>
      L.Adj a b ∨ ∃ i j : Fin 3, i ≠ j ∧ (1 : ZMod 2) ∈ extra i j ∧ a = v i ∧ b = v j
    | Sum.inl a, Sum.inr e => a = v e.1.1
    | Sum.inr e, Sum.inl b => b = v e.1.2
    | Sum.inr _, Sum.inr _ => False

private lemma fin3_cases_ne {a b : Fin 3} (h : a ≠ b) (t : Fin 3) :
    t = a ∨ t = b ∨ t = thirdFin3 a b := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> simp_all [thirdFin3_eq_ite]

/-- Lifting helper for `extendWithDirs`: any simple dipath `Sum.inl (v i) → Sum.inl (v j)` in
`extendWithDirs L v extra` avoiding `Sum.inl (v (thirdFin3 i j))` either has
`pathParity P ∈ extra i j` or lifts wholly into `L` as `Q.map Sum.inl`. -/
private lemma extendWithDirs_lift_or_extra {V : Type*} {L : Digraph V} {v : Fin 3 → V}
    (hv : Function.Injective v) {extra : Fin 3 → Fin 3 → Finset (ZMod 2)}
    {i j : Fin 3} (hij : i ≠ j) {P : List (V ⊕ ExtraEvenVert extra)}
    (hPd : (extendWithDirs L v extra).IsDipath (Sum.inl (v i)) (Sum.inl (v j)) P)
    (hnok : Sum.inl (v (thirdFin3 i j)) ∉ P) :
    (∃ Q : List V, L.IsDipath (v i) (v j) Q ∧ v (thirdFin3 i j) ∉ Q ∧ P = Q.map Sum.inl) ∨
      pathParity P ∈ extra i j := by
  have hk_ne := thirdFin3_ne hij
  rcases P with _ | ⟨x0, rest⟩
  · exact absurd rfl (isDipath_ne_nil hPd)
  have hx0 : x0 = Sum.inl (v i) := Option.some.inj hPd.2.1; subst x0
  rcases rest with _ | ⟨x1, rest'⟩
  · exact absurd (hv (Sum.inl.inj (Option.some.inj hPd.2.2.1))) hij
  have hch1 := List.isChain_cons_cons.mp hPd.2.2.2
  cases x1 with
  | inr e =>
    have he1 : e.1.1 = i := hv (show v i = v e.1.1 from hch1.1).symm
    rcases rest' with _ | ⟨x2, rest''⟩
    · exfalso; have :=
      Option.some.inj (by simpa using hPd.2.2.1 : some (Sum.inr e) = some (Sum.inl (v j)))
      cases this
    have hch2 := List.isChain_cons_cons.mp hch1.2
    cases x2 with
    | inr e' => exact absurd hch2.1 (by simp [extendWithDirs])
    | inl b =>
      have hb : b = v e.1.2 := hch2.1
      subst b
      have he2_nei : e.1.2 ≠ i := fun h ↦ (List.nodup_cons.mp hPd.1).1 (by simp [h])
      have he2_nek : e.1.2 ≠ thirdFin3 i j := fun h ↦ hnok (by simp [h])
      have he2 : e.1.2 = j := by
        rcases fin3_cases_ne hij e.1.2 with h | h | h
        · exact absurd h he2_nei
        · exact h
        · exact absurd h he2_nek
      cases rest'' with
      | nil =>
        right
        have hp0 : pathParity [Sum.inl (v i), Sum.inr e, Sum.inl (v e.1.2)] = 0 := by
          simp [pathParity_eq_length]; rfl
        rw [hp0, ← he1, ← he2]
        exact e.2.2
      | cons z zs =>
        exfalso
        have hnd := List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hPd.1).2).2
        have hj_in : Sum.inl (v j) ∈ z :: zs := List.mem_of_getLast? (by simpa using hPd.2.2.1)
        exact hnd.1 (he2 ▸ hj_in)
  | inl b =>
    by_cases hlen2 : rest' = []
    · subst rest'
      have hbj : b = v j := by simpa using hPd.2.2.1
      subst b
      rcases hch1.1 with hLadj | ⟨i', j', _, h1ex, hi', hj'⟩
      · left
        refine ⟨[v i, v j], isDipath_pair (fun h ↦ hij (hv h)) hLadj, ?_, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h ↦ hk_ne.1 (hv h), fun h ↦ hk_ne.2 (hv h)⟩
      · right
        have hi_eq : i = i' := hv hi'
        have hj_eq : j = j' := hv hj'
        have hp1 :
            pathParity ([Sum.inl (v i), Sum.inl (v j)] : List (V ⊕ ExtraEvenVert extra)) = 1 := by
          simp [pathParity_eq_length]
        rw [hp1, hi_eq, hj_eq]
        exact h1ex
    · have hlen3 : 3 ≤ (Sum.inl (v i) :: Sum.inl b :: rest').length := by
        cases rest' with
        | nil => exact absurd rfl hlen2
        | cons _ _ => simp
      have hP_inl : ∀ x ∈ (Sum.inl (v i) :: Sum.inl b :: rest'), ∃ a : V, x = Sum.inl a := by
        intro x hx
        cases x with
        | inl a => exact ⟨a, rfl⟩
        | inr e =>
          exfalso
          obtain ⟨l₁, l₂, hPeq⟩ := List.append_of_mem hx
          have hl1_ne : l₁ ≠ [] := by
            intro h; rw [h, List.nil_append] at hPeq
            have := congrArg List.head? hPeq; simp at this
          have hl2_ne : l₂ ≠ [] := by
            intro h
            have hl := hPd.2.2.1
            rw [hPeq, h, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
            simp at hl
          have hpred : l₁.getLast hl1_ne = Sum.inl (v e.1.1) := by
            have hch := hPeq ▸ hPd.2.2.2
            have hsplit := List.dropLast_append_getLast hl1_ne
            rw [← hsplit, List.append_assoc] at hch
            have hstep := List.isChain_cons_cons.mp hch.right_of_append
            cases hp : l₁.getLast hl1_ne with
            | inr _ => rw [hp] at hstep; exact absurd hstep.1 (by simp [extendWithDirs])
            | inl a => rw [hp] at hstep; exact congrArg Sum.inl hstep.1
          obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hl2_ne
          have hsucc : y = Sum.inl (v e.1.2) := by
            have hch := hPeq ▸ hPd.2.2.2
            have hstep := List.isChain_cons_cons.mp hch.right_of_append
            cases y with
            | inr _ => exact absurd hstep.1 (by simp [extendWithDirs])
            | inl a => exact congrArg Sum.inl hstep.1
          have he1_nek : e.1.1 ≠ thirdFin3 i j := fun h ↦ by
            apply hnok; rw [hPeq]
            exact List.mem_append_left _ (h ▸ hpred ▸ List.getLast_mem hl1_ne)
          have he1_ij : e.1.1 = i ∨ e.1.1 = j :=
            (fin3_cases_ne hij e.1.1).imp_right (fun h ↦ h.resolve_right he1_nek)
          have hvj_not_l1 : Sum.inl (v j) ∉ l₁ := by
            intro hmem
            have hl := hPd.2.2.1
            rw [hPeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
            exact (List.nodup_append.mp (hPeq ▸ hPd.1)).2.2 _ hmem _ (List.mem_of_getLast? hl) rfl
          have he1_i : e.1.1 = i := he1_ij.resolve_right (fun h ↦
            hvj_not_l1 (h ▸ hpred ▸ List.getLast_mem hl1_ne))
          have hl1_eq : l₁ = [Sum.inl (v i)] := by
            obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hl1_ne
            have hz : z = Sum.inl (v i) := by
              have hh := hPd.2.1; rw [hPeq] at hh; exact Option.some.inj hh
            subst z
            cases zs with
            | nil => rfl
            | cons w ws =>
              exfalso
              have hvi_in : Sum.inl (v i) ∈ w :: ws := by
                have := hpred
                simp only [he1_i] at this
                exact this ▸ List.getLast_mem (List.cons_ne_nil w ws)
              exact (List.nodup_cons.mp (List.nodup_append.mp (hPeq ▸ hPd.1)).1).1 hvi_in
          rw [hl1_eq] at hPeq
          have := congrArg (fun l ↦ l[1]?) hPeq
          simp at this
      have hP_no_new_arc : ∀ (l₁ l₂ : List (V ⊕ ExtraEvenVert extra)) (a c : V),
          (Sum.inl (v i) :: Sum.inl b :: rest') = l₁ ++ Sum.inl a :: Sum.inl c :: l₂ →
          L.Adj a c := by
        intro l₁ l₂ a c hPeq
        have hch := (hPeq ▸ hPd.2.2.2).right_of_append
        rcases (List.isChain_cons_cons.mp hch).1 with hL | ⟨i', j', hij', _, ha, hc⟩
        · exact hL
        · exfalso
          subst a; subst c
          have hi'_nek : i' ≠ thirdFin3 i j := fun h ↦ by apply hnok; rw [hPeq, h]; simp
          have hj'_nek : j' ≠ thirdFin3 i j := fun h ↦ by apply hnok; rw [hPeq, h]; simp
          have hi'_ij : i' = i ∨ i' = j :=
            (fin3_cases_ne hij i').imp_right (fun h ↦ h.resolve_right hi'_nek)
          have hj'_ij : j' = i ∨ j' = j :=
            (fin3_cases_ne hij j').imp_right (fun h ↦ h.resolve_right hj'_nek)
          have hnd_eq := List.nodup_append.mp (hPeq ▸ hPd.1)
          have hi'_nej : i' ≠ j := by
            intro h; subst i'
            have hl := hPd.2.2.1
            rw [hPeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
            have hvj_c : Sum.inl (v j) ∈ Sum.inl (v j') :: l₂ :=
              List.mem_of_getLast? (by simpa using hl)
            exact (List.nodup_cons.mp hnd_eq.2.1).1 hvj_c
          have hi'_eq : i' = i := hi'_ij.resolve_right hi'_nej
          have hj'_eq : j' = j := hj'_ij.resolve_left (fun h ↦ hij' (hi'_eq.trans h.symm))
          subst i'; subst j'
          have hl1 : l₁ = [] := by
            cases l₁ with
            | nil => rfl
            | cons z zs =>
              exfalso
              have hz : z = Sum.inl (v i) := Option.some.inj (by simpa [hPeq] using hPd.2.1)
              have hnd' := List.nodup_append.mp (hPeq ▸ hPd.1)
              exact hnd'.2.2 _ (hz ▸ List.mem_cons_self) _ List.mem_cons_self rfl
          have hl2 : l₂ = [] := by
            cases l₂ with
            | nil => rfl
            | cons z zs =>
              exfalso
              rw [hl1, List.nil_append] at hPeq
              have hl := hPd.2.2.1
              rw [hPeq] at hl
              have hvj_in : Sum.inl (v j) ∈ z :: zs := List.mem_of_getLast? (by simpa using hl)
              exact (List.nodup_cons.mp (List.nodup_cons.mp (hPeq ▸ hPd.1)).2).1 hvj_in
          rw [hPeq, hl1, hl2] at hlen3
          simp at hlen3
      have hlift_list : ∀ (pre suf : List (V ⊕ ExtraEvenVert extra)),
          (Sum.inl (v i) :: Sum.inl b :: rest') = pre ++ suf →
          ∃ Q : List V, suf = Q.map Sum.inl ∧ Q.IsChain L.Adj := by
        intro pre suf
        induction suf generalizing pre with
        | nil => intro _; exact ⟨[], rfl, List.isChain_nil⟩
        | cons u us ih =>
          intro hsplit
          obtain ⟨a, rfl⟩ := hP_inl u (by rw [hsplit]; simp)
          cases us with
          | nil => exact ⟨[a], rfl, List.isChain_singleton a⟩
          | cons w ws =>
            obtain ⟨c, rfl⟩ := hP_inl w (by rw [hsplit]; simp)
            have hac : L.Adj a c := hP_no_new_arc pre ws a c hsplit
            have hsplit' : (Sum.inl (v i) :: Sum.inl b :: rest') =
                (pre ++ [Sum.inl a]) ++ (Sum.inl c :: ws) := by
              rw [hsplit, List.append_assoc]; rfl
            obtain ⟨Q, hQeq, hQch⟩ := ih (pre ++ [Sum.inl a]) hsplit'
            cases Q with
            | nil => simp at hQeq
            | cons c' cs =>
              have hcc' : c' = c := Sum.inl.inj (List.cons.inj hQeq).1.symm
              subst c'
              exact ⟨a :: c :: cs, by simpa using hQeq, List.isChain_cons_cons.mpr ⟨hac, hQch⟩⟩
      obtain ⟨Q, hQeq, hQch⟩ := hlift_list [] (Sum.inl (v i) :: Sum.inl b :: rest') rfl
      have hQnd : Q.Nodup := (List.nodup_map_iff Sum.inl_injective).mp (hQeq ▸ hPd.1)
      have hQhead : Q.head? = some (v i) := by
        have hh := hPd.2.1; rw [hQeq, List.head?_map] at hh
        cases Q with
        | nil => simp at hh
        | cons q qs => simpa using Sum.inl.inj (Option.some.inj hh)
      have hQlast : Q.getLast? = some (v j) := by
        have hl := hPd.2.2.1; rw [hQeq, List.getLast?_map] at hl
        cases hQne : Q.getLast? with
        | none => rw [hQne] at hl; simp at hl
        | some q =>
          rw [hQne] at hl
          exact congrArg some (Sum.inl.inj (Option.some.inj hl))
      have hQnok : v (thirdFin3 i j) ∉ Q := fun hm ↦
        hnok (by rw [hQeq]; exact List.mem_map_of_mem hm)
      exact Or.inl ⟨Q, ⟨hQnd, hQhead, hQlast, hQch⟩, hQnok, hQeq⟩

private lemma extendWithDirs_direct_path {V : Type*} {L : Digraph V} {v : Fin 3 → V}
    (hv : Function.Injective v) {extra : Fin 3 → Fin 3 → Finset (ZMod 2)}
    {i j : Fin 3} (hij : i ≠ j) {p : ZMod 2} :
    HasDirPath (extendWithDirs L v extra) (Sum.inl ∘ v) i j p ↔
      HasDirPath L v i j p ∨ p ∈ extra i j := by
  have hk_ne := thirdFin3_ne hij
  constructor
  · rintro ⟨_, P, hP, hpar⟩
    dsimp only [Function.comp] at hP
    rw [isDipath_deleteVertex_iff (fun h ↦ hk_ne.1 (hv (Sum.inl.inj h)).symm)] at hP
    rcases extendWithDirs_lift_or_extra hv hij hP.1 hP.2 with ⟨Q, hQ, hQnok, hQeq⟩ | hex
    · left
      refine ⟨hij, Q, ?_, by rw [← hpar, hQeq, pathParity_map]⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ hk_ne.1 (hv h).symm)]
      exact ⟨hQ, hQnok⟩
    · exact Or.inr (hpar ▸ hex)
  · rintro (⟨_, Q, hQ, hpar⟩ | hpex)
    · rw [isDipath_deleteVertex_iff (fun h ↦ hk_ne.1 (hv h).symm)] at hQ
      refine ⟨hij, Q.map Sum.inl, ?_, by rw [pathParity_map, hpar]⟩
      dsimp only [Function.comp]
      rw [isDipath_deleteVertex_iff (fun h ↦ hk_ne.1 (hv (Sum.inl.inj h)).symm)]
      refine ⟨isDipath_map Sum.inl Sum.inl_injective (fun _ _ h ↦ Or.inl h) hQ.1, ?_⟩
      intro hm
      obtain ⟨a, haQ, haeq⟩ := List.mem_map.mp hm
      exact hQ.2 (Sum.inl.inj haeq ▸ haQ)
    · fin_cases p
      · let e : ExtraEvenVert extra := ⟨(i, j), hij, hpex⟩
        refine ⟨hij, [Sum.inl (v i), Sum.inr e, Sum.inl (v j)], ?_,
          by simp [pathParity_eq_length]; rfl⟩
        dsimp only [Function.comp]
        rw [isDipath_deleteVertex_iff (fun h ↦ hk_ne.1 (hv (Sum.inl.inj h)).symm)]
        refine ⟨⟨by simp [hv.ne hij], rfl, rfl, by simp [extendWithDirs, e]⟩, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Sum.inl.injEq]
        exact ⟨fun h ↦ hk_ne.1 (hv h), by simp, fun h ↦ hk_ne.2 (hv h)⟩
      · refine ⟨hij, [Sum.inl (v i), Sum.inl (v j)], ?_, by simp [pathParity_eq_length]; rfl⟩
        dsimp only [Function.comp]
        rw [isDipath_deleteVertex_iff (fun h ↦ hk_ne.1 (hv (Sum.inl.inj h)).symm)]
        refine ⟨⟨by simp [hv.ne hij], rfl, rfl, ?_⟩, ?_⟩
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, extendWithDirs]
          exact Or.inr ⟨i, j, hij, hpex, rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Sum.inl.injEq]
          exact ⟨fun h ↦ hk_ne.1 (hv h), fun h ↦ hk_ne.2 (hv h)⟩

/-- Helper: building a simple direct path in `extendWithDirs L v extra` strictly from `extra`
whose internal vertices are disjoint from `Sum.inl '' univ` and from any other ordered pair's
fresh vertex. -/
private lemma extendWithDirs_extra_path {V : Type*} {L : Digraph V} {v : Fin 3 → V}
    (hv : Function.Injective v) {extra : Fin 3 → Fin 3 → Finset (ZMod 2)}
    {i j : Fin 3} (hij : i ≠ j) {p : ZMod 2} (hp : p ∈ extra i j) :
    ∃ P : List (V ⊕ ExtraEvenVert extra),
      (extendWithDirs L v extra).IsDipath (Sum.inl (v i)) (Sum.inl (v j)) P ∧
      pathParity P = p ∧
      ∀ x ∈ P, x = Sum.inl (v i) ∨ x = Sum.inl (v j) ∨
        ∃ e : ExtraEvenVert extra, x = Sum.inr e ∧ e.1 = (i, j) := by
  fin_cases p
  · let e : ExtraEvenVert extra := ⟨(i, j), hij, hp⟩
    refine ⟨[Sum.inl (v i), Sum.inr e, Sum.inl (v j)], ⟨by simp [hv.ne hij], rfl, rfl, ?_⟩,
      by simp [pathParity_eq_length]; rfl, ?_⟩
    · simp [extendWithDirs, e]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨e, rfl, rfl⟩)
      · exact Or.inr (Or.inl rfl)
  · refine ⟨[Sum.inl (v i), Sum.inl (v j)], ⟨by simp [hv.ne hij], rfl, rfl, ?_⟩,
      by simp [pathParity_eq_length]; rfl, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, extendWithDirs]
      exact Or.inr ⟨i, j, hij, hp, rfl, rfl⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

/-- **Repaired Closure Extension Lemma (`main.tex:1872-1885`)**: for EVERY algebraically valid
`ParityConfig` `P`, if `(L, v)` realizes `closureRepaired P`, then extending `L` with direct odd
arcs and fresh even degree-2 paths for `extra i j := P.dir i j \ (closureRepaired P).dir i j`
yields a digraph whose parity configuration is **exactly** `P`. -/
theorem parityConfig_extend_closure {V : Type*} {L : Digraph V} {v : Fin 3 → V}
    (hv : Function.Injective v) {P : ParityConfig} (hP : IsAlgebraicallyValid P)
    (hL : parityConfigOf L v = closureRepaired P) :
    let extra : Fin 3 → Fin 3 → Finset (ZMod 2) := fun i j ↦ P.dir i j \ (closureRepaired P).dir i j
    parityConfigOf (extendWithDirs L v extra) (Sum.inl ∘ v) = P := by
  intro extra
  have hsub := closure_subconfig_repaired hP
  have hv' : Function.Injective (Sum.inl ∘ v : Fin 3 → V ⊕ ExtraEvenVert extra) :=
    Sum.inl_injective.comp hv
  have hdir_eq : ∀ i j : Fin 3,
      (parityConfigOf (extendWithDirs L v extra) (Sum.inl ∘ v)).dir i j = P.dir i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [(parityConfigOf _ _).dir_diag, P.dir_diag]
    · ext p
      rw [mem_parityConfigOf_dir _ _ hij, extendWithDirs_direct_path hv hij,
        ← mem_parityConfigOf_dir _ _ hij, hL]
      simp only [extra, Finset.mem_sdiff]
      constructor
      · rintro (hc | ⟨hp, _⟩)
        · exact hsub.1 i j hc
        · exact hp
      · intro hp
        by_cases hc : p ∈ (closureRepaired P).dir i j
        · exact Or.inl hc
        · exact Or.inr ⟨hp, hc⟩
  refine ParityConfig.ext (funext fun i ↦ funext fun j ↦ hdir_eq i j)
    (funext fun i ↦ funext fun j ↦ funext fun k ↦ Finset.ext fun p ↦ ?_)
  · by_cases hnd : i = k ∨ i = j ∨ k = j
    · rw [(parityConfigOf _ _).via_non_distinct i j k hnd, P.via_non_distinct i j k hnd]
    · push Not at hnd
      obtain ⟨hik, hij, hkj⟩ := hnd
      have hj_third : thirdFin3 i k = j := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
      have hk_third : thirdFin3 i j = k := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
      have hi_third : thirdFin3 j k = i := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
      rw [mem_parityConfigOf_via _ _ hik hij hkj]
      constructor
      · rintro ⟨⟨_, _, _, Q, hQ, hjQ, hpar⟩, hnodir⟩
        have hp_nodirP : p ∉ P.dir i k := by
          rw [← hdir_eq i k, mem_parityConfigOf_dir _ _ hik]
          exact hnodir
        -- Split `Q` at `Sum.inl (v j)` into `Q₁ : v i → v j` (avoiding `v k`) and
        -- `Q₂ : v j → v k` (avoiding `v i`)!
        obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, hdisj, _, hpsum⟩ := isDipath_split_at hQ hjQ
        set a := pathParity Q₁
        set b := pathParity Q₂
        have hab : a + b = p := by rw [← hpsum, hpar]
        have haP : a ∈ P.dir i j := by
          rw [← hdir_eq i j, mem_parityConfigOf_dir _ _ hij]
          refine ⟨hij, Q₁, ?_, rfl⟩
          rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv' h).symm)]
          exact ⟨hQ₁, fun hk1 ↦ hkj (hv' (hdisj _ (hk_third ▸ hk1) (isDipath_end_mem hQ₂)))⟩
        have hbP : b ∈ P.dir j k := by
          rw [← hdir_eq j k, mem_parityConfigOf_dir _ _ hkj.symm]
          refine ⟨hkj.symm, Q₂, ?_, rfl⟩
          rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hkj.symm).1 (hv' h).symm)]
          exact ⟨hQ₂, fun hi2 ↦ hij (hv' (hdisj _ (isDipath_start_mem hQ₁) (hi_third ▸ hi2)))⟩
        -- If `(a, b)` is NOT a bad pair of `P`, then `p = a + b ∈ P.dir i k ∪ P.via i j k`!
        by_cases hbad : IsBadPair P i j k a b
        · -- Both `a` and `b` lie in `(closureRepaired P).dir`, so `Q₁` and `Q₂` lift into `L`.
          exfalso
          have ha_cl : a ∈ (closureRepaired P).dir i j := by
            rw [mem_closureRepaired_dir, mem_badKernel_dir]
            exact Or.inl ⟨haP, Or.inl ⟨k, b, hbad⟩⟩
          have hb_cl : b ∈ (closureRepaired P).dir j k := by
            rw [mem_closureRepaired_dir, mem_badKernel_dir]
            exact Or.inl ⟨hbP, Or.inr ⟨i, a, hbad⟩⟩
          have ha_noex : a ∉ extra i j := fun h ↦ (Finset.mem_sdiff.mp h).2 ha_cl
          have hb_noex : b ∉ extra j k := fun h ↦ (Finset.mem_sdiff.mp h).2 hb_cl
          have hQ1_nok : Sum.inl (v (thirdFin3 i j)) ∉ Q₁ := fun hk1 ↦
            hkj (hv' (hdisj _ (hk_third ▸ hk1) (isDipath_end_mem hQ₂)))
          have hQ2_noi : Sum.inl (v (thirdFin3 j k)) ∉ Q₂ := fun hi2 ↦
            hij (hv' (hdisj _ (isDipath_start_mem hQ₁) (hi_third ▸ hi2)))
          obtain ⟨R₁, hR₁, _, hR1eq⟩ :=
            (extendWithDirs_lift_or_extra hv hij hQ₁ hQ1_nok).resolve_right ha_noex
          obtain ⟨R₂, hR₂, _, hR2eq⟩ :=
            (extendWithDirs_lift_or_extra hv hkj.symm hQ₂ hQ2_noi).resolve_right hb_noex
          have hdisjR : ∀ x, x ∈ R₁ → x ∈ R₂ → x = v j := fun x hx1 hx2 ↦
            Sum.inl.inj (hdisj _ (by rw [hR1eq]; exact List.mem_map_of_mem hx1)
              (by rw [hR2eq]; exact List.mem_map_of_mem hx2))
          have hcatR := isDipath_append_of_inter_eq hR₁ hR₂ hdisjR
          have hp_raw : HasViaPathRaw L v i j k p :=
            ⟨hik, hij, hkj, R₁ ++ R₂.tail, hcatR.1, List.mem_append_left _ (isDipath_end_mem hR₁),
              by rw [hcatR.2, ← pathParity_map Sum.inl R₁, ← pathParity_map Sum.inl R₂,
                ← hR1eq, ← hR2eq, hab]⟩
          by_cases hdirL : HasDirPath L v i k p
          · have hp_dirP : p ∈ P.dir i k :=
              hsub.1 i k (by rw [← hL, mem_parityConfigOf_dir _ _ hik]; exact hdirL)
            exact hp_nodirP hp_dirP
          · have hp_via_cl : p ∈ (closureRepaired P).via i j k := by
              rw [← hL, mem_parityConfigOf_via _ _ hik hij hkj]
              exact ⟨hp_raw, hdirL⟩
            have hp_in_u : p ∈ P.dir i k ∪ P.via i j k := hsub.2 i j k hp_via_cl
            simp only [Finset.mem_union] at hp_in_u
            rcases hbad with ⟨_, _, _, _, _, hbad_dir, hbad_via⟩
            rcases hp_in_u with h1 | h2
            · exact hbad_dir (hab ▸ h1)
            · exact hbad_via (hab ▸ h2)
        · by_contra hp_novia
          exact hbad ⟨hij, hkj.symm, hik, haP, hbP, hab ▸ hp_nodirP, hab ▸ hp_novia⟩
      · intro hp_viaP
        have hp_nodirP : p ∉ P.dir i k :=
          Finset.disjoint_left.mp (hP.1 i j k hik hij hkj) hp_viaP
        have hnodir : ¬ HasDirPath (extendWithDirs L v extra) (Sum.inl ∘ v) i k p := by
          rw [← mem_parityConfigOf_dir _ _ hik, hdir_eq i k]
          exact hp_nodirP
        refine ⟨?_, hnodir⟩
        have hbox := hP.2.1 i j k hik hij hkj hp_viaP
        rw [mem_parityBoxplus] at hbox
        obtain ⟨a, haP, b, hbP, hab⟩ := hbox
        have hnotbad : ¬ IsBadPair P i j k a b := fun hbp ↦ by
          rcases hbp with ⟨_, _, _, _, _, _, hbp_via⟩
          exact hbp_via (hab.symm ▸ hp_viaP)
        by_cases ha_cl : a ∈ (closureRepaired P).dir i j
        · by_cases hb_cl : b ∈ (closureRepaired P).dir j k
          · -- Both `a` and `b` lie in `(closureRepaired P).dir`.
            have hp_cl_via : p ∈ (closureRepaired P).via i j k := by
              rw [mem_closureRepaired_via]
              exact ⟨by tauto, ⟨a, ha_cl, b, hb_cl, hnotbad, hab⟩,
                fun hcl ↦ hp_nodirP (hsub.1 i k hcl)⟩
            rw [← hL, mem_parityConfigOf_via _ _ hik hij hkj] at hp_cl_via
            obtain ⟨⟨_, _, _, R, hR, hjR, hRpar⟩, _⟩ := hp_cl_via
            refine ⟨hik, hij, hkj, R.map Sum.inl,
              isDipath_map Sum.inl Sum.inl_injective (fun _ _ h ↦ Or.inl h) hR,
              List.mem_map_of_mem hjR, by rw [pathParity_map, hRpar]⟩
          · -- `a ∈ (closureRepaired P).dir i j = (parityConfigOf L v).dir i j`, `b ∈ extra j k`!
            have hb_ex : b ∈ extra j k := Finset.mem_sdiff.mpr ⟨hbP, hb_cl⟩
            rw [← hL, mem_parityConfigOf_dir _ _ hij] at ha_cl
            obtain ⟨_, R₁, hR₁, hR1par⟩ := ha_cl
            rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv h).symm)] at hR₁
            obtain ⟨Q₂, hQ₂, hQ2par, hQ2verts⟩ := extendWithDirs_extra_path hv hkj.symm hb_ex
            have hQ₁ := isDipath_map (H := extendWithDirs L v extra) Sum.inl Sum.inl_injective
              (fun _ _ h ↦ Or.inl h) hR₁.1
            have hdisj : ∀ x, x ∈ R₁.map Sum.inl → x ∈ Q₂ → x = Sum.inl (v j) := by
              intro x hx1 hx2
              obtain ⟨r, hrR1, rfl⟩ := List.mem_map.mp hx1
              rcases hQ2verts _ hx2 with h1 | h2 | ⟨e, he, _⟩
              · exact h1
              · exfalso; exact hR₁.2 (by rw [hk_third]; exact (Sum.inl.inj h2) ▸ hrR1)
              · cases he
            have hcat := isDipath_append_of_inter_eq hQ₁ hQ₂ hdisj
            exact ⟨hik, hij, hkj, R₁.map Sum.inl ++ Q₂.tail, hcat.1,
              List.mem_append_left _ (isDipath_end_mem hQ₁),
              by rw [hcat.2, pathParity_map, hR1par, hQ2par, hab]⟩
        · -- `a ∈ extra i j`!
          have ha_ex : a ∈ extra i j := Finset.mem_sdiff.mpr ⟨haP, ha_cl⟩
          obtain ⟨Q₁, hQ₁, hQ1par, hQ1verts⟩ := extendWithDirs_extra_path hv hij ha_ex
          by_cases hb_cl : b ∈ (closureRepaired P).dir j k
          · rw [← hL, mem_parityConfigOf_dir _ _ hkj.symm] at hb_cl
            obtain ⟨_, R₂, hR₂, hR2par⟩ := hb_cl
            rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hkj.symm).1 (hv h).symm)] at hR₂
            have hQ₂ := isDipath_map (H := extendWithDirs L v extra) Sum.inl Sum.inl_injective
              (fun _ _ h ↦ Or.inl h) hR₂.1
            have hdisj : ∀ x, x ∈ Q₁ → x ∈ R₂.map Sum.inl → x = Sum.inl (v j) := by
              intro x hx1 hx2
              obtain ⟨r, hrR2, rfl⟩ := List.mem_map.mp hx2
              rcases hQ1verts _ hx1 with h1 | h2 | ⟨e, he, _⟩
              · exfalso; exact hR₂.2 (by rw [hi_third]; exact (Sum.inl.inj h1) ▸ hrR2)
              · exact h2
              · cases he
            have hcat := isDipath_append_of_inter_eq hQ₁ hQ₂ hdisj
            exact ⟨hik, hij, hkj, Q₁ ++ (R₂.map Sum.inl).tail, hcat.1,
              List.mem_append_left _ (isDipath_end_mem hQ₁),
              by rw [hcat.2, pathParity_map, hQ1par, hR2par, hab]⟩
          · have hb_ex : b ∈ extra j k := Finset.mem_sdiff.mpr ⟨hbP, hb_cl⟩
            obtain ⟨Q₂, hQ₂, hQ2par, hQ2verts⟩ := extendWithDirs_extra_path hv hkj.symm hb_ex
            have hdisj : ∀ x, x ∈ Q₁ → x ∈ Q₂ → x = Sum.inl (v j) := by
              intro x hx1 hx2
              rcases hQ1verts _ hx1 with rfl | rfl | ⟨e₁, rfl, he1⟩
              · rcases hQ2verts _ hx2 with h1 | h2 | ⟨e₂, h2, _⟩
                · exact absurd (hv (Sum.inl.inj h1)) hij
                · exact absurd (hv (Sum.inl.inj h2)) hik
                · cases h2
              · rfl
              · rcases hQ2verts _ hx2 with h1 | h2 | ⟨e₂, h2, he2⟩
                · cases h1
                · cases h2
                · exfalso
                  have hEq : e₁ = e₂ := Sum.inr.inj h2
                  have hp_eq : (i, j) = (j, k) :=
                    he1.symm.trans ((congrArg Subtype.val hEq).trans he2)
                  exact hij (Prod.mk.inj hp_eq).1
            have hcat := isDipath_append_of_inter_eq hQ₁ hQ₂ hdisj
            exact ⟨hik, hij, hkj, Q₁ ++ Q₂.tail, hcat.1,
              List.mem_append_left _ (isDipath_end_mem hQ₁),
              by rw [hcat.2, hQ1par, hQ2par, hab]⟩

end ClosureTheory

/-! ### 3. `obs:bad_pairs_struct` (`main.tex:1918-1939`) & `≤ 6` bad pairs (`main.tex:1954-1956`) -/

section BadPairStruct

/-- The finite set of bad parity pairs `(x, y)` between `Dir(i, j)` and `Dir(j, k)`. -/
@[expose] def badPairsAt (P : ParityConfig) (i j k : Fin 3) : Finset (ZMod 2 × ZMod 2) :=
  Finset.univ.filter (fun xy ↦ IsBadPair P i j k xy.1 xy.2)

/-- The finite set of all bad pairs `((i, j, k), (x, y))` of a parity configuration `P`. -/
@[expose] def allBadPairs (P : ParityConfig) :
    Finset ((Fin 3 × Fin 3 × Fin 3) × (ZMod 2 × ZMod 2)) :=
  Finset.univ.filter (fun t ↦ IsBadPair P t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)

/-- Whether an ordered pair `(i, j)` of distinct terminals belongs to the upper cyclic row
`{(0, 1), (1, 2), (2, 0)}` (`main.tex:1910-1913`). -/
@[expose] def IsUpperRowPair (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

/-- Whether an ordered pair `(i, j)` of distinct terminals belongs to the lower cyclic row
`{(1, 0), (2, 1), (0, 2)}` (`main.tex:1910-1913`). -/
@[expose] def IsLowerRowPair (i j : Fin 3) : Prop :=
  (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2)

private lemma fin3_triple_mem_six {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (i, j, k) ∈ ({(0, 1, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0), (1, 0, 2), (0, 2, 1)} :
      Finset (Fin 3 × Fin 3 × Fin 3)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- **`obs:bad_pairs_struct` (`main.tex:1918-1939`), all four parts**:
1. At most `2` bad pairs between `Dir(i, j)` and `Dir(j, k)` for any algebraically valid `P`.
2. If `(badPairsAt P i j k).card = 2`, then `P.dir i j = Finset.univ`, `P.dir j k = Finset.univ`,
   and the two bad pairs are complementary `(x, y)` and `(x + 1, y + 1)`.
3. If `P.dir i k = Finset.univ`, then `badPairsAt P i j k = ∅`.
4. Every bad pair `(i, j, k, x, y)` lies wholly within the upper row or wholly within the lower
   row, never across. -/
theorem obs_bad_pairs_struct {P : ParityConfig} (hP : IsAlgebraicallyValid P) :
    (∀ i j k, (badPairsAt P i j k).card ≤ 2) ∧
    (∀ i j k, (badPairsAt P i j k).card = 2 →
      P.dir i j = Finset.univ ∧ P.dir j k = Finset.univ ∧
      ∀ a b, a ∈ badPairsAt P i j k → b ∈ badPairsAt P i j k → a ≠ b →
        b.1 = a.1 + 1 ∧ b.2 = a.2 + 1) ∧
    (∀ i j k, P.dir i k = Finset.univ → badPairsAt P i j k = ∅) ∧
    (∀ i j k x y, IsBadPair P i j k x y →
      (IsUpperRowPair i j ∧ IsUpperRowPair j k) ∨ (IsLowerRowPair i j ∧ IsLowerRowPair j k)) := by
  have hsame_sum : ∀ i j k x₁ y₁ x₂ y₂,
      IsBadPair P i j k x₁ y₁ → IsBadPair P i j k x₂ y₂ → x₁ + y₁ = x₂ + y₂ := by
    intro i j k x₁ y₁ x₂ y₂ h1 h2
    by_contra hne
    have h1dir : x₁ + y₁ + 1 ∈ P.dir i k := hP.2.2 i j k x₁ y₁ h1
    rcases h2 with ⟨_, _, _, _, _, h2dir, _⟩
    exact h2dir (zmod2_add_one_of_ne hne ▸ h1dir)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k
    by_cases hne : (badPairsAt P i j k).Nonempty
    · obtain ⟨⟨x₀, y₀⟩, h0⟩ := hne
      have h0b : IsBadPair P i j k x₀ y₀ := (Finset.mem_filter.mp h0).2
      have hsub : badPairsAt P i j k ⊆ {(x₀, y₀), (x₀ + 1, y₀ + 1)} := by
        intro ⟨x, y⟩ hxy
        have hsum := hsame_sum i j k x₀ y₀ x y h0b (Finset.mem_filter.mp hxy).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact zmod2_sum_eq_cases hsum
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · intro i j k hcard
    have hne : (badPairsAt P i j k).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨x₀, y₀⟩, h0⟩ := hne
    have h0b := (Finset.mem_filter.mp h0).2
    have hsub : badPairsAt P i j k ⊆ {(x₀, y₀), (x₀ + 1, y₀ + 1)} := by
      intro ⟨x, y⟩ hxy
      have hsum := hsame_sum i j k x₀ y₀ x y h0b (Finset.mem_filter.mp hxy).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact zmod2_sum_eq_cases hsum
    have hpair_ne : ((x₀, y₀) : ZMod 2 × ZMod 2) ≠ (x₀ + 1, y₀ + 1) := by
      fin_cases x₀ <;> fin_cases y₀ <;> decide
    have hcard_pair : ({(x₀, y₀), (x₀ + 1, y₀ + 1)} : Finset (ZMod 2 × ZMod 2)).card = 2 :=
      Finset.card_pair hpair_ne
    have heq_set : badPairsAt P i j k = {(x₀, y₀), (x₀ + 1, y₀ + 1)} :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem1 : (x₀ + 1, y₀ + 1) ∈ badPairsAt P i j k := by rw [heq_set]; simp
    have h1b : IsBadPair P i j k (x₀ + 1) (y₀ + 1) := (Finset.mem_filter.mp hmem1).2
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_univ, iff_true]
      by_cases hx : x = x₀
      · exact hx ▸ h0b.2.2.2.1
      · exact zmod2_eq_add_one_of_ne hx ▸ h1b.2.2.2.1
    · ext y
      simp only [Finset.mem_univ, iff_true]
      by_cases hy : y = y₀
      · exact hy ▸ h0b.2.2.2.2.1
      · exact zmod2_eq_add_one_of_ne hy ▸ h1b.2.2.2.2.1
    · intro a b ha hb hneab
      rw [heq_set] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hneab
      · exact ⟨rfl, rfl⟩
      · fin_cases x₀ <;> fin_cases y₀ <;> decide
      · exact absurd rfl hneab
  · intro i j k huniv
    ext ⟨x, y⟩
    simp only [badPairsAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rintro ⟨_, _, _, _, _, hdir, _⟩
    exact hdir (huniv ▸ Finset.mem_univ _)
  · intro i j k x y hbp
    obtain ⟨hij, hjk, hik, _⟩ := hbp
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [IsUpperRowPair, IsLowerRowPair]

/-- **Claim (`main.tex:1954-1956`)**: every algebraically valid (and hence every realizable)
3-terminal parity configuration has at most `6` bad pairs in total. -/
theorem card_badPairs_le_six {P : ParityConfig} (hP : IsAlgebraicallyValid P) :
    (allBadPairs P).card ≤ 6 := by
  have hobs := obs_bad_pairs_struct hP
  -- Partition `allBadPairs P` across the 6 distinct ordered triples `(i, j, k)`!
  let c012 := (badPairsAt P 0 1 2).card
  let c120 := (badPairsAt P 1 2 0).card
  let c201 := (badPairsAt P 2 0 1).card
  let c210 := (badPairsAt P 2 1 0).card
  let c102 := (badPairsAt P 1 0 2).card
  let c021 := (badPairsAt P 0 2 1).card
  have hkill : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      (badPairsAt P i j k).card = 2 →
      (badPairsAt P i k j).card = 0 ∧ (badPairsAt P j i k).card = 0 := by
    intro i j k _ _ _ h2
    obtain ⟨h1, h2', _⟩ := hobs.2.1 i j k h2
    exact ⟨by rw [hobs.2.2.1 i k j h1]; simp, by rw [hobs.2.2.1 j i k h2']; simp⟩
  have hle2 : ∀ i j k, (badPairsAt P i j k).card ≤ 2 := hobs.1
  have hcard_eq : (allBadPairs P).card = c012 + c120 + c201 + c210 + c102 + c021 := by
    let triples : Finset (Fin 3 × Fin 3 × Fin 3) :=
      {(0, 1, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0), (1, 0, 2), (0, 2, 1)}
    have hbij : allBadPairs P =
        triples.biUnion (fun t ↦ (badPairsAt P t.1 t.2.1 t.2.2).map
          ⟨fun xy ↦ (t, xy), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨⟨i, j, k⟩, ⟨x, y⟩⟩
      simp only [allBadPairs, badPairsAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro hbp
        exact ⟨(i, j, k), fin3_triple_mem_six hbp.1 hbp.2.1 hbp.2.2.1, (x, y), hbp, rfl⟩
      · rintro ⟨⟨a, b, c⟩, _, ⟨x', y'⟩, hbp, heq⟩
        cases heq
        exact hbp
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, triples]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [c012, c120, c201, c210, c102, c021]
      omega
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [Finset.mem_map] at hz1 hz2
        obtain ⟨_, _, rfl⟩ := hz1
        obtain ⟨_, _, hEq⟩ := hz2
        exact hne (Prod.mk.inj hEq).1.symm
  rw [hcard_eq]
  have h1 := hle2 0 1 2; have h2 := hle2 1 2 0; have h3 := hle2 2 0 1
  have h4 := hle2 2 1 0; have h5 := hle2 1 0 2; have h6 := hle2 0 2 1
  have hk012 : c012 = 2 → c021 = 0 ∧ c102 = 0 := hkill 0 1 2 (by decide) (by decide) (by decide)
  have hk120 : c120 = 2 → c102 = 0 ∧ c210 = 0 := hkill 1 2 0 (by decide) (by decide) (by decide)
  have hk201 : c201 = 2 → c210 = 0 ∧ c021 = 0 := hkill 2 0 1 (by decide) (by decide) (by decide)
  have hk210 : c210 = 2 → c201 = 0 ∧ c120 = 0 := hkill 2 1 0 (by decide) (by decide) (by decide)
  have hk102 : c102 = 2 → c120 = 0 ∧ c012 = 0 := hkill 1 0 2 (by decide) (by decide) (by decide)
  have hk021 : c021 = 2 → c012 = 0 ∧ c201 = 0 := hkill 0 2 1 (by decide) (by decide) (by decide)
  omega

end BadPairStruct

end Papers.arxiv_2407_00237

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Breandan Considine, "A Tree Sampler for
   Bounded Context-Free Languages", arXiv:2408.01849, https://arxiv.org/abs/2408.01849. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.CYK.Basic
public import Papers.arxiv_2408_01849.Defs

/-!
# Linear-Algebraic CYK Recognizer

This module formalizes the matrix fixed-point CYK recognizer over `(2^V, ∅, ∪, ⊗)` from Section 1
of Breandan Considine, *A Tree Sampler for Bounded Context-Free Languages* (`arXiv:2408.01849`,
`main.tex:546-571`).

## Main definitions

* `Papers.arxiv_2408_01849.cykMul`: the nonterminal product `X ⊗ Z` (`main.tex:549`, Eq. (1)).
* `Papers.arxiv_2408_01849.cykMatAdd`, `cykMatMul`: matrix addition `⊕` and multiplication `⊗`
  on `(n + 1) × (n + 1)` matrices over `Set G.NT`.
* `Papers.arxiv_2408_01849.cykInit`, `cykStep`, `cykIter`, `cykFix`, `cykTopRight`: the
  superdiagonal initializer `M⁰`, iteration `M ↦ M + M²`, fixed point `M_∞`, and top-right entry
  `Λ*_σ` (`main.tex:552-571`).

## Main results

* `Papers.arxiv_2408_01849.mem_cykFix_iff`: exact derivation characterization of every strictly
  upper-triangular entry `(M_∞)_{i, j}`.
* `Papers.arxiv_2408_01849.cykFix_eq_add_sq` and `cykFix_unique_strictUpper`: `M_∞` satisfies
  `M_∞ = M_∞ + M_∞²` and is the unique strictly upper-triangular solution to `M = M⁰ + M²`
  (as well as the least fixed point of `M = M + M²` above `M⁰`).
* `Papers.arxiv_2408_01849.mem_cykTopRight_iff`: for any nonempty string `σ : Fin n → T`,
  `G.initial ∈ Λ*_σ ↔ List.ofFn σ ∈ G.toCFG.language` (`main.tex:571`).
* `Papers.arxiv_2408_01849.mem_cykTopRight_iff_cslib_cyk`: agreement with CSLib Frontier's
  `Cslib.Algorithms.Lean.CYK.cyk`.
-/

public section

namespace Papers.arxiv_2408_01849

open Cslib

variable {T : Type*} (G : ChomskyNormalFormGrammar T)

/-- Equation (1) (`main.tex:549`): nonterminal set multiplication
`X ⊗ Z = { w | ⟨x, z⟩ ∈ X × Z, (w → x z) ∈ P }`. -/
@[expose] def cykMul (X Z : Set G.NT) : Set G.NT :=
  {w | ∃ x ∈ X, ∃ z ∈ Z, .node w x z ∈ G.rules}

/-- Membership in `cykMul G X Z`. -/
theorem mem_cykMul_iff {X Z : Set G.NT} {w : G.NT} :
    w ∈ cykMul G X Z ↔ ∃ x ∈ X, ∃ z ∈ Z, .node w x z ∈ G.rules :=
  Iff.rfl

/-- `cykMul` is monotone in both arguments. -/
theorem cykMul_mono {X₁ X₂ Z₁ Z₂ : Set G.NT} (hX : X₁ ⊆ X₂) (hZ : Z₁ ⊆ Z₂) :
    cykMul G X₁ Z₁ ⊆ cykMul G X₂ Z₂ := by
  rintro w ⟨x, hx, z, hz, hr⟩
  exact ⟨x, hX hx, z, hZ hz, hr⟩

/-- Matrix addition `A ⊕ B` entrywise by set union on `Set G.NT`. -/
@[expose] def cykMatAdd {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Set G.NT)) :
    Matrix (Fin m) (Fin m) (Set G.NT) :=
  fun i j ↦ A i j ∪ B i j

/-- Matrix multiplication `A · B` over `(2^V, ∅, ∪, ⊗)`. -/
@[expose] def cykMatMul {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Set G.NT)) :
    Matrix (Fin m) (Fin m) (Set G.NT) :=
  fun i j ↦ ⋃ k : Fin m, cykMul G (A i k) (B k j)

/-- Entrywise membership in `cykMatMul G A B`. -/
theorem mem_cykMatMul_iff {m : ℕ} {A B : Matrix (Fin m) (Fin m) (Set G.NT)}
    {i j : Fin m} {w : G.NT} :
    w ∈ cykMatMul G A B i j ↔
      ∃ k : Fin m, ∃ x ∈ A i k, ∃ z ∈ B k j, .node w x z ∈ G.rules := by
  simp only [cykMatMul, Set.mem_iUnion, mem_cykMul_iff]

/-- Superdiagonal initial matrix `M⁰` (`main.tex:552-560`): `M⁰_{i, i + 1} = { w | (w → σ_i) ∈ P }`
and `∅` elsewhere. -/
@[expose] def cykInit {n : ℕ} (σ : Fin n → T) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Set G.NT) :=
  fun i j ↦
    if h : i.val + 1 = j.val then
      {w | .leaf w (σ ⟨i.val, by omega⟩) ∈ G.rules}
    else
      ∅

/-- One iteration step `M ↦ M + M²` (`main.tex:552`). -/
@[expose] def cykStep {m : ℕ} (M : Matrix (Fin m) (Fin m) (Set G.NT)) :
    Matrix (Fin m) (Fin m) (Set G.NT) :=
  cykMatAdd G M (cykMatMul G M M)

/-- The `t`-th iterate of `M ↦ M + M²` starting from `M⁰`. -/
@[expose] def cykIter {n : ℕ} (σ : Fin n → T) (t : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Set G.NT) :=
  (cykStep G)^[t] (cykInit G σ)

/-- The fixed-point matrix `M_∞` (`main.tex:552,561-568`), obtained after `n` iterations of
`M ↦ M + M²` from `M⁰`. -/
@[expose] def cykFix {n : ℕ} (σ : Fin n → T) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Set G.NT) :=
  cykIter G σ n

/-- The top-right entry `Λ*_σ = (M_∞)_{0, n}` (`main.tex:563,571`). -/
@[expose] def cykTopRight {n : ℕ} (σ : Fin n → T) : Set G.NT :=
  cykFix G σ 0 (Fin.last n)

private lemma subword_eq_singleton {n : ℕ} (σ : Fin n → T) {i : ℕ} (hi : i < n) :
    ((List.ofFn σ).drop i).take 1 = [σ ⟨i, hi⟩] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show 1 ≤ n - i by omega)]
  · intro k hk₁ hk₂
    have hk0 : k = 0 := by simp at hk₂; omega
    subst hk0
    simp

private lemma subword_split {n : ℕ} (σ : Fin n → T) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) :
    ((List.ofFn σ).drop i).take (j - i) =
      ((List.ofFn σ).drop i).take (k - i) ++ ((List.ofFn σ).drop k).take (j - k) := by
  have h1 : ((List.ofFn σ).drop i).take (k - i) =
      (((List.ofFn σ).drop i).take (j - i)).take (k - i) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : ((List.ofFn σ).drop k).take (j - k) =
      (((List.ofFn σ).drop i).take (j - i)).drop (k - i) := by
    rw [List.drop_take, List.drop_drop]
    have hsum : i + (k - i) = k := by omega
    have hdiff : j - i - (k - i) = j - k := by omega
    rw [hsum, hdiff]
  rw [h1, h2, List.take_append_drop]

/-- Every iterate `cykIter G σ t` is strictly upper-triangular. -/
theorem cykIter_eq_empty_of_le {n : ℕ} (σ : Fin n → T) (t : ℕ)
    {i j : Fin (n + 1)} (hij : j ≤ i) :
    cykIter G σ t i j = ∅ := by
  induction t generalizing i j with
  | zero =>
    simp only [cykIter, Function.iterate_zero, id_eq, cykInit]
    have hne : ¬ (i.val + 1 = j.val) := by
      have : j.val ≤ i.val := hij
      omega
    simp [hne]
  | succ t ih =>
    rw [cykIter, Function.iterate_succ_apply']
    change cykIter G σ t i j ∪ cykMatMul G (cykIter G σ t) (cykIter G σ t) i j = ∅
    rw [ih hij, Set.empty_union]
    ext w
    simp only [mem_cykMatMul_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k x hx z hz _
    by_cases hki : k ≤ i
    · rw [ih hki] at hx
      exact hx
    · have hjk : j ≤ k := le_trans hij (le_of_not_ge hki)
      rw [ih hjk] at hz
      exact hz

/-- Soundness of every iterate: any nonterminal in `(M^t)_{i, j}` derives the subword
`σ[i..j)`. -/
theorem cykIter_sound {n : ℕ} (σ : Fin n → T) (t : ℕ)
    {i j : Fin (n + 1)} {A : G.NT} (hA : A ∈ cykIter G σ t i j) :
    i < j ∧ G.toCFG.Derives [.nonterminal A]
      ((((List.ofFn σ).drop i.val).take (j.val - i.val)).map .terminal) := by
  induction t generalizing i j A with
  | zero =>
    simp only [cykIter, Function.iterate_zero, id_eq, cykInit] at hA
    split_ifs at hA with h
    · have hij : i < j := by
        change i.val < j.val
        omega
      refine ⟨hij, ?_⟩
      have hsub : j.val - i.val = 1 := by omega
      rw [hsub, subword_eq_singleton σ (by omega)]
      exact (G.derives_iff_of_ne_nil (by simp)).mpr (Or.inl ⟨σ ⟨i.val, by omega⟩, rfl, hA⟩)
    · cases hA
  | succ t ih =>
    rw [cykIter, Function.iterate_succ_apply'] at hA
    rcases hA with hprev | hmul
    · exact ih hprev
    · rw [mem_cykMatMul_iff] at hmul
      rcases hmul with ⟨k, B, hB, C, hC, hr⟩
      obtain ⟨hik, hdB⟩ := ih hB
      obtain ⟨hkj, hdC⟩ := ih hC
      have hij : i < j := lt_trans hik hkj
      refine ⟨hij, ?_⟩
      set u := ((List.ofFn σ).drop i.val).take (k.val - i.val)
      set v := ((List.ofFn σ).drop k.val).take (j.val - k.val)
      have huv : ((List.ofFn σ).drop i.val).take (j.val - i.val) = u ++ v :=
        subword_split σ (le_of_lt hik) (le_of_lt hkj)
      have huNe : u ≠ [] := by
        apply List.ne_nil_of_length_pos
        have : i.val < k.val := hik
        have : k.val ≤ n := Nat.le_of_lt_succ k.isLt
        simp only [u, List.length_take, List.length_drop, List.length_ofFn]
        omega
      have hvNe : v ≠ [] := by
        apply List.ne_nil_of_length_pos
        have : k.val < j.val := hkj
        have : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        simp only [v, List.length_take, List.length_drop, List.length_ofFn]
        omega
      rw [huv]
      exact (G.derives_iff_of_ne_nil (by simp [huNe])).mpr
        (Or.inr ⟨B, C, u, v, hr, huNe, hvNe, rfl, hdB, hdC⟩)

/-- Completeness of `cykIter` up to span length `t + 1`: any nonterminal deriving `σ[i..j)` with
`j - i ≤ t + 1` lies in `(M^t)_{i, j}`. -/
theorem cykIter_complete {n : ℕ} (σ : Fin n → T) :
    ∀ t {i j : Fin (n + 1)} {A : G.NT},
      i < j → j.val - i.val ≤ t + 1 →
      G.toCFG.Derives [.nonterminal A]
        ((((List.ofFn σ).drop i.val).take (j.val - i.val)).map .terminal) →
      A ∈ cykIter G σ t i j
  | 0, i, j, A, hij, hspan, hd => by
    have hijv : i.val < j.val := hij
    have h1 : i.val + 1 = j.val := by omega
    have hsub : j.val - i.val = 1 := by omega
    rw [hsub, subword_eq_singleton σ (by omega)] at hd
    rw [cykIter, Function.iterate_zero, id_eq, cykInit, dite_eq_left h1]
    rcases (G.derives_iff_of_ne_nil (by simp)).mp hd with
      ⟨a, ha, hr⟩ | ⟨_, _, u, v, -, hu, hv, huv, -⟩
    · have haEq : σ ⟨i.val, by omega⟩ = a := by simpa using ha
      simpa [haEq] using hr
    · have hlen := congrArg List.length huv
      simp only [List.length_singleton, List.length_append] at hlen
      have := List.length_pos_of_ne_nil hu
      have := List.length_pos_of_ne_nil hv
      omega
  | t + 1, i, j, A, hij, hspan, hd => by
    rw [cykIter, Function.iterate_succ_apply']
    by_cases hle : j.val - i.val ≤ t + 1
    · exact Or.inl (cykIter_complete σ t hij hle hd)
    · right
      have hge2 : 2 ≤ j.val - i.val := by omega
      set s := ((List.ofFn σ).drop i.val).take (j.val - i.val) with hs
      have hslen : s.length = j.val - i.val := by
        have : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        simp only [hs, List.length_take, List.length_drop, List.length_ofFn]
        omega
      have hsNe : s ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases (G.derives_iff_of_ne_nil hsNe).mp hd with
        ⟨a, ha, _⟩ | ⟨B, C, u, v, hr, hu, hv, huv, hB, hC⟩
      · have hlen := congrArg List.length ha
        rw [hslen, List.length_singleton] at hlen
        omega
      · have huPos : 0 < u.length := List.length_pos_of_ne_nil hu
        have hvPos : 0 < v.length := List.length_pos_of_ne_nil hv
        have huvLen : u.length + v.length = j.val - i.val := by
          rw [← List.length_append, ← huv, hslen]
        let k : Fin (n + 1) := ⟨i.val + u.length, by omega⟩
        have hik : i < k := by change i.val < i.val + u.length; omega
        have hkj : k < j := by change i.val + u.length < j.val; omega
        have huEq : ((List.ofFn σ).drop i.val).take (k.val - i.val) = u := by
          have hksub : k.val - i.val = u.length := by simp [k]
          rw [hksub]
          have htake : ((List.ofFn σ).drop i.val).take u.length = s.take u.length := by
            rw [hs, List.take_take, Nat.min_eq_left (by omega)]
          rw [htake, huv, List.take_left]
        have hvEq : ((List.ofFn σ).drop k.val).take (j.val - k.val) = v := by
          have hdrop : ((List.ofFn σ).drop k.val).take (j.val - k.val) = s.drop u.length := by
            rw [hs, List.drop_take, List.drop_drop]
            have h1 : i.val + u.length = k.val := rfl
            have h2 : j.val - i.val - u.length = j.val - k.val := by simp [k]; omega
            rw [h1, h2]
          rw [hdrop, huv, List.drop_left]
        rw [mem_cykMatMul_iff]
        refine ⟨k, B, ?_, C, ?_, hr⟩
        · exact cykIter_complete σ t hik (by simp [k]; omega) (by rwa [huEq])
        · exact cykIter_complete σ t hkj (by simp [k]; omega) (by rwa [hvEq])

/-- Exact characterization of every strictly upper-triangular entry of the fixed-point matrix
`M_∞ = cykFix G σ` (`main.tex:552-571`). -/
theorem mem_cykFix_iff {n : ℕ} (σ : Fin n → T) {i j : Fin (n + 1)} (hij : i < j) {A : G.NT} :
    A ∈ cykFix G σ i j ↔
      G.toCFG.Derives [.nonterminal A]
        ((((List.ofFn σ).drop i.val).take (j.val - i.val)).map .terminal) := by
  constructor
  · intro hA
    exact (cykIter_sound G σ n hA).2
  · intro hd
    have hspan : j.val - i.val ≤ n + 1 := by omega
    exact cykIter_complete G σ n hij hspan hd

/-- `cykFix G σ` is strictly upper-triangular: entries on or below the diagonal are empty. -/
theorem cykFix_eq_empty_of_le {n : ℕ} (σ : Fin n → T) {i j : Fin (n + 1)} (hij : j ≤ i) :
    cykFix G σ i j = ∅ :=
  cykIter_eq_empty_of_le G σ n hij

/-- `M_∞ = cykFix G σ` satisfies the fixed-point equation `M_∞ = M_∞ + M_∞²` (`main.tex:552`). -/
theorem cykFix_eq_add_sq {n : ℕ} (σ : Fin n → T) :
    cykStep G (cykFix G σ) = cykFix G σ := by
  ext i j A
  change A ∈ cykFix G σ i j ∪ cykMatMul G (cykFix G σ) (cykFix G σ) i j ↔ A ∈ cykFix G σ i j
  constructor
  · rintro (h | hmul)
    · exact h
    · rw [mem_cykMatMul_iff] at hmul
      rcases hmul with ⟨k, B, hB, C, hC, hr⟩
      have hA' : A ∈ cykIter G σ (n + 1) i j := by
        rw [cykIter, Function.iterate_succ_apply']
        exact Or.inr (mem_cykMatMul_iff G |>.mpr ⟨k, B, hB, C, hC, hr⟩)
      obtain ⟨hij, hd⟩ := cykIter_sound G σ (n + 1) hA'
      exact (mem_cykFix_iff G σ hij).mpr hd
  · exact Or.inl

/-- `M_∞ = cykFix G σ` satisfies `M_∞ = M⁰ + M_∞²`. -/
theorem cykFix_eq_init_add_sq {n : ℕ} (σ : Fin n → T) :
    cykFix G σ = cykMatAdd G (cykInit G σ) (cykMatMul G (cykFix G σ) (cykFix G σ)) := by
  ext i j A
  change A ∈ cykFix G σ i j ↔
    A ∈ cykInit G σ i j ∪ cykMatMul G (cykFix G σ) (cykFix G σ) i j
  by_cases hij : i < j
  · constructor
    · intro hA
      have hd := (mem_cykFix_iff G σ hij).mp hA
      set s := ((List.ofFn σ).drop i.val).take (j.val - i.val) with hs
      have hslen : s.length = j.val - i.val := by
        have : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        simp only [hs, List.length_take, List.length_drop, List.length_ofFn]
        omega
      have hsNe : s ≠ [] := List.ne_nil_of_length_pos (by have : i.val < j.val := hij; omega)
      rcases (G.derives_iff_of_ne_nil hsNe).mp hd with
        ⟨a, ha, hr⟩ | ⟨B, C, u, v, hr, hu, hv, huv, hB, hC⟩
      · left
        have hlen1 : j.val - i.val = 1 := by
          have := congrArg List.length ha
          simpa [hslen] using this
        have h1 : i.val + 1 = j.val := by have : i.val < j.val := hij; omega
        rw [cykInit, dite_eq_left h1]
        have hsing := subword_eq_singleton σ (i := i.val) (by omega)
        have haEq : σ ⟨i.val, by omega⟩ = a := by
          have hs1 : ((List.ofFn σ).drop i.val).take 1 = [a] := by
            have h' := ha
            rw [hs, hlen1] at h'
            exact h'
          have : [σ ⟨i.val, by omega⟩] = [a] := by rw [← hsing, hs1]
          simpa using this
        simpa [haEq] using hr
      · right
        have huPos : 0 < u.length := List.length_pos_of_ne_nil hu
        have hvPos : 0 < v.length := List.length_pos_of_ne_nil hv
        have huvLen : u.length + v.length = j.val - i.val := by
          rw [← List.length_append, ← huv, hslen]
        let k : Fin (n + 1) := ⟨i.val + u.length, by omega⟩
        have hik : i < k := by change i.val < i.val + u.length; omega
        have hkj : k < j := by change i.val + u.length < j.val; omega
        have huEq : ((List.ofFn σ).drop i.val).take (k.val - i.val) = u := by
          have hksub : k.val - i.val = u.length := by simp [k]
          rw [hksub]
          have htake : ((List.ofFn σ).drop i.val).take u.length = s.take u.length := by
            rw [hs, List.take_take, Nat.min_eq_left (by omega)]
          rw [htake, huv, List.take_left]
        have hvEq : ((List.ofFn σ).drop k.val).take (j.val - k.val) = v := by
          have hdrop : ((List.ofFn σ).drop k.val).take (j.val - k.val) = s.drop u.length := by
            rw [hs, List.drop_take, List.drop_drop]
            have h1 : i.val + u.length = k.val := rfl
            have h2 : j.val - i.val - u.length = j.val - k.val := by simp [k]; omega
            rw [h1, h2]
          rw [hdrop, huv, List.drop_left]
        rw [mem_cykMatMul_iff]
        exact ⟨k, B, (mem_cykFix_iff G σ hik).mpr (by rwa [huEq]),
          C, (mem_cykFix_iff G σ hkj).mpr (by rwa [hvEq]), hr⟩
    · rintro (hinit | hmul)
      · have h0 : A ∈ cykIter G σ 0 i j := hinit
        exact (mem_cykFix_iff G σ hij).mpr (cykIter_sound G σ 0 h0).2
      · have hstep : A ∈ cykStep G (cykFix G σ) i j := Or.inr hmul
        rwa [cykFix_eq_add_sq] at hstep
  · have hle : j ≤ i := le_of_not_gt hij
    rw [cykFix_eq_empty_of_le G σ hle]
    simp only [Set.mem_empty_iff_false, false_iff, Set.mem_union, not_or]
    constructor
    · simp only [cykInit]
      have hne : ¬ (i.val + 1 = j.val) := by have : j.val ≤ i.val := hle; omega
      simp [hne]
    · rw [mem_cykMatMul_iff]
      rintro ⟨k, x, hx, z, hz, -⟩
      by_cases hki : k ≤ i
      · rw [cykFix_eq_empty_of_le G σ hki] at hx; exact hx
      · rw [cykFix_eq_empty_of_le G σ (le_trans hle (le_of_not_ge hki))] at hz; exact hz

/-- Uniqueness (`main.tex:552`): `M_∞ = cykFix G σ` is the unique strictly upper-triangular matrix
satisfying `M = M⁰ + M²`, so `M_∞` is completely determined by the superdiagonal `M⁰`. -/
theorem cykFix_unique_strictUpper {n : ℕ} (σ : Fin n → T)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Set G.NT))
    (hupper : ∀ i j, j ≤ i → M i j = ∅)
    (heq : M = cykMatAdd G (cykInit G σ) (cykMatMul G M M)) :
    M = cykFix G σ := by
  have hentry : ∀ d (i j : Fin (n + 1)), j.val - i.val = d → M i j = cykFix G σ i j := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd
      by_cases hij : i < j
      · rw [heq, cykFix_eq_init_add_sq G σ]
        change cykInit G σ i j ∪ cykMatMul G M M i j =
          cykInit G σ i j ∪ cykMatMul G (cykFix G σ) (cykFix G σ) i j
        congr 1
        ext w
        simp only [mem_cykMatMul_iff]
        constructor
        · rintro ⟨k, x, hx, z, hz, hr⟩
          have hik : i < k := by
            by_contra h
            rw [hupper i k (le_of_not_gt h)] at hx
            exact hx
          have hkj : k < j := by
            by_contra h
            rw [hupper k j (le_of_not_gt h)] at hz
            exact hz
          have h1 : k.val - i.val < d := by
            have : i.val < k.val := hik
            have : k.val < j.val := hkj
            omega
          have h2 : j.val - k.val < d := by
            have : i.val < k.val := hik
            have : k.val < j.val := hkj
            omega
          exact ⟨k, x, by rwa [← ih (k.val - i.val) h1 i k rfl],
            z, by rwa [← ih (j.val - k.val) h2 k j rfl], hr⟩
        · rintro ⟨k, x, hx, z, hz, hr⟩
          have hik : i < k := by
            by_contra h
            rw [cykFix_eq_empty_of_le G σ (le_of_not_gt h)] at hx
            exact hx
          have hkj : k < j := by
            by_contra h
            rw [cykFix_eq_empty_of_le G σ (le_of_not_gt h)] at hz
            exact hz
          have h1 : k.val - i.val < d := by
            have : i.val < k.val := hik
            have : k.val < j.val := hkj
            omega
          have h2 : j.val - k.val < d := by
            have : i.val < k.val := hik
            have : k.val < j.val := hkj
            omega
          exact ⟨k, x, by rwa [ih (k.val - i.val) h1 i k rfl],
            z, by rwa [ih (j.val - k.val) h2 k j rfl], hr⟩
      · have hle : j ≤ i := le_of_not_gt hij
        rw [hupper i j hle, cykFix_eq_empty_of_le G σ hle]
  ext i j A
  rw [hentry (j.val - i.val) i j rfl]

/-- Least-fixed-point property: every fixed point `M = M + M²` dominating `M⁰` dominates `M_∞`. -/
theorem cykFix_le_of_fixpoint {n : ℕ} (σ : Fin n → T)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Set G.NT))
    (hinit : ∀ i j, cykInit G σ i j ⊆ M i j)
    (hfix : cykStep G M = M) :
    ∀ i j, cykFix G σ i j ⊆ M i j := by
  have hiter : ∀ t i j, cykIter G σ t i j ⊆ M i j := by
    intro t
    induction t with
    | zero => exact hinit
    | succ t ih =>
      intro i j w hw
      rw [cykIter, Function.iterate_succ_apply'] at hw
      rw [← hfix]
      rcases hw with hprev | hmul
      · exact Or.inl (ih i j hprev)
      · right
        rw [mem_cykMatMul_iff] at hmul ⊢
        rcases hmul with ⟨k, x, hx, z, hz, hr⟩
        exact ⟨k, x, ih i k hx, z, ih k j hz, hr⟩
  exact hiter n

/-- Language-membership decision theorem (`main.tex:571`): for any nonempty string `σ : Fin n → T`,
`G.initial ∈ Λ*_σ` iff `List.ofFn σ ∈ G.toCFG.language`. -/
theorem mem_cykTopRight_iff {n : ℕ} (hn : 0 < n) (σ : Fin n → T) :
    G.initial ∈ cykTopRight G σ ↔ List.ofFn σ ∈ G.toCFG.language := by
  have hlt : (0 : Fin (n + 1)) < Fin.last n := by
    change 0 < n
    exact hn
  rw [cykTopRight, mem_cykFix_iff G σ hlt, ContextFreeGrammar.mem_language_iff, G.toCFG_initial]
  have hslice : ((List.ofFn σ).drop (0 : Fin (n + 1)).val).take
      ((Fin.last n).val - (0 : Fin (n + 1)).val) = List.ofFn σ := by
    simp
  rw [hslice]

/-- Agreement between the linear-algebraic CYK recognizer `cykTopRight` and CSLib Frontier's
`Cslib.Algorithms.Lean.CYK.cyk`. -/
theorem mem_cykTopRight_iff_cslib_cyk [DecidableEq T] [DecidableEq G.NT]
    {n : ℕ} (hn : 0 < n) (σ : Fin n → T) :
    G.initial ∈ cykTopRight G σ ↔
      Cslib.Algorithms.Lean.CYK.cyk G (List.ofFn σ) = true := by
  rw [mem_cykTopRight_iff G hn σ, Cslib.Algorithms.Lean.CYK.cyk_eq_true_iff]

end Papers.arxiv_2408_01849

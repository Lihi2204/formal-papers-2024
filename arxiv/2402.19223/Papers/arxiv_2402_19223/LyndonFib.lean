module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakashima, Dominik Köppl, Mitsuru
   Funakoshi, Shunsuke Inenaga, Hideo Bannai, "Edit and Alphabet-Ordering Sensitivity of
   Lex-parse", arXiv:2402.19223, https://arxiv.org/abs/2402.19223. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19223.PrimitivesAndFib
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Lyndon Factorization of Fibonacci Words and Significant Suffixes

This module proves the Lyndon-factorization machinery from Section 4 of
*Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`) under standard Lean
axioms:

- **Chen–Fox–Lyndon uniqueness (`isLyndonFactorization_unique`)**: every word has at most one
  Lyndon factorization.
- **Lemma 5 (`lem:LF_morphism`, `main.tex:356`)**: `isLyndonFactorization_lyndonMorphism` and
  `isGroupedLyndonFactorization_lyndonMorphism` — Melançon's morphism `φ(a) = aab, φ(b) = ab`
  preserves Lyndon words, lexicographic order, and Lyndon factorizations on `{a, b}`.
- **Lemma 4 (`lem:infinite_LF`, `main.tex:348`)**: `length_lyndonFib`,
  `dropLast1_fibWord_even_eq_flatten`, and `isLyndonFactorization_fibWord_even` —
  `ℓ_1 = ab`, `ℓ_{k+1} = φ(ℓ_k)`, `|ℓ_k| = f_{2k+1}`, and `LF(F_{2k}) = ℓ_1, ..., ℓ_{k-1}, a`.
- **Lemma 6 (`lem:LF_shrinked-factor`, `main.tex:377`)**:
  `isLyndonFactorization_dropLast1_lyndonFib` (`LF(ℓ'_i) = φ^{i-1}(a), ..., φ^0(a)`).
- **Lemma 7 (`lem:LF_shrinked-Fib`, `main.tex:395`)**:
  `isLyndonFactorization_dropLast2_fibWord_even`
  (`LF(F''_{2k}) = ℓ_1, ..., ℓ_{k-2}, φ^{k-2}(a), ..., φ^0(a)`).
- **Lemma 8 (`lem:significant-suffix`, `main.tex:424`)**: `sigSuf_prefix_phiPowA` —
  `φ^{i-1}(a) ··· φ^0(a)` is a prefix of `φ^i(a)`.
- **Lemma 9 (`lem:significant-suf-orderA`, `main.tex:447`)**: `suffixArray_dropLast2_fibWord_even`
  — exact first `k - 1` entries of `SA_{F''_{2k}}`.

Lemma 10 (`SA_{T_{2k}}`) and the edit-sensitivity lower bounds are proved in
`Papers.arxiv_2402_19223.EditLowerBounds`. All declarations live in
`namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Basic Lexicographic Order and Chen–Fox–Lyndon Uniqueness -/

private theorem append_lt_append_left_iff' {α : Type*} [LinearOrder α] :
    ∀ (u x y : List α), u ++ x < u ++ y ↔ x < y
  | [], _, _ => Iff.rfl
  | c :: us, x, y => by
    simp only [List.cons_append]
    have hcons : (c :: (us ++ x) < c :: (us ++ y)) ↔ (us ++ x < us ++ y) := by
      constructor
      · intro h; cases h with | rel hlt => exact absurd hlt (lt_irrefl _) | cons h => exact h
      · exact List.Lex.cons
    rw [hcons]
    exact append_lt_append_left_iff' us x y

private theorem lt_of_proper_prefix' {α : Type*} [LinearOrder α] {u v : List α}
    (hpref : u <+: v) (hlt : u.length < v.length) : u < v := by
  obtain ⟨t, rfl⟩ := hpref
  have hne : t ≠ [] := by intro h; subst h; simp at hlt
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simpa using (append_lt_append_left_iff' u [] (c :: cs)).mpr List.Lex.nil

private theorem le_of_isPrefix' {α : Type*} [LinearOrder α] {u v : List α} (h : u <+: v) :
    u ≤ v := by
  rcases eq_or_lt_of_le h.length_le with heq | hlt
  · obtain ⟨t, rfl⟩ := h
    have ht : t = [] := by
      simp only [List.length_append, Nat.left_eq_add, List.length_eq_zero_iff] at heq
      exact heq
    subst ht; simp
  · exact le_of_lt (lt_of_proper_prefix' h hlt)

/-- If `x < y` and `x` is NOT a prefix of `y`, then `x ++ t₁ < z ++ t₂` for every `z ≥ y`
and all tails `t₁, t₂`. -/
theorem append_lt_of_lt_not_prefix {α : Type*} [LinearOrder α] :
    ∀ {x y : List α}, x < y → ¬(x <+: y) → ∀ {z : List α}, y ≤ z → ∀ t₁ t₂, x ++ t₁ < z ++ t₂
  | [], _, _, hnp, _, _, _, _ => absurd List.nil_prefix hnp
  | _ :: _, [], hlt, _, _, _, _, _ => by cases hlt
  | a :: xs, b :: ys, hlt, hnp, z, hyz, t₁, t₂ => by
    cases z with
    | nil => exact absurd hyz (not_le_of_gt List.Lex.nil)
    | cons c zs =>
      simp only [List.cons_append]
      cases hlt with
      | rel hab =>
        have hbc : b ≤ c := by
          by_contra hcb; push Not at hcb
          exact not_lt_of_ge hyz (List.Lex.rel hcb)
        exact List.Lex.rel (lt_of_lt_of_le hab hbc)
      | cons hxy =>
        have hnp' : ¬(xs <+: ys) := fun h ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rcases lt_trichotomy a c with hac | rfl | hca
        · exact List.Lex.rel hac
        · have hyz' : ys ≤ zs := by
            by_contra hzy; push Not at hzy
            exact not_lt_of_ge hyz (List.Lex.cons hzy)
          exact List.Lex.cons (append_lt_of_lt_not_prefix hxy hnp' hyz' t₁ t₂)
        · exact absurd hyz (not_le_of_gt (List.Lex.rel hca))

private theorem isChain_le_first {α : Type*} [LinearOrder α] :
    ∀ {u : List α} {us : List (List α)}, (u :: us).IsChain (fun x y ↦ y ≤ x) →
      ∀ v ∈ us, v ≤ u
  | _, [], _, _, hv => by cases hv
  | u, x :: xs, hch, v, hv => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hch.1
    · exact le_trans (isChain_le_first hch.2 v hv') hch.1

private theorem isLyndon_first_longest_prefix {α : Type*} [LinearOrder α]
    {u : List α} {us : List (List α)} {w : List α}
    (hLF : IsLyndonFactorization w (u :: us))
    {v : List α} (hv : IsLyndon v) (hv_pref : v <+: w) :
    v.length ≤ u.length := by
  by_contra hgt
  push Not at hgt
  have haux : ∀ (l : List (List α)) (p : List α),
      (∀ x ∈ l, x ≤ u) → (∀ x ∈ l, x ≠ []) →
      p ≠ [] → v = p ++ (v.drop p.length) →
      v.drop p.length ≠ [] → v.drop p.length <+: l.flatten → False := by
    intro l
    induction l with
    | nil =>
      intro p _ _ _ _ hne hpref
      simp only [List.flatten_nil, List.prefix_nil] at hpref
      exact hne hpref
    | cons x xs ih =>
      intro p hle hne_l hp hv_eq hdrop_ne hpref
      have hx_le : x ≤ u := hle x (List.mem_cons_self ..)
      have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
      have hp_lt_v : p.length < v.length := by
        have := congrArg List.length hv_eq
        rw [List.length_append] at this
        have hdrop_pos : 0 < (v.drop p.length).length := List.length_pos_of_ne_nil hdrop_ne
        omega
      by_cases hle_x : (v.drop p.length).length ≤ x.length
      · have hs_pref_x : v.drop p.length <+: x := by
          obtain ⟨t, ht⟩ := hpref
          have htk := congrArg (List.take (v.drop p.length).length) ht
          rw [List.take_left, List.flatten_cons, List.take_append_of_le_length hle_x] at htk
          rw [htk]
          exact List.take_prefix _ _
        have hvs : v < v.drop p.length := hv.lt_drop p.length hp_pos hp_lt_v
        have hsx : v.drop p.length ≤ x := le_of_isPrefix' hs_pref_x
        have huv : u < v := by
          have hu_pref_v : u <+: v := by
            have hw_eq : u ++ us.flatten = w := by simpa using hLF.flatten_eq
            obtain ⟨t, ht⟩ := hv_pref
            have htk := congrArg (List.take u.length) (ht.trans hw_eq.symm)
            rw [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at htk
            rw [← htk]; exact List.take_prefix _ _
          exact lt_of_proper_prefix' hu_pref_v hgt
        exact not_lt_of_ge (le_trans hsx hx_le) (lt_trans huv hvs)
      · have hx_pref : x <+: v.drop p.length := by
          obtain ⟨t, ht⟩ := hpref
          rw [List.flatten_cons] at ht
          have htk := congrArg (List.take x.length) ht
          rw [List.take_left, List.take_append_of_le_length (by omega)] at htk
          rw [← htk]; exact List.take_prefix _ _
        obtain ⟨r, hr⟩ := hx_pref
        have hr_ne : r ≠ [] := by
          intro h0; subst h0; simp only [List.append_nil] at hr
          have := congrArg List.length hr; omega
        have hv_eq' : v = (p ++ x) ++ v.drop (p ++ x).length := by
          have hpx_pref : p ++ x <+: v := ⟨r, by rw [List.append_assoc, hr, ← hv_eq]⟩
          obtain ⟨r', hr'⟩ := hpx_pref
          rw [← hr', List.drop_left]
        have hdrop_eq' : v.drop (p ++ x).length = r := by
          have h1 : v = (p ++ x) ++ r := by rw [List.append_assoc, hr, ← hv_eq]
          rw [h1, List.drop_left]
        have hr_pref : r <+: xs.flatten := by
          obtain ⟨t, ht⟩ := hpref
          rw [← hr, List.flatten_cons, List.append_assoc] at ht
          exact ⟨t, List.append_cancel_left ht⟩
        exact ih (p ++ x) (fun y hy ↦ hle y (List.mem_cons_of_mem x hy))
          (fun y hy ↦ hne_l y (List.mem_cons_of_mem x hy)) (by simp [hp]) hv_eq'
          (by rw [hdrop_eq']; exact hr_ne) (by rw [hdrop_eq']; exact hr_pref)
  have hu_pref_v : u <+: v := by
    have hw_eq : u ++ us.flatten = w := by simpa using hLF.flatten_eq
    obtain ⟨t, ht⟩ := hv_pref
    have htk := congrArg (List.take u.length) (ht.trans hw_eq.symm)
    rw [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at htk
    rw [← htk]; exact List.take_prefix _ _
  have hdrop_pref : v.drop u.length <+: us.flatten := by
    have hw_eq : u ++ us.flatten = w := by simpa using hLF.flatten_eq
    obtain ⟨t, ht⟩ := hv_pref
    have h1 : u ++ (v.drop u.length ++ t) = u ++ us.flatten := by
      rw [← List.append_assoc]
      have huv : u ++ v.drop u.length = v := by
        obtain ⟨r, rfl⟩ := hu_pref_v; rw [List.drop_left]
      rw [huv, ht, hw_eq]
    exact ⟨t, List.append_cancel_left h1⟩
  have hv_eq : v = u ++ v.drop u.length := by
    obtain ⟨r, rfl⟩ := hu_pref_v; rw [List.drop_left]
  have hdrop_ne : v.drop u.length ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [List.length_drop, List.length_nil] at this; omega
  exact haux us u (isChain_le_first hLF.chain_ge)
    (fun x hx ↦ (hLF.mem_isLyndon x (List.mem_cons_of_mem u hx)).ne_nil)
    (hLF.mem_isLyndon u (List.mem_cons_self ..)).ne_nil hv_eq hdrop_ne hdrop_pref

/-- **Chen–Fox–Lyndon uniqueness**: a word admits at most one Lyndon factorization. -/
theorem isLyndonFactorization_unique {α : Type*} [LinearOrder α]
    {w : List α} {fs₁ fs₂ : List (List α)}
    (h₁ : IsLyndonFactorization w fs₁) (h₂ : IsLyndonFactorization w fs₂) : fs₁ = fs₂ := by
  have hmain : ∀ n (w : List α), w.length = n → ∀ {fs₁ fs₂ : List (List α)},
      IsLyndonFactorization w fs₁ → IsLyndonFactorization w fs₂ → fs₁ = fs₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen fs₁ fs₂ hf₁ hf₂
      cases fs₁ with
      | nil =>
        cases fs₂ with
        | nil => rfl
        | cons u₂ us₂ =>
          have hnil : w = [] := by simpa using hf₁.flatten_eq.symm
          have hne := (hf₂.mem_isLyndon u₂ (List.mem_cons_self ..)).ne_nil
          have heq := hf₂.flatten_eq
          rw [hnil, List.flatten_cons, List.append_eq_nil_iff] at heq
          exact absurd heq.1 hne
      | cons u₁ us₁ =>
        cases fs₂ with
        | nil =>
          have hnil : w = [] := by simpa using hf₂.flatten_eq.symm
          have hne := (hf₁.mem_isLyndon u₁ (List.mem_cons_self ..)).ne_nil
          have heq := hf₁.flatten_eq
          rw [hnil, List.flatten_cons, List.append_eq_nil_iff] at heq
          exact absurd heq.1 hne
        | cons u₂ us₂ =>
          have hpref₁ : u₁ <+: w := ⟨us₁.flatten, by simpa using hf₁.flatten_eq⟩
          have hpref₂ : u₂ <+: w := ⟨us₂.flatten, by simpa using hf₂.flatten_eq⟩
          have hle₁ := isLyndon_first_longest_prefix hf₂
            (hf₁.mem_isLyndon u₁ (List.mem_cons_self ..)) hpref₁
          have hle₂ := isLyndon_first_longest_prefix hf₁
            (hf₂.mem_isLyndon u₂ (List.mem_cons_self ..)) hpref₂
          have hlen_eq : u₁.length = u₂.length := le_antisymm hle₁ hle₂
          have hu_eq : u₁ = u₂ := by
            obtain ⟨t₁, ht₁⟩ := hpref₁
            obtain ⟨t₂, ht₂⟩ := hpref₂
            have h1 := congrArg (List.take u₁.length) ht₁
            have h2 := congrArg (List.take u₂.length) ht₂
            rw [List.take_left] at h1 h2
            rw [h1, hlen_eq, ← h2]
          subst hu_eq
          have hflat_eq : us₁.flatten = us₂.flatten := by
            have h1 : u₁ ++ us₁.flatten = w := by simpa using hf₁.flatten_eq
            have h2 : u₁ ++ us₂.flatten = w := by simpa using hf₂.flatten_eq
            exact List.append_cancel_left (h1.trans h2.symm)
          have hlt_n : us₁.flatten.length < n := by
            have h1 : u₁ ++ us₁.flatten = w := by simpa using hf₁.flatten_eq
            have hlen1 := congrArg List.length h1
            rw [List.length_append, hlen] at hlen1
            have hpos := List.length_pos_of_ne_nil
              (hf₁.mem_isLyndon u₁ (List.mem_cons_self ..)).ne_nil
            omega
          have htail₁ : IsLyndonFactorization us₁.flatten us₁ :=
            ⟨rfl, fun x hx ↦ hf₁.mem_isLyndon x (List.mem_cons_of_mem u₁ hx),
              hf₁.chain_ge.tail⟩
          have htail₂ : IsLyndonFactorization us₁.flatten us₂ :=
            ⟨hflat_eq.symm, fun x hx ↦ hf₂.mem_isLyndon x (List.mem_cons_of_mem u₁ hx),
              hf₂.chain_ge.tail⟩
          rw [ih us₁.flatten.length hlt_n us₁.flatten rfl htail₁ htail₂]
  exact hmain w.length w rfl h₁ h₂

/-! ## Lemma 5: Melançon's Morphism `φ` Preserves Order and Lyndon Factorizations -/

theorem isBinary_lyndonMorphism {α : Type*} [DecidableEq α] {a b : α} :
    ∀ {w : List α}, IsBinary a b w → IsBinary a b (lyndonMorphism a b w)
  | [], _ => ⟨fun _ hc ↦ by simp at hc⟩
  | c :: ws, hw => by
    have ih := isBinary_lyndonMorphism
      (⟨fun x hx ↦ hw.mem x (List.mem_cons_of_mem c hx)⟩ : IsBinary a b ws)
    refine ⟨fun x hx ↦ ?_⟩
    rw [lyndonMorphism_cons, List.mem_append] at hx
    rcases hx with h1 | h2
    · split_ifs at h1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 <;> tauto
    · exact ih.mem x h2

theorem isBinary_lyndonMorphism_iterate {α : Type*} [DecidableEq α] {a b : α} {w : List α}
    (hw : IsBinary a b w) : ∀ n, IsBinary a b ((lyndonMorphism a b)^[n] w)
  | 0 => hw
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact isBinary_lyndonMorphism (isBinary_lyndonMorphism_iterate hw n)

theorem lyndonMorphism_iterate_append {α : Type*} [DecidableEq α] (a b : α) :
    ∀ n (u v : List α),
      (lyndonMorphism a b)^[n] (u ++ v) =
        (lyndonMorphism a b)^[n] u ++ (lyndonMorphism a b)^[n] v
  | 0, _, _ => rfl
  | n + 1, u, v => by
    simp only [Function.iterate_succ_apply', lyndonMorphism_iterate_append a b n,
      lyndonMorphism_append]

theorem lyndonMorphism_ne_nil {α : Type*} [DecidableEq α] {a b : α} {w : List α} (hw : w ≠ []) :
    lyndonMorphism a b w ≠ [] := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [lyndonMorphism_cons]
  split_ifs <;> simp

/-- On `{a, b}` with `a < b`, Melançon's morphism `φ(a) = aab, φ(b) = ab` is strictly order-
preserving. -/
theorem lyndonMorphism_lt_of_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ {x y : List α}, IsBinary a b x → IsBinary a b y → x < y →
      lyndonMorphism a b x < lyndonMorphism a b y
  | [], [], _, _, hlt => absurd hlt (lt_irrefl _)
  | [], c :: ys, _, _, _ => by
    rw [lyndonMorphism_nil, lyndonMorphism_cons]
    split_ifs <;> exact List.Lex.nil
  | _ :: _, [], _, _, hlt => by cases hlt
  | c₁ :: xs, c₂ :: ys, hx, hy, hlt => by
    rw [lyndonMorphism_cons, lyndonMorphism_cons]
    cases hlt with
    | rel h12 =>
      have hc₁ : c₁ = a := by
        rcases hx.mem c₁ (List.mem_cons_self ..) with h | h
        · exact h
        · rcases hy.mem c₂ (List.mem_cons_self ..) with h2 | h2
          · rw [h, h2] at h12; exact absurd (lt_trans hab h12) (lt_irrefl _)
          · rw [h, h2] at h12; exact absurd h12 (lt_irrefl _)
      have hc₂ : c₂ = b := by
        rcases hy.mem c₂ (List.mem_cons_self ..) with h2 | h2
        · rw [hc₁, h2] at h12; exact absurd h12 (lt_irrefl _)
        · exact h2
      simp only [hc₁, hc₂, ↓reduceIte, ne_of_gt hab, List.cons_append, List.nil_append]
      exact List.Lex.cons (List.Lex.rel hab)
    | cons htail =>
      rw [append_lt_append_left_iff']
      exact lyndonMorphism_lt_of_lt hab
        ⟨fun c hc ↦ hx.mem c (List.mem_cons_of_mem _ hc)⟩
        ⟨fun c hc ↦ hy.mem c (List.mem_cons_of_mem _ hc)⟩ htail

theorem lyndonMorphism_le_of_le {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {x y : List α} (hx : IsBinary a b x) (hy : IsBinary a b y) (hle : x ≤ y) :
    lyndonMorphism a b x ≤ lyndonMorphism a b y := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact le_of_lt (lyndonMorphism_lt_of_lt hab hx hy hlt)
  · exact le_rfl

/-- If `x < y` and `x` is NOT a prefix of `y` on `{a, b}` (`a < b`), then `φ(x)` is also NOT a
prefix of `φ(y)`. -/
theorem lyndonMorphism_not_prefix_of_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ {x y : List α}, IsBinary a b x → IsBinary a b y → x < y → ¬(x <+: y) →
      ¬(lyndonMorphism a b x <+: lyndonMorphism a b y)
  | [], _, _, _, _, hnp => absurd List.nil_prefix hnp
  | _ :: _, [], _, _, hlt, _ => by cases hlt
  | c₁ :: xs, c₂ :: ys, hx, hy, hlt, hnp => by
    rw [lyndonMorphism_cons, lyndonMorphism_cons]
    cases hlt with
    | rel h12 =>
      have hc₁ : c₁ = a := by
        rcases hx.mem c₁ (List.mem_cons_self ..) with h | h
        · exact h
        · rcases hy.mem c₂ (List.mem_cons_self ..) with h2 | h2
          · rw [h, h2] at h12; exact absurd (lt_trans hab h12) (lt_irrefl _)
          · rw [h, h2] at h12; exact absurd h12 (lt_irrefl _)
      have hc₂ : c₂ = b := by
        rcases hy.mem c₂ (List.mem_cons_self ..) with h2 | h2
        · rw [hc₁, h2] at h12; exact absurd h12 (lt_irrefl _)
        · exact h2
      simp only [hc₁, hc₂, ↓reduceIte, ne_of_gt hab, List.cons_append, List.nil_append]
      intro hpref
      obtain ⟨t, ht⟩ := hpref
      have h2 := (List.cons.inj (List.cons.inj ht).2).1
      exact ne_of_lt hab h2
    | cons htail =>
      intro hpref
      have hnp' : ¬(xs <+: ys) := fun h ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have hpref' : lyndonMorphism a b xs <+: lyndonMorphism a b ys := by
        obtain ⟨t, ht⟩ := hpref
        rw [List.append_assoc] at ht
        exact ⟨t, List.append_cancel_left ht⟩
      exact lyndonMorphism_not_prefix_of_lt hab
        ⟨fun c hc ↦ hx.mem c (List.mem_cons_of_mem _ hc)⟩
        ⟨fun c hc ↦ hy.mem c (List.mem_cons_of_mem _ hc)⟩ htail hnp' hpref'

theorem isLyndon_singleton {α : Type*} [LinearOrder α] (c : α) : IsLyndon [c] :=
  ⟨by simp, fun i hi hlt ↦ by simp at hlt; omega⟩

theorem isLyndon_pair {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) : IsLyndon [a, b] :=
  ⟨by simp, fun i hi hlt ↦ by
    simp only [List.length_cons, List.length_nil] at hlt
    have hi1 : i = 1 := by omega
    subst hi1; exact List.Lex.rel hab⟩

theorem isLyndon_aab {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) : IsLyndon [a, a, b] :=
  ⟨by simp, fun i hi hlt ↦ by
    simp only [List.length_cons, List.length_nil] at hlt
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact List.Lex.cons (List.Lex.rel hab)
    · exact List.Lex.rel hab⟩

private theorem isLyndon_head_eq_a {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {x : List α} (hx : IsBinary a b x) (hL : IsLyndon x) (hlen : 2 ≤ x.length) :
    ∃ xs, x = a :: xs := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hL.ne_nil
  rcases hx.mem c (List.mem_cons_self ..) with hc | hc
  · rw [hc]; exact ⟨cs, rfl⟩
  · rw [hc] at hx hL hlen
    exfalso
    by_cases ha : a ∈ cs
    · obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
      have hlt := hL.lt_drop (j + 1) (by omega) (by simp; omega)
      rw [List.drop_succ_cons, List.drop_eq_getElem_cons hj, hja] at hlt
      exact not_lt_of_gt (List.Lex.rel hab) hlt
    · have hcs_b : ∀ y ∈ cs, y = b := fun y hy ↦ by
        rcases hx.mem y (List.mem_cons_of_mem b hy) with hya | hyb
        · rw [hya] at hy; exact absurd hy ha
        · exact hyb
      have hcs_eq : cs = List.replicate cs.length b := List.eq_replicate_iff.mpr ⟨rfl, hcs_b⟩
      have hlt := hL.lt_drop 1 (by omega) (by omega)
      rw [List.drop_succ_cons, List.drop_zero, hcs_eq] at hlt
      have hpref : List.replicate cs.length b <+: b :: List.replicate cs.length b := by
        rw [← List.replicate_succ, List.replicate_add]
        exact List.prefix_append _ _
      exact not_lt_of_ge (le_of_isPrefix' hpref) hlt

private theorem drop_lyndonMorphism {α : Type*} [DecidableEq α] (a b : α) :
    ∀ (w : List α) (i : ℕ), i < (lyndonMorphism a b w).length →
      (∃ j < w.length, (0 < i → 0 < j) ∧
        (lyndonMorphism a b w).drop i = lyndonMorphism a b (w.drop j)) ∨
      (∃ j < w.length,
        (lyndonMorphism a b w).drop i = [a, b] ++ lyndonMorphism a b (w.drop (j + 1)) ∨
        (lyndonMorphism a b w).drop i = [b] ++ lyndonMorphism a b (w.drop (j + 1)))
  | [], i, hi => by simp at hi
  | c :: ws, i, hi => by
    rw [lyndonMorphism_cons] at hi ⊢
    by_cases hca : c = a
    · simp only [hca, ↓reduceIte, List.cons_append, List.nil_append] at hi ⊢
      match i with
      | 0 =>
        exact Or.inl ⟨0, by simp, fun h ↦ absurd h (lt_irrefl _), by simp [lyndonMorphism_cons]⟩
      | 1 => exact Or.inr ⟨0, by simp, Or.inl (by simp)⟩
      | 2 => exact Or.inr ⟨0, by simp, Or.inr (by simp)⟩
      | i' + 3 =>
        have hi' : i' < (lyndonMorphism a b ws).length := by simp at hi; omega
        rcases drop_lyndonMorphism a b ws i' hi' with ⟨j, hj, _, heq⟩ | ⟨j, hj, heq⟩
        · exact Or.inl ⟨j + 1, by simp; omega, fun _ ↦ by omega, by simpa using heq⟩
        · exact Or.inr ⟨j + 1, by simp; omega, by simpa using heq⟩
    · simp only [hca, ↓reduceIte, List.cons_append, List.nil_append] at hi ⊢
      match i with
      | 0 =>
        exact Or.inl ⟨0, by simp, fun h ↦ absurd h (lt_irrefl _),
          by simp [lyndonMorphism_cons, hca]⟩
      | 1 => exact Or.inr ⟨0, by simp, Or.inr (by simp)⟩
      | i' + 2 =>
        have hi' : i' < (lyndonMorphism a b ws).length := by simp at hi; omega
        rcases drop_lyndonMorphism a b ws i' hi' with ⟨j, hj, _, heq⟩ | ⟨j, hj, heq⟩
        · exact Or.inl ⟨j + 1, by simp; omega, fun _ ↦ by omega, by simpa using heq⟩
        · exact Or.inr ⟨j + 1, by simp; omega, by simpa using heq⟩

/-- Melançon's morphism `φ` maps binary Lyndon words to Lyndon words (`a < b`). -/
theorem isLyndon_lyndonMorphism {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {x : List α} (hx : IsBinary a b x) (hL : IsLyndon x) :
    IsLyndon (lyndonMorphism a b x) := by
  by_cases hlen : x.length ≤ 1
  · obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hL.ne_nil
    have hcs : cs = [] := by
      simp only [List.length_cons] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hcs
    rw [lyndonMorphism_cons, lyndonMorphism_nil, List.append_nil]
    split_ifs
    · exact isLyndon_aab hab
    · exact isLyndon_pair hab
  · obtain ⟨xs, rfl⟩ := isLyndon_head_eq_a hab hx hL (by omega)
    refine ⟨lyndonMorphism_ne_nil hL.ne_nil, fun i hi hlt ↦ ?_⟩
    rcases drop_lyndonMorphism a b (a :: xs) i hlt with ⟨j, hj, hjpos, heq⟩ | ⟨j, _, heq⟩
    · rw [heq]
      have hxdrop : IsBinary a b ((a :: xs).drop j) :=
        ⟨fun c hc ↦ hx.mem c (List.mem_of_mem_drop hc)⟩
      exact lyndonMorphism_lt_of_lt hab hx hxdrop (hL.lt_drop j (hjpos hi) hj)
    · rcases heq with h1 | h2
      · rw [h1, lyndonMorphism_cons]
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        exact List.Lex.cons (List.Lex.rel hab)
      · rw [h2, lyndonMorphism_cons]
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        exact List.Lex.rel hab

/-- **Lemma 5 (`lem:LF_morphism`, `main.tex:356`)** (expanded Lyndon factorization):
if `LF(w) = fs` over `{a, b}` (`a < b`), then `LF(φ(w)) = fs.map φ`. -/
theorem isLyndonFactorization_lyndonMorphism {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {w : List α} {fs : List (List α)} (hw : IsBinary a b w) (hLF : IsLyndonFactorization w fs) :
    IsLyndonFactorization (lyndonMorphism a b w) (fs.map (lyndonMorphism a b)) := by
  have hmem_bin : ∀ u ∈ fs, IsBinary a b u := fun u hu ↦
    ⟨fun c hc ↦ hw.mem c (by rw [← hLF.flatten_eq, List.mem_flatten]; exact ⟨u, hu, hc⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hLF.flatten_eq]
    clear hLF hw hmem_bin
    induction fs with
    | nil => simp
    | cons u us ih => simp [lyndonMorphism_append, ih]
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact isLyndon_lyndonMorphism hab (hmem_bin u hu) (hLF.mem_isLyndon u hu)
  · have hch := hLF.chain_ge
    clear hLF hw
    induction fs with
    | nil => simp
    | cons u us ih =>
      cases us with
      | nil => simp
      | cons v vs =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.map_cons, List.isChain_cons_cons]
        exact ⟨lyndonMorphism_le_of_le hab (hmem_bin v (by simp)) (hmem_bin u (by simp)) hch.1,
          ih (fun x hx ↦ hmem_bin x (List.mem_cons_of_mem u hx)) hch.2⟩

private theorem lyndonMorphism_wordPow {α : Type*} [DecidableEq α] (a b : α) (u : List α) :
    ∀ p : ℕ, lyndonMorphism a b (wordPow u p) = wordPow (lyndonMorphism a b u) p
  | 0 => by simp
  | p + 1 => by
    rw [wordPow_succ, wordPow_succ, lyndonMorphism_append, lyndonMorphism_wordPow a b u p]

/-- **Lemma 5 (`lem:LF_morphism`, `main.tex:356`)** (grouped Lyndon factorization):
if `LF(w) = λ_1^{p_1}, ..., λ_m^{p_m}` over `{a, b}` (`a < b`), then
`LF(φ(w)) = φ(λ_1)^{p_1}, ..., φ(λ_m)^{p_m}`. -/
theorem isGroupedLyndonFactorization_lyndonMorphism {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {w : List α} {gs : List (List α × ℕ)} (hw : IsBinary a b w)
    (hGF : IsGroupedLyndonFactorization w gs) :
    IsGroupedLyndonFactorization (lyndonMorphism a b w)
      (gs.map fun p ↦ (lyndonMorphism a b p.1, p.2)) := by
  have hmem_bin : ∀ p ∈ gs, IsBinary a b p.1 := fun p hp ↦ by
    refine ⟨fun c hc ↦ hw.mem c ?_⟩
    rw [← hGF.flatten_eq, List.mem_flatten]
    refine ⟨wordPow p.1 p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    have hp_pos : 1 ≤ p.2 := (hGF.mem_spec p hp).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.2 ≠ 0)
    rw [hm, wordPow_succ]; exact List.mem_append_left _ hc
  refine ⟨?_, ?_, ?_⟩
  · rw [← hGF.flatten_eq]
    clear hGF hw hmem_bin
    induction gs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.flatten_cons, lyndonMorphism_append,
        lyndonMorphism_wordPow, ih]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨isLyndon_lyndonMorphism hab (hmem_bin p hp) (hGF.mem_spec p hp).1,
      (hGF.mem_spec p hp).2⟩
  · have hch := hGF.chain_gt
    clear hGF hw
    induction gs with
    | nil => simp
    | cons p ps ih =>
      cases ps with
      | nil => simp
      | cons q qs =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.map_cons, List.isChain_cons_cons]
        exact ⟨lyndonMorphism_lt_of_lt hab (hmem_bin q (by simp)) (hmem_bin p (by simp)) hch.1,
          ih (fun x hx ↦ hmem_bin x (List.mem_cons_of_mem p hx)) hch.2⟩

/-! ## Lemma 4: Lyndon Factorization of Even Fibonacci Words `F_{2k}` -/

private theorem fibMorphism_two_cons {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (c : α) (hc : c = a ∨ c = b) (w : List α) :
    (fibMorphism a b)^[2] (c :: w) =
      (if c = a then [a, b, a] else [a, b]) ++ (fibMorphism a b)^[2] w := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rcases hc with rfl | rfl
  · simp [fibMorphism_cons, hab.symm]
  · simp [fibMorphism_cons, hab.symm]

/-- Conjugation identity `[a, b] ++ φ(w) = σ²(w) ++ [a, b]` on binary words `{a, b}`. -/
theorem lyndonMorphism_conj_fibMorphism {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {w : List α}, IsBinary a b w →
      [a, b] ++ lyndonMorphism a b w = (fibMorphism a b)^[2] w ++ [a, b]
  | [], _ => by simp
  | c :: ws, hw => by
    have hc := hw.mem c (List.mem_cons_self ..)
    have hws : IsBinary a b ws := ⟨fun x hx ↦ hw.mem x (List.mem_cons_of_mem c hx)⟩
    rw [lyndonMorphism_cons, fibMorphism_two_cons hab c hc ws, ← List.append_assoc,
      List.append_assoc ((if c = a then [a, b, a] else [a, b])),
      ← lyndonMorphism_conj_fibMorphism hab hws, ← List.append_assoc]
    rcases hc with rfl | rfl <;> simp [hab.symm]

/-- `F'_{2k+2} = ab · φ(F'_{2k})` for every `k ≥ 1`. -/
theorem dropLast1_fibWord_even_step {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 1 ≤ k) :
    dropLast1 (fibWord a b (2 * k + 2)) =
      [a, b] ++ lyndonMorphism a b (dropLast1 (fibWord a b (2 * k))) := by
  have hF_end : fibWord a b (2 * k) = dropLast1 (fibWord a b (2 * k)) ++ [a] := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [dropLast1_eq_take]
    · have hlen2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
      have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
      have hev : Even (2 * k) := ⟨k, by omega⟩
      have hd1 : (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 1) = [a] := by
        rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega, ← List.drop_drop, h2]
        simp [hev]
      rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
  have hbin : IsBinary a b (dropLast1 (fibWord a b (2 * k))) :=
    ⟨fun c hc ↦ (isBinary_fibWord a b (2 * k)).mem c
      (by rw [hF_end]; exact List.mem_append_left _ hc)⟩
  have hσ2 : fibWord a b (2 * k + 2) =
      (fibMorphism a b)^[2] (dropLast1 (fibWord a b (2 * k))) ++ [a, b, a] := by
    have h1 := fibMorphism_iterate_fibWord hab 2 (k := 2 * k) (by omega)
    conv_lhs => rw [← h1, hF_end]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fibMorphism_append,
      fibMorphism_cons, fibMorphism_nil, ↓reduceIte, List.append_nil, hab.symm, List.cons_append,
      List.nil_append]
  have hsplit : fibWord a b (2 * k + 2) =
      ([a, b] ++ lyndonMorphism a b (dropLast1 (fibWord a b (2 * k)))) ++ [a] := by
    rw [lyndonMorphism_conj_fibMorphism hab hbin, List.append_assoc, hσ2]; rfl
  rw [dropLast1_eq_take, hsplit, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, List.take_left]

/-- The list `[ℓ_1, ..., ℓ_m]` of the first `m` Fibonacci Lyndon factors. -/
def lyndonFibPrefix {α : Type*} [DecidableEq α] (a b : α) : ℕ → List (List α)
  | 0 => []
  | m + 1 => lyndonFibPrefix a b m ++ [lyndonFib a b (m + 1)]

theorem lyndonFibPrefix_succ_eq_cons_map {α : Type*} [DecidableEq α] (a b : α) :
    ∀ m, lyndonFibPrefix a b (m + 1) = [a, b] :: (lyndonFibPrefix a b m).map (lyndonMorphism a b)
  | 0 => by simp [lyndonFibPrefix]
  | m + 1 => by
    conv_lhs => rw [lyndonFibPrefix, lyndonFibPrefix_succ_eq_cons_map a b m]
    rw [List.cons_append, lyndonFib_add_two, lyndonFibPrefix, List.map_append, List.map_singleton]

/-- For every `k ≥ 1`, `F'_{2k} = ℓ_1 · ℓ_2 ··· ℓ_{k-1}`. -/
theorem dropLast1_fibWord_even_eq_flatten {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ k, 1 ≤ k → dropLast1 (fibWord a b (2 * k)) = (lyndonFibPrefix a b (k - 1)).flatten
  | 0, hk => by omega
  | 1, _ => by simp [dropLast1_eq_take, lyndonFibPrefix]
  | k + 2, _ => by
    have ih := dropLast1_fibWord_even_eq_flatten hab (k + 1) (by omega)
    rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, dropLast1_fibWord_even_step hab (by omega),
      ih, show k + 2 - 1 = k + 1 by omega, lyndonFibPrefix_succ_eq_cons_map, List.flatten_cons,
      show k + 1 - 1 = k by omega]
    congr 1
    clear ih
    induction (lyndonFibPrefix a b k) with
    | nil => simp
    | cons u us ihu => simp [lyndonMorphism_append, ihu]

/-- **Lemma 4 (`lem:infinite_LF`, `main.tex:348`)** (length): `|ℓ_m| = f_{2m+1}` for all `m ≥ 1`. -/
theorem length_lyndonFib {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {m : ℕ}
    (hm : 1 ≤ m) : (lyndonFib a b m).length = Nat.fib (2 * m + 1) := by
  have h1 := congrArg List.length (dropLast1_fibWord_even_eq_flatten hab (m + 1) (by omega))
  have h2 := congrArg List.length (dropLast1_fibWord_even_eq_flatten hab m (by omega))
  simp only [length_dropLast1, length_fibWord, show m + 1 - 1 = m by omega] at h1 h2
  rw [show m = (m - 1) + 1 by omega, lyndonFibPrefix, List.flatten_append, List.flatten_singleton,
    List.length_append, show m - 1 + 1 = m by omega] at h1
  have hfib : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.fib_add_two]
  have hpos : 1 ≤ Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
  omega

theorem isBinary_lyndonFib {α : Type*} [DecidableEq α] (a b : α) :
    ∀ m, IsBinary a b (lyndonFib a b m)
  | 0 => ⟨fun _ hc ↦ by simp at hc⟩
  | 1 => ⟨fun c hc ↦ by
      simp only [lyndonFib_one, List.mem_cons, List.not_mem_nil, or_false] at hc; exact hc⟩
  | m + 2 => by
    rw [lyndonFib_add_two]; exact isBinary_lyndonMorphism (isBinary_lyndonFib a b (m + 1))

theorem isLyndon_lyndonFib {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ m, 1 ≤ m → IsLyndon (lyndonFib a b m)
  | 0, hm => by omega
  | 1, _ => by rw [lyndonFib_one]; exact isLyndon_pair hab
  | m + 2, _ => by
    rw [lyndonFib_add_two]
    exact isLyndon_lyndonMorphism hab (isBinary_lyndonFib a b (m + 1))
      (isLyndon_lyndonFib hab (m + 1) (by omega))

theorem lyndonFib_lt_prev {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ m, 1 ≤ m → lyndonFib a b (m + 1) < lyndonFib a b m
  | 0, hm => by omega
  | 1, _ => by
    rw [lyndonFib_add_two, lyndonFib_one, lyndonMorphism_cons, lyndonMorphism_cons,
      lyndonMorphism_nil]
    simp only [↓reduceIte, ne_of_gt hab, List.cons_append, List.nil_append, List.append_nil]
    exact List.Lex.cons (List.Lex.rel hab)
  | m + 2, _ => by
    conv_lhs => rw [lyndonFib_add_two a b (m + 1)]
    conv_rhs => rw [lyndonFib_add_two a b m]
    exact lyndonMorphism_lt_of_lt hab (isBinary_lyndonFib a b (m + 2))
      (isBinary_lyndonFib a b (m + 1)) (lyndonFib_lt_prev hab (m + 1) (by omega))

/-- Every `ℓ_m` (`m ≥ 1`) starts with `a`. -/
theorem lyndonFib_head_a {α : Type*} [DecidableEq α] (a b : α) :
    ∀ m, 1 ≤ m → [a] <+: lyndonFib a b m
  | 0, hm => by omega
  | 1, _ => ⟨[b], by simp [lyndonFib_one]⟩
  | m + 2, _ => by
    obtain ⟨t, ht⟩ := lyndonFib_head_a a b (m + 1) (by omega)
    rw [lyndonFib_add_two, ← ht, List.singleton_append, lyndonMorphism_cons]
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    exact ⟨a :: b :: lyndonMorphism a b t, rfl⟩

/-- **Lemma 4 (`lem:infinite_LF`, `main.tex:348`)** (factorization of `F_{2k}`):
`LF(F_{2k}) = ℓ_1, ..., ℓ_{k-1}, a` for every `k ≥ 1` and `a < b`. -/
theorem isLyndonFactorization_fibWord_even {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 1 ≤ k) :
    IsLyndonFactorization (fibWord a b (2 * k)) (lyndonFibPrefix a b (k - 1) ++ [[a]]) := by
  have hF_end : fibWord a b (2 * k) = dropLast1 (fibWord a b (2 * k)) ++ [a] := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [dropLast1_eq_take]
    · have hlen2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
      have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
      have hev : Even (2 * k) := ⟨k, by omega⟩
      have hd1 : (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 1) = [a] := by
        rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega, ← List.drop_drop, h2]
        simp [hev]
      rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
  have hmem_pref : ∀ m u, u ∈ lyndonFibPrefix a b m →
      ∃ j, 1 ≤ j ∧ j ≤ m ∧ u = lyndonFib a b j := by
    intro m
    induction m with
    | zero => intro u hu; simp [lyndonFibPrefix] at hu
    | succ m ih =>
      intro u hu
      rw [lyndonFibPrefix, List.mem_append, List.mem_singleton] at hu
      rcases hu with h1 | rfl
      · obtain ⟨j, hj1, hjm, rfl⟩ := ih u h1; exact ⟨j, hj1, by omega, rfl⟩
      · exact ⟨m + 1, by omega, le_rfl, rfl⟩
  have hchain_pref : ∀ m, (lyndonFibPrefix a b m ++ [[a]]).IsChain (fun u v ↦ v ≤ u) := by
    intro m
    induction m with
    | zero => simp [lyndonFibPrefix]
    | succ m ih =>
      cases m with
      | zero =>
        simp only [lyndonFibPrefix, List.nil_append, List.cons_append, Nat.zero_add,
          lyndonFib_one, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact le_of_lt (List.Lex.cons List.Lex.nil)
      | succ m' =>
        rw [lyndonFibPrefix, List.append_assoc, List.isChain_append]
        have hch1 : (lyndonFibPrefix a b (m' + 1)).IsChain (fun u v ↦ v ≤ u) :=
          (List.isChain_append.mp ih).1
        have hch2 : ([lyndonFib a b (m' + 2), [a]]).IsChain (fun u v ↦ v ≤ u) := by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          obtain ⟨t, ht⟩ := lyndonFib_head_a a b (m' + 2) (by omega)
          have hlen := length_lyndonFib (ne_of_lt hab) (m := m' + 2) (by omega)
          have h2 : 2 ≤ Nat.fib (2 * (m' + 2) + 1) := by
            have := Nat.fib_mono (show 3 ≤ 2 * (m' + 2) + 1 by omega)
            have : Nat.fib 3 = 2 := by decide
            omega
          exact le_of_lt (lt_of_proper_prefix' ⟨t, ht⟩ (by simp [hlen]; omega))
        refine ⟨hch1, hch2, fun x hx y hy ↦ ?_⟩
        rw [lyndonFibPrefix, List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_singleton, Option.mem_some_iff] at hx
        simp only [List.singleton_append, List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy]
        exact le_of_lt (lyndonFib_lt_prev hab (m' + 1) (by omega))
  refine ⟨?_, ?_, hchain_pref (k - 1)⟩
  · rw [List.flatten_append, List.flatten_singleton,
      ← dropLast1_fibWord_even_eq_flatten (ne_of_lt hab) k hk, ← hF_end]
  · intro u hu
    rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with h1 | rfl
    · obtain ⟨j, hj1, _, rfl⟩ := hmem_pref (k - 1) u h1
      exact isLyndon_lyndonFib hab j hj1
    · exact isLyndon_singleton a

/-! ## Lemmas 6, 7, and 8: Shrinked Factors, `LF(F''_{2k})`, and Significant Suffixes -/

/-- Iterated Melançon image `φ^j(a)`. -/
def phiPowA {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) : List α :=
  (lyndonMorphism a b)^[j] [a]

/-- Descending list `[φ^j(a), φ^{j-1}(a), ..., φ^0(a)]`. -/
def phiPowADesc {α : Type*} [DecidableEq α] (a b : α) : ℕ → List (List α)
  | 0 => [[a]]
  | j + 1 => phiPowA a b (j + 1) :: phiPowADesc a b j

/-- The `j`-th significant suffix `φ^j(a) ··· φ^0(a)` of `F''_{2k}`. -/
def sigSuf {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) : List α :=
  (phiPowADesc a b j).flatten

theorem phiPowA_zero {α : Type*} [DecidableEq α] (a b : α) : phiPowA a b 0 = [a] := by
  simp [phiPowA]

theorem phiPowA_succ {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) :
    phiPowA a b (j + 1) = lyndonMorphism a b (phiPowA a b j) := by
  simp [phiPowA, Function.iterate_succ_apply']

theorem phiPowA_succ_inner {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) :
    phiPowA a b (j + 1) = (lyndonMorphism a b)^[j] [a, a, b] := by
  simp only [phiPowA, Function.iterate_succ_apply, lyndonMorphism_cons, lyndonMorphism_nil,
    ↓reduceIte, List.append_nil]

theorem phiPowADesc_zero {α : Type*} [DecidableEq α] (a b : α) :
    phiPowADesc a b 0 = [[a]] := by
  simp [phiPowADesc]

theorem phiPowADesc_succ {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) :
    phiPowADesc a b (j + 1) = phiPowA a b (j + 1) :: phiPowADesc a b j := by
  simp [phiPowADesc]

theorem sigSuf_eq_flatten {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) :
    sigSuf a b j = (phiPowADesc a b j).flatten := by
  simp [sigSuf]

theorem isBinary_phiPowA {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) :
    IsBinary a b (phiPowA a b j) :=
  isBinary_lyndonMorphism_iterate ⟨fun _ hc ↦ Or.inl (List.mem_singleton.mp hc)⟩ j

theorem isLyndon_phiPowA {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ j, IsLyndon (phiPowA a b j)
  | 0 => isLyndon_singleton a
  | j + 1 => by
    rw [phiPowA_succ]
    exact isLyndon_lyndonMorphism hab (isBinary_phiPowA a b j) (isLyndon_phiPowA hab j)

theorem phiPowA_prefix_succ {α : Type*} [DecidableEq α] (a b : α) :
    ∀ j, phiPowA a b j <+: phiPowA a b (j + 1)
  | 0 => ⟨[a, b], by simp [phiPowA_succ, phiPowA_zero, lyndonMorphism_cons]⟩
  | j + 1 => by
    obtain ⟨t, ht⟩ := phiPowA_prefix_succ a b j
    rw [phiPowA_succ, phiPowA_succ, ← ht, lyndonMorphism_append]
    exact List.prefix_append _ _

theorem phiPowA_prefix_le {α : Type*} [DecidableEq α] (a b : α) {i j : ℕ} (hij : i ≤ j) :
    phiPowA a b i <+: phiPowA a b j := by
  induction hij with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (phiPowA_prefix_succ a b _)

theorem phiPowA_lt_succ {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ j, phiPowA a b j < phiPowA a b (j + 1)
  | 0 => by
    rw [phiPowA_zero, phiPowA_succ, phiPowA_zero, lyndonMorphism_cons, lyndonMorphism_nil]
    simp only [↓reduceIte, List.append_nil]
    exact List.Lex.cons List.Lex.nil
  | j + 1 => by
    rw [phiPowA_succ, phiPowA_succ]
    exact lyndonMorphism_lt_of_lt hab (isBinary_phiPowA a b j) (isBinary_phiPowA a b (j + 1))
      (phiPowA_lt_succ hab j)

/-- For every `m ≥ 1`, `φ^m(a) < ℓ_m` and `φ^m(a)` is NOT a prefix of `ℓ_m`. -/
theorem phiPowA_lt_lyndonFib_not_prefix {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ m, 1 ≤ m → phiPowA a b m < lyndonFib a b m ∧ ¬(phiPowA a b m <+: lyndonFib a b m)
  | 0, hm => by omega
  | 1, _ => by
    rw [phiPowA_succ, phiPowA_zero, lyndonFib_one, lyndonMorphism_cons, lyndonMorphism_nil]
    simp only [↓reduceIte, List.append_nil]
    refine ⟨List.Lex.cons (List.Lex.rel hab), fun ⟨t, ht⟩ ↦ ?_⟩
    exact ne_of_lt hab (List.cons.inj (List.cons.inj ht).2).1
  | m + 2, _ => by
    have ⟨hlt, hnp⟩ := phiPowA_lt_lyndonFib_not_prefix hab (m + 1) (by omega)
    rw [phiPowA_succ, lyndonFib_add_two]
    exact ⟨lyndonMorphism_lt_of_lt hab (isBinary_phiPowA a b (m + 1))
        (isBinary_lyndonFib a b (m + 1)) hlt,
      lyndonMorphism_not_prefix_of_lt hab (isBinary_phiPowA a b (m + 1))
        (isBinary_lyndonFib a b (m + 1)) hlt hnp⟩

/-- Every Fibonacci Lyndon factor `ℓ_i` (`i ≥ 1`) ends with `b`. -/
theorem lyndonFib_eq_dropLast1_append_b {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ i, 1 ≤ i → lyndonFib a b i = dropLast1 (lyndonFib a b i) ++ [b]
  | 0, hi => by omega
  | 1, _ => by simp [dropLast1_eq_take]
  | i + 2, _ => by
    have ih := lyndonFib_eq_dropLast1_append_b hab (i + 1) (by omega)
    have hsplit : lyndonFib a b (i + 2) =
        (lyndonMorphism a b (dropLast1 (lyndonFib a b (i + 1))) ++ [a]) ++ [b] := by
      conv_lhs => rw [lyndonFib_add_two, ih, lyndonMorphism_append]
      simp [lyndonMorphism_cons, lyndonMorphism_nil, hab.symm]
    rw [dropLast1_eq_take, hsplit, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.take_left]

theorem dropLast1_lyndonFib_step {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {i : ℕ} (hi : 1 ≤ i) :
    dropLast1 (lyndonFib a b (i + 1)) =
      lyndonMorphism a b (dropLast1 (lyndonFib a b i)) ++ [a] := by
  have h1 := lyndonFib_eq_dropLast1_append_b hab i hi
  have hsplit : lyndonFib a b (i + 1) =
      (lyndonMorphism a b (dropLast1 (lyndonFib a b i)) ++ [a]) ++ [b] := by
    have hstep : lyndonFib a b (i + 1) = lyndonMorphism a b (lyndonFib a b i) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact lyndonFib_add_two a b j
    conv_lhs => rw [hstep, h1, lyndonMorphism_append, lyndonMorphism_cons, lyndonMorphism_nil]
    simp [hab.symm]
  rw [dropLast1_eq_take, hsplit, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, List.take_left]

theorem phiPowADesc_succ_eq_map_append {α : Type*} [DecidableEq α] (a b : α) :
    ∀ j, phiPowADesc a b (j + 1) = (phiPowADesc a b j).map (lyndonMorphism a b) ++ [[a]]
  | 0 => by simp [phiPowADesc_zero, phiPowADesc_succ, phiPowA_succ, phiPowA_zero]
  | j + 1 => by
    conv_lhs => rw [phiPowADesc_succ, phiPowADesc_succ_eq_map_append a b j]
    simp [phiPowADesc_succ, phiPowA_succ]

/-- For every `i ≥ 1`, `ℓ'_i = φ^{i-1}(a) ··· φ^0(a) = sigSuf (i - 1)`. -/
theorem dropLast1_lyndonFib_eq_sigSuf {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ i, 1 ≤ i → dropLast1 (lyndonFib a b i) = sigSuf a b (i - 1)
  | 0, hi => by omega
  | 1, _ => by simp [dropLast1_eq_take, sigSuf_eq_flatten, phiPowADesc_zero]
  | i + 2, _ => by
    have ih := dropLast1_lyndonFib_eq_sigSuf hab (i + 1) (by omega)
    rw [dropLast1_lyndonFib_step hab (by omega), ih, sigSuf_eq_flatten, sigSuf_eq_flatten,
      show i + 2 - 1 = (i + 1 - 1) + 1 by omega, phiPowADesc_succ_eq_map_append,
      List.flatten_append, List.flatten_singleton]
    congr 1
    clear ih
    induction (phiPowADesc a b (i + 1 - 1)) with
    | nil => simp
    | cons u us ihu => simp [lyndonMorphism_append, ihu]

/-- `|sigSuf i| = f_{2i+3} - 1` for every `i : ℕ`. -/
theorem length_sigSuf {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (i : ℕ) :
    (sigSuf a b i).length = Nat.fib (2 * i + 3) - 1 := by
  have h := congrArg List.length (dropLast1_lyndonFib_eq_sigSuf hab (i + 1) (by omega))
  rw [length_dropLast1, length_lyndonFib hab (by omega), show i + 1 - 1 = i by omega,
    show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at h
  exact h.symm

/-- **Lemma 6 (`lem:LF_shrinked-factor`, `main.tex:377`)**: For every `i ≥ 1` and `a < b`,
`LF(ℓ'_i) = φ^{i-1}(a), ..., φ^0(a)`. -/
theorem isLyndonFactorization_dropLast1_lyndonFib {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {i : ℕ} (hi : 1 ≤ i) :
    IsLyndonFactorization (dropLast1 (lyndonFib a b i)) (phiPowADesc a b (i - 1)) := by
  have hmem : ∀ j u, u ∈ phiPowADesc a b j → ∃ t ≤ j, u = phiPowA a b t := by
    intro j
    induction j with
    | zero =>
      intro u hu
      simp only [phiPowADesc_zero, List.mem_singleton] at hu
      exact ⟨0, le_rfl, hu⟩
    | succ j ih =>
      intro u hu
      simp only [phiPowADesc_succ, List.mem_cons] at hu
      rcases hu with rfl | h1
      · exact ⟨j + 1, le_rfl, rfl⟩
      · obtain ⟨t, htj, rfl⟩ := ih u h1; exact ⟨t, by omega, rfl⟩
  have hchain : ∀ j, (phiPowADesc a b j).IsChain (fun u v ↦ v ≤ u) := by
    intro j
    induction j with
    | zero => simp [phiPowADesc_zero]
    | succ j ih =>
      cases j with
      | zero =>
        simp only [phiPowADesc_succ, phiPowADesc_zero, List.isChain_cons_cons,
          List.isChain_singleton, and_true]
        exact le_of_lt (phiPowA_lt_succ hab 0)
      | succ j' =>
        simp only [phiPowADesc_succ, List.isChain_cons_cons] at ih ⊢
        exact ⟨le_of_lt (phiPowA_lt_succ hab (j' + 1)), ih⟩
  refine ⟨(dropLast1_lyndonFib_eq_sigSuf (ne_of_lt hab) i hi).symm, ?_, hchain (i - 1)⟩
  intro u hu
  obtain ⟨t, _, rfl⟩ := hmem (i - 1) u hu
  exact isLyndon_phiPowA hab t

/-- `F''_{2k} = (ℓ_1, ..., ℓ_{k-2}, φ^{k-2}(a), ..., φ^0(a)).flatten` for every `k ≥ 2`. -/
theorem dropLast2_fibWord_even_eq_flatten {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    dropLast2 (fibWord a b (2 * k)) =
      (lyndonFibPrefix a b (k - 2) ++ phiPowADesc a b (k - 2)).flatten := by
  have h1 := dropLast1_fibWord_even_eq_flatten hab k (by omega)
  have hdrop2 : dropLast2 (fibWord a b (2 * k)) = dropLast1 (dropLast1 (fibWord a b (2 * k))) := by
    simp only [dropLast2_eq_take, dropLast1_eq_take, List.length_take, List.take_take]
    congr 1; omega
  rw [hdrop2, h1, show k - 1 = (k - 2) + 1 by omega, lyndonFibPrefix, List.flatten_append,
    List.flatten_singleton, show k - 2 + 1 = k - 1 by omega,
    lyndonFib_eq_dropLast1_append_b hab (k - 1) (by omega), ← List.append_assoc,
    dropLast1_eq_take, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.take_left, dropLast1_lyndonFib_eq_sigSuf hab (k - 1) (by omega),
    show k - 1 - 1 = k - 2 by omega, List.flatten_append, sigSuf_eq_flatten]

/-- **Lemma 7 (`lem:LF_shrinked-Fib`, `main.tex:395`)**: For every `k ≥ 2` and `a < b`,
`LF(F''_{2k}) = ℓ_1, ..., ℓ_{k-2}, φ^{k-2}(a), ..., φ^0(a)`. -/
theorem isLyndonFactorization_dropLast2_fibWord_even {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k : ℕ} (hk : 2 ≤ k) :
    IsLyndonFactorization (dropLast2 (fibWord a b (2 * k)))
      (lyndonFibPrefix a b (k - 2) ++ phiPowADesc a b (k - 2)) := by
  have hLF_full := isLyndonFactorization_fibWord_even hab (k := k - 1) (by omega)
  have hLF_tail := isLyndonFactorization_dropLast1_lyndonFib hab (i := k - 1) (by omega)
  rw [show k - 1 - 1 = k - 2 by omega] at hLF_full hLF_tail
  refine ⟨(dropLast2_fibWord_even_eq_flatten (ne_of_lt hab) hk).symm, ?_, ?_⟩
  · intro u hu
    rw [List.mem_append] at hu
    rcases hu with h1 | h2
    · exact hLF_full.mem_isLyndon u (List.mem_append_left _ h1)
    · exact hLF_tail.mem_isLyndon u h2
  · rw [List.isChain_append]
    refine ⟨(List.isChain_append.mp hLF_full.chain_ge).1, hLF_tail.chain_ge, fun x hx y hy ↦ ?_⟩
    cases hk2 : k - 2 with
    | zero => rw [hk2] at hx; simp [lyndonFibPrefix] at hx
    | succ m =>
      rw [hk2, lyndonFibPrefix, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton, Option.mem_some_iff] at hx
      rw [hk2, phiPowADesc_succ, List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy]
      exact le_of_lt (phiPowA_lt_lyndonFib_not_prefix hab (m + 1) (by omega)).1

/-- **Lemma 8 (`lem:significant-suffix`, `main.tex:424`)**: For every `i ≥ 1`,
`φ^{i-1}(a) ··· φ^0(a)` (`sigSuf (i - 1)`) is a prefix of `φ^i(a)`. -/
theorem sigSuf_prefix_phiPowA {α : Type*} [DecidableEq α] (a b : α) :
    ∀ i, 1 ≤ i → sigSuf a b (i - 1) <+: phiPowA a b i
  | 0, hi => by omega
  | 1, _ => by
    simp only [Nat.sub_self, sigSuf_eq_flatten, phiPowADesc_zero, List.flatten_singleton,
      phiPowA_succ, phiPowA_zero, lyndonMorphism_cons, lyndonMorphism_nil, ↓reduceIte,
      List.append_nil]
    exact ⟨[a, b], rfl⟩
  | i + 2, _ => by
    have ih := sigSuf_prefix_phiPowA a b (i + 1) (by omega)
    rw [show i + 1 - 1 = i by omega] at ih
    obtain ⟨x, hx⟩ := ih
    have hstep : phiPowA a b (i + 2) =
        phiPowA a b (i + 1) ++ phiPowA a b (i + 1) ++ (lyndonMorphism a b)^[i + 1] [b] := by
      rw [phiPowA_succ_inner, show ([a, a, b] : List α) = ([a] ++ [a]) ++ [b] by rfl,
        lyndonMorphism_iterate_append, lyndonMorphism_iterate_append, phiPowA]
    rw [show i + 2 - 1 = i + 1 by omega, sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons,
      ← sigSuf_eq_flatten, hstep, ← hx]
    exact ⟨x ++ (lyndonMorphism a b)^[i + 1] [b], by simp [List.append_assoc]⟩

theorem sigSuf_prefix_succ {α : Type*} [DecidableEq α] (a b : α) (j : ℕ) :
    sigSuf a b j <+: sigSuf a b (j + 1) := by
  have h1 := sigSuf_prefix_phiPowA a b (j + 1) (by omega)
  rw [show j + 1 - 1 = j by omega] at h1
  conv_rhs => rw [sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons]
  exact h1.trans (List.prefix_append _ _)

theorem sigSuf_lt_succ {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) (j : ℕ) :
    sigSuf a b j < sigSuf a b (j + 1) := by
  apply lt_of_proper_prefix' (sigSuf_prefix_succ a b j)
  rw [length_sigSuf (ne_of_lt hab), length_sigSuf (ne_of_lt hab)]
  have h2 : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
  have hlt : Nat.fib (2 * j + 3) < Nat.fib (2 * (j + 1) + 3) := by
    have hstep : Nat.fib (2 * (j + 1) + 3) =
        Nat.fib (2 * j + 3) + Nat.fib (2 * j + 4) := by
      rw [show 2 * (j + 1) + 3 = (2 * j + 3) + 2 by omega, Nat.fib_add_two]
    have hpos : 0 < Nat.fib (2 * j + 4) := Nat.fib_pos.mpr (by omega)
    omega
  omega

/-- Strict monotonicity of the significant suffixes `sigSuf j` in `j`. -/
theorem sigSuf_lt_of_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : sigSuf a b j₁ < sigSuf a b j₂ := by
  induction hlt with
  | refl => exact sigSuf_lt_succ hab j₁
  | step _ ih => exact lt_trans ih (sigSuf_lt_succ hab _)

private theorem length_lyndonFibPrefix {α : Type*} [DecidableEq α] (a b : α) (m : ℕ) :
    (lyndonFibPrefix a b m).length = m := by
  induction m with | zero => simp [lyndonFibPrefix] | succ t ih => simp [lyndonFibPrefix, ih]

private theorem length_phiPowADesc {α : Type*} [DecidableEq α] (a b : α) (t : ℕ) :
    (phiPowADesc a b t).length = t + 1 := by
  induction t with | zero => simp [phiPowADesc_zero] | succ m ih => simp [phiPowADesc_succ, ih]

private theorem getElem_phiPowADesc {α : Type*} [DecidableEq α] (a b : α) :
    ∀ t r (hr : r ≤ t),
      (phiPowADesc a b t)[r]'(by rw [length_phiPowADesc]; omega) = phiPowA a b (t - r)
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp [phiPowADesc_zero, phiPowA_zero]
  | t + 1, 0, _ => by simp [phiPowADesc_succ]
  | t + 1, r' + 1, hr => by
    simp only [phiPowADesc_succ, List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
    exact getElem_phiPowADesc a b t r' (by omega)

private theorem drop_phiPowADesc {α : Type*} [DecidableEq α] (a b : α) :
    ∀ t r, r ≤ t → (phiPowADesc a b t).drop r = phiPowADesc a b (t - r)
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | t + 1, 0, _ => by simp
  | t + 1, r' + 1, hr => by
    simp only [phiPowADesc_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
    exact drop_phiPowADesc a b t r' (by omega)

/-- For `k ≥ 2`, `k + 1 ≤ f_{2k}`. -/
theorem fib_two_mul_ge_add_one : ∀ k, 2 ≤ k → k + 1 ≤ Nat.fib (2 * k)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := fib_two_mul_ge_add_one (k + 2) (by omega)
    have hstep : Nat.fib (2 * (k + 3)) = Nat.fib (2 * (k + 2)) + Nat.fib (2 * (k + 2) + 1) := by
      rw [show 2 * (k + 3) = 2 * (k + 2) + 2 by omega, Nat.fib_add_two]
    have hpos : 1 ≤ Nat.fib (2 * (k + 2) + 1) := Nat.fib_pos.mpr (by omega)
    omega

/-- Every `sigSuf a b j` (`j ≤ k - 2`) is a significant suffix of `F''_{2k}`. -/
theorem isSignificantSuffix_sigSuf {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k j : ℕ} (hk : 2 ≤ k) (hj : j ≤ k - 2) :
    IsSignificantSuffix (dropLast2 (fibWord a b (2 * k))) (sigSuf a b j) := by
  let fs := lyndonFibPrefix a b (k - 2) ++ phiPowADesc a b (k - 2)
  let gs := fs.map (fun u ↦ (u, 1))
  have hLF := isLyndonFactorization_dropLast2_fibWord_even hab hk
  have hlen_pref := length_lyndonFibPrefix a b (k - 2)
  have hfs_strict : fs.IsChain (fun u v ↦ v < u) := by
    have hch_p : ∀ m, (lyndonFibPrefix a b m).IsChain (fun u v ↦ v < u) := by
      intro m
      induction m with
      | zero => simp [lyndonFibPrefix]
      | succ m ih =>
        cases m with
        | zero => simp [lyndonFibPrefix]
        | succ m' =>
          rw [lyndonFibPrefix, List.isChain_append]
          refine ⟨ih, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
          rw [lyndonFibPrefix, List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_singleton, Option.mem_some_iff] at hx
          simp only [List.head?_cons, Option.mem_some_iff] at hy
          rw [← hx, ← hy]; exact lyndonFib_lt_prev hab (m' + 1) (by omega)
    have hch_d : ∀ t, (phiPowADesc a b t).IsChain (fun u v ↦ v < u) := by
      intro t
      induction t with
      | zero => simp [phiPowADesc_zero]
      | succ t ih =>
        cases t with
        | zero =>
          simp only [phiPowADesc_succ, phiPowADesc_zero, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact phiPowA_lt_succ hab 0
        | succ t' =>
          simp only [phiPowADesc_succ, List.isChain_cons_cons] at ih ⊢
          exact ⟨phiPowA_lt_succ hab (t' + 1), ih⟩
    rw [List.isChain_append]
    refine ⟨hch_p (k - 2), hch_d (k - 2), fun x hx y hy ↦ ?_⟩
    cases hk2 : k - 2 with
    | zero => rw [hk2] at hx; simp [lyndonFibPrefix] at hx
    | succ m =>
      rw [hk2, lyndonFibPrefix, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton, Option.mem_some_iff] at hx
      rw [hk2, phiPowADesc_succ, List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy]
      exact (phiPowA_lt_lyndonFib_not_prefix hab (m + 1) (by omega)).1
  have hmap_gs : gs.map (fun p ↦ wordPow p.1 p.2) = fs := by
    simp only [gs, List.map_map, Function.comp_def, wordPow_one, List.map_id']
  have hGF : IsGroupedLyndonFactorization (dropLast2 (fibWord a b (2 * k))) gs := by
    refine ⟨by rw [hmap_gs]; exact hLF.flatten_eq, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      exact ⟨hLF.mem_isLyndon u hu, le_rfl⟩
    · have hchain_map : ∀ l : List (List α), l.IsChain (fun u v ↦ v < u) →
          (l.map fun u ↦ (u, 1)).IsChain (fun p q ↦ q.1 < p.1) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons u us ih =>
          cases us with
          | nil => intro _; simp
          | cons v vs =>
            intro hch
            rw [List.isChain_cons_cons] at hch
            simp only [List.map_cons, List.isChain_cons_cons]
            exact ⟨hch.1, ih hch.2⟩
      exact hchain_map fs hfs_strict
  rw [isSignificantSuffix_iff]
  refine ⟨gs, hGF, (k - 2) + (k - 2 - j), ?_, ?_, ?_⟩
  · simp [gs, fs, hlen_pref, length_phiPowADesc]; omega
  · have hdrop_gs : (gs.drop ((k - 2) + (k - 2 - j))).map (fun p ↦ wordPow p.1 p.2) =
        phiPowADesc a b j := by
      have : (gs.drop ((k - 2) + (k - 2 - j))).map (fun p ↦ wordPow p.1 p.2) =
          fs.drop ((k - 2) + (k - 2 - j)) := by
        rw [List.map_drop, hmap_gs]
      have hnil : (lyndonFibPrefix a b (k - 2)).drop ((k - 2) + (k - 2 - j)) = [] :=
        List.drop_eq_nil_of_le (by rw [hlen_pref]; omega)
      rw [this, show fs = lyndonFibPrefix a b (k - 2) ++ phiPowADesc a b (k - 2) from rfl,
        List.drop_append, hnil, List.nil_append, hlen_pref, Nat.add_sub_cancel_left,
        drop_phiPowADesc a b (k - 2) (k - 2 - j) (by omega), show k - 2 - (k - 2 - j) = j by omega]
    rw [hdrop_gs, sigSuf_eq_flatten]
  · intro r hr hrl
    have hr_le : r < (k - 2) + (k - 2) := by
      simp [gs, fs, hlen_pref, length_phiPowADesc] at hrl; omega
    have hr_sub : r - (k - 2) + 1 ≤ k - 2 := by omega
    have hdrop_r1 : (gs.drop (r + 1)).map (fun p ↦ wordPow p.1 p.2) =
        phiPowADesc a b (k - 2 - (r - (k - 2) + 1)) := by
      have : (gs.drop (r + 1)).map (fun p ↦ wordPow p.1 p.2) = fs.drop (r + 1) := by
        rw [List.map_drop, hmap_gs]
      rw [this, show fs = lyndonFibPrefix a b (k - 2) ++ phiPowADesc a b (k - 2) from rfl,
        List.drop_append]
      have hnil : (lyndonFibPrefix a b (k - 2)).drop (r + 1) = [] :=
        List.drop_eq_nil_of_le (by rw [hlen_pref]; omega)
      rw [hnil, List.nil_append, hlen_pref, show r + 1 - (k - 2) = r - (k - 2) + 1 by omega,
        drop_phiPowADesc a b (k - 2) (r - (k - 2) + 1) hr_sub]
    have hgs_r : wordPow (gs[r]'(by omega)).1 (gs[r]'(by omega)).2 =
        phiPowA a b (k - 2 - (r - (k - 2))) := by
      simp only [gs, List.getElem_map, wordPow_one]
      have hge : (lyndonFibPrefix a b (k - 2)).length ≤ r := by rw [hlen_pref]; omega
      simp only [fs]
      rw [List.getElem_append_right hge]
      simp only [hlen_pref]
      exact getElem_phiPowADesc a b (k - 2) (r - (k - 2)) (by omega)
    rw [hdrop_r1, hgs_r, ← sigSuf_eq_flatten]
    have h1 := sigSuf_prefix_phiPowA a b (k - 2 - (r - (k - 2))) (by omega)
    simpa [show k - 2 - (r - (k - 2)) - 1 = k - 2 - (r - (k - 2) + 1) by omega] using h1

/-! ## Lemmas 9 and 10: Initial Entries of `SA_{F''_{2k}}` and `SA_{T_{2k}}` -/

/-- General suffix-array initial-segment lemma: if `ps` lists distinct valid positions of `w`
whose suffixes strictly increase and are strictly smaller than every suffix outside `ps`, then
`ps` is a prefix of `suffixArray w`. -/
theorem prefix_suffixArray_of_initial_chain {α : Type*} [LinearOrder α] {w : List α}
    {ps : List ℕ} (hmem : ∀ p ∈ ps, p < w.length)
    (hsorted : ps.Pairwise (fun i j ↦ w.drop i < w.drop j))
    (hleast : ∀ q < w.length, q ∉ ps → ∀ p ∈ ps, w.drop p < w.drop q) :
    ps <+: suffixArray w := by
  have hsa := isSuffixArray_suffixArray w
  let rest := (suffixArray w).filter (fun q ↦ decide (q ∉ ps))
  have hnodup_ps : ps.Nodup :=
    hsorted.imp (fun hlt heq ↦ by subst heq; exact lt_irrefl _ hlt)
  have hperm_ps_rest : (ps ++ rest).Perm (List.range w.length) := by
    have hnodup_rest : rest.Nodup := hsa.nodup.filter _
    have hdisj : List.Disjoint ps rest := fun x hx hxr ↦ by
      have := (List.mem_filter.mp hxr).2
      simp only [decide_eq_true_eq] at this
      exact this hx
    refine (List.perm_ext_iff_of_nodup (hnodup_ps.append hnodup_rest hdisj)
      List.nodup_range).mpr fun x ↦ ?_
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, rest, hsa.mem_iff,
      List.mem_range]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hmem x h
      · exact h
    · intro hx
      by_cases hxp : x ∈ ps
      · exact Or.inl hxp
      · exact Or.inr ⟨hx, hxp⟩
  have hsorted_rest : rest.Pairwise (fun i j ↦ w.drop i < w.drop j) :=
    hsa.sorted.filter _
  have hsorted_all : (ps ++ rest).Pairwise (fun i j ↦ w.drop i < w.drop j) := by
    rw [List.pairwise_append]
    refine ⟨hsorted, hsorted_rest, fun p hp q hq ↦ ?_⟩
    obtain ⟨hq_mem, hq_not⟩ := List.mem_filter.mp hq
    simp only [decide_eq_true_eq] at hq_not
    exact hleast q (hsa.mem_iff.mp hq_mem) hq_not p hp
  have heq : suffixArray w = ps ++ rest :=
    hsa.unique ⟨hperm_ps_rest, hsorted_all⟩
  exact ⟨rest, heq.symm⟩

/-- Every suffix of `fs.flatten` decomposes as `u.drop o ++ tail` starting inside some factor `u`
of `fs`. -/
private theorem drop_flatten_decomp {α : Type*} :
    ∀ (fs : List (List α)) (p : ℕ), p < fs.flatten.length →
      ∃ (idx : ℕ) (hidx : idx < fs.length), ∃ o < fs[idx].length,
        fs.flatten.drop p = fs[idx].drop o ++ (fs.drop (idx + 1)).flatten ∧
        p = (fs.take idx).flatten.length + o
  | [], p, hp => by simp at hp
  | u :: us, p, hp => by
    rw [List.flatten_cons] at hp ⊢
    by_cases hpu : p < u.length
    · exact ⟨0, by simp, p, hpu, by rw [List.drop_append_of_le_length (le_of_lt hpu)]; simp,
        by simp⟩
    · have hp' : p - u.length < us.flatten.length := by rw [List.length_append] at hp; omega
      obtain ⟨idx, hidx, o, ho, hdrop, hpeq⟩ := drop_flatten_decomp us (p - u.length) hp'
      refine ⟨idx + 1, by simp; omega, o, ho, ?_, ?_⟩
      · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hdrop]
        simp
      · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
        omega

/-- Core characterization for Lemma 9: for `k ≥ 2` and `a < b`, the significant suffix `sigSuf j`
occurs at 0-based position `f_{2k} - f_{2j+3} - 1` in `F''_{2k}`, and every other suffix of
`F''_{2k}` is strictly larger than `sigSuf (k - 2)`. -/
theorem dropLast2_fibWord_even_sigSuf_spec {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 2 ≤ k) :
    (∀ j ≤ k - 2,
      (dropLast2 (fibWord a b (2 * k))).drop (Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 1) =
        sigSuf a b j) ∧
    (∀ p < (dropLast2 (fibWord a b (2 * k))).length,
      (∀ j ≤ k - 2, p ≠ Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 1) →
      sigSuf a b (k - 2) < (dropLast2 (fibWord a b (2 * k))).drop p) := by
  let fs := lyndonFibPrefix a b (k - 2) ++ phiPowADesc a b (k - 2)
  have hflat : dropLast2 (fibWord a b (2 * k)) = fs.flatten :=
    dropLast2_fibWord_even_eq_flatten (ne_of_lt hab) hk
  have hlen_w : (dropLast2 (fibWord a b (2 * k))).length = Nat.fib (2 * k) - 2 := by simp
  have hlen_pref := length_lyndonFibPrefix a b (k - 2)
  have hget_pref : ∀ m r (hr : r < m),
      (lyndonFibPrefix a b m)[r]'(by rw [length_lyndonFibPrefix]; exact hr) =
        lyndonFib a b (r + 1) := by
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      have hlp := length_lyndonFibPrefix a b m
      simp only [lyndonFibPrefix]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · rw [List.getElem_append_left (by omega)]; exact ih r hlt
      · rw [List.getElem_append_right (by omega)]; simp [hlp]
  have hsig_suf : ∀ j ≤ k - 2,
      (dropLast2 (fibWord a b (2 * k))).drop (Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 1) =
        sigSuf a b j := by
    intro j hj
    have hsplit : fs = fs.take ((k - 2) + (k - 2 - j)) ++ phiPowADesc a b j := by
      have h1 := List.take_append_drop ((k - 2) + (k - 2 - j)) fs
      have h2 : fs.drop ((k - 2) + (k - 2 - j)) = phiPowADesc a b j := by
        have hnil : (lyndonFibPrefix a b (k - 2)).drop ((k - 2) + (k - 2 - j)) = [] :=
          List.drop_eq_nil_of_le (by rw [hlen_pref]; omega)
        simp only [fs]
        rw [List.drop_append, hnil, List.nil_append, hlen_pref, Nat.add_sub_cancel_left,
          drop_phiPowADesc a b (k - 2) (k - 2 - j) (by omega),
          show k - 2 - (k - 2 - j) = j by omega]
      rw [h2] at h1; exact h1.symm
    have hw_split : dropLast2 (fibWord a b (2 * k)) =
        (fs.take ((k - 2) + (k - 2 - j))).flatten ++ sigSuf a b j := by
      conv_lhs => rw [hflat, hsplit, List.flatten_append, ← sigSuf_eq_flatten]
    have hlen_pre : (fs.take ((k - 2) + (k - 2 - j))).flatten.length =
        Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 1 := by
      have hlen_eq := congrArg List.length hw_split
      rw [hlen_w, List.length_append, length_sigSuf (ne_of_lt hab) j] at hlen_eq
      have h2 : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
      have hmono : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
      omega
    rw [hw_split, ← hlen_pre, List.drop_left]
  refine ⟨hsig_suf, fun p hp hne ↦ ?_⟩
  have hp' : p < fs.flatten.length := by rw [← hflat]; exact hp
  obtain ⟨idx, hidx, o, ho, hdrop, hpeq⟩ := drop_flatten_decomp fs p hp'
  rw [hflat, hdrop]
  have hsig_has_phi : ∀ m ≤ k - 2, phiPowA a b m <+: sigSuf a b (k - 2) := fun m hm ↦ by
    have h1 : phiPowA a b m <+: phiPowA a b (k - 2) := phiPowA_prefix_le a b hm
    have h2 : phiPowA a b (k - 2) <+: sigSuf a b (k - 2) := by
      cases hk2 : k - 2 with
      | zero => simp [sigSuf_eq_flatten, phiPowADesc_zero, phiPowA_zero]
      | succ t => simp [sigSuf_eq_flatten, phiPowADesc_succ]
    exact h1.trans h2
  rcases lt_or_ge idx (k - 2) with hidx_p | hidx_d
  · have hfs_eq : fs[idx] = lyndonFib a b (idx + 1) := by
      have hlt : idx < (lyndonFibPrefix a b (k - 2)).length := by rw [hlen_pref]; omega
      simp only [fs]
      rw [List.getElem_append_left hlt]
      exact hget_pref (k - 2) idx hidx_p
    have hL := isLyndon_lyndonFib hab (idx + 1) (by omega)
    have hle_drop : lyndonFib a b (idx + 1) ≤ (fs[idx]).drop o := by
      rw [hfs_eq]
      rcases eq_or_lt_of_le (Nat.zero_le o) with rfl | hopos
      · simp
      · exact le_of_lt (hL.lt_drop o hopos (by rw [← hfs_eq]; exact ho))
    have ⟨hlt_φ, hnp_φ⟩ := phiPowA_lt_lyndonFib_not_prefix hab (idx + 1) (by omega)
    obtain ⟨t, ht⟩ := hsig_has_phi (idx + 1) (by omega)
    rw [← ht]
    exact append_lt_of_lt_not_prefix hlt_φ hnp_φ hle_drop t _
  · have hidx_le : idx - (k - 2) ≤ k - 2 := by
      simp only [fs, List.length_append, hlen_pref, length_phiPowADesc] at hidx; omega
    let d := (k - 2) - (idx - (k - 2))
    have hfs_eq : fs[idx] = phiPowA a b d := by
      have hge : (lyndonFibPrefix a b (k - 2)).length ≤ idx := by rw [hlen_pref]; omega
      simp only [fs]
      rw [List.getElem_append_right hge]
      simp only [hlen_pref]
      exact getElem_phiPowADesc a b (k - 2) (idx - (k - 2)) hidx_le
    rcases eq_or_lt_of_le (Nat.zero_le o) with rfl | hopos
    · exfalso
      have hdrop_eq : fs.flatten.drop p = sigSuf a b d := by
        have h1 : fs.drop idx = phiPowADesc a b d := by
          have hnil : (lyndonFibPrefix a b (k - 2)).drop idx = [] :=
            List.drop_eq_nil_of_le (by rw [hlen_pref]; omega)
          simp only [fs]
          rw [List.drop_append, hnil, List.nil_append, hlen_pref]
          exact drop_phiPowADesc a b (k - 2) (idx - (k - 2)) hidx_le
        have h2 : fs.flatten.drop p = (fs.drop idx).flatten := by
          have htk := List.take_append_drop idx fs
          have hflat2 := congrArg List.flatten htk
          rw [List.flatten_append] at hflat2
          rw [← hflat2, hpeq, Nat.add_zero, List.drop_left]
        rw [h2, h1, sigSuf_eq_flatten]
      have hplen := congrArg List.length hdrop_eq
      rw [List.length_drop, ← hflat, hlen_w, length_sigSuf (ne_of_lt hab) d] at hplen
      have h2 : 2 ≤ Nat.fib (2 * d + 3) := fibWord_two_le_length (by omega)
      have hmono : Nat.fib (2 * d + 3) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
      exact hne d (by omega) (by omega)
    · have hL := isLyndon_phiPowA hab d
      have hlt_φ : phiPowA a b d < (fs[idx]).drop o := by
        rw [hfs_eq]; exact hL.lt_drop o hopos (by rw [← hfs_eq]; exact ho)
      have hnp_φ : ¬(phiPowA a b d <+: (fs[idx]).drop o) := by
        intro hpref
        have hle := hpref.length_le
        rw [List.length_drop, ← hfs_eq] at hle
        omega
      obtain ⟨t, ht⟩ := hsig_has_phi d (by omega)
      rw [← ht]
      exact append_lt_of_lt_not_prefix hlt_φ hnp_φ le_rfl t _

/-- **Lemma 9 (`lem:significant-suf-orderA`, `main.tex:447`)**: For `k ≥ 2`, `a < b`, and
0-based rank `r < k - 1`, `(suffixArray F''_{2k})[r] = f_{2k} - f_{2r+3} - 1`
(which equals `f_{2k} - 1 - ∑_{j=0}^{r} |φ^j(a)|` in 1-based indexing). -/
theorem suffixArray_dropLast2_fibWord_even {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k r : ℕ} (hk : 2 ≤ k) (hr : r < k - 1) :
    (suffixArray (dropLast2 (fibWord a b (2 * k))))[r]'(by
      rw [(isSuffixArray_suffixArray _).length_eq, length_dropLast2, length_fibWord]
      have := fib_two_mul_ge_add_one k hk
      omega) = Nat.fib (2 * k) - Nat.fib (2 * r + 3) - 1 := by
  let w := dropLast2 (fibWord a b (2 * k))
  let ps := (List.range (k - 1)).map (fun j ↦ Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 1)
  have ⟨hsig_eq, hsig_least⟩ := dropLast2_fibWord_even_sigSuf_spec hab hk
  have h3 : 3 ≤ Nat.fib (2 * k) := by have := fib_two_mul_ge_add_one k hk; omega
  have hmem : ∀ p ∈ ps, p < w.length := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hj
    have h2 : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
    have hmono : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
    simp only [w, length_dropLast2, length_fibWord]
    omega
  have hsorted : ps.Pairwise (fun i j ↦ w.drop i < w.drop j) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt ↦ ?_
    rw [List.mem_range] at hj₁ hj₂
    rw [hsig_eq j₁ (by omega), hsig_eq j₂ (by omega)]
    exact sigSuf_lt_of_lt hab hlt
  have hleast : ∀ q < w.length, q ∉ ps → ∀ p ∈ ps, w.drop p < w.drop q := by
    intro q hq hqn p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hj
    have hqn' : ∀ t ≤ k - 2, q ≠ Nat.fib (2 * k) - Nat.fib (2 * t + 3) - 1 := fun t ht hEq ↦
      hqn (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), hEq.symm⟩)
    have hgt := hsig_least q hq hqn'
    rw [hsig_eq j (by omega)]
    rcases eq_or_lt_of_le (show j ≤ k - 2 by omega) with rfl | hlt
    · exact hgt
    · exact lt_trans (sigSuf_lt_of_lt hab hlt) hgt
  have hpref := prefix_suffixArray_of_initial_chain hmem hsorted hleast
  obtain ⟨t, ht⟩ := hpref
  have hlen_ps : ps.length = k - 1 := by simp [ps]
  have hget : (suffixArray w)[r]'(by rw [← ht, List.length_append, hlen_ps]; omega) =
      ps[r]'(by rw [hlen_ps]; exact hr) := by
    have h := List.getElem_append_left (as := ps) (bs := t) (i := r)
      (h := by rw [hlen_ps]; exact hr) (h' := by rw [List.length_append, hlen_ps]; omega)
    simpa [ht] using h
  simpa [w, ps] using hget

end Papers.arxiv_2402_19223

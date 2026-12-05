module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06972.MainTheorems
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max

/-!
# Linear, Metalinear, and Regular Pumping / Separation Lemmas

This module proves the pumping and language-separation theorems used to establish the public
standard-Lean-axioms counterexamples in `Counterexamples.lean`:

* **Linear derivation chains & pumping (`linear_outer_pumping`, `linear_midpoint_pumping`):**
  For any linear general grammar `G`, minimal-step derivations decompose into explicit linear
  chains whose repeated nonterminals yield pumpable `(u, v, x, y, z)` decompositions with
  `v ++ y ≠ []` and controlled prefix/suffix lengths.
* **`not_isLinearLanguage_L2`:** `L₂ = {a^m b^m c^n d^n | m, n ≥ 1}` is not `1`-linear.
* **`not_isMetalinear_of_sixAlphabet`:** Any language `L` over `{a, c, d, e, f, b}` satisfying
  `{a^p c^m d^m e^n f^n b^p | p, m, n ≥ 1} ⊆ L ⊆ {a^p c^m d^m e^n f^n b^p | p, m, n ≥ 0}` is not
  metalinear (used simultaneously for Definition 6 `\label{def:alt}` and unrestricted Definition 3
  `\label{def:k-lin}`).
* **`not_isRegular_anbn`:** `{a^n b^n | n ≥ 1}` is not regular (via DFA pigeonhole).
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

/-! ### Linear derivation chains and pumping -/

section LinearPumping

variable {T : Type u} {N : Type v}

/-- An explicit linear derivation chain `A ⇒ x₁ B₁ y₁ ⇒ ... ⇒ x_m B_m y_m ⇒* z` in `G`. -/
def IsLinearChain (G : GeneralGrammar T N) :
    N → List (List T × N × List T) → List T → Prop
  | A, [], z =>
    ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧ r.rhs = z.map Symbol.terminal
  | A, (x, B, y) :: rest, z =>
    (∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧
      r.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) ∧
    IsLinearChain G B rest z

/-- The terminal word produced by a linear derivation chain `(pairs, z)`. -/
def chainWord (pairs : List (List T × N × List T)) (z : List T) : List T :=
  (pairs.map (·.1)).flatten ++ z ++ (pairs.reverse.map (·.2.2)).flatten

/-- The list of nonterminals visited along a linear derivation chain starting at `A`. -/
def chainNTs (A : N) (pairs : List (List T × N × List T)) : List N :=
  A :: pairs.map (·.2.1)

private theorem chainWord_nil (z : List T) : chainWord (N := N) [] z = z := by
  simp [chainWord]

private theorem chainWord_cons (x : List T) (B : N) (y : List T)
    (rest : List (List T × N × List T)) (z : List T) :
    chainWord ((x, B, y) :: rest) z = x ++ chainWord rest z ++ y := by
  simp [chainWord, List.append_assoc]

private theorem chainWord_append (p₁ p₂ : List (List T × N × List T)) (z : List T) :
    chainWord (p₁ ++ p₂) z =
      (p₁.map (·.1)).flatten ++ chainWord p₂ z ++ (p₁.reverse.map (·.2.2)).flatten := by
  induction p₁ with
  | nil => simp [chainWord]
  | cons e rest ih =>
    rcases e with ⟨x, B, y⟩
    simp only [List.cons_append, chainWord_cons, ih, List.map_cons, List.flatten_cons,
      List.reverse_cons, List.map_append, List.flatten_append, List.append_assoc]
    simp

private theorem derivesN_zero_iff {G : GeneralGrammar T N} {u v : List (Symbol T N)} :
    G.DerivesN 0 u v ↔ u = v := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .zero _

private theorem derives_of_isLinearChain {G : GeneralGrammar T N} {A : N}
    {pairs : List (List T × N × List T)} {z : List T}
    (hc : IsLinearChain G A pairs z) :
    G.Derives [.nonterminal A] ((chainWord pairs z).map Symbol.terminal) := by
  induction pairs generalizing A with
  | nil =>
    rcases hc with ⟨r, hr, hl, hrhs⟩
    rw [chainWord_nil, ← hrhs]
    exact GeneralGrammar.Produces.derives
      ((GeneralGrammar.produces_iff).mpr ⟨r, hr, hl ▸ r.rewrites_lhs_rhs⟩)
  | cons e rest ih =>
    rcases e with ⟨x, B, y⟩
    rcases hc with ⟨⟨r, hr, hl, hrhs⟩, hrest⟩
    have hstep : G.Derives [.nonterminal A]
        (x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) := by
      rw [← hrhs]
      exact GeneralGrammar.Produces.derives
        ((GeneralGrammar.produces_iff).mpr ⟨r, hr, hl ▸ r.rewrites_lhs_rhs⟩)
    have hmid := ((ih hrest).append_right (y.map Symbol.terminal)).append_left
      (x.map Symbol.terminal)
    have hfin := hstep.trans (by simpa [List.append_assoc] using hmid)
    simpa [chainWord_cons, List.map_append, List.append_assoc] using hfin

private theorem derivesN_linear_wrap {G : GeneralGrammar T N} (hlin : G.IsLinear)
    {n : ℕ} {x y w : List T} {A : N}
    (hd : G.DerivesN n (x.map Symbol.terminal ++ [.nonterminal A] ++ y.map Symbol.terminal)
      (w.map Symbol.terminal)) :
    ∃ w' : List T, w = x ++ w' ++ y ∧ G.DerivesN n [.nonterminal A] (w'.map Symbol.terminal) := by
  induction n generalizing x y A with
  | zero =>
    have heq := derivesN_zero_iff.mp hd
    exfalso
    have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by rw [← heq]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  | succ m ih =>
    rcases GeneralGrammar.derivesN_succ_head_iff.mp hd with ⟨v, hprod, hrem⟩
    rcases GeneralGrammar.produces_iff.mp hprod with ⟨r, hr, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, heq, rfl⟩
    rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff).mp hlin r hr) with
      ⟨A', x', y', E, hl, hrhs⟩
    rw [hl] at heq
    have hp_len : p.length = x.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hget := congrArg (·[p.length]?) heq
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_map, List.getElem?_eq_getElem hlt,
          List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self] at hget
        simp at hget
      · have hget2 := congrArg (·[p.length]?) heq
        rw [List.append_assoc, List.getElem?_append_right (by simp; omega)] at hget2
        have hsub : (([Symbol.nonterminal A] ++ y.map Symbol.terminal)[p.length - x.length]?) =
            (y.map Symbol.terminal)[p.length - x.length - 1]? := by
          cases hd' : p.length - x.length with
          | zero => omega
          | succ k => simp
        rw [List.length_map, hsub, List.append_assoc, List.getElem?_append_right le_rfl,
          Nat.sub_self] at hget2
        simp only [List.singleton_append, List.getElem?_cons_zero] at hget2
        cases hgy : y[p.length - x.length - 1]? with
        | none => simp [hgy] at hget2
        | some t => simp [hgy] at hget2
    have hsplit : p = x.map Symbol.terminal ∧ A' = A ∧ q = y.map Symbol.terminal := by
      have hp_eq : p = x.map Symbol.terminal := by
        have ht := congrArg (List.take p.length) heq
        rw [List.append_assoc (x.map Symbol.terminal),
          List.take_append_of_le_length (by simp [hp_len]),
          List.take_of_length_le (by simp [hp_len])] at ht
        rw [List.append_assoc p, List.take_left] at ht
        exact ht.symm
      rw [hp_eq] at heq
      have hrest : A = A' ∧ y.map Symbol.terminal = q := by
        simpa [List.append_assoc] using heq
      exact ⟨hp_eq, hrest.1.symm, hrest.2.symm⟩
    rcases hsplit with ⟨rfl, rfl, rfl⟩
    cases E with
    | none =>
      simp only [Option.map_none, Option.toList_none, List.append_nil] at hrhs
      rw [hrhs] at hrem
      have hterm_eq : ∀ {k : ℕ} {u v : List T},
          G.DerivesN k (u.map Symbol.terminal) (v.map Symbol.terminal) → k = 0 ∧ u = v := by
        intro k u v hdk
        cases k with
        | zero =>
          exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
            (derivesN_zero_iff.mp hdk)⟩
        | succ _ =>
          exfalso
          rcases GeneralGrammar.derivesN_succ_head_iff.mp hdk with ⟨_, hst, _⟩
          rcases GeneralGrammar.produces_iff.mp hst with ⟨r', _, hrw'⟩
          rcases GeneralRule.rewrites_iff.mp hrw' with ⟨p', q', heq', _⟩
          rcases r'.lhs_has_nonterminal with ⟨M, hM⟩
          have hmem : Symbol.nonterminal M ∈ u.map Symbol.terminal := by
            rw [heq']; exact List.mem_append_left _ (List.mem_append_right _ hM)
          rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      have hrem' : G.DerivesN m ((x ++ x' ++ y' ++ y).map Symbol.terminal)
          (w.map Symbol.terminal) := by
        simpa [List.map_append, List.append_assoc] using hrem
      rcases hterm_eq hrem' with ⟨rfl, hw_eq⟩
      refine ⟨x' ++ y', by simpa [List.append_assoc] using hw_eq.symm, ?_⟩
      refine GeneralGrammar.derivesN_succ_head_iff.mpr ⟨r.rhs,
        (GeneralGrammar.produces_iff).mpr ⟨r, hr, hl ▸ r.rewrites_lhs_rhs⟩, ?_⟩
      rw [hrhs, List.map_append]
      exact .zero _
    | some B =>
      simp only [Option.map_some, Option.toList_some] at hrhs
      rw [hrhs] at hrem
      have hrem' : G.DerivesN m
          ((x ++ x').map Symbol.terminal ++ [.nonterminal B] ++ (y' ++ y).map Symbol.terminal)
          (w.map Symbol.terminal) := by
        simpa [List.map_append, List.append_assoc] using hrem
      rcases ih hrem' with ⟨wB, hwB, hderB⟩
      refine ⟨x' ++ wB ++ y', by simpa [List.append_assoc] using hwB, ?_⟩
      refine GeneralGrammar.derivesN_succ_head_iff.mpr ⟨r.rhs,
        (GeneralGrammar.produces_iff).mpr ⟨r, hr, hl ▸ r.rewrites_lhs_rhs⟩, ?_⟩
      rw [hrhs]
      have hwrap : ∀ {k : ℕ} {u v : List (Symbol T N)}, G.DerivesN k u v →
          G.DerivesN k
            (x'.map Symbol.terminal ++ u ++ y'.map Symbol.terminal)
            (x'.map Symbol.terminal ++ v ++ y'.map Symbol.terminal) := by
        intro k u v h
        induction h with
        | zero _ => exact .zero _
        | succ _ hst ihs =>
          exact .succ ihs (by
            simpa [List.append_assoc] using
              (hst.append_right (y'.map Symbol.terminal)).append_left (x'.map Symbol.terminal))
      simpa [List.map_append, List.append_assoc] using hwrap hderB

private theorem exists_linearChain_of_derivesN {G : GeneralGrammar T N} (hlin : G.IsLinear)
    {n : ℕ} {A : N} {w : List T}
    (hd : G.DerivesN n [.nonterminal A] (w.map Symbol.terminal)) :
    ∃ (pairs : List (List T × N × List T)) (z : List T),
      pairs.length + 1 = n ∧ IsLinearChain G A pairs z ∧ chainWord pairs z = w := by
  induction n generalizing A w with
  | zero =>
    have heq := derivesN_zero_iff.mp hd
    exfalso
    have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by rw [← heq]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  | succ m ih =>
    rcases GeneralGrammar.derivesN_succ_head_iff.mp hd with ⟨v, hprod, hrem⟩
    rcases GeneralGrammar.produces_iff.mp hprod with ⟨r, hr, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, heq, rfl⟩
    rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff).mp hlin r hr) with
      ⟨A', x, y, E, hl, hrhs⟩
    rw [hl] at heq
    have hlen := congrArg List.length heq
    simp only [List.length_singleton, List.length_append] at hlen
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0; subst hq0
    simp only [List.nil_append, List.append_nil] at heq hrem
    have hAA : A' = A := (Symbol.nonterminal.inj (List.cons.inj heq).1).symm
    subst hAA
    cases E with
    | none =>
      simp only [Option.map_none, Option.toList_none, List.append_nil] at hrhs
      rw [hrhs] at hrem
      cases m with
      | zero =>
        have heq_t := derivesN_zero_iff.mp hrem
        refine ⟨[], x ++ y, rfl, ⟨r, hr, hl, by simpa [List.map_append] using hrhs⟩, ?_⟩
        rw [chainWord_nil]
        exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h)
          (by simpa [List.map_append] using heq_t)
      | succ m' =>
        exfalso
        rcases GeneralGrammar.derivesN_succ_head_iff.mp hrem with ⟨_, hst, _⟩
        rcases GeneralGrammar.produces_iff.mp hst with ⟨r', _, hrw'⟩
        rcases GeneralRule.rewrites_iff.mp hrw' with ⟨p', q', heq', _⟩
        rcases r'.lhs_has_nonterminal with ⟨M, hM⟩
        have hmem : Symbol.nonterminal M ∈ (x ++ y).map Symbol.terminal := by
          rw [List.map_append, heq']; exact List.mem_append_left _ (List.mem_append_right _ hM)
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
    | some B =>
      simp only [Option.map_some, Option.toList_some] at hrhs
      rw [hrhs] at hrem
      rcases derivesN_linear_wrap hlin hrem with ⟨w', rfl, hderB⟩
      rcases ih hderB with ⟨pairs, z, hlenp, hch, hcw⟩
      refine ⟨(x, B, y) :: pairs, z, by simp [hlenp], ⟨⟨r, hr, hl, hrhs⟩, hch⟩, ?_⟩
      rw [chainWord_cons, hcw]

private theorem chainNTs_length (A : N) (pairs : List (List T × N × List T)) :
    (chainNTs A pairs).length = pairs.length + 1 := by
  simp [chainNTs]

private theorem isLinearChain_append_iff {G : GeneralGrammar T N} {A : N}
    {p₁ p₂ : List (List T × N × List T)} {z : List T} :
    IsLinearChain G A (p₁ ++ p₂) z ↔
      ∃ B : N, B = (chainNTs A p₁)[p₁.length]'(by simp [chainNTs]) ∧
        IsLinearChain G B p₂ z ∧
        ∀ z' p₂', IsLinearChain G B p₂' z' → IsLinearChain G A (p₁ ++ p₂') z' := by
  induction p₁ generalizing A with
  | nil =>
    simp only [List.nil_append, List.length_nil, chainNTs, List.getElem_cons_zero]
    exact ⟨fun h => ⟨A, rfl, h, fun _ _ h' => h'⟩, fun ⟨_, hB, h2, _⟩ => hB ▸ h2⟩
  | cons e rest ih =>
    rcases e with ⟨x, B₁, y⟩
    simp only [List.cons_append, IsLinearChain, List.length_cons, chainNTs, List.map_cons,
      List.getElem_cons_succ]
    constructor
    · rintro ⟨hr, hrest⟩
      rcases ih.mp hrest with ⟨B, hB, h2, hsplice⟩
      exact ⟨B, by simpa [chainNTs] using hB, h2, fun z' p₂' hp₂' => ⟨hr, hsplice z' p₂' hp₂'⟩⟩
    · rintro ⟨B, hB, h2, hsplice⟩
      have hB' : B = (chainNTs B₁ rest)[rest.length]'(by simp [chainNTs]) := by
        simpa [chainNTs] using hB
      have hfull := hsplice z p₂ h2
      exact ⟨hfull.1, ih.mpr ⟨B, hB', h2, fun z' p₂' hp₂' => (hsplice z' p₂' hp₂').2⟩⟩

private theorem chainNTs_getElem_mem_lhs {G : GeneralGrammar T N} {A : N}
    {pairs : List (List T × N × List T)} {z : List T} (hc : IsLinearChain G A pairs z)
    (i : ℕ) (hi : i < (chainNTs A pairs).length) :
    ∃ r ∈ G.rules, r.lhs = [.nonterminal (chainNTs A pairs)[i]] := by
  induction pairs generalizing A i with
  | nil =>
    simp only [chainNTs, List.map_nil, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rcases hc with ⟨r, hr, hl, _⟩
    exact ⟨r, hr, hl⟩
  | cons e rest ih =>
    rcases e with ⟨x, B, y⟩
    cases i with
    | zero =>
      rcases hc with ⟨⟨r, hr, hl, _⟩, _⟩
      exact ⟨r, hr, hl⟩
    | succ i' =>
      rcases hc with ⟨_, hrest⟩
      have hi' : i' < (chainNTs B rest).length := by
        simp only [chainNTs, List.length_cons, List.length_map] at hi ⊢; omega
      have hrec := ih hrest i' hi'
      simpa [chainNTs] using hrec

private theorem isLinearChain_pump_at {G : GeneralGrammar T N} {A : N}
    {pairs : List (List T × N × List T)} {z : List T} (hc : IsLinearChain G A pairs z)
    {i j : ℕ} (hij : i < j) (hj : j ≤ pairs.length)
    (heq : (chainNTs A pairs)[i]'(by simp [chainNTs]; omega) =
      (chainNTs A pairs)[j]'(by simp [chainNTs]; omega)) :
    let p₁ := pairs.take i
    let p₂ := (pairs.drop i).take (j - i)
    let p₃ := pairs.drop j
    pairs = p₁ ++ p₂ ++ p₃ ∧
    IsLinearChain G A (p₁ ++ p₃) z ∧
    IsLinearChain G A (p₁ ++ p₂ ++ p₂ ++ p₃) z := by
  intro p₁ p₂ p₃
  have hsplit1 : pairs = p₁ ++ pairs.drop i := (List.take_append_drop i pairs).symm
  have hsplit2 : pairs.drop i = p₂ ++ p₃ := by
    have := (List.take_append_drop (j - i) (pairs.drop i)).symm
    rwa [List.drop_drop, show i + (j - i) = j by omega] at this
  have hfull : pairs = p₁ ++ p₂ ++ p₃ := by rw [hsplit1, hsplit2, List.append_assoc]
  have hp1_len : p₁.length = i := List.length_take_of_le (by omega)
  have hp12_len : (p₁ ++ p₂).length = j := by
    rw [List.length_append, hp1_len, List.length_take_of_le (by rw [List.length_drop]; omega)]
    omega
  have hc1 : IsLinearChain G A (p₁ ++ (p₂ ++ p₃)) z := by
    rwa [← List.append_assoc, ← hfull]
  rcases isLinearChain_append_iff.mp hc1 with ⟨Bi, hBi, h23, hsp1⟩
  have hc2 : IsLinearChain G A ((p₁ ++ p₂) ++ p₃) z := by rwa [← hfull]
  rcases isLinearChain_append_iff.mp hc2 with ⟨Bj, hBj, h3, hsp12⟩
  have hBi_eq : Bi = (chainNTs A pairs)[i]'(by simp [chainNTs]; omega) := by
    rw [hBi]
    cases i with
    | zero => simp [chainNTs, p₁]
    | succ i' =>
      simp only [chainNTs, List.getElem_cons_succ, List.getElem_map, hp1_len, p₁]
      congr 1
      rw [List.getElem_take]
  have hBj_eq : Bj = (chainNTs A pairs)[j]'(by simp [chainNTs]; omega) := by
    rw [hBj]
    cases j with
    | zero => omega
    | succ j' =>
      have hp12_eq : p₁ ++ p₂ = pairs.take (j' + 1) := by
        have h1 : pairs.take (j' + 1) = (p₁ ++ p₂ ++ p₃).take (j' + 1) := by rw [← hfull]
        rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp only [chainNTs, List.getElem_cons_succ, List.getElem_map, hp12_len]
      congr 1
      have hsub : (p₁ ++ p₂)[j']'(by omega) = (pairs.take (j' + 1))[j']'(by
          rw [List.length_take_of_le (by omega)]; omega) := by
        congr 1
      rw [hsub, List.getElem_take]
  have hBB : Bi = Bj := hBi_eq.trans (heq.trans hBj_eq.symm)
  refine ⟨hfull, hsp1 z p₃ (hBB ▸ h3), ?_⟩
  rw [List.append_assoc (p₁ ++ p₂) p₂ p₃]
  exact hsp12 z (p₂ ++ p₃) (hBB ▸ h23)

/-- Maximum right-hand-side length of rules in `G` (plus `1`, so always `≥ 1`). -/
def maxRuleLen (G : GeneralGrammar T N) : ℕ :=
  G.rules.sup (fun r => r.rhs.length) + 1

/-- Finite set of nonterminals appearing as a singleton left-hand side of a rule in `G`. -/
noncomputable def lhsNonterminals (G : GeneralGrammar T N) : Finset N := by
  classical
  exact G.rules.biUnion fun r =>
    match r.lhs with
    | [.nonterminal A] => {A}
    | _ => ∅

private theorem mem_lhsNonterminals_of_rule {G : GeneralGrammar T N} {A : N}
    {r : GeneralRule T N} (hr : r ∈ G.rules) (hl : r.lhs = [.nonterminal A]) :
    A ∈ lhsNonterminals G := by
  classical
  unfold lhsNonterminals
  exact Finset.mem_biUnion.mpr ⟨r, hr, by rw [hl]; simp⟩

private theorem chain_step_len_le {G : GeneralGrammar T N} {A : N}
    {pairs : List (List T × N × List T)} {z : List T} (hc : IsLinearChain G A pairs z) :
    z.length ≤ maxRuleLen G ∧
    ∀ e ∈ pairs, e.1.length + e.2.2.length ≤ maxRuleLen G := by
  induction pairs generalizing A with
  | nil =>
    rcases hc with ⟨r, hr, _, hrhs⟩
    have hsup : r.rhs.length ≤ G.rules.sup (fun r => r.rhs.length) :=
      Finset.le_sup (f := fun r : GeneralRule T N => r.rhs.length) hr
    have hlen : z.length = r.rhs.length := by rw [hrhs, List.length_map]
    exact ⟨by unfold maxRuleLen; omega, fun _ h => by cases h⟩
  | cons e rest ih =>
    rcases e with ⟨x, B, y⟩
    rcases hc with ⟨⟨r, hr, _, hrhs⟩, hrest⟩
    rcases ih hrest with ⟨hz, hrest_le⟩
    have hsup : r.rhs.length ≤ G.rules.sup (fun r => r.rhs.length) :=
      Finset.le_sup (f := fun r : GeneralRule T N => r.rhs.length) hr
    have hlen : x.length + 1 + y.length = r.rhs.length := by
      rw [hrhs]; simp only [List.length_append, List.length_map, List.length_singleton]
    refine ⟨hz, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | hmem
    · dsimp only; unfold maxRuleLen; omega
    · exact hrest_le e' hmem

private theorem flatten_map_length_le {α : Type*} (l : List α) (f : α → List T) (M : ℕ)
    (h : ∀ e ∈ l, (f e).length ≤ M) : (l.map f).flatten.length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun e he => h e (List.mem_cons_of_mem a he))
    rw [Nat.succ_mul]
    omega

private theorem exists_minimal_linearChain {G : GeneralGrammar T N} (hlin : G.IsLinear)
    {A : N} {w : List T} (hd : G.Derives [.nonterminal A] (w.map Symbol.terminal)) :
    ∃ (pairs : List (List T × N × List T)) (z : List T),
      IsLinearChain G A pairs z ∧ chainWord pairs z = w ∧
      ∀ (pairs' : List (List T × N × List T)) (z' : List T),
        IsLinearChain G A pairs' z' → chainWord pairs' z' = w → pairs.length ≤ pairs'.length := by
  classical
  have hex : ∃ m, ∃ (pairs : List (List T × N × List T)) (z : List T),
      pairs.length = m ∧ IsLinearChain G A pairs z ∧ chainWord pairs z = w := by
    rcases (GeneralGrammar.derives_iff_exists_derivesN G _ _).mp hd with ⟨n, hn⟩
    rcases exists_linearChain_of_derivesN hlin hn with ⟨pairs, z, _, hc, hcw⟩
    exact ⟨pairs.length, pairs, z, rfl, hc, hcw⟩
  rcases Nat.find_spec hex with ⟨pairs, z, hlen, hc, hcw⟩
  refine ⟨pairs, z, hc, hcw, fun pairs' z' hc' hcw' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨pairs', z', rfl, hc', hcw'⟩

private theorem pump_from_minimal_chain {G : GeneralGrammar T N}
    {A : N} {w : List T} {pairs : List (List T × N × List T)} {z : List T}
    (hc : IsLinearChain G A pairs z) (hcw : chainWord pairs z = w)
    (hmin : ∀ pairs' z', IsLinearChain G A pairs' z' → chainWord pairs' z' = w →
      pairs.length ≤ pairs'.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ pairs.length)
    (heq : (chainNTs A pairs)[i]'(by simp [chainNTs]; omega) =
      (chainNTs A pairs)[j]'(by simp [chainNTs]; omega)) :
    let u := ((pairs.take i).map (·.1)).flatten
    let v := (((pairs.drop i).take (j - i)).map (·.1)).flatten
    let x := ((pairs.drop j).map (·.1)).flatten ++ z ++
      (((pairs.drop j).reverse).map (·.2.2)).flatten
    let y := ((((pairs.drop i).take (j - i)).reverse).map (·.2.2)).flatten
    let z_end := (((pairs.take i).reverse).map (·.2.2)).flatten
    w = u ++ v ++ x ++ y ++ z_end ∧ v ++ y ≠ [] ∧
    G.Derives [.nonterminal A] ((u ++ v ++ v ++ x ++ y ++ y ++ z_end).map Symbol.terminal) := by
  intro u v x y z_end
  rcases isLinearChain_pump_at hc hij hj heq with ⟨hfull, hshort, hrep⟩
  set p₁ := pairs.take i
  set p₂ := (pairs.drop i).take (j - i)
  set p₃ := pairs.drop j
  have hw_eq : w = u ++ v ++ x ++ y ++ z_end := by
    rw [← hcw, hfull, List.append_assoc, chainWord_append, chainWord_append]
    simp only [u, v, x, y, z_end, p₁, p₂, p₃, chainWord, List.append_assoc]
  have hvy_ne : v ++ y ≠ [] := by
    intro hnil
    rcases List.append_eq_nil_iff.mp hnil with ⟨hv0, hy0⟩
    have hcw_short : chainWord (p₁ ++ p₃) z = w := by
      rw [chainWord_append, hw_eq, hv0, hy0]
      simp [u, x, z_end, p₁, p₃, chainWord, List.append_assoc]
    have hle := hmin (p₁ ++ p₃) z hshort hcw_short
    have hlen_lt : (p₁ ++ p₃).length < pairs.length := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
      omega
    omega
  have hder := derives_of_isLinearChain hrep
  have hcw_rep : chainWord (p₁ ++ p₂ ++ p₂ ++ p₃) z = u ++ v ++ v ++ x ++ y ++ y ++ z_end := by
    rw [List.append_assoc p₁ p₂ p₂, List.append_assoc p₁ (p₂ ++ p₂) p₃,
      chainWord_append, List.append_assoc p₂ p₂ p₃, chainWord_append, chainWord_append]
    simp only [u, v, x, y, z_end, p₁, p₂, p₃, chainWord, List.append_assoc]
  rw [hcw_rep] at hder
  exact ⟨hw_eq, hvy_ne, hder⟩

/-- **Outer-window linear pumping lemma:** If a linear grammar `G` derives a word `w` of length
`> (q + 1) * M` from `A` (where `q = (lhsNonterminals G).card` and `M = maxRuleLen G`), then `w`
splits as `u ++ v ++ x ++ y ++ z` with `v ++ y ≠ []`, `(u ++ v).length ≤ q * M`,
`(y ++ z).length ≤ q * M`, and `u ++ v ++ v ++ x ++ y ++ y ++ z` is also derivable from `A`. -/
theorem linear_outer_pumping {G : GeneralGrammar T N} (hlin : G.IsLinear)
    {A : N} {w : List T} (hd : G.Derives [.nonterminal A] (w.map Symbol.terminal))
    (hlen : (lhsNonterminals G).card * maxRuleLen G + maxRuleLen G < w.length) :
    ∃ u v x y z : List T,
      w = u ++ v ++ x ++ y ++ z ∧ v ++ y ≠ [] ∧
      (u ++ v).length ≤ (lhsNonterminals G).card * maxRuleLen G ∧
      (y ++ z).length ≤ (lhsNonterminals G).card * maxRuleLen G ∧
      G.Derives [.nonterminal A] ((u ++ v ++ v ++ x ++ y ++ y ++ z).map Symbol.terminal) := by
  classical
  rcases exists_minimal_linearChain hlin hd with ⟨pairs, z₀, hc, hcw, hmin⟩
  rcases chain_step_len_le hc with ⟨hz0_le, hp_le⟩
  set q := (lhsNonterminals G).card
  set M := maxRuleLen G
  have hq_le : q ≤ pairs.length := by
    by_contra hlt
    have hwl : w.length ≤ pairs.length * M + M := by
      rw [← hcw, chainWord, List.length_append, List.length_append]
      have hsum : ∀ (l : List (List T × N × List T)),
          (∀ e ∈ l, e.1.length + e.2.2.length ≤ M) →
          (l.map (·.1)).flatten.length + (l.reverse.map (·.2.2)).flatten.length ≤ l.length * M := by
        intro l hl
        induction l with
        | nil => simp
        | cons e rest ih =>
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.reverse_cons, List.map_append, List.flatten_append, List.append_nil,
            List.length_append, List.length_cons]
          have h1 := hl e List.mem_cons_self
          have h2 := ih (fun e' he' => hl e' (List.mem_cons_of_mem e he'))
          rw [Nat.succ_mul]
          omega
      have hsum' := hsum pairs hp_le
      omega
    have hmul : pairs.length * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
    omega
  -- Pigeonhole on indices `0 .. q` into `lhsNonterminals G`
  let f : Fin (q + 1) → lhsNonterminals G := fun idx =>
    ⟨(chainNTs A pairs)[idx.1]'(by simp [chainNTs]; omega), by
      rcases chainNTs_getElem_mem_lhs hc idx.1 (by simp [chainNTs]; omega) with ⟨r, hr, hl⟩
      exact mem_lhsNonterminals_of_rule hr hl⟩
  have hcard : Fintype.card (lhsNonterminals G) < Fintype.card (Fin (q + 1)) := by
    simp [q]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hab, hfab⟩
  have heq_ab : (chainNTs A pairs)[a.1]'(by simp [chainNTs]; omega) =
      (chainNTs A pairs)[b.1]'(by simp [chainNTs]; omega) := congrArg Subtype.val hfab
  have hij_ex : ∃ (i j : ℕ) (_ : i < j) (_ : j ≤ q),
      (chainNTs A pairs)[i]'(by simp [chainNTs]; omega) =
      (chainNTs A pairs)[j]'(by simp [chainNTs]; omega) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.1, b.1, hlt, by omega, heq_ab⟩
    · exact ⟨b.1, a.1, hgt, by omega, heq_ab.symm⟩
  rcases hij_ex with ⟨i, j, hij, hjq, heq⟩
  rcases pump_from_minimal_chain hc hcw hmin hij (by omega) heq with ⟨hw_eq, hvy_ne, hder⟩
  refine ⟨_, _, _, _, _, hw_eq, hvy_ne, ?_, ?_, hder⟩
  · have hcat : pairs.take i ++ (pairs.drop i).take (j - i) = pairs.take j := by
      rw [← List.take_append_drop i (pairs.take j), List.take_take, Nat.min_eq_left (by omega),
        List.drop_take]
    have h1 : (((pairs.take i).map (·.1)).flatten ++
        (((pairs.drop i).take (j - i)).map (·.1)).flatten).length =
        ((pairs.take j).map (·.1)).flatten.length := by
      rw [← List.flatten_append, ← List.map_append, hcat]
    rw [h1]
    have hle1 := flatten_map_length_le (pairs.take j) (·.1) M
      (fun e he => by have := hp_le e (List.mem_of_mem_take he); omega)
    rw [List.length_take_of_le (by omega)] at hle1
    exact hle1.trans (Nat.mul_le_mul_right M hjq)
  · have hcat : pairs.take i ++ (pairs.drop i).take (j - i) = pairs.take j := by
      rw [← List.take_append_drop i (pairs.take j), List.take_take, Nat.min_eq_left (by omega),
        List.drop_take]
    have h1 : ((((pairs.drop i).take (j - i)).reverse.map (·.2.2)).flatten ++
        ((pairs.take i).reverse.map (·.2.2)).flatten).length =
        ((pairs.take j).reverse.map (·.2.2)).flatten.length := by
      rw [← List.flatten_append, ← List.map_append, ← List.reverse_append, hcat]
    rw [h1]
    have hle1 := flatten_map_length_le (pairs.take j).reverse (·.2.2) M
      (fun e he => by have := hp_le e (List.mem_of_mem_take (List.mem_reverse.mp he)); omega)
    rw [List.length_reverse, List.length_take_of_le (by omega)] at hle1
    exact hle1.trans (Nat.mul_le_mul_right M hjq)

/-- **Windowed midpoint linear pumping lemma:** If a linear grammar `G` derives `w` from `A` with
`|w| ≥ p₁ + 4 * m + p₂` and `m ≥ (q + 2) * M + 1`, then `w = u ++ v ++ x ++ y ++ z` with
`v ++ y ≠ []`, `u ++ v ++ v ++ x ++ y ++ y ++ z` derivable from `A`, and either:
1. `p₁ + m ≤ |u|` and `|u ++ v| ≤ p₁ + 2 * m` (so `v` lies inside indices `[p₁ + m, p₁ + 2*m)`
   and `y ++ z` has length `≤ |w| - (p₁ + m)`), OR
2. `p₂ + m ≤ |z|` and `|y ++ z| ≤ p₂ + 2 * m` (so `y` lies inside the suffix `[p₂ + m, p₂ + 2*m)`
   from the right end, and `u ++ v` has length `≤ |w| - (p₂ + m)`). -/
theorem linear_midpoint_pumping {G : GeneralGrammar T N} (hlin : G.IsLinear)
    {A : N} {w : List T} (hd : G.Derives [.nonterminal A] (w.map Symbol.terminal))
    {p₁ p₂ m : ℕ} (hm : 2 * ((lhsNonterminals G).card + 2) * maxRuleLen G + 2 ≤ m)
    (hwlen : p₁ + 4 * m + p₂ ≤ w.length) :
    ∃ u v x y z : List T,
      w = u ++ v ++ x ++ y ++ z ∧ v ++ y ≠ [] ∧
      ((p₁ + m ≤ u.length ∧ (u ++ v).length ≤ p₁ + 2 * m) ∨
       (p₂ + m ≤ z.length ∧ (y ++ z).length ≤ p₂ + 2 * m)) ∧
      G.Derives [.nonterminal A] ((u ++ v ++ v ++ x ++ y ++ y ++ z).map Symbol.terminal) := by
  classical
  rcases exists_minimal_linearChain hlin hd with ⟨pairs, z₀, hc, hcw, hmin⟩
  rcases chain_step_len_le hc with ⟨hz0_le, hp_le⟩
  set q := (lhsNonterminals G).card
  set M := maxRuleLen G
  have hM1 : 1 ≤ M := by unfold M maxRuleLen; omega
  have hqM : (q + 2) * M = q * M + 2 * M := by rw [Nat.add_mul]
  have h2qM : 2 * (q + 2) * M = 2 * q * M + 4 * M := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  let Llen : ℕ → ℕ := fun t => ((pairs.take t).map (·.1)).flatten.length
  let Rlen : ℕ → ℕ := fun t => (((pairs.take t).reverse).map (·.2.2)).flatten.length
  have hL0 : Llen 0 = 0 := by simp [Llen]
  have hR0 : Rlen 0 = 0 := by simp [Rlen]
  have hL_step : ∀ t, t < pairs.length → Llen (t + 1) ≤ Llen t + M := by
    intro t ht
    simp only [Llen, List.take_succ_eq_append_getElem ht, List.map_append, List.flatten_append,
      List.length_append, List.map_singleton, List.flatten_singleton]
    have := hp_le pairs[t] (List.getElem_mem ht)
    omega
  have hR_step : ∀ t, t < pairs.length → Rlen (t + 1) ≤ Rlen t + M := by
    intro t ht
    simp only [Rlen, List.take_succ_eq_append_getElem ht, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.flatten_cons,
      List.length_append]
    have := hp_le pairs[t] (List.getElem_mem ht)
    omega
  have hL_mono : ∀ a b, a ≤ b → Llen a ≤ Llen b := by
    intro a b hab
    have hsplit : pairs.take b = pairs.take a ++ (pairs.drop a).take (b - a) := by
      rw [← List.take_append_drop a (pairs.take b), List.take_take, Nat.min_eq_left hab,
        List.drop_take]
    simp only [Llen, hsplit, List.map_append, List.flatten_append, List.length_append]
    omega
  have hR_mono : ∀ a b, a ≤ b → Rlen a ≤ Rlen b := by
    intro a b hab
    have hsplit : pairs.take b = pairs.take a ++ (pairs.drop a).take (b - a) := by
      rw [← List.take_append_drop a (pairs.take b), List.take_take, Nat.min_eq_left hab,
        List.drop_take]
    simp only [Rlen, hsplit, List.reverse_append, List.map_append, List.flatten_append,
      List.length_append]
    omega
  have hL_add : ∀ t d, t + d ≤ pairs.length → Llen (t + d) ≤ Llen t + d * M := by
    intro t d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro htd
      have h1 := hL_step (t + d) (by omega)
      have h2 := ih (by omega)
      rw [← Nat.add_assoc, Nat.succ_mul]; omega
  have hR_add : ∀ t d, t + d ≤ pairs.length → Rlen (t + d) ≤ Rlen t + d * M := by
    intro t d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro htd
      have h1 := hR_step (t + d) (by omega)
      have h2 := ih (by omega)
      rw [← Nat.add_assoc, Nat.succ_mul]; omega
  have htot : Llen pairs.length + z₀.length + Rlen pairs.length = w.length := by
    rw [← hcw, chainWord]
    simp only [Llen, Rlen, List.take_length, List.length_append]
  have hcase : p₁ + m + (q + 1) * M + 1 ≤ Llen pairs.length ∨
      p₂ + m + (q + 1) * M + 1 ≤ Rlen pairs.length := by
    have hq1 : (q + 1) * M = q * M + M := by rw [Nat.add_mul, one_mul]
    have h2q : 2 * q * M = 2 * (q * M) := Nat.mul_assoc 2 q M
    omega
  rcases hcase with hLbig | hRbig
  · have hex_t : ∃ t, t ≤ pairs.length ∧ p₁ + m ≤ Llen t := ⟨pairs.length, le_rfl, by omega⟩
    set t₀ := Nat.find hex_t
    have ht0_spec := Nat.find_spec hex_t
    have ht0_pos : 0 < t₀ := by
      by_contra h0
      have ht0_0 : t₀ = 0 := by omega
      have hge : p₁ + m ≤ Llen t₀ := ht0_spec.2
      rw [ht0_0, hL0] at hge
      omega
    have ht0_prev : Llen (t₀ - 1) < p₁ + m := by
      by_contra hge
      exact Nat.find_min hex_t (show t₀ - 1 < t₀ by omega) ⟨by omega, by omega⟩
    have ht0_ub : Llen t₀ ≤ p₁ + m + M := by
      have := hL_step (t₀ - 1) (by omega)
      rw [show t₀ - 1 + 1 = t₀ by omega] at this
      omega
    have ht0_q_le : t₀ + q ≤ pairs.length := by
      by_contra hgt
      have h1 := hL_add t₀ (pairs.length - t₀) (by omega)
      rw [show t₀ + (pairs.length - t₀) = pairs.length by omega] at h1
      have hmul : (pairs.length - t₀) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
      have hq1 : (q + 1) * M = q * M + M := by rw [Nat.add_mul, one_mul]
      omega
    let f : Fin (q + 1) → lhsNonterminals G := fun idx =>
      ⟨(chainNTs A pairs)[t₀ + idx.1]'(by simp [chainNTs]; omega), by
        rcases chainNTs_getElem_mem_lhs hc (t₀ + idx.1) (by simp [chainNTs]; omega) with
          ⟨r, hr, hl⟩
        exact mem_lhsNonterminals_of_rule hr hl⟩
    have hcard : Fintype.card (lhsNonterminals G) < Fintype.card (Fin (q + 1)) := by simp [q]
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hab, hfab⟩
    have heq_ab : (chainNTs A pairs)[t₀ + a.1]'(by simp [chainNTs]; omega) =
        (chainNTs A pairs)[t₀ + b.1]'(by simp [chainNTs]; omega) := congrArg Subtype.val hfab
    have hij_ex : ∃ (i j : ℕ) (_ : t₀ ≤ i) (_ : i < j) (_ : j ≤ t₀ + q),
        (chainNTs A pairs)[i]'(by simp [chainNTs]; omega) =
        (chainNTs A pairs)[j]'(by simp [chainNTs]; omega) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨t₀ + a.1, t₀ + b.1, by omega, by omega, by omega, heq_ab⟩
      · exact ⟨t₀ + b.1, t₀ + a.1, by omega, by omega, by omega, heq_ab.symm⟩
    rcases hij_ex with ⟨i, j, ht0i, hij, hjtq, heq⟩
    rcases pump_from_minimal_chain hc hcw hmin hij (by omega) heq with ⟨hw_eq, hvy_ne, hder⟩
    refine ⟨_, _, _, _, _, hw_eq, hvy_ne, Or.inl ⟨?_, ?_⟩, hder⟩
    · exact ht0_spec.2.trans (hL_mono t₀ i ht0i)
    · have hcat : pairs.take i ++ (pairs.drop i).take (j - i) = pairs.take j := by
        rw [← List.take_append_drop i (pairs.take j), List.take_take, Nat.min_eq_left (by omega),
          List.drop_take]
      have h1 : (((pairs.take i).map (·.1)).flatten ++
          (((pairs.drop i).take (j - i)).map (·.1)).flatten).length = Llen j := by
        simp only [Llen]; rw [← List.flatten_append, ← List.map_append, hcat]
      rw [h1]
      have h2 := (hL_mono j (t₀ + q) hjtq).trans (hL_add t₀ q ht0_q_le)
      have h2q : 2 * q * M = 2 * (q * M) := Nat.mul_assoc 2 q M
      omega
  · have hex_t : ∃ t, t ≤ pairs.length ∧ p₂ + m ≤ Rlen t := ⟨pairs.length, le_rfl, by omega⟩
    set t₀ := Nat.find hex_t
    have ht0_spec := Nat.find_spec hex_t
    have ht0_pos : 0 < t₀ := by
      by_contra h0
      have ht0_0 : t₀ = 0 := by omega
      have hge : p₂ + m ≤ Rlen t₀ := ht0_spec.2
      rw [ht0_0, hR0] at hge
      omega
    have ht0_prev : Rlen (t₀ - 1) < p₂ + m := by
      by_contra hge
      exact Nat.find_min hex_t (show t₀ - 1 < t₀ by omega) ⟨by omega, by omega⟩
    have ht0_ub : Rlen t₀ ≤ p₂ + m + M := by
      have := hR_step (t₀ - 1) (by omega)
      rw [show t₀ - 1 + 1 = t₀ by omega] at this
      omega
    have ht0_q_le : t₀ + q ≤ pairs.length := by
      by_contra hgt
      have h1 := hR_add t₀ (pairs.length - t₀) (by omega)
      rw [show t₀ + (pairs.length - t₀) = pairs.length by omega] at h1
      have hmul : (pairs.length - t₀) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
      have hq1 : (q + 1) * M = q * M + M := by rw [Nat.add_mul, one_mul]
      omega
    let f : Fin (q + 1) → lhsNonterminals G := fun idx =>
      ⟨(chainNTs A pairs)[t₀ + idx.1]'(by simp [chainNTs]; omega), by
        rcases chainNTs_getElem_mem_lhs hc (t₀ + idx.1) (by simp [chainNTs]; omega) with
          ⟨r, hr, hl⟩
        exact mem_lhsNonterminals_of_rule hr hl⟩
    have hcard : Fintype.card (lhsNonterminals G) < Fintype.card (Fin (q + 1)) := by simp [q]
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hab, hfab⟩
    have heq_ab : (chainNTs A pairs)[t₀ + a.1]'(by simp [chainNTs]; omega) =
        (chainNTs A pairs)[t₀ + b.1]'(by simp [chainNTs]; omega) := congrArg Subtype.val hfab
    have hij_ex : ∃ (i j : ℕ) (_ : t₀ ≤ i) (_ : i < j) (_ : j ≤ t₀ + q),
        (chainNTs A pairs)[i]'(by simp [chainNTs]; omega) =
        (chainNTs A pairs)[j]'(by simp [chainNTs]; omega) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨t₀ + a.1, t₀ + b.1, by omega, by omega, by omega, heq_ab⟩
      · exact ⟨t₀ + b.1, t₀ + a.1, by omega, by omega, by omega, heq_ab.symm⟩
    rcases hij_ex with ⟨i, j, ht0i, hij, hjtq, heq⟩
    rcases pump_from_minimal_chain hc hcw hmin hij (by omega) heq with ⟨hw_eq, hvy_ne, hder⟩
    refine ⟨_, _, _, _, _, hw_eq, hvy_ne, Or.inr ⟨?_, ?_⟩, hder⟩
    · exact ht0_spec.2.trans (hR_mono t₀ i ht0i)
    · have hcat : pairs.take i ++ (pairs.drop i).take (j - i) = pairs.take j := by
        rw [← List.take_append_drop i (pairs.take j), List.take_take, Nat.min_eq_left (by omega),
          List.drop_take]
      have h1 : ((((pairs.drop i).take (j - i)).reverse.map (·.2.2)).flatten ++
          ((pairs.take i).reverse.map (·.2.2)).flatten).length = Rlen j := by
        simp only [Rlen]; rw [← List.flatten_append, ← List.map_append, ← List.reverse_append, hcat]
      rw [h1]
      have h2 := (hR_mono j (t₀ + q) hjtq).trans (hR_add t₀ q ht0_q_le)
      have h2q : 2 * q * M = 2 * (q * M) := Nat.mul_assoc 2 q M
      omega

end LinearPumping

/-! ### Non-`1`-linearity of `L₂ = {a^m b^m c^n d^n | m, n ≥ 1}` -/

/-- Four-letter terminal alphabet `{a, b, c, d}` for `L₂`. -/
inductive FourT : Type
  | a | b | c | d
  deriving DecidableEq

/-- `FourT` is finite (`4` symbols). -/
instance instFintypeFourT : Fintype FourT where
  elems := {.a, .b, .c, .d}
  complete := fun x => by cases x <;> simp

/-- The `2`-linear language `L₂ = {a^m b^m c^n d^n | m, n ≥ 1}`. -/
def langL2 : Language FourT :=
  {w | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
    w = List.replicate m .a ++ List.replicate m .b ++
      List.replicate n .c ++ List.replicate n .d}

/-- Membership characterization for `langL2`. -/
theorem mem_langL2_iff (w : List FourT) :
    w ∈ langL2 ↔ ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      w = List.replicate m .a ++ List.replicate m .b ++
        List.replicate n .c ++ List.replicate n .d := by rfl

/-- `L₂ = {a^m b^m c^n d^n | m, n ≥ 1}` is not a `1`-linear (linear) language. -/
theorem not_isLinearLanguage_L2 : ¬ IsKLinearLanguage 1 langL2 := by
  rw [isKLinearLanguage_one_iff_isLinearLanguage, isLinearLanguage_iff]
  rintro ⟨N, G, hlin, hlang⟩
  set q := (lhsNonterminals G).card
  set M := maxRuleLen G
  set m := q * M + M + 1
  have hw_mem : List.replicate m FourT.a ++ List.replicate m .b ++
      List.replicate m .c ++ List.replicate m .d ∈ G.language := by
    rw [hlang]
    exact ⟨m, m, by omega, by omega, rfl⟩
  have hlen : q * M + M < (List.replicate m FourT.a ++ List.replicate m FourT.b ++
      List.replicate m FourT.c ++ List.replicate m FourT.d).length := by
    simp [m]; omega
  rcases linear_outer_pumping hlin ((GeneralGrammar.mem_language_iff _ _).mp hw_mem) hlen with
    ⟨u, v, x, y, z, hw_eq, hvy_ne, huv_le, hyz_le, hder⟩
  change (u ++ v).length ≤ q * M at huv_le
  change (y ++ z).length ≤ q * M at hyz_le
  have hw'_mem : u ++ v ++ v ++ x ++ y ++ y ++ z ∈ langL2 := by
    rw [← hlang]; exact (GeneralGrammar.mem_language_iff _ _).mpr hder
  have hv_all_a : ∀ ch ∈ v, ch = FourT.a := by
    intro ch hch
    have hch_uv : ch ∈ u ++ v := List.mem_append_right u hch
    have htake := congrArg (List.take (u ++ v).length) hw_eq
    rw [List.append_assoc (u ++ v) x y, List.append_assoc (u ++ v) (x ++ y) z,
      List.take_left] at htake
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
      List.take_replicate] at htake
    rw [← htake] at hch_uv
    exact List.eq_of_mem_replicate hch_uv
  have hy_all_d : ∀ ch ∈ y, ch = FourT.d := by
    intro ch hch
    have hch_yz : ch ∈ y ++ z := List.mem_append_left z hch
    have hdrop := congrArg (List.drop (u ++ v ++ x).length) hw_eq
    rw [List.append_assoc (u ++ v ++ x) y z, List.drop_left] at hdrop
    have hlen_w : (u ++ v ++ x).length + (y ++ z).length = 4 * m := by
      have := congrArg List.length hw_eq
      simp only [List.length_append, List.length_replicate] at this ⊢
      omega
    have h3m : 3 * m ≤ (u ++ v ++ x).length := by omega
    have hdrop_rhs : (List.replicate m FourT.a ++ List.replicate m FourT.b ++
        List.replicate m FourT.c ++ List.replicate m FourT.d).drop (u ++ v ++ x).length =
        List.replicate (y ++ z).length FourT.d := by
      rw [List.drop_append, List.drop_eq_nil_of_le
        (by simp only [List.length_append, List.length_replicate] at h3m ⊢; omega),
        List.nil_append, List.drop_replicate]
      congr 1
      simp only [List.length_append, List.length_replicate] at hlen_w h3m ⊢
      omega
    rw [hdrop_rhs] at hdrop
    rw [← hdrop] at hch_yz
    exact List.eq_of_mem_replicate hch_yz
  rcases hw'_mem with ⟨m', n', _, _, hw'_eq⟩
  have hca : (u ++ v ++ v ++ x ++ y ++ y ++ z).count FourT.a = m' := by
    rw [hw'_eq]; simp [List.count_append, List.count_replicate]
  have hcb : (u ++ v ++ v ++ x ++ y ++ y ++ z).count FourT.b = m' := by
    rw [hw'_eq]; simp [List.count_append, List.count_replicate]
  have hcc : (u ++ v ++ v ++ x ++ y ++ y ++ z).count FourT.c = n' := by
    rw [hw'_eq]; simp [List.count_append, List.count_replicate]
  have hcd : (u ++ v ++ v ++ x ++ y ++ y ++ z).count FourT.d = n' := by
    rw [hw'_eq]; simp [List.count_append, List.count_replicate]
  have horig_a : (u ++ v ++ x ++ y ++ z).count FourT.a = m := by
    rw [← hw_eq]; simp [List.count_append, List.count_replicate]
  have horig_b : (u ++ v ++ x ++ y ++ z).count FourT.b = m := by
    rw [← hw_eq]; simp [List.count_append, List.count_replicate]
  have horig_c : (u ++ v ++ x ++ y ++ z).count FourT.c = m := by
    rw [← hw_eq]; simp [List.count_append, List.count_replicate]
  have horig_d : (u ++ v ++ x ++ y ++ z).count FourT.d = m := by
    rw [← hw_eq]; simp [List.count_append, List.count_replicate]
  have h_va : v.count FourT.a = v.length :=
    List.count_eq_length.mpr (fun ch hch => (hv_all_a ch hch).symm)
  have h_vb : v.count FourT.b = 0 := by
    rw [List.count_eq_zero]; intro hmem; cases hv_all_a .b hmem
  have h_vc : v.count FourT.c = 0 := by
    rw [List.count_eq_zero]; intro hmem; cases hv_all_a .c hmem
  have h_vd : v.count FourT.d = 0 := by
    rw [List.count_eq_zero]; intro hmem; cases hv_all_a .d hmem
  have h_ya : y.count FourT.a = 0 := by
    rw [List.count_eq_zero]; intro hmem; cases hy_all_d .a hmem
  have h_yb : y.count FourT.b = 0 := by
    rw [List.count_eq_zero]; intro hmem; cases hy_all_d .b hmem
  have h_yc : y.count FourT.c = 0 := by
    rw [List.count_eq_zero]; intro hmem; cases hy_all_d .c hmem
  have h_yd : y.count FourT.d = y.length :=
    List.count_eq_length.mpr (fun ch hch => (hy_all_d ch hch).symm)
  simp only [List.count_append] at hca hcb hcc hcd horig_a horig_b horig_c horig_d
  have hv0 : v.length = 0 := by omega
  have hy0 : y.length = 0 := by omega
  exact hvy_ne (List.eq_nil_of_length_eq_zero (by simp [hv0, hy0]))

/-! ### Non-metalinearity over the six-letter alphabet `{a, c, d, e, f, b}` -/

/-- Six-letter terminal alphabet `{a, c, d, e, f, b}` ordered `a < c < d < e < f < b`. -/
inductive SixT : Type
  | a | c | d | e | f | b
  deriving DecidableEq

/-- `SixT` is finite (`6` symbols). -/
instance instFintypeSixT : Fintype SixT where
  elems := {.a, .c, .d, .e, .f, .b}
  complete := fun x => by cases x <;> simp

/-- Rank ordering `a < c < d < e < f < b` on `SixT`. -/
def SixT.rank : SixT → ℕ
  | .a => 0
  | .c => 1
  | .d => 2
  | .e => 3
  | .f => 4
  | .b => 5

private theorem SixT.rank_injective : Function.Injective SixT.rank := by
  intro x y h; cases x <;> cases y <;> simp [SixT.rank] at h ⊢

/-- Canonical six-block word `a^p c^m d^m e^n f^n b^p`. -/
def sixWord (p m n : ℕ) : List SixT :=
  List.replicate p .a ++ List.replicate m .c ++ List.replicate m .d ++
    List.replicate n .e ++ List.replicate n .f ++ List.replicate p .b

/-- Equation lemma for `sixWord`. -/
theorem sixWord_eq (p m n : ℕ) :
    sixWord p m n = List.replicate p .a ++ List.replicate m .c ++ List.replicate m .d ++
      List.replicate n .e ++ List.replicate n .f ++ List.replicate p .b := by rfl

private theorem sixWord_pairwise (p m n : ℕ) :
    (sixWord p m n).Pairwise (fun x y => x.rank ≤ y.rank) := by
  have hrep : ∀ k (ch : SixT), (List.replicate k ch).Pairwise (fun x y => x.rank ≤ y.rank) := by
    intro k ch; simp [List.pairwise_replicate]
  unfold sixWord
  simp only [List.pairwise_append]
  refine ⟨⟨⟨⟨⟨hrep p .a, hrep m .c, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; decide⟩,
    hrep m .d, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hy]
      rcases List.mem_append.mp hx with h | h <;>
        rw [List.eq_of_mem_replicate h] <;> decide⟩,
    hrep n .e, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hy]
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1 <;> rw [List.eq_of_mem_replicate h1] <;> decide
      · rw [List.eq_of_mem_replicate h]; decide⟩,
    hrep n .f, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hy]
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2 <;> rw [List.eq_of_mem_replicate h2] <;> decide
        · rw [List.eq_of_mem_replicate h1]; decide
      · rw [List.eq_of_mem_replicate h]; decide⟩,
    hrep p .b, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hy]
      cases x <;> decide⟩

private theorem monochromatic_of_append_self_pairwise {s : List SixT}
    (hpw : (s ++ s).Pairwise (fun x y => x.rank ≤ y.rank)) :
    ∀ x ∈ s, ∀ y ∈ s, x = y := by
  intro x hx y hy
  have h1 : x.rank ≤ y.rank := ((List.pairwise_append.mp hpw).2.2 x hx y hy)
  have h2 : y.rank ≤ x.rank := ((List.pairwise_append.mp hpw).2.2 y hy x hx)
  exact SixT.rank_injective (le_antisymm h1 h2)

private theorem pairwise_sub_of_append {l₁ s l₂ : List SixT}
    (hpw : (l₁ ++ s ++ l₂).Pairwise (fun x y => x.rank ≤ y.rank)) :
    s.Pairwise (fun x y => x.rank ≤ y.rank) :=
  (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.1

private theorem sixWord_counts (p m n : ℕ) :
    (sixWord p m n).count .a = p ∧ (sixWord p m n).count .b = p ∧
    (sixWord p m n).count .c = m ∧ (sixWord p m n).count .d = m ∧
    (sixWord p m n).count .e = n ∧ (sixWord p m n).count .f = n := by
  simp [sixWord, List.count_append, List.count_replicate]

private theorem exists_component_of_sum_gt {k B : ℕ} (ws : List (List SixT))
    (hlen : ws.length = k) (hsum : k * B < (ws.map fun w => w.count .a).sum) :
    ∃ (i : ℕ) (hi : i < ws.length), B < ws[i].count .a := by
  by_contra hall
  push Not at hall
  have hle : (ws.map fun w => w.count .a).sum ≤ ws.length * B := by
    clear hlen hsum
    induction ws with
    | nil => simp
    | cons w rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h0 : w.count .a ≤ B := hall 0 (by simp)
      have hrec : (rest.map fun w => w.count .a).sum ≤ rest.length * B :=
        ih (fun i hi => by simpa using hall (i + 1) (Nat.succ_lt_succ hi))
      rw [Nat.succ_mul]
      omega
  rw [hlen] at hle
  omega

private theorem mem_flatten_split {α : Type*} (l : List (List α)) (i : ℕ) (hi : i < l.length) :
    l.flatten = (l.take i).flatten ++ l[i] ++ (l.drop (i + 1)).flatten := by
  have h1 : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hi)).symm
  calc
    l.flatten = (l.take i ++ l[i] :: l.drop (i + 1)).flatten := congrArg List.flatten h1
    _ = (l.take i).flatten ++ l[i] ++ (l.drop (i + 1)).flatten := by
      simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

private theorem balanced_pumped_contradiction {pre u v x y z suf : List SixT}
    {P : ℕ}
    (horig : pre ++ (u ++ v ++ x ++ y ++ z) ++ suf = sixWord P P P)
    (hpump : ∃ p' m' n', pre ++ (u ++ v ++ v ++ x ++ y ++ y ++ z) ++ suf = sixWord p' m' n')
    (hvy_ne : v ++ y ≠ [])
    (hcase : ((∀ ch ∈ v, ch = .d) ∧ (∀ ch ∈ y, ch ≠ .a ∧ ch ≠ .c)) ∨
      ((∀ ch ∈ y, ch = .e) ∧ (∀ ch ∈ v, ch ≠ .b ∧ ch ≠ .f)) ∨
      ((∀ ch ∈ v, ch = .a) ∧ (∀ ch ∈ y, ch ≠ .b))) : False := by
  rcases hpump with ⟨p', m', n', hw'_eq⟩
  have hpw : (pre ++ (u ++ v ++ v ++ x ++ y ++ y ++ z) ++ suf).Pairwise
      (fun x₁ x₂ => x₁.rank ≤ x₂.rank) := hw'_eq ▸ sixWord_pairwise p' m' n'
  have hv_mono : ∀ ch₁ ∈ v, ∀ ch₂ ∈ v, ch₁ = ch₂ := by
    have hsub : (v ++ v).Pairwise (fun x₁ x₂ => x₁.rank ≤ x₂.rank) :=
      pairwise_sub_of_append (l₁ := pre ++ u) (l₂ := x ++ y ++ y ++ z ++ suf)
        (by simpa [List.append_assoc] using hpw)
    exact monochromatic_of_append_self_pairwise hsub
  have hy_mono : ∀ ch₁ ∈ y, ∀ ch₂ ∈ y, ch₁ = ch₂ := by
    have hsub : (y ++ y).Pairwise (fun x₁ x₂ => x₁.rank ≤ x₂.rank) :=
      pairwise_sub_of_append (l₁ := pre ++ u ++ v ++ v ++ x) (l₂ := z ++ suf)
        (by simpa [List.append_assoc] using hpw)
    exact monochromatic_of_append_self_pairwise hsub
  have hbal : ∀ ch₁ ch₂ : SixT,
      (sixWord P P P).count ch₁ = (sixWord P P P).count ch₂ →
      (sixWord p' m' n').count ch₁ = (sixWord p' m' n').count ch₂ →
      v.count ch₁ + y.count ch₁ = v.count ch₂ + y.count ch₂ := by
    intro ch₁ ch₂ h1 h2
    rw [← horig] at h1
    rw [← hw'_eq] at h2
    simp only [List.count_append] at h1 h2
    omega
  have hab := hbal .a .b (by simp [sixWord_counts]) (by simp [sixWord_counts])
  have hcd := hbal .c .d (by simp [sixWord_counts]) (by simp [sixWord_counts])
  have hef := hbal .e .f (by simp [sixWord_counts]) (by simp [sixWord_counts])
  rcases hcase with ⟨hv_d, hy_no_ac⟩ | ⟨hy_e, hv_no_bf⟩ | ⟨hv_a, hy_no_b⟩
  · have hva : v.count .a = 0 := List.count_eq_zero.mpr (fun h => by cases hv_d .a h)
    have hvc : v.count .c = 0 := List.count_eq_zero.mpr (fun h => by cases hv_d .c h)
    have hvd : v.count .d = v.length :=
      List.count_eq_length.mpr (fun ch hch => (hv_d ch hch).symm)
    have hya : y.count .a = 0 := List.count_eq_zero.mpr (fun h => (hy_no_ac .a h).1 rfl)
    have hyc : y.count .c = 0 := List.count_eq_zero.mpr (fun h => (hy_no_ac .c h).2 rfl)
    have hv0 : v.length = 0 := by omega
    have hyb : y.count .b = 0 := by omega
    have hyd : y.count .d = 0 := by omega
    have hy_ne : y ≠ [] := fun hy0 =>
      hvy_ne (by rw [List.eq_nil_of_length_eq_zero hv0, hy0]; rfl)
    rcases List.exists_mem_of_ne_nil y hy_ne with ⟨ch0, hch0⟩
    have hch0_all : ∀ ch ∈ y, ch = ch0 := fun ch hch => hy_mono ch hch ch0 hch0
    have hy_cnt : y.count ch0 = y.length :=
      List.count_eq_length.mpr (fun ch hch => (hch0_all ch hch).symm)
    have hylen : 0 < y.length := List.length_pos_of_ne_nil hy_ne
    cases ch0 with
    | a => exact (hy_no_ac .a hch0).1 rfl
    | c => exact (hy_no_ac .c hch0).2 rfl
    | b => omega
    | d => omega
    | e =>
      have hve : v.count .e = 0 := by rw [List.eq_nil_of_length_eq_zero hv0]; rfl
      have hvf : v.count .f = 0 := by rw [List.eq_nil_of_length_eq_zero hv0]; rfl
      have hyf : y.count .f = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .f h)
      omega
    | f =>
      have hve : v.count .e = 0 := by rw [List.eq_nil_of_length_eq_zero hv0]; rfl
      have hvf : v.count .f = 0 := by rw [List.eq_nil_of_length_eq_zero hv0]; rfl
      have hye : y.count .e = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .e h)
      omega
  · have hyb : y.count .b = 0 := List.count_eq_zero.mpr (fun h => by cases hy_e .b h)
    have hyf : y.count .f = 0 := List.count_eq_zero.mpr (fun h => by cases hy_e .f h)
    have hye : y.count .e = y.length :=
      List.count_eq_length.mpr (fun ch hch => (hy_e ch hch).symm)
    have hvb : v.count .b = 0 := List.count_eq_zero.mpr (fun h => (hv_no_bf .b h).1 rfl)
    have hvf : v.count .f = 0 := List.count_eq_zero.mpr (fun h => (hv_no_bf .f h).2 rfl)
    have hy0 : y.length = 0 := by omega
    have hva : v.count .a = 0 := by omega
    have hve : v.count .e = 0 := by omega
    have hv_ne : v ≠ [] := fun hv0 =>
      hvy_ne (by rw [hv0, List.eq_nil_of_length_eq_zero hy0]; rfl)
    rcases List.exists_mem_of_ne_nil v hv_ne with ⟨ch0, hch0⟩
    have hch0_all : ∀ ch ∈ v, ch = ch0 := fun ch hch => hv_mono ch hch ch0 hch0
    have hv_cnt : v.count ch0 = v.length :=
      List.count_eq_length.mpr (fun ch hch => (hch0_all ch hch).symm)
    have hvlen : 0 < v.length := List.length_pos_of_ne_nil hv_ne
    cases ch0 with
    | b => exact (hv_no_bf .b hch0).1 rfl
    | f => exact (hv_no_bf .f hch0).2 rfl
    | a => omega
    | e => omega
    | c =>
      have hyc : y.count .c = 0 := by rw [List.eq_nil_of_length_eq_zero hy0]; rfl
      have hyd : y.count .d = 0 := by rw [List.eq_nil_of_length_eq_zero hy0]; rfl
      have hvd : v.count .d = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .d h)
      omega
    | d =>
      have hyc : y.count .c = 0 := by rw [List.eq_nil_of_length_eq_zero hy0]; rfl
      have hyd : y.count .d = 0 := by rw [List.eq_nil_of_length_eq_zero hy0]; rfl
      have hvc : v.count .c = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .c h)
      omega
  · have hva : v.count .a = v.length :=
      List.count_eq_length.mpr (fun ch hch => (hv_a ch hch).symm)
    have hvb : v.count .b = 0 := List.count_eq_zero.mpr (fun h => by cases hv_a .b h)
    have hyb : y.count .b = 0 := List.count_eq_zero.mpr (fun h => hy_no_b .b h rfl)
    have hv0 : v.length = 0 := by omega
    have hya : y.count .a = 0 := by omega
    have hy_ne : y ≠ [] := fun hy0 =>
      hvy_ne (by rw [List.eq_nil_of_length_eq_zero hv0, hy0]; rfl)
    rcases List.exists_mem_of_ne_nil y hy_ne with ⟨ch0, hch0⟩
    have hch0_all : ∀ ch ∈ y, ch = ch0 := fun ch hch => hy_mono ch hch ch0 hch0
    have hy_cnt : y.count ch0 = y.length :=
      List.count_eq_length.mpr (fun ch hch => (hch0_all ch hch).symm)
    have hylen : 0 < y.length := List.length_pos_of_ne_nil hy_ne
    have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hv0
    subst hv_nil
    cases ch0 with
    | a => omega
    | b => exact hy_no_b .b hch0 rfl
    | c =>
      have hyd : y.count .d = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .d h)
      simp at hcd; omega
    | d =>
      have hyc : y.count .c = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .c h)
      simp at hcd; omega
    | e =>
      have hyf : y.count .f = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .f h)
      simp at hef; omega
    | f =>
      have hye : y.count .e = 0 := List.count_eq_zero.mpr (fun h => by cases hch0_all .e h)
      simp at hef; omega

/-- **Non-metalinearity separation theorem:** Any language `L` over `SixT` containing
`{a^p c^m d^m e^n f^n b^p | p, m, n ≥ 1}` and contained in
`{a^p c^m d^m e^n f^n b^p | p, m, n ≥ 0}` is not metalinear. -/
theorem not_isMetalinear_of_sixAlphabet {L : Language SixT}
    (hsub : ∀ p m n : ℕ, 1 ≤ p → 1 ≤ m → 1 ≤ n → sixWord p m n ∈ L)
    (hsup : ∀ w ∈ L, ∃ p m n : ℕ, w = sixWord p m n) : ¬ IsMetalinear L := by
  intro hmeta
  rcases isMetalinear_iff.mp hmeta with ⟨k, hk, hklin⟩
  rcases isKLinearLanguage_iff.mp hklin with ⟨N, G, hGk, hlang⟩
  rcases kLinear_decompose hGk with ⟨G_lin, starts, hlin, hstarts_len, hdecomp⟩
  set q := (lhsNonterminals G_lin).card
  set M := maxRuleLen G_lin
  set B := (q + 2) * M + 1
  set P := (k + 1) * B
  have hB_pos : 1 ≤ B := by omega
  have hP_pos : 1 ≤ P := by
    have : 1 * 1 ≤ (k + 1) * B := Nat.mul_le_mul (by omega) hB_pos
    simpa using this
  have hW_mem : sixWord P P P ∈ G.language := hlang ▸ hsub P P P hP_pos hP_pos hP_pos
  rcases (hdecomp (sixWord P P P)).mp hW_mem with ⟨ws, hws_mem, hder_ws⟩
  have hws_len : ws.length = k := hstarts_len ws hws_mem
  have hcf : G_lin.IsContextFree := by
    rw [GeneralGrammar.isContextFree_iff]
    intro r hr
    rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff).mp hlin r hr) with
      ⟨A, _, _, _, hl, _⟩
    exact GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
  rcases (cf_derives_list_nt_iff hcf ws (sixWord P P P)).mp hder_ws with
    ⟨ws_words, hww_len, hflat, hcomp_der⟩
  -- Helper: replacing component `i` with any `w'` derived by `G_lin` from `ws[i]` stays in `L`
  have hreplace : ∀ (i : ℕ) (hi : i < ws_words.length) (w' : List SixT),
      G_lin.Derives [.nonterminal (ws[i]'(by omega))] (w'.map Symbol.terminal) →
      (ws_words.take i).flatten ++ w' ++ (ws_words.drop (i + 1)).flatten ∈ L := by
    intro i hi w' hw'
    rw [← hlang, hdecomp]
    refine ⟨ws, hws_mem, (cf_derives_list_nt_iff hcf ws _).mpr ?_⟩
    let ws' := ws_words.set i w'
    refine ⟨ws', by simp [ws', hww_len], ?_, fun j hj => ?_⟩
    · have h1 : ws' = ws_words.take i ++ w' :: ws_words.drop (i + 1) :=
        List.set_eq_take_cons_drop w' hi
      rw [h1]; simp [List.flatten_append, List.append_assoc]
    · by_cases hji : j = i
      · subst hji; simpa [ws', List.getElem_set_self] using hw'
      · simpa [ws', List.getElem_set_ne (Ne.symm hji)] using hcomp_der j hj
  by_cases hboth : ∃ (i : ℕ) (hi : i < ws_words.length),
      SixT.a ∈ ws_words[i] ∧ SixT.b ∈ ws_words[i]
  · -- Case A: some component `i` contains both `a` and `b`
    rcases hboth with ⟨i, hi, ha_in, hb_in⟩
    set pre := (ws_words.take i).flatten
    set wᵢ := ws_words[i]
    set suf := (ws_words.drop (i + 1)).flatten
    have hsplit : pre ++ wᵢ ++ suf = sixWord P P P := by
      rw [← hflat]; exact (mem_flatten_split ws_words i hi).symm
    have hpwW := sixWord_pairwise P P P
    rw [← hsplit] at hpwW
    have hpre_a : ∀ ch ∈ pre, ch = .a := by
      intro ch hch
      have hle : ch.rank ≤ SixT.a.rank :=
        (List.pairwise_append.mp (List.pairwise_append.mp hpwW).1).2.2 ch hch .a ha_in
      cases ch <;> simp [SixT.rank] at hle ⊢
    have hsuf_b : ∀ ch ∈ suf, ch = .b := by
      intro ch hch
      have hle : SixT.b.rank ≤ ch.rank :=
        (List.pairwise_append.mp hpwW).2.2 .b (List.mem_append_right pre hb_in) ch hch
      cases ch <;> simp [SixT.rank] at hle ⊢
    have hpre_len : pre.length < P := by
      have hca : (pre ++ wᵢ ++ suf).count .a = P := by rw [hsplit]; exact (sixWord_counts P P P).1
      have h1 : pre.count .a = pre.length :=
        List.count_eq_length.mpr (fun ch hch => (hpre_a ch hch).symm)
      have h2 : 0 < wᵢ.count .a := List.count_pos_iff.mpr ha_in
      simp only [List.count_append] at hca; omega
    have hsuf_len : suf.length < P := by
      have hcb : (pre ++ wᵢ ++ suf).count .b = P := by rw [hsplit]; exact (sixWord_counts P P P).2.1
      have h1 : suf.count .b = suf.length :=
        List.count_eq_length.mpr (fun ch hch => (hsuf_b ch hch).symm)
      have h2 : 0 < wᵢ.count .b := List.count_pos_iff.mpr hb_in
      simp only [List.count_append] at hcb; omega
    set p₁ := P - pre.length
    set p₂ := P - suf.length
    have hwi_len : p₁ + 4 * P + p₂ = wᵢ.length := by
      have := congrArg List.length hsplit
      simp only [List.length_append, sixWord, List.length_replicate] at this
      omega
    have hP_ge_2B : 2 * B ≤ P := Nat.mul_le_mul_right B (by omega)
    have hP_hm : 2 * (q + 2) * M + 2 ≤ P := by
      have : 2 * B = 2 * (q + 2) * M + 2 := by
        unfold B; rw [Nat.mul_add, Nat.mul_assoc]
      omega
    have hder_wi : G_lin.Derives [.nonterminal (ws[i]'(hww_len ▸ hi))]
        (wᵢ.map Symbol.terminal) := hcomp_der i (hww_len ▸ hi)
    rcases linear_midpoint_pumping hlin hder_wi (p₁ := p₁) (p₂ := p₂) (m := P)
      hP_hm (by omega) with ⟨u, v, x, y, z, hwi_eq, hvy_ne, hmid, hder'⟩
    have hW'_mem := hreplace i hi _ hder'
    have hsplit' : pre ++ (u ++ v ++ x ++ y ++ z) ++ suf = sixWord P P P := by
      rwa [← hwi_eq]
    rcases hmid with ⟨hu_ge, huv_le⟩ | ⟨hz_ge, hyz_le⟩
    · -- `v` lies inside `d^P` (`[P + P, P + 2*P)` in `sixWord P P P`), `y` has no `a` or `c`
      have hv_d : ∀ ch ∈ v, ch = .d := by
        intro ch hch
        rcases List.mem_iff_getElem.mp hch with ⟨idx, hidx, rfl⟩
        have hpos : pre.length + u.length + idx < (sixWord P P P).length := by
          rw [← hsplit']; simp only [List.length_append]; omega
        have hget : (sixWord P P P)[pre.length + u.length + idx] = v[idx] := by
          have h1 := congrArg (·[pre.length + u.length + idx]?) hsplit'
          rw [List.getElem?_eq_getElem hpos] at h1
          have h2 : (pre ++ (u ++ v ++ x ++ y ++ z) ++ suf)[pre.length + u.length + idx]? =
              some v[idx] := by
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by omega),
              show pre.length + u.length + idx - pre.length = u.length + idx by omega,
              List.getElem?_append_right (by omega),
              show u.length + idx - u.length = idx by omega,
              List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
          rw [h2] at h1
          exact (Option.some.inj h1).symm
        rw [← hget]
        have hidx_bounds : 2 * P ≤ pre.length + u.length + idx ∧
            pre.length + u.length + idx < 3 * P := by
          simp only [List.length_append] at huv_le; omega
        have hopt : (sixWord P P P)[pre.length + u.length + idx]? = some SixT.d := by
          unfold sixWord
          simp only [List.append_assoc]
          rw [List.getElem?_append_right (by simp; omega),
            List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
          simp [show pre.length + u.length + idx - P - P < P by omega]
        rw [List.getElem?_eq_getElem hpos] at hopt
        exact Option.some.inj hopt
      have hy_no_ac : ∀ ch ∈ y, ch ≠ .a ∧ ch ≠ .c := by
        intro ch hch
        rcases List.mem_iff_getElem.mp hch with ⟨idx, hidx, rfl⟩
        have hpos : pre.length + u.length + v.length + x.length + idx < (sixWord P P P).length := by
          rw [← hsplit']; simp only [List.length_append]; omega
        have hget : (sixWord P P P)[pre.length + u.length + v.length + x.length + idx] =
            y[idx] := by
          have h1 := congrArg (·[pre.length + u.length + v.length + x.length + idx]?) hsplit'
          rw [List.getElem?_eq_getElem hpos] at h1
          have h2 : (pre ++ (u ++ v ++ x ++ y ++ z) ++ suf)[
              pre.length + u.length + v.length + x.length + idx]? = some y[idx] := by
            rw [List.append_assoc pre _ suf, List.getElem?_append_right (by omega),
              show pre.length + u.length + v.length + x.length + idx - pre.length =
                (u ++ v ++ x).length + idx by simp only [List.length_append]; omega,
              List.append_assoc (u ++ v ++ x) y z, List.append_assoc (u ++ v ++ x) (y ++ z) suf,
              List.getElem?_append_right (by omega),
              show (u ++ v ++ x).length + idx - (u ++ v ++ x).length = idx by omega,
              List.append_assoc y z suf, List.getElem?_append_left hidx,
              List.getElem?_eq_getElem hidx]
          rw [h2] at h1
          exact (Option.some.inj h1).symm
        rw [← hget]
        have hge2P : 2 * P ≤ pre.length + u.length + v.length + x.length + idx := by omega
        have hmem_drop : (sixWord P P P)[pre.length + u.length + v.length + x.length + idx] ∈
            (sixWord P P P).drop (2 * P) := by
          have heq_idx : (sixWord P P P)[pre.length + u.length + v.length + x.length + idx] =
              ((sixWord P P P).drop (2 * P))[
                pre.length + u.length + v.length + x.length + idx - 2 * P]'(by simp; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [heq_idx]; exact List.getElem_mem _
        have hdrop2P : (sixWord P P P).drop (2 * P) =
            List.replicate P .d ++ List.replicate P .e ++ List.replicate P .f ++
              List.replicate P .b := by
          unfold sixWord
          simp only [List.append_assoc]
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
            List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
          simp [show 2 * P - P - P = 0 by omega]
        rw [hdrop2P] at hmem_drop
        simp only [List.mem_append, List.mem_replicate] at hmem_drop
        rcases hmem_drop with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> (rw [h]; decide)
      exact balanced_pumped_contradiction hsplit' (hsup _ hW'_mem) hvy_ne (Or.inl ⟨hv_d, hy_no_ac⟩)
    · -- `y` lies inside `e^P` (`[3*P, 4*P)` in `sixWord P P P`), `v` has no `b` or `f`
      have hlen_tot : pre.length + (u.length + v.length + x.length + y.length + z.length) +
          suf.length = 6 * P := by
        have := congrArg List.length hsplit'
        simp only [List.length_append, sixWord, List.length_replicate] at this; omega
      have hy_e : ∀ ch ∈ y, ch = .e := by
        intro ch hch
        rcases List.mem_iff_getElem.mp hch with ⟨idx, hidx, rfl⟩
        have hpos : pre.length + u.length + v.length + x.length + idx < (sixWord P P P).length := by
          rw [← hsplit']; simp only [List.length_append]; omega
        have hget : (sixWord P P P)[pre.length + u.length + v.length + x.length + idx] =
            y[idx] := by
          have h1 := congrArg (·[pre.length + u.length + v.length + x.length + idx]?) hsplit'
          rw [List.getElem?_eq_getElem hpos] at h1
          have h2 : (pre ++ (u ++ v ++ x ++ y ++ z) ++ suf)[
              pre.length + u.length + v.length + x.length + idx]? = some y[idx] := by
            rw [List.append_assoc pre _ suf, List.getElem?_append_right (by omega),
              show pre.length + u.length + v.length + x.length + idx - pre.length =
                (u ++ v ++ x).length + idx by simp only [List.length_append]; omega,
              List.append_assoc (u ++ v ++ x) y z, List.append_assoc (u ++ v ++ x) (y ++ z) suf,
              List.getElem?_append_right (by omega),
              show (u ++ v ++ x).length + idx - (u ++ v ++ x).length = idx by omega,
              List.append_assoc y z suf, List.getElem?_append_left hidx,
              List.getElem?_eq_getElem hidx]
          rw [h2] at h1
          exact (Option.some.inj h1).symm
        rw [← hget]
        have hidx_bounds : 3 * P ≤ pre.length + u.length + v.length + x.length + idx ∧
            pre.length + u.length + v.length + x.length + idx < 4 * P := by
          simp only [List.length_append] at hyz_le; omega
        have hopt : (sixWord P P P)[pre.length + u.length + v.length + x.length + idx]? =
            some SixT.e := by
          unfold sixWord
          simp only [List.append_assoc]
          rw [List.getElem?_append_right (by simp; omega),
            List.getElem?_append_right (by simp; omega),
            List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
          simp [show pre.length + u.length + v.length + x.length + idx - P - P - P < P by omega]
        rw [List.getElem?_eq_getElem hpos] at hopt
        exact Option.some.inj hopt
      have hv_no_bf : ∀ ch ∈ v, ch ≠ .b ∧ ch ≠ .f := by
        intro ch hch
        rcases List.mem_iff_getElem.mp hch with ⟨idx, hidx, rfl⟩
        have hpos : pre.length + u.length + idx < (sixWord P P P).length := by
          rw [← hsplit']; simp only [List.length_append]; omega
        have hget : (sixWord P P P)[pre.length + u.length + idx] = v[idx] := by
          have h1 := congrArg (·[pre.length + u.length + idx]?) hsplit'
          rw [List.getElem?_eq_getElem hpos] at h1
          have h2 : (pre ++ (u ++ v ++ x ++ y ++ z) ++ suf)[pre.length + u.length + idx]? =
              some v[idx] := by
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by omega),
              show pre.length + u.length + idx - pre.length = u.length + idx by omega,
              List.getElem?_append_right (by omega),
              show u.length + idx - u.length = idx by omega,
              List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
          rw [h2] at h1
          exact (Option.some.inj h1).symm
        rw [← hget]
        have hlt4P : pre.length + u.length + idx < 4 * P := by omega
        have hmem_take : (sixWord P P P)[pre.length + u.length + idx] ∈
            (sixWord P P P).take (4 * P) := by
          have := List.getElem_mem (l := (sixWord P P P).take (4 * P))
            (n := pre.length + u.length + idx) (by simp [sixWord]; omega)
          rwa [List.getElem_take] at this
        have htake4P : (sixWord P P P).take (4 * P) =
            List.replicate P .a ++ List.replicate P .c ++ List.replicate P .d ++
              List.replicate P .e := by
          unfold sixWord
          rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
            List.take_of_length_le (by simp; omega)]
        rw [htake4P] at hmem_take
        simp only [List.mem_append, List.mem_replicate] at hmem_take
        rcases hmem_take with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> (rw [h]; decide)
      exact balanced_pumped_contradiction hsplit' (hsup _ hW'_mem) hvy_ne
        (Or.inr (Or.inl ⟨hy_e, hv_no_bf⟩))
  · -- Case B: no component contains both `a` and `b`
    push Not at hboth
    have hsum_a : (ws_words.map fun w => w.count .a).sum = P := by
      have h1 : ∀ (l : List (List SixT)), (l.map fun w => w.count .a).sum = l.flatten.count .a := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp [List.count_append, ih]
      rw [h1, hflat]
      exact (sixWord_counts P P P).1
    have hlt_sum : k * B < (ws_words.map fun w => w.count .a).sum := by
      rw [hsum_a]; unfold P; rw [Nat.succ_mul]; omega
    rcases exists_component_of_sum_gt ws_words (by omega) hlt_sum with ⟨i, hi, ha_big⟩
    set pre := (ws_words.take i).flatten
    set wᵢ := ws_words[i]
    set suf := (ws_words.drop (i + 1)).flatten
    have hsplit : pre ++ wᵢ ++ suf = sixWord P P P := by
      rw [← hflat]; exact (mem_flatten_split ws_words i hi).symm
    have ha_in : SixT.a ∈ wᵢ := List.count_pos_iff.mp (by omega)
    have hb_not_in : SixT.b ∉ wᵢ := hboth i hi ha_in
    have hwi_len_gt : q * M + M < wᵢ.length := by
      have hle : wᵢ.count .a ≤ wᵢ.length := List.count_le_length
      have : q * M + M ≤ B := by
        have : (q + 2) * M = q * M + 2 * M := by rw [Nat.add_mul]
        omega
      omega
    have hder_wi : G_lin.Derives [.nonterminal (ws[i]'(hww_len ▸ hi))]
        (wᵢ.map Symbol.terminal) := hcomp_der i (hww_len ▸ hi)
    rcases linear_outer_pumping hlin hder_wi hwi_len_gt with
      ⟨u, v, x, y, z, hwi_eq, hvy_ne, huv_le, _, hder'⟩
    change (u ++ v).length ≤ q * M at huv_le
    have hW'_mem := hreplace i hi _ hder'
    have hsplit' : pre ++ (u ++ v ++ x ++ y ++ z) ++ suf = sixWord P P P := by
      rwa [← hwi_eq]
    have hpw_wi : wᵢ.Pairwise (fun x₁ x₂ => x₁.rank ≤ x₂.rank) :=
      pairwise_sub_of_append (hsplit ▸ sixWord_pairwise P P P)
    have hv_a : ∀ ch ∈ v, ch = .a := by
      intro ch hch
      rcases List.mem_iff_getElem.mp hch with ⟨idx, hidx, rfl⟩
      have hpos : u.length + idx < wᵢ.length := by
        rw [hwi_eq]; simp only [List.length_append]; omega
      have hget : wᵢ[u.length + idx] = v[idx] := by
        have h1 := congrArg (·[u.length + idx]?) hwi_eq
        simp only [List.append_assoc] at h1
        rw [List.getElem?_eq_getElem hpos, List.getElem?_append_right (by omega),
          show u.length + idx - u.length = idx by omega,
          List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx] at h1
        exact Option.some.inj h1
      rw [← hget]
      by_contra hne
      have hdrop_no_a : SixT.a ∉ wᵢ.drop (u.length + idx) := by
        intro ha_drop
        rcases List.mem_iff_getElem.mp ha_drop with ⟨j, hj, hja⟩
        rw [List.getElem_drop] at hja
        by_cases hj0 : j = 0
        · subst hj0; simp only [add_zero] at hja; exact hne hja
        · have hlt_j : u.length + idx < u.length + idx + j := by omega
          have hle_r := List.pairwise_iff_getElem.mp hpw_wi (u.length + idx) (u.length + idx + j)
            hpos (by simp at hj; omega) hlt_j
          rw [hja] at hle_r
          cases hch' : wᵢ[u.length + idx] <;> simp [SixT.rank, hch'] at hle_r hne
      have hcnt_le : wᵢ.count .a ≤ u.length + idx := by
        have hsp := (List.take_append_drop (u.length + idx) wᵢ).symm
        have hca_sp := congrArg (List.count SixT.a) hsp
        rw [List.count_append, List.count_eq_zero.mpr hdrop_no_a, add_zero] at hca_sp
        rw [hca_sp]
        exact (List.count_le_length).trans (List.length_take_le _ _)
      simp only [List.length_append] at huv_le
      have : (q + 2) * M = q * M + 2 * M := by rw [Nat.add_mul]
      omega
    have hy_no_b : ∀ ch ∈ y, ch ≠ .b := by
      intro ch hch heq
      subst heq
      apply hb_not_in
      rw [hwi_eq]
      exact List.mem_append_left z (List.mem_append_right (u ++ v ++ x) hch)
    exact balanced_pumped_contradiction hsplit' (hsup _ hW'_mem) hvy_ne
      (Or.inr (Or.inr ⟨hv_a, hy_no_b⟩))

/-! ### Non-regularity of `{a^n b^n | n ≥ 1}` via DFA pigeonhole -/

/-- Binary terminal alphabet `{a, b}` for `{a^n b^n | n ≥ 1}`. -/
inductive BinT : Type
  | a | b
  deriving DecidableEq

/-- `BinT` is finite (`2` symbols). -/
instance instFintypeBinT : Fintype BinT where
  elems := {.a, .b}
  complete := fun x => by cases x <;> simp

/-- The context-free non-regular language `L_ab = {a^n b^n | n ≥ 1}`. -/
def langAnBn : Language BinT :=
  {w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n .a ++ List.replicate n .b}

/-- Membership characterization for `langAnBn`. -/
theorem mem_langAnBn_iff (w : List BinT) :
    w ∈ langAnBn ↔ ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n .a ++ List.replicate n .b := by rfl

/-- `L_ab = {a^n b^n | n ≥ 1}` is not regular (`¬ langAnBn.IsRegular`). -/
theorem not_isRegular_anbn : ¬ langAnBn.IsRegular := by
  rintro ⟨σ, hfin, M, hacc⟩
  let : Fintype σ := Fintype.ofFinite σ
  let f : Fin (Fintype.card σ + 1) → σ := fun i => M.eval (List.replicate (i.1 + 1) .a)
  have hlt : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨i, j, hij, hfeq⟩
  have hmem_i : List.replicate (i.1 + 1) BinT.a ++ List.replicate (i.1 + 1) .b ∈ M.accepts := by
    rw [hacc]; exact ⟨i.1 + 1, by omega, rfl⟩
  have hmem_j : List.replicate (j.1 + 1) BinT.a ++ List.replicate (i.1 + 1) .b ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hmem_i ⊢
    change M.evalFrom (f j) (List.replicate (i.1 + 1) .b) ∈ M.accept
    rw [← hfeq]
    exact hmem_i
  rw [hacc] at hmem_j
  rcases hmem_j with ⟨n, _, heq⟩
  have hca := congrArg (List.count BinT.a) heq
  have hcb := congrArg (List.count BinT.b) heq
  simp [List.count_append, List.count_replicate] at hca hcb
  exact hij (Fin.ext (by omega))

end Papers.arxiv_2409_06972

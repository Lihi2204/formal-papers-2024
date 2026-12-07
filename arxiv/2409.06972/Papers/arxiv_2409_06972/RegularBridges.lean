module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972v1, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2409_06972.Grammars
import Mathlib.Computability.EpsilonNFA
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Bridges Between General Grammars, Context-Free Grammars, and Regular Languages

This module connects the `GeneralGrammar` representation in `Grammars.lean` to Mathlib's
canonical `ContextFreeGrammar`, `Language.IsContextFree`, `DFA`, and `Language.IsRegular`.

## Main results

* `isContextFree_iff_exists_contextFree_generalGrammar`: exact equivalence with Mathlib's
  `Language.IsContextFree`.
* `GeneralGrammar.IsRightLinear.isRegular_language`: every right-linear general grammar
  generates a `Language.IsRegular` language (via `εNFA` → `NFA` → `DFA`).
* `GeneralGrammar.exists_rightLinear_generalGrammar_of_isRegular` and
  `GeneralGrammar.exists_propagating_rightLinear_generalGrammar_of_isRegular`: DFA-to-right-linear
  grammar constructions over finite alphabets.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

namespace GeneralGrammar

variable {T : Type u} {N : Type v}

/-! ### Bridge to Mathlib's `ContextFreeGrammar` -/

/-- Convert a Mathlib `ContextFreeGrammar` into a context-free `GeneralGrammar`. -/
noncomputable def ofContextFreeGrammar (g : ContextFreeGrammar T) :
    GeneralGrammar T g.NT := by
  classical
  exact
    { initial := g.initial
      rules := g.rules.image fun r =>
        { lhs := [.nonterminal r.input]
          rhs := r.output
          lhs_has_nonterminal := ⟨r.input, by simp⟩ } }

/-- The `GeneralGrammar` built from a `ContextFreeGrammar` is context-free. -/
theorem isContextFree_ofContextFreeGrammar (g : ContextFreeGrammar T) :
    (ofContextFreeGrammar g).IsContextFree := by
  classical
  rw [isContextFree_iff]
  intro r hr
  simp only [ofContextFreeGrammar, Finset.mem_image] at hr
  rcases hr with ⟨r', _, rfl⟩
  exact GeneralRule.isContextFree_iff.mpr ⟨r'.input, rfl⟩

/-- `ofContextFreeGrammar` preserves the generated language. -/
theorem language_ofContextFreeGrammar (g : ContextFreeGrammar T) :
    (ofContextFreeGrammar g).language = g.language := by
  classical
  have hprod : ∀ u v, (ofContextFreeGrammar g).Produces u v ↔ g.Produces u v := by
    intro u v
    rw [produces_iff]
    constructor
    · rintro ⟨r, hr, hrw⟩
      rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
      simp only [ofContextFreeGrammar, Finset.mem_image] at hr
      rcases hr with ⟨r', hr', rfl⟩
      exact ⟨r', hr', ContextFreeRule.rewrites_of_exists_parts r' p q⟩
    · rintro ⟨r', hr', hrw⟩
      rcases hrw.exists_parts with ⟨p, q, rfl, rfl⟩
      refine ⟨⟨[.nonterminal r'.input], r'.output, ⟨r'.input, by simp⟩⟩, ?_,
        GeneralRule.rewrites_iff.mpr ⟨p, q, rfl, rfl⟩⟩
      simp only [ofContextFreeGrammar, Finset.mem_image]
      exact ⟨r', hr', rfl⟩
  ext w
  rw [mem_language_iff, derives_iff, ContextFreeGrammar.mem_language_iff]
  have hinit : (ofContextFreeGrammar g).initial = g.initial := rfl
  rw [hinit]
  have hrel : (ofContextFreeGrammar g).Produces = g.Produces := by
    funext u v
    exact propext (hprod u v)
  rw [hrel]

/-- Every context-free `GeneralGrammar` generates a `Language.IsContextFree` language. -/
theorem IsContextFree.isContextFree_language {G : GeneralGrammar T N}
    (hcf : G.IsContextFree) : G.language.IsContextFree := by
  classical
  rcases G.exists_fin_equiv with ⟨n, G', _, hlang, _, hrules⟩
  have hcf' : G'.IsContextFree := by
    rw [isContextFree_iff]
    intro r' hr'
    rcases hrules r' hr' with ⟨r, hr, f, _, rfl⟩
    exact ((isContextFree_iff.mp hcf) r hr).mapNT f
  let toCFR : GeneralRule T (Fin n) → Option (ContextFreeRule T (Fin n)) := fun r =>
    match r.lhs with
    | [.nonterminal A] => some ⟨A, r.rhs⟩
    | _ => none
  let g : ContextFreeGrammar T :=
    { NT := Fin n
      initial := G'.initial
      rules := G'.rules.biUnion fun r =>
        match toCFR r with
        | some cr => {cr}
        | none => ∅ }
  have hprod : ∀ u v, G'.Produces u v ↔ g.Produces u v := by
    intro u v
    rw [produces_iff]
    constructor
    · rintro ⟨r, hr, hrw⟩
      rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
      rcases GeneralRule.isContextFree_iff.mp ((isContextFree_iff.mp hcf') r hr) with ⟨A, hl⟩
      refine ⟨⟨A, r.rhs⟩, ?_, ?_⟩
      · simp only [g, Finset.mem_biUnion]
        exact ⟨r, hr, by simp [toCFR, hl]⟩
      · rw [hl]
        exact ContextFreeRule.rewrites_of_exists_parts ⟨A, r.rhs⟩ p q
    · rintro ⟨cr, hcr, hrw⟩
      simp only [g, Finset.mem_biUnion] at hcr
      rcases hcr with ⟨r, hr, hmem⟩
      rcases GeneralRule.isContextFree_iff.mp ((isContextFree_iff.mp hcf') r hr) with ⟨A, hl⟩
      simp only [toCFR, hl, Finset.mem_singleton] at hmem
      subst hmem
      rcases hrw.exists_parts with ⟨p, q, rfl, rfl⟩
      exact ⟨r, hr, GeneralRule.rewrites_iff.mpr ⟨p, q, by simp [hl], rfl⟩⟩
  refine ⟨g, ?_⟩
  rw [← hlang]
  ext w
  rw [mem_language_iff, derives_iff, ContextFreeGrammar.mem_language_iff]
  have hrel : G'.Produces = g.Produces := by
    funext u v
    exact propext (hprod u v)
  rw [hrel]

/-- Exact characterization of Mathlib's `Language.IsContextFree` via `GeneralGrammar`. -/
theorem isContextFree_iff_exists_contextFree_generalGrammar (L : Language T) :
    L.IsContextFree ↔
      ∃ (N : Type) (G : GeneralGrammar T N), G.IsContextFree ∧ G.language = L := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.NT, ofContextFreeGrammar g, isContextFree_ofContextFreeGrammar g,
      language_ofContextFreeGrammar g⟩
  · rintro ⟨N, G, hcf, rfl⟩
    exact hcf.isContextFree_language

/-! ### Bridge between right-linear grammars and `Language.IsRegular` -/

private inductive RightLinearState (G : GeneralGrammar T N) where
  | nt (A : {A // A ∈ G.activeNT})
  | mid (r : {r // r ∈ G.rules}) (i : Fin (r.val.rhs.length + 1))
  | accept

private noncomputable instance instFintypeRightLinearState (G : GeneralGrammar T N) :
    Fintype (RightLinearState G) := by
  classical
  let e : RightLinearState G ≃
      ({A // A ∈ G.activeNT} ⊕
        (Σ r : {r // r ∈ G.rules}, Fin (r.val.rhs.length + 1))) ⊕ Unit :=
    { toFun
        | .nt A => .inl (.inl A)
        | .mid r i => .inl (.inr ⟨r, i⟩)
        | .accept => .inr ()
      invFun
        | .inl (.inl A) => .nt A
        | .inl (.inr ⟨r, i⟩) => .mid r i
        | .inr () => .accept
      left_inv := by rintro (A | ⟨r, i⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro ((A | ⟨r, i⟩) | ⟨⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def rightLinearENFA (G : GeneralGrammar T N) :
    εNFA T (RightLinearState G) where
  start := {.nt ⟨G.initial, G.initial_mem_activeNT⟩}
  accept := {.accept}
  step s a :=
    match s, a with
    | .nt A, none =>
        {s' | ∃ (r : {r // r ∈ G.rules}),
          r.val.lhs = [.nonterminal A.val] ∧ s' = .mid r ⟨0, Nat.zero_lt_succ _⟩}
    | .mid r i, some c =>
        {s' | ∃ (h : i.val < r.val.rhs.length),
          r.val.rhs[i.val]'h = .terminal c ∧
          s' = .mid r ⟨i.val + 1, Nat.succ_lt_succ h⟩}
    | .mid r i, none =>
        {s' | (i.val = r.val.rhs.length ∧ s' = .accept) ∨
          (∃ (h : i.val < r.val.rhs.length) (B : N) (hB : B ∈ G.activeNT),
            i.val + 1 = r.val.rhs.length ∧
            r.val.rhs[i.val]'h = .nonterminal B ∧
            s' = .nt ⟨B, hB⟩)}
    | _, _ => ∅

private theorem reduceOption_nil' : ([] : List (Option T)).reduceOption = [] := rfl

private theorem reduceOption_cons_none' (xs : List (Option T)) :
    (none :: xs).reduceOption = xs.reduceOption := rfl

private theorem reduceOption_cons_some' (a : T) (xs : List (Option T)) :
    (some a :: xs).reduceOption = a :: xs.reduceOption := rfl

private theorem reduceOption_append' (xs ys : List (Option T)) :
    (xs ++ ys).reduceOption = xs.reduceOption ++ ys.reduceOption := by
  induction xs with
  | nil => rfl
  | cons o xs ih => cases o <;> simp [reduceOption_cons_none', reduceOption_cons_some', ih]

private theorem rightLinearENFA_mid_path_of_terminals {G : GeneralGrammar T N}
    (r : {r // r ∈ G.rules}) (x : List T) (E : Option N)
    (hrhs : r.val.rhs = x.map Symbol.terminal ++ (E.map Symbol.nonterminal).toList) :
    ∀ (k : ℕ) (_ : k ≤ x.length),
      ∃ x' : List (Option T), x'.reduceOption = x.drop k ∧
        (rightLinearENFA G).IsPath
          (.mid r ⟨k, by rw [hrhs]; simp; omega⟩)
          (.mid r ⟨x.length, by rw [hrhs]; simp; omega⟩) x' := by
  intro k hk
  induction h : x.length - k generalizing k with
  | zero =>
    have hkeq : k = x.length := by omega
    subst hkeq
    exact ⟨[], by simp [reduceOption_nil'], .nil _⟩
  | succ d ih =>
    have hlt : k < x.length := by omega
    have hlt_rhs : k < r.val.rhs.length := by rw [hrhs]; simp; omega
    have hget : r.val.rhs[k]'hlt_rhs = .terminal (x[k]'hlt) := by
      simp [hrhs, List.getElem_append_left, hlt]
    have hstep :
        RightLinearState.mid r ⟨k + 1, Nat.succ_lt_succ hlt_rhs⟩ ∈
          (rightLinearENFA G).step (.mid r ⟨k, Nat.lt_succ_of_lt hlt_rhs⟩) (some (x[k]'hlt)) :=
      ⟨hlt_rhs, hget, rfl⟩
    rcases ih (k + 1) (by omega) (by omega) with ⟨x', hx', hpath⟩
    refine ⟨some (x[k]'hlt) :: x', ?_, .cons _ _ _ _ _ hstep hpath⟩
    rw [reduceOption_cons_some', hx', ← List.drop_eq_getElem_cons hlt]

private theorem rightLinearENFA_path_of_derivesN {G : GeneralGrammar T N}
    (hrl : G.IsRightLinear) :
    ∀ (n : ℕ) {A : N} (_ : A ∈ G.activeNT) {w : List T},
      G.DerivesN n [.nonterminal A] (w.map Symbol.terminal) →
      ∃ x' : List (Option T), x'.reduceOption = w ∧
        (rightLinearENFA G).IsPath (.nt ⟨A, ‹_›⟩) .accept x' := by
  intro n
  induction n with
  | zero =>
    intro A _ w hn
    exfalso
    have heq : ([.nonterminal A] : List (Symbol T N)) = w.map Symbol.terminal := by
      have h0 : ∀ u v, G.DerivesN 0 u v → u = v := by
        intro u v h
        cases h
        rfl
      exact h0 _ _ hn
    have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by
      rw [← heq]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, hc⟩
    cases hc
  | succ m ih =>
    intro A hA w hn
    rcases derivesN_succ_head_iff.mp hn with ⟨v, hprod, hrem⟩
    rcases produces_iff.mp hprod with ⟨r, hr, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, heq, rfl⟩
    rcases GeneralRule.isRightLinearRule_iff.mp ((isRightLinear_iff.mp hrl) r hr) with
      ⟨A', x, E, hl, hrhs⟩
    have hpq : p = [] ∧ q = [] ∧ A = A' := by
      rw [hl] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at hlen
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0
      simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true,
        Symbol.nonterminal.injEq] at heq
      exact ⟨rfl, rfl, heq⟩
    rcases hpq with ⟨rfl, rfl, rfl⟩
    simp only [List.nil_append, List.append_nil] at hrem
    have hstep0 : RightLinearState.mid ⟨r, hr⟩ ⟨0, Nat.zero_lt_succ _⟩ ∈
        (rightLinearENFA G).step (.nt ⟨A, hA⟩) none := ⟨⟨r, hr⟩, hl, rfl⟩
    rcases rightLinearENFA_mid_path_of_terminals ⟨r, hr⟩ x E hrhs 0 (Nat.zero_le _) with
      ⟨x₁, hx₁, hp₁⟩
    simp only [List.drop_zero] at hx₁
    cases E with
    | none =>
      simp only [Option.map_none, Option.toList_none, List.append_nil] at hrhs
      rw [hrhs] at hrem
      have hder_eq := (G.derives_map_terminal_iff x (w.map Symbol.terminal)).mp
        ((G.derives_iff_exists_derivesN _ _).mpr ⟨m, hrem⟩)
      have hwx : x = w :=
        (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hder_eq).symm
      subst hwx
      have hstep_end : RightLinearState.accept ∈
          (rightLinearENFA G).step (.mid ⟨r, hr⟩ ⟨x.length, by rw [hrhs]; simp⟩) none :=
        Or.inl ⟨by simp [hrhs], rfl⟩
      refine ⟨none :: x₁ ++ [none], ?_, ?_⟩
      · simp [reduceOption_cons_none', reduceOption_append', reduceOption_nil', hx₁]
      · exact .cons _ _ _ _ _ hstep0
          ((εNFA.isPath_append (M := rightLinearENFA G)).mpr
            ⟨_, hp₁, .cons _ _ _ _ _ hstep_end (.nil _)⟩)
    | some B =>
      simp only [Option.map_some, Option.toList_some] at hrhs
      have hB : B ∈ G.activeNT := G.mem_activeNT_of_rhs hr (by rw [hrhs]; simp)
      have hstep_split : ∀ a b,
          G.Produces (x.map Symbol.terminal ++ a) b →
          ∃ b', b = x.map Symbol.terminal ++ b' ∧ G.Produces a b' := by
        intro a b hpr
        rcases produces_iff.mp hpr with ⟨r₂, hr₂, hrw₂⟩
        rcases GeneralRule.rewrites_iff.mp hrw₂ with ⟨p₂, q₂, heq₂, rfl⟩
        rcases GeneralRule.isRightLinearRule_iff.mp ((isRightLinear_iff.mp hrl) r₂ hr₂) with
          ⟨A₂, _, _, hl₂, _⟩
        have hx_le : x.length ≤ p₂.length := by
          by_contra hlt
          push Not at hlt
          have hL := congrArg (fun l => l[p₂.length]?) heq₂
          rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)] at hL
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, hl₂] at hL
          simp at hL
        have hp_split : p₂ = x.map Symbol.terminal ++ p₂.drop x.length := by
          have := congrArg (List.take x.length) heq₂
          rw [List.take_left' (by simp), List.append_assoc,
              List.take_append_of_le_length hx_le] at this
          conv_lhs => rw [← List.take_append_drop x.length p₂, ← this]
        have ha_eq : a = p₂.drop x.length ++ r₂.lhs ++ q₂ := by
          have heq₂' := heq₂
          rw [hp_split, List.append_assoc, List.append_assoc] at heq₂'
          simpa [List.append_assoc] using List.append_cancel_left heq₂'
        refine ⟨p₂.drop x.length ++ r₂.rhs ++ q₂, ?_,
          produces_iff.mpr ⟨r₂, hr₂, GeneralRule.rewrites_iff.mpr
            ⟨p₂.drop x.length, q₂, ha_eq, rfl⟩⟩⟩
        rw [hp_split]
        simp [List.append_assoc]
      have hall : ∀ k a b, G.DerivesN k (x.map Symbol.terminal ++ a) b →
          ∃ b', b = x.map Symbol.terminal ++ b' ∧ G.DerivesN k a b' := by
        intro k a b hdk
        generalize hu0 : x.map Symbol.terminal ++ a = s0 at hdk
        induction hdk generalizing a with
        | zero _ => exact ⟨a, hu0.symm, .zero _⟩
        | succ _ hstep ih2 =>
          rcases ih2 a hu0 with ⟨b', rfl, hb'⟩
          rcases hstep_split b' _ hstep with ⟨b'', rfl, hb''⟩
          exact ⟨b'', rfl, .succ hb' hb''⟩
      rw [hrhs] at hrem
      rcases hall m [.nonterminal B] (w.map Symbol.terminal) hrem with ⟨b', hbeq, hdb'⟩
      have htx : w.take x.length = x := by
        have := congrArg (List.take x.length) hbeq
        rw [List.take_left' (by simp), ← List.map_take] at this
        exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) this
      have hw_split : w = x ++ w.drop x.length := by
        conv_lhs => rw [← List.take_append_drop x.length w, htx]
      have hb'_eq : b' = (w.drop x.length).map Symbol.terminal := by
        have hbeq' := hbeq
        rw [hw_split, List.map_append] at hbeq'
        exact (List.append_cancel_left hbeq').symm
      rcases ih hB (hb'_eq ▸ hdb') with ⟨x₂, hx₂, hp₂⟩
      have hlt_rhs : x.length < r.rhs.length := by rw [hrhs]; simp
      have hstep_mid :
          RightLinearState.nt ⟨B, hB⟩ ∈
            (rightLinearENFA G).step (.mid ⟨r, hr⟩ ⟨x.length, Nat.lt_succ_of_lt hlt_rhs⟩) none :=
        Or.inr ⟨hlt_rhs, B, hB, by simp [hrhs], by simp [hrhs], rfl⟩
      refine ⟨none :: x₁ ++ (none :: x₂), ?_, ?_⟩
      · rw [hw_split]
        simp [reduceOption_cons_none', reduceOption_append', hx₁, hx₂]
      · exact .cons _ _ _ _ _ hstep0
          ((εNFA.isPath_append (M := rightLinearENFA G)).mpr
            ⟨_, hp₁, .cons _ _ _ _ _ hstep_mid hp₂⟩)

private theorem derives_of_rightLinearENFA_path {G : GeneralGrammar T N} :
    ∀ (x' : List (Option T)) (s : RightLinearState G),
      (rightLinearENFA G).IsPath s .accept x' →
      (∀ (A : {A // A ∈ G.activeNT}), s = .nt A →
        G.Derives [.nonterminal A.val] (x'.reduceOption.map Symbol.terminal)) ∧
      (∀ (r : {r // r ∈ G.rules}) (i : Fin (r.val.rhs.length + 1)), s = .mid r i →
        G.Derives (r.val.rhs.drop i.val) (x'.reduceOption.map Symbol.terminal)) := by
  intro x'
  induction x' with
  | nil =>
    intro s hp
    have hs : s = .accept := (εNFA.isPath_nil (M := rightLinearENFA G)).mp hp
    subst hs
    refine ⟨?_, ?_⟩
    · intro A h; cases h
    · intro r i h; cases h
  | cons a xs ih =>
    intro s hp
    cases hp with
    | cons t _ _ _ _ hstep hrest =>
      rcases ih t hrest with ⟨ih_nt, ih_mid⟩
      constructor
      · intro A hs
        subst hs
        cases a with
        | some c => simp [rightLinearENFA] at hstep
        | none =>
          rcases hstep with ⟨r, hl, rfl⟩
          have hmid := ih_mid r ⟨0, Nat.zero_lt_succ _⟩ rfl
          simp only [List.drop_zero] at hmid
          have hprod : G.Produces [.nonterminal A.val] r.val.rhs :=
            produces_iff.mpr ⟨r.val, r.property,
              GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl], by simp⟩⟩
          simpa [reduceOption_cons_none'] using hprod.head hmid
      · intro r i hs
        subst hs
        cases a with
        | some c =>
          rcases hstep with ⟨h, hget, rfl⟩
          have hmid := ih_mid r ⟨i.val + 1, Nat.succ_lt_succ h⟩ rfl
          rw [List.drop_eq_getElem_cons h, hget]
          simpa [reduceOption_cons_some'] using hmid.append_left [.terminal c]
        | none =>
          rcases hstep with ⟨heq, rfl⟩ | ⟨h, B, hB, hlast, hget, rfl⟩
          · have hnil : xs = [] := by
              cases hrest with
              | nil => rfl
              | cons _ _ _ a' _ hst _ => cases a' <;> simp [rightLinearENFA] at hst
            subst hnil
            rw [List.drop_eq_nil_of_le (by omega)]
            simp [reduceOption_cons_none', reduceOption_nil', GeneralGrammar.Derives.refl]
          · have hnt := ih_nt ⟨B, hB⟩ rfl
            have hdrop : r.val.rhs.drop i.val = [.nonterminal B] := by
              rw [List.drop_eq_getElem_cons h, hget, List.drop_eq_nil_of_le (by omega)]
            rw [hdrop]
            simpa [reduceOption_cons_none'] using hnt

/-- Every right-linear general grammar generates a regular language (via Mathlib's `εNFA` → `NFA`
→ `DFA` pipeline). -/
theorem IsRightLinear.isRegular_language {G : GeneralGrammar T N}
    (hrl : G.IsRightLinear) : G.language.IsRegular := by
  classical
  let M := rightLinearENFA G
  have hlang : M.accepts = G.language := by
    ext w
    rw [εNFA.mem_accepts_iff_exists_path, mem_language_iff]
    constructor
    · rintro ⟨s₁, s₂, x', hs₁, hs₂, rfl, hpath⟩
      simp only [M, rightLinearENFA, Set.mem_singleton_iff] at hs₁ hs₂
      subst hs₁; subst hs₂
      exact (derives_of_rightLinearENFA_path x' _ hpath).1 _ rfl
    · intro hder
      rcases (G.derives_iff_exists_derivesN _ _).mp hder with ⟨n, hn⟩
      rcases rightLinearENFA_path_of_derivesN hrl n G.initial_mem_activeNT hn with
        ⟨x', hx', hpath⟩
      exact ⟨.nt ⟨G.initial, G.initial_mem_activeNT⟩, .accept, x', rfl, rfl, hx', hpath⟩
  let e : Set (RightLinearState G) ≃ Fin (Fintype.card (Set (RightLinearState G))) :=
    Fintype.equivFin _
  let D : DFA T (Fin (Fintype.card (Set (RightLinearState G)))) :=
    DFA.reindex e M.toNFA.toDFA
  refine ⟨Fin (Fintype.card (Set (RightLinearState G))), inferInstance, D, ?_⟩
  rw [DFA.accepts_reindex, NFA.toDFA_correct, εNFA.toNFA_correct, hlang]

private theorem rightLinear_match_rhs {T : Type u} {σ : Type}
    {w : List T} {q' q₀ : σ} {p s : List (Symbol T σ)}
    (heq : w.map Symbol.terminal ++ [.nonterminal q'] = p ++ [.nonterminal q₀] ++ s) :
    p = w.map Symbol.terminal ∧ q₀ = q' ∧ s = [] := by
  have hidx_len : p.length = w.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[p.length]?) heq
      rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)] at hget
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self] at hget
      simp at hget
    · have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_map, List.length_singleton] at hlen
      omega
  have hs0 : s = [] := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_map, List.length_singleton] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hs0
  simp only [List.append_nil] at heq
  have hp_eq : p = w.map Symbol.terminal := by
    have := congrArg (List.take w.length) heq
    rw [List.take_left' (by simp), List.take_left' (by omega)] at this
    exact this.symm
  rw [hp_eq] at heq
  have hq_eq := List.append_cancel_left heq
  simp only [List.cons.injEq, Symbol.nonterminal.injEq, and_true] at hq_eq
  exact ⟨hp_eq, hq_eq.symm, rfl⟩

/-- Convert a finite-alphabet DFA into an equivalent right-linear general grammar. -/
noncomputable def ofDFA [Fintype T] {σ : Type} [Fintype σ] (M : DFA T σ) :
    GeneralGrammar T σ := by
  classical
  let stepRules : Finset (GeneralRule T σ) :=
    (Finset.univ : Finset (σ × T)).image fun ⟨q, a⟩ =>
      { lhs := [.nonterminal q]
        rhs := [.terminal a, .nonterminal (M.step q a)]
        lhs_has_nonterminal := ⟨q, by simp⟩ }
  let accRules : Finset (GeneralRule T σ) :=
    (Finset.univ.filter fun q : σ => q ∈ M.accept).image fun q =>
      { lhs := [.nonterminal q]
        rhs := []
        lhs_has_nonterminal := ⟨q, by simp⟩ }
  exact ⟨M.start, stepRules ∪ accRules⟩

/-- `ofDFA M` is a right-linear grammar. -/
theorem isRightLinear_ofDFA [Fintype T] {σ : Type} [Fintype σ] (M : DFA T σ) :
    (ofDFA M).IsRightLinear := by
  classical
  rw [isRightLinear_iff]
  intro r hr
  simp only [ofDFA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter] at hr
  rcases hr with ⟨⟨q, a⟩, rfl⟩ | ⟨q, _, rfl⟩
  · exact GeneralRule.isRightLinearRule_iff.mpr ⟨q, [a], some (M.step q a), rfl, rfl⟩
  · exact GeneralRule.isRightLinearRule_iff.mpr ⟨q, [], none, rfl, rfl⟩

/-- `ofDFA M` generates `M.accepts`. -/
theorem language_ofDFA [Fintype T] {σ : Type} [Fintype σ] (M : DFA T σ) :
    (ofDFA M).language = M.accepts := by
  classical
  have hfwd : ∀ (w : List T) (q : σ),
      M.evalFrom q w ∈ M.accept → (ofDFA M).Derives [.nonterminal q] (w.map Symbol.terminal) := by
    intro w
    induction w with
    | nil =>
      intro q hq
      simp only [DFA.evalFrom_nil] at hq
      refine Produces.derives (produces_iff.mpr ⟨⟨[.nonterminal q], [], ⟨q, by simp⟩⟩, ?_,
        GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩)
      simp only [ofDFA, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨q, hq, rfl⟩
    | cons a ws ih =>
      intro q hq
      simp only [DFA.evalFrom_cons] at hq
      have h1 : (ofDFA M).Produces [.nonterminal q] [.terminal a, .nonterminal (M.step q a)] := by
        refine produces_iff.mpr
          ⟨⟨[.nonterminal q], [.terminal a, .nonterminal (M.step q a)], ⟨q, by simp⟩⟩,
            ?_, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
        simp only [ofDFA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨(q, a), rfl⟩
      exact h1.head ((ih (M.step q a) hq).append_left [.terminal a])
  have hbwd : ∀ (q : σ) (u : List (Symbol T σ)),
      (ofDFA M).Derives [.nonterminal q] u →
      (∃ (w : List T) (q' : σ), u = w.map Symbol.terminal ++ [.nonterminal q'] ∧
        M.evalFrom q w = q') ∨
      (∃ (w : List T), u = w.map Symbol.terminal ∧ M.evalFrom q w ∈ M.accept) := by
    intro q u hder
    have hder' := derives_iff.mp hder
    clear hder
    induction hder' with
    | refl => exact Or.inl ⟨[], q, by simp, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, q', rfl, hq'⟩ | ⟨w, rfl, hw⟩
      · rcases produces_iff.mp hstep with ⟨r, hr, hrw⟩
        rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, s, heq, rfl⟩
        simp only [ofDFA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter] at hr
        rcases hr with ⟨⟨q₀, a⟩, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · rcases rightLinear_match_rhs heq with ⟨rfl, hqeq, rfl⟩
          subst hqeq
          refine Or.inl ⟨w ++ [a], M.step q₀ a, ?_, ?_⟩
          · simp [List.map_append, List.append_assoc]
          · rw [DFA.evalFrom_append_singleton, hq']
        · rcases rightLinear_match_rhs heq with ⟨rfl, hqeq, rfl⟩
          subst hqeq
          exact Or.inr ⟨w, by simp, hq'.symm ▸ hq₀⟩
      · exact ((ofDFA M).not_produces_map_terminal w _ hstep).elim
  ext w
  rw [mem_language_iff, DFA.mem_accepts]
  constructor
  · intro hder
    rcases hbwd M.start (w.map Symbol.terminal) hder with ⟨w', q', heq, _⟩ | ⟨w', heq, hacc⟩
    · have hmem : Symbol.nonterminal q' ∈ w.map Symbol.terminal := by rw [heq]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · have hw : w = w' := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq
      simpa [DFA.eval, hw] using hacc
  · intro hacc
    exact hfwd w M.start hacc

/-- Convert a finite-alphabet DFA accepting an `ε`-free language into a propagating right-linear
grammar. -/
noncomputable def ofDFAPropagating [Fintype T] {σ : Type} [Fintype σ] (M : DFA T σ) :
    GeneralGrammar T σ := by
  classical
  let stepRules : Finset (GeneralRule T σ) :=
    (Finset.univ : Finset (σ × T)).image fun ⟨q, a⟩ =>
      { lhs := [.nonterminal q]
        rhs := [.terminal a, .nonterminal (M.step q a)]
        lhs_has_nonterminal := ⟨q, by simp⟩ }
  let termRules : Finset (GeneralRule T σ) :=
    ((Finset.univ : Finset (σ × T)).filter fun ⟨q, a⟩ => M.step q a ∈ M.accept).image fun ⟨q, a⟩ =>
      { lhs := [.nonterminal q]
        rhs := [.terminal a]
        lhs_has_nonterminal := ⟨q, by simp⟩ }
  exact ⟨M.start, stepRules ∪ termRules⟩

/-- `ofDFAPropagating M` is propagating and right-linear. -/
theorem isPropagating_ofDFAPropagating [Fintype T] {σ : Type} [Fintype σ] (M : DFA T σ) :
    (ofDFAPropagating M).IsPropagating ∧ (ofDFAPropagating M).IsRightLinear := by
  classical
  constructor
  · rw [isPropagating_iff]
    intro r hr
    simp only [ofDFAPropagating, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hr
    rcases hr with ⟨⟨q, a⟩, rfl⟩ | ⟨⟨q, a⟩, _, rfl⟩ <;> simp [GeneralRule.isPropagating_iff]
  · rw [isRightLinear_iff]
    intro r hr
    simp only [ofDFAPropagating, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hr
    rcases hr with ⟨⟨q, a⟩, rfl⟩ | ⟨⟨q, a⟩, _, rfl⟩
    · exact GeneralRule.isRightLinearRule_iff.mpr ⟨q, [a], some (M.step q a), rfl, rfl⟩
    · exact GeneralRule.isRightLinearRule_iff.mpr ⟨q, [a], none, rfl, rfl⟩

/-- For an `ε`-free DFA, `ofDFAPropagating M` generates `M.accepts`. -/
theorem language_ofDFAPropagating [Fintype T] {σ : Type} [Fintype σ] (M : DFA T σ)
    (hnil : [] ∉ M.accepts) : (ofDFAPropagating M).language = M.accepts := by
  classical
  have hfwd : ∀ (w : List T) (q : σ), w ≠ [] → M.evalFrom q w ∈ M.accept →
      (ofDFAPropagating M).Derives [.nonterminal q] (w.map Symbol.terminal) := by
    intro w
    induction w with
    | nil => intro _ h; exact (h rfl).elim
    | cons a ws ih =>
      intro q _ hq
      cases ws with
      | nil =>
        simp only [DFA.evalFrom_singleton] at hq
        refine Produces.derives (produces_iff.mpr
          ⟨⟨[.nonterminal q], [.terminal a], ⟨q, by simp⟩⟩,
            ?_, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩)
        simp only [ofDFAPropagating, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨(q, a), hq, rfl⟩
      | cons b bs =>
        simp only [DFA.evalFrom_cons] at hq
        have h1 : (ofDFAPropagating M).Produces [.nonterminal q]
            [.terminal a, .nonterminal (M.step q a)] := by
          refine produces_iff.mpr
            ⟨⟨[.nonterminal q], [.terminal a, .nonterminal (M.step q a)], ⟨q, by simp⟩⟩,
              ?_, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
          simp only [ofDFAPropagating, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
          exact Or.inl ⟨(q, a), rfl⟩
        exact h1.head ((ih (M.step q a) (List.cons_ne_nil b bs) hq).append_left [.terminal a])
  have hbwd : ∀ (q : σ) (u : List (Symbol T σ)),
      (ofDFAPropagating M).Derives [.nonterminal q] u →
      (∃ (w : List T) (q' : σ), u = w.map Symbol.terminal ++ [.nonterminal q'] ∧
        M.evalFrom q w = q') ∨
      (∃ (w : List T), u = w.map Symbol.terminal ∧ M.evalFrom q w ∈ M.accept) := by
    intro q u hder
    have hder' := derives_iff.mp hder
    clear hder
    induction hder' with
    | refl => exact Or.inl ⟨[], q, by simp, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, q', rfl, hq'⟩ | ⟨w, rfl, hw⟩
      · rcases produces_iff.mp hstep with ⟨r, hr, hrw⟩
        rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, s, heq, rfl⟩
        simp only [ofDFAPropagating, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter] at hr
        rcases hr with ⟨⟨q₀, a⟩, rfl⟩ | ⟨⟨q₀, a⟩, hacc, rfl⟩
        · rcases rightLinear_match_rhs heq with ⟨rfl, hqeq, rfl⟩
          subst hqeq
          refine Or.inl ⟨w ++ [a], M.step q₀ a, ?_, ?_⟩
          · simp [List.map_append, List.append_assoc]
          · rw [DFA.evalFrom_append_singleton, hq']
        · rcases rightLinear_match_rhs heq with ⟨rfl, hqeq, rfl⟩
          subst hqeq
          refine Or.inr ⟨w ++ [a], ?_, ?_⟩
          · simp [List.map_append]
          · rw [DFA.evalFrom_append_singleton, hq']; exact hacc
      · exact ((ofDFAPropagating M).not_produces_map_terminal w _ hstep).elim
  ext w
  rw [mem_language_iff, DFA.mem_accepts]
  constructor
  · intro hder
    rcases hbwd M.start (w.map Symbol.terminal) hder with ⟨w', q', heq, _⟩ | ⟨w', heq, hacc⟩
    · have hmem : Symbol.nonterminal q' ∈ w.map Symbol.terminal := by rw [heq]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · have hw : w = w' := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq
      simpa [DFA.eval, hw] using hacc
  · intro hacc
    have hwne : w ≠ [] := by
      rintro rfl
      exact hnil (by simpa [DFA.mem_accepts] using hacc)
    exact hfwd w M.start hwne hacc

/-- Every regular language over a finite alphabet is generated by a right-linear general grammar. -/
theorem exists_rightLinear_generalGrammar_of_isRegular [Finite T]
    {L : Language T} (hreg : L.IsRegular) :
    ∃ (N : Type) (G : GeneralGrammar T N), G.IsRightLinear ∧ G.language = L := by
  let _ : Fintype T := Fintype.ofFinite T
  rcases hreg with ⟨σ, _, M, rfl⟩
  exact ⟨σ, ofDFA M, isRightLinear_ofDFA M, language_ofDFA M⟩

/-- Every `ε`-free regular language over a finite alphabet is generated by a propagating
right-linear general grammar. -/
theorem exists_propagating_rightLinear_generalGrammar_of_isRegular [Finite T]
    {L : Language T} (hreg : L.IsRegular) (hnil : [] ∉ L) :
    ∃ (N : Type) (G : GeneralGrammar T N),
      G.IsPropagating ∧ G.IsRightLinear ∧ G.language = L := by
  let _ : Fintype T := Fintype.ofFinite T
  rcases hreg with ⟨σ, _, M, rfl⟩
  exact ⟨σ, ofDFAPropagating M, (isPropagating_ofDFAPropagating M).1,
    (isPropagating_ofDFAPropagating M).2, language_ofDFAPropagating M hnil⟩

end GeneralGrammar

end Papers.arxiv_2409_06972

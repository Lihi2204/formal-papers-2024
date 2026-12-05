module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Cleary, Joseph Winjum, Jordan Dood,
   Shunsuke Inenaga, "Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed
   Strings", arXiv:2407.08190, https://arxiv.org/abs/2407.08190. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08190.Defs
public import Papers.arxiv_2407_08190.BitVector
public import Papers.arxiv_2407_08190.Folklore
public import Papers.arxiv_2407_08190.ModifiedFolklore
public import Papers.arxiv_2407_08190.Complexity

/-!
# Figure 1 Examples and Joint Non-Vacuity Witnesses

This module formalizes the running examples from Figure 1 (`main.tex:153-401`) of Cleary, Winjum,
Dood, and Inenaga (`arXiv:2407.08190`) on the 15-character text `T = "agagcgagagcgcgc"`, together
with unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for all headline
predicates and theorems in the package.

## Main definitions

* `Papers.arxiv_2407_08190.fig1Text`: the Figure 1 text `"agagcgagagcgcgc"` (length 15).
* `Papers.arxiv_2407_08190.fig1RePair`: Figure 1(a) RePair grammar `G_RePair` (with proxy
  terminal rules) deriving `fig1Text`.
* `Papers.arxiv_2407_08190.fig1SLP`: Figure 1(b) length-ordered SLP `G_SLP` (direct terminals,
  matching `main.tex:400`) deriving `fig1Text`.
* `Papers.arxiv_2407_08190.fig1CNF`: length-ordered, reduced, balanced CNF grammar deriving
  `fig1Text`.

## Main results

* `Papers.arxiv_2407_08190.fig1RePair_spec`: verifies `IsRePair`, `IsNoUselessRules`,
  `IsNoUnaryNonterminal`, `IsLengthOrdered`, and `text = fig1Text` for `fig1RePair`.
* `Papers.arxiv_2407_08190.fig1SLP_spec`: verifies `IsNoUselessRules`, `IsNoUnaryNonterminal`,
  `IsLengthOrdered`, `text = fig1Text`, `uniqueLengths = [2, 6, 15]`, and exact single-character
  and substring FRAS access for `fig1SLP`.
* `Papers.arxiv_2407_08190.fig1CNF_spec`: verifies all structural predicates simultaneously on
  `fig1CNF` (`IsCNF`, `IsRePair`, `IsNoUselessRules`, `IsNoUnaryNonterminal`, `IsLengthOrdered`,
  `text = fig1Text`, `height = 6`).
* `Papers.arxiv_2407_08190.headline_nonvacuity`: unconditional non-degenerate joint witness
  inhabiting every custom grammar predicate and exercising Algorithms 1 and 2, Elias–Fano sparse
  bitvector queries, and the repaired space/time bounds.
-/

public section

namespace Papers.arxiv_2407_08190

/-- The 15-character running-example text `T = "agagcgagagcgcgc"` from Figure 1
(`main.tex:184-198, 400`). -/
@[expose] def fig1Text : List Char :=
  ['a', 'g', 'a', 'g', 'c', 'g', 'a', 'g', 'a', 'g', 'c', 'g', 'c', 'g', 'c']

/-! ### Figure 1(a): RePair Grammar `G_RePair` (`main.tex:165-264`) -/

/-- Figure 1(a) RePair grammar `G_RePair` deriving `"agagcgagagcgcgc"`, with terminal proxy rules
`0 → 'a'`, `1 → 'c'`, `2 → 'g'`, binary rules `3 → 0 2` (`X_1 = ag`), `4 → 1 2` (`X_2 = cg`),
`5 → 3 3` (`X_3 = agag`), and start rule `6 = S → 5 4 5 4 4 1`. -/
@[expose] def fig1RePair : SLP Char where
  numRules := 7
  start := ⟨6, by decide⟩
  rhs i :=
    match i.val with
    | 0 => [.terminal 'a']
    | 1 => [.terminal 'c']
    | 2 => [.terminal 'g']
    | 3 => [.nonterminal ⟨0, by decide⟩, .nonterminal ⟨2, by decide⟩]
    | 4 => [.nonterminal ⟨1, by decide⟩, .nonterminal ⟨2, by decide⟩]
    | 5 => [.nonterminal ⟨3, by decide⟩, .nonterminal ⟨3, by decide⟩]
    | _ =>
      [.nonterminal ⟨5, by decide⟩, .nonterminal ⟨4, by decide⟩, .nonterminal ⟨5, by decide⟩,
       .nonterminal ⟨4, by decide⟩, .nonterminal ⟨4, by decide⟩, .nonterminal ⟨1, by decide⟩]
  rhs_ne_nil i := by
    match h : i.val with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp
  acyclic i j hj := by
    have hi := i.isLt
    match h : i.val with
    | 0 | 1 | 2 => simp [h] at hj
    | 3 | 4 | 5 =>
      simp only [h, List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
      rcases hj with rfl | rfl <;> (dsimp only; omega)
    | _ + 6 =>
      simp only [h, List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- Complete verification of Figure 1(a) (`fig1RePair`): RePair normal form, reduced, non-unary,
length-ordered, deriving `fig1Text` (`"agagcgagagcgcgc"`). -/
theorem fig1RePair_spec :
    fig1RePair.IsRePair ∧
    fig1RePair.IsNoUselessRules ∧
    fig1RePair.IsNoUnaryNonterminal ∧
    fig1RePair.IsLengthOrdered ∧
    fig1RePair.text = fig1Text := by
  have hnum : fig1RePair.numRules = 7 := rfl
  let r0 : Fin fig1RePair.numRules := ⟨0, by rw [hnum]; decide⟩
  let r1 : Fin fig1RePair.numRules := ⟨1, by rw [hnum]; decide⟩
  let r2 : Fin fig1RePair.numRules := ⟨2, by rw [hnum]; decide⟩
  let r3 : Fin fig1RePair.numRules := ⟨3, by rw [hnum]; decide⟩
  let r4 : Fin fig1RePair.numRules := ⟨4, by rw [hnum]; decide⟩
  let r5 : Fin fig1RePair.numRules := ⟨5, by rw [hnum]; decide⟩
  let r6 : Fin fig1RePair.numRules := ⟨6, by rw [hnum]; decide⟩
  have hcases : ∀ i : Fin fig1RePair.numRules,
      i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 ∨ i = r4 ∨ i = r5 ∨ i = r6 := by
    intro i
    have hi : i.val < 7 := by simpa [hnum] using i.isLt
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 :=
      by omega
    rcases this with h | h | h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
  have he0 : fig1RePair.expand r0 = ['a'] := by rw [fig1RePair.expand_eq_flatMap]; rfl
  have he1 : fig1RePair.expand r1 = ['c'] := by rw [fig1RePair.expand_eq_flatMap]; rfl
  have he2 : fig1RePair.expand r2 = ['g'] := by rw [fig1RePair.expand_eq_flatMap]; rfl
  have he3 : fig1RePair.expand r3 = ['a', 'g'] := by
    rw [fig1RePair.expand_eq_flatMap]
    change (List.flatMap fig1RePair.expandSym [.nonterminal r0, .nonterminal r2]) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he0, he2]
    rfl
  have he4 : fig1RePair.expand r4 = ['c', 'g'] := by
    rw [fig1RePair.expand_eq_flatMap]
    change (List.flatMap fig1RePair.expandSym [.nonterminal r1, .nonterminal r2]) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he1, he2]
    rfl
  have he5 : fig1RePair.expand r5 = ['a', 'g', 'a', 'g'] := by
    rw [fig1RePair.expand_eq_flatMap]
    change (List.flatMap fig1RePair.expandSym [.nonterminal r3, .nonterminal r3]) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he3]
    rfl
  have he6 : fig1RePair.expand r6 = fig1Text := by
    rw [fig1RePair.expand_eq_flatMap]
    change (List.flatMap fig1RePair.expandSym
      [.nonterminal r5, .nonterminal r4, .nonterminal r5, .nonterminal r4,
       .nonterminal r4, .nonterminal r1]) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he5, he4, he1]
    rfl
  have hrp : fig1RePair.IsRePair := by
    rw [SLP.isRePair_iff]
    intro i hi
    rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨'a', rfl⟩
    · exact Or.inl ⟨'c', rfl⟩
    · exact Or.inl ⟨'g', rfl⟩
    · exact Or.inr ⟨r0, r2, rfl⟩
    · exact Or.inr ⟨r1, r2, rfl⟩
    · exact Or.inr ⟨r3, r3, rfl⟩
    · exact absurd rfl hi
  have hnu : fig1RePair.IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have h65 : fig1RePair.DirectDep r6 r5 := by
      change Symbol.nonterminal r5 ∈ _; exact List.mem_cons_self
    have h64 : fig1RePair.DirectDep r6 r4 := by
      change Symbol.nonterminal r4 ∈ _
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have h61 : fig1RePair.DirectDep r6 r1 := by
      change Symbol.nonterminal r1 ∈ _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h53 : fig1RePair.DirectDep r5 r3 := by
      change Symbol.nonterminal r3 ∈ _; exact List.mem_cons_self
    have h30 : fig1RePair.DirectDep r3 r0 := by
      change Symbol.nonterminal r0 ∈ _; exact List.mem_cons_self
    have h32 : fig1RePair.DirectDep r3 r2 := by
      change Symbol.nonterminal r2 ∈ _
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have hr6 : fig1RePair.Reachable fig1RePair.start r6 := Relation.ReflTransGen.refl
    have hr5 := hr6.tail h65
    have hr4 := hr6.tail h64
    have hr1 := hr6.tail h61
    have hr3 := hr5.tail h53
    have hr0 := hr3.tail h30
    have hr2 := hr3.tail h32
    intro j
    rcases hcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hnoUn : fig1RePair.IsNoUnaryNonterminal := by
    rw [SLP.isNoUnaryNonterminal_iff]
    intro i
    rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨'a', rfl⟩
    · exact Or.inl ⟨'c', rfl⟩
    · exact Or.inl ⟨'g', rfl⟩
    · exact Or.inr (by simp [fig1RePair, r3])
    · exact Or.inr (by simp [fig1RePair, r4])
    · exact Or.inr (by simp [fig1RePair, r5])
    · exact Or.inr (by simp [fig1RePair, r6])
  have hord : fig1RePair.IsLengthOrdered := by
    rw [SLP.isLengthOrdered_iff]
    refine ⟨?_, rfl⟩
    have hel : ∀ i : Fin fig1RePair.numRules, fig1RePair.expLen i = match i.val with
        | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | _ => 15 := by
      intro i
      rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [SLP.expLen_eq_length_expand, he0]; rfl
      · rw [SLP.expLen_eq_length_expand, he1]; rfl
      · rw [SLP.expLen_eq_length_expand, he2]; rfl
      · rw [SLP.expLen_eq_length_expand, he3]; rfl
      · rw [SLP.expLen_eq_length_expand, he4]; rfl
      · rw [SLP.expLen_eq_length_expand, he5]; rfl
      · rw [SLP.expLen_eq_length_expand, he6]; rfl
    intro a b hab
    rw [hel a, hel b]
    have hle : a.val ≤ b.val := hab
    rcases hcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [r0, r1, r2, r3, r4, r5, r6] at hle ⊢
  exact ⟨hrp, hnu, hnoUn, hord, he6⟩

/-! ### Figure 1(b): Length-Ordered SLP `G_SLP` (`main.tex:276-401`) -/

/-- Figure 1(b) length-ordered SLP `G_SLP` deriving `"agagcgagagcgcgc"` using direct terminals
(matching `main.tex:400`): `0 = X_1 → 'a' 'g'`, `1 = X_2 → 'c' 'g'`,
`2 = X_3 → X_1 X_1 X_2`, and `3 = S → X_3 X_3 X_2 'c'`. -/
@[expose] def fig1SLP : SLP Char where
  numRules := 4
  start := ⟨3, by decide⟩
  rhs i :=
    match i.val with
    | 0 => [.terminal 'a', .terminal 'g']
    | 1 => [.terminal 'c', .terminal 'g']
    | 2 => [.nonterminal ⟨0, by decide⟩, .nonterminal ⟨0, by decide⟩, .nonterminal ⟨1, by decide⟩]
    | _ =>
      [.nonterminal ⟨2, by decide⟩, .nonterminal ⟨2, by decide⟩,
       .nonterminal ⟨1, by decide⟩, .terminal 'c']
  rhs_ne_nil i := by
    match h : i.val with
    | 0 | 1 | 2 | _ + 3 => simp
  acyclic i j hj := by
    have hi := i.isLt
    match h : i.val with
    | 0 | 1 => simp [h] at hj
    | 2 =>
      simp only [h, List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
      rcases hj with rfl | rfl | rfl <;> (dsimp only; omega)
    | _ + 3 =>
      simp only [h, List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq,
        reduceCtorEq] at hj
      rcases hj with rfl | rfl | rfl <;> (dsimp only; omega)

/-- Complete verification of Figure 1(b) (`fig1SLP`): reduced, non-unary, length-ordered,
deriving `fig1Text`, with `L = [2, 6, 15]`, and exact FRAS single-character and substring access
at every valid position. -/
theorem fig1SLP_spec :
    fig1SLP.IsNoUselessRules ∧
    fig1SLP.IsNoUnaryNonterminal ∧
    fig1SLP.IsLengthOrdered ∧
    fig1SLP.text = fig1Text ∧
    uniqueLengths fig1SLP = [2, 6, 15] ∧
    (∀ (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ fig1Text.length),
      frasAccess fig1SLP p = some (fig1Text[p - 1]'(by omega))) ∧
    (∀ p q, q ≤ fig1Text.length →
      frasSubstringAccess fig1SLP p q = substring1 fig1Text p q) := by
  have hnum : fig1SLP.numRules = 4 := rfl
  let r0 : Fin fig1SLP.numRules := ⟨0, by rw [hnum]; decide⟩
  let r1 : Fin fig1SLP.numRules := ⟨1, by rw [hnum]; decide⟩
  let r2 : Fin fig1SLP.numRules := ⟨2, by rw [hnum]; decide⟩
  let r3 : Fin fig1SLP.numRules := ⟨3, by rw [hnum]; decide⟩
  have hcases : ∀ i : Fin fig1SLP.numRules, i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 := by
    intro i
    have hi : i.val < 4 := by simpa [hnum] using i.isLt
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases this with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have he0 : fig1SLP.expand r0 = ['a', 'g'] := by rw [fig1SLP.expand_eq_flatMap]; rfl
  have he1 : fig1SLP.expand r1 = ['c', 'g'] := by rw [fig1SLP.expand_eq_flatMap]; rfl
  have he2 : fig1SLP.expand r2 = ['a', 'g', 'a', 'g', 'c', 'g'] := by
    rw [fig1SLP.expand_eq_flatMap]
    change (List.flatMap fig1SLP.expandSym
      [.nonterminal r0, .nonterminal r0, .nonterminal r1]) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he0, he1]
    rfl
  have he3 : fig1SLP.expand r3 = fig1Text := by
    rw [fig1SLP.expand_eq_flatMap]
    change (List.flatMap fig1SLP.expandSym
      [.nonterminal r2, .nonterminal r2, .nonterminal r1, .terminal 'c']) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      SLP.expandSym_terminal, he2, he1]
    rfl
  have hnu : fig1SLP.IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have h32 : fig1SLP.DirectDep r3 r2 := by
      change Symbol.nonterminal r2 ∈ _; exact List.mem_cons_self
    have h20 : fig1SLP.DirectDep r2 r0 := by
      change Symbol.nonterminal r0 ∈ _; exact List.mem_cons_self
    have h21 : fig1SLP.DirectDep r2 r1 := by
      change Symbol.nonterminal r1 ∈ _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr3 : fig1SLP.Reachable fig1SLP.start r3 := Relation.ReflTransGen.refl
    have hr2 := hr3.tail h32
    have hr0 := hr2.tail h20
    have hr1 := hr2.tail h21
    intro j
    rcases hcases j with rfl | rfl | rfl | rfl <;> assumption
  have hnoUn : fig1SLP.IsNoUnaryNonterminal := by
    rw [SLP.isNoUnaryNonterminal_iff]
    intro i
    rcases hcases i with rfl | rfl | rfl | rfl
    · exact Or.inr (by simp [fig1SLP, r0])
    · exact Or.inr (by simp [fig1SLP, r1])
    · exact Or.inr (by simp [fig1SLP, r2])
    · exact Or.inr (by simp [fig1SLP, r3])
  have hel : ∀ i : Fin fig1SLP.numRules, fig1SLP.expLen i = match i.val with
      | 0 => 2 | 1 => 2 | 2 => 6 | _ => 15 := by
    intro i
    rcases hcases i with rfl | rfl | rfl | rfl
    · rw [SLP.expLen_eq_length_expand, he0]; rfl
    · rw [SLP.expLen_eq_length_expand, he1]; rfl
    · rw [SLP.expLen_eq_length_expand, he2]; rfl
    · rw [SLP.expLen_eq_length_expand, he3]; rfl
  have hord : fig1SLP.IsLengthOrdered := by
    rw [SLP.isLengthOrdered_iff]
    refine ⟨?_, rfl⟩
    intro a b hab
    rw [hel a, hel b]
    have hle : a.val ≤ b.val := hab
    rcases hcases a with rfl | rfl | rfl | rfl <;>
      rcases hcases b with rfl | rfl | rfl | rfl <;>
      simp [r0, r1, r2, r3] at hle ⊢
  have hbx : ∀ i : Fin fig1SLP.numRules, ruleLengthBits fig1SLP i = (i != r1) := by
    intro i
    rcases hcases i with rfl | rfl | rfl | rfl
    · rfl
    · rw [ruleLengthBits_of_ne_zero fig1SLP (by simp [r1])]
      have h0 : fig1SLP.expLen r0 = 2 := by rw [hel r0]; rfl
      have h1 : fig1SLP.expLen r1 = 2 := by rw [hel r1]; rfl
      change decide (fig1SLP.expLen r0 < fig1SLP.expLen r1) = false
      rw [h0, h1]; rfl
    · rw [ruleLengthBits_of_ne_zero fig1SLP (by simp [r2])]
      have h1 : fig1SLP.expLen r1 = 2 := by rw [hel r1]; rfl
      have h2 : fig1SLP.expLen r2 = 6 := by rw [hel r2]; rfl
      change decide (fig1SLP.expLen r1 < fig1SLP.expLen r2) = true
      rw [h1, h2]; rfl
    · rw [ruleLengthBits_of_ne_zero fig1SLP (by simp [r3])]
      have h2 : fig1SLP.expLen r2 = 6 := by rw [hel r2]; rfl
      have h3 : fig1SLP.expLen r3 = 15 := by rw [hel r3]; rfl
      change decide (fig1SLP.expLen r2 < fig1SLP.expLen r3) = true
      rw [h2, h3]; rfl
  have hpos : Cslib.BitString.positions (ruleLengthBits fig1SLP) = [r0, r2, r3] := by
    have h1 : (Cslib.BitString.positions (ruleLengthBits fig1SLP)).Pairwise (· < ·) :=
      Cslib.BitString.pairwise_positions _
    have h2 : ([r0, r2, r3] : List (Fin fig1SLP.numRules)).Pairwise (· < ·) := by
      simp [r0, r2, r3]
    have hperm : (Cslib.BitString.positions (ruleLengthBits fig1SLP)).Perm [r0, r2, r3] := by
      refine (List.perm_ext_iff_of_nodup (h1.imp fun {_ _} h ↦ ne_of_lt h)
        (h2.imp fun {_ _} h ↦ ne_of_lt h)).mpr fun i ↦ ?_
      rw [Cslib.BitString.mem_positions, hbx i]
      rcases hcases i with rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3]
    exact hperm.eq_of_pairwise (fun _ _ _ _ hlt1 hlt2 ↦ absurd (lt_trans hlt1 hlt2) (lt_irrefl _))
      h1 h2
  have huniq : uniqueLengths fig1SLP = [2, 6, 15] := by
    rw [uniqueLengths_eq_map_positions, hpos]
    have h0 : fig1SLP.expLen r0 = 2 := by rw [hel r0]; rfl
    have h2 : fig1SLP.expLen r2 = 6 := by rw [hel r2]; rfl
    have h3 : fig1SLP.expLen r3 = 15 := by rw [hel r3]; rfl
    simp [h0, h2, h3]
  have htext : fig1SLP.text = fig1Text := he3
  refine ⟨hnu, hnoUn, hord, htext, huniq, ?_, ?_⟩
  · intro p hp1 hpn
    have h := frasAccess_eq fig1SLP hp1 (by rw [htext]; exact hpn)
    simpa [htext] using h
  · intro p q hqn
    have h := frasSubstringAccess_eq fig1SLP (p := p) (q := q) (by rw [htext]; exact hqn)
    simpa [htext] using h

/-! ### Balanced Ordered CNF Grammar for `fig1Text` and Joint Non-Vacuity Witness -/

/-- Reduced, balanced, length-ordered 10-rule CNF grammar deriving `fig1Text` (`"agagcgagagcgcgc"`,
length 15, height 6, expansion lengths `[1, 1, 1, 2, 2, 3, 4, 6, 9, 15]`). -/
@[expose] def fig1CNF : SLP Char where
  numRules := 10
  start := ⟨9, by decide⟩
  rhs i :=
    match i.val with
    | 0 => [.terminal 'a']
    | 1 => [.terminal 'c']
    | 2 => [.terminal 'g']
    | 3 => [.nonterminal ⟨0, by decide⟩, .nonterminal ⟨2, by decide⟩]
    | 4 => [.nonterminal ⟨1, by decide⟩, .nonterminal ⟨2, by decide⟩]
    | 5 => [.nonterminal ⟨4, by decide⟩, .nonterminal ⟨1, by decide⟩]
    | 6 => [.nonterminal ⟨3, by decide⟩, .nonterminal ⟨3, by decide⟩]
    | 7 => [.nonterminal ⟨6, by decide⟩, .nonterminal ⟨4, by decide⟩]
    | 8 => [.nonterminal ⟨7, by decide⟩, .nonterminal ⟨5, by decide⟩]
    | _ => [.nonterminal ⟨7, by decide⟩, .nonterminal ⟨8, by decide⟩]
  rhs_ne_nil i := by
    match h : i.val with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 => simp
  acyclic i j hj := by
    have hi := i.isLt
    match h : i.val with
    | 0 | 1 | 2 => simp [h] at hj
    | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 =>
      simp only [h, List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
      rcases hj with rfl | rfl <;> (dsimp only; omega)

/-- Complete verification of `fig1CNF`: satisfies `IsCNF`, `IsRePair`, `IsNoUselessRules`,
`IsNoUnaryNonterminal`, `IsLengthOrdered`, `text = fig1Text`, and `height = 6`. -/
theorem fig1CNF_spec :
    fig1CNF.IsCNF ∧
    fig1CNF.IsRePair ∧
    fig1CNF.IsNoUselessRules ∧
    fig1CNF.IsNoUnaryNonterminal ∧
    fig1CNF.IsLengthOrdered ∧
    fig1CNF.text = fig1Text ∧
    fig1CNF.height = 6 := by
  have hnum : fig1CNF.numRules = 10 := rfl
  let r0 : Fin fig1CNF.numRules := ⟨0, by rw [hnum]; decide⟩
  let r1 : Fin fig1CNF.numRules := ⟨1, by rw [hnum]; decide⟩
  let r2 : Fin fig1CNF.numRules := ⟨2, by rw [hnum]; decide⟩
  let r3 : Fin fig1CNF.numRules := ⟨3, by rw [hnum]; decide⟩
  let r4 : Fin fig1CNF.numRules := ⟨4, by rw [hnum]; decide⟩
  let r5 : Fin fig1CNF.numRules := ⟨5, by rw [hnum]; decide⟩
  let r6 : Fin fig1CNF.numRules := ⟨6, by rw [hnum]; decide⟩
  let r7 : Fin fig1CNF.numRules := ⟨7, by rw [hnum]; decide⟩
  let r8 : Fin fig1CNF.numRules := ⟨8, by rw [hnum]; decide⟩
  let r9 : Fin fig1CNF.numRules := ⟨9, by rw [hnum]; decide⟩
  have hcases : ∀ i : Fin fig1CNF.numRules,
      i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 ∨ i = r4 ∨
      i = r5 ∨ i = r6 ∨ i = r7 ∨ i = r8 ∨ i = r9 := by
    intro i
    have hi : i.val < 10 := by simpa [hnum] using i.isLt
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (Fin.ext h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Fin.ext h)))))))))
  have he0 : fig1CNF.expand r0 = ['a'] := by rw [fig1CNF.expand_eq_flatMap]; rfl
  have he1 : fig1CNF.expand r1 = ['c'] := by rw [fig1CNF.expand_eq_flatMap]; rfl
  have he2 : fig1CNF.expand r2 = ['g'] := by rw [fig1CNF.expand_eq_flatMap]; rfl
  have he3 : fig1CNF.expand r3 = ['a', 'g'] := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r0, .nonterminal r2] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he0, he2]; rfl
  have he4 : fig1CNF.expand r4 = ['c', 'g'] := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r1, .nonterminal r2] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he1, he2]; rfl
  have he5 : fig1CNF.expand r5 = ['c', 'g', 'c'] := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r4, .nonterminal r1] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he4, he1]; rfl
  have he6 : fig1CNF.expand r6 = ['a', 'g', 'a', 'g'] := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r3, .nonterminal r3] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he3]; rfl
  have he7 : fig1CNF.expand r7 = ['a', 'g', 'a', 'g', 'c', 'g'] := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r6, .nonterminal r4] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he6, he4]; rfl
  have he8 : fig1CNF.expand r8 = ['a', 'g', 'a', 'g', 'c', 'g', 'c', 'g', 'c'] := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r7, .nonterminal r5] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he7, he5]; rfl
  have he9 : fig1CNF.expand r9 = fig1Text := by
    rw [fig1CNF.expand_eq_flatMap]
    change List.flatMap fig1CNF.expandSym [.nonterminal r7, .nonterminal r8] = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      he7, he8]; rfl
  have hcnf : fig1CNF.IsCNF := by
    rw [SLP.isCNF_iff]
    intro i
    rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨'a', rfl⟩
    · exact Or.inl ⟨'c', rfl⟩
    · exact Or.inl ⟨'g', rfl⟩
    · exact Or.inr ⟨r0, r2, rfl⟩
    · exact Or.inr ⟨r1, r2, rfl⟩
    · exact Or.inr ⟨r4, r1, rfl⟩
    · exact Or.inr ⟨r3, r3, rfl⟩
    · exact Or.inr ⟨r6, r4, rfl⟩
    · exact Or.inr ⟨r7, r5, rfl⟩
    · exact Or.inr ⟨r7, r8, rfl⟩
  have hnu : fig1CNF.IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have h97 : fig1CNF.DirectDep r9 r7 := by
      change Symbol.nonterminal r7 ∈ _; exact List.mem_cons_self
    have h98 : fig1CNF.DirectDep r9 r8 := by
      change Symbol.nonterminal r8 ∈ _; exact List.mem_cons_of_mem _ List.mem_cons_self
    have h85 : fig1CNF.DirectDep r8 r5 := by
      change Symbol.nonterminal r5 ∈ _; exact List.mem_cons_of_mem _ List.mem_cons_self
    have h76 : fig1CNF.DirectDep r7 r6 := by
      change Symbol.nonterminal r6 ∈ _; exact List.mem_cons_self
    have h74 : fig1CNF.DirectDep r7 r4 := by
      change Symbol.nonterminal r4 ∈ _; exact List.mem_cons_of_mem _ List.mem_cons_self
    have h63 : fig1CNF.DirectDep r6 r3 := by
      change Symbol.nonterminal r3 ∈ _; exact List.mem_cons_self
    have h41 : fig1CNF.DirectDep r4 r1 := by
      change Symbol.nonterminal r1 ∈ _; exact List.mem_cons_self
    have h42 : fig1CNF.DirectDep r4 r2 := by
      change Symbol.nonterminal r2 ∈ _; exact List.mem_cons_of_mem _ List.mem_cons_self
    have h30 : fig1CNF.DirectDep r3 r0 := by
      change Symbol.nonterminal r0 ∈ _; exact List.mem_cons_self
    have hr9 : fig1CNF.Reachable fig1CNF.start r9 := Relation.ReflTransGen.refl
    have hr7 := hr9.tail h97
    have hr8 := hr9.tail h98
    have hr5 := hr8.tail h85
    have hr6 := hr7.tail h76
    have hr4 := hr7.tail h74
    have hr3 := hr6.tail h63
    have hr1 := hr4.tail h41
    have hr2 := hr4.tail h42
    have hr0 := hr3.tail h30
    intro j
    rcases hcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hord : fig1CNF.IsLengthOrdered := by
    rw [SLP.isLengthOrdered_iff]
    refine ⟨?_, rfl⟩
    have hel : ∀ i : Fin fig1CNF.numRules, fig1CNF.expLen i = match i.val with
        | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2
        | 5 => 3 | 6 => 4 | 7 => 6 | 8 => 9 | _ => 15 := by
      intro i
      rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [SLP.expLen_eq_length_expand, he0]; rfl
      · rw [SLP.expLen_eq_length_expand, he1]; rfl
      · rw [SLP.expLen_eq_length_expand, he2]; rfl
      · rw [SLP.expLen_eq_length_expand, he3]; rfl
      · rw [SLP.expLen_eq_length_expand, he4]; rfl
      · rw [SLP.expLen_eq_length_expand, he5]; rfl
      · rw [SLP.expLen_eq_length_expand, he6]; rfl
      · rw [SLP.expLen_eq_length_expand, he7]; rfl
      · rw [SLP.expLen_eq_length_expand, he8]; rfl
      · rw [SLP.expLen_eq_length_expand, he9]; rfl
    intro a b hab
    rw [hel a, hel b]
    have hle : a.val ≤ b.val := hab
    rcases hcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] at hle ⊢
  have hh0 : fig1CNF.heightOf r0 = 1 := fig1CNF.heightOf_eq_one_of_terminal (c := 'a') rfl
  have hh1 : fig1CNF.heightOf r1 = 1 := fig1CNF.heightOf_eq_one_of_terminal (c := 'c') rfl
  have hh2 : fig1CNF.heightOf r2 = 1 := fig1CNF.heightOf_eq_one_of_terminal (c := 'g') rfl
  have hh3 : fig1CNF.heightOf r3 = 2 := by
    rw [fig1CNF.heightOf_eq_of_binary (l := r0) (r := r2) rfl, hh0, hh2]; rfl
  have hh4 : fig1CNF.heightOf r4 = 2 := by
    rw [fig1CNF.heightOf_eq_of_binary (l := r1) (r := r2) rfl, hh1, hh2]; rfl
  have hh5 : fig1CNF.heightOf r5 = 3 := by
    rw [fig1CNF.heightOf_eq_of_binary (l := r4) (r := r1) rfl, hh4, hh1]; rfl
  have hh6 : fig1CNF.heightOf r6 = 3 := by
    rw [fig1CNF.heightOf_eq_of_binary (l := r3) (r := r3) rfl, hh3]; rfl
  have hh7 : fig1CNF.heightOf r7 = 4 := by
    rw [fig1CNF.heightOf_eq_of_binary (l := r6) (r := r4) rfl, hh6, hh4]; rfl
  have hh8 : fig1CNF.heightOf r8 = 5 := by
    rw [fig1CNF.heightOf_eq_of_binary (l := r7) (r := r5) rfl, hh7, hh5]; rfl
  have hh9 : fig1CNF.height = 6 := by
    change fig1CNF.heightOf r9 = 6
    rw [fig1CNF.heightOf_eq_of_binary (l := r7) (r := r8) rfl, hh7, hh8]; rfl
  exact ⟨hcnf, fig1CNF.isRePair_of_isCNF hcnf, hnu,
    fig1CNF.isNoUnaryNonterminal_of_isCNF hcnf, hord, he9, hh9⟩

/-- Unconditional, non-degenerate joint-hypothesis non-vacuity witness for the entire
`arxiv-2407.08190` formalization: inhabits every custom grammar predicate (`IsCNF`, `IsRePair`,
`IsNoUselessRules`, `IsNoUnaryNonterminal`, `IsLengthOrdered`) on a non-trivial 15-character,
3-symbol, height-6 grammar, and witnesses simultaneous correctness, path equivalence, and
balanced sparse-bitvector probe bounds. -/
theorem headline_nonvacuity :
    ∃ (G : SLP Char) (p : ℕ),
      G.IsCNF ∧
      G.IsRePair ∧
      G.IsNoUselessRules ∧
      G.IsNoUnaryNonterminal ∧
      G.IsLengthOrdered ∧
      1 < G.text.length ∧
      1 < G.height ∧
      G.height ≤ 2 * (Nat.log 2 G.text.length + 1) ∧
      1 ≤ p ∧ p ≤ G.text.length ∧
      folkloreAccess G p = G.text[p - 1]? ∧
      modifiedFolkloreSparseAccess G p = G.text[p - 1]? ∧
      modifiedFolklorePath G p = folklorePath G p ∧
      frasSparseTotalProbes G p ≤
        (Nat.log 2 (G.text.length / (G.rhs G.start).length) + 1) +
          2 * 2 * (Nat.log 2 G.text.length + 1) *
            (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) := by
  obtain ⟨hcnf, hrp, hnu, hnoUn, hord, htext, hh⟩ := fig1CNF_spec
  have hmono : Monotone fig1CNF.expLen := (fig1CNF.isLengthOrdered_iff.mp hord).1
  have hlen : fig1CNF.text.length = 15 := by rw [htext]; rfl
  have hbal : fig1CNF.height ≤ 2 * (Nat.log 2 fig1CNF.text.length + 1) := by
    rw [hh, hlen]
    decide
  have hget : some (fig1CNF.text[11 - 1]'(by omega)) = fig1CNF.text[11 - 1]? :=
    (List.getElem?_eq_getElem (by omega)).symm
  refine ⟨fig1CNF, 11, hcnf, hrp, hnu, hnoUn, hord, by omega, by omega, hbal, by omega, by omega,
    (folkloreAccess_eq fig1CNF hcnf (by omega) (by omega)).trans hget,
    (modifiedFolkloreSparseAccess_eq fig1CNF hmono (by omega) (by omega)).trans hget,
    (modifiedFolklore_path_eq_folklore fig1CNF hcnf hmono (by omega) (by omega)).1,
    frasSparseTotalProbes_balanced_cnf_le fig1CNF hcnf hmono hbal (by omega) (by omega)⟩

end Papers.arxiv_2407_08190

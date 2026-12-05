module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "5' -> 3' Watson-Crick
   Automata accepting Necklaces", arXiv:2409.06976, https://arxiv.org/abs/2409.06976, DOI:
   https://doi.org/10.4204/EPTCS.407.12. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2409_06976.StrongHierarchy

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Examples 1 and 2, Example 2 Formula Disproof & Repair, and Non-Vacuity Witnesses

This module formalizes Examples 1 and 2 from Section 4 (`main.tex:456-460, 565-578`) of
Benedek Nagy, *"5' -> 3' Watson-Crick Automata accepting Necklaces"* (`arXiv:2409.06976`).

In Example 2 (`main.tex:577`), the stated formula
$L_{\mathrm{lit}} = a^* \cup b^* \cup \{a^n b^n\} \cup \{a^{n+1} b^n\} \cup
\{b^k a^n b^m \mid n \in \{k+m, k+m+1\}\}$ omits the conjugates of the form
$a^k b^n a^m$ ($k, m \ge 1$, $k + m \in \{n, n + 1\}$) such as $aba \sim_r a^2 b$, so
$L_{\mathrm{lit}}$ is not closed under cyclic shift and cannot equal $L_s(M)$ for any sensing
$5' \to 3'$ WK automaton $M$. We prove this refutation (`example2LiteralLang_not_isNecklaceLanguage`
and `example2LiteralLang_ne_strongLanguage`) and then formalize the exact sensing **F1** automaton
described in `main.tex:572-576`, proving that its strongly accepted language is the repaired
necklace language $L_{\mathrm{Ex2}} = a^* \cup b^* \cup \mathrm{cycl}(\{a^n b^m \mid n \in
\{m, m+1\}\})$, which is context-free, not linear, and not regular.

## Main definitions

* `Papers.arxiv_2409_06976.example2LiteralLang`: the literal formula printed in `main.tex:577`.
* `Papers.arxiv_2409_06976.example2RepairedLang`: the repaired necklace language strongly
  accepted by the sensing **F1** automaton of Example 2 (`main.tex:572-576`).
* `Papers.arxiv_2409_06976.Example2State` and `example2Automaton`: the 9-state sensing **F1**
  automaton of Example 2 (`main.tex:572-576`).

## Main results

* `Papers.arxiv_2409_06976.example1_pattern_and_fit`: Example 1 (`main.tex:456-460`).
* `Papers.arxiv_2409_06976.example2LiteralLang_not_isNecklaceLanguage` and
  `example2LiteralLang_ne_strongLanguage`: refutation of the literal formula in `main.tex:577`.
* `Papers.arxiv_2409_06976.example2Automaton_spec`: `example2Automaton a b` is **F1** and
  strongly accepts `example2RepairedLang a b`.
* `Papers.arxiv_2409_06976.example2RepairedLang_isContextFree`: `example2RepairedLang a b` is
  context-free.
* `Papers.arxiv_2409_06976.example2RepairedLang_not_isLinearLanguage`: `example2RepairedLang a b`
  is not linear.
* `Papers.arxiv_2409_06976.example2RepairedLang_not_isRegular`: `example2RepairedLang a b` is
  not regular.
-/

public section

namespace Papers.arxiv_2409_06976

open scoped Computability

universe u v

variable {T : Type u}

/-! ### Example 1 (`main.tex:456-460`) -/

/-- **Example 1** (`main.tex:456-460`): for the necklace word $w = abcabcaaacb$, the subword
$aacba$ is a pattern of $w$ (occurring as a suffix of the conjugate $bcabcaaacba$), and its split
$(aa, cba)$ fits $w$ at cut position $9$ (yielding conjugate $cbabcabcaaa$). -/
theorem example1_pattern_and_fit (a b c : T) :
    let w : List T := [a, b, c, a, b, c, a, a, a, c, b]
    IsPattern [a, a, c, b, a] w ∧
      PatternFitsAt [a, a] [c, b, a] w ⟨9, by simp [w]⟩ := by
  intro w
  refine ⟨?_, ?_⟩
  · rw [isPattern_iff]
    refine ⟨[b, c, a, b, c, a, a, a, c, b, a], ?_, ?_⟩
    · have hrot : [a] ++ [b, c, a, b, c, a, a, a, c, b] ~r
          [b, c, a, b, c, a, a, a, c, b] ++ [a] := List.isRotated_append
      simpa [w] using hrot
    · exact ⟨[b, c, a, b, c, a], [], rfl⟩
  · rw [patternFitsAt_iff, patternFitsConjugate_iff]
    refine ⟨[b, c, a, b, c, a], ?_⟩
    simp [w, List.rotate_cons_succ]

/-! ### Example 2: Refutation of the Literal Formula (`main.tex:577`) -/

/-- The literal formula written in Example 2 (`main.tex:577`):
$a^* \cup b^* \cup \{a^n b^n\} \cup \{a^{n+1} b^n\} \cup
\{b^k a^n b^m \mid n \in \{k+m, k+m+1\}\}$. -/
def example2LiteralLang (a b : T) : Language T :=
  let extra : Language T :=
    {w | ∃ k n m : ℕ, (n = k + m ∨ n = k + m + 1) ∧
      w = List.replicate k b ++ List.replicate n a ++ List.replicate m b}
  starOfFinset {a} + starOfFinset {b} +
    powerRelLang a b (fun n m ↦ n = m ∨ n = m + 1) + extra

/-- Refutation of the literal formula in Example 2 (`main.tex:577`): whenever $a \ne b$,
$a^2 b \in L_{\mathrm{lit}}$ and $a^2 b \sim_r aba$, yet $aba \notin L_{\mathrm{lit}}$, so
`example2LiteralLang a b` is not a necklace language. -/
theorem example2LiteralLang_not_isNecklaceLanguage {a b : T} (hab : a ≠ b) :
    ¬ IsNecklaceLanguage (example2LiteralLang a b) := by
  intro hneck
  have haab : [a, a, b] ∈ example2LiteralLang a b :=
    Or.inl (Or.inr (mem_powerRelLang_iff.mpr ⟨2, 1, Or.inr rfl, rfl⟩))
  have hrot : [a, a, b] ~r [a, b, a] := by
    have h : [a] ++ [a, b] ~r [a, b] ++ [a] := List.isRotated_append
    simpa using h
  have haba : [a, b, a] ∈ example2LiteralLang a b :=
    isNecklaceLanguage_iff.mp hneck haab hrot
  rcases haba with ((h1 | h2) | hpow) | ⟨k, n, m, -, hknm⟩
  · have hb : b ∈ ({a} : Finset T) := (mem_starOfFinset_iff.mp h1) b (by simp)
    exact hab.symm (Finset.mem_singleton.mp hb)
  · have ha : a ∈ ({b} : Finset T) := (mem_starOfFinset_iff.mp h2) a (by simp)
    exact hab (Finset.mem_singleton.mp ha)
  · obtain ⟨n, m, -, hnm⟩ := mem_powerRelLang_iff.mp hpow
    cases n with
    | zero =>
      cases m with
      | zero => simp at hnm
      | succ m =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons.injEq] at hnm
        exact hab hnm.1
    | succ n =>
      cases n with
      | zero =>
        cases m with
        | zero => simp at hnm
        | succ m =>
          cases m with
          | zero => simp at hnm
          | succ m =>
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
              List.nil_append, List.cons.injEq] at hnm
            exact hab hnm.2.2.1
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hnm
        exact hab.symm hnm.2.1
  · cases k with
    | zero =>
      cases n with
      | zero =>
        cases m with
        | zero => simp at hknm
        | succ m =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons.injEq] at hknm
          exact hab hknm.1
      | succ n =>
        cases n with
        | zero =>
          cases m with
          | zero => simp at hknm
          | succ m =>
            cases m with
            | zero => simp at hknm
            | succ m =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons_append, List.cons.injEq] at hknm
              exact hab hknm.2.2.1
        | succ n =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append, List.cons.injEq] at hknm
          exact hab.symm hknm.2.1
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hknm
      exact hab hknm.1

/-- Consequently, no sensing $5' \to 3'$ WK automaton strongly accepts the literal formula
`example2LiteralLang a b` (`main.tex:577`) when $a \ne b$. -/
theorem example2LiteralLang_ne_strongLanguage {a b : T} (hab : a ≠ b) {Q : Type v}
    (M : SensingWKAutomaton T Q) :
    M.strongLanguage ≠ example2LiteralLang a b := by
  intro hEq
  exact example2LiteralLang_not_isNecklaceLanguage hab (hEq ▸ M.isNecklaceLanguage_strongLanguage)

/-- Non-vacuity witness for the refutation of the literal Example 2 formula on `Fin 2`. -/
theorem example2LiteralLang_disproof_witness :
    ¬ IsNecklaceLanguage (example2LiteralLang (0 : Fin 2) 1) :=
  example2LiteralLang_not_isNecklaceLanguage (by decide)

/-! ### Example 2: Repaired Necklace Language and Sensing **F1** Automaton (`main.tex:572-578`) -/

/-- The repaired necklace language of Example 2 (`main.tex:572-578`):
$L_{\mathrm{Ex2}} = a^* \cup b^* \cup \mathrm{cycl}(\{a^n b^m \mid n \in \{m, m + 1\}\})
= a^* \cup b^* \cup \{a^k b^n a^m \mid k + m \in \{n, n + 1\}\}
\cup \{b^k a^n b^m \mid n \in \{k + m, k + m + 1\}\}$. -/
def example2RepairedLang (a b : T) : Language T :=
  starOfFinset {a} + starOfFinset {b} + twoBlockLang a b (fun n m ↦ n = m ∨ n = m + 1)

/-- Membership in `example2RepairedLang a b`. -/
theorem mem_example2RepairedLang_iff {a b : T} {w : List T} :
    w ∈ example2RepairedLang a b ↔
      (∀ c ∈ w, c = a) ∨ (∀ c ∈ w, c = b) ∨
        w ∈ twoBlockLang a b (fun n m ↦ n = m ∨ n = m + 1) := by
  change w ∈ starOfFinset {a} + starOfFinset {b} +
      twoBlockLang a b (fun n m ↦ n = m ∨ n = m + 1) ↔ _
  simp only [Language.mem_add, mem_starOfFinset_iff, Finset.mem_singleton, or_assoc]

/-- State set of the sensing **F1** automaton from Example 2 (`main.tex:572-576`). -/
inductive Example2State where
  /-- Initial state $q_0$. -/
  | init
  /-- Branch $p_b$: reading initial $b^+$ on the left head. -/
  | pb1
  /-- Branch $p_b$: reading middle $a^*$ on the left head. -/
  | pb2
  /-- Branch $p_b$: reading trailing $b^*$ on the left head. -/
  | pb3
  /-- Branch $p_a$: reading trailing $a^+$ on the right head. -/
  | pa1
  /-- Branch $p_a$: reading middle $b^*$ on the right head. -/
  | pa2
  /-- Branch $p_a$: reading initial $a^*$ on the right head. -/
  | pa3
  /-- Branch $p$: just read $a$ on the left head; expecting $b$ on the right head. -/
  | pcA
  /-- Branch $p$: just read $b$ on the right head; expecting $a$ on the left head. -/
  | pcB
  deriving DecidableEq

/-- `Example2State` is finite (9 states). -/
instance : Finite Example2State := by
  refine Finite.of_injective (f := fun s : Example2State ↦ (match s with
    | .init => 0 | .pb1 => 1 | .pb2 => 2 | .pb3 => 3
    | .pa1 => 4 | .pa2 => 5 | .pa3 => 6 | .pcA => 7 | .pcB => 8 : Fin 9)) ?_
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> first | rfl | exact absurd h (by decide)

/-- The 9-state sensing **F1** automaton of Example 2 (`main.tex:572-576`):
- Branch 1 (`pb*`): starts with `b` on the left head and accepts $b^+ a^* b^*$;
- Branch 2 (`pa*`): ends with `a` on the right head and accepts $a^* b^* a^+$;
- Branch 3 (`pc*`): starts with `a` on the left head and alternates reading `b` on the right and
  `a` on the left, accepting $\{a^n b^m \mid n \ge 1,\ n \in \{m, m + 1\}\}$. -/
def example2Automaton (a b : T) : SensingWKAutomaton T Example2State where
  init := .init
  accept := Set.univ
  delta q u v :=
    {q' | (q = .init ∧ q' = .pb1 ∧ u = [b] ∧ v = []) ∨
          (q = .pb1 ∧ q' = .pb1 ∧ u = [b] ∧ v = []) ∨
          (q = .pb1 ∧ q' = .pb2 ∧ u = [a] ∧ v = []) ∨
          (q = .pb2 ∧ q' = .pb2 ∧ u = [a] ∧ v = []) ∨
          (q = .pb2 ∧ q' = .pb3 ∧ u = [b] ∧ v = []) ∨
          (q = .pb3 ∧ q' = .pb3 ∧ u = [b] ∧ v = []) ∨
          (q = .init ∧ q' = .pa1 ∧ u = [] ∧ v = [a]) ∨
          (q = .pa1 ∧ q' = .pa1 ∧ u = [] ∧ v = [a]) ∨
          (q = .pa1 ∧ q' = .pa2 ∧ u = [] ∧ v = [b]) ∨
          (q = .pa2 ∧ q' = .pa2 ∧ u = [] ∧ v = [b]) ∨
          (q = .pa2 ∧ q' = .pa3 ∧ u = [] ∧ v = [a]) ∨
          (q = .pa3 ∧ q' = .pa3 ∧ u = [] ∧ v = [a]) ∨
          (q = .init ∧ q' = .pcA ∧ u = [a] ∧ v = []) ∨
          (q = .pcA ∧ q' = .pcB ∧ u = [] ∧ v = [b]) ∨
          (q = .pcB ∧ q' = .pcA ∧ u = [a] ∧ v = [])}
  finite_support := by
    let f : Fin 15 → Example2State × List T × List T
      | 0 => (.init, [b], []) | 1 => (.pb1, [b], []) | 2 => (.pb1, [a], [])
      | 3 => (.pb2, [a], []) | 4 => (.pb2, [b], []) | 5 => (.pb3, [b], [])
      | 6 => (.init, [], [a]) | 7 => (.pa1, [], [a]) | 8 => (.pa1, [], [b])
      | 9 => (.pa2, [], [b]) | 10 => (.pa2, [], [a]) | 11 => (.pa3, [], [a])
      | 12 => (.init, [a], []) | 13 => (.pcA, [], [b]) | 14 => (.pcB, [a], [])
    refine (Set.finite_univ.image f).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', h⟩
    rcases h with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ |
      ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ |
      ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ |
      ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ |
      ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩
    · exact ⟨3, Set.mem_univ _, rfl⟩
    · exact ⟨4, Set.mem_univ _, rfl⟩
    · exact ⟨5, Set.mem_univ _, rfl⟩
    · exact ⟨6, Set.mem_univ _, rfl⟩
    · exact ⟨7, Set.mem_univ _, rfl⟩
    · exact ⟨8, Set.mem_univ _, rfl⟩
    · exact ⟨9, Set.mem_univ _, rfl⟩
    · exact ⟨10, Set.mem_univ _, rfl⟩
    · exact ⟨11, Set.mem_univ _, rfl⟩
    · exact ⟨12, Set.mem_univ _, rfl⟩
    · exact ⟨13, Set.mem_univ _, rfl⟩
    · exact ⟨14, Set.mem_univ _, rfl⟩

/-- Helper: every binary word containing both `a` and `b` has a conjugate starting with `a` and
ending with `b`. -/
private lemma exists_conjugate_start_end {a b : T} (hab : a ≠ b) {w : List T}
    (hall : ∀ c ∈ w, c = a ∨ c = b) (ha : a ∈ w) (hb : b ∈ w) :
    ∃ u : List T, w ~r a :: u ++ [b] := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hrot₁ : l₁ ++ a :: l₂ ~r a :: (l₂ ++ l₁) := by
    simpa [List.cons_append] using (List.isRotated_append : l₁ ++ (a :: l₂) ~r (a :: l₂) ++ l₁)
  have hb₁ : b ∈ l₂ ++ l₁ := by
    have hmem : b ∈ a :: (l₂ ++ l₁) := hrot₁.mem_iff.mp hb
    rcases List.mem_cons.mp hmem with hba | hrest
    · exact absurd hba.symm hab
    · exact hrest
  have hall₁ : ∀ c ∈ l₂ ++ l₁, c = a ∨ c = b := fun c hc ↦
    hall c (hrot₁.mem_iff.mpr (List.mem_cons_of_mem a hc))
  have hsplit : ∀ r : List T, (∀ c ∈ r, c = a ∨ c = b) → b ∈ r →
      ∃ mid : List T, ∃ k : ℕ, r = mid ++ [b] ++ List.replicate k a := by
    intro r
    induction r using List.reverseRecOn with
    | nil => intro _ h; simp at h
    | append_singleton r' c ih =>
      intro hr hb_r
      rcases hr c (by simp) with rfl | rfl
      · have hb' : b ∈ r' := by
          simp only [List.mem_append, List.mem_singleton] at hb_r
          rcases hb_r with h | h
          · exact h
          · exact absurd h.symm hab
        obtain ⟨mid, k, hr'⟩ := ih (fun d hd ↦ hr d (by simp [hd])) hb'
        exact ⟨mid, k + 1, by rw [hr', List.replicate_succ']; simp [List.append_assoc]⟩
      · exact ⟨r', 0, by simp⟩
  obtain ⟨mid, k, hr⟩ := hsplit (l₂ ++ l₁) hall₁ hb₁
  refine ⟨List.replicate k a ++ mid, ?_⟩
  have hrot₂ : (a :: (mid ++ [b])) ++ List.replicate k a ~r
      List.replicate k a ++ (a :: (mid ++ [b])) := List.isRotated_append
  have heq₁ : a :: (l₂ ++ l₁) = (a :: (mid ++ [b])) ++ List.replicate k a := by
    rw [hr]; simp [List.append_assoc]
  have heq₂ : List.replicate k a ++ (a :: (mid ++ [b])) =
      a :: (List.replicate k a ++ mid) ++ [b] := by
    have hka : List.replicate k a ++ [a] = a :: List.replicate k a := by
      rw [← List.replicate_succ', List.replicate_succ]
    calc List.replicate k a ++ (a :: (mid ++ [b]))
        = (List.replicate k a ++ [a]) ++ (mid ++ [b]) := by simp [List.append_assoc]
      _ = (a :: List.replicate k a) ++ (mid ++ [b]) := by rw [hka]
      _ = a :: (List.replicate k a ++ mid) ++ [b] := by simp [List.append_assoc]
  rw [← heq₂]
  exact hrot₁.trans (heq₁ ▸ hrot₂)

/-- Helper: ordinary language of `example2Automaton a b` (forward direction). -/
private lemma example2Automaton_consumes_sound {a b : T} {q₁ q₂ : Example2State} {p s : List T}
    (hcons : (example2Automaton a b).Consumes q₁ p s q₂) :
    (q₁ = .pb3 → (∃ m, p = List.replicate m b) ∧ s = []) ∧
    (q₁ = .pb2 → (∃ n m, p = List.replicate n a ++ List.replicate m b) ∧ s = []) ∧
    (q₁ = .pb1 →
      (∃ k n m, p = List.replicate k b ++ List.replicate n a ++ List.replicate m b) ∧ s = []) ∧
    (q₁ = .pa3 → p = [] ∧ (∃ k, s = List.replicate k a)) ∧
    (q₁ = .pa2 → p = [] ∧ (∃ k n, s = List.replicate k a ++ List.replicate n b)) ∧
    (q₁ = .pa1 →
      p = [] ∧ (∃ k n m, s = List.replicate k a ++ List.replicate n b ++ List.replicate m a)) ∧
    (q₁ = .pcB → ∃ n m, (n = m ∨ n = m + 1) ∧ p = List.replicate n a ∧ s = List.replicate m b) ∧
    (q₁ = .pcA → ∃ n m, (m = n ∨ m = n + 1) ∧ p = List.replicate n a ∧ s = List.replicate m b) ∧
    (q₁ = .init →
      (p = [] ∧ s = []) ∨
      ((∃ k n m, p = List.replicate (k + 1) b ++ List.replicate n a ++ List.replicate m b) ∧
        s = []) ∨
      (p = [] ∧
        (∃ k n m, s = List.replicate k a ++ List.replicate n b ++ List.replicate (m + 1) a)) ∨
      (∃ n m, 0 < n ∧ (n = m ∨ n = m + 1) ∧
        p = List.replicate n a ∧ s = List.replicate m b)) := by
  induction hcons with
  | refl q =>
    refine ⟨fun _ ↦ ⟨⟨0, rfl⟩, rfl⟩, fun _ ↦ ⟨⟨0, 0, rfl⟩, rfl⟩,
      fun _ ↦ ⟨⟨0, 0, 0, rfl⟩, rfl⟩, fun _ ↦ ⟨rfl, ⟨0, rfl⟩⟩,
      fun _ ↦ ⟨rfl, ⟨0, 0, rfl⟩⟩, fun _ ↦ ⟨rfl, ⟨0, 0, 0, rfl⟩⟩,
      fun _ ↦ ⟨0, 0, Or.inl rfl, rfl, rfl⟩, fun _ ↦ ⟨0, 0, Or.inl rfl, rfl, rfl⟩,
      fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
  | @step qa qb qc x y p' s' hδ _ ih =>
    obtain ⟨hpb3, hpb2, hpb1, hpa3, hpa2, hpa1, hpcB, hpcA, _⟩ := ih
    rcases hδ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · -- init -> pb1 ([b], [])
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
      obtain ⟨⟨k, n, m, rfl⟩, rfl⟩ := hpb1 rfl
      exact Or.inr (Or.inl ⟨⟨k, n, m, by rw [List.replicate_succ]; simp [List.append_assoc]⟩, rfl⟩)
    · -- pb1 -> pb1 ([b], [])
      refine ⟨by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨⟨k, n, m, rfl⟩, rfl⟩ := hpb1 rfl
      exact ⟨⟨k + 1, n, m, by rw [List.replicate_succ]; simp [List.append_assoc]⟩, rfl⟩
    · -- pb1 -> pb2 ([a], [])
      refine ⟨by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨⟨n, m, rfl⟩, rfl⟩ := hpb2 rfl
      exact ⟨⟨0, n + 1, m, by rw [List.replicate_succ]; simp⟩, rfl⟩
    · -- pb2 -> pb2 ([a], [])
      refine ⟨by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨⟨n, m, rfl⟩, rfl⟩ := hpb2 rfl
      exact ⟨⟨n + 1, m, by rw [List.replicate_succ]; simp⟩, rfl⟩
    · -- pb2 -> pb3 ([b], [])
      refine ⟨by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨⟨m, rfl⟩, rfl⟩ := hpb3 rfl
      exact ⟨⟨0, m + 1, by rw [List.replicate_succ]; simp⟩, rfl⟩
    · -- pb3 -> pb3 ([b], [])
      refine ⟨fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨⟨m, rfl⟩, rfl⟩ := hpb3 rfl
      exact ⟨⟨m + 1, by rw [List.replicate_succ]; simp⟩, rfl⟩
    · -- init -> pa1 ([], [a])
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
      obtain ⟨rfl, ⟨k, n, m, rfl⟩⟩ := hpa1 rfl
      exact Or.inr (Or.inr (Or.inl ⟨rfl,
        ⟨k, n, m, by rw [List.replicate_succ']; simp [List.append_assoc]⟩⟩))
    · -- pa1 -> pa1 ([], [a])
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp⟩
      obtain ⟨rfl, ⟨k, n, m, rfl⟩⟩ := hpa1 rfl
      exact ⟨rfl, ⟨k, n, m + 1, by rw [List.replicate_succ']; simp [List.append_assoc]⟩⟩
    · -- pa1 -> pa2 ([], [b])
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp⟩
      obtain ⟨rfl, ⟨k, n, rfl⟩⟩ := hpa2 rfl
      exact ⟨rfl, ⟨k, n + 1, 0, by rw [List.replicate_succ']; simp [List.append_assoc]⟩⟩
    · -- pa2 -> pa2 ([], [b])
      refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp⟩
      obtain ⟨rfl, ⟨k, n, rfl⟩⟩ := hpa2 rfl
      exact ⟨rfl, ⟨k, n + 1, by rw [List.replicate_succ']; simp [List.append_assoc]⟩⟩
    · -- pa2 -> pa3 ([], [a])
      refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp⟩
      obtain ⟨rfl, ⟨k, rfl⟩⟩ := hpa3 rfl
      exact ⟨rfl, ⟨k + 1, 0, by rw [List.replicate_succ']; simp⟩⟩
    · -- pa3 -> pa3 ([], [a])
      refine ⟨by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨rfl, ⟨k, rfl⟩⟩ := hpa3 rfl
      exact ⟨rfl, ⟨k + 1, by rw [List.replicate_succ']⟩⟩
    · -- init -> pcA ([a], [])
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
      obtain ⟨n, m, hnm, rfl, rfl⟩ := hpcA rfl
      refine Or.inr (Or.inr (Or.inr ⟨n + 1, m, Nat.succ_pos n, ?_,
        by rw [List.replicate_succ]; simp, by simp⟩))
      omega
    · -- pcA -> pcB ([], [b])
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp⟩
      obtain ⟨n, m, hnm, rfl, rfl⟩ := hpcB rfl
      refine ⟨n, m + 1, ?_, by simp, by rw [List.replicate_succ']⟩
      omega
    · -- pcB -> pcA ([a], [])
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_, by simp, by simp⟩
      obtain ⟨n, m, hnm, rfl, rfl⟩ := hpcA rfl
      refine ⟨n + 1, m, ?_, by rw [List.replicate_succ]; simp, by simp⟩
      omega

/-- Helper: Branch 1 (`pb*`) of `example2Automaton a b` accepts every word in $b^+ a^* b^*$. -/
private lemma example2Automaton_branch1 {a b : T} (k n m : ℕ) :
    List.replicate (k + 1) b ++ List.replicate n a ++ List.replicate m b ∈
      (example2Automaton a b).language := by
  let M := example2Automaton a b
  have hpb1_loop : ∀ t : ℕ, M.Consumes .pb1 (List.replicate t b) [] .pb1 := by
    intro t
    induction t with
    | zero => exact .refl Example2State.pb1
    | succ t ih =>
      have hδ : Example2State.pb1 ∈ M.delta .pb1 [b] [] := Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      rw [List.replicate_succ]
      simpa using SensingWKAutomaton.Consumes.step hδ ih
  have hpb2_loop : ∀ t : ℕ, M.Consumes .pb2 (List.replicate t a) [] .pb2 := by
    intro t
    induction t with
    | zero => exact .refl Example2State.pb2
    | succ t ih =>
      have hδ : Example2State.pb2 ∈ M.delta .pb2 [a] [] :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      rw [List.replicate_succ]
      simpa using SensingWKAutomaton.Consumes.step hδ ih
  have hpb3_loop : ∀ t : ℕ, M.Consumes .pb3 (List.replicate t b) [] .pb3 := by
    intro t
    induction t with
    | zero => exact .refl Example2State.pb3
    | succ t ih =>
      have hδ : Example2State.pb3 ∈ M.delta .pb3 [b] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      rw [List.replicate_succ]
      simpa using SensingWKAutomaton.Consumes.step hδ ih
  have h01 : M.Consumes .init [b] [] .pb1 := .single (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have hbk : M.Consumes .init (List.replicate (k + 1) b) [] .pb1 := by
    rw [List.replicate_succ]
    simpa using h01.trans (hpb1_loop k)
  have hF : M.IsAllFinal := SensingWKAutomaton.isAllFinal_iff.mpr rfl
  cases n with
  | zero =>
    have htot := hbk.trans (hpb1_loop m)
    simpa [List.append_assoc] using hF.consumes_mem_language htot
  | succ n =>
    have h12 : M.Consumes .pb1 [a] [] .pb2 :=
      .single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
    have han : M.Consumes .pb1 (List.replicate (n + 1) a) [] .pb2 := by
      rw [List.replicate_succ]
      simpa using h12.trans (hpb2_loop n)
    cases m with
    | zero =>
      have htot := hbk.trans han
      simpa [List.append_assoc] using hF.consumes_mem_language htot
    | succ m =>
      have h23 : M.Consumes .pb2 [b] [] .pb3 :=
        .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      have hbm : M.Consumes .pb2 (List.replicate (m + 1) b) [] .pb3 := by
        rw [List.replicate_succ]
        simpa using h23.trans (hpb3_loop m)
      have htot := (hbk.trans han).trans hbm
      simpa [List.append_assoc] using hF.consumes_mem_language htot

/-- Helper: Branch 2 (`pa*`) of `example2Automaton a b` accepts every word in $a^* b^* a^+$. -/
private lemma example2Automaton_branch2 {a b : T} (k n m : ℕ) :
    List.replicate k a ++ List.replicate n b ++ List.replicate (m + 1) a ∈
      (example2Automaton a b).language := by
  let M := example2Automaton a b
  have hpa1_loop : ∀ t : ℕ, M.Consumes .pa1 [] (List.replicate t a) .pa1 := by
    intro t
    induction t with
    | zero => exact .refl Example2State.pa1
    | succ t ih =>
      have hδ : Example2State.pa1 ∈ M.delta .pa1 [] [a] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))
      rw [List.replicate_succ']
      simpa using SensingWKAutomaton.Consumes.step hδ ih
  have hpa2_loop : ∀ t : ℕ, M.Consumes .pa2 [] (List.replicate t b) .pa2 := by
    intro t
    induction t with
    | zero => exact .refl Example2State.pa2
    | succ t ih =>
      have hδ : Example2State.pa2 ∈ M.delta .pa2 [] [b] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))
      rw [List.replicate_succ']
      simpa using SensingWKAutomaton.Consumes.step hδ ih
  have hpa3_loop : ∀ t : ℕ, M.Consumes .pa3 [] (List.replicate t a) .pa3 := by
    intro t
    induction t with
    | zero => exact .refl Example2State.pa3
    | succ t ih =>
      have hδ : Example2State.pa3 ∈ M.delta .pa3 [] [a] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))))
      rw [List.replicate_succ']
      simpa using SensingWKAutomaton.Consumes.step hδ ih
  have h04 : M.Consumes .init [] [a] .pa1 :=
    .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))
  have ham : M.Consumes .init [] (List.replicate (m + 1) a) .pa1 := by
    rw [List.replicate_succ']
    simpa using h04.trans (hpa1_loop m)
  have hF : M.IsAllFinal := SensingWKAutomaton.isAllFinal_iff.mpr rfl
  cases n with
  | zero =>
    have htot := ham.trans (hpa1_loop k)
    simpa [List.append_assoc] using hF.consumes_mem_language htot
  | succ n =>
    have h45 : M.Consumes .pa1 [] [b] .pa2 :=
      .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))
    have hbn : M.Consumes .pa1 [] (List.replicate (n + 1) b) .pa2 := by
      rw [List.replicate_succ']
      simpa using h45.trans (hpa2_loop n)
    cases k with
    | zero =>
      have htot := ham.trans hbn
      simpa [List.append_assoc] using hF.consumes_mem_language htot
    | succ k =>
      have h56 : M.Consumes .pa2 [] [a] .pa3 :=
        .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))))
      have hak : M.Consumes .pa2 [] (List.replicate (k + 1) a) .pa3 := by
        rw [List.replicate_succ']
        simpa using h56.trans (hpa3_loop k)
      have htot := (ham.trans hbn).trans hak
      simpa [List.append_assoc] using hF.consumes_mem_language htot

/-- Helper: Branch 3 (`pc*`) of `example2Automaton a b` accepts every word $a^n b^m$ with
$n \in \{m, m + 1\}$. -/
private lemma example2Automaton_branch3 {a b : T} {n m : ℕ} (hnm : n = m ∨ n = m + 1) :
    List.replicate n a ++ List.replicate m b ∈ (example2Automaton a b).language := by
  let M := example2Automaton a b
  have hF : M.IsAllFinal := SensingWKAutomaton.isAllFinal_iff.mpr rfl
  have h07 : M.Consumes .init [a] [] .pcA :=
    .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))))))
  have h78 : M.Consumes .pcA [] [b] .pcB :=
    .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))))))))
  have h87 : M.Consumes .pcB [a] [] .pcA :=
    .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))))))))))))
  have hloop : ∀ k : ℕ, M.Consumes .pcA (List.replicate k a) (List.replicate k b) .pcA := by
    intro k
    induction k with
    | zero => exact .refl Example2State.pcA
    | succ k ih =>
      have hstep := (h78.trans h87).trans ih
      have hp : ([] ++ [a]) ++ List.replicate k a = List.replicate (k + 1) a := by
        rw [List.replicate_succ]; simp
      have hs : List.replicate k b ++ ([] ++ [b]) = List.replicate (k + 1) b := by
        rw [List.replicate_succ']; simp
      rw [hp, hs] at hstep
      exact hstep
  rcases hnm with rfl | rfl
  · cases n with
    | zero => exact hF.consumes_mem_language (.refl Example2State.init)
    | succ n =>
      have htot := (h07.trans (hloop n)).trans h78
      have hp : ([a] ++ List.replicate n a) ++ [] = List.replicate (n + 1) a := by
        rw [List.replicate_succ]; simp
      have hs : [b] ++ (List.replicate n b ++ []) = List.replicate (n + 1) b := by
        rw [List.replicate_succ]; simp
      rw [hp, hs] at htot
      exact hF.consumes_mem_language htot
  · have htot := h07.trans (hloop m)
    have hp : [a] ++ List.replicate m a = List.replicate (m + 1) a := by
      rw [List.replicate_succ]; simp
    have hs : List.replicate m b ++ [] = List.replicate m b := by simp
    rw [hp, hs] at htot
    exact hF.consumes_mem_language htot

/-- **Example 2, Part 1** (`main.tex:572-578`): `example2Automaton a b` is a sensing **F1**
$5' \to 3'$ WK automaton, and whenever $a \ne b$ its strongly accepted language is
`example2RepairedLang a b`. -/
theorem example2Automaton_spec {a b : T} (hab : a ≠ b) :
    (example2Automaton a b).Satisfies .allFinalOneLimited ∧
      (example2Automaton a b).strongLanguage = example2RepairedLang a b := by
  let M := example2Automaton a b
  have hF1 : M.Satisfies .allFinalOneLimited := by
    rw [SensingWKAutomaton.satisfies_allFinalOneLimited_iff,
      SensingWKAutomaton.isAllFinal_iff, SensingWKAutomaton.isOneLimited_iff]
    refine ⟨rfl, ?_⟩
    rintro q u v ⟨q', h⟩
    rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hsub_lang : example2RepairedLang a b ≤ M.language := by
    intro w hw
    change w ∈ example2RepairedLang a b at hw
    change w ∈ M.language
    rw [mem_example2RepairedLang_iff] at hw
    rcases hw with ha | hb | htwo
    · have hw_eq : w = List.replicate w.length a := List.eq_replicate_iff.mpr ⟨rfl, ha⟩
      rw [hw_eq]
      cases w.length with
      | zero => exact (M.satisfies_allFinalOneLimited_iff.mp hF1).1.consumes_mem_language (.refl _)
      | succ k => simpa using example2Automaton_branch2 (a := a) (b := b) 0 0 k
    · have hw_eq : w = List.replicate w.length b := List.eq_replicate_iff.mpr ⟨rfl, hb⟩
      rw [hw_eq]
      cases w.length with
      | zero => exact (M.satisfies_allFinalOneLimited_iff.mp hF1).1.consumes_mem_language (.refl _)
      | succ k => simpa using example2Automaton_branch1 (a := a) (b := b) k 0 0
    · rcases mem_twoBlockLang_iff.mp htwo with ⟨i, j, k, hrel, rfl⟩ | ⟨i, j, k, hrel, rfl⟩
      · cases k with
        | zero =>
          simpa using example2Automaton_branch3 (a := a) (b := b) (by simpa using hrel)
        | succ k =>
          exact example2Automaton_branch2 i j k
      · cases i with
        | zero =>
          simpa using example2Automaton_branch3 (a := a) (b := b) (by simpa using hrel)
        | succ i =>
          exact example2Automaton_branch1 i j k
  have hneck : IsNecklaceLanguage (example2RepairedLang a b) := by
    rw [isNecklaceLanguage_iff]
    intro w w' hw hrot
    rw [mem_example2RepairedLang_iff] at hw ⊢
    rcases hw with ha | hb | htwo
    · exact Or.inl (fun c hc ↦ ha c (hrot.mem_iff.mpr hc))
    · exact Or.inr (Or.inl (fun c hc ↦ hb c (hrot.mem_iff.mpr hc)))
    · refine Or.inr (Or.inr ?_)
      rw [← cyclicClosure_powerRelLang] at htwo ⊢
      exact isNecklaceLanguage_iff.mp (isNecklaceLanguage_cyclicClosure _) htwo hrot
  refine ⟨hF1, le_antisymm ?_ ?_⟩
  · intro w hw
    have hw_lang : w ∈ M.language := M.mem_language_of_mem_strongLanguage hw
    have hall : ∀ c ∈ w, c = a ∨ c = b := by
      rw [SensingWKAutomaton.mem_language_iff,
        SensingWKAutomaton.accepts_iff_exists_consumes] at hw_lang
      obtain ⟨qf, -, p, s, rfl, hcons⟩ := hw_lang
      have hsound := (example2Automaton_consumes_sound hcons).2.2.2.2.2.2.2.2 rfl
      intro c hc
      rcases hsound with ⟨rfl, rfl⟩ | ⟨⟨k, n, m, rfl⟩, rfl⟩ | ⟨rfl, ⟨k, n, m, rfl⟩⟩ |
        ⟨n, m, -, -, rfl, rfl⟩
      · simp at hc
      · simp only [List.append_nil, List.mem_append, List.mem_replicate] at hc
        rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp only [List.nil_append, List.mem_append, List.mem_replicate] at hc
        rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · simp only [List.mem_append, List.mem_replicate] at hc
        rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    change w ∈ example2RepairedLang a b
    rw [mem_example2RepairedLang_iff]
    by_cases ha : a ∈ w
    · by_cases hb : b ∈ w
      · refine Or.inr (Or.inr ?_)
        obtain ⟨u, hrot⟩ := exists_conjugate_start_end hab hall ha hb
        have hu_acc : M.Accepts (a :: u ++ [b]) := (M.mem_strongLanguage_iff.mp hw) _ hrot
        rw [SensingWKAutomaton.accepts_iff_exists_consumes] at hu_acc
        obtain ⟨qf, -, p, s, hps, hcons⟩ := hu_acc
        have hsound := (example2Automaton_consumes_sound hcons).2.2.2.2.2.2.2.2 rfl
        rcases hsound with ⟨rfl, rfl⟩ | ⟨⟨k, n, m, rfl⟩, rfl⟩ | ⟨rfl, ⟨k, n, m, rfl⟩⟩ |
          ⟨n, m, -, hnm, rfl, rfl⟩
        · simp at hps
        · simp only [List.replicate_succ, List.cons_append, List.append_nil,
            List.cons.injEq] at hps
          exact absurd hps.1 hab
        · have hrev := congrArg List.reverse hps
          simp only [List.nil_append, List.replicate_succ', List.append_assoc,
            List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.cons_append, List.cons.injEq] at hrev
          exact absurd hrev.1 hab.symm
        · rw [← cyclicClosure_powerRelLang, mem_cyclicClosure_iff]
          exact ⟨a :: u ++ [b], mem_powerRelLang_iff.mpr ⟨n, m, hnm, hps⟩, hrot.symm⟩
      · exact Or.inl (fun c hc ↦ (hall c hc).resolve_right (fun hcb ↦ hb (hcb ▸ hc)))
    · exact Or.inr (Or.inl (fun c hc ↦ (hall c hc).resolve_left (fun hca ↦ ha (hca ▸ hc))))
  · rw [M.strongLanguage_eq_cyclicInterior]
    exact le_cyclicInterior_of_isNecklaceLanguage hneck hsub_lang

/-- Helper 5-state sensing WK automaton accepting the linear base language
$a^* \cup b^* \cup \{a^n b^m \mid n \in \{m, m + 1\}\}$ whose cyclic closure is
`example2RepairedLang a b`. -/
private def example2BaseAutomaton (a b : T) : SensingWKAutomaton T (Fin 5) where
  init := 0
  accept := Set.univ
  delta q u v :=
    {q' | (q = 0 ∧ q' = 1 ∧ u = [a] ∧ v = []) ∨
          (q = 1 ∧ q' = 1 ∧ u = [a] ∧ v = []) ∨
          (q = 0 ∧ q' = 2 ∧ u = [b] ∧ v = []) ∨
          (q = 2 ∧ q' = 2 ∧ u = [b] ∧ v = []) ∨
          (q = 0 ∧ q' = 3 ∧ u = [a] ∧ v = [b]) ∨
          (q = 3 ∧ q' = 3 ∧ u = [a] ∧ v = [b]) ∨
          (q = 0 ∧ q' = 4 ∧ u = [a] ∧ v = []) ∨
          (q = 4 ∧ q' = 4 ∧ u = [a] ∧ v = [b])}
  finite_support := by
    let f : Fin 7 → Fin 5 × List T × List T
      | 0 => (0, [a], []) | 1 => (1, [a], []) | 2 => (0, [b], [])
      | 3 => (2, [b], []) | 4 => (0, [a], [b]) | 5 => (3, [a], [b])
      | 6 => (4, [a], [b])
    refine (Set.finite_univ.image f).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', h⟩
    rcases h with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ |
      ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ |
      ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩
    · exact ⟨3, Set.mem_univ _, rfl⟩
    · exact ⟨4, Set.mem_univ _, rfl⟩
    · exact ⟨5, Set.mem_univ _, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨6, Set.mem_univ _, rfl⟩

/-- **Example 2, Part 2** (`main.tex:577-578`): `example2RepairedLang a b` is context-free. -/
theorem example2RepairedLang_isContextFree (a b : T) :
    (example2RepairedLang a b).IsContextFree := by
  let M := example2BaseAutomaton a b
  let L₀ : Language T :=
    starOfFinset {a} + starOfFinset {b} + powerRelLang a b (fun n m ↦ n = m ∨ n = m + 1)
  have hlang : M.language = L₀ := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      suffices ∀ {q₁ q₂ : Fin 5} {p s : List T}, M.Consumes q₁ p s q₂ →
          (q₁ = 1 → (∃ n, p = List.replicate n a) ∧ s = []) ∧
          (q₁ = 2 → (∃ n, p = List.replicate n b) ∧ s = []) ∧
          (q₁ = 3 → ∃ n, p = List.replicate n a ∧ s = List.replicate n b) ∧
          (q₁ = 4 → ∃ n, p = List.replicate n a ∧ s = List.replicate n b) ∧
          (q₁ = 0 → p ++ s ∈ L₀) by
        exact (this hcons).2.2.2.2 rfl
      intro q₁ q₂ p s hcons
      induction hcons with
      | refl q =>
        refine ⟨fun _ ↦ ⟨⟨0, rfl⟩, rfl⟩, fun _ ↦ ⟨⟨0, rfl⟩, rfl⟩,
          fun _ ↦ ⟨0, rfl, rfl⟩, fun _ ↦ ⟨0, rfl, rfl⟩,
          fun _ ↦ Or.inl (Or.inl (mem_starOfFinset_iff.mpr (by simp)))⟩
      | @step qa qb qc x y p' s' hδ _ ih =>
        obtain ⟨h1, h2, h3, h4, _⟩ := ih
        rcases hδ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
          obtain ⟨⟨n, rfl⟩, rfl⟩ := h1 rfl
          refine Or.inl (Or.inl (mem_starOfFinset_iff.mpr ?_))
          intro c hc
          simp only [List.append_nil, List.singleton_append, List.mem_cons,
            List.mem_replicate] at hc
          rcases hc with rfl | ⟨-, rfl⟩ <;> simp
        · refine ⟨fun _ ↦ ?_, by simp, by simp, by simp, by simp⟩
          obtain ⟨⟨n, rfl⟩, rfl⟩ := h1 rfl
          exact ⟨⟨n + 1, by rw [List.replicate_succ]; simp⟩, rfl⟩
        · refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
          obtain ⟨⟨n, rfl⟩, rfl⟩ := h2 rfl
          refine Or.inl (Or.inr (mem_starOfFinset_iff.mpr ?_))
          intro c hc
          simp only [List.append_nil, List.singleton_append, List.mem_cons,
            List.mem_replicate] at hc
          rcases hc with rfl | ⟨-, rfl⟩ <;> simp
        · refine ⟨by simp, fun _ ↦ ?_, by simp, by simp, by simp⟩
          obtain ⟨⟨n, rfl⟩, rfl⟩ := h2 rfl
          exact ⟨⟨n + 1, by rw [List.replicate_succ]; simp⟩, rfl⟩
        · refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
          obtain ⟨n, rfl, rfl⟩ := h3 rfl
          refine Or.inr (mem_powerRelLang_iff.mpr ⟨n + 1, n + 1, Or.inl rfl, ?_⟩)
          rw [List.replicate_succ, List.replicate_succ']; simp
        · refine ⟨by simp, by simp, fun _ ↦ ?_, by simp, by simp⟩
          obtain ⟨n, rfl, rfl⟩ := h3 rfl
          exact ⟨n + 1, by rw [List.replicate_succ]; simp, by rw [List.replicate_succ']⟩
        · refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
          obtain ⟨n, rfl, rfl⟩ := h4 rfl
          refine Or.inr (mem_powerRelLang_iff.mpr ⟨n + 1, n, Or.inr rfl, ?_⟩)
          rw [List.replicate_succ]; simp
        · refine ⟨by simp, by simp, by simp, fun _ ↦ ?_, by simp⟩
          obtain ⟨n, rfl, rfl⟩ := h4 rfl
          exact ⟨n + 1, by rw [List.replicate_succ]; simp, by rw [List.replicate_succ']⟩
    · intro hw
      have h1_loop : ∀ n : ℕ, M.Consumes 1 (List.replicate n a) [] 1 := by
        intro n
        induction n with
        | zero => exact .refl 1
        | succ n ih =>
          have hδ : (1 : Fin 5) ∈ M.delta 1 [a] [] := Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
          rw [List.replicate_succ]
          simpa using SensingWKAutomaton.Consumes.step hδ ih
      have h2_loop : ∀ n : ℕ, M.Consumes 2 (List.replicate n b) [] 2 := by
        intro n
        induction n with
        | zero => exact .refl 2
        | succ n ih =>
          have hδ : (2 : Fin 5) ∈ M.delta 2 [b] [] :=
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
          rw [List.replicate_succ]
          simpa using SensingWKAutomaton.Consumes.step hδ ih
      have h3_loop : ∀ n : ℕ, M.Consumes 3 (List.replicate n a) (List.replicate n b) 3 := by
        intro n
        induction n with
        | zero => exact .refl 3
        | succ n ih =>
          have hδ : (3 : Fin 5) ∈ M.delta 3 [a] [b] :=
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
          have hstep := SensingWKAutomaton.Consumes.step hδ ih
          have hp : [a] ++ List.replicate n a = List.replicate (n + 1) a := by
            rw [List.replicate_succ]; rfl
          have hs : List.replicate n b ++ [b] = List.replicate (n + 1) b := by
            rw [List.replicate_succ']
          rw [hp, hs] at hstep
          exact hstep
      have h4_loop : ∀ n : ℕ, M.Consumes 4 (List.replicate n a) (List.replicate n b) 4 := by
        intro n
        induction n with
        | zero => exact .refl 4
        | succ n ih =>
          have hδ : (4 : Fin 5) ∈ M.delta 4 [a] [b] :=
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))))
          have hstep := SensingWKAutomaton.Consumes.step hδ ih
          have hp : [a] ++ List.replicate n a = List.replicate (n + 1) a := by
            rw [List.replicate_succ]; rfl
          have hs : List.replicate n b ++ [b] = List.replicate (n + 1) b := by
            rw [List.replicate_succ']
          rw [hp, hs] at hstep
          exact hstep
      rcases hw with (ha | hb) | hpow
      · have hw_eq : w = List.replicate w.length a := List.eq_replicate_iff.mpr
          ⟨rfl, fun c hc ↦ Finset.mem_singleton.mp ((mem_starOfFinset_iff.mp ha) c hc)⟩
        rw [hw_eq]
        cases w.length with
        | zero => exact ⟨0, Set.mem_univ _, [], [], rfl, .refl 0⟩
        | succ k =>
          have h01 : M.Consumes 0 [a] [] 1 := .single (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
          refine ⟨1, Set.mem_univ _, List.replicate (k + 1) a, [], by simp, ?_⟩
          change M.Consumes 0 _ _ _
          rw [List.replicate_succ]
          simpa using h01.trans (h1_loop k)
      · have hw_eq : w = List.replicate w.length b := List.eq_replicate_iff.mpr
          ⟨rfl, fun c hc ↦ Finset.mem_singleton.mp ((mem_starOfFinset_iff.mp hb) c hc)⟩
        rw [hw_eq]
        cases w.length with
        | zero => exact ⟨0, Set.mem_univ _, [], [], rfl, .refl 0⟩
        | succ k =>
          have h02 : M.Consumes 0 [b] [] 2 :=
            .single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
          refine ⟨2, Set.mem_univ _, List.replicate (k + 1) b, [], by simp, ?_⟩
          change M.Consumes 0 _ _ _
          rw [List.replicate_succ]
          simpa using h02.trans (h2_loop k)
      · obtain ⟨n, m, hnm, rfl⟩ := mem_powerRelLang_iff.mp hpow
        rcases hnm with rfl | rfl
        · cases n with
          | zero => exact ⟨0, Set.mem_univ _, [], [], rfl, .refl 0⟩
          | succ n =>
            have h03 : M.Consumes 0 [a] [b] 3 :=
              .single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
            refine ⟨3, Set.mem_univ _, List.replicate (n + 1) a, List.replicate (n + 1) b, rfl, ?_⟩
            have hstep := h03.trans (h3_loop n)
            have hp : [a] ++ List.replicate n a = List.replicate (n + 1) a := by
              rw [List.replicate_succ]; rfl
            have hs : List.replicate n b ++ [b] = List.replicate (n + 1) b := by
              rw [List.replicate_succ']
            rw [hp, hs] at hstep
            exact hstep
        · have h04 : M.Consumes 0 [a] [] 4 :=
            .single (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))
          refine ⟨4, Set.mem_univ _, List.replicate (m + 1) a, List.replicate m b, rfl, ?_⟩
          have hstep := h04.trans (h4_loop m)
          have hp : [a] ++ List.replicate m a = List.replicate (m + 1) a := by
            rw [List.replicate_succ]; rfl
          have hs : List.replicate m b ++ [] = List.replicate m b := by simp
          rw [hp, hs] at hstep
          exact hstep
  have hcyc : cyclicClosure L₀ = example2RepairedLang a b := by
    ext w
    rw [mem_cyclicClosure_iff, mem_example2RepairedLang_iff]
    constructor
    · rintro ⟨w', (ha | hb) | hpow, hrot⟩
      · exact Or.inl (fun c hc ↦
          Finset.mem_singleton.mp ((mem_starOfFinset_iff.mp ha) c (hrot.mem_iff.mpr hc)))
      · exact Or.inr (Or.inl (fun c hc ↦
          Finset.mem_singleton.mp ((mem_starOfFinset_iff.mp hb) c (hrot.mem_iff.mpr hc))))
      · refine Or.inr (Or.inr ?_)
        rw [← cyclicClosure_powerRelLang, mem_cyclicClosure_iff]
        exact ⟨w', hpow, hrot⟩
    · rintro (ha | hb | htwo)
      · exact ⟨w, Or.inl (Or.inl (mem_starOfFinset_iff.mpr
          (fun c hc ↦ Finset.mem_singleton.mpr (ha c hc)))), .refl w⟩
      · exact ⟨w, Or.inl (Or.inr (mem_starOfFinset_iff.mpr
          (fun c hc ↦ Finset.mem_singleton.mpr (hb c hc)))), .refl w⟩
      · rw [← cyclicClosure_powerRelLang, mem_cyclicClosure_iff] at htwo
        obtain ⟨w', hw', hrot⟩ := htwo
        exact ⟨w', Or.inr hw', hrot⟩
  have hlin : IsLinearLanguage L₀ := hlang ▸ M.isLinearLanguage_language
  exact hcyc ▸ hlin.cyclicClosure_isContextFree

/-- Helper: letter-count relation for words in `example2RepairedLang a b` containing both `a` and
`b`. -/
private lemma example2RepairedLang_counts [DecidableEq T] {a b : T} (hab : a ≠ b) {w : List T}
    (hw : w ∈ example2RepairedLang a b) (ha : 0 < w.count a) (hb : 0 < w.count b) :
    w.count a = w.count b ∨ w.count a = w.count b + 1 := by
  rw [mem_example2RepairedLang_iff] at hw
  rcases hw with hall_a | hall_b | htwo
  · exfalso
    have hb_mem : b ∈ w := List.count_pos_iff.mp hb
    exact hab.symm (hall_a b hb_mem)
  · exfalso
    have ha_mem : a ∈ w := List.count_pos_iff.mp ha
    exact hab (hall_b a ha_mem)
  · rcases mem_twoBlockLang_iff.mp htwo with ⟨i, j, k, hrel, rfl⟩ | ⟨i, j, k, hrel, rfl⟩
    · have hca : (List.replicate i a ++ List.replicate j b ++ List.replicate k a).count a =
          i + k := by
        simp [List.count_append, List.count_replicate, hab.symm]
      have hcb : (List.replicate i a ++ List.replicate j b ++ List.replicate k a).count b = j := by
        simp [List.count_append, List.count_replicate, hab]
      omega
    · have hca : (List.replicate i b ++ List.replicate j a ++ List.replicate k b).count a = j := by
        simp [List.count_append, List.count_replicate, hab.symm]
      have hcb : (List.replicate i b ++ List.replicate j a ++ List.replicate k b).count b =
          i + k := by
        simp [List.count_append, List.count_replicate, hab]
      omega

/-- **Example 2, Part 3** (`main.tex:577`): `example2RepairedLang a b` is not linear whenever
$a \ne b$. -/
theorem example2RepairedLang_not_isLinearLanguage {a b : T} (hab : a ≠ b) :
    ¬ IsLinearLanguage (example2RepairedLang a b) := by
  classical
  intro hlin
  obtain ⟨p, hp⟩ := linear_pumping_lemma hlin
  let w : List T :=
    List.replicate (p + 1) b ++ List.replicate (2 * p + 2) a ++ List.replicate (p + 1) b
  have hw_mem : w ∈ example2RepairedLang a b := by
    rw [mem_example2RepairedLang_iff]
    exact Or.inr (Or.inr (mem_twoBlockLang_iff.mpr
      (Or.inr ⟨p + 1, 2 * p + 2, p + 1, Or.inl (by omega), rfl⟩)))
  have hw_len : p ≤ w.length := by simp [w]; omega
  obtain ⟨u, v, x, y, z, hsplit, hlen, hne, hpump⟩ := hp w hw_mem hw_len
  have hv_all_b : ∀ c ∈ v, c = b := by
    have htake := congrArg (List.take (u.length + v.length)) hsplit
    have huv_len : (u ++ v).length = u.length + v.length := List.length_append
    have hleft : List.take (u.length + v.length) (u ++ v ++ x ++ y ++ z) = u ++ v := by
      have h1 : u ++ v ++ x ++ y ++ z = (u ++ v) ++ (x ++ y ++ z) := by simp [List.append_assoc]
      rw [h1, List.take_left' huv_len]
    have hright : List.take (u.length + v.length) w = List.replicate (u.length + v.length) b := by
      simp only [w, List.append_assoc]
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left (by omega)]
    rw [hright, hleft] at htake
    intro c hc
    have hc' : c ∈ List.replicate (u.length + v.length) b := by
      rw [htake]; exact List.mem_append_right u hc
    exact List.eq_of_mem_replicate hc'
  have hy_all_b : ∀ c ∈ y, c = b := by
    have hrev := congrArg List.reverse hsplit
    simp only [w, List.reverse_append, List.reverse_replicate] at hrev
    have hrev' : List.replicate (p + 1) b ++ (List.replicate (2 * p + 2) a ++
        List.replicate (p + 1) b) =
        (z.reverse ++ y.reverse) ++ (x.reverse ++ v.reverse ++ u.reverse) := by
      simpa [List.append_assoc] using hrev
    have htake := congrArg (List.take (z.length + y.length)) hrev'
    have hzy_len : (z.reverse ++ y.reverse).length = z.length + y.length := by simp
    rw [List.take_left' hzy_len, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left (by omega)] at htake
    intro c hc
    have hc' : c ∈ List.replicate (z.length + y.length) b := by
      rw [htake]
      exact List.mem_append_right z.reverse (List.mem_reverse.mpr hc)
    exact List.eq_of_mem_replicate hc'
  have hvy_ca : v.count a = 0 ∧ y.count a = 0 :=
    ⟨List.count_eq_zero.mpr (fun ha ↦ hab (hv_all_b a ha)),
     List.count_eq_zero.mpr (fun ha ↦ hab (hy_all_b a ha))⟩
  have hvy_cb : v.count b = v.length ∧ y.count b = y.length := by
    refine ⟨?_, ?_⟩
    · rw [List.eq_replicate_iff.mpr ⟨rfl, hv_all_b⟩]; simp
    · rw [List.eq_replicate_iff.mpr ⟨rfl, hy_all_b⟩]; simp
  have hw2_mem := hpump 2
  have hflat : ∀ l : List T, (List.replicate 2 l).flatten = l ++ l := fun l ↦ by
    simp [List.replicate_succ]
  rw [hflat v, hflat y] at hw2_mem
  have hw_ca : w.count a = 2 * p + 2 := by
    simp [w, List.count_append, List.count_replicate, hab.symm]
  have hw_cb : w.count b = 2 * p + 2 := by
    simp [w, List.count_append, List.count_replicate, hab]; omega
  have hsplit_ca := congrArg (List.count a) hsplit
  have hsplit_cb := congrArg (List.count b) hsplit
  simp only [List.count_append] at hsplit_ca hsplit_cb
  have hw2_ca : (u ++ (v ++ v) ++ x ++ (y ++ y) ++ z).count a = 2 * p + 2 := by
    simp only [List.count_append]
    omega
  have hw2_cb : (u ++ (v ++ v) ++ x ++ (y ++ y) ++ z).count b =
      2 * p + 2 + v.length + y.length := by
    simp only [List.count_append]
    omega
  have hrel := example2RepairedLang_counts hab hw2_mem (by omega) (by omega)
  have hpos : 0 < v.length + y.length := by
    rcases hne with hv | hy
    · have := List.length_pos_of_ne_nil hv; omega
    · have := List.length_pos_of_ne_nil hy; omega
  omega

/-- **Example 2, Part 4** (`main.tex:577`): `example2RepairedLang a b` is not regular whenever
$a \ne b$. -/
theorem example2RepairedLang_not_isRegular {a b : T} (hab : a ≠ b) :
    ¬ (example2RepairedLang a b).IsRegular := by
  classical
  intro hreg
  obtain ⟨σ, _, M, hM⟩ := Language.isRegular_iff.{u, 0}.mp hreg
  let p : ℕ := Fintype.card σ
  let w : List T := List.replicate (p + 1) a ++ List.replicate (p + 1) b
  have hw_mem : w ∈ M.accepts := by
    rw [hM, mem_example2RepairedLang_iff]
    exact Or.inr (Or.inr (mem_twoBlockLang_iff.mpr
      (Or.inl ⟨p + 1, p + 1, 0, Or.inl (by omega), by simp [w]⟩)))
  have hw_len : p ≤ w.length := by simp [w]; omega
  obtain ⟨x, y, z, hsplit, hlen, hy_ne, hpump⟩ := M.pumping_lemma hw_mem hw_len
  have hy_all_a : ∀ c ∈ y, c = a := by
    have htake := congrArg (List.take (x.length + y.length)) hsplit
    have hxy_len : (x ++ y).length = x.length + y.length := List.length_append
    rw [List.take_left' hxy_len] at htake
    have hright : List.take (x.length + y.length) w = List.replicate (x.length + y.length) a := by
      simp only [w]
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left (by omega)]
    rw [hright] at htake
    intro c hc
    have hc' : c ∈ List.replicate (x.length + y.length) a := by
      rw [htake]; exact List.mem_append_right x hc
    exact List.eq_of_mem_replicate hc'
  have hy_ca : y.count a = y.length := by
    rw [List.eq_replicate_iff.mpr ⟨rfl, hy_all_a⟩]; simp
  have hy_cb : y.count b = 0 :=
    List.count_eq_zero.mpr (fun hb ↦ hab.symm (hy_all_a b hb))
  have hw3_in_mul : x ++ (y ++ y ++ y) ++ z ∈ ({x} * {y}∗ * {z} : Language T) := by
    refine Language.mem_mul.mpr ⟨x ++ (y ++ y ++ y), ?_, z, rfl, rfl⟩
    refine Language.mem_mul.mpr ⟨x, rfl, y ++ y ++ y, ?_, rfl⟩
    rw [Language.mem_kstar]
    refine ⟨[y, y, y], by simp [List.append_assoc], ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  have hw3_mem : x ++ (y ++ y ++ y) ++ z ∈ example2RepairedLang a b := hM ▸ hpump hw3_in_mul
  have hw_ca : w.count a = p + 1 := by
    simp [w, List.count_append, List.count_replicate, hab.symm]
  have hw_cb : w.count b = p + 1 := by
    simp [w, List.count_append, List.count_replicate, hab]
  have hsplit_ca := congrArg (List.count a) hsplit
  have hsplit_cb := congrArg (List.count b) hsplit
  simp only [List.count_append] at hsplit_ca hsplit_cb
  have hw3_ca : (x ++ (y ++ y ++ y) ++ z).count a = p + 1 + 2 * y.length := by
    simp only [List.count_append]
    omega
  have hw3_cb : (x ++ (y ++ y ++ y) ++ z).count b = p + 1 := by
    simp only [List.count_append]
    omega
  have hrel := example2RepairedLang_counts hab hw3_mem (by omega) (by omega)
  have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy_ne
  omega

/-! ### Non-Vacuity Witnesses on Non-Degenerate Alphabets (`Fin 2`, `Fin 3`) -/

example :
    weakWKLanguages (Fin 2) .statelessOneLimited ⊂ weakWKLanguages (Fin 2) .allFinalOneLimited ∧
    weakWKLanguages (Fin 2) .statelessOneLimited ⊂ weakWKLanguages (Fin 2) .statelessSimple ∧
    weakWKLanguages (Fin 2) .statelessSimple ⊂ weakWKLanguages (Fin 2) .stateless ∧
    weakWKLanguages (Fin 2) .statelessSimple ⊂ weakWKLanguages (Fin 2) .allFinalSimple ∧
    weakWKLanguages (Fin 2) .allFinalOneLimited ⊂ weakWKLanguages (Fin 2) .allFinalSimple ∧
    weakWKLanguages (Fin 2) .stateless ⊂ weakWKLanguages (Fin 2) .allFinal ∧
    weakWKLanguages (Fin 2) .allFinalSimple ⊂ weakWKLanguages (Fin 2) .allFinal ∧
    weakWKLanguages (Fin 2) .allFinal ⊂ weakWKLanguages (Fin 2) .star :=
  ⟨theorem1_weak_N1_ssubset_F1 (Fin 2),
   theorem1_weak_N1_ssubset_NS (Fin 2),
   theorem2_weak_NS_ssubset_N (Fin 2),
   theorem2_weak_NS_ssubset_FS (Fin 2),
   theorem3_weak_F1_ssubset_FS (Fin 2),
   theorem4_weak_N_ssubset_F (Fin 2),
   theorem5_weak_FS_ssubset_F (Fin 2),
   theorem6_weak_F_ssubset_star (Fin 2)⟩

example : strongWKLanguages (Fin 2) .statelessOneLimited ⊂
      strongWKLanguages (Fin 2) .statelessSimple ∧
    strongWKLanguages (Fin 2) .statelessOneLimited ⊂
      strongWKLanguages (Fin 2) .allFinalOneLimited ∧
    strongWKLanguages (Fin 2) .allFinalOneLimited ⊂
      strongWKLanguages (Fin 2) .allFinalSimple ∧
    strongWKLanguages (Fin 2) .statelessSimple ⊂
      strongWKLanguages (Fin 2) .allFinalSimple :=
  ⟨theorem8_strong_N1_ssubset_NS (Fin 2),
   theorem9_strong_N1_ssubset_F1 (Fin 2),
   theorem10_strong_F1_ssubset_FS (Fin 2),
   theorem10_strong_NS_ssubset_FS (Fin 2)⟩

example : (example2Automaton (0 : Fin 2) 1).Satisfies .allFinalOneLimited ∧
    (example2Automaton (0 : Fin 2) 1).strongLanguage = example2RepairedLang (0 : Fin 2) 1 ∧
    (example2RepairedLang (0 : Fin 2) 1).IsContextFree ∧
    ¬ IsLinearLanguage (example2RepairedLang (0 : Fin 2) 1) ∧
    ¬ (example2RepairedLang (0 : Fin 2) 1).IsRegular :=
  ⟨(example2Automaton_spec (a := (0 : Fin 2)) (b := 1) (by decide)).1,
   (example2Automaton_spec (a := (0 : Fin 2)) (b := 1) (by decide)).2,
   example2RepairedLang_isContextFree (0 : Fin 2) 1,
   example2RepairedLang_not_isLinearLanguage (a := (0 : Fin 2)) (b := 1) (by decide),
   example2RepairedLang_not_isRegular (a := (0 : Fin 2)) (b := 1) (by decide)⟩

example :
    let w : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 0, 0, 2, 1]
    IsPattern [0, 0, 2, 1, 0] w ∧ PatternFitsAt [0, 0] [2, 1, 0] w ⟨9, by decide⟩ :=
  example1_pattern_and_fit (0 : Fin 3) 1 2

end Papers.arxiv_2409_06976

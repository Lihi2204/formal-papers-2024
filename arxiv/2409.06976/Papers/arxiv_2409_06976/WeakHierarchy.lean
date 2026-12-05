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

public import Papers.arxiv_2409_06976.CyclicClosure

import Mathlib.Algebra.Group.Even
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Hierarchy of Weakly Accepted Necklace Language Classes (Part 1)

This module formalizes shared power-block and first-step helpers together with Proposition 4 and
Theorems 1–4 from Section 3 (`main.tex:282-385`) of Benedek Nagy, *"5' -> 3' Watson-Crick
Automata accepting Necklaces"* (`arXiv:2409.06976`). Theorems 5 and 6 follow in
`WeakHierarchyTop.lean`.

## Main results

* `Papers.arxiv_2409_06976.cyclicClosure_powerRelLang`: characterizes the cyclic closure of
  $\{a^n b^m \mid P(n, m)\}$ as $\{a^i b^j a^k \mid P(i + k, j)\} \cup
  \{b^i a^j b^k \mid P(j, i + k)\}$.
* `Papers.arxiv_2409_06976.proposition4_weak_N1_example`: Proposition 4 (`main.tex:282-290`).
* `Papers.arxiv_2409_06976.theorem1_weak_N1_ssubset_F1`,
  `theorem1_weak_N1_ssubset_NS`: Theorem (`thm:2`, `main.tex:295-328`):
  $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{F1}$ and
  $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{NS}$.
* `Papers.arxiv_2409_06976.theorem2_weak_NS_ssubset_N`,
  `theorem2_weak_NS_ssubset_FS`: Theorem (`thm:3`, `main.tex:331-355`):
  $\mathcal{W}_{NS} \subsetneq \mathcal{W}_{N}$ and
  $\mathcal{W}_{NS} \subsetneq \mathcal{W}_{FS}$.
* `Papers.arxiv_2409_06976.theorem3_weak_F1_ssubset_FS`: Theorem (`thm:4`, `main.tex:358-369`):
  $\mathcal{W}_{F1} \subsetneq \mathcal{W}_{FS}$.
* `Papers.arxiv_2409_06976.theorem4_weak_N_ssubset_F`: Theorem (`main.tex:373-385`):
  $\mathcal{W}_{N} \subsetneq \mathcal{W}_{F}$.
-/

public section

namespace Papers.arxiv_2409_06976

universe u

variable {T : Type u}

/-! ### Shared Power-Block and First-Step Helpers -/

/-- The language $\{a^n b^m \mid P(n, m)\}$ for a relation `P : ℕ → ℕ → Prop`. -/
def powerRelLang (a b : T) (P : ℕ → ℕ → Prop) : Language T :=
  {w | ∃ n m : ℕ, P n m ∧ w = List.replicate n a ++ List.replicate m b}

/-- Membership in `powerRelLang a b P`. -/
theorem mem_powerRelLang_iff {a b : T} {P : ℕ → ℕ → Prop} {w : List T} :
    w ∈ powerRelLang a b P ↔ ∃ n m : ℕ, P n m ∧ w = List.replicate n a ++ List.replicate m b := by
  rfl

/-- The necklace language
$\{a^i b^j a^k \mid P(i + k, j)\} \cup \{b^i a^j b^k \mid P(j, i + k)\}$. -/
def twoBlockLang (a b : T) (P : ℕ → ℕ → Prop) : Language T :=
  {w | (∃ i j k : ℕ, P (i + k) j ∧
          w = List.replicate i a ++ List.replicate j b ++ List.replicate k a) ∨
       (∃ i j k : ℕ, P j (i + k) ∧
          w = List.replicate i b ++ List.replicate j a ++ List.replicate k b)}

/-- Membership in `twoBlockLang a b P`. -/
theorem mem_twoBlockLang_iff {a b : T} {P : ℕ → ℕ → Prop} {w : List T} :
    w ∈ twoBlockLang a b P ↔
      (∃ i j k : ℕ, P (i + k) j ∧
        w = List.replicate i a ++ List.replicate j b ++ List.replicate k a) ∨
      (∃ i j k : ℕ, P j (i + k) ∧
        w = List.replicate i b ++ List.replicate j a ++ List.replicate k b) := by
  rfl

/-- Characterization of conjugates of `a^n b^m`: the cyclic closure of `powerRelLang a b P`
equals `twoBlockLang a b P`. -/
theorem cyclicClosure_powerRelLang (a b : T) (P : ℕ → ℕ → Prop) :
    cyclicClosure (powerRelLang a b P) = twoBlockLang a b P := by
  ext w
  rw [mem_cyclicClosure_iff]
  constructor
  · rintro ⟨w', ⟨n, m, hP, rfl⟩, hrot⟩
    obtain ⟨u, v, huv, rfl⟩ := isRotated_iff_exists_append.mp hrot
    rcases List.append_eq_append_iff.mp huv with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
    · -- `u = replicate n a ++ t` and `replicate m b = t ++ v`
      have hv_len : v.length ≤ m := by
        have := congrArg List.length ht2
        simp only [List.length_replicate, List.length_append] at this
        omega
      have ht_len : t.length = m - v.length := by
        have := congrArg List.length ht2
        simp only [List.length_replicate, List.length_append] at this
        omega
      have ht : t = List.replicate (m - v.length) b := by
        have h1 := congrArg (List.take t.length) ht2
        rw [List.take_left, List.take_replicate, ht_len,
          Nat.min_eq_left (Nat.sub_le m v.length)] at h1
        exact h1.symm
      have hv : v = List.replicate v.length b := by
        have h1 := congrArg (List.drop t.length) ht2
        rw [List.drop_left, List.drop_replicate, ht_len, Nat.sub_sub_self hv_len] at h1
        exact h1.symm
      refine Or.inr ⟨v.length, n, m - v.length, ?_, ?_⟩
      · rwa [Nat.add_sub_cancel' hv_len]
      · conv_lhs => rw [ht1, hv, ht]
        simp [List.append_assoc]
    · -- `replicate n a = u ++ t` and `v = t ++ replicate m b`
      have hu_len : u.length ≤ n := by
        have := congrArg List.length ht1
        simp only [List.length_replicate, List.length_append] at this
        omega
      have hu : u = List.replicate u.length a := by
        have h1 := congrArg (List.take u.length) ht1
        rw [List.take_left, List.take_replicate, Nat.min_eq_left hu_len] at h1
        exact h1.symm
      have ht : t = List.replicate (n - u.length) a := by
        have h1 := congrArg (List.drop u.length) ht1
        rw [List.drop_left, List.drop_replicate] at h1
        exact h1.symm
      refine Or.inl ⟨n - u.length, m, u.length, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hu_len]
      · conv_lhs => rw [ht2, ht, hu]
        simp
  · rintro (⟨i, j, k, hP, rfl⟩ | ⟨i, j, k, hP, rfl⟩)
    · refine ⟨List.replicate (i + k) a ++ List.replicate j b, ⟨i + k, j, hP, rfl⟩, ?_⟩
      have hrep : List.replicate (i + k) a = List.replicate k a ++ List.replicate i a := by
        rw [Nat.add_comm i k, List.replicate_add]
      rw [hrep, List.append_assoc]
      have hrot : List.replicate k a ++ (List.replicate i a ++ List.replicate j b) ~r
          (List.replicate i a ++ List.replicate j b) ++ List.replicate k a :=
        List.isRotated_append
      exact hrot
    · refine ⟨List.replicate j a ++ List.replicate (i + k) b, ⟨j, i + k, hP, rfl⟩, ?_⟩
      have hrep : List.replicate (i + k) b = List.replicate k b ++ List.replicate i b := by
        rw [Nat.add_comm i k, List.replicate_add]
      rw [hrep, ← List.append_assoc]
      have hrot : (List.replicate j a ++ List.replicate k b) ++ List.replicate i b ~r
          List.replicate i b ++ (List.replicate j a ++ List.replicate k b) :=
        List.isRotated_append
      simpa [List.append_assoc] using hrot

/-- Decomposition at the first input-consuming transition in a `Consumes` run. -/
theorem SensingWKAutomaton.Consumes.exists_first_nonempty_step {Q : Type*}
    {M : SensingWKAutomaton T Q} {q qf : Q} {p s : List T}
    (h : M.Consumes q p s qf) (hne : p ++ s ≠ []) :
    ∃ (q₁ q₂ : Q) (x y p' s' : List T),
      M.Consumes q [] [] q₁ ∧
      q₂ ∈ M.delta q₁ x y ∧
      x ++ y ≠ [] ∧
      M.Consumes q₂ p' s' qf ∧
      p = x ++ p' ∧ s = s' ++ y := by
  induction h with
  | refl => exact absurd rfl hne
  | @step qa qb qc x y p' s' hδ hrest ih =>
    by_cases hxy : x ++ y = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxy
      simp only [List.nil_append, List.append_nil] at hne ⊢
      obtain ⟨q₁, q₂, x', y', p'', s'', heps, hδ', hne', hrest', rfl, rfl⟩ := ih hne
      exact ⟨q₁, q₂, x', y', p'', s'', by simpa using Consumes.step hδ heps, hδ', hne',
        hrest', rfl, rfl⟩
    · exact ⟨qa, qb, x, y, p', s', .refl qa, hδ, hxy, hrest, rfl, rfl⟩

/-- Any stateless (**N**) automaton weakly accepting a singleton word `[a]` also weakly accepts
`[a, a]`. -/
private lemma stateless_double_mem_weakLanguage {Q : Type*} {M : SensingWKAutomaton T Q}
    (hN : M.IsStateless) {a : T} (ha : [a] ∈ M.weakLanguage) :
    [a, a] ∈ M.weakLanguage := by
  rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, mem_cyclicClosure_iff] at ha ⊢
  obtain ⟨w', hw', hrot⟩ := ha
  have hw'_eq : w' = [a] := List.isRotated_singleton_iff.mp hrot
  subst hw'_eq
  rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hw'
  obtain ⟨qf, -, p, s, hps, hcons⟩ := hw'
  obtain ⟨q₁, q₂, x, y, p', s', -, hδ, hxy_ne, -, rfl, rfl⟩ :=
    hcons.exists_first_nonempty_step (by rw [← hps]; simp)
  have hq₁ : q₁ = M.init := (SensingWKAutomaton.isStateless_iff.mp hN).1 q₁
  subst hq₁
  have hlen : x.length + y.length = 1 := by
    have h1 := congrArg List.length hps
    simp only [List.length_cons, List.length_nil, List.length_append] at h1
    have h2 : 0 < x.length + y.length := by
      have := List.length_pos_of_ne_nil hxy_ne
      simpa [List.length_append] using this
    omega
  have hxy_sub : x ++ y = [a] := by
    have hp'_nil : p' = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hps
      simp only [List.length_cons, List.length_nil, List.length_append] at this; omega)
    have hs'_nil : s' = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hps
      simp only [List.length_cons, List.length_nil, List.length_append] at this; omega)
    subst hp'_nil; subst hs'_nil
    simpa using hps.symm
  cases x with
  | nil =>
    simp only [List.nil_append] at hxy_sub
    subst hxy_sub
    have hmem := hN.replicate_right_mem_language hδ 2
    exact ⟨[a, a], by simpa using hmem, .refl _⟩
  | cons c xs =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons] at hlen; omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by
      simp only [hxs, List.length_cons, List.length_nil] at hlen; omega)
    subst hxs; subst hy
    simp only [List.append_nil, List.cons.injEq, and_true] at hxy_sub
    subst hxy_sub
    have hmem := hN.replicate_left_mem_language hδ 2
    exact ⟨[c, c], by simpa using hmem, .refl _⟩

/-- Any all-final 1-limited (**F1**) automaton weakly accepting `[a, a]` also weakly accepts
`[a]`. -/
private lemma allFinalOneLimited_singleton_mem_weakLanguage {Q : Type*}
    {M : SensingWKAutomaton T Q} (hF : M.IsAllFinal) (h1 : M.IsOneLimited) {a : T}
    (haa : [a, a] ∈ M.weakLanguage) :
    [a] ∈ M.weakLanguage := by
  rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, mem_cyclicClosure_iff] at haa ⊢
  obtain ⟨w', hw', hrot⟩ := haa
  have hw'_eq : w' = [a, a] := by
    have hrot' : [a, a] ~r w' := hrot.symm
    obtain ⟨n, -, rfl⟩ := List.isRotated_iff_mod.mp hrot'
    simpa using List.rotate_replicate a 2 n
  subst hw'_eq
  rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hw'
  obtain ⟨qf, -, p, s, hps, hcons⟩ := hw'
  cases hcons with
  | refl => simp at hps
  | @step _ qb _ x y p' s' hδ _ =>
    have hxy_len := SensingWKAutomaton.isOneLimited_iff_length_add_eq_one.mp h1 M.init x y ⟨qb, hδ⟩
    have hxy_mem : x ++ y ∈ M.language := hF.consumes_mem_language (.single hδ)
    have hxy_eq : x ++ y = [a] := by
      cases hx : x with
      | nil =>
        cases hy : y with
        | nil => simp [hx, hy] at hxy_len
        | cons c ys =>
          have hys : ys = [] := List.eq_nil_of_length_eq_zero (by
            simp only [hx, hy, List.length_nil, List.length_cons] at hxy_len; omega)
          subst hys
          have hc : c ∈ ([a, a] : List T) := by rw [hps, hx, hy]; simp
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
          simp [hc]
      | cons c xs =>
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by
          simp only [hx, List.length_cons] at hxy_len; omega)
        have hy : y = [] := List.eq_nil_of_length_eq_zero (by
          simp only [hx, hxs, List.length_cons, List.length_nil] at hxy_len; omega)
        subst hxs; subst hy
        have hc : c ∈ ([a, a] : List T) := by rw [hps, hx]; simp
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
        simp [hc]
    rw [hxy_eq] at hxy_mem
    exact ⟨[a], hxy_mem, .refl _⟩

/-- Number of adjacent letter changes in a word. -/
private def altCount [DecidableEq T] : List T → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = y then 0 else 1) + altCount (y :: xs)

private lemma altCount_replicate [DecidableEq T] (n : ℕ) (a : T) :
    altCount (List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [List.replicate_succ, altCount, ↓reduceIte, zero_add]
      exact ih

private lemma altCount_append_le [DecidableEq T] (u v : List T) :
    altCount (u ++ v) ≤ altCount u + altCount v + 1 := by
  induction u with
  | nil => simp [altCount]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => simp [altCount]
      | cons y ys =>
        simp only [List.singleton_append, altCount]
        split_ifs <;> omega
    | cons z zs =>
      simp only [List.cons_append, altCount] at ih ⊢
      omega

private lemma altCount_three_blocks_le [DecidableEq T] (a b : T) (i j k : ℕ) :
    altCount (List.replicate i a ++ List.replicate j b ++ List.replicate k a) ≤ 2 := by
  have h1 := altCount_append_le (List.replicate i a ++ List.replicate j b) (List.replicate k a)
  have h2 := altCount_append_le (List.replicate i a) (List.replicate j b)
  have hr1 := altCount_replicate i a
  have hr2 := altCount_replicate j b
  have hr3 := altCount_replicate k a
  omega

/-! ### Proposition 4 (`main.tex:282-290`) -/

/-- The sensing **N1** automaton from Proposition 4 (`main.tex:283`) with transitions
`q ∈ δ(q, a, λ)` and `q ∈ δ(q, λ, b)`. -/
def prop4Automaton (a b : T) : SensingWKAutomaton T Unit where
  init := ()
  accept := Set.univ
  delta _ u v := {q | q = () ∧ ((u = [a] ∧ v = []) ∨ (u = [] ∧ v = [b]))}
  finite_support := by
    refine ((Set.finite_singleton ((), [a], [])).union
      (Set.finite_singleton ((), [], [b]))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Proposition 4** (`main.tex:282-290`): the sensing **N1** $5' \to 3'$ WK automaton
`prop4Automaton a b` weakly accepts
$L = \{b^i a^j b^k \mid i, j, k \in \mathbb{N}_0\} \cup
\{a^i b^j a^k \mid i, j, k \in \mathbb{N}_0\}$. -/
theorem proposition4_weak_N1_example (a b : T) :
    (prop4Automaton a b).Satisfies .statelessOneLimited ∧
      (prop4Automaton a b).weakLanguage = twoBlockLang a b (fun _ _ ↦ True) := by
  have hN1 : (prop4Automaton a b).Satisfies .statelessOneLimited := by
    rw [SensingWKAutomaton.satisfies_statelessOneLimited_iff,
      SensingWKAutomaton.isStateless_iff, SensingWKAutomaton.isOneLimited_iff]
    refine ⟨⟨fun _ ↦ rfl, rfl⟩, ?_⟩
    rintro _ u v ⟨_, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hlang : (prop4Automaton a b).language = powerRelLang a b (fun _ _ ↦ True) := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      suffices ∀ {q₁ q₂ : Unit} {p s : List T}, (prop4Automaton a b).Consumes q₁ p s q₂ →
          ∃ n m : ℕ, p = List.replicate n a ∧ s = List.replicate m b by
        obtain ⟨n, m, rfl, rfl⟩ := this hcons
        exact ⟨n, m, trivial, rfl⟩
      intro q₁ q₂ p s hcons
      induction hcons with
      | refl => exact ⟨0, 0, rfl, rfl⟩
      | @step _ _ _ x y p' s' hδ _ ih =>
        obtain ⟨n, m, rfl, rfl⟩ := ih
        rcases hδ.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨n + 1, m, by simp [List.replicate_succ], by simp⟩
        · exact ⟨n, m + 1, by simp, by simp [List.replicate_succ']⟩
    · rintro ⟨n, m, -, rfl⟩
      refine ⟨(), Set.mem_univ _, List.replicate n a, List.replicate m b, rfl, ?_⟩
      have hL : (prop4Automaton a b).Consumes () (List.replicate n a) [] () := by
        induction n with
        | zero => exact .refl ()
        | succ n ih =>
          have hδ : () ∈ (prop4Automaton a b).delta () [a] [] := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
          rw [List.replicate_succ]
          simpa using SensingWKAutomaton.Consumes.step hδ ih
      have hR : (prop4Automaton a b).Consumes () [] (List.replicate m b) () := by
        induction m with
        | zero => exact .refl ()
        | succ m ih =>
          have hδ : () ∈ (prop4Automaton a b).delta () [] [b] := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
          rw [List.replicate_succ']
          simpa using SensingWKAutomaton.Consumes.step hδ ih
      simpa using hL.trans hR
  refine ⟨hN1, ?_⟩
  rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang, cyclicClosure_powerRelLang]

/-! ### Theorem 1 (`thm:2`, `main.tex:295-328`): $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{F1}$ and
$\mathcal{W}_{N1} \subsetneq \mathcal{W}_{NS}$ -/

/-- Witness language for $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{F1}$ and
$\mathcal{W}_{NS} \subsetneq \mathcal{W}_{FS}$ (`main.tex:305, 351`). -/
def thm2WitnessF1Lang (a b : T) : Language T :=
  twoBlockLang a b (fun n m ↦ n = m ∨ n = m + 1)

/-- The 2-state **F1** automaton weakly accepting `thm2WitnessF1Lang a b` (`main.tex:307`). -/
def thm2WitnessF1Automaton (a b : T) : SensingWKAutomaton T Bool where
  init := false
  accept := Set.univ
  delta q u v :=
    {q' | (q = false ∧ q' = true ∧ u = [a] ∧ v = []) ∨
          (q = true ∧ q' = false ∧ u = [] ∧ v = [b])}
  finite_support := by
    refine ((Set.finite_singleton (false, [a], [])).union
      (Set.finite_singleton (true, [], [b]))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `thm2WitnessF1Automaton a b` is **F1** and weakly accepts `thm2WitnessF1Lang a b`. -/
theorem thm2WitnessF1Automaton_spec (a b : T) :
    (thm2WitnessF1Automaton a b).Satisfies .allFinalOneLimited ∧
      (thm2WitnessF1Automaton a b).weakLanguage = thm2WitnessF1Lang a b := by
  have hF1 : (thm2WitnessF1Automaton a b).Satisfies .allFinalOneLimited := by
    rw [SensingWKAutomaton.satisfies_allFinalOneLimited_iff,
      SensingWKAutomaton.isAllFinal_iff, SensingWKAutomaton.isOneLimited_iff]
    refine ⟨rfl, ?_⟩
    rintro q u v ⟨q', ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hlang : (thm2WitnessF1Automaton a b).language =
      powerRelLang a b (fun n m ↦ n = m ∨ n = m + 1) := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      suffices ∀ {q₁ q₂ : Bool} {p s : List T},
          (thm2WitnessF1Automaton a b).Consumes q₁ p s q₂ →
          (q₁ = false → ∃ n m : ℕ, (n = m ∨ n = m + 1) ∧
            p = List.replicate n a ∧ s = List.replicate m b) ∧
          (q₁ = true → ∃ n m : ℕ, (m = n ∨ m = n + 1) ∧
            p = List.replicate n a ∧ s = List.replicate m b) by
        obtain ⟨n, m, hnm, rfl, rfl⟩ := (this hcons).1 rfl
        exact ⟨n, m, hnm, rfl⟩
      intro q₁ q₂ p s hcons
      induction hcons with
      | refl q =>
        exact ⟨fun _ ↦ ⟨0, 0, Or.inl rfl, rfl, rfl⟩, fun _ ↦ ⟨0, 0, Or.inl rfl, rfl, rfl⟩⟩
      | @step qa qb qc x y p' s' hδ _ ih =>
        rcases hδ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          obtain ⟨n, m, hnm, rfl, rfl⟩ := ih.2 rfl
          refine ⟨n + 1, m, ?_, by simp [List.replicate_succ], by simp⟩
          rcases hnm with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          obtain ⟨n, m, hnm, rfl, rfl⟩ := ih.1 rfl
          refine ⟨n, m + 1, ?_, by simp, by simp [List.replicate_succ']⟩
          rcases hnm with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
    · rintro ⟨n, m, hnm, rfl⟩
      have hloop : ∀ k : ℕ,
          (thm2WitnessF1Automaton a b).Consumes false (List.replicate k a) (List.replicate k b)
            false := by
        intro k
        induction k with
        | zero => exact .refl false
        | succ k ih =>
          have h1 : true ∈ (thm2WitnessF1Automaton a b).delta false [a] [] :=
            Or.inl ⟨rfl, rfl, rfl, rfl⟩
          have h2 : false ∈ (thm2WitnessF1Automaton a b).delta true [] [b] :=
            Or.inr ⟨rfl, rfl, rfl, rfl⟩
          have hstep := SensingWKAutomaton.Consumes.step h1
            (SensingWKAutomaton.Consumes.step h2 ih)
          rw [List.replicate_succ, List.replicate_succ']
          simpa only [List.singleton_append, List.nil_append, List.append_nil] using hstep
      rcases hnm with rfl | rfl
      · exact ⟨false, Set.mem_univ _, List.replicate n a, List.replicate n b, rfl, hloop n⟩
      · have h1 : true ∈ (thm2WitnessF1Automaton a b).delta false [a] [] :=
          Or.inl ⟨rfl, rfl, rfl, rfl⟩
        have hstep := (hloop m).trans (.single h1)
        refine ⟨true, Set.mem_univ _, List.replicate (m + 1) a, List.replicate m b, rfl, ?_⟩
        rw [List.replicate_succ']
        change (thm2WitnessF1Automaton a b).Consumes false _ _ _
        simpa only [List.nil_append] using hstep
  refine ⟨hF1, ?_⟩
  rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang, cyclicClosure_powerRelLang,
    thm2WitnessF1Lang]

/-- `thm2WitnessF1Lang a b` is not weakly accepted by any stateless (**N**) automaton when `a ≠ b`
(hence neither in $\mathcal{W}_{N1}$ nor in $\mathcal{W}_{NS}$). -/
theorem thm2WitnessF1Lang_not_mem_weak_stateless {a b : T} (hab : a ≠ b) :
    thm2WitnessF1Lang a b ∉ weakWKLanguages T .stateless := by
  classical
  intro hmem
  obtain ⟨Q, _, M, hN_sat, hM⟩ := mem_weakWKLanguages_iff.mp hmem
  have hN : M.IsStateless := M.satisfies_stateless_iff.mp hN_sat
  have ha : [a] ∈ M.weakLanguage := by
    rw [hM]
    exact Or.inl ⟨1, 0, 0, Or.inr rfl, rfl⟩
  have haa : [a, a] ∈ thm2WitnessF1Lang a b := by
    rw [← hM]
    exact stateless_double_mem_weakLanguage hN ha
  rcases haa with ⟨i, j, k, hcond, heq⟩ | ⟨i, j, k, hcond, heq⟩
  · have hca := congrArg (List.count a) heq
    have hcb := congrArg (List.count b) heq
    simp only [List.count_cons, List.count_nil, List.count_append, List.count_replicate,
      beq_self_eq_true, beq_iff_eq, hab, hab.symm, ↓reduceIte] at hca hcb
    omega
  · have hca := congrArg (List.count a) heq
    have hcb := congrArg (List.count b) heq
    simp only [List.count_cons, List.count_nil, List.count_append, List.count_replicate,
      beq_self_eq_true, beq_iff_eq, hab, hab.symm, ↓reduceIte] at hca hcb
    omega

/-- **Theorem 1, Part 1** (`thm:2`, `main.tex:295-318`):
$\mathcal{W}_{N1} \subsetneq \mathcal{W}_{F1}$. -/
theorem theorem1_weak_N1_ssubset_F1 (T : Type u) [Nontrivial T] :
    weakWKLanguages T .statelessOneLimited ⊂ weakWKLanguages T .allFinalOneLimited := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hN1, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    have ⟨hN, h1⟩ := M.satisfies_statelessOneLimited_iff.mp hN1
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M, M.satisfies_allFinalOneLimited_iff.mpr ⟨hN.isAllFinal, h1⟩, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    obtain ⟨hF1, hlang⟩ := thm2WitnessF1Automaton_spec a b
    have hmemF1 : thm2WitnessF1Lang a b ∈ weakWKLanguages T .allFinalOneLimited :=
      hlang ▸ mem_weakWKLanguages_of_finite (thm2WitnessF1Automaton a b) hF1
    obtain ⟨Q, _, M, hN1, hM⟩ := mem_weakWKLanguages_iff.mp (hsub hmemF1)
    have hN : M.IsStateless := (M.satisfies_statelessOneLimited_iff.mp hN1).1
    exact thm2WitnessF1Lang_not_mem_weak_stateless hab
      (mem_weakWKLanguages_iff.mpr ⟨Q, inferInstance, M, M.satisfies_stateless_iff.mpr hN, hM⟩)

/-- Witness language for $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{NS}$ (`main.tex:319`). -/
def thm2WitnessNSLang (a b : T) : Language T :=
  twoBlockLang a b (fun n _ ↦ Even n)

/-- The sensing **NS** automaton weakly accepting `thm2WitnessNSLang a b` (`main.tex:321`). -/
def thm2WitnessNSAutomaton (a b : T) : SensingWKAutomaton T Unit where
  init := ()
  accept := Set.univ
  delta _ u v := {q | q = () ∧ ((u = [a, a] ∧ v = []) ∨ (u = [] ∧ v = [b]))}
  finite_support := by
    refine ((Set.finite_singleton ((), [a, a], [])).union
      (Set.finite_singleton ((), [], [b]))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Theorem 1, Part 2** (`thm:2`, `main.tex:319-328`):
$\mathcal{W}_{N1} \subsetneq \mathcal{W}_{NS}$. -/
theorem theorem1_weak_N1_ssubset_NS (T : Type u) [Nontrivial T] :
    weakWKLanguages T .statelessOneLimited ⊂ weakWKLanguages T .statelessSimple := by
  classical
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hN1, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    have ⟨hN, h1⟩ := M.satisfies_statelessOneLimited_iff.mp hN1
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M, M.satisfies_statelessSimple_iff.mpr ⟨hN, h1.isSimple⟩, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    let M := thm2WitnessNSAutomaton a b
    have hNS : M.Satisfies .statelessSimple := by
      rw [SensingWKAutomaton.satisfies_statelessSimple_iff,
        SensingWKAutomaton.isStateless_iff, SensingWKAutomaton.isSimple_iff]
      refine ⟨⟨fun _ ↦ rfl, rfl⟩, ?_⟩
      rintro _ u v ⟨_, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hlang : M.language = powerRelLang a b (fun n _ ↦ Even n) := by
      ext w
      rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
      constructor
      · rintro ⟨qf, -, p, s, rfl, hcons⟩
        suffices ∀ {q₁ q₂ : Unit} {p s : List T}, M.Consumes q₁ p s q₂ →
            ∃ n m : ℕ, Even n ∧ p = List.replicate n a ∧ s = List.replicate m b by
          obtain ⟨n, m, hn, rfl, rfl⟩ := this hcons
          exact ⟨n, m, hn, rfl⟩
        intro q₁ q₂ p s hcons
        induction hcons with
        | refl => exact ⟨0, 0, ⟨0, rfl⟩, rfl, rfl⟩
        | @step _ _ _ x y p' s' hδ _ ih =>
          obtain ⟨n, m, hn, rfl, rfl⟩ := ih
          rcases hδ.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨n + 2, m, hn.add ⟨1, rfl⟩, by simp [List.replicate_succ], by simp⟩
          · exact ⟨n, m + 1, hn, by simp, by simp [List.replicate_succ']⟩
      · rintro ⟨n, m, ⟨k, rfl⟩, rfl⟩
        refine ⟨(), Set.mem_univ _, List.replicate (k + k) a, List.replicate m b, rfl, ?_⟩
        have hL : M.Consumes () (List.replicate (k + k) a) [] () := by
          induction k with
          | zero => exact .refl ()
          | succ k ih =>
            have hδ : () ∈ M.delta () [a, a] [] := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            have hstep := SensingWKAutomaton.Consumes.step hδ ih
            have heq : (k + 1) + (k + 1) = (k + k) + 2 := by omega
            rw [heq, List.replicate_succ, List.replicate_succ]
            simpa only [List.cons_append, List.nil_append, List.append_nil] using hstep
        have hR : M.Consumes () [] (List.replicate m b) () := by
          induction m with
          | zero => exact .refl ()
          | succ m ih =>
            have hδ : () ∈ M.delta () [] [b] := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
            rw [List.replicate_succ']
            simpa only [List.nil_append] using SensingWKAutomaton.Consumes.step hδ ih
        simpa only [List.append_nil, List.nil_append] using hL.trans hR
    have hwlang : M.weakLanguage = thm2WitnessNSLang a b := by
      rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang, cyclicClosure_powerRelLang,
        thm2WitnessNSLang]
    have hmemNS : thm2WitnessNSLang a b ∈ weakWKLanguages T .statelessSimple :=
      hwlang ▸ mem_weakWKLanguages_of_finite M hNS
    obtain ⟨Q, _, M', hN1, hM'⟩ := mem_weakWKLanguages_iff.mp (hsub hmemNS)
    have ⟨hN', h1'⟩ := M'.satisfies_statelessOneLimited_iff.mp hN1
    have haa : [a, a] ∈ M'.weakLanguage := by
      rw [hM']
      exact Or.inl ⟨2, 0, 0, ⟨1, rfl⟩, rfl⟩
    have ha : [a] ∈ thm2WitnessNSLang a b := by
      rw [← hM']
      exact allFinalOneLimited_singleton_mem_weakLanguage hN'.isAllFinal h1' haa
    rcases ha with ⟨i, j, k, hev, heq⟩ | ⟨i, j, k, hev, heq⟩
    · have hca := congrArg (List.count a) heq
      simp only [List.count_cons, List.count_nil, List.count_append, List.count_replicate,
        beq_self_eq_true, beq_iff_eq, hab.symm, ↓reduceIte] at hca
      rcases hev with ⟨t, ht⟩
      omega
    · have hca := congrArg (List.count a) heq
      simp only [List.count_cons, List.count_nil, List.count_append, List.count_replicate,
        beq_self_eq_true, beq_iff_eq, hab.symm, ↓reduceIte] at hca
      rcases hev with ⟨t, ht⟩
      omega

/-! ### Theorem 2 (`thm:3`, `main.tex:331-355`): $\mathcal{W}_{NS} \subsetneq \mathcal{W}_{N}$ and
$\mathcal{W}_{NS} \subsetneq \mathcal{W}_{FS}$ -/

/-- The symmetric arithmetic relation $r = 2n + m \land s = 2m + n$ from `thm:3`
(`main.tex:339`). -/
def thm3Rel (r s : ℕ) : Prop :=
  ∃ n m : ℕ, r = 2 * n + m ∧ s = 2 * m + n

/-- Witness language for $\mathcal{W}_{NS} \subsetneq \mathcal{W}_N$ (`main.tex:339`). -/
def thm3WitnessNLang (a b : T) : Language T :=
  twoBlockLang a b thm3Rel

/-- The sensing **N** automaton weakly accepting `thm3WitnessNLang a b` (`main.tex:341`). -/
def thm3WitnessNAutomaton (a b : T) : SensingWKAutomaton T Unit where
  init := ()
  accept := Set.univ
  delta _ u v := {q | q = () ∧ ((u = [a] ∧ v = [b, b]) ∨ (u = [a, a] ∧ v = [b]))}
  finite_support := by
    refine ((Set.finite_singleton ((), [a], [b, b])).union
      (Set.finite_singleton ((), [a, a], [b]))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Theorem 2, Part 1** (`thm:3`, `main.tex:331-348`):
$\mathcal{W}_{NS} \subsetneq \mathcal{W}_{N}$. -/
theorem theorem2_weak_NS_ssubset_N (T : Type u) [Nontrivial T] :
    weakWKLanguages T .statelessSimple ⊂ weakWKLanguages T .stateless := by
  classical
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hNS, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M,
        M.satisfies_stateless_iff.mpr (M.satisfies_statelessSimple_iff.mp hNS).1, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    let M := thm3WitnessNAutomaton a b
    have hN : M.IsStateless := SensingWKAutomaton.isStateless_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
    have hlang : M.language = powerRelLang a b thm3Rel := by
      ext w
      rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
      constructor
      · rintro ⟨qf, -, p, s, rfl, hcons⟩
        suffices ∀ {q₁ q₂ : Unit} {p s : List T}, M.Consumes q₁ p s q₂ →
            ∃ n m : ℕ, p = List.replicate (2 * n + m) a ∧ s = List.replicate (2 * m + n) b by
          obtain ⟨n, m, rfl, rfl⟩ := this hcons
          exact ⟨2 * n + m, 2 * m + n, ⟨n, m, rfl, rfl⟩, rfl⟩
        intro q₁ q₂ p s hcons
        induction hcons with
        | refl => exact ⟨0, 0, rfl, rfl⟩
        | @step _ _ _ x y p' s' hδ _ ih =>
          obtain ⟨n, m, rfl, rfl⟩ := ih
          rcases hδ.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨n, m + 1, ?_, ?_⟩
            · rw [show 2 * n + (m + 1) = (2 * n + m) + 1 by omega, List.replicate_succ]
              rfl
            · rw [show 2 * (m + 1) + n = (2 * m + n) + 2 by omega,
                List.replicate_succ', List.replicate_succ']
              simp [List.append_assoc]
          · refine ⟨n + 1, m, ?_, ?_⟩
            · rw [show 2 * (n + 1) + m = (2 * n + m) + 2 by omega,
                List.replicate_succ, List.replicate_succ]
              rfl
            · rw [show 2 * m + (n + 1) = (2 * m + n) + 1 by omega, List.replicate_succ']
      · rintro ⟨r, s, ⟨n, m, rfl, rfl⟩, rfl⟩
        refine ⟨(), Set.mem_univ _, List.replicate (2 * n + m) a, List.replicate (2 * m + n) b,
          rfl, ?_⟩
        have hstep1 : M.Consumes () (List.replicate (2 * n) a) (List.replicate n b) () := by
          induction n with
          | zero => exact .refl ()
          | succ n ih =>
            have hδ : () ∈ M.delta () [a, a] [b] := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
            have hc := SensingWKAutomaton.Consumes.step hδ ih
            rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ, List.replicate_succ,
              List.replicate_succ']
            exact hc
        have hstep2 : M.Consumes () (List.replicate m a) (List.replicate (2 * m) b) () := by
          induction m with
          | zero => exact .refl ()
          | succ m ih =>
            have hδ : () ∈ M.delta () [a] [b, b] := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            have hc := SensingWKAutomaton.Consumes.step hδ ih
            rw [List.replicate_succ, show 2 * (m + 1) = 2 * m + 2 by omega,
              List.replicate_succ', List.replicate_succ']
            simpa only [List.singleton_append, List.append_assoc] using hc
        have hcomb := hstep1.trans hstep2
        rw [← List.replicate_add, ← List.replicate_add] at hcomb
        exact hcomb
    have hwlang : M.weakLanguage = thm3WitnessNLang a b := by
      rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang, cyclicClosure_powerRelLang,
        thm3WitnessNLang]
    have hmemN : thm3WitnessNLang a b ∈ weakWKLanguages T .stateless :=
      hwlang ▸ mem_weakWKLanguages_of_finite M (M.satisfies_stateless_iff.mpr hN)
    obtain ⟨Q, _, M', hNS', hM'⟩ := mem_weakWKLanguages_iff.mp (hsub hmemN)
    have ⟨hN', hS'⟩ := M'.satisfies_statelessSimple_iff.mp hNS'
    have hdvd3 : ∀ w ∈ thm3WitnessNLang a b, 3 ∣ w.length := by
      rintro w (⟨i, j, k, ⟨n, m, h1, h2⟩, rfl⟩ | ⟨i, j, k, ⟨n, m, h1, h2⟩, rfl⟩)
      · refine ⟨n + m, ?_⟩
        simp only [List.length_append, List.length_replicate]
        omega
      · refine ⟨n + m, ?_⟩
        simp only [List.length_append, List.length_replicate]
        omega
    have habb : [a, b, b] ∈ M'.weakLanguage := by
      rw [hM']
      exact Or.inl ⟨1, 2, 0, ⟨0, 1, rfl, rfl⟩, rfl⟩
    rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, mem_cyclicClosure_iff] at habb
    obtain ⟨w', hw', hrot⟩ := habb
    have hw'_cases : w' = [a, b, b] ∨ w' = [b, b, a] ∨ w' = [b, a, b] := by
      obtain ⟨k, hk, hEq⟩ := List.isRotated_iff_mod.mp hrot.symm
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
      rcases hk' with rfl | rfl | rfl | rfl
      · exact Or.inl (by simpa using hEq.symm)
      · exact Or.inr (Or.inl (by simpa [List.rotate_cons_succ] using hEq.symm))
      · exact Or.inr (Or.inr (by simpa [List.rotate_cons_succ] using hEq.symm))
      · exact Or.inl (by simpa [List.rotate_cons_succ] using hEq.symm)
    have hw'_len : w'.length = 3 := by
      have := hrot.perm.length_eq
      simpa using this
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hw'
    obtain ⟨qf, -, p, s, hps, hcons⟩ := hw'
    obtain ⟨q₁, q₂, x, y, p', s', -, hδ, hxy_ne, -, rfl, rfl⟩ :=
      hcons.exists_first_nonempty_step (by rw [← hps]; intro hnil; simp [hnil] at hw'_len)
    have hq₁ : q₁ = M'.init := (SensingWKAutomaton.isStateless_iff.mp hN').1 q₁
    subst hq₁
    have hxy_in_L : x ++ y ∈ thm3WitnessNLang a b := by
      rw [← hM']
      exact M'.mem_weakLanguage_of_mem_language (hN'.isAllFinal.consumes_mem_language (.single hδ))
    have hxy_dvd : 3 ∣ (x ++ y).length := hdvd3 (x ++ y) hxy_in_L
    have hxy_le : (x ++ y).length ≤ 3 := by
      have h1 := congrArg List.length hps
      simp only [List.length_append] at h1 ⊢
      omega
    have hxy_pos : 0 < (x ++ y).length := List.length_pos_of_ne_nil hxy_ne
    have hxy_eq3 : (x ++ y).length = 3 := by
      rcases hxy_dvd with ⟨c, hc⟩
      omega
    have hp'_nil : p' = [] := List.eq_nil_of_length_eq_zero (by
      have h1 := congrArg List.length hps
      simp only [List.length_append] at h1 hxy_eq3
      omega)
    have hs'_nil : s' = [] := List.eq_nil_of_length_eq_zero (by
      have h1 := congrArg List.length hps
      simp only [List.length_append] at h1 hxy_eq3
      omega)
    subst hp'_nil; subst hs'_nil
    have hxy_w' : x ++ y = w' := by simpa using hps.symm
    have hrep3 : w' ++ w' ++ w' ∈ thm3WitnessNLang a b := by
      rw [← hM']
      rcases SensingWKAutomaton.isSimple_iff.mp hS' M'.init x y ⟨q₂, hδ⟩ with rfl | rfl
      · simp only [List.nil_append] at hxy_w'
        subst hxy_w'
        have hmem := M'.mem_weakLanguage_of_mem_language (hN'.replicate_right_mem_language hδ 3)
        simpa [List.replicate_succ, List.append_assoc] using hmem
      · simp only [List.append_nil] at hxy_w'
        subst hxy_w'
        have hmem := M'.mem_weakLanguage_of_mem_language (hN'.replicate_left_mem_language hδ 3)
        simpa [List.replicate_succ, List.append_assoc] using hmem
    have halt_le : altCount (w' ++ w' ++ w') ≤ 2 := by
      rcases hrep3 with ⟨i, j, k, -, heq⟩ | ⟨i, j, k, -, heq⟩
      · rw [heq]; exact altCount_three_blocks_le a b i j k
      · rw [heq]; exact altCount_three_blocks_le b a i j k
    rcases hw'_cases with rfl | rfl | rfl <;>
      simp [altCount, hab, hab.symm] at halt_le

/-- **Theorem 2, Part 2** (`thm:3`, `main.tex:350-355`):
$\mathcal{W}_{NS} \subsetneq \mathcal{W}_{FS}$. -/
theorem theorem2_weak_NS_ssubset_FS (T : Type u) [Nontrivial T] :
    weakWKLanguages T .statelessSimple ⊂ weakWKLanguages T .allFinalSimple := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hNS, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    have ⟨hN, hS⟩ := M.satisfies_statelessSimple_iff.mp hNS
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M, M.satisfies_allFinalSimple_iff.mpr ⟨hN.isAllFinal, hS⟩, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    obtain ⟨hF1, hlang⟩ := thm2WitnessF1Automaton_spec a b
    have ⟨hF, h1⟩ := (thm2WitnessF1Automaton a b).satisfies_allFinalOneLimited_iff.mp hF1
    have hmemFS : thm2WitnessF1Lang a b ∈ weakWKLanguages T .allFinalSimple :=
      hlang ▸ mem_weakWKLanguages_of_finite (thm2WitnessF1Automaton a b)
        ((thm2WitnessF1Automaton a b).satisfies_allFinalSimple_iff.mpr ⟨hF, h1.isSimple⟩)
    obtain ⟨Q, _, M, hNS, hM⟩ := mem_weakWKLanguages_iff.mp (hsub hmemFS)
    have hN : M.IsStateless := (M.satisfies_statelessSimple_iff.mp hNS).1
    exact thm2WitnessF1Lang_not_mem_weak_stateless hab
      (mem_weakWKLanguages_iff.mpr ⟨Q, inferInstance, M, M.satisfies_stateless_iff.mpr hN, hM⟩)

/-! ### Theorem 3 (`thm:4`, `main.tex:358-369`): $\mathcal{W}_{F1} \subsetneq \mathcal{W}_{FS}$ -/

/-- The unary even-length language $(aa)^*$ (`main.tex:364, 519`). -/
def evenUnaryLang (a : T) : Language T :=
  {w | ∃ n : ℕ, w = List.replicate (2 * n) a}

/-- Membership in `evenUnaryLang a`. -/
theorem mem_evenUnaryLang_iff {a : T} {w : List T} :
    w ∈ evenUnaryLang a ↔ ∃ n : ℕ, w = List.replicate (2 * n) a := by
  rfl

/-- The 1-state **NS** automaton accepting `evenUnaryLang a` (`main.tex:365, 516`). -/
def evenUnaryAutomaton (a : T) : SensingWKAutomaton T Unit where
  init := ()
  accept := Set.univ
  delta _ u v := {q | q = () ∧ u = [a, a] ∧ v = []}
  finite_support := by
    refine (Set.finite_singleton ((), [a, a], [])).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', -, rfl, rfl⟩
    exact Set.mem_singleton_iff.mpr rfl

/-- `evenUnaryAutomaton a` is **NS** and accepts `evenUnaryLang a` in ordinary, weak, and strong
modes. -/
theorem evenUnaryAutomaton_spec (a : T) :
    (evenUnaryAutomaton a).Satisfies .statelessSimple ∧
      (evenUnaryAutomaton a).language = evenUnaryLang a ∧
      (evenUnaryAutomaton a).weakLanguage = evenUnaryLang a ∧
      (evenUnaryAutomaton a).strongLanguage = evenUnaryLang a := by
  have hNS : (evenUnaryAutomaton a).Satisfies .statelessSimple := by
    rw [SensingWKAutomaton.satisfies_statelessSimple_iff,
      SensingWKAutomaton.isStateless_iff, SensingWKAutomaton.isSimple_iff]
    refine ⟨⟨fun _ ↦ rfl, rfl⟩, ?_⟩
    rintro _ u v ⟨_, -, -, rfl⟩
    exact Or.inr rfl
  have hlang : (evenUnaryAutomaton a).language = evenUnaryLang a := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      suffices ∀ {q₁ q₂ : Unit} {p s : List T}, (evenUnaryAutomaton a).Consumes q₁ p s q₂ →
          ∃ n : ℕ, p = List.replicate (2 * n) a ∧ s = [] by
        obtain ⟨n, rfl, rfl⟩ := this hcons
        exact ⟨n, by simp⟩
      intro q₁ q₂ p s hcons
      induction hcons with
      | refl => exact ⟨0, rfl, rfl⟩
      | @step _ _ _ x y p' s' hδ _ ih =>
        obtain ⟨n, rfl, rfl⟩ := ih
        rcases hδ with ⟨-, rfl, rfl⟩
        exact ⟨n + 1, by rw [show 2 * (n + 1) = 2 * n + 2 by omega]; simp [List.replicate_succ],
          rfl⟩
    · rintro ⟨n, rfl⟩
      refine ⟨(), Set.mem_univ _, List.replicate (2 * n) a, [], by simp, ?_⟩
      induction n with
      | zero => exact .refl ()
      | succ n ih =>
        have hδ : () ∈ (evenUnaryAutomaton a).delta () [a, a] [] := ⟨rfl, rfl, rfl⟩
        have hstep := SensingWKAutomaton.Consumes.step hδ ih
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ, List.replicate_succ]
        simpa only [List.cons_append, List.nil_append, List.append_nil] using hstep
  have hneck : IsNecklaceLanguage (evenUnaryLang a) := by
    rw [isNecklaceLanguage_iff]
    rintro w w' ⟨n, rfl⟩ hrot
    obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
    exact ⟨n, List.rotate_replicate a (2 * n) k⟩
  refine ⟨hNS, hlang, ?_, ?_⟩
  · rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang]
    exact isNecklaceLanguage_iff_cyclicClosure_eq.mp hneck
  · rw [SensingWKAutomaton.strongLanguage_eq_cyclicInterior, hlang]
    exact isNecklaceLanguage_iff_cyclicInterior_eq.mp hneck

/-- **Theorem 3** (`thm:4`, `main.tex:358-369`):
$\mathcal{W}_{F1} \subsetneq \mathcal{W}_{FS}$. -/
theorem theorem3_weak_F1_ssubset_FS (T : Type u) [Nonempty T] :
    weakWKLanguages T .allFinalOneLimited ⊂ weakWKLanguages T .allFinalSimple := by
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hF1, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    have ⟨hF, h1⟩ := M.satisfies_allFinalOneLimited_iff.mp hF1
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M, M.satisfies_allFinalSimple_iff.mpr ⟨hF, h1.isSimple⟩, rfl⟩
  · intro hsub
    obtain ⟨a⟩ := ‹Nonempty T›
    obtain ⟨hNS, -, hwlang, -⟩ := evenUnaryAutomaton_spec a
    have ⟨hN, hS⟩ := (evenUnaryAutomaton a).satisfies_statelessSimple_iff.mp hNS
    have hmemFS : evenUnaryLang a ∈ weakWKLanguages T .allFinalSimple :=
      hwlang ▸ mem_weakWKLanguages_of_finite (evenUnaryAutomaton a)
        ((evenUnaryAutomaton a).satisfies_allFinalSimple_iff.mpr ⟨hN.isAllFinal, hS⟩)
    obtain ⟨Q, _, M', hF1, hM'⟩ := mem_weakWKLanguages_iff.mp (hsub hmemFS)
    have ⟨hF', h1'⟩ := M'.satisfies_allFinalOneLimited_iff.mp hF1
    have haa : [a, a] ∈ M'.weakLanguage := by
      rw [hM']
      exact ⟨1, rfl⟩
    have ha : [a] ∈ evenUnaryLang a := by
      rw [← hM']
      exact allFinalOneLimited_singleton_mem_weakLanguage hF' h1' haa
    rcases ha with ⟨n, hn⟩
    have hlen := congrArg List.length hn
    simp only [List.length_cons, List.length_nil, List.length_replicate] at hlen
    omega

/-! ### Theorem 4 (`main.tex:373-385`): $\mathcal{W}_N \subsetneq \mathcal{W}_F$ -/

/-- The regular necklace language $a^* \cup a^* b a^*$ (`main.tex:379`). -/
def atMostOneLang (a b : T) : Language T :=
  {w | (∃ n : ℕ, w = List.replicate n a) ∨
       (∃ i j : ℕ, w = List.replicate i a ++ [b] ++ List.replicate j a)}

/-- The 2-state **F1** automaton accepting `atMostOneLang a b` (`main.tex:380`). -/
def atMostOneAutomaton (a b : T) : SensingWKAutomaton T Bool where
  init := false
  accept := Set.univ
  delta q u v :=
    {q' | (q = false ∧ q' = false ∧ u = [a] ∧ v = []) ∨
          (q = false ∧ q' = true ∧ u = [b] ∧ v = []) ∨
          (q = true ∧ q' = true ∧ u = [a] ∧ v = [])}
  finite_support := by
    refine (((Set.finite_singleton (false, [a], [])).union
      (Set.finite_singleton (false, [b], []))).union
      (Set.finite_singleton (true, [a], []))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- **Theorem 4** (`main.tex:373-385`):
$\mathcal{W}_N \subsetneq \mathcal{W}_F$. -/
theorem theorem4_weak_N_ssubset_F (T : Type u) [Nontrivial T] :
    weakWKLanguages T .stateless ⊂ weakWKLanguages T .allFinal := by
  classical
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hN, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M,
        M.satisfies_allFinal_iff.mpr (M.satisfies_stateless_iff.mp hN).isAllFinal, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    let M := atMostOneAutomaton a b
    have hF : M.IsAllFinal := SensingWKAutomaton.isAllFinal_iff.mpr rfl
    have hlang : M.language = atMostOneLang a b := by
      ext w
      rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
      constructor
      · rintro ⟨qf, -, p, s, rfl, hcons⟩
        suffices ∀ {q₁ q₂ : Bool} {p s : List T}, M.Consumes q₁ p s q₂ →
            s = [] ∧
            (q₁ = true → ∃ n : ℕ, p = List.replicate n a) ∧
            (q₁ = false → p ∈ atMostOneLang a b) by
          obtain ⟨rfl, -, h0⟩ := this hcons
          simpa using h0 rfl
        intro q₁ q₂ p s hcons
        induction hcons with
        | refl q =>
          exact ⟨rfl, fun _ ↦ ⟨0, rfl⟩, fun _ ↦ Or.inl ⟨0, rfl⟩⟩
        | @step qa qb qc x y p' s' hδ _ ih =>
          obtain ⟨rfl, h1, h0⟩ := ih
          rcases hδ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · refine ⟨rfl, fun h ↦ by simp at h, fun _ ↦ ?_⟩
            rcases h0 rfl with ⟨n, rfl⟩ | ⟨i, j, rfl⟩
            · exact Or.inl ⟨n + 1, by simp [List.replicate_succ]⟩
            · exact Or.inr ⟨i + 1, j, by simp [List.replicate_succ]⟩
          · refine ⟨rfl, fun h ↦ by simp at h, fun _ ↦ ?_⟩
            obtain ⟨j, rfl⟩ := h1 rfl
            exact Or.inr ⟨0, j, by simp⟩
          · refine ⟨rfl, fun _ ↦ ?_, fun h ↦ by simp at h⟩
            obtain ⟨n, rfl⟩ := h1 rfl
            exact ⟨n + 1, by simp [List.replicate_succ]⟩
      · rintro (⟨n, rfl⟩ | ⟨i, j, rfl⟩)
        · refine ⟨false, Set.mem_univ _, List.replicate n a, [], by simp, ?_⟩
          have hcons : M.Consumes false (List.replicate n a) [] false := by
            induction n with
            | zero => exact .refl false
            | succ n ih =>
              have hδ : false ∈ M.delta false [a] [] := Or.inl ⟨rfl, rfl, rfl, rfl⟩
              rw [List.replicate_succ]
              simpa only [List.singleton_append, List.append_nil] using
                SensingWKAutomaton.Consumes.step hδ ih
          exact hcons
        · refine ⟨true, Set.mem_univ _, List.replicate i a ++ [b] ++ List.replicate j a, [],
            by simp, ?_⟩
          have hL : M.Consumes false (List.replicate i a) [] false := by
            induction i with
            | zero => exact .refl false
            | succ i ih =>
              have hδ : false ∈ M.delta false [a] [] := Or.inl ⟨rfl, rfl, rfl, rfl⟩
              rw [List.replicate_succ]
              simpa only [List.singleton_append, List.append_nil] using
                SensingWKAutomaton.Consumes.step hδ ih
          have hMid : M.Consumes false [b] [] true :=
            .single (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
          have hR : M.Consumes true (List.replicate j a) [] true := by
            induction j with
            | zero => exact .refl true
            | succ j ih =>
              have hδ : true ∈ M.delta true [a] [] := Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
              rw [List.replicate_succ]
              simpa only [List.singleton_append, List.append_nil] using
                SensingWKAutomaton.Consumes.step hδ ih
          change M.Consumes false _ _ _
          simpa only [List.append_nil] using (hL.trans hMid).trans hR
    have hneck : IsNecklaceLanguage (atMostOneLang a b) := by
      rw [isNecklaceLanguage_iff]
      intro w w' hw hrot
      have hcnt_b : w'.count b = w.count b := (hrot.perm.count_eq b).symm
      have hall : ∀ c ∈ w', c = a ∨ c = b := by
        intro c hc
        have hcw : c ∈ w := hrot.mem_iff.mpr hc
        rcases hw with ⟨n, rfl⟩ | ⟨i, j, rfl⟩
        · exact Or.inl (List.eq_of_mem_replicate hcw)
        · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hcw
          rcases hcw with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
      rcases hw with ⟨n, rfl⟩ | ⟨i, j, rfl⟩
      · obtain ⟨k, -, rfl⟩ := List.isRotated_iff_mod.mp hrot
        exact Or.inl ⟨n, List.rotate_replicate a n k⟩
      · have hcb : w'.count b = 1 := by
          rw [hcnt_b]
          simp [List.count_append, List.count_replicate, hab]
        have hb_mem : b ∈ w' := List.count_pos_iff.mp (by omega)
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb_mem
        have hl₁_cb : l₁.count b = 0 := by
          simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hcb
          omega
        have hl₂_cb : l₂.count b = 0 := by
          simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at hcb
          omega
        have hl₁_eq : l₁ = List.replicate l₁.length a := List.eq_replicate_iff.mpr ⟨rfl, by
          intro c hc
          rcases hall c (by simp [hc]) with rfl | rfl
          · rfl
          · exact absurd hc (List.count_eq_zero.mp hl₁_cb)⟩
        have hl₂_eq : l₂ = List.replicate l₂.length a := List.eq_replicate_iff.mpr ⟨rfl, by
          intro c hc
          rcases hall c (by simp [hc]) with rfl | rfl
          · rfl
          · exact absurd hc (List.count_eq_zero.mp hl₂_cb)⟩
        exact Or.inr ⟨l₁.length, l₂.length, by rw [← hl₁_eq, ← hl₂_eq]; simp⟩
    have hwlang : M.weakLanguage = atMostOneLang a b := by
      rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang]
      exact isNecklaceLanguage_iff_cyclicClosure_eq.mp hneck
    have hmemF : atMostOneLang a b ∈ weakWKLanguages T .allFinal :=
      hwlang ▸ mem_weakWKLanguages_of_finite M (M.satisfies_allFinal_iff.mpr hF)
    obtain ⟨Q, _, M', hN', hM'⟩ := mem_weakWKLanguages_iff.mp (hsub hmemF)
    have hb : [b] ∈ M'.weakLanguage := by
      rw [hM']
      exact Or.inr ⟨0, 0, rfl⟩
    have hbb : [b, b] ∈ atMostOneLang a b := by
      rw [← hM']
      exact stateless_double_mem_weakLanguage (M'.satisfies_stateless_iff.mp hN') hb
    rcases hbb with ⟨n, hn⟩ | ⟨i, j, hij⟩
    · have hcb := congrArg (List.count b) hn
      simp [List.count_replicate, hab] at hcb
    · have hcb := congrArg (List.count b) hij
      simp [List.count_append, List.count_replicate, hab] at hcb

end Papers.arxiv_2409_06976

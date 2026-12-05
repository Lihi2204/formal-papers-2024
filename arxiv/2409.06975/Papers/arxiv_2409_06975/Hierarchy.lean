module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06975.Separations

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The `L_∨ ∉ L(nr-DFAwtl)` Separation and Full Automaton Hierarchy

This module proves `L_∨ ∉ L(nr-DFAwtl)` and assembles the full inclusion and incomparability
hierarchy of finite automata with translucent letters (Theorem `ThmnrNFA`, Corollaries `CorLvee`,
`CorRDFAinnrDFA`, `CorRDFAvsROWJFA`) from František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

## Main results

* `not_isNRDFAwtlLang_langLvee`, `not_isRDFAwtlLang_langLvee`, `not_isDFAwtlLang_langLvee`,
  `not_isROWJFALang_langLvee`.
* `thm_nrNFA_hierarchy` (Theorem `ThmnrNFA` parts (a)–(e)) and `thm_nrNFA_incomparabilities`
  (`main.tex:603-615`).
* `cor_lvee_not_subset_rdFAwtl` (Corollary `CorLvee`) and `isRDFAwtlLang_ssubset_isNFAwtlLang`.
* `cor_rdFA_ssubset_nrDFA` (Corollary `CorRDFAinnrDFA`).
* `cor_rdFA_incomparable_rowjfa` (Corollary `CorRDFAvsROWJFA`).
-/

public section

namespace Papers.arxiv_2409_06975

/-! ### `L_∨ ∉ L(nr-DFAwtl)` via single-sweep trichotomy and factorial period merging -/

section LveeLowerBound

variable {Q : Type*}

/-- Deterministic `a`-reading chain for an `nr-DFAwtl` on `Alpha2`, starting with empty left buffer
`[]`. -/
private inductive NRARun (A : NRNFAwtl Alpha2 Q) : ℕ → Q → Q → Prop where
  | refl (q : Q) : NRARun A 0 q q
  | step {k : ℕ} {q q₁ q' : Q} (ha : Alpha2.a ∉ A.tau q) (hq₁ : q₁ ∈ A.step q .a)
      (rest : NRARun A k q₁ q') : NRARun A (k + 1) q q'

private theorem NRARun.toSteps {A : NRNFAwtl Alpha2 Q} {k : ℕ} {q q' : Q}
    (h : NRARun A k q q') (u : List Alpha2) :
    A.Steps (.running [] q (List.replicate k .a ++ u)) (.running [] q' u) := by
  induction h with
  | refl => exact .refl
  | @step k₀ q₀ q₁ _ ha hq₁ _ ih =>
    have hs : A.Step (.running [] q₀ (List.replicate (k₀ + 1) .a ++ u))
        (.running [] q₁ (List.replicate k₀ .a ++ u)) := by
      simpa [List.replicate_succ] using
        NRNFAwtl.Step.read (A := A) (x := []) (q := q₀) (q' := q₁) (u := []) (a := .a)
          (v := List.replicate k₀ .a ++ u) rfl (fun _ h => nomatch h) ha hq₁
    exact Relation.ReflTransGen.head hs ih

private theorem NRARun.trans {A : NRNFAwtl Alpha2 Q} {k₁ k₂ : ℕ} {q q₁ q₂ : Q}
    (h1 : NRARun A k₁ q q₁) (h2 : NRARun A k₂ q₁ q₂) : NRARun A (k₁ + k₂) q q₂ := by
  induction h1 with
  | refl => simpa using h2
  | step ha hq₁ _ ih => simpa [Nat.add_assoc, Nat.add_comm 1] using NRARun.step ha hq₁ (ih h2)

private theorem NRARun.iterate {A : NRNFAwtl Alpha2 Q} {d : ℕ} {q : Q}
    (h : NRARun A d q q) (r : ℕ) : NRARun A (r * d) q q := by
  induction r with
  | zero => simpa using NRARun.refl q
  | succ r ih =>
    have heq : (r + 1) * d = d + r * d := by rw [Nat.succ_mul, Nat.add_comm]
    rw [heq]
    exact h.trans ih

/-- Deterministic `b`-reading chain for an `nr-DFAwtl` on `Alpha2` with fixed left buffer `lhs`. -/
private inductive NRBRun (A : NRNFAwtl Alpha2 Q) : ℕ → Q → Q → Prop where
  | refl (q : Q) : NRBRun A 0 q q
  | step {k : ℕ} {q q₁ q' : Q} (hb : Alpha2.b ∉ A.tau q) (hq₁ : q₁ ∈ A.step q .b)
      (rest : NRBRun A k q₁ q') : NRBRun A (k + 1) q q'

private theorem NRBRun.toSteps {A : NRNFAwtl Alpha2 Q} {k : ℕ} {q q' : Q}
    (h : NRBRun A k q q') (lhs u : List Alpha2) :
    A.Steps (.running lhs q (List.replicate k .b ++ u)) (.running lhs q' u) := by
  induction h with
  | refl => exact .refl
  | @step k₀ q₀ q₁ _ hb hq₁ _ ih =>
    have hs : A.Step (.running lhs q₀ (List.replicate (k₀ + 1) .b ++ u))
        (.running lhs q₁ (List.replicate k₀ .b ++ u)) := by
      simpa [List.replicate_succ] using
        NRNFAwtl.Step.read (A := A) (x := lhs) (q := q₀) (q' := q₁) (u := []) (a := .b)
          (v := List.replicate k₀ .b ++ u) rfl (fun _ h => nomatch h) hb hq₁
    exact Relation.ReflTransGen.head hs ih

private theorem NRBRun.trans {A : NRNFAwtl Alpha2 Q} {k₁ k₂ : ℕ} {q q₁ q₂ : Q}
    (h1 : NRBRun A k₁ q q₁) (h2 : NRBRun A k₂ q₁ q₂) : NRBRun A (k₁ + k₂) q q₂ := by
  induction h1 with
  | refl => simpa using h2
  | step hb hq₁ _ ih => simpa [Nat.add_assoc, Nat.add_comm 1] using NRBRun.step hb hq₁ (ih h2)

private theorem NRBRun.iterate {A : NRNFAwtl Alpha2 Q} {d : ℕ} {q : Q}
    (h : NRBRun A d q q) (r : ℕ) : NRBRun A (r * d) q q := by
  induction r with
  | zero => simpa using NRBRun.refl q
  | succ r ih =>
    have heq : (r + 1) * d = d + r * d := by rw [Nat.succ_mul, Nat.add_comm]
    rw [heq]
    exact h.trans ih

/-- Bounded `a`-prefix analysis from `q`: in at most `n` steps we either reject on `a`, reach a
state `p` with `a ∈ τ(p)` in `k ≤ n` steps, or find an `NRARun` of length `n`. -/
private theorem explore_a_chain (A : NRNFAwtl Alpha2 Q) (q : Q) (n : ℕ) :
    (∃ k p, k < n ∧ NRARun A k q p ∧ Alpha2.a ∉ A.tau p ∧ A.step p .a = ∅) ∨
    (∃ k p, k ≤ n ∧ NRARun A k q p ∧ Alpha2.a ∈ A.tau p) ∨
    (∃ st : Fin (n + 1) → Q, st ⟨0, Nat.zero_lt_succ _⟩ = q ∧
      ∀ i₁ i₂ : Fin (n + 1), i₁.1 ≤ i₂.1 → NRARun A (i₂.1 - i₁.1) (st i₁) (st i₂)) := by
  induction n generalizing q with
  | zero =>
    by_cases ha : Alpha2.a ∈ A.tau q
    · exact Or.inr (Or.inl ⟨0, q, le_refl 0, .refl q, ha⟩)
    · right; right
      refine ⟨fun _ => q, rfl, fun i₁ i₂ _ => ?_⟩
      have h0 : i₂.1 - i₁.1 = 0 := by omega
      rw [h0]; exact .refl q
  | succ n ih =>
    by_cases ha : Alpha2.a ∈ A.tau q
    · exact Or.inr (Or.inl ⟨0, q, Nat.zero_le _, .refl q, ha⟩)
    · rcases Set.eq_empty_or_nonempty (A.step q .a) with hemp | ⟨q₁, hq₁⟩
      · exact Or.inl ⟨0, q, Nat.succ_pos _, .refl q, ha, hemp⟩
      · rcases ih q₁ with
          ⟨k, p, hkn, hrun, hna, hemp⟩ | ⟨k, p, hkn, hrun, hpa⟩ | ⟨st, hst0, hseg⟩
        · exact Or.inl ⟨k + 1, p, by omega, .step ha hq₁ hrun, hna, hemp⟩
        · exact Or.inr (Or.inl ⟨k + 1, p, by omega, .step ha hq₁ hrun, hpa⟩)
        · right; right
          let st' : Fin (n + 2) → Q := fun i =>
            if hz : i.1 = 0 then q else st ⟨i.1 - 1, by omega⟩
          refine ⟨st', by simp [st'], fun i₁ i₂ hle => ?_⟩
          by_cases hz1 : i₁.1 = 0
          · by_cases hz2 : i₂.1 = 0
            · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]; exact .refl q
            · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]
              have hs := hseg ⟨0, Nat.zero_lt_succ _⟩ ⟨i₂.1 - 1, by omega⟩ (Nat.zero_le _)
              simp only [hst0, Nat.sub_zero] at hs
              have hstep := NRARun.step ha hq₁ hs
              have heq : (i₂.1 - 1) + 1 = i₂.1 := by omega
              exact Eq.mp (congrArg (fun k => NRARun A k q _) heq) hstep
          · have hz2 : i₂.1 ≠ 0 := by omega
            simp only [st', hz1, hz2, ↓reduceDIte]
            have hs := hseg ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega)
            have heq : (i₂.1 - 1) - (i₁.1 - 1) = i₂.1 - i₁.1 := by omega
            rwa [heq] at hs

/-- Bounded `b`-chain analysis from `q`: in at most `n` steps we either reject on `b`, reach a
state `r` with `b ∈ τ(r)` in `l ≤ n` steps, or find an `NRBRun` of length `n`. -/
private theorem explore_b_chain (A : NRNFAwtl Alpha2 Q) (q : Q) (n : ℕ) :
    (∃ l r, l < n ∧ NRBRun A l q r ∧ Alpha2.b ∉ A.tau r ∧ A.step r .b = ∅) ∨
    (∃ l r, l ≤ n ∧ NRBRun A l q r ∧ Alpha2.b ∈ A.tau r) ∨
    (∃ st : Fin (n + 1) → Q, st ⟨0, Nat.zero_lt_succ _⟩ = q ∧
      ∀ i₁ i₂ : Fin (n + 1), i₁.1 ≤ i₂.1 → NRBRun A (i₂.1 - i₁.1) (st i₁) (st i₂)) := by
  induction n generalizing q with
  | zero =>
    by_cases hb : Alpha2.b ∈ A.tau q
    · exact Or.inr (Or.inl ⟨0, q, le_refl 0, .refl q, hb⟩)
    · right; right
      refine ⟨fun _ => q, rfl, fun i₁ i₂ _ => ?_⟩
      have h0 : i₂.1 - i₁.1 = 0 := by omega
      rw [h0]; exact .refl q
  | succ n ih =>
    by_cases hb : Alpha2.b ∈ A.tau q
    · exact Or.inr (Or.inl ⟨0, q, Nat.zero_le _, .refl q, hb⟩)
    · rcases Set.eq_empty_or_nonempty (A.step q .b) with hemp | ⟨q₁, hq₁⟩
      · exact Or.inl ⟨0, q, Nat.succ_pos _, .refl q, hb, hemp⟩
      · rcases ih q₁ with
          ⟨l, r, hln, hrun, hnb, hemp⟩ | ⟨l, r, hln, hrun, hrb⟩ | ⟨st, hst0, hseg⟩
        · exact Or.inl ⟨l + 1, r, by omega, .step hb hq₁ hrun, hnb, hemp⟩
        · exact Or.inr (Or.inl ⟨l + 1, r, by omega, .step hb hq₁ hrun, hrb⟩)
        · right; right
          let st' : Fin (n + 2) → Q := fun i =>
            if hz : i.1 = 0 then q else st ⟨i.1 - 1, by omega⟩
          refine ⟨st', by simp [st'], fun i₁ i₂ hle => ?_⟩
          by_cases hz1 : i₁.1 = 0
          · by_cases hz2 : i₂.1 = 0
            · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]; exact .refl q
            · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]
              have hs := hseg ⟨0, Nat.zero_lt_succ _⟩ ⟨i₂.1 - 1, by omega⟩ (Nat.zero_le _)
              simp only [hst0, Nat.sub_zero] at hs
              have hstep := NRBRun.step hb hq₁ hs
              have heq : (i₂.1 - 1) + 1 = i₂.1 := by omega
              exact Eq.mp (congrArg (fun k => NRBRun A k q _) heq) hstep
          · have hz2 : i₂.1 ≠ 0 := by omega
            simp only [st', hz1, hz2, ↓reduceDIte]
            have hs := hseg ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega)
            have heq : (i₂.1 - 1) - (i₁.1 - 1) = i₂.1 - i₁.1 := by omega
            rwa [heq] at hs

/-- Classification of one complete sweep of a deterministic `nr-DFAwtl` from `([], q, a^x ++ b^y)`
uniformly for all `x, y ≥ |Q| + 1`. -/
private inductive SweepOutcome [Fintype Q] (A : NRNFAwtl Alpha2 Q) (q : Q) : Prop where
  | reject (h : ∀ x y, Fintype.card Q + 1 ≤ x → Fintype.card Q + 1 ≤ y →
      ¬ A.Steps (.running [] q (List.replicate x .a ++ List.replicate y .b)) .accept)
  | accept (h : ∀ x y, Fintype.card Q + 1 ≤ x → Fintype.card Q + 1 ≤ y →
      A.Steps (.running [] q (List.replicate x .a ++ List.replicate y .b)) .accept)
  | mergeA (h : ∀ x y, Fintype.card Q + 1 ≤ x → Fintype.card Q + 1 ≤ y →
      (A.Steps (.running [] q (List.replicate x .a ++ List.replicate y .b)) .accept ↔
       A.Steps (.running [] q
         (List.replicate (x + Nat.factorial (Fintype.card Q)) .a ++ List.replicate y .b)) .accept))
  | mergeB (h : ∀ x y, Fintype.card Q + 1 ≤ x → Fintype.card Q + 1 ≤ y →
      (A.Steps (.running [] q (List.replicate x .a ++ List.replicate y .b)) .accept ↔
       A.Steps (.running [] q
         (List.replicate x .a ++ List.replicate (y + Nat.factorial (Fintype.card Q)) .b)) .accept))
  | next (q' : Q) (dx dy : ℕ) (hdx : dx ≤ Fintype.card Q) (hdy : dy ≤ Fintype.card Q + 1)
      (h : ∀ x y, Fintype.card Q + 1 ≤ x → Fintype.card Q + 1 ≤ y →
        Relation.TransGen A.Step
          (.running [] q (List.replicate x .a ++ List.replicate y .b))
          (.running [] q' (List.replicate (x - dx) .a ++ List.replicate (y - dy) .b)))

private theorem nrdfa_sweep_classify [Fintype Q] {A : NRNFAwtl Alpha2 Q}
    (hdet : A.IsDeterministic) (q : Q) : SweepOutcome A q := by
  let m := Fintype.card Q
  let P := Nat.factorial m
  rcases explore_a_chain A q m with
    ⟨k, p, hkm, hrun, hna, hemp⟩ | ⟨k, p, hkm, hrun, hpa⟩ | ⟨st, hst0, hseg⟩
  · -- Rejects while reading `a`
    refine .reject fun x y hx hy => ?_
    have hsplit : List.replicate x Alpha2.a ++ List.replicate y .b =
        List.replicate k .a ++ (Alpha2.a :: (List.replicate (x - k -
          1) .a ++ List.replicate y .b)) := by
      have heq : x = k + (x - k - 1 + 1) := by omega
      conv_lhs => rw [heq, List.replicate_add]
      rw [List.append_assoc, List.replicate_succ, List.cons_append]
    have h1 := hrun.toSteps (Alpha2.a :: (List.replicate (x - k - 1) .a ++ List.replicate y .b))
    rw [← hsplit] at h1
    have h2 : A.Step (.running [] p (Alpha2.a :: (List.replicate (x - k -
      1) .a ++ List.replicate y .b)))
        .reject :=
      .rejectLetter (u := []) rfl (fun _ h => nomatch h) hna hemp
    intro hacc
    exact A.not_steps_reject_accept
      ((A.steps_accept_iff_of_steps hdet (h1.tail h2)).mp hacc)
  · -- Reaches `p` with `a ∈ τ(p)` in `k ≤ m` steps
    by_cases hpb : Alpha2.b ∈ A.tau p
    · -- Both `a` and `b` are translucent in `p`, so `endStep p` fires immediately
      have hall : ∀ (u : List Alpha2), ∀ c ∈ u, c ∈ A.tau p := by
        intro u c _; cases c <;> assumption
      cases hend : A.endStep p with
      | accept =>
        refine .accept fun x y hx hy => ?_
        have hsplit : List.replicate x Alpha2.a =
          List.replicate k .a ++ List.replicate (x - k) .a := by
          rw [← List.replicate_add]; congr 1; omega
        have h1 := hrun.toSteps (List.replicate (x - k) .a ++ List.replicate y .b)
        rw [← List.append_assoc, ← hsplit] at h1
        exact h1.tail (.accept (hall _) hend)
      | states S =>
        rcases Set.eq_empty_or_nonempty S with rfl | ⟨q', hq'⟩
        · refine .reject fun x y hx hy => ?_
          have hsplit : List.replicate x Alpha2.a =
              List.replicate k .a ++ List.replicate (x - k) .a := by
            rw [← List.replicate_add]; congr 1; omega
          have h1 := hrun.toSteps (List.replicate (x - k) .a ++ List.replicate y .b)
          rw [← List.append_assoc, ← hsplit] at h1
          intro hacc
          exact A.not_steps_reject_accept
            ((A.steps_accept_iff_of_steps hdet (h1.tail (.rejectEnd (hall _) hend))).mp hacc)
        · refine .next q' k 0 hkm (Nat.zero_le _) fun x y hx hy => ?_
          have hsplit : List.replicate x Alpha2.a =
              List.replicate k .a ++ List.replicate (x - k) .a := by
            rw [← List.replicate_add]; congr 1; omega
          have h1 := hrun.toSteps (List.replicate (x - k) .a ++ List.replicate y .b)
          rw [← List.append_assoc, ← hsplit] at h1
          have h2 : A.Step (.running [] p (List.replicate (x - k) .a ++ List.replicate y .b))
              (.running [] q' (List.replicate (x - k) .a ++ List.replicate y .b)) := by
            simpa using NRNFAwtl.Step.repeatEnd (A := A) (x := []) (q := p) (q' := q')
              (w := List.replicate (x - k) .a ++ List.replicate y .b) (hall _) hend hq'
          simpa using Relation.TransGen.tail' h1 h2
    · -- `a ∈ τ(p)` and `b ∉ τ(p)`: skips `a^{x - k}` to left buffer and reads first `b`
      rcases Set.eq_empty_or_nonempty (A.step p .b) with hemp | ⟨r₀, hr₀⟩
      · refine .reject fun x y hx hy => ?_
        have hsplit : List.replicate x Alpha2.a =
            List.replicate k .a ++ List.replicate (x - k) .a := by
          rw [← List.replicate_add]; congr 1; omega
        have h1 := hrun.toSteps (List.replicate (x - k) .a ++ List.replicate y .b)
        rw [← List.append_assoc, ← hsplit] at h1
        have h2 : A.Step (.running [] p (List.replicate (x - k) .a ++ List.replicate y .b))
            .reject := by
          have hw : List.replicate (x - k) Alpha2.a ++ List.replicate y .b =
              List.replicate (x - k) .a ++ .b :: List.replicate (y - 1) .b := by
            obtain ⟨y', hy'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
            rw [hy', Nat.succ_sub_one, List.replicate_succ]
          exact .rejectLetter hw (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact hpa)
            hpb hemp
        intro hacc
        exact A.not_steps_reject_accept
          ((A.steps_accept_iff_of_steps hdet (h1.tail h2)).mp hacc)
      · -- First `b` moves to `(a^{x-k}, r₀, b^{y-1})`; now explore `b`-chain of length `m`
        have hto_r0 : ∀ x y, m + 1 ≤ x → m + 1 ≤ y →
            Relation.TransGen A.Step
              (.running [] q (List.replicate x .a ++ List.replicate y .b))
              (.running (List.replicate (x - k) .a) r₀ (List.replicate (y - 1) .b)) := by
          intro x y hx hy
          have hsplit : List.replicate x Alpha2.a =
              List.replicate k .a ++ List.replicate (x - k) .a := by
            rw [← List.replicate_add]; congr 1; omega
          have h1 := hrun.toSteps (List.replicate (x - k) .a ++ List.replicate y .b)
          rw [← List.append_assoc, ← hsplit] at h1
          have hw : List.replicate (x - k) Alpha2.a ++ List.replicate y .b =
              List.replicate (x - k) .a ++ .b :: List.replicate (y - 1) .b := by
            obtain ⟨y', hy'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
            rw [hy', Nat.succ_sub_one, List.replicate_succ]
          have h2 : A.Step (.running [] p (List.replicate (x - k) .a ++ List.replicate y .b))
              (.running (List.replicate (x - k) .a) r₀ (List.replicate (y - 1) .b)) := by
            simpa using NRNFAwtl.Step.read (A := A) (x := []) (q := p) (q' := r₀)
              (u := List.replicate (x - k) .a) (a := .b) (v := List.replicate (y - 1) .b)
              hw (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact hpa) hpb hr₀
          exact Relation.TransGen.tail' h1 h2
        rcases explore_b_chain A r₀ m with
          ⟨l, r, hlm, hbrun, hnb, hempb⟩ | ⟨l, r, hlm, hbrun, hrb⟩ | ⟨stb, hstb0, hsegb⟩
        · -- Rejects on `b` after `l < m` more steps
          refine .reject fun x y hx hy => ?_
          have h1 := (hto_r0 x y hx hy).to_reflTransGen
          have hsplit : List.replicate (y - 1) Alpha2.b =
              List.replicate l .b ++ (.b :: List.replicate (y - 1 - l - 1) .b) := by
            have heq : y - 1 = l + (y - 1 - l - 1 + 1) := by omega
            conv_lhs => rw [heq, List.replicate_add, List.replicate_succ]
          have h2 := hbrun.toSteps (List.replicate (x - k) .a)
            (.b :: List.replicate (y - 1 - l - 1) .b)
          rw [← hsplit] at h2
          have h3 : A.Step (.running (List.replicate (x - k) .a) r
              (.b :: List.replicate (y - 1 - l - 1) .b)) .reject :=
            .rejectLetter (u := []) rfl (fun _ h => nomatch h) hnb hempb
          intro hacc
          exact A.not_steps_reject_accept
            ((A.steps_accept_iff_of_steps hdet ((h1.trans h2).tail h3)).mp hacc)
        · -- Reaches `r` with `b ∈ τ(r)` after `l ≤ m` more `b`-steps, so `endStep r` fires
          have hall_b : ∀ (z : ℕ) (c : Alpha2), c ∈ List.replicate z Alpha2.b → c ∈ A.tau r := by
            intro z c hc; rw [List.eq_of_mem_replicate hc]; exact hrb
          have hto_r : ∀ x y, m + 1 ≤ x → m + 1 ≤ y →
              Relation.TransGen A.Step
                (.running [] q (List.replicate x .a ++ List.replicate y .b))
                (.running (List.replicate (x - k) .a) r (List.replicate (y - (l + 1)) .b)) := by
            intro x y hx hy
            have hsplit : List.replicate (y - 1) Alpha2.b =
                List.replicate l .b ++ List.replicate (y - (l + 1)) .b := by
              rw [← List.replicate_add]; congr 1; omega
            have h2 := hbrun.toSteps (List.replicate (x - k) .a) (List.replicate (y - (l + 1)) .b)
            rw [← hsplit] at h2
            rcases Relation.ReflTransGen.cases_head h2 with h2eq | ⟨_, h2a, h2b⟩
            · exact h2eq ▸ hto_r0 x y hx hy
            · exact (hto_r0 x y hx hy).trans (Relation.TransGen.head' h2a h2b)
          cases hend : A.endStep r with
          | accept =>
            refine .accept fun x y hx hy => ?_
            exact (hto_r x y hx hy).to_reflTransGen.tail (.accept (hall_b _) hend)
          | states S =>
            rcases Set.eq_empty_or_nonempty S with rfl | ⟨q', hq'⟩
            · refine .reject fun x y hx hy => ?_
              intro hacc
              exact A.not_steps_reject_accept
                ((A.steps_accept_iff_of_steps hdet
                  ((hto_r x y hx hy).to_reflTransGen.tail (.rejectEnd (hall_b _) hend))).mp hacc)
            · refine .next q' k (l + 1) hkm (by omega) fun x y hx hy => ?_
              have h3 : A.Step
                  (.running (List.replicate (x - k) .a) r (List.replicate (y - (l + 1)) .b))
                  (.running [] q' (List.replicate (x - k) .a ++ List.replicate (y - (l + 1)) .b)) :=
                .repeatEnd (hall_b _) hend hq'
              exact Relation.TransGen.tail (hto_r x y hx hy) h3
        · -- `b`-chain has length `m`: pigeonhole gives a cycle of period `d ∣ P` -> `mergeB`!
          have hcard_lt : Fintype.card Q < Fintype.card (Fin (m + 1)) := by simp [m]
          obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt stb hcard_lt
          have hord : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
          wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
          · exact this i₂ i₁ hne.symm hst_eq.symm hord.symm (hord.resolve_left hlt)
          let d := i₂.1 - i₁.1
          have hd_pos : 0 < d := by omega
          have hd_le : d ≤ m := by omega
          have hd_dvd : d ∣ P := Nat.dvd_factorial hd_pos hd_le
          obtain ⟨c, hc⟩ := hd_dvd
          have hpre := hsegb ⟨0, Nat.zero_lt_succ _⟩ i₁ (Nat.zero_le _)
          simp only [hstb0, Nat.sub_zero] at hpre
          have hcyc := hsegb i₁ i₂ (Nat.le_of_lt hlt)
          rw [← hst_eq] at hcyc
          have hP_run : NRBRun A P (stb i₁) (stb i₁) := by
            have hmul := hcyc.iterate c
            have hceq : c * d = P := by rw [Nat.mul_comm, ← hc]
            rwa [hceq] at hmul
          refine .mergeB fun x y hx hy => ?_
          have hreach1 : A.Steps (.running [] q (List.replicate x .a ++ List.replicate y .b))
              (.running (List.replicate (x - k) .a) (stb i₁)
                (List.replicate (y - 1 - i₁.1) .b)) := by
            have h1 := (hto_r0 x y hx hy).to_reflTransGen
            have hsplit : List.replicate (y - 1) Alpha2.b =
                List.replicate i₁.1 .b ++ List.replicate (y - 1 - i₁.1) .b := by
              rw [← List.replicate_add]; congr 1; omega
            have h2 := hpre.toSteps (List.replicate (x - k) .a) (List.replicate (y - 1 - i₁.1) .b)
            rw [← hsplit] at h2
            exact h1.trans h2
          have hreach2 : A.Steps (.running [] q (List.replicate x .a ++ List.replicate (y + P) .b))
              (.running (List.replicate (x - k) .a) (stb i₁)
                (List.replicate (y - 1 - i₁.1) .b)) := by
            have h1 := (hto_r0 x (y + P) hx (by omega)).to_reflTransGen
            have hsplit1 : List.replicate (y + P - 1) Alpha2.b =
                List.replicate i₁.1 .b ++
                  (List.replicate P .b ++ List.replicate (y - 1 - i₁.1) .b) := by
              rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
            have h2 := hpre.toSteps (List.replicate (x - k) .a)
              (List.replicate P .b ++ List.replicate (y - 1 - i₁.1) .b)
            rw [← hsplit1] at h2
            have h3 := hP_run.toSteps (List.replicate (x - k) .a) (List.replicate (y - 1 - i₁.1) .b)
            exact (h1.trans h2).trans h3
          rw [A.steps_accept_iff_of_steps hdet hreach1, A.steps_accept_iff_of_steps hdet hreach2]
  · -- `a`-chain has length `m`: pigeonhole gives a cycle of period `d ∣ P` -> `mergeA`!
    have hcard_lt : Fintype.card Q < Fintype.card (Fin (m + 1)) := by simp [m]
    obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt st hcard_lt
    have hord : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
    · exact this i₂ i₁ hne.symm hst_eq.symm hord.symm (hord.resolve_left hlt)
    let d := i₂.1 - i₁.1
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ m := by omega
    have hd_dvd : d ∣ P := Nat.dvd_factorial hd_pos hd_le
    obtain ⟨c, hc⟩ := hd_dvd
    have hpre := hseg ⟨0, Nat.zero_lt_succ _⟩ i₁ (Nat.zero_le _)
    simp only [hst0, Nat.sub_zero] at hpre
    have hcyc := hseg i₁ i₂ (Nat.le_of_lt hlt)
    rw [← hst_eq] at hcyc
    have hP_run : NRARun A P (st i₁) (st i₁) := by
      have hmul := hcyc.iterate c
      have hceq : c * d = P := by rw [Nat.mul_comm, ← hc]
      rwa [hceq] at hmul
    refine .mergeA fun x y hx hy => ?_
    have hreach1 : A.Steps (.running [] q (List.replicate x .a ++ List.replicate y .b))
        (.running [] (st i₁) (List.replicate (x - i₁.1) .a ++ List.replicate y .b)) := by
      have hsplit : List.replicate x Alpha2.a =
          List.replicate i₁.1 .a ++ List.replicate (x - i₁.1) .a := by
        rw [← List.replicate_add]; congr 1; omega
      have h1 := hpre.toSteps (List.replicate (x - i₁.1) .a ++ List.replicate y .b)
      rwa [← List.append_assoc, ← hsplit] at h1
    have hreach2 : A.Steps (.running [] q (List.replicate (x + P) .a ++ List.replicate y .b))
        (.running [] (st i₁) (List.replicate (x - i₁.1) .a ++ List.replicate y .b)) := by
      have hsplit : List.replicate (x + P) Alpha2.a =
          List.replicate i₁.1 .a ++ (List.replicate P .a ++ List.replicate (x - i₁.1) .a) := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have h1 := hpre.toSteps (List.replicate P .a ++ (List.replicate (x - i₁.1) .a ++
        List.replicate y .b))
      have h2 := hP_run.toSteps (List.replicate (x - i₁.1) .a ++ List.replicate y .b)
      have h1' : A.Steps (.running [] q (List.replicate (x + P) .a ++ List.replicate y .b))
          (.running [] (st i₁)
            (List.replicate P .a ++ (List.replicate (x - i₁.1) .a ++ List.replicate y .b))) := by
        rw [hsplit, List.append_assoc, List.append_assoc]
        exact h1
      exact h1'.trans h2
    rw [A.steps_accept_iff_of_steps hdet hreach1, A.steps_accept_iff_of_steps hdet hreach2]

/-- `L_∨ = {w ∈ {a, b}* | |w|_b = |w|_a ∨ |w|_b = 2|w|_a}` is not accepted by any `nr-DFAwtl`
(`main.tex:765-766`). -/
theorem not_isNRDFAwtlLang_langLvee : ¬ IsNRDFAwtlLang langLvee := by
  intro hlang_in
  rw [isNRDFAwtlLang_iff] at hlang_in
  obtain ⟨Q, hFinQ, A, hdet, hlang⟩ := hlang_in
  obtain ⟨q₀, hstart⟩ := hdet.start_singleton
  let m := Fintype.card Q
  let P := Nat.factorial m
  have hPpos : 0 < P := Nat.factorial_pos m
  let N := (m + 1) * (m + 1) + P + m + 2
  have hmem_ab : ∀ x y : ℕ,
      A.Steps (.running [] q₀ (List.replicate x .a ++ List.replicate y .b)) .accept ↔
        x = y ∨ 2 * x = y := by
    intro x y
    have h1 : List.replicate x Alpha2.a ++ List.replicate y .b ∈ A.language ↔
        List.replicate x Alpha2.a ++ List.replicate y .b ∈ langLvee := by rw [hlang]
    rw [NRNFAwtl.mem_language_iff, hstart, mem_langLvee_iff] at h1
    have hne1 : (Alpha2.a == Alpha2.b) = false := rfl
    have hne2 : (Alpha2.b == Alpha2.a) = false := rfl
    simp only [Set.mem_singleton_iff, exists_eq_left, List.count_append, List.count_replicate,
      beq_self_eq_true, hne1, hne2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero,
      Nat.zero_add] at h1
    exact h1
  -- Build a sequence of `t ≤ m` deterministic sweeps starting from `q₀`, deriving a contradiction
  -- if any sweep fails to be a `.next` step!
  have hchain : ∀ t ≤ m,
      ∃ (st : Fin (t + 1) → Q) (dx dy : Fin (t + 1) → ℕ),
        st ⟨0, Nat.zero_lt_succ _⟩ = q₀ ∧
        dx ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
        dy ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
        (∀ i : Fin (t + 1), dx i ≤ i.1 * m ∧ dy i ≤ i.1 * (m + 1)) ∧
        (∀ i₁ i₂ : Fin (t + 1), i₁.1 < i₂.1 →
          dx i₁ ≤ dx i₂ ∧ dy i₁ ≤ dy i₂ ∧
          ∀ x y, N ≤ x → N ≤ y →
            Relation.TransGen A.Step
              (.running [] (st i₁) (List.replicate (x - dx i₁) .a ++ List.replicate (y - dy i₁) .b))
              (.running [] (st i₂) (List.replicate (x - dx i₂) .a ++ List.replicate (y -
                dy i₂) .b))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => q₀, fun _ => 0, fun _ => 0, rfl, rfl, rfl,
        fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun i₁ i₂ hlt => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨st, dx, dy, hst0, hdx0, hdy0, hbd, htrans⟩ := ih (by omega)
      let last : Fin (t + 1) := ⟨t, Nat.lt_succ_self _⟩
      have hreach_last : ∀ x y, N ≤ x → N ≤ y →
          A.Steps (.running [] q₀ (List.replicate x .a ++ List.replicate y .b))
            (.running [] (st last)
              (List.replicate (x - dx last) .a ++ List.replicate (y - dy last) .b)) := by
        intro x y hx hy
        by_cases ht0 : t = 0
        · have hl0 : last = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ht0
          rw [hl0, hst0, hdx0, hdy0, Nat.sub_zero, Nat.sub_zero]
        · have h := (htrans ⟨0, Nat.zero_lt_succ _⟩ last (by change 0 < t; omega)).2.2 x y hx hy
          rw [hst0, hdx0, hdy0, Nat.sub_zero, Nat.sub_zero] at h
          exact h.to_reflTransGen
      have hlast_dx : dx last ≤ m * m := by
        have h1 := (hbd last).1
        have h2 : t * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        change dx last ≤ t * m at h1; omega
      have hlast_dy : dy last ≤ m * (m + 1) := by
        have h1 := (hbd last).2
        have h2 : t * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
        change dy last ≤ t * (m + 1) at h1; omega
      have hN_sub_x : ∀ x, N ≤ x → m + 1 ≤ x - dx last := by
        intro x hx
        have hsq : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hN_sub_y : ∀ y, N ≤ y → m + 1 ≤ y - dy last := by
        intro y hy
        have hsq : m * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by rw [Nat.succ_mul]
        omega
      cases hcl : nrdfa_sweep_classify hdet (st last) with
      | reject hrej =>
        exfalso
        have hNN := (hmem_ab N N).mpr (Or.inl rfl)
        have hreach := hreach_last N N (le_refl N) (le_refl N)
        exact hrej (N - dx last) (N - dy last) (hN_sub_x N (le_refl N)) (hN_sub_y N (le_refl N))
          ((A.steps_accept_iff_of_steps hdet hreach).mp hNN)
      | accept hacc =>
        exfalso
        have hreach := hreach_last N (3 * N) (le_refl N) (by omega)
        have h3N : A.Steps (.running [] q₀ (List.replicate N .a ++ List.replicate (3 * N) .b))
            .accept :=
          hreach.trans (hacc (N - dx last) (3 * N - dy last)
            (hN_sub_x N (le_refl N)) (hN_sub_y (3 * N) (by omega)))
        have hbad := (hmem_ab N (3 * N)).mp h3N
        omega
      | mergeA hma =>
        exfalso
        have hNN := (hmem_ab N N).mpr (Or.inl rfl)
        have hr1 := hreach_last N N (le_refl N) (le_refl N)
        have hr2 := hreach_last (N + P) N (by omega) (le_refl N)
        have hadd : N + P - dx last = N - dx last + P := by
          have := hN_sub_x N (le_refl N); omega
        have hNP : A.Steps (.running [] q₀ (List.replicate (N + P) .a ++ List.replicate N .b))
            .accept := by
          rw [A.steps_accept_iff_of_steps hdet hr2, hadd,
            ← hma (N - dx last) (N - dy last) (hN_sub_x N (le_refl N)) (hN_sub_y N (le_refl N)),
            ← A.steps_accept_iff_of_steps hdet hr1]
          exact hNN
        have hbad := (hmem_ab (N + P) N).mp hNP
        omega
      | mergeB hmb =>
        exfalso
        have hNN := (hmem_ab N N).mpr (Or.inl rfl)
        have hr1 := hreach_last N N (le_refl N) (le_refl N)
        have hr2 := hreach_last N (N + P) (le_refl N) (by omega)
        have hadd : N + P - dy last = N - dy last + P := by
          have := hN_sub_y N (le_refl N); omega
        have hNP : A.Steps (.running [] q₀ (List.replicate N .a ++ List.replicate (N + P) .b))
            .accept := by
          rw [A.steps_accept_iff_of_steps hdet hr2, hadd,
            ← hmb (N - dx last) (N - dy last) (hN_sub_x N (le_refl N)) (hN_sub_y N (le_refl N)),
            ← A.steps_accept_iff_of_steps hdet hr1]
          exact hNN
        have hbad := (hmem_ab N (N + P)).mp hNP
        have hP_lt_N : P < N := by omega
        omega
      | next q' stepx stepy hstepx hstepy hnext =>
        let st' : Fin (t + 2) → Q := fun i =>
          if hlt : i.1 < t + 1 then st ⟨i.1, hlt⟩ else q'
        let dx' : Fin (t + 2) → ℕ := fun i =>
          if hlt : i.1 < t + 1 then dx ⟨i.1, hlt⟩ else dx last + stepx
        let dy' : Fin (t + 2) → ℕ := fun i =>
          if hlt : i.1 < t + 1 then dy ⟨i.1, hlt⟩ else dy last + stepy
        refine ⟨st', dx', dy',
          by simp only [st', Nat.zero_lt_succ, ↓reduceDIte]; exact hst0,
          by simp only [dx', Nat.zero_lt_succ, ↓reduceDIte]; exact hdx0,
          by simp only [dy', Nat.zero_lt_succ, ↓reduceDIte]; exact hdy0,
          fun i => ?_, fun i₁ i₂ hlt => ?_⟩
        · by_cases hi : i.1 < t + 1
          · simp only [dx', dy', hi, ↓reduceDIte]
            exact hbd ⟨i.1, hi⟩
          · simp only [dx', dy', hi, ↓reduceDIte]
            have hieq : i.1 = t + 1 := by omega
            have h1 := hbd last
            rw [hieq, Nat.succ_mul, Nat.succ_mul]
            change dx last ≤ t * m ∧ dy last ≤ t * (m + 1) at h1
            exact ⟨by omega, by omega⟩
        · have hi1 : i₁.1 < t + 1 := by omega
          by_cases hi2 : i₂.1 < t + 1
          · simp only [st', dx', dy', hi1, hi2, ↓reduceDIte]
            exact htrans ⟨i₁.1, hi1⟩ ⟨i₂.1, hi2⟩ (by dsimp; omega)
          · simp only [st', dx', dy', hi1, hi2, ↓reduceDIte]
            have hstep_last : ∀ x y, N ≤ x → N ≤ y →
                Relation.TransGen A.Step
                  (.running [] (st last)
                    (List.replicate (x - dx last) .a ++ List.replicate (y - dy last) .b))
                  (.running [] q'
                    (List.replicate (x - (dx last + stepx)) .a ++
                     List.replicate (y - (dy last + stepy)) .b)) := by
              intro x y hx hy
              have hs := hnext (x - dx last) (y - dy last) (hN_sub_x x hx) (hN_sub_y y hy)
              rwa [Nat.sub_sub, Nat.sub_sub] at hs
            by_cases heqlast : i₁.1 = t
            · have hfeq : (⟨i₁.1, hi1⟩ : Fin (t + 1)) = last := Fin.ext heqlast
              rw [hfeq]
              exact ⟨by omega, by omega, hstep_last⟩
            · have hlt_last : i₁.1 < t := by omega
              obtain ⟨hdxle, hdyle, htr⟩ := htrans ⟨i₁.1, hi1⟩ last (by change i₁.1 < t; omega)
              refine ⟨by omega, by omega, fun x y hx hy => ?_⟩
              exact (htr x y hx hy).trans (hstep_last x y hx hy)
  obtain ⟨st, dx, dy, hst0, hdx0, hdy0, hbd, htrans⟩ := hchain m (le_refl m)
  have hcard_lt : Fintype.card Q < Fintype.card (Fin (m + 1)) := by simp [m]
  obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt st hcard_lt
  have hord : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm hst_eq.symm hord.symm (hord.resolve_left hlt)
  obtain ⟨hdxle, hdyle, hcyc⟩ := htrans i₁ i₂ hlt
  let Δx := dx i₂ - dx i₁
  let Δy := dy i₂ - dy i₁
  have hreach_i1 : ∀ x y, N ≤ x → N ≤ y →
      A.Steps (.running [] q₀ (List.replicate x .a ++ List.replicate y .b))
        (.running [] (st i₁) (List.replicate (x - dx i₁) .a ++ List.replicate (y - dy i₁) .b)) := by
    intro x y hx hy
    by_cases hi10 : i₁.1 = 0
    · have hf0 : i₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi10
      rw [hf0, hst0, hdx0, hdy0, Nat.sub_zero, Nat.sub_zero]
    · have h := (htrans ⟨0, Nat.zero_lt_succ _⟩ i₁ (by change 0 < i₁.1; omega)).2.2 x y hx hy
      rw [hst0, hdx0, hdy0, Nat.sub_zero, Nat.sub_zero] at h
      exact h.to_reflTransGen
  by_cases hzero : Δx = 0 ∧ Δy = 0
  · -- Zero-delta cycle on `a^N b^N`: infinite loop contradicts acceptance!
    have hdxeq : dx i₂ = dx i₁ := by omega
    have hdyeq : dy i₂ = dy i₁ := by omega
    have hloop := hcyc N N (le_refl N) (le_refl N)
    rw [← hst_eq, hdxeq, hdyeq] at hloop
    have hNN := (hmem_ab N N).mpr (Or.inl rfl)
    have hacc_i1 :=
      (A.steps_accept_iff_of_steps hdet (hreach_i1 N N (le_refl N) (le_refl N))).mp hNN
    exact A.not_steps_accept_of_cycle hdet hloop hacc_i1
  · -- Nonzero `(Δx, Δy)`: pumping `a^x b^y` to `a^{x + Δx} b^{y + Δy}` preserves acceptance!
    have hmerge : ∀ x y, N ≤ x → N ≤ y →
        (A.Steps (.running [] q₀ (List.replicate x .a ++ List.replicate y .b)) .accept ↔
         A.Steps (.running [] q₀
           (List.replicate (x + Δx) .a ++ List.replicate (y + Δy) .b)) .accept) := by
      intro x y hx hy
      have hr1 := hreach_i1 x y hx hy
      have hr2 := hreach_i1 (x + Δx) (y + Δy) (by omega) (by omega)
      have hcy := (hcyc (x + Δx) (y + Δy) (by omega) (by omega)).to_reflTransGen
      have hx2 : dx i₂ ≤ m * m := by
        have h1 := (hbd i₂).1
        have h2 : i₂.1 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hy2 : dy i₂ ≤ m * (m + 1) := by
        have h1 := (hbd i₂).2
        have h2 : i₂.1 * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
        omega
      have hsq : m * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
      have hsq2 : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      have heqx : x + Δx - dx i₂ = x - dx i₁ := by omega
      have heqy : y + Δy - dy i₂ = y - dy i₁ := by omega
      rw [← hst_eq, heqx, heqy] at hcy
      rw [A.steps_accept_iff_of_steps hdet hr1, A.steps_accept_iff_of_steps hdet (hr2.trans hcy)]
    have hdx_lt_N : Δx < N := by
      have h1 := (hbd i₂).1
      have h2 : i₂.1 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have h3 : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hdy_lt_N : Δy < N := by
      have h1 := (hbd i₂).2
      have h2 : i₂.1 * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
      have h3 : m * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
      omega
    -- Plug `(N, N)` into `hmerge`: forces `Δx = Δy`
    have h1 := (hmem_ab (N + Δx) (N + Δy)).mp
      ((hmerge N N (le_refl N) (le_refl N)).mp ((hmem_ab N N).mpr (Or.inl rfl)))
    -- Plug `(N, 2 * N)` into `hmerge`: forces `2 * Δx = Δy`
    have h2 := (hmem_ab (N + Δx) (2 * N + Δy)).mp
      ((hmerge N (2 * N) (le_refl N) (by omega)).mp ((hmem_ab N (2 * N)).mpr (Or.inr rfl)))
    omega

/-- `L_∨ ∉ L(RDFAwtl)` (`main.tex:767`). -/
theorem not_isRDFAwtlLang_langLvee : ¬ IsRDFAwtlLang langLvee :=
  fun h => not_isNRDFAwtlLang_langLvee (isRDFAwtlLang_subset_isNRDFAwtlLang h)

/-- `L_∨ ∉ L(DFAwtl)`. -/
theorem not_isDFAwtlLang_langLvee : ¬ IsDFAwtlLang langLvee :=
  fun h => not_isRDFAwtlLang_langLvee (isDFAwtlLang_subset_isRDFAwtlLang h)

/-- `L_∨ ∉ L(ROWJFA)`. -/
theorem not_isROWJFALang_langLvee : ¬ IsROWJFALang langLvee :=
  fun h => not_isNRDFAwtlLang_langLvee (isROWJFALang_subset_isNRDFAwtlLang h)

end LveeLowerBound

/-! ### Theorem 9 (`ThmnrNFA`), Corollaries 12, 15, 16 -/

/-- Inclusion `L(DFAwtl) ⊆ L(NFAwtl)` (deterministic special case). -/
theorem isDFAwtlLang_subset_isNFAwtlLang {α : Type*} {L : Language α}
    (h : IsDFAwtlLang L) : IsNFAwtlLang L := by
  rw [isDFAwtlLang_iff] at h
  rw [isNFAwtlLang_iff]
  obtain ⟨Q, hF, A, _, hlang⟩ := h
  exact ⟨Q, hF, A, hlang⟩

/-- Inclusion `L(DFAwtl) ⊆ L(nr-DFAwtl)` (via `DFAwtl ⊆ RDFAwtl ⊆ nr-DFAwtl`). -/
theorem isDFAwtlLang_subset_isNRDFAwtlLang {α : Type*} {L : Language α}
    (h : IsDFAwtlLang L) : IsNRDFAwtlLang L :=
  isRDFAwtlLang_subset_isNRDFAwtlLang (isDFAwtlLang_subset_isRDFAwtlLang h)

/-- Inclusion `L(nr-DFAwtl) ⊆ L(nr-NFAwtl)` (deterministic special case). -/
theorem isNRDFAwtlLang_subset_isNRNFAwtlLang {α : Type*} {L : Language α}
    (h : IsNRDFAwtlLang L) : IsNRNFAwtlLang L := by
  rw [isNRDFAwtlLang_iff] at h
  rw [isNRNFAwtlLang_iff]
  obtain ⟨Q, hF, A, _, hlang⟩ := h
  exact ⟨Q, hF, A, hlang⟩

/-- Inclusion `L(NFAwtl) ⊆ L(nr-NFAwtl)` (via `NFAwtl ⊆ RNFAwtl ⊆ nr-NFAwtl`). -/
theorem isNFAwtlLang_subset_isNRNFAwtlLang {α : Type*} {L : Language α}
    (h : IsNFAwtlLang L) : IsNRNFAwtlLang L :=
  isRNFAwtlLang_subset_isNRNFAwtlLang (isNFAwtlLang_subset_isRNFAwtlLang h)

/-- Inclusion `L(ROWJFA) ⊆ L(NROWJFA)` (deterministic special case). -/
theorem isROWJFALang_subset_isNROWJFALang {α : Type*} {L : Language α}
    (h : IsROWJFALang L) : IsNROWJFALang L := by
  rw [isROWJFALang_iff] at h
  rw [isNROWJFALang_iff]
  obtain ⟨Q, hF, J, _, hlang⟩ := h
  exact ⟨Q, hF, J, hlang⟩

/-- Theorem `ThmnrNFA` (`main.tex:603-611`): all five strict inclusion chains (a)–(e) between
`REG`, `DFAwtl`, `NFAwtl`, `nr-DFAwtl`, `nr-NFAwtl`, `ROWJFA`, and `NROWJFA`. -/
theorem thm_nrNFA_hierarchy.{u} :
    -- (a) `REG ⊂ L(DFAwtl) ⊂ L(nr-DFAwtl) ⊂ L(nr-NFAwtl)`
    ((∀ {α : Type u} {L : Language α}, L.IsRegular → IsDFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsDFAwtlLang L ∧ ¬ L.IsRegular) ∧
     (∀ {α : Type u} {L : Language α}, IsDFAwtlLang L → IsNRDFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsNRDFAwtlLang L ∧ ¬ IsDFAwtlLang L) ∧
     (∀ {α : Type u} {L : Language α}, IsNRDFAwtlLang L → IsNRNFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsNRNFAwtlLang L ∧ ¬ IsNRDFAwtlLang L)) ∧
    -- (b) `REG ⊂ L(DFAwtl) ⊂ L(NFAwtl) ⊂ L(nr-NFAwtl)`
    ((∀ {α : Type u} {L : Language α}, IsDFAwtlLang L → IsNFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsNFAwtlLang L ∧ ¬ IsDFAwtlLang L) ∧
     (∀ {α : Type u} {L : Language α}, IsNFAwtlLang L → IsNRNFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsNRNFAwtlLang L ∧ ¬ IsNFAwtlLang L)) ∧
    -- (c) `L(ROWJFA) ⊂ L(nr-DFAwtl)`
    ((∀ {α : Type u} {L : Language α}, IsROWJFALang L → IsNRDFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsNRDFAwtlLang L ∧ ¬ IsROWJFALang L)) ∧
    -- (d) `L(NROWJFA) ⊂ L(nr-NFAwtl)`
    ((∀ {α : Type u} {L : Language α}, IsNROWJFALang L → IsNRNFAwtlLang L) ∧
      (∃ L : Language Alpha2, IsNRNFAwtlLang L ∧ ¬ IsNROWJFALang L)) ∧
    -- (e) `L(ROWJFA) ⊂ L(NROWJFA)`
    ((∀ {α : Type u} {L : Language α}, IsROWJFALang L → IsNROWJFALang L) ∧
      (∃ L : Language Alpha2, IsNROWJFALang L ∧ ¬ IsROWJFALang L)) := by
  refine ⟨⟨fun h => isRegular_subset_isDFAwtlLang h,
      ⟨langEq, isDFAwtlLang_langEq, not_isRegular_langEq⟩,
      fun h => isDFAwtlLang_subset_isNRDFAwtlLang h,
      ⟨langAnBn, isNRDFAwtlLang_langAnBn, fun h => not_isNFAwtlLang_langAnBn
        (isDFAwtlLang_subset_isNFAwtlLang h)⟩,
      fun h => isNRDFAwtlLang_subset_isNRNFAwtlLang h,
      ⟨langLvee, isNFAwtlLang_subset_isNRNFAwtlLang isNFAwtlLang_langLvee,
        not_isNRDFAwtlLang_langLvee⟩⟩,
    ⟨fun h => isDFAwtlLang_subset_isNFAwtlLang h,
      ⟨langLvee, isNFAwtlLang_langLvee, not_isDFAwtlLang_langLvee⟩,
      fun h => isNFAwtlLang_subset_isNRNFAwtlLang h,
      ⟨langAnBn, isNRDFAwtlLang_subset_isNRNFAwtlLang isNRDFAwtlLang_langAnBn,
        not_isNFAwtlLang_langAnBn⟩⟩,
    ⟨fun h => isROWJFALang_subset_isNRDFAwtlLang h,
      ⟨langAnBn, isNRDFAwtlLang_langAnBn,
        fun h => not_isNROWJFALang_langAnBn (isROWJFALang_subset_isNROWJFALang h)⟩⟩,
    ⟨fun h => isNROWJFALang_subset_isNRNFAwtlLang h,
      ⟨langAnBn, isNRDFAwtlLang_subset_isNRNFAwtlLang isNRDFAwtlLang_langAnBn,
        not_isNROWJFALang_langAnBn⟩⟩,
    ⟨fun h => isROWJFALang_subset_isNROWJFALang h,
      ⟨langLvee, isNROWJFALang_langLvee, not_isROWJFALang_langLvee⟩⟩⟩

/-- Incomparability relations accompanying Theorem `ThmnrNFA` (`main.tex:613-615`):
`L(ROWJFA)` is incomparable to `L(DFAwtl)` and `L(NFAwtl)`, and `L(NROWJFA)` is incomparable to
`L(DFAwtl)`, `L(NFAwtl)`, and `L(nr-DFAwtl)`. -/
theorem thm_nrNFA_incomparabilities :
    -- `L(ROWJFA)` incomparable to `L(DFAwtl)`
    ((∃ L : Language Alpha2, IsROWJFALang L ∧ ¬ IsDFAwtlLang L) ∧
     (∃ L : Language Alpha3, IsDFAwtlLang L ∧ ¬ IsROWJFALang L)) ∧
    -- `L(ROWJFA)` incomparable to `L(NFAwtl)`
    ((∃ L : Language Alpha2, IsROWJFALang L ∧ ¬ IsNFAwtlLang L) ∧
     (∃ L : Language Alpha2, IsNFAwtlLang L ∧ ¬ IsROWJFALang L)) ∧
    -- `L(NROWJFA)` incomparable to `L(DFAwtl)`
    ((∃ L : Language Alpha2, IsNROWJFALang L ∧ ¬ IsDFAwtlLang L) ∧
     (∃ L : Language Alpha3, IsDFAwtlLang L ∧ ¬ IsNROWJFALang L)) ∧
    -- `L(NROWJFA)` incomparable to `L(NFAwtl)`
    ((∃ L : Language Alpha2, IsNROWJFALang L ∧ ¬ IsNFAwtlLang L) ∧
     (∃ L : Language Alpha3, IsNFAwtlLang L ∧ ¬ IsNROWJFALang L)) ∧
    -- `L(NROWJFA)` incomparable to `L(nr-DFAwtl)`
    ((∃ L : Language Alpha2, IsNROWJFALang L ∧ ¬ IsNRDFAwtlLang L) ∧
     (∃ L : Language Alpha2, IsNRDFAwtlLang L ∧ ¬ IsNROWJFALang L)) := by
  refine ⟨⟨⟨langRowSep, isROWJFALang_langRowSep,
        fun h => not_isNFAwtlLang_langRowSep (isDFAwtlLang_subset_isNFAwtlLang h)⟩,
      ⟨langDfaSep, isDFAwtlLang_langDfaSep,
        fun h => not_isNROWJFALang_langDfaSep (isROWJFALang_subset_isNROWJFALang h)⟩⟩,
    ⟨⟨langRowSep, isROWJFALang_langRowSep, not_isNFAwtlLang_langRowSep⟩,
      ⟨langLvee, isNFAwtlLang_langLvee, not_isROWJFALang_langLvee⟩⟩,
    ⟨⟨langRowSep, isROWJFALang_subset_isNROWJFALang isROWJFALang_langRowSep,
        fun h => not_isNFAwtlLang_langRowSep (isDFAwtlLang_subset_isNFAwtlLang h)⟩,
      ⟨langDfaSep, isDFAwtlLang_langDfaSep, not_isNROWJFALang_langDfaSep⟩⟩,
    ⟨⟨langRowSep, isROWJFALang_subset_isNROWJFALang isROWJFALang_langRowSep,
        not_isNFAwtlLang_langRowSep⟩,
      ⟨langDfaSep, isDFAwtlLang_subset_isNFAwtlLang isDFAwtlLang_langDfaSep,
        not_isNROWJFALang_langDfaSep⟩⟩,
    ⟨⟨langLvee, isNROWJFALang_langLvee, not_isNRDFAwtlLang_langLvee⟩,
      ⟨langAnBn, isNRDFAwtlLang_langAnBn, not_isNROWJFALang_langAnBn⟩⟩⟩

/-- Corollary `CorLvee` (`main.tex:770-773`): `L(NFAwtl) ⊈ L(RDFAwtl)`. -/
theorem cor_lvee_not_subset_rdFAwtl :
    ∃ L : Language Alpha2, IsNFAwtlLang L ∧ ¬ IsRDFAwtlLang L :=
  ⟨langLvee, isNFAwtlLang_langLvee, not_isRDFAwtlLang_langLvee⟩

/-- Inclusion `L(RDFAwtl) ⊆ L(NFAwtl)` for any finite alphabet, via Theorem `ThmRNFAwtl`. -/
theorem isRDFAwtlLang_subset_isNFAwtlLang {α : Type*} [Finite α] {L : Language α}
    (h : IsRDFAwtlLang L) : IsNFAwtlLang L :=
  (isRNFAwtlLang_iff_isNFAwtlLang _).mp (by
    rw [isRDFAwtlLang_iff] at h
    rw [isRNFAwtlLang_iff]
    obtain ⟨Q, hF, A, _, hlang⟩ := h
    exact ⟨Q, hF, A, hlang⟩)

/-- Combined with Theorem `ThmRNFAwtl`, `L(RDFAwtl) ⊂ L(RNFAwtl) = L(NFAwtl)`. -/
theorem isRDFAwtlLang_ssubset_isNFAwtlLang.{u} :
    (∀ {α : Type u} [Finite α] {L : Language α}, IsRDFAwtlLang L → IsNFAwtlLang L) ∧
    ∃ L : Language Alpha2, IsNFAwtlLang L ∧ ¬ IsRDFAwtlLang L :=
  ⟨fun h => isRDFAwtlLang_subset_isNFAwtlLang h, cor_lvee_not_subset_rdFAwtl⟩

/-- Corollary `CorRDFAinnrDFA` (`main.tex:896-898`): `L(RDFAwtl) ⊂ L(nr-DFAwtl)`. -/
theorem cor_rdFA_ssubset_nrDFA.{u} :
    (∀ {α : Type u} {L : Language α}, IsRDFAwtlLang L → IsNRDFAwtlLang L) ∧
    ∃ L : Language Alpha2, IsNRDFAwtlLang L ∧ ¬ IsRDFAwtlLang L :=
  ⟨fun h => isRDFAwtlLang_subset_isNRDFAwtlLang h,
    langAnBn, isNRDFAwtlLang_langAnBn,
    fun h => not_isNFAwtlLang_langAnBn (isRDFAwtlLang_subset_isNFAwtlLang h)⟩

/-- Corollary `CorRDFAvsROWJFA` (`main.tex:905-908`): `L(RDFAwtl)` is incomparable under inclusion
to both `L(ROWJFA)` and `L(NROWJFA)`. -/
theorem cor_rdFA_incomparable_rowjfa :
    -- `L(RDFAwtl)` incomparable to `L(ROWJFA)`
    ((∃ L : Language Alpha3, IsRDFAwtlLang L ∧ ¬ IsROWJFALang L) ∧
     (∃ L : Language Alpha2, IsROWJFALang L ∧ ¬ IsRDFAwtlLang L)) ∧
    -- `L(RDFAwtl)` incomparable to `L(NROWJFA)`
    ((∃ L : Language Alpha3, IsRDFAwtlLang L ∧ ¬ IsNROWJFALang L) ∧
     (∃ L : Language Alpha2, IsNROWJFALang L ∧ ¬ IsRDFAwtlLang L)) := by
  have hrow_not_rdfa : ¬ IsRDFAwtlLang langRowSep :=
    fun h => not_isNFAwtlLang_langRowSep (isRDFAwtlLang_subset_isNFAwtlLang h)
  refine ⟨⟨⟨langDfaSep, isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langDfaSep,
        fun h => not_isNROWJFALang_langDfaSep (isROWJFALang_subset_isNROWJFALang h)⟩,
      ⟨langRowSep, isROWJFALang_langRowSep, hrow_not_rdfa⟩⟩,
    ⟨⟨langDfaSep, isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langDfaSep,
        not_isNROWJFALang_langDfaSep⟩,
      ⟨langRowSep, isROWJFALang_subset_isNROWJFALang isROWJFALang_langRowSep, hrow_not_rdfa⟩⟩⟩

end Papers.arxiv_2409_06975

end

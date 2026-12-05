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

public import Papers.arxiv_2409_06975.ClosurePositive
public import Papers.arxiv_2409_06975.ClosureWitnesses
public import Papers.arxiv_2409_06975.Hierarchy
public import Papers.arxiv_2409_06975.LanguageOps

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count

/-!
# Non-Closure Properties of `L(RDFAwtl)` (`CorUnion` and `LemLc` (a)–(b))

This module formalizes Corollary `CorUnion` and Lemma `LemLc` (a)–(b) (Section 3) from František
Mráz and Friedrich Otto, *Repetitive Finite Automata With Translucent Letters*
(`arXiv:2409.06975`):

* Corollary `CorUnion`: `L(RDFAwtl)` is not closed under union, intersection with regular sets,
  alphabetic morphisms, or commutative closure.
* Lemma `LemLc` (a)–(b): none of `L_c`, `(L_c^R)⁺`, or `(L_c^R)*` belongs to `L(RDFAwtl)`.

## Main results

* `cor_union_nonclosure` (Corollary `CorUnion`).
* `not_isRDFAwtlLang_langLc`, `not_isRDFAwtlLang_kleenePlus_langLcRev`,
  `not_isRDFAwtlLang_kstar_langLcRev` (Lemma `LemLc` (a)–(b)).
-/

public section

namespace Papers.arxiv_2409_06975

/-! ### Helper regular languages and Corollary 17 (`CorUnion`) -/

private inductive Q3 : Type where
  | s0 | s1 | s2
deriving DecidableEq

private instance : Fintype Q3 where
  elems := {.s0, .s1, .s2}
  complete x := by cases x <;> simp

private inductive Q4 : Type where
  | s0 | s1 | s2 | s3
deriving DecidableEq

private instance : Fintype Q4 where
  elems := {.s0, .s1, .s2, .s3}
  complete x := by cases x <;> simp

private def dfaAStarBStar : DFA Alpha2 Q3 where
  step
    | .s0, .a => .s0
    | .s0, .b => .s1
    | .s1, .a => .s2
    | .s1, .b => .s1
    | .s2, _ => .s2
  start := .s0
  accept := {.s0, .s1}

private theorem dfaAStarBStar_evalFrom_s2 (w : List Alpha2) :
    dfaAStarBStar.evalFrom .s2 w = .s2 := by
  induction w with
  | nil => rfl
  | cons ch ws ih => cases ch <;> exact ih

private theorem dfaAStarBStar_evalFrom_s1 (w : List Alpha2) :
    dfaAStarBStar.evalFrom .s1 w ∈ dfaAStarBStar.accept ↔ ∀ x ∈ w, x = Alpha2.b := by
  induction w with
  | nil =>
    change Q3.s1 ∈ ({Q3.s0, Q3.s1} : Set Q3) ↔ _
    simp
  | cons ch ws ih =>
    cases ch with
    | a =>
      rw [DFA.evalFrom_cons]
      change dfaAStarBStar.evalFrom .s2 ws ∈ dfaAStarBStar.accept ↔ _
      rw [dfaAStarBStar_evalFrom_s2]
      constructor
      · intro h; simp [dfaAStarBStar] at h
      · intro h; exact absurd (h .a List.mem_cons_self) (by decide)
    | b =>
      rw [DFA.evalFrom_cons]
      change dfaAStarBStar.evalFrom .s1 ws ∈ dfaAStarBStar.accept ↔ _
      rw [ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hxs
        · rfl
        · exact h x hxs
      · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)

private theorem dfaAStarBStar_accepts :
    dfaAStarBStar.accepts =
      KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2) := by
  have hall_a : ∀ u : List Alpha2, u ∈ KStar.kstar ({[.a]} : Language Alpha2) ↔
      ∀ x ∈ u, x = Alpha2.a := by
    intro u
    rw [Language.mem_kstar]
    constructor
    · rintro ⟨L, rfl, hL⟩ x hx
      obtain ⟨y, hyL, hxy⟩ := List.mem_flatten.mp hx
      have hy : y = [.a] := hL y hyL
      subst hy
      exact List.mem_singleton.mp hxy
    · intro hu
      refine ⟨u.map (fun x => [x]), ?_, fun y hy => ?_⟩
      · clear hu
        induction u with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
      · obtain ⟨x, hxu, rfl⟩ := List.mem_map.mp hy
        rw [hu x hxu]; rfl
  have hall_b : ∀ v : List Alpha2, v ∈ KStar.kstar ({[.b]} : Language Alpha2) ↔
      ∀ x ∈ v, x = Alpha2.b := by
    intro v
    rw [Language.mem_kstar]
    constructor
    · rintro ⟨L, rfl, hL⟩ x hx
      obtain ⟨y, hyL, hxy⟩ := List.mem_flatten.mp hx
      have hy : y = [.b] := hL y hyL
      subst hy
      exact List.mem_singleton.mp hxy
    · intro hv
      refine ⟨v.map (fun x => [x]), ?_, fun y hy => ?_⟩
      · clear hv
        induction v with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
      · obtain ⟨x, hxv, rfl⟩ := List.mem_map.mp hy
        rw [hv x hxv]; rfl
  ext w
  rw [DFA.mem_accepts, DFA.eval, Language.mem_mul]
  change dfaAStarBStar.evalFrom .s0 w ∈ dfaAStarBStar.accept ↔ _
  induction w with
  | nil =>
    constructor
    · intro _
      exact ⟨[], (hall_a []).mpr (fun _ h => nomatch h), [], (hall_b []).mpr (fun _ h => nomatch h),
        rfl⟩
    · intro _; simp [dfaAStarBStar]
  | cons ch ws ih =>
    cases ch with
    | a =>
      rw [DFA.evalFrom_cons]
      change dfaAStarBStar.evalFrom .s0 ws ∈ dfaAStarBStar.accept ↔ _
      rw [ih]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        refine ⟨.a :: u, (hall_a _).mpr ?_, v, hv, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxu
        · rfl
        · exact (hall_a u).mp hu x hxu
      · rintro ⟨u, hu, v, hv, heq⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at heq
          have hba := (hall_b v).mp hv .a (by rw [heq]; exact List.mem_cons_self)
          cases hba
        | cons x us =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨us, (hall_a us).mpr fun y hy => (hall_a _).mp hu y (List.mem_cons_of_mem _ hy),
            v, hv, rfl⟩
    | b =>
      rw [DFA.evalFrom_cons]
      change dfaAStarBStar.evalFrom .s1 ws ∈ dfaAStarBStar.accept ↔ _
      rw [dfaAStarBStar_evalFrom_s1]
      constructor
      · intro hws
        refine ⟨[], (hall_a []).mpr (fun _ h => nomatch h), .b :: ws, (hall_b _).mpr ?_, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxw
        · rfl
        · exact hws x hxw
      · rintro ⟨u, hu, v, hv, heq⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at heq
          intro x hx
          exact (hall_b v).mp hv x (by rw [heq]; exact List.mem_cons_of_mem _ hx)
        | cons x us =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          have hab := (hall_a _).mp hu .b List.mem_cons_self
          cases hab

private theorem isRegular_aStar_mul_bStar :
    (KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2)).IsRegular :=
  ⟨Q3, inferInstance, dfaAStarBStar, dfaAStarBStar_accepts⟩

private theorem langEq_inf_aStar_bStar :
    langEq ⊓ (KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2)) =
      langAnBn := by
  have h1 : ∀ w : List Alpha2,
      w ∈ KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2) ↔
        ∃ m k : ℕ, w = List.replicate m .a ++ List.replicate k .b := by
    intro w
    rw [← dfaAStarBStar_accepts, DFA.mem_accepts, DFA.eval]
    change dfaAStarBStar.evalFrom .s0 w ∈ dfaAStarBStar.accept ↔ _
    induction w with
    | nil =>
      exact ⟨fun _ => ⟨0, 0, rfl⟩, fun _ => by simp [dfaAStarBStar]⟩
    | cons ch ws ih =>
      cases ch with
      | a =>
        rw [DFA.evalFrom_cons]
        change dfaAStarBStar.evalFrom .s0 ws ∈ dfaAStarBStar.accept ↔ _
        rw [ih]
        constructor
        · rintro ⟨m, k, rfl⟩; exact ⟨m + 1, k, rfl⟩
        · rintro ⟨m, k, heq⟩
          cases m with
          | zero => cases k with | zero => simp at heq | succ _ => simp [List.replicate_succ] at heq
          | succ m' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
            exact ⟨m', k, heq.2⟩
      | b =>
        rw [DFA.evalFrom_cons]
        change dfaAStarBStar.evalFrom .s1 ws ∈ dfaAStarBStar.accept ↔ _
        rw [dfaAStarBStar_evalFrom_s1]
        constructor
        · intro hws
          exact ⟨0, ws.length + 1, by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons.injEq,
              true_and]
            exact List.eq_replicate_iff.mpr ⟨rfl, hws⟩⟩
        · rintro ⟨m, k, heq⟩
          cases m with
          | zero =>
            cases k with
            | zero => simp at heq
            | succ k' =>
              simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                List.cons.injEq] at heq
              intro x hx
              rw [heq.2] at hx
              exact List.eq_of_mem_replicate hx
          | succ m' => simp [List.replicate_succ] at heq
  ext w
  change (w ∈ langEq ∧
    w ∈ KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2)) ↔
    w ∈ langAnBn
  rw [mem_langEq_iff, h1, mem_langAnBn_iff]
  have hab : (Alpha2.a == Alpha2.b) = false := rfl
  have hba : (Alpha2.b == Alpha2.a) = false := rfl
  constructor
  · rintro ⟨hcnt, m, k, rfl⟩
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, hab, hba,
      ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hcnt
    exact ⟨m, by rw [hcnt]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨?_, n, n, rfl⟩
    simp [List.count_append, List.count_replicate, hab, hba]

private def dfaABStar : DFA Alpha2 Q3 where
  step
    | .s0, .a => .s1
    | .s0, .b => .s2
    | .s1, .a => .s2
    | .s1, .b => .s0
    | .s2, _ => .s2
  start := .s0
  accept := {.s0}

private theorem dfaABStar_evalFrom_s2 (w : List Alpha2) :
    dfaABStar.evalFrom .s2 w = .s2 := by
  induction w with
  | nil => rfl
  | cons ch ws ih => cases ch <;> exact ih

private theorem dfaABStar_accepts :
    dfaABStar.accepts = KStar.kstar ({[.a, .b]} : Language Alpha2) := by
  have haux : ∀ n (w : List Alpha2), w.length ≤ n →
      (dfaABStar.evalFrom .s0 w = .s0 ↔ w ∈ KStar.kstar ({[.a, .b]} : Language Alpha2)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
      subst hw0
      exact ⟨fun _ => Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
    | succ n ih =>
      intro w hw
      cases w with
      | nil =>
        exact ⟨fun _ => Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
      | cons x xs =>
        cases x with
        | b =>
          rw [DFA.evalFrom_cons]
          change dfaABStar.evalFrom .s2 xs = .s0 ↔ _
          rw [dfaABStar_evalFrom_s2, Language.mem_kstar]
          constructor
          · intro h; cases h
          · rintro ⟨L, hL, hmem⟩
            cases L with
            | nil => simp at hL
            | cons y ys =>
              have hy : y = [.a, .b] := hmem y List.mem_cons_self
              subst hy; simp at hL
        | a =>
          cases xs with
          | nil =>
            rw [DFA.evalFrom_cons]
            change Q3.s1 = .s0 ↔ _
            rw [Language.mem_kstar]
            constructor
            · intro h; cases h
            · rintro ⟨L, hL, hmem⟩
              cases L with
              | nil => simp at hL
              | cons y ys =>
                have hy : y = [.a, .b] := hmem y List.mem_cons_self
                subst hy; simp at hL
          | cons y ys =>
            cases y with
            | a =>
              rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
              change dfaABStar.evalFrom .s2 ys = .s0 ↔ _
              rw [dfaABStar_evalFrom_s2, Language.mem_kstar]
              constructor
              · intro h; cases h
              · rintro ⟨L, hL, hmem⟩
                cases L with
                | nil => simp at hL
                | cons z zs =>
                  have hz : z = [.a, .b] := hmem z List.mem_cons_self
                  subst hz; simp at hL
            | b =>
              rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
              change dfaABStar.evalFrom .s0 ys = .s0 ↔ _
              rw [ih ys (by simp at hw; omega)]
              rw [Language.mem_kstar, Language.mem_kstar]
              constructor
              · rintro ⟨L, rfl, hL⟩
                refine ⟨[.a, .b] :: L, rfl, fun z hz => ?_⟩
                rcases List.mem_cons.mp hz with rfl | hzL
                · rfl
                · exact hL z hzL
              · rintro ⟨L, hL, hmem⟩
                cases L with
                | nil => simp at hL
                | cons z zs =>
                  have hz : z = [.a, .b] := hmem z List.mem_cons_self
                  subst hz
                  simp only [List.flatten_cons, List.cons_append, List.nil_append,
                    List.cons.injEq, true_and] at hL
                  exact ⟨zs, hL, fun u hu => hmem u (List.mem_cons_of_mem _ hu)⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  exact haux w.length w le_rfl

private def dfaABBStar : DFA Alpha2 Q4 where
  step
    | .s0, .a => .s1
    | .s0, .b => .s3
    | .s1, .a => .s3
    | .s1, .b => .s2
    | .s2, .a => .s3
    | .s2, .b => .s0
    | .s3, _ => .s3
  start := .s0
  accept := {.s0}

private theorem dfaABBStar_evalFrom_s3 (w : List Alpha2) :
    dfaABBStar.evalFrom .s3 w = .s3 := by
  induction w with
  | nil => rfl
  | cons ch ws ih => cases ch <;> exact ih

private theorem dfaABBStar_accepts :
    dfaABBStar.accepts = KStar.kstar ({[.a, .b, .b]} : Language Alpha2) := by
  have haux : ∀ n (w : List Alpha2), w.length ≤ n →
      (dfaABBStar.evalFrom .s0 w = .s0 ↔ w ∈ KStar.kstar ({[.a, .b, .b]} : Language Alpha2)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
      subst hw0
      exact ⟨fun _ => Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
    | succ n ih =>
      intro w hw
      cases w with
      | nil =>
        exact ⟨fun _ => Language.mem_kstar.mpr ⟨[], rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
      | cons x xs =>
        cases x with
        | b =>
          rw [DFA.evalFrom_cons]
          change dfaABBStar.evalFrom .s3 xs = .s0 ↔ _
          rw [dfaABBStar_evalFrom_s3, Language.mem_kstar]
          constructor
          · intro h; cases h
          · rintro ⟨L, hL, hmem⟩
            cases L with
            | nil => simp at hL
            | cons y ys =>
              have hy : y = [.a, .b, .b] := hmem y List.mem_cons_self
              subst hy; simp at hL
        | a =>
          cases xs with
          | nil =>
            rw [DFA.evalFrom_cons]
            change Q4.s1 = .s0 ↔ _
            rw [Language.mem_kstar]
            constructor
            · intro h; cases h
            · rintro ⟨L, hL, hmem⟩
              cases L with
              | nil => simp at hL
              | cons y ys =>
                have hy : y = [.a, .b, .b] := hmem y List.mem_cons_self
                subst hy; simp at hL
          | cons y ys =>
            cases y with
            | a =>
              rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
              change dfaABBStar.evalFrom .s3 ys = .s0 ↔ _
              rw [dfaABBStar_evalFrom_s3, Language.mem_kstar]
              constructor
              · intro h; cases h
              · rintro ⟨L, hL, hmem⟩
                cases L with
                | nil => simp at hL
                | cons z zs =>
                  have hz : z = [.a, .b, .b] := hmem z List.mem_cons_self
                  subst hz; simp at hL
            | b =>
              cases ys with
              | nil =>
                rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
                change Q4.s2 = .s0 ↔ _
                rw [Language.mem_kstar]
                constructor
                · intro h; cases h
                · rintro ⟨L, hL, hmem⟩
                  cases L with
                  | nil => simp at hL
                  | cons z zs =>
                    have hz : z = [.a, .b, .b] := hmem z List.mem_cons_self
                    subst hz; simp at hL
              | cons z zs =>
                cases z with
                | a =>
                  rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]
                  change dfaABBStar.evalFrom .s3 zs = .s0 ↔ _
                  rw [dfaABBStar_evalFrom_s3, Language.mem_kstar]
                  constructor
                  · intro h; cases h
                  · rintro ⟨L, hL, hmem⟩
                    cases L with
                    | nil => simp at hL
                    | cons u us =>
                      have hu : u = [.a, .b, .b] := hmem u List.mem_cons_self
                      subst hu; simp at hL
                | b =>
                  rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons]
                  change dfaABBStar.evalFrom .s0 zs = .s0 ↔ _
                  rw [ih zs (by simp at hw; omega)]
                  rw [Language.mem_kstar, Language.mem_kstar]
                  constructor
                  · rintro ⟨L, rfl, hL⟩
                    refine ⟨[.a, .b, .b] :: L, rfl, fun u hu => ?_⟩
                    rcases List.mem_cons.mp hu with rfl | huL
                    · rfl
                    · exact hL u huL
                  · rintro ⟨L, hL, hmem⟩
                    cases L with
                    | nil => simp at hL
                    | cons u us =>
                      have hu : u = [.a, .b, .b] := hmem u List.mem_cons_self
                      subst hu
                      simp only [List.flatten_cons, List.cons_append, List.nil_append,
                        List.cons.injEq, true_and] at hL
                      exact ⟨us, hL, fun v hv => hmem v (List.mem_cons_of_mem _ hv)⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  exact haux w.length w le_rfl

private theorem isRegular_abStar_add_abbStar :
    (KStar.kstar ({[.a, .b]} : Language Alpha2) +
      KStar.kstar ({[.a, .b, .b]} : Language Alpha2)).IsRegular :=
  Language.IsRegular.add
    ⟨Q3, inferInstance, dfaABStar, dfaABStar_accepts⟩
    ⟨Q4, inferInstance, dfaABBStar, dfaABBStar_accepts⟩

private theorem commutativeClosure_abStar_add_abbStar :
    commutativeClosure
      (KStar.kstar ({[.a, .b]} : Language Alpha2) +
        KStar.kstar ({[.a, .b, .b]} : Language Alpha2)) = langLvee := by
  have hab_cnt : ∀ u ∈ KStar.kstar ({[.a, .b]} : Language Alpha2),
      u.count .a = u.count .b := by
    intro u hu
    rw [Language.mem_kstar] at hu
    obtain ⟨L, rfl, hL⟩ := hu
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = [.a, .b] := hL x List.mem_cons_self
      subst hx
      have hih := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      simp [hih]
  have habb_cnt : ∀ u ∈ KStar.kstar ({[.a, .b, .b]} : Language Alpha2),
      2 * u.count .a = u.count .b := by
    intro u hu
    rw [Language.mem_kstar] at hu
    obtain ⟨L, rfl, hL⟩ := hu
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = [.a, .b, .b] := hL x List.mem_cons_self
      subst hx
      have hih := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      have hab : (Alpha2.a == Alpha2.b) = false := rfl
      have hba : (Alpha2.b == Alpha2.a) = false := rfl
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.count_cons,
        beq_self_eq_true, hab, hba, ↓reduceIte, Bool.false_eq_true]
      omega
  have hex_ab : ∀ k : ℕ, ∃ u ∈ KStar.kstar ({[.a, .b]} : Language Alpha2),
      u.count .a = k ∧ u.count .b = k := by
    intro k
    refine ⟨(List.replicate k [Alpha2.a, .b]).flatten, ?_, ?_⟩
    · rw [Language.mem_kstar]
      exact ⟨List.replicate k [.a, .b], rfl, fun y hy => List.eq_of_mem_replicate hy⟩
    · induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
  have hex_abb : ∀ k : ℕ, ∃ u ∈ KStar.kstar ({[.a, .b, .b]} : Language Alpha2),
      u.count .a = k ∧ u.count .b = 2 * k := by
    intro k
    refine ⟨(List.replicate k [Alpha2.a, .b, .b]).flatten, ?_, ?_⟩
    · rw [Language.mem_kstar]
      exact ⟨List.replicate k [.a, .b, .b], rfl, fun y hy => List.eq_of_mem_replicate hy⟩
    · induction k with
      | zero => simp
      | succ k ih =>
        have hab : (Alpha2.a == Alpha2.b) = false := rfl
        have hba : (Alpha2.b == Alpha2.a) = false := rfl
        simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
          List.count_cons, beq_self_eq_true, hab, hba, ↓reduceIte, Bool.false_eq_true]
        omega
  ext w
  rw [mem_commutativeClosure_iff, mem_langLvee_iff]
  constructor
  · rintro ⟨u, hu, heq⟩
    rw [letterEquiv_iff] at heq
    rw [← heq .a, ← heq .b]
    rcases (Language.mem_add _ _ _).mp hu with h1 | h2
    · exact Or.inl (hab_cnt u h1)
    · exact Or.inr (habb_cnt u h2)
  · rintro (h1 | h2)
    · obtain ⟨u, hu, hua, hub⟩ := hex_ab (w.count .a)
      refine ⟨u, (Language.mem_add _ _ _).mpr (Or.inl hu), (letterEquiv_iff _ _).mpr fun x => ?_⟩
      cases x <;> omega
    · obtain ⟨u, hu, hua, hub⟩ := hex_abb (w.count .a)
      refine ⟨u, (Language.mem_add _ _ _).mpr (Or.inr hu), (letterEquiv_iff _ _).mpr fun x => ?_⟩
      cases x <;> omega

private def morph42 : Alpha4 → Alpha2
  | .a => .a
  | .b => .b
  | .c => .a
  | .d => .b

private theorem map_morph42_langDisjUnion4 :
    Language.map morph42 langDisjUnion4 = langLvee := by
  have hcnt : ∀ u : List Alpha4,
      (u.map morph42).count .a = u.count .a + u.count .c ∧
      (u.map morph42).count .b = u.count .b + u.count .d := by
    intro u
    induction u with
    | nil => simp
    | cons x xs ih =>
      cases x <;> simp [morph42, ih] <;> omega
  ext w
  rw [mem_language_map, mem_langLvee_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_langDisjUnion4_iff] at hu
    obtain ⟨ha, hb⟩ := hcnt u
    rcases hu with ⟨hc, hd, heq⟩ | ⟨ha0, hb0, heq⟩ <;> omega
  · rintro (h1 | h2)
    · let f₁ : Alpha2 → Alpha4 | .a => .a | .b => .b
      refine ⟨w.map f₁, ?_, ?_⟩
      · rw [mem_langDisjUnion4_iff]
        have hf : ∀ v : List Alpha2,
            (v.map f₁).count .a = v.count .a ∧ (v.map f₁).count .b = v.count .b ∧
            (v.map f₁).count .c = 0 ∧ (v.map f₁).count .d = 0 := by
          intro v; induction v with
          | nil => simp
          | cons x xs ih => cases x <;> simp [f₁, ih]
        obtain ⟨ha, hb, hc, hd⟩ := hf w
        exact Or.inl ⟨hc, hd, by omega⟩
      · rw [List.map_map]
        have hcomp : morph42 ∘ f₁ = id := by funext x; cases x <;> rfl
        rw [hcomp, List.map_id]
    · let f₂ : Alpha2 → Alpha4 | .a => .c | .b => .d
      refine ⟨w.map f₂, ?_, ?_⟩
      · rw [mem_langDisjUnion4_iff]
        have hf : ∀ v : List Alpha2,
            (v.map f₂).count .a = 0 ∧ (v.map f₂).count .b = 0 ∧
            (v.map f₂).count .c = v.count .a ∧ (v.map f₂).count .d = v.count .b := by
          intro v; induction v with
          | nil => simp
          | cons x xs ih => cases x <;> simp [f₂, ih]
        obtain ⟨ha, hb, hc, hd⟩ := hf w
        exact Or.inr ⟨ha, hb, by omega⟩
      · rw [List.map_map]
        have hcomp : morph42 ∘ f₂ = id := by funext x; cases x <;> rfl
        rw [hcomp, List.map_id]

private theorem langEq_add_langTwoEq : langEq + langTwoEq = langLvee := by
  ext w
  rw [Language.mem_add, mem_langEq_iff, mem_langTwoEq_iff, mem_langLvee_iff]

/-- Corollary `CorUnion` (`main.tex:987-992`): `L(RDFAwtl)` is not closed under union,
intersection with regular sets, alphabetic morphisms, or commutative closure. -/
theorem cor_union_nonclosure :
    (∃ L₁ L₂ : Language Alpha2,
      IsRDFAwtlLang L₁ ∧ IsRDFAwtlLang L₂ ∧ ¬ IsRDFAwtlLang (L₁ + L₂)) ∧
    (∃ L R : Language Alpha2,
      IsRDFAwtlLang L ∧ R.IsRegular ∧ ¬ IsRDFAwtlLang (L ⊓ R)) ∧
    (∃ (f : Alpha4 → Alpha2) (L : Language Alpha4),
      IsRDFAwtlLang L ∧ ¬ IsRDFAwtlLang (Language.map f L)) ∧
    (∃ L : Language Alpha2,
      IsRDFAwtlLang L ∧ ¬ IsRDFAwtlLang (commutativeClosure L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨langEq, langTwoEq,
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langEq,
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langTwoEq,
      langEq_add_langTwoEq ▸ not_isRDFAwtlLang_langLvee⟩
  · refine ⟨langEq,
      KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2),
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langEq,
      isRegular_aStar_mul_bStar, ?_⟩
    rw [langEq_inf_aStar_bStar]
    intro h
    rw [isRDFAwtlLang_iff] at h
    obtain ⟨Q, _, A, _, hlang⟩ := h
    have hrn : IsRNFAwtlLang langAnBn := hlang ▸ isRNFAwtlLang_of_finite A
    exact not_isNFAwtlLang_langAnBn ((isRNFAwtlLang_iff_isNFAwtlLang _).mp hrn)
  · exact ⟨morph42, langDisjUnion4,
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langDisjUnion4,
      map_morph42_langDisjUnion4 ▸ not_isRDFAwtlLang_langLvee⟩
  · exact ⟨KStar.kstar ({[.a, .b]} : Language Alpha2) +
        KStar.kstar ({[.a, .b, .b]} : Language Alpha2),
      isDFAwtlLang_subset_isRDFAwtlLang
        (isRegular_subset_isDFAwtlLang isRegular_abStar_add_abbStar),
      commutativeClosure_abStar_add_abbStar ▸ not_isRDFAwtlLang_langLvee⟩

/-! ### Shared `a`-prefix replay engine for Lemma 21 (`LemLc` (a) and (b)) -/

section Alpha3PrefixReplay

variable {Q : Type*}

private theorem steps_accept_iff_of_steps {α : Type*} {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : Config α Q} (h : A.Steps c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (A.steps_accept_iff_of_step hdet hstep)

/-- A computation prefix of an `RNFAwtl` over `Alpha3` that consists exclusively of `a`-reads and
universal-translucency sentinel resets (`τ(q) = Set.univ`), reducing the leading `a`-block from
`r₁` to `r₂`. -/
private inductive OnlyAReads (A : RNFAwtl Alpha3 Q) : Q → ℕ → Q → ℕ → Prop where
  | refl (q : Q) (r : ℕ) : OnlyAReads A q r q r
  | readA {q q' q₂ : Q} {r r₂ : ℕ} (ha : Alpha3.a ∉ A.tau q) (hq' : q' ∈ A.step q .a)
      (rest : OnlyAReads A q' r q₂ r₂) : OnlyAReads A q (r + 1) q₂ r₂
  | repeatAll {q q' q₂ : Q} {r r₂ : ℕ} {S : Set Q} (htau : A.tau q = Set.univ)
      (hend : A.endStep q = .states S) (hq' : q' ∈ S)
      (rest : OnlyAReads A q' r q₂ r₂) : OnlyAReads A q r q₂ r₂

private theorem OnlyAReads.le {A : RNFAwtl Alpha3 Q} {q₁ q₂ : Q} {r₁ r₂ : ℕ}
    (h : OnlyAReads A q₁ r₁ q₂ r₂) : r₂ ≤ r₁ := by
  induction h with
  | refl => exact le_rfl
  | readA _ _ _ ih => omega
  | repeatAll _ _ _ _ ih => exact ih

/-- Replay an `OnlyAReads` chain on any word `a^{(r₁ - r₂) + m} ++ v`. -/
private theorem OnlyAReads.replay {A : RNFAwtl Alpha3 Q} {q₁ q₂ : Q} {r₁ r₂ : ℕ}
    (h : OnlyAReads A q₁ r₁ q₂ r₂) (m : ℕ) (v : List Alpha3) :
    A.Steps (.running q₁ (List.replicate (r₁ - r₂ + m) .a ++ v))
      (.running q₂ (List.replicate m .a ++ v)) := by
  induction h with
  | refl => simp only [tsub_self, zero_add]; exact .refl
  | @readA q q' _ r r₂' ha hq' rest ih =>
    have hle := rest.le
    have heq : r + 1 - r₂' + m = (r - r₂' + m) + 1 := by omega
    rw [heq, List.replicate_succ, List.cons_append]
    exact Relation.ReflTransGen.head
      (.read (u := []) rfl (fun _ h => nomatch h) ha hq') ih
  | repeatAll htau hend hq' _ ih =>
    exact Relation.ReflTransGen.head
      (.repeatEnd (fun x _ => htau ▸ trivial) hend hq') ih

/-- Every intermediate `a`-count `k` (`r₂ ≤ k ≤ r₁`) is visited along an `OnlyAReads` chain. -/
private theorem OnlyAReads.split_at {A : RNFAwtl Alpha3 Q} {q₁ q₂ : Q} {r₁ r₂ : ℕ}
    (h : OnlyAReads A q₁ r₁ q₂ r₂) {k : ℕ} (hk1 : r₂ ≤ k) (hk2 : k ≤ r₁) :
    ∃ q, OnlyAReads A q₁ r₁ q k ∧ OnlyAReads A q k q₂ r₂ := by
  induction h with
  | refl q₀ r₀ =>
    have hkr : k = r₀ := by omega
    rw [hkr]
    exact ⟨q₀, .refl q₀ r₀, .refl q₀ r₀⟩
  | @readA q q' q₂' r r₂' ha hq' rest ih =>
    by_cases hkr : k = r + 1
    · subst hkr
      exact ⟨q, .refl q (r + 1), .readA ha hq' rest⟩
    · obtain ⟨p, hp1, hp2⟩ := ih hk1 (by omega)
      exact ⟨p, .readA ha hq' hp1, hp2⟩
  | repeatAll htau hend hq' _ ih =>
    obtain ⟨p, hp1, hp2⟩ := ih hk1 hk2
    exact ⟨p, .repeatAll htau hend hq' hp1, hp2⟩

/-- From an accepting run on `a^r b^n c` (`1 ≤ n`, `r₀ ≤ r`), either we reach a state `q₁` at
some `r₁ ≥ r₀` where `a ∈ τ(q₁)` and `¬(b ∈ τ(q₁) ∧ c ∈ τ(q₁))`, or we reach `r₀` using only
`a`-reads and universal `repeatEnd`s. -/
private theorem extract_onlyAReads_or_stop {A : RNFAwtl Alpha3 Q} (hacc : A.AcceptsOnlyOnEmpty)
    {n r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∀ c₁ c₂, A.Steps c₁ c₂ →
      ∀ q r, c₁ = .running q (List.replicate r .a ++ List.replicate n .b ++ [.c]) →
        c₂ = .accept → r₀ ≤ r →
        (∃ q₁ r₁, r₀ ≤ r₁ ∧ OnlyAReads A q r q₁ r₁ ∧
          Alpha3.a ∈ A.tau q₁ ∧ ¬ (Alpha3.b ∈ A.tau q₁ ∧ Alpha3.c ∈ A.tau q₁) ∧
          A.Steps (.running q₁ (List.replicate r₁ .a ++ List.replicate n .b ++ [.c])) .accept) ∨
        (∃ q₁, OnlyAReads A q r q₁ r₀ ∧
          A.Steps (.running q₁ (List.replicate r₀ .a ++ List.replicate n .b ++ [.c])) .accept) := by
  intro c₁ c₂ hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ h1 h2 _; rw [h1] at h2; cases h2
  | head h1 hr ih =>
    intro q r hc1 hc2 hge; subst hc1
    by_cases hstop : Alpha3.a ∈ A.tau q ∧ ¬ (Alpha3.b ∈ A.tau q ∧ Alpha3.c ∈ A.tau q)
    · exact Or.inl ⟨q, r, hge, .refl q r, hstop.1, hstop.2,
        Relation.ReflTransGen.head h1 (hc2 ▸ hr)⟩
    · by_cases ha : Alpha3.a ∈ A.tau q
      · have hbc : Alpha3.b ∈ A.tau q ∧ Alpha3.c ∈ A.tau q := by tauto
        have htau : A.tau q = Set.univ := by
          ext x; cases x <;> simp [ha, hbc.1, hbc.2]
        cases h1 with
        | read _ _ hnot _ => exact absurd (htau ▸ trivial) hnot
        | rejectLetter _ _ hnot _ => exact absurd (htau ▸ trivial) hnot
        | accept hw hend =>
          rw [RNFAwtl.acceptsOnlyOnEmpty_iff] at hacc
          have hemp := hacc q _ (.accept hw hend)
          simp at hemp
        | rejectEnd _ _ => exact absurd (hc2 ▸ hr) A.not_steps_reject_accept
        | repeatEnd _ hend hq' =>
          rcases ih _ r rfl hc2 hge with
            ⟨q₁, r₁, hr₁, hchain, ha₁, hbc₁, hacc₁⟩ | ⟨q₁, hchain, hacc₁⟩
          · exact Or.inl ⟨q₁, r₁, hr₁, .repeatAll htau hend hq' hchain, ha₁, hbc₁, hacc₁⟩
          · exact Or.inr ⟨q₁, .repeatAll htau hend hq' hchain, hacc₁⟩
      · by_cases hreq : r = r₀
        · rw [hreq] at h1 ⊢
          exact Or.inr ⟨q, .refl q r₀, Relation.ReflTransGen.head h1 (hc2 ▸ hr)⟩
        · have hr_pos : 1 ≤ r := by omega
          obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
          have hw_eq : List.replicate (r' + 1) Alpha3.a ++ List.replicate n .b ++ [.c] =
              [] ++ Alpha3.a :: (List.replicate r' .a ++ List.replicate n .b ++ [.c]) := by
            simp [List.replicate_succ]
          cases h1 with
          | @read _ q' _ u v x hw hu hx hq' =>
            obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hw_eq)
              hu hx (fun _ h => nomatch h) ha
            rcases ih q' r' (by simp) hc2 (by omega) with
              ⟨q₁, r₁, hr₁, hchain, ha₁, hbc₁, hacc₁⟩ | ⟨q₁, hchain, hacc₁⟩
            · exact Or.inl ⟨q₁, r₁, hr₁, .readA ha hq' hchain, ha₁, hbc₁, hacc₁⟩
            · exact Or.inr ⟨q₁, .readA ha hq' hchain, hacc₁⟩
          | rejectLetter _ _ _ _ => exact absurd (hc2 ▸ hr) A.not_steps_reject_accept
          | accept hw _ =>
            exact absurd (hw .a (by rw [hw_eq]; simp)) ha
          | rejectEnd _ _ => exact absurd (hc2 ▸ hr) A.not_steps_reject_accept
          | repeatEnd hw _ _ =>
            exact absurd (hw .a (by rw [hw_eq]; simp)) ha

/-- Master pumping-and-prefix lemma for `Alpha3` languages: if a normalized finite `RDFAwtl` `A`
accepts `a^n b^n c` (`n = |Q| + 2`) and rejects every `a^{n - j} b^n c` (`1 ≤ j ≤ |Q|`), then
there exist `i < |Q|` (so `n - i ≥ 2`) and a state `q₁` reached from `q₀` via `OnlyAReads` with
`a ∈ τ(q₁)`, `¬(b ∈ τ(q₁) ∧ c ∈ τ(q₁))`, and `(q₁, a^{n-i} b^n c) ⊢* Accept`. -/
private theorem exists_first_non_a_read [Fintype Q] {A : RNFAwtl Alpha3 Q}
    (hacc : A.AcceptsOnlyOnEmpty) {q₀ : Q} (hstart : A.start = {q₀})
    (hmem : List.replicate (Fintype.card Q + 2) Alpha3.a ++
      List.replicate (Fintype.card Q + 2) .b ++ [.c] ∈ A.language)
    (hnotmem : ∀ j, 1 ≤ j → j ≤ Fintype.card Q →
      List.replicate (Fintype.card Q + 2 - j) Alpha3.a ++
        List.replicate (Fintype.card Q + 2) .b ++ [.c] ∉ A.language) :
    ∃ (q₁ : Q) (i : ℕ), i < Fintype.card Q ∧
      OnlyAReads A q₀ (Fintype.card Q + 2) q₁ (Fintype.card Q + 2 - i) ∧
      Alpha3.a ∈ A.tau q₁ ∧ ¬ (Alpha3.b ∈ A.tau q₁ ∧ Alpha3.c ∈ A.tau q₁) ∧
      A.Steps (.running q₁
        (List.replicate (Fintype.card Q + 2 - i) .a ++
          List.replicate (Fintype.card Q + 2) .b ++ [.c])) .accept := by
  set m := Fintype.card Q
  set n := m + 2
  have hpump : ∀ q_stop, OnlyAReads A q₀ n q_stop 2 →
      A.Steps (.running q_stop (List.replicate 2 .a ++ List.replicate n .b ++ [.c])) .accept →
      False := by
    intro q_stop hchain hacc_stop
    have hex : ∀ k : Fin (m + 1),
        ∃ p, OnlyAReads A q₀ n p (n - k.1) ∧ OnlyAReads A p (n - k.1) q_stop 2 :=
      fun k => hchain.split_at (by omega) (by omega)
    choose f hf1 hf2 using hex
    obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [m])
    have hord : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    wlog hlt12 : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm hfeq.symm hord.symm (hord.resolve_left hlt12)
    set j := k₂.1 - k₁.1
    have hj1 : 1 ≤ j := by omega
    have hjm : j ≤ m := by omega
    have hstep1 := (hf1 k₁).replay (n - k₂.1) (List.replicate n .b ++ [.c])
    have heq1 : n - (n - k₁.1) + (n - k₂.1) = n - j := by omega
    rw [heq1] at hstep1
    have hstep2 := (hf2 k₂).replay 2 (List.replicate n .b ++ [.c])
    have heq2 : n - k₂.1 - 2 + 2 = n - k₂.1 := by omega
    rw [heq2, ← hfeq] at hstep2
    have hfull : A.Steps (.running q₀
        (List.replicate (n - j) .a ++ List.replicate n .b ++ [.c])) .accept := by
      simp only [List.append_assoc] at hstep1 hstep2 hacc_stop ⊢
      exact hstep1.trans (hstep2.trans hacc_stop)
    exact hnotmem j hj1 hjm ((RNFAwtl.mem_language_iff _ _).mpr ⟨q₀, by rw [hstart]; rfl, hfull⟩)
  rw [RNFAwtl.mem_language_iff, hstart] at hmem
  obtain ⟨q, hq, hsteps⟩ := hmem
  have hqe : q = q₀ := hq
  rw [hqe] at hsteps
  rcases extract_onlyAReads_or_stop hacc (n := n) (r₀ := 2) (by omega)
      _ _ hsteps q₀ n rfl rfl (by omega) with
    ⟨q₁, r₁, hr₁, hchain, ha₁, hbc₁, hacc₁⟩ | ⟨q_stop, hchain, hacc_stop⟩
  · have hle := hchain.le
    by_cases hlt : n - r₁ < m
    · have hr₁_eq : n - (n - r₁) = r₁ := by omega
      refine ⟨q₁, n - r₁, hlt, ?_, ha₁, hbc₁, ?_⟩
      · rwa [hr₁_eq]
      · rwa [hr₁_eq]
    · have hr12 : r₁ = 2 := by omega
      subst hr12
      exact absurd (hpump q₁ hchain hacc₁) id
  · exact absurd (hpump q_stop hchain hacc_stop) id

end Alpha3PrefixReplay

/-! ### Lemma 21 (a): `L_c ∉ L(RDFAwtl)` -/

/-- Lemma `LemLc` (a) (`main.tex:1125`): `L_c = {w c | w ∈ {a, b}*, |w|_a ≥ |w|_b}` is not
accepted by any `RDFAwtl`. -/
theorem not_isRDFAwtlLang_langLc : ¬ IsRDFAwtlLang langLc := by
  intro h
  rw [isRDFAwtlLang_iff] at h
  obtain ⟨Q₀, _, A₀, hdet₀, hlang₀⟩ := h
  obtain ⟨Q, _, A, hlangA, _, haccA, hdetA_of⟩ := A₀.exists_normalForm
  have hdetA := hdetA_of hdet₀
  have hlang : A.language = langLc := hlangA.trans hlang₀
  obtain ⟨q₀, hstart⟩ := hdetA.start_singleton
  set m := Fintype.card Q
  set n := m + 2
  have hab : (Alpha3.a == Alpha3.b) = false := rfl
  have hac : (Alpha3.a == Alpha3.c) = false := rfl
  have hba : (Alpha3.b == Alpha3.a) = false := rfl
  have hbc : (Alpha3.b == Alpha3.c) = false := rfl
  have hmem_anbnc : List.replicate n Alpha3.a ++ List.replicate n .b ++ [.c] ∈ A.language := by
    rw [hlang, mem_langLc_iff]
    exact ⟨List.replicate n .a ++ List.replicate n .b,
      by simp [List.count_append, List.count_replicate, hac, hbc],
      by simp [List.count_append, List.count_replicate, hab, hba], rfl⟩
  have hnotmem_short : ∀ j, 1 ≤ j → j ≤ m →
      List.replicate (n - j) Alpha3.a ++ List.replicate n .b ++ [.c] ∉ A.language := by
    intro j hj1 hjm hm'
    rw [hlang, mem_langLc_iff] at hm'
    obtain ⟨w, _, hle, hw⟩ := hm'
    have hweq : w = List.replicate (n - j) .a ++ List.replicate n .b :=
      (List.append_inj_left' hw rfl).symm
    subst hweq
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, hab, hba,
      ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hle
    omega
  obtain ⟨q₁, i, him, hchain, ha₁, hbc₁, hacc₁⟩ :=
    exists_first_non_a_read haccA hstart hmem_anbnc hnotmem_short
  have hni : 2 ≤ n - i := by omega
  have hprefix_n : ∀ v : List Alpha3,
      A.Steps (.running q₀ (List.replicate n .a ++ v))
        (.running q₁ (List.replicate (n - i) .a ++ v)) := by
    intro v
    have h := hchain.replay (n - i) v
    have heq : n - (n - i) + (n - i) = n := by omega
    rwa [heq] at h
  have hprefix_i : ∀ v : List Alpha3,
      A.Steps (.running q₀ (List.replicate i .a ++ v)) (.running q₁ v) := by
    intro v
    have h := hchain.replay 0 v
    have heq : n - (n - i) + 0 = i := by omega
    rw [heq] at h
    simpa using h
  by_cases hb₁ : Alpha3.b ∈ A.tau q₁
  · have hc₁ : Alpha3.c ∉ A.tau q₁ := fun hc => hbc₁ ⟨hb₁, hc⟩
    have hsplit : List.replicate (n - i) Alpha3.a ++ List.replicate n .b ++ [.c] =
        (List.replicate (n - i) .a ++ List.replicate n .b) ++ Alpha3.c :: [] := rfl
    have htau_ab : ∀ x ∈ List.replicate (n - i) Alpha3.a ++ List.replicate n .b,
        x ∈ A.tau q₁ := by
      intro x hx
      rcases List.mem_append.mp hx with hxa | hxb
      · rw [List.eq_of_mem_replicate hxa]; exact ha₁
      · rw [List.eq_of_mem_replicate hxb]; exact hb₁
    rcases Relation.ReflTransGen.cases_head hacc₁ with heq | ⟨c', hstep, hrest⟩
    · cases heq
    · cases hstep with
      | @read _ q' _ u v x hw hu hx hq' =>
        obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hsplit)
          hu hx htau_ab hc₁
        have hstep_c : A.Step
            (.running q₁ (.c :: (List.replicate (n - i) .a ++ List.replicate n .b)))
            (.running q' (List.replicate (n - i) .a ++ List.replicate n .b)) :=
          .read (u := []) rfl (fun _ h => nomatch h) hc₁ hq'
        have hbad : List.replicate i Alpha3.a ++
            (Alpha3.c :: (List.replicate (n - i) Alpha3.a ++ List.replicate n Alpha3.b)) ∈
              A.language := by
          rw [RNFAwtl.mem_language_iff, hstart]
          refine ⟨q₀, rfl, (hprefix_i _).trans (Relation.ReflTransGen.head hstep_c ?_)⟩
          simpa using hrest
        rw [hlang, mem_langLc_iff] at hbad
        obtain ⟨w, _, _, hweq⟩ := hbad
        have hlast := congrArg List.getLast? hweq
        obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
        have hlast_l : (List.replicate i Alpha3.a ++
            (Alpha3.c :: (List.replicate (n - i) Alpha3.a ++ List.replicate n Alpha3.b))).getLast? =
            some Alpha3.b := by
          have hform : List.replicate i Alpha3.a ++
              (Alpha3.c :: (List.replicate (n - i) Alpha3.a ++ List.replicate n Alpha3.b)) =
              (List.replicate i Alpha3.a ++
                (Alpha3.c :: (List.replicate (n - i) Alpha3.a ++ List.replicate n' Alpha3.b))) ++
                [Alpha3.b] := by
            rw [hn', List.replicate_succ']
            simp [List.append_assoc]
          rw [hform]
          exact List.getLast?_concat
        have hlast_r : (w ++ [Alpha3.c]).getLast? = some Alpha3.c := by simp
        rw [hlast_l, hlast_r] at hlast
        cases hlast
      | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
      | accept hw _ => exact absurd (hw .c (by simp)) hc₁
      | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
      | repeatEnd hw _ _ => exact absurd (hw .c (by simp)) hc₁
  · by_cases hc₁ : Alpha3.c ∈ A.tau q₁
    · have hmem_abc : List.replicate n Alpha3.a ++ [.b, .c] ∈ A.language := by
        rw [hlang, mem_langLc_iff]
        refine ⟨List.replicate n .a ++ [.b],
          by simp [List.count_append, List.count_replicate, hac],
          by simp [List.count_append, List.count_replicate, hab]; omega,
          by simp [List.append_assoc]⟩
      rw [RNFAwtl.mem_language_iff, hstart] at hmem_abc
      obtain ⟨q, hq, hs_abc⟩ := hmem_abc
      have hqe : q = q₀ := hq
      rw [hqe] at hs_abc
      have hs_q1 := (steps_accept_iff_of_steps hdetA (hprefix_n [.b, .c])).mp hs_abc
      rcases Relation.ReflTransGen.cases_head hs_q1 with heq | ⟨c', hstep, hrest⟩
      · cases heq
      · cases hstep with
        | @read _ q₂ _ u v x hw hu hx hq₂ =>
          have hsp : List.replicate (n - i) Alpha3.a ++ [.b, .c] =
              List.replicate (n - i) .a ++ Alpha3.b :: [.c] := rfl
          obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hsp)
            hu hx (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact ha₁) hb₁
          have hstep_cb : A.Step (.running q₁ (List.replicate (n - i) .a ++ [.c, .b]))
              (.running q₂ (List.replicate (n - i) .a ++ [.c])) := by
            have hsp2 : List.replicate (n - i) Alpha3.a ++ [.c, .b] =
                (List.replicate (n - i) .a ++ [.c]) ++ Alpha3.b :: [] := by
              simp [List.append_assoc]
            have htau2 : ∀ y ∈ List.replicate (n - i) Alpha3.a ++ [.c], y ∈ A.tau q₁ := by
              intro y hy
              rcases List.mem_append.mp hy with hya | hyc
              · rw [List.eq_of_mem_replicate hya]; exact ha₁
              · rw [List.mem_singleton.mp hyc]; exact hc₁
            simpa using RNFAwtl.Step.read hsp2 htau2 hb₁ hq₂
          have hbad : List.replicate n Alpha3.a ++ [.c, .b] ∈ A.language := by
            rw [RNFAwtl.mem_language_iff, hstart]
            exact ⟨q₀, rfl, (hprefix_n [.c, .b]).trans (Relation.ReflTransGen.head hstep_cb hrest)⟩
          rw [hlang, mem_langLc_iff] at hbad
          obtain ⟨w, _, _, hweq⟩ := hbad
          have hlast := congrArg List.getLast? hweq
          simp at hlast
        | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
        | accept hw _ => exact absurd (hw .b (by simp)) hb₁
        | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
        | repeatEnd hw _ _ => exact absurd (hw .b (by simp)) hb₁
    · have hmem_ac : List.replicate n Alpha3.a ++ [.c] ∈ A.language := by
        rw [hlang, mem_langLc_iff]
        exact ⟨List.replicate n .a, by simp [List.count_replicate, hac],
          by simp [List.count_replicate, hab], rfl⟩
      rw [RNFAwtl.mem_language_iff, hstart] at hmem_ac
      obtain ⟨q, hq, hs_ac⟩ := hmem_ac
      have hqe : q = q₀ := hq
      rw [hqe] at hs_ac
      have hs_q1 := (steps_accept_iff_of_steps hdetA (hprefix_n [.c])).mp hs_ac
      rcases Relation.ReflTransGen.cases_head hs_q1 with heq | ⟨c', hstep, hrest⟩
      · cases heq
      · cases hstep with
        | @read _ q' _ u v x hw hu hx hq' =>
          have hsp : List.replicate (n - i) Alpha3.a ++ [.c] =
              List.replicate (n - i) .a ++ Alpha3.c :: [] := rfl
          obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hsp)
            hu hx (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact ha₁) hc₁
          have hstep_c : A.Step (.running q₁ (.c :: List.replicate (n - i) .a))
              (.running q' (List.replicate (n - i) .a)) :=
            .read (u := []) rfl (fun _ h => nomatch h) hc₁ hq'
          have hbad : List.replicate i Alpha3.a ++ (Alpha3.c :: List.replicate (n - i) Alpha3.a) ∈
              A.language := by
            rw [RNFAwtl.mem_language_iff, hstart]
            refine ⟨q₀, rfl, (hprefix_i _).trans (Relation.ReflTransGen.head hstep_c ?_)⟩
            simpa using hrest
          rw [hlang, mem_langLc_iff] at hbad
          obtain ⟨w, _, _, hweq⟩ := hbad
          have hlast := congrArg List.getLast? hweq
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n - i by omega)
          have hlast_l : (List.replicate i Alpha3.a ++
              (Alpha3.c :: List.replicate (n - i) Alpha3.a)).getLast? = some Alpha3.a := by
            have hform : List.replicate i Alpha3.a ++
                (Alpha3.c :: List.replicate (n - i) Alpha3.a) =
                (List.replicate i Alpha3.a ++ (Alpha3.c :: List.replicate k Alpha3.a)) ++
                  [Alpha3.a] := by
              rw [hk, List.replicate_succ']
              simp [List.append_assoc]
            rw [hform]
            exact List.getLast?_concat
          have hlast_r : (w ++ [Alpha3.c]).getLast? = some Alpha3.c := by simp
          rw [hlast_l, hlast_r] at hlast
          cases hlast
        | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
        | accept hw _ => exact absurd (hw .c (by simp)) hc₁
        | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
        | repeatEnd hw _ _ => exact absurd (hw .c (by simp)) hc₁

/-! ### Lemma 21 (b): `(L_c^R)⁺ ∉ L(RDFAwtl)` and `(L_c^R)* ∉ L(RDFAwtl)` -/

/-- Uniqueness of splitting at the last occurrence of a sentinel letter `c`. -/
private theorem split_last_unique {α : Type*} {c : α} {p₁ p₂ s₁ s₂ : List α}
    (heq : p₁ ++ c :: s₁ = p₂ ++ c :: s₂) (hs₁ : c ∉ s₁) (hs₂ : c ∉ s₂) :
    p₁ = p₂ ∧ s₁ = s₂ := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hrev
  have h1 : ∀ x ∈ s₁.reverse, x ∈ ({c}ᶜ : Set α) := fun x hx hxc =>
    hs₁ (by rw [Set.mem_singleton_iff.mp hxc] at hx; exact List.mem_reverse.mp hx)
  have h2 : ∀ x ∈ s₂.reverse, x ∈ ({c}ᶜ : Set α) := fun x hx hxc =>
    hs₂ (by rw [Set.mem_singleton_iff.mp hxc] at hx; exact List.mem_reverse.mp hx)
  have hc : c ∉ ({c}ᶜ : Set α) := fun h => h rfl
  obtain ⟨hsrev, _, hprev⟩ := split_translucent_unique hrev h1 hc h2 hc
  exact ⟨List.reverse_injective hprev, List.reverse_injective hsrev⟩

/-- Structural decomposition of `(L_c^R)⁺` at its last occurrence of `c`. -/
private theorem kleenePlus_langLcRev_split_last {u v : List Alpha3}
    (hmem : u ++ Alpha3.c :: v ∈ kleenePlus langLcRev) (hv : v.count .c = 0) :
    v.count .b ≤ v.count .a ∧ (u ≠ [] → u ∈ kleenePlus langLcRev) := by
  rw [mem_kleenePlus_iff] at hmem
  obtain ⟨xs, hne, hflat, hxs⟩ := hmem
  cases xs using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs' y =>
    have hy : y ∈ langLcRev := hxs y (by simp)
    rw [mem_langLcRev_iff] at hy
    obtain ⟨w, hwc, hwle, rfl⟩ := hy
    simp only [List.flatten_concat] at hflat
    have hnot_v : Alpha3.c ∉ v := fun h => by
      have := List.count_pos_iff.mpr h; omega
    have hnot_w : Alpha3.c ∉ w := fun h => by
      have := List.count_pos_iff.mpr h; omega
    obtain ⟨hu_eq, hv_eq⟩ := split_last_unique hflat hnot_v hnot_w
    subst hv_eq
    refine ⟨hwle, fun hu_ne => ?_⟩
    rw [mem_kleenePlus_iff]
    refine ⟨xs', ?_, hu_eq, fun z hz => hxs z (by simp [hz])⟩
    intro hxs0; rw [hxs0] at hu_eq; exact hu_ne hu_eq

private theorem leftQuotient_c_kstar_eq_kleenePlus :
    (KStar.kstar langLcRev).leftQuotient [.c] = (kleenePlus langLcRev).leftQuotient [.c] := by
  ext w
  simp only [Language.mem_leftQuotient, List.singleton_append, Language.mem_kstar,
    mem_kleenePlus_iff]
  constructor
  · rintro ⟨xs, hflat, hxs⟩
    refine ⟨xs, ?_, hflat, hxs⟩
    intro hnil; rw [hnil] at hflat; simp at hflat
  · rintro ⟨xs, _, hflat, hxs⟩
    exact ⟨xs, hflat, hxs⟩

/-- Key helper for Lemma `LemLc` (b): the left quotient `c ⁻¹ (L_c^R)⁺` is not in `L(RDFAwtl)`. -/
private theorem not_isRDFAwtlLang_leftQuotient_c_kleenePlus_langLcRev :
    ¬ IsRDFAwtlLang ((kleenePlus langLcRev).leftQuotient [.c]) := by
  intro h
  rw [isRDFAwtlLang_iff] at h
  obtain ⟨Q₀, _, A₀, hdet₀, hlang₀⟩ := h
  obtain ⟨Q, _, A, hlangA, _, haccA, hdetA_of⟩ := A₀.exists_normalForm
  have hdetA := hdetA_of hdet₀
  have hlang : A.language = (kleenePlus langLcRev).leftQuotient [.c] := hlangA.trans hlang₀
  obtain ⟨q₀, hstart⟩ := hdetA.start_singleton
  set m := Fintype.card Q
  set n := m + 2
  have hab : (Alpha3.a == Alpha3.b) = false := rfl
  have hac : (Alpha3.a == Alpha3.c) = false := rfl
  have hba : (Alpha3.b == Alpha3.a) = false := rfl
  have hbc : (Alpha3.b == Alpha3.c) = false := rfl
  have hmem_L : ∀ w₁ w₂ : List Alpha3,
      w₁.count .c = 0 → w₁.count .b ≤ w₁.count .a →
      w₂.count .c = 0 → w₂.count .b ≤ w₂.count .a →
      w₁ ++ .c :: w₂ ∈ A.language := by
    intro w₁ w₂ h1c h1le h2c h2le
    rw [hlang, Language.mem_leftQuotient, mem_kleenePlus_iff]
    refine ⟨[.c :: w₁, .c :: w₂], List.cons_ne_nil _ _, by simp, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy2
    · exact (mem_langLcRev_iff _).mpr ⟨w₁, h1c, h1le, rfl⟩
    · rw [List.mem_singleton.mp hy2]
      exact (mem_langLcRev_iff _).mpr ⟨w₂, h2c, h2le, rfl⟩
  have hmem_anbnc : List.replicate n Alpha3.a ++ List.replicate n .b ++ [.c] ∈ A.language :=
    hmem_L (List.replicate n .a ++ List.replicate n .b) []
      (by simp [List.count_append, List.count_replicate, hac, hbc])
      (by simp [List.count_append, List.count_replicate, hab, hba]) rfl le_rfl
  have hnotmem_short : ∀ j, 1 ≤ j → j ≤ m →
      List.replicate (n - j) Alpha3.a ++ List.replicate n .b ++ [.c] ∉ A.language := by
    intro j hj1 hjm hm'
    rw [hlang, Language.mem_leftQuotient] at hm'
    have hm1 : (.c :: (List.replicate (n - j) Alpha3.a ++ List.replicate n .b)) ++
        Alpha3.c :: [] ∈ kleenePlus langLcRev := by
      simpa [List.append_assoc] using hm'
    have hpre := (kleenePlus_langLcRev_split_last hm1 rfl).2 (List.cons_ne_nil _ _)
    have hm2 : ([] ++ Alpha3.c :: (List.replicate (n - j) Alpha3.a ++ List.replicate n .b)) ∈
        kleenePlus langLcRev := hpre
    have hle := (kleenePlus_langLcRev_split_last hm2
      (by simp [List.count_append, List.count_replicate, hac, hbc])).1
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, hab, hba,
      ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hle
    omega
  obtain ⟨q₁, i, him, hchain, ha₁, hbc₁, hacc₁⟩ :=
    exists_first_non_a_read haccA hstart hmem_anbnc hnotmem_short
  have hni : 2 ≤ n - i := by omega
  have hprefix_n : ∀ v : List Alpha3,
      A.Steps (.running q₀ (List.replicate n .a ++ v))
        (.running q₁ (List.replicate (n - i) .a ++ v)) := by
    intro v
    have h := hchain.replay (n - i) v
    have heq : n - (n - i) + (n - i) = n := by omega
    rwa [heq] at h
  have hprefix_i : ∀ v : List Alpha3,
      A.Steps (.running q₀ (List.replicate i .a ++ v)) (.running q₁ v) := by
    intro v
    have h := hchain.replay 0 v
    have heq : n - (n - i) + 0 = i := by omega
    rw [heq] at h
    simpa using h
  by_cases hb₁ : Alpha3.b ∈ A.tau q₁
  · have hc₁ : Alpha3.c ∉ A.tau q₁ := fun hc => hbc₁ ⟨hb₁, hc⟩
    have hsplit : List.replicate (n - i) Alpha3.a ++ List.replicate n .b ++ [.c] =
        (List.replicate (n - i) .a ++ List.replicate n .b) ++ Alpha3.c :: [] := rfl
    have htau_ab : ∀ x ∈ List.replicate (n - i) Alpha3.a ++ List.replicate n .b,
        x ∈ A.tau q₁ := by
      intro x hx
      rcases List.mem_append.mp hx with hxa | hxb
      · rw [List.eq_of_mem_replicate hxa]; exact ha₁
      · rw [List.eq_of_mem_replicate hxb]; exact hb₁
    rcases Relation.ReflTransGen.cases_head hacc₁ with heq | ⟨c', hstep, hrest⟩
    · cases heq
    · cases hstep with
      | @read _ q' _ u v x hw hu hx hq' =>
        obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hsplit)
          hu hx htau_ab hc₁
        by_cases hi0 : i = 0
        · subst hi0
          have hmem_cba : [Alpha3.c, .b, .a] ∈ A.language :=
            hmem_L [] [.b, .a] rfl le_rfl (by simp) (by simp)
          rw [RNFAwtl.mem_language_iff, hstart] at hmem_cba
          obtain ⟨q, hq, hs_cba⟩ := hmem_cba
          have hqe : q = q₀ := hq
          rw [hqe] at hs_cba
          have hpre_cba : A.Steps (.running q₀ [.c, .b, .a]) (.running q₁ [.c, .b, .a]) := by
            simpa using hprefix_i [.c, .b, .a]
          have hs_q1 := (steps_accept_iff_of_steps hdetA hpre_cba).mp hs_cba
          have hst1 : A.Step (.running q₁ [.c, .b, .a]) (.running q' [.b, .a]) :=
            .read (u := []) rfl (fun _ h => nomatch h) hc₁ hq'
          have hq'_acc := (A.steps_accept_iff_of_step hdetA hst1).mp hs_q1
          have hst2 : A.Step (.running q₁ [.b, .c, .a]) (.running q' [.b, .a]) :=
            .read (u := [Alpha3.b]) (a := Alpha3.c) (v := [Alpha3.a]) rfl
              (fun y hy => by rw [List.mem_singleton.mp hy]; exact hb₁) hc₁ hq'
          have hpre_bca : A.Steps (.running q₀ [.b, .c, .a]) (.running q₁ [.b, .c, .a]) := by
            simpa using hprefix_i [.b, .c, .a]
          have hbad : [Alpha3.b, .c, .a] ∈ A.language := by
            rw [RNFAwtl.mem_language_iff, hstart]
            exact ⟨q₀, rfl, hpre_bca.trans (Relation.ReflTransGen.head hst2 hq'_acc)⟩
          rw [hlang, Language.mem_leftQuotient] at hbad
          have hbad' : [Alpha3.c, .b] ++ Alpha3.c :: [.a] ∈ kleenePlus langLcRev := by
            simpa using hbad
          have hpre := (kleenePlus_langLcRev_split_last hbad' (by simp)).2 (by simp)
          have hle := (kleenePlus_langLcRev_split_last (u := []) (v := [.b]) hpre (by simp)).1
          simp at hle
        · have hstep_c : A.Step
              (.running q₁ (.c :: (List.replicate (n - i) .a ++ List.replicate n .b)))
              (.running q' (List.replicate (n - i) .a ++ List.replicate n .b)) :=
            .read (u := []) rfl (fun _ h => nomatch h) hc₁ hq'
          have hbad : List.replicate i Alpha3.a ++
              (.c :: (List.replicate (n - i) .a ++ List.replicate n .b)) ∈ A.language := by
            rw [RNFAwtl.mem_language_iff, hstart]
            refine ⟨q₀, rfl, (hprefix_i _).trans (Relation.ReflTransGen.head hstep_c ?_)⟩
            simpa using hrest
          rw [hlang, Language.mem_leftQuotient] at hbad
          have hbad' : (.c :: List.replicate i Alpha3.a) ++
              Alpha3.c :: (List.replicate (n - i) .a ++ List.replicate n .b) ∈
                kleenePlus langLcRev := by
            simpa [List.append_assoc] using hbad
          have hle := (kleenePlus_langLcRev_split_last hbad'
            (by simp [List.count_append, List.count_replicate, hac, hbc])).1
          simp only [List.count_append, List.count_replicate, beq_self_eq_true, hab, hba,
            ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hle
          omega
      | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
      | accept hw _ => exact absurd (hw .c (by simp)) hc₁
      | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
      | repeatEnd hw _ _ => exact absurd (hw .c (by simp)) hc₁
  · by_cases hc₁ : Alpha3.c ∈ A.tau q₁
    · have hmem_abc : List.replicate n Alpha3.a ++ [.b, .c] ∈ A.language := by
        have hL := hmem_L (List.replicate n .a ++ [.b]) []
          (by simp [List.count_append, List.count_replicate, hac])
          (by simp [List.count_append, List.count_replicate, hab]; omega) rfl le_rfl
        simpa [List.append_assoc] using hL
      rw [RNFAwtl.mem_language_iff, hstart] at hmem_abc
      obtain ⟨q, hq, hs_abc⟩ := hmem_abc
      have hqe : q = q₀ := hq
      rw [hqe] at hs_abc
      have hs_q1 := (steps_accept_iff_of_steps hdetA (hprefix_n [.b, .c])).mp hs_abc
      rcases Relation.ReflTransGen.cases_head hs_q1 with heq | ⟨c', hstep, hrest⟩
      · cases heq
      · cases hstep with
        | @read _ q₂ _ u v x hw hu hx hq₂ =>
          have hsp : List.replicate (n - i) Alpha3.a ++ [.b, .c] =
              List.replicate (n - i) .a ++ Alpha3.b :: [.c] := rfl
          obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hsp)
            hu hx (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact ha₁) hb₁
          have hstep_cb : A.Step (.running q₁ (List.replicate (n - i) .a ++ [.c, .b]))
              (.running q₂ (List.replicate (n - i) .a ++ [.c])) := by
            have hsp2 : List.replicate (n - i) Alpha3.a ++ [.c, .b] =
                (List.replicate (n - i) .a ++ [.c]) ++ Alpha3.b :: [] := by
              simp [List.append_assoc]
            have htau2 : ∀ y ∈ List.replicate (n - i) Alpha3.a ++ [.c], y ∈ A.tau q₁ := by
              intro y hy
              rcases List.mem_append.mp hy with hya | hyc
              · rw [List.eq_of_mem_replicate hya]; exact ha₁
              · rw [List.mem_singleton.mp hyc]; exact hc₁
            simpa using RNFAwtl.Step.read hsp2 htau2 hb₁ hq₂
          have hbad : List.replicate n Alpha3.a ++ [.c, .b] ∈ A.language := by
            rw [RNFAwtl.mem_language_iff, hstart]
            exact ⟨q₀, rfl, (hprefix_n [.c, .b]).trans (Relation.ReflTransGen.head hstep_cb hrest)⟩
          rw [hlang, Language.mem_leftQuotient] at hbad
          have hbad' : (.c :: List.replicate n Alpha3.a) ++ Alpha3.c :: [.b] ∈
              kleenePlus langLcRev := by
            simpa [List.append_assoc] using hbad
          have hle := (kleenePlus_langLcRev_split_last hbad' (by simp)).1
          simp at hle
        | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
        | accept hw _ => exact absurd (hw .b (by simp)) hb₁
        | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
        | repeatEnd hw _ _ => exact absurd (hw .b (by simp)) hb₁
    · have hmem_good : List.replicate i Alpha3.a ++
          (.c :: (List.replicate (n - i) .a ++ [.b])) ∈ A.language :=
        hmem_L (List.replicate i .a) (List.replicate (n - i) .a ++ [.b])
          (by simp [List.count_replicate, hac])
          (by simp [List.count_replicate, hab])
          (by simp [List.count_append, List.count_replicate, hac])
          (by simp [List.count_append, List.count_replicate, hab]; omega)
      rw [RNFAwtl.mem_language_iff, hstart] at hmem_good
      obtain ⟨q, hq, hs_good⟩ := hmem_good
      have hqe : q = q₀ := hq
      rw [hqe] at hs_good
      have hs_q1 := (steps_accept_iff_of_steps hdetA (hprefix_i _)).mp hs_good
      rcases Relation.ReflTransGen.cases_head hs_q1 with heq | ⟨c', hstep, hrest⟩
      · cases heq
      · cases hstep with
        | @read _ q' _ u v x hw hu hx hq' =>
          have hsp : Alpha3.c :: (List.replicate (n - i) .a ++ [.b]) =
              [] ++ Alpha3.c :: (List.replicate (n - i) .a ++ [.b]) := rfl
          obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw.symm.trans hsp)
            hu hx (fun _ h => nomatch h) hc₁
          have hstep_cb : A.Step (.running q₁ (List.replicate (n - i) .a ++ [.c, .b]))
              (.running q' (List.replicate (n - i) .a ++ [.b])) := by
            have hsp2 : List.replicate (n - i) Alpha3.a ++ [.c, .b] =
                List.replicate (n - i) .a ++ Alpha3.c :: [.b] := rfl
            exact .read hsp2 (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact ha₁) hc₁ hq'
          have hbad : List.replicate n Alpha3.a ++ [.c, .b] ∈ A.language := by
            rw [RNFAwtl.mem_language_iff, hstart]
            refine ⟨q₀, rfl, (hprefix_n [.c, .b]).trans (Relation.ReflTransGen.head hstep_cb ?_)⟩
            simpa using hrest
          rw [hlang, Language.mem_leftQuotient] at hbad
          have hbad' : (.c :: List.replicate n Alpha3.a) ++ Alpha3.c :: [.b] ∈
              kleenePlus langLcRev := by
            simpa [List.append_assoc] using hbad
          have hle := (kleenePlus_langLcRev_split_last hbad' (by simp)).1
          simp at hle
        | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
        | accept hw _ => exact absurd (hw .c List.mem_cons_self) hc₁
        | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
        | repeatEnd hw _ _ => exact absurd (hw .c List.mem_cons_self) hc₁

/-- Lemma `LemLc` (b), Kleene plus (`main.tex:1126`): `(L_c^R)⁺ ∉ L(RDFAwtl)`. -/
theorem not_isRDFAwtlLang_kleenePlus_langLcRev :
    ¬ IsRDFAwtlLang (kleenePlus langLcRev) := fun h =>
  not_isRDFAwtlLang_leftQuotient_c_kleenePlus_langLcRev (isRDFAwtlLang_leftQuotient h [.c])

/-- Lemma `LemLc` (b), Kleene star (`main.tex:1126`): `(L_c^R)* ∉ L(RDFAwtl)`. -/
theorem not_isRDFAwtlLang_kstar_langLcRev :
    ¬ IsRDFAwtlLang (KStar.kstar langLcRev) := fun h =>
  not_isRDFAwtlLang_leftQuotient_c_kleenePlus_langLcRev
    (leftQuotient_c_kstar_eq_kleenePlus ▸ isRDFAwtlLang_leftQuotient h [.c])

end Papers.arxiv_2409_06975

end

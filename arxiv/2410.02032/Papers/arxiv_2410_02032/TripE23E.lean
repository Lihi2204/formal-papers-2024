module

public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs

import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Complexity Setup for the `T(e, 23, e)` TRIP Map

Section 10 of Garrity–Osterman (`arXiv:2410.02032`), under standard Lean axioms: Farey, Gauss,
and double-Gauss substitutions (`tripSubst0E23E`, `tripSubst1E23E`, `gaussSubstE23E`,
`doubleGaussSubstE23E`), coding languages (`doubleGaussLangE23E`, `doubleGaussLang0E23E`,
`singleGaussSeqE23E`), `prop:e-23-e-ante` (`existsUnique_ante_doubleGaussLang0E23E`),
`prop:e-23-e-bispecial-a-b` (`prop_e23e_bispecial_a_b`), and `prop:e-23-e-extension`
(`leftExtMapE23E`, `rightExtMapE23E`, `biExtensions_ante_doubleGaussLang0E23E`; note `\alpha^R(c)
\neq \varepsilon` refers to `d`, and `rightExtMapE23E` also covers `j_0 \ge 1, k_0 \ge 1,
b = 0^{j_0}`).
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

/-! ### 1. Farey, Gauss, and Double-Gauss Substitutions for `(e, 23, e)` -/

/-- First Farey substitution `S₀(e, 23, e) : 0 ↦ [1], 1 ↦ [0, 2], 2 ↦ [2]`. -/
def tripSubst0E23E : Substitution (Fin 3) :=
  fun c ↦ (match c with | 0 => [1] | 1 => [0, 2] | 2 => [2])
theorem tripSubst0E23E_def : tripSubst0E23E =
    fun c : Fin 3 ↦ (match c with | 0 => [1] | 1 => [0, 2] | 2 => [2]) := by rfl
@[simp, grind =] theorem tripSubst0E23E_apply (c : Fin 3) :
    tripSubst0E23E c = (match c with | 0 => [1] | 1 => [0, 2] | 2 => [2]) := by rfl
/-- `tripSubst0E23E` agrees with `tripSubst0 1 perm23 1`. -/
theorem tripSubst0E23E_eq_tripSubst0 : tripSubst0E23E = tripSubst0 1 perm23 1 := by
  funext c; rw [tripSubst0_apply, compSubst_apply, compSubst_apply, permSubst_apply,
    substWord_singleton]; fin_cases c <;>
    (simp only [tripSubst0E23E_apply, perm23_def, tripSubst0EEE_apply, substWord_apply]; decide)

/-- Second Farey substitution `S₁(e, 23, e) : 0 ↦ [0], 1 ↦ [1], 2 ↦ [0, 2]`. -/
def tripSubst1E23E : Substitution (Fin 3) :=
  fun c ↦ (match c with | 0 => [0] | 1 => [1] | 2 => [0, 2])
theorem tripSubst1E23E_def : tripSubst1E23E =
    fun c : Fin 3 ↦ (match c with | 0 => [0] | 1 => [1] | 2 => [0, 2]) := by rfl
@[simp, grind =] theorem tripSubst1E23E_apply (c : Fin 3) :
    tripSubst1E23E c = (match c with | 0 => [0] | 1 => [1] | 2 => [0, 2]) := by rfl
/-- `tripSubst1E23E` agrees with `tripSubst1 1 perm23 1`. -/
theorem tripSubst1E23E_eq_tripSubst1 : tripSubst1E23E = tripSubst1 1 perm23 1 := by
  funext c; rw [tripSubst1_apply, compSubst_apply, compSubst_apply, permSubst_apply,
    substWord_singleton]
  fin_cases c <;> simp [permSubst_apply, tripSubst1EEE_apply, substWord_apply]

/-- Gauss substitution `G_k(e, 23, e) : 0 ↦ [1], 1 ↦ 0^{k+1} 2, 2 ↦ 0^k 2`. -/
def gaussSubstE23E (k : ℕ) : Substitution (Fin 3) := fun c ↦ (match c with
  | 0 => [1] | 1 => List.replicate (k + 1) 0 ++ [2] | 2 => List.replicate k 0 ++ [2])
theorem gaussSubstE23E_def (k : ℕ) : gaussSubstE23E k = fun c : Fin 3 ↦ (match c with
  | 0 => [1] | 1 => List.replicate (k + 1) 0 ++ [2] | 2 => List.replicate k 0 ++ [2]) := by rfl
@[simp, grind =] theorem gaussSubstE23E_apply (k : ℕ) (c : Fin 3) : gaussSubstE23E k c =
    (match c with
    | 0 => [1] | 1 => List.replicate (k + 1) 0 ++ [2] | 2 => List.replicate k 0 ++ [2]) := by rfl
private lemma flatMap_rep_sgl {A : Type*} (σ : Substitution A) {a b : A} (h : σ a = [b]) (k : ℕ) :
    (List.replicate k a).flatMap σ = List.replicate k b := by
  induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, h, ih]
/-- `gaussSubstE23E k` equals `tripGaussSubst 1 perm23 1 k = S₁^k ∘ S₀`. -/
theorem gaussSubstE23E_eq_tripGaussSubst (k : ℕ) :
    gaussSubstE23E k = tripGaussSubst 1 perm23 1 k := by
  have hit : ∀ c : Fin 3, iterSubst tripSubst1E23E k c =
      (match c with | 0 => [0] | 1 => [1] | 2 => List.replicate k 0 ++ [2]) := by
    induction k with | zero => intro c; fin_cases c <;> rfl | succ _ ih =>
      intro c; rw [iterSubst_succ, compSubst_apply]
      fin_cases c <;> simp only [ih, substWord_apply, List.flatMap_append, List.flatMap_singleton,
        tripSubst1E23E_apply, flatMap_rep_sgl _ (tripSubst1E23E_apply 0)]
      rw [List.replicate_succ', List.append_assoc]; rfl
  funext c; rw [tripGaussSubst_apply, ← tripSubst0E23E_eq_tripSubst0,
    ← tripSubst1E23E_eq_tripSubst1, compSubst_apply, substWord_apply]
  fin_cases c <;> simp [hit, List.replicate_succ]

/-- Double-Gauss substitution `G_j ∘ G_k` for `(e, 23, e)`. -/
def doubleGaussSubstE23E (j k : ℕ) : Substitution (Fin 3) := fun c ↦ (match c with
  | 0 => List.replicate (j + 1) 0 ++ [2]
  | 1 => List.replicate (k + 1) 1 ++ List.replicate j 0 ++ [2]
  | 2 => List.replicate k 1 ++ List.replicate j 0 ++ [2])
theorem doubleGaussSubstE23E_def (j k : ℕ) :
    doubleGaussSubstE23E j k = fun c : Fin 3 ↦ (match c with
      | 0 => List.replicate (j + 1) 0 ++ [2]
      | 1 => List.replicate (k + 1) 1 ++ List.replicate j 0 ++ [2]
      | 2 => List.replicate k 1 ++ List.replicate j 0 ++ [2]) := by rfl
@[simp, grind =] theorem doubleGaussSubstE23E_apply (j k : ℕ) (c : Fin 3) :
    doubleGaussSubstE23E j k c = (match c with
      | 0 => List.replicate (j + 1) 0 ++ [2]
      | 1 => List.replicate (k + 1) 1 ++ List.replicate j 0 ++ [2]
      | 2 => List.replicate k 1 ++ List.replicate j 0 ++ [2]) := by rfl
private lemma dg_0 (j k : ℕ) : doubleGaussSubstE23E j k 0 = List.replicate (j + 1) 0 ++ [2] := rfl
private lemma dg_1 (j k : ℕ) :
    doubleGaussSubstE23E j k 1 = List.replicate (k + 1) 1 ++ List.replicate j 0 ++ [2] := rfl
private lemma dg_2 (j k : ℕ) :
    doubleGaussSubstE23E j k 2 = List.replicate k 1 ++ List.replicate j 0 ++ [2] := rfl
private lemma dg_0_eq (j k : ℕ) :
    doubleGaussSubstE23E j k 0 = List.replicate 0 1 ++ List.replicate (j + 1) 0 ++ [2] := rfl
/-- `doubleGaussSubstE23E j k` equals the substitution composition `G_j ∘ G_k`. -/
theorem doubleGaussSubstE23E_eq_comp (j k : ℕ) :
    doubleGaussSubstE23E j k = compSubst (gaussSubstE23E j) (gaussSubstE23E k) := by
  funext c; rw [compSubst_apply, substWord_apply]; fin_cases c <;> simp [doubleGaussSubstE23E_apply,
    flatMap_rep_sgl (gaussSubstE23E j) (gaussSubstE23E_apply j 0), List.replicate_succ]
theorem gaussSubstE23E_nonErasing (k : ℕ) : NonErasing (gaussSubstE23E k) :=
  fun c ↦ by fin_cases c <;> simp
theorem doubleGaussSubstE23E_nonErasing (j k : ℕ) : NonErasing (doubleGaussSubstE23E j k) :=
  fun c ↦ by fin_cases c <;> simp

/-- Coding-sequence language `L^{(n)}` of `m ↦ G_{j_{n+m}} ∘ G_{k_{n+m}}`. -/
def doubleGaussLangE23E (jseq kseq : ℕ → ℕ) (n : ℕ) : Language (Fin 3) :=
  codingLanguage (fun m ↦ doubleGaussSubstE23E (jseq (n + m)) (kseq (n + m)))
theorem doubleGaussLangE23E_def (jseq kseq : ℕ → ℕ) (n : ℕ) : doubleGaussLangE23E jseq kseq n =
    codingLanguage (fun m ↦ doubleGaussSubstE23E (jseq (n + m)) (kseq (n + m))) := by rfl
@[simp, grind =] theorem mem_doubleGaussLangE23E_iff (jseq kseq : ℕ → ℕ) (n : ℕ) (w : Word3) :
    w ∈ doubleGaussLangE23E jseq kseq n ↔ ∃ m c, w <:+: codingSubst
      (fun r ↦ doubleGaussSubstE23E (jseq (n + r)) (kseq (n + r))) m c := by exact Iff.rfl
/-- Initial double-Gauss language `L = L^{(0)}` for `(e, 23, e)`. -/
def doubleGaussLang0E23E (jseq kseq : ℕ → ℕ) : Language (Fin 3) := doubleGaussLangE23E jseq kseq 0
theorem doubleGaussLang0E23E_def (jseq kseq : ℕ → ℕ) :
    doubleGaussLang0E23E jseq kseq = doubleGaussLangE23E jseq kseq 0 := by rfl
@[simp, grind =] theorem mem_doubleGaussLang0E23E_iff (jseq kseq : ℕ → ℕ) (w : Word3) :
    w ∈ doubleGaussLang0E23E jseq kseq ↔ w ∈ doubleGaussLangE23E jseq kseq 0 := by exact Iff.rfl
/-- Paired single-Gauss sequence `{G_{j_0}, G_{k_0}, G_{j_1}, G_{k_1}, ...}`. -/
def singleGaussSeqE23E (jseq kseq : ℕ → ℕ) (m : ℕ) : Substitution (Fin 3) :=
  if m % 2 = 0 then gaussSubstE23E (jseq (m / 2)) else gaussSubstE23E (kseq (m / 2))
theorem singleGaussSeqE23E_def (jseq kseq : ℕ → ℕ) (m : ℕ) : singleGaussSeqE23E jseq kseq m =
    if m % 2 = 0 then gaussSubstE23E (jseq (m / 2)) else gaussSubstE23E (kseq (m / 2)) := by rfl
@[simp, grind =] theorem singleGaussSeqE23E_even (jseq kseq : ℕ → ℕ) (m : ℕ) :
    singleGaussSeqE23E jseq kseq (2 * m) = gaussSubstE23E (jseq m) := by simp [singleGaussSeqE23E]
@[simp, grind =] theorem singleGaussSeqE23E_odd (jseq kseq : ℕ → ℕ) (m : ℕ) :
    singleGaussSeqE23E jseq kseq (2 * m + 1) = gaussSubstE23E (kseq m) := by
  simp [singleGaussSeqE23E, Nat.mul_add_div]
private lemma codingSubst_singleGauss_two_mul (jseq kseq : ℕ → ℕ) (m : ℕ) :
    codingSubst (singleGaussSeqE23E jseq kseq) (2 * m) =
      codingSubst (fun r ↦ doubleGaussSubstE23E (jseq r) (kseq r)) m := by
  induction m with | zero => rfl | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by omega, codingSubst_succ, codingSubst_succ, ih,
      codingSubst_succ]; funext c; simp only [compSubst_apply, singleGaussSeqE23E_odd,
      singleGaussSeqE23E_even, doubleGaussSubstE23E_eq_comp, substWord_compSubst]
/-- The coding language of the paired single-Gauss sequence equals `doubleGaussLang0E23E`. -/
theorem codingLanguage_singleGaussSeqE23E_eq (jseq kseq : ℕ → ℕ) :
    codingLanguage (singleGaussSeqE23E jseq kseq) = doubleGaussLang0E23E jseq kseq := by
  ext w; simp only [mem_codingLanguage_iff, mem_doubleGaussLang0E23E_iff,
    mem_doubleGaussLangE23E_iff, Nat.zero_add]
  refine ⟨?_, fun ⟨m, c, hw⟩ ↦ ⟨2 * m, c, by rwa [codingSubst_singleGauss_two_mul]⟩⟩
  rintro ⟨n, c, hw⟩; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact ⟨m, c, by rwa [← codingSubst_singleGauss_two_mul]⟩
  · have ⟨d, hd⟩ : ∃ d : Fin 3, c ∈ gaussSubstE23E (kseq m) d := by
      fin_cases c <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hd; refine ⟨m + 1, d, hw.trans ?_⟩
    rw [← codingSubst_singleGauss_two_mul, show 2 * (m + 1) = 2 * m + 1 + 1 from by omega]
    conv_rhs => rw [codingSubst_succ, compSubst_apply, singleGaussSeqE23E_odd, hpq,
      substWord_append, substWord_cons]
    exact ⟨substWord (codingSubst (singleGaussSeqE23E jseq kseq) (2 * m + 1)) p,
      substWord (codingSubst (singleGaussSeqE23E jseq kseq) (2 * m + 1)) q,
      by simp only [List.append_assoc]⟩
private lemma codingSubst_shift (σ : ℕ → Substitution (Fin 3)) (n m : ℕ) :
    codingSubst (fun r ↦ σ (n + r)) (m + 1) =
      compSubst (σ n) (codingSubst (fun r ↦ σ (n + 1 + r)) m) := by
  induction m with
  | zero =>
    funext c; simp only [compSubst_apply, codingSubst_succ, codingSubst_zero, substWord_apply,
      Nat.add_zero]
    have hid : ∀ l : List (Fin 3), l.flatMap List.singleton = l := fun l ↦ by
      induction l with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, ih]; rfl
    rw [hid (σ n c), show List.singleton c = [c] from rfl, List.flatMap_singleton]
  | succ _ ih =>
    rw [codingSubst_succ, ih, codingSubst_succ]; funext c
    simp only [compSubst_apply, substWord_compSubst, Nat.add_assoc, Nat.add_comm 1 _]
/-- Every single-letter word `[c]` belongs to `doubleGaussLangE23E jseq kseq n`. -/
theorem singleton_mem_doubleGaussLangE23E (jseq kseq : ℕ → ℕ) (n : ℕ) (c : Fin 3) :
    [c] ∈ doubleGaussLangE23E jseq kseq n := ⟨0, c, List.infix_rfl⟩
/-- The empty word belongs to `doubleGaussLangE23E jseq kseq n`. -/
theorem nil_mem_doubleGaussLangE23E (jseq kseq : ℕ → ℕ) (n : ℕ) :
    [] ∈ doubleGaussLangE23E jseq kseq n := ⟨0, 0, List.nil_infix⟩
/-- Membership in `L^{(n)}` as factors of `(G_{j_n} ∘ G_{k_n})(v)` for `v ∈ L^{(n+1)}`. -/
theorem mem_doubleGaussLangE23E_iff_exists_substWord (jseq kseq : ℕ → ℕ) (n : ℕ) (w : Word3) :
    w ∈ doubleGaussLangE23E jseq kseq n ↔ ∃ v ∈ doubleGaussLangE23E jseq kseq (n + 1),
        w <:+: substWord (doubleGaussSubstE23E (jseq n) (kseq n)) v := by
  constructor
  · rintro ⟨m, c, hw⟩; cases m with
    | zero =>
      rw [codingSubst_zero] at hw; rcases w with _ | ⟨x, _ | ⟨_, _⟩⟩
      · exact ⟨[], nil_mem_doubleGaussLangE23E _ _ _, List.nil_infix⟩
      · obtain rfl : x = c := List.mem_singleton.1 (hw.subset List.mem_cons_self)
        have ⟨d, hd⟩ : ∃ d : Fin 3, x ∈ doubleGaussSubstE23E (jseq n) (kseq n) d := by
          fin_cases x <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
        obtain ⟨p, q, hpq⟩ := List.append_of_mem hd
        exact ⟨[d], singleton_mem_doubleGaussLangE23E _ _ _ d, p, q,
          by simpa [substWord_singleton] using hpq.symm⟩
      · have := hw.length_le; simp [List.singleton] at this
    | succ m =>
      refine ⟨codingSubst (fun r ↦ doubleGaussSubstE23E (jseq (n + 1 + r))
        (kseq (n + 1 + r))) m c, ⟨m, c, List.infix_rfl⟩, ?_⟩
      rwa [codingSubst_shift (fun r ↦ doubleGaussSubstE23E (jseq r) (kseq r)) n m,
        compSubst_apply] at hw
  · rintro ⟨v, ⟨m, c, ⟨_, _, hpq⟩⟩, hw⟩; refine ⟨m + 1, c, ?_⟩
    rw [codingSubst_shift (fun r ↦ doubleGaussSubstE23E (jseq r) (kseq r)) n m, compSubst_apply]
    exact hw.trans (by rw [← hpq, substWord_append, substWord_append]; exact ⟨_, _, rfl⟩)
private lemma mem_dg0_iff {jseq kseq : ℕ → ℕ} {w : Word3} : w ∈ doubleGaussLang0E23E jseq kseq ↔
    ∃ v ∈ doubleGaussLangE23E jseq kseq 1,
      w <:+: substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v :=
  mem_doubleGaussLangE23E_iff_exists_substWord jseq kseq 0 w

/-! ### 2. Block Structure, Alignment, and Forbidden/Extendability Facts -/

private lemma exists_snoc {α : Type*} {l : List α} (h : l ≠ []) : ∃ l' x, l = l' ++ [x] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h | append_singleton l' x _ => exact ⟨l', x, rfl⟩
private lemma append_sgl_inj {α : Type*} {u v : List α} {a b : α} (h : u ++ [a] = v ++ [b]) :
    u = v ∧ a = b := by
  have := congrArg List.length h; simp at this; simpa using List.append_inj h (by omega)
private lemma pref_cancel {α : Type*} {p u v : List α} (h : p ++ u <+: p ++ v) : u <+: v :=
  let ⟨r, hr⟩ := h; ⟨r, List.append_cancel_left (by rw [← List.append_assoc, hr])⟩
private lemma suf_cancel {α : Type*} {s u v : List α} (h : u ++ s <:+ v ++ s) : u <:+ v :=
  let ⟨r, hr⟩ := h; ⟨r, List.append_cancel_right (by rw [List.append_assoc, hr])⟩
private lemma sgl_pref_iff {α : Type*} {y x : α} {t : List α} : [y] <+: x :: t ↔ y = x :=
  ⟨fun ⟨_, hr⟩ ↦ by simp only [List.singleton_append, List.cons.injEq] at hr; exact hr.1,
    fun h ↦ h ▸ ⟨t, rfl⟩⟩
private lemma pref_app_le {α : Type*} {u v w : List α} (h : u <+: v ++ w)
    (hl : u.length ≤ v.length) : u <+: v := by
  obtain ⟨_, ht⟩ := h; have ht' := congrArg (List.take u.length) ht
  rw [List.take_append_of_le_length hl, List.take_append_of_le_length le_rfl,
    List.take_length] at ht'; exact ht' ▸ List.take_prefix u.length v
private lemma suf_app_le {α : Type*} {u v w : List α} (h : u <:+ v ++ w)
    (hl : u.length ≤ w.length) : u <:+ w := by
  have hrev := (pref_app_le (by simpa [List.reverse_append] using h.reverse)
    (by simpa using hl)).reverse
  simpa only [List.reverse_reverse] using hrev
private lemma count_le_suf {α : Type*} [DecidableEq α] {u v : List α} (a : α) (h : u <:+ v) :
    u.count a ≤ v.count a := by obtain ⟨_, rfl⟩ := h; simp
private lemma count_rep_ne {a b : Fin 3} (hab : a ≠ b) (m : ℕ) : (List.replicate m b).count a = 0 :=
  List.count_eq_zero.mpr fun h ↦ hab (List.mem_replicate.1 h).2
private def dgPre (j k : ℕ) (c : Fin 3) : Word3 := match c with
  | 0 => List.replicate (j + 1) 0 | 1 => List.replicate (k + 1) 1 ++ List.replicate j 0
  | 2 => List.replicate k 1 ++ List.replicate j 0
private lemma dg_eq_pre_two (j k : ℕ) (c : Fin 3) :
    doubleGaussSubstE23E j k c = dgPre j k c ++ [2] := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rfl
private lemma two_not_mem_dgPre (j k : ℕ) (c : Fin 3) : (2 : Fin 3) ∉ dgPre j k c := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [dgPre]
private lemma two_mem_dg (j k : ℕ) (c : Fin 3) : (2 : Fin 3) ∈ doubleGaussSubstE23E j k c := by
  rw [dg_eq_pre_two]; simp
private lemma dg_cnt0 (j k : ℕ) (c : Fin 3) : (doubleGaussSubstE23E j k c).count 0 =
    match c with | 0 => j + 1 | 1 => j | 2 => j := by
  rcases fin3_cases c with rfl | rfl | rfl <;> [rw [dg_0]; rw [dg_1]; rw [dg_2]] <;>
    simp [count_rep_ne (by decide : (0 : Fin 3) ≠ 1)]
private lemma dg_cnt1 (j k : ℕ) (c : Fin 3) : (doubleGaussSubstE23E j k c).count 1 =
    match c with | 0 => 0 | 1 => k + 1 | 2 => k := by
  rcases fin3_cases c with rfl | rfl | rfl <;> [rw [dg_0]; rw [dg_1]; rw [dg_2]] <;>
    simp [count_rep_ne (by decide : (1 : Fin 3) ≠ 0)]
private lemma dg_inj {j k : ℕ} {c₁ c₂ : Fin 3}
    (h : doubleGaussSubstE23E j k c₁ = doubleGaussSubstE23E j k c₂) : c₁ = c₂ := by
  have hc0 := congrArg (List.count (0 : Fin 3)) h; have hc1 := congrArg (List.count (1 : Fin 3)) h
  rcases fin3_cases c₁ with rfl | rfl | rfl <;>
    rcases fin3_cases c₂ with rfl | rfl | rfl <;> try rfl
  all_goals
    rw [dg_cnt0, dg_cnt0] at hc0
    rw [dg_cnt1, dg_cnt1] at hc1
    dsimp at hc0 hc1
    omega

private lemma split_at_two {a₁ a₂ r₁ r₂ : Word3} (ha₁ : (2 : Fin 3) ∉ a₁) (ha₂ : (2 : Fin 3) ∉ a₂)
    (heq : a₁ ++ 2 :: r₁ = a₂ ++ 2 :: r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | nil => cases a₂ with
    | nil => simpa using heq
    | cons _ _ => exact absurd (List.cons.inj heq).1.symm (fun h ↦ ha₂ (h ▸ List.mem_cons_self))
  | cons x _ ih => cases a₂ with
    | nil => exact absurd (List.cons.inj heq).1 (fun h ↦ ha₁ (h ▸ List.mem_cons_self))
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, ht⟩
      obtain ⟨ha, hr⟩ := ih (fun h ↦ ha₁ (.tail _ h)) (fun h ↦ ha₂ (.tail _ h)) ht
      exact ⟨congrArg (x :: ·) ha, hr⟩
private lemma sw_dg_eq_nil {j k : ℕ} {v : Word3}
    (h : substWord (doubleGaussSubstE23E j k) v = []) : v = [] := by
  cases v with | nil => rfl | cons c _ =>
    simp only [substWord_cons, List.append_eq_nil_iff] at h
    exact absurd h.1 (doubleGaussSubstE23E_nonErasing j k c)
private lemma sw_app_cancel {j k : ℕ} {v₁ v₂ r₁ r₂ : Word3}
    (h : substWord (doubleGaussSubstE23E j k) v₁ ++ r₁ =
      substWord (doubleGaussSubstE23E j k) v₂ ++ r₂) :
    (∃ t, v₂ = v₁ ++ t ∧ r₁ = substWord (doubleGaussSubstE23E j k) t ++ r₂) ∨
      (∃ t, v₁ = v₂ ++ t ∧ r₂ = substWord (doubleGaussSubstE23E j k) t ++ r₁) := by
  induction v₁ generalizing v₂ with
  | nil => exact Or.inl ⟨v₂, rfl, by simpa using h⟩
  | cons c₁ _ ih => cases v₂ with
    | nil => exact Or.inr ⟨c₁ :: _, rfl, by simpa using h.symm⟩
    | cons c₂ _ =>
      simp only [substWord_cons, List.append_assoc] at h
      rw [dg_eq_pre_two j k c₁, dg_eq_pre_two j k c₂] at h
      simp only [List.append_assoc, List.singleton_append] at h
      obtain ⟨hpre, hr⟩ := split_at_two (two_not_mem_dgPre j k c₁) (two_not_mem_dgPre j k c₂) h
      obtain rfl : c₁ = c₂ := dg_inj (by rw [dg_eq_pre_two, dg_eq_pre_two, hpre])
      exact (ih hr).elim (fun ⟨t, h1, h2⟩ ↦ Or.inl ⟨t, congrArg (_ :: ·) h1, h2⟩)
        (fun ⟨t, h1, h2⟩ ↦ Or.inr ⟨t, congrArg (_ :: ·) h1, h2⟩)
private lemma sw_dg_app_eq_of_no2 {j k : ℕ} {v₁ v₂ b₁ b₂ : Word3}
    (hb₁ : (2 : Fin 3) ∉ b₁) (hb₂ : (2 : Fin 3) ∉ b₂)
    (heq : substWord (doubleGaussSubstE23E j k) v₁ ++ b₁ =
      substWord (doubleGaussSubstE23E j k) v₂ ++ b₂) : v₁ = v₂ ∧ b₁ = b₂ := by
  have no_two : ∀ t u b : Word3, (2 : Fin 3) ∉ u →
      u = substWord (doubleGaussSubstE23E j k) t ++ b → t = [] := fun t u b hu h ↦ by
    cases t with | nil => rfl | cons e _ =>
      exfalso; apply hu; rw [h, substWord_cons]
      exact List.mem_append_left _ (List.mem_append_left _ (two_mem_dg _ _ e))
  rcases sw_app_cancel heq with ⟨t, rfl, hr⟩ | ⟨t, rfl, hr⟩
  · obtain rfl := no_two t b₁ b₂ hb₁ hr; exact ⟨by simp, by simpa using hr⟩
  · obtain rfl := no_two t b₂ b₁ hb₂ hr; exact ⟨by simp, by simpa using hr.symm⟩
/-- `substWord (doubleGaussSubstE23E j k)` is injective on finite words. -/
theorem substWord_doubleGaussSubstE23E_injective (j k : ℕ) :
    Function.Injective (substWord (doubleGaussSubstE23E j k)) := fun _ _ heq ↦
  (sw_dg_app_eq_of_no2 (b₁ := []) (b₂ := []) (by simp) (by simp) (by simpa using heq)).1

private lemma pref_two_sw {j k : ℕ} {p u : Word3}
    (hp : p ++ [2] <+: substWord (doubleGaussSubstE23E j k) u) :
    ∃ u₁ u₂ : Word3, ∃ c : Fin 3, u = u₁ ++ [c] ++ u₂ ∧
      p ++ [2] = substWord (doubleGaussSubstE23E j k) u₁ ++ doubleGaussSubstE23E j k c := by
  induction u generalizing p with
  | nil => simp only [substWord_nil, List.prefix_nil, List.append_eq_nil_iff] at hp
           exact absurd hp.2 (List.cons_ne_nil 2 [])
  | cons c u ih =>
    rw [substWord_cons, dg_eq_pre_two] at hp; obtain ⟨t, ht⟩ := hp
    by_cases hlt : p.length < (dgPre j k c).length
    · have h2 : p ++ [2] <+: dgPre j k c :=
        pref_app_le ⟨t, by simpa only [List.append_assoc] using ht⟩ (by simp; omega)
      exact absurd (h2.subset (by simp)) (two_not_mem_dgPre j k c)
    · obtain ⟨s, rfl⟩ := pref_app_le ⟨[2] ++ substWord (doubleGaussSubstE23E j k) u,
        by simpa only [List.append_assoc] using ht.symm⟩ (by omega)
      have ht' : s ++ [2] ++ t = [2] ++ substWord (doubleGaussSubstE23E j k) u :=
        List.append_cancel_left (by simpa only [List.append_assoc] using ht)
      cases s with
      | nil => exact ⟨[], u, c, rfl, by rw [substWord_nil, List.nil_append, dg_eq_pre_two]; simp⟩
      | cons _ _ =>
        rw [List.cons_append, List.cons_append, List.singleton_append, List.cons.injEq] at ht'
        obtain ⟨u₁, u₂, d, hu, hpref⟩ := ih ⟨t, ht'.2⟩
        exact ⟨c :: u₁, u₂, d, by rw [hu]; simp, by
          rw [substWord_cons, dg_eq_pre_two, List.append_assoc, List.cons_append, hpref, ht'.1]
          simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
private lemma dropLast_suf_no2 {j k : ℕ} {a : Word3} {c : Fin 3} (hne : a ≠ [])
    (ha : a <:+ doubleGaussSubstE23E j k c) : ∃ a', (2 : Fin 3) ∉ a' ∧ a = a' ++ [2] := by
  obtain ⟨a', _, rfl⟩ := exists_snoc hne; obtain ⟨r, hr⟩ := ha
  rw [dg_eq_pre_two, ← List.append_assoc] at hr; obtain ⟨hra', rfl⟩ := append_sgl_inj hr
  exact ⟨a', fun h ↦ two_not_mem_dgPre j k c (hra' ▸ List.mem_append_right _ h), rfl⟩
private lemma ppref_no2 {j k : ℕ} {b : Word3} {d : Fin 3}
    (hb : IsProperPrefix b (doubleGaussSubstE23E j k d)) : (2 : Fin 3) ∉ b := by
  rw [isProperPrefix_iff_length_lt, dg_eq_pre_two] at hb
  have hlen : b.length ≤ (dgPre j k d).length := by have := hb.2; simp at this; omega
  exact fun h ↦ two_not_mem_dgPre j k d ((pref_app_le hb.1 hlen).subset h)
private lemma suf_of_app_sw {j k : ℕ} {a' p u₁ : Word3} {c : Fin 3} (ha' : (2 : Fin 3) ∉ a')
    (hp : p ++ (a' ++ [2]) =
      substWord (doubleGaussSubstE23E j k) u₁ ++ doubleGaussSubstE23E j k c) :
    (a' ++ [2]) <:+ doubleGaussSubstE23E j k c := by
  by_cases hle : (a' ++ [2]).length ≤ (doubleGaussSubstE23E j k c).length
  · exact suf_app_le ⟨p, hp⟩ hle
  · exfalso; obtain ⟨s, hs⟩ :=
      suf_app_le ⟨substWord (doubleGaussSubstE23E j k) u₁, hp.symm⟩ (by omega)
    have hsne : s ≠ [] := by
      rintro rfl; rw [List.nil_append] at hs; rw [hs] at hle; exact hle le_rfl
    have hp_s : p ++ s = substWord (doubleGaussSubstE23E j k) u₁ :=
      List.append_cancel_right (by rw [List.append_assoc, hs, hp])
    have hu₁_ne : u₁ ≠ [] := by
      rintro rfl; simp only [substWord_nil, List.append_eq_nil_iff] at hp_s; exact hsne hp_s.2
    obtain ⟨_, _, rfl⟩ := exists_snoc hu₁_ne; obtain ⟨_, _, rfl⟩ := exists_snoc hsne
    rw [substWord_append, substWord_singleton, dg_eq_pre_two, ← List.append_assoc,
      ← List.append_assoc] at hp_s; obtain ⟨_, rfl⟩ := append_sgl_inj hp_s
    rw [dg_eq_pre_two, ← List.append_assoc] at hs; exact ha' ((append_sgl_inj hs).1 ▸ by simp)
private lemma infix_sw_decomp {j k : ℕ} {a' b v u p q : Word3} (ha' : (2 : Fin 3) ∉ a')
    (hpq : p ++ ((a' ++ [2]) ++ substWord (doubleGaussSubstE23E j k) v ++ b) ++ q =
      substWord (doubleGaussSubstE23E j k) u) :
    ∃ u₁ u₂ : Word3, ∃ c : Fin 3, u = u₁ ++ [c] ++ v ++ u₂ ∧
      p ++ (a' ++ [2]) = substWord (doubleGaussSubstE23E j k) u₁ ++ doubleGaussSubstE23E j k c ∧
      (a' ++ [2]) <:+ doubleGaussSubstE23E j k c ∧
      b ++ q = substWord (doubleGaussSubstE23E j k) u₂ := by
  obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_two_sw (p := p ++ a') ⟨substWord (doubleGaussSubstE23E j k) v
    ++ b ++ q, by simpa only [List.append_assoc] using hpq⟩
  have hp_eq : p ++ (a' ++ [2]) = substWord (doubleGaussSubstE23E j k) u₁ ++
      doubleGaussSubstE23E j k c := by simpa only [List.append_assoc] using hpa
  have hrest : substWord (doubleGaussSubstE23E j k) v ++ (b ++ q) =
      substWord (doubleGaussSubstE23E j k) u' ++ [] := by
    have h1 := hpq; rw [substWord_append, substWord_append, substWord_singleton] at h1
    have h2 : (p ++ (a' ++ [2])) ++ (substWord (doubleGaussSubstE23E j k) v ++ (b ++ q)) =
        (substWord (doubleGaussSubstE23E j k) u₁ ++ doubleGaussSubstE23E j k c) ++
          substWord (doubleGaussSubstE23E j k) u' := by simpa only [List.append_assoc] using h1
    rw [hp_eq] at h2; simpa using List.append_cancel_left h2
  obtain ⟨u₂, hu', hbq⟩ : ∃ u₂, u' = v ++ u₂ ∧
      b ++ q = substWord (doubleGaussSubstE23E j k) u₂ := by
    rcases sw_app_cancel hrest with ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩
    · exact ⟨t, ht, by simpa using hr⟩
    · have hnil := List.append_eq_nil_iff.1 hr.symm; obtain rfl := sw_dg_eq_nil hnil.1
      exact ⟨[], by simp [ht], by simpa using hnil.2⟩
  exact ⟨u₁, u₂, c, by rw [hu']; simp [List.append_assoc], hp_eq, suf_of_app_sw ha' hp_eq, hbq⟩
private lemma pref_b_sw {j k : ℕ} {b q u₂ : Word3} {y : Fin 3} (hb : (2 : Fin 3) ∉ b)
    (hbq : b ++ [y] ++ q = substWord (doubleGaussSubstE23E j k) u₂) :
    ∃ d u₂', u₂ = d :: u₂' ∧ b ++ [y] <+: doubleGaussSubstE23E j k d := by
  cases u₂ with
  | nil => simp only [substWord_nil] at hbq; have := congrArg List.length hbq; simp at this
  | cons d u₂' =>
    rw [substWord_cons] at hbq
    have hlen : (b ++ [y]).length ≤ (doubleGaussSubstE23E j k d).length := by
      by_contra! hlt; simp only [List.length_append, List.length_cons, List.length_nil] at hlt
      exact hb ((pref_app_le ⟨substWord (doubleGaussSubstE23E j k) u₂',
        by simpa only [List.append_assoc] using hbq.symm⟩ (by omega)).subset (two_mem_dg j k d))
    exact ⟨d, u₂', rfl, pref_app_le ⟨q, hbq⟩ hlen⟩

/-- The two-letter word `[0, 1]` (`12` in 1-indexed notation) never occurs in `L^{(n)}`. -/
theorem forbidden_zero_one_doubleGaussLangE23E (jseq kseq : ℕ → ℕ) (n : ℕ) :
    [0, 1] ∉ doubleGaussLangE23E jseq kseq n := by
  have no_01_102 : ∀ m j p q : ℕ → List (Fin 3), True := fun _ _ _ _ ↦ trivial
  clear no_01_102
  have no_01_102 : ∀ m j : ℕ, ¬ ([(0 : Fin 3), 1] <:+:
      List.replicate m 1 ++ List.replicate j 0 ++ [2]) := fun m j ↦ by
    induction m with
    | zero =>
      rintro ⟨p, q, hpq⟩
      have h1 : (1 : Fin 3) ∈ p ++ [0, 1] ++ q := by simp
      rw [hpq] at h1; simp at h1
    | succ m ih =>
      rintro ⟨p, q, hpq⟩; cases p with
      | nil => simp [List.replicate_succ] at hpq
      | cons _ p' =>
        simp only [List.cons_append, List.replicate_succ, List.cons.injEq] at hpq
        exact ih ⟨p', q, hpq.2⟩
  have split01 : ∀ {A B : Word3}, [(0 : Fin 3), 1] <:+: A ++ [2] ++ B →
      [(0 : Fin 3), 1] <:+: A ++ [2] ∨ [(0 : Fin 3), 1] <:+: B := by
    intro A B ⟨p, q, hpq⟩; induction A generalizing p with
    | nil => cases p with | nil => simp at hpq | cons _ p' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
      exact Or.inr ⟨p', q, hpq.2⟩
    | cons a A' ih => cases p with
      | nil => cases A' with | nil => simp at hpq | cons _ A'' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
        exact Or.inl ⟨[], A'' ++ [2], by simp [hpq.1, hpq.2.1]⟩
      | cons _ p' =>
        simp only [List.cons_append, List.cons.injEq] at hpq
        exact (ih p' hpq.2).imp (fun ⟨u, v, huv⟩ ↦ ⟨a :: u, v, by simpa using huv⟩) id
  rw [mem_doubleGaussLangE23E_iff_exists_substWord]; rintro ⟨v, -, hv⟩; induction v with
  | nil => simp only [substWord_nil] at hv; exact absurd hv.length_le (by decide)
  | cons c _ ih =>
    rw [substWord_cons, dg_eq_pre_two] at hv
    rcases split01 (by simpa only [List.append_assoc] using hv) with hblk | htail
    · rw [← dg_eq_pre_two] at hblk; rcases fin3_cases c with rfl | rfl | rfl
      · exact no_01_102 0 (jseq n + 1) (by simpa [dg_0] using hblk)
      · exact no_01_102 (kseq n + 1) (jseq n) (by simpa [dg_1] using hblk)
      · exact no_01_102 (kseq n) (jseq n) (by simpa [dg_2] using hblk)
    · exact ih htail

/-- Every factor `2 :: u` of length `≥ 2` in `L^{(n)}` admits a left extension `[c, 2] ++ u`. -/
theorem exists_cons_mem_of_two_cons_mem_doubleGaussLangE23E (jseq kseq : ℕ → ℕ) (n : ℕ)
    {u : Word3} (hu : u ≠ []) (hmem : 2 :: u ∈ doubleGaussLangE23E jseq kseq n) :
    ∃ c : Fin 3, [c, 2] ++ u ∈ doubleGaussLangE23E jseq kseq n := by
  have hne : ∀ (j s : ℕ → ℕ) (r : ℕ) (x : Fin 3),
      codingSubst (fun i ↦ doubleGaussSubstE23E (j i) (s i)) r x ≠ [] := fun j s r x ↦ by
    induction r generalizing x with | zero => simp [codingSubst_zero, List.singleton] | succ _ ih =>
      rw [codingSubst_succ, compSubst_apply]
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (doubleGaussSubstE23E_nonErasing _ _ x)
      exact fun hemp ↦ ih b (List.flatMap_eq_nil_iff.1 hemp b hb)
  have hhead : ∀ (j s : ℕ → ℕ) (m : ℕ) (e : Fin 3),
      codingSubst (fun r ↦ doubleGaussSubstE23E (j r) (s r)) m e = [2] ∨
        ∀ h, (codingSubst (fun r ↦ doubleGaussSubstE23E (j r) (s r)) m e)[0]'h ≠ 2 := by
    intro j s m e; induction m generalizing j s e with
    | zero => rcases fin3_cases e with rfl | rfl | rfl <;> simp [codingSubst_zero, List.singleton]
    | succ r ih =>
      have hsh := codingSubst_shift (fun i ↦ doubleGaussSubstE23E (j i) (s i)) 0 r
      simp only [Nat.zero_add] at hsh; rw [hsh, compSubst_apply]
      obtain ⟨e₀, W', hW⟩ :=
        List.exists_cons_of_ne_nil (hne (fun i ↦ j (1 + i)) (fun i ↦ s (1 + i)) r e)
      rw [hW, substWord_cons, dg_eq_pre_two]
      by_cases hnil : dgPre (j 0) (s 0) e₀ = []
      · have he2 : e₀ = 2 := by rcases fin3_cases e₀ with rfl | rfl | rfl <;> simp [dgPre] at hnil ⊢
        have hW2 : codingSubst (fun i ↦ doubleGaussSubstE23E (j (1 + i)) (s (1 + i))) r e = [2] :=
          (ih (fun i ↦ j (1 + i)) (fun i ↦ s (1 + i)) e).elim id fun h ↦
            absurd (by simp [hW, he2]) (h (by rw [hW]; simp))
        have hW' : W' = [] := by rw [hW2] at hW; exact (List.cons.inj hW).2.symm
        simp [hnil, hW']
      · refine Or.inr fun h ↦ ?_
        have hpos : 0 < (dgPre (j 0) (s 0) e₀).length := List.length_pos_iff.mpr hnil
        rw [List.getElem_append_left (by simp), List.getElem_append_left hpos]
        exact fun h2 ↦ two_not_mem_dgPre (j 0) (s 0) e₀ (h2 ▸ List.getElem_mem hpos)
  rw [mem_doubleGaussLangE23E_iff] at hmem; obtain ⟨m, e, p, q, hpq⟩ := hmem
  cases p with
  | nil =>
    exfalso; rw [List.nil_append] at hpq
    rcases hhead (fun r ↦ jseq (n + r)) (fun r ↦ kseq (n + r)) m e with h2 | hne2
    · rw [h2] at hpq; cases u with | nil => exact absurd rfl hu | cons _ _ =>
      have := congrArg List.length hpq; simp at this
    · exact hne2 (by rw [← hpq]; simp) (by simp [← hpq])
  | cons x p' =>
    obtain ⟨p₀, c, hp_eq⟩ := exists_snoc (List.cons_ne_nil x p')
    exact ⟨c, m, e, p₀, q, by rw [← hpq, hp_eq]; simp [List.append_assoc]⟩

/-! ### 3. Antecedent Decomposition (`prop:e-23-e-ante`) -/

/-- Admissible nonempty suffix boundary words `a` in antecedent decompositions. -/
def IsAnteLeftBoundaryE23E (j₀ k₀ : ℕ) (a : Word3) : Prop :=
  a ≠ [] ∧ ∃ c : Fin 3, a <:+ doubleGaussSubstE23E j₀ k₀ c
theorem isAnteLeftBoundaryE23E_def (j₀ k₀ : ℕ) (a : Word3) : IsAnteLeftBoundaryE23E j₀ k₀ a =
    (a ≠ [] ∧ ∃ c : Fin 3, a <:+ doubleGaussSubstE23E j₀ k₀ c) := by rfl
@[simp, grind =] theorem isAnteLeftBoundaryE23E_iff (j₀ k₀ : ℕ) (a : Word3) :
    IsAnteLeftBoundaryE23E j₀ k₀ a ↔ a ≠ [] ∧ ∃ c : Fin 3, a <:+ doubleGaussSubstE23E j₀ k₀ c := by
  exact Iff.rfl
/-- Admissible proper prefix boundary words `b` in antecedent decompositions. -/
def IsAnteRightBoundaryE23E (j₀ k₀ : ℕ) (b : Word3) : Prop :=
  ∃ d : Fin 3, IsProperPrefix b (doubleGaussSubstE23E j₀ k₀ d)
theorem isAnteRightBoundaryE23E_def (j₀ k₀ : ℕ) (b : Word3) : IsAnteRightBoundaryE23E j₀ k₀ b =
    ∃ d : Fin 3, IsProperPrefix b (doubleGaussSubstE23E j₀ k₀ d) := by rfl
@[simp, grind =] theorem isAnteRightBoundaryE23E_iff (j₀ k₀ : ℕ) (b : Word3) :
    IsAnteRightBoundaryE23E j₀ k₀ b ↔
      ∃ d : Fin 3, IsProperPrefix b (doubleGaussSubstE23E j₀ k₀ d) := by exact Iff.rfl

private lemma pref_rep {m : ℕ} {x : Fin 3} {b : Word3} (hb : b <+: List.replicate m x) :
    ∃ p ≤ m, b = List.replicate p x := by
  induction m generalizing b with
  | zero => simp only [List.replicate_zero, List.prefix_nil] at hb; exact ⟨0, le_rfl, hb⟩
  | succ _ ih => cases b with | nil => exact ⟨0, Nat.zero_le _, rfl⟩ | cons _ _ =>
    rw [List.replicate_succ, List.cons_prefix_cons] at hb
    obtain ⟨p, hp, rfl⟩ := ih hb.2; exact ⟨p + 1, by omega, by rw [hb.1, List.replicate_succ]⟩
private lemma suf_rep_102 {m j₀ : ℕ} {a : Word3} (hne : a ≠ [])
    (hc : a <:+ List.replicate m 1 ++ List.replicate j₀ 0 ++ [2]) :
    (∃ p ≤ j₀, a = List.replicate p 0 ++ [2]) ∨
    (∃ p, 1 ≤ p ∧ p ≤ m ∧ a = List.replicate p 1 ++ List.replicate j₀ 0 ++ [2]) := by
  obtain ⟨r, hr⟩ := hc; induction m generalizing r with
  | zero =>
    obtain ⟨a', _, rfl⟩ := exists_snoc hne; rw [List.replicate_zero, List.nil_append,
      ← List.append_assoc] at hr; obtain ⟨hra', rfl⟩ := append_sgl_inj hr
    have hrev : a'.reverse <+: List.replicate j₀ 0 := by
      have h1 := congrArg List.reverse hra'
      simp only [List.reverse_append, List.reverse_replicate] at h1; exact ⟨r.reverse, h1⟩
    obtain ⟨p, hp, hp_eq⟩ := pref_rep hrev; have := congrArg List.reverse hp_eq
    simp only [List.reverse_reverse, List.reverse_replicate] at this
    exact Or.inl ⟨p, hp, by rw [this]⟩
  | succ m ih => cases r with
    | nil => exact Or.inr ⟨m + 1, Nat.succ_pos _, le_rfl, by simpa [List.append_assoc] using hr⟩
    | cons _ r' =>
      rw [List.replicate_succ, List.append_assoc, List.cons_append, List.cons_append,
        List.cons.injEq] at hr
      exact (ih r' (by simpa only [List.append_assoc] using hr.2)).imp id
        fun ⟨p, hp1, hp2, ha⟩ ↦ ⟨p, hp1, by omega, ha⟩
private lemma pref_rep_10 {m j₀ : ℕ} {b : Word3}
    (hpre : b <+: List.replicate m 1 ++ List.replicate j₀ 0) :
    (∃ p ≤ m, b = List.replicate p 1) ∨
    (∃ p, 1 ≤ p ∧ p ≤ j₀ ∧ b = List.replicate m 1 ++ List.replicate p 0) := by
  induction m generalizing b with
  | zero => obtain ⟨p, hp, rfl⟩ := pref_rep (by simpa using hpre)
            rcases Nat.eq_zero_or_pos p with rfl | hp_pos
            · exact Or.inl ⟨0, le_rfl, rfl⟩
            · exact Or.inr ⟨p, hp_pos, hp, by simp⟩
  | succ _ ih => cases b with | nil => exact Or.inl ⟨0, Nat.zero_le _, rfl⟩ | cons _ _ =>
    rw [List.replicate_succ, List.cons_append, List.cons_prefix_cons] at hpre
    exact (ih hpre.2).elim (fun ⟨p, hp, ha⟩ ↦ Or.inl ⟨p + 1, by omega, by rw [ha, hpre.1]; rfl⟩)
      (fun ⟨p, hp1, hp2, ha⟩ ↦ Or.inr ⟨p, hp1, hp2, by rw [ha, hpre.1, List.replicate_succ]; rfl⟩)

/-- Explicit form classification of left boundary words `a` for `G_{j₀} ∘ G_{k₀}`. -/
theorem isAnteLeftBoundaryE23E_iff_forms (j₀ k₀ : ℕ) (a : Word3) :
    IsAnteLeftBoundaryE23E j₀ k₀ a ↔
      (∃ p ≤ j₀ + 1, a = List.replicate p 0 ++ [2]) ∨
      (∃ p, 1 ≤ p ∧ p ≤ k₀ + 1 ∧ a = List.replicate p 1 ++ List.replicate j₀ 0 ++ [2]) := by
  constructor
  · rintro ⟨hne, c, hc⟩; rcases fin3_cases c with rfl | rfl | rfl
    · rw [dg_0] at hc; rcases suf_rep_102 (m := 0) hne (by simpa using hc) with h | ⟨_, _, _, _⟩
      · exact Or.inl h
      · omega
    · rw [dg_1] at hc; exact (suf_rep_102 hne hc).imp (fun ⟨p, hp, ha⟩ ↦ ⟨p, by omega, ha⟩) id
    · rw [dg_2] at hc; exact (suf_rep_102 hne hc).imp
        (fun ⟨p, hp, ha⟩ ↦ ⟨p, by omega, ha⟩) fun ⟨p, hp1, hp2, ha⟩ ↦ ⟨p, hp1, by omega, ha⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp1, hp2, rfl⟩)
    · refine ⟨by simp, 0, List.replicate (j₀ + 1 - p) 0, ?_⟩
      rw [← List.append_assoc, ← List.replicate_add, show j₀ + 1 - p + p = j₀ + 1 by omega, dg_0]
    · refine ⟨by simp, 1, List.replicate (k₀ + 1 - p) 1, ?_⟩
      rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
        show k₀ + 1 - p + p = k₀ + 1 by omega, dg_1]

/-- Explicit form classification of right boundary words `b` for `G_{j₀} ∘ G_{k₀}`. -/
theorem isAnteRightBoundaryE23E_iff_forms (j₀ k₀ : ℕ) (b : Word3) :
    IsAnteRightBoundaryE23E j₀ k₀ b ↔
      (∃ p ≤ j₀ + 1, b = List.replicate p 0) ∨
      (∃ p, 1 ≤ p ∧ p ≤ k₀ + 1 ∧ b = List.replicate p 1) ∨
      (∃ p, 1 ≤ p ∧ p ≤ j₀ ∧ b = List.replicate k₀ 1 ++ List.replicate p 0) ∨
      (∃ p, 1 ≤ p ∧ p ≤ j₀ ∧ b = List.replicate (k₀ + 1) 1 ++ List.replicate p 0) := by
  constructor
  · rintro ⟨d, hd⟩; rw [isProperPrefix_iff_length_lt] at hd
    have hpre : b <+: dgPre j₀ k₀ d := by
      rw [dg_eq_pre_two] at hd; exact pref_app_le hd.1 (by have := hd.2; simp at this; omega)
    rcases fin3_cases d with rfl | rfl | rfl <;> simp only [dgPre] at hpre
    · exact Or.inl (pref_rep hpre)
    · rcases pref_rep_10 hpre with ⟨p, hp, rfl⟩ | ⟨p, hp1, hp2, rfl⟩
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
        · exact Or.inr (Or.inl ⟨p, hp_pos, hp, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp1, hp2, rfl⟩))
    · rcases pref_rep_10 hpre with ⟨p, hp, rfl⟩ | ⟨p, hp1, hp2, rfl⟩
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
        · exact Or.inr (Or.inl ⟨p, hp_pos, by omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, hp1, hp2, rfl⟩))
  · have mkPP : ∀ {b r : Word3} {d : Fin 3}, b ++ r = doubleGaussSubstE23E j₀ k₀ d → r ≠ [] →
        IsProperPrefix b (doubleGaussSubstE23E j₀ k₀ d) := fun h hr ↦
      isProperPrefix_iff_length_lt.mpr ⟨⟨_, h⟩, by
        have := congrArg List.length h; rw [List.length_append] at this
        have := List.length_pos_of_ne_nil hr; omega⟩
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp1, hp2, rfl⟩ | ⟨p, hp1, hp2, rfl⟩ | ⟨p, hp1, hp2, rfl⟩)
    · exact ⟨0, mkPP (r := List.replicate (j₀ + 1 - p) 0 ++ [2]) (by
        rw [← List.append_assoc, ← List.replicate_add,
          show p + (j₀ + 1 - p) = j₀ + 1 by omega, dg_0]) (by simp)⟩
    · exact ⟨1, mkPP (r := List.replicate (k₀ + 1 - p) 1 ++ List.replicate j₀ 0 ++ [2]) (by
        rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
          show p + (k₀ + 1 - p) = k₀ + 1 by omega, dg_1, List.append_assoc]) (by simp)⟩
    · exact ⟨2, mkPP (r := List.replicate (j₀ - p) 0 ++ [2]) (by
        rw [List.append_assoc, ← List.append_assoc (List.replicate p 0), ← List.replicate_add,
          show p + (j₀ - p) = j₀ by omega, dg_2, List.append_assoc]) (by simp)⟩
    · exact ⟨1, mkPP (r := List.replicate (j₀ - p) 0 ++ [2]) (by
        rw [List.append_assoc, ← List.append_assoc (List.replicate p 0), ← List.replicate_add,
          show p + (j₀ - p) = j₀ by omega, dg_1, List.append_assoc]) (by simp)⟩

private lemma split_first_two {w : Word3} (h : (2 : Fin 3) ∈ w) :
    ∃ a' r : Word3, (2 : Fin 3) ∉ a' ∧ w = a' ++ [2] ++ r := by
  induction w with | nil => simp at h | cons x t ih =>
    by_cases hx : x = 2
    · subst hx; exact ⟨[], t, by simp, rfl⟩
    · obtain ⟨a', r, ha', heq⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm hx))
      exact ⟨x :: a', r, fun hm ↦ (List.mem_cons.1 hm).elim (fun h2 ↦ hx h2.symm) ha',
        by rw [heq]; rfl⟩
private lemma pref_sw_decomp {j₀ k₀ : ℕ} {r q u' : Word3}
    (hrq : r ++ q = substWord (doubleGaussSubstE23E j₀ k₀) u') :
    ∃ v b : Word3, v <+: u' ∧ IsAnteRightBoundaryE23E j₀ k₀ b ∧
      r = substWord (doubleGaussSubstE23E j₀ k₀) v ++ b := by
  induction u' generalizing r with
  | nil =>
    simp only [substWord_nil, List.append_eq_nil_iff] at hrq
    exact ⟨[], [], List.nil_prefix, ⟨0, isProperPrefix_iff_length_lt.mpr
      ⟨List.nil_prefix, (doubleGaussSubstE23E_nonErasing _ _).length_pos 0⟩⟩, by simp [hrq.1]⟩
  | cons d u'' ih =>
    rw [substWord_cons] at hrq; by_cases hlt : r.length < (doubleGaussSubstE23E j₀ k₀ d).length
    · exact ⟨[], r, List.nil_prefix,
        ⟨d, isProperPrefix_iff_length_lt.mpr ⟨pref_app_le ⟨q, hrq⟩ hlt.le, hlt⟩⟩, rfl⟩
    · obtain ⟨r', rfl⟩ :=
        pref_app_le ⟨substWord (doubleGaussSubstE23E j₀ k₀) u'', hrq.symm⟩ (by omega)
      rw [List.append_assoc] at hrq; obtain ⟨v, b, hv, hb, hr'⟩ := ih (List.append_cancel_left hrq)
      exact ⟨d :: v, b, List.cons_prefix_cons.2 ⟨rfl, hv⟩, hb,
        by rw [substWord_cons, hr', List.append_assoc]⟩

/-- Unique antecedent decomposition (`prop:e-23-e-ante`). -/
theorem existsUnique_ante_doubleGaussLang0E23E (jseq kseq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ doubleGaussLang0E23E jseq kseq) (htwo : (2 : Fin 3) ∈ w) :
    ∃! p : Word3 × Word3 × Word3, p.1 ∈ doubleGaussLangE23E jseq kseq 1 ∧
      IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) p.2.1 ∧
      IsAnteRightBoundaryE23E (jseq 0) (kseq 0) p.2.2 ∧
      w = p.2.1 ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) p.1 ++ p.2.2 := by
  rw [mem_dg0_iff] at hw; obtain ⟨u, hu, p, q, hpq⟩ := hw
  obtain ⟨a', r, ha', hw_eq⟩ := split_first_two htwo
  obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_two_sw (p := p ++ a')
    ⟨r ++ q, by rw [← hpq, hw_eq]; simp only [List.append_assoc]⟩
  have hp_eq : p ++ (a' ++ [2]) = substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) u₁ ++
      doubleGaussSubstE23E (jseq 0) (kseq 0) c := by simpa only [List.append_assoc] using hpa
  have hrq : r ++ q = substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) u' := by
    have h1 := hpq; rw [substWord_append, substWord_append, substWord_singleton] at h1
    have h2 : (p ++ (a' ++ [2])) ++ (r ++ q) = (substWord (doubleGaussSubstE23E (jseq 0)
        (kseq 0)) u₁ ++ doubleGaussSubstE23E (jseq 0) (kseq 0) c) ++
        substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) u' := by
      rw [← h1, hw_eq]; simp only [List.append_assoc]
    rw [hp_eq] at h2; exact List.append_cancel_left h2
  obtain ⟨v, b, ⟨t, ht⟩, hb, hr_eq⟩ := pref_sw_decomp hrq
  have hv_mem : v ∈ doubleGaussLangE23E jseq kseq 1 :=
    (doubleGaussLangE23E jseq kseq 1).factor_closed (u := u₁ ++ [c]) (w := t)
      (by simpa [ht, List.append_assoc] using hu)
  refine ⟨(v, a' ++ [2], b), ⟨hv_mem, ⟨by simp, c, suf_of_app_sw ha' hp_eq⟩, hb,
    by rw [hw_eq, hr_eq]; simp [List.append_assoc]⟩, ?_⟩
  rintro ⟨v', a'', b'⟩ ⟨_, ha'', hb'', hw'⟩; dsimp only at ha'' hb'' hw'
  obtain ⟨a₁', ha₁', rfl⟩ := dropLast_suf_no2 ha''.1 ha''.2.choose_spec
  have heq2 : a₁' ++ 2 :: (substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v' ++ b') =
      a' ++ 2 :: (substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) := by
    rw [hw_eq, hr_eq] at hw'; simp only [List.append_assoc] at hw'
    simpa only [List.singleton_append] using hw'.symm
  obtain ⟨ha_eq, hrest⟩ := split_at_two ha₁' ha' heq2
  obtain ⟨rfl, rfl⟩ := sw_dg_app_eq_of_no2 (ppref_no2 hb''.choose_spec)
    (ppref_no2 hb.choose_spec) hrest
  rw [congrArg (· ++ [2]) ha_eq]

/-- Characterization of `a ++ (G_{j₀} ∘ G_{k₀})(v) ++ b ∈ L^{(0)}` in terms of `L^{(1)}`. -/
theorem mem_doubleGaussLang0E23E_ante_iff (jseq kseq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a)
    (hb : IsAnteRightBoundaryE23E (jseq 0) (kseq 0) b) :
    a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b ∈
        doubleGaussLang0E23E jseq kseq ↔
      ∃ c d : Fin 3, a <:+ doubleGaussSubstE23E (jseq 0) (kseq 0) c ∧
        (b = [] ∨ IsProperPrefix b (doubleGaussSubstE23E (jseq 0) (kseq 0) d)) ∧
        (if b = [] then [c] ++ v else [c] ++ v ++ [d]) ∈ doubleGaussLangE23E jseq kseq 1 := by
  constructor
  · intro hw; rw [mem_dg0_iff] at hw; obtain ⟨u, hu, p, q, hpq⟩ := hw
    obtain ⟨a', ha', rfl⟩ := dropLast_suf_no2 ha.1 ha.2.choose_spec
    obtain ⟨u₁, u₂, c, rfl, _, hasuf, hbq⟩ := infix_sw_decomp ha' hpq
    by_cases hbnil : b = []
    · subst hbnil; refine ⟨c, 0, hasuf, Or.inl rfl, ?_⟩
      simpa using (doubleGaussLangE23E jseq kseq 1).factor_closed (u := u₁) (w := u₂)
        (by simpa [List.append_assoc] using hu)
    · have h2b := ppref_no2 hb.choose_spec; cases u₂ with
      | nil => simp only [substWord_nil] at hbq
               exact absurd hbq (fun h ↦ hbnil (List.append_eq_nil_iff.1 h).1)
      | cons d u₂' =>
        rw [substWord_cons] at hbq
        have hlen : b.length < (doubleGaussSubstE23E (jseq 0) (kseq 0) d).length := by
          by_contra! hle; exact h2b ((pref_app_le ⟨substWord (doubleGaussSubstE23E (jseq 0)
            (kseq 0)) u₂', hbq.symm⟩ hle).subset (two_mem_dg _ _ d))
        refine ⟨c, d, hasuf, Or.inr (isProperPrefix_iff_length_lt.mpr
          ⟨pref_app_le ⟨q, hbq⟩ hlen.le, hlen⟩), ?_⟩
        simp only [hbnil, ↓reduceIte]; exact (doubleGaussLangE23E jseq kseq 1).factor_closed
          (u := u₁) (w := u₂') (by simpa [List.append_assoc] using hu)
  · rintro ⟨c, d, hca, hdb, hmem⟩; rw [mem_dg0_iff]; by_cases hbnil : b = []
    · subst hbnil; simp only [↓reduceIte] at hmem; obtain ⟨r, hr⟩ := hca
      exact ⟨[c] ++ v, hmem, r, [],
        by rw [substWord_append, substWord_singleton, ← hr]; simp [List.append_assoc]⟩
    · simp only [hbnil, ↓reduceIte] at hmem; obtain ⟨r, hr⟩ := hca
      obtain ⟨t, ht⟩ := (hdb.resolve_left hbnil).1; refine ⟨[c] ++ v ++ [d], hmem, r, t, ?_⟩
      rw [substWord_append, substWord_append, substWord_singleton, substWord_singleton, ← hr, ← ht]
      simp [List.append_assoc]

/-! ### 4. Bispecial Boundary Restrictions (`prop:e-23-e-bispecial-a-b`) -/

private lemma two_left_decomp {j₀ k₀ : ℕ} {a' v b r p q u : Word3} (ha' : (2 : Fin 3) ∉ a')
    (hpq : p ++ ([2] ++ (a' ++ [2] ++ substWord (doubleGaussSubstE23E j₀ k₀) v ++ b) ++ r) ++
      q = substWord (doubleGaussSubstE23E j₀ k₀) u) :
    ∃ u₀ c₀ u₂ c, u = u₀ ++ [c₀] ++ [c] ++ v ++ u₂ ∧ a' ++ [2] = doubleGaussSubstE23E j₀ k₀ c ∧
      b ++ (r ++ q) = substWord (doubleGaussSubstE23E j₀ k₀) u₂ := by
  obtain ⟨u₀, u_rest, c₀, rfl, hpa⟩ := pref_two_sw (p := p)
    ⟨a' ++ [2] ++ substWord (doubleGaussSubstE23E j₀ k₀) v ++ b ++ r ++ q,
      by simpa only [List.append_assoc] using hpq⟩
  have hrest : [] ++ ((a' ++ [2]) ++ substWord (doubleGaussSubstE23E j₀ k₀) v ++ b) ++
      (r ++ q) = substWord (doubleGaussSubstE23E j₀ k₀) u_rest := by
    have h1 := hpq; rw [substWord_append, substWord_append, substWord_singleton] at h1
    have h2 : (p ++ [2]) ++ ((a' ++ [2] ++ substWord (doubleGaussSubstE23E j₀ k₀) v ++ b) ++
        (r ++ q)) = (substWord (doubleGaussSubstE23E j₀ k₀) u₀ ++
          doubleGaussSubstE23E j₀ k₀ c₀) ++ substWord (doubleGaussSubstE23E j₀ k₀) u_rest := by
      simpa only [List.append_assoc] using h1
    rw [hpa] at h2; simpa using List.append_cancel_left h2
  obtain ⟨u₁, u₂, c, rfl, ha_eq, hasuf, hbq⟩ := infix_sw_decomp ha' hrest
  have hlen : (substWord (doubleGaussSubstE23E j₀ k₀) u₁).length = 0 := by
    have := congrArg List.length ha_eq; have hle := hasuf.length_le
    simp only [List.nil_append, List.length_append] at this hle; omega
  obtain rfl := sw_dg_eq_nil (List.length_eq_zero_iff.1 hlen)
  exact ⟨u₀, c₀, u₂, c, by simp [List.append_assoc], by simpa using ha_eq, hbq⟩

private lemma not_ls_of_ext {jseq kseq : ℕ → ℕ} {a v b : Word3} (x₀ : Fin 3)
    (ha : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a)
    (h1 : ∀ c x : Fin 3, x ≠ 2 → [x] ++ a <:+ doubleGaussSubstE23E (jseq 0) (kseq 0) c → x = x₀)
    (h2 : ∀ c : Fin 3, a = doubleGaussSubstE23E (jseq 0) (kseq 0) c → (2 : Fin 3) = x₀) :
    ¬ (doubleGaussLang0E23E jseq kseq).IsLeftSpecial
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) := by
  rw [Language.isLeftSpecial_iff]
  have hsub : ∀ x ∈ leftExtensions (doubleGaussLang0E23E jseq kseq)
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b), x = x₀ := by
    intro x hx; rw [mem_leftExtensions_iff, mem_dg0_iff] at hx
    obtain ⟨u, _, p, q, hpq⟩ := hx; obtain ⟨a', ha', rfl⟩ := dropLast_suf_no2 ha.1 ha.2.choose_spec
    by_cases hx2 : x = 2
    · subst hx2; obtain ⟨_, _, _, c, _, ha_eq, _⟩ :=
        two_left_decomp ha' (r := []) (by simpa only [List.append_nil] using hpq)
      exact h2 c ha_eq
    · have ha'_x : (2 : Fin 3) ∉ x :: a' := fun h ↦ by
        cases h with | head => exact hx2 rfl | tail _ h => exact ha' h
      obtain ⟨_, _, c, _, _, hasuf, _⟩ := infix_sw_decomp ha'_x (b := b) (q := q)
        (by simp only [List.cons_append, List.append_assoc] at hpq ⊢; exact hpq)
      exact h1 c x hx2 (by simpa [List.append_assoc] using hasuf)
  have := (Set.ncard_le_ncard (fun x hx ↦ Set.mem_singleton_iff.2 (hsub x hx))
    (Set.toFinite _)).trans_eq (Set.ncard_singleton x₀); omega

private lemma not_rs_of_ext {jseq kseq : ℕ → ℕ} {a v b : Word3} (y₀ : Fin 3)
    (ha : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a)
    (hb : IsAnteRightBoundaryE23E (jseq 0) (kseq 0) b)
    (h : ∀ d y : Fin 3, b ++ [y] <+: doubleGaussSubstE23E (jseq 0) (kseq 0) d → y = y₀) :
    ¬ (doubleGaussLang0E23E jseq kseq).IsRightSpecial
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) := by
  rw [Language.isRightSpecial_iff]
  have hsub : ∀ y ∈ rightExtensions (doubleGaussLang0E23E jseq kseq)
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b), y = y₀ := by
    intro y hy; rw [mem_rightExtensions_iff, mem_dg0_iff] at hy
    obtain ⟨u, _, p, q, hpq⟩ := hy; obtain ⟨a', ha', rfl⟩ := dropLast_suf_no2 ha.1 ha.2.choose_spec
    obtain ⟨_, _, _, _, _, _, hbq⟩ := infix_sw_decomp ha' (b := b) (q := [y] ++ q)
      (by simpa only [List.append_assoc] using hpq)
    obtain ⟨d, _, _, hd⟩ := pref_b_sw (ppref_no2 hb.choose_spec)
      (by simpa only [List.append_assoc] using hbq)
    exact h d y hd
  have := (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.2 (hsub y hy))
    (Set.toFinite _)).trans_eq (Set.ncard_singleton y₀); omega

private lemma rep_pref_iff {p m : ℕ} {a y : Fin 3} {t : Word3} (hp : p < m) :
    List.replicate p a ++ [y] <+: List.replicate m a ++ t ↔ y = a := by
  rw [show m = p + (1 + (m - p - 1)) by omega, List.replicate_add, List.replicate_add,
    List.replicate_one, List.append_assoc, List.append_assoc]
  exact ⟨fun h ↦ by obtain ⟨_, hr⟩ := pref_cancel h
                    simp only [List.cons_append, List.cons.injEq] at hr; exact hr.1,
    fun h ↦ h ▸ ⟨List.replicate (m - p - 1) y ++ t, by simp [List.append_assoc]⟩⟩
private lemma cons_rep_suf {x a : Fin 3} {p m : ℕ} {s : Word3} (hp : p < m) :
    [x] ++ (List.replicate p a ++ s) <:+ List.replicate m a ++ s ↔ x = a :=
  ⟨fun h ↦ (rep_pref_iff (t := []) hp).1
      (by rw [← List.append_assoc] at h; simpa using (suf_cancel h).reverse),
    fun h ↦ h ▸ ⟨List.replicate (m - p - 1) x, by
      rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_one, ← List.replicate_add,
        ← List.replicate_add, show m - p - 1 + 1 + p = m by omega]⟩⟩
private lemma cons_102_suf {x : Fin 3} {m j₀ : ℕ} (hm : 1 ≤ m) :
    [x] ++ (List.replicate j₀ 0 ++ [2]) <:+ List.replicate m 1 ++ List.replicate j₀ 0 ++ [2] ↔
      x = 1 := by
  rw [List.append_assoc (List.replicate m 1)]
  exact ⟨fun h ↦ (List.mem_replicate.1 ((suf_cancel h).subset List.mem_cons_self)).2, fun h ↦ by
    subst h; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ⟨List.replicate m' 1, by simp [List.replicate_succ']⟩⟩

private lemma pref_102_0p {m j p : ℕ} {y : Fin 3} (hp : 1 ≤ p) :
    List.replicate p 0 ++ [y] <+: List.replicate m 1 ++ List.replicate j 0 ++ [2] ↔
      m = 0 ∧ ((p < j ∧ y = 0) ∨ (p = j ∧ y = 2)) := by
  constructor
  · intro h; cases m with
    | zero => rw [List.replicate_zero, List.nil_append] at h; refine ⟨rfl, ?_⟩
              rcases (by omega : p < j ∨ p = j ∨ j < p) with hlt | rfl | hgt
              · exact Or.inl ⟨hlt, (rep_pref_iff hlt).1 h⟩
              · exact Or.inr ⟨rfl, sgl_pref_iff.1 (pref_cancel h)⟩
              · have := h.length_le; simp at this; omega
    | succ _ => obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
                obtain ⟨_, hr⟩ := h; simp [List.replicate_succ] at hr
  · rintro ⟨rfl, ⟨hlt, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [List.replicate_zero, List.nil_append]; exact (rep_pref_iff hlt).2 rfl
    · simp
private lemma pref_102_1p {m j p : ℕ} {y : Fin 3} :
    List.replicate p 1 ++ [y] <+: List.replicate m 1 ++ List.replicate j 0 ++ [2] ↔
      (p < m ∧ y = 1) ∨ (p = m ∧ y = if j = 0 then 2 else 0) := by
  constructor
  · intro h; rw [List.append_assoc] at h
    rcases (by omega : p < m ∨ p = m ∨ m < p) with hlt | rfl | hgt
    · exact Or.inl ⟨hlt, (rep_pref_iff hlt).1 h⟩
    · refine Or.inr ⟨rfl, ?_⟩; have hc := pref_cancel h
      cases j with
      | zero => simpa using sgl_pref_iff.1 hc
      | succ _ => rw [List.replicate_succ, List.cons_append] at hc; simpa using sgl_pref_iff.1 hc
    · exfalso; rw [show p = m + 1 + (p - m - 1) by omega, List.replicate_add, List.replicate_add,
        List.replicate_one, List.append_assoc, List.append_assoc] at h
      have hc := pref_cancel h; cases j with
      | zero => simp at hc | succ _ => simp [List.replicate_succ] at hc
  · rintro (⟨hlt, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [List.append_assoc]; exact (rep_pref_iff hlt).2 rfl
    · cases j <;> simp [List.replicate_succ]
private lemma pref_102_nil_iff {m j : ℕ} {y : Fin 3} :
    [y] <+: List.replicate m 1 ++ List.replicate j 0 ++ [2] ↔
      (if m = 0 then if j = 0 then 2 else 0 else 1) = y := by
  rw [show ([y] : Word3) = List.replicate 0 1 ++ [y] by rfl, pref_102_1p]
  cases m with
  | zero => simp only [lt_self_iff_false, false_and, true_and, false_or, ↓reduceIte]; exact eq_comm
  | succ k => have h0 : ¬ (0 = k + 1) := Nat.zero_ne_add_one k
              simp only [Nat.succ_pos, true_and, h0, false_and, or_false]; exact eq_comm
private lemma pref_102_1k0p {k m j p : ℕ} {y : Fin 3} (_hk : 1 ≤ k) (hp : 1 ≤ p) :
    List.replicate k 1 ++ List.replicate p 0 ++ [y] <+:
        List.replicate m 1 ++ List.replicate j 0 ++ [2] ↔
      k = m ∧ ((p < j ∧ y = 0) ∨ (p = j ∧ y = 2)) := by
  constructor
  · intro h; rcases (by omega : k = m ∨ k < m ∨ m < k) with rfl | hlt | hgt
    · rw [List.append_assoc, List.append_assoc] at h
      exact ⟨rfl, ((pref_102_0p (m := 0) hp).1 (by simpa using pref_cancel h)).2⟩
    · exfalso; rw [show m = k + 1 + (m - k - 1) by omega, List.replicate_add, List.replicate_add,
        List.replicate_one] at h; simp only [List.append_assoc] at h
      have hc := pref_cancel h; obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      obtain ⟨_, hr⟩ := hc; simp [List.replicate_succ] at hr
    · exfalso; rw [show k = m + 1 + (k - m - 1) by omega, List.replicate_add, List.replicate_add,
        List.replicate_one] at h; simp only [List.append_assoc] at h
      have hc := pref_cancel h; cases j with
      | zero => simp at hc | succ _ => simp [List.replicate_succ] at hc
  · rintro ⟨rfl, h'⟩; have hp' := (pref_102_0p (m := 0) hp).2 ⟨rfl, h'⟩
    rw [List.replicate_zero, List.nil_append] at hp'; rw [List.append_assoc, List.append_assoc]
    obtain ⟨r, hr⟩ := hp'
    exact ⟨r, by simpa [List.append_assoc] using congrArg (List.replicate k 1 ++ ·) hr⟩

/-- Sharp left-special boundary restriction for `(e, 23, e)`. -/
theorem leftSpecial_ante_eq_doubleGaussLang0E23E (jseq kseq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a)
    (hls : (doubleGaussLang0E23E jseq kseq).IsLeftSpecial
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b)) :
    a = List.replicate (jseq 0) 0 ++ [2] ∨
      (1 ≤ kseq 0 ∧ a = List.replicate (kseq 0) 1 ++ List.replicate (jseq 0) 0 ++ [2]) := by
  rcases (isAnteLeftBoundaryE23E_iff_forms (jseq 0) (kseq 0) a).1 ha with
    ⟨p, hp, rfl⟩ | ⟨p, hp1, hp2, rfl⟩
  · rcases (by omega : p < jseq 0 ∨ p = jseq 0 ∨ p = jseq 0 + 1) with hlt | rfl | rfl
    · exfalso; refine not_ls_of_ext 0 ha (fun c _ _ hc ↦ ?_) (fun c hlen ↦ ?_) hls
      · rcases fin3_cases c with rfl | rfl | rfl
        · rw [dg_0] at hc; exact (cons_rep_suf (Nat.lt_succ_of_lt hlt)).1 hc
        · rw [dg_1] at hc; exact (cons_rep_suf hlt).1
            (suf_app_le (by simpa only [List.append_assoc] using hc) (by simp; omega))
        · rw [dg_2] at hc; exact (cons_rep_suf hlt).1
            (suf_app_le (by simpa only [List.append_assoc] using hc) (by simp; omega))
      · rcases fin3_cases c with rfl | rfl | rfl <;>
        · have hlen' := congrArg List.length hlen
          simp only [doubleGaussSubstE23E_apply, List.length_append, List.length_replicate,
            List.length_cons, List.length_nil] at hlen'
          omega
    · exact Or.inl rfl
    · exfalso; refine not_ls_of_ext 2 ha (fun c _ _ hc ↦ ?_) (fun _ _ ↦ rfl) hls
      exfalso; rcases fin3_cases c with rfl | rfl | rfl
      · rw [dg_0] at hc; have := hc.length_le; simp at this
      · have h0 := count_le_suf (0 : Fin 3) hc; rw [dg_cnt0] at h0
        simp [List.count_cons] at h0; omega
      · have h0 := count_le_suf (0 : Fin 3) hc; rw [dg_cnt0] at h0
        simp [List.count_cons] at h0; omega
  · rcases (by omega : p < kseq 0 ∨ p = kseq 0 ∨ p = kseq 0 + 1) with hlt | rfl | rfl
    · exfalso; refine not_ls_of_ext 1 ha (fun c _ _ hc ↦ ?_) (fun c heq ↦ ?_) hls
      · rcases fin3_cases c with rfl | rfl | rfl
        · have h1 := count_le_suf (1 : Fin 3) hc; rw [dg_cnt1] at h1
          simp [List.count_cons] at h1; omega
        · rw [dg_1] at hc
          exact (cons_rep_suf (Nat.lt_succ_of_lt hlt)).1
            (by simpa only [List.append_assoc] using hc)
        · rw [dg_2] at hc; exact (cons_rep_suf hlt).1 (by simpa only [List.append_assoc] using hc)
      · rcases fin3_cases c with rfl | rfl | rfl
        · have h1 := congrArg (List.count (1 : Fin 3)) heq; rw [dg_cnt1] at h1; simp at h1; omega
        · rw [dg_1] at heq; have := congrArg List.length heq; simp at this; omega
        · rw [dg_2] at heq; have := congrArg List.length heq; simp at this; omega
    · exact Or.inr ⟨hp1, rfl⟩
    · exfalso; refine not_ls_of_ext 2 ha (fun c _ _ hc ↦ ?_) (fun _ _ ↦ rfl) hls
      exfalso; rcases fin3_cases c with rfl | rfl | rfl <;>
        (have hlen := hc.length_le; simp only [doubleGaussSubstE23E_apply, List.length_append,
          List.length_replicate, List.length_cons, List.length_nil] at hlen; omega)

/-- Sharp right-special boundary restriction for `(e, 23, e)`. -/
theorem rightSpecial_ante_eq_doubleGaussLang0E23E (jseq kseq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a)
    (hb : IsAnteRightBoundaryE23E (jseq 0) (kseq 0) b)
    (hrs : (doubleGaussLang0E23E jseq kseq).IsRightSpecial
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b)) :
    b = [] ∨ (1 ≤ jseq 0 ∧ kseq 0 = 0 ∧ b = List.replicate (jseq 0) 0) ∨
      (1 ≤ kseq 0 ∧ b = List.replicate (kseq 0) 1) := by
  let L₀ := doubleGaussLang0E23E jseq kseq; let σ₀ := doubleGaussSubstE23E (jseq 0) (kseq 0)
  have hrep0 : ∀ p, 1 ≤ p → p ≤ jseq 0 → (p = jseq 0 ∧ kseq 0 = 0) ∨
      ¬ L₀.IsRightSpecial (a ++ substWord σ₀ v ++ List.replicate p 0) := fun p hp1 hp2 ↦ by
    by_cases hcond : p = jseq 0 ∧ kseq 0 = 0
    · exact Or.inl hcond
    · refine Or.inr (not_rs_of_ext 0 ha ((isAnteRightBoundaryE23E_iff_forms (jseq 0) (kseq 0) _).2
          (Or.inl ⟨p, by omega, rfl⟩)) fun d y hd ↦ ?_)
      rcases fin3_cases d with rfl | rfl | rfl
      · rw [dg_0_eq, pref_102_0p hp1] at hd; omega
      · rw [dg_1, pref_102_0p hp1] at hd; omega
      · rw [dg_2, pref_102_0p hp1] at hd; omega
  have hrep10 : ∀ m p, 1 ≤ m → 1 ≤ p → p ≤ jseq 0 → (m = kseq 0 ∨ m = kseq 0 + 1) →
      ¬ L₀.IsRightSpecial (a ++ substWord σ₀ v ++ (List.replicate m 1 ++ List.replicate p 0)) := by
    intro m p hm1 hp1 hp2 hm
    have hbnd : IsAnteRightBoundaryE23E (jseq 0) (kseq 0)
        (List.replicate m 1 ++ List.replicate p 0) :=
      (isAnteRightBoundaryE23E_iff_forms (jseq 0) (kseq 0) _).2 (hm.elim
        (fun h ↦ Or.inr (Or.inr (Or.inl ⟨p, hp1, hp2, h ▸ rfl⟩)))
        (fun h ↦ Or.inr (Or.inr (Or.inr ⟨p, hp1, hp2, h ▸ rfl⟩))))
    refine not_rs_of_ext (if p < jseq 0 then 0 else 2) ha hbnd fun d y hd ↦ ?_
    rcases fin3_cases d with rfl | rfl | rfl
    · rw [dg_0_eq, pref_102_1k0p hm1 hp1] at hd; omega
    · rw [dg_1, pref_102_1k0p hm1 hp1] at hd; split_ifs <;> omega
    · rw [dg_2, pref_102_1k0p hm1 hp1] at hd; split_ifs <;> omega
  rcases (isAnteRightBoundaryE23E_iff_forms (jseq 0) (kseq 0) b).1 hb with
    ⟨p, hp, rfl⟩ | ⟨p, hp1, hp2, rfl⟩ | ⟨p, hp1, hp2, rfl⟩ | ⟨p, hp1, hp2, rfl⟩
  · rcases (by omega : p = 0 ∨ 1 ≤ p ∧ p ≤ jseq 0 ∨ p = jseq 0 + 1) with rfl | ⟨hp1, hp2⟩ | rfl
    · exact Or.inl rfl
    · exact (hrep0 p hp1 hp2).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ Or.inr (Or.inl ⟨hp1, h2, rfl⟩))
        (absurd hrs ·)
    · exfalso; refine not_rs_of_ext 2 ha hb (fun d y hd ↦ ?_) hrs
      rcases fin3_cases d with rfl | rfl | rfl
      · rw [dg_0_eq, pref_102_0p (Nat.succ_pos _)] at hd; omega
      · rw [dg_1, pref_102_0p (Nat.succ_pos _)] at hd; omega
      · rw [dg_2, pref_102_0p (Nat.succ_pos _)] at hd; omega
  · rcases (by omega : p < kseq 0 ∨ p = kseq 0 ∧ 1 ≤ kseq 0 ∨ p = kseq 0 + 1) with
      hlt | ⟨rfl, hk1⟩ | rfl
    · exfalso; refine not_rs_of_ext 1 ha hb (fun d y hd ↦ ?_) hrs
      rcases fin3_cases d with rfl | rfl | rfl
      · rw [dg_0_eq, pref_102_1p] at hd; omega
      · rw [dg_1, pref_102_1p] at hd; omega
      · rw [dg_2, pref_102_1p] at hd; omega
    · exact Or.inr (Or.inr ⟨hk1, rfl⟩)
    · exfalso; refine not_rs_of_ext (if jseq 0 = 0 then 2 else 0) ha hb (fun d y hd ↦ ?_) hrs
      rcases fin3_cases d with rfl | rfl | rfl
      · rw [dg_0_eq, pref_102_1p] at hd; omega
      · rw [dg_1, pref_102_1p] at hd; rcases hd with ⟨_, _⟩ | ⟨_, hy⟩ <;> [omega; exact hy]
      · rw [dg_2, pref_102_1p] at hd; omega
  · by_cases hk : kseq 0 = 0
    · have hrs' : L₀.IsRightSpecial (a ++ substWord σ₀ v ++ List.replicate p 0) := by
        dsimp only [L₀, σ₀]; simpa [hk] using hrs
      exact (hrep0 p hp1 hp2).elim (fun ⟨h1, _⟩ ↦ h1 ▸ Or.inr (Or.inl ⟨hp1, hk, by simp [hk]⟩))
        (absurd hrs' ·)
    · exact absurd hrs (hrep10 (kseq 0) p (by omega) hp1 hp2 (Or.inl rfl))
  · exact absurd hrs (hrep10 (kseq 0 + 1) p (Nat.succ_pos _) hp1 hp2 (Or.inr rfl))

/-- Bispecial boundary restrictions (`prop:e-23-e-bispecial-a-b`). -/
theorem prop_e23e_bispecial_a_b (jseq kseq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a)
    (hb : IsAnteRightBoundaryE23E (jseq 0) (kseq 0) b) :
    ((doubleGaussLang0E23E jseq kseq).IsLeftSpecial
        (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) →
      a = List.replicate (jseq 0) 0 ++ [2] ∨
        a = List.replicate (kseq 0) 1 ++ List.replicate (jseq 0) 0 ++ [2]) ∧
    ((doubleGaussLang0E23E jseq kseq).IsRightSpecial
        (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) →
      b = [] ∨ b = List.replicate (jseq 0) 0 ∨ b = List.replicate (kseq 0) 1) :=
  ⟨fun h ↦ (leftSpecial_ante_eq_doubleGaussLang0E23E jseq kseq ha h).imp id And.right,
    fun h ↦ (rightSpecial_ante_eq_doubleGaussLang0E23E jseq kseq ha hb h).imp id
      (Or.imp (fun h' ↦ h'.2.2) And.right)⟩

/-! ### 5. Extension Set Formula (`prop:e-23-e-extension`) -/

/-- Left extension map `α^L_{a, k₀} : Fin 3 → Option (Fin 3)` for `(e, 23, e)`. -/
def leftExtMapE23E (k₀ : ℕ) (a : Word3) (c : Fin 3) : Option (Fin 3) :=
  if k₀ = 0 then some c else if (1 : Fin 3) ∈ a then
    match c with | 0 => none | 1 => some 1 | 2 => some 2
  else match c with | 0 => some 0 | 1 => some 1 | 2 => some 1
theorem leftExtMapE23E_def (k₀ : ℕ) (a : Word3) (c : Fin 3) : leftExtMapE23E k₀ a c =
    if k₀ = 0 then some c else if (1 : Fin 3) ∈ a then
      match c with | 0 => none | 1 => some 1 | 2 => some 2
    else match c with | 0 => some 0 | 1 => some 1 | 2 => some 1 := by rfl
@[simp, grind =] theorem leftExtMapE23E_apply (k₀ : ℕ) (a : Word3) (c : Fin 3) :
    leftExtMapE23E k₀ a c = if k₀ = 0 then some c else if (1 : Fin 3) ∈ a then
      match c with | 0 => none | 1 => some 1 | 2 => some 2
    else match c with | 0 => some 0 | 1 => some 1 | 2 => some 1 := by rfl
theorem leftExtMapE23E_col1 (j₀ : ℕ) (c : Fin 3) :
    leftExtMapE23E 0 (List.replicate j₀ 0 ++ [2]) c = some c := by simp
theorem leftExtMapE23E_col2 {k₀ : ℕ} (hk : 1 ≤ k₀) (j₀ : ℕ) (c : Fin 3) :
    leftExtMapE23E k₀ (List.replicate j₀ 0 ++ [2]) c =
      match c with | 0 => some 0 | 1 => some 1 | 2 => some 1 := by
  have hk0 : k₀ ≠ 0 := by omega
  have h1 : (1 : Fin 3) ∉ List.replicate j₀ 0 ++ [2] := by simp
  simp [hk0, h1]
theorem leftExtMapE23E_col3 {k₀ : ℕ} (hk : 1 ≤ k₀) (j₀ : ℕ) (c : Fin 3) :
    leftExtMapE23E k₀ (List.replicate k₀ 1 ++ List.replicate j₀ 0 ++ [2]) c =
      match c with | 0 => none | 1 => some 1 | 2 => some 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k₀ = k' + 1 := ⟨k₀ - 1, by omega⟩; simp [List.replicate_succ]

/-- Right extension map `α^R_{b, j₀, k₀} : Fin 3 → Option (Fin 3)` for `(e, 23, e)`. -/
def rightExtMapE23E (j₀ k₀ : ℕ) (b : Word3) (d : Fin 3) : Option (Fin 3) :=
  if b = [] then if d = 2 then some (if k₀ = 0 then if j₀ = 0 then 2 else 0 else 1) else some d
  else if (0 : Fin 3) ∈ b then if d = 0 then some 0 else if d = 2 ∧ k₀ = 0 then some 2 else none
  else match d with | 0 => none | 1 => some 1 | 2 => some (if j₀ = 0 then 2 else 0)
theorem rightExtMapE23E_def (j₀ k₀ : ℕ) (b : Word3) (d : Fin 3) : rightExtMapE23E j₀ k₀ b d =
    if b = [] then if d = 2 then some (if k₀ = 0 then if j₀ = 0 then 2 else 0 else 1) else some d
    else if (0 : Fin 3) ∈ b then if d = 0 then some 0 else if d = 2 ∧ k₀ = 0 then some 2 else none
    else match d with | 0 => none | 1 => some 1 | 2 => some (if j₀ = 0 then 2 else 0) := by rfl
@[simp, grind =] theorem rightExtMapE23E_apply (j₀ k₀ : ℕ) (b : Word3) (d : Fin 3) :
    rightExtMapE23E j₀ k₀ b d = if b = [] then
      if d = 2 then some (if k₀ = 0 then if j₀ = 0 then 2 else 0 else 1) else some d
    else if (0 : Fin 3) ∈ b then if d = 0 then some 0 else if d = 2 ∧ k₀ = 0 then some 2 else none
    else match d with | 0 => none | 1 => some 1 | 2 => some (if j₀ = 0 then 2 else 0) := by rfl
theorem rightExtMapE23E_col1 (d : Fin 3) : rightExtMapE23E 0 0 [] d = some d := by
  by_cases hd : d = 2 <;> simp [hd]
theorem rightExtMapE23E_col2 {k₀ : ℕ} (hk : 1 ≤ k₀) (d : Fin 3) :
    rightExtMapE23E 0 k₀ [] d = if d = 2 then some 1 else some d := by simp [show k₀ ≠ 0 by omega]
theorem rightExtMapE23E_col3 {k₀ : ℕ} (hk : 1 ≤ k₀) (d : Fin 3) :
    rightExtMapE23E 0 k₀ (List.replicate k₀ 1) d =
      match d with | 0 => none | 1 => some 1 | 2 => some 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k₀ = k' + 1 := ⟨k₀ - 1, by omega⟩; simp [List.replicate_succ]
theorem rightExtMapE23E_col4 {j₀ : ℕ} (hj : 1 ≤ j₀) (d : Fin 3) :
    rightExtMapE23E j₀ 0 [] d = if d = 2 then some 0 else some d := by simp [show j₀ ≠ 0 by omega]
theorem rightExtMapE23E_col5 {j₀ : ℕ} (hj : 1 ≤ j₀) (d : Fin 3) :
    rightExtMapE23E j₀ 0 (List.replicate j₀ 0) d =
      match d with | 0 => some 0 | 1 => none | 2 => some 2 := by
  obtain ⟨j', rfl⟩ : ∃ j', j₀ = j' + 1 := ⟨j₀ - 1, by omega⟩
  fin_cases d <;> simp [List.replicate_succ]
theorem rightExtMapE23E_col6 {j₀ k₀ : ℕ} (_hj : 1 ≤ j₀) (hk : 1 ≤ k₀) (d : Fin 3) :
    rightExtMapE23E j₀ k₀ [] d = if d = 2 then some 1 else some d := by simp [show k₀ ≠ 0 by omega]
theorem rightExtMapE23E_col7 {j₀ k₀ : ℕ} (hj : 1 ≤ j₀) (hk : 1 ≤ k₀) (d : Fin 3) :
    rightExtMapE23E j₀ k₀ (List.replicate k₀ 1) d =
      match d with | 0 => none | 1 => some 1 | 2 => some 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k₀ = k' + 1 := ⟨k₀ - 1, by omega⟩
  simp [show j₀ ≠ 0 by omega, List.replicate_succ]

private lemma leftExt_case {x a : Fin 3} {P Q : Prop} (ha : a ≠ 2) (hP : P ↔ x = a) (hQ : ¬ Q) :
    some a = some x ↔ (x ≠ 2 ∧ P) ∨ (x = 2 ∧ Q) :=
  ⟨fun h ↦ by cases h; exact Or.inl ⟨ha, hP.2 rfl⟩,
    fun h ↦ h.elim (fun h' ↦ congrArg some (hP.1 h'.2).symm) (fun h' ↦ (hQ h'.2).elim)⟩
private lemma leftExt_two_case {j₀ k₀ : ℕ} {a : Word3} {x : Fin 3}
    (ha : a = doubleGaussSubstE23E j₀ k₀ 2) : some (2 : Fin 3) = some x ↔
      (x ≠ 2 ∧ [x] ++ a <:+ doubleGaussSubstE23E j₀ k₀ 2) ∨
      (x = (2 : Fin 3) ∧ (2 : Fin 3) = 2 ∧ a = doubleGaussSubstE23E j₀ k₀ 2) :=
  ⟨fun h ↦ by cases h; exact Or.inr ⟨rfl, rfl, ha⟩,
    fun h ↦ h.elim (fun ⟨_, hs⟩ ↦ by rw [← ha] at hs; have := hs.length_le; simp at this)
      (·.1 ▸ rfl)⟩

private lemma leftExtMap_iff {j₀ k₀ : ℕ} {a : Word3} {c x : Fin 3}
    (ha : a = List.replicate j₀ 0 ++ [2] ∨
      a = List.replicate k₀ 1 ++ List.replicate j₀ 0 ++ [2]) :
    leftExtMapE23E k₀ a c = some x ↔
      (x ≠ 2 ∧ [x] ++ a <:+ doubleGaussSubstE23E j₀ k₀ c) ∨
      (x = 2 ∧ c = 2 ∧ a = doubleGaussSubstE23E j₀ k₀ 2) := by
  have hrep0 : leftExtMapE23E k₀ (List.replicate j₀ 0 ++ [2]) c = some x ↔
      (x ≠ 2 ∧ [x] ++ (List.replicate j₀ 0 ++ [2]) <:+ doubleGaussSubstE23E j₀ k₀ c) ∨
      (x = 2 ∧ c = 2 ∧ List.replicate j₀ 0 ++ [2] = doubleGaussSubstE23E j₀ k₀ 2) := by
    by_cases hk : k₀ = 0
    · subst hk; rcases fin3_cases c with rfl | rfl | rfl
      · rw [leftExtMapE23E_col1, dg_0]
        exact leftExt_case (by decide) (cons_rep_suf (Nat.lt_succ_self j₀)) (by simp)
      · rw [leftExtMapE23E_col1, dg_1]
        exact leftExt_case (by decide) (cons_102_suf (Nat.succ_pos 0)) (by simp)
      · rw [leftExtMapE23E_col1]; exact leftExt_two_case (j₀ := j₀) (k₀ := 0) (by rw [dg_2]; simp)
    · have hk1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk
      rcases fin3_cases c with rfl | rfl | rfl
      · rw [leftExtMapE23E_col2 hk1, dg_0]
        exact leftExt_case (by decide) (cons_rep_suf (Nat.lt_succ_self j₀)) (by simp)
      · rw [leftExtMapE23E_col2 hk1, dg_1]
        exact leftExt_case (by decide) (cons_102_suf (Nat.succ_pos k₀)) (by simp)
      · rw [leftExtMapE23E_col2 hk1, dg_2]; dsimp only
        exact leftExt_case (by decide) (cons_102_suf hk1) fun ⟨_, heq⟩ ↦ by
          have := congrArg List.length heq; simp [List.length_replicate] at this; omega
  rcases ha with rfl | rfl
  · exact hrep0
  · by_cases hk : k₀ = 0
    · subst hk; simpa using hrep0
    · have hk1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk; rcases fin3_cases c with rfl | rfl | rfl
      · rw [leftExtMapE23E_col3 hk1]; dsimp only; simp only [reduceCtorEq, false_iff]
        rintro (⟨_, h⟩ | h)
        · have h1 := count_le_suf (1 : Fin 3) h; rw [dg_cnt1] at h1
          simp [List.count_cons] at h1; omega
        · simp at h
      · rw [leftExtMapE23E_col3 hk1, dg_1, List.append_assoc (List.replicate k₀ 1),
          List.append_assoc (List.replicate (k₀ + 1) 1)]
        exact leftExt_case (by decide) (cons_rep_suf (Nat.lt_succ_self k₀)) (by simp)
      · rw [leftExtMapE23E_col3 hk1]; dsimp only
        exact leftExt_two_case (j₀ := j₀) (k₀ := k₀) (dg_2 j₀ k₀).symm

private lemma rightExtMap_nil_iff {j₀ k₀ : ℕ} {d y : Fin 3} :
    rightExtMapE23E j₀ k₀ [] d = some y ↔ [y] <+: doubleGaussSubstE23E j₀ k₀ d := by
  rcases fin3_cases d with rfl | rfl | rfl <;> [rw [dg_0_eq]; rw [dg_1]; rw [dg_2]] <;>
    (rw [pref_102_nil_iff]; simp)

private lemma rightExtMap_iff {j₀ k₀ : ℕ} {b : Word3} {d y : Fin 3}
    (hb : b = [] ∨ b = List.replicate j₀ 0 ∨ b = List.replicate k₀ 1) :
    rightExtMapE23E j₀ k₀ b d = some y ↔ b ++ [y] <+: doubleGaussSubstE23E j₀ k₀ d := by
  rcases hb with rfl | rfl | rfl
  · exact rightExtMap_nil_iff
  · by_cases hj : j₀ = 0
    · subst hj; rw [List.replicate_zero, List.nil_append]; exact rightExtMap_nil_iff
    · have hj1 : 1 ≤ j₀ := Nat.pos_of_ne_zero hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rcases fin3_cases d with rfl | rfl | rfl
      · rw [dg_0_eq, pref_102_0p hj1]
        have hval : rightExtMapE23E (j' + 1) k₀ (List.replicate (j' + 1) 0) 0 = some 0 := by
          simp [List.replicate_succ]
        rw [hval, Option.some.injEq]
        exact ⟨fun h ↦ ⟨rfl, Or.inl ⟨by omega, h.symm⟩⟩,
          fun ⟨_, h⟩ ↦ by rcases h with ⟨_, rfl⟩ | ⟨h', _⟩ <;> [rfl; omega]⟩
      · rw [dg_1, pref_102_0p hj1]; simp [List.replicate_succ]
      · rw [dg_2, pref_102_0p hj1]; by_cases hk : k₀ = 0
        · subst hk; rw [rightExtMapE23E_col5 hj1]
          exact ⟨fun h ↦ ⟨rfl, Or.inr ⟨rfl, by simpa using h.symm⟩⟩,
            fun ⟨_, h⟩ ↦ by rcases h with ⟨h', _⟩ | ⟨_, rfl⟩ <;> [omega; rfl]⟩
        · simp [List.replicate_succ, hk]
  · by_cases hk : k₀ = 0
    · subst hk; rw [List.replicate_zero, List.nil_append]; exact rightExtMap_nil_iff
    · have hk1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rcases fin3_cases d with rfl | rfl | rfl
      · rw [dg_0_eq, pref_102_1p]; simp [List.replicate_succ]
      · rw [dg_1, pref_102_1p]
        have hval : rightExtMapE23E j₀ (k' + 1) (List.replicate (k' + 1) 1) 1 = some 1 := by
          simp [List.replicate_succ]
        rw [hval, Option.some.injEq]
        exact ⟨fun h ↦ Or.inl ⟨by omega, h.symm⟩,
          fun h ↦ by rcases h with ⟨_, rfl⟩ | ⟨h', _⟩ <;> [rfl; omega]⟩
      · rw [dg_2, pref_102_1p]; by_cases hj : j₀ = 0
        · subst hj; rw [rightExtMapE23E_col3 hk1]
          exact ⟨fun h ↦ Or.inr ⟨rfl, by simpa using h.symm⟩,
            fun h ↦ by rcases h with ⟨h', _⟩ | ⟨_, rfl⟩ <;> [omega; rfl]⟩
        · rw [rightExtMapE23E_col7 (Nat.pos_of_ne_zero hj) hk1]
          exact ⟨fun h ↦ Or.inr ⟨rfl, by simpa [hj] using h.symm⟩,
            fun h ↦ by rcases h with ⟨h', _⟩ | ⟨_, rfl⟩ <;> [omega; simp [hj]]⟩

private lemma dg_eq_2_of_ante {j₀ k₀ : ℕ} {a : Word3} {c : Fin 3}
    (ha : a = List.replicate j₀ 0 ++ [2] ∨
      a = List.replicate k₀ 1 ++ List.replicate j₀ 0 ++ [2])
    (heq : a = doubleGaussSubstE23E j₀ k₀ c) : c = 2 := by
  rcases fin3_cases c with rfl | rfl | rfl
  · have h0 := congrArg (List.count (0 : Fin 3)) heq; rw [dg_cnt0] at h0
    rcases ha with h | h <;> rw [h] at h0 <;>
      simp [count_rep_ne (by decide : (0 : Fin 3) ≠ 1)] at h0
  · have h1 := congrArg (List.count (1 : Fin 3)) heq; rw [dg_cnt1] at h1
    rcases ha with h | h <;> rw [h] at h1 <;>
      simp [count_rep_ne (by decide : (1 : Fin 3) ≠ 0)] at h1
  · rfl

/-- Extension set formula (`prop:e-23-e-extension`). -/
theorem biExtensions_ante_doubleGaussLang0E23E (jseq kseq : ℕ → ℕ) {v a b : Word3}
    (ha : a = List.replicate (jseq 0) 0 ++ [2] ∨
      a = List.replicate (kseq 0) 1 ++ List.replicate (jseq 0) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (jseq 0) 0 ∨ b = List.replicate (kseq 0) 1) :
    biExtensions (doubleGaussLang0E23E jseq kseq)
        (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) =
      {p : Fin 3 × Fin 3 | ∃ c d : Fin 3,
        (c, d) ∈ biExtensions (doubleGaussLangE23E jseq kseq 1) v ∧
        leftExtMapE23E (kseq 0) a c = some p.1 ∧
        rightExtMapE23E (jseq 0) (kseq 0) b d = some p.2} := by
  have ha_bnd : IsAnteLeftBoundaryE23E (jseq 0) (kseq 0) a :=
    (isAnteLeftBoundaryE23E_iff_forms (jseq 0) (kseq 0) a).2 (ha.elim (fun h ↦ Or.inl
      ⟨jseq 0, by omega, h⟩) fun h ↦ if hk : kseq 0 = 0 then Or.inl ⟨jseq 0, by omega, by
        simp only [hk, List.replicate_zero, List.nil_append] at h; exact h⟩
      else Or.inr ⟨kseq 0, by omega, by omega, h⟩)
  have hb_bnd : IsAnteRightBoundaryE23E (jseq 0) (kseq 0) b :=
    (isAnteRightBoundaryE23E_iff_forms (jseq 0) (kseq 0) b).2
      (hb.elim (fun h ↦ Or.inl ⟨0, by omega, h⟩) (Or.elim · (fun h ↦ Or.inl ⟨jseq 0, by omega, h⟩)
        fun h ↦ if hk : kseq 0 = 0 then
          Or.inl ⟨0, by omega, by simp only [hk, List.replicate_zero] at h; exact h⟩
          else Or.inr (Or.inl ⟨kseq 0, by omega, by omega, h⟩)))
  ext ⟨x, y⟩; simp only [mem_biExtensions_iff, Set.mem_ofPred_eq]; constructor
  · intro hxy; rw [mem_dg0_iff] at hxy; obtain ⟨u, hu, p, q, hpq⟩ := hxy
    obtain ⟨a', ha', rfl⟩ := dropLast_suf_no2 ha_bnd.1 ha_bnd.2.choose_spec
    have h2b := ppref_no2 hb_bnd.choose_spec
    by_cases hx2 : x = 2
    · subst hx2; obtain ⟨u₀, c₀, u₂, c, rfl, ha_eq, hbq⟩ :=
        two_left_decomp ha' (r := [y]) (by simpa only [List.append_assoc] using hpq)
      obtain ⟨d, u₂', rfl, hbd⟩ := pref_b_sw h2b (by simpa only [List.append_assoc] using hbq)
      obtain rfl := dg_eq_2_of_ante ha ha_eq
      exact ⟨2, d, (doubleGaussLangE23E jseq kseq 1).factor_closed (u := u₀ ++ [c₀]) (w := u₂')
        (by simpa [List.append_assoc] using hu),
        (leftExtMap_iff ha).2 (Or.inr ⟨rfl, rfl, ha_eq⟩), (rightExtMap_iff hb).2 hbd⟩
    · have ha'_x : (2 : Fin 3) ∉ x :: a' := fun h ↦ by
        cases h with | head => exact hx2 rfl | tail _ h => exact ha' h
      obtain ⟨u₁, u₂, c, rfl, _, hasuf, hbq⟩ := infix_sw_decomp ha'_x (b := b) (q := [y] ++ q)
        (by simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using hpq)
      obtain ⟨d, u₂', rfl, hbd⟩ := pref_b_sw h2b (by simpa only [List.append_assoc] using hbq)
      exact ⟨c, d, (doubleGaussLangE23E jseq kseq 1).factor_closed (u := u₁) (w := u₂')
        (by simpa [List.append_assoc] using hu),
        (leftExtMap_iff ha).2 (Or.inl ⟨hx2, by simpa [List.append_assoc] using hasuf⟩),
        (rightExtMap_iff hb).2 hbd⟩
  · rintro ⟨c, d, hcd, hl, hr⟩; obtain ⟨t, ht⟩ := (rightExtMap_iff hb).1 hr
    rcases (leftExtMap_iff ha).1 hl with ⟨_, ⟨r, hrc⟩⟩ | ⟨rfl, rfl, ha_eq⟩
    · rw [mem_dg0_iff]; refine ⟨[c] ++ v ++ [d], hcd, r, t, ?_⟩
      rw [substWord_append, substWord_append, substWord_singleton, substWord_singleton, ← hrc, ← ht]
      simp [List.append_assoc]
    · obtain ⟨c', hc'⟩ := exists_cons_mem_of_two_cons_mem_doubleGaussLangE23E jseq kseq 1
        (by simp : v ++ [d] ≠ []) (by simpa [List.append_assoc] using hcd)
      rw [mem_dg0_iff]; refine ⟨[c', 2] ++ v ++ [d],
        by simpa [List.append_assoc] using hc', dgPre (jseq 0) (kseq 0) c', t, ?_⟩
      simp only [substWord_cons, substWord_append, substWord_nil, List.append_nil]
      rw [dg_eq_pre_two (jseq 0) (kseq 0) c', ← ha_eq, ← ht]; simp [List.append_assoc]

end Papers.arxiv_2410_02032

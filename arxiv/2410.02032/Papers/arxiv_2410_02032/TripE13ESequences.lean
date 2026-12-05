module

public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TripE13EFactors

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
# Antecedents, Extended Images, and Right Special Chains for `T(e, 13, e)`

Formalization of the first half of Section 9.3 (`prop:e-13-e-ante` repaired, `prop:e-13-e-extimg`,
and `lem:e-13-e-ordered` with sequences `v_m, w_m`) of Garrity–Osterman (`arXiv:2410.02032`),
proved under standard Lean axioms.

## Main declarations
* `prop_e13e_ante`, `counterexample_prop_e13e_ante_nil`, `prop_e13e_extimg`: antecedent and
  extended-image structure of right special factors (`prop:e-13-e-ante`, `prop:e-13-e-extimg`).
* `seqPairE13E`, `seqVE13E`, `seqWE13E`, `seqVE13E_recur`, `seqWE13E_recur`,
  `substWord_gaussSubst_rep_zero`, `lem_e13e_ordered`, `example_seqVW_e13e_L2572`:
  suffix-ordered right special factor chains `v_m, w_m` (`lem:e-13-e-ordered`) and the
  `(1, 0, 0, ...)` example.
* `not_zero_and_one_rs_e13e` and Section 9.3 de-substitution / coding-substitution utilities
  supporting `lem:e-13-e-complete` and `lem:e-13-e-cases`.

## Formalization notes
1. `prop:e-13-e-ante` omits the `v = ε` case `w = 1^j` (`1 ≤ j ≤ k_0`) when `w` is Type 1
   (`counterexample_prop_e13e_ante_nil`).
-/

public section

namespace Papers.arxiv_2410_02032

/-! ### 1. Word and De-substitution Utilities -/

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

private lemma exists_snoc {α : Type*} {l : List α} (h : l ≠ []) : ∃ l' x, l = l' ++ [x] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton l' x _ => exact ⟨l', x, rfl⟩

private lemma append_sgl_inj {α : Type*} {u v : List α} {a b : α} (h : u ++ [a] = v ++ [b]) :
    u = v ∧ a = b := by
  have := congrArg List.length h; simp at this; simpa using List.append_inj h (by omega)

private lemma pref_app_le {α : Type*} {u v w : List α} (h : u <+: v ++ w)
    (hl : u.length ≤ v.length) : u <+: v := by
  obtain ⟨_, ht⟩ := h; have ht' := congrArg (List.take u.length) ht
  rw [List.take_append_of_le_length hl, List.take_append_of_le_length le_rfl,
    List.take_length] at ht'
  exact ht' ▸ List.take_prefix u.length v

private lemma suf_app_le {α : Type*} {u v w : List α} (h : u <:+ v ++ w)
    (hl : u.length ≤ w.length) : u <:+ w := by
  have hrev := (pref_app_le (by simpa [List.reverse_append] using h.reverse)
    (by simpa using hl)).reverse
  simpa only [List.reverse_reverse] using hrev

private lemma only_zero_eq_rep {l : Word3} (h : ∀ y ∈ l, y = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons y _ ih =>
    obtain rfl : y = 0 := h y List.mem_cons_self
    rw [List.length_cons, List.replicate_succ, ← ih fun z hz ↦ h z (.tail _ hz)]

private lemma rep0_only_zero {m : ℕ} : ∀ y ∈ List.replicate m (0 : Fin 3), y = 0 := fun _ hy ↦
  (List.mem_replicate.1 hy).2

private lemma split_first_nz {w : Word3} (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) :
    ∃ z r : Word3, ∃ x : Fin 3, (∀ y ∈ z, y = 0) ∧ x ≠ 0 ∧ w = z ++ [x] ++ r := by
  induction w with
  | nil => simp at hnz
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; obtain ⟨z, r, x, hz, hx, rfl⟩ := ih (by simpa using hnz)
      exact ⟨0 :: z, r, x, fun y hy ↦ (List.mem_cons.1 hy).elim id (hz y), hx, rfl⟩
    · exact ⟨[], t, a, by simp, ha, rfl⟩

private lemma split_last_nz {w : Word3} (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) :
    ∃ p z : Word3, ∃ x : Fin 3, (∀ y ∈ z, y = 0) ∧ x ≠ 0 ∧ w = p ++ [x] ++ z := by
  have hrev : (1 : Fin 3) ∈ w.reverse ∨ (2 : Fin 3) ∈ w.reverse := by simpa using hnz
  obtain ⟨z, r, x, hz, hx, h⟩ := split_first_nz hrev
  have h' := congrArg List.reverse h
  simp only [List.reverse_reverse, List.reverse_append, List.singleton_append,
    List.append_assoc] at h'
  exact ⟨r.reverse, z.reverse, x, fun y hy ↦ hz y (List.mem_reverse.1 hy), hx,
    by simpa [List.append_assoc] using h'⟩

private def gPre (k : ℕ) (c : Fin 3) : Word3 := match c with
  | 0 => List.replicate (k + 1) 0 | 1 => List.replicate k 0 | 2 => []

private def gLast (c : Fin 3) : Fin 3 := match c with | 0 => 2 | 1 => 2 | 2 => 1

private lemma g_eq_pre_last (k : ℕ) (c : Fin 3) : gaussSubstE13E k c = gPre k c ++ [gLast c] := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [gPre, gLast]

private lemma gPre_zero (k : ℕ) (c : Fin 3) : ∀ y ∈ gPre k c, y = 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [gPre]

private lemma gLast_ne_zero (c : Fin 3) : gLast c ≠ 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> decide

private lemma g_inj {k : ℕ} {c₁ c₂ : Fin 3} (h : gaussSubstE13E k c₁ = gaussSubstE13E k c₂) :
    c₁ = c₂ := by
  have hc0 := congrArg (List.count (0 : Fin 3)) h
  have hc1 := congrArg (List.count (1 : Fin 3)) h
  rcases fin3_cases c₁ with rfl | rfl | rfl <;>
    rcases fin3_cases c₂ with rfl | rfl | rfl <;>
    simp [gaussSubstE13E_apply, List.count_replicate] at hc0 hc1 ⊢

private lemma split_at_nz {a₁ a₂ r₁ r₂ : Word3} {x₁ x₂ : Fin 3} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (ha₁ : ∀ y ∈ a₁, y = 0) (ha₂ : ∀ y ∈ a₂, y = 0)
    (heq : a₁ ++ x₁ :: r₁ = a₂ ++ x₂ :: r₂) : a₁ = a₂ ∧ x₁ = x₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | nil => cases a₂ with
    | nil => simpa using heq
    | cons y _ =>
      exact absurd (ha₂ y List.mem_cons_self) (by
        rw [List.nil_append, List.cons_append, List.cons.injEq] at heq; rw [← heq.1]; exact hx₁)
  | cons y _ ih => cases a₂ with
    | nil =>
      exact absurd (ha₁ y List.mem_cons_self) (by
        rw [List.nil_append, List.cons_append, List.cons.injEq] at heq; rw [heq.1]; exact hx₂)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, ht⟩
      obtain ⟨ha, hx, hr⟩ :=
        ih (fun z hz ↦ ha₁ z (.tail _ hz)) (fun z hz ↦ ha₂ z (.tail _ hz)) ht
      exact ⟨congrArg (y :: ·) ha, hx, hr⟩

private lemma pref_nz_sw {k : ℕ} {p u : Word3} {x : Fin 3} (hx : x ≠ 0)
    (hp : p ++ [x] <+: substWord (gaussSubstE13E k) u) :
    ∃ u₁ u₂ : Word3, ∃ c : Fin 3, u = u₁ ++ [c] ++ u₂ ∧
      p ++ [x] = substWord (gaussSubstE13E k) u₁ ++ gaussSubstE13E k c := by
  induction u generalizing p with
  | nil =>
    simp only [substWord_nil, List.prefix_nil, List.append_eq_nil_iff] at hp
    exact absurd hp.2 (List.cons_ne_nil x [])
  | cons c u ih =>
    rw [substWord_cons, g_eq_pre_last] at hp; obtain ⟨t, ht⟩ := hp
    by_cases hlt : p.length < (gPre k c).length
    · have h2 : p ++ [x] <+: gPre k c :=
        pref_app_le ⟨t, by simpa only [List.append_assoc] using ht⟩ (by simp; omega)
      exact absurd (gPre_zero k c x (h2.subset (by simp))) hx
    · obtain ⟨s, rfl⟩ := pref_app_le ⟨[gLast c] ++ substWord (gaussSubstE13E k) u,
        by simpa only [List.append_assoc] using ht.symm⟩ (by omega)
      have ht' : s ++ [x] ++ t = [gLast c] ++ substWord (gaussSubstE13E k) u :=
        List.append_cancel_left (by simpa only [List.append_assoc] using ht)
      cases s with
      | nil =>
        rw [List.nil_append, List.singleton_append, List.singleton_append, List.cons.injEq] at ht'
        exact ⟨[], u, c, rfl, by
          simp only [List.append_nil, substWord_nil, List.nil_append, ht'.1, g_eq_pre_last]⟩
      | cons _ _ =>
        rw [List.cons_append, List.cons_append, List.singleton_append, List.cons.injEq] at ht'
        obtain ⟨u₁, u₂, d, hu, hpref⟩ := ih ⟨t, ht'.2⟩
        exact ⟨c :: u₁, u₂, d, by rw [hu]; simp, by
          simp only [substWord_cons, g_eq_pre_last, List.append_assoc, List.cons_append,
            List.nil_append, ht'.1, hpref]⟩

private lemma suf_of_app_sw_nz {k : ℕ} {z p u₁ : Word3} {x c : Fin 3} (hz : ∀ y ∈ z, y = 0)
    (hp : p ++ (z ++ [x]) = substWord (gaussSubstE13E k) u₁ ++ gaussSubstE13E k c) :
    (z ++ [x]) <:+ gaussSubstE13E k c := by
  by_cases hle : (z ++ [x]).length ≤ (gaussSubstE13E k c).length
  · exact suf_app_le ⟨p, hp⟩ hle
  · exfalso; obtain ⟨s, hs⟩ := suf_app_le ⟨substWord (gaussSubstE13E k) u₁, hp.symm⟩ (by omega)
    have hsne : s ≠ [] := fun h ↦ by subst h; rw [List.nil_append] at hs; rw [hs] at hle; omega
    have hp_s : p ++ s = substWord (gaussSubstE13E k) u₁ :=
      List.append_cancel_right (by rw [List.append_assoc, hs, hp])
    have hu₁_ne : u₁ ≠ [] := fun h ↦ by
      subst h; simp only [substWord_nil, List.append_eq_nil_iff] at hp_s; exact hsne hp_s.2
    obtain ⟨_, e, rfl⟩ := exists_snoc hu₁_ne; obtain ⟨_, _, rfl⟩ := exists_snoc hsne
    rw [substWord_append, substWord_singleton, g_eq_pre_last, ← List.append_assoc,
      ← List.append_assoc] at hp_s
    obtain ⟨_, rfl⟩ := append_sgl_inj hp_s
    rw [g_eq_pre_last, ← List.append_assoc] at hs
    exact gLast_ne_zero e (hz _ ((append_sgl_inj hs).1 ▸ by simp))

private lemma prefix_nz_eq_substWord {k : ℕ} {p rest u : Word3} {x : Fin 3} (hx : x ≠ 0)
    (heq : p ++ [x] ++ rest = substWord (gaussSubstE13E k) u) :
    ∃ v u' : Word3, v ≠ [] ∧ u = v ++ u' ∧
      p ++ [x] = substWord (gaussSubstE13E k) v ∧ rest = substWord (gaussSubstE13E k) u' := by
  obtain ⟨u₁, u₂, c, rfl, hpa⟩ := pref_nz_sw hx ⟨rest, by simpa [List.append_assoc] using heq⟩
  have h1 := heq
  rw [substWord_append, substWord_append, substWord_singleton, ← hpa] at h1
  refine ⟨u₁ ++ [c], u₂, by simp, by simp [List.append_assoc], ?_, List.append_cancel_left h1⟩
  rw [substWord_append, substWord_singleton, hpa]

private lemma mem_gaussLangSeqE13E_shift (kseq : ℕ → ℕ) (a b : ℕ) :
    gaussLangSeqE13E (shiftSeqE13E kseq a) b = gaussLangSeqE13E kseq (a + b) := by
  ext w; simp [mem_gaussLangSeqE13E_iff, shiftSeqE13E_apply, Nat.add_assoc]

private lemma substWord_id {A : Type*} (w : List A) : substWord List.singleton w = w := by
  induction w with | nil => rfl | cons _ _ ih => rw [substWord_cons, List.singleton, ih]; rfl

private lemma codingSubst_one {A : Type*} (σ : ℕ → Substitution A) : codingSubst σ 1 = σ 0 := by
  funext x; rw [codingSubst_succ, codingSubst_zero, compSubst_apply, substWord_id]

private lemma codingSubst_shift {A : Type*} (σ : ℕ → Substitution A) (a b : ℕ) :
    codingSubst σ (a + b) =
      compSubst (codingSubst σ a) (codingSubst (fun r ↦ σ (a + r)) b) := by
  induction b with
  | zero =>
    funext x; rw [Nat.add_zero, compSubst_apply, codingSubst_zero]
    exact (substWord_singleton (codingSubst σ a) x).symm
  | succ b ih =>
    rw [← add_assoc, codingSubst_succ, ih, codingSubst_succ]
    funext x; simp only [compSubst_apply, substWord_compSubst]

private lemma codingSubst_succ_e13e (kseq : ℕ → ℕ) (n m : ℕ) :
    codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) (m + 1) =
      compSubst (gaussSubstE13E (kseq n))
        (codingSubst (fun r ↦ gaussSubstE13E (kseq (n + 1 + r))) m) := by
  have hsh := codingSubst_shift (fun r ↦ gaussSubstE13E (kseq (n + r))) 1 m
  rw [show 1 + m = m + 1 by omega] at hsh
  have hfun : (fun r ↦ gaussSubstE13E (kseq (n + (1 + r)))) =
      (fun r ↦ gaussSubstE13E (kseq (n + 1 + r))) := funext fun r ↦ by simp [Nat.add_assoc]
  rw [hsh, hfun, codingSubst_one, Nat.add_zero]

private lemma two_one_mem_of_one_mem {kseq : ℕ → ℕ} {n : ℕ} {u : Word3} (hu : u ≠ [])
    (hmem : [1] ++ u ∈ gaussLangSeqE13E kseq n) :
    [2, 1] ++ u ∈ gaussLangSeqE13E kseq n := by
  rw [mem_gaussLangSeqE13E_iff] at hmem ⊢
  rcases hmem with ⟨m, c, p, q, hpq⟩
  cases p with
  | nil =>
    rw [List.nil_append] at hpq
    have hfirst : ∀ m (ks : ℕ → ℕ) n c,
        codingSubst (fun r ↦ gaussSubstE13E (ks (n + r))) m c = [1] ∨
        codingSubst (fun r ↦ gaussSubstE13E (ks (n + r))) m c = [2] ∨
        ∃ s, codingSubst (fun r ↦ gaussSubstE13E (ks (n + r))) m c = 0 :: s := by
      intro m; induction m with
      | zero =>
        intro _ _ c; rw [codingSubst_zero]
        rcases fin3_cases c with rfl | rfl | rfl <;>
          [exact Or.inr (Or.inr ⟨[], rfl⟩); exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      | succ m ih =>
        intro ks n c; rw [codingSubst_succ_e13e, compSubst_apply]
        rcases ih ks (n + 1) c with h1 | h2 | ⟨s, hs⟩
        · rw [h1, substWord_singleton, gaussSubstE13E_apply]
          cases hk : ks n with
          | zero => exact Or.inr (Or.inl rfl)
          | succ k' => exact Or.inr (Or.inr ⟨List.replicate k' 0 ++ [2],
              by simp [List.replicate_succ]⟩)
        · rw [h2, substWord_singleton, gaussSubstE13E_apply]; exact Or.inl rfl
        · rw [hs, substWord_cons, gaussSubstE13E_apply, List.replicate_succ]
          exact Or.inr (Or.inr ⟨List.replicate (ks n) 0 ++ [2] ++
            substWord (gaussSubstE13E (ks n)) s, by simp [List.append_assoc]⟩)
    rcases hfirst m kseq n c with h1 | h2 | ⟨s, hs⟩
    · rw [h1] at hpq; have hl := congrArg List.length hpq; cases u with
      | nil => exact absurd rfl hu | cons _ _ => simp at hl
    · rw [h2] at hpq; simp at hpq
    · rw [hs] at hpq; simp at hpq
  | cons a p' =>
    obtain ⟨p₀, x, hp_eq⟩ := exists_snoc (List.cons_ne_nil a p')
    have hx1 : [x, 1] ∈ gaussLangSeqE13E kseq n := (mem_gaussLangSeqE13E_iff _ _ _).2
      ⟨m, c, p₀, u ++ q, by rw [← hpq, hp_eq]; simp [List.append_assoc]⟩
    obtain rfl : x = 2 := by
      rcases fin3_cases x with rfl | rfl | rfl
      · exact absurd hx1 (not_mem_01_gaussLangSeqE13E kseq n)
      · exact absurd hx1 (not_mem_11_gaussLangSeqE13E kseq n)
      · rfl
    exact ⟨m, c, p₀, q, by rw [← hpq, hp_eq]; simp [List.append_assoc]⟩

private lemma not_type1_tail_two_nz {kseq : ℕ → ℕ} {n : ℕ} {p : Word3} {r : ℕ} (hr : 1 ≤ r)
    (hrs : (gaussLangSeqE13E kseq n).IsRightSpecial (p ++ [2] ++ List.replicate r 0)) :
    False := by
  have ht1 : IsType1E13E (p ++ [2] ++ List.replicate r 0) := (isType1E13E_iff _).2
    ⟨p ++ [2] ++ List.replicate (r - 1) 0, 0, by
      rw [List.append_assoc, List.append_assoc, ← List.replicate_succ',
        show r - 1 + 1 = r by omega]; simp [List.append_assoc], Or.inl rfl⟩
  obtain ⟨h0, h2⟩ := (isRightSpecial_type1_iff_e13e ht1).1 hrs
  have h2_0 : [2] ++ List.replicate (r + 1) (0 : Fin 3) ∈ gaussLangSeqE13E kseq n := by
    have hs := (gaussLangSeqE13E kseq n).append_left_mem (u := p)
      (by simpa [List.append_assoc] using h0)
    simpa [List.replicate_succ', List.append_assoc] using hs
  have hle : r + 1 ≤ kseq n + 1 := by
    have hrep : List.replicate (r + 1) (0 : Fin 3) ∈ gaussLangSeqE13E kseq n :=
      (gaussLangSeqE13E kseq n).append_left_mem (u := [2]) h2_0
    exact rep0_mem_gaussLangSeqE13E_iff.1 hrep
  have h2_2 : [2] ++ List.replicate r (0 : Fin 3) ++ [2] ∈ gaussLangSeqE13E kseq n :=
    (gaussLangSeqE13E kseq n).append_left_mem (u := p) (by simpa [List.append_assoc] using h2)
  obtain ⟨u, hu, p', q', hpq⟩ := mem_gaussLangSeqE13E_iff_factor_subst.1 h2_2
  obtain ⟨u₁, u', c₁, rfl, hpa⟩ := pref_nz_sw (x := 2) (by decide)
    ⟨List.replicate r 0 ++ [2] ++ q', by simpa [List.append_assoc] using hpq⟩
  have hsuf := suf_of_app_sw_nz (z := []) (by simp) hpa
  have hc₁ : c₁ = 0 ∨ c₁ = 1 := by
    rcases fin3_cases c₁ with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; have := hsuf.subset (a := (2 : Fin 3)) (by simp)
      simp [gaussSubstE13E_apply] at this
  have hrest : List.replicate r (0 : Fin 3) ++ [2] ++ q' =
      substWord (gaussSubstE13E (kseq n)) u' := by
    have h1 : (p' ++ [2]) ++ (List.replicate r 0 ++ [2] ++ q') =
        (substWord (gaussSubstE13E (kseq n)) u₁ ++ gaussSubstE13E (kseq n) c₁) ++
          substWord (gaussSubstE13E (kseq n)) u' := by
      simpa only [substWord_append, substWord_singleton, List.append_assoc] using hpq
    rw [← hpa] at h1
    exact List.append_cancel_left h1
  cases u' with
  | nil => simp only [substWord_nil] at hrest; have := congrArg List.length hrest; simp at this
  | cons d u'' =>
    rw [substWord_cons, g_eq_pre_last] at hrest
    have hlen : (List.replicate r (0 : Fin 3) ++ [2]).length ≤
        (gPre (kseq n) d ++ [gLast d]).length := by
      by_contra! hlt
      have hpre : gPre (kseq n) d ++ [gLast d] <+: List.replicate r 0 :=
        pref_app_le ⟨substWord (gaussSubstE13E (kseq n)) u'',
          by simpa only [List.append_assoc] using hrest.symm⟩ (by simp at hlt ⊢; omega)
      exact gLast_ne_zero d (rep0_only_zero _ (hpre.subset (by simp)))
    have hpre : List.replicate r (0 : Fin 3) ++ [2] <+: gPre (kseq n) d ++ [gLast d] :=
      pref_app_le ⟨q', by simpa only [List.append_assoc] using hrest⟩ hlen
    obtain ⟨s, hs⟩ := hpre
    have hs' : List.replicate r (0 : Fin 3) ++ (2 :: s) = gPre (kseq n) d ++ [gLast d] := by
      simpa only [List.append_assoc, List.singleton_append] using hs
    obtain ⟨h1, h2', _⟩ := split_at_nz (by decide) (gLast_ne_zero d)
      rep0_only_zero (gPre_zero (kseq n) d) hs'
    have hpre_len : r = (gPre (kseq n) d).length := by
      simpa using congrArg List.length h1
    rcases fin3_cases d with rfl | rfl | rfl
    · simp [gPre] at hpre_len; omega
    · have hc1 : [c₁, 1] ∈ gaussLangSeqE13E kseq (n + 1) :=
        (gaussLangSeqE13E kseq (n + 1)).factor_closed (u := u₁) (w := u'')
          (by simpa [List.append_assoc] using hu)
      rcases hc₁ with rfl | rfl
      · exact not_mem_01_gaussLangSeqE13E kseq (n + 1) hc1
      · exact not_mem_11_gaussLangSeqE13E kseq (n + 1) hc1
    · exact absurd h2' (by decide)

private lemma type1_rs_ends_one_rep0 {kseq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w)
    (hrs : (gaussLangSeqE13E kseq n).IsRightSpecial w) (ht1 : IsType1E13E w) :
    ∃ p : Word3, w = p ++ [1] ++ List.replicate (kseq n) 0 := by
  obtain ⟨p, z, x, hz, hx, rfl⟩ := split_last_nz hnz
  obtain ⟨r, rfl⟩ : ∃ r, z = List.replicate r 0 := ⟨z.length, only_zero_eq_rep hz⟩
  rcases fin3_cases x with rfl | rfl | rfl
  · exact absurd rfl hx
  · refine ⟨p, ?_⟩
    obtain ⟨h0, h2⟩ := (isRightSpecial_type1_iff_e13e ht1).1 hrs
    have h10 : [1] ++ List.replicate (r + 1) (0 : Fin 3) ∈ gaussLangSeqE13E kseq n := by
      have hs := (gaussLangSeqE13E kseq n).append_left_mem (u := p)
        (by simpa [List.append_assoc] using h0)
      simpa [List.replicate_succ', List.append_assoc] using hs
    have h12 : [1] ++ List.replicate r (0 : Fin 3) ++ [2] ∈ gaussLangSeqE13E kseq n :=
      (gaussLangSeqE13E kseq n).append_left_mem (u := p) (by simpa [List.append_assoc] using h2)
    have hle : r ≤ kseq n := by
      have hrep : List.replicate (r + 1) (0 : Fin 3) ∈ gaussLangSeqE13E kseq n :=
        (gaussLangSeqE13E kseq n).append_left_mem (u := [1]) h10
      have := rep0_mem_gaussLangSeqE13E_iff.1 hrep; omega
    have hge : kseq n ≤ r := by
      obtain ⟨u, _, p', q', hpq⟩ := mem_gaussLangSeqE13E_iff_factor_subst.1 h12
      obtain ⟨u₁, u', c₁, rfl, hpa⟩ := pref_nz_sw (x := 1) (by decide)
        ⟨List.replicate r 0 ++ [2] ++ q', by simpa [List.append_assoc] using hpq⟩
      have hsuf := suf_of_app_sw_nz (z := []) (by simp) hpa
      obtain rfl : c₁ = 2 := by
        rcases fin3_cases c₁ with rfl | rfl | rfl <;> simp [gaussSubstE13E_apply] at hsuf ⊢
      have hrest : List.replicate r (0 : Fin 3) ++ [2] ++ q' =
          substWord (gaussSubstE13E (kseq n)) u' := by
        have h1 : (p' ++ [1]) ++ (List.replicate r 0 ++ [2] ++ q') =
            (substWord (gaussSubstE13E (kseq n)) u₁ ++ gaussSubstE13E (kseq n) 2) ++
              substWord (gaussSubstE13E (kseq n)) u' := by
          simpa only [substWord_append, substWord_singleton, List.append_assoc] using hpq
        rw [← hpa] at h1
        exact List.append_cancel_left h1
      cases u' with
      | nil => simp only [substWord_nil] at hrest; have := congrArg List.length hrest; simp at this
      | cons d u'' =>
        rw [substWord_cons, g_eq_pre_last] at hrest
        have hlen : (List.replicate r (0 : Fin 3) ++ [2]).length ≤
            (gPre (kseq n) d ++ [gLast d]).length := by
          by_contra! hlt
          have hpre : gPre (kseq n) d ++ [gLast d] <+: List.replicate r 0 :=
            pref_app_le ⟨substWord (gaussSubstE13E (kseq n)) u'',
              by simpa only [List.append_assoc] using hrest.symm⟩ (by simp at hlt ⊢; omega)
          exact gLast_ne_zero d (rep0_only_zero _ (hpre.subset (by simp)))
        have hpre : List.replicate r (0 : Fin 3) ++ [2] <+: gPre (kseq n) d ++ [gLast d] :=
          pref_app_le ⟨q', by simpa only [List.append_assoc] using hrest⟩ hlen
        obtain ⟨s, hs⟩ := hpre
        have hs' : List.replicate r (0 : Fin 3) ++ (2 :: s) = gPre (kseq n) d ++ [gLast d] := by
          simpa only [List.append_assoc, List.singleton_append] using hs
        obtain ⟨h1, h2', _⟩ := split_at_nz (by decide) (gLast_ne_zero d)
          rep0_only_zero (gPre_zero (kseq n) d) hs'
        have hpre_len : r = (gPre (kseq n) d).length := by
          simpa using congrArg List.length h1
        rcases fin3_cases d with rfl | rfl | rfl
        · simp [gPre] at hpre_len; omega
        · simp [gPre] at hpre_len; omega
        · exact absurd h2' (by decide)
    obtain rfl : r = kseq n := le_antisymm hle hge; rfl
  · exfalso; cases r with
    | zero => exact not_isType1_and_isType2 ⟨ht1, (isType2E13E_iff _).2 ⟨p, by simp⟩⟩
    | succ r => exact not_type1_tail_two_nz (by omega) hrs

private lemma subst_type1_of_type2 {k : ℕ} {u : Word3} (hu : IsType2E13E u) :
    IsType1E13E (substWord (gaussSubstE13E k) u ++ List.replicate k 0) := by
  obtain ⟨u', rfl⟩ := (isType2E13E_iff _).1 hu
  rw [substWord_append, substWord_singleton, gaussSubstE13E_apply]
  cases hk : k with
  | zero => exact (isType1E13E_iff _).2 ⟨substWord (gaussSubstE13E 0) u', 1, by simp, Or.inr rfl⟩
  | succ k' =>
    refine (isType1E13E_iff _).2
      ⟨substWord (gaussSubstE13E (k' + 1)) u' ++ [1] ++ List.replicate k' 0, 0, ?_, Or.inl rfl⟩
    rw [List.append_assoc, List.append_assoc, List.append_assoc, ← List.replicate_succ']

private lemma subst_type2_of_type1 {k : ℕ} {u : Word3} (hu : IsType1E13E u) :
    IsType2E13E (substWord (gaussSubstE13E k) u) := by
  obtain ⟨u', a, rfl, ha⟩ := (isType1E13E_iff _).1 hu
  rw [substWord_append, substWord_singleton]
  rcases ha with rfl | rfl
  · exact (isType2E13E_iff _).2 ⟨substWord (gaussSubstE13E k) u' ++ List.replicate (k + 1) 0,
      by simp [gaussSubstE13E_apply, List.append_assoc]⟩
  · exact (isType2E13E_iff _).2 ⟨substWord (gaussSubstE13E k) u' ++ List.replicate k 0,
      by simp [gaussSubstE13E_apply, List.append_assoc]⟩

private lemma desubst_of_pref_nz_end_infix {k : ℕ} {w ext u : Word3}
    (hw_end : ∃ p x, x ≠ 0 ∧ w = p ++ [x])
    (h1 : (∃ tail, w = [1] ++ tail) ∨
      (∃ tail, w = List.replicate (k + 1) 0 ++ [2] ++ tail))
    (hext : ext ≠ []) (hinf : w ++ ext <:+: substWord (gaussSubstE13E k) u) :
    ∃ (v u₁ u₂ : Word3) (d : Fin 3), u = u₁ ++ v ++ [d] ++ u₂ ∧ v ≠ [] ∧
      w = substWord (gaussSubstE13E k) v ∧
      (ext <+: gaussSubstE13E k d ∨ gaussSubstE13E k d <+: ext) := by
  obtain ⟨p, q, hpq⟩ := hinf
  have split_u : ∃ v u' u₁ : Word3, u = u₁ ++ v ++ u' ∧ v ≠ [] ∧
      w = substWord (gaussSubstE13E k) v ∧
      ext ++ q = substWord (gaussSubstE13E k) u' := by
    rcases h1 with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
    · obtain ⟨u₁, u₂, c, rfl, hpa⟩ := pref_nz_sw (x := 1) (by decide)
        ⟨tail ++ ext ++ q, by simpa [List.append_assoc] using hpq⟩
      have hsuf := suf_of_app_sw_nz (z := []) (by simp) hpa
      obtain rfl : c = 2 := by
        rcases fin3_cases c with rfl | rfl | rfl <;> simp [gaussSubstE13E_apply] at hsuf ⊢
      have hrest : tail ++ ext ++ q = substWord (gaussSubstE13E k) u₂ := by
        have h0 : (p ++ [1]) ++ (tail ++ ext ++ q) =
            (substWord (gaussSubstE13E k) u₁ ++ gaussSubstE13E k 2) ++
              substWord (gaussSubstE13E k) u₂ := by
          simpa only [substWord_append, substWord_singleton, List.append_assoc] using hpq
        rw [← hpa] at h0
        simpa only [List.append_assoc] using List.append_cancel_left h0
      cases tail with
      | nil => exact ⟨[2], u₂, u₁, by simp [List.append_assoc], by simp, by simp,
          by simpa using hrest⟩
      | cons a tail' =>
        have hne : a :: tail' ≠ [] := List.cons_ne_nil a tail'
        obtain ⟨t', x, htx⟩ := exists_snoc hne
        have hx_ne : x ≠ 0 := by
          obtain ⟨p₀, x₀, hx0, heq⟩ := hw_end
          have heq' : ([1] ++ t') ++ [x] = p₀ ++ [x₀] := by
            simpa [htx, List.append_assoc] using heq
          exact (append_sgl_inj heq').2 ▸ hx0
        have hrest' : t' ++ [x] ++ (ext ++ q) = substWord (gaussSubstE13E k) u₂ := by
          simpa only [htx, List.append_assoc] using hrest
        obtain ⟨v', u', _, rfl, hv', hq'⟩ := prefix_nz_eq_substWord hx_ne hrest'
        refine ⟨2 :: v', u', u₁, by simp [List.append_assoc], by simp, ?_, hq'⟩
        rw [substWord_cons, gaussSubstE13E_apply, ← hv', htx]
    · obtain ⟨u₁, u₂, c, rfl, hpa⟩ := pref_nz_sw (p := p ++ List.replicate (k + 1) 0)
        (x := 2) (by decide) ⟨tail ++ ext ++ q, by simpa only [List.append_assoc] using hpq⟩
      have hp_eq : p ++ (List.replicate (k + 1) 0 ++ [2]) =
          substWord (gaussSubstE13E k) u₁ ++ gaussSubstE13E k c := by
        simpa [List.append_assoc] using hpa
      have hsuf := suf_of_app_sw_nz rep0_only_zero hp_eq
      obtain rfl : c = 0 := by
        rcases fin3_cases c with rfl | rfl | rfl
        · rfl
        · have := hsuf.length_le; simp [gaussSubstE13E_apply] at this
        · have := hsuf.subset (a := (2 : Fin 3)) (by simp)
          simp [gaussSubstE13E_apply] at this
      have hrest : tail ++ ext ++ q = substWord (gaussSubstE13E k) u₂ := by
        have h0 : ((p ++ List.replicate (k + 1) 0) ++ [2]) ++ (tail ++ ext ++ q) =
            (substWord (gaussSubstE13E k) u₁ ++ gaussSubstE13E k 0) ++
              substWord (gaussSubstE13E k) u₂ := by
          simpa only [substWord_append, substWord_singleton, List.append_assoc] using hpq
        rw [← hpa] at h0
        simpa only [List.append_assoc] using List.append_cancel_left h0
      cases tail with
      | nil =>
        exact ⟨[0], u₂, u₁, by simp [List.append_assoc], by simp,
          by simp [gaussSubstE13E_apply], by simpa using hrest⟩
      | cons a tail' =>
        have hne : a :: tail' ≠ [] := List.cons_ne_nil a tail'
        obtain ⟨t', x, htx⟩ := exists_snoc hne
        have hx_ne : x ≠ 0 := by
          obtain ⟨p₀, x₀, hx0, heq⟩ := hw_end
          have heq' : (List.replicate (k + 1) 0 ++ [2] ++ t') ++ [x] = p₀ ++ [x₀] := by
            simpa [htx, List.append_assoc] using heq
          exact (append_sgl_inj heq').2 ▸ hx0
        have hrest' : t' ++ [x] ++ (ext ++ q) = substWord (gaussSubstE13E k) u₂ := by
          simpa only [htx, List.append_assoc] using hrest
        obtain ⟨v', u', _, rfl, hv', hq'⟩ := prefix_nz_eq_substWord hx_ne hrest'
        refine ⟨0 :: v', u', u₁, by simp [List.append_assoc], by simp, ?_, hq'⟩
        rw [substWord_cons, gaussSubstE13E_apply, ← hv', htx]
  obtain ⟨v, u', u₁, rfl, hv_ne, hw_eq, hext_eq⟩ := split_u
  cases u' with
  | nil =>
    simp only [substWord_nil, List.append_eq_nil_iff] at hext_eq
    exact absurd hext_eq.1 hext
  | cons d u'' =>
    rw [substWord_cons] at hext_eq
    refine ⟨v, u₁, u'', d, by simp [List.append_assoc], hv_ne, hw_eq, ?_⟩
    by_cases hle : ext.length ≤ (gaussSubstE13E k d).length
    · exact Or.inl (pref_app_le ⟨q, hext_eq⟩ hle)
    · exact Or.inr (pref_app_le ⟨substWord (gaussSubstE13E k) u'', hext_eq.symm⟩ (by omega))

private lemma desubst_of_pref_nz_end_mem {kseq : ℕ → ℕ} {n : ℕ} {w ext : Word3}
    (hw_end : ∃ p x, x ≠ 0 ∧ w = p ++ [x])
    (h1 : (∃ tail, w = [1] ++ tail) ∨
      (∃ tail, w = List.replicate (kseq n + 1) 0 ++ [2] ++ tail))
    (hext : ext ≠ []) (hmem : w ++ ext ∈ gaussLangSeqE13E kseq n) :
    ∃ v : Word3, v ≠ [] ∧ w = substWord (gaussSubstE13E (kseq n)) v ∧
      v ∈ gaussLangSeqE13E kseq (n + 1) ∧
      ∃ d : Fin 3, v ++ [d] ∈ gaussLangSeqE13E kseq (n + 1) ∧
        (ext <+: gaussSubstE13E (kseq n) d ∨ gaussSubstE13E (kseq n) d <+: ext) := by
  obtain ⟨u, hu, hinf⟩ := mem_gaussLangSeqE13E_iff_factor_subst.1 hmem
  obtain ⟨v, u₁, u₂, d, rfl, hv_ne, hw_eq, hd⟩ :=
    desubst_of_pref_nz_end_infix hw_end h1 hext hinf
  exact ⟨v, hv_ne, hw_eq,
    (gaussLangSeqE13E kseq (n + 1)).factor_closed (u := u₁) (w := [d] ++ u₂)
      (by simpa [List.append_assoc] using hu),
    d, (gaussLangSeqE13E kseq (n + 1)).factor_closed (u := u₁) (w := u₂)
      (by simpa [List.append_assoc] using hu), hd⟩


private lemma split_zero_or_one_of_rep_two {kseq : ℕ → ℕ} {n a : ℕ} {tail : Word3}
    (htail : tail ≠ [])
    (hmem : List.replicate a 0 ++ [2] ++ tail ∈ gaussLangSeqE13E kseq n) :
    [0] ++ List.replicate (kseq n) 0 ++ [2] ++ tail ∈ gaussLangSeqE13E kseq n ∨
      [1] ++ List.replicate (kseq n) 0 ++ [2] ++ tail ∈ gaussLangSeqE13E kseq n := by
  obtain ⟨u, hu, p, q, hpq⟩ := mem_gaussLangSeqE13E_iff_factor_subst.1 hmem
  obtain ⟨u₁, u₂, c, rfl, hpa⟩ := pref_nz_sw (p := p ++ List.replicate a 0) (x := 2)
    (by decide) ⟨tail ++ q, by simpa only [List.append_assoc] using hpq⟩
  have hsuf := suf_of_app_sw_nz rep0_only_zero (by simpa [List.append_assoc] using hpa)
  have hrest : tail ++ q = substWord (gaussSubstE13E (kseq n)) u₂ := by
    have h0 : ((p ++ List.replicate a 0) ++ [2]) ++ (tail ++ q) =
        (substWord (gaussSubstE13E (kseq n)) u₁ ++ gaussSubstE13E (kseq n) c) ++
          substWord (gaussSubstE13E (kseq n)) u₂ := by
      simpa only [substWord_append, substWord_singleton, List.append_assoc] using hpq
    rw [← hpa] at h0
    exact List.append_cancel_left h0
  have hu₂ : u₂ ≠ [] := fun hnil ↦ by
    subst hnil; simp only [substWord_nil, List.append_eq_nil_iff] at hrest
    exact htail hrest.1
  rcases fin3_cases c with rfl | rfl | rfl
  · left
    have hsub := gaussLangSeqE13E_succ_subst
      ((gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := u₁)
        (by simpa [List.append_assoc] using hu))
    rw [substWord_cons, gaussSubstE13E_apply, List.replicate_succ, ← hrest] at hsub
    exact (gaussLangSeqE13E kseq n).isPrefix_mem ⟨q, by simp [List.append_assoc]⟩ hsub
  · right
    have h1u : [1] ++ u₂ ∈ gaussLangSeqE13E kseq (n + 1) :=
      (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := u₁)
        (by simpa [List.append_assoc] using hu)
    have hsub := gaussLangSeqE13E_succ_subst (two_one_mem_of_one_mem hu₂ h1u)
    rw [show [2, 1] ++ u₂ = [2] ++ [1] ++ u₂ by rfl, substWord_append, substWord_append,
      substWord_singleton, substWord_singleton, gaussSubstE13E_apply, gaussSubstE13E_apply,
      ← hrest] at hsub
    exact (gaussLangSeqE13E kseq n).isPrefix_mem ⟨q, by simp [List.append_assoc]⟩ hsub
  · exfalso; have := hsuf.subset (a := (2 : Fin 3)) (by simp)
    simp [gaussSubstE13E_apply] at this

private lemma type_of_substWord_end {k : ℕ} {v : Word3} (hv : v ≠ []) :
    ((∃ p, substWord (gaussSubstE13E k) v = p ++ [1]) → IsType2E13E v) ∧
    ((∃ p, substWord (gaussSubstE13E k) v = p ++ [2]) → IsType1E13E v) := by
  obtain ⟨v', c, rfl⟩ := exists_snoc hv
  rw [substWord_append, substWord_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · rcases fin3_cases c with rfl | rfl | rfl
    · exfalso; simp only [gaussSubstE13E_apply, ← List.append_assoc] at hp
      exact absurd (append_sgl_inj hp).2 (by decide)
    · exfalso; simp only [gaussSubstE13E_apply, ← List.append_assoc] at hp
      exact absurd (append_sgl_inj hp).2 (by decide)
    · exact (isType2E13E_iff _).2 ⟨v', rfl⟩
  · rcases fin3_cases c with rfl | rfl | rfl
    · exact (isType1E13E_iff _).2 ⟨v', 0, rfl, Or.inl rfl⟩
    · exact (isType1E13E_iff _).2 ⟨v', 1, rfl, Or.inr rfl⟩
    · exfalso; simp only [gaussSubstE13E_apply] at hp
      exact absurd (append_sgl_inj hp).2 (by decide)

private lemma le_k_of_rep_two_mem {kseq : ℕ → ℕ} {n a : ℕ} {tail : Word3}
    (hmem : List.replicate a 0 ++ [2] ++ tail ∈ gaussLangSeqE13E kseq n) :
    a ≤ kseq n + 1 := by
  have hrep : List.replicate a (0 : Fin 3) ∈ gaussLangSeqE13E kseq n :=
    (gaussLangSeqE13E kseq n).isPrefix_mem ⟨[2] ++ tail, by simp [List.append_assoc]⟩ hmem
  exact rep0_mem_gaussLangSeqE13E_iff.1 hrep

private lemma peel_type2_pref_nz {kseq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hw_end : ∃ p, w = p ++ [2])
    (h1 : (∃ tail, w = [1] ++ tail) ∨
      (∃ tail, w = List.replicate (kseq n + 1) 0 ++ [2] ++ tail))
    (h0 : w ++ [0] ∈ gaussLangSeqE13E kseq n)
    (h1mem : w ++ [1] ∈ gaussLangSeqE13E kseq n) :
    ∃ v : Word3, v ∈ gaussLangSeqE13E kseq (n + 1) ∧
      w = substWord (gaussSubstE13E (kseq n)) v ∧
      (gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v ∧ IsType1E13E v := by
  have hw_ne : ∃ p x, x ≠ 0 ∧ w = p ++ [x] :=
    let ⟨p, hp⟩ := hw_end; ⟨p, 2, by decide, hp⟩
  obtain ⟨v, hv_ne, hw_eq, hv_mem, d₀, hvd0, hd0⟩ :=
    desubst_of_pref_nz_end_mem hw_ne h1 (by simp) h0
  obtain ⟨v', _, hw_eq', _, d₁, hvd1, hd1⟩ :=
    desubst_of_pref_nz_end_mem hw_ne h1 (by simp) h1mem
  have hv_eq : v' = v := substWord_gaussSubstE13E_injective (kseq n) (hw_eq'.symm.trans hw_eq)
  subst v'
  have ht1 : IsType1E13E v := (type_of_substWord_end hv_ne).2 (hw_eq ▸ hw_end)
  have hd0_zero : d₀ = 0 := by
    have hpre0 : [0] <+: gaussSubstE13E (kseq n) d₀ := by
      rcases hd0 with h | h
      · exact h
      · rcases fin3_cases d₀ with rfl | rfl | rfl
        · exfalso; have hlen := h.length_le; simp [gaussSubstE13E_apply] at hlen
        · exfalso; have hlen := h.length_le; simp [gaussSubstE13E_apply] at hlen
          have hk0 : kseq n = 0 := by omega
          simp only [gaussSubstE13E_apply, hk0, List.replicate_zero, List.nil_append] at h
          exact absurd (h.subset (a := (2 : Fin 3)) (by simp)) (by decide)
        · exfalso; simp only [gaussSubstE13E_apply] at h
          exact absurd (h.subset (a := (1 : Fin 3)) (by simp)) (by decide)
    have hd_ne1 : d₀ ≠ 1 := by
      rintro rfl
      obtain ⟨u', a, rfl, ha⟩ := (isType1E13E_iff _).1 ht1
      have h2 := (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := u')
        (by simpa [List.append_assoc] using hvd0)
      rcases ha with rfl | rfl
      · exact not_mem_01_gaussLangSeqE13E kseq (n + 1) h2
      · exact not_mem_11_gaussLangSeqE13E kseq (n + 1) h2
    rcases fin3_cases d₀ with rfl | rfl | rfl
    · rfl
    · exact absurd rfl hd_ne1
    · exfalso; have := hpre0.subset (a := (0 : Fin 3)) (by simp)
      simp [gaussSubstE13E_apply] at this
  have hd1_two : d₁ = 2 := by
    have hpre1 : [1] <+: gaussSubstE13E (kseq n) d₁ := by
      rcases hd1 with h | h
      · exact h
      · rcases fin3_cases d₁ with rfl | rfl | rfl
        · exfalso; have hlen := h.length_le; simp [gaussSubstE13E_apply] at hlen
        · exfalso; have hlen := h.length_le; simp [gaussSubstE13E_apply] at hlen
          have hk0 : kseq n = 0 := by omega
          simp only [gaussSubstE13E_apply, hk0, List.replicate_zero, List.nil_append] at h
          exact absurd (h.subset (a := (2 : Fin 3)) (by simp)) (by decide)
        · simp [gaussSubstE13E_apply]
    rcases fin3_cases d₁ with rfl | rfl | rfl
    · exfalso; have h1mem' := hpre1.subset (a := (1 : Fin 3)) (by simp)
      simp [gaussSubstE13E_apply] at h1mem'
    · exfalso; have h1mem' := hpre1.subset (a := (1 : Fin 3)) (by simp)
      simp [gaussSubstE13E_apply] at h1mem'
    · rfl
  subst hd0_zero hd1_two
  exact ⟨v, hv_mem, hw_eq, (isRightSpecial_type1_iff_e13e ht1).2 ⟨hvd0, hvd1⟩, ht1⟩

private lemma peel_type1_pref_nz {kseq : ℕ → ℕ} {n : ℕ} {w' : Word3}
    (hw_end : ∃ p, w' = p ++ [1])
    (h1 : (∃ tail, w' = [1] ++ tail) ∨
      (∃ tail, w' = List.replicate (kseq n + 1) 0 ++ [2] ++ tail))
    (h0 : w' ++ List.replicate (kseq n) 0 ++ [0] ∈ gaussLangSeqE13E kseq n)
    (h2 : w' ++ List.replicate (kseq n) 0 ++ [2] ∈ gaussLangSeqE13E kseq n) :
    ∃ v : Word3, v ∈ gaussLangSeqE13E kseq (n + 1) ∧
      w' = substWord (gaussSubstE13E (kseq n)) v ∧
      (gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v ∧ IsType2E13E v := by
  have hw_ne : ∃ p x, x ≠ 0 ∧ w' = p ++ [x] :=
    let ⟨p, hp⟩ := hw_end; ⟨p, 1, by decide, hp⟩
  have h0' : w' ++ (List.replicate (kseq n) 0 ++ [0]) ∈ gaussLangSeqE13E kseq n := by
    simpa [List.append_assoc] using h0
  have h2' : w' ++ (List.replicate (kseq n) 0 ++ [2]) ∈ gaussLangSeqE13E kseq n := by
    simpa [List.append_assoc] using h2
  obtain ⟨v, hv_ne, hw_eq, hv_mem, d₀, hvd0, hd0⟩ :=
    desubst_of_pref_nz_end_mem hw_ne h1 (by simp) h0'
  obtain ⟨v', _, hw_eq', _, d₁, hvd1, hd1⟩ :=
    desubst_of_pref_nz_end_mem hw_ne h1 (by simp) h2'
  have hv_eq : v' = v := substWord_gaussSubstE13E_injective (kseq n) (hw_eq'.symm.trans hw_eq)
  subst v'
  have ht2 : IsType2E13E v := (type_of_substWord_end hv_ne).1 (hw_eq ▸ hw_end)
  have hd0_zero : d₀ = 0 := by
    rcases hd0 with h | h
    · rcases fin3_cases d₀ with rfl | rfl | rfl
      · rfl
      · exfalso
        have hidx := List.IsPrefix.getElem h (i := kseq n) (by simp)
        simp [gaussSubstE13E_apply, List.getElem_append_right] at hidx
      · exfalso; have hmem0 := h.subset (a := (0 : Fin 3)) (by simp)
        simp [gaussSubstE13E_apply] at hmem0
    · have hmem_last : gLast d₀ ∈ List.replicate (kseq n) (0 : Fin 3) ++ [0] := by
        apply h.subset; rw [g_eq_pre_last]; simp
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hmem_last
      rcases hmem_last with ⟨_, h00⟩ | h00
      · exact absurd h00 (gLast_ne_zero d₀)
      · exact absurd h00 (gLast_ne_zero d₀)
  have hd1_one : d₁ = 1 := by
    rcases hd1 with h | h
    · rcases fin3_cases d₁ with rfl | rfl | rfl
      · exfalso
        have hidx := List.IsPrefix.getElem h (i := kseq n) (by simp)
        simp only [gaussSubstE13E_apply, List.replicate_succ'] at hidx
        rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)] at hidx
        simp at hidx
      · rfl
      · exfalso; have hmem2 := h.subset (a := (2 : Fin 3)) (by simp)
        simp [gaussSubstE13E_apply] at hmem2
    · rcases fin3_cases d₁ with rfl | rfl | rfl
      · exfalso; have hlen := h.length_le; simp [gaussSubstE13E_apply] at hlen
      · rfl
      · exfalso; have hmem1 := h.subset (a := (1 : Fin 3)) (by simp [gaussSubstE13E_apply])
        simp at hmem1
  subst hd0_zero hd1_one
  exact ⟨v, hv_mem, hw_eq, (isRightSpecial_type2_iff_e13e ht2).2 ⟨hvd0, hvd1⟩, ht2⟩

/-- Antecedent proposition (`prop:e-13-e-ante`, repaired to include `v = []` when `w = 0^j` with
`1 ≤ j ≤ kseq n` in Type 1): any nonempty right special factor of `L^{(n)}` pulls back up to
a prefix of `0`s of length `≤ kseq n + 1` to a right special factor of `L^{(n+1)}` of opposite
type (or `v = []` in the Type 1 pure-`0` case). -/
theorem prop_e13e_ante {kseq : ℕ → ℕ} {n : ℕ} {w : Word3} (hw : w ≠ [])
    (hrs : (gaussLangSeqE13E kseq n).IsRightSpecial w) :
    (IsType1E13E w → ∃ (q : ℕ) (v : Word3), q ≤ kseq n + 1 ∧
      v ∈ gaussLangSeqE13E kseq (n + 1) ∧
      List.replicate q 0 ++ w =
        substWord (gaussSubstE13E (kseq n)) v ++ List.replicate (kseq n) 0 ∧
      ((v = [] ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ kseq n ∧ w = List.replicate j 0) ∨
        ((gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v ∧ IsType2E13E v))) ∧
    (IsType2E13E w → ∃ (q : ℕ) (v : Word3), q ≤ kseq n + 1 ∧
      v ∈ gaussLangSeqE13E kseq (n + 1) ∧
      List.replicate q 0 ++ w = substWord (gaussSubstE13E (kseq n)) v ∧
      (gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v ∧ IsType1E13E v) := by
  refine ⟨fun ht1 ↦ ?_, fun ht2 ↦ ?_⟩
  · by_cases hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w
    · obtain ⟨p, rfl⟩ := type1_rs_ends_one_rep0 hnz hrs ht1
      obtain ⟨h0, h2⟩ := (isRightSpecial_type1_iff_e13e ht1).1 hrs
      have hnz' : (1 : Fin 3) ∈ p ++ [1] ∨ (2 : Fin 3) ∈ p ++ [1] := Or.inl (by simp)
      obtain ⟨z, t, x, hz, hx, hsplit⟩ := split_first_nz hnz'
      obtain ⟨a, rfl⟩ : ∃ a, z = List.replicate a 0 := ⟨z.length, only_zero_eq_rep hz⟩
      rcases fin3_cases x with rfl | rfl | rfl
      · exact absurd rfl hx
      · have ha0 : a = 0 := by
          by_contra hne
          have hpre : List.replicate a 0 ++ [1] <+:
              p ++ [1] ++ List.replicate (kseq n) 0 ++ [0] :=
            ⟨t ++ List.replicate (kseq n) 0 ++ [0], by
              rw [List.append_assoc (p ++ [1]), hsplit]; simp [List.append_assoc]⟩
          have ha1 := (gaussLangSeqE13E kseq n).isPrefix_mem hpre h0
          rw [show a = (a - 1) + 1 by omega, List.replicate_succ', List.append_assoc] at ha1
          exact not_mem_01_gaussLangSeqE13E kseq n
            ((gaussLangSeqE13E kseq n).append_left_mem ha1)
        subst ha0; simp only [List.replicate_zero, List.nil_append] at hsplit
        have hw0 : p ++ [1] = [1] ++ t := hsplit
        obtain ⟨v, hv_mem, hv_eq, hv_rs, hv_t2⟩ := peel_type1_pref_nz ⟨p, rfl⟩
          (Or.inl ⟨t, hw0⟩) (by simpa [List.append_assoc] using h0)
          (by simpa [List.append_assoc] using h2)
        refine ⟨0, v, Nat.zero_le _, hv_mem, ?_, Or.inr ⟨hv_rs, hv_t2⟩⟩
        rw [List.replicate_zero, List.nil_append, ← hv_eq]
      · have hmem_base : List.replicate a 0 ++ [2] ++ (t ++ List.replicate (kseq n) 0 ++ [0]) ∈
            gaussLangSeqE13E kseq n := by
          have heq : List.replicate a 0 ++ [2] ++ (t ++ List.replicate (kseq n) 0 ++ [0]) =
              p ++ [1] ++ List.replicate (kseq n) 0 ++ [0] := by
            rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (List.replicate a 0),
              ← List.append_assoc (List.replicate a 0), ← hsplit]
          rw [heq]; exact h0
        have ha_le : a ≤ kseq n + 1 := le_k_of_rep_two_mem hmem_base
        rcases eq_or_lt_of_le ha_le with rfl | _
        · obtain ⟨v, hv_mem, hv_eq, hv_rs, hv_t2⟩ := peel_type1_pref_nz ⟨p, rfl⟩
            (Or.inr ⟨t, hsplit⟩) (by simpa [List.append_assoc] using h0)
            (by simpa [List.append_assoc] using h2)
          refine ⟨0, v, Nat.zero_le _, hv_mem, ?_, Or.inr ⟨hv_rs, hv_t2⟩⟩
          rw [List.replicate_zero, List.nil_append, ← hv_eq]
        · have ht0 : [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t ++
                List.replicate (kseq n) 0) ++ [0] ∈ gaussLangSeqE13E kseq n ∨
              [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ t ++
                List.replicate (kseq n) 0) ++ [0] ∈ gaussLangSeqE13E kseq n := by
            simpa [List.append_assoc] using split_zero_or_one_of_rep_two (by simp) hmem_base
          have hmem2 : List.replicate a 0 ++ [2] ++ (t ++ List.replicate (kseq n) 0 ++ [2]) ∈
              gaussLangSeqE13E kseq n := by
            have heq : List.replicate a 0 ++ [2] ++ (t ++ List.replicate (kseq n) 0 ++ [2]) =
                p ++ [1] ++ List.replicate (kseq n) 0 ++ [2] := by
              rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (List.replicate a 0),
                ← List.append_assoc (List.replicate a 0), ← hsplit]
            rw [heq]; exact h2
          have ht2' : [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t ++
                List.replicate (kseq n) 0) ++ [2] ∈ gaussLangSeqE13E kseq n ∨
              [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ t ++
                List.replicate (kseq n) 0) ++ [2] ∈ gaussLangSeqE13E kseq n := by
            simpa [List.append_assoc] using split_zero_or_one_of_rep_two (by simp) hmem2
          rcases ante_ambig_nested_e13e kseq n
              (List.replicate (kseq n) 0 ++ [2] ++ t ++ List.replicate (kseq n) 0) 0 2 ht0 ht2'
              with ⟨hL0, hL2⟩ | ⟨hL0, hL2⟩
          · have hpref0 : List.replicate (kseq n) 0 ++ [2] ++ t =
                List.replicate (kseq n - a) 0 ++ (p ++ [1]) := by
              rw [hsplit, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
                show kseq n - a + a = kseq n by omega]
            have h0_rep : ([0] : Word3) ++ List.replicate (kseq n) 0 =
                List.replicate (kseq n + 1) 0 := by
              rw [List.replicate_succ]; rfl
            have hpre_full : List.replicate (kseq n + 1 - a) 0 ++ (p ++ [1]) =
                List.replicate (kseq n + 1) 0 ++ [2] ++ t := by
              rw [show kseq n + 1 - a = 1 + (kseq n - a) by omega, List.replicate_add,
                List.append_assoc, ← hpref0, show List.replicate 1 (0 : Fin 3) = [0] from rfl,
                ← List.append_assoc, ← List.append_assoc, h0_rep]
            have hmend : ∃ p₀, List.replicate (kseq n + 1) 0 ++ [2] ++ t = p₀ ++ [1] :=
              ⟨List.replicate (kseq n + 1 - a) 0 ++ p, by rw [← hpre_full, List.append_assoc]⟩
            have hL0' : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++
                List.replicate (kseq n) 0 ++ [0] ∈ gaussLangSeqE13E kseq n := by
              have heq : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++
                    List.replicate (kseq n) 0 ++ [0] =
                  [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t ++
                    List.replicate (kseq n) 0) ++ [0] := by
                rw [← h0_rep]; simp [List.append_assoc]
              rw [heq]; exact hL0
            have hL2' : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++
                List.replicate (kseq n) 0 ++ [2] ∈ gaussLangSeqE13E kseq n := by
              have heq : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++
                    List.replicate (kseq n) 0 ++ [2] =
                  [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t ++
                    List.replicate (kseq n) 0) ++ [2] := by
                rw [← h0_rep]; simp [List.append_assoc]
              rw [heq]; exact hL2
            obtain ⟨v, hv_mem, hv_eq, hv_rs, hv_t2⟩ := peel_type1_pref_nz hmend
              (Or.inr ⟨t, rfl⟩) hL0' hL2'
            refine ⟨kseq n + 1 - a, v, by omega, hv_mem, ?_, Or.inr ⟨hv_rs, hv_t2⟩⟩
            rw [← List.append_assoc, hpre_full, hv_eq]
          · have hpref0 : List.replicate (kseq n) 0 ++ [2] ++ t =
                List.replicate (kseq n - a) 0 ++ (p ++ [1]) := by
              rw [hsplit, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
                show kseq n - a + a = kseq n by omega]
            have hmend : ∃ p₀, [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) = p₀ ++ [1] :=
              ⟨[1] ++ List.replicate (kseq n - a) 0 ++ p, by
                rw [hpref0]; simp [List.append_assoc]⟩
            obtain ⟨v', hv'_mem, hv'_eq, hv'_rs, hv'_t2⟩ := peel_type1_pref_nz hmend
              (Or.inl ⟨List.replicate (kseq n) 0 ++ [2] ++ t, by simp [List.append_assoc]⟩)
              (by simpa [List.append_assoc] using hL0)
              (by simpa [List.append_assoc] using hL2)
            have hv'_head : ∃ v, v' = 2 :: v := by
              cases v' with
              | nil => simp at hv'_eq
              | cons c v =>
                rw [substWord_cons] at hv'_eq
                rcases fin3_cases c with rfl | rfl | rfl
                · exfalso; have hget := congrArg (fun l ↦ l[0]?) hv'_eq
                  simp [gaussSubstE13E_apply, List.replicate_succ] at hget
                · exfalso; have hget := congrArg (fun l ↦ l[0]?) hv'_eq
                  cases hk : kseq n with
                  | zero => simp [hk, gaussSubstE13E_apply] at hget
                  | succ _ => simp [hk, gaussSubstE13E_apply, List.replicate_succ] at hget
                · exact ⟨v, rfl⟩
            obtain ⟨v, rfl⟩ := hv'_head
            rw [substWord_cons, gaussSubstE13E_apply] at hv'_eq
            have hv_eq : List.replicate (kseq n) 0 ++ [2] ++ t =
                substWord (gaussSubstE13E (kseq n)) v := by
              simpa [List.append_assoc] using List.append_cancel_left hv'_eq
            have hv_t2 : IsType2E13E v := by
              obtain ⟨u', hu'⟩ := (isType2E13E_iff _).1 hv'_t2
              cases u' with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at hu'
                have hlen := congrArg List.length hv_eq
                rw [hu'.2, substWord_nil] at hlen; simp at hlen
              | cons _ u'' =>
                exact (isType2E13E_iff _).2 ⟨u'', by simpa using (List.cons.inj hu').2⟩
            have hv_rs : (gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v := by
              obtain ⟨hv0, hv1⟩ := (isRightSpecial_type2_iff_e13e hv'_t2).1 hv'_rs
              exact (isRightSpecial_type2_iff_e13e hv_t2).2
                ⟨(gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2])
                  (by simpa [List.append_assoc] using hv0),
                 (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2])
                  (by simpa [List.append_assoc] using hv1)⟩
            refine ⟨kseq n - a, v, by omega,
              (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2]) hv'_mem, ?_,
              Or.inr ⟨hv_rs, hv_t2⟩⟩
            rw [← List.append_assoc, ← hpref0, hv_eq]
    · have hzero : ∀ y ∈ w, y = 0 := fun y hy ↦ by
        rcases fin3_cases y with rfl | rfl | rfl <;> [rfl; exact absurd (Or.inl hy) hnz;
          exact absurd (Or.inr hy) hnz]
      obtain ⟨j, rfl⟩ : ∃ j, w = List.replicate j 0 := ⟨w.length, only_zero_eq_rep hzero⟩
      have hj_pos : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact absurd rfl hw
        · exact hpos
      obtain ⟨h0, _⟩ := (isRightSpecial_type1_iff_e13e ht1).1 hrs
      have hj_le : j + 1 ≤ kseq n + 1 := rep0_mem_gaussLangSeqE13E_iff.1 (by
        simpa [List.replicate_succ'] using h0)
      refine ⟨kseq n - j, [], by omega, nil_mem_gaussLangSeqE13E kseq (n + 1), ?_,
        Or.inl ⟨rfl, j, hj_pos, by omega, rfl⟩⟩
      rw [substWord_nil, List.nil_append, ← List.replicate_add, show kseq n - j + j = kseq n by
        omega]
  · obtain ⟨p, rfl⟩ := (isType2E13E_iff _).1 ht2
    obtain ⟨h0, h1⟩ := (isRightSpecial_type2_iff_e13e ht2).1 hrs
    have hnz : (1 : Fin 3) ∈ p ++ [2] ∨ (2 : Fin 3) ∈ p ++ [2] := Or.inr (by simp)
    obtain ⟨z, t, x, hz, hx, hsplit⟩ := split_first_nz hnz
    obtain ⟨a, rfl⟩ : ∃ a, z = List.replicate a 0 := ⟨z.length, only_zero_eq_rep hz⟩
    rcases fin3_cases x with rfl | rfl | rfl
    · exact absurd rfl hx
    · have ha0 : a = 0 := by
        by_contra hne
        have hpre : List.replicate a 0 ++ [1] <+: p ++ [2] ++ [0] :=
          ⟨t ++ [0], by rw [hsplit]; simp [List.append_assoc]⟩
        have ha1 := (gaussLangSeqE13E kseq n).isPrefix_mem hpre h0
        rw [show a = (a - 1) + 1 by omega, List.replicate_succ', List.append_assoc] at ha1
        exact not_mem_01_gaussLangSeqE13E kseq n ((gaussLangSeqE13E kseq n).append_left_mem ha1)
      subst ha0; simp only [List.replicate_zero, List.nil_append] at hsplit
      obtain ⟨v, hv_mem, hv_eq, hv_rs, hv_t1⟩ := peel_type2_pref_nz ⟨p, rfl⟩ (Or.inl ⟨t, hsplit⟩)
        h0 h1
      exact ⟨0, v, Nat.zero_le _, hv_mem, by simpa using hv_eq, hv_rs, hv_t1⟩
    · have hmem_base : List.replicate a 0 ++ [2] ++ (t ++ [0]) ∈ gaussLangSeqE13E kseq n := by
        have heq : List.replicate a 0 ++ [2] ++ (t ++ [0]) = p ++ [2] ++ [0] := by
          rw [← List.append_assoc, List.append_assoc (List.replicate a 0),
            ← List.append_assoc (List.replicate a 0), ← hsplit]
        rw [heq]; exact h0
      have ha_le : a ≤ kseq n + 1 := le_k_of_rep_two_mem hmem_base
      rcases eq_or_lt_of_le ha_le with rfl | _
      · obtain ⟨v, hv_mem, hv_eq, hv_rs, hv_t1⟩ := peel_type2_pref_nz ⟨p, rfl⟩
          (Or.inr ⟨t, hsplit⟩) h0 h1
        exact ⟨0, v, Nat.zero_le _, hv_mem, by simpa using hv_eq, hv_rs, hv_t1⟩
      · have ht0 : [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) ++ [0] ∈
              gaussLangSeqE13E kseq n ∨
            [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) ++ [0] ∈
              gaussLangSeqE13E kseq n := by
          simpa [List.append_assoc] using split_zero_or_one_of_rep_two (by simp) hmem_base
        have hmem1 : List.replicate a 0 ++ [2] ++ (t ++ [1]) ∈ gaussLangSeqE13E kseq n := by
          have heq : List.replicate a 0 ++ [2] ++ (t ++ [1]) = p ++ [2] ++ [1] := by
            rw [← List.append_assoc, List.append_assoc (List.replicate a 0),
              ← List.append_assoc (List.replicate a 0), ← hsplit]
          rw [heq]; exact h1
        have ht1' : [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) ++ [1] ∈
              gaussLangSeqE13E kseq n ∨
            [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) ++ [1] ∈
              gaussLangSeqE13E kseq n := by
          simpa [List.append_assoc] using split_zero_or_one_of_rep_two (by simp) hmem1
        rcases ante_ambig_nested_e13e kseq n (List.replicate (kseq n) 0 ++ [2] ++ t) 0 1 ht0 ht1'
            with ⟨hL0, hL1⟩ | ⟨hL0, hL1⟩
        · have hpref0 : List.replicate (kseq n) 0 ++ [2] ++ t =
              List.replicate (kseq n - a) 0 ++ (p ++ [2]) := by
            rw [hsplit, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
              show kseq n - a + a = kseq n by omega]
          have h0_rep : ([0] : Word3) ++ List.replicate (kseq n) 0 =
              List.replicate (kseq n + 1) 0 := by
            rw [List.replicate_succ]; rfl
          have hpre_full : List.replicate (kseq n + 1 - a) 0 ++ (p ++ [2]) =
              List.replicate (kseq n + 1) 0 ++ [2] ++ t := by
            rw [show kseq n + 1 - a = 1 + (kseq n - a) by omega, List.replicate_add,
              List.append_assoc, ← hpref0, show List.replicate 1 (0 : Fin 3) = [0] from rfl,
              ← List.append_assoc, ← List.append_assoc, h0_rep]
          have hmend : ∃ p₀, List.replicate (kseq n + 1) 0 ++ [2] ++ t = p₀ ++ [2] :=
            ⟨List.replicate (kseq n + 1 - a) 0 ++ p, by rw [← hpre_full, List.append_assoc]⟩
          have hL0' : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++ [0] ∈
              gaussLangSeqE13E kseq n := by
            have heq : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++ [0] =
                [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) ++ [0] := by
              rw [← h0_rep]; simp [List.append_assoc]
            rw [heq]; exact hL0
          have hL1' : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++ [1] ∈
              gaussLangSeqE13E kseq n := by
            have heq : (List.replicate (kseq n + 1) 0 ++ [2] ++ t) ++ [1] =
                [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) ++ [1] := by
              rw [← h0_rep]; simp [List.append_assoc]
            rw [heq]; exact hL1
          obtain ⟨v, hv_mem, hv_eq, hv_rs, hv_t1⟩ := peel_type2_pref_nz hmend (Or.inr ⟨t, rfl⟩)
            hL0' hL1'
          exact ⟨kseq n + 1 - a, v, by omega, hv_mem, by rw [hpre_full, hv_eq], hv_rs, hv_t1⟩
        · have hpref0 : List.replicate (kseq n) 0 ++ [2] ++ t =
              List.replicate (kseq n - a) 0 ++ (p ++ [2]) := by
            rw [hsplit, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
              show kseq n - a + a = kseq n by omega]
          have hmend : ∃ p₀, [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ t) = p₀ ++ [2] :=
            ⟨[1] ++ List.replicate (kseq n - a) 0 ++ p, by
              rw [hpref0]; simp [List.append_assoc]⟩
          obtain ⟨v', hv'_mem, hv'_eq, hv'_rs, hv'_t1⟩ := peel_type2_pref_nz hmend
            (Or.inl ⟨List.replicate (kseq n) 0 ++ [2] ++ t, by simp [List.append_assoc]⟩)
            (by simpa [List.append_assoc] using hL0)
            (by simpa [List.append_assoc] using hL1)
          have hv'_head : ∃ v, v' = 2 :: v := by
            cases v' with
            | nil => simp at hv'_eq
            | cons c v =>
              rw [substWord_cons] at hv'_eq
              rcases fin3_cases c with rfl | rfl | rfl
              · exfalso; have hget := congrArg (fun l ↦ l[0]?) hv'_eq
                simp [gaussSubstE13E_apply, List.replicate_succ] at hget
              · exfalso; have hget := congrArg (fun l ↦ l[0]?) hv'_eq
                cases hk : kseq n with
                | zero => simp [hk, gaussSubstE13E_apply] at hget
                | succ _ => simp [hk, gaussSubstE13E_apply, List.replicate_succ] at hget
              · exact ⟨v, rfl⟩
          obtain ⟨v, rfl⟩ := hv'_head
          rw [substWord_cons, gaussSubstE13E_apply] at hv'_eq
          have hv_eq : List.replicate (kseq n) 0 ++ [2] ++ t =
              substWord (gaussSubstE13E (kseq n)) v := by
            simpa [List.append_assoc] using List.append_cancel_left hv'_eq
          have hv_t1 : IsType1E13E v := by
            obtain ⟨u', b, hu', hb⟩ := (isType1E13E_iff _).1 hv'_t1
            cases u' with
            | nil => simp only [List.nil_append, List.cons.injEq] at hu'
                     exfalso; have : (2 : Fin 3) = b := hu'.1; rcases hb with rfl | rfl <;>
                       exact absurd this (by decide)
            | cons _ u'' =>
              exact (isType1E13E_iff _).2 ⟨u'', b, by simpa using (List.cons.inj hu').2, hb⟩
          have hv_rs : (gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v := by
            obtain ⟨hv0, hv2⟩ := (isRightSpecial_type1_iff_e13e hv'_t1).1 hv'_rs
            exact (isRightSpecial_type1_iff_e13e hv_t1).2
              ⟨(gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2])
                (by simpa [List.append_assoc] using hv0),
               (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2])
                (by simpa [List.append_assoc] using hv2)⟩
          exact ⟨kseq n - a, v, by omega,
            (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2]) hv'_mem,
            by rw [← hpref0, hv_eq], hv_rs, hv_t1⟩

/-- Erratum counterexample for `prop:e-13-e-ante` (`L2543`): for `kseq = (1, 0, 0, ...)`, `[0]`
is a Type 1 right special factor of `gaussLangE13E kseq`, yet no prefix of `0`s and Type 2 word
`v` satisfy `c ++ [0] = S_1^G(v) ++ [0]`. -/
theorem counterexample_prop_e13e_ante_nil :
    let kseq : ℕ → ℕ := fun m ↦ if m = 0 then 1 else 0
    (gaussLangE13E kseq).IsRightSpecial [0] ∧ IsType1E13E [0] ∧
      ∀ (q : ℕ) (v : Word3), IsType2E13E v →
        List.replicate q 0 ++ [0] ≠
          substWord (gaussSubstE13E (kseq 0)) v ++ List.replicate (kseq 0) 0 := by
  intro kseq
  have ht1 : IsType1E13E [0] := (isType1E13E_iff _).2 ⟨[], 0, rfl, Or.inl rfl⟩
  have h00 : [0, 0] ∈ gaussLangSeqE13E kseq 0 :=
    (mem_00_gaussLangSeqE13E_iff kseq 0).2 (by simp [kseq])
  have h02 : [0, 2] ∈ gaussLangSeqE13E kseq 0 := mem_02_gaussLangSeqE13E kseq 0
  rw [gaussLangE13E_def]
  refine ⟨(isRightSpecial_type1_iff_e13e ht1).2 ⟨h00, h02⟩, ht1, fun q v hv heq ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (isType2E13E_iff _).1 hv
  have h1mem : (1 : Fin 3) ∈ substWord (gaussSubstE13E (kseq 0)) (u ++ [2]) ++
      List.replicate (kseq 0) 0 := by
    rw [substWord_append, substWord_singleton, gaussSubstE13E_apply]; simp
  rw [← heq] at h1mem
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at h1mem
  rcases h1mem with ⟨_, h10⟩ | h10 <;> exact absurd h10 (by decide)

/-- Extended-image proposition (`prop:e-13-e-extimg`, `L2548`): `S_{k_n}^G` sends Type 1 right
special factors of `L^{(n+1)}` to Type 2 right special factors of `L^{(n)}`, and
`v ↦ S_{k_n}^G(v) 0^{k_n}` sends Type 2 right special factors of `L^{(n+1)}` to Type 1 right
special factors of `L^{(n)}`. -/
theorem prop_e13e_extimg {kseq : ℕ → ℕ} {n : ℕ} {v : Word3}
    (hrs : (gaussLangSeqE13E kseq (n + 1)).IsRightSpecial v) :
    (IsType1E13E v →
      (gaussLangSeqE13E kseq n).IsRightSpecial (substWord (gaussSubstE13E (kseq n)) v) ∧
        IsType2E13E (substWord (gaussSubstE13E (kseq n)) v)) ∧
    (IsType2E13E v →
      (gaussLangSeqE13E kseq n).IsRightSpecial
        (substWord (gaussSubstE13E (kseq n)) v ++ List.replicate (kseq n) 0) ∧
        IsType1E13E (substWord (gaussSubstE13E (kseq n)) v ++ List.replicate (kseq n) 0)) := by
  refine ⟨fun ht1 ↦ ?_, fun ht2 ↦ ?_⟩
  · obtain ⟨hv0, hv2⟩ := (isRightSpecial_type1_iff_e13e ht1).1 hrs
    have hw0 := gaussLangSeqE13E_succ_subst hv0
    have hw2 := gaussLangSeqE13E_succ_subst hv2
    rw [substWord_append, substWord_singleton, gaussSubstE13E_apply, List.replicate_succ] at hw0
    rw [substWord_append, substWord_singleton, gaussSubstE13E_apply] at hw2
    have h0' : substWord (gaussSubstE13E (kseq n)) v ++ [0] ∈ gaussLangSeqE13E kseq n :=
      (gaussLangSeqE13E kseq n).isPrefix_mem ⟨List.replicate (kseq n) 0 ++ [2],
        by simp [List.append_assoc]⟩ hw0
    have h1' : substWord (gaussSubstE13E (kseq n)) v ++ [1] ∈ gaussLangSeqE13E kseq n := hw2
    have ht2 := subst_type2_of_type1 (k := kseq n) ht1
    exact ⟨(isRightSpecial_type2_iff_e13e ht2).2 ⟨h0', h1'⟩, ht2⟩
  · obtain ⟨hv0, hv1⟩ := (isRightSpecial_type2_iff_e13e ht2).1 hrs
    have hw0 := gaussLangSeqE13E_succ_subst hv0
    have hw1 := gaussLangSeqE13E_succ_subst hv1
    rw [substWord_append, substWord_singleton, gaussSubstE13E_apply, List.replicate_succ'] at hw0
    rw [substWord_append, substWord_singleton, gaussSubstE13E_apply] at hw1
    have h0' : substWord (gaussSubstE13E (kseq n)) v ++ List.replicate (kseq n) 0 ++ [0] ∈
        gaussLangSeqE13E kseq n :=
      (gaussLangSeqE13E kseq n).isPrefix_mem ⟨[2], by simp [List.append_assoc]⟩ hw0
    have h2' : substWord (gaussSubstE13E (kseq n)) v ++ List.replicate (kseq n) 0 ++ [2] ∈
        gaussLangSeqE13E kseq n := by simpa [List.append_assoc] using hw1
    have ht1 := subst_type1_of_type2 (k := kseq n) ht2
    exact ⟨(isRightSpecial_type1_iff_e13e ht1).2 ⟨h0', h2'⟩, ht1⟩

/-! ### 2. Sequences `v_m, w_m` and Ordering (`lem:e-13-e-ordered`) -/

/-- Auxiliary paired recursion producing `(v_m(L), w_m(L))` for `(e, 13, e)`. -/
def seqPairE13E : ℕ → (ℕ → ℕ) → Word3 × Word3
  | 0, _ => ([], [])
  | m + 1, kseq =>
    let v := substWord (gaussSubstE13E (kseq 0))
        (seqPairE13E m (shiftSeqE13E kseq 1)).2 ++ List.replicate (kseq 0) 0
    let v1 := substWord (gaussSubstE13E (kseq 1))
        (seqPairE13E m (shiftSeqE13E kseq 2)).2 ++ List.replicate (kseq 1) 0
    (v, substWord (gaussSubstE13E (kseq 0)) v1)
theorem seqPairE13E_def (m : ℕ) (kseq : ℕ → ℕ) : seqPairE13E m kseq = match m with
    | 0 => ([], [])
    | m' + 1 =>
      let v := substWord (gaussSubstE13E (kseq 0))
          (seqPairE13E m' (shiftSeqE13E kseq 1)).2 ++ List.replicate (kseq 0) 0
      let v1 := substWord (gaussSubstE13E (kseq 1))
          (seqPairE13E m' (shiftSeqE13E kseq 2)).2 ++ List.replicate (kseq 1) 0
      (v, substWord (gaussSubstE13E (kseq 0)) v1) := by cases m <;> rfl

/-- The `m`-th Type 1 right-special candidate word `v_m(L)` (`L2552`). -/
def seqVE13E (kseq : ℕ → ℕ) (m : ℕ) : Word3 := (seqPairE13E m kseq).1
theorem seqVE13E_def (kseq : ℕ → ℕ) (m : ℕ) : seqVE13E kseq m = (seqPairE13E m kseq).1 := by rfl

/-- The `m`-th Type 2 right-special candidate word `w_m(L)` (`L2552`). -/
def seqWE13E (kseq : ℕ → ℕ) (m : ℕ) : Word3 := (seqPairE13E m kseq).2
theorem seqWE13E_def (kseq : ℕ → ℕ) (m : ℕ) : seqWE13E kseq m = (seqPairE13E m kseq).2 := by rfl

@[simp, grind =] theorem seqVE13E_zero (kseq : ℕ → ℕ) : seqVE13E kseq 0 = [] := by rfl
@[simp, grind =] theorem seqWE13E_zero (kseq : ℕ → ℕ) : seqWE13E kseq 0 = [] := by rfl

@[simp, grind =] theorem seqVE13E_succ (kseq : ℕ → ℕ) (m : ℕ) :
    seqVE13E kseq (m + 1) =
      substWord (gaussSubstE13E (kseq 0)) (seqWE13E (shiftSeqE13E kseq 1) m) ++
        List.replicate (kseq 0) 0 := by rfl

private lemma shiftSeqE13E_shiftSeqE13E (kseq : ℕ → ℕ) (a b : ℕ) :
    shiftSeqE13E (shiftSeqE13E kseq a) b = shiftSeqE13E kseq (a + b) :=
  funext fun r ↦ by simp [shiftSeqE13E_apply, Nat.add_assoc]

@[simp, grind =] theorem seqWE13E_succ (kseq : ℕ → ℕ) (m : ℕ) :
    seqWE13E kseq (m + 1) =
      substWord (gaussSubstE13E (kseq 0)) (seqVE13E (shiftSeqE13E kseq 1) (m + 1)) := by
  rw [seqWE13E_def, seqVE13E_def, seqPairE13E_def, seqPairE13E_def]
  dsimp only
  rw [shiftSeqE13E_apply, Nat.add_zero, shiftSeqE13E_shiftSeqE13E]

/-- Two-step recurrence `(v-recur)` (`L2582`) for `seqVE13E`. -/
theorem seqVE13E_recur (kseq : ℕ → ℕ) (m : ℕ) :
    seqVE13E kseq (m + 1) =
      substWord (compSubst (gaussSubstE13E (kseq 0)) (gaussSubstE13E (kseq 1)))
          (seqVE13E (shiftSeqE13E kseq 2) m) ++
        List.replicate (kseq 0) 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [seqVE13E_succ, seqWE13E_succ, shiftSeqE13E_apply, Nat.add_zero,
      shiftSeqE13E_shiftSeqE13E, substWord_compSubst]

/-- Two-step recurrence `(w-recur)` (`L2587`) for `seqWE13E`. -/
theorem seqWE13E_recur (kseq : ℕ → ℕ) (m : ℕ) :
    seqWE13E kseq (m + 1) =
      substWord (compSubst (gaussSubstE13E (kseq 0)) (gaussSubstE13E (kseq 1)))
          (seqWE13E (shiftSeqE13E kseq 2) m) ++
        substWord (gaussSubstE13E (kseq 0)) (List.replicate (kseq 1) 0) := by
  rw [seqWE13E_succ, seqVE13E_succ, shiftSeqE13E_apply, Nat.add_zero,
    shiftSeqE13E_shiftSeqE13E, substWord_append, substWord_compSubst]

/-- Explicit expansion of `S_{k₀}^G(0^{k₁})` as `(0^{k₀+1} 2)^{k₁}` matching `(w-recur)`. -/
theorem substWord_gaussSubst_rep_zero (k₀ k₁ : ℕ) :
    substWord (gaussSubstE13E k₀) (List.replicate k₁ 0) =
      (List.replicate k₁ (List.replicate (k₀ + 1) 0 ++ [2])).flatten := by
  induction k₁ with
  | zero => simp
  | succ k₁ ih =>
    rw [List.replicate_succ, substWord_cons, gaussSubstE13E_apply, ih]
    simp [List.replicate_succ]

private lemma substWord_suffix {A : Type*} (σ : Substitution A) {u v : List A} (h : u <:+ v) :
    substWord σ u <:+ substWord σ v := by
  obtain ⟨p, rfl⟩ := h; rw [substWord_append]; exact ⟨substWord σ p, rfl⟩

private lemma isSuffix_append_right {α : Type*} {u v : List α} (h : u <:+ v) (w : List α) :
    u ++ w <:+ v ++ w := by
  obtain ⟨p, rfl⟩ := h; exact ⟨p, by simp [List.append_assoc]⟩

private lemma seqVE13E_suffix_succ (m : ℕ) :
    ∀ kseq : ℕ → ℕ, seqVE13E kseq m <:+ seqVE13E kseq (m + 1) := by
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro kseq; rw [seqVE13E_recur, seqVE13E_recur]
    exact isSuffix_append_right (substWord_suffix _ (ih (shiftSeqE13E kseq 2))) _

private lemma seqWE13E_suffix_succ (m : ℕ) :
    ∀ kseq : ℕ → ℕ, seqWE13E kseq m <:+ seqWE13E kseq (m + 1) := by
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro kseq; rw [seqWE13E_recur, seqWE13E_recur]
    exact isSuffix_append_right (substWord_suffix _ (ih (shiftSeqE13E kseq 2))) _

/-- Ordering and right-special properties of `{v_m}, {w_m}` (`lem:e-13-e-ordered`, `L2561`). -/
theorem lem_e13e_ordered (kseq : ℕ → ℕ) :
    (∀ {m n : ℕ}, m ≤ n → seqVE13E kseq m <:+ seqVE13E kseq n) ∧
    (∀ {m n : ℕ}, m ≤ n → seqWE13E kseq m <:+ seqWE13E kseq n) ∧
    (∀ m : ℕ, seqVE13E kseq m = [] ∨
      ((gaussLangE13E kseq).IsRightSpecial (seqVE13E kseq m) ∧
        IsType1E13E (seqVE13E kseq m))) ∧
    (∀ m : ℕ, seqWE13E kseq m = [] ∨
      ((gaussLangE13E kseq).IsRightSpecial (seqWE13E kseq m) ∧
        IsType2E13E (seqWE13E kseq m))) := by
  have hmonoV : ∀ {kseq m n}, m ≤ n → seqVE13E kseq m <:+ seqVE13E kseq n := by
    intro kseq m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => exact List.suffix_rfl
    | succ d ih => exact ih.trans (seqVE13E_suffix_succ (m + d) kseq)
  have hmonoW : ∀ {kseq m n}, m ≤ n → seqWE13E kseq m <:+ seqWE13E kseq n := by
    intro kseq m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => exact List.suffix_rfl
    | succ d ih => exact ih.trans (seqWE13E_suffix_succ (m + d) kseq)
  have hrs : ∀ m (ks : ℕ → ℕ),
      (seqVE13E ks m = [] ∨
        ((gaussLangE13E ks).IsRightSpecial (seqVE13E ks m) ∧ IsType1E13E (seqVE13E ks m))) ∧
      (seqWE13E ks m = [] ∨
        ((gaussLangE13E ks).IsRightSpecial (seqWE13E ks m) ∧ IsType2E13E (seqWE13E ks m))) := by
    intro m; induction m with
    | zero => intro _; exact ⟨Or.inl rfl, Or.inl rfl⟩
    | succ m ih =>
      have stepV : ∀ ks : ℕ → ℕ, seqVE13E ks (m + 1) = [] ∨
          ((gaussLangE13E ks).IsRightSpecial (seqVE13E ks (m + 1)) ∧
            IsType1E13E (seqVE13E ks (m + 1))) := fun ks ↦ by
        rw [seqVE13E_succ]
        rcases (ih (shiftSeqE13E ks 1)).2 with hnil | ⟨hrsW, ht2W⟩
        · rw [hnil, substWord_nil, List.nil_append]
          cases hk : ks 0 with
          | zero => exact Or.inl rfl
          | succ k' =>
            right
            have ht1 : IsType1E13E (List.replicate (k' + 1) 0) := (isType1E13E_iff _).2
              ⟨List.replicate k' 0, 0, List.replicate_succ', Or.inl rfl⟩
            have h0 : List.replicate (k' + 1) 0 ++ [0] ∈ gaussLangSeqE13E ks 0 := by
              rw [← List.replicate_succ', rep0_mem_gaussLangSeqE13E_iff, hk]
            have h2 : List.replicate (k' + 1) 0 ++ [2] ∈ gaussLangSeqE13E ks 0 := by
              have hsub := gaussLangSeqE13E_succ_subst (letter_mem_gaussLangSeqE13E ks 1 0)
              rw [substWord_singleton, gaussSubstE13E_apply, hk] at hsub
              exact (gaussLangSeqE13E ks 0).append_left_mem (u := [0])
                (by simpa [List.replicate_succ, List.append_assoc] using hsub)
            rw [gaussLangE13E_def]
            exact ⟨(isRightSpecial_type1_iff_e13e ht1).2 ⟨h0, h2⟩, ht1⟩
        · right
          have hrsW' : (gaussLangSeqE13E ks 1).IsRightSpecial (seqWE13E (shiftSeqE13E ks 1) m) := by
            simpa only [gaussLangE13E_def, mem_gaussLangSeqE13E_shift] using hrsW
          rw [gaussLangE13E_def]
          exact (prop_e13e_extimg (kseq := ks) (n := 0) hrsW').2 ht2W
      intro ks
      refine ⟨stepV ks, ?_⟩
      rw [seqWE13E_succ]
      rcases stepV (shiftSeqE13E ks 1) with hnil | ⟨hrsV, ht1V⟩
      · left; rw [hnil, substWord_nil]
      · right
        have hrsV' : (gaussLangSeqE13E ks 1).IsRightSpecial
            (seqVE13E (shiftSeqE13E ks 1) (m + 1)) := by
          simpa only [gaussLangE13E_def, mem_gaussLangSeqE13E_shift] using hrsV
        rw [gaussLangE13E_def]
        exact (prop_e13e_extimg (kseq := ks) (n := 0) hrsV').1 ht1V
  exact ⟨hmonoV, hmonoW, fun m ↦ (hrs m kseq).1, fun m ↦ (hrs m kseq).2⟩

/-- Explicit verification of the example (`L2572–2577`) for `kseq = (1, 0, 0, ...)`:
`v_m = [0]` and `w_m = []` for all `m ≥ 1`. -/
theorem example_seqVW_e13e_L2572 (m : ℕ) (hm : 1 ≤ m) :
    let kseq : ℕ → ℕ := fun r ↦ if r = 0 then 1 else 0
    seqVE13E kseq m = [0] ∧ seqWE13E kseq m = [] := by
  intro kseq
  have hshift_zero : ∀ s ≥ 1, ∀ m, seqVE13E (shiftSeqE13E kseq s) m = [] ∧
      seqWE13E (shiftSeqE13E kseq s) m = [] := by
    intro s hs m; induction m generalizing s with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have h0 : shiftSeqE13E kseq s 0 = 0 := by simp [kseq]; omega
      have hV : seqVE13E (shiftSeqE13E kseq s) (m + 1) = [] := by
        rw [seqVE13E_succ, h0, shiftSeqE13E_shiftSeqE13E, (ih (s + 1) (by omega)).2,
          substWord_nil, List.replicate_zero, List.nil_append]
      have hW : seqWE13E (shiftSeqE13E kseq s) (m + 1) = [] := by
        rw [seqWE13E_succ, shiftSeqE13E_shiftSeqE13E]
        have hs1 : shiftSeqE13E kseq (s + 1) 0 = 0 := by simp [kseq]
        have hV1 : seqVE13E (shiftSeqE13E kseq (s + 1)) (m + 1) = [] := by
          rw [seqVE13E_succ, hs1, shiftSeqE13E_shiftSeqE13E, (ih (s + 1 + 1) (by omega)).2,
            substWord_nil, List.replicate_zero, List.nil_append]
        rw [hV1, substWord_nil]
      exact ⟨hV, hW⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, seqVE13E_succ, seqWE13E_succ]
  refine ⟨?_, ?_⟩
  · rw [(hshift_zero 1 le_rfl m').2]; simp [kseq]
  · rw [(hshift_zero 1 le_rfl (m' + 1)).1, substWord_nil]

end Papers.arxiv_2410_02032

module

public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TriangleBasics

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
# Triangle Map `(e, e, e)`: Antecedents and Extension Maps

Formalization of Sections 6.3–6.4 of Garrity–Osterman (`arXiv:2410.02032`), under standard Lean
axioms: canonical antecedent decomposition (`prop:eee-ante`), bispecial boundary restrictions
(`prop:bispecial-a-b`), extension maps (`leftExtMapEEE`, `rightExtMapEEE`), `prop:extension`
(repaired with `IsCanonicalPrefixEEE`), `cor:extension-descendent`, `cor:possible-ext-image`, and
the counterexample (`counterexample_prop_extension_noncanonical`).

## Main declarations

* `IsAnteLeftBoundaryEEE`, `IsAnteRightBoundaryEEE`, `IsCanonicalPrefixEEE`,
  `substWord_gaussSubstEEE_injective`, `existsUnique_ante_gaussLang`, `mem_gaussLang_ante_iff`,
  `prop_eee_ante`: admissible boundary words and unique antecedent decomposition.
* `leftSpecial_ante_eq_gaussLang`, `rightSpecial_ante_eq_gaussLang`, `prop_bispecial_a_b`:
  bispecial boundary restrictions.
* `leftExtMapEEE`, `rightExtMapEEE`, `leftExtensions_ante_gaussLang_subset`,
  `rightExtensions_ante_gaussLang_subset`, `biExtensions_ante_gaussLang`,
  `cor_extension_descendent`, `cor_possible_ext_image`: extension maps and bispecial descent.
* `counterexample_prop_extension_noncanonical`: non-canonical counterexample for the unguarded
  extension statement.

## Source correspondence

* Section 6.3 (`\ref{sec:eee-ante}`): Proposition `\ref{prop:eee-ante}`.
* Section 6.4 (`\ref{sec:eee-extensions}`): Proposition `\ref{prop:bispecial-a-b}`, extension
  maps `\alpha^L_a` and `\alpha^R_{b,k_0}`, Proposition `\ref{prop:extension}` (repaired with
  `IsCanonicalPrefixEEE`), Corollaries `\ref{cor:extension-descendent}` and
  `\ref{cor:possible-ext-image}`.

## Formalization notes

* Section 6.4 (`\ref{prop:extension}`): omits `IsCanonicalPrefixEEE` (`a = 1^{k_0} 3` when
  `1^{k_0} 3` is a prefix of `w`); fails at `seq ≡ 0`, `a = []`, `v = [1]`, `b = []` (`w = [2]`).
* Section 6.4 (`\ref{prop:extension}`): writes `\alpha^R(c) \neq \varepsilon` for
  `\alpha^R(d) \neq \varepsilon`; `\ref{cor:possible-ext-image}` writes `b \in \{0, 1^{k_0}\}`
  for `b \in \{\varepsilon, 1^{k_0}\}`.
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

/-! ### 1. Antecedent Boundary Predicates and Block Alignment -/

/-- Admissible left boundary words `a ∈ {[], 2, 02, ..., 0^{k₀}2}` (in 0-indexed alphabet). -/
def IsAnteLeftBoundaryEEE (k₀ : ℕ) (a : Word3) : Prop :=
  a = [] ∨ ∃ p ≤ k₀, a = List.replicate p 0 ++ [2]
theorem isAnteLeftBoundaryEEE_def (k₀ : ℕ) (a : Word3) :
    IsAnteLeftBoundaryEEE k₀ a = (a = [] ∨ ∃ p ≤ k₀, a = List.replicate p 0 ++ [2]) := by rfl
@[simp, grind =] theorem isAnteLeftBoundaryEEE_iff (k₀ : ℕ) (a : Word3) :
    IsAnteLeftBoundaryEEE k₀ a ↔ a = [] ∨ ∃ p ≤ k₀, a = List.replicate p 0 ++ [2] := by
  exact Iff.rfl
theorem isAnteLeftBoundaryEEE_nil (k₀ : ℕ) : IsAnteLeftBoundaryEEE k₀ [] := Or.inl rfl
theorem isAnteLeftBoundaryEEE_max (k₀ : ℕ) :
    IsAnteLeftBoundaryEEE k₀ (List.replicate k₀ 0 ++ [2]) := Or.inr ⟨k₀, le_rfl, rfl⟩

/-- Admissible right boundary words `b ∈ {[], 0, 0^2, ..., 0^{k₀+1}}`. -/
def IsAnteRightBoundaryEEE (k₀ : ℕ) (b : Word3) : Prop :=
  ∃ q ≤ k₀ + 1, b = List.replicate q 0
theorem isAnteRightBoundaryEEE_def (k₀ : ℕ) (b : Word3) :
    IsAnteRightBoundaryEEE k₀ b = (∃ q ≤ k₀ + 1, b = List.replicate q 0) := by rfl
@[simp, grind =] theorem isAnteRightBoundaryEEE_iff (k₀ : ℕ) (b : Word3) :
    IsAnteRightBoundaryEEE k₀ b ↔ ∃ q ≤ k₀ + 1, b = List.replicate q 0 := by exact Iff.rfl
theorem isAnteRightBoundaryEEE_nil (k₀ : ℕ) : IsAnteRightBoundaryEEE k₀ [] :=
  ⟨0, Nat.zero_le _, rfl⟩
theorem isAnteRightBoundaryEEE_k (k₀ : ℕ) :
    IsAnteRightBoundaryEEE k₀ (List.replicate k₀ 0) := ⟨k₀, Nat.le_succ k₀, rfl⟩
theorem isAnteRightBoundaryEEE_succ (k₀ : ℕ) :
    IsAnteRightBoundaryEEE k₀ (List.replicate (k₀ + 1) 0) := ⟨k₀ + 1, le_rfl, rfl⟩

/-- Canonical prefix condition: if `0^{k₀}2` is a prefix of `w`, then `a = 0^{k₀}2`. -/
def IsCanonicalPrefixEEE (k₀ : ℕ) (a w : Word3) : Prop :=
  (List.replicate k₀ 0 ++ [2]) <+: w → a = List.replicate k₀ 0 ++ [2]
theorem isCanonicalPrefixEEE_def (k₀ : ℕ) (a w : Word3) :
    IsCanonicalPrefixEEE k₀ a w =
      ((List.replicate k₀ 0 ++ [2]) <+: w → a = List.replicate k₀ 0 ++ [2]) := by rfl
@[simp, grind =] theorem isCanonicalPrefixEEE_iff (k₀ : ℕ) (a w : Word3) :
    IsCanonicalPrefixEEE k₀ a w ↔
      ((List.replicate k₀ 0 ++ [2]) <+: w → a = List.replicate k₀ 0 ++ [2]) := by exact Iff.rfl

private lemma pref_cancel {α : Type*} {p u v : List α} (h : p ++ u <+: p ++ v) : u <+: v :=
  let ⟨r, hr⟩ := h; ⟨r, List.append_cancel_left (by rw [← List.append_assoc, hr])⟩
private lemma suf_cancel {α : Type*} {s u v : List α} (h : u ++ s <:+ v ++ s) : u <:+ v :=
  let ⟨r, hr⟩ := h; ⟨r, List.append_cancel_right (by rw [List.append_assoc, hr])⟩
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
private lemma exists_snoc {α : Type*} {l : List α} (h : l ≠ []) : ∃ l' x, l = l' ++ [x] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h | append_singleton l' x _ => exact ⟨l', x, rfl⟩
private lemma append_sgl_inj {α : Type*} {u v : List α} {a b : α} (h : u ++ [a] = v ++ [b]) :
    u = v ∧ a = b := by
  have := congrArg List.length h; simp at this; simpa using List.append_inj h (by omega)
private lemma only_zero_eq_rep {l : Word3} (h : ∀ y ∈ l, y = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons y t ih =>
    obtain rfl : y = 0 := h y List.mem_cons_self
    rw [List.length_cons, List.replicate_succ, ← ih fun z hz ↦ h z (.tail _ hz)]
private lemma rep0_only_zero {m : ℕ} : ∀ y ∈ List.replicate m (0 : Fin 3), y = 0 := fun _ hy ↦
  (List.mem_replicate.1 hy).2
private lemma isAnteRightBoundaryEEE_only_zero {k₀ : ℕ} {b : Word3}
    (hb : IsAnteRightBoundaryEEE k₀ b) : ∀ y ∈ b, y = 0 := by
  obtain ⟨_, _, rfl⟩ := hb; exact rep0_only_zero
private def gPre (k : ℕ) (c : Fin 3) : Word3 := match c with
  | 0 => [] | 1 => List.replicate k 0 | 2 => List.replicate (k + 1) 0
private def gLast (c : Fin 3) : Fin 3 := match c with | 0 => 1 | 1 => 2 | 2 => 2
private lemma g_eq_pre_last (k : ℕ) (c : Fin 3) : gaussSubstEEE k c = gPre k c ++ [gLast c] := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rfl
private lemma gPre_only_zero (k : ℕ) (c : Fin 3) : ∀ y ∈ gPre k c, y = 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [gPre]
private lemma gLast_ne_zero (c : Fin 3) : gLast c ≠ 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> decide
private lemma g_cnt0 (k : ℕ) (c : Fin 3) : (gaussSubstEEE k c).count 0 =
    match c with | 0 => 0 | 1 => k | 2 => k + 1 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp
private lemma g_cnt1 (k : ℕ) (c : Fin 3) : (gaussSubstEEE k c).count 1 =
    if c = 0 then 1 else 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [List.count_replicate]
private lemma g_inj {k : ℕ} {c₁ c₂ : Fin 3} (h : gaussSubstEEE k c₁ = gaussSubstEEE k c₂) :
    c₁ = c₂ := by
  have hc0 := congrArg (List.count (0 : Fin 3)) h
  have hc1 := congrArg (List.count (1 : Fin 3)) h
  rcases fin3_cases c₁ with rfl | rfl | rfl <;>
    rcases fin3_cases c₂ with rfl | rfl | rfl <;> try rfl
  all_goals rw [g_cnt0, g_cnt0] at hc0; rw [g_cnt1, g_cnt1] at hc1; dsimp at hc0 hc1; omega

private lemma split_at_nz {a₁ a₂ r₁ r₂ : Word3} {x₁ x₂ : Fin 3} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (ha₁ : ∀ y ∈ a₁, y = 0) (ha₂ : ∀ y ∈ a₂, y = 0)
    (heq : a₁ ++ x₁ :: r₁ = a₂ ++ x₂ :: r₂) : a₁ = a₂ ∧ x₁ = x₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | nil => cases a₂ with
    | nil => simpa using heq
    | cons y _ => exact absurd (ha₂ y List.mem_cons_self) (by
        rw [List.nil_append, List.cons_append, List.cons.injEq] at heq; rw [← heq.1]; exact hx₁)
  | cons y _ ih => cases a₂ with
    | nil => exact absurd (ha₁ y List.mem_cons_self) (by
        rw [List.nil_append, List.cons_append, List.cons.injEq] at heq; rw [heq.1]; exact hx₂)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, ht⟩
      obtain ⟨ha, hx, hr⟩ :=
        ih (fun z hz ↦ ha₁ z (.tail _ hz)) (fun z hz ↦ ha₂ z (.tail _ hz)) ht
      exact ⟨congrArg (y :: ·) ha, hx, hr⟩

private lemma sw_g_eq_nil {k : ℕ} {v : Word3} (h : substWord (gaussSubstEEE k) v = []) :
    v = [] := by
  cases v with | nil => rfl | cons c _ =>
    simp only [substWord_cons, List.append_eq_nil_iff] at h
    exact absurd h.1 (gaussSubstEEE_nonErasing k c)

private lemma sw_g_app_cancel {k : ℕ} {v₁ v₂ r₁ r₂ : Word3}
    (h : substWord (gaussSubstEEE k) v₁ ++ r₁ = substWord (gaussSubstEEE k) v₂ ++ r₂) :
    (∃ t, v₂ = v₁ ++ t ∧ r₁ = substWord (gaussSubstEEE k) t ++ r₂) ∨
      (∃ t, v₁ = v₂ ++ t ∧ r₂ = substWord (gaussSubstEEE k) t ++ r₁) := by
  induction v₁ generalizing v₂ with
  | nil => exact Or.inl ⟨v₂, rfl, by simpa using h⟩
  | cons c₁ _ ih => cases v₂ with
    | nil => exact Or.inr ⟨c₁ :: _, rfl, by simpa using h.symm⟩
    | cons c₂ _ =>
      simp only [substWord_cons, List.append_assoc] at h
      rw [g_eq_pre_last k c₁, g_eq_pre_last k c₂] at h
      simp only [List.append_assoc, List.singleton_append] at h
      obtain ⟨hpre, hlast, hr⟩ := split_at_nz (gLast_ne_zero c₁) (gLast_ne_zero c₂)
        (gPre_only_zero k c₁) (gPre_only_zero k c₂) h
      obtain rfl : c₁ = c₂ := g_inj (by rw [g_eq_pre_last, g_eq_pre_last, hpre, hlast])
      exact (ih hr).elim (fun ⟨t, h1, h2⟩ ↦ Or.inl ⟨t, congrArg (_ :: ·) h1, h2⟩)
        (fun ⟨t, h1, h2⟩ ↦ Or.inr ⟨t, congrArg (_ :: ·) h1, h2⟩)

private lemma sw_g_app_eq_of_only_zero {k : ℕ} {v₁ v₂ b₁ b₂ : Word3}
    (hb₁ : ∀ y ∈ b₁, y = 0) (hb₂ : ∀ y ∈ b₂, y = 0)
    (heq : substWord (gaussSubstEEE k) v₁ ++ b₁ = substWord (gaussSubstEEE k) v₂ ++ b₂) :
    v₁ = v₂ ∧ b₁ = b₂ := by
  have no_nz : ∀ t u b : Word3, (∀ y ∈ u, y = 0) →
      u = substWord (gaussSubstEEE k) t ++ b → t = [] := fun t u b hu h ↦ by
    cases t with | nil => rfl | cons e _ =>
      exfalso; apply gLast_ne_zero e; apply hu; rw [h, substWord_cons, g_eq_pre_last]; simp
  rcases sw_g_app_cancel heq with ⟨t, rfl, hr⟩ | ⟨t, rfl, hr⟩
  · obtain rfl := no_nz t b₁ b₂ hb₁ hr; exact ⟨by simp, by simpa using hr⟩
  · obtain rfl := no_nz t b₂ b₁ hb₂ hr; exact ⟨by simp, by simpa using hr.symm⟩

/-- `substWord (gaussSubstEEE k)` is injective on finite words. -/
theorem substWord_gaussSubstEEE_injective (k : ℕ) :
    Function.Injective (substWord (gaussSubstEEE k)) := fun _ _ heq ↦
  (sw_g_app_eq_of_only_zero (b₁ := []) (b₂ := []) (by simp) (by simp) (by simpa using heq)).1

private lemma pref_nz_sw {k : ℕ} {p u : Word3} {x : Fin 3} (hx : x ≠ 0)
    (hp : p ++ [x] <+: substWord (gaussSubstEEE k) u) :
    ∃ u₁ u₂ : Word3, ∃ c : Fin 3, u = u₁ ++ [c] ++ u₂ ∧
      p ++ [x] = substWord (gaussSubstEEE k) u₁ ++ gaussSubstEEE k c := by
  induction u generalizing p with
  | nil => simp only [substWord_nil, List.prefix_nil, List.append_eq_nil_iff] at hp
           exact absurd hp.2 (List.cons_ne_nil x [])
  | cons c u ih =>
    rw [substWord_cons, g_eq_pre_last] at hp; obtain ⟨t, ht⟩ := hp
    by_cases hlt : p.length < (gPre k c).length
    · have h2 : p ++ [x] <+: gPre k c :=
        pref_app_le ⟨t, by simpa only [List.append_assoc] using ht⟩ (by simp; omega)
      exact absurd (gPre_only_zero k c x (h2.subset (by simp))) hx
    · obtain ⟨s, rfl⟩ := pref_app_le ⟨[gLast c] ++ substWord (gaussSubstEEE k) u,
        by simpa only [List.append_assoc] using ht.symm⟩ (by omega)
      have ht' : s ++ [x] ++ t = [gLast c] ++ substWord (gaussSubstEEE k) u :=
        List.append_cancel_left (by simpa only [List.append_assoc] using ht)
      cases s with
      | nil =>
        rw [List.nil_append, List.singleton_append, List.singleton_append, List.cons.injEq] at ht'
        exact ⟨[], u, c, rfl, by simp [g_eq_pre_last, ht'.1]⟩
      | cons _ _ =>
        rw [List.cons_append, List.cons_append, List.singleton_append, List.cons.injEq] at ht'
        obtain ⟨u₁, u₂, d, hu, hpref⟩ := ih ⟨t, ht'.2⟩
        exact ⟨c :: u₁, u₂, d, by rw [hu]; simp, by
          simp only [substWord_cons, g_eq_pre_last, List.append_assoc, List.cons_append,
            List.nil_append, ht'.1, hpref]⟩

private lemma suf_of_app_sw_nz {k : ℕ} {z p u₁ : Word3} {x c : Fin 3} (hz : ∀ y ∈ z, y = 0)
    (hp : p ++ (z ++ [x]) = substWord (gaussSubstEEE k) u₁ ++ gaussSubstEEE k c) :
    (z ++ [x]) <:+ gaussSubstEEE k c := by
  by_cases hle : (z ++ [x]).length ≤ (gaussSubstEEE k c).length
  · exact suf_app_le ⟨p, hp⟩ hle
  · exfalso; obtain ⟨s, hs⟩ := suf_app_le ⟨substWord (gaussSubstEEE k) u₁, hp.symm⟩ (by omega)
    have hsne : s ≠ [] := fun h ↦ by subst h; rw [List.nil_append] at hs; rw [hs] at hle; omega
    have hp_s : p ++ s = substWord (gaussSubstEEE k) u₁ :=
      List.append_cancel_right (by rw [List.append_assoc, hs, hp])
    have hu₁_ne : u₁ ≠ [] := fun h ↦ by
      subst h; simp only [substWord_nil, List.append_eq_nil_iff] at hp_s; exact hsne hp_s.2
    obtain ⟨u₀, e, rfl⟩ := exists_snoc hu₁_ne; obtain ⟨_, _, rfl⟩ := exists_snoc hsne
    rw [substWord_append, substWord_singleton, g_eq_pre_last, ← List.append_assoc,
      ← List.append_assoc] at hp_s; obtain ⟨_, rfl⟩ := append_sgl_inj hp_s
    rw [g_eq_pre_last, ← List.append_assoc] at hs
    exact gLast_ne_zero e (hz _ ((append_sgl_inj hs).1 ▸ by simp))

private lemma split_first_nz {w : Word3} (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) :
    ∃ z r : Word3, ∃ x : Fin 3, (∀ y ∈ z, y = 0) ∧ x ≠ 0 ∧ w = z ++ [x] ++ r := by
  induction w with
  | nil => simp at hnz
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; obtain ⟨z, r, x, hz, hx, rfl⟩ := ih (by simpa using hnz)
      exact ⟨0 :: z, r, x, fun y hy ↦ (List.mem_cons.1 hy).elim id (hz y), hx, rfl⟩
    · exact ⟨[], t, a, by simp, ha, rfl⟩

private lemma pref_sw_decomp {k : ℕ} {r q u' : Word3}
    (hrq : r ++ q = substWord (gaussSubstEEE k) u') :
    ∃ v b : Word3, v <+: u' ∧ IsAnteRightBoundaryEEE k b ∧
      r = substWord (gaussSubstEEE k) v ++ b := by
  induction u' generalizing r with
  | nil => simp only [substWord_nil, List.append_eq_nil_iff] at hrq
           exact ⟨[], [], List.nil_prefix, isAnteRightBoundaryEEE_nil k, by simp [hrq.1]⟩
  | cons d u'' ih =>
    rw [substWord_cons] at hrq; by_cases hlt : r.length < (gaussSubstEEE k d).length
    · have hr_pre : r <+: gPre k d := by
        rw [g_eq_pre_last] at hrq hlt
        exact pref_app_le ⟨q, by simpa only [List.append_assoc] using hrq⟩
          (by simp at hlt ⊢; omega)
      have hlen : r.length ≤ k + 1 := by
        have := hr_pre.length_le
        rcases fin3_cases d with rfl | rfl | rfl <;>
          simp only [gPre, List.length_nil, List.length_replicate] at this <;> omega
      exact ⟨[], r, List.nil_prefix, ⟨r.length, hlen, only_zero_eq_rep
        fun y hy ↦ gPre_only_zero k d y (hr_pre.subset hy)⟩, rfl⟩
    · obtain ⟨r', rfl⟩ := pref_app_le ⟨substWord (gaussSubstEEE k) u'', hrq.symm⟩ (by omega)
      rw [List.append_assoc] at hrq
      obtain ⟨v, b, hv, hb, hr'⟩ := ih (List.append_cancel_left hrq)
      exact ⟨d :: v, b, List.cons_prefix_cons.2 ⟨rfl, hv⟩, hb,
        by rw [substWord_cons, hr', List.append_assoc]⟩

private lemma right_b_sw {k : ℕ} {b q u₂ : Word3} {y : Fin 3} (hb : ∀ z ∈ b, z = 0)
    (hbq : b ++ [y] ++ q = substWord (gaussSubstEEE k) u₂) :
    ∃ d u₂', u₂ = d :: u₂' ∧ b ++ [y] <+: gaussSubstEEE k d := by
  cases u₂ with
  | nil => simp only [substWord_nil] at hbq; have := congrArg List.length hbq; simp at this
  | cons d u₂' =>
    rw [substWord_cons] at hbq
    have hlen : (b ++ [y]).length ≤ (gaussSubstEEE k d).length := by
      by_contra! hlt; simp only [List.length_append, List.length_cons, List.length_nil] at hlt
      have hpre : gaussSubstEEE k d <+: b := pref_app_le ⟨substWord (gaussSubstEEE k) u₂',
        by simpa only [List.append_assoc] using hbq.symm⟩ (by omega)
      exact gLast_ne_zero d (hb _ (hpre.subset (by rw [g_eq_pre_last]; simp)))
    exact ⟨d, u₂', rfl, pref_app_le ⟨q, hbq⟩ hlen⟩

private lemma infix_nz_sw_decomp {k : ℕ} {z v b u p q : Word3} {x : Fin 3}
    (hz : ∀ y ∈ z, y = 0) (hx : x ≠ 0)
    (hpq : p ++ ((z ++ [x]) ++ substWord (gaussSubstEEE k) v ++ b) ++ q =
      substWord (gaussSubstEEE k) u) :
    ∃ u₁ u₂ : Word3, ∃ c : Fin 3, u = u₁ ++ [c] ++ v ++ u₂ ∧
      p ++ (z ++ [x]) = substWord (gaussSubstEEE k) u₁ ++ gaussSubstEEE k c ∧
      (z ++ [x]) <:+ gaussSubstEEE k c ∧ b ++ q = substWord (gaussSubstEEE k) u₂ := by
  obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_nz_sw hx (p := p ++ z)
    ⟨substWord (gaussSubstEEE k) v ++ b ++ q, by simpa only [List.append_assoc] using hpq⟩
  have hp_eq : p ++ (z ++ [x]) = substWord (gaussSubstEEE k) u₁ ++ gaussSubstEEE k c := by
    simpa only [List.append_assoc] using hpa
  have hrest : substWord (gaussSubstEEE k) v ++ (b ++ q) =
      substWord (gaussSubstEEE k) u' ++ [] := by
    have h1 := hpq; rw [substWord_append, substWord_append, substWord_singleton] at h1
    have h2 : (p ++ (z ++ [x])) ++ (substWord (gaussSubstEEE k) v ++ (b ++ q)) =
        (substWord (gaussSubstEEE k) u₁ ++ gaussSubstEEE k c) ++
          substWord (gaussSubstEEE k) u' := by simpa only [List.append_assoc] using h1
    rw [hp_eq] at h2; simpa using List.append_cancel_left h2
  obtain ⟨u₂, hu', hbq⟩ : ∃ u₂, u' = v ++ u₂ ∧ b ++ q = substWord (gaussSubstEEE k) u₂ := by
    rcases sw_g_app_cancel hrest with ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩
    · exact ⟨t, ht, by simpa using hr⟩
    · have hnil := List.append_eq_nil_iff.1 hr.symm; obtain rfl := sw_g_eq_nil hnil.1
      exact ⟨[], by simp [ht], by simpa using hnil.2⟩
  exact ⟨u₁, u₂, c, by rw [hu']; simp [List.append_assoc], hp_eq, suf_of_app_sw_nz hz hp_eq, hbq⟩

private lemma infix_sw_decomp_nil {k : ℕ} {v₀ : Fin 3} (hv₀ : v₀ = 0 ∨ v₀ = 2)
    {v' b u p q : Word3}
    (hpq : p ++ (substWord (gaussSubstEEE k) (v₀ :: v') ++ b) ++ q =
      substWord (gaussSubstEEE k) u) :
    ∃ u₁ u₂ : Word3, u = u₁ ++ (v₀ :: v') ++ u₂ ∧
      p = substWord (gaussSubstEEE k) u₁ ∧ b ++ q = substWord (gaussSubstEEE k) u₂ := by
  rw [substWord_cons, g_eq_pre_last] at hpq
  obtain ⟨u₁, u₂, c, hu, hp_eq, hsuf, hbq⟩ := infix_nz_sw_decomp (gPre_only_zero k v₀)
    (gLast_ne_zero v₀) (by simpa only [List.append_assoc] using hpq)
  rw [← g_eq_pre_last] at hp_eq hsuf
  obtain rfl : c = v₀ := by
    rcases hv₀ with rfl | rfl <;> rcases fin3_cases c with rfl | rfl | rfl <;> try rfl
    · have := hsuf.subset (by simp : (1 : Fin 3) ∈ gaussSubstEEE k 0); simp at this
    · have := hsuf.subset (by simp : (1 : Fin 3) ∈ gaussSubstEEE k 0); simp at this
    · have := hsuf.length_le; simp at this
    · have := hsuf.length_le
      simp only [gaussSubstEEE_two, gaussSubstEEE_one, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at this; omega
  exact ⟨u₁, u₂, by simpa [List.append_assoc] using hu, List.append_cancel_right hp_eq, hbq⟩

/-! ### 2. Unique Antecedent Decomposition (`prop:eee-ante`) -/

private lemma v_ne_nil_of_nil_a {k₀ : ℕ} {v b : Word3} (hb : ∀ y ∈ b, y = 0)
    (hnz : (1 : Fin 3) ∈ substWord (gaussSubstEEE k₀) v ++ b ∨
      (2 : Fin 3) ∈ substWord (gaussSubstEEE k₀) v ++ b) : v ≠ [] := by
  rintro rfl; simp only [substWord_nil, List.nil_append] at hnz
  rcases hnz with h | h <;> exact absurd (hb _ h) (by decide)

private lemma v_head_ne_one_of_can {k₀ : ℕ} {v₀ : Fin 3} {v' b : Word3}
    (hcan : IsCanonicalPrefixEEE k₀ [] (substWord (gaussSubstEEE k₀) (v₀ :: v') ++ b)) :
    v₀ ≠ 1 := by
  rintro rfl
  have hpre : List.replicate k₀ 0 ++ [2] <+: substWord (gaussSubstEEE k₀) (1 :: v') ++ b := by
    rw [substWord_cons, gaussSubstEEE_one, List.append_assoc]; exact List.prefix_append _ _
  exact absurd (hcan hpre) (by simp)

private lemma ante_triple_eq {k₀ : ℕ} {a₁ a₂ v₁ v₂ b₁ b₂ w : Word3}
    (ha₁ : IsAnteLeftBoundaryEEE k₀ a₁) (ha₂ : IsAnteLeftBoundaryEEE k₀ a₂)
    (hb₁ : IsAnteRightBoundaryEEE k₀ b₁) (hb₂ : IsAnteRightBoundaryEEE k₀ b₂)
    (hcan₁ : IsCanonicalPrefixEEE k₀ a₁ w) (hcan₂ : IsCanonicalPrefixEEE k₀ a₂ w)
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w)
    (hw₁ : w = a₁ ++ substWord (gaussSubstEEE k₀) v₁ ++ b₁)
    (hw₂ : w = a₂ ++ substWord (gaussSubstEEE k₀) v₂ ++ b₂) :
    v₁ = v₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have classify : ∀ {a v b : Word3}, IsAnteLeftBoundaryEEE k₀ a → IsAnteRightBoundaryEEE k₀ b →
      IsCanonicalPrefixEEE k₀ a w → w = a ++ substWord (gaussSubstEEE k₀) v ++ b →
      ∃ z r : Word3, ∃ x : Fin 3, (∀ y ∈ z, y = 0) ∧ x ≠ 0 ∧ w = z ++ [x] ++ r ∧
        ((x = 2 ∧ z.length ≤ k₀ ∧ a = z ++ [x] ∧ r = substWord (gaussSubstEEE k₀) v ++ b) ∨
         (a = [] ∧ x = 1 ∧ z = [] ∧
           ∃ v', v = 0 :: v' ∧ r = substWord (gaussSubstEEE k₀) v' ++ b) ∨
         (a = [] ∧ x = 2 ∧ z.length = k₀ + 1 ∧
           ∃ v', v = 2 :: v' ∧ r = substWord (gaussSubstEEE k₀) v' ++ b)) := by
    intro a v b ha hb hcan hw; rcases ha with rfl | ⟨p, hp, rfl⟩
    · rw [List.nil_append] at hw
      obtain ⟨c, v', rfl⟩ := List.exists_cons_of_ne_nil
        (v_ne_nil_of_nil_a (isAnteRightBoundaryEEE_only_zero hb) (hw ▸ hnz))
      have hc1 := v_head_ne_one_of_can (hw ▸ hcan)
      rcases fin3_cases c with rfl | rfl | rfl
      · exact ⟨[], substWord (gaussSubstEEE k₀) v' ++ b, 1, by simp, by decide,
          by rw [hw, substWord_cons, gaussSubstEEE_zero]; rfl,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, v', rfl, rfl⟩)⟩
      · exact absurd rfl hc1
      · exact ⟨List.replicate (k₀ + 1) 0, substWord (gaussSubstEEE k₀) v' ++ b, 2,
          rep0_only_zero, by decide,
          by rw [hw, substWord_cons, gaussSubstEEE_two, List.append_assoc, List.append_assoc],
          Or.inr (Or.inr ⟨rfl, rfl, List.length_replicate, v', rfl, rfl⟩)⟩
    · exact ⟨List.replicate p 0, substWord (gaussSubstEEE k₀) v ++ b, 2, rep0_only_zero,
        by decide, by rw [hw, List.append_assoc], Or.inl ⟨rfl, by simp [hp], rfl, rfl⟩⟩
  obtain ⟨z₁, r₁, x₁, hz₁, hx₁, hweq₁, hc₁⟩ := classify ha₁ hb₁ hcan₁ hw₁
  obtain ⟨z₂, r₂, x₂, hz₂, hx₂, hweq₂, hc₂⟩ := classify ha₂ hb₂ hcan₂ hw₂
  obtain ⟨rfl, hxeq, hr⟩ := split_at_nz hx₁ hx₂ hz₁ hz₂ (by
    simpa only [List.append_assoc, List.singleton_append] using hweq₁.symm.trans hweq₂)
  have hzero₁ := isAnteRightBoundaryEEE_only_zero hb₁
  have hzero₂ := isAnteRightBoundaryEEE_only_zero hb₂
  rcases hc₁ with ⟨hx, _, rfl, hr₁⟩ | ⟨rfl, hx, _, v₁', rfl, hr₁⟩ | ⟨rfl, hx, _, v₁', rfl, hr₁⟩
  · rcases hc₂ with ⟨_, _, rfl, hr₂⟩ | ⟨_, hx', _, _⟩ | ⟨_, _, _, _⟩
    · obtain ⟨rfl, rfl⟩ := sw_g_app_eq_of_only_zero hzero₁ hzero₂ (hr₁.symm.trans (hr.trans hr₂))
      exact ⟨rfl, by rw [hxeq], rfl⟩
    · exact absurd (hx.symm.trans (hxeq.trans hx')) (by decide)
    · omega
  · rcases hc₂ with ⟨hx', _, _, _⟩ | ⟨rfl, _, _, v₂', rfl, hr₂⟩ | ⟨_, hx', _, _⟩
    · exact absurd (hx.symm.trans (hxeq.trans hx')) (by decide)
    · obtain ⟨rfl, rfl⟩ := sw_g_app_eq_of_only_zero hzero₁ hzero₂ (hr₁.symm.trans (hr.trans hr₂))
      exact ⟨rfl, rfl, rfl⟩
    · exact absurd (hx.symm.trans (hxeq.trans hx')) (by decide)
  · rcases hc₂ with ⟨_, _, _, _⟩ | ⟨_, hx', _, _⟩ | ⟨rfl, _, _, v₂', rfl, hr₂⟩
    · omega
    · exact absurd (hx.symm.trans (hxeq.trans hx')) (by decide)
    · obtain ⟨rfl, rfl⟩ := sw_g_app_eq_of_only_zero hzero₁ hzero₂ (hr₁.symm.trans (hr.trans hr₂))
      exact ⟨rfl, rfl, rfl⟩

private lemma rep02_not_prefix_rep02_app {k m : ℕ} (r : Word3) (hne : m ≠ k) :
    ¬ (List.replicate k (0 : Fin 3) ++ [2]) <+: List.replicate m 0 ++ [2] ++ r := by
  intro ⟨s, hs⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [show k = m + 1 + (k - m - 1) by omega, List.replicate_add, List.replicate_add,
      List.replicate_one] at hs
    simp only [List.append_assoc] at hs
    have hc := List.append_cancel_left hs
    simp only [List.cons_append, List.cons.injEq] at hc; exact absurd hc.1 (by decide)
  · rw [show m = k + 1 + (m - k - 1) by omega, List.replicate_add, List.replicate_add,
      List.replicate_one] at hs
    simp only [List.append_assoc] at hs
    have hc := List.append_cancel_left hs
    simp only [List.cons_append, List.cons.injEq] at hc; exact absurd hc.1 (by decide)

/-- Unique canonical antecedent decomposition (`\ref{prop:eee-ante}`). -/
theorem existsUnique_ante_gaussLang (seq : ℕ → ℕ) {w : Word3} (hw : w ∈ gaussLang seq)
    (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) :
    ∃! p : Word3 × Word3 × Word3, p.1 ∈ gaussLangSeq seq 1 ∧
      IsAnteLeftBoundaryEEE (seq 0) p.2.1 ∧ IsAnteRightBoundaryEEE (seq 0) p.2.2 ∧
      IsCanonicalPrefixEEE (seq 0) p.2.1 w ∧
      w = p.2.1 ++ substWord (gaussSubstEEE (seq 0)) p.1 ++ p.2.2 := by
  rw [gaussLang_def, mem_gaussLangSeq_iff_factor_subst] at hw
  obtain ⟨u, hu, p, q, hpq⟩ := hw; obtain ⟨z, r, x, hz, hx, hw_eq⟩ := split_first_nz hnz
  obtain ⟨m, rfl⟩ : ∃ m, z = List.replicate m 0 := ⟨z.length, only_zero_eq_rep hz⟩
  obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_nz_sw hx (p := p ++ List.replicate m 0)
    ⟨r ++ q, by rw [← hpq, hw_eq]; simp only [List.append_assoc]⟩
  have hp_eq : p ++ (List.replicate m 0 ++ [x]) =
      substWord (gaussSubstEEE (seq 0)) u₁ ++ gaussSubstEEE (seq 0) c := by
    simpa only [List.append_assoc] using hpa
  have hrq : r ++ q = substWord (gaussSubstEEE (seq 0)) u' := by
    have h1 := hpq; rw [substWord_append, substWord_append, substWord_singleton] at h1
    have h2 : (p ++ (List.replicate m 0 ++ [x])) ++ (r ++ q) =
        (substWord (gaussSubstEEE (seq 0)) u₁ ++ gaussSubstEEE (seq 0) c) ++
          substWord (gaussSubstEEE (seq 0)) u' := by
      rw [← h1, hw_eq]; simp only [List.append_assoc]
    rw [hp_eq] at h2; exact List.append_cancel_left h2
  have hsuf := suf_of_app_sw_nz rep0_only_zero hp_eq
  obtain ⟨v', b, ⟨t, ht⟩, hb, hr_eq⟩ := pref_sw_decomp hrq
  have hex : ∃ p₀ : Word3 × Word3 × Word3, p₀.1 ∈ gaussLangSeq seq 1 ∧
      IsAnteLeftBoundaryEEE (seq 0) p₀.2.1 ∧ IsAnteRightBoundaryEEE (seq 0) p₀.2.2 ∧
      IsCanonicalPrefixEEE (seq 0) p₀.2.1 w ∧
      w = p₀.2.1 ++ substWord (gaussSubstEEE (seq 0)) p₀.1 ++ p₀.2.2 := by
    rcases fin3_cases c with rfl | rfl | rfl
    · rw [gaussSubstEEE_zero] at hsuf
      have hzx : List.replicate m 0 ++ [x] = [1] :=
        hsuf.eq_of_length (by have := hsuf.length_le; simp at this ⊢; omega)
      have hm0 : m = 0 := by have := congrArg List.length hzx; simpa using this
      subst hm0
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, and_true] at hzx
      subst hzx
      refine ⟨(0 :: v', [], b), (gaussLangSeq seq 1).factor_closed (u := u₁) (w := t)
          (by simpa [ht, List.append_assoc] using hu),
        isAnteLeftBoundaryEEE_nil _, hb, fun hpre ↦ ?_,
        by rw [hw_eq, hr_eq, substWord_cons, gaussSubstEEE_zero]; simp⟩
      exfalso; rw [hw_eq] at hpre; cases h0 : seq 0 with
      | zero => obtain ⟨_, hs⟩ := hpre; simp [h0] at hs
      | succ k => obtain ⟨_, hs⟩ := hpre; simp [h0, List.replicate_succ] at hs
    · rw [gaussSubstEEE_one] at hsuf; obtain ⟨s, hs⟩ := hsuf; rw [← List.append_assoc] at hs
      obtain ⟨hsz, rfl⟩ := append_sgl_inj hs
      have hlen : m ≤ seq 0 := by have := congrArg List.length hsz; simp at this; omega
      refine ⟨(v', List.replicate m 0 ++ [2], b), (gaussLangSeq seq 1).factor_closed
          (u := u₁ ++ [1]) (w := t) (by simpa [ht, List.append_assoc] using hu),
        Or.inr ⟨m, hlen, rfl⟩, hb, fun hpre ↦ ?_, by rw [hw_eq, hr_eq]; simp [List.append_assoc]⟩
      rcases lt_or_eq_of_le hlen with hlt | rfl
      · exact absurd (by simpa only [hw_eq] using hpre) (rep02_not_prefix_rep02_app r hlt.ne)
      · rfl
    · rw [gaussSubstEEE_two] at hsuf; obtain ⟨s, hs⟩ := hsuf; rw [← List.append_assoc] at hs
      obtain ⟨hsz, rfl⟩ := append_sgl_inj hs
      have hlen : m ≤ seq 0 + 1 := by have := congrArg List.length hsz; simp at this; omega
      rcases lt_or_eq_of_le hlen with hlt | rfl
      · refine ⟨(v', List.replicate m 0 ++ [2], b), (gaussLangSeq seq 1).factor_closed
            (u := u₁ ++ [2]) (w := t) (by simpa [ht, List.append_assoc] using hu),
          Or.inr ⟨m, by omega, rfl⟩, hb, fun hpre ↦ ?_,
          by rw [hw_eq, hr_eq]; simp [List.append_assoc]⟩
        rcases (by omega : m < seq 0 ∨ m = seq 0) with hlt' | rfl
        · exact absurd (by simpa only [hw_eq] using hpre) (rep02_not_prefix_rep02_app r hlt'.ne)
        · rfl
      · refine ⟨(2 :: v', [], b), (gaussLangSeq seq 1).factor_closed (u := u₁) (w := t)
            (by simpa [ht, List.append_assoc] using hu),
          isAnteLeftBoundaryEEE_nil _, hb, fun hpre ↦ ?_,
          by rw [hw_eq, hr_eq, substWord_cons, gaussSubstEEE_two]; simp [List.append_assoc]⟩
        exact absurd (by simpa only [hw_eq] using hpre) (rep02_not_prefix_rep02_app r (by omega))
  obtain ⟨⟨v, a, b⟩, hv, ha, hb, hcan, hw_eq'⟩ := hex
  refine ⟨(v, a, b), ⟨hv, ha, hb, hcan, hw_eq'⟩, ?_⟩
  rintro ⟨v', a', b'⟩ ⟨_, ha', hb', hcan', hw'⟩
  obtain ⟨rfl, rfl, rfl⟩ := ante_triple_eq ha' ha hb' hb hcan' hcan hnz hw' hw_eq'; rfl

private lemma isProperPrefix_rep0_g {k q : ℕ} (hq1 : 1 ≤ q) (_hq2 : q ≤ k + 1) (d : Fin 3) :
    IsProperPrefix (List.replicate q 0) (gaussSubstEEE k d) ↔ (d = 1 ∧ q ≤ k) ∨ d = 2 := by
  rcases fin3_cases d with rfl | rfl | rfl <;> rw [isProperPrefix_iff_length_lt]
  · simp only [gaussSubstEEE_zero, List.length_replicate, List.length_cons, List.length_nil]
    exact ⟨fun ⟨_, h⟩ ↦ by omega, by rintro (⟨h, _⟩ | h) <;> exact absurd h (by decide)⟩
  · simp only [gaussSubstEEE_one, List.length_replicate, List.length_append, List.length_cons,
      List.length_nil]
    refine ⟨fun ⟨_, hlt⟩ ↦ Or.inl ⟨trivial, by omega⟩, ?_⟩
    rintro (⟨_, hle⟩ | h); swap; · exact absurd h (by decide)
    exact ⟨⟨List.replicate (k - q) 0 ++ [2], by
      rw [← List.append_assoc, ← List.replicate_add, show q + (k - q) = k by omega]⟩, by omega⟩
  · simp only [gaussSubstEEE_two, List.length_replicate, List.length_append, List.length_cons,
      List.length_nil]
    exact ⟨fun _ ↦ Or.inr trivial, fun _ ↦ ⟨⟨List.replicate (k + 1 - q) 0 ++ [2], by
      rw [← List.append_assoc, ← List.replicate_add, show q + (k + 1 - q) = k + 1 by omega]⟩,
      by omega⟩⟩

private lemma suf_rep02_g {k p : ℕ} (hp : p ≤ k) (c : Fin 3) :
    (List.replicate p 0 ++ [2]) <:+ gaussSubstEEE k c ↔ c = 1 ∨ c = 2 := by
  rcases fin3_cases c with rfl | rfl | rfl
  · exact ⟨fun h ↦ absurd (h.subset (by simp : (2 : Fin 3) ∈ List.replicate p 0 ++ [2]))
      (by simp), by rintro (e | e) <;> exact absurd e (by decide)⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨List.replicate (k - p) 0, by
      rw [gaussSubstEEE_one, ← List.append_assoc, ← List.replicate_add,
        show k - p + p = k by omega]⟩⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨List.replicate (k + 1 - p) 0, by
      rw [gaussSubstEEE_two, ← List.append_assoc, ← List.replicate_add,
        show k + 1 - p + p = k + 1 by omega]⟩⟩

/-- Unified antecedent membership characterization (`\ref{prop:eee-ante}`). -/
theorem mem_gaussLang_ante_iff (seq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∈ gaussLang seq ↔
      ∃ l r : Word3,
        (if a = [] then l = [] else ∃ c : Fin 3, a <:+ gaussSubstEEE (seq 0) c ∧ l = [c]) ∧
        (if b = [] then r = [] else ∃ d : Fin 3,
          IsProperPrefix b (gaussSubstEEE (seq 0) d) ∧ r = [d]) ∧
        l ++ v ++ r ∈ gaussLangSeq seq 1 := by
  constructor
  · intro hw; rw [gaussLang_def, mem_gaussLangSeq_iff_factor_subst] at hw
    obtain ⟨u, hu, p, q, hpq⟩ := hw
    have hb_pp : ∀ {d u₂'}, b ≠ [] → b ++ q = substWord (gaussSubstEEE (seq 0)) (d :: u₂') →
        IsProperPrefix b (gaussSubstEEE (seq 0) d) := fun {d u₂'} _ hbq ↦ by
      rw [substWord_cons] at hbq
      have hlen : b.length < (gaussSubstEEE (seq 0) d).length := by
        by_contra! hle
        exact gLast_ne_zero d (isAnteRightBoundaryEEE_only_zero hb _
          ((pref_app_le ⟨substWord (gaussSubstEEE (seq 0)) u₂', hbq.symm⟩ hle).subset
            (by rw [g_eq_pre_last]; simp)))
      rw [isProperPrefix_iff_length_lt]
      exact ⟨pref_app_le ⟨q, hbq⟩ hlen.le, hlen⟩
    have finish_b : ∀ {l u₁ u₂ : Word3},
        (if a = [] then l = [] else ∃ c : Fin 3, a <:+ gaussSubstEEE (seq 0) c ∧ l = [c]) →
        u₁ ++ l ++ v ++ u₂ ∈ gaussLangSeq seq 1 →
        b ++ q = substWord (gaussSubstEEE (seq 0)) u₂ →
        ∃ l' r' : Word3,
          (if a = [] then l' = [] else ∃ c : Fin 3, a <:+ gaussSubstEEE (seq 0) c ∧ l' = [c]) ∧
          (if b = [] then r' = [] else ∃ d : Fin 3,
            IsProperPrefix b (gaussSubstEEE (seq 0) d) ∧ r' = [d]) ∧
          l' ++ v ++ r' ∈ gaussLangSeq seq 1 := by
      intro l u₁ u₂ hl hu_mem hbq; by_cases hbn : b = []
      · subst hbn; refine ⟨l, [], hl, by simp, ?_⟩
        simpa [List.append_assoc] using (gaussLangSeq seq 1).factor_closed (u := u₁) (w := u₂)
          (by simpa [List.append_assoc] using hu_mem)
      · cases u₂ with
        | nil => simp only [substWord_nil, List.append_eq_nil_iff] at hbq; exact absurd hbq.1 hbn
        | cons d u₂' =>
          refine ⟨l, [d], hl, by simp only [hbn, ↓reduceIte]; exact ⟨d, hb_pp hbn hbq, rfl⟩, ?_⟩
          simpa [List.append_assoc] using (gaussLangSeq seq 1).factor_closed (u := u₁) (w := u₂')
            (by simpa [List.append_assoc] using hu_mem)
    rcases ha with rfl | ⟨p₀, _, rfl⟩
    · simp only [List.nil_append] at hpq hcan ⊢; cases v with
      | nil =>
        refine ⟨[], if b = [] then [] else [2], by simp, ?_, ?_⟩
        · by_cases hbn : b = []
          · simp [hbn]
          · obtain ⟨q₀, hq₀, rfl⟩ := hb; have hq1 : 1 ≤ q₀ := by rcases q₀ with _ | _ <;> simp_all
            simp only [hbn, ↓reduceIte]
            exact ⟨2, (isProperPrefix_rep0_g hq1 hq₀ 2).2 (Or.inr rfl), rfl⟩
        · by_cases hbn : b = []
          · simp [hbn]
          · simpa [hbn] using letter_mem_gaussLangSeq seq 1 2
      | cons v₀ v' =>
        have hv₀ : v₀ = 0 ∨ v₀ = 2 := by
          rcases fin3_cases v₀ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl (v_head_ne_one_of_can hcan)
          · exact Or.inr rfl
        obtain ⟨u₁, u₂, rfl, _, hbq⟩ := infix_sw_decomp_nil hv₀ hpq
        exact finish_b (l := []) (u₁ := u₁) (u₂ := u₂) (by simp) (by simpa using hu) hbq
    · obtain ⟨u₁, u₂, c, rfl, _, hasuf, hbq⟩ := infix_nz_sw_decomp rep0_only_zero (by decide) hpq
      exact finish_b (l := [c]) (u₁ := u₁) (u₂ := u₂) (by simp [hasuf])
        (by simpa [List.append_assoc] using hu) hbq
  · rintro ⟨l, r, hl, hr, hmem⟩
    have hsl : ∃ p : Word3, p ++ a = substWord (gaussSubstEEE (seq 0)) l := by
      by_cases han : a = []
      · simp only [han, ↓reduceIte] at hl; subst han hl; exact ⟨[], rfl⟩
      · simp only [han, ↓reduceIte] at hl; obtain ⟨c, ⟨p, hp⟩, rfl⟩ := hl; exact ⟨p, by simp [hp]⟩
    have hsr : ∃ q : Word3, b ++ q = substWord (gaussSubstEEE (seq 0)) r := by
      by_cases hbn : b = []
      · simp only [hbn, ↓reduceIte] at hr; subst hbn hr; exact ⟨[], rfl⟩
      · simp only [hbn, ↓reduceIte] at hr; obtain ⟨d, ⟨⟨q, hq⟩, _⟩, rfl⟩ := hr
        exact ⟨q, by simp [hq]⟩
    obtain ⟨p, hp⟩ := hsl; obtain ⟨q, hq⟩ := hsr
    refine (gaussLang seq).factor_closed (u := p) (w := q) ?_
    have hsub := gaussLangSeq_succ_subst (n := 0) hmem
    rwa [substWord_append, substWord_append, ← hp, ← hq,
      show p ++ a ++ substWord (gaussSubstEEE (seq 0)) v ++ (b ++ q) =
        p ++ (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) ++ q by simp [List.append_assoc]]
      at hsub

/-- Six-branch antecedent characterization (`\ref{prop:eee-ante}`). -/
theorem prop_eee_ante (seq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    let w := a ++ substWord (gaussSubstEEE (seq 0)) v ++ b
    (a = [] → b = [] → (w ∈ gaussLang seq ↔ v ∈ gaussLangSeq seq 1)) ∧
    (a = [] → (∃ q, 1 ≤ q ∧ q ≤ seq 0 ∧ b = List.replicate q 0) →
      (w ∈ gaussLang seq ↔
        v ++ [1] ∈ gaussLangSeq seq 1 ∨ v ++ [2] ∈ gaussLangSeq seq 1)) ∧
    (a = [] → b = List.replicate (seq 0 + 1) 0 →
      (w ∈ gaussLang seq ↔ v ++ [2] ∈ gaussLangSeq seq 1)) ∧
    (a ≠ [] → b = [] →
      (w ∈ gaussLang seq ↔
        [1] ++ v ∈ gaussLangSeq seq 1 ∨ [2] ++ v ∈ gaussLangSeq seq 1)) ∧
    (a ≠ [] → (∃ q, 1 ≤ q ∧ q ≤ seq 0 ∧ b = List.replicate q 0) →
      (w ∈ gaussLang seq ↔
        [1] ++ v ++ [1] ∈ gaussLangSeq seq 1 ∨ [1] ++ v ++ [2] ∈ gaussLangSeq seq 1 ∨
        [2] ++ v ++ [1] ∈ gaussLangSeq seq 1 ∨ [2] ++ v ++ [2] ∈ gaussLangSeq seq 1)) ∧
    (a ≠ [] → b = List.replicate (seq 0 + 1) 0 →
      (w ∈ gaussLang seq ↔
        [1] ++ v ++ [2] ∈ gaussLangSeq seq 1 ∨ [2] ++ v ++ [2] ∈ gaussLangSeq seq 1)) := by
  have hmain := mem_gaussLang_ante_iff seq ha hb hcan
  have ha_c : ∀ {l : Word3}, a ≠ [] →
      ((∃ c : Fin 3, a <:+ gaussSubstEEE (seq 0) c ∧ l = [c]) ↔ l = [1] ∨ l = [2]) := by
    intro l hne; rcases ha with rfl | ⟨p, hp, rfl⟩
    · exact absurd rfl hne
    · simp only [suf_rep02_g hp]
      exact ⟨fun ⟨_, hc, hl⟩ ↦ by rcases hc with rfl | rfl <;> simp [hl],
        fun hl ↦ hl.elim (fun h ↦ ⟨1, Or.inl rfl, h⟩) (fun h ↦ ⟨2, Or.inr rfl, h⟩)⟩
  have hb_mid : ∀ {r : Word3} {q : ℕ}, 1 ≤ q → q ≤ seq 0 → b = List.replicate q 0 →
      ((∃ d : Fin 3, IsProperPrefix b (gaussSubstEEE (seq 0) d) ∧ r = [d]) ↔
        r = [1] ∨ r = [2]) := by
    intro r q hq1 hq2 rfl
    simp only [isProperPrefix_rep0_g hq1 (hq2.trans (Nat.le_succ _)), hq2, and_true]
    exact ⟨fun ⟨_, hd, hr⟩ ↦ by rcases hd with rfl | rfl <;> simp [hr],
      fun hr ↦ hr.elim (fun h ↦ ⟨1, Or.inl rfl, h⟩) (fun h ↦ ⟨2, Or.inr rfl, h⟩)⟩
  have hb_max : ∀ {r : Word3}, b = List.replicate (seq 0 + 1) 0 →
      ((∃ d : Fin 3, IsProperPrefix b (gaussSubstEEE (seq 0) d) ∧ r = [d]) ↔ r = [2]) := by
    intro r rfl
    simp only [isProperPrefix_rep0_g (Nat.succ_pos _) le_rfl,
      show ¬ (seq 0 + 1 ≤ seq 0) by omega, and_false, false_or]
    exact ⟨fun ⟨_, hd, hr⟩ ↦ hd ▸ hr, fun hr ↦ ⟨2, rfl, hr⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl rfl; rw [hmain]; simp
  · rintro rfl ⟨q, hq1, hq2, rfl⟩
    have hbn : List.replicate q (0 : Fin 3) ≠ [] := by rcases q with _ | _ <;> simp_all
    rw [hmain]; simp only [↓reduceIte, hbn, hb_mid hq1 hq2 rfl]
    exact ⟨fun ⟨_, _, rfl, hr, hm⟩ ↦ hr.elim (· ▸ Or.inl hm) (· ▸ Or.inr hm),
      fun h ↦ h.elim (fun hm ↦ ⟨[], [1], rfl, Or.inl rfl, hm⟩)
        (fun hm ↦ ⟨[], [2], rfl, Or.inr rfl, hm⟩)⟩
  · rintro rfl rfl; rw [hmain]; simp only [↓reduceIte, List.replicate_eq_nil_iff,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, hb_max rfl]
    exact ⟨fun ⟨_, _, rfl, rfl, hm⟩ ↦ hm, fun hm ↦ ⟨[], [2], rfl, rfl, hm⟩⟩
  · rintro hane rfl; rw [hmain]; simp only [hane, ↓reduceIte, ha_c hane]
    exact ⟨fun ⟨_, _, hl, rfl, hm⟩ ↦ hl.elim (fun h ↦ Or.inl (by simpa [h] using hm))
        (fun h ↦ Or.inr (by simpa [h] using hm)),
      fun h ↦ h.elim (fun hm ↦ ⟨[1], [], Or.inl rfl, rfl, by simpa using hm⟩)
        (fun hm ↦ ⟨[2], [], Or.inr rfl, rfl, by simpa using hm⟩)⟩
  · rintro hane ⟨q, hq1, hq2, rfl⟩
    have hbn : List.replicate q (0 : Fin 3) ≠ [] := by rcases q with _ | _ <;> simp_all
    rw [hmain]; simp only [hane, ↓reduceIte, hbn, ha_c hane, hb_mid hq1 hq2 rfl]
    refine ⟨fun ⟨_, _, hl, hr, hm⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hm))
    · rcases h with hm | hm | hm | hm
      · exact ⟨[1], [1], Or.inl rfl, Or.inl rfl, hm⟩
      · exact ⟨[1], [2], Or.inl rfl, Or.inr rfl, hm⟩
      · exact ⟨[2], [1], Or.inr rfl, Or.inl rfl, hm⟩
      · exact ⟨[2], [2], Or.inr rfl, Or.inr rfl, hm⟩
  · rintro hane rfl; rw [hmain]; simp only [hane, ↓reduceIte, List.replicate_eq_nil_iff,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ha_c hane, hb_max rfl]
    exact ⟨fun ⟨_, _, hl, rfl, hm⟩ ↦ hl.elim (fun h ↦ Or.inl (by simpa [h] using hm))
        (fun h ↦ Or.inr (by simpa [h] using hm)),
      fun h ↦ h.elim (fun hm ↦ ⟨[1], [2], Or.inl rfl, rfl, hm⟩)
        (fun hm ↦ ⟨[2], [2], Or.inr rfl, rfl, hm⟩)⟩

/-! ### 3. Bispecial Boundary Restrictions (`prop:bispecial-a-b`) -/

private lemma not_ls_of_ext {seq : ℕ → ℕ} {a' v b : Word3} (x₀ : Fin 3) (ha' : ∀ y ∈ a', y = 0)
    (hlen : a'.length < seq 0)
    (h : ∀ c x : Fin 3, [x] ++ (a' ++ [2]) <:+ gaussSubstEEE (seq 0) c → x = x₀) :
    ¬ (gaussLang seq).IsLeftSpecial
      ((a' ++ [2]) ++ substWord (gaussSubstEEE (seq 0)) v ++ b) := by
  rw [Language.isLeftSpecial_iff]
  have hsub : ∀ x ∈ leftExtensions (gaussLang seq)
      ((a' ++ [2]) ++ substWord (gaussSubstEEE (seq 0)) v ++ b), x = x₀ := by
    intro x hx
    rw [mem_leftExtensions_iff, gaussLang_def, mem_gaussLangSeq_iff_factor_subst] at hx
    obtain ⟨u, _, p, q, hpq⟩ := hx
    obtain ⟨_, _, c, _, hp_eq, hasuf, _⟩ := infix_nz_sw_decomp ha' (x := 2) (by decide)
      (p := p ++ [x]) (b := b) (q := q) (by simpa only [List.append_assoc] using hpq)
    have hclen : ([x] ++ (a' ++ [2])).length ≤ (gaussSubstEEE (seq 0) c).length := by
      have hc0 : c ≠ 0 := fun hc ↦ by
        have := hasuf.subset (by simp : (2 : Fin 3) ∈ a' ++ [2])
        rw [hc, gaussSubstEEE_zero] at this; simp at this
      rcases fin3_cases c with rfl | rfl | rfl
      · exact absurd rfl hc0
      · simp only [gaussSubstEEE_one, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil]; omega
      · simp only [gaussSubstEEE_two, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil]; omega
    exact h c x (suf_app_le ⟨p, by simpa only [List.append_assoc] using hp_eq⟩ hclen)
  have := (Set.ncard_le_ncard (fun x hx ↦ Set.mem_singleton_iff.2 (hsub x hx))
    (Set.toFinite _)).trans_eq (Set.ncard_singleton x₀); omega

private lemma right_b_of_infix_ante {k : ℕ} {a v b p r u : Word3}
    (ha : IsAnteLeftBoundaryEEE k a) (hb : ∀ z ∈ b, z = 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE k) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE k) v ++ b)
    (hpq : p ++ (a ++ substWord (gaussSubstEEE k) v ++ b) ++ r = substWord (gaussSubstEEE k) u) :
    ∃ u₂ : Word3, b ++ r = substWord (gaussSubstEEE k) u₂ := by
  rcases ha with rfl | ⟨_, _, rfl⟩
  · obtain ⟨v₀, v', rfl⟩ := List.exists_cons_of_ne_nil (v_ne_nil_of_nil_a hb (by simpa using hnz))
    rw [List.nil_append, substWord_cons, g_eq_pre_last] at hpq
    obtain ⟨_, u₂, _, _, _, _, hbq⟩ := infix_nz_sw_decomp (gPre_only_zero k v₀)
      (gLast_ne_zero v₀) (by simpa only [List.append_assoc] using hpq)
    exact ⟨u₂, hbq⟩
  · obtain ⟨_, u₂, _, _, _, _, hbq⟩ := infix_nz_sw_decomp rep0_only_zero (x := 2) (by decide)
      (by simpa only [List.append_assoc] using hpq)
    exact ⟨u₂, hbq⟩

private lemma not_rs_of_ext {seq : ℕ → ℕ} {a v b : Word3} (y₀ : Fin 3)
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (h : ∀ d y : Fin 3, b ++ [y] <+: gaussSubstEEE (seq 0) d → y = y₀) :
    ¬ (gaussLang seq).IsRightSpecial (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) := by
  rw [Language.isRightSpecial_iff]; have hb0 := isAnteRightBoundaryEEE_only_zero hb
  have hsub : ∀ y ∈ rightExtensions (gaussLang seq)
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b), y = y₀ := by
    intro y hy
    rw [mem_rightExtensions_iff, gaussLang_def, mem_gaussLangSeq_iff_factor_subst] at hy
    obtain ⟨u, _, p, q, hpq⟩ := hy
    obtain ⟨u₂, hbq⟩ := right_b_of_infix_ante ha hb0 hnz
      (by simpa only [List.append_assoc] using hpq)
    obtain ⟨d, _, _, hd⟩ := right_b_sw hb0 (by simpa only [List.append_assoc] using hbq)
    exact h d y hd
  have := (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.2 (hsub y hy))
    (Set.toFinite _)).trans_eq (Set.ncard_singleton y₀); omega

private lemma cons_rep02_suf {x : Fin 3} {p m : ℕ} (hp : p < m) :
    [x] ++ (List.replicate p 0 ++ [2]) <:+ List.replicate m 0 ++ [2] ↔ x = 0 := by
  rw [← List.append_assoc]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (List.mem_replicate.1 ((suf_cancel h).subset List.mem_cons_self)).2
  · subst h; refine ⟨List.replicate (m - p - 1) 0, ?_⟩
    rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_one, ← List.replicate_add,
      ← List.replicate_add, show m - p - 1 + 1 + p = m by omega]

private lemma rep0_pref_02 {q m : ℕ} {y : Fin 3} :
    List.replicate q 0 ++ [y] <+: List.replicate m 0 ++ [2] ↔
      (q < m ∧ y = 0) ∨ (q = m ∧ y = 2) := by
  constructor
  · intro h; rcases (by omega : q < m ∨ q = m ∨ m < q) with hlt | rfl | hgt
    · obtain ⟨d, rfl⟩ : ∃ d, m = q + 1 + d := ⟨m - q - 1, by omega⟩
      rw [List.replicate_add, List.replicate_add, List.replicate_one, List.append_assoc,
        List.append_assoc] at h
      obtain ⟨_, hr⟩ := pref_cancel h
      simp only [List.cons_append, List.cons.injEq] at hr; exact Or.inl ⟨by omega, hr.1⟩
    · exact Or.inr ⟨rfl, by simpa using pref_cancel h⟩
    · have := h.length_le; simp at this; omega
  · rintro (⟨hlt, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨d, rfl⟩ : ∃ d, m = q + 1 + d := ⟨m - q - 1, by omega⟩
      exact ⟨List.replicate d 0 ++ [2], by
        rw [List.replicate_add, List.replicate_add, List.replicate_one]
        simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    · exact List.prefix_rfl

/-- Left-special boundary restriction (`\ref{prop:bispecial-a-b}`, left part). -/
theorem leftSpecial_ante_eq_gaussLang (seq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryEEE (seq 0) a)
    (hls : (gaussLang seq).IsLeftSpecial
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    a = [] ∨ a = List.replicate (seq 0) 0 ++ [2] := by
  rcases ha with rfl | ⟨p, hp, rfl⟩
  · exact Or.inl rfl
  · rcases lt_or_eq_of_le hp with hlt | rfl
    · exfalso
      refine not_ls_of_ext 0 rep0_only_zero (by simpa using hlt) (fun c x hc ↦ ?_) hls
      rcases fin3_cases c with rfl | rfl | rfl
      · rw [gaussSubstEEE_zero] at hc; have := hc.length_le; simp at this
      · rw [gaussSubstEEE_one] at hc; exact (cons_rep02_suf hlt).1 hc
      · rw [gaussSubstEEE_two] at hc; exact (cons_rep02_suf (Nat.lt_succ_of_lt hlt)).1 hc
    · exact Or.inr rfl

/-- Right-special boundary restriction (`\ref{prop:bispecial-a-b}`, right part). -/
theorem rightSpecial_ante_eq_gaussLang (seq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hrs : (gaussLang seq).IsRightSpecial
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    b = [] ∨ b = List.replicate (seq 0) 0 := by
  rcases hb with ⟨q, hq, rfl⟩
  rcases (by omega : q = 0 ∨ (1 ≤ q ∧ q < seq 0) ∨ q = seq 0 ∨ q = seq 0 + 1) with
    rfl | ⟨_hq1, hq2⟩ | rfl | rfl
  · exact Or.inl rfl
  · exfalso; refine not_rs_of_ext 0 ha ⟨q, hq, rfl⟩ hnz (fun d y hd ↦ ?_) hrs
    rcases fin3_cases d with rfl | rfl | rfl
    · rw [gaussSubstEEE_zero] at hd; have := hd.length_le; simp at this; omega
    · rw [gaussSubstEEE_one, rep0_pref_02] at hd; omega
    · rw [gaussSubstEEE_two, rep0_pref_02] at hd; omega
  · exact Or.inr rfl
  · exfalso; refine not_rs_of_ext 2 ha ⟨seq 0 + 1, le_rfl, rfl⟩ hnz (fun d y hd ↦ ?_) hrs
    rcases fin3_cases d with rfl | rfl | rfl
    · rw [gaussSubstEEE_zero] at hd; have := hd.length_le; simp at this
    · rw [gaussSubstEEE_one, rep0_pref_02] at hd; omega
    · rw [gaussSubstEEE_two, rep0_pref_02] at hd; omega

/-- Combined bispecial boundary restrictions (`\ref{prop:bispecial-a-b}`). -/
theorem prop_bispecial_a_b (seq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) :
    ((gaussLang seq).IsLeftSpecial
        (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) →
      a = [] ∨ a = List.replicate (seq 0) 0 ++ [2]) ∧
    ((gaussLang seq).IsRightSpecial
        (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) →
      b = [] ∨ b = List.replicate (seq 0) 0) :=
  ⟨leftSpecial_ante_eq_gaussLang seq ha, rightSpecial_ante_eq_gaussLang seq ha hb hnz⟩

/-! ### 4. Extension Maps, `prop:extension`, Corollaries, and Errata Witness -/

/-- Left extension map `α^L_a : Fin 3 → Option (Fin 3)` for `(e, e, e)`. -/
def leftExtMapEEE (a : Word3) (c : Fin 3) : Option (Fin 3) :=
  if a = [] then match c with | 0 => some 1 | 1 => some 2 | 2 => some 2
  else match c with | 0 => none | 1 => some 2 | 2 => some 0
theorem leftExtMapEEE_def (a : Word3) (c : Fin 3) : leftExtMapEEE a c =
    if a = [] then match c with | 0 => some 1 | 1 => some 2 | 2 => some 2
    else match c with | 0 => none | 1 => some 2 | 2 => some 0 := by rfl
@[simp, grind =] theorem leftExtMapEEE_apply (a : Word3) (c : Fin 3) : leftExtMapEEE a c =
    if a = [] then match c with | 0 => some 1 | 1 => some 2 | 2 => some 2
    else match c with | 0 => none | 1 => some 2 | 2 => some 0 := by rfl
theorem leftExtMapEEE_nil (c : Fin 3) : leftExtMapEEE [] c =
    match c with | 0 => some 1 | 1 => some 2 | 2 => some 2 := by simp
theorem leftExtMapEEE_nonempty {a : Word3} (ha : a ≠ []) (c : Fin 3) :
    leftExtMapEEE a c = match c with | 0 => none | 1 => some 2 | 2 => some 0 := by simp [ha]

/-- Right extension map `α^R_{b, k₀} : Fin 3 → Option (Fin 3)` for `(e, e, e)`. -/
def rightExtMapEEE (k₀ : ℕ) (b : Word3) (d : Fin 3) : Option (Fin 3) :=
  if b = [] then
    if k₀ = 0 then match d with | 0 => some 1 | 1 => some 2 | 2 => some 0
    else match d with | 0 => some 1 | 1 => some 0 | 2 => some 0
  else match d with | 0 => none | 1 => some 2 | 2 => some 0
theorem rightExtMapEEE_def (k₀ : ℕ) (b : Word3) (d : Fin 3) : rightExtMapEEE k₀ b d =
    if b = [] then
      if k₀ = 0 then match d with | 0 => some 1 | 1 => some 2 | 2 => some 0
      else match d with | 0 => some 1 | 1 => some 0 | 2 => some 0
    else match d with | 0 => none | 1 => some 2 | 2 => some 0 := by rfl
@[simp, grind =] theorem rightExtMapEEE_apply (k₀ : ℕ) (b : Word3) (d : Fin 3) :
    rightExtMapEEE k₀ b d =
      if b = [] then
        if k₀ = 0 then match d with | 0 => some 1 | 1 => some 2 | 2 => some 0
        else match d with | 0 => some 1 | 1 => some 0 | 2 => some 0
      else match d with | 0 => none | 1 => some 2 | 2 => some 0 := by rfl
theorem rightExtMapEEE_nil_zero (d : Fin 3) : rightExtMapEEE 0 [] d =
    match d with | 0 => some 1 | 1 => some 2 | 2 => some 0 := by simp
theorem rightExtMapEEE_nil_pos {k₀ : ℕ} (hk : 1 ≤ k₀) (d : Fin 3) : rightExtMapEEE k₀ [] d =
    match d with | 0 => some 1 | 1 => some 0 | 2 => some 0 := by simp [show k₀ ≠ 0 by omega]
theorem rightExtMapEEE_nonempty (k₀ : ℕ) {b : Word3} (hb : b ≠ []) (d : Fin 3) :
    rightExtMapEEE k₀ b d = match d with | 0 => none | 1 => some 2 | 2 => some 0 := by simp [hb]

private lemma sgl_suf_gaussSubst {k₀ : ℕ} {c x : Fin 3} :
    [x] <:+ gaussSubstEEE k₀ c ↔ x = gLast c := by
  rw [g_eq_pre_last]; refine ⟨fun ⟨r, hr⟩ ↦ (append_sgl_inj hr).2, fun h ↦ ⟨gPre k₀ c, h ▸ rfl⟩⟩

private lemma leftExtMap_iff {k₀ : ℕ} {a : Word3} {c x : Fin 3}
    (ha : a = [] ∨ a = List.replicate k₀ 0 ++ [2]) :
    leftExtMapEEE a c = some x ↔
      (a = [] ∧ [x] <:+ gaussSubstEEE k₀ c) ∨
      (a ≠ [] ∧ ((x ≠ 2 ∧ [x] ++ a <:+ gaussSubstEEE k₀ c) ∨ (x = 2 ∧ c = 1))) := by
  rcases ha with rfl | rfl
  · simp only [leftExtMapEEE_nil, sgl_suf_gaussSubst (k₀ := k₀), gLast, true_and, ne_eq,
      not_true_eq_false, false_and, or_false]
    rcases fin3_cases c with rfl | rfl | rfl <;> rcases fin3_cases x with rfl | rfl | rfl <;>
      decide
  · have hne : List.replicate k₀ (0 : Fin 3) ++ [2] ≠ [] := by simp
    rcases fin3_cases c with rfl | rfl | rfl
    · refine ⟨fun h ↦ by simp [hne] at h, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩)
      · exact absurd h hne
      · have := h.length_le; simp at this
      · exact absurd h (by decide)
    · simp only [leftExtMapEEE_apply, hne, ↓reduceIte, Option.some.injEq, false_and, ne_eq,
        not_false_eq_true, gaussSubstEEE_one, and_true, true_and, false_or]
      refine ⟨fun h ↦ Or.inr h.symm, fun h ↦ h.elim (fun ⟨_, hs⟩ ↦ by
        have := hs.length_le; simp at this) (·.symm)⟩
    · simp only [leftExtMapEEE_apply, hne, ↓reduceIte, Option.some.injEq, false_and, ne_eq,
        not_false_eq_true, gaussSubstEEE_two, Fin.reduceEq, and_false, or_false, true_and,
        false_or]
      rw [cons_rep02_suf (Nat.lt_succ_self k₀)]
      exact ⟨fun h ↦ ⟨by simp [← h], h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

private lemma rightExtMap_iff {k₀ : ℕ} {b : Word3} {d y : Fin 3}
    (hb : b = [] ∨ b = List.replicate k₀ 0) :
    rightExtMapEEE k₀ b d = some y ↔ b ++ [y] <+: gaussSubstEEE k₀ d := by
  have hnil : ∀ {d y : Fin 3},
      rightExtMapEEE k₀ [] d = some y ↔ [y] <+: gaussSubstEEE k₀ d := fun {d y} ↦ by
    rcases fin3_cases d with rfl | rfl | rfl <;> cases k₀ <;>
      simp [List.replicate_succ, eq_comm]
  rcases hb with rfl | rfl
  · exact hnil
  · cases k₀ with
    | zero => simpa using hnil
    | succ k' =>
      have hne : List.replicate (k' + 1) (0 : Fin 3) ≠ [] := by simp
      rcases fin3_cases d with rfl | rfl | rfl
      · refine ⟨fun h ↦ by simp [hne] at h, fun h ↦ by have := h.length_le; simp at this⟩
      · simp only [rightExtMapEEE_apply, hne, ↓reduceIte, Option.some.injEq, gaussSubstEEE_one,
          rep0_pref_02]
        exact ⟨fun h ↦ Or.inr ⟨trivial, h.symm⟩,
          fun h ↦ h.elim (fun ⟨h', _⟩ ↦ by omega) (·.2.symm)⟩
      · simp only [rightExtMapEEE_apply, hne, ↓reduceIte, Option.some.injEq, gaussSubstEEE_two,
          rep0_pref_02]
        exact ⟨fun h ↦ Or.inl ⟨Nat.lt_succ_self _, h.symm⟩,
          fun h ↦ h.elim (·.2.symm) (fun ⟨h', _⟩ ↦ by omega)⟩

private lemma left_decomp_of_ext (seq : ℕ → ℕ) {a v b : Word3} {x : Fin 3} (r : Word3)
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b))
    (hb0 : ∀ z ∈ b, z = 0)
    (hmem : [x] ++ (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) ++ r ∈ gaussLang seq) :
    ∃ c : Fin 3, ∃ u₂ q : Word3,
      [c] ++ v ++ u₂ ∈ gaussLangSeq seq 1 ∧ leftExtMapEEE a c = some x ∧
        b ++ r ++ q = substWord (gaussSubstEEE (seq 0)) u₂ := by
  rw [gaussLang_def, mem_gaussLangSeq_iff_factor_subst] at hmem
  obtain ⟨u, hu, p, q, hpq⟩ := hmem
  rcases ha with rfl | rfl
  · rw [List.nil_append] at hpq hcan hnz
    obtain ⟨v₀, v', rfl⟩ := List.exists_cons_of_ne_nil (v_ne_nil_of_nil_a hb0 hnz)
    have hv₀ : v₀ = 0 ∨ v₀ = 2 := by
      rcases fin3_cases v₀ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl (v_head_ne_one_of_can hcan)
      · exact Or.inr rfl
    obtain ⟨u₁, u₂, rfl, hp_x, hbq⟩ := infix_sw_decomp_nil hv₀ (p := p ++ [x]) (q := q)
      (b := b ++ r) (by simpa only [List.append_assoc] using hpq)
    have hu₁_ne : u₁ ≠ [] := fun h ↦ by
      subst h; simp only [substWord_nil] at hp_x; have := congrArg List.length hp_x; simp at this
    obtain ⟨u₀, c, rfl⟩ := exists_snoc hu₁_ne
    rw [substWord_append, substWord_singleton, g_eq_pre_last, ← List.append_assoc] at hp_x
    obtain ⟨_, hx_last⟩ := append_sgl_inj hp_x
    refine ⟨c, u₂, q, (gaussLangSeq seq 1).factor_closed (u := u₀) (w := [])
        (by simpa [List.append_assoc] using hu),
      (leftExtMap_iff (Or.inl rfl)).2 (Or.inl ⟨rfl, ⟨gPre (seq 0) c, by rw [g_eq_pre_last,
        hx_last]⟩⟩), by simpa only [List.append_assoc] using hbq⟩
  · obtain ⟨u₁, u₂, c, rfl, hp_eq, hasuf, hbq⟩ := infix_nz_sw_decomp (k := seq 0)
      (z := List.replicate (seq 0) 0) rep0_only_zero (x := 2) (by decide)
      (p := p ++ [x]) (b := b ++ r) (q := q) (by simpa only [List.append_assoc] using hpq)
    by_cases hx2 : x = 2
    · subst hx2
      have hc1 : c = 1 := by
        rcases fin3_cases c with rfl | rfl | rfl
        · have := hasuf.subset (by simp : (2 : Fin 3) ∈ List.replicate (seq 0) 0 ++ [2])
          simp [gaussSubstEEE_zero] at this
        · rfl
        · exfalso
          have hsuf2 : [2] ++ (List.replicate (seq 0) 0 ++ [2]) <:+ gaussSubstEEE (seq 0) 2 :=
            suf_app_le ⟨p, by simpa only [List.append_assoc] using hp_eq⟩ (by simp)
          have heq2 := hsuf2.eq_of_length (by simp)
          rw [gaussSubstEEE_two, List.replicate_succ, List.singleton_append, List.cons_append,
            List.cons.injEq] at heq2
          exact absurd heq2.1 (by decide)
      subst hc1
      exact ⟨1, u₂, q, (gaussLangSeq seq 1).factor_closed (u := u₁) (w := [])
          (by simpa [List.append_assoc] using hu),
        (leftExtMap_iff (Or.inr rfl)).2 (Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩),
        by simpa only [List.append_assoc] using hbq⟩
    · have hc2 : c = 2 := by
        rcases fin3_cases c with rfl | rfl | rfl
        · have := hasuf.subset (by simp : (2 : Fin 3) ∈ List.replicate (seq 0) 0 ++ [2])
          simp [gaussSubstEEE_zero] at this
        · exfalso; rw [gaussSubstEEE_one] at hp_eq
          have hp_u₁ : p ++ [x] = substWord (gaussSubstEEE (seq 0)) u₁ :=
            List.append_cancel_right (by simpa only [List.append_assoc] using hp_eq)
          have hu₁_ne : u₁ ≠ [] := fun h ↦ by
            subst h; simp only [substWord_nil] at hp_u₁
            have := congrArg List.length hp_u₁; simp at this
          obtain ⟨u₀, c', rfl⟩ := exists_snoc hu₁_ne
          rw [substWord_append, substWord_singleton, g_eq_pre_last, ← List.append_assoc] at hp_u₁
          obtain ⟨_, hlast⟩ := append_sgl_inj hp_u₁
          rcases fin3_cases c' with rfl | rfl | rfl
          · exact not_mem_01_gaussLangSeq seq 1 ((gaussLangSeq seq 1).factor_closed (u := u₀)
              (w := v ++ u₂) (by simpa [List.append_assoc] using hu))
          · exact hx2 (by simpa [gLast] using hlast)
          · exact hx2 (by simpa [gLast] using hlast)
        · rfl
      subst hc2
      have hx0 : x = 0 := (cons_rep02_suf (Nat.lt_succ_self (seq 0))).1
        (suf_app_le ⟨p, by simpa only [gaussSubstEEE_two, List.append_assoc] using hp_eq⟩
          (by simp))
      subst hx0
      exact ⟨2, u₂, q, (gaussLangSeq seq 1).factor_closed (u := u₁) (w := [])
          (by simpa [List.append_assoc] using hu),
        (leftExtMap_iff (Or.inr rfl)).2 (Or.inr ⟨by simp, Or.inl ⟨hx2, by
          rw [gaussSubstEEE_two, List.replicate_succ]; simp⟩⟩),
        by simpa only [List.append_assoc] using hbq⟩

/-- Left-extension image inclusion for canonical antecedents. -/
theorem leftExtensions_ante_gaussLang_subset (seq : ℕ → ℕ) {a v b : Word3}
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b))
    {x : Fin 3}
    (hx : x ∈ leftExtensions (gaussLang seq)
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    ∃ c ∈ leftExtensions (gaussLangSeq seq 1) v, leftExtMapEEE a c = some x := by
  rw [mem_leftExtensions_iff] at hx
  obtain ⟨c, _, _, hmem, hl, _⟩ := left_decomp_of_ext seq [] ha hnz hcan
    (isAnteRightBoundaryEEE_only_zero hb) (by simpa only [List.append_nil] using hx)
  exact ⟨c, (gaussLangSeq seq 1).isPrefix_mem (List.prefix_append _ _) hmem, hl⟩

/-- Right-extension image inclusion for canonical antecedents. -/
theorem rightExtensions_ante_gaussLang_subset (seq : ℕ → ℕ) {a v b : Word3}
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : b = [] ∨ b = List.replicate (seq 0) 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b))
    {y : Fin 3}
    (hy : y ∈ rightExtensions (gaussLang seq)
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    ∃ d ∈ rightExtensions (gaussLangSeq seq 1) v,
      rightExtMapEEE (seq 0) b d = some y := by
  rw [mem_rightExtensions_iff, gaussLang_def, mem_gaussLangSeq_iff_factor_subst] at hy
  obtain ⟨u, hu, p, q, hpq⟩ := hy
  have h0b : ∀ z ∈ b, z = 0 := isAnteRightBoundaryEEE_only_zero
    (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
  have finish : ∀ {u₁ u₂ : Word3}, u = u₁ ++ v ++ u₂ →
      b ++ [y] ++ q = substWord (gaussSubstEEE (seq 0)) u₂ →
      ∃ d ∈ rightExtensions (gaussLangSeq seq 1) v, rightExtMapEEE (seq 0) b d = some y := by
    rintro u₁ u₂ rfl hbq
    obtain ⟨d, u₂', rfl, hbd⟩ := right_b_sw h0b hbq
    exact ⟨d, (gaussLangSeq seq 1).factor_closed (u := u₁) (w := u₂')
      (by simpa [List.append_assoc] using hu), (rightExtMap_iff hb).2 hbd⟩
  rcases ha with rfl | ⟨_, _, rfl⟩
  · rw [List.nil_append] at hpq hcan hnz
    obtain ⟨v₀, v', rfl⟩ := List.exists_cons_of_ne_nil (v_ne_nil_of_nil_a h0b hnz)
    have hv₀ : v₀ = 0 ∨ v₀ = 2 := by
      rcases fin3_cases v₀ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl (v_head_ne_one_of_can hcan)
      · exact Or.inr rfl
    obtain ⟨u₁, u₂, hu_eq, _, hbq⟩ := infix_sw_decomp_nil hv₀ (p := p) (b := b) (q := [y] ++ q)
      (by simpa only [List.append_assoc] using hpq)
    exact finish hu_eq (by simpa only [List.append_assoc] using hbq)
  · obtain ⟨u₁, u₂, c, hu_eq, _, _, hbq⟩ := infix_nz_sw_decomp rep0_only_zero (x := 2)
      (by decide) (p := p) (b := b) (q := [y] ++ q) (by simpa only [List.append_assoc] using hpq)
    exact finish (u₁ := u₁ ++ [c]) (by simpa [List.append_assoc] using hu_eq)
      (by simpa only [List.append_assoc] using hbq)

/-- Extension set formula (`prop:extension`, repaired with `IsCanonicalPrefixEEE`). -/
theorem biExtensions_ante_gaussLang (seq : ℕ → ℕ) {a v b : Word3}
    (ha : a = [] ∨ a = List.replicate (seq 0) 0 ++ [2])
    (hb : b = [] ∨ b = List.replicate (seq 0) 0)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    biExtensions (gaussLang seq) (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b) =
      {p : Fin 3 × Fin 3 | ∃ c d : Fin 3,
        (c, d) ∈ biExtensions (gaussLangSeq seq 1) v ∧
        leftExtMapEEE a c = some p.1 ∧ rightExtMapEEE (seq 0) b d = some p.2} := by
  have h0b : ∀ z ∈ b, z = 0 := isAnteRightBoundaryEEE_only_zero
    (hb.elim (· ▸ isAnteRightBoundaryEEE_nil _) (· ▸ isAnteRightBoundaryEEE_k _))
  ext ⟨x, y⟩; simp only [mem_biExtensions_iff, Set.mem_ofPred_eq]; constructor
  · intro hxy
    obtain ⟨c, u₂, q, hmem, hl, hbr⟩ := left_decomp_of_ext seq [y] ha hnz hcan h0b hxy
    obtain ⟨d, u₂', rfl, hbd⟩ := right_b_sw h0b hbr
    exact ⟨c, d, (gaussLangSeq seq 1).isPrefix_mem ⟨u₂', by simp [List.append_assoc]⟩ hmem, hl,
      (rightExtMap_iff hb).2 hbd⟩
  · rintro ⟨c, d, hcd, hl, hr⟩; obtain ⟨t, ht⟩ := (rightExtMap_iff hb).1 hr
    rcases (leftExtMap_iff ha).1 hl with ⟨rfl, ⟨r, hrc⟩⟩ | ⟨hane, ⟨_, ⟨r, hrc⟩⟩ | ⟨rfl, rfl⟩⟩
    · refine (gaussLang seq).factor_closed (u := r) (w := t) ?_
      have hsub := gaussLangSeq_succ_subst (n := 0) hcd
      rw [substWord_append, substWord_append, substWord_singleton, substWord_singleton,
        ← hrc, ← ht] at hsub
      simpa [List.append_assoc] using hsub
    · refine (gaussLang seq).factor_closed (u := r) (w := t) ?_
      have hsub := gaussLangSeq_succ_subst (n := 0) hcd
      rw [substWord_append, substWord_append, substWord_singleton, substWord_singleton,
        ← hrc, ← ht] at hsub
      simpa [List.append_assoc] using hsub
    · obtain ⟨c', hc'⟩ := (gaussLangSeq_isExtendable seq 1).1 ([1] ++ v ++ [d]) hcd
      have hc0 : c' ≠ 0 := fun h ↦ absurd ((gaussLangSeq seq 1).isPrefix_mem
        ⟨v ++ [d], by subst h; simp⟩ hc') (not_mem_01_gaussLangSeq seq 1)
      have h2c' : [2] <:+ gaussSubstEEE (seq 0) c' := by
        rcases fin3_cases c' with rfl | rfl | rfl
        · exact absurd rfl hc0
        · exact ⟨List.replicate (seq 0) 0, by simp⟩
        · exact ⟨List.replicate (seq 0 + 1) 0, by simp⟩
      obtain ⟨r, hr_eq⟩ := h2c'
      rcases ha with hnil | rfl
      · exact absurd hnil hane
      · refine (gaussLang seq).factor_closed (u := r) (w := t) ?_
        have hsub := gaussLangSeq_succ_subst (n := 0) (v := [c'] ++ [1] ++ v ++ [d])
          (by simpa [List.append_assoc] using hc')
        rw [substWord_append, substWord_append, substWord_append, substWord_singleton,
          substWord_singleton, substWord_singleton, ← hr_eq, gaussSubstEEE_one, ← ht] at hsub
        simpa [List.append_assoc] using hsub

private lemma ncard_le_of_map_eq_some {α β : Type*} [Finite β]
    {S : Set α} {T : Set β} (f : β → Option α)
    (h : ∀ x ∈ S, ∃ c ∈ T, f c = some x) : S.ncard ≤ T.ncard := by
  have him : some '' S ⊆ f '' T := by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨c, hc, hfc⟩ := h x hx; exact ⟨c, hc, hfc⟩
  calc S.ncard = (some '' S).ncard :=
        (Set.ncard_image_of_injective S (@Option.some_injective α)).symm
    _ ≤ (f '' T).ncard := Set.ncard_le_ncard him (Set.toFinite _)
    _ ≤ T.ncard := Set.ncard_image_le (Set.toFinite _)

/-- Cardinality inequality and bispecial descent (`\ref{cor:extension-descendent}`). -/
theorem cor_extension_descendent (seq : ℕ → ℕ) {a v b : Word3}
    (hv : v ∈ gaussLangSeq seq 1)
    (ha : IsAnteLeftBoundaryEEE (seq 0) a) (hb : IsAnteRightBoundaryEEE (seq 0) b)
    (hnz : (1 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b ∨
      (2 : Fin 3) ∈ a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)
    (hcan : IsCanonicalPrefixEEE (seq 0) a
      (a ++ substWord (gaussSubstEEE (seq 0)) v ++ b)) :
    let w := a ++ substWord (gaussSubstEEE (seq 0)) v ++ b
    (leftExtensions (gaussLang seq) w).ncard ≤ (leftExtensions (gaussLangSeq seq 1) v).ncard ∧
    (rightExtensions (gaussLang seq) w).ncard ≤ (rightExtensions (gaussLangSeq seq 1) v).ncard ∧
    ((gaussLang seq).IsBispecial w → (gaussLangSeq seq 1).IsBispecial v) := by
  intro w
  have hl_pos : 1 ≤ (leftExtensions (gaussLangSeq seq 1) v).ncard := by
    obtain ⟨c, hc⟩ := (gaussLangSeq_isExtendable seq 1).1 v hv
    have hne : (leftExtensions (gaussLangSeq seq 1) v).Nonempty := ⟨c, hc⟩; exact hne.ncard_pos
  have hr_pos : 1 ≤ (rightExtensions (gaussLangSeq seq 1) v).ncard := by
    obtain ⟨d, hd⟩ := (gaussLangSeq_isExtendable seq 1).2 v hv
    have hne : (rightExtensions (gaussLangSeq seq 1) v).Nonempty := ⟨d, hd⟩; exact hne.ncard_pos
  have hl : (leftExtensions (gaussLang seq) w).ncard ≤
      (leftExtensions (gaussLangSeq seq 1) v).ncard := by
    by_cases hls : (gaussLang seq).IsLeftSpecial w
    · exact ncard_le_of_map_eq_some (leftExtMapEEE a) fun x hx ↦
        leftExtensions_ante_gaussLang_subset seq (leftSpecial_ante_eq_gaussLang seq ha hls)
          hb hnz hcan hx
    · rw [Language.isLeftSpecial_iff, not_le] at hls; omega
  have hr : (rightExtensions (gaussLang seq) w).ncard ≤
      (rightExtensions (gaussLangSeq seq 1) v).ncard := by
    by_cases hrs : (gaussLang seq).IsRightSpecial w
    · exact ncard_le_of_map_eq_some (rightExtMapEEE (seq 0) b) fun y hy ↦
        rightExtensions_ante_gaussLang_subset seq ha
          (rightSpecial_ante_eq_gaussLang seq ha hb hnz hrs) hnz hcan hy
    · rw [Language.isRightSpecial_iff, not_le] at hrs; omega
  exact ⟨hl, hr, fun ⟨hls, hrs⟩ ↦ ⟨by rw [Language.isLeftSpecial_iff] at hls ⊢; omega,
    by rw [Language.isRightSpecial_iff] at hrs ⊢; omega⟩⟩

/-- Every bispecial word containing `1` or `2` is an extended image of a bispecial word in
`L^{(1)}` (`\ref{cor:possible-ext-image}`). -/
theorem cor_possible_ext_image (seq : ℕ → ℕ) {w : Word3}
    (hw : w ∈ gaussLang seq) (hnz : (1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w)
    (hbis : (gaussLang seq).IsBispecial w) :
    ∃ v a b : Word3, (gaussLangSeq seq 1).IsBispecial v ∧
      (a = [] ∨ a = List.replicate (seq 0) 0 ++ [2]) ∧
      (b = [] ∨ b = List.replicate (seq 0) 0) ∧
      IsCanonicalPrefixEEE (seq 0) a w ∧ w = a ++ substWord (gaussSubstEEE (seq 0)) v ++ b := by
  obtain ⟨⟨v, a, b⟩, ⟨hv, ha, hb, hcan, rfl⟩, _⟩ := existsUnique_ante_gaussLang seq hw hnz
  have ⟨hla, hrb⟩ := prop_bispecial_a_b seq ha hb hnz
  have ⟨_, _, hvb⟩ := cor_extension_descendent seq hv ha hb hnz hcan
  exact ⟨v, a, b, hvb hbis, hla hbis.1, hrb hbis.2, hcan, rfl⟩

/-- Errata counterexample showing `\ref{prop:extension}` fails without
`IsCanonicalPrefixEEE`: at `seq := fun _ ↦ 0`, `a := []`, `v := [1]`, `b := []` (`w = [2]`),
`(0, 2) ∈ biExtensions (gaussLang seq) [2]` while `0` is not in the range of
`leftExtMapEEE []`. -/
theorem counterexample_prop_extension_noncanonical :
    let seq : ℕ → ℕ := fun _ ↦ 0
    let w : Word3 := [] ++ substWord (gaussSubstEEE (seq 0)) [1] ++ []
    w = [2] ∧ [1] ∈ gaussLangSeq seq 1 ∧ ((1 : Fin 3) ∈ w ∨ (2 : Fin 3) ∈ w) ∧
      (0 : Fin 3) ∈ leftExtensions (gaussLang seq) w ∧
      ((0 : Fin 3), (2 : Fin 3)) ∈ biExtensions (gaussLang seq) w ∧
      (∀ c : Fin 3, leftExtMapEEE [] c ≠ some (0 : Fin 3)) ∧
      biExtensions (gaussLang seq) w ≠
        {p : Fin 3 × Fin 3 | ∃ c d : Fin 3,
          (c, d) ∈ biExtensions (gaussLangSeq seq 1) [1] ∧
          leftExtMapEEE [] c = some p.1 ∧
          rightExtMapEEE (seq 0) [] d = some p.2} := by
  intro seq w; have hw_eq : w = [2] := by simp [w, seq]
  have h022 : [0, 2, 2] ∈ gaussLang seq := by
    have hsub : substWord (gaussSubstEEE (seq 0)) [2, 1] ∈ gaussLang seq :=
      gaussLangSeq_succ_subst (n := 0) (mem_21_gaussLangSeq seq 1)
    simpa [seq, substWord_cons] using hsub
  have h02 : (0 : Fin 3) ∈ leftExtensions (gaussLang seq) w := by
    rw [mem_leftExtensions_iff, hw_eq]
    exact (gaussLang seq).isPrefix_mem (v := [0, 2]) (w := [0, 2, 2]) ⟨[2], rfl⟩ h022
  have hbi : ((0 : Fin 3), (2 : Fin 3)) ∈ biExtensions (gaussLang seq) w := by
    rw [mem_biExtensions_iff, hw_eq]; exact h022
  have hno0 : ∀ c : Fin 3, leftExtMapEEE [] c ≠ some (0 : Fin 3) := by
    intro c; fin_cases c <;> simp
  refine ⟨hw_eq, letter_mem_gaussLangSeq seq 1 1, Or.inr (by simp [hw_eq]), h02, hbi, hno0, ?_⟩
  intro heq
  have hmem : ((0 : Fin 3), (2 : Fin 3)) ∈ {p : Fin 3 × Fin 3 | ∃ c d : Fin 3,
      (c, d) ∈ biExtensions (gaussLangSeq seq 1) [1] ∧
      leftExtMapEEE [] c = some p.1 ∧ rightExtMapEEE (seq 0) [] d = some p.2} := heq ▸ hbi
  obtain ⟨c, _, _, hl, _⟩ := hmem; exact hno0 c hl

end Papers.arxiv_2410_02032

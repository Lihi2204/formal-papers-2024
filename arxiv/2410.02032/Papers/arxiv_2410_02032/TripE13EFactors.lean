module

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.TripE13EDynamics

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
# Length-2 Factors and Right-Extension Disambiguation for `T(e, 13, e)`

Formalization of Section 9.2 and the right-special / left-extension disambiguation
prerequisites for Section 9.3 of Garrity–Osterman (`arXiv:2410.02032`), proved under standard Lean
axioms.

## Main declarations
* `tripSubst0E13E`, `tripSubst1E13E`, `gaussSubstE13E`, `shiftSeqE13E`, `gaussLangSeqE13E`,
  `gaussLangE13E`, `codingLanguage_tripE13E_eq_gaussLangE13E`,
  `gaussLangSeqE13E_isRightExtendable`, `condI_condI'_iff_shiftE13E`,
  `condII_condII'_iff_shiftE13E`: substitutions, Gauss coding languages, right-extendability,
  and shift equivalences for conditions `(I)`/`(II)`/`(I')`/`(II')`.
* `mem_02_gaussLangSeqE13E`, `mem_21_gaussLangSeqE13E`, `not_mem_01_gaussLangSeqE13E`,
  `not_mem_11_gaussLangSeqE13E`, `not_mem_22_gaussLangSeqE13E`,
  `mem_00_gaussLangSeqE13E_iff`, `mem_12_gaussLangSeqE13E_iff`,
  `mem_10_gaussLangSeqE13E_iff`, `mem_20_gaussLangSeqE13E_iff`,
  `mem_gaussLangSeqE13E_length_two_iff`: classification of length-2 factors (`faclen2e13e`).
* `IsType1E13E`, `IsType2E13E`, `rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial`,
  `isRightSpecial_type1_iff_e13e`, `isRightSpecial_type2_iff_e13e`,
  `rep0_mem_gaussLangSeqE13E_iff`, `ante_ambig_nested_e13e`: Type 1 / Type 2 right special
  factors, extension sets `E^+(w)`, and left-extension disambiguation for Section 9.3.
-/

public section

namespace Papers.arxiv_2410_02032

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

/-! ### 1. Substitutions, Gauss Coding Languages, and Right Extendability -/

/-- First Farey substitution `S₀(e, 13, e) : 0 ↦ [0, 2], 1 ↦ [2], 2 ↦ [1]`. -/
def tripSubst0E13E : Substitution (Fin 3) :=
  fun c ↦ (match c with | 0 => [0, 2] | 1 => [2] | 2 => [1])
theorem tripSubst0E13E_def : tripSubst0E13E =
    fun c : Fin 3 ↦ (match c with | 0 => [0, 2] | 1 => [2] | 2 => [1]) := by rfl
@[simp, grind =] theorem tripSubst0E13E_apply (c : Fin 3) :
    tripSubst0E13E c = (match c with | 0 => [0, 2] | 1 => [2] | 2 => [1]) := by rfl
/-- `tripSubst0E13E` agrees with `tripSubst0 1 perm13 1`. -/
theorem tripSubst0E13E_eq_tripSubst0 : tripSubst0E13E = tripSubst0 1 perm13 1 := by
  funext c; rw [tripSubst0_apply, compSubst_apply, compSubst_apply, permSubst_apply,
    substWord_singleton]; fin_cases c <;>
    (simp only [tripSubst0E13E_apply, perm13_def, tripSubst0EEE_apply, substWord_apply]; decide)

/-- Second Farey substitution `S₁(e, 13, e) : 0 ↦ [0], 1 ↦ [1], 2 ↦ [0, 2]`. -/
def tripSubst1E13E : Substitution (Fin 3) :=
  fun c ↦ (match c with | 0 => [0] | 1 => [1] | 2 => [0, 2])
theorem tripSubst1E13E_def : tripSubst1E13E =
    fun c : Fin 3 ↦ (match c with | 0 => [0] | 1 => [1] | 2 => [0, 2]) := by rfl
@[simp, grind =] theorem tripSubst1E13E_apply (c : Fin 3) :
    tripSubst1E13E c = (match c with | 0 => [0] | 1 => [1] | 2 => [0, 2]) := by rfl
/-- `tripSubst1E13E` agrees with `tripSubst1 1 perm13 1`. -/
theorem tripSubst1E13E_eq_tripSubst1 : tripSubst1E13E = tripSubst1 1 perm13 1 := by
  funext c; rw [tripSubst1_apply, compSubst_apply, compSubst_apply, permSubst_apply,
    substWord_singleton]
  fin_cases c <;> simp [permSubst_apply, tripSubst1EEE_apply, substWord_apply]

/-- Gauss substitution `S_k^G(e, 13, e) : 0 ↦ 0^{k+1} 2, 1 ↦ 0^k 2, 2 ↦ [1]`. -/
def gaussSubstE13E (k : ℕ) : Substitution (Fin 3) := fun c ↦ (match c with
  | 0 => List.replicate (k + 1) 0 ++ [2] | 1 => List.replicate k 0 ++ [2] | 2 => [1])
theorem gaussSubstE13E_def (k : ℕ) : gaussSubstE13E k = fun c : Fin 3 ↦ (match c with
  | 0 => List.replicate (k + 1) 0 ++ [2] | 1 => List.replicate k 0 ++ [2] | 2 => [1]) := by rfl
@[simp, grind =] theorem gaussSubstE13E_apply (k : ℕ) (c : Fin 3) : gaussSubstE13E k c =
    (match c with
    | 0 => List.replicate (k + 1) 0 ++ [2] | 1 => List.replicate k 0 ++ [2] | 2 => [1]) := by rfl

theorem gaussSubstE13E_nonErasing (k : ℕ) : NonErasing (gaussSubstE13E k) :=
  fun c ↦ by fin_cases c <;> simp

private lemma flatMap_rep_sgl {A : Type*} (σ : Substitution A) {a b : A} (h : σ a = [b]) (k : ℕ) :
    (List.replicate k a).flatMap σ = List.replicate k b := by
  induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, h, ih]

/-- `gaussSubstE13E k` equals `tripGaussSubst 1 perm13 1 k = S₁^k ∘ S₀`. -/
theorem gaussSubstE13E_eq_tripGaussSubst (k : ℕ) :
    gaussSubstE13E k = tripGaussSubst 1 perm13 1 k := by
  have hit : ∀ c : Fin 3, iterSubst tripSubst1E13E k c =
      (match c with | 0 => [0] | 1 => [1] | 2 => List.replicate k 0 ++ [2]) := by
    induction k with | zero => intro c; fin_cases c <;> rfl | succ _ ih =>
      intro c; rw [iterSubst_succ, compSubst_apply]
      fin_cases c <;> simp only [ih, substWord_apply, List.flatMap_append, List.flatMap_singleton,
        tripSubst1E13E_apply, flatMap_rep_sgl _ (tripSubst1E13E_apply 0)]
      rw [List.replicate_succ', List.append_assoc]; rfl
  funext c; rw [tripGaussSubst_apply, ← tripSubst0E13E_eq_tripSubst0,
    ← tripSubst1E13E_eq_tripSubst1, compSubst_apply, substWord_apply]
  fin_cases c <;> simp [hit, List.replicate_succ]

private def gPre (k : ℕ) (c : Fin 3) : Word3 := match c with
  | 0 => List.replicate (k + 1) 0 | 1 => List.replicate k 0 | 2 => []
private def gLast (c : Fin 3) : Fin 3 := match c with | 0 => 2 | 1 => 2 | 2 => 1
private lemma g_eq_pre_last (k : ℕ) (c : Fin 3) : gaussSubstE13E k c = gPre k c ++ [gLast c] := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rfl
private lemma gPre_zero (k : ℕ) (c : Fin 3) : ∀ y ∈ gPre k c, y = 0 := by
  unfold gPre; rcases fin3_cases c with rfl | rfl | rfl <;> simp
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

private lemma sw_g_app_cancel {k : ℕ} {v₁ v₂ r₁ r₂ : Word3}
    (h : substWord (gaussSubstE13E k) v₁ ++ r₁ = substWord (gaussSubstE13E k) v₂ ++ r₂) :
    (∃ t, v₂ = v₁ ++ t ∧ r₁ = substWord (gaussSubstE13E k) t ++ r₂) ∨
      (∃ t, v₁ = v₂ ++ t ∧ r₂ = substWord (gaussSubstE13E k) t ++ r₁) := by
  induction v₁ generalizing v₂ with
  | nil => exact Or.inl ⟨v₂, rfl, by simpa using h⟩
  | cons c₁ _ ih => cases v₂ with
    | nil => exact Or.inr ⟨c₁ :: _, rfl, by simpa using h.symm⟩
    | cons c₂ _ =>
      simp only [substWord_cons, List.append_assoc] at h
      rw [g_eq_pre_last k c₁, g_eq_pre_last k c₂] at h
      simp only [List.append_assoc, List.singleton_append] at h
      obtain ⟨hpre, hlast, hr⟩ := split_at_nz (gLast_ne_zero c₁) (gLast_ne_zero c₂)
        (gPre_zero k c₁) (gPre_zero k c₂) h
      obtain rfl : c₁ = c₂ := g_inj (by rw [g_eq_pre_last, g_eq_pre_last, hpre, hlast])
      exact (ih hr).elim (fun ⟨t, h1, h2⟩ ↦ Or.inl ⟨t, congrArg (_ :: ·) h1, h2⟩)
        (fun ⟨t, h1, h2⟩ ↦ Or.inr ⟨t, congrArg (_ :: ·) h1, h2⟩)

private lemma sw_g_app_eq_of_only_zero {k : ℕ} {v₁ v₂ b₁ b₂ : Word3}
    (hb₁ : ∀ y ∈ b₁, y = 0) (hb₂ : ∀ y ∈ b₂, y = 0)
    (heq : substWord (gaussSubstE13E k) v₁ ++ b₁ = substWord (gaussSubstE13E k) v₂ ++ b₂) :
    v₁ = v₂ ∧ b₁ = b₂ := by
  have no_nz : ∀ t u b : Word3, (∀ y ∈ u, y = 0) →
      u = substWord (gaussSubstE13E k) t ++ b → t = [] := fun t u b hu h ↦ by
    cases t with | nil => rfl | cons e _ =>
      exfalso; apply gLast_ne_zero e; apply hu; rw [h, substWord_cons, g_eq_pre_last]; simp
  rcases sw_g_app_cancel heq with ⟨t, rfl, hr⟩ | ⟨t, rfl, hr⟩
  · obtain rfl := no_nz t b₁ b₂ hb₁ hr; exact ⟨by simp, by simpa using hr⟩
  · obtain rfl := no_nz t b₂ b₁ hb₂ hr; exact ⟨by simp, by simpa using hr.symm⟩

/-- `substWord (gaussSubstE13E k)` is injective on finite words. -/
theorem substWord_gaussSubstE13E_injective (k : ℕ) :
    Function.Injective (substWord (gaussSubstE13E k)) := fun _ _ heq ↦
  (sw_g_app_eq_of_only_zero (b₁ := []) (b₂ := []) (by simp) (by simp) (by simpa using heq)).1

/-- Shifted Gauss parameter sequence `r ↦ kseq (m + r)`. -/
def shiftSeqE13E (kseq : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun r ↦ kseq (m + r)
theorem shiftSeqE13E_def (kseq : ℕ → ℕ) (m : ℕ) :
    shiftSeqE13E kseq m = fun r ↦ kseq (m + r) := by rfl
@[simp, grind =] theorem shiftSeqE13E_apply (kseq : ℕ → ℕ) (m r : ℕ) :
    shiftSeqE13E kseq m r = kseq (m + r) := by rfl

/-- The `n`-th de-substituted Gauss language `L^{(n)}` for `(e, 13, e)`. -/
def gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) : Language (Fin 3) :=
  codingLanguage (fun m ↦ gaussSubstE13E (kseq (n + m)))
theorem gaussLangSeqE13E_def (kseq : ℕ → ℕ) (n : ℕ) :
    gaussLangSeqE13E kseq n = codingLanguage (fun m ↦ gaussSubstE13E (kseq (n + m))) := by rfl
@[simp, grind =] theorem mem_gaussLangSeqE13E_iff (kseq : ℕ → ℕ) (n : ℕ) (w : Word3) :
    w ∈ gaussLangSeqE13E kseq n ↔
      ∃ m c, w <:+: codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c := by exact Iff.rfl

/-- The `(e, 13, e)` Gauss language `L = L^{(0)}` associated to `kseq`. -/
def gaussLangE13E (kseq : ℕ → ℕ) : Language (Fin 3) := gaussLangSeqE13E kseq 0
theorem gaussLangE13E_def (kseq : ℕ → ℕ) : gaussLangE13E kseq = gaussLangSeqE13E kseq 0 := by rfl
@[simp, grind =] theorem mem_gaussLangE13E_iff (kseq : ℕ → ℕ) (w : Word3) :
    w ∈ gaussLangE13E kseq ↔ w ∈ gaussLangSeqE13E kseq 0 := by exact Iff.rfl

theorem nil_mem_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) : [] ∈ gaussLangSeqE13E kseq n :=
  ⟨0, 0, List.nil_infix⟩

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

/-- Every letter `c : Fin 3` belongs to `gaussLangSeqE13E kseq n`. -/
theorem letter_mem_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) (c : Fin 3) :
    [c] ∈ gaussLangSeqE13E kseq n := by
  rcases fin3_cases c with rfl | rfl | rfl
  · refine ⟨1, 0, [], List.replicate (kseq n) 0 ++ [2], ?_⟩
    rw [codingSubst_one, Nat.add_zero, gaussSubstE13E_apply, List.replicate_succ]; simp
  · exact ⟨1, 2, by rw [codingSubst_one, Nat.add_zero, gaussSubstE13E_apply]⟩
  · exact ⟨1, 1, List.replicate (kseq n) 0, [], by
      rw [codingSubst_one, Nat.add_zero, gaussSubstE13E_apply]; simp⟩

/-- Substituting a word in `L^{(n+1)}` by `S_{k_n}^G` yields a word in `L^{(n)}`. -/
theorem gaussLangSeqE13E_succ_subst {kseq : ℕ → ℕ} {n : ℕ} {v : Word3}
    (hv : v ∈ gaussLangSeqE13E kseq (n + 1)) :
    substWord (gaussSubstE13E (kseq n)) v ∈ gaussLangSeqE13E kseq n := by
  rcases hv with ⟨m, c, p, q, hpq⟩; refine ⟨1 + m, c, ?_⟩
  rw [codingSubst_shift, compSubst_apply, codingSubst_one, Nat.add_zero]
  have hsh : (fun r ↦ gaussSubstE13E (kseq (n + (1 + r)))) =
      (fun r ↦ gaussSubstE13E (kseq (n + 1 + r))) := funext fun r ↦ by simp only [Nat.add_assoc]
  rw [hsh]
  refine ⟨substWord (gaussSubstE13E (kseq n)) p, substWord (gaussSubstE13E (kseq n)) q, ?_⟩
  rw [← substWord_append, ← substWord_append, hpq]

/-- Characterization of `L^{(n)}` via factors of `S_{k_n}^G`-images of `L^{(n+1)}`. -/
theorem mem_gaussLangSeqE13E_iff_factor_subst {kseq : ℕ → ℕ} {n : ℕ} {w : Word3} :
    w ∈ gaussLangSeqE13E kseq n ↔
      ∃ v ∈ gaussLangSeqE13E kseq (n + 1), w <:+: substWord (gaussSubstE13E (kseq n)) v := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hw⟩ ↦ (gaussLangSeqE13E kseq n).isFactor_mem hw
    (gaussLangSeqE13E_succ_subst hv)⟩
  rcases hw with ⟨m, c, hwc⟩; cases m with
  | zero =>
    simp only [codingSubst_zero] at hwc
    rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩
    · exact ⟨[], nil_mem_gaussLangSeqE13E kseq (n + 1), List.nil_infix⟩
    · obtain rfl : a = c := List.mem_singleton.1 (hwc.subset List.mem_cons_self)
      rcases fin3_cases a with rfl | rfl | rfl
      · exact ⟨[0], letter_mem_gaussLangSeqE13E kseq (n + 1) 0,
          ⟨[], List.replicate (kseq n) 0 ++ [2], by simp [List.replicate_succ]⟩⟩
      · exact ⟨[2], letter_mem_gaussLangSeqE13E kseq (n + 1) 2, by simp⟩
      · exact ⟨[1], letter_mem_gaussLangSeqE13E kseq (n + 1) 1, ⟨List.replicate (kseq n) 0, [], by
          simp⟩⟩
    · have hlen := hwc.length_le; simp [List.singleton] at hlen
  | succ m =>
    rw [show m + 1 = 1 + m by omega, codingSubst_shift, compSubst_apply, codingSubst_one,
      Nat.add_zero] at hwc
    have hsh : (fun r ↦ gaussSubstE13E (kseq (n + (1 + r)))) =
        (fun r ↦ gaussSubstE13E (kseq (n + 1 + r))) := funext fun r ↦ by simp only [Nat.add_assoc]
    rw [hsh] at hwc; exact ⟨_, ⟨m, c, List.infix_rfl⟩, hwc⟩

private lemma infinite_zeros {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) :
    {r : ℕ | i r = 0}.Infinite :=
  Set.infinite_iff_exists_gt.2 fun N ↦ by obtain ⟨n, hn, hz⟩ := hi (N + 1); exact ⟨n, hz, by omega⟩

private lemma nth_zero_strictMono {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) :
    StrictMono (Nat.nth (fun r ↦ i r = 0)) := Nat.nth_strictMono (infinite_zeros hi)

private lemma nth_zero_spec {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) (m : ℕ) :
    i (Nat.nth (fun r ↦ i r = 0) m) = 0 := Nat.nth_mem_of_infinite (infinite_zeros hi) m

private lemma iterSubst_comm_succ {A : Type*} (σ : Substitution A) (k : ℕ) :
    compSubst (iterSubst σ k) σ = iterSubst σ (k + 1) := by
  induction k with
  | zero =>
    funext x; rw [compSubst_apply, iterSubst_zero, substWord_id, iterSubst_succ, iterSubst_zero,
      compSubst_apply]; exact (substWord_singleton σ x).symm
  | succ _ ih =>
    funext x; rw [compSubst_apply, iterSubst_succ, substWord_compSubst]
    have h := congrFun ih x; rw [compSubst_apply] at h; rw [h, ← compSubst_apply, ← iterSubst_succ]

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 :=
  Fin.ext (by have := x.isLt; have : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h); omega)

private lemma codingSubst_ones_eq_iterSubst_e13e {i : ℕ → Fin 2} {a k : ℕ}
    (h1 : ∀ t < k, i (a + t) = 1) :
    codingSubst (fun r ↦ tripSubst 1 perm13 1 (i (a + r))) k =
      iterSubst (tripSubst1 1 perm13 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [codingSubst_succ, ih fun t ht ↦ h1 t (Nat.lt_succ_of_lt ht), h1 k (Nat.lt_succ_self k),
      tripSubst_one, iterSubst_comm_succ]

private lemma codingSubst_tripE13E_nthZero {i : ℕ → Fin 2} (hi : HasInfinitelyManyZeros i) (m : ℕ) :
    codingSubst (fun r ↦ tripSubst 1 perm13 1 (i r)) (Nat.nth (fun r ↦ i r = 0) m + 1) =
      codingSubst (fun r ↦ gaussSubstE13E (gaussSeq i r)) (m + 1) := by
  have hmono := nth_zero_strictMono hi; have hz := nth_zero_spec hi
  induction m with
  | zero =>
    have hones := codingSubst_ones_eq_iterSubst_e13e (i := i) (a := 0)
      (k := Nat.nth (fun r ↦ i r = 0) 0) fun t ht ↦ by
      by_contra ht0; rw [Nat.zero_add] at ht0
      have h0 : i t = 0 := (Fin.exists_fin_two.1 ⟨i t, rfl⟩).elim id (absurd · ht0)
      obtain ⟨k, _⟩ := Nat.subset_range_nth (p := fun r ↦ i r = 0) h0
      have := hmono.monotone (Nat.zero_le k); omega
    simp only [Nat.zero_add] at hones
    rw [codingSubst_succ, hones, hz 0, tripSubst_zero, ← tripGaussSubst_def,
      ← gaussSubstE13E_eq_tripGaussSubst, show (0 : ℕ) + 1 = 1 by rfl, codingSubst_one,
      gaussSeq_zero]
  | succ m ih =>
    have hlt := hmono (Nat.lt_succ_self m); simp only [Nat.succ_eq_add_one] at hlt ⊢
    have hdecomp : Nat.nth (fun r ↦ i r = 0) (m + 1) + 1 =
        (Nat.nth (fun r ↦ i r = 0) m + 1) + (gaussSeq i (m + 1) + 1) := by rw [gaussSeq_succ]; omega
    have hmid : ∀ t < gaussSeq i (m + 1), i (Nat.nth (fun r ↦ i r = 0) m + 1 + t) = 1 :=
      fun t ht ↦ by
        rw [gaussSeq_succ] at ht; by_cases ht0 : i (Nat.nth (fun r ↦ i r = 0) m + 1 + t) = 0
        · obtain ⟨k, _⟩ := Nat.subset_range_nth (p := fun r ↦ i r = 0) ht0
          have hm_lt : m < k := by by_contra! hle; have := hmono.monotone hle; omega
          have := hmono.monotone (show m + 1 ≤ k by omega); omega
        · exact fin2_eq_one_of_ne_zero ht0
    have htail : codingSubst (fun r ↦ tripSubst 1 perm13 1
        (i (Nat.nth (fun r ↦ i r = 0) m + 1 + r))) (gaussSeq i (m + 1) + 1) =
        gaussSubstE13E (gaussSeq i (m + 1)) := by
      rw [codingSubst_succ, codingSubst_ones_eq_iterSubst_e13e hmid,
        show Nat.nth (fun r ↦ i r = 0) m + 1 + gaussSeq i (m + 1) =
          Nat.nth (fun r ↦ i r = 0) (m + 1) by rw [gaussSeq_succ]; omega,
        hz (m + 1), tripSubst_zero, ← tripGaussSubst_def, ← gaussSubstE13E_eq_tripGaussSubst]
    rw [hdecomp, codingSubst_shift, ih, htail, codingSubst_succ]
    funext x; simp [compSubst_apply]

private lemma letter_mem_codingSubst_tripE13E (i : ℕ → Fin 2) (a r : ℕ) (c : Fin 3) :
    ∃ d : Fin 3, c ∈ codingSubst (fun t ↦ tripSubst 1 perm13 1 (i (a + t))) r d := by
  induction r generalizing c with
  | zero => exact ⟨c, by simp [List.singleton]⟩
  | succ r ih =>
    obtain ⟨e, he⟩ := ih c
    have hd : ∃ d : Fin 3, e ∈ tripSubst 1 perm13 1 (i (a + r)) d := by
      rcases Fin.exists_fin_two.1 ⟨i (a + r), rfl⟩ with h | h <;> rw [h]
      · rw [tripSubst_zero, ← tripSubst0E13E_eq_tripSubst0]
        rcases fin3_cases e with rfl | rfl | rfl <;>
          [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩; exact ⟨0, by simp⟩]
      · rw [tripSubst_one, ← tripSubst1E13E_eq_tripSubst1]
        rcases fin3_cases e with rfl | rfl | rfl <;>
          [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]
    obtain ⟨d, hd⟩ := hd; refine ⟨d, ?_⟩
    rw [codingSubst_succ, compSubst_apply, substWord_apply, List.mem_flatMap]; exact ⟨e, hd, he⟩

/-- If `seq` has infinitely many `0`s, the `(e, 13, e)` Farey coding language equals
`gaussLangE13E (gaussSeq seq)`. -/
theorem codingLanguage_tripE13E_eq_gaussLangE13E {seq : ℕ → Fin 2}
    (hseq : HasInfinitelyManyZeros seq) :
    codingLanguage (fun m ↦ tripSubst 1 perm13 1 (seq m)) = gaussLangE13E (gaussSeq seq) := by
  ext w; simp only [mem_codingLanguage_iff, mem_gaussLangE13E_iff, mem_gaussLangSeqE13E_iff,
    Nat.zero_add]
  constructor
  · rintro ⟨n, c, hwc⟩
    have hnm : n ≤ Nat.nth (fun r ↦ seq r = 0) n + 1 :=
      Nat.le_succ_of_le ((nth_zero_strictMono hseq).id_le n)
    obtain ⟨d, hd⟩ := letter_mem_codingSubst_tripE13E seq n
      (Nat.nth (fun r ↦ seq r = 0) n + 1 - n) c
    have hsplit : codingSubst (fun r ↦ tripSubst 1 perm13 1 (seq r))
        (Nat.nth (fun r ↦ seq r = 0) n + 1) d =
        substWord (codingSubst (fun r ↦ tripSubst 1 perm13 1 (seq r)) n)
          (codingSubst (fun r ↦ tripSubst 1 perm13 1 (seq (n + r)))
            (Nat.nth (fun r ↦ seq r = 0) n + 1 - n) d) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hnm, codingSubst_shift, compSubst_apply]
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hd
    refine ⟨n + 1, d, hwc.trans ?_⟩
    rw [← codingSubst_tripE13E_nthZero hseq n, hsplit, hpq, substWord_append, substWord_cons]
    exact ⟨substWord (codingSubst (fun r ↦ tripSubst 1 perm13 1 (seq r)) n) p,
      substWord (codingSubst (fun r ↦ tripSubst 1 perm13 1 (seq r)) n) q,
      by simp [List.append_assoc]⟩
  · rintro ⟨m, c, hwc⟩; cases m with
    | zero => exact ⟨0, c, hwc⟩
    | succ m => exact ⟨Nat.nth (fun r ↦ seq r = 0) m + 1, c, by
        rwa [codingSubst_tripE13E_nthZero hseq m]⟩

private lemma nonErasing_codingSubst {A : Type*} {σ : ℕ → Substitution A}
    (hσ : ∀ m, NonErasing (σ m)) (n : ℕ) : NonErasing (codingSubst σ n) := by
  induction n with
  | zero => intro a; exact List.cons_ne_nil a []
  | succ n ih =>
    intro a; rw [codingSubst_succ, compSubst_apply, substWord_apply]
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hσ n a)
    exact fun hnil ↦ ih b (List.flatMap_eq_nil_iff.1 hnil b hb)

private lemma substWord_ne_nil_of_ne_nil {A : Type*} {σ : Substitution A} (hσ : NonErasing σ)
    {w : List A} (hw : w ≠ []) : substWord σ w ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
  exact fun hnil ↦ hσ a (List.flatMap_eq_nil_iff.1 hnil a ha)

/-- Every `(e, 13, e)` Gauss language `gaussLangSeqE13E kseq n` is right extendable. -/
theorem gaussLangSeqE13E_isRightExtendable (kseq : ℕ → ℕ) (n : ℕ) :
    (gaussLangSeqE13E kseq n).IsRightExtendable := by
  let τ : ℕ → Substitution (Fin 3) := fun r ↦ gaussSubstE13E (kseq (n + r))
  have hne : ∀ r, NonErasing (τ r) := fun r ↦ gaussSubstE13E_nonErasing _
  have hthree : ∀ m (c : Fin 3), ∃ p q : Word3,
      q ≠ [] ∧ p ++ codingSubst τ m c ++ q = codingSubst τ (m + 3) 0 := by
    intro m c
    have h02 : ∀ k : ℕ, ∃ p : Word3, p ++ [0, 2] = gaussSubstE13E k 0 := fun k ↦
      ⟨List.replicate k 0, by rw [gaussSubstE13E_apply, List.replicate_succ']; simp⟩
    have h021 : ∀ k₀ k₁ : ℕ, ∃ p : Word3,
        p ++ [0, 2, 1] = substWord (gaussSubstE13E k₀) (gaussSubstE13E k₁ 0) := by
      intro k₀ k₁; obtain ⟨p₁, hp₁⟩ := h02 k₁; obtain ⟨p₂, hp₂⟩ := h02 k₀
      refine ⟨substWord (gaussSubstE13E k₀) p₁ ++ p₂, ?_⟩
      rw [← hp₁, substWord_append, substWord_cons, substWord_singleton]
      rw [show ([0, 2, 1] : Word3) = [0, 2] ++ [1] from rfl]
      simp only [List.append_assoc]; congr 1
      rw [← List.append_assoc, hp₂, gaussSubstE13E_apply k₀ 2]
    have hsub : ∀ k₀ k₁ k₂ : ℕ, ∃ p q : Word3, q ≠ [] ∧
        p ++ [c] ++ q = substWord (gaussSubstE13E k₀)
          (substWord (gaussSubstE13E k₁) (gaussSubstE13E k₂ 0)) := by
      intro k₀ k₁ k₂; obtain ⟨p', hp'⟩ := h021 k₁ k₂
      rw [← hp', substWord_append]
      rcases fin3_cases c with rfl | rfl | rfl
      · refine ⟨substWord (gaussSubstE13E k₀) p' ++ List.replicate k₀ 0,
          [2] ++ substWord (gaussSubstE13E k₀) [2, 1], by simp, ?_⟩
        simp only [substWord_cons, substWord_nil, List.append_nil, gaussSubstE13E_apply,
          List.replicate_succ', List.append_assoc]
      · refine ⟨substWord (gaussSubstE13E k₀) p' ++ gaussSubstE13E k₀ 0,
          gaussSubstE13E k₀ 1, by simp [gaussSubstE13E_apply], ?_⟩
        simp only [substWord_cons, substWord_nil, List.append_nil, gaussSubstE13E_apply,
          List.append_assoc]
      · refine ⟨substWord (gaussSubstE13E k₀) p' ++ List.replicate (k₀ + 1) 0,
          substWord (gaussSubstE13E k₀) [2, 1], by simp [gaussSubstE13E_apply], ?_⟩
        simp only [substWord_cons, substWord_nil, List.append_nil, gaussSubstE13E_apply,
          List.append_assoc]
    obtain ⟨p₀, q₀, hq₀, hpq₀⟩ := hsub (kseq (n + m)) (kseq (n + m + 1)) (kseq (n + m + 2))
    have h3 : codingSubst τ (m + 3) 0 = substWord (codingSubst τ m)
        (substWord (τ m) (substWord (τ (m + 1)) (τ (m + 2) 0))) := by
      rw [show m + 3 = m + 1 + 1 + 1 by omega, codingSubst_succ, codingSubst_succ, codingSubst_succ]
      simp only [compSubst_apply, substWord_compSubst]
    rw [show τ m = gaussSubstE13E (kseq (n + m)) from rfl,
      show τ (m + 1) = gaussSubstE13E (kseq (n + m + 1)) from by simp [τ, Nat.add_assoc],
      show τ (m + 2) = gaussSubstE13E (kseq (n + m + 2)) from by simp [τ, Nat.add_assoc],
      ← hpq₀, substWord_append, substWord_append, substWord_singleton] at h3
    exact ⟨substWord (codingSubst τ m) p₀, substWord (codingSubst τ m) q₀,
      substWord_ne_nil_of_ne_nil (nonErasing_codingSubst hne m) hq₀,
      by simpa [List.append_assoc] using h3.symm⟩
  intro w ⟨m, c, u₁, u₂, hu⟩
  obtain ⟨p, q, hq, hpq⟩ := hthree m c
  cases hq' : u₂ ++ q with
  | nil => exact absurd hq' (List.append_ne_nil_of_right_ne_nil u₂ hq)
  | cons b q' =>
    refine ⟨b, m + 3, 0, p ++ u₁, q', ?_⟩; change u₁ ++ w ++ u₂ = codingSubst τ m c at hu
    rw [← hpq, ← hu]; simp only [List.append_assoc, List.singleton_append, ← hq']

/-- Shift invariances for conditions `(I)` and `(I')` (`L2439–2440`). -/
theorem condI_condI'_iff_shiftE13E (kseq : ℕ → ℕ) :
    (CondI' kseq ↔ ∃ m, CondI (shiftSeqE13E kseq (2 * m))) ∧
      (CondI' kseq ↔ CondII' (shiftSeqE13E kseq 1)) := by
  simp only [condI'_iff, condI_iff, condII'_iff, shiftSeqE13E_apply]
  refine ⟨⟨fun ⟨M, hM⟩ ↦ ⟨M, fun r ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun r hr ↦ ?_⟩⟩,
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun m hm ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M + 1, fun m hm ↦ ?_⟩⟩⟩
  · rw [show 2 * M + 2 * r = 2 * (M + r) by omega]; exact hM (M + r) (by omega)
  · rw [show 2 * r = 2 * m + 2 * (r - m) by omega]; exact hm (r - m)
  · rw [show 1 + (2 * m + 1) = 2 * (m + 1) by omega]; exact hM (m + 1) (by omega)
  · rw [show 2 * m = 1 + (2 * (m - 1) + 1) by omega]; exact hM (m - 1) (by omega)

/-- Shift invariances for conditions `(II)` and `(II')` (`L2439–2440`). -/
theorem condII_condII'_iff_shiftE13E (kseq : ℕ → ℕ) :
    (CondII' kseq ↔ ∃ m, CondII (shiftSeqE13E kseq (2 * m))) ∧
      (CondII' kseq ↔ CondI' (shiftSeqE13E kseq 1)) := by
  simp only [condII'_iff, condI'_iff, condII_iff, shiftSeqE13E_apply]
  refine ⟨⟨fun ⟨M, hM⟩ ↦ ⟨M, fun r ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun r hr ↦ ?_⟩⟩,
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun m hm ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, fun m hm ↦ ?_⟩⟩⟩
  · rw [show 2 * M + (2 * r + 1) = 2 * (M + r) + 1 by omega]; exact hM (M + r) (by omega)
  · rw [show 2 * r + 1 = 2 * m + (2 * (r - m) + 1) by omega]; exact hm (r - m)
  · rw [show 1 + 2 * m = 2 * m + 1 by omega]; exact hM m hm
  · rw [show 2 * m + 1 = 1 + 2 * m by omega]; exact hM m hm

/-! ### 2. Factors of Length 2 (`faclen2e13e`, L2455–2506) -/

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

private lemma length_two_infix_substWord_iff {k : ℕ} {a b : Fin 3} {v : Word3} :
    [a, b] <:+: substWord (gaussSubstE13E k) v ↔
      (∃ c ∈ v, [a, b] <:+: gaussSubstE13E k c) ∨
      (∃ c d : Fin 3, [c, d] <:+: v ∧
        (gaussSubstE13E k c).getLast? = some a ∧ (gaussSubstE13E k d)[0]? = some b) := by
  constructor
  · intro h; induction v with
    | nil => simp only [substWord_nil] at h; exact absurd h.length_le (by simp)
    | cons c v ih =>
      rw [substWord_cons] at h; obtain ⟨p, q, hpq⟩ := h
      by_cases hlt : p.length + 1 < (gaussSubstE13E k c).length
      · have hpf := pref_app_le ⟨q, hpq⟩ (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        exact Or.inl ⟨c, List.mem_cons_self, p, hpf.choose, hpf.choose_spec⟩
      · rcases (by omega : p.length + 1 = (gaussSubstE13E k c).length ∨
            (gaussSubstE13E k c).length ≤ p.length) with heq | hge
        · right; obtain ⟨hpa, hbq⟩ := List.append_inj (show (p ++ [a]) ++ (b :: q) =
              gaussSubstE13E k c ++ substWord (gaussSubstE13E k) v by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpq)
            (by simp [heq])
          cases v with | nil => simp at hbq | cons d v' =>
            rw [substWord_cons] at hbq
            cases hd : gaussSubstE13E k d with
            | nil => exact absurd hd (gaussSubstE13E_nonErasing k d)
            | cons _ _ =>
              rw [hd, List.cons_append, List.cons.injEq] at hbq
              exact ⟨c, d, ⟨[], v', rfl⟩, by rw [← hpa]; simp, by rw [hd, hbq.1]; rfl⟩
        · have hlen_le : ([a, b] ++ q).length ≤ (substWord (gaussSubstE13E k) v).length := by
            have hl := congrArg List.length hpq
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
          obtain ⟨r, hr⟩ := suf_app_le ⟨p, by simpa [List.append_assoc] using hpq⟩ hlen_le
          rcases ih ⟨r, q, by simpa [List.append_assoc] using hr⟩ with
            ⟨e, hev, hab⟩ | ⟨e₁, e₂, ⟨u, w, huw⟩, he₁, he₂⟩
          · exact Or.inl ⟨e, List.mem_cons_of_mem c hev, hab⟩
          · exact Or.inr ⟨e₁, e₂, ⟨c :: u, w, by rw [← huw]; simp⟩, he₁, he₂⟩
  · rintro (⟨c, hc, p, q, hpq⟩ | ⟨c, d, ⟨u, w, rfl⟩, ha, hb⟩)
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hc; rw [substWord_append, substWord_cons, ← hpq]
      exact ⟨substWord (gaussSubstE13E k) u ++ p, q ++ substWord (gaussSubstE13E k) w,
        by simp [List.append_assoc]⟩
    · have hne := gaussSubstE13E_nonErasing k c
      have hlast : gaussSubstE13E k c = (gaussSubstE13E k c).dropLast ++ [a] := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at ha
        rw [← ha]; exact (List.dropLast_append_getLast hne).symm
      cases hd : gaussSubstE13E k d with
      | nil => exact absurd hd (gaussSubstE13E_nonErasing k d)
      | cons _ s =>
        rw [hd] at hb; simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
        rw [substWord_append, substWord_append, substWord_cons, substWord_cons, substWord_nil,
          List.append_nil, hlast, hd]
        exact ⟨substWord (gaussSubstE13E k) u ++ (gaussSubstE13E k c).dropLast,
          s ++ substWord (gaussSubstE13E k) w, by simp [List.append_assoc]⟩

private lemma mem_two_gaussLangSeqE13E_iff {kseq : ℕ → ℕ} {n : ℕ} {a b : Fin 3} :
    [a, b] ∈ gaussLangSeqE13E kseq n ↔
      (∃ c : Fin 3, [a, b] <:+: gaussSubstE13E (kseq n) c) ∨
      (∃ c d : Fin 3, [c, d] ∈ gaussLangSeqE13E kseq (n + 1) ∧
        (gaussSubstE13E (kseq n) c).getLast? = some a ∧
        (gaussSubstE13E (kseq n) d)[0]? = some b) := by
  rw [mem_gaussLangSeqE13E_iff_factor_subst]; constructor
  · rintro ⟨v, hv, h⟩
    rcases length_two_infix_substWord_iff.1 h with ⟨c, _, hc⟩ | ⟨c, d, hcd, ha, hb⟩
    · exact Or.inl ⟨c, hc⟩
    · exact Or.inr ⟨c, d, (gaussLangSeqE13E kseq (n + 1)).isFactor_mem hcd hv, ha, hb⟩
  · rintro (⟨c, hc⟩ | ⟨c, d, hcd, ha, hb⟩)
    · exact ⟨[c], letter_mem_gaussLangSeqE13E kseq (n + 1) c,
        length_two_infix_substWord_iff.2 (Or.inl ⟨c, List.mem_cons_self, hc⟩)⟩
    · exact ⟨[c, d], hcd, length_two_infix_substWord_iff.2 (Or.inr ⟨c, d, List.infix_rfl, ha, hb⟩)⟩

private lemma gaussSubstE13E_getLast? (k : ℕ) (c : Fin 3) :
    (gaussSubstE13E k c).getLast? = some (if c = 2 then (1 : Fin 3) else 2) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp

private lemma gaussSubstE13E_head? (k : ℕ) (d : Fin 3) :
    (gaussSubstE13E k d)[0]? = match d with
      | 0 => some (0 : Fin 3) | 1 => some (if k = 0 then 2 else 0) | 2 => some 1 := by
  rcases fin3_cases d with rfl | rfl | rfl <;> cases k <;> simp [List.replicate_succ]

private lemma two_infix_rep_zero_two_iff {m : ℕ} {a b : Fin 3} :
    [a, b] <:+: List.replicate m 0 ++ [2] ↔ a = 0 ∧ ((b = 2 ∧ 1 ≤ m) ∨ (b = 0 ∧ 2 ≤ m)) := by
  induction m with
  | zero => exact ⟨fun h ↦ absurd h.length_le (by simp), by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega⟩
  | succ m ih =>
    cases m with
    | zero =>
      change [a, b] <:+: [0, 2] ↔ _
      refine ⟨fun ⟨p, q, hpq⟩ ↦ ?_, fun ⟨rfl, h⟩ ↦ ?_⟩
      · have hl := congrArg List.length hpq
        rcases p with _ | _ <;> rcases q with _ | _ <;> simp at hl hpq <;> omega
      · rcases h with ⟨rfl, _⟩ | ⟨_, h⟩
        · exact List.infix_rfl
        · omega
    | succ m =>
      rw [List.replicate_succ (n := m + 1), List.cons_append]; constructor
      · rintro ⟨_ | ⟨_, p⟩, q, hpq⟩
        · rw [List.nil_append, List.replicate_succ (n := m), List.cons_append,
            List.cons.injEq] at hpq
          rcases hpq with ⟨rfl, rfl, _⟩; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
        · simp only [List.cons_append, List.cons.injEq] at hpq
          rcases ih.1 ⟨p, q, hpq.2⟩ with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
            [exact ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩]
      · rintro ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact (ih.2 ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩).trans ⟨[0], [], by simp⟩
        · exact ⟨[], List.replicate m 0 ++ [2], by rw [List.replicate_succ (n := m)]; simp⟩

private lemma two_infix_gaussSubstE13E_iff (k : ℕ) (a b : Fin 3) :
    (∃ c : Fin 3, [a, b] <:+: gaussSubstE13E k c) ↔ a = 0 ∧ (b = 2 ∨ (b = 0 ∧ 1 ≤ k)) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha; exact ⟨0, two_infix_rep_zero_two_iff.2
    ⟨rfl, hb.elim (fun h ↦ Or.inl ⟨h, by omega⟩) (fun ⟨h, hk⟩ ↦ Or.inr ⟨h, by omega⟩)⟩⟩⟩
  rcases fin3_cases c with rfl | rfl | rfl
  · rcases two_infix_rep_zero_two_iff.1 hc with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
  · rcases two_infix_rep_zero_two_iff.1 hc with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
  · exact absurd hc.length_le (by simp)

/-- `[0, 2]` (`13`) always occurs in `gaussLangSeqE13E kseq n`. -/
theorem mem_02_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) : [0, 2] ∈ gaussLangSeqE13E kseq n :=
  mem_two_gaussLangSeqE13E_iff.2
    (Or.inl ((two_infix_gaussSubstE13E_iff (kseq n) 0 2).2 ⟨rfl, Or.inl rfl⟩))

/-- `[2, 1]` (`32`) always occurs in `gaussLangSeqE13E kseq n`. -/
theorem mem_21_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) : [2, 1] ∈ gaussLangSeqE13E kseq n :=
  mem_two_gaussLangSeqE13E_iff.2 (Or.inr ⟨0, 2, mem_02_gaussLangSeqE13E kseq (n + 1),
    by rw [gaussSubstE13E_getLast?]; simp, by rw [gaussSubstE13E_head?]⟩)

/-- `[0, 1]` (`12`) never occurs in `gaussLangSeqE13E kseq n`. -/
theorem not_mem_01_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) :
    [0, 1] ∉ gaussLangSeqE13E kseq n := by
  rw [mem_two_gaussLangSeqE13E_iff, two_infix_gaussSubstE13E_iff]
  rintro (⟨_, h | ⟨h, _⟩⟩ | ⟨c, _, _, ha, _⟩) <;> try exact absurd h (by decide)
  rw [gaussSubstE13E_getLast?] at ha; split_ifs at ha <;> simp at ha

private lemma not_mem_11_and_22 (m : ℕ) : ∀ (kseq : ℕ → ℕ) (n : ℕ) (c : Fin 3),
    ¬ [(1 : Fin 3), 1] <:+: codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c ∧
    ¬ [(2 : Fin 3), 2] <:+: codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c := by
  induction m with
  | zero =>
    intro _ _ c; rw [codingSubst_zero]
    exact ⟨fun h ↦ by have := h.length_le; simp [List.singleton] at this,
      fun h ↦ by have := h.length_le; simp [List.singleton] at this⟩
  | succ m ih =>
    intro kseq n c
    rw [codingSubst_succ_e13e, compSubst_apply]
    set v := codingSubst (fun r ↦ gaussSubstE13E (kseq (n + 1 + r))) m c
    have hv_mem : v ∈ gaussLangSeqE13E kseq (n + 1) := ⟨m, c, List.infix_rfl⟩
    have hv11 := (ih kseq (n + 1) c).1
    have hv22 := (ih kseq (n + 1) c).2
    refine ⟨?_, ?_⟩
    · intro h
      rcases length_two_infix_substWord_iff.1 h with ⟨e, _, he⟩ | ⟨e₁, e₂, _, ha, hb⟩
      · exact absurd ((two_infix_gaussSubstE13E_iff (kseq n) 1 1).1 ⟨e, he⟩).1 (by decide)
      · rw [gaussSubstE13E_getLast?] at ha; rw [gaussSubstE13E_head?] at hb
        obtain rfl : e₁ = 2 := by rcases fin3_cases e₁ with rfl | rfl | rfl <;> simp_all
        obtain rfl : e₂ = 2 := by
          rcases fin3_cases e₂ with rfl | rfl | rfl <;> simp at hb ⊢; split_ifs at hb <;> simp at hb
        exact hv22 (by assumption)
    · intro h
      rcases length_two_infix_substWord_iff.1 h with ⟨e, _, he⟩ | ⟨e₁, e₂, he₁₂, ha, hb⟩
      · exact absurd ((two_infix_gaussSubstE13E_iff (kseq n) 2 2).1 ⟨e, he⟩).1 (by decide)
      · rw [gaussSubstE13E_getLast?] at ha; rw [gaussSubstE13E_head?] at hb
        have he₁ : e₁ = 0 ∨ e₁ = 1 := by rcases fin3_cases e₁ with rfl | rfl | rfl <;> simp_all
        obtain rfl : e₂ = 1 := by
          rcases fin3_cases e₂ with rfl | rfl | rfl <;> simp at hb ⊢
        rcases he₁ with rfl | rfl
        · exact not_mem_01_gaussLangSeqE13E kseq (n + 1)
            ((gaussLangSeqE13E kseq (n + 1)).isFactor_mem he₁₂ hv_mem)
        · exact hv11 he₁₂

/-- `[1, 1]` (`22`) never occurs in `gaussLangSeqE13E kseq n`. -/
theorem not_mem_11_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) :
    [1, 1] ∉ gaussLangSeqE13E kseq n := fun ⟨m, c, h⟩ ↦ (not_mem_11_and_22 m kseq n c).1 h

/-- `[2, 2]` (`33`) never occurs in `gaussLangSeqE13E kseq n`. -/
theorem not_mem_22_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) :
    [2, 2] ∉ gaussLangSeqE13E kseq n := fun ⟨m, c, h⟩ ↦ (not_mem_11_and_22 m kseq n c).2 h

/-- `[0, 0]` (`11`) belongs to `gaussLangSeqE13E kseq n` iff `1 ≤ kseq n`. -/
theorem mem_00_gaussLangSeqE13E_iff (kseq : ℕ → ℕ) (n : ℕ) :
    [0, 0] ∈ gaussLangSeqE13E kseq n ↔ 1 ≤ kseq n := by
  rw [mem_two_gaussLangSeqE13E_iff, two_infix_gaussSubstE13E_iff]
  refine ⟨?_, fun hk ↦ Or.inl ⟨rfl, Or.inr ⟨rfl, hk⟩⟩⟩
  rintro (⟨_, h | ⟨_, hk⟩⟩ | ⟨c, _, _, ha, _⟩)
  · exact absurd h (by decide)
  · exact hk
  · rw [gaussSubstE13E_getLast?] at ha; split_ifs at ha <;> simp at ha

/-- `[1, 2]` (`23`) belongs to `gaussLangSeqE13E kseq n` iff `kseq n = 0`. -/
theorem mem_12_gaussLangSeqE13E_iff (kseq : ℕ → ℕ) (n : ℕ) :
    [1, 2] ∈ gaussLangSeqE13E kseq n ↔ kseq n = 0 := by
  rw [mem_two_gaussLangSeqE13E_iff, two_infix_gaussSubstE13E_iff]
  refine ⟨?_, fun hz ↦ Or.inr ⟨2, 1, mem_21_gaussLangSeqE13E kseq (n + 1),
    by rw [gaussSubstE13E_getLast?]; simp, by rw [gaussSubstE13E_head?, hz]; simp⟩⟩
  rintro (⟨h, _⟩ | ⟨_, d, _, _, hb⟩)
  · exact absurd h (by decide)
  · rw [gaussSubstE13E_head?] at hb; rcases fin3_cases d with rfl | rfl | rfl <;> simp_all

private lemma mem_10_step_iff (kseq : ℕ → ℕ) (n : ℕ) :
    [1, 0] ∈ gaussLangSeqE13E kseq n ↔ 1 ≤ kseq n ∨ [2, 0] ∈ gaussLangSeqE13E kseq (n + 1) := by
  rw [mem_two_gaussLangSeqE13E_iff, two_infix_gaussSubstE13E_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hk ↦ Or.inr ⟨2, 1, mem_21_gaussLangSeqE13E kseq (n + 1),
      by rw [gaussSubstE13E_getLast?]; simp, by rw [gaussSubstE13E_head?]; simp [show kseq n ≠ 0 by
        omega]⟩) fun h20 ↦ Or.inr ⟨2, 0, h20, by rw [gaussSubstE13E_getLast?]; simp,
      by rw [gaussSubstE13E_head?]⟩⟩
  rintro (⟨h, _⟩ | ⟨c, d, hcd, ha, hb⟩)
  · exact absurd h (by decide)
  · rw [gaussSubstE13E_getLast?] at ha; rw [gaussSubstE13E_head?] at hb
    obtain rfl : c = 2 := by rcases fin3_cases c with rfl | rfl | rfl <;> simp_all
    rcases fin3_cases d with rfl | rfl | rfl
    · exact Or.inr hcd
    · simp only [Option.some.injEq] at hb; split_ifs at hb with hz
      · simp at hb
      · exact Or.inl (Nat.pos_of_ne_zero hz)
    · simp at hb

private lemma mem_20_step_iff (kseq : ℕ → ℕ) (n : ℕ) :
    [2, 0] ∈ gaussLangSeqE13E kseq n ↔
      1 ≤ kseq (n + 1) ∨ [1, 0] ∈ gaussLangSeqE13E kseq (n + 1) := by
  have hk_step : [2, 0] ∈ gaussLangSeqE13E kseq n ↔
      [0, 0] ∈ gaussLangSeqE13E kseq (n + 1) ∨ [1, 0] ∈ gaussLangSeqE13E kseq (n + 1) := by
    rw [mem_two_gaussLangSeqE13E_iff, two_infix_gaussSubstE13E_iff]
    refine ⟨?_, fun h ↦ h.elim
      (fun h00 ↦ Or.inr ⟨0, 0, h00, by rw [gaussSubstE13E_getLast?]; simp,
        by rw [gaussSubstE13E_head?]⟩)
      (fun h10 ↦ Or.inr ⟨1, 0, h10, by rw [gaussSubstE13E_getLast?]; simp,
        by rw [gaussSubstE13E_head?]⟩)⟩
    rintro (⟨h, _⟩ | ⟨c, d, hcd, ha, hb⟩)
    · exact absurd h (by decide)
    · rw [gaussSubstE13E_getLast?] at ha; rw [gaussSubstE13E_head?] at hb
      have hc : c = 0 ∨ c = 1 := by rcases fin3_cases c with rfl | rfl | rfl <;> simp_all
      rcases fin3_cases d with rfl | rfl | rfl
      · rcases hc with rfl | rfl <;> [exact Or.inl hcd; exact Or.inr hcd]
      · simp only [Option.some.injEq] at hb; split_ifs at hb with hz
        · simp at hb
        · exfalso; rcases hc with rfl | rfl
          · exact not_mem_01_gaussLangSeqE13E kseq (n + 1) hcd
          · exact not_mem_11_gaussLangSeqE13E kseq (n + 1) hcd
      · simp at hb
  rw [hk_step, mem_00_gaussLangSeqE13E_iff]

/-- `[1, 0]` (`21`) belongs to `gaussLangSeqE13E kseq n` iff `¬ CondI (shiftSeqE13E kseq n)`. -/
theorem mem_10_gaussLangSeqE13E_iff (kseq : ℕ → ℕ) (n : ℕ) :
    [1, 0] ∈ gaussLangSeqE13E kseq n ↔ ¬ CondI (fun r ↦ kseq (n + r)) := by
  rw [condI_iff]; push Not
  have hfwd : ∀ m (kseq : ℕ → ℕ) (n : ℕ) (c : Fin 3),
      ([(1 : Fin 3), 0] <:+: codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c →
        ∃ t, kseq (n + 2 * t) ≠ 0) ∧
      ([(2 : Fin 3), 0] <:+: codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c →
        ∃ t, kseq (n + (2 * t + 1)) ≠ 0) := fun m ↦ by
    induction m with
    | zero =>
      intro _ _ c; rw [codingSubst_zero]
      exact ⟨fun h ↦ by have := h.length_le; simp [List.singleton] at this,
        fun h ↦ by have := h.length_le; simp [List.singleton] at this⟩
    | succ m ih =>
      intro kseq n c
      rw [codingSubst_succ_e13e, compSubst_apply]
      set v := codingSubst (fun r ↦ gaussSubstE13E (kseq (n + 1 + r))) m c
      have hv_mem : v ∈ gaussLangSeqE13E kseq (n + 1) := ⟨m, c, List.infix_rfl⟩
      refine ⟨fun h10 ↦ ?_, fun h20 ↦ ?_⟩
      · rcases length_two_infix_substWord_iff.1 h10 with ⟨e, _, he⟩ | ⟨e₁, e₂, he₁₂, ha, hb⟩
        · exact absurd ((two_infix_gaussSubstE13E_iff (kseq n) 1 0).1 ⟨e, he⟩).1 (by decide)
        · rw [gaussSubstE13E_getLast?] at ha; rw [gaussSubstE13E_head?] at hb
          obtain rfl : e₁ = 2 := by rcases fin3_cases e₁ with rfl | rfl | rfl <;> simp_all
          rcases fin3_cases e₂ with rfl | rfl | rfl
          · obtain ⟨t, ht⟩ := (ih kseq (n + 1) c).2 he₁₂
            exact ⟨t + 1, by simpa [show n + 2 * (t + 1) = n + 1 + (2 * t + 1) by omega] using ht⟩
          · simp only [Option.some.injEq] at hb; split_ifs at hb with hz
            · simp at hb
            · exact ⟨0, by simpa using hz⟩
          · simp at hb
      · rcases length_two_infix_substWord_iff.1 h20 with ⟨e, _, he⟩ | ⟨e₁, e₂, he₁₂, ha, hb⟩
        · exact absurd ((two_infix_gaussSubstE13E_iff (kseq n) 2 0).1 ⟨e, he⟩).1 (by decide)
        · rw [gaussSubstE13E_getLast?] at ha; rw [gaussSubstE13E_head?] at hb
          have he₁ : e₁ = 0 ∨ e₁ = 1 := by rcases fin3_cases e₁ with rfl | rfl | rfl <;> simp_all
          rcases fin3_cases e₂ with rfl | rfl | rfl
          · rcases he₁ with rfl | rfl
            · have h00 : 1 ≤ kseq (n + 1) := (mem_00_gaussLangSeqE13E_iff kseq (n + 1)).1
                ((gaussLangSeqE13E kseq (n + 1)).isFactor_mem he₁₂ hv_mem)
              exact ⟨0, by simpa using Nat.ne_of_gt h00⟩
            · obtain ⟨t, ht⟩ := (ih kseq (n + 1) c).1 he₁₂
              exact ⟨t, by simpa [show n + (2 * t + 1) = n + 1 + 2 * t by omega] using ht⟩
          · simp only [Option.some.injEq] at hb; split_ifs at hb with hz
            · simp at hb
            · exfalso; rcases he₁ with rfl | rfl
              · exact not_mem_01_gaussLangSeqE13E kseq (n + 1)
                  ((gaussLangSeqE13E kseq (n + 1)).isFactor_mem he₁₂ hv_mem)
              · exact not_mem_11_gaussLangSeqE13E kseq (n + 1)
                  ((gaussLangSeqE13E kseq (n + 1)).isFactor_mem he₁₂ hv_mem)
          · simp at hb
  have hbwd : ∀ m (n : ℕ), kseq (n + 2 * m) ≠ 0 → [1, 0] ∈ gaussLangSeqE13E kseq n := fun m ↦ by
    induction m with
    | zero => intro n hk; rw [mem_10_step_iff]
              exact Or.inl (Nat.pos_of_ne_zero (by simpa using hk))
    | succ m ih =>
      intro n hk
      rw [mem_10_step_iff, mem_20_step_iff]; right; right
      exact ih (n + 2) (by simpa [show n + 2 + 2 * m = n + 2 * (m + 1) by omega] using hk)
  exact ⟨fun ⟨m, c, h⟩ ↦ (hfwd m kseq n c).1 h, fun ⟨m, hm⟩ ↦ hbwd m n hm⟩

/-- `[2, 0]` (`31`) belongs to `gaussLangSeqE13E kseq n` iff `¬ CondII (shiftSeqE13E kseq n)`. -/
theorem mem_20_gaussLangSeqE13E_iff (kseq : ℕ → ℕ) (n : ℕ) :
    [2, 0] ∈ gaussLangSeqE13E kseq n ↔ ¬ CondII (fun r ↦ kseq (n + r)) := by
  rw [mem_20_step_iff, condII_iff]; push Not
  have h10 := mem_10_gaussLangSeqE13E_iff kseq (n + 1)
  rw [condI_iff] at h10; push Not at h10; rw [h10]
  refine ⟨?_, ?_⟩
  · rintro (hk | ⟨m, hm⟩)
    · exact ⟨0, by simpa using Nat.ne_of_gt hk⟩
    · exact ⟨m, by simpa [show n + (2 * m + 1) = n + 1 + 2 * m by omega] using hm⟩
  · rintro ⟨m, hm⟩; cases m with
    | zero => exact Or.inl (Nat.pos_of_ne_zero (by simpa using hm))
    | succ m => exact Or.inr ⟨m + 1, by
        simpa [show n + 1 + 2 * (m + 1) = n + (2 * (m + 1) + 1) by omega] using hm⟩

/-- Complete classification of length-2 factors in `gaussLangSeqE13E kseq n` (`faclen2e13e`). -/
theorem mem_gaussLangSeqE13E_length_two_iff (kseq : ℕ → ℕ) (n : ℕ) (a b : Fin 3) :
    [a, b] ∈ gaussLangSeqE13E kseq n ↔ match a, b with
      | 0, 0 => 1 ≤ kseq n | 0, 1 => False | 0, 2 => True
      | 1, 0 => ¬ CondI (fun r ↦ kseq (n + r)) | 1, 1 => False | 1, 2 => kseq n = 0
      | 2, 0 => ¬ CondII (fun r ↦ kseq (n + r)) | 2, 1 => True | 2, 2 => False := by
  fin_cases a <;> fin_cases b <;> first
    | exact mem_00_gaussLangSeqE13E_iff kseq n
    | exact iff_of_false (not_mem_01_gaussLangSeqE13E kseq n) id
    | exact iff_of_true (mem_02_gaussLangSeqE13E kseq n) trivial
    | exact mem_10_gaussLangSeqE13E_iff kseq n
    | exact iff_of_false (not_mem_11_gaussLangSeqE13E kseq n) id
    | exact mem_12_gaussLangSeqE13E_iff kseq n
    | exact mem_20_gaussLangSeqE13E_iff kseq n
    | exact iff_of_true (mem_21_gaussLangSeqE13E kseq n) trivial
    | exact iff_of_false (not_mem_22_gaussLangSeqE13E kseq n) id

/-! ### 3. Right Special Factors, Type 1 / Type 2, `prop:e-13-e-ante`, `prop:e-13-e-extimg` -/

/-- A word `w` is of Type 1 (`def:e-13-e-right`) if its last character is `0` or `1` (`1` or `2`
in 1-indexed notation). -/
def IsType1E13E (w : Word3) : Prop := ∃ u : Word3, ∃ a : Fin 3, w = u ++ [a] ∧ (a = 0 ∨ a = 1)
theorem isType1E13E_def (w : Word3) :
    IsType1E13E w = ∃ u : Word3, ∃ a : Fin 3, w = u ++ [a] ∧ (a = 0 ∨ a = 1) := by rfl
@[simp, grind =] theorem isType1E13E_iff (w : Word3) :
    IsType1E13E w ↔ ∃ u : Word3, ∃ a : Fin 3, w = u ++ [a] ∧ (a = 0 ∨ a = 1) := by exact Iff.rfl

/-- A word `w` is of Type 2 (`def:e-13-e-right`) if its last character is `2` (`3` in 1-indexed
notation). -/
def IsType2E13E (w : Word3) : Prop := ∃ u : Word3, w = u ++ [2]
theorem isType2E13E_def (w : Word3) : IsType2E13E w = ∃ u : Word3, w = u ++ [2] := by rfl
@[simp, grind =] theorem isType2E13E_iff (w : Word3) :
    IsType2E13E w ↔ ∃ u : Word3, w = u ++ [2] := by exact Iff.rfl

private lemma exists_snoc {α : Type*} {l : List α} (h : l ≠ []) : ∃ l' x, l = l' ++ [x] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h | append_singleton l' x _ => exact ⟨l', x, rfl⟩

private lemma append_sgl_inj {α : Type*} {u v : List α} {a b : α} (h : u ++ [a] = v ++ [b]) :
    u = v ∧ a = b := by
  have := congrArg List.length h; simp at this; simpa using List.append_inj h (by omega)

theorem type1_type2_dichotomy_of_ne_nil {w : Word3} (hw : w ≠ []) :
    IsType1E13E w ∨ IsType2E13E w := by
  obtain ⟨u, a, rfl⟩ := exists_snoc hw
  rcases fin3_cases a with rfl | rfl | rfl
  · exact Or.inl ⟨u, 0, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨u, 1, rfl, Or.inr rfl⟩
  · exact Or.inr ⟨u, rfl⟩

theorem not_isType1_and_isType2 {w : Word3} : ¬ (IsType1E13E w ∧ IsType2E13E w) := by
  rintro ⟨⟨u₁, a, h₁, ha⟩, ⟨u₂, h₂⟩⟩
  obtain ⟨_, ha2⟩ := append_sgl_inj (h₁.symm.trans h₂)
  rcases ha with rfl | rfl <;> exact absurd ha2 (by decide)

theorem rightExtensions_nil_gaussLangSeqE13E (kseq : ℕ → ℕ) (n : ℕ) :
    rightExtensions (gaussLangSeqE13E kseq n) [] = Set.univ :=
  Set.eq_univ_of_forall fun b ↦ letter_mem_gaussLangSeqE13E kseq n b

/-- Explicit right extension set `E^+(w)` of any nonempty right special factor (`L2529`). -/
theorem rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial {kseq : ℕ → ℕ} {n : ℕ} {w : Word3}
    (hrs : (gaussLangSeqE13E kseq n).IsRightSpecial w) :
    (IsType1E13E w → rightExtensions (gaussLangSeqE13E kseq n) w = {0, 2}) ∧
    (IsType2E13E w → rightExtensions (gaussLangSeqE13E kseq n) w = {0, 1}) := by
  rw [Language.isRightSpecial_iff] at hrs
  refine ⟨fun ⟨u, a, hw, ha⟩ ↦ Set.eq_of_subset_of_ncard_le (fun b hb ↦ by
      rw [mem_rightExtensions_iff, hw, List.append_assoc] at hb
      have h2 := (gaussLangSeqE13E kseq n).append_left_mem hb
      rcases fin3_cases b with rfl | rfl | rfl <;> [simp; exfalso; simp]
      rcases ha with rfl | rfl
      exacts [not_mem_01_gaussLangSeqE13E kseq n h2, not_mem_11_gaussLangSeqE13E kseq n h2])
      ((Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)).symm ▸ hrs) (Set.toFinite _),
    fun ⟨u, hw⟩ ↦ Set.eq_of_subset_of_ncard_le (fun b hb ↦ by
      rw [mem_rightExtensions_iff, hw, List.append_assoc] at hb
      have h2 := (gaussLangSeqE13E kseq n).append_left_mem hb
      rcases fin3_cases b with rfl | rfl | rfl <;>
        [simp; simp; exact absurd h2 (not_mem_22_gaussLangSeqE13E kseq n)])
      ((Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)).symm ▸ hrs) (Set.toFinite _)⟩

theorem isRightSpecial_type1_iff_e13e {kseq : ℕ → ℕ} {n : ℕ} {w : Word3} (ht : IsType1E13E w) :
    (gaussLangSeqE13E kseq n).IsRightSpecial w ↔
      w ++ [0] ∈ gaussLangSeqE13E kseq n ∧ w ++ [2] ∈ gaussLangSeqE13E kseq n := by
  refine ⟨fun hrs ↦ by
    have heq := (rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial hrs).1 ht
    exact ⟨by rw [← mem_rightExtensions_iff, heq]; simp,
      by rw [← mem_rightExtensions_iff, heq]; simp⟩,
    fun ⟨h0, h2⟩ ↦ Language.isRightSpecial_iff.2 ((Set.ncard_pair (by decide :
      (0 : Fin 3) ≠ 2)).symm ▸ Set.ncard_le_ncard (by rintro b (rfl | rfl) <;>
        simpa [mem_rightExtensions_iff]) (Set.toFinite _))⟩

theorem isRightSpecial_type2_iff_e13e {kseq : ℕ → ℕ} {n : ℕ} {w : Word3} (ht : IsType2E13E w) :
    (gaussLangSeqE13E kseq n).IsRightSpecial w ↔
      w ++ [0] ∈ gaussLangSeqE13E kseq n ∧ w ++ [1] ∈ gaussLangSeqE13E kseq n := by
  refine ⟨fun hrs ↦ by
    have heq := (rightExtensions_gaussLangSeqE13E_eq_of_isRightSpecial hrs).2 ht
    exact ⟨by rw [← mem_rightExtensions_iff, heq]; simp,
      by rw [← mem_rightExtensions_iff, heq]; simp⟩,
    fun ⟨h0, h1⟩ ↦ Language.isRightSpecial_iff.2 ((Set.ncard_pair (by decide :
      (0 : Fin 3) ≠ 1)).symm ▸ Set.ncard_le_ncard (by rintro b (rfl | rfl) <;>
        simpa [mem_rightExtensions_iff]) (Set.toFinite _))⟩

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

private lemma pref_nz_sw {k : ℕ} {p u : Word3} {x : Fin 3} (hx : x ≠ 0)
    (hp : p ++ [x] <+: substWord (gaussSubstE13E k) u) :
    ∃ u₁ u₂ : Word3, ∃ c : Fin 3, u = u₁ ++ [c] ++ u₂ ∧
      p ++ [x] = substWord (gaussSubstE13E k) u₁ ++ gaussSubstE13E k c := by
  induction u generalizing p with
  | nil => simp only [substWord_nil, List.prefix_nil, List.append_eq_nil_iff] at hp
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
      ← List.append_assoc] at hp_s; obtain ⟨_, rfl⟩ := append_sgl_inj hp_s
    rw [g_eq_pre_last, ← List.append_assoc] at hs
    exact gLast_ne_zero e (hz _ ((append_sgl_inj hs).1 ▸ by simp))

private lemma pref_sw_only_zero_rem {k : ℕ} {r q u' : Word3}
    (hrq : r ++ q = substWord (gaussSubstE13E k) u') :
    ∃ v rem : Word3, v <+: u' ∧ (∀ y ∈ rem, y = 0) ∧ rem.length ≤ k + 1 ∧
      r = substWord (gaussSubstE13E k) v ++ rem := by
  induction u' generalizing r with
  | nil => simp only [substWord_nil, List.append_eq_nil_iff] at hrq
           exact ⟨[], [], List.nil_prefix, by simp, Nat.zero_le _, by simp [hrq.1]⟩
  | cons d u'' ih =>
    rw [substWord_cons] at hrq; by_cases hlt : r.length < (gaussSubstE13E k d).length
    · have hr_pre : r <+: gPre k d := by
        rw [g_eq_pre_last] at hrq hlt
        exact pref_app_le ⟨q, by simpa only [List.append_assoc] using hrq⟩ (by simp at hlt ⊢; omega)
      have hlen : r.length ≤ k + 1 := by
        have := hr_pre.length_le
        rcases fin3_cases d with rfl | rfl | rfl <;>
          simp only [gPre, List.length_nil, List.length_replicate] at this <;> omega
      exact ⟨[], r, List.nil_prefix, fun y hy ↦ gPre_zero k d y (hr_pre.subset hy), hlen, rfl⟩
    · obtain ⟨r', rfl⟩ := pref_app_le ⟨substWord (gaussSubstE13E k) u'', hrq.symm⟩ (by omega)
      rw [List.append_assoc] at hrq
      obtain ⟨v, rem, hv, hrem, hlen, hr'⟩ := ih (List.append_cancel_left hrq)
      exact ⟨d :: v, rem, List.cons_prefix_cons.2 ⟨rfl, hv⟩, hrem, hlen,
        by rw [substWord_cons, hr', List.append_assoc]⟩

private lemma infix_split_ne {α : Type*} {x : α} {w A B : List α} (hx : x ∉ w)
    (h : w <:+: A ++ [x] ++ B) : w <:+: A ∨ w <:+: B := by
  obtain ⟨p, q, hpq⟩ := h
  by_cases h1 : p.length + w.length ≤ A.length
  · obtain ⟨t, ht⟩ := pref_app_le (v := A) (w := [x] ++ B)
      ⟨q, by rw [hpq, List.append_assoc]⟩ (by simpa using h1)
    exact Or.inl ⟨p, t, ht⟩
  · by_cases h2 : A.length < p.length
    · have hlen : (w ++ q).length ≤ B.length := by
        have := congrArg List.length hpq; simp at this ⊢; omega
      obtain ⟨s, hs⟩ := suf_app_le (v := A ++ [x]) (w := B)
        ⟨p, by rw [← List.append_assoc, hpq]⟩ hlen
      exact Or.inr ⟨s, q, by rw [List.append_assoc]; exact hs⟩
    · exfalso; apply hx
      have hidx : A.length < (A ++ [x] ++ B).length := by simp
      have hidx' : A.length < (p ++ w ++ q).length := hpq ▸ hidx
      have hget := congrArg (fun l ↦ l[A.length]?) hpq
      have hget1 : (p ++ w ++ q)[A.length]? = some w[A.length - p.length] := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
          List.getElem?_eq_getElem (by omega)]
      have hget2 : (A ++ [x] ++ B)[A.length]? = some x := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp
      rw [hget1, hget2, Option.some.injEq] at hget
      rw [← hget]; exact List.getElem_mem (by omega)

theorem rep0_mem_gaussLangSeqE13E_iff {kseq : ℕ → ℕ} {n m : ℕ} :
    List.replicate m 0 ∈ gaussLangSeqE13E kseq n ↔ m ≤ kseq n + 1 := by
  constructor
  · rw [mem_gaussLangSeqE13E_iff_factor_subst]; rintro ⟨u, hu_mem, hu⟩; clear hu_mem
    induction u with
    | nil =>
      simp only [substWord_nil, List.infix_nil, List.replicate_eq_nil_iff] at hu
      rw [hu]; exact Nat.zero_le _
    | cons c u ih =>
      rw [substWord_cons, g_eq_pre_last] at hu
      have hnot : gLast c ∉ List.replicate m 0 := fun h ↦
        gLast_ne_zero c (List.mem_replicate.1 h).2
      rcases infix_split_ne hnot (by simpa only [List.append_assoc] using hu) with hc | hrest
      · have hlen := hc.length_le; rw [List.length_replicate] at hlen
        rcases fin3_cases c with rfl | rfl | rfl <;>
          simp only [gPre, List.length_replicate, List.length_nil] at hlen <;> omega
      · exact ih hrest
  · intro hm
    have hpre : List.replicate m (0 : Fin 3) <+: List.replicate (kseq n + 1) 0 :=
      ⟨List.replicate (kseq n + 1 - m) 0, by rw [← List.replicate_add]; congr 1; omega⟩
    exact (gaussLangSeqE13E kseq n).isPrefix_mem hpre
      ((gaussLangSeqE13E kseq n).append_right_mem
        (by simpa [substWord_singleton] using
          gaussLangSeqE13E_succ_subst (letter_mem_gaussLangSeqE13E kseq (n + 1) 0)))

private lemma not_mem_102_lt {kseq : ℕ → ℕ} {n r : ℕ} (hr : r < kseq n) :
    [1] ++ List.replicate r 0 ++ [2] ∉ gaussLangSeqE13E kseq n := by
  rw [mem_gaussLangSeqE13E_iff_factor_subst]; rintro ⟨u, _, p, q, hpq⟩
  obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_nz_sw (x := 1) (p := p) (by decide)
    ⟨List.replicate r 0 ++ [2] ++ q, by simpa only [List.append_assoc] using hpq⟩
  have hsuf := suf_of_app_sw_nz (z := []) (by simp) hpa
  obtain rfl : c = 2 := by
    rcases fin3_cases c with rfl | rfl | rfl <;> simp [gaussSubstE13E_apply] at hsuf ⊢
  have hp_eq := List.append_cancel_right (by simpa [gaussSubstE13E_apply] using hpa :
    p ++ [1] = substWord (gaussSubstE13E (kseq n)) u₁ ++ [1])
  have hrest : List.replicate r 0 ++ [2] ++ q = substWord (gaussSubstE13E (kseq n)) u' := by
    have h1 := hpq
    rw [substWord_append, substWord_append, substWord_singleton, gaussSubstE13E_apply] at h1
    simpa [hp_eq, List.append_assoc] using h1
  cases u' with
  | nil => simp only [substWord_nil] at hrest; have := congrArg List.length hrest; simp at this
  | cons d u'' =>
    rw [substWord_cons, g_eq_pre_last] at hrest
    have hle : (List.replicate r (0 : Fin 3) ++ [2]).length ≤
        (gPre (kseq n) d ++ [gLast d]).length := by
      by_contra! hlt
      have hpre : gPre (kseq n) d ++ [gLast d] <+: List.replicate r 0 :=
        pref_app_le ⟨substWord (gaussSubstE13E (kseq n)) u'', by
          simpa only [List.append_assoc] using hrest.symm⟩ (by simp at hlt ⊢; omega)
      exact gLast_ne_zero d (rep0_only_zero _ (hpre.subset (by simp)))
    have hpre : List.replicate r (0 : Fin 3) ++ [2] <+: gPre (kseq n) d ++ [gLast d] :=
      pref_app_le ⟨q, by simpa only [List.append_assoc] using hrest⟩ hle
    rcases fin3_cases d with rfl | rfl | rfl
    · have h0 : List.replicate r (0 : Fin 3) ++ [2] <+: List.replicate (kseq n + 1) 0 :=
        pref_app_le (by simpa [gPre, gLast] using hpre) (by simp; omega)
      exact absurd (rep0_only_zero 2 (h0.subset (by simp))) (by decide)
    · have h0 : List.replicate r (0 : Fin 3) ++ [2] <+: List.replicate (kseq n) 0 :=
        pref_app_le (by simpa [gPre, gLast] using hpre) (by simp; omega)
      exact absurd (rep0_only_zero 2 (h0.subset (by simp))) (by decide)
    · have h2 : (2 : Fin 3) ∈ ([1] : Word3) := by
        simpa [gPre, gLast] using hpre.subset (a := (2 : Fin 3)) (by simp)
      exact absurd h2 (by decide)

private lemma codingSubst_head_cases (m : ℕ) : ∀ (kseq : ℕ → ℕ) (n : ℕ) (c : Fin 3),
    codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c = [1] ∨
      codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c = [2] ∨
      ∃ s, codingSubst (fun r ↦ gaussSubstE13E (kseq (n + r))) m c = 0 :: s := by
  induction m with
  | zero =>
    intro _ _ c; rw [codingSubst_zero]
    rcases fin3_cases c with rfl | rfl | rfl <;> [exact Or.inr (Or.inr ⟨[], rfl⟩);
      exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  | succ m ih =>
    intro kseq n c
    rw [codingSubst_succ_e13e, compSubst_apply]
    rcases ih kseq (n + 1) c with h1 | h2 | ⟨s, hs⟩
    · rw [h1, substWord_singleton, gaussSubstE13E_apply]
      cases h0 : kseq n with
      | zero => exact Or.inr (Or.inl rfl)
      | succ k' => exact Or.inr (Or.inr ⟨List.replicate k' 0 ++ [2], by simp [List.replicate_succ]⟩)
    · rw [h2, substWord_singleton, gaussSubstE13E_apply]; exact Or.inl rfl
    · rw [hs, substWord_cons, gaussSubstE13E_apply, List.replicate_succ]
      exact Or.inr (Or.inr ⟨List.replicate (kseq n) 0 ++ [2] ++
        substWord (gaussSubstE13E (kseq n)) s, by simp [List.append_assoc]⟩)

private lemma two_one_mem_of_one_mem {kseq : ℕ → ℕ} {n : ℕ} {u : Word3} (hu : u ≠ [])
    (hmem : [1] ++ u ∈ gaussLangSeqE13E kseq n) :
    [2, 1] ++ u ∈ gaussLangSeqE13E kseq n := by
  rcases hmem with ⟨m, c, p, q, hpq⟩
  cases p with
  | nil =>
    rw [List.nil_append] at hpq
    rcases codingSubst_head_cases m kseq n c with h1 | h2 | ⟨s, hs⟩
    · rw [h1] at hpq; have := congrArg List.length hpq; cases u with
      | nil => exact absurd rfl hu | cons _ _ => simp at this
    · rw [h2] at hpq; simp at hpq
    · rw [hs] at hpq; simp at hpq
  | cons a p' =>
    obtain ⟨p₀, x, hp_eq⟩ := exists_snoc (List.cons_ne_nil a p')
    have hx1 : [x, 1] ∈ gaussLangSeqE13E kseq n := ⟨m, c, p₀, u ++ q, by
      rw [← hpq, hp_eq]; simp [List.append_assoc]⟩
    obtain rfl : x = 2 := by
      rcases fin3_cases x with rfl | rfl | rfl
      · exact absurd hx1 (not_mem_01_gaussLangSeqE13E kseq n)
      · exact absurd hx1 (not_mem_11_gaussLangSeqE13E kseq n)
      · rfl
    exact ⟨m, c, p₀, q, by rw [← hpq, hp_eq]; simp [List.append_assoc]⟩

private lemma zero_rep02_sw_iff {kseq : ℕ → ℕ} {n : ℕ} {v_mid rem : Word3} {b : Fin 3}
    (hrem : ∀ y ∈ rem, y = 0) :
    [0] ++ List.replicate (kseq n) 0 ++ [2] ++ substWord (gaussSubstE13E (kseq n)) v_mid ++
        rem ++ [b] ∈ gaussLangSeqE13E kseq n ↔
      ∃ d : Fin 3, (rem ++ [b]) <+: gaussSubstE13E (kseq n) d ∧
        [0] ++ v_mid ++ [d] ∈ gaussLangSeqE13E kseq (n + 1) := by
  let σ₀ := gaussSubstE13E (kseq n); constructor
  · rw [mem_gaussLangSeqE13E_iff_factor_subst]; rintro ⟨u, hu, p, q, hpq⟩
    have hpq' : (p ++ List.replicate (kseq n + 1) 0) ++ [2] ++
        (substWord σ₀ v_mid ++ rem ++ [b] ++ q) = substWord σ₀ u := by
      dsimp only [σ₀]; rw [← hpq, List.replicate_succ]; simp [List.append_assoc]
    obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_nz_sw (x := 2) (by decide)
      ⟨substWord σ₀ v_mid ++ rem ++ [b] ++ q, hpq'⟩
    have hp_eq : p ++ (List.replicate (kseq n + 1) 0 ++ [2]) = substWord σ₀ u₁ ++ σ₀ c := by
      simpa only [List.append_assoc] using hpa
    have hsuf := suf_of_app_sw_nz rep0_only_zero hp_eq
    obtain rfl : c = 0 := by
      rcases fin3_cases c with rfl | rfl | rfl
      · rfl
      · have := hsuf.length_le; simp [gaussSubstE13E_apply] at this
      · have := hsuf.subset (by simp : (2 : Fin 3) ∈ List.replicate (kseq n + 1) 0 ++ [2])
        simp [gaussSubstE13E_apply] at this
    have hp_cancel : p = substWord σ₀ u₁ := List.append_cancel_right (show
      p ++ (List.replicate (kseq n + 1) 0 ++ [2]) =
        substWord σ₀ u₁ ++ (List.replicate (kseq n + 1) 0 ++ [2]) from by
      simpa [σ₀, gaussSubstE13E_apply] using hp_eq)
    have hrest : substWord σ₀ v_mid ++ (rem ++ [b] ++ q) = substWord σ₀ u' ++ [] := by
      have h1 := hpq'
      rw [substWord_append, substWord_append, substWord_singleton] at h1
      simpa [hp_cancel, σ₀, gaussSubstE13E_apply, List.append_assoc] using h1
    obtain ⟨u₂, rfl, hbq⟩ : ∃ u₂, u' = v_mid ++ u₂ ∧ rem ++ [b] ++ q = substWord σ₀ u₂ := by
      rcases sw_g_app_cancel hrest with ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩
      · exact ⟨t, ht, by simpa using hr⟩
      · have hnil := List.append_eq_nil_iff.1 hr.symm
        exfalso; exact List.append_ne_nil_of_right_ne_nil rem (List.cons_ne_nil b [])
          (List.append_eq_nil_iff.1 hnil.2).1
    cases u₂ with
    | nil => simp only [substWord_nil, List.append_eq_nil_iff] at hbq
             exact absurd hbq.1 (by simp)
    | cons d u₂' =>
      rw [substWord_cons] at hbq
      have hlen : (rem ++ [b]).length ≤ (σ₀ d).length := by
        by_contra! hlt
        have hpre := pref_app_le ⟨substWord σ₀ u₂', by
          simpa only [List.append_assoc] using hbq.symm⟩ (by simp at hlt ⊢; omega)
        exact gLast_ne_zero d (hrem _ (hpre.subset (by
          dsimp only [σ₀]; rw [g_eq_pre_last]; simp)))
      refine ⟨d, pref_app_le ⟨q, by simpa only [List.append_assoc] using hbq⟩ hlen, ?_⟩
      exact (gaussLangSeqE13E kseq (n + 1)).factor_closed (u := u₁) (w := u₂')
        (by simpa [List.append_assoc] using hu)
  · rintro ⟨d, ⟨q, hq⟩, hmem⟩
    have hsub := gaussLangSeqE13E_succ_subst hmem
    simp only [substWord_append, substWord_singleton] at hsub
    rw [gaussSubstE13E_apply (kseq n) 0, List.replicate_succ, ← hq] at hsub
    exact (gaussLangSeqE13E kseq n).isPrefix_mem ⟨q, by simp [List.append_assoc]⟩ hsub

private lemma one_rep02_sw_split {kseq : ℕ → ℕ} {n : ℕ} {tail : Word3}
    (h : [1] ++ List.replicate (kseq n) 0 ++ [2] ++ tail ∈ gaussLangSeqE13E kseq n) :
    ∃ u'' q : Word3, [2, 1] ++ u'' ∈ gaussLangSeqE13E kseq (n + 1) ∧
      tail ++ q = substWord (gaussSubstE13E (kseq n)) u'' := by
  let σ₀ := gaussSubstE13E (kseq n)
  obtain ⟨u, hu, p, q, hpq⟩ := mem_gaussLangSeqE13E_iff_factor_subst.1 h
  obtain ⟨u₁, u', c₁, rfl, hpa⟩ := pref_nz_sw (x := 1) (p := p) (by decide)
    ⟨List.replicate (kseq n) 0 ++ [2] ++ tail ++ q,
      by simpa only [List.append_assoc] using hpq⟩
  have hsuf := suf_of_app_sw_nz (z := []) (by simp) hpa
  obtain rfl : c₁ = 2 := by
    rcases fin3_cases c₁ with rfl | rfl | rfl <;> simp [gaussSubstE13E_apply] at hsuf ⊢
  have hp_cancel : p = substWord σ₀ u₁ := List.append_cancel_right (show
    p ++ [1] = substWord σ₀ u₁ ++ [1] from by simpa [σ₀, gaussSubstE13E_apply] using hpa)
  have hrest₁ : (List.replicate (kseq n) 0 ++ [2]) ++ (tail ++ q) = substWord σ₀ u' := by
    have h1 := hpq
    rw [substWord_append, substWord_append, substWord_singleton] at h1
    simpa [hp_cancel, σ₀, gaussSubstE13E_apply, List.append_assoc] using h1
  cases u' with
  | nil => simp only [substWord_nil] at hrest₁; have := congrArg List.length hrest₁; simp at this
  | cons c₂ u'' =>
    rw [substWord_cons] at hrest₁; dsimp only [σ₀] at hrest₁
    obtain rfl : c₂ = 1 := by
      rcases fin3_cases c₂ with rfl | rfl | rfl
      · rw [gaussSubstE13E_apply, List.replicate_succ'] at hrest₁
        simp only [List.append_assoc] at hrest₁
        have hc := List.append_cancel_left hrest₁; simp at hc
      · rfl
      · have hidx := congrArg (fun l ↦ l[0]?) hrest₁
        rw [gaussSubstE13E_apply] at hidx
        cases hk : kseq n with
        | zero => simp [hk] at hidx
        | succ _ => simp [hk, List.replicate_succ] at hidx
    rw [gaussSubstE13E_apply] at hrest₁
    exact ⟨u'', q, (gaussLangSeqE13E kseq (n + 1)).factor_closed (u := u₁) (w := [])
        (by simpa [List.append_assoc] using hu),
      by simpa [List.append_assoc] using List.append_cancel_left hrest₁⟩

private lemma one_rep02_sw_iff {kseq : ℕ → ℕ} {n : ℕ} {v_mid rem : Word3} {b : Fin 3}
    (hrem : ∀ y ∈ rem, y = 0) :
    [1] ++ List.replicate (kseq n) 0 ++ [2] ++ substWord (gaussSubstE13E (kseq n)) v_mid ++
        rem ++ [b] ∈ gaussLangSeqE13E kseq n ↔
      ∃ d : Fin 3, (rem ++ [b]) <+: gaussSubstE13E (kseq n) d ∧
        [1] ++ v_mid ++ [d] ∈ gaussLangSeqE13E kseq (n + 1) := by
  let σ₀ := gaussSubstE13E (kseq n); constructor
  · intro hmem
    obtain ⟨u'', q, hu'', hrest₁⟩ := one_rep02_sw_split (by simpa [List.append_assoc] using hmem)
    have hrest₂ : substWord σ₀ v_mid ++ (rem ++ [b] ++ q) = substWord σ₀ u'' ++ [] := by
      simpa [σ₀, List.append_assoc] using hrest₁
    obtain ⟨u₂, rfl, hbq⟩ : ∃ u₂, u'' = v_mid ++ u₂ ∧ rem ++ [b] ++ q = substWord σ₀ u₂ := by
      rcases sw_g_app_cancel hrest₂ with ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩
      · exact ⟨t, ht, by simpa using hr⟩
      · have hnil := List.append_eq_nil_iff.1 hr.symm
        exfalso; exact List.append_ne_nil_of_right_ne_nil rem (List.cons_ne_nil b [])
          (List.append_eq_nil_iff.1 hnil.2).1
    cases u₂ with
    | nil => simp only [substWord_nil, List.append_eq_nil_iff] at hbq
             exact absurd hbq.1 (by simp)
    | cons d u₂' =>
      rw [substWord_cons] at hbq
      have hlen : (rem ++ [b]).length ≤ (σ₀ d).length := by
        by_contra! hlt
        have hpre := pref_app_le ⟨substWord σ₀ u₂', by
          simpa only [List.append_assoc] using hbq.symm⟩ (by simp at hlt ⊢; omega)
        exact gLast_ne_zero d (hrem _ (hpre.subset (by
          dsimp only [σ₀]; rw [g_eq_pre_last]; simp)))
      have h21 : [2, 1] ++ v_mid ++ [d] ∈ gaussLangSeqE13E kseq (n + 1) :=
        (gaussLangSeqE13E kseq (n + 1)).isPrefix_mem ⟨u₂', by simp [List.append_assoc]⟩ hu''
      exact ⟨d, pref_app_le ⟨q, by simpa only [List.append_assoc] using hbq⟩ hlen,
        (gaussLangSeqE13E kseq (n + 1)).append_left_mem (u := [2])
          (by simpa [List.append_assoc] using h21)⟩
  · rintro ⟨d, ⟨q, hq⟩, hmem⟩
    have h21 : [2, 1] ++ (v_mid ++ [d]) ∈ gaussLangSeqE13E kseq (n + 1) :=
      two_one_mem_of_one_mem (by simp) (by simpa [List.append_assoc] using hmem)
    have hsub := gaussLangSeqE13E_succ_subst h21
    rw [show [2, 1] ++ (v_mid ++ [d]) = [2] ++ [1] ++ v_mid ++ [d] by simp,
      substWord_append, substWord_append, substWord_append, substWord_singleton,
      substWord_singleton, substWord_singleton, gaussSubstE13E_apply, gaussSubstE13E_apply,
      ← hq] at hsub
    exact (gaussLangSeqE13E kseq n).isPrefix_mem ⟨q, by simp [List.append_assoc]⟩ hsub

private lemma le_length_sw_e13e (k : ℕ) (v : Word3) :
    v.length ≤ (substWord (gaussSubstE13E k) v).length := by
  induction v with
  | nil => simp
  | cons a _ ih =>
    have ha := (gaussSubstE13E_nonErasing k).length_pos a
    simp only [List.length_cons, substWord_cons, List.length_append]; omega

private lemma vt_subst_tail_of_rep02 {kseq : ℕ → ℕ} {n : ℕ} {vt : Word3} {b : Fin 3}
    (h : [0] ++ (List.replicate (kseq n) 0 ++ [2] ++ vt) ++ [b] ∈ gaussLangSeqE13E kseq n ∨
      [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ vt) ++ [b] ∈ gaussLangSeqE13E kseq n) :
    ∃ u' q' : Word3, vt ++ q' = substWord (gaussSubstE13E (kseq n)) u' := by
  let σ₀ := gaussSubstE13E (kseq n)
  rcases h with h0 | h1
  · obtain ⟨u, _, p, q, hpq⟩ := mem_gaussLangSeqE13E_iff_factor_subst.1 h0
    have hpq' : (p ++ List.replicate (kseq n + 1) 0) ++ [2] ++ (vt ++ [b] ++ q) =
        substWord σ₀ u := by
      dsimp only [σ₀]; rw [← hpq, List.replicate_succ]; simp [List.append_assoc]
    obtain ⟨u₁, u', c, rfl, hpa⟩ := pref_nz_sw (x := 2) (by decide) ⟨vt ++ [b] ++ q, hpq'⟩
    have h1 := hpq'
    rw [substWord_append, substWord_append, substWord_singleton, ← List.append_assoc, ← hpa,
      List.append_assoc] at h1
    exact ⟨u', [b] ++ q, by simpa [List.append_assoc] using List.append_cancel_left h1⟩
  · obtain ⟨u'', q, _, hq⟩ := one_rep02_sw_split (by simpa [List.append_assoc] using h1)
    exact ⟨u'', [b] ++ q, by simpa [List.append_assoc] using hq⟩

private lemma ante_ambig_nested (N : ℕ) : ∀ (vt : Word3), vt.length ≤ N →
    ∀ (kseq : ℕ → ℕ) (n : ℕ) (b₁ b₂ : Fin 3),
    ([0] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n ∨
      [1] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n) →
    ([0] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n ∨
      [1] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n) →
    ([0] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n ∧
      [0] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n) ∨
    ([1] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n ∧
      [1] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n) := by
  induction N with
  | zero =>
    intro vt hvt kseq n b₁ b₂ h₁ h₂
    obtain rfl : vt = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hvt)
    have hb_ne1 : ∀ b, ([0] ++ ([] : Word3) ++ [b] ∈ gaussLangSeqE13E kseq n ∨
        [1] ++ [] ++ [b] ∈ gaussLangSeqE13E kseq n) → b ≠ 1 := by
      rintro b (hb | hb) rfl
      · exact not_mem_01_gaussLangSeqE13E kseq n hb
      · exact not_mem_11_gaussLangSeqE13E kseq n hb
    have hb1 := hb_ne1 b₁ h₁; have hb2 := hb_ne1 b₂ h₂
    have h02 : [0, 2] ∈ gaussLangSeqE13E kseq n := mem_02_gaussLangSeqE13E kseq n
    rcases Nat.eq_zero_or_pos (kseq n) with hk0 | hkpos
    · have h00 : [0, 0] ∉ gaussLangSeqE13E kseq n := by rw [mem_00_gaussLangSeqE13E_iff]; omega
      have h12 : [1, 2] ∈ gaussLangSeqE13E kseq n := (mem_12_gaussLangSeqE13E_iff kseq n).2 hk0
      rcases fin3_cases b₁ with rfl | rfl | rfl <;> rcases fin3_cases b₂ with rfl | rfl | rfl <;>
        (try exact absurd rfl hb1) <;> (try exact absurd rfl hb2)
      · exact Or.inr ⟨h₁.resolve_left h00, h₂.resolve_left h00⟩
      · exact Or.inr ⟨h₁.resolve_left h00, h12⟩
      · exact Or.inr ⟨h12, h₂.resolve_left h00⟩
      · exact Or.inl ⟨h02, h02⟩
    · have h00 : [0, 0] ∈ gaussLangSeqE13E kseq n := (mem_00_gaussLangSeqE13E_iff kseq n).2 hkpos
      have h0b : ∀ {b}, b ≠ 1 → [0] ++ ([] : Word3) ++ [b] ∈ gaussLangSeqE13E kseq n :=
        fun {b} hb ↦ by
          rcases fin3_cases b with rfl | rfl | rfl <;> [exact h00; exact absurd rfl hb; exact h02]
      exact Or.inl ⟨h0b hb1, h0b hb2⟩
  | succ N ih =>
    intro vt hvt kseq n b₁ b₂ h₁ h₂
    have not_gt : ∀ {r} (tail : Word3), kseq n < r →
        [0] ++ List.replicate r 0 ++ tail ∉ gaussLangSeqE13E kseq n := fun {r} tail hgt h ↦ by
      have hpre : List.replicate (kseq n + 2) (0 : Fin 3) <+: [0] ++ List.replicate r 0 ++ tail :=
        ⟨List.replicate (r - (kseq n + 1)) 0 ++ tail, by
          rw [show [0] ++ List.replicate r (0 : Fin 3) ++ tail =
              List.replicate (r + 1) 0 ++ tail from by rw [List.replicate_succ]; rfl,
            ← List.append_assoc, ← List.replicate_add,
            show kseq n + 2 + (r - (kseq n + 1)) = r + 1 by omega]⟩
      have := rep0_mem_gaussLangSeqE13E_iff.1 ((gaussLangSeqE13E kseq n).isPrefix_mem hpre h)
      omega
    by_cases hnz : (1 : Fin 3) ∈ vt ∨ (2 : Fin 3) ∈ vt
    · obtain ⟨z, vt', x, hz, hx, rfl⟩ := split_first_nz hnz
      obtain ⟨r, rfl⟩ : ∃ r, z = List.replicate r 0 := ⟨z.length, only_zero_eq_rep hz⟩
      have hx_ne1 : x ≠ 1 := by
        rintro rfl; rcases h₁ with h1 | h1
        · exact not_mem_01_gaussLangSeqE13E kseq n ((gaussLangSeqE13E kseq n).isFactor_mem
            ⟨List.replicate r 0, vt' ++ [b₁], by
              simp only [← List.append_assoc]
              rw [show ([0] : Word3) ++ List.replicate r 0 = List.replicate r 0 ++ [0] from by
                rw [← List.replicate_succ', List.replicate_succ]; rfl]
              simp [List.append_assoc]⟩ h1)
        · cases r with
          | zero => exact not_mem_11_gaussLangSeqE13E kseq n ((gaussLangSeqE13E kseq n).isPrefix_mem
              ⟨vt' ++ [b₁], by simp⟩ h1)
          | succ r =>
            exact not_mem_01_gaussLangSeqE13E kseq n ((gaussLangSeqE13E kseq n).isFactor_mem
              ⟨[1] ++ List.replicate r 0, vt' ++ [b₁], by
                rw [List.replicate_succ']; simp [List.append_assoc]⟩ h1)
      obtain rfl : x = 2 := by
        rcases fin3_cases x with rfl | rfl | rfl <;> [exact absurd rfl hx;
          exact absurd rfl hx_ne1; rfl]
      rcases lt_trichotomy r (kseq n) with hlt | rfl | hgt
      · have hnot : ∀ b, [1] ++ (List.replicate r 0 ++ [2] ++ vt') ++ [b] ∉
            gaussLangSeqE13E kseq n := fun b hmem ↦
          not_mem_102_lt hlt ((gaussLangSeqE13E kseq n).isPrefix_mem
            ⟨vt' ++ [b], by simp [List.append_assoc]⟩ hmem)
        exact Or.inl ⟨h₁.resolve_right (hnot b₁), h₂.resolve_right (hnot b₂)⟩
      · obtain ⟨u', q', hsw'⟩ := vt_subst_tail_of_rep02 h₁
        obtain ⟨v_mid, rem, _, hrem, _, hv_eq⟩ := pref_sw_only_zero_rem hsw'
        have hv_len : v_mid.length ≤ N := by
          have h1 : vt'.length ≤ N := by simp at hvt; omega
          have h2 : (substWord (gaussSubstE13E (kseq n)) v_mid).length ≤ vt'.length := by
            rw [hv_eq, List.length_append]; omega
          exact (le_length_sw_e13e (kseq n) v_mid).trans (h2.trans h1)
        have split_b : ∀ {b : Fin 3},
            ([0] ++ (List.replicate (kseq n) 0 ++ [2] ++ vt') ++ [b] ∈ gaussLangSeqE13E kseq n ∨
              [1] ++ (List.replicate (kseq n) 0 ++ [2] ++ vt') ++ [b] ∈ gaussLangSeqE13E kseq n) →
            ∃ d : Fin 3, (rem ++ [b]) <+: gaussSubstE13E (kseq n) d ∧
              ([0] ++ v_mid ++ [d] ∈ gaussLangSeqE13E kseq (n + 1) ∨
                [1] ++ v_mid ++ [d] ∈ gaussLangSeqE13E kseq (n + 1)) := by
          intro b hb; rcases hb with h0 | h1
          · rw [hv_eq] at h0
            obtain ⟨d, hpre, hd⟩ := (zero_rep02_sw_iff hrem).1
              (by simpa [List.append_assoc] using h0)
            exact ⟨d, hpre, Or.inl hd⟩
          · rw [hv_eq] at h1
            obtain ⟨d, hpre, hd⟩ := (one_rep02_sw_iff hrem).1
              (by simpa [List.append_assoc] using h1)
            exact ⟨d, hpre, Or.inr hd⟩
        obtain ⟨d₁, hd1_pre, hd1_mem⟩ := split_b h₁
        obtain ⟨d₂, hd2_pre, hd2_mem⟩ := split_b h₂
        rcases ih v_mid hv_len kseq (n + 1) d₁ d₂ hd1_mem hd2_mem with ⟨hL1, hL2⟩ | ⟨hL1, hL2⟩
        · exact Or.inl ⟨by rw [hv_eq]; simpa [List.append_assoc] using
              (zero_rep02_sw_iff hrem).2 ⟨d₁, hd1_pre, hL1⟩,
            by rw [hv_eq]; simpa [List.append_assoc] using
              (zero_rep02_sw_iff hrem).2 ⟨d₂, hd2_pre, hL2⟩⟩
        · exact Or.inr ⟨by rw [hv_eq]; simpa [List.append_assoc] using
              (one_rep02_sw_iff hrem).2 ⟨d₁, hd1_pre, hL1⟩,
            by rw [hv_eq]; simpa [List.append_assoc] using
              (one_rep02_sw_iff hrem).2 ⟨d₂, hd2_pre, hL2⟩⟩
      · have hnot : ∀ b, [0] ++ (List.replicate r 0 ++ [2] ++ vt') ++ [b] ∉
            gaussLangSeqE13E kseq n := fun b hmem ↦
          not_gt ([2] ++ vt' ++ [b]) hgt (by simpa [List.append_assoc] using hmem)
        exact Or.inr ⟨h₁.resolve_left (hnot b₁), h₂.resolve_left (hnot b₂)⟩
    · have hzero : ∀ y ∈ vt, y = 0 := fun y hy ↦ by
        rcases fin3_cases y with rfl | rfl | rfl <;> [rfl; exact absurd (Or.inl hy) hnz;
          exact absurd (Or.inr hy) hnz]
      obtain ⟨r, rfl⟩ : ∃ r, vt = List.replicate r 0 := ⟨vt.length, only_zero_eq_rep hzero⟩
      have hb_ne1 : ∀ b, ([0] ++ List.replicate r 0 ++ [b] ∈ gaussLangSeqE13E kseq n ∨
          [1] ++ List.replicate r 0 ++ [b] ∈ gaussLangSeqE13E kseq n) → b ≠ 1 := by
        rintro b (hb | hb) rfl
        · have hb' : List.replicate r (0 : Fin 3) ++ [0, 1] ∈ gaussLangSeqE13E kseq n := by
            rw [show ([0] : Word3) ++ List.replicate r 0 = List.replicate r 0 ++ [0] from by
              rw [← List.replicate_succ', List.replicate_succ]; rfl, List.append_assoc] at hb
            exact hb
          exact not_mem_01_gaussLangSeqE13E kseq n ((gaussLangSeqE13E kseq n).append_left_mem hb')
        · cases r with
          | zero => exact not_mem_11_gaussLangSeqE13E kseq n hb
          | succ r =>
            have hb' : ([1] ++ List.replicate r 0) ++ [0, 1] ∈ gaussLangSeqE13E kseq n := by
              rw [List.replicate_succ', ← List.append_assoc [1],
                List.append_assoc ([1] ++ List.replicate r 0)] at hb
              exact hb
            exact not_mem_01_gaussLangSeqE13E kseq n
              ((gaussLangSeqE13E kseq n).append_left_mem hb')
      have hb1 := hb_ne1 b₁ h₁; have hb2 := hb_ne1 b₂ h₂
      have mem_r02 : r ≤ kseq n →
          [0] ++ List.replicate r 0 ++ [2] ∈ gaussLangSeqE13E kseq n := fun hm ↦
        (gaussLangSeqE13E kseq n).isSuffix_mem ⟨List.replicate (kseq n - r) 0, by
          rw [show [0] ++ List.replicate r (0 : Fin 3) ++ [2] =
              List.replicate (r + 1) 0 ++ [2] from by rw [List.replicate_succ]; rfl,
            ← List.append_assoc, ← List.replicate_add,
            show kseq n - r + (r + 1) = kseq n + 1 by omega]⟩
          (by simpa [substWord_singleton, gaussSubstE13E_apply] using
            gaussLangSeqE13E_succ_subst (letter_mem_gaussLangSeqE13E kseq (n + 1) 0))
      rcases lt_trichotomy r (kseq n) with hlt | rfl | hgt
      · have mem_lt : ∀ {b}, b ≠ 1 →
            [0] ++ List.replicate r 0 ++ [b] ∈ gaussLangSeqE13E kseq n := fun {b} hb ↦ by
          rcases fin3_cases b with rfl | rfl | rfl
          · rw [show [0] ++ List.replicate r (0 : Fin 3) ++ [0] = List.replicate (r + 2) 0 by
              rw [List.replicate_succ, List.replicate_succ']; simp,
              rep0_mem_gaussLangSeqE13E_iff]; omega
          · exact absurd rfl hb
          · exact mem_r02 hlt.le
        exact Or.inl ⟨mem_lt hb1, mem_lt hb2⟩
      · have h0_not : [0] ++ List.replicate (kseq n) 0 ++ [0] ∉
            gaussLangSeqE13E kseq n := fun h ↦ by
          rw [show [0] ++ List.replicate (kseq n) (0 : Fin 3) ++ [0] =
              List.replicate (kseq n + 2) 0 by
            rw [List.replicate_succ, List.replicate_succ']; simp,
            rep0_mem_gaussLangSeqE13E_iff] at h
          omega
        have h12 : [1] ++ List.replicate (kseq n) 0 ++ [2] ∈ gaussLangSeqE13E kseq n := by
          have hsub := gaussLangSeqE13E_succ_subst (mem_21_gaussLangSeqE13E kseq (n + 1))
          simpa [substWord_cons, substWord_nil, gaussSubstE13E_apply, List.append_assoc] using hsub
        rcases fin3_cases b₁ with rfl | rfl | rfl <;> rcases fin3_cases b₂ with rfl | rfl | rfl <;>
          (try exact absurd rfl hb1) <;> (try exact absurd rfl hb2)
        · exact Or.inr ⟨h₁.resolve_left h0_not, h₂.resolve_left h0_not⟩
        · exact Or.inr ⟨h₁.resolve_left h0_not, h12⟩
        · exact Or.inr ⟨h12, h₂.resolve_left h0_not⟩
        · exact Or.inl ⟨mem_r02 le_rfl, mem_r02 le_rfl⟩
      · exact Or.inr ⟨h₁.resolve_left (not_gt [b₁] hgt), h₂.resolve_left (not_gt [b₂] hgt)⟩

/-- Left-extension disambiguation for `(e, 13, e)`: if extensions by `b₁` and `b₂` each admit
either `0` or `1` on the left of `vt`, they both admit the same left letter. -/
theorem ante_ambig_nested_e13e (kseq : ℕ → ℕ) (n : ℕ) (vt : Word3) (b₁ b₂ : Fin 3)
    (h₁ : [0] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n ∨
      [1] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n)
    (h₂ : [0] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n ∨
      [1] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n) :
    ([0] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n ∧
      [0] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n) ∨
    ([1] ++ vt ++ [b₁] ∈ gaussLangSeqE13E kseq n ∧
      [1] ++ vt ++ [b₂] ∈ gaussLangSeqE13E kseq n) :=
  ante_ambig_nested vt.length vt le_rfl kseq n b₁ b₂ h₁ h₂

end Papers.arxiv_2410_02032

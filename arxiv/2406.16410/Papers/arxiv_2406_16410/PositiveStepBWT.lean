module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Lapointe, Nathan Plourde-Hébert,
   "Perfectly Clustering Words and Iterated Palindromes over a Ternary Alphabet",
   arXiv:2406.16410, https://arxiv.org/abs/2406.16410v1, DOI:
   https://doi.org/10.4204/EPTCS.403.28. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BurrowsWheeler
public import PaperLib.Combinatorics.Words.Lyndon
public import PaperLib.Combinatorics.Words.Palindrome
public import PaperLib.Combinatorics.Words.PalindromicBWT
public import PaperLib.Combinatorics.Words.PalindromicClosure
public import Papers.arxiv_2406_16410.Basic
public import Papers.arxiv_2406_16410.FreeGroupMorphisms
public import Papers.arxiv_2406_16410.TwoFactors

/-!
# Positive-Step Palindrome, Lyndon, and BWT Invariance

This module proves how the positive-word realizations `stepLamB` (on `twoFactorSet1` words starting
with `letA` and ending with `letC`) and `stepRhoB` (dualized via `omegaWord` on `twoFactorSet3`
words) preserve and reflect `Palindrome`, `IsTwoPalindrome`, `pclSet`, `IsLyndon`, and
`IsPerfectlyClustering`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16410

private lemma fin3_val_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)
private lemma fin3_decide :
    ((0 : Fin 3) = 1 ↔ False) ∧ ((0 : Fin 3) = 2 ↔ False) ∧ ((1 : Fin 3) = 0 ↔ False) ∧
    ((1 : Fin 3) = 2 ↔ False) ∧ ((2 : Fin 3) = 0 ↔ False) ∧ ((2 : Fin 3) = 1 ↔ False) := by decide
private lemma not_infix_of_subset {w u : List (Fin 3)} {S : Finset (List (Fin 3))}
    (hsub : factK 2 w ⊆ S) (hlen : u.length = 2) (hmem : u ∉ S) : ¬ u <:+: w :=
  fun h ↦ hmem (hsub (mem_factK_iff.mpr ⟨h, hlen⟩))
private lemma factK_two_sub_of_infix {u w : List (Fin 3)} {S : Finset (List (Fin 3))}
    (h : u <:+: w) (hs : factK 2 w ⊆ S) : factK 2 u ⊆ S :=
  fun _ hv ↦ hs (mem_factK_iff.mpr ⟨(mem_factK_iff.mp hv).1.trans h, (mem_factK_iff.mp hv).2⟩)
private lemma not_infix_append_left {α : Type*} {p u v : List α} (h : ¬ p <:+: u ++ v) :
    ¬ p <:+: u := fun hu ↦ h (hu.trans (List.prefix_append u v).isInfix)
private lemma not_infix_append_right {α : Type*} {p u v : List α} (h : ¬ p <:+: u ++ v) :
    ¬ p <:+: v := fun hv ↦ h (hv.trans (List.suffix_append u v).isInfix)
private lemma head_ne_of_not_pair {x y : Fin 3} {s : List (Fin 3)}
    (h : ¬ [x, y] <:+: x :: s) : s.head? ≠ some y := fun hs ↦
  let ⟨t, ht⟩ := List.head?_eq_some_iff.mp hs; h ⟨[], t, by simp [ht]⟩
private lemma not_infix_of_append_single {α : Type*} {x y z : α} {w : List α}
    (hxy : ¬ [x, y] <:+: w) (hyz : y ≠ z) : ¬ [x, y] <:+: w ++ [z] := by
  rintro ⟨s, t, hst⟩; cases t using List.reverseRecOn with
  | nil => exact hyz (Option.some.inj (by simpa using congrArg List.getLast? hst))
  | append_singleton t' e =>
    have h := congrArg List.dropLast
      (show (s ++ [x, y] ++ t') ++ [e] = w ++ [z] by simpa [List.append_assoc] using hst)
    simp only [List.dropLast_concat] at h; exact hxy ⟨s, t', h⟩
private lemma not_infix_append_02 {x : Fin 3} {r : List (Fin 3)} (hx : x ≠ letA)
    (h : ¬ [x, letC] <:+: r ++ [letA]) : ¬ [x, letC] <:+: r ++ [letA, letC] := by
  rintro ⟨a, b, hab⟩; cases b using List.reverseRecOn with
  | nil =>
    have hd := congrArg List.dropLast
      (show (a ++ [x]) ++ [letC] = (r ++ [letA]) ++ [letC] by simpa [List.append_assoc] using hab)
    simp only [List.dropLast_concat] at hd
    exact hx (Option.some.inj (by simpa using congrArg List.getLast? hd))
  | append_singleton b' e =>
    have hd := congrArg List.dropLast
      (show (a ++ [x, letC] ++ b') ++ [e] = (r ++ [letA]) ++ [letC] by
        simpa [List.append_assoc] using hab)
    simp only [List.dropLast_concat] at hd; exact h ⟨a, b', hd⟩
private lemma not_mem_s1_00 : [letA, letA] ∉ twoFactorSet1 := by rw [twoFactorSet1_def]; decide
private lemma not_mem_s1_12 : [letB, letC] ∉ twoFactorSet1 := by rw [twoFactorSet1_def]; decide
private lemma not_mem_s1_21 : [letC, letB] ∉ twoFactorSet1 := by rw [twoFactorSet1_def]; decide
private lemma not_mem_s1_22 : [letC, letC] ∉ twoFactorSet1 := by rw [twoFactorSet1_def]; decide

private lemma stepLamB_head?_of_no00 : ∀ {w : List (Fin 3)}, ¬ [letA, letA] <:+: w →
    (stepLamB w).head? = w.head?
  | [], _ => by simp
  | [_], _ => by simp [stepLamB_singleton]
  | x :: y :: s, h00 => by
    rcases fin3_val_cases x with rfl | rfl | rfl <;> rcases fin3_val_cases y with rfl | rfl | rfl
    · exact absurd ⟨[], s, rfl⟩ h00
    all_goals simp

private lemma stepLamB_append_of_no00 : ∀ {u v : List (Fin 3)}, v ≠ [] →
    ¬ [letA, letA] <:+: u ++ v → (u.getLast? ≠ some 0 ∨ v.head? ≠ some 1) →
    stepLamB (u ++ v) = stepLamB u ++ stepLamB v
  | _, [], hv, _, _ => absurd rfl hv
  | [], _ :: _, _, _, _ => by simp
  | [x], b :: t, _, h00, hbd => by
    rcases fin3_val_cases x with rfl | rfl | rfl
    · rcases fin3_val_cases b with rfl | rfl | rfl
      · exact absurd ⟨[], t, rfl⟩ h00
      · exact absurd (Or.elim hbd (· rfl) (· rfl)) False.elim
      · simp
    all_goals simp [stepLamB_singleton]
  | x :: y :: s, b :: v', hv, h00, hbd => by
    rcases fin3_val_cases x with rfl | rfl | rfl
    · rcases fin3_val_cases y with rfl | rfl | rfl
      · exact absurd ⟨[], s ++ b :: v', rfl⟩ h00
      · simp only [List.cons_append, stepLamB_cons_zero_one]
        rw [stepLamB_append_of_no00 hv (not_infix_append_right (u := [0, 1]) h00)
          (by cases s with | nil => left; simp | cons _ _ => simpa using hbd)]
      · rw [List.cons_append, List.cons_append, stepLamB_cons_zero_two, stepLamB_cons_zero_two,
          ← List.cons_append, stepLamB_append_of_no00 hv
            (not_infix_append_right (u := [0]) h00) (by simpa using hbd)]; simp
    all_goals
      (try rw [List.cons_append, stepLamB_cons_one, stepLamB_cons_one])
      (try rw [List.cons_append, stepLamB_cons_two, stepLamB_cons_two])
      rw [stepLamB_append_of_no00 hv (not_infix_append_right (u := [_]) h00) (by simpa using hbd)]
      simp
termination_by u => u.length

private lemma infix_of_infix_stepLamB_no00 : ∀ {w : List (Fin 3)} {a b : Fin 3}, a ≠ 0 →
    ¬ [letA, letA] <:+: w → [a, b] <:+: stepLamB w → [a, b] <:+: w
  | [], _, _, _, _, h => by simp at h
  | [_], _, _, _, _, h => by rwa [stepLamB_singleton] at h
  | x :: y :: s, a, b, ha, h00, h => by
    rcases fin3_val_cases x with rfl | rfl | rfl
    · rcases fin3_val_cases y with rfl | rfl | rfl
      · exact absurd ⟨[], s, rfl⟩ h00
      all_goals
        (try rw [stepLamB_cons_zero_one] at h); (try rw [stepLamB_cons_zero_two] at h)
        rcases h with ⟨p, q, hpq⟩; cases p with
        | nil =>
          simp only [List.nil_append, List.cons_append,
            List.cons.injEq] at hpq; exact absurd hpq.1 ha
        | cons _ p' =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          first
          | exact (infix_of_infix_stepLamB_no00 ha (not_infix_append_right (u := [0, 1]) h00)
              ⟨p', q, hpq.2⟩).trans ⟨[0, 1], [], List.append_nil _⟩
          | exact (infix_of_infix_stepLamB_no00 ha (not_infix_append_right (u := [0]) h00)
              ⟨p', q, hpq.2⟩).trans (List.suffix_cons 0 _).isInfix
    all_goals
      (try rw [stepLamB_cons_one] at h); (try rw [stepLamB_cons_two] at h)
      rcases h with ⟨p, q, hpq⟩; cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
        have hhd := congrArg List.head? hpq.2.symm
        rw [stepLamB_head?_of_no00 (not_infix_append_right (u := [_]) h00)] at hhd
        cases hhd; exact ⟨[], s, by simp [hpq.1]⟩
      | cons _ p' =>
        simp only [List.cons_append, List.cons.injEq] at hpq
        exact (infix_of_infix_stepLamB_no00 ha (not_infix_append_right (u := [_]) h00)
          ⟨p', q, hpq.2⟩).trans (List.suffix_cons _ _).isInfix
termination_by w => w.length

private lemma not_infix_s1_stepLamB {w : List (Fin 3)} (hs1 : factK 2 w ⊆ twoFactorSet1)
    {a b : Fin 3} (ha : a ≠ 0) (hm : [a, b] ∉ twoFactorSet1) : ¬ [a, b] <:+: stepLamB w :=
  mt (infix_of_infix_stepLamB_no00 ha (not_infix_of_subset hs1 rfl not_mem_s1_00))
    (not_infix_of_subset hs1 rfl hm)

private lemma stepInvLamB_append_of_fg {u v : List (Fin 3)}
    (hu_head : u.head? ≠ some letC) (hv_head : v.head? ≠ some letC)
    (h12 : ¬ [letB, letC] <:+: u ++ v) (h22 : ¬ [letC, letC] <:+: u ++ v) :
    stepInvLamB (u ++ v) = stepInvLamB u ++ stepInvLamB v := by
  have huv_head : (u ++ v).head? ≠ some letC := by
    cases u with | nil => simpa using hv_head | cons _ _ => simpa using hu_head
  apply wordToFreeGroup_injective
  rw [wordToFreeGroup_append, wordToFreeGroup_stepInvLamB huv_head h12 h22,
    wordToFreeGroup_stepInvLamB hu_head (not_infix_append_left h12) (not_infix_append_left h22),
    wordToFreeGroup_stepInvLamB hv_head (not_infix_append_right h12) (not_infix_append_right h22),
    wordToFreeGroup_append, map_mul]

private lemma pal_head_last {α : Type*} {p : List α} (hp : p.Palindrome) :
    p.head? = p.getLast? := by rw [← List.head?_reverse, hp.reverse_eq]
private lemma last_of_pal_head {p : List (Fin 3)} {a : Fin 3} (hp : p.Palindrome)
    (h : p.head? = some a) : ∃ r, p = r ++ [a] :=
  List.getLast?_eq_some_iff.mp ((pal_head_last hp).symm.trans h)
private lemma two_pal_ends_of_head_last {u p₁ p₂ : List (Fin 3)}
    (hu_head : u.head? = some letA) (hu_last : u.getLast? = some letC)
    (hup : u = p₁ ++ p₂) (hp₁ : p₁.Palindrome) (hp₂ : p₂.Palindrome) :
    p₁.head? = some letA ∧ p₁.getLast? = some letA ∧ p₂.head? = some letC := by
  have h1 : p₁ ≠ [] := by
    rintro rfl; have h := (pal_head_last hp₂).symm.trans (by simpa [hup] using hu_head)
    rw [show p₂.getLast? = some letC by simpa [hup] using hu_last] at h; cases h
  have h2 : p₂ ≠ [] := by
    rintro rfl; have h := (pal_head_last hp₁).symm.trans (by simpa [hup] using hu_head)
    rw [show p₁.getLast? = some letC by simpa [hup] using hu_last] at h; cases h
  have hp1h : p₁.head? = some letA := by rwa [hup, List.head?_append_of_ne_nil _ h1] at hu_head
  refine ⟨hp1h, (pal_head_last hp₁).symm.trans hp1h, ?_⟩
  rw [pal_head_last hp₂, ← List.getLast?_append_of_ne_nil p₁ h2, ← hup, hu_last]
private lemma mem_pclSet_mk {w π₁ π₂ : List (Fin 3)} (htp : w.IsTwoPalindrome)
    (h1 : π₁.Palindrome) (h2 : π₂.Palindrome)
    (hs : w = [letA] ++ π₁ ++ [letB] ++ π₂ ++ [letC]) : w ∈ pclSet :=
  mem_pclSet_iff.mpr ⟨htp, hasPalindromicSpecialFactorization_iff.mpr
    ⟨π₁, π₂, isPalindromicSpecialFactorization_iff.mpr ⟨h1, h2, isSpecialFactorization_iff.mpr hs⟩⟩⟩
private lemma isTwoPalindrome_of_stepInvLamB {u w : List (Fin 3)} (hw : stepInvLamB u = w)
    (htp : u.IsTwoPalindrome) (hh : u.head? = some letA) (hl : u.getLast? = some letC)
    (h12 : ¬ [letB, letC] <:+: u) (h22 : ¬ [letC, letC] <:+: u) : w.IsTwoPalindrome := by
  rcases List.isTwoPalindrome_iff.mp htp with ⟨p₁, p₂, hp₁, hp₂, hup⟩
  obtain ⟨-, hp₁_l, hp₂_h⟩ := two_pal_ends_of_head_last hh hl hup hp₁ hp₂
  rw [← hw]; exact isTwoPalindrome_stepInvLamB hup hp₁ hp₂ hp₁_l hp₂_h (by rw [hh]; decide) h12 h22

/-! ### Section 1: Free-group palindrome preservation and `pclSet` step lemmas -/

section PalindromeAndPclSet

/-- Conjugation identity for $\lambda_b$: $(\lambda_b(g))^R = b^{-1} \lambda_b(g^R) b$ in
`MulOpposite`. -/
theorem revFreeGroup_lambdaB (g : FreeGroup (Fin 3)) :
    revFreeGroup (lambdaB g) = MulOpposite.op (FreeGroup.of letB) *
      MulOpposite.op (lambdaB (revFreeGroup g).unop) *
        (MulOpposite.op (FreeGroup.of letB))⁻¹ := by
  have hhom : revFreeGroup.toMonoidHom.comp lambdaB.toMonoidHom =
      { toFun := fun z ↦ MulOpposite.op (FreeGroup.of letB) *
          MulOpposite.op (lambdaB (revFreeGroup z).unop) * (MulOpposite.op (FreeGroup.of letB))⁻¹
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp [MulOpposite.op_mul, mul_assoc] } := by
    apply FreeGroup.ext_hom; intro x
    rcases fin3_cases x with rfl | rfl | rfl <;>
      simp [fin3_decide, mul_assoc, ← MulOpposite.op_inv, ← MulOpposite.op_mul]
  exact DFunLike.congr_fun hhom g

private lemma palindrome_stepLamB_append_one {q : List (Fin 3)} (hq : q.Palindrome)
    (hq_head : q.head? ≠ some letC) (h00 : ¬ [letA, letA] <:+: q)
    (h12 : ¬ [letB, letC] <:+: q) (h22 : ¬ [letC, letC] <:+: q) :
    (stepLamB (q ++ [letB])).Palindrome := by
  have hhead : (q ++ [letB]).head? ≠ some letC := by
    cases q with | nil => decide | cons _ _ => simpa using hq_head
  have hfg : wordToFreeGroup (stepLamB (q ++ [letB])) =
      lambdaB (wordToFreeGroup q) * FreeGroup.of letB := by
    rw [wordToFreeGroup_stepLamB (not_infix_of_append_single h00 (by decide))
      (not_infix_of_append_single h12 (by decide)) (not_infix_of_append_single h22 (by decide))
      hhead (by simp), wordToFreeGroup_append, wordToFreeGroup_singleton, map_mul,
      lambdaB_apply_of]; simp
  rw [← revFreeGroup_eq_op_iff, hfg, map_mul, revFreeGroup_lambdaB, revFreeGroup_apply_of,
    revFreeGroup_eq_op_iff.mpr hq, MulOpposite.unop_op]
  simp only [mul_assoc, inv_mul_cancel, mul_one]; rw [← MulOpposite.op_mul]

/-- `stepLamB` preserves palindromes beginning (and ending) with `letA` under `S1` constraints. -/
theorem palindrome_stepLamB_of_ends_zero {p : List (Fin 3)} (hp : p.Palindrome)
    (hp_head : p.head? = some letA) (h00 : ¬ [letA, letA] <:+: p)
    (h12 : ¬ [letB, letC] <:+: p) (h22 : ¬ [letC, letC] <:+: p) :
    (stepLamB p).Palindrome := by
  obtain ⟨q, rfl⟩ := last_of_pal_head hp hp_head
  have hq_last : q.getLast? ≠ some letA := fun h ↦ by
    obtain ⟨q', rfl⟩ := List.getLast?_eq_some_iff.mp h
    exact h00 ⟨q', [], by simp [List.append_assoc]⟩
  have heq : stepLamB ((q ++ [letA]) ++ [letB]) = stepLamB (q ++ [letA]) := by
    rw [List.append_assoc, show [letA] ++ [letB] = [0, 1] from rfl,
      stepLamB_append_of_no00 (by simp)
        (by simpa [List.append_assoc] using not_infix_of_append_single h00 (by decide))
        (Or.inl hq_last), stepLamB_append_of_no00 (by simp) h00 (Or.inr (by decide))]; simp
  rw [← heq]; exact palindrome_stepLamB_append_one hp (by rw [hp_head]; decide) h00 h12 h22

/-- `stepLamB` preserves palindromes beginning (and ending) with `letC` under `S1` constraints. -/
theorem palindrome_stepLamB_of_ends_two {p : List (Fin 3)} (hp : p.Palindrome)
    (hp_head : p.head? = some letC) (h00 : ¬ [letA, letA] <:+: p)
    (h12 : ¬ [letB, letC] <:+: p) (h22 : ¬ [letC, letC] <:+: p) :
    (stepLamB p).Palindrome := by
  obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hp_head
  cases q with
  | nil => simpa [stepLamB_singleton] using List.Palindrome.singleton letC
  | cons y s =>
    have hy2 : y ≠ letC := fun h ↦ h22 ⟨[], s, h ▸ rfl⟩
    have hq_last : (y :: s).getLast? = some letC := by
      simpa using (pal_head_last hp).symm.trans rfl
    have hfg : wordToFreeGroup (stepLamB (letC :: y :: s)) =
        (FreeGroup.of letB)⁻¹ * lambdaB (wordToFreeGroup (letC :: y :: s)) := by
      rw [stepLamB_cons_two, wordToFreeGroup_cons,
        wordToFreeGroup_stepLamB (not_infix_append_right (u := [letC]) h00)
          (not_infix_append_right (u := [letC]) h12) (not_infix_append_right (u := [letC]) h22)
          (by simpa using hy2) (by rw [hq_last]; decide),
        wordToFreeGroup_cons, map_mul, lambdaB_apply_of]; simp [fin3_decide, mul_assoc]
    rw [← revFreeGroup_eq_op_iff, hfg, map_mul, map_inv, revFreeGroup_apply_of,
      revFreeGroup_lambdaB, revFreeGroup_eq_op_iff.mpr hp, MulOpposite.unop_op]
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
    rw [← MulOpposite.op_inv, ← MulOpposite.op_mul]

/-- `stepLamB` preserves `IsTwoPalindrome` on `twoFactorSet1` words starting with `letA` and
ending with `letC`. -/
theorem isTwoPalindrome_stepLamB_of_s1 {w : List (Fin 3)} (hw : w.IsTwoPalindrome)
    (hw_head : w.head? = some letA) (hw_last : w.getLast? = some letC)
    (hs1 : factK 2 w ⊆ twoFactorSet1) : (stepLamB w).IsTwoPalindrome := by
  have h00 := not_infix_of_subset hs1 rfl not_mem_s1_00
  have h12 := not_infix_of_subset hs1 rfl not_mem_s1_12
  have h22 := not_infix_of_subset hs1 rfl not_mem_s1_22
  rcases List.isTwoPalindrome_iff.mp hw with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
  obtain ⟨hp₁_h, -, hp₂_h⟩ := two_pal_ends_of_head_last hw_head hw_last rfl hp₁ hp₂
  rw [stepLamB_append_of_no00 (by rintro rfl; simp at hp₂_h) h00 (Or.inr (by rw [hp₂_h]; decide))]
  exact List.isTwoPalindrome_iff.mpr ⟨stepLamB p₁, stepLamB p₂,
    palindrome_stepLamB_of_ends_zero hp₁ hp₁_h (not_infix_append_left h00)
      (not_infix_append_left h12) (not_infix_append_left h22),
    palindrome_stepLamB_of_ends_two hp₂ hp₂_h (not_infix_append_right h00)
      (not_infix_append_right h12) (not_infix_append_right h22), rfl⟩

private lemma infix_zero_one_of_head_ne : ∀ {w : List (Fin 3)}, w.head? ≠ some letB →
    letB ∈ w → ¬ [letC, letB] <:+: w → [letA, letB] <:+: w
  | [], _, h1, _ => by simp at h1
  | [_], hh, h1, _ => absurd (by simp [(List.mem_singleton.mp h1).symm]) hh
  | x :: y :: t, hh, h1, h21 => by
    have hx1 : x ≠ letB := by simpa using hh
    by_cases hy1 : y = letB
    · subst hy1; rcases fin3_cases x with rfl | rfl | rfl
      · exact ⟨[], t, rfl⟩
      · exact absurd rfl hx1
      · exact absurd ⟨[], t, rfl⟩ h21
    · exact (infix_zero_one_of_head_ne (by simpa using hy1)
        ((List.mem_cons.mp h1).resolve_left (Ne.symm hx1))
        (not_infix_append_right (u := [x]) h21)).trans (List.suffix_cons x _).isInfix

/-- Under `twoFactorSet1`, `stepLamB` strictly shortens every word in `pclSet` and maps it either
into `pclSet` or into a two-letter central word `[letA] ++ m ++ [letC]` over `{letA, letC}`. -/
theorem stepLamB_mem_pclSet_or_twoLetterCentral {w : List (Fin 3)} (hw : w ∈ pclSet)
    (hs1 : factK 2 w ⊆ twoFactorSet1) :
    (stepLamB w).length < w.length ∧
      (stepLamB w ∈ pclSet ∨ ∃ m : List (Fin 3), m.Palindrome ∧
        (∀ z ∈ m, z = letA ∨ z = letC) ∧ stepLamB w = [letA] ++ m ++ [letC] ∧
        (stepLamB w).IsTwoPalindrome) := by
  have h00 := not_infix_of_subset hs1 rfl not_mem_s1_00
  have h12 := not_infix_of_subset hs1 rfl not_mem_s1_12
  have h21 := not_infix_of_subset hs1 rfl not_mem_s1_21
  have h22 := not_infix_of_subset hs1 rfl not_mem_s1_22
  rcases mem_pclSet_iff.mp hw with ⟨htp, hfac⟩
  rcases hasPalindromicSpecialFactorization_iff.mp hfac with ⟨π₁, π₂, hpfac⟩
  rcases isPalindromicSpecialFactorization_iff.mp hpfac with ⟨hπ₁, hπ₂, hspec⟩
  rw [isSpecialFactorization_iff] at hspec
  have hw_head : w.head? = some letA := by simp [hspec]
  have htp' := isTwoPalindrome_stepLamB_of_s1 htp hw_head (by rw [hspec, List.getLast?_concat]) hs1
  have hπ₂_sub : ∀ {p}, p <:+: π₂ → p <:+: w := fun h ↦
    h.trans ⟨[letA] ++ π₁ ++ [letB], [letC], by simp [hspec, List.append_assoc]⟩
  have hπ₂_pal : (stepLamB π₂).Palindrome := by
    cases π₂ with
    | nil => simp [List.Palindrome.nil]
    | cons x _ =>
      rcases fin3_cases x with rfl | rfl | rfl
      · exact palindrome_stepLamB_of_ends_zero hπ₂ rfl
          (mt hπ₂_sub h00) (mt hπ₂_sub h12) (mt hπ₂_sub h22)
      · obtain ⟨r, hr⟩ := last_of_pal_head hπ₂ rfl
        exact absurd ⟨[letA] ++ π₁ ++ [letB] ++ r, [], by simp [hspec, hr, List.append_assoc]⟩ h12
      · exact palindrome_stepLamB_of_ends_two hπ₂ rfl
          (mt hπ₂_sub h00) (mt hπ₂_sub h12) (mt hπ₂_sub h22)
  have hstep_π₂ : stepLamB (π₂ ++ [letC]) = stepLamB π₂ ++ [letC] := by
    rw [stepLamB_append_of_no00 (by simp)
      (not_infix_append_right (u := [letA] ++ π₁ ++ [letB])
        (by simpa [hspec, List.append_assoc] using h00)) (Or.inr (by decide)), stepLamB_singleton]
  refine ⟨length_stepLamB_lt_of_infix
    (infix_zero_one_of_head_ne (by rw [hw_head]; decide) (by simp [hspec]) h21), ?_⟩
  cases π₁ with
  | nil =>
    have hw_eq : stepLamB w = [letA] ++ stepLamB π₂ ++ [letC] := by
      rw [show w = 0 :: 1 :: (π₂ ++ [letC]) by simp [hspec], stepLamB_cons_zero_one, hstep_π₂]; simp
    exact Or.inr ⟨stepLamB π₂, hπ₂_pal, List.mem_eq_or_eq_of_palindrome_of_isTwoPalindrome
      (by decide) hπ₂_pal (by simpa [hw_eq] using htp'), hw_eq, htp'⟩
  | cons x r =>
    have hx1 : x = letB := by
      rcases fin3_cases x with rfl | rfl | rfl
      · exact absurd ⟨[], r ++ [letB] ++ π₂ ++ [letC], by simp [hspec, List.append_assoc]⟩ h00
      · rfl
      · obtain ⟨s, hs⟩ := last_of_pal_head hπ₁ rfl
        exact absurd ⟨[letA] ++ s, π₂ ++ [letC], by simp [hspec, hs, List.append_assoc]⟩ h21
    subst hx1; cases r using List.reverseRecOn with
    | nil =>
      refine Or.inl (mem_pclSet_mk htp' List.Palindrome.nil hπ₂_pal ?_)
      rw [show w = 0 :: 1 :: 1 :: (π₂ ++ [letC]) by simp [hspec],
        stepLamB_cons_zero_one, stepLamB_cons_one, hstep_π₂]; simp
    | append_singleton q e =>
      have heq : e = letB := Option.some.inj (by
        have hl := (pal_head_last hπ₁).symm.trans rfl
        rwa [show letB :: (q ++ [e]) = (letB :: q) ++ [e] by rfl, List.getLast?_concat] at hl)
      subst heq
      have hq_pal : q.Palindrome := List.Palindrome.of_reverse_eq (List.append_cancel_right
        (List.cons.inj (by simpa [List.append_assoc] using hπ₁.reverse_eq :
          letB :: (q.reverse ++ [letB]) = letB :: (q ++ [letB]))).2)
      have hq_sub : ∀ {p}, p <:+: q → p <:+: w := fun h ↦
        h.trans ⟨[letA, letB], [letB, letB] ++ π₂ ++ [letC], by simp [hspec, List.append_assoc]⟩
      have hq_head : q.head? ≠ some letC := fun h ↦ let ⟨q', hq'⟩ := List.head?_eq_some_iff.mp h
        h12 ⟨[letA], q' ++ [letB, letB] ++ π₂ ++ [letC], by simp [hspec, hq', List.append_assoc]⟩
      refine Or.inl (mem_pclSet_mk htp' (palindrome_stepLamB_append_one hq_pal hq_head
        (mt hq_sub h00) (mt hq_sub h12) (mt hq_sub h22)) hπ₂_pal ?_)
      have h1 : w = 0 :: 1 :: ((q ++ [letB]) ++ (letB :: (π₂ ++ [letC]))) := by
        simp [hspec, List.append_assoc]
      have h00' : ¬ [letA, letA] <:+: [0, 1] ++ ((q ++ [letB]) ++ (letB :: (π₂ ++ [letC]))) := by
        rw [show [0, 1] ++ ((q ++ [letB]) ++ (letB :: (π₂ ++ [letC]))) = w from h1.symm]; exact h00
      rw [h1, stepLamB_cons_zero_one,
        stepLamB_append_of_no00 (by simp) (not_infix_append_right h00') (Or.inl (by simp)),
        stepLamB_cons_one, hstep_π₂]; simp [List.append_assoc]

/-- Right-inverse cancellation for `stepLamB` on `twoFactorSet1` words ending with `letC`. -/
theorem stepInvLamB_stepLamB_of_s1 {w : List (Fin 3)} (hw_last : w.getLast? = some letC)
    (hs1 : factK 2 w ⊆ twoFactorSet1) : stepInvLamB (stepLamB w) = w :=
  stepInvLamB_stepLamB (not_infix_of_subset hs1 rfl not_mem_s1_00)
    (not_infix_of_subset hs1 rfl not_mem_s1_12) (by rw [hw_last]; decide)

private lemma palindrome_stepInvLamB_drop_one {p : List (Fin 3)} (hp : p.Palindrome)
    (hp_head : p.head? = some letA) (h12 : ¬ [letB, letC] <:+: p)
    (h22 : ¬ [letC, letC] <:+: p) :
    ∃ q : List (Fin 3), q.Palindrome ∧ stepInvLamB (p ++ [letC]) = q ++ [letC] := by
  obtain ⟨r, rfl⟩ := last_of_pal_head hp hp_head; let q := stepInvLamB r ++ [letA]
  have hr_head : r.head? ≠ some letC := by
    cases r with | nil => simp | cons x _ =>
      have : x = letA := by simpa using hp_head
      simp [this, fin3_decide]
  have hfg_q : wordToFreeGroup q =
      rhoB (wordToFreeGroup (r ++ [letA])) * (FreeGroup.of letB)⁻¹ := by
    have hfg := congrArg wordToFreeGroup (show stepInvLamB (r ++ [letA]) = q ++ [letB] by
      rw [stepInvLamB_append_of_fg hr_head (by decide) h12 h22]; simp [q])
    rw [wordToFreeGroup_append, wordToFreeGroup_singleton,
      wordToFreeGroup_stepInvLamB (by rw [hp_head]; decide) h12 h22] at hfg
    exact eq_mul_inv_of_mul_eq hfg.symm
  refine ⟨q, by
    rw [← revFreeGroup_eq_op_iff, hfg_q, map_mul, map_inv, revFreeGroup_apply_of,
      revFreeGroup_rhoB, revFreeGroup_eq_op_iff.mpr hp, MulOpposite.unop_op]
    simp only [mul_assoc, mul_inv_cancel, mul_one]; rw [← MulOpposite.op_inv, ← MulOpposite.op_mul],
    ?_⟩
  rw [List.append_assoc, show [letA] ++ [letC] = [0, 2] from rfl,
    stepInvLamB_append_of_fg hr_head (by decide)
      (not_infix_append_02 (by decide) h12) (not_infix_append_02 (by decide) h22)]; simp [q]

private lemma palindrome_cons_one_stepInvLamB {p : List (Fin 3)} (hp : p.Palindrome)
    (hp_head : p.head? ≠ some letC) (h12 : ¬ [letB, letC] <:+: p)
    (h22 : ¬ [letC, letC] <:+: p) : (letB :: stepInvLamB p).Palindrome := by
  have hfg : wordToFreeGroup (letB :: stepInvLamB p) =
      FreeGroup.of letB * rhoB (wordToFreeGroup p) := by
    rw [wordToFreeGroup_cons, wordToFreeGroup_stepInvLamB hp_head h12 h22]
  rw [← revFreeGroup_eq_op_iff, hfg, map_mul, revFreeGroup_apply_of, revFreeGroup_rhoB,
    revFreeGroup_eq_op_iff.mpr hp, MulOpposite.unop_op]
  simp only [← mul_assoc, mul_inv_cancel, one_mul]; rw [← MulOpposite.op_mul]

/-- Lifting `stepLamB w ∈ pclSet` back to `w ∈ pclSet` on `twoFactorSet1` words. -/
theorem mem_pclSet_of_stepLamB_mem_pclSet {w : List (Fin 3)} (hw_last : w.getLast? = some letC)
    (hs1 : factK 2 w ⊆ twoFactorSet1) (hu : stepLamB w ∈ pclSet) : w ∈ pclSet := by
  set u := stepLamB w
  have hw_eq : stepInvLamB u = w := stepInvLamB_stepLamB_of_s1 hw_last hs1
  have hu12 : ¬ [letB, letC] <:+: u := not_infix_s1_stepLamB hs1 (by decide) not_mem_s1_12
  have hu21 : ¬ [letC, letB] <:+: u := not_infix_s1_stepLamB hs1 (by decide) not_mem_s1_21
  have hu22 : ¬ [letC, letC] <:+: u := not_infix_s1_stepLamB hs1 (by decide) not_mem_s1_22
  rcases mem_pclSet_iff.mp hu with ⟨hutp, hufac⟩
  rcases hasPalindromicSpecialFactorization_iff.mp hufac with ⟨π₁, π₂, hpfac⟩
  rcases isPalindromicSpecialFactorization_iff.mp hpfac with ⟨hπ₁, hπ₂, hspec⟩
  rw [isSpecialFactorization_iff] at hspec
  have htp_w := isTwoPalindrome_of_stepInvLamB hw_eq hutp (by simp [hspec])
    (by rw [hspec, List.getLast?_concat]) hu12 hu22
  have hπ₁_sub : ∀ {p}, p <:+: π₁ → p <:+: u := fun h ↦
    h.trans ⟨[letA], [letB] ++ π₂ ++ [letC], by simp [hspec, List.append_assoc]⟩
  have hπ₂_sub : ∀ {p}, p <:+: π₂ → p <:+: u := fun h ↦
    h.trans ⟨[letA] ++ π₁ ++ [letB], [letC], by simp [hspec, List.append_assoc]⟩
  have hπ₁_head : π₁.head? ≠ some letC := fun h ↦ by
    obtain ⟨r, hr⟩ := last_of_pal_head hπ₁ h
    exact hu21 ⟨[letA] ++ r, π₂ ++ [letC], by simp [hspec, hr, List.append_assoc]⟩
  have hq₂ : ∃ q₂ : List (Fin 3), q₂.Palindrome ∧ stepInvLamB (π₂ ++ [letC]) = q₂ ++ [letC] := by
    cases π₂ with
    | nil => exact ⟨[], List.Palindrome.nil, by simp⟩
    | cons y _ =>
      rcases fin3_cases y with rfl | rfl | rfl
      · exact palindrome_stepInvLamB_drop_one hπ₂ rfl (mt hπ₂_sub hu12) (mt hπ₂_sub hu22)
      · obtain ⟨r, hr⟩ := last_of_pal_head hπ₂ rfl
        exact absurd ⟨[letA] ++ π₁ ++ [letB] ++ r, [], by simp [hspec, hr, List.append_assoc]⟩ hu12
      · obtain ⟨r, hr⟩ := last_of_pal_head hπ₂ rfl
        exact absurd ⟨[letA] ++ π₁ ++ [letB] ++ r, [], by simp [hspec, hr, List.append_assoc]⟩ hu22
  obtain ⟨q₂, hq₂_pal, hq₂_eq⟩ := hq₂
  have hmid_head : (π₁ ++ (letB :: (π₂ ++ [letC]))).head? ≠ some letC := by
    cases π₁ with | nil => simp [fin3_decide] | cons _ _ => simpa using hπ₁_head
  refine mem_pclSet_mk htp_w
    (palindrome_cons_one_stepInvLamB hπ₁ hπ₁_head (mt hπ₁_sub hu12) (mt hπ₁_sub hu22)) hq₂_pal ?_
  have hu_eq' : u = [letA] ++ (π₁ ++ (letB :: (π₂ ++ [letC]))) := by simp [hspec, List.append_assoc]
  rw [← hw_eq, hu_eq',
    stepInvLamB_append_of_fg (by decide) hmid_head (hu_eq' ▸ hu12) (hu_eq' ▸ hu22),
    stepInvLamB_append_of_fg hπ₁_head (by simp [fin3_decide])
      (not_infix_append_right (u := [letA]) (hu_eq' ▸ hu12))
      (not_infix_append_right (u := [letA]) (hu_eq' ▸ hu22)),
    stepInvLamB_cons_one, hq₂_eq]; simp [List.append_assoc]

/-- Lifting a two-letter central image `stepLamB w = [letA] ++ m ++ [letC]` back to `w ∈ pclSet`
when `letB ∈ w` and `factK 2 w ⊆ twoFactorSet1`. -/
theorem mem_pclSet_of_stepLamB_twoLetterCentral {w m : List (Fin 3)}
    (hw_last : w.getLast? = some letC) (h1 : letB ∈ w) (hs1 : factK 2 w ⊆ twoFactorSet1)
    (hm_pal : m.Palindrome) (hm_alph : ∀ z ∈ m, z = letA ∨ z = letC)
    (hu_eq : stepLamB w = [letA] ++ m ++ [letC]) (hu_tp : (stepLamB w).IsTwoPalindrome) :
    w ∈ pclSet := by
  set u := stepLamB w
  have hw_eq : stepInvLamB u = w := stepInvLamB_stepLamB_of_s1 hw_last hs1
  have hu12 : ¬ [letB, letC] <:+: u := not_infix_s1_stepLamB hs1 (by decide) not_mem_s1_12
  have hu22 : ¬ [letC, letC] <:+: u := not_infix_s1_stepLamB hs1 (by decide) not_mem_s1_22
  have htp_w := isTwoPalindrome_of_stepInvLamB hw_eq hu_tp (by simp [hu_eq])
    (by rw [hu_eq, List.getLast?_concat]) hu12 hu22
  have hm_head : m.head? = some letA := by
    cases m with
    | nil =>
      have hw02 : w = [letA, letC] := by simpa [hu_eq] using hw_eq.symm
      rw [hw02] at h1; simp [fin3_decide] at h1
    | cons y _ =>
      rcases hm_alph y List.mem_cons_self with rfl | rfl
      · rfl
      · obtain ⟨r, hr⟩ := last_of_pal_head hm_pal rfl
        exact absurd ⟨[letA] ++ r, [], by simp [hu_eq, hr, List.append_assoc]⟩ hu22
  have hm_sub : ∀ {p}, p <:+: m → p <:+: u := fun h ↦ h.trans ⟨[letA], [letC], by simp [hu_eq]⟩
  obtain ⟨q₂, hq₂_pal, hq₂_eq⟩ :=
    palindrome_stepInvLamB_drop_one hm_pal hm_head (mt hm_sub hu12) (mt hm_sub hu22)
  have hm2_head : (m ++ [letC]).head? ≠ some letC := by
    cases m with | nil => simp at hm_head | cons z _ =>
      have : z = letA := by simpa using hm_head
      simp [this, fin3_decide]
  refine mem_pclSet_mk htp_w List.Palindrome.nil hq₂_pal ?_
  have hu_eq' : u = [letA] ++ (m ++ [letC]) := by simp [hu_eq]
  rw [← hw_eq, hu_eq',
    stepInvLamB_append_of_fg (by decide) hm2_head (hu_eq' ▸ hu12) (hu_eq' ▸ hu22), hq₂_eq]; simp

end PalindromeAndPclSet

/-! ### Section 2: Token-code order preservation and Lyndon/BWT invariance for `stepLamB` -/

section TokenCodeMachinery

private lemma lt_hd {α : Type*} [LinearOrder α] {a b : α} {s t : List α} (h : a < b) :
    a :: s < b :: t := (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel h)
private lemma lt_cons {α : Type*} [LinearOrder α] (a : α) {u v : List α} (h : u < v) :
    a :: u < a :: v := (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp h))
private lemma lt_app {α : Type*} [LinearOrder α] (p : List α) {u v : List α} (h : u < v) :
    p ++ u < p ++ v := by
      induction p with | nil => simpa using h | cons a _ ih => exact lt_cons a ih
private lemma lt_tail {α : Type*} [LinearOrder α] {a : α} {u v : List α} (h : a :: u < a :: v) :
    u < v := by
  cases (List.lt_iff_lex_lt _ _).mp h with
  | rel hr => exact absurd hr (lt_irrefl _) | cons hc => exact (List.lt_iff_lex_lt _ _).mpr hc
private lemma le_hd {α : Type*} [LinearOrder α] {a b : α} {u v : List α} (h : a :: u < b :: v) :
    a ≤ b := by
  cases (List.lt_iff_lex_lt _ _).mp h with | rel hr => exact hr.le | cons _ => exact le_rfl
private lemma lt_of_app {α : Type*} [LinearOrder α] {p u v : List α} (h : p ++ u < p ++ v) :
    u < v := by induction p with | nil => simpa using h | cons _ _ ih => exact ih (lt_tail h)
private lemma lt_app_single : ∀ {u v : List (Fin 3)} {a b : Fin 3},
    u.length = v.length → u < v → u ++ [a] < v ++ [b]
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
  | c :: _, _ :: _, _, _, hl, h => by
    cases (List.lt_iff_lex_lt _ _).mp h with
    | rel hr => exact lt_hd hr
    | cons hc =>
      exact lt_cons c (lt_app_single (by simpa using hl) ((List.lt_iff_lex_lt _ _).mpr hc))
private abbrev rotLast {α : Type*} {τ : List α} (hτ : τ ≠ []) (k : Fin τ.length) : α :=
  (τ.rotate k).getLast (List.rotate_eq_nil_iff.not.mpr hτ)
private abbrev rotHead {α : Type*} {τ : List α} (hτ : τ ≠ []) (k : Fin τ.length) : α :=
  (τ.rotate k).head (List.rotate_eq_nil_iff.not.mpr hτ)
private lemma flatMap_eq_nil_iff_ne {α β : Type*} {f : α → List β}
    (hf : ∀ x, f x ≠ []) {τ : List α} : τ.flatMap f = [] ↔ τ = [] := by
  cases τ with | nil => simp | cons x _ => simp [hf x]
private lemma getLast_congr {α : Type*} {u v : List α} (h : u = v) (hu : u ≠ []) (hv : v ≠ []) :
    u.getLast hu = v.getLast hv := by subst h; rfl
private lemma head_congr {α : Type*} {u v : List α} (h : u = v) (hu : u ≠ []) (hv : v ≠ []) :
    u.head hu = v.head hv := by subst h; rfl
private lemma getLast_flatMap_eq {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ [])
    {τ : List (Fin 3)} (hτ : τ ≠ []) :
    (τ.flatMap f).getLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) =
      (f (τ.getLast hτ)).getLast (hf _) := by
  rcases List.eq_nil_or_concat τ with rfl | ⟨_, y, h⟩
  · exact absurd rfl hτ
  · rw [List.concat_eq_append] at h; subst h
    simp only [List.flatMap_append, List.flatMap_singleton, List.getLast_append_singleton,
      List.getLast_append_of_ne_nil _ (hf y)]
private lemma getLast_rot_b {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ [])
    {τ : List (Fin 3)} (hτ : τ ≠ []) {n : Fin (τ.flatMap f).length} {k : Fin τ.length}
    (h : (τ.flatMap f).rotate n = (τ.rotate k).flatMap f) :
    rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) n = (f (rotLast hτ k)).getLast (hf _) := by
  rw [rotLast, getLast_congr h _
    ((flatMap_eq_nil_iff_ne hf).not.mpr (List.rotate_eq_nil_iff.not.mpr hτ)),
    getLast_flatMap_eq hf (List.rotate_eq_nil_iff.not.mpr hτ)]
private lemma getLast_rot_m {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ [])
    {τ : List (Fin 3)} (hτ : τ ≠ []) {n : Fin (τ.flatMap f).length} {a b : Fin 3}
    {σ : List (Fin 3)} (h : (τ.flatMap f).rotate n = b :: (σ.flatMap f ++ [a])) :
    rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) n = a := by
  rw [rotLast, getLast_congr h _ (by simp)]; simp

private lemma strictMono_flatMap_of_step {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ [])
    (hstep : ∀ a b : Fin 3, a < b → ∀ s₁ s₂ : List (Fin 3),
      f a ++ s₁.flatMap f < f b ++ s₂.flatMap f) :
    StrictMono fun τ : List (Fin 3) ↦ τ.flatMap f := by
  intro τ₁ τ₂ h; induction τ₁ generalizing τ₂ with
  | nil => cases τ₂ with
    | nil => exact absurd h (lt_irrefl _)
    | cons b _ =>
      simp only [List.flatMap_nil, List.flatMap_cons]
      rcases hfb : f b with _ | ⟨_, _⟩
      · exact absurd hfb (hf b)
      · exact (List.lt_iff_lex_lt _ _).mpr List.Lex.nil
  | cons a s₁ ih => cases τ₂ with
    | nil => exact absurd ((List.lt_iff_lex_lt _ _).mp h) (by intro hl; cases hl)
    | cons b s₂ =>
      simp only [List.flatMap_cons]; rcases lt_trichotomy a b with hab | rfl | hba
      · exact hstep a b hab s₁ s₂
      · exact lt_app (f a) (ih (lt_tail h))
      · exact absurd (le_hd h) (not_le_of_gt hba)

private lemma flatMap_app_lt_iff {f : Fin 3 → List (Fin 3)} {t₁ t₂ : List (Fin 3)}
    (hstep : ∀ a b : Fin 3, a < b → ∀ s₁ s₂ : List (Fin 3),
      f a ++ (s₁.flatMap f ++ t₁) < f b ++ (s₂.flatMap f ++ t₂))
    (hstep' : ∀ a b : Fin 3, a < b → ∀ s₁ s₂ : List (Fin 3),
      f a ++ (s₁.flatMap f ++ t₂) < f b ++ (s₂.flatMap f ++ t₁)) :
    ∀ {σ₁ σ₂ : List (Fin 3)}, σ₁.length = σ₂.length → σ₁ ≠ σ₂ →
      (σ₁.flatMap f ++ t₁ < σ₂.flatMap f ++ t₂ ↔ σ₁ < σ₂)
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl
  | a :: s₁, b :: s₂, hl, hne => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.flatMap_cons, List.append_assoc]
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact ⟨fun _ ↦ lt_hd hab, fun _ ↦ hstep a b hab s₁ s₂⟩
    · have ih := flatMap_app_lt_iff hstep hstep' hl (fun h ↦ hne (congrArg (a :: ·) h))
      exact ⟨fun h ↦ lt_cons a (ih.mp (lt_of_app h)), fun h ↦ lt_app (f a) (ih.mpr (lt_tail h))⟩
    · exact ⟨fun h ↦ absurd h (lt_asymm (hstep' b a hba s₂ s₁)),
        fun h ↦ absurd h (lt_asymm (lt_hd hba))⟩

private lemma rotate_flatMap_pos_cases {f : Fin 3 → List (Fin 3)}
    (hf : ∀ x, (f x).length = 1 ∨ (f x).length = 2) :
    ∀ (τ : List (Fin 3)) (m : ℕ), m < (τ.flatMap f).length →
      ∃ u v x, τ = u ++ x :: v ∧
        (m = (u.flatMap f).length ∨ (∃ a b, f x = [a, b] ∧ m = (u.flatMap f).length + 1))
  | [], _, hm => by simp at hm
  | x :: τ', m, hm => by
    simp only [List.flatMap_cons, List.length_append] at hm
    by_cases hm0 : m = 0
    · exact ⟨[], τ', x, rfl, Or.inl hm0⟩
    · by_cases hm1 : m = 1 ∧ (f x).length = 2
      · rcases hfx : f x with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · simp [hfx] at hm1
        · simp [hfx] at hm1
        · exact ⟨[], τ', x, rfl, Or.inr ⟨a, b, hfx, by simp [hm1.1]⟩⟩
        · simp [hfx] at hm1
      · have hge : (f x).length ≤ m := by rcases hf x with h | h <;> omega
        obtain ⟨u, v, y, hτ', hc⟩ := rotate_flatMap_pos_cases hf τ' (m - (f x).length) (by omega)
        refine ⟨x :: u, v, y, by simp [hτ'], ?_⟩
        rcases hc with h | ⟨a, b, hfy, h⟩
        · exact Or.inl (by simp only [List.flatMap_cons, List.length_append]; omega)
        · exact Or.inr ⟨a, b, hfy, by simp only [List.flatMap_cons, List.length_append]; omega⟩

private lemma rotate_flatMap_cases {f : Fin 3 → List (Fin 3)}
    (hf : ∀ x, (f x).length = 1 ∨ (f x).length = 2) {τ : List (Fin 3)}
    (n : Fin (τ.flatMap f).length) :
    (∃ k : Fin τ.length, (k.val = 0 → n.val = 0) ∧
      (τ.flatMap f).rotate n = (τ.rotate k).flatMap f) ∨
    (∃ (k : Fin τ.length) (x a b : Fin 3) (σ : List (Fin 3)),
      τ.rotate k = x :: σ ∧ f x = [a, b] ∧
      (τ.flatMap f).rotate n = b :: (σ.flatMap f ++ [a])) := by
  obtain ⟨u, v, x, hτ, hcase⟩ := rotate_flatMap_pos_cases hf τ n.val n.isLt
  let k : Fin τ.length := ⟨u.length, by rw [hτ]; simp⟩
  have hrot_k : τ.rotate k = x :: (v ++ u) := by
    change τ.rotate u.length = x :: (v ++ u); rw [hτ, List.rotate_append_length_eq]; simp
  rcases hcase with hm | ⟨a, b, hfx, hm⟩
  · left; refine ⟨k, fun hu0 ↦ by simp [hm, List.eq_nil_of_length_eq_zero hu0], ?_⟩
    rw [hrot_k, hm, hτ, List.flatMap_append, List.rotate_append_length_eq, ← List.flatMap_append]
    simp
  · right; refine ⟨k, x, a, b, v ++ u, hrot_k, hfx, ?_⟩
    have hsplit : τ.flatMap f = (u.flatMap f ++ [a]) ++ (b :: v.flatMap f) := by
      rw [hτ, List.flatMap_append, List.flatMap_cons, hfx]; simp [List.append_assoc]
    rw [← show (u.flatMap f ++ [a]).length = n.val by simp [hm], hsplit,
      List.rotate_append_length_eq]; simp [List.flatMap_append, List.append_assoc]

private lemma exists_rot_b {f : Fin 3 → List (Fin 3)}
    (hf : ∀ x, f x ≠ []) {τ : List (Fin 3)} (k : Fin τ.length) :
    ∃ n : Fin (τ.flatMap f).length, (τ.flatMap f).rotate n = (τ.rotate k).flatMap f := by
  have hne := (flatMap_eq_nil_iff_ne hf).not.mpr (List.ne_nil_of_length_pos k.pos)
  rcases (List.isRotated_iff_exists_append.mpr ⟨(τ.take k).flatMap f, (τ.drop k).flatMap f,
      by rw [← List.flatMap_append, List.take_append_drop],
      by rw [← List.flatMap_append, List.rotate_eq_drop_append_take k.isLt.le]⟩ :
      (τ.flatMap f).IsRotated ((τ.rotate k).flatMap f)) with ⟨m, hm⟩
  exact ⟨⟨m % (τ.flatMap f).length, Nat.mod_lt m (List.length_pos_of_ne_nil hne)⟩,
    by rw [List.rotate_mod, hm]⟩

private lemma exists_rot_m {f : Fin 3 → List (Fin 3)}
    (hf : ∀ x, f x ≠ []) {τ : List (Fin 3)} {k : Fin τ.length} {x a b : Fin 3}
    {σ : List (Fin 3)} (hrot : τ.rotate k = x :: σ) (hfx : f x = [a, b]) :
    ∃ n : Fin (τ.flatMap f).length, (τ.flatMap f).rotate n = b :: (σ.flatMap f ++ [a]) := by
  have hne := (flatMap_eq_nil_iff_ne hf).not.mpr (List.ne_nil_of_length_pos k.pos)
  obtain ⟨n₀, hn₀⟩ := exists_rot_b hf k
  refine ⟨⟨(n₀.val + 1) % (τ.flatMap f).length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩, ?_⟩
  rw [List.rotate_mod, ← List.rotate_rotate, hn₀, hrot, List.flatMap_cons, hfx]; simp

private lemma isLyndon_flatMap_iff {f : Fin 3 → List (Fin 3)}
    (hf_len : ∀ x, (f x).length = 1 ∨ (f x).length = 2) (hf_ne : ∀ x, f x ≠ [])
    (hf_mono : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap f)
    (hf_mid : ∀ x a b, f x = [a, b] → (0 : Fin 3) < b)
    {τ : List (Fin 3)} (hhead : (τ.flatMap f).head? = some 0) :
    (τ.flatMap f).IsLyndon ↔ τ.IsLyndon := by
  constructor
  · intro hlyn; rw [List.isLyndon_iff_lt_suffix_append]
    refine ⟨(flatMap_eq_nil_iff_ne hf_ne).not.mp hlyn.ne_nil, fun u v hu hv huv ↦ ?_⟩
    have hlt := (List.isLyndon_iff_lt_suffix_append.mp hlyn).2 (u.flatMap f) (v.flatMap f)
      ((flatMap_eq_nil_iff_ne hf_ne).not.mpr hu) ((flatMap_eq_nil_iff_ne hf_ne).not.mpr hv)
      (by rw [huv, List.flatMap_append])
    exact hf_mono.lt_iff_lt.mp (by rwa [← List.flatMap_append] at hlt)
  · intro hlyn; rw [List.isLyndon_iff_lt_rotate]
    refine ⟨(flatMap_eq_nil_iff_ne hf_ne).not.mpr hlyn.ne_nil, fun n hn0 hnlt ↦ ?_⟩
    rcases rotate_flatMap_cases hf_len ⟨n, hnlt⟩ with ⟨k, hk0, hrot⟩ | ⟨_, x, a, b, _, _, hfx, hrot⟩
    · rw [hrot]
      exact hf_mono (hlyn.lt_rotate (Nat.pos_of_ne_zero (mt hk0 (Nat.ne_of_gt hn0))) k.isLt)
    · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hhead
      rw [hrot, ht]; exact lt_hd (hf_mid x a b hfx)

private lemma len_eq_of_rot_cons {α : Type*} {τ σ₁ σ₂ : List α} {a b : α}
    {k j : Fin τ.length} (hk : τ.rotate k = a :: σ₁) (hj : τ.rotate j = b :: σ₂) :
    σ₁.length = σ₂.length := by
  have h1 := congrArg List.length hk; have h2 := congrArg List.length hj
  simp [List.length_rotate] at h1 h2; omega
private lemma rot_ne_of_head_ne {α : Type*} {τ σ₁ σ₂ : List α} {a b : α}
    {k j : Fin τ.length} (hk : τ.rotate k = a :: σ₁) (hj : τ.rotate j = b :: σ₂)
    (hab : a ≠ b) : σ₁ ≠ σ₂ := by
  rintro rfl
  have hp : (a :: σ₁).Perm (b :: σ₁) := by
    rw [← hk, ← hj]; exact (τ.rotate_perm k).trans (τ.rotate_perm j).symm
  have h1 : [a].Perm [b] := (List.perm_append_left_iff σ₁).mp
    (((List.perm_append_singleton a σ₁).trans hp).trans (List.perm_append_singleton b σ₁).symm)
  exact hab (List.cons.inj (List.perm_singleton.mp h1)).1

private lemma extract_zero_two_rotations {τ : List (Fin 3)} (hτ : τ ≠ []) {i j : Fin τ.length}
    (hij : τ.rotate i < τ.rotate j) (hil : rotLast hτ i = 0) (hjl : rotLast hτ j = 2) :
    ∃ (i' j' : Fin τ.length) (σ₂ σ₁ : List (Fin 3)), τ.rotate i' = 0 :: σ₂ ∧
      τ.rotate j' = 2 :: σ₁ ∧ σ₂.length = σ₁.length ∧ σ₂ ≠ σ₁ ∧ σ₂ < σ₁ := by
  have hne : ∀ k : Fin τ.length, τ.rotate k ≠ [] := fun _ ↦ List.rotate_eq_nil_iff.not.mpr hτ
  rcases List.eq_nil_or_concat (τ.rotate i) with hi | ⟨σ₂, y₂, hi⟩
  · exact absurd hi (hne i)
  · rcases List.eq_nil_or_concat (τ.rotate j) with hj | ⟨σ₁, y₁, hj⟩
    · exact absurd hj (hne j)
    · rw [List.concat_eq_append] at hi hj
      have hy2 : y₂ = 0 := by rw [← hil, rotLast, getLast_congr hi _ (by simp)]; simp
      have hy1 : y₁ = 2 := by rw [← hjl, rotLast, getLast_congr hj _ (by simp)]; simp
      subst hy1 hy2
      have hlen : σ₂.length = σ₁.length := by
        have h1 := congrArg List.length hi; have h2 := congrArg List.length hj
        simp [List.length_rotate] at h1 h2; omega
      have hne' : σ₂ ≠ σ₁ := fun heq ↦ by
        have hp : (σ₂ ++ [0]).Perm (σ₁ ++ [2]) := by
          rw [← hi, ← hj]; exact (τ.rotate_perm i).trans (τ.rotate_perm j).symm
        rw [heq, List.perm_append_left_iff] at hp
        exact (by decide : (0 : Fin 3) ≠ 2) (List.cons.inj (List.perm_singleton.mp hp)).1
      have hσ_lt : σ₂ < σ₁ := by
        by_contra hnot; rcases lt_or_eq_of_le (le_of_not_gt hnot) with hgt | heq
        · exact lt_asymm (hi ▸ hj ▸ hij) (lt_app_single hlen.symm hgt)
        · exact hne' heq.symm
      have mk : ∀ {k : Fin τ.length} {σ : List (Fin 3)} {y : Fin 3}, τ.rotate k = σ ++ [y] →
          ∃ k' : Fin τ.length, τ.rotate k' = y :: σ := fun {k σ y} hk ↦ by
        have h1 : τ.IsRotated (σ ++ [y]) := ⟨k, hk⟩
        have h2 : (σ ++ [y]).IsRotated (y :: σ) :=
          ⟨σ.length, by rw [List.rotate_append_length_eq]; simp⟩
        rcases h1.trans h2 with ⟨m, hm⟩
        exact ⟨⟨m % τ.length, Nat.mod_lt m k.pos⟩, by rw [List.rotate_mod, hm]⟩
      obtain ⟨i', hi'⟩ := mk hi; obtain ⟨j', hj'⟩ := mk hj
      exact ⟨i', j', σ₂, σ₁, hi', hj', hlen, hne', hσ_lt⟩

private lemma absurd_of_zero_two_cons_lt {τ σi σj : List (Fin 3)} (hτ : τ ≠ [])
    {ki kj : Fin τ.length} (hki : τ.rotate ki = 0 :: σi) (hkj : τ.rotate kj = 2 :: σj)
    (hσ : σi < σj) (hU2 : ∀ i j : Fin τ.length, τ.rotate i < τ.rotate j →
      rotLast hτ j = 2 → rotLast hτ i ≠ 0) : False := by
  let ki' : Fin τ.length := ⟨(ki.val + 1) % τ.length, Nat.mod_lt _ ki.pos⟩
  let kj' : Fin τ.length := ⟨(kj.val + 1) % τ.length, Nat.mod_lt _ kj.pos⟩
  have hki' : τ.rotate ki' = σi ++ [0] := by
    change τ.rotate ((ki.val + 1) % τ.length) = _
    rw [List.rotate_mod, ← List.rotate_rotate, hki]; simp
  have hkj' : τ.rotate kj' = σj ++ [2] := by
    change τ.rotate ((kj.val + 1) % τ.length) = _
    rw [List.rotate_mod, ← List.rotate_rotate, hkj]; simp
  exact hU2 ki' kj' (by rw [hki', hkj']; exact lt_app_single (len_eq_of_rot_cons hki hkj) hσ)
    (by rw [rotLast, getLast_congr hkj' _ (by simp), List.getLast_append_singleton])
    (by rw [rotLast, getLast_congr hki' _ (by simp), List.getLast_append_singleton])

private lemma pc_boundary_le {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ [])
    (hmono : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap f) {τ : List (Fin 3)} (hτ : τ ≠ [])
    (hpc : (τ.flatMap f).IsPerfectlyClustering) {i j : Fin τ.length}
    (hij : τ.rotate i < τ.rotate j) :
    (f (rotLast hτ j)).getLast (hf _) ≤ (f (rotLast hτ i)).getLast (hf _) := by
  obtain ⟨ni, hni⟩ := exists_rot_b hf i; obtain ⟨nj, hnj⟩ := exists_rot_b hf j
  have hle := (List.isPerfectlyClustering_iff_forall_rotate_lt.mp hpc) ni nj
    (by rw [hni, hnj]; exact hmono hij)
  change rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) nj ≤
    rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) ni at hle
  rwa [getLast_rot_b hf hτ hni, getLast_rot_b hf hτ hnj] at hle

private lemma pc_mid_le_b {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ []) {τ σ : List (Fin 3)}
    (hτ : τ ≠ []) (hpc : (τ.flatMap f).IsPerfectlyClustering) {i j : Fin τ.length} {x a b : Fin 3}
    (hi : τ.rotate i = x :: σ) (hfx : f x = [a, b])
    (hlt : b :: (σ.flatMap f ++ [a]) < (τ.rotate j).flatMap f) :
    (f (rotLast hτ j)).getLast (hf _) ≤ a := by
  obtain ⟨ni, hni⟩ := exists_rot_m hf hi hfx; obtain ⟨nj, hnj⟩ := exists_rot_b hf j
  have hle := (List.isPerfectlyClustering_iff_forall_rotate_lt.mp hpc) ni nj (by rwa [hni, hnj])
  change rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) nj ≤
    rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) ni at hle
  rwa [getLast_rot_m hf hτ hni, getLast_rot_b hf hτ hnj] at hle

private lemma pc_mid_le_m {f : Fin 3 → List (Fin 3)} (hf : ∀ x, f x ≠ []) {τ σ₁ σ₂ : List (Fin 3)}
    (hτ : τ ≠ []) (hpc : (τ.flatMap f).IsPerfectlyClustering) {i j : Fin τ.length}
    {x₁ x₂ a₁ b₁ a₂ b₂ : Fin 3} (hi : τ.rotate i = x₁ :: σ₁) (hj : τ.rotate j = x₂ :: σ₂)
    (hf1 : f x₁ = [a₁, b₁]) (hf2 : f x₂ = [a₂, b₂])
    (hlt : b₁ :: (σ₁.flatMap f ++ [a₁]) < b₂ :: (σ₂.flatMap f ++ [a₂])) : a₂ ≤ a₁ := by
  obtain ⟨ni, hni⟩ := exists_rot_m hf hi hf1; obtain ⟨nj, hnj⟩ := exists_rot_m hf hj hf2
  have hle := (List.isPerfectlyClustering_iff_forall_rotate_lt.mp hpc) ni nj (by rwa [hni, hnj])
  change rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) nj ≤
    rotLast ((flatMap_eq_nil_iff_ne hf).not.mpr hτ) ni at hle
  rwa [getLast_rot_m hf hτ hni, getLast_rot_m hf hτ hnj] at hle

private lemma pc_flatMap_back {f : Fin 3 → List (Fin 3)}
    (hf_len : ∀ x, (f x).length = 1 ∨ (f x).length = 2) (hf_ne : ∀ x, f x ≠ [])
    (hmono : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap f) {τ : List (Fin 3)} (hτ : τ ≠ [])
    (hbb : ∀ ki kj : Fin τ.length, τ.rotate ki < τ.rotate kj →
      (f (rotLast hτ kj)).getLast (hf_ne _) ≤ (f (rotLast hτ ki)).getLast (hf_ne _))
    (hbm : ∀ (ki : Fin τ.length) {xj aj bj}, f xj = [aj, bj] →
      aj ≤ (f (rotLast hτ ki)).getLast (hf_ne _))
    (hmb : ∀ {ki kj : Fin τ.length} {xi ai bi yj} {σi σj},
      τ.rotate ki = xi :: σi → τ.rotate kj = yj :: σj → f xi = [ai, bi] →
      bi :: (σi.flatMap f ++ [ai]) < f yj ++ σj.flatMap f → False)
    (hmm : ∀ {ki kj : Fin τ.length} {xi xj ai bi aj bj} {σi σj},
      τ.rotate ki = xi :: σi → τ.rotate kj = xj :: σj → f xi = [ai, bi] → f xj = [aj, bj] →
      bi :: (σi.flatMap f ++ [ai]) < bj :: (σj.flatMap f ++ [aj]) → aj ≤ ai) :
    (τ.flatMap f).IsPerfectlyClustering := by
  rw [List.isPerfectlyClustering_iff_forall_rotate_lt]; intro ni nj hlt
  change rotLast ((flatMap_eq_nil_iff_ne hf_ne).not.mpr hτ) nj ≤
    rotLast ((flatMap_eq_nil_iff_ne hf_ne).not.mpr hτ) ni
  rcases rotate_flatMap_cases hf_len ni with ⟨ki, _, hni⟩ | ⟨ki, xi, ai, bi, σi, hki, hxi, hni⟩ <;>
  rcases rotate_flatMap_cases hf_len nj with ⟨kj, _, hnj⟩ | ⟨kj, xj, aj, bj, σj, hkj, hxj, hnj⟩
  · rw [getLast_rot_b hf_ne hτ hni, getLast_rot_b hf_ne hτ hnj]
    exact hbb ki kj (hmono.lt_iff_lt.mp (by rwa [← hni, ← hnj]))
  · rw [getLast_rot_b hf_ne hτ hni, getLast_rot_m hf_ne hτ hnj]; exact hbm ki hxj
  · exfalso; rcases hkj_c : τ.rotate kj with _ | ⟨yj, σj⟩
    · exact absurd hkj_c (List.rotate_eq_nil_iff.not.mpr hτ)
    · rw [hni, hnj, hkj_c, List.flatMap_cons] at hlt; exact hmb hki hkj_c hxi hlt
  · rw [getLast_rot_m hf_ne hτ hni, getLast_rot_m hf_ne hτ hnj]
    exact hmm hki hkj hxi hxj (by rwa [← hni, ← hnj])

private lemma cyclic_pair_of_rotate {w : List (Fin 3)} (hw_ne : w ≠ [])
    (hw_head : w.head? = some letA) (hw_last : w.getLast? = some letC)
    {k : Fin w.length} {S : Finset (List (Fin 3))}
    (hS : factK 2 w ⊆ S) (h20 : [letC, letA] ∈ S) : [rotLast hw_ne k, rotHead hw_ne k] ∈ S := by
  by_cases hk0 : k.val = 0
  · have hrot : w.rotate k = w := by simp [hk0]
    rw [rotLast, rotHead, getLast_congr hrot _ hw_ne, head_congr hrot _ hw_ne,
      Option.some.inj ((List.getLast?_eq_some_getLast hw_ne).symm.trans hw_last),
      Option.some.inj ((List.head?_eq_some_head hw_ne).symm.trans hw_head)]
    exact h20
  · rcases List.eq_nil_or_concat (w.take k) with h | ⟨s, x, hs⟩
    · exact absurd h (by simp [hk0, hw_ne])
    · rw [List.concat_eq_append] at hs
      rcases hdrop : w.drop k with _ | ⟨y, t⟩
      · exact absurd hdrop (by simp [Nat.not_le_of_lt k.isLt])
      · have hw_eq : w = s ++ [x, y] ++ t := by
          have := (List.take_append_drop k w).symm
          rw [hs, hdrop] at this; simpa [List.append_assoc] using this
        have hrot : w.rotate k = y :: ((t ++ s) ++ [x]) := by
          rw [List.rotate_eq_drop_append_take k.isLt.le, hdrop, hs]; simp [List.append_assoc]
        rw [rotLast, rotHead, getLast_congr hrot _ (by simp), head_congr hrot _ (by simp)]
        simpa using hS (mem_factK_iff.mpr ⟨⟨s, t, hw_eq.symm⟩, rfl⟩)

/-! #### `stepLamB` token code on `twoFactorSet1` -/

private def decode1 : Fin 3 → List (Fin 3) | 0 => [0, 1] | 1 => [0, 2] | 2 => [1]
private def image1 : Fin 3 → List (Fin 3) | 0 => [0] | 1 => [0, 2] | 2 => [1]
private lemma decode1_len (x : Fin 3) : (decode1 x).length = 1 ∨ (decode1 x).length = 2 := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma image1_len (x : Fin 3) : (image1 x).length = 1 ∨ (image1 x).length = 2 := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma decode1_ne_nil (x : Fin 3) : decode1 x ≠ [] := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma image1_ne_nil (x : Fin 3) : image1 x ≠ [] := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma decode1_eq_pair {x a b : Fin 3} (h : decode1 x = [a, b]) :
    a = 0 ∧ ((x = 0 ∧ b = 1) ∨ (x = 1 ∧ b = 2)) := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;>
    simp only [decode1, List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  · exact ⟨h.1.symm, Or.inl ⟨rfl, h.2.symm⟩⟩
  · exact ⟨h.1.symm, Or.inr ⟨rfl, h.2.symm⟩⟩
private lemma image1_eq_pair {x a b : Fin 3} (h : image1 x = [a, b]) :
    x = 1 ∧ a = 0 ∧ b = 2 := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;>
    simp only [image1, List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  exact ⟨rfl, h.1.symm, h.2.symm⟩
private lemma decode1_step_lt (a b : Fin 3) (hab : a < b) (u v : List (Fin 3)) :
    decode1 a ++ u < decode1 b ++ v := by
  rcases fin3_val_cases a with rfl | rfl | rfl <;> rcases fin3_val_cases b with rfl | rfl | rfl
  all_goals first
    | exact absurd hab (by decide)
    | exact lt_cons 0 (lt_hd (by decide : (1 : Fin 3) < 2))
    | exact lt_hd (by decide : (0 : Fin 3) < 1)
private lemma strictMono_decode1 : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap decode1 :=
  strictMono_flatMap_of_step decode1_ne_nil fun a b hab _ _ ↦ decode1_step_lt a b hab _ _
private lemma strictMono_image1 : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap image1 :=
  strictMono_flatMap_of_step image1_ne_nil fun a b hab s₁ _ ↦ by
    rcases fin3_val_cases a with rfl | rfl | rfl <;> rcases fin3_val_cases b with rfl | rfl | rfl
    all_goals first
      | exact absurd hab (by decide) | exact lt_hd (by decide : (0 : Fin 3) < 1)
      | (simp only [image1, List.cons_append, List.nil_append]; apply lt_cons 0
         cases s₁ with
         | nil => exact (List.lt_iff_lex_lt _ _).mpr List.Lex.nil
         | cons c _ =>
           rcases fin3_val_cases c with rfl | rfl | rfl <;>
             simp only [List.flatMap_cons, image1, List.cons_append, List.nil_append] <;>
             exact lt_hd (by decide))
private lemma decode1_app_lt_iff {t₁ t₂ σ₁ σ₂ : List (Fin 3)}
    (hl : σ₁.length = σ₂.length) (hne : σ₁ ≠ σ₂) :
    σ₁.flatMap decode1 ++ t₁ < σ₂.flatMap decode1 ++ t₂ ↔ σ₁ < σ₂ :=
  flatMap_app_lt_iff (fun a b hab _ _ ↦ decode1_step_lt a b hab _ _)
    (fun a b hab _ _ ↦ decode1_step_lt a b hab _ _) hl hne

private lemma exists_decode1_of_s1 : ∀ {w : List (Fin 3)}, w.head? ≠ some letC →
    w.getLast? ≠ some letA → factK 2 w ⊆ twoFactorSet1 →
    ∃ τ : List (Fin 3), w = τ.flatMap decode1
  | [], _, _, _ => ⟨[], rfl⟩
  | [x], hh, hl, _ => by
    rcases fin3_cases x with rfl | rfl | rfl
    · exact absurd rfl hl
    · exact ⟨[2], by simp [decode1]⟩
    · exact absurd rfl hh
  | x :: y :: s, hh, hl, hs1 => by
    have h00 := not_infix_of_subset hs1 rfl not_mem_s1_00
    have h12 := not_infix_of_subset hs1 rfl not_mem_s1_12
    have h22 := not_infix_of_subset hs1 rfl not_mem_s1_22
    have hsub1 := factK_two_sub_of_infix (List.suffix_cons x _).isInfix hs1
    have hsub2 := factK_two_sub_of_infix ⟨[x, y], [], List.append_nil _⟩ hs1
    rcases fin3_cases x with rfl | rfl | rfl
    · rcases fin3_cases y with rfl | rfl | rfl
      · exact absurd ⟨[], s, rfl⟩ h00
      · obtain ⟨τ, hτ⟩ := exists_decode1_of_s1
          (head_ne_of_not_pair (not_infix_append_right (u := [0]) h12))
          (by cases s with | nil => simp | cons _ _ => simpa using hl) hsub2
        exact ⟨0 :: τ, by rw [List.flatMap_cons, ← hτ]; rfl⟩
      · obtain ⟨τ, hτ⟩ := exists_decode1_of_s1
          (head_ne_of_not_pair (not_infix_append_right (u := [0]) h22))
          (by cases s with | nil => simp | cons _ _ => simpa using hl) hsub2
        exact ⟨1 :: τ, by rw [List.flatMap_cons, ← hτ]; rfl⟩
    · obtain ⟨τ, hτ⟩ := exists_decode1_of_s1 (head_ne_of_not_pair h12) (by simpa using hl) hsub1
      exact ⟨2 :: τ, by rw [List.flatMap_cons, ← hτ]; rfl⟩
    · exact absurd rfl hh
termination_by w => w.length

private lemma stepLamB_flatMap_decode1 : ∀ τ : List (Fin 3),
    stepLamB (τ.flatMap decode1) = τ.flatMap image1
  | [] => by simp
  | x :: τ => by
    rcases fin3_val_cases x with rfl | rfl | rfl <;>
      simp [decode1, image1, stepLamB_flatMap_decode1 τ]

/-- `stepLamB` preserves and reflects `IsLyndon` on `twoFactorSet1` words starting with `letA`
and ending with `letC`. -/
theorem isLyndon_stepLamB_iff {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hw_last : w.getLast? = some letC) (hs1 : factK 2 w ⊆ twoFactorSet1) :
    (stepLamB w).IsLyndon ↔ w.IsLyndon := by
  obtain ⟨τ, rfl⟩ := exists_decode1_of_s1 (by rw [hw_head]; decide) (by rw [hw_last]; decide) hs1
  rw [stepLamB_flatMap_decode1]
  have hu_head : (τ.flatMap image1).head? = some 0 := by
    rw [← stepLamB_flatMap_decode1,
      stepLamB_head?_of_no00 (not_infix_of_subset hs1 rfl not_mem_s1_00), hw_head]
  rw [isLyndon_flatMap_iff image1_len image1_ne_nil strictMono_image1
      (fun _ _ _ h ↦ by rcases image1_eq_pair h with ⟨_, _, rfl⟩; decide) hu_head,
    isLyndon_flatMap_iff decode1_len decode1_ne_nil strictMono_decode1
      (fun _ _ _ h ↦ by rcases (decode1_eq_pair h).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hw_head]

private def PcCond1 (τ : List (Fin 3)) (hτ : τ ≠ []) : Prop :=
  (∀ i j : Fin τ.length, τ.rotate i < τ.rotate j → rotLast hτ j = 1 → rotLast hτ i = 1) ∧
  (∀ i j : Fin τ.length, τ.rotate i < τ.rotate j → rotLast hτ j = 2 → rotLast hτ i ≠ 0)

private lemma decode1_no_cyclic_12 {τ : List (Fin 3)} (hτ : τ ≠ [])
    (hw_head : (τ.flatMap decode1).head? = some letA)
    (hw_last : (τ.flatMap decode1).getLast? = some letC)
    (hs1 : factK 2 (τ.flatMap decode1) ⊆ twoFactorSet1) (k : Fin τ.length) :
    ¬ (rotLast hτ k = 1 ∧ rotHead hτ k = 2) := by
  rintro ⟨hl, hh⟩
  have hw_ne : τ.flatMap decode1 ≠ [] := (flatMap_eq_nil_iff_ne decode1_ne_nil).not.mpr hτ
  have hrot_ne : τ.rotate k ≠ [] := List.rotate_eq_nil_iff.not.mpr hτ
  obtain ⟨n, hn⟩ := exists_rot_b decode1_ne_nil k
  have hcyc := cyclic_pair_of_rotate hw_ne hw_head hw_last hs1
    (by rw [twoFactorSet1_def]; decide) (k := n)
  rcases hrot : τ.rotate k with _ | ⟨x, _⟩
  · exact absurd hrot hrot_ne
  · have hx : x = 2 := by rw [← hh, rotHead, head_congr hrot hrot_ne (by simp)]; rfl
    have hhead_eq : rotHead hw_ne n = 1 := by
      have hn' := congrArg List.head? hn
      rw [List.head?_eq_some_head (List.rotate_eq_nil_iff.not.mpr hw_ne), hrot, hx,
        List.flatMap_cons, decode1, List.singleton_append, List.head?_cons] at hn'
      exact Option.some.inj hn'
    rw [getLast_rot_b decode1_ne_nil hτ hn, hl, hhead_eq] at hcyc; exact not_mem_s1_21 hcyc

private lemma pc_decode1_iff_conds {τ : List (Fin 3)} (hτ : τ ≠ [])
    (h12 : ∀ k : Fin τ.length, ¬ (rotLast hτ k = 1 ∧ rotHead hτ k = 2)) :
    (τ.flatMap decode1).IsPerfectlyClustering ↔ PcCond1 τ hτ := by
  constructor
  · intro hpc; refine ⟨fun i j hij hjl ↦ ?_, fun i j hij hjl hil ↦ ?_⟩
    · have hle := pc_boundary_le decode1_ne_nil strictMono_decode1 hτ hpc hij; rw [hjl] at hle
      rcases fin3_val_cases (rotLast hτ i) with h | h | h <;>
        rw [h] at hle ⊢ <;> exact absurd hle (by decide)
    · obtain ⟨i', j', σ₂, σ₁, hi', hj', hlen, hne', hσ_lt⟩ :=
        extract_zero_two_rotations hτ hij hil hjl
      have hle := pc_mid_le_b decode1_ne_nil hτ hpc hi' (a := 0) (b := 1) rfl (by
        rw [hj', List.flatMap_cons]; exact lt_cons 1
          (by simpa using (decode1_app_lt_iff (t₁ := [0]) (t₂ := []) hlen hne').mpr hσ_lt))
      have hj'h : rotHead hτ j' = 2 := by rw [rotHead, head_congr hj' _ (by simp)]; rfl
      rcases fin3_val_cases (rotLast hτ j') with h | h | h
      · rw [h] at hle; exact absurd hle (by decide)
      · exact h12 j' ⟨h, hj'h⟩
      · rw [h] at hle; exact absurd hle (by decide)
  · rintro ⟨hU1, hU2⟩
    refine pc_flatMap_back decode1_len decode1_ne_nil strictMono_decode1 hτ ?_ ?_ ?_ ?_
    · intro ki kj hlt
      rcases fin3_val_cases (rotLast hτ ki) with hi | hi | hi <;>
      rcases fin3_val_cases (rotLast hτ kj) with hj | hj | hj <;>
        rw [hi, hj] <;> first | decide | exact absurd (hi ▸ hU1 ki kj hlt hj) (by decide)
    · intro _ _ _ _ hxj; rw [(decode1_eq_pair hxj).1]; exact Fin.zero_le _
    · intro ki kj xi ai bi yj σi σj hki hkj hxi hlt
      obtain ⟨rfl, hxb⟩ := decode1_eq_pair hxi
      rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases fin3_val_cases yj with rfl | rfl | rfl
      all_goals simp only [decode1, List.cons_append, List.nil_append] at hlt
      all_goals first
        | exact absurd (le_hd hlt) (by decide)
        | exact absurd_of_zero_two_cons_lt hτ hki hkj
            ((decode1_app_lt_iff (t₁ := [0]) (t₂ := []) (len_eq_of_rot_cons hki hkj)
              (rot_ne_of_head_ne hki hkj (by decide))).mp (by simpa using lt_tail hlt)) hU2
    · intro _ _ _ _ _ _ _ _ _ _ _ _ hxi hxj _
      rw [(decode1_eq_pair hxi).1, (decode1_eq_pair hxj).1]

private lemma pc_image1_iff_conds {τ : List (Fin 3)} (hτ : τ ≠ []) :
    (τ.flatMap image1).IsPerfectlyClustering ↔ PcCond1 τ hτ := by
  constructor
  · intro hpc; refine ⟨fun i j hij hjl ↦ ?_, fun i j hij hjl hil ↦ ?_⟩
    · have hle := pc_boundary_le image1_ne_nil strictMono_image1 hτ hpc hij; rw [hjl] at hle
      rcases fin3_val_cases (rotLast hτ i) with h | h | h <;>
        rw [h] at hle ⊢ <;> exact absurd hle (by decide)
    · have hle := pc_boundary_le image1_ne_nil strictMono_image1 hτ hpc hij
      rw [hjl, hil] at hle; exact absurd hle (by decide)
  · rintro ⟨hU1, hU2⟩
    refine pc_flatMap_back image1_len image1_ne_nil strictMono_image1 hτ ?_ ?_ ?_ ?_
    · intro ki kj hlt
      rcases fin3_val_cases (rotLast hτ ki) with hi | hi | hi <;>
      rcases fin3_val_cases (rotLast hτ kj) with hj | hj | hj <;> rw [hi, hj] <;>
        first
        | decide
        | exact absurd (hi ▸ hU1 ki kj hlt hj) (by decide)
        | exact absurd hi (hU2 ki kj hlt hj)
    · intro _ _ _ _ hxj; rw [(image1_eq_pair hxj).2.1]; exact Fin.zero_le _
    · intro _ _ _ _ _ yj _ _ _ _ hxi hlt; rcases image1_eq_pair hxi with ⟨rfl, rfl, rfl⟩
      rcases fin3_val_cases yj with rfl | rfl | rfl <;>
        simp only [image1, List.cons_append, List.nil_append] at hlt <;>
        exact absurd (le_hd hlt) (by decide)
    · intro _ _ _ _ _ _ _ _ _ _ _ _ hxi hxj _
      rw [(image1_eq_pair hxi).2.1, (image1_eq_pair hxj).2.1]

/-- `stepLamB` preserves and reflects `IsPerfectlyClustering` on `twoFactorSet1` words starting
with `letA` and ending with `letC`. -/
theorem isPerfectlyClustering_stepLamB_iff {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hw_last : w.getLast? = some letC) (hs1 : factK 2 w ⊆ twoFactorSet1) :
    (stepLamB w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  obtain ⟨τ, rfl⟩ := exists_decode1_of_s1 (by rw [hw_head]; decide) (by rw [hw_last]; decide) hs1
  have hτ : τ ≠ [] := by rintro rfl; simp at hw_head
  rw [stepLamB_flatMap_decode1, pc_image1_iff_conds hτ,
    pc_decode1_iff_conds hτ (decode1_no_cyclic_12 hτ hw_head hw_last hs1)]

/-- Backward BWT clustering preservation: if `stepLamB w` is perfectly clustering (for `w` in
`twoFactorSet1` starting with `letA` and ending with `letC`), then `w` is perfectly clustering. -/
theorem isPerfectlyClustering_of_stepLamB {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hw_last : w.getLast? = some letC) (hs1 : factK 2 w ⊆ twoFactorSet1)
    (hpc : (stepLamB w).IsPerfectlyClustering) : w.IsPerfectlyClustering :=
  (isPerfectlyClustering_stepLamB_iff hw_head hw_last hs1).mp hpc

end TokenCodeMachinery

/-! ### Section 3: Duals and Lyndon/BWT invariance for `stepRhoB` on `twoFactorSet3` -/

section StepRhoBDuals

private lemma not_mem_s3_01 : [letA, letB] ∉ twoFactorSet3 := by rw [twoFactorSet3_def]; decide
private lemma not_mem_s3_22 : [letC, letC] ∉ twoFactorSet3 := by rw [twoFactorSet3_def]; decide
private lemma omegaWord_head?_iff {w : List (Fin 3)} {a : Fin 3} :
    (omegaWord w).head? = some (thetaLetter a) ↔ w.getLast? = some a := by
  cases w using List.reverseRecOn with
  | nil => simp
  | append_singleton _ x =>
    rw [omegaWord_append, omegaWord_singleton, List.singleton_append, List.head?_cons,
      List.getLast?_concat, Option.some.injEq, Option.some.injEq]
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [fin3_decide]
private lemma omegaWord_getLast?_iff {w : List (Fin 3)} {a : Fin 3} :
    (omegaWord w).getLast? = some (thetaLetter a) ↔ w.head? = some a := by
  cases w with
  | nil => simp
  | cons x _ =>
    rw [omegaWord_cons, List.getLast?_concat, List.head?_cons, Option.some.injEq, Option.some.injEq]
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [fin3_decide]
private lemma omegaWord_mem_02 {m : List (Fin 3)} (hm : ∀ z ∈ m, z = letA ∨ z = letC) :
    ∀ z ∈ omegaWord m, z = letA ∨ z = letC := fun z hz ↦ by
  simp only [omegaWord_def, List.mem_reverse, thetaWord_def, List.mem_map] at hz
  rcases hz with ⟨y, hy, rfl⟩; rcases hm y hy with rfl | rfl <;> simp
private lemma infix_omegaWord_iff_priv {u w : List (Fin 3)} :
    u <:+: omegaWord w ↔ omegaWord u <:+: w := by
  constructor <;>
  · rintro ⟨s, t, hst⟩; have h := congrArg omegaWord hst
    simp only [omegaWord_append, omegaWord_omegaWord] at h
    exact ⟨omegaWord t, omegaWord s, by simpa [List.append_assoc] using h⟩
private lemma factK_two_omegaWord_s1_of_s3 {w : List (Fin 3)}
    (hs3 : factK 2 w ⊆ twoFactorSet3) : factK 2 (omegaWord w) ⊆ twoFactorSet1 := by
  intro u hu; rcases mem_factK_iff.mp hu with ⟨hinf, hlen⟩
  rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  have hmem : omegaWord [x, y] ∈ twoFactorSet3 := hs3 (mem_factK_iff.mpr
    ⟨infix_omegaWord_iff_priv.mp hinf, by simp [omegaWord_def, thetaWord_def]⟩)
  rw [twoFactorSet3_def] at hmem; rw [twoFactorSet1_def]
  rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
    revert hmem <;>
    simp only [omegaWord_cons, omegaWord_nil, List.nil_append, List.singleton_append,
      thetaLetter_zero, thetaLetter_one, thetaLetter_two] <;> decide

/-- `stepRhoB` preserves `IsTwoPalindrome` on `twoFactorSet3` words starting with `letA` and
ending with `letC`. -/
theorem isTwoPalindrome_stepRhoB_of_s3 {w : List (Fin 3)} (hw : w.IsTwoPalindrome)
    (hw_head : w.head? = some letA) (hw_last : w.getLast? = some letC)
    (hs3 : factK 2 w ⊆ twoFactorSet3) : (stepRhoB w).IsTwoPalindrome := by
  rw [stepRhoB_def, isTwoPalindrome_omegaWord_iff]
  exact isTwoPalindrome_stepLamB_of_s1 (isTwoPalindrome_omegaWord_iff.mpr hw)
    (by simpa using omegaWord_head?_iff.mpr hw_last)
    (by simpa using omegaWord_getLast?_iff.mpr hw_head) (factK_two_omegaWord_s1_of_s3 hs3)

/-- Under `twoFactorSet3`, `stepRhoB` strictly shortens every word in `pclSet` and maps it either
into `pclSet` or into a two-letter central word `[letA] ++ m ++ [letC]` over `{letA, letC}`. -/
theorem stepRhoB_mem_pclSet_or_twoLetterCentral {w : List (Fin 3)} (hw : w ∈ pclSet)
    (hs3 : factK 2 w ⊆ twoFactorSet3) :
    (stepRhoB w).length < w.length ∧
      (stepRhoB w ∈ pclSet ∨ ∃ m : List (Fin 3), m.Palindrome ∧
        (∀ z ∈ m, z = letA ∨ z = letC) ∧ stepRhoB w = [letA] ++ m ++ [letC] ∧
        (stepRhoB w).IsTwoPalindrome) := by
  have h := stepLamB_mem_pclSet_or_twoLetterCentral (omegaWord_mem_pclSet_iff.mpr hw)
    (factK_two_omegaWord_s1_of_s3 hs3)
  have hlen_om : ∀ u : List (Fin 3), (omegaWord u).length = u.length := fun u ↦ by
    simp [omegaWord_def, thetaWord_def]
  refine ⟨by rw [stepRhoB_def, hlen_om, ← hlen_om w]; exact h.1, ?_⟩
  rcases h.2 with hpcl | ⟨m, hm_pal, hm_alph, hm_eq, hm_tp⟩
  · exact Or.inl (by rw [stepRhoB_def, omegaWord_mem_pclSet_iff]; exact hpcl)
  · exact Or.inr ⟨omegaWord m, palindrome_omegaWord_iff.mpr hm_pal, omegaWord_mem_02 hm_alph,
      by rw [stepRhoB_def, hm_eq]; simp,
      by rw [stepRhoB_def, isTwoPalindrome_omegaWord_iff]; exact hm_tp⟩

/-- Right-inverse cancellation for `stepRhoB` on `twoFactorSet3` words starting with `letA`. -/
theorem stepInvRhoB_stepRhoB_of_s3 {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hs3 : factK 2 w ⊆ twoFactorSet3) : stepInvRhoB (stepRhoB w) = w :=
  stepInvRhoB_stepRhoB (not_infix_of_subset hs3 rfl not_mem_s3_22)
    (not_infix_of_subset hs3 rfl not_mem_s3_01) (by rw [hw_head]; decide)

/-- Lifting `stepRhoB w ∈ pclSet` back to `w ∈ pclSet` on `twoFactorSet3` words. -/
theorem mem_pclSet_of_stepRhoB_mem_pclSet {w : List (Fin 3)}
    (hw_head : w.head? = some letA) (hs3 : factK 2 w ⊆ twoFactorSet3)
    (hu : stepRhoB w ∈ pclSet) : w ∈ pclSet := by
  rw [← omegaWord_mem_pclSet_iff]
  exact mem_pclSet_of_stepLamB_mem_pclSet (by simpa using omegaWord_getLast?_iff.mpr hw_head)
    (factK_two_omegaWord_s1_of_s3 hs3) (by rwa [stepRhoB_def, omegaWord_mem_pclSet_iff] at hu)

/-- Lifting a two-letter central image `stepRhoB w = [letA] ++ m ++ [letC]` back to `w ∈ pclSet`
when `letB ∈ w` and `factK 2 w ⊆ twoFactorSet3`. -/
theorem mem_pclSet_of_stepRhoB_twoLetterCentral {w m : List (Fin 3)}
    (hw_head : w.head? = some letA) (h1 : letB ∈ w) (hs3 : factK 2 w ⊆ twoFactorSet3)
    (hm_pal : m.Palindrome) (hm_alph : ∀ z ∈ m, z = letA ∨ z = letC)
    (hu_eq : stepRhoB w = [letA] ++ m ++ [letC]) (hu_tp : (stepRhoB w).IsTwoPalindrome) :
    w ∈ pclSet := by
  rw [← omegaWord_mem_pclSet_iff]
  have h1' : letB ∈ omegaWord w := by
    simp only [omegaWord_def, List.mem_reverse, thetaWord_def, List.mem_map]
    exact ⟨letB, h1, thetaLetter_one⟩
  have hu_eq' : stepLamB (omegaWord w) = [letA] ++ omegaWord m ++ [letC] := by
    have := congrArg omegaWord hu_eq; rw [stepRhoB_def, omegaWord_omegaWord] at this
    simpa [List.append_assoc] using this
  exact mem_pclSet_of_stepLamB_twoLetterCentral
    (by simpa using omegaWord_getLast?_iff.mpr hw_head) h1' (factK_two_omegaWord_s1_of_s3 hs3)
    (palindrome_omegaWord_iff.mpr hm_pal) (omegaWord_mem_02 hm_alph) hu_eq'
    (by rwa [stepRhoB_def, isTwoPalindrome_omegaWord_iff] at hu_tp)

/-! #### `stepRhoB` token code on `twoFactorSet3` -/

private def decode3 : Fin 3 → List (Fin 3) | 0 => [0, 2] | 1 => [1] | 2 => [1, 2]
private def image3 : Fin 3 → List (Fin 3) | 0 => [0, 2] | 1 => [1] | 2 => [2]
private def perm13 : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1
private def perm31 : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0
private lemma decode3_len (x : Fin 3) : (decode3 x).length = 1 ∨ (decode3 x).length = 2 := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma image3_len (x : Fin 3) : (image3 x).length = 1 ∨ (image3 x).length = 2 := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma decode3_ne_nil (x : Fin 3) : decode3 x ≠ [] := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma image3_ne_nil (x : Fin 3) : image3 x ≠ [] := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;> decide
private lemma decode3_eq_pair {x a b : Fin 3} (h : decode3 x = [a, b]) :
    b = 2 ∧ ((x = 0 ∧ a = 0) ∨ (x = 2 ∧ a = 1)) := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;>
    simp only [decode3, List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  · exact ⟨h.2.symm, Or.inl ⟨rfl, h.1.symm⟩⟩
  · exact ⟨h.2.symm, Or.inr ⟨rfl, h.1.symm⟩⟩
private lemma image3_eq_pair {x a b : Fin 3} (h : image3 x = [a, b]) :
    x = 0 ∧ a = 0 ∧ b = 2 := by
  rcases fin3_val_cases x with rfl | rfl | rfl <;>
    simp only [image3, List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  exact ⟨rfl, h.1.symm, h.2.symm⟩
private lemma omegaWord_flatMap {f g : Fin 3 → List (Fin 3)} {p : Fin 3 → Fin 3}
    (hfg : ∀ x, omegaWord (f x) = g (p x)) :
    ∀ τ : List (Fin 3), omegaWord (τ.flatMap f) = (τ.reverse.map p).flatMap g
  | [] => by simp
  | x :: τ => by
    simp only [List.flatMap_cons, omegaWord_append, omegaWord_flatMap hfg τ, hfg x,
      List.reverse_cons, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_nil, List.append_nil]
private lemma image3_step_lt (a b : Fin 3) (hab : a < b) (u v : List (Fin 3)) :
    image3 a ++ u < image3 b ++ v := by
  rcases fin3_val_cases a with rfl | rfl | rfl <;> rcases fin3_val_cases b with rfl | rfl | rfl
  all_goals first | exact absurd hab (by decide) | exact lt_hd (by decide)
private lemma strictMono_image3 : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap image3 :=
  strictMono_flatMap_of_step image3_ne_nil fun a b hab _ _ ↦ image3_step_lt a b hab _ _
private lemma decode3_step_lt_of_head_lt2 {t₁ t₂ : List (Fin 3)}
    (ht1 : ∀ c r, t₁ = c :: r → c < (2 : Fin 3))
    (a b : Fin 3) (hab : a < b) (s₁ s₂ : List (Fin 3)) :
    decode3 a ++ (s₁.flatMap decode3 ++ t₁) < decode3 b ++ (s₂.flatMap decode3 ++ t₂) := by
  rcases fin3_val_cases a with rfl | rfl | rfl <;> rcases fin3_val_cases b with rfl | rfl | rfl
  all_goals first
    | exact absurd hab (by decide) | exact lt_hd (by decide : (0 : Fin 3) < 1)
    | (simp only [decode3, List.cons_append, List.nil_append]; apply lt_cons 1
       cases s₁ with
       | nil => cases t₁ with
         | nil => exact (List.lt_iff_lex_lt _ _).mpr List.Lex.nil
         | cons c r => exact lt_hd (ht1 c r rfl)
       | cons c _ =>
         rcases fin3_val_cases c with rfl | rfl | rfl <;>
           simp only [List.flatMap_cons, decode3, List.cons_append, List.nil_append] <;>
           exact lt_hd (by decide))
private lemma strictMono_decode3 : StrictMono fun τ : List (Fin 3) ↦ τ.flatMap decode3 :=
  strictMono_flatMap_of_step decode3_ne_nil fun a b hab s₁ s₂ ↦ by
    simpa using decode3_step_lt_of_head_lt2 (t₁ := []) (t₂ := []) (by simp) a b hab s₁ s₂
private lemma decode3_app_lt_iff {a b : Fin 3} (ha : a < 2) (hb : b < 2)
    {σ₁ σ₂ : List (Fin 3)} (hl : σ₁.length = σ₂.length) (hne : σ₁ ≠ σ₂) :
    σ₁.flatMap decode3 ++ [a] < σ₂.flatMap decode3 ++ [b] ↔ σ₁ < σ₂ :=
  flatMap_app_lt_iff (decode3_step_lt_of_head_lt2 fun _ _ h ↦ (List.cons.inj h).1 ▸ ha)
    (decode3_step_lt_of_head_lt2 fun _ _ h ↦ (List.cons.inj h).1 ▸ hb) hl hne
private lemma image3_app_lt_iff {t₁ t₂ σ₁ σ₂ : List (Fin 3)}
    (hl : σ₁.length = σ₂.length) (hne : σ₁ ≠ σ₂) :
    σ₁.flatMap image3 ++ t₁ < σ₂.flatMap image3 ++ t₂ ↔ σ₁ < σ₂ :=
  flatMap_app_lt_iff (fun a b hab _ _ ↦ image3_step_lt a b hab _ _)
    (fun a b hab _ _ ↦ image3_step_lt a b hab _ _) hl hne

private lemma exists_decode3_of_s3 {w : List (Fin 3)} (hh : w.head? ≠ some letC)
    (hl : w.getLast? ≠ some letA) (hs3 : factK 2 w ⊆ twoFactorSet3) :
    ∃ τ : List (Fin 3), w = τ.flatMap decode3 := by
  obtain ⟨τ, hτ⟩ := exists_decode1_of_s1 (mt (thetaLetter_zero ▸ omegaWord_head?_iff).mp hl)
    (mt (thetaLetter_two ▸ omegaWord_getLast?_iff).mp hh) (factK_two_omegaWord_s1_of_s3 hs3)
  refine ⟨τ.reverse.map perm13, ?_⟩
  rw [← omegaWord_omegaWord w, hτ, omegaWord_flatMap (g := decode3) (p := perm13) (fun x ↦ by
    rcases fin3_val_cases x with rfl | rfl | rfl <;>
      simp [decode1, decode3, perm13, omegaWord_cons, omegaWord_nil,
        thetaLetter_zero, thetaLetter_one, thetaLetter_two])]

private lemma stepRhoB_flatMap_decode3 (τ : List (Fin 3)) :
    stepRhoB (τ.flatMap decode3) = τ.flatMap image3 := by
  have hd : ∀ x, omegaWord (decode3 x) = decode1 (perm31 x) := fun x ↦ by
    rcases fin3_val_cases x with rfl | rfl | rfl <;>
      simp [decode1, decode3, perm31, omegaWord_cons, omegaWord_nil,
        thetaLetter_zero, thetaLetter_one, thetaLetter_two]
  have hi : ∀ x, omegaWord (image1 x) = image3 (perm13 x) := fun x ↦ by
    rcases fin3_val_cases x with rfl | rfl | rfl <;>
      simp [image1, image3, perm13, omegaWord_cons, omegaWord_nil,
        thetaLetter_zero, thetaLetter_one, thetaLetter_two]
  rw [stepRhoB_def, omegaWord_flatMap hd, stepLamB_flatMap_decode1, omegaWord_flatMap hi,
    ← List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : perm13 ∘ perm31 = id := funext fun x ↦ by
    rcases fin3_val_cases x with rfl | rfl | rfl <;> rfl
  simp [hcomp]

/-- `stepRhoB` preserves and reflects `IsLyndon` on `twoFactorSet3` words starting with `letA`
and ending with `letC`. -/
theorem isLyndon_stepRhoB_iff {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hw_last : w.getLast? = some letC) (hs3 : factK 2 w ⊆ twoFactorSet3) :
    (stepRhoB w).IsLyndon ↔ w.IsLyndon := by
  obtain ⟨τ, rfl⟩ := exists_decode3_of_s3 (by rw [hw_head]; decide) (by rw [hw_last]; decide) hs3
  rw [stepRhoB_flatMap_decode3]
  have hu_head : (τ.flatMap image3).head? = some 0 := by
    cases τ with
    | nil => simp at hw_head
    | cons x _ =>
      rcases fin3_val_cases x with rfl | rfl | rfl <;> simp [decode3, image3] at hw_head ⊢
  rw [isLyndon_flatMap_iff image3_len image3_ne_nil strictMono_image3
      (fun _ _ _ h ↦ by rcases image3_eq_pair h with ⟨_, _, rfl⟩; decide) hu_head,
    isLyndon_flatMap_iff decode3_len decode3_ne_nil strictMono_decode3
      (fun _ _ _ h ↦ by rw [(decode3_eq_pair h).1]; decide) hw_head]

private def PcCond3 (τ : List (Fin 3)) (hτ : τ ≠ []) : Prop :=
  (∀ i j : Fin τ.length, τ.rotate i < τ.rotate j → rotLast hτ i = 1 → rotLast hτ j = 1) ∧
  (∀ i j : Fin τ.length, τ.rotate i < τ.rotate j → rotLast hτ j = 2 → rotLast hτ i ≠ 0)

private lemma pc_decode3_iff_conds {τ : List (Fin 3)} (hτ : τ ≠ []) :
    (τ.flatMap decode3).IsPerfectlyClustering ↔ PcCond3 τ hτ := by
  constructor
  · intro hpc; refine ⟨fun i j hij hil ↦ ?_, fun i j hij hjl hil ↦ ?_⟩
    · have hle := pc_boundary_le decode3_ne_nil strictMono_decode3 hτ hpc hij; rw [hil] at hle
      rcases fin3_val_cases (rotLast hτ j) with h | h | h <;>
        rw [h] at hle ⊢ <;> exact absurd hle (by decide)
    · obtain ⟨i', j', σ₂, σ₁, hi', hj', hlen, hne', hσ_lt⟩ :=
        extract_zero_two_rotations hτ hij hil hjl
      have hle := pc_mid_le_m decode3_ne_nil hτ hpc hi' hj' (a₁ := 0) (b₁ := 2) (a₂ := 1)
        (b₂ := 2) rfl rfl
        (lt_cons 2 ((decode3_app_lt_iff (by decide) (by decide) hlen hne').mpr hσ_lt))
      exact absurd hle (by decide)
  · rintro ⟨hC1, hC2⟩
    refine pc_flatMap_back decode3_len decode3_ne_nil strictMono_decode3 hτ ?_ ?_ ?_ ?_
    · intro ki kj hlt
      rcases fin3_val_cases (rotLast hτ ki) with hi | hi | hi <;>
      rcases fin3_val_cases (rotLast hτ kj) with hj | hj | hj <;>
        rw [hi, hj] <;> first | decide | exact absurd (hj ▸ hC1 ki kj hlt hi) (by decide)
    · intro ki _ _ _ hxj
      rcases fin3_val_cases (rotLast hτ ki) with hi | hi | hi <;>
      rcases (decode3_eq_pair hxj).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rw [hi] <;> decide
    · intro _ _ _ _ _ yj _ _ _ _ hxi hlt; obtain ⟨rfl, _⟩ := decode3_eq_pair hxi
      rcases fin3_val_cases yj with rfl | rfl | rfl <;>
        simp only [decode3, List.cons_append, List.nil_append] at hlt <;>
        exact absurd (le_hd hlt) (by decide)
    · intro ki kj _ _ _ _ _ _ _ _ hki hkj hxi hxj hlt
      obtain ⟨rfl, hxa⟩ := decode3_eq_pair hxi; obtain ⟨rfl, hxb⟩ := decode3_eq_pair hxj
      rcases hxa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | decide | exfalso
      exact absurd_of_zero_two_cons_lt hτ hki hkj
        ((decode3_app_lt_iff (by decide) (by decide) (len_eq_of_rot_cons hki hkj)
          (rot_ne_of_head_ne hki hkj (by decide))).mp (lt_tail hlt)) hC2

private lemma pc_image3_iff_conds {τ : List (Fin 3)} (hτ : τ ≠ []) :
    (τ.flatMap image3).IsPerfectlyClustering ↔ PcCond3 τ hτ := by
  constructor
  · intro hpc; refine ⟨fun i j hij hil ↦ ?_, fun i j hij hjl hil ↦ ?_⟩
    · have hle := pc_boundary_le image3_ne_nil strictMono_image3 hτ hpc hij; rw [hil] at hle
      rcases fin3_val_cases (rotLast hτ j) with h | h | h <;>
        rw [h] at hle ⊢ <;> exact absurd hle (by decide)
    · obtain ⟨i', j', σ₂, σ₁, hi', hj', hlen, hne', hσ_lt⟩ :=
        extract_zero_two_rotations hτ hij hil hjl
      have hle := pc_mid_le_b image3_ne_nil hτ hpc hi' (a := 0) (b := 2) rfl (by
        rw [hj', List.flatMap_cons]; exact lt_cons 2
          (by simpa using (image3_app_lt_iff (t₁ := [0]) (t₂ := []) hlen hne').mpr hσ_lt))
      rcases fin3_val_cases (rotLast hτ j') with h | h | h <;>
        rw [h] at hle <;> exact absurd hle (by decide)
  · rintro ⟨hC1, hC2⟩
    refine pc_flatMap_back image3_len image3_ne_nil strictMono_image3 hτ ?_ ?_ ?_ ?_
    · intro ki kj hlt
      rcases fin3_val_cases (rotLast hτ ki) with hi | hi | hi <;>
      rcases fin3_val_cases (rotLast hτ kj) with hj | hj | hj <;>
        rw [hi, hj] <;> first | decide | exact absurd (hj ▸ hC1 ki kj hlt hi) (by decide)
    · intro _ _ _ _ hxj; rw [(image3_eq_pair hxj).2.1]; exact Fin.zero_le _
    · intro ki kj _ _ _ yj _ _ hki hkj hxi hlt; rcases image3_eq_pair hxi with ⟨rfl, rfl, rfl⟩
      rcases fin3_val_cases yj with rfl | rfl | rfl <;>
        simp only [image3, List.cons_append, List.nil_append] at hlt <;>
        first
        | exact absurd (le_hd hlt) (by decide)
        | exact absurd_of_zero_two_cons_lt hτ hki hkj
            ((image3_app_lt_iff (t₁ := [0]) (t₂ := []) (len_eq_of_rot_cons hki hkj)
              (rot_ne_of_head_ne hki hkj (by decide))).mp (by simpa using lt_tail hlt)) hC2
    · intro _ _ _ _ _ _ _ _ _ _ _ _ hxi hxj _
      rw [(image3_eq_pair hxi).2.1, (image3_eq_pair hxj).2.1]

/-- `stepRhoB` preserves and reflects `IsPerfectlyClustering` on `twoFactorSet3` words starting
with `letA` and ending with `letC`. -/
theorem isPerfectlyClustering_stepRhoB_iff {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hw_last : w.getLast? = some letC) (hs3 : factK 2 w ⊆ twoFactorSet3) :
    (stepRhoB w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  obtain ⟨τ, rfl⟩ := exists_decode3_of_s3 (by rw [hw_head]; decide) (by rw [hw_last]; decide) hs3
  have hτ : τ ≠ [] := by rintro rfl; simp at hw_head
  rw [stepRhoB_flatMap_decode3, pc_image3_iff_conds hτ, pc_decode3_iff_conds hτ]

/-- Backward BWT clustering preservation: if `stepRhoB w` is perfectly clustering (for `w` in
`twoFactorSet3` starting with `letA` and ending with `letC`), then `w` is perfectly clustering. -/
theorem isPerfectlyClustering_of_stepRhoB {w : List (Fin 3)} (hw_head : w.head? = some letA)
    (hw_last : w.getLast? = some letC) (hs3 : factK 2 w ⊆ twoFactorSet3)
    (hpc : (stepRhoB w).IsPerfectlyClustering) : w.IsPerfectlyClustering :=
  (isPerfectlyClustering_stepRhoB_iff hw_head hw_last hs3).mp hpc

end StepRhoBDuals

end Papers.arxiv_2406_16410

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

public import PaperLib.Combinatorics.Words.PalindromicClosure
public import PaperLib.Combinatorics.Words.PalindromicBWT
public import Papers.arxiv_2406_16410.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Free-Group Automorphisms, Positive-Word Steps, and the `abac` Chain

Formalizes Section 4 of Lapointe and Plourde-Hébert (*"Perfectly Clustering Words and Iterated
Palindromes over a Ternary Alphabet"*, `arXiv:2406.16410`, EPTCS 403, 2024, pp. 134–138) under
standard Lean axioms: free-group automorphisms `lambdaA`, `lambdaB`, `rhoB`, `rhoC`, positive-word
embeddings and reversal `revFreeGroup`, positive-word step maps `stepLamB`/`stepInvLamB`/
`stepRhoB`/`stepInvRhoB` preserving two-palindromes and special factorizations, and the backward
direction of Proposition `\ref{P1}` (`iteratedPal_mem_P1Set_of_isAcAbStar`).
-/

public section

namespace Papers.arxiv_2406_16410

private lemma fin3_decide :
    ((0 : Fin 3) = 1 ↔ False) ∧ ((0 : Fin 3) = 2 ↔ False) ∧ ((1 : Fin 3) = 0 ↔ False) ∧
    ((1 : Fin 3) = 2 ↔ False) ∧ ((2 : Fin 3) = 0 ↔ False) ∧ ((2 : Fin 3) = 1 ↔ False) := by
  decide

/-! ### Section 4: Free-group automorphisms and word embeddings -/

section FreeGroupAutomorphisms

private def mkFreeAut (f g : Fin 3 → FreeGroup (Fin 3))
    (hgf : ∀ x : Fin 3, FreeGroup.lift g (f x) = FreeGroup.of x := by
      intro x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [fin3_decide])
    (hfg : ∀ x : Fin 3, FreeGroup.lift f (g x) = FreeGroup.of x := by
      intro x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [fin3_decide]) :
    FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  MonoidHom.toMulEquiv (FreeGroup.lift f) (FreeGroup.lift g)
    (by apply FreeGroup.ext_hom; intro x; simpa using hgf x)
    (by apply FreeGroup.ext_hom; intro x; simpa using hfg x)

/-- The free-group automorphism $\lambda_a$: $a \mapsto a$, $b \mapsto ab$, $c \mapsto ac$. -/
def lambdaA : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  mkFreeAut (fun x ↦ if x = 0 then FreeGroup.of 0 else FreeGroup.of 0 * FreeGroup.of x)
    (fun x ↦ if x = 0 then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹ * FreeGroup.of x)
/-- The free-group automorphism $\lambda_b$: $a \mapsto ab^{-1}$, $b \mapsto b$, $c \mapsto bc$. -/
def lambdaB : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  mkFreeAut (fun x ↦ if x = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹
      else if x = 1 then FreeGroup.of 1 else FreeGroup.of 1 * FreeGroup.of 2)
    (fun x ↦ if x = 0 then FreeGroup.of 0 * FreeGroup.of 1
      else if x = 1 then FreeGroup.of 1 else (FreeGroup.of 1)⁻¹ * FreeGroup.of 2)
/-- The free-group automorphism $\rho_b$: $a \mapsto ab$, $b \mapsto b$, $c \mapsto b^{-1}c$. -/
def rhoB : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  mkFreeAut (fun x ↦ if x = 0 then FreeGroup.of 0 * FreeGroup.of 1
      else if x = 1 then FreeGroup.of 1 else (FreeGroup.of 1)⁻¹ * FreeGroup.of 2)
    (fun x ↦ if x = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹
      else if x = 1 then FreeGroup.of 1 else FreeGroup.of 1 * FreeGroup.of 2)
/-- The free-group automorphism $\rho_c$: $a \mapsto ac$, $b \mapsto bc$, $c \mapsto c$. -/
def rhoC : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  mkFreeAut (fun x ↦ if x = 2 then FreeGroup.of 2 else FreeGroup.of x * FreeGroup.of 2)
    (fun x ↦ if x = 2 then FreeGroup.of 2 else FreeGroup.of x * (FreeGroup.of 2)⁻¹)

@[simp] theorem lambdaA_apply_of (x : Fin 3) : lambdaA (FreeGroup.of x) =
    if x = 0 then FreeGroup.of 0 else FreeGroup.of 0 * FreeGroup.of x := by
      simp [lambdaA, mkFreeAut]
@[simp] theorem lambdaB_apply_of (x : Fin 3) : lambdaB (FreeGroup.of x) =
    if x = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹
    else if x = 1 then FreeGroup.of 1 else FreeGroup.of 1 * FreeGroup.of 2 := by
  simp [lambdaB, mkFreeAut]
@[simp] theorem rhoB_apply_of (x : Fin 3) : rhoB (FreeGroup.of x) =
    if x = 0 then FreeGroup.of 0 * FreeGroup.of 1
    else if x = 1 then FreeGroup.of 1 else (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 := by
  simp [rhoB, mkFreeAut]
@[simp] theorem rhoC_apply_of (x : Fin 3) : rhoC (FreeGroup.of x) =
    if x = 2 then FreeGroup.of 2 else FreeGroup.of x * FreeGroup.of 2 := by simp [rhoC, mkFreeAut]

@[simp] theorem lambdaB_symm : lambdaB.symm = rhoB := by
  apply MulEquiv.ext; intro g; apply lambdaB.injective; rw [lambdaB.apply_symm_apply]
  have h : lambdaB.toMonoidHom.comp rhoB.toMonoidHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro x
    rcases fin3_cases x with rfl | rfl | rfl <;> simp [fin3_decide]
  exact (DFunLike.congr_fun h g).symm
@[simp] theorem rhoB_symm : rhoB.symm = lambdaB := by rw [← lambdaB_symm]; rfl

/-- Embedding of positive ternary words into `FreeGroup (Fin 3)`. -/
def wordToFreeGroup (w : List (Fin 3)) : FreeGroup (Fin 3) := (w.map FreeGroup.of).prod
lemma wordToFreeGroup_def (w : List (Fin 3)) :
    wordToFreeGroup w = (w.map FreeGroup.of).prod := by unfold wordToFreeGroup; rfl
@[simp] theorem wordToFreeGroup_nil : wordToFreeGroup [] = 1 := by rw [wordToFreeGroup_def]; rfl
theorem wordToFreeGroup_singleton (x : Fin 3) :
    wordToFreeGroup [x] = FreeGroup.of x := by rw [wordToFreeGroup_def]; simp
@[simp] theorem wordToFreeGroup_cons (x : Fin 3) (w : List (Fin 3)) :
    wordToFreeGroup (x :: w) = FreeGroup.of x * wordToFreeGroup w := by
  rw [wordToFreeGroup_def, wordToFreeGroup_def]; simp
@[simp] theorem wordToFreeGroup_append (u v : List (Fin 3)) :
    wordToFreeGroup (u ++ v) = wordToFreeGroup u * wordToFreeGroup v := by
  rw [wordToFreeGroup_def, wordToFreeGroup_def, wordToFreeGroup_def]; simp

private lemma isReduced_map_true : ∀ w : List (Fin 3),
    FreeGroup.IsReduced (w.map fun x ↦ (x, true))
  | [] => FreeGroup.IsReduced.nil | [_] => FreeGroup.IsReduced.singleton
  | _ :: y :: t => FreeGroup.isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, isReduced_map_true (y :: t)⟩

/-- Positive words inject into `FreeGroup (Fin 3)`. -/
theorem wordToFreeGroup_injective : Function.Injective wordToFreeGroup := by
  have hmk : ∀ w, wordToFreeGroup w = FreeGroup.mk (w.map fun x ↦ (x, true)) := fun w ↦ by
    induction w with
    | nil => simp [FreeGroup.one_eq_mk]
    | cons _ _ ih => rw [wordToFreeGroup_cons, ih, FreeGroup.of]; simp
  intro u v huv; rw [hmk, hmk] at huv; rcases FreeGroup.Red.exact.mp huv with ⟨_, huL, hvL⟩
  exact List.map_injective_iff.mpr (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    (((isReduced_map_true u).red_iff_eq.mp huL).symm.trans
      ((isReduced_map_true v).red_iff_eq.mp hvL))

private def revFreeGroupFun : FreeGroup (Fin 3) →* (FreeGroup (Fin 3))ᵐᵒᵖ :=
  FreeGroup.lift fun x ↦ MulOpposite.op (FreeGroup.of x)

/-- The reversal anti-automorphism on `FreeGroup (Fin 3)`. -/
def revFreeGroup : FreeGroup (Fin 3) ≃* (FreeGroup (Fin 3))ᵐᵒᵖ :=
  MonoidHom.toMulEquiv revFreeGroupFun
    { toFun := fun y ↦ (revFreeGroupFun y.unop).unop
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [MulOpposite.unop_mul, map_mul] }
    (by apply FreeGroup.ext_hom; intro x; simp [revFreeGroupFun])
    (by
      ext y; obtain ⟨g, rfl⟩ := MulOpposite.op_surjective y
      change revFreeGroupFun (revFreeGroupFun g).unop = MulOpposite.op g
      induction g with
      | one => simp | of _ | inv_of _ => simp [revFreeGroupFun]
      | mul _ _ ha hb =>
        simp only [map_mul, MulOpposite.unop_mul]; rw [hb, ha, ← MulOpposite.op_mul])

@[simp] theorem revFreeGroup_apply_of (x : Fin 3) :
    revFreeGroup (FreeGroup.of x) = MulOpposite.op (FreeGroup.of x) := by
  simp [revFreeGroup, revFreeGroupFun]
@[simp] theorem revFreeGroup_wordToFreeGroup (w : List (Fin 3)) :
    revFreeGroup (wordToFreeGroup w) = MulOpposite.op (wordToFreeGroup w.reverse) := by
  induction w with
  | nil => simp
  | cons _ _ ih =>
    simp only [wordToFreeGroup_cons, map_mul, revFreeGroup_apply_of, ih, List.reverse_cons,
      wordToFreeGroup_append, wordToFreeGroup_nil, mul_one]; rw [← MulOpposite.op_mul]

/-- A positive word is a palindrome iff its image under `revFreeGroup` equals its opposite. -/
theorem revFreeGroup_eq_op_iff {w : List (Fin 3)} :
    revFreeGroup (wordToFreeGroup w) = MulOpposite.op (wordToFreeGroup w) ↔ w.Palindrome := by
  rw [revFreeGroup_wordToFreeGroup]
  exact ⟨fun h ↦ List.Palindrome.of_reverse_eq
    (wordToFreeGroup_injective (MulOpposite.op_injective h)), fun h ↦ by rw [h.reverse_eq]⟩

/-- Conjugation identity: $(\rho_b(g))^R = b \, \rho_b(g^R) \, b^{-1}$ in `MulOpposite`. -/
theorem revFreeGroup_rhoB (g : FreeGroup (Fin 3)) :
    revFreeGroup (rhoB g) = (MulOpposite.op (FreeGroup.of letB))⁻¹ *
      MulOpposite.op (rhoB (revFreeGroup g).unop) * MulOpposite.op (FreeGroup.of letB) := by
  have hhom : revFreeGroup.toMonoidHom.comp rhoB.toMonoidHom =
      { toFun := fun z ↦ (MulOpposite.op (FreeGroup.of letB))⁻¹ *
          MulOpposite.op (rhoB (revFreeGroup z).unop) * MulOpposite.op (FreeGroup.of letB)
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp [MulOpposite.op_mul, mul_assoc] } := by
    apply FreeGroup.ext_hom; intro x; rcases fin3_cases x with rfl | rfl | rfl <;>
      simp [fin3_decide, mul_assoc, ← MulOpposite.op_inv, ← MulOpposite.op_mul]
  exact DFunLike.congr_fun hhom g

/-- Justin's left morphism $\mu_a$ lifts to $\lambda_a$ in `FreeGroup (Fin 3)`. -/
theorem wordToFreeGroup_justinLeft_letA : ∀ w : List (Fin 3),
    wordToFreeGroup (List.justinLeft letA w) = lambdaA (wordToFreeGroup w)
  | [] => by simp | x :: t => by
    rw [List.justinLeft_cons, wordToFreeGroup_append, wordToFreeGroup_justinLeft_letA t]
    rcases fin3_cases x with rfl | rfl | rfl <;> simp [fin3_decide]

/-- Justin's right morphism $\tilde{\mu}_c$ lifts to $\rho_c$ in `FreeGroup (Fin 3)`. -/
theorem wordToFreeGroup_justinRight_letC : ∀ w : List (Fin 3),
    wordToFreeGroup (List.justinRight letC w) = rhoC (wordToFreeGroup w)
  | [] => by simp | x :: t => by
    rw [List.justinRight_cons, wordToFreeGroup_append, wordToFreeGroup_justinRight_letC t]
    rcases fin3_cases x with rfl | rfl | rfl <;> simp [fin3_decide]

end FreeGroupAutomorphisms

/-! ### Positive-word realization of $\lambda_b$ and $\rho_b$ -/

section PositiveSteps

/-- Positive-word realization of $\lambda_b$, contracting every `0 :: 1` factor to `0`. -/
def stepLamB : List (Fin 3) → List (Fin 3)
  | [] => [] | [x] => [x] | 0 :: 1 :: t => 0 :: stepLamB t | x :: y :: t => x :: stepLamB (y :: t)
/-- Positive-word inverse of `stepLamB` (realizing $\rho_b$ on valid words). -/
def stepInvLamB : List (Fin 3) → List (Fin 3)
  | [] => [] | [0] => [0, 1] | [x] => [x] | 0 :: 2 :: t => 0 :: 2 :: stepInvLamB t
  | 0 :: y :: t => 0 :: 1 :: stepInvLamB (y :: t) | x :: y :: t => x :: stepInvLamB (y :: t)
/-- Positive-word realization of $\rho_b$ via the antimorphism $\omega$. -/
def stepRhoB (w : List (Fin 3)) : List (Fin 3) := omegaWord (stepLamB (omegaWord w))
/-- Positive-word inverse of `stepRhoB` (realizing $\lambda_b$ on valid words) via $\omega$. -/
def stepInvRhoB (w : List (Fin 3)) : List (Fin 3) := omegaWord (stepInvLamB (omegaWord w))
lemma stepRhoB_def (w : List (Fin 3)) :
    stepRhoB w = omegaWord (stepLamB (omegaWord w)) := by unfold stepRhoB; rfl
lemma stepInvRhoB_def (w : List (Fin 3)) :
    stepInvRhoB w = omegaWord (stepInvLamB (omegaWord w)) := by unfold stepInvRhoB; rfl

@[simp] lemma stepLamB_nil : stepLamB [] = [] := by simp [stepLamB]
@[simp] lemma stepLamB_singleton_zero : stepLamB [0] = [0] := by simp [stepLamB]
lemma stepLamB_singleton (x : Fin 3) : stepLamB [x] = [x] := by
  rcases fin3_cases x with rfl | rfl | rfl <;> simp [stepLamB]
@[simp] lemma stepLamB_cons_zero_one (t : List (Fin 3)) :
    stepLamB (0 :: 1 :: t) = 0 :: stepLamB t := by simp [stepLamB]
@[simp] lemma stepLamB_cons_zero_two (t : List (Fin 3)) :
    stepLamB (0 :: 2 :: t) = 0 :: stepLamB (2 :: t) := by simp [stepLamB]
@[simp] lemma stepLamB_cons_one (t : List (Fin 3)) :
    stepLamB (1 :: t) = 1 :: stepLamB t := by cases t <;> simp [stepLamB]
@[simp] lemma stepLamB_cons_two (t : List (Fin 3)) :
    stepLamB (2 :: t) = 2 :: stepLamB t := by cases t <;> simp [stepLamB]
private lemma stepLamB_cons_cons (x y : Fin 3) (t : List (Fin 3)) : stepLamB (x :: y :: t) =
    if x = 0 ∧ y = 1 then 0 :: stepLamB t else x :: stepLamB (y :: t) := by
  rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
    simp [stepLamB, fin3_decide]

@[simp] lemma stepInvLamB_nil : stepInvLamB [] = [] := by simp [stepInvLamB]
@[simp] lemma stepInvLamB_singleton_zero : stepInvLamB [0] = [0, 1] := by simp [stepInvLamB]
@[simp] lemma stepInvLamB_cons_zero_two (t : List (Fin 3)) :
    stepInvLamB (0 :: 2 :: t) = 0 :: 2 :: stepInvLamB t := by simp [stepInvLamB]
@[simp] lemma stepInvLamB_cons_one (t : List (Fin 3)) :
    stepInvLamB (1 :: t) = 1 :: stepInvLamB t := by cases t <;> simp [stepInvLamB]
@[simp] lemma stepInvLamB_cons_two (t : List (Fin 3)) :
    stepInvLamB (2 :: t) = 2 :: stepInvLamB t := by cases t <;> simp [stepInvLamB]
private lemma stepInvLamB_cons_cons (x y : Fin 3) (t : List (Fin 3)) : stepInvLamB (x :: y :: t) =
    if x = 0 then (if y = 2 then 0 :: 2 :: stepInvLamB t else 0 :: 1 :: stepInvLamB (y :: t))
    else x :: stepInvLamB (y :: t) := by
  rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
    simp [stepInvLamB, fin3_decide]
private lemma stepInvLamB_cons_zero_ne_two {u : List (Fin 3)} (hne : u ≠ [])
    (hu : u.head? ≠ some 2) : stepInvLamB (0 :: u) = 0 :: 1 :: stepInvLamB u := by
  cases u with | nil => exact absurd rfl hne | cons y _ =>
    rw [stepInvLamB_cons_cons]; simp [show y ≠ 2 by simpa using hu]

private lemma stepLamB_append_of_boundary : ∀ u v : List (Fin 3), v ≠ [] →
    (u.getLast? ≠ some 0 ∨ v.head? ≠ some 1) → stepLamB (u ++ v) = stepLamB u ++ stepLamB v
  | _, [], hv, _ => absurd rfl hv | [], _ :: _, _, _ => by simp
  | [x], b :: _, _, hbd => by
    have hxb : ¬ (x = 0 ∧ b = 1) := by rintro ⟨rfl, rfl⟩; exact hbd.elim (· rfl) (· rfl)
    rw [List.singleton_append, stepLamB_cons_cons]; simp [hxb, stepLamB_singleton]
  | x :: y :: s, b :: v', hv, hbd => by
    rw [List.cons_append, List.cons_append, stepLamB_cons_cons, stepLamB_cons_cons]; split_ifs
    · simp [stepLamB_append_of_boundary s (b :: v') hv
        (by cases s with | nil => left; simp | cons _ _ => simpa using hbd)]
    · rw [← List.cons_append, stepLamB_append_of_boundary (y :: s) (b :: v') hv
        (by simpa using hbd)]; simp
termination_by u => u.length

private lemma stepInvLamB_append_of_boundary : ∀ u v : List (Fin 3), v ≠ [] →
    (u.getLast? ≠ some 0 ∨ v.head? ≠ some 2) →
    stepInvLamB (u ++ v) = stepInvLamB u ++ stepInvLamB v
  | _, [], hv, _ => absurd rfl hv | [], _ :: _, _, _ => by simp
  | [x], b :: _, _, hbd => by
    rcases fin3_cases x with rfl | rfl | rfl
    · have hb : b ≠ 2 := by rintro rfl; exact hbd.elim (· rfl) (· rfl)
      rw [List.singleton_append, stepInvLamB_cons_cons]; simp [hb]
    all_goals simp
  | x :: y :: s, b :: v', hv, hbd => by
    rw [List.cons_append, List.cons_append, stepInvLamB_cons_cons, stepInvLamB_cons_cons]
    split_ifs with hx hy
    · subst hx hy; simp [stepInvLamB_append_of_boundary s (b :: v') hv
        (by cases s with | nil => left; simp | cons _ _ => simpa using hbd)]
    all_goals rw [← List.cons_append,
      stepInvLamB_append_of_boundary (y :: s) (b :: v') hv (by simpa using hbd)]; simp
termination_by u => u.length

private lemma stepRhoB_cons_of (x : Fin 3) (t : List (Fin 3))
    (h : (omegaWord t).getLast? ≠ some 0 ∨ thetaLetter x ≠ 1) :
    stepRhoB (x :: t) = x :: stepRhoB t := by
  rw [stepRhoB_def, omegaWord_cons, stepLamB_append_of_boundary _ _ (by simp)
    (Or.imp_right (by simpa using ·) h), stepLamB_singleton, omegaWord_append, omegaWord_singleton,
    thetaLetter_thetaLetter]; simp [stepRhoB_def]
private lemma stepInvRhoB_cons_of (x : Fin 3) (t : List (Fin 3))
    (h : (omegaWord t).getLast? ≠ some 0 ∨ thetaLetter x ≠ 2) :
    stepInvRhoB (x :: t) = omegaWord (stepInvLamB [thetaLetter x]) ++ stepInvRhoB t := by
  rw [stepInvRhoB_def, omegaWord_cons,
    stepInvLamB_append_of_boundary _ _ (by simp) (Or.imp_right (by simpa using ·) h),
    omegaWord_append]; simp [stepInvRhoB_def]

@[simp] lemma stepRhoB_nil : stepRhoB [] = [] := by simp [stepRhoB_def]
lemma stepRhoB_singleton (x) : stepRhoB [x] = [x] := by simp [stepRhoB_def, stepLamB_singleton]
@[simp] lemma stepRhoB_cons_one_two (t) : stepRhoB (1 :: 2 :: t) = 2 :: stepRhoB t := by
  rw [stepRhoB_def, omegaWord_cons, omegaWord_cons, thetaLetter_two, thetaLetter_one,
    List.append_assoc, show ([0] ++ [1] : List (Fin 3)) = [0, 1] from rfl,
    stepLamB_append_of_boundary _ _ (by simp) (Or.inr (by decide))]; simp [stepRhoB_def]
@[simp] lemma stepRhoB_cons_zero (t : List (Fin 3)) : stepRhoB (0 :: t) = 0 :: stepRhoB t :=
  stepRhoB_cons_of 0 t (Or.inr (by rw [thetaLetter_zero]; decide))
@[simp] lemma stepRhoB_cons_two (t : List (Fin 3)) : stepRhoB (2 :: t) = 2 :: stepRhoB t :=
  stepRhoB_cons_of 2 t (Or.inr (by rw [thetaLetter_two]; decide))
@[simp] lemma stepRhoB_cons_one_zero (t) : stepRhoB (1 :: 0 :: t) = 1 :: stepRhoB (0 :: t) :=
  stepRhoB_cons_of 1 (0 :: t) (Or.inl (by simp [omegaWord_cons]))
@[simp] lemma stepRhoB_cons_one_one (t) : stepRhoB (1 :: 1 :: t) = 1 :: stepRhoB (1 :: t) :=
  stepRhoB_cons_of 1 (1 :: t) (Or.inl (by simp [omegaWord_cons]))

@[simp] lemma stepInvRhoB_nil : stepInvRhoB [] = [] := by simp [stepInvRhoB_def]
@[simp] lemma stepInvRhoB_singleton_zero : stepInvRhoB [0] = [0] := by simp [stepInvRhoB_def]
@[simp] lemma stepInvRhoB_cons_two (t) : stepInvRhoB (2 :: t) = 1 :: 2 :: stepInvRhoB t := by
  simpa [thetaLetter_two] using stepInvRhoB_cons_of 2 t (Or.inr (by rw [thetaLetter_two]; decide))
@[simp] lemma stepInvRhoB_cons_one (t) : stepInvRhoB (1 :: t) = 1 :: stepInvRhoB t := by
  simpa [thetaLetter_one] using stepInvRhoB_cons_of 1 t (Or.inr (by rw [thetaLetter_one]; decide))
@[simp] lemma stepInvRhoB_cons_zero_two (t : List (Fin 3)) :
    stepInvRhoB (0 :: 2 :: t) = 0 :: 2 :: stepInvRhoB t := by
  rw [stepInvRhoB_def, omegaWord_cons, omegaWord_cons, thetaLetter_two, thetaLetter_zero,
    List.append_assoc, show ([0] ++ [2] : List (Fin 3)) = [0, 2] from rfl,
    stepInvLamB_append_of_boundary _ _ (by simp) (Or.inr (by decide))]; simp [stepInvRhoB_def]
@[simp] lemma stepInvRhoB_cons_zero_zero (t : List (Fin 3)) :
    stepInvRhoB (0 :: 0 :: t) = 0 :: stepInvRhoB (0 :: t) := by
  simpa [thetaLetter_zero] using stepInvRhoB_cons_of 0 (0 :: t) (Or.inl (by simp [omegaWord_cons]))
@[simp] lemma stepInvRhoB_cons_zero_one (t : List (Fin 3)) :
    stepInvRhoB (0 :: 1 :: t) = 0 :: stepInvRhoB (1 :: t) := by
  simpa [thetaLetter_zero] using stepInvRhoB_cons_of 0 (1 :: t) (Or.inl (by simp [omegaWord_cons]))

/-- Left inverse cancellation: `stepLamB (stepInvLamB u) = u`. -/
@[simp] theorem stepLamB_stepInvLamB : ∀ u : List (Fin 3), stepLamB (stepInvLamB u) = u
  | [] => by simp | [x] => by rcases fin3_cases x with rfl | rfl | rfl <;> simp
  | x :: y :: s => by
    rw [stepInvLamB_cons_cons]; split_ifs with hx hy
    · subst hx hy; simp [stepLamB_stepInvLamB s]
    · subst hx; simp [stepLamB_stepInvLamB (y :: s)]
    · rcases fin3_cases x with rfl | rfl | rfl
      · exact absurd rfl hx
      all_goals simp [stepLamB_stepInvLamB (y :: s)]
termination_by u => u.length

/-- Left inverse cancellation for $\rho_b$: `stepRhoB (stepInvRhoB u) = u`. -/
@[simp] theorem stepRhoB_stepInvRhoB (u : List (Fin 3)) : stepRhoB (stepInvRhoB u) = u := by
  rw [stepRhoB_def, stepInvRhoB_def, omegaWord_omegaWord, stepLamB_stepInvLamB, omegaWord_omegaWord]

private lemma stepLamB_head? : ∀ w : List (Fin 3), (stepLamB w).head? = w.head?
  | [] => rfl | [x] => by simp [stepLamB_singleton]
  | x :: y :: s => by rw [stepLamB_cons_cons]; split_ifs with h <;> first | simp [h.1] | simp
private lemma nic {α : Type*} {p : List α} {x : α} {t : List α}
    (h : ¬ p <:+: x :: t) : ¬ p <:+: t := fun ht ↦ h (ht.trans (List.suffix_cons x t).isInfix)
private lemma nic₂ {α : Type*} {p : List α} {x y : α} {t : List α}
    (h : ¬ p <:+: x :: y :: t) : ¬ p <:+: t := nic (nic h)

/-- Right inverse cancellation for `stepLamB` under factor constraints. -/
theorem stepInvLamB_stepLamB : ∀ {w : List (Fin 3)}, ¬ [letA, letA] <:+: w →
    ¬ [letB, letC] <:+: w → w.getLast? ≠ some letA → stepInvLamB (stepLamB w) = w
  | [], _, _, _ | [1], _, _, _ | [2], _, _, _ | 0 :: 1 :: [], _, _, _ => by simp
  | [0], _, _, h => absurd rfl h | 0 :: 0 :: s, h00, _, _ => absurd ⟨[], s, rfl⟩ h00
  | 0 :: 1 :: z :: s', h00, h12, hlast => by
    have hhd : (stepLamB (z :: s')).head? = some z := stepLamB_head? _
    have hz2 : (stepLamB (z :: s')).head? ≠ some 2 := by
      rw [hhd]; rintro ⟨⟩; exact h12 ⟨[0], s', rfl⟩
    rw [stepLamB_cons_zero_one, stepInvLamB_cons_zero_ne_two (fun h ↦ by simp [h] at hhd) hz2,
      stepInvLamB_stepLamB (nic₂ h00) (nic₂ h12) (by simpa using hlast)]
  | 0 :: 2 :: s, h00, h12, hlast => by
    simp [stepInvLamB_stepLamB (nic₂ h00) (nic₂ h12) (by cases s <;> simp_all)]
  | 1 :: y :: s, h00, h12, hlast | 2 :: y :: s, h00, h12, hlast => by
    simp [stepInvLamB_stepLamB (nic h00) (nic h12) (by simpa using hlast)]
termination_by w => w.length

private lemma infix_omegaWord_iff {u w : List (Fin 3)} :
    u <:+: omegaWord w ↔ omegaWord u <:+: w := by
  constructor <;>
  · rintro ⟨s, t, hst⟩; have h := congrArg omegaWord hst
    simp only [omegaWord_append, omegaWord_omegaWord] at h
    exact ⟨omegaWord t, omegaWord s, by simpa [List.append_assoc] using h⟩
private lemma omegaWord_getLast?_eq_some_zero_iff {w : List (Fin 3)} :
    (omegaWord w).getLast? = some letA ↔ w.head? = some letC := by
  cases w with | nil => simp | cons x _ =>
    rw [omegaWord_cons, List.getLast?_concat, List.head?_cons]
    rcases fin3_cases x with rfl | rfl | rfl <;> simp [fin3_decide]

/-- Right inverse cancellation for `stepRhoB` under factor constraints. -/
theorem stepInvRhoB_stepRhoB {w : List (Fin 3)} (h22 : ¬ [letC, letC] <:+: w)
    (h01 : ¬ [letA, letB] <:+: w) (hhead : w.head? ≠ some letC) :
    stepInvRhoB (stepRhoB w) = w := by
  rw [stepInvRhoB_def, stepRhoB_def, omegaWord_omegaWord, stepInvLamB_stepLamB
    (fun h ↦ h22 (by simpa [omegaWord_def, thetaWord_def] using infix_omegaWord_iff.mp h))
    (fun h ↦ h01 (by simpa [omegaWord_def, thetaWord_def] using infix_omegaWord_iff.mp h))
    (mt omegaWord_getLast?_eq_some_zero_iff.mp hhead), omegaWord_omegaWord]

/-- Length monotonicity for `stepLamB`. -/
theorem length_stepLamB_le : ∀ w : List (Fin 3), (stepLamB w).length ≤ w.length
  | [] => by simp | [_] => by rw [stepLamB_singleton]
  | x :: y :: s => by
    rw [stepLamB_cons_cons]; split_ifs <;>
      [have := length_stepLamB_le s; have := length_stepLamB_le (y :: s)] <;> (simp; omega)
termination_by w => w.length

/-- Strict length decrease for `stepLamB` when `[letA, letB]` occurs as a factor. -/
theorem length_stepLamB_lt_of_infix : ∀ {w : List (Fin 3)},
    [letA, letB] <:+: w → (stepLamB w).length < w.length
  | [], h => by simp at h | [_], h => by have := h.length_le; simp at this
  | x :: y :: s, h => by
    rw [stepLamB_cons_cons]; split_ifs with hxy
    · have := length_stepLamB_le s; simp; omega
    · rcases h with ⟨a, b, hab⟩
      have hsub : [letA, letB] <:+: y :: s := by
        cases a with
        | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hab
                 exact absurd ⟨hab.1.symm, hab.2.1.symm⟩ hxy
        | cons _ a' => exact ⟨a', b, (List.cons.inj (by simpa using hab)).2⟩
      have := length_stepLamB_lt_of_infix hsub; simp only [List.length_cons] at *; omega
termination_by w => w.length

private lemma length_omegaWord (w : List (Fin 3)) : (omegaWord w).length = w.length := by
  simp [omegaWord_def, thetaWord_def]
/-- Length monotonicity for `stepRhoB`. -/
theorem length_stepRhoB_le (w : List (Fin 3)) : (stepRhoB w).length ≤ w.length := by
  rw [stepRhoB_def, length_omegaWord, ← length_omegaWord w]; exact length_stepLamB_le _
/-- Strict length decrease for `stepRhoB` when `[letB, letC]` occurs as a factor. -/
theorem length_stepRhoB_lt_of_infix {w : List (Fin 3)} (h : [letB, letC] <:+: w) :
    (stepRhoB w).length < w.length := by
  rw [stepRhoB_def, length_omegaWord, ← length_omegaWord w]
  apply length_stepLamB_lt_of_infix; rw [infix_omegaWord_iff]; simpa [omegaWord_def, thetaWord_def]

/-- Free-group compatibility for `stepInvLamB`: realizes `rhoB` when `u` avoids starting with
`c`, `bc`, and `cc`. -/
theorem wordToFreeGroup_stepInvLamB : ∀ {u : List (Fin 3)}, u.head? ≠ some letC →
    ¬ [letB, letC] <:+: u → ¬ [letC, letC] <:+: u →
    wordToFreeGroup (stepInvLamB u) = rhoB (wordToFreeGroup u)
  | [], _, _, _ | [0], _, _, _ | [1], _, _, _ => by simp
  | [2], hhead, _, _ | 2 :: _, hhead, _, _ => absurd rfl hhead
  | 0 :: 2 :: s, _, h12, h22 => by
    have hs : s.head? ≠ some letC := fun h ↦
      let ⟨w, hs'⟩ := List.head?_eq_some_iff.mp h; h22 ⟨[0], w, by simp [hs']⟩
    rw [stepInvLamB_cons_zero_two, wordToFreeGroup_cons, wordToFreeGroup_cons,
      wordToFreeGroup_stepInvLamB hs (nic₂ h12) (nic₂ h22)]; simp [fin3_decide, mul_assoc]
  | 0 :: 0 :: s, _, h12, h22 | 0 :: 1 :: s, _, h12, h22 => by
    rw [stepInvLamB_cons_zero_ne_two (List.cons_ne_nil _ _) (by simp [fin3_decide]),
      wordToFreeGroup_cons, wordToFreeGroup_cons,
      wordToFreeGroup_stepInvLamB (by simp [fin3_decide]) (nic h12) (nic h22)]; simp [mul_assoc]
  | 1 :: y :: s, _, h12, h22 => by
    have hy : y ≠ letC := fun h ↦ h12 ⟨[], s, h ▸ rfl⟩
    rw [stepInvLamB_cons_one, wordToFreeGroup_cons,
      wordToFreeGroup_stepInvLamB (by simpa using hy) (nic h12) (nic h22)]; simp
termination_by u => u.length

private lemma infix_of_infix_stepLamB : ∀ {w : List (Fin 3)} {a b : Fin 3}, a ≠ 0 →
    [a, b] <:+: stepLamB w → [a, b] <:+: w
  | [], _, _, _, h => by simp at h | [_], _, _, _, h => by rwa [stepLamB_singleton] at h
  | x :: y :: s, a, b, ha, h => by
    rw [stepLamB_cons_cons] at h; rcases h with ⟨p, q, hpq⟩
    split_ifs at hpq with hxy <;> cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
      first | exact absurd hpq.1 ha |
        (have hhd := congrArg List.head? hpq.2.symm; rw [stepLamB_head?] at hhd
         cases hhd; exact ⟨[], s, by simp [hpq.1]⟩)
    | cons _ p' =>
      simp only [List.cons_append, List.cons.injEq] at hpq
      have hrec := infix_of_infix_stepLamB ha ⟨p', q, hpq.2⟩
      first | exact hrec.trans ⟨[x, y], [], List.append_nil _⟩ |
        exact hrec.trans (List.suffix_cons x _).isInfix
termination_by w => w.length

/-- Free-group compatibility for `stepLamB`: realizes `lambdaB` under Set 1 constraints. -/
theorem wordToFreeGroup_stepLamB {w : List (Fin 3)}
    (h00 : ¬ [letA, letA] <:+: w) (h12 : ¬ [letB, letC] <:+: w)
    (h22 : ¬ [letC, letC] <:+: w) (hhead : w.head? ≠ some letC)
    (hlast : w.getLast? ≠ some letA) :
    wordToFreeGroup (stepLamB w) = lambdaB (wordToFreeGroup w) := by
  have h1 := wordToFreeGroup_stepInvLamB (by simpa [stepLamB_head?] using hhead)
    (mt (infix_of_infix_stepLamB (by decide)) h12) (mt (infix_of_infix_stepLamB (by decide)) h22)
  rw [stepInvLamB_stepLamB h00 h12 hlast] at h1; rw [h1, ← rhoB_symm, rhoB.symm_apply_apply]

/-- Preservation of `IsTwoPalindrome` under `stepInvLamB` at a split `c` following `a`. -/
theorem isTwoPalindrome_stepInvLamB {u p₁ p₂ : List (Fin 3)}
    (hu : u = p₁ ++ p₂) (hp₁ : p₁.Palindrome) (hp₂ : p₂.Palindrome)
    (hp₁_last : p₁.getLast? = some letA) (hp₂_head : p₂.head? = some letC)
    (hhead : u.head? ≠ some letC) (h12 : ¬ [letB, letC] <:+: u) (h22 : ¬ [letC, letC] <:+: u) :
    (stepInvLamB u).IsTwoPalindrome := by
  obtain ⟨q₁, rfl⟩ := List.getLast?_eq_some_iff.mp hp₁_last
  obtain ⟨q₂, rfl⟩ := List.head?_eq_some_iff.mp hp₂_head
  let r₁ := stepInvLamB q₁ ++ [letA]; let r₂ := letC :: stepInvLamB q₂
  have hp1_sub : ∀ {p}, p <:+: q₁ ++ [letA] → p <:+: u :=
    fun h ↦ h.trans (hu ▸ List.prefix_append _ _).isInfix
  have hp2_sub : ∀ {p}, p <:+: letC :: q₂ → p <:+: u :=
    fun h ↦ h.trans (hu ▸ List.suffix_append _ _).isInfix
  have hhead_q2 : q₂.head? ≠ some letC := fun h ↦
    let ⟨w, hq⟩ := List.head?_eq_some_iff.mp h; h22 (hp2_sub ⟨[], w, by simp [hq]⟩)
  have hr1_fg : wordToFreeGroup r₁ =
      rhoB (wordToFreeGroup (q₁ ++ [letA])) * (FreeGroup.of letB)⁻¹ := by
    have hfg := congrArg wordToFreeGroup (show stepInvLamB (q₁ ++ [letA]) = r₁ ++ [letB] by
      rw [stepInvLamB_append_of_boundary _ _ (by simp) (Or.inr (by decide))]; simp [r₁])
    rw [wordToFreeGroup_append, wordToFreeGroup_singleton, wordToFreeGroup_stepInvLamB
      (by rwa [hu, List.head?_append_of_ne_nil _ (by simp)] at hhead)
      (mt hp1_sub h12) (mt hp1_sub h22)] at hfg
    exact eq_mul_inv_of_mul_eq hfg.symm
  have hr2_fg : wordToFreeGroup r₂ = FreeGroup.of letB * rhoB (wordToFreeGroup (letC :: q₂)) := by
    simp [r₂, wordToFreeGroup_stepInvLamB hhead_q2 (nic (mt hp2_sub h12))
      (nic (mt hp2_sub h22)), fin3_decide, mul_assoc]
  have hr1_pal : r₁.Palindrome := by
    rw [← revFreeGroup_eq_op_iff, hr1_fg, map_mul, map_inv, revFreeGroup_apply_of,
      revFreeGroup_rhoB, revFreeGroup_eq_op_iff.mpr hp₁, MulOpposite.unop_op]
    simp only [mul_assoc, mul_inv_cancel, mul_one]; rw [← MulOpposite.op_inv, ← MulOpposite.op_mul]
  have hr2_pal : r₂.Palindrome := by
    rw [← revFreeGroup_eq_op_iff, hr2_fg, map_mul, revFreeGroup_apply_of, revFreeGroup_rhoB,
      revFreeGroup_eq_op_iff.mpr hp₂, MulOpposite.unop_op]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]; rw [← MulOpposite.op_mul]
  have hr_u : stepInvLamB u = r₁ ++ r₂ := by
    have h02 : stepInvLamB (q₁ ++ [0, 2]) = stepInvLamB q₁ ++ [0, 2] := by
      rw [stepInvLamB_append_of_boundary _ _ (by simp) (Or.inr (by decide))]; simp
    cases q₂ with
    | nil => simpa [hu, r₁, r₂, List.append_assoc] using h02
    | cons y s =>
      rw [hu, show (q₁ ++ [letA]) ++ (letC :: y :: s) = (q₁ ++ [0, 2]) ++ (y :: s) by simp,
        stepInvLamB_append_of_boundary _ _ (by simp) (Or.inl (by simp [fin3_decide])), h02]
      simp [r₁, r₂, List.append_assoc]
  exact List.isTwoPalindrome_iff.mpr ⟨r₁, r₂, hr1_pal, hr2_pal, hr_u⟩

private lemma stepInvLamB_append_of_not_mem_letC {v t : List (Fin 3)}
    (hv : ∀ x ∈ v, x ≠ letC) (ht_ne : t ≠ []) (ht_head : t.head? ≠ some letC) :
    stepInvLamB (v ++ t) = List.justinRight letB v ++ stepInvLamB t := by
  induction v with
  | nil => simp
  | cons x v' ih =>
    have hv' : ∀ y ∈ v', y ≠ letC := fun y hy ↦ hv y (List.mem_cons_of_mem x hy)
    rcases fin3_cases x with rfl | rfl | rfl
    · rw [List.cons_append, stepInvLamB_cons_zero_ne_two (by cases v' <;> simp [ht_ne])
        (by cases v' with | nil => simpa using ht_head | cons z _ =>
          simpa using hv' z List.mem_cons_self),
        ih hv', List.justinRight_cons, ite_eq_right_iff.mpr (by decide)]; simp
    · simp [ih hv']
    · exact absurd rfl (hv letC List.mem_cons_self)

private lemma palindrome_justinRight_letB_append_letA {q₀ : List (Fin 3)}
    (hq : (q₀ ++ [letA]).Palindrome) : (List.justinRight letB q₀ ++ [letA]).Palindrome := by
  cases q₀ with
  | nil => simpa using List.Palindrome.singleton letA
  | cons x m =>
    have hrev := (by simpa [List.cons_append] using hq : (x :: (m ++ [letA])).Palindrome).reverse_eq
    rcases (by simpa [List.cons_append] using hrev : letA = x ∧ m.reverse = m ∧ x = letA) with
      ⟨rfl, hm, -⟩
    simpa [List.justinRight_cons, fin3_decide, List.append_assoc] using
      List.Palindrome.cons_concat letA ((List.palindrome_cons_justinRight_iff letB m).mpr
        (List.Palindrome.of_reverse_eq hm))

/-- Special-factorization preservation for `stepInvLamB` on `{a, b}`-interior words
$u = a \pi_1 b (q_0 a) c$. -/
theorem hasPalindromicSpecialFactorization_stepInvLamB_of_ab
    {π₁ q₀ : List (Fin 3)} (hπ₁ : π₁.Palindrome) (hq : (q₀ ++ [letA]).Palindrome)
    (hπ₁_c : letC ∉ π₁) (hq₀_c : letC ∉ q₀) :
    stepInvLamB ([letA] ++ π₁ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC]) =
      [letA] ++ ([letB] ++ List.justinRight letB π₁) ++ [letB] ++
        (List.justinRight letB q₀ ++ [letA]) ++ [letC] ∧
      IsPalindromicSpecialFactorization
        (stepInvLamB ([letA] ++ π₁ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC]))
        ([letB] ++ List.justinRight letB π₁) (List.justinRight letB q₀ ++ [letA]) := by
  have hv : ∀ x ∈ [letA] ++ π₁ ++ [letB] ++ q₀, x ≠ letC := by
    rintro x hx rfl; simp [hπ₁_c, hq₀_c, fin3_decide] at hx
  have hstep : stepInvLamB ([letA] ++ π₁ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC]) =
      [letA] ++ ([letB] ++ List.justinRight letB π₁) ++ [letB] ++
        (List.justinRight letB q₀ ++ [letA]) ++ [letC] := by
    rw [show [letA] ++ π₁ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC] =
        ([letA] ++ π₁ ++ [letB] ++ q₀) ++ [letA, letC] by simp [List.append_assoc],
      stepInvLamB_append_of_not_mem_letC hv (by simp) (by simp [fin3_decide])]
    simp [List.justinRight_cons, List.append_assoc]
  refine ⟨hstep, isPalindromicSpecialFactorization_iff.mpr ⟨?_,
    palindrome_justinRight_letB_append_letA hq, isSpecialFactorization_iff.mpr hstep⟩⟩
  simpa only [List.singleton_append] using (List.palindrome_cons_justinRight_iff letB π₁).mpr hπ₁

end PositiveSteps

/-! ### Section 4: `abac` chain theorem for Proposition `\ref{P1}` -/

section AbacChain

/-- Membership predicate for $\{a, c\}^* \cdot \{a, b\}^*$ in Proposition `\ref{P1}`. -/
def IsAcAbStar (u : List (Fin 3)) : Prop :=
  ∃ u₁ u₂, (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letA ∨ x = letB) ∧ u = u₁ ++ u₂
lemma isAcAbStar_def (u : List (Fin 3)) : IsAcAbStar u = (∃ u₁ u₂,
    (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letA ∨ x = letB) ∧ u = u₁ ++ u₂) := by
  unfold IsAcAbStar; rfl
theorem isAcAbStar_iff {u : List (Fin 3)} : IsAcAbStar u ↔ ∃ u₁ u₂,
    (∀ x ∈ u₁, x = letA ∨ x = letC) ∧ (∀ x ∈ u₂, x = letA ∨ x = letB) ∧ u = u₁ ++ u₂ := by
  unfold IsAcAbStar; rfl

/-- Letter-indexed directive automorphism: $a \mapsto \lambda_a$, $b \mapsto \rho_b$,
$c \mapsto \rho_c$. -/
def dirMorph : Fin 3 → (FreeGroup (Fin 3) ≃* FreeGroup (Fin 3))
  | 0 => lambdaA | 1 => rhoB | 2 => rhoC
lemma dirMorph_def (x : Fin 3) :
    dirMorph x = match x with | 0 => lambdaA | 1 => rhoB | 2 => rhoC := by unfold dirMorph; rfl
@[simp] lemma dirMorph_zero : dirMorph 0 = lambdaA := by rw [dirMorph_def]
@[simp] lemma dirMorph_one : dirMorph 1 = rhoB := by rw [dirMorph_def]
@[simp] lemma dirMorph_two : dirMorph 2 = rhoC := by rw [dirMorph_def]

/-- Composition $f_{x_1} \circ \dots \circ f_{x_n}$ of directive automorphisms for $u$. -/
def dirWordMorph (u : List (Fin 3)) : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
  (u.map dirMorph).foldr (fun e acc ↦ acc.trans e) (MulEquiv.refl _)
lemma dirWordMorph_def (u : List (Fin 3)) : dirWordMorph u =
    (u.map dirMorph).foldr (fun e acc ↦ acc.trans e) (MulEquiv.refl _) := by
  unfold dirWordMorph; rfl
@[simp] lemma dirWordMorph_nil : dirWordMorph [] = MulEquiv.refl _ := by simp [dirWordMorph_def]
@[simp] lemma dirWordMorph_cons (x : Fin 3) (u : List (Fin 3)) (g : FreeGroup (Fin 3)) :
    dirWordMorph (x :: u) g = dirMorph x (dirWordMorph u g) := by
  rw [dirWordMorph_def, List.map_cons, List.foldr_cons, ← dirWordMorph_def]; rfl

private lemma not_infix_cons_two_append {v : List (Fin 3)} (hv : letC ∉ v)
    {x : Fin 3} (hx : x ≠ letA) : ¬ [x, letC] <:+: (v ++ [letA, letC]) := by
  rintro ⟨s, t, hst⟩; cases t using List.reverseRecOn with
  | nil => exact hx (by simpa using congrArg List.getLast? (congrArg List.dropLast
      (by simpa [List.append_assoc] using hst : (s ++ [x]) ++ [letC] = (v ++ [letA]) ++ [letC])))
  | append_singleton t' e =>
    have hd := congrArg List.dropLast (by simpa [List.append_assoc] using hst :
      (s ++ [x, letC] ++ t') ++ [e] = (v ++ [letA]) ++ [letC])
    simp only [List.dropLast_concat] at hd
    have hc : letC ∈ v ++ [letA] := by rw [← hd]; simp
    simp [hv, fin3_decide] at hc

private lemma mem_justinLeft_iff {α : Type*} [DecidableEq α] {x y : α} {w : List α} :
    y ∈ List.justinLeft x w → y = x ∨ y ∈ w := by
  simp only [List.justinLeft_def, List.mem_flatMap]; rintro ⟨z, hz, h⟩
  split_ifs at h <;> first | exact Or.inl (by simpa using h) |
    (rcases (by simpa using h : y = x ∨ y = z) with rfl | rfl <;> simp [hz])

private lemma mem_justinRight_iff {α : Type*} [DecidableEq α] {x y : α} {w : List α} :
    y ∈ List.justinRight x w → y = x ∨ y ∈ w := by
  simp only [List.justinRight_def, List.mem_flatMap]; rintro ⟨z, hz, h⟩
  split_ifs at h <;> first | exact Or.inl (by simpa using h) |
    (rcases (by simpa using h : y = z ∨ y = x) with rfl | rfl <;> simp [hz])

private lemma two_pal_split_letA_letC {w p₁ p₂ : List (Fin 3)}
    (hw_head : w.head? = some letA) (hw_last : w.getLast? = some letC)
    (hwp : w = p₁ ++ p₂) (hp₁ : p₁.Palindrome) (hp₂ : p₂.Palindrome) :
    p₁.getLast? = some letA ∧ p₂.head? = some letC := by
  have hl : ∀ {p : List (Fin 3)}, p.Palindrome → p.head? = p.getLast? := fun hp ↦ by
    rw [← List.head?_reverse, hp.reverse_eq]
  have h1 : p₁ ≠ [] := by
    rintro rfl; have h : w.head? = w.getLast? := by rw [hwp, List.nil_append, hl hp₂]
    rw [hw_head, hw_last] at h; cases h
  have h2 : p₂ ≠ [] := by
    rintro rfl; have h : w.head? = w.getLast? := by rw [hwp, List.append_nil, hl hp₁]
    rw [hw_head, hw_last] at h; cases h
  exact ⟨by rw [← hl hp₁, ← List.head?_append_of_ne_nil p₁ h1, ← hwp, hw_head],
    by rw [hl hp₂, ← List.getLast?_append_of_ne_nil p₁ h2, ← hwp, hw_last]⟩

private lemma mem_pclSet_of_spec {w π q : List (Fin 3)} (hw : w.IsTwoPalindrome)
    (hπ : π.Palindrome) (hq : q.Palindrome)
    (hspec : w = [letA] ++ π ++ [letB] ++ q ++ [letC]) : w ∈ pclSet :=
  mem_pclSet_iff.mpr ⟨hw, hasPalindromicSpecialFactorization_iff.mpr
    ⟨π, q, isPalindromicSpecialFactorization_iff.mpr
      ⟨hπ, hq, isSpecialFactorization_iff.mpr hspec⟩⟩⟩

private lemma pcl_justinLeft_letA_step {u q : List (Fin 3)} (hq : q.Palindrome)
    (hw : ([letA] ++ List.iteratedPal u ++ [letB] ++ q ++ [letC]) ∈ pclSet)
    (hfg : wordToFreeGroup ([letA] ++ List.iteratedPal u ++ [letB] ++ q ++ [letC]) =
      dirWordMorph u (wordToFreeGroup [letA, letB, letA, letC])) :
    (List.justinLeft letA q ++ [letA]).Palindrome ∧
      ([letA] ++ List.iteratedPal (letA :: u) ++ [letB] ++
        (List.justinLeft letA q ++ [letA]) ++ [letC]) ∈ pclSet ∧
      wordToFreeGroup ([letA] ++ List.iteratedPal (letA :: u) ++ [letB] ++
        (List.justinLeft letA q ++ [letA]) ++ [letC]) =
        dirWordMorph (letA :: u) (wordToFreeGroup [letA, letB, letA, letC]) := by
  let w := [letA] ++ List.iteratedPal u ++ [letB] ++ q ++ [letC]
  let q' := List.justinLeft letA q ++ [letA]; let w' := List.justinLeft letA w
  have hq' : q'.Palindrome := (List.palindrome_justinLeft_append_iff letA q).mpr hq
  have hw'_eq : w' = [letA] ++ List.iteratedPal (letA :: u) ++ [letB] ++ q' ++ [letC] := by
    simp only [w', w, q', List.justinLeft_append, List.justinLeft_singleton, ↓reduceIte,
      fin3_decide, List.iteratedPal_cons, List.append_assoc]; rfl
  exact ⟨hq', hw'_eq ▸ mem_pclSet_of_spec ((List.isTwoPalindrome_justinLeft_iff letA w).mpr
      (mem_pclSet_iff.mp hw).1) (List.palindrome_iteratedPal _) hq' hw'_eq,
    by rw [← hw'_eq, wordToFreeGroup_justinLeft_letA, hfg, dirWordMorph_cons, dirMorph_zero]⟩

private lemma ab_chain_aux {u₂ : List (Fin 3)} (hu₂ : ∀ x ∈ u₂, x = letA ∨ x = letB) :
    ∃ q₀ : List (Fin 3), (q₀ ++ [letA]).Palindrome ∧ letC ∉ q₀ ∧
      ([letA] ++ List.iteratedPal u₂ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC]) ∈ pclSet ∧
      wordToFreeGroup ([letA] ++ List.iteratedPal u₂ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC]) =
        dirWordMorph u₂ (wordToFreeGroup [letA, letB, letA, letC]) := by
  induction u₂ with
  | nil => exact ⟨[], List.Palindrome.singleton letA, by simp,
      by simpa [List.iteratedPal_nil] using ex_abac_mem_pclSet, by simp⟩
  | cons x t ih =>
    have ht : ∀ y ∈ t, y = letA ∨ y = letB := fun y hy ↦ hu₂ y (List.mem_cons_of_mem x hy)
    obtain ⟨q₀, hq₀_pal, hq₀_c, hw_pcl, hw_fg⟩ := ih ht
    have hπ₁_c : letC ∉ List.iteratedPal t := fun h ↦ by
      rcases ht letC (List.mem_iteratedPal_iff.mp h) with h | h <;> cases h
    rcases hu₂ x List.mem_cons_self with rfl | rfl
    · obtain ⟨hq', hw', hfg'⟩ := pcl_justinLeft_letA_step hq₀_pal hw_pcl hw_fg
      exact ⟨List.justinLeft letA q₀ ++ [letA], by simpa [List.append_assoc] using hq',
        by simp only [List.mem_append, List.mem_singleton, not_or]; exact
          ⟨fun h ↦ (mem_justinLeft_iff h).elim (by decide) hq₀_c, by decide⟩,
        by simpa [List.append_assoc] using hw', by simpa [List.append_assoc] using hfg'⟩
    · set π₁ := List.iteratedPal t; set w := [letA] ++ π₁ ++ [letB] ++ (q₀ ++ [letA]) ++ [letC]
      have hv_c : letC ∉ [letA] ++ π₁ ++ [letB] ++ q₀ := by simp [hπ₁_c, hq₀_c, fin3_decide]
      have hw_v : w = ([letA] ++ π₁ ++ [letB] ++ q₀) ++ [letA, letC] := by
        simp [w, List.append_assoc]
      have hw_head : w.head? ≠ some letC := by simp [w, fin3_decide]
      have hw_12 : ¬ [letB, letC] <:+: w := hw_v ▸ not_infix_cons_two_append hv_c (by decide)
      have hw_22 : ¬ [letC, letC] <:+: w := hw_v ▸ not_infix_cons_two_append hv_c (by decide)
      rcases List.isTwoPalindrome_iff.mp (mem_pclSet_iff.mp hw_pcl).1 with ⟨p₁, p₂, hp₁, hp₂, hwp⟩
      obtain ⟨hp₁_l, hp₂_h⟩ := two_pal_split_letA_letC (by simp [w])
        (by rw [show w = ([letA] ++ π₁ ++ [letB] ++ (q₀ ++ [letA])) ++ [letC] by
          simp [w, List.append_assoc], List.getLast?_concat]) hwp hp₁ hp₂
      obtain ⟨hstep, hfac⟩ := hasPalindromicSpecialFactorization_stepInvLamB_of_ab
        (List.palindrome_iteratedPal t) hq₀_pal hπ₁_c hq₀_c
      have hw'_eq : stepInvLamB w = [letA] ++ List.iteratedPal (letB :: t) ++ [letB] ++
          (List.justinRight letB q₀ ++ [letA]) ++ [letC] := by
        rw [List.iteratedPal_cons_justinRight]; simpa [w, π₁, List.append_assoc] using hstep
      refine ⟨List.justinRight letB q₀, (isPalindromicSpecialFactorization_iff.mp hfac).2.1,
        fun h ↦ (mem_justinRight_iff h).elim (by decide) hq₀_c, ?_, ?_⟩
      · rw [← hw'_eq]; exact mem_pclSet_iff.mpr ⟨isTwoPalindrome_stepInvLamB hwp hp₁ hp₂ hp₁_l
          hp₂_h hw_head hw_12 hw_22, hasPalindromicSpecialFactorization_iff.mpr ⟨_, _, hfac⟩⟩
      · rw [← hw'_eq, wordToFreeGroup_stepInvLamB hw_head hw_12 hw_22, hw_fg, dirWordMorph_cons,
          dirMorph_one]

/-- Full `abac` chain for `IsAcAbStar`: for every $u \in \{a,c\}^* \{a,b\}^*$, there exists a
palindrome $q$ such that $a \, \mathrm{Pal}(u) \, b \, q \, c \in \mathcal{P}$ and represents
$\mathrm{dirWordMorph}(u)(abac)$ in `FreeGroup (Fin 3)`. -/
theorem exists_abac_chain_of_isAcAbStar {u : List (Fin 3)} (hu : IsAcAbStar u) :
    ∃ q : List (Fin 3), q.Palindrome ∧
      ([letA] ++ List.iteratedPal u ++ [letB] ++ q ++ [letC]) ∈ pclSet ∧
      wordToFreeGroup ([letA] ++ List.iteratedPal u ++ [letB] ++ q ++ [letC]) =
        dirWordMorph u (wordToFreeGroup [letA, letB, letA, letC]) := by
  rcases isAcAbStar_iff.mp hu with ⟨u₁, u₂, hu₁, hu₂, rfl⟩; clear hu
  induction u₁ with
  | nil => obtain ⟨q₀, hq₀, -, hw, hfg⟩ := ab_chain_aux hu₂; exact ⟨_, hq₀, hw, hfg⟩
  | cons x t ih =>
    obtain ⟨q, hq_pal, hw_pcl, hw_fg⟩ := ih fun y hy ↦ hu₁ y (List.mem_cons_of_mem x hy)
    rcases hu₁ x List.mem_cons_self with rfl | rfl
    · obtain ⟨hq', hw', hfg'⟩ := pcl_justinLeft_letA_step hq_pal hw_pcl hw_fg
      exact ⟨_, hq', by simpa [List.cons_append] using hw', by simpa [List.cons_append] using hfg'⟩
    · let w := [letA] ++ List.iteratedPal (t ++ u₂) ++ [letB] ++ q ++ [letC]
      let q' := letC :: List.justinRight letC q
      have hq' : q'.Palindrome := (List.palindrome_cons_justinRight_iff letC q).mpr hq_pal
      have hw'_eq : List.justinRight letC w = [letA] ++ List.iteratedPal ((letC :: t) ++ u₂) ++
          [letB] ++ q' ++ [letC] := by
        simp only [w, q', List.cons_append, List.nil_append, List.append_assoc,
          List.justinRight_cons, List.justinRight_append, List.justinRight_nil, fin3_decide,
          ite_false, ite_true, List.iteratedPal_cons_justinRight]
      exact ⟨q', hq', hw'_eq ▸ mem_pclSet_of_spec ((List.isTwoPalindrome_justinRight_iff letC w).mpr
          (mem_pclSet_iff.mp hw_pcl).1) (List.palindrome_iteratedPal _) hq' hw'_eq,
        by rw [← hw'_eq, wordToFreeGroup_justinRight_letC, hw_fg, List.cons_append,
          dirWordMorph_cons, dirMorph_two]⟩

/-- Backward direction of Proposition `\ref{P1}`: if $u \in \{a,c\}^* \{a,b\}^*$, then
$\mathrm{Pal}(u) \in P_1$. -/
theorem iteratedPal_mem_P1Set_of_isAcAbStar {u : List (Fin 3)} (hu : IsAcAbStar u) :
    List.iteratedPal u ∈ P1Set := by
  obtain ⟨q, hq_pal, hw_pcl, -⟩ := exists_abac_chain_of_isAcAbStar hu
  exact mem_P1Set_iff.mpr ⟨q, List.palindrome_iteratedPal u, hq_pal, hw_pcl⟩

end AbacChain

end Papers.arxiv_2406_16410

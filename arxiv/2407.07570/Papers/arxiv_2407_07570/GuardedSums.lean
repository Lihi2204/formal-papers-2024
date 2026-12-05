module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07570.GuardedSeries

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Guarded Expressions, Guarded Sums, and Lemma 4 (`lem:guardedsums`)

This module formalizes guarded expressions, guarded sums, the repaired guarded-sum operations
(Definitions 7 and 8, `main.tex:299-336`), the interior-word (`midToWord`) decomposition of
non-atom guarded strings, and Lemma 4 (`lem:guardedsums`, `main.tex:589-598`) of Igor Sedlár,
*Completeness of Finitely Weighted Kleene Algebra With Tests* (`arXiv:2407.07570`).

## Main definitions

* `midToWord`, `mkSteps`: bijection between non-atom guarded strings `G a₁ G₂ ... a_k H` and
  quadruples `(G, a₁, rest, H)`.
* `GuardedExpr α Φ S`, `GuardedSum α Φ S`: guarded expressions (`0 ⊙ 1`, `G ⊙ s`, `G e H ⊙ s`)
  and guarded sums (`main.tex:299-301`).
* `GuardedExpr.fusion` (`•`), `gOne`, `gZero`, `gAdd`, `gMul`, `gSact`, `gStar`: guarded-sum
  operations (`main.tex:305-335`) with repaired coalesced `f` in `(e + g)^{[*]}` so that properness
  (`lem:proper`) holds.

## Main results

* `guardedSum_eval_gOne`, `guardedSum_eval_gZero`, `guardedSum_eval_gAdd`,
  `guardedSum_eval_gSact`, `guardedSum_eval_gMul`, `guardedSum_eval_gStar` (**Lemma 4**,
  `lem:guardedsums`, `main.tex:589-598`): `KAT(S)`-equivalence of every guarded-sum operation for
  any finite `CopiSemiring S`.
* `idemThree_star_counterexample`: sharpness witness showing `s ≤ 1` (integrality of `S`) is
  genuinely required for `(G ⊙ s)∗ = 1` (`main.tex:606`).
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-! ### Interior Words of Non-Atom Guarded Strings -/

section MidWords

/-- Interior word `a₁ G₂ a₂ ... G_k a_k` between the leading and trailing atoms of a non-atom
guarded string. -/
noncomputable def midToWord {α Φ : Type*} [Fintype Φ]
    (a : α) (rest : List (Atom Φ × α)) : List (α ⊕ Lit Φ) :=
  .inl a :: rest.flatMap fun p ↦ p.1.toWord α ++ [.inl p.2]

/-- Construct the non-empty `(action, atom)` step list `[(a₁, G₂), ..., (a_k, H)]` from an
interior `(a₁, rest)` and trailing atom `H`. -/
def mkSteps {α Φ : Type*} : α → List (Atom Φ × α) → Atom Φ → List (α × Atom Φ)
  | a, [], H => [(a, H)]
  | a, (K, b) :: rest, H => (a, K) :: mkSteps b rest H

/-- `mkSteps a rest H` is always nonempty. -/
theorem mkSteps_ne_nil {α Φ : Type*} (a : α) (rest : List (Atom Φ × α)) (H : Atom Φ) :
    mkSteps a rest H ≠ [] := by
  cases rest <;> simp only [mkSteps, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Length of `mkSteps a rest H` equals `rest.length + 1`. -/
theorem length_mkSteps {α Φ : Type*} (a : α) (rest : List (Atom Φ × α)) (H : Atom Φ) :
    (mkSteps a rest H).length = rest.length + 1 := by
  induction rest generalizing a with
  | nil => rfl
  | cons p rest ih => simp only [mkSteps, List.length_cons, ih]

/-- The tail of `⟨G, mkSteps a rest H⟩` is `H`. -/
theorem tail_mkSteps {α Φ : Type*} (G H : Atom Φ) (a : α) (rest : List (Atom Φ × α)) :
    (⟨G, mkSteps a rest H⟩ : GuardedString α Φ).tail = H := by
  induction rest generalizing G a with
  | nil => rfl
  | cons p rest ih =>
    rw [mkSteps, GuardedString.tail_cons]
    exact ih p.1 p.2

/-- Word representation of `⟨G, mkSteps a rest H⟩` splits as `G ++ midToWord a rest ++ H`. -/
theorem toWord_mkSteps {α Φ : Type*} [Fintype Φ] (G H : Atom Φ)
    (a : α) (rest : List (Atom Φ × α)) :
    (⟨G, mkSteps a rest H⟩ : GuardedString α Φ).toWord =
      G.toWord α ++ midToWord a rest ++ H.toWord α := by
  induction rest generalizing G a with
  | nil =>
    rw [mkSteps, GuardedString.toWord_singleton, midToWord, List.flatMap_nil]
  | cons p rest ih =>
    rw [mkSteps, GuardedString.toWord_cons, ih p.1 p.2]
    simp only [midToWord, List.flatMap_cons, List.cons_append, List.append_assoc, List.nil_append]

/-- Concatenating two `midToWord`s with an intermediate atom `H` yields a `midToWord`. -/
theorem midToWord_append_atom {α Φ : Type*} [Fintype Φ]
    (a₁ : α) (r₁ : List (Atom Φ × α)) (H : Atom Φ) (a₂ : α) (r₂ : List (Atom Φ × α)) :
    midToWord a₁ r₁ ++ H.toWord α ++ midToWord a₂ r₂ =
      midToWord a₁ (r₁ ++ (H, a₂) :: r₂) := by
  simp only [midToWord, List.cons_append, List.flatMap_append, List.flatMap_cons,
    List.append_assoc, List.nil_append]

/-- Concatenating `mkSteps` along an intermediate atom `H`. -/
theorem mkSteps_append {α Φ : Type*}
    (a₁ : α) (r₁ : List (Atom Φ × α)) (H : Atom Φ) (a₂ : α) (r₂ : List (Atom Φ × α)) (K : Atom Φ) :
    mkSteps a₁ (r₁ ++ (H, a₂) :: r₂) K = mkSteps a₁ r₁ H ++ mkSteps a₂ r₂ K := by
  induction r₁ generalizing a₁ with
  | nil => rfl
  | cons p r₁ ih => simp only [List.cons_append, mkSteps, ih]

/-- Every non-empty step list decomposes as `mkSteps a rest tail`. -/
theorem exists_mkSteps_of_ne_nil {α Φ : Type*} {s : List (α × Atom Φ)} (hs : s ≠ []) :
    ∃ (a : α) (rest : List (Atom Φ × α)) (H : Atom Φ), s = mkSteps a rest H := by
  induction s with
  | nil => exact absurd rfl hs
  | cons p s ih =>
    cases s with
    | nil => exact ⟨p.1, [], p.2, rfl⟩
    | cons q s' =>
      obtain ⟨b, rest, H, heq⟩ := ih (List.cons_ne_nil q s')
      have hq : b = q.1 := by
        cases rest <;> simp only [mkSteps, List.cons.injEq] at heq <;>
          exact (congrArg Prod.fst heq.1).symm
      refine ⟨p.1, (p.2, b) :: rest, H, ?_⟩
      simp only [mkSteps, ← heq]

/-- `midToWord` is injective on pairs `(a, rest)`. -/
theorem midToWord_injective {α Φ : Type*} [Fintype Φ]
    {a₁ a₂ : α} {r₁ r₂ : List (Atom Φ × α)}
    (h : midToWord a₁ r₁ = midToWord a₂ r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  let G : Atom Φ := fun _ ↦ false
  have hw : (⟨G, mkSteps a₁ r₁ G⟩ : GuardedString α Φ).toWord =
      (⟨G, mkSteps a₂ r₂ G⟩ : GuardedString α Φ).toWord := by
    rw [toWord_mkSteps, toWord_mkSteps, h]
  have hgs := GuardedString.toWord_injective hw
  have hs : mkSteps a₁ r₁ G = mkSteps a₂ r₂ G := congrArg GuardedString.steps hgs
  have hrec : ∀ (a₁ a₂ : α) (r₁ r₂ : List (Atom Φ × α)),
      mkSteps a₁ r₁ G = mkSteps a₂ r₂ G → a₁ = a₂ ∧ r₁ = r₂ := by
    intro a₁ a₂ r₁
    induction r₁ generalizing a₁ a₂ with
    | nil =>
      intro r₂ hmk
      cases r₂ with
      | nil =>
        simp only [mkSteps, List.cons.injEq, Prod.mk.injEq, and_true] at hmk
        exact ⟨hmk, rfl⟩
      | cons p₂ r₂ =>
        simp only [mkSteps, List.cons.injEq] at hmk
        exact absurd hmk.2.symm (mkSteps_ne_nil p₂.2 r₂ G)
    | cons p₁ r₁ ih =>
      intro r₂ hmk
      cases r₂ with
      | nil =>
        simp only [mkSteps, List.cons.injEq] at hmk
        exact absurd hmk.2 (mkSteps_ne_nil p₁.2 r₁ G)
      | cons p₂ r₂ =>
        simp only [mkSteps, List.cons.injEq, Prod.mk.injEq] at hmk
        obtain ⟨hb, hr⟩ := ih p₁.2 p₂.2 r₂ hmk.2
        exact ⟨hmk.1.1, by rw [Prod.ext hmk.1.2 hb, hr]⟩
  exact hrec a₁ a₂ r₁ r₂ hs

/-- Length of `midToWord a rest` equals `1 + rest.length * (Fintype.card Φ + 1)`. -/
theorem length_midToWord {α Φ : Type*} [Fintype Φ] (a : α) (rest : List (Atom Φ × α)) :
    (midToWord a rest).length = 1 + rest.length * (Fintype.card Φ + 1) := by
  simp only [midToWord, List.length_cons]
  suffices h : (rest.flatMap fun p ↦ p.1.toWord α ++ [Sum.inl p.2]).length =
      rest.length * (Fintype.card Φ + 1) by omega
  induction rest with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons p l ihl =>
    rw [List.flatMap_cons, List.length_append, List.length_append, Atom.length_toWord,
      List.length_singleton, ihl, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- Splitting a `G.toWord ++ u ++ H.toWord` guarded-string word when `Φ` is nonempty forces `u` to
be a `midToWord`, and identifies the leading and trailing atoms. -/
theorem eq_midToWord_of_toWord_eq_append {α Φ : Type*} [Fintype Φ] [Nonempty Φ]
    {G H : Atom Φ} {u : List (α ⊕ Lit Φ)} {σ : GuardedString α Φ}
    (h : σ.toWord = G.toWord α ++ u ++ H.toWord α) :
    σ.head = G ∧ σ.tail = H ∧ ∃ (a : α) (rest : List (Atom Φ × α)),
      u = midToWord a rest ∧ σ.steps = mkSteps a rest H := by
  have hcard : 0 < Fintype.card Φ := Fintype.card_pos
  have hsteps : σ.steps ≠ [] := by
    intro hnil
    have hσ : σ = GuardedString.ofAtom σ.head := GuardedString.ext rfl hnil
    have hlen := congrArg List.length h
    rw [hσ, GuardedString.toWord_ofAtom, List.length_append, List.length_append,
      Atom.length_toWord, Atom.length_toWord, Atom.length_toWord] at hlen
    omega
  obtain ⟨a, rest, K, hmk⟩ := exists_mkSteps_of_ne_nil hsteps
  have hσeq : σ = ⟨σ.head, mkSteps a rest K⟩ := GuardedString.ext rfl hmk
  have htail : σ.tail = K := by rw [hσeq]; exact tail_mkSteps σ.head K a rest
  rw [hσeq, toWord_mkSteps] at h
  have hpre := congrArg (List.take (Fintype.card Φ)) h
  rw [List.append_assoc, List.append_assoc,
    List.take_left' (Atom.length_toWord α σ.head),
    List.take_left' (Atom.length_toWord α G)] at hpre
  have hG : σ.head = G := Atom.toWord_injective α hpre
  rw [hG, List.append_assoc, List.append_assoc] at h
  have hmidH := List.append_cancel_left h
  have hrev := congrArg List.reverse hmidH
  simp only [List.reverse_append] at hrev
  have hsuf := congrArg (List.take (Fintype.card Φ)) hrev
  have hlenK : (K.toWord α).reverse.length = Fintype.card Φ := by
    rw [List.length_reverse, Atom.length_toWord]
  have hlenH : (H.toWord α).reverse.length = Fintype.card Φ := by
    rw [List.length_reverse, Atom.length_toWord]
  rw [List.take_left' hlenK, List.take_left' hlenH] at hsuf
  have hKH : K = H := Atom.toWord_injective α (List.reverse_injective hsuf)
  subst hKH
  have hu : midToWord a rest = u := List.append_cancel_right hmidH
  exact ⟨hG, htail, a, rest, hu.symm, hmk⟩

end MidWords

/-! ### Guarded Expressions and Guarded Sums (`main.tex:299-336`) -/

/-- A guarded expression over `(α, Φ, S)` (`main.tex:299-300`): `0 ⊙ 1`, `G ⊙ s`, or `G e H ⊙ s`.
-/
inductive GuardedExpr (α Φ S : Type*) where
  /-- Zero guarded expression `0 ⊙ 1`. -/
  | zero : GuardedExpr α Φ S
  /-- Single-atom guarded expression `G ⊙ s`. -/
  | atom : Atom Φ → S → GuardedExpr α Φ S
  /-- Extended guarded expression `G e H ⊙ s` with `e : KAExp (α ⊕ Lit Φ) S`. -/
  | ext : Atom Φ → KAExp (α ⊕ Lit Φ) S → Atom Φ → S → GuardedExpr α Φ S

/-- A guarded sum `g₁ + ... + gₙ` (`main.tex:300-301`), represented as a list of guarded
expressions (the empty list denotes `0 ⊙ 1`). -/
abbrev GuardedSum (α Φ S : Type*) := List (GuardedExpr α Φ S)

namespace GuardedExpr

/-- Underlying `(α ⊕ Lit Φ, S)`-expression of a guarded expression (`main.tex:299-300`). -/
noncomputable def toKAExp {α Φ S : Type*} [Fintype Φ] [One S] :
    GuardedExpr α Φ S → KAExp (α ⊕ Lit Φ) S
  | .zero => .sact .zero 1
  | .atom G s => .sact (G.toKAExp α S) s
  | .ext G e H s => .sact (.mul (.mul (G.toKAExp α S) e) (H.toKAExp α S)) s

@[simp] theorem toKAExp_zero {α Φ S : Type*} [Fintype Φ] [One S] :
    (GuardedExpr.zero : GuardedExpr α Φ S).toKAExp = .sact .zero 1 := by rfl

@[simp] theorem toKAExp_atom {α Φ S : Type*} [Fintype Φ] [One S] (G : Atom Φ) (s : S) :
    (GuardedExpr.atom (α := α) G s).toKAExp = .sact (G.toKAExp α S) s := by rfl

@[simp] theorem toKAExp_ext {α Φ S : Type*} [Fintype Φ] [One S]
    (G : Atom Φ) (e : KAExp (α ⊕ Lit Φ) S) (H : Atom Φ) (s : S) :
    (GuardedExpr.ext G e H s).toKAExp =
      .sact (.mul (.mul (G.toKAExp α S) e) (H.toKAExp α S)) s := by rfl

/-- Right scalar weighting `g ⊙ t` on a guarded expression (`main.tex:322-323`). -/
def scale {α Φ S : Type*} [Mul S] (g : GuardedExpr α Φ S) (t : S) : GuardedExpr α Φ S :=
  match g with
  | .zero => .zero
  | .atom G s => .atom G (s * t)
  | .ext G e H s => .ext G e H (s * t)

@[simp] theorem scale_zero {α Φ S : Type*} [Mul S] (t : S) :
    (GuardedExpr.zero : GuardedExpr α Φ S).scale t = .zero := by rfl

@[simp] theorem scale_atom {α Φ S : Type*} [Mul S] (G : Atom Φ) (s t : S) :
    (GuardedExpr.atom (α := α) G s).scale t = .atom G (s * t) := by rfl

@[simp] theorem scale_ext {α Φ S : Type*} [Mul S] (G : Atom Φ) (e : KAExp (α ⊕ Lit Φ) S)
    (H : Atom Φ) (s t : S) :
    (GuardedExpr.ext G e H s).scale t = .ext G e H (s * t) := by rfl

/-- Fusion product `g₁ • g₂` on guarded expressions (`main.tex:305-312`, handling `0 ⊙ 1` cleanly
and keeping the unweighted base separate from the weight). -/
noncomputable def fusion {α Φ S : Type*} [Fintype Φ] [Mul S]
    (g₁ g₂ : GuardedExpr α Φ S) : GuardedExpr α Φ S := by
  classical
  exact match g₁, g₂ with
  | .zero, _ => .zero
  | _, .zero => .zero
  | .atom G s₁, .atom H s₂ => if G = H then .atom G (s₁ * s₂) else .zero
  | .atom G s₁, .ext H e₂ K s₂ => if G = H then .ext G e₂ K (s₁ * s₂) else .zero
  | .ext G e₁ H s₁, .atom K s₂ => if H = K then .ext G e₁ H (s₁ * s₂) else .zero
  | .ext G e₁ H s₁, .ext K e₂ L s₂ =>
      if H = K then .ext G (.mul (.mul e₁ (H.toKAExp α S)) e₂) L (s₁ * s₂) else .zero

@[simp] theorem fusion_zero_left {α Φ S : Type*} [Fintype Φ] [Mul S] (g : GuardedExpr α Φ S) :
    (GuardedExpr.zero : GuardedExpr α Φ S).fusion g = .zero := by rfl

@[simp] theorem fusion_zero_right {α Φ S : Type*} [Fintype Φ] [Mul S] (g : GuardedExpr α Φ S) :
    g.fusion .zero = .zero := by cases g <;> rfl

theorem fusion_atom_atom {α Φ S : Type*} [Fintype Φ] [Mul S] (G H : Atom Φ) (s₁ s₂ : S) :
    (GuardedExpr.atom (α := α) G s₁).fusion (.atom H s₂) =
      by classical exact if G = H then .atom G (s₁ * s₂) else .zero := by rfl

theorem fusion_atom_ext {α Φ S : Type*} [Fintype Φ] [Mul S] (G H K : Atom Φ)
    (e₂ : KAExp (α ⊕ Lit Φ) S) (s₁ s₂ : S) :
    (GuardedExpr.atom G s₁).fusion (.ext H e₂ K s₂) =
      by classical exact if G = H then .ext G e₂ K (s₁ * s₂) else .zero := by rfl

theorem fusion_ext_atom {α Φ S : Type*} [Fintype Φ] [Mul S] (G H K : Atom Φ)
    (e₁ : KAExp (α ⊕ Lit Φ) S) (s₁ s₂ : S) :
    (GuardedExpr.ext G e₁ H s₁).fusion (.atom K s₂) =
      by classical exact if H = K then .ext G e₁ H (s₁ * s₂) else .zero := by rfl

theorem fusion_ext_ext {α Φ S : Type*} [Fintype Φ] [Mul S] (G H K L : Atom Φ)
    (e₁ e₂ : KAExp (α ⊕ Lit Φ) S) (s₁ s₂ : S) :
    (GuardedExpr.ext G e₁ H s₁).fusion (.ext K e₂ L s₂) =
      by classical exact
        if H = K then .ext G (.mul (.mul e₁ (H.toKAExp α S)) e₂) L (s₁ * s₂) else .zero := by rfl

end GuardedExpr

namespace GuardedSum

/-- Underlying `(α ⊕ Lit Φ, S)`-expression of a guarded sum (`main.tex:300-301`). -/
noncomputable def toKAExp {α Φ S : Type*} [Fintype Φ] [One S] :
    GuardedSum α Φ S → KAExp (α ⊕ Lit Φ) S
  | [] => .sact .zero 1
  | [g] => g.toKAExp
  | g :: g' :: gs' => .add g.toKAExp (toKAExp (g' :: gs'))

@[simp] theorem toKAExp_singleton {α Φ S : Type*} [Fintype Φ] [One S] (g : GuardedExpr α Φ S) :
    GuardedSum.toKAExp [g] = g.toKAExp := by rfl

/-- Evaluating `gs.toKAExp` in any `KAT(S)`-model equals the sum of evaluating its guarded terms.
-/
theorem evalKAT_toKAExp {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (gs : GuardedSum α Φ S) :
    evalKAT hA hP (kaToKAT gs.toKAExp) =
      (gs.map fun g ↦ evalKAT hA hP (kaToKAT g.toKAExp)).sum := by
  induction gs with
  | nil =>
    rw [toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero, KleeneSAlgebra.sact_zero_left]
    rfl
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp only [toKAExp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    | cons g' gs' =>
      rw [toKAExp, evalKAT_kaToKAT, evalKA_add, ← evalKAT_kaToKAT, ← evalKAT_kaToKAT, ih]
      simp only [List.map_cons, List.sum_cons]

/-- `toKAExp` of `gs₁ ++ gs₂` evaluates to the sum of the evaluations. -/
theorem evalKAT_toKAExp_append {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (gs₁ gs₂ : GuardedSum α Φ S) :
    evalKAT hA hP (kaToKAT (gs₁ ++ gs₂).toKAExp) =
      evalKAT hA hP (kaToKAT gs₁.toKAExp) + evalKAT hA hP (kaToKAT gs₂.toKAExp) := by
  rw [evalKAT_toKAExp, evalKAT_toKAExp, evalKAT_toKAExp, List.map_append, List.sum_append]

/-- `stdLang` of a guarded sum equals the list sum of `stdLang` of its terms. -/
theorem stdLang_toKAExp {α Φ S : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (gs : GuardedSum α Φ S) :
    stdLang hidem gs.toKAExp = (gs.map fun g ↦ stdLang hidem g.toKAExp).sum := by
  induction gs with
  | nil =>
    simp only [toKAExp, stdLang_sact, stdLang_zero, List.map_nil, List.sum_nil]
    ext w; simp only [FPS.smulRight_coeff, FPS.zero_coeff, zero_mul]
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp only [toKAExp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    | cons g' gs' =>
      simp only [toKAExp, stdLang_add, ih, List.map_cons, List.sum_cons]

/-- `stdGuardedLang` of a guarded sum equals the list sum of `stdGuardedLang` of its terms. -/
theorem stdGuardedLang_toKAExp {α Φ S : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (gs : GuardedSum α Φ S) :
    stdGuardedLang hidem (kaToKAT gs.toKAExp) =
      (gs.map fun g ↦ stdGuardedLang hidem (kaToKAT g.toKAExp)).sum := by
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  simp only [stdGuardedLang_eq_evalKAT]
  exact evalKAT_toKAExp _ _ gs

end GuardedSum

/-! ### Guarded-Sum Operations (`def:guarded-sum-operations`, `main.tex:315-336`) -/

section GuardedSumOps

/-- Ordered list of all `Φ`-atoms. -/
noncomputable def allAtoms (Φ : Type*) [Fintype Φ] : List (Atom Φ) := by
  classical
  exact (Finset.univ : Finset (Atom Φ)).toList

/-- Guarded-sum unit `[1] = ∑_{G ∈ At(Φ)} (G ⊙ 1)` (`main.tex:318`). -/
noncomputable def gOne (α Φ S : Type*) [Fintype Φ] [One S] : GuardedSum α Φ S :=
  (allAtoms Φ).map fun G ↦ .atom G 1

/-- Guarded-sum zero `[0] = 0 ⊙ 1` (`main.tex:318`). -/
def gZero (α Φ S : Type*) : GuardedSum α Φ S :=
  [.zero]

/-- Guarded-sum addition `e [+] f` (`main.tex:319`). -/
def gAdd {α Φ S : Type*} (e f : GuardedSum α Φ S) : GuardedSum α Φ S :=
  e ++ f

/-- Guarded-sum right scalar weighting `e [⊙ t]` (`main.tex:322-323`). -/
def gSact {α Φ S : Type*} [Mul S] (e : GuardedSum α Φ S) (t : S) : GuardedSum α Φ S :=
  e.map fun g ↦ g.scale t

/-- Guarded-sum multiplication `e [·] f` (`main.tex:320-321`). -/
noncomputable def gMul {α Φ S : Type*} [Fintype Φ] [Mul S]
    (e f : GuardedSum α Φ S) : GuardedSum α Φ S :=
  e.flatMap fun g₁ ↦ f.map fun g₂ ↦ g₁.fusion g₂

/-- Single guarded-expression star `g^{[*]}` (`main.tex:326-331`). -/
noncomputable def gStarSingle {α Φ S : Type*} [Fintype Φ] [One S]
    (g : GuardedExpr α Φ S) : GuardedSum α Φ S := by
  classical
  exact match g with
  | .zero => gOne α Φ S
  | .atom _ _ => gOne α Φ S
  | .ext G e H s =>
      if G = H then
        gOne α Φ S ++
          [.ext G (.mul e (.star (.sact (.mul (G.toKAExp α S) e) s))) G s]
      else
        gOne α Φ S ++ [.ext G e H s]

/-- Coalesce all `ext G m_j G r_j` terms of a guarded sum into a single `ext G (∑ m_j ⊙ r_j) G 1`
expression (or `0 ⊙ 1` if none). Used to repair `f` in `def:guarded-sum-operations` step 3
(`main.tex:332`) so that `f` and `(e + g)^{[*]}` remain proper. -/
def coalesceExtBody {α Φ S : Type*} : GuardedSum α Φ S → List (KAExp (α ⊕ Lit Φ) S)
  | [] => []
  | .ext _ m _ r :: gs => .sact m r :: coalesceExtBody gs
  | _ :: gs => coalesceExtBody gs

/-- Build the single coalesced loop expression `f` from `g = ext G e₁ H s` and `eStar = e^{[*]}`.
Every nonzero term in `[g] [·] eStar [·] [atom G 1]` has the form `ext G m_j G r_j`; coalescing
yields a single guarded expression `ext G (∑_j m_j ⊙ r_j) G 1` (or `.zero` if empty). -/
noncomputable def coalescedLoopExpr {α Φ S : Type*} [Fintype Φ] [Mul S] [One S]
    (G : Atom Φ) (e₁ : KAExp (α ⊕ Lit Φ) S) (H : Atom Φ) (s : S)
    (eStar : GuardedSum α Φ S) : GuardedExpr α Φ S :=
  let prod := gMul (gMul [.ext G e₁ H s] eStar) [.atom G 1]
  match coalesceExtBody prod with
  | [] => .zero
  | bs => .ext G (kaSum bs) G 1

/-- Guarded-sum Kleene star `e^{[*]}` (`main.tex:324-334`) with coalesced loop expression `f` in
the inductive step so that Lemma 5 (`lem:proper`) and Lemma 2 (`lem:hat-2`) hold. -/
noncomputable def gStar {α Φ S : Type*} [Fintype Φ] [Mul S] [One S] :
    GuardedSum α Φ S → GuardedSum α Φ S
  | [] => gOne α Φ S
  | [g] => gStarSingle g
  | g :: gs =>
      let eStar := gStar gs
      match g with
      | .zero => eStar
      | .atom _ _ => eStar
      | .ext G e₁ H s =>
          let f := coalescedLoopExpr G e₁ H s eStar
          gAdd eStar (gMul (gMul (gMul eStar (gStarSingle f)) [g]) eStar)

/-- Every `Φ`-atom belongs to `allAtoms Φ`. -/
theorem mem_allAtoms {Φ : Type*} [Fintype Φ] (G : Atom Φ) : G ∈ allAtoms Φ := by
  classical
  unfold allAtoms
  exact Finset.mem_toList.2 (Finset.mem_univ G)

/-- Summing over `allAtoms Φ` equals `∑ G : Atom Φ`. -/
theorem allAtoms_sum {Φ M : Type*} [Fintype Φ] [DecidableEq Φ] [AddCommMonoid M]
    (f : Atom Φ → M) :
    ((allAtoms Φ).map f).sum = ∑ G : Atom Φ, f G := by
  unfold allAtoms
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ G ∈ (@Finset.univ (Atom Φ) (@Pi.instFintype Φ (fun _ ↦ Bool) (Classical.decEq Φ) _ _)),
    f G = ∑ G : Atom Φ, f G
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext G; simp only [Finset.mem_univ]

/-- Length of `allAtoms Φ` equals `Fintype.card (Atom Φ)`. -/
theorem length_allAtoms (Φ : Type*) [Fintype Φ] [DecidableEq Φ] :
    (allAtoms Φ).length = Fintype.card (Atom Φ) := by
  unfold allAtoms
  rw [Finset.length_toList]
  have hcard :=
    @Finset.card_univ (Atom Φ) (@Pi.instFintype Φ (fun _ ↦ Bool) (Classical.decEq Φ) _ _)
  rw [hcard]
  congr 1
  exact Subsingleton.elim _ _

/-- Membership characterization for `gOne`. -/
theorem mem_gOne_iff {α Φ S : Type*} [Fintype Φ] [One S] {g : GuardedExpr α Φ S} :
    g ∈ gOne α Φ S ↔ ∃ G : Atom Φ, g = .atom G 1 := by
  simp only [gOne, List.mem_map, mem_allAtoms, true_and, eq_comm]

/-- Membership characterization for `gZero`. -/
theorem mem_gZero_iff {α Φ S : Type*} {g : GuardedExpr α Φ S} :
    g ∈ gZero α Φ S ↔ g = .zero := by
  simp only [gZero, List.mem_singleton]

/-- Membership characterization for `gAdd`. -/
theorem mem_gAdd_iff {α Φ S : Type*} {e f : GuardedSum α Φ S} {g : GuardedExpr α Φ S} :
    g ∈ gAdd e f ↔ g ∈ e ∨ g ∈ f :=
  List.mem_append

/-- Membership characterization for `gSact`. -/
theorem mem_gSact_iff {α Φ S : Type*} [Mul S] {e : GuardedSum α Φ S} {t : S}
    {g : GuardedExpr α Φ S} :
    g ∈ gSact e t ↔ ∃ g' ∈ e, g = g'.scale t := by
  simp only [gSact, List.mem_map, eq_comm]

/-- Membership characterization for `gMul`. -/
theorem mem_gMul_iff {α Φ S : Type*} [Fintype Φ] [Mul S] {e f : GuardedSum α Φ S}
    {g : GuardedExpr α Φ S} :
    g ∈ gMul e f ↔ ∃ g₁ ∈ e, ∃ g₂ ∈ f, g = g₁.fusion g₂ := by
  simp only [gMul, List.mem_flatMap, List.mem_map, eq_comm]

@[simp] theorem gStarSingle_zero {α Φ S : Type*} [Fintype Φ] [One S] :
    gStarSingle (GuardedExpr.zero : GuardedExpr α Φ S) = gOne α Φ S := by rfl

@[simp] theorem gStarSingle_atom {α Φ S : Type*} [Fintype Φ] [One S] (G : Atom Φ) (s : S) :
    gStarSingle (GuardedExpr.atom (α := α) G s) = gOne α Φ S := by rfl

theorem gStarSingle_ext_self {α Φ S : Type*} [Fintype Φ] [One S]
    (G : Atom Φ) (e : KAExp (α ⊕ Lit Φ) S) (s : S) :
    gStarSingle (GuardedExpr.ext G e G s) =
      gOne α Φ S ++ [.ext G (.mul e (.star (.sact (.mul (G.toKAExp α S) e) s))) G s] := by
  classical
  simp only [gStarSingle, ↓reduceIte]

theorem gStarSingle_ext_ne {α Φ S : Type*} [Fintype Φ] [One S]
    {G H : Atom Φ} (hGH : G ≠ H) (e : KAExp (α ⊕ Lit Φ) S) (s : S) :
    gStarSingle (GuardedExpr.ext G e H s) =
      gOne α Φ S ++ [.ext G e H s] := by
  classical
  simp only [gStarSingle, hGH, ↓reduceIte]

@[simp] theorem gStar_nil {α Φ S : Type*} [Fintype Φ] [Mul S] [One S] :
    gStar ([] : GuardedSum α Φ S) = gOne α Φ S := by rfl

@[simp] theorem gStar_singleton {α Φ S : Type*} [Fintype Φ] [Mul S] [One S]
    (g : GuardedExpr α Φ S) :
    gStar [g] = gStarSingle g := by rfl

theorem gStar_cons_cons_zero {α Φ S : Type*} [Fintype Φ] [Mul S] [One S]
    (g' : GuardedExpr α Φ S) (gs' : GuardedSum α Φ S) :
    gStar (GuardedExpr.zero :: g' :: gs') = gStar (g' :: gs') := by rfl

theorem gStar_cons_cons_atom {α Φ S : Type*} [Fintype Φ] [Mul S] [One S]
    (G : Atom Φ) (s : S) (g' : GuardedExpr α Φ S) (gs' : GuardedSum α Φ S) :
    gStar (GuardedExpr.atom G s :: g' :: gs') = gStar (g' :: gs') := by rfl

theorem gStar_cons_cons_ext {α Φ S : Type*} [Fintype Φ] [Mul S] [One S]
    (G : Atom Φ) (e₁ : KAExp (α ⊕ Lit Φ) S) (H : Atom Φ) (s : S)
    (g' : GuardedExpr α Φ S) (gs' : GuardedSum α Φ S) :
    gStar (GuardedExpr.ext G e₁ H s :: g' :: gs') =
      let eStar := gStar (g' :: gs')
      let f := coalescedLoopExpr G e₁ H s eStar
      gAdd eStar (gMul (gMul (gMul eStar (gStarSingle f)) [.ext G e₁ H s]) eStar) := by rfl

end GuardedSumOps

/-! ### Lemma 4: `KAT(S)`-Equivalence of Guarded-Sum Operations (`main.tex:589-633`) -/

section Lemma4

variable {α Φ S X : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
  [KleeneSAlgebraWithTests S X]

/-- Helper: `g₁ • g₂ ≡ g₁ · g₂` in every `KAT(S)`-model (`main.tex:600`). -/
theorem evalKAT_fusion (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (g₁ g₂ : GuardedExpr α Φ S) :
    evalKAT hA hP (kaToKAT (g₁.fusion g₂).toKAExp) =
      evalKAT hA hP (kaToKAT g₁.toKAExp) * evalKAT hA hP (kaToKAT g₂.toKAExp) := by
  classical
  let hExt : α ⊕ Lit Φ → X := fun x ↦ match x with
    | .inl a => hA a
    | .inr (.pos p) => hP p
    | .inr (.neg p) => KleeneSAlgebraWithTests.testCompl (S := S) (hP p)
  have hself : ∀ G : Atom Φ,
      evalKA hExt (G.toKAExp α S) * evalKA hExt (G.toKAExp α S) = evalKA hExt (G.toKAExp α S) := by
    intro G
    have h := evalAtom_mul_self (α := α) (S := S) hA hhP G
    rw [evalKAT_kaToKAT] at h
    exact h
  have hne : ∀ {G H : Atom Φ}, G ≠ H →
      evalKA hExt (G.toKAExp α S) * evalKA hExt (H.toKAExp α S) = 0 := by
    intro G H hGH
    have h := evalAtom_mul_ne (α := α) (S := S) hA hhP hGH
    rw [evalKAT_kaToKAT, evalKAT_kaToKAT] at h
    exact h
  cases g₁ with
  | zero =>
    simp only [GuardedExpr.fusion, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
      KleeneSAlgebra.sact_zero_left, zero_mul]
  | atom G s₁ =>
    cases g₂ with
    | zero =>
      simp only [GuardedExpr.fusion, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
        KleeneSAlgebra.sact_zero_left, mul_zero]
    | atom H s₂ =>
      simp only [GuardedExpr.fusion]
      by_cases hGH : G = H
      · subst hGH
        simp only [↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact]
        change evalKA hExt (G.toKAExp α S) ⊙ (s₁ * s₂) =
          (evalKA hExt (G.toKAExp α S) ⊙ s₁) * (evalKA hExt (G.toKAExp α S) ⊙ s₂)
        rw [KleeneSAlgebra.sact_mul, ← KleeneSAlgebra.mul_sact_eq_mul_right,
          ← KleeneSAlgebra.mul_sact_eq_mul_left, hself G]
      · simp only [hGH, ↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
          KleeneSAlgebra.sact_zero_left]
        change (0 : X) = (evalKA hExt (G.toKAExp α S) ⊙ s₁) * (evalKA hExt (H.toKAExp α S) ⊙ s₂)
        rw [← KleeneSAlgebra.mul_sact_eq_mul_right, ← KleeneSAlgebra.mul_sact_eq_mul_left,
          hne hGH, KleeneSAlgebra.sact_zero_left, KleeneSAlgebra.sact_zero_left]
    | ext H e₂ K s₂ =>
      simp only [GuardedExpr.fusion]
      by_cases hGH : G = H
      · subst hGH
        simp only [↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_mul]
        change (evalKA hExt (G.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (K.toKAExp α S)) ⊙
            (s₁ * s₂) =
          (evalKA hExt (G.toKAExp α S) ⊙ s₁) *
            ((evalKA hExt (G.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (K.toKAExp α S)) ⊙ s₂)
        rw [KleeneSAlgebra.sact_mul, ← KleeneSAlgebra.mul_sact_eq_mul_right,
          ← KleeneSAlgebra.mul_sact_eq_mul_left, ← mul_assoc, ← mul_assoc, hself G]
      · simp only [hGH, ↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
          evalKA_mul, KleeneSAlgebra.sact_zero_left]
        change (0 : X) = (evalKA hExt (G.toKAExp α S) ⊙ s₁) *
          ((evalKA hExt (H.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (K.toKAExp α S)) ⊙ s₂)
        rw [← KleeneSAlgebra.mul_sact_eq_mul_right, ← KleeneSAlgebra.mul_sact_eq_mul_left,
          ← mul_assoc, ← mul_assoc, hne hGH, zero_mul, zero_mul, KleeneSAlgebra.sact_zero_left,
          KleeneSAlgebra.sact_zero_left]
  | ext G e₁ H s₁ =>
    cases g₂ with
    | zero =>
      simp only [GuardedExpr.fusion, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
        KleeneSAlgebra.sact_zero_left, mul_zero]
    | atom K s₂ =>
      simp only [GuardedExpr.fusion]
      by_cases hHK : H = K
      · subst hHK
        simp only [↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_mul]
        change (evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) ⊙
            (s₁ * s₂) =
          ((evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) ⊙ s₁) *
            (evalKA hExt (H.toKAExp α S) ⊙ s₂)
        rw [KleeneSAlgebra.sact_mul, ← KleeneSAlgebra.mul_sact_eq_mul_right,
          ← KleeneSAlgebra.mul_sact_eq_mul_left,
          mul_assoc (evalKA hExt (G.toKAExp α S) * evalKA hExt e₁), hself H]
      · simp only [hHK, ↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
          evalKA_mul, KleeneSAlgebra.sact_zero_left]
        change (0 : X) =
          ((evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) ⊙ s₁) *
            (evalKA hExt (K.toKAExp α S) ⊙ s₂)
        rw [← KleeneSAlgebra.mul_sact_eq_mul_right, ← KleeneSAlgebra.mul_sact_eq_mul_left,
          mul_assoc, hne hHK, mul_zero, KleeneSAlgebra.sact_zero_left,
          KleeneSAlgebra.sact_zero_left]
    | ext K e₂ L s₂ =>
      simp only [GuardedExpr.fusion]
      by_cases hHK : H = K
      · subst hHK
        simp only [↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_mul]
        change (evalKA hExt (G.toKAExp α S) *
            (evalKA hExt e₁ * evalKA hExt (H.toKAExp α S) * evalKA hExt e₂) *
            evalKA hExt (L.toKAExp α S)) ⊙ (s₁ * s₂) =
          ((evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) ⊙ s₁) *
          ((evalKA hExt (H.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (L.toKAExp α S)) ⊙ s₂)
        rw [KleeneSAlgebra.sact_mul, ← KleeneSAlgebra.mul_sact_eq_mul_right,
          ← KleeneSAlgebra.mul_sact_eq_mul_left]
        congr 2
        calc evalKA hExt (G.toKAExp α S) *
              (evalKA hExt e₁ * evalKA hExt (H.toKAExp α S) * evalKA hExt e₂) *
              evalKA hExt (L.toKAExp α S)
            = evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ *
              (evalKA hExt (H.toKAExp α S) * evalKA hExt (H.toKAExp α S)) *
              (evalKA hExt e₂ * evalKA hExt (L.toKAExp α S)) := by
                rw [hself H]; simp only [mul_assoc]
          _ = (evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) *
              (evalKA hExt (H.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (L.toKAExp α S)) := by
                simp only [mul_assoc]
      · simp only [hHK, ↓reduceIte, GuardedExpr.toKAExp, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
          evalKA_mul, KleeneSAlgebra.sact_zero_left]
        change (0 : X) =
          ((evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) ⊙ s₁) *
          ((evalKA hExt (K.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (L.toKAExp α S)) ⊙ s₂)
        rw [← KleeneSAlgebra.mul_sact_eq_mul_right, ← KleeneSAlgebra.mul_sact_eq_mul_left]
        have h0 :
            (evalKA hExt (G.toKAExp α S) * evalKA hExt e₁ * evalKA hExt (H.toKAExp α S)) *
            (evalKA hExt (K.toKAExp α S) * evalKA hExt e₂ * evalKA hExt (L.toKAExp α S)) = 0 := by
          rw [mul_assoc (evalKA hExt (G.toKAExp α S) * evalKA hExt e₁),
            ← mul_assoc (evalKA hExt (H.toKAExp α S)),
            ← mul_assoc (evalKA hExt (H.toKAExp α S)), hne hHK, zero_mul, zero_mul, mul_zero]
        rw [h0, KleeneSAlgebra.sact_zero_left, KleeneSAlgebra.sact_zero_left]

/-- **Lemma 4.1 (`lem:guardedsums`, `main.tex:592`)**: `[1] ≡ 1`. -/
theorem guardedSum_eval_gOne (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) :
    evalKAT hA hP (kaToKAT (gOne α Φ S).toKAExp) = 1 := by
  classical
  rw [GuardedSum.evalKAT_toKAExp, gOne, List.map_map]
  have hmap : ((allAtoms Φ).map
      ((fun g : GuardedExpr α Φ S ↦ evalKAT hA hP (kaToKAT g.toKAExp)) ∘
        fun G ↦ GuardedExpr.atom G (1 : S))) =
      (allAtoms Φ).map fun G ↦ evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
    refine List.map_congr_left fun G _ ↦ ?_
    simp only [Function.comp_apply, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact,
      KleeneSAlgebra.sact_one]
  rw [hmap, allAtoms]
  have hsum : ((Finset.univ : Finset (Atom Φ)).toList.map
      fun G ↦ evalKAT hA hP (kaToKAT (G.toKAExp α S))).sum =
      ∑ G : Atom Φ, evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  exact evalAtom_sum_eq_one hA hhP

/-- **Lemma 4.1 (`lem:guardedsums`, `main.tex:592`)**: `[0] ≡ 0`. -/
theorem guardedSum_eval_gZero (hA : α → X) (hP : Φ → X) :
    evalKAT hA hP (kaToKAT (gZero α Φ S).toKAExp) = 0 := by
  rw [GuardedSum.evalKAT_toKAExp, gZero]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    GuardedExpr.toKAExp_zero, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
    KleeneSAlgebra.sact_zero_left]

/-- **Lemma 4.2 (`lem:guardedsums`, `main.tex:593`)**: `e [+] f ≡ e + f`. -/
theorem guardedSum_eval_gAdd (hA : α → X) (hP : Φ → X) (e f : GuardedSum α Φ S) :
    evalKAT hA hP (kaToKAT (gAdd e f).toKAExp) =
      evalKAT hA hP (kaToKAT e.toKAExp) + evalKAT hA hP (kaToKAT f.toKAExp) :=
  GuardedSum.evalKAT_toKAExp_append hA hP e f

/-- **Lemma 4.3 (`lem:guardedsums`, `main.tex:594`)**: `e [⊙ t] ≡ e ⊙ t`. -/
theorem guardedSum_eval_gSact (hA : α → X) (hP : Φ → X) (e : GuardedSum α Φ S) (t : S) :
    evalKAT hA hP (kaToKAT (gSact e t).toKAExp) =
      evalKAT hA hP (kaToKAT e.toKAExp) ⊙ t := by
  rw [GuardedSum.evalKAT_toKAExp, GuardedSum.evalKAT_toKAExp, gSact, List.map_map]
  induction e with
  | nil => simp only [List.map_nil, List.sum_nil, KleeneSAlgebra.sact_zero_left]
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, KleeneSAlgebra.sact_add_left, ih]
    congr 1
    cases g with
    | zero =>
      simp only [GuardedExpr.scale, GuardedExpr.toKAExp_zero, evalKAT_kaToKAT, evalKA_sact,
        evalKA_zero, KleeneSAlgebra.sact_zero_left]
    | atom G s =>
      simp only [GuardedExpr.scale, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact,
        KleeneSAlgebra.sact_mul]
    | ext G m H s =>
      simp only [GuardedExpr.scale, GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_sact,
        KleeneSAlgebra.sact_mul]

/-- **Lemma 4.4 (`lem:guardedsums`, `main.tex:595`)**: `e [·] f ≡ e · f`. -/
theorem guardedSum_eval_gMul (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (e f : GuardedSum α Φ S) :
    evalKAT hA hP (kaToKAT (gMul e f).toKAExp) =
      evalKAT hA hP (kaToKAT e.toKAExp) * evalKAT hA hP (kaToKAT f.toKAExp) := by
  have hrow : ∀ (g₁ : GuardedExpr α Φ S) (fs : GuardedSum α Φ S),
      ((fs.map fun g₂ ↦ g₁.fusion g₂).map fun g ↦ evalKAT hA hP (kaToKAT g.toKAExp)).sum =
        evalKAT hA hP (kaToKAT g₁.toKAExp) *
          (fs.map fun g ↦ evalKAT hA hP (kaToKAT g.toKAExp)).sum := by
    intro g₁ fs
    rw [List.map_map]
    induction fs with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
    | cons g₂ fs ihf =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add, ihf]
      congr 1
      exact evalKAT_fusion hA hhP g₁ g₂
  rw [GuardedSum.evalKAT_toKAExp, GuardedSum.evalKAT_toKAExp, GuardedSum.evalKAT_toKAExp, gMul]
  induction e with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, zero_mul]
  | cons g₁ gs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      add_mul, ih, hrow]

private lemma kstar_unroll_left {Y : Type*} [KleeneAlgebra Y] (a : Y) :
    a∗ = 1 + a * a∗ := by
  refine le_antisymm ?_ (add_le one_le_kstar mul_kstar_le_kstar)
  refine kstar_le_of_mul_le_right le_self_add ?_
  calc a * (1 + a * a∗) ≤ a * a∗ := mul_right_mono (add_le one_le_kstar mul_kstar_le_kstar)
    _ ≤ 1 + a * a∗ := le_add_self

private lemma kstar_unroll_right {Y : Type*} [KleeneAlgebra Y] (a : Y) :
    a∗ = 1 + a∗ * a := by
  rw [kstar_mul_self_eq_mul_kstar]
  exact kstar_unroll_left a

/-- Single guarded-expression star satisfies `g^{[*]} ≡ g∗` (`main.tex:602-622`). -/
theorem guardedSum_eval_gStarSingle (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (g : GuardedExpr α Φ S) :
    evalKAT hA hP (kaToKAT (gStarSingle g).toKAExp) =
      (evalKAT hA hP (kaToKAT g.toKAExp))∗ := by
  classical
  cases g with
  | zero =>
    rw [gStarSingle, guardedSum_eval_gOne hA hhP, GuardedExpr.toKAExp_zero, evalKAT_kaToKAT,
      evalKA_sact, evalKA_zero, KleeneSAlgebra.sact_zero_left, kstar_zero]
  | atom G s =>
    rw [gStarSingle, guardedSum_eval_gOne hA hhP, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT,
      evalKA_sact]
    symm
    refine le_antisymm ?_ one_le_kstar
    have hle : evalKAT hA hP (kaToKAT (G.toKAExp α S)) ⊙ s ≤ 1 :=
      (sact_le_self_of_copi _ s).trans
        (KleeneSAlgebraWithTests.test_le_one (S := S) (isTest_evalAtom hA hhP G))
    rw [evalKAT_kaToKAT] at hle
    exact kstar_le_of_mul_le_right le_rfl (by simpa only [mul_one] using hle)
  | ext G e H s =>
    let hExt : α ⊕ Lit Φ → X := fun x ↦ match x with
      | .inl a => hA a
      | .inr (.pos p) => hP p
      | .inr (.neg p) => KleeneSAlgebraWithTests.testCompl (S := S) (hP p)
    let xG : X := evalKA hExt (G.toKAExp α S)
    let xE : X := evalKA hExt e
    let xH : X := evalKA hExt (H.toKAExp α S)
    have hG_eq : evalKAT hA hP (kaToKAT (G.toKAExp α S)) = xG := evalKAT_kaToKAT hA hP _
    have hH_eq : evalKAT hA hP (kaToKAT (H.toKAExp α S)) = xH := evalKAT_kaToKAT hA hP _
    simp only [gStarSingle]
    by_cases hGH : G = H
    · subst hGH
      simp only [↓reduceIte]
      rw [GuardedSum.evalKAT_toKAExp_append, guardedSum_eval_gOne hA hhP,
        GuardedSum.evalKAT_toKAExp]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_sact, evalKA_mul, evalKA_star]
      change 1 + (xG * (xE * ((xG * xE) ⊙ s)∗) * xG) ⊙ s = ((xG * xE * xG) ⊙ s)∗
      have hGG : xG * xG = xG := by
        rw [← hG_eq]
        exact evalAtom_mul_self hA hhP G
      have hslide : (xG * xE * (xG ⊙ s))∗ = 1 + (xG * xE) * ((xG ⊙ s) * (xG * xE))∗ * (xG ⊙ s) := by
        calc (xG * xE * (xG ⊙ s))∗
            = 1 + (xG * xE * (xG ⊙ s)) * (xG * xE * (xG ⊙ s))∗ := kstar_unroll_left _
          _ = 1 + (xG * xE) * ((xG ⊙ s) * ((xG * xE) * (xG ⊙ s))∗) := by rw [mul_assoc]
          _ = 1 + (xG * xE) * (((xG ⊙ s) * (xG * xE))∗ * (xG ⊙ s)) := by
              rw [kstar_sliding (xG ⊙ s) (xG * xE)]
          _ = 1 + (xG * xE) * ((xG ⊙ s) * (xG * xE))∗ * (xG ⊙ s) := by simp only [mul_assoc]
      have hinner : (xG ⊙ s) * (xG * xE) = (xG * xE) ⊙ s := by
        rw [← KleeneSAlgebra.mul_sact_eq_mul_left, ← mul_assoc, hGG]
      have hmain : (xG * xE * xG) ⊙ s = xG * xE * (xG ⊙ s) :=
        KleeneSAlgebra.mul_sact_eq_mul_right _ _ s
      rw [hmain, hslide, hinner, ← KleeneSAlgebra.mul_sact_eq_mul_right, mul_assoc xG xE]
    · simp only [hGH, ↓reduceIte]
      rw [GuardedSum.evalKAT_toKAExp_append, guardedSum_eval_gOne hA hhP,
        GuardedSum.evalKAT_toKAExp]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_sact, evalKA_mul]
      change 1 + (xG * xE * xH) ⊙ s = ((xG * xE * xH) ⊙ s)∗
      have hHG : xH * xG = 0 := by
        rw [← hH_eq, ← hG_eq]
        exact evalAtom_mul_ne hA hhP (Ne.symm hGH)
      let y : X := (xG * xE * xH) ⊙ s
      have hy2 : y * y = 0 := by
        simp only [y, ← KleeneSAlgebra.mul_sact_eq_mul_right, ← KleeneSAlgebra.mul_sact_eq_mul_left]
        have h0 : (xG * xE * xH) * (xG * xE * xH) = 0 := by
          rw [mul_assoc (xG * xE) xH, ← mul_assoc xH (xG * xE), ← mul_assoc xH xG, hHG, zero_mul,
            zero_mul, mul_zero]
        rw [h0, KleeneSAlgebra.sact_zero_left, KleeneSAlgebra.sact_zero_left]
      change 1 + y = y∗
      symm
      refine le_antisymm ?_ ?_
      · refine kstar_le_of_mul_le_right le_self_add ?_
        rw [mul_add, mul_one, hy2, add_zero]
        exact le_add_self
      · exact add_le one_le_kstar (le_kstar)

/-- In any `KAT(S)`-model, `coalescedLoopExpr G e₁ H s eStar` evaluates to
`(ext G e₁ H s) * eStar * G`. -/
theorem evalKAT_coalescedLoopExpr (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (G : Atom Φ) (e₁ : KAExp (α ⊕ Lit Φ) S) (H : Atom Φ) (s : S)
    (eStar : GuardedSum α Φ S) :
    evalKAT hA hP (kaToKAT (coalescedLoopExpr G e₁ H s eStar).toKAExp) =
      evalKAT hA hP (kaToKAT (GuardedExpr.ext G e₁ H s).toKAExp) *
        evalKAT hA hP (kaToKAT eStar.toKAExp) *
        evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
  let prod : GuardedSum α Φ S := gMul (gMul [.ext G e₁ H s] eStar) [.atom G 1]
  have hprod_eval : evalKAT hA hP (kaToKAT prod.toKAExp) =
      evalKAT hA hP (kaToKAT (GuardedExpr.ext G e₁ H s).toKAExp) *
        evalKAT hA hP (kaToKAT eStar.toKAExp) *
        evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
    rw [show prod = gMul (gMul [.ext G e₁ H s] eStar) [.atom G 1] from rfl,
      guardedSum_eval_gMul hA hhP, guardedSum_eval_gMul hA hhP]
    have h1 : evalKAT hA hP (kaToKAT (GuardedSum.toKAExp [GuardedExpr.ext G e₁ H s])) =
        evalKAT hA hP (kaToKAT (GuardedExpr.ext G e₁ H s).toKAExp) := rfl
    have h2 : evalKAT hA hP (kaToKAT (GuardedSum.toKAExp [GuardedExpr.atom G (1 : S)])) =
        evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
      rw [GuardedSum.toKAExp, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact,
        KleeneSAlgebra.sact_one, ← evalKAT_kaToKAT]
    rw [h1, h2]
  have hterms : ∀ g ∈ prod, g = .zero ∨ ∃ m r, g = .ext G m G r := by
    intro g hg
    simp only [prod, gMul, List.mem_flatMap, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨g', ⟨g₀, rfl, t, _, rfl⟩, g₂, rfl, rfl⟩
    cases t with
    | zero =>
      left; simp only [GuardedExpr.fusion]
    | atom K r =>
      classical
      simp only [GuardedExpr.fusion]
      split_ifs with h1
      · dsimp only
        split_ifs with h2
        · subst h2; right; exact ⟨e₁, s * r * 1, rfl⟩
        · left; rfl
      · left; rfl
    | ext K m L r =>
      classical
      simp only [GuardedExpr.fusion]
      split_ifs with h1
      · dsimp only
        split_ifs with h2
        · subst h2; right; exact ⟨.mul (.mul e₁ (H.toKAExp α S)) m, s * r * 1, rfl⟩
        · left; rfl
      · left; rfl
  have hcoal_sum : ∀ gs : GuardedSum α Φ S,
      (∀ g ∈ gs, g = .zero ∨ ∃ m r, g = .ext G m G r) →
      evalKAT hA hP (kaToKAT gs.toKAExp) =
        evalKAT hA hP (kaToKAT (G.toKAExp α S)) *
          evalKAT hA hP (kaToKAT (kaSum (coalesceExtBody gs))) *
          evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
    intro gs hgs
    rw [GuardedSum.evalKAT_toKAExp]
    induction gs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, coalesceExtBody, evalKAT_kaToKAT, evalKA_kaSum,
        mul_zero, zero_mul]
    | cons g gs ih =>
      have hsub : ∀ g' ∈ gs, g' = .zero ∨ ∃ m r, g' = .ext G m G r :=
        fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg')
      rcases hgs g (List.mem_cons_self ..) with rfl | ⟨m, r, rfl⟩
      · rw [List.map_cons, List.sum_cons, GuardedExpr.toKAExp_zero, evalKAT_kaToKAT,
          evalKA_sact, evalKA_zero, KleeneSAlgebra.sact_zero_left, zero_add]
        exact ih hsub
      · simp only [List.map_cons, List.sum_cons, coalesceExtBody, ih hsub]
        simp only [GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_kaSum, List.map_cons,
          List.sum_cons, evalKA_sact, evalKA_mul, mul_add, add_mul,
          KleeneSAlgebra.mul_sact_eq_mul_right]
        congr 1
        rw [← KleeneSAlgebra.mul_sact_eq_mul_right, KleeneSAlgebra.mul_sact_eq_mul_left,
          KleeneSAlgebra.mul_sact_eq_mul_right]
  rw [← hprod_eval, hcoal_sum prod hterms]
  unfold coalescedLoopExpr
  change evalKAT hA hP (kaToKAT (match coalesceExtBody prod with
    | [] => GuardedExpr.zero
    | bs => GuardedExpr.ext G (kaSum bs) G 1).toKAExp) =
    evalKAT hA hP (kaToKAT (G.toKAExp α S)) *
      evalKAT hA hP (kaToKAT (kaSum (coalesceExtBody prod))) *
      evalKAT hA hP (kaToKAT (G.toKAExp α S))
  generalize coalesceExtBody prod = cs
  cases cs with
  | nil =>
    simp only [GuardedExpr.toKAExp_zero, evalKAT_kaToKAT, evalKA_kaSum, List.map_nil, List.sum_nil,
      evalKA_sact, evalKA_zero, KleeneSAlgebra.sact_zero_left, mul_zero, zero_mul]
  | cons b bs =>
    simp only [GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_sact, evalKA_mul,
      KleeneSAlgebra.sact_one]

end Lemma4

/-- In `FPS (α ⊕ Lit Φ) S`, `coalescedLoopExpr G e₁ H s eStar` has the exact same standard language
`stdLang` as the uncoalesced guarded-sum product `gMul (gMul [ext G e₁ H s] eStar) [atom G 1]`. -/
theorem stdLang_coalescedLoopExpr {α Φ S : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
    (G : Atom Φ) (e₁ : KAExp (α ⊕ Lit Φ) S) (H : Atom Φ) (s : S) (eStar : GuardedSum α Φ S) :
    stdLang CopiSemiring.add_idem (coalescedLoopExpr G e₁ H s eStar).toKAExp =
      stdLang CopiSemiring.add_idem
        (gMul (gMul [.ext G e₁ H s] eStar) [.atom G 1]).toKAExp := by
  let prod : GuardedSum α Φ S := gMul (gMul [.ext G e₁ H s] eStar) [.atom G 1]
  have hterms : ∀ g ∈ prod, g = .zero ∨ ∃ m r, g = .ext G m G r := by
    intro g hg
    simp only [prod, gMul, List.mem_flatMap, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨g', ⟨g₀, rfl, t, _, rfl⟩, g₂, rfl, rfl⟩
    cases t with
    | zero => left; simp only [GuardedExpr.fusion]
    | atom K r =>
      classical
      simp only [GuardedExpr.fusion]
      split_ifs with h1
      · dsimp only
        split_ifs with h2
        · subst h2; right; exact ⟨e₁, s * r * 1, rfl⟩
        · left; rfl
      · left; rfl
    | ext K m L r =>
      classical
      simp only [GuardedExpr.fusion]
      split_ifs with h1
      · dsimp only
        split_ifs with h2
        · subst h2; right; exact ⟨.mul (.mul e₁ (H.toKAExp α S)) m, s * r * 1, rfl⟩
        · left; rfl
      · left; rfl
  have hcoal_lang : ∀ gs : GuardedSum α Φ S,
      (∀ g ∈ gs, g = .zero ∨ ∃ m r, g = .ext G m G r) →
      stdLang CopiSemiring.add_idem gs.toKAExp =
        FPS.single (G.toWord α) 1 *
          stdLang CopiSemiring.add_idem (kaSum (coalesceExtBody gs)) *
          FPS.single (G.toWord α) 1 := by
    intro gs hgs
    let _instFPS := FPS.kleeneSAlgebraOfIdem (α := α ⊕ Lit Φ) (S := S) CopiSemiring.add_idem
    rw [GuardedSum.stdLang_toKAExp]
    induction gs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, coalesceExtBody, stdLang_eq_evalKA, evalKA_kaSum,
        mul_zero, zero_mul]
    | cons g gs ih =>
      have hsub : ∀ g' ∈ gs, g' = .zero ∨ ∃ m r, g' = .ext G m G r :=
        fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg')
      rcases hgs g (List.mem_cons_self ..) with rfl | ⟨m, r, rfl⟩
      · rw [List.map_cons, List.sum_cons, GuardedExpr.toKAExp_zero, stdLang_sact, stdLang_zero]
        have hz : (0 : FPS (α ⊕ Lit Φ) S).smulRight 1 = 0 := by
          ext w; simp only [FPS.smulRight_coeff, FPS.zero_coeff, zero_mul]
        rw [hz, zero_add]
        exact ih hsub
      · rw [List.map_cons, List.sum_cons, ih hsub, coalesceExtBody]
        have hka : stdLang CopiSemiring.add_idem (kaSum (KAExp.sact m r :: coalesceExtBody gs)) =
            (stdLang CopiSemiring.add_idem m).smulRight r +
              stdLang CopiSemiring.add_idem (kaSum (coalesceExtBody gs)) := by
          rw [stdLang_eq_evalKA, evalKA_kaSum, List.map_cons, List.sum_cons, evalKA_sact,
            ← evalKA_kaSum, ← stdLang_eq_evalKA, ← stdLang_eq_evalKA]
          rfl
        rw [hka, mul_add, add_mul]
        congr 1
        rw [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, stdLang_mul, Atom.stdLang_toKAExp]
        change ((FPS.single (G.toWord α) 1 * stdLang CopiSemiring.add_idem m) *
            FPS.single (G.toWord α) 1) ⊙ r =
          (FPS.single (G.toWord α) 1 * (stdLang CopiSemiring.add_idem m ⊙ r)) *
            FPS.single (G.toWord α) 1
        rw [KleeneSAlgebra.mul_sact_eq_mul_left, KleeneSAlgebra.mul_sact_eq_mul_right]
  rw [hcoal_lang prod hterms]
  unfold coalescedLoopExpr
  change stdLang CopiSemiring.add_idem (match coalesceExtBody prod with
    | [] => GuardedExpr.zero
    | bs => GuardedExpr.ext G (kaSum bs) G 1).toKAExp = _
  generalize coalesceExtBody prod = cs
  cases cs with
  | nil =>
    let _instFPS := FPS.kleeneSAlgebraOfIdem (α := α ⊕ Lit Φ) (S := S) CopiSemiring.add_idem
    simp only [GuardedExpr.toKAExp_zero, stdLang_eq_evalKA, evalKA_kaSum, List.map_nil,
      List.sum_nil, evalKA_sact, evalKA_zero, KleeneSAlgebra.sact_zero_left, mul_zero, zero_mul]
  | cons b bs =>
    simp only [GuardedExpr.toKAExp_ext, stdLang_sact, stdLang_mul, Atom.stdLang_toKAExp]
    ext w
    simp only [FPS.smulRight_coeff, mul_one]

section Lemma4Star

variable {α Φ S X : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
  [KleeneSAlgebraWithTests S X]

/-- **Lemma 4.5 (`lem:guardedsums`, `main.tex:596`)**: `e^{[*]} ≡ e∗` for every guarded sum `e`
over a finite copi-semiring `S`. -/
theorem guardedSum_eval_gStar (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (e : GuardedSum α Φ S) :
    evalKAT hA hP (kaToKAT (gStar e).toKAExp) =
      (evalKAT hA hP (kaToKAT e.toKAExp))∗ := by
  induction e with
  | nil =>
    rw [gStar, guardedSum_eval_gOne hA hhP, GuardedSum.toKAExp, evalKAT_kaToKAT, evalKA_sact,
      evalKA_zero, KleeneSAlgebra.sact_zero_left, kstar_zero]
  | cons g gs ih =>
    cases gs with
    | nil =>
      simpa only [gStar, GuardedSum.toKAExp] using guardedSum_eval_gStarSingle hA hhP g
    | cons g' gs' =>
      let rest : GuardedSum α Φ S := g' :: gs'
      have hsplit : evalKAT hA hP (kaToKAT (GuardedSum.toKAExp (g :: rest))) =
          evalKAT hA hP (kaToKAT g.toKAExp) + evalKAT hA hP (kaToKAT rest.toKAExp) := by
        simp only [GuardedSum.evalKAT_toKAExp, List.map_cons, List.sum_cons]
      rw [hsplit]
      let E : X := evalKAT hA hP (kaToKAT rest.toKAExp)
      have hE : evalKAT hA hP (kaToKAT (gStar rest).toKAExp) = E∗ := ih
      cases g with
      | zero =>
        change evalKAT hA hP (kaToKAT (gStar rest).toKAExp) = _
        rw [hE, GuardedExpr.toKAExp_zero, evalKAT_kaToKAT, evalKA_sact, evalKA_zero,
          KleeneSAlgebra.sact_zero_left, zero_add]
      | atom G s =>
        change evalKAT hA hP (kaToKAT (gStar rest).toKAExp) = _
        rw [hE, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact]
        have hle : evalKAT hA hP (kaToKAT (G.toKAExp α S)) ⊙ s ≤ 1 :=
          (sact_le_self_of_copi _ s).trans
            (KleeneSAlgebraWithTests.test_le_one (S := S) (isTest_evalAtom hA hhP G))
        rw [evalKAT_kaToKAT] at hle
        rw [add_comm, kstar_add_of_le_one hle]
      | ext G e₁ H s =>
        change evalKAT hA hP (kaToKAT (gAdd (gStar rest)
          (gMul (gMul (gMul (gStar rest) (gStarSingle (coalescedLoopExpr G e₁ H s (gStar rest))))
            [.ext G e₁ H s]) (gStar rest))).toKAExp) = _
        rw [guardedSum_eval_gAdd, guardedSum_eval_gMul hA hhP, guardedSum_eval_gMul hA hhP,
          guardedSum_eval_gMul hA hhP, guardedSum_eval_gStarSingle hA hhP,
          evalKAT_coalescedLoopExpr hA hhP, hE]
        have hg1 :
            evalKAT hA hP (kaToKAT (GuardedSum.toKAExp [GuardedExpr.ext G e₁ H s])) =
              evalKAT hA hP (kaToKAT (GuardedExpr.ext G e₁ H s).toKAExp) := rfl
        rw [hg1]
        let xG : X := evalKAT hA hP (kaToKAT (G.toKAExp α S))
        let xV : X := evalKAT hA hP (kaToKAT (GuardedExpr.ext G e₁ H s).toKAExp)
        change E∗ + E∗ * (xV * E∗ * xG)∗ * xV * E∗ = (xV + E)∗
        have hGxV : xG * xV = xV := by
          simp only [xG, xV, GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_sact, evalKA_mul]
          rw [← KleeneSAlgebra.mul_sact_eq_mul_right, ← mul_assoc, ← mul_assoc]
          have hself := evalAtom_mul_self (α := α) (S := S) hA hhP G
          rw [evalKAT_kaToKAT] at hself
          rw [hself]
        have hstep : (xV * E∗)∗ * xV = (xV * E∗ * xG)∗ * xV := by
          have hGxVE : xG * (xV * E∗) = xV * E∗ := by rw [← mul_assoc, hGxV]
          have hslide : (xV * E∗)∗ * xG = xG * (xV * E∗ * xG)∗ := by
            calc (xV * E∗)∗ * xG = (xG * (xV * E∗))∗ * xG := by rw [hGxVE]
              _ = xG * (xV * E∗ * xG)∗ := kstar_sliding xG (xV * E∗)
          have h2 : xG * ((xV * E∗ * xG)∗ * xV) = (xV * E∗ * xG)∗ * xV := by
            have hunroll : (xV * E∗ * xG)∗ = 1 + xV * E∗ * xG * (xV * E∗ * xG)∗ :=
              kstar_unroll_left _
            conv_lhs => rw [hunroll]
            conv_rhs => rw [hunroll]
            rw [add_mul, one_mul, mul_add, hGxV]
            congr 1
            simp only [← mul_assoc, hGxV]
          calc (xV * E∗)∗ * xV = (xV * E∗)∗ * (xG * xV) := by rw [hGxV]
            _ = ((xV * E∗)∗ * xG) * xV := by rw [← mul_assoc]
            _ = (xG * (xV * E∗ * xG)∗) * xV := by rw [hslide]
            _ = xG * ((xV * E∗ * xG)∗ * xV) := by rw [mul_assoc]
            _ = (xV * E∗ * xG)∗ * xV := h2
        symm
        calc (xV + E)∗ = (E + xV)∗ := by rw [add_comm]
          _ = E∗ * (xV * E∗)∗ := kstar_add E xV
          _ = E∗ * (1 + (xV * E∗)∗ * (xV * E∗)) := by rw [← kstar_unroll_right]
          _ = E∗ + E∗ * ((xV * E∗)∗ * xV * E∗) := by rw [mul_add, mul_one, mul_assoc]
          _ = E∗ + E∗ * (xV * E∗ * xG)∗ * xV * E∗ := by
            rw [hstep]
            simp only [mul_assoc]

end Lemma4Star

/-! ### Sharpness Witness: Integrality (`s ≤ 1`) Is Necessary for `(G ⊙ s)∗ = 1` (`main.tex:606`) -/

/-- On the non-integral idempotent copo-semiring `IdemThree` (`0 < 1 < top`, where `top ≰ 1`),
`(1 ⊙ top)∗ = 1 ⊙ top ≠ 1`, witnessing Sedlár's remark (`main.tex:606`) that integrality `s ≤ 1`
(copi-semiring) is required for Lemma 4.5 (`(G ⊙ s)∗ ≡ 1`). -/
theorem idemThree_star_counterexample :
    let _inst : KleeneSAlgebra IdemThree (FPS Unit IdemThree) :=
      FPS.kleeneSAlgebraOfIdem IdemThree.add_idem
    (((1 : FPS Unit IdemThree) ⊙ IdemThree.top)∗) ≠ (1 : FPS Unit IdemThree) := by
  intro _inst h
  have hle : ((1 : FPS Unit IdemThree) ⊙ IdemThree.top) ≤ (1 : FPS Unit IdemThree) :=
    le_kstar.trans_eq h
  have hc := hle []
  change ((1 : FPS Unit IdemThree).smulRight IdemThree.top).coeff [] ≤
    (1 : FPS Unit IdemThree).coeff [] at hc
  simp only [FPS.smulRight_coeff, FPS.one_coeff, ↓reduceIte, one_mul] at hc
  exact IdemThree.not_top_le_one hc

end Papers.arxiv_2407_07570

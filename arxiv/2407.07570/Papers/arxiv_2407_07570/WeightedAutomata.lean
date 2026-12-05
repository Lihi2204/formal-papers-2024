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

public import Papers.arxiv_2407_07570.MatrixKleene

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Unconditional Proof of Ésik and Kuich's Completeness Theorem

This module gives an unconditional proof under standard Lean axioms of Ésik and Kuich's
completeness theorem (`thm:EK`, `main.tex:165-167`) and its standard-language corollary
(`coro:EK`, `main.tex:172-173`) for finite additively idempotent copo-semirings `S` (and hence
for every finite copi-semiring `S`), following Kozen's (1994) matrix-automaton bisimulation
method combined with finite-state weighted determinization over finite `S`.

## Main results

* `evalKA_eq_of_stdLang_eq`: if `stdLang hidem e = stdLang hidem f`, then `evalKA h e = evalKA h f`
  in every Kleene `S`-algebra `X` (in any universe).
* `esik_kuich_completeness` (`thm:EK`): `KAValid S e f ↔ RationalSeriesValid hidem e f`.
* `esik_kuich_stdLang_completeness` (`coro:EK`):
  `KAValid S e f ↔ stdLang hidem e = stdLang hidem f`.
* `esik_kuich_completeness_of_copi`, `esik_kuich_stdLang_completeness_of_copi`: specializations to
  any finite `CopiSemiring S`.
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-! ### Helper Matrix Operations for Weighted Automata -/

section AutomatonMatrixHelpers

variable {S : Type*} [CopoSemiring S] [Fintype S]

private def embedM (K : Type*) [KleeneSAlgebra S K] {m n : Type*} (A : KMatrix m n S) :
    KMatrix m n K :=
  A.map (embedScalar K)

private lemma embedM_zero (K : Type*) [KleeneSAlgebra S K] {m n : Type*} :
    embedM (S := S) K (KMatrix.zero : KMatrix m n S) = KMatrix.zero := by
  ext i j; exact embedScalar_zero

private lemma embedM_one (K : Type*) [KleeneSAlgebra S K] {n : Type*} [DecidableEq n] :
    embedM (S := S) K (KMatrix.one : KMatrix n n S) = KMatrix.one := by
  ext i j
  simp only [embedM, KMatrix.entry_map, KMatrix.entry_one]
  split_ifs
  · exact embedScalar_one
  · exact embedScalar_zero

private lemma embedM_add (K : Type*) [KleeneSAlgebra S K] {m n : Type*}
    (A B : KMatrix m n S) :
    embedM K (KMatrix.add A B) = KMatrix.add (embedM K A) (embedM K B) := by
  ext i j; exact embedScalar_add _ _

private lemma embedM_mul (K : Type*) [KleeneSAlgebra S K] {m p n : Type*} [Fintype p]
    (A : KMatrix m p S) (B : KMatrix p n S) :
    embedM K (KMatrix.mul A B) = KMatrix.mul (embedM K A) (embedM K B) := by
  ext i j
  simp only [embedM, KMatrix.entry_map, KMatrix.entry_mul, embedScalar_sum]
  exact Finset.sum_congr rfl fun k _ ↦ embedScalar_mul _ _

private lemma embedM_kstar (K : Type*) [KleeneSAlgebra S K] (hidem : ∀ a : S, a + a = a)
    {n : Type*} [Fintype n] [DecidableEq n] (A : KMatrix n n S) :
    (embedM K A)∗ =
      embedM K (let _instS : KleeneAlgebra S := KMatrix.copoKleeneAlgebraOfIdem hidem; A∗) := by
  let _instS : KleeneAlgebra S := KMatrix.copoKleeneAlgebraOfIdem hidem
  exact KMatrix.kstar_map (embedScalar K) embedScalar_zero embedScalar_add embedScalar_mul
    embedScalar_copoStar A

private lemma mul_embedM_map_sact {K : Type*} [KleeneSAlgebra S K]
    {m p n : Type*} [Fintype p] (A : KMatrix m p S) (B : KMatrix p n S) (x : K) :
    KMatrix.mul (embedM K A) (B.map (fun s ↦ x ⊙ s)) =
      (KMatrix.mul A B).map (fun s ↦ x ⊙ s) := by
  ext i j
  simp only [embedM, KMatrix.entry_mul, KMatrix.entry_map, sact_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sact_eq_embedScalar_mul, ← KleeneSAlgebra.sact_mul, mul_comm (B.entry k j) (A.entry i k)]

private lemma map_sact_mul_embedM {K : Type*} [KleeneSAlgebra S K]
    {m p n : Type*} [Fintype p] (A : KMatrix m p S) (B : KMatrix p n S) (x : K) :
    KMatrix.mul (A.map (fun s ↦ x ⊙ s)) (embedM K B) =
      (KMatrix.mul A B).map (fun s ↦ x ⊙ s) := by
  ext i j
  simp only [embedM, KMatrix.entry_mul, KMatrix.entry_map, sact_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sact_eq_mul_embedScalar, ← KleeneSAlgebra.sact_mul]

private lemma mul_sum_rect {K : Type*} [Semiring K] {m p n ι : Type*} [Fintype p]
    (A : KMatrix m p K) (t : Finset ι) (f : ι → KMatrix p n K) :
    KMatrix.mul A ⟨fun i j ↦ ∑ a ∈ t, (f a).entry i j⟩ =
      ⟨fun i j ↦ ∑ a ∈ t, (KMatrix.mul A (f a)).entry i j⟩ := by
  ext i j
  simp only [KMatrix.entry_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma sum_mul_rect {K : Type*} [Semiring K] {m p n ι : Type*} [Fintype p]
    (t : Finset ι) (f : ι → KMatrix m p K) (B : KMatrix p n K) :
    KMatrix.mul ⟨fun i j ↦ ∑ a ∈ t, (f a).entry i j⟩ B =
      ⟨fun i j ↦ ∑ a ∈ t, (KMatrix.mul (f a) B).entry i j⟩ := by
  ext i j
  simp only [KMatrix.entry_mul, Finset.sum_mul]
  exact Finset.sum_comm

private def rowConcat {Q₁ Q₂ K : Type*} (u₁ : KMatrix Unit Q₁ K) (u₂ : KMatrix Unit Q₂ K) :
    KMatrix Unit (Q₁ ⊕ Q₂) K :=
  ⟨fun r c ↦ match c with | .inl q₁ => u₁.entry r q₁ | .inr q₂ => u₂.entry r q₂⟩

private def colConcat {Q₁ Q₂ K : Type*} (v₁ : KMatrix Q₁ Unit K) (v₂ : KMatrix Q₂ Unit K) :
    KMatrix (Q₁ ⊕ Q₂) Unit K :=
  ⟨fun r c ↦ match r with | .inl q₁ => v₁.entry q₁ c | .inr q₂ => v₂.entry q₂ c⟩

private lemma embedM_rowConcat (K : Type*) [KleeneSAlgebra S K] {Q₁ Q₂ : Type*}
    (u₁ : KMatrix Unit Q₁ S) (u₂ : KMatrix Unit Q₂ S) :
    embedM K (rowConcat u₁ u₂) = rowConcat (embedM K u₁) (embedM K u₂) := by
  ext r c; cases c <;> rfl

private lemma embedM_colConcat (K : Type*) [KleeneSAlgebra S K] {Q₁ Q₂ : Type*}
    (v₁ : KMatrix Q₁ Unit S) (v₂ : KMatrix Q₂ Unit S) :
    embedM K (colConcat v₁ v₂) = colConcat (embedM K v₁) (embedM K v₂) := by
  ext r c; cases r <;> rfl

private lemma mul_rowConcat_fromBlocks {Q₁ Q₂ R₁ R₂ K : Type*} [Semiring K]
    [Fintype Q₁] [Fintype Q₂]
    (u₁ : KMatrix Unit Q₁ K) (u₂ : KMatrix Unit Q₂ K)
    (A : KMatrix Q₁ R₁ K) (B : KMatrix Q₁ R₂ K)
    (C : KMatrix Q₂ R₁ K) (D : KMatrix Q₂ R₂ K) :
    KMatrix.mul (rowConcat u₁ u₂) (KMatrix.fromBlocks A B C D) =
      rowConcat (KMatrix.add (KMatrix.mul u₁ A) (KMatrix.mul u₂ C))
        (KMatrix.add (KMatrix.mul u₁ B) (KMatrix.mul u₂ D)) := by
  ext r c
  cases c <;> simp only [KMatrix.entry_mul, rowConcat, KMatrix.entry_fromBlocks_inl_inl,
    KMatrix.entry_fromBlocks_inl_inr, KMatrix.entry_fromBlocks_inr_inl,
    KMatrix.entry_fromBlocks_inr_inr, KMatrix.entry_add, Fintype.sum_sum_type]

private lemma mul_rowConcat_colConcat {Q₁ Q₂ K : Type*} [Semiring K]
    [Fintype Q₁] [Fintype Q₂]
    (u₁ : KMatrix Unit Q₁ K) (u₂ : KMatrix Unit Q₂ K)
    (v₁ : KMatrix Q₁ Unit K) (v₂ : KMatrix Q₂ Unit K) :
    KMatrix.mul (rowConcat u₁ u₂) (colConcat v₁ v₂) =
      KMatrix.add (KMatrix.mul u₁ v₁) (KMatrix.mul u₂ v₂) := by
  ext r c
  simp only [KMatrix.entry_mul, rowConcat, colConcat, KMatrix.entry_add, Fintype.sum_sum_type]

private lemma kstar_unit_entry {K : Type*} [KleeneAlgebra K] (M : KMatrix Unit Unit K) :
    (M∗).entry () () = (M.entry () ())∗ := by
  let S1 : KMatrix Unit Unit K := ⟨fun _ _ ↦ (M.entry () ())∗⟩
  have huniq : S1 = M∗ := by
    refine kstar_unique ?_ ?_ ?_
    · intro i j
      cases i; cases j
      simpa only [KMatrix.one_entry, ↓reduceIte] using one_le_kstar (a := M.entry () ())
    · intro i j
      cases i; cases j
      simpa only [KMatrix.mul_entry, Finset.univ_unique, Finset.sum_singleton] using
        mul_kstar_le_kstar (a := M.entry () ())
    · intro Z hZ1 hZmul i j
      cases i; cases j
      have h1 : (1 : K) ≤ Z.entry () () := by
        simpa only [KMatrix.one_entry, ↓reduceIte] using hZ1 () ()
      have hm : M.entry () () * Z.entry () () ≤ Z.entry () () := by
        simpa only [KMatrix.mul_entry, Finset.univ_unique, Finset.sum_singleton] using hZmul () ()
      exact kstar_le_of_mul_le_right h1 hm
  exact congrArg (fun N : KMatrix Unit Unit K ↦ N.entry () ()) huniq.symm

end AutomatonMatrixHelpers

/-! ### Weighted Automata With and Without `ε`-Transitions -/

section WeightedAutomataDefs

/-- A weighted automaton with `ε`-transitions over alphabet `α`, semiring `S`, and state space `Q`.
-/
private structure WAutEps (α S Q : Type*) where
  init : KMatrix Unit Q S
  eps : KMatrix Q Q S
  step : α → KMatrix Q Q S
  final : KMatrix Q Unit S

/-- An `ε`-free weighted automaton over alphabet `α`, semiring `S`, and state space `Q`. -/
private structure WAut (α S Q : Type*) where
  init : KMatrix Unit Q S
  step : α → KMatrix Q Q S
  final : KMatrix Q Unit S

/-- A deterministic weighted automaton (weighted Moore machine) over `(α, S)` with state space `P`.
-/
private structure DetWAut (α S P : Type*) where
  init : P
  step : P → α → P
  out : P → S

private def DetWAut.run {α S P : Type*} (D : DetWAut α S P) : P → List α → P
  | p, [] => p
  | p, a :: w => D.run (D.step p a) w

private lemma DetWAut.run_append {α S P : Type*} (D : DetWAut α S P) (p : P) (w₁ w₂ : List α) :
    D.run p (w₁ ++ w₂) = D.run (D.run p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil => rfl
  | cons a w₁ ih => exact ih (D.step p a)

private def WAutEps.transMat {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAutEps α S Q) (h : α → X) : KMatrix Q Q X :=
  embedM X A.eps + ∑ a : α, (A.step a).map (fun s ↦ h a ⊙ s)

private noncomputable def WAutEps.eval {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAutEps α S Q) (h : α → X) : X :=
  (KMatrix.mul (embedM X A.init) (KMatrix.mul (A.transMat h)∗ (embedM X A.final))).entry () ()

private def WAut.transMat {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAut α S Q) (h : α → X) : KMatrix Q Q X :=
  ∑ a : α, (A.step a).map (fun s ↦ h a ⊙ s)

private noncomputable def WAut.eval {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAut α S Q) (h : α → X) : X :=
  (KMatrix.mul (embedM X A.init) (KMatrix.mul (A.transMat h)∗ (embedM X A.final))).entry () ()

/-- Convert a deterministic weighted automaton into an `ε`-free weighted automaton. -/
private def DetWAut.toWAut {α S P : Type*} [CopoSemiring S] [DecidableEq P]
    (D : DetWAut α S P) : WAut α S P where
  init := ⟨fun _ p ↦ if p = D.init then 1 else 0⟩
  step a := ⟨fun p q ↦ if q = D.step p a then 1 else 0⟩
  final := ⟨fun p _ ↦ D.out p⟩

end WeightedAutomataDefs

/-! ### Step 1: Compiling `KAExp` to `WAutEps` -/

section CompileKAExp

private def kaState {α S : Type*} : KAExp α S → Type
  | .zero => Empty
  | .one => Unit
  | .char _ => Unit ⊕ Unit
  | .sact e _ => kaState e
  | .add e f => kaState e ⊕ kaState f
  | .mul e f => kaState e ⊕ kaState f
  | .star e => Unit ⊕ kaState e

@[instance_reducible]
private def kaStateFintype {α S : Type*} : (e : KAExp α S) → Fintype (kaState e)
  | .zero => inferInstanceAs (Fintype Empty)
  | .one => inferInstanceAs (Fintype Unit)
  | .char _ => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | .sact e _ => kaStateFintype e
  | .add e f =>
    let _ := kaStateFintype e
    let _ := kaStateFintype f
    inferInstanceAs (Fintype (kaState e ⊕ kaState f))
  | .mul e f =>
    let _ := kaStateFintype e
    let _ := kaStateFintype f
    inferInstanceAs (Fintype (kaState e ⊕ kaState f))
  | .star e =>
    let _ := kaStateFintype e
    inferInstanceAs (Fintype (Unit ⊕ kaState e))

@[instance_reducible]
private def kaStateDecidableEq {α S : Type*} : (e : KAExp α S) → DecidableEq (kaState e)
  | .zero => inferInstanceAs (DecidableEq Empty)
  | .one => inferInstanceAs (DecidableEq Unit)
  | .char _ => inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  | .sact e _ => kaStateDecidableEq e
  | .add e f =>
    let _ := kaStateDecidableEq e
    let _ := kaStateDecidableEq f
    inferInstanceAs (DecidableEq (kaState e ⊕ kaState f))
  | .mul e f =>
    let _ := kaStateDecidableEq e
    let _ := kaStateDecidableEq f
    inferInstanceAs (DecidableEq (kaState e ⊕ kaState f))
  | .star e =>
    let _ := kaStateDecidableEq e
    inferInstanceAs (DecidableEq (Unit ⊕ kaState e))

private def WAutEps.zero {α S : Type*} [CopoSemiring S] : WAutEps α S Empty where
  init := KMatrix.zero
  eps := KMatrix.zero
  step _ := KMatrix.zero
  final := KMatrix.zero

private def WAutEps.one {α S : Type*} [CopoSemiring S] : WAutEps α S Unit where
  init := KMatrix.one
  eps := KMatrix.zero
  step _ := KMatrix.zero
  final := KMatrix.one

private def WAutEps.char {α S : Type*} [DecidableEq α] [CopoSemiring S] (a : α) :
    WAutEps α S (Unit ⊕ Unit) where
  init := rowConcat KMatrix.one KMatrix.zero
  eps := KMatrix.zero
  step b :=
    if b = a then KMatrix.fromBlocks KMatrix.zero KMatrix.one KMatrix.zero KMatrix.zero
    else KMatrix.zero
  final := colConcat KMatrix.zero KMatrix.one

private def WAutEps.scale {α S Q : Type*} [CopoSemiring S]
    (A : WAutEps α S Q) (s : S) : WAutEps α S Q where
  init := A.init
  eps := A.eps
  step := A.step
  final := A.final.map (fun r ↦ r * s)

private def WAutEps.sum {α S Q₁ Q₂ : Type*} [CopoSemiring S]
    (A : WAutEps α S Q₁) (B : WAutEps α S Q₂) : WAutEps α S (Q₁ ⊕ Q₂) where
  init := rowConcat A.init B.init
  eps := KMatrix.fromBlocks A.eps KMatrix.zero KMatrix.zero B.eps
  step a := KMatrix.fromBlocks (A.step a) KMatrix.zero KMatrix.zero (B.step a)
  final := colConcat A.final B.final

private def WAutEps.seq {α S Q₁ Q₂ : Type*} [CopoSemiring S]
    (A : WAutEps α S Q₁) (B : WAutEps α S Q₂) : WAutEps α S (Q₁ ⊕ Q₂) where
  init := rowConcat A.init KMatrix.zero
  eps := KMatrix.fromBlocks A.eps (KMatrix.mul A.final B.init) KMatrix.zero B.eps
  step a := KMatrix.fromBlocks (A.step a) KMatrix.zero KMatrix.zero (B.step a)
  final := colConcat KMatrix.zero B.final

private def WAutEps.kleeneStar {α S Q : Type*} [CopoSemiring S]
    (A : WAutEps α S Q) : WAutEps α S (Unit ⊕ Q) where
  init := rowConcat KMatrix.one KMatrix.zero
  eps := KMatrix.fromBlocks KMatrix.zero A.init A.final A.eps
  step a := KMatrix.fromBlocks KMatrix.zero KMatrix.zero KMatrix.zero (A.step a)
  final := colConcat KMatrix.one KMatrix.zero

private lemma sum_fromBlocks_zero_zero {α Q₁ Q₂ K : Type*} [Fintype α] [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] [IdemSemiring K]
    (f₁ : α → KMatrix Q₁ Q₁ K) (f₂ : α → KMatrix Q₂ Q₂ K) :
    (∑ a : α, KMatrix.fromBlocks (f₁ a) KMatrix.zero KMatrix.zero (f₂ a)) =
      KMatrix.fromBlocks (∑ a : α, f₁ a) KMatrix.zero KMatrix.zero (∑ a : α, f₂ a) := by
  ext i j
  rw [KMatrix.sum_entry]
  cases i <;> cases j
  · simp only [KMatrix.entry_fromBlocks_inl_inl, KMatrix.sum_entry]
  · simp only [KMatrix.entry_fromBlocks_inl_inr, KMatrix.entry_zero, Finset.sum_const_zero]
  · simp only [KMatrix.entry_fromBlocks_inr_inl, KMatrix.entry_zero, Finset.sum_const_zero]
  · simp only [KMatrix.entry_fromBlocks_inr_inr, KMatrix.sum_entry]

private lemma WAutEps.zero_eval {α S X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] (h : α → X) : (WAutEps.zero (α := α) (S := S)).eval h = 0 := by
  simp only [WAutEps.eval, KMatrix.entry_mul]
  exact Finset.sum_empty

private lemma WAutEps.one_eval {α S X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] (h : α → X) : (WAutEps.one (α := α) (S := S)).eval h = 1 := by
  have hM : (WAutEps.one (α := α) (S := S)).transMat h = 0 := by
    ext i j
    simp only [WAutEps.transMat, WAutEps.one, KMatrix.add_entry, KMatrix.sum_entry, embedM,
      KMatrix.entry_map, KMatrix.entry_zero, embedScalar_zero, KleeneSAlgebra.sact_zero_right,
      Finset.sum_const_zero, add_zero, KMatrix.zero_entry]
  rw [WAutEps.eval, hM, kstar_zero]
  simp only [WAutEps.one, KMatrix.entry_mul, KMatrix.one_entry, embedM, KMatrix.entry_map,
    KMatrix.entry_one, Finset.univ_unique, Finset.sum_singleton, ↓reduceIte, embedScalar_one,
    mul_one]

private lemma WAutEps.char_eval {α S X : Type*} [Fintype α] [DecidableEq α]
    [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X] (h : α → X) (a : α) :
    (WAutEps.char (S := S) a).eval h = h a := by
  let B : KMatrix Unit Unit X := ⟨fun _ _ ↦ h a⟩
  have hM : (WAutEps.char (S := S) a).transMat h =
      KMatrix.fromBlocks KMatrix.zero B KMatrix.zero KMatrix.zero := by
    ext i j
    rw [WAutEps.transMat, KMatrix.add_entry, KMatrix.sum_entry]
    have heps : (embedM X (WAutEps.char (S := S) a).eps).entry i j = 0 := embedScalar_zero
    rw [heps, zero_add, Finset.sum_eq_single a]
    · simp only [WAutEps.char, ↓reduceIte, KMatrix.entry_map]
      cases i <;> cases j
      · simp only [KMatrix.entry_fromBlocks_inl_inl, KMatrix.entry_zero,
          KleeneSAlgebra.sact_zero_right]
      · simp only [KMatrix.entry_fromBlocks_inl_inr, KMatrix.entry_one, ↓reduceIte,
          KleeneSAlgebra.sact_one, B]
      · simp only [KMatrix.entry_fromBlocks_inr_inl, KMatrix.entry_zero,
          KleeneSAlgebra.sact_zero_right]
      · simp only [KMatrix.entry_fromBlocks_inr_inr, KMatrix.entry_zero,
          KleeneSAlgebra.sact_zero_right]
    · intro b _ hne
      simp only [WAutEps.char, hne, ↓reduceIte, KMatrix.entry_map, KMatrix.entry_zero,
        KleeneSAlgebra.sact_zero_right]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [WAutEps.eval, hM, KMatrix.kstar_fromBlocks_upper]
  have hz : (KMatrix.zero : KMatrix Unit Unit X)∗ = KMatrix.one := kstar_zero
  rw [hz, KMatrix.one_mul_rect, KMatrix.mul_one_rect]
  simp only [WAutEps.char, embedM_rowConcat, embedM_colConcat, embedM_one, embedM_zero,
    ← KMatrix.mul_assoc_rect, mul_rowConcat_fromBlocks, mul_rowConcat_colConcat,
    KMatrix.one_mul_rect, KMatrix.mul_zero_rect, KMatrix.mul_one_rect]
  simp only [KMatrix.entry_add, KMatrix.entry_zero, add_zero, zero_add, B]

private lemma mul_sact_rect {S X m p n : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype p] (P : KMatrix m p X) (R : KMatrix p n X) (s : S) :
    KMatrix.mul P (R.sact s) = (KMatrix.mul P R).sact s := by
  ext i j
  simp only [KMatrix.entry_mul, KMatrix.entry_sact, sum_sact]
  exact Finset.sum_congr rfl fun k _ ↦ (KleeneSAlgebra.mul_sact_eq_mul_right _ _ s).symm

private lemma WAutEps.scale_eval {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAutEps α S Q) (s : S) (h : α → X) :
    (A.scale s).eval h = A.eval h ⊙ s := by
  have hfin : embedM X (A.final.map (fun r ↦ r * s)) = (embedM X A.final).sact s := by
    ext i j
    simp only [embedM, KMatrix.entry_map, KMatrix.entry_sact, embedScalar_mul,
      sact_eq_mul_embedScalar]
  rw [WAutEps.eval, WAutEps.scale]
  dsimp only
  have htrans : (A.scale s).transMat h = A.transMat h := rfl
  change (KMatrix.mul (embedM X A.init)
    (KMatrix.mul ((A.scale s).transMat h)∗
      (embedM X (A.final.map (fun r ↦ r * s))))).entry () () = _
  rw [htrans, hfin, mul_sact_rect, mul_sact_rect]
  rfl

private lemma WAutEps.sum_eval {α S Q₁ Q₂ X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WAutEps α S Q₁) (B : WAutEps α S Q₂) (h : α → X) :
    (A.sum B).eval h = A.eval h + B.eval h := by
  have hM : (A.sum B).transMat h =
      KMatrix.fromBlocks (A.transMat h) KMatrix.zero KMatrix.zero (B.transMat h) := by
    rw [WAutEps.transMat]
    have hmap : ∀ a : α, ((A.sum B).step a).map (fun s ↦ h a ⊙ s) =
        KMatrix.fromBlocks ((A.step a).map (fun s ↦ h a ⊙ s)) KMatrix.zero
          KMatrix.zero ((B.step a).map (fun s ↦ h a ⊙ s)) := by
      intro a
      simp only [WAutEps.sum, KMatrix.map_fromBlocks,
        KMatrix.map_zero (KleeneSAlgebra.sact_zero_right _)]
    have hsum : ∑ a : α, ((A.sum B).step a).map (fun s ↦ h a ⊙ s) =
        KMatrix.fromBlocks (∑ a : α, (A.step a).map (fun s ↦ h a ⊙ s)) KMatrix.zero
          KMatrix.zero (∑ a : α, (B.step a).map (fun s ↦ h a ⊙ s)) := by
      rw [Finset.sum_congr rfl fun a _ ↦ hmap a, sum_fromBlocks_zero_zero]
    have heps : embedM X (A.sum B).eps =
        KMatrix.fromBlocks (embedM X A.eps) KMatrix.zero KMatrix.zero (embedM X B.eps) := by
      simp only [WAutEps.sum, embedM, KMatrix.map_fromBlocks, KMatrix.map_zero embedScalar_zero]
    rw [heps, hsum]
    change KMatrix.add _ _ = _
    rw [KMatrix.fromBlocks_add]
    congr 1
    · ext i j; exact add_zero _
    · ext i j; exact add_zero _
  rw [WAutEps.eval, hM, KMatrix.kstar_fromBlocks_diag]
  simp only [WAutEps.sum, embedM_rowConcat, embedM_colConcat, ← KMatrix.mul_assoc_rect,
    mul_rowConcat_fromBlocks, mul_rowConcat_colConcat, KMatrix.mul_zero_rect]
  have hz₁ : ∀ M : KMatrix Unit Q₁ X, KMatrix.add M KMatrix.zero = M :=
    fun M ↦ by ext i j; exact add_zero _
  have hz₂ : ∀ N : KMatrix Unit Q₂ X, KMatrix.add KMatrix.zero N = N :=
    fun N ↦ by ext i j; exact zero_add _
  rw [hz₁, hz₂, KMatrix.mul_assoc_rect, KMatrix.mul_assoc_rect]
  rfl

private lemma WAutEps.seq_eval {α S Q₁ Q₂ X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WAutEps α S Q₁) (B : WAutEps α S Q₂) (h : α → X) :
    (A.seq B).eval h = A.eval h * B.eval h := by
  have hM : (A.seq B).transMat h =
      KMatrix.fromBlocks (A.transMat h)
        (KMatrix.mul (embedM X A.final) (embedM X B.init))
        KMatrix.zero (B.transMat h) := by
    rw [WAutEps.transMat]
    have hmap : ∀ a : α, ((A.seq B).step a).map (fun s ↦ h a ⊙ s) =
        KMatrix.fromBlocks ((A.step a).map (fun s ↦ h a ⊙ s)) KMatrix.zero
          KMatrix.zero ((B.step a).map (fun s ↦ h a ⊙ s)) := by
      intro a
      simp only [WAutEps.seq, KMatrix.map_fromBlocks,
        KMatrix.map_zero (KleeneSAlgebra.sact_zero_right _)]
    have hsum : ∑ a : α, ((A.seq B).step a).map (fun s ↦ h a ⊙ s) =
        KMatrix.fromBlocks (∑ a : α, (A.step a).map (fun s ↦ h a ⊙ s)) KMatrix.zero
          KMatrix.zero (∑ a : α, (B.step a).map (fun s ↦ h a ⊙ s)) := by
      rw [Finset.sum_congr rfl fun a _ ↦ hmap a, sum_fromBlocks_zero_zero]
    have heps : embedM X (A.seq B).eps =
        KMatrix.fromBlocks (embedM X A.eps)
          (KMatrix.mul (embedM X A.final) (embedM X B.init))
          KMatrix.zero (embedM X B.eps) := by
      rw [← embedM_mul]
      simp only [WAutEps.seq, embedM, KMatrix.map_fromBlocks, KMatrix.map_zero embedScalar_zero]
    rw [heps, hsum]
    change KMatrix.add _ _ = _
    rw [KMatrix.fromBlocks_add]
    congr 1
    · ext i j; exact add_zero _
    · ext i j; exact add_zero _
  rw [WAutEps.eval, hM, KMatrix.kstar_fromBlocks_upper]
  simp only [WAutEps.seq, embedM_rowConcat, embedM_colConcat, embedM_zero,
    ← KMatrix.mul_assoc_rect, mul_rowConcat_fromBlocks, mul_rowConcat_colConcat,
    KMatrix.zero_mul_rect, KMatrix.mul_zero_rect]
  have hz₂ : ∀ N : KMatrix Unit Q₂ X, KMatrix.add N KMatrix.zero = N :=
    fun N ↦ by ext i j; exact add_zero _
  have hz₃ : ∀ N : KMatrix Unit Unit X, KMatrix.add KMatrix.zero N = N :=
    fun N ↦ by ext i j; exact zero_add _
  rw [hz₂, hz₃]
  have hprod :
      KMatrix.mul
        (KMatrix.mul
          (KMatrix.mul
            (KMatrix.mul (KMatrix.mul (embedM X A.init) (A.transMat h)∗) (embedM X A.final))
            (embedM X B.init))
          (B.transMat h)∗)
        (embedM X B.final) =
      KMatrix.mul
        (KMatrix.mul (embedM X A.init) (KMatrix.mul (A.transMat h)∗ (embedM X A.final)))
        (KMatrix.mul (embedM X B.init) (KMatrix.mul (B.transMat h)∗ (embedM X B.final))) := by
    simp only [KMatrix.mul_assoc_rect]
  rw [hprod]
  simp only [KMatrix.entry_mul, Finset.univ_unique, Finset.sum_singleton]
  rfl

private lemma WAutEps.kleeneStar_eval {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAutEps α S Q) (h : α → X) :
    A.kleeneStar.eval h = (A.eval h)∗ := by
  have hM : A.kleeneStar.transMat h =
      KMatrix.fromBlocks KMatrix.zero (embedM X A.init) (embedM X A.final) (A.transMat h) := by
    rw [WAutEps.transMat]
    have hmap : ∀ a : α, (A.kleeneStar.step a).map (fun s ↦ h a ⊙ s) =
        KMatrix.fromBlocks KMatrix.zero KMatrix.zero KMatrix.zero
          ((A.step a).map (fun s ↦ h a ⊙ s)) := by
      intro a
      simp only [WAutEps.kleeneStar, KMatrix.map_fromBlocks,
        KMatrix.map_zero (KleeneSAlgebra.sact_zero_right _)]
    have hsum : ∑ a : α, (A.kleeneStar.step a).map (fun s ↦ h a ⊙ s) =
        KMatrix.fromBlocks KMatrix.zero KMatrix.zero KMatrix.zero
          (∑ a : α, (A.step a).map (fun s ↦ h a ⊙ s)) := by
      rw [Finset.sum_congr rfl fun a _ ↦ hmap a, sum_fromBlocks_zero_zero]
      congr 1
      ext i j; simp only [KMatrix.sum_entry, KMatrix.entry_zero, Finset.sum_const_zero]
    have heps : embedM X A.kleeneStar.eps =
        KMatrix.fromBlocks KMatrix.zero (embedM X A.init) (embedM X A.final) (embedM X A.eps) := by
      simp only [WAutEps.kleeneStar, embedM, KMatrix.map_fromBlocks,
        KMatrix.map_zero embedScalar_zero]
    rw [heps, hsum]
    change KMatrix.add _ _ = _
    rw [KMatrix.fromBlocks_add]
    congr 1
    · ext i j; exact add_zero _
    · ext i j; exact add_zero _
    · ext i j; exact add_zero _
  rw [WAutEps.eval, hM, KMatrix.kstar_fromBlocks_eq]
  dsimp only
  have hz : ∀ M : KMatrix Unit Unit X, KMatrix.zero + M = M :=
    fun M ↦ by ext i j; exact zero_add _
  rw [hz]
  simp only [WAutEps.kleeneStar, embedM_rowConcat, embedM_colConcat, embedM_one, embedM_zero,
    ← KMatrix.mul_assoc_rect, mul_rowConcat_fromBlocks, mul_rowConcat_colConcat,
    KMatrix.one_mul_rect, KMatrix.zero_mul_rect, KMatrix.mul_zero_rect, KMatrix.mul_one_rect]
  have hz₁ : ∀ M : KMatrix Unit Unit X, KMatrix.add M KMatrix.zero = M :=
    fun M ↦ by ext i j; exact add_zero _
  rw [hz₁, hz₁, kstar_unit_entry, KMatrix.mul_assoc_rect]
  rfl

private def kaToWAutEps {α S : Type*} [DecidableEq α] [CopoSemiring S] :
    (e : KAExp α S) → WAutEps α S (kaState e)
  | .zero => WAutEps.zero
  | .one => WAutEps.one
  | .char a => WAutEps.char a
  | .sact e s => (kaToWAutEps e).scale s
  | .add e f => (kaToWAutEps e).sum (kaToWAutEps f)
  | .mul e f => (kaToWAutEps e).seq (kaToWAutEps f)
  | .star e => (kaToWAutEps e).kleeneStar

private lemma kaToWAutEps_eval {α S X : Type*} [Fintype α] [DecidableEq α]
    [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (e : KAExp α S) :
    let _ := kaStateFintype e
    let _ := kaStateDecidableEq e
    (kaToWAutEps e).eval h = evalKA h e := by
  induction e with
  | zero =>
    rw [evalKA_zero]
    exact WAutEps.zero_eval (S := S) h
  | one =>
    rw [evalKA_one]
    exact WAutEps.one_eval (S := S) h
  | char a =>
    rw [evalKA_char]
    exact WAutEps.char_eval (S := S) h a
  | sact e s ih =>
    let _ := kaStateFintype e
    let _ := kaStateDecidableEq e
    rw [evalKA_sact]
    exact (WAutEps.scale_eval (kaToWAutEps e) s h).trans (congrArg (· ⊙ s) ih)
  | add e f ihe ihf =>
    let _ := kaStateFintype e
    let _ := kaStateDecidableEq e
    let _ := kaStateFintype f
    let _ := kaStateDecidableEq f
    rw [evalKA_add]
    exact (WAutEps.sum_eval (kaToWAutEps e) (kaToWAutEps f) h).trans (congrArg₂ (· + ·) ihe ihf)
  | mul e f ihe ihf =>
    let _ := kaStateFintype e
    let _ := kaStateDecidableEq e
    let _ := kaStateFintype f
    let _ := kaStateDecidableEq f
    rw [evalKA_mul]
    exact (WAutEps.seq_eval (kaToWAutEps e) (kaToWAutEps f) h).trans (congrArg₂ (· * ·) ihe ihf)
  | star e ih =>
    let _ := kaStateFintype e
    let _ := kaStateDecidableEq e
    rw [evalKA_star]
    exact (WAutEps.kleeneStar_eval (kaToWAutEps e) h).trans (congrArg KStar.kstar ih)

end CompileKAExp

/-! ### Step 2: `ε`-Elimination and Kozen Bisimulation Transfer -/

section ElimEpsAndBisimulation

private noncomputable def WAutEps.elimEps {α S Q : Type*} [CopoSemiring S] [Fintype S]
    [Fintype Q] [DecidableEq Q] (hidem : ∀ a : S, a + a = a) (A : WAutEps α S Q) : WAut α S Q :=
  let _instS : KleeneAlgebra S := KMatrix.copoKleeneAlgebraOfIdem hidem
  let Es : KMatrix Q Q S := A.eps∗
  { init := KMatrix.mul A.init Es
    step := fun a ↦ KMatrix.mul (A.step a) Es
    final := A.final }

private lemma WAutEps.elimEps_eval {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (hidem : ∀ a : S, a + a = a) (A : WAutEps α S Q) (h : α → X) :
    (A.elimEps hidem).eval h = A.eval h := by
  let _instS : KleeneAlgebra S := KMatrix.copoKleeneAlgebraOfIdem hidem
  let Es : KMatrix Q Q S := A.eps∗
  let B : KMatrix Q Q X := ∑ a : α, (A.step a).map (fun s ↦ h a ⊙ s)
  have hEs : (embedM X A.eps)∗ = embedM X Es := embedM_kstar X hidem A.eps
  have hBmul : B * embedM X Es = (A.elimEps hidem).transMat h := by
    ext i j
    change (KMatrix.mul B (embedM X Es)).entry i j = ((A.elimEps hidem).transMat h).entry i j
    have hBentry : B = ⟨fun r c ↦ ∑ a : α, ((A.step a).map (fun s ↦ h a ⊙ s)).entry r c⟩ := by
      ext r c; exact KMatrix.sum_entry Finset.univ _ r c
    rw [hBentry, sum_mul_rect]
    dsimp only
    rw [WAut.transMat, KMatrix.sum_entry]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sact_mul_embedM]
    rfl
  have hdenest : (A.transMat h)∗ =
      KMatrix.mul (embedM X Es) (((A.elimEps hidem).transMat h)∗) := by
    rw [WAutEps.transMat]
    change (embedM X A.eps + B)∗ = _
    rw [kstar_add, hEs, hBmul]
    rfl
  rw [WAutEps.eval, WAut.eval, hdenest]
  have hinit : embedM X (A.elimEps hidem).init =
      KMatrix.mul (embedM X A.init) (embedM X Es) := embedM_mul X A.init Es
  rw [hinit, KMatrix.mul_assoc_rect, KMatrix.mul_assoc_rect]
  rfl

/-- Kozen's bisimulation lemma: any `S`-matrix simulation between two `ε`-free weighted automata
yields identical evaluations in every Kleene `S`-algebra `X`. -/
private lemma WAut.eval_eq_of_bisim {α S Q₁ Q₂ X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A₁ : WAut α S Q₁) (A₂ : WAut α S Q₂) (T : KMatrix Q₁ Q₂ S)
    (hinit : KMatrix.mul A₁.init T = A₂.init)
    (hstep : ∀ a : α, KMatrix.mul (A₁.step a) T = KMatrix.mul T (A₂.step a))
    (hfinal : KMatrix.mul T A₂.final = A₁.final)
    (h : α → X) :
    A₁.eval h = A₂.eval h := by
  have hcomm : KMatrix.mul (A₁.transMat h) (embedM X T) =
      KMatrix.mul (embedM X T) (A₂.transMat h) := by
    have h1 : A₁.transMat h =
        ⟨fun r c ↦ ∑ a : α, ((A₁.step a).map (fun s ↦ h a ⊙ s)).entry r c⟩ := by
      ext r c; exact KMatrix.sum_entry Finset.univ _ r c
    have h2 : A₂.transMat h =
        ⟨fun r c ↦ ∑ a : α, ((A₂.step a).map (fun s ↦ h a ⊙ s)).entry r c⟩ := by
      ext r c; exact KMatrix.sum_entry Finset.univ _ r c
    rw [h1, h2, sum_mul_rect, mul_sum_rect]
    ext i j
    dsimp only
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sact_mul_embedM, mul_embedM_map_sact, hstep a]
  have hstar := KMatrix.kstar_mul_eq_mul_kstar_of_mul_eq
    (A₁.transMat h) (A₂.transMat h) (embedM X T) hcomm
  rw [WAut.eval, WAut.eval]
  have hcalc :
      KMatrix.mul (embedM X A₁.init) (KMatrix.mul (A₁.transMat h)∗ (embedM X A₁.final)) =
      KMatrix.mul (embedM X A₂.init) (KMatrix.mul (A₂.transMat h)∗ (embedM X A₂.final)) := by
    rw [← hfinal, embedM_mul, ← KMatrix.mul_assoc_rect (A₁.transMat h)∗, hstar,
      KMatrix.mul_assoc_rect (embedM X T), ← KMatrix.mul_assoc_rect (embedM X A₁.init),
      ← embedM_mul, hinit]
  exact congrArg (fun N : KMatrix Unit Unit X ↦ N.entry () ()) hcalc

end ElimEpsAndBisimulation

/-! ### Step 3: Finite-State Determinization, Homomorphisms, and FPS Behavior -/

section DeterminizationAndMinimization

/-- Determinization of an `ε`-free weighted automaton `A : WAut α S Q` with state space `Q → S`.
-/
private def WAut.determinize {α S Q : Type*} [CopoSemiring S] [Fintype Q]
    (A : WAut α S Q) : DetWAut α S (Q → S) where
  init := fun j ↦ A.init.entry () j
  step v a := fun j ↦ ∑ i : Q, v i * (A.step a).entry i j
  out v := ∑ i : Q, v i * A.final.entry i ()

private lemma WAut.determinize_eval {α S Q X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [DecidableEq S] [KleeneSAlgebra S X] [Fintype Q] [DecidableEq Q]
    (A : WAut α S Q) (h : α → X) :
    (A.determinize.toWAut).eval h = A.eval h := by
  let T : KMatrix (Q → S) Q S := ⟨fun v j ↦ v j⟩
  refine WAut.eval_eq_of_bisim A.determinize.toWAut A T ?_ ?_ ?_ h
  · ext u j
    cases u
    simp only [KMatrix.entry_mul, DetWAut.toWAut, WAut.determinize, T]
    rw [Finset.sum_eq_single (fun j' ↦ A.init.entry () j')]
    · simp only [↓reduceIte, one_mul]
    · intro v _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro a
    ext v j
    simp only [KMatrix.entry_mul, DetWAut.toWAut, WAut.determinize, T]
    rw [Finset.sum_eq_single (fun j' ↦ ∑ i : Q, v i * (A.step a).entry i j')]
    · simp only [↓reduceIte, one_mul]
    · intro v' _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext v u
    cases u
    simp only [KMatrix.entry_mul, DetWAut.toWAut, WAut.determinize, T]

/-- Any homomorphism of finite deterministic weighted automata preserves evaluation in every
Kleene `S`-algebra `X`. -/
private lemma DetWAut.eval_eq_of_hom {α S P₁ P₂ X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    (D₁ : DetWAut α S P₁) (D₂ : DetWAut α S P₂) (φ : P₁ → P₂)
    (hinit : φ D₁.init = D₂.init)
    (hstep : ∀ p a, φ (D₁.step p a) = D₂.step (φ p) a)
    (hout : ∀ p, D₁.out p = D₂.out (φ p))
    (h : α → X) :
    D₁.toWAut.eval h = D₂.toWAut.eval h := by
  let T : KMatrix P₁ P₂ S := ⟨fun p₁ p₂ ↦ if p₂ = φ p₁ then 1 else 0⟩
  refine WAut.eval_eq_of_bisim D₁.toWAut D₂.toWAut T ?_ ?_ ?_ h
  · ext u p₂
    cases u
    simp only [KMatrix.entry_mul, DetWAut.toWAut, T]
    rw [Finset.sum_eq_single D₁.init]
    · simp only [↓reduceIte, one_mul, hinit]
    · intro p₁ _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro a
    ext p₁ p₂
    simp only [KMatrix.entry_mul, DetWAut.toWAut, T]
    rw [Finset.sum_eq_single (D₁.step p₁ a), Finset.sum_eq_single (φ p₁)]
    · simp only [↓reduceIte, one_mul, hstep]
    · intro q₂ _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro q₁ _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext p₁ u
    cases u
    simp only [KMatrix.entry_mul, DetWAut.toWAut, T]
    rw [Finset.sum_eq_single (φ p₁)]
    · simp only [↓reduceIte, one_mul, hout]
    · intro p₂ _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Reachable state subtype of a deterministic weighted automaton. -/
private abbrev ReachState {α S P : Type*} (D : DetWAut α S P) :=
  { p : P // ∃ w : List α, D.run D.init w = p }

private def DetWAut.restrictReach {α S P : Type*} (D : DetWAut α S P) :
    DetWAut α S (ReachState D) where
  init := ⟨D.init, ⟨[], rfl⟩⟩
  step r a := ⟨D.step r.1 a, by
    obtain ⟨w, hw⟩ := r.2
    exact ⟨w ++ [a], by rw [D.run_append, hw]; rfl⟩⟩
  out r := D.out r.1

private lemma DetWAut.restrictReach_eval {α S P X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype P] [DecidableEq P]
    (D : DetWAut α S P) (h : α → X) :
    let _ : Fintype (ReachState D) := by classical exact Fintype.ofFinite _
    let _ : DecidableEq (ReachState D) := by classical exact inferInstance
    D.restrictReach.toWAut.eval h = D.toWAut.eval h := by
  let _ : Fintype (ReachState D) := by classical exact Fintype.ofFinite _
  let _ : DecidableEq (ReachState D) := by classical exact inferInstance
  exact DetWAut.eval_eq_of_hom D.restrictReach D Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) h

/-- Behavioral (Nerode) equivalence on states of a deterministic weighted automaton. -/
private def nerodeSetoid {α S P : Type*} (D : DetWAut α S P) : Setoid P where
  r p₁ p₂ := ∀ u : List α, D.out (D.run p₁ u) = D.out (D.run p₂ u)
  iseqv := ⟨fun _ _ ↦ rfl, fun h u ↦ (h u).symm, fun h₁ h₂ u ↦ (h₁ u).trans (h₂ u)⟩

private def DetWAut.quotMin {α S P : Type*} (D : DetWAut α S P) :
    DetWAut α S (Quotient (nerodeSetoid D)) where
  init := Quotient.mk (nerodeSetoid D) D.init
  step q a := Quotient.liftOn q (fun p ↦ Quotient.mk (nerodeSetoid D) (D.step p a)) fun p₁ p₂ h ↦ by
    apply Quotient.sound
    intro u
    exact h (a :: u)
  out q := Quotient.liftOn q D.out fun p₁ p₂ h ↦ h []

private lemma DetWAut.quotMin_eval {α S P X : Type*} [Fintype α] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] [Fintype P] [DecidableEq P]
    (D : DetWAut α S P) (h : α → X) :
    let _ : Fintype (Quotient (nerodeSetoid D)) := by classical exact Fintype.ofFinite _
    let _ : DecidableEq (Quotient (nerodeSetoid D)) := by classical exact inferInstance
    D.quotMin.toWAut.eval h = D.toWAut.eval h := by
  let _ : Fintype (Quotient (nerodeSetoid D)) := by classical exact Fintype.ofFinite _
  let _ : DecidableEq (Quotient (nerodeSetoid D)) := by classical exact inferInstance
  exact (DetWAut.eval_eq_of_hom D D.quotMin (Quotient.mk (nerodeSetoid D)) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) h).symm

/-- If two deterministic weighted automata agree on all words, their evaluations agree in every
Kleene `S`-algebra `X`. -/
private lemma DetWAut.eval_eq_of_behavior_eq {α S P₁ P₂ X : Type*} [Fintype α]
    [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    (D₁ : DetWAut α S P₁) (D₂ : DetWAut α S P₂)
    (hbeh : ∀ w : List α, D₁.out (D₁.run D₁.init w) = D₂.out (D₂.run D₂.init w))
    (h : α → X) :
    D₁.toWAut.eval h = D₂.toWAut.eval h := by
  classical
  let _ : Fintype (ReachState D₁) := Fintype.ofFinite _
  let _ : DecidableEq (ReachState D₁) := inferInstance
  let _ : Fintype (Quotient (nerodeSetoid D₂)) := Fintype.ofFinite _
  let _ : DecidableEq (Quotient (nerodeSetoid D₂)) := inferInstance
  let φ : ReachState D₁ → Quotient (nerodeSetoid D₂) := fun r ↦
    Quotient.mk (nerodeSetoid D₂) (D₂.run D₂.init (Classical.choose r.2))
  have hhom : D₁.restrictReach.toWAut.eval h = D₂.quotMin.toWAut.eval h := by
    refine DetWAut.eval_eq_of_hom D₁.restrictReach D₂.quotMin φ ?_ ?_ ?_ h
    · apply Quotient.sound
      intro u
      have hw : D₁.run D₁.init (Classical.choose D₁.restrictReach.init.2) = D₁.init :=
        Classical.choose_spec D₁.restrictReach.init.2
      rw [← D₂.run_append, ← hbeh, D₁.run_append, hw]
      exact hbeh u
    · intro r a
      apply Quotient.sound
      intro u
      have hw₁ : D₁.run D₁.init (Classical.choose (D₁.restrictReach.step r a).2) = D₁.step r.1 a :=
        Classical.choose_spec (D₁.restrictReach.step r a).2
      have hw₂ : D₁.run D₁.init (Classical.choose r.2) = r.1 :=
        Classical.choose_spec r.2
      calc D₂.out (D₂.run (D₂.run D₂.init (Classical.choose (D₁.restrictReach.step r a).2)) u)
          = D₂.out (D₂.run D₂.init (Classical.choose (D₁.restrictReach.step r a).2 ++ u)) := by
            rw [D₂.run_append]
        _ = D₁.out (D₁.run D₁.init (Classical.choose (D₁.restrictReach.step r a).2 ++ u)) :=
            (hbeh _).symm
        _ = D₁.out (D₁.run (D₁.step r.1 a) u) := by rw [D₁.run_append, hw₁]
        _ = D₁.out (D₁.run (D₁.run D₁.init (Classical.choose r.2)) (a :: u)) := by
            rw [hw₂]; rfl
        _ = D₁.out (D₁.run D₁.init (Classical.choose r.2 ++ (a :: u))) := by rw [← D₁.run_append]
        _ = D₂.out (D₂.run D₂.init (Classical.choose r.2 ++ (a :: u))) := hbeh _
        _ = D₂.out (D₂.run (D₂.step (D₂.run D₂.init (Classical.choose r.2)) a) u) := by
            rw [D₂.run_append]; rfl
    · intro r
      have hw : D₁.run D₁.init (Classical.choose r.2) = r.1 := Classical.choose_spec r.2
      change D₁.out r.1 = D₂.out (D₂.run D₂.init (Classical.choose r.2))
      exact (congrArg D₁.out hw.symm).trans (hbeh _)
  have h1 := D₁.restrictReach_eval h
  have h2 := D₂.quotMin_eval h
  convert (h1.symm.trans (hhom.trans h2))

/-- Exact word-by-word evaluation of a deterministic weighted automaton in `FPS α S`. -/
private lemma DetWAut.eval_fps_coeff {α S P : Type*} [Fintype α]
    [CopoSemiring S] [Fintype S] [Fintype P] [DecidableEq P]
    (hidem : ∀ a : S, a + a = a) (D : DetWAut α S P) (w : List α) :
    let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
    (D.toWAut.eval (fun a : α ↦ FPS.single [a] (1 : S))).coeff w = D.out (D.run D.init w) := by
  classical
  let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  let hStd : α → FPS α S := fun a ↦ FPS.single [a] (1 : S)
  let M : KMatrix P P (FPS α S) := D.toWAut.transMat hStd
  have hM_coeff : ∀ (p q : P) (u : List α),
      (M.entry p q).coeff u =
        match u with
        | [a] => if q = D.step p a then 1 else 0
        | _ => 0 := by
    intro p q u
    simp only [M, WAut.transMat, KMatrix.sum_entry, FPS.finset_sum_coeff, KMatrix.entry_map,
      DetWAut.toWAut]
    cases u with
    | nil =>
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      change ((hStd a).smulRight (if q = D.step p a then (1 : S) else 0)).coeff [] = 0
      simp only [FPS.smulRight_coeff, hStd, FPS.single_coeff, reduceCtorEq, ↓reduceIte, zero_mul]
    | cons a u' =>
      cases u' with
      | nil =>
        rw [Finset.sum_eq_single a]
        · change ((hStd a).smulRight (if q = D.step p a then (1 : S) else 0)).coeff [a] = _
          simp only [FPS.smulRight_coeff, hStd, FPS.single_coeff, ↓reduceIte, one_mul]
        · intro b _ hne
          change ((hStd b).smulRight (if q = D.step p b then (1 : S) else 0)).coeff [a] = 0
          have hne' : ([a] : List α) ≠ [b] := fun heq ↦ hne (List.cons.inj heq).1.symm
          simp only [FPS.smulRight_coeff, hStd, FPS.single_coeff, hne', ↓reduceIte, zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      | cons b u'' =>
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        change ((hStd c).smulRight (if q = D.step p c then (1 : S) else 0)).coeff
          (a :: b :: u'') = 0
        have hne' : (a :: b :: u'') ≠ [c] := by simp
        simp only [FPS.smulRight_coeff, hStd, FPS.single_coeff, hne', ↓reduceIte, zero_mul]
  have hpow : ∀ (k : ℕ) (p q : P) (u : List α),
      ((M ^ k).entry p q).coeff u = if u.length = k ∧ q = D.run p u then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro p q u
      rw [pow_zero, KMatrix.one_entry]
      cases u with
      | nil =>
        simp only [List.length_nil, DetWAut.run, true_and]
        by_cases hpq : p = q
        · subst hpq; simp only [↓reduceIte, FPS.one_coeff]
        · have hqp : q ≠ p := Ne.symm hpq
          simp only [hpq, hqp, ↓reduceIte, FPS.zero_coeff]
      | cons a u' =>
        simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
          ↓reduceIte]
        split_ifs
        · simp only [FPS.one_coeff, List.cons_ne_nil, ↓reduceIte]
        · simp only [FPS.zero_coeff]
    | succ k ih =>
      intro p q u
      rw [pow_succ', KMatrix.mul_entry, FPS.finset_sum_coeff]
      cases u with
      | nil =>
        simp only [List.length_nil, Nat.zero_ne_add_one, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [FPS.mul_coeff]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have htake : ([] : List α).take t = [] := List.take_nil
        rw [htake, hM_coeff, zero_mul]
      | cons a u' =>
        have hlen : (a :: u').length = u'.length + 1 := rfl
        rw [Finset.sum_eq_single (D.step p a)]
        · rw [FPS.mul_coeff, Finset.sum_eq_single 1]
          · have ht1 : (a :: u').take 1 = [a] := rfl
            have hd1 : (a :: u').drop 1 = u' := rfl
            rw [ht1, hd1, hM_coeff]
            simp only [↓reduceIte, one_mul, ih, hlen, Nat.add_right_cancel_iff, DetWAut.run]
          · intro t _ htne
            by_cases ht0 : t = 0
            · subst ht0; rw [List.take_zero, hM_coeff, zero_mul]
            · have ht2 : 2 ≤ t := by omega
              cases u' with
              | nil =>
                have htake : ([a] : List α).take t = [a] := List.take_of_length_le (by simp; omega)
                have hrange : t < ([a] : List α).length + 1 := Finset.mem_range.1 ‹_›
                simp only [List.length_singleton] at hrange
                omega
              | cons b u'' =>
                have htake : ∃ x y zs, (a :: b :: u'').take t = x :: y :: zs := by
                  match t, ht2 with
                  | t' + 2, _ => exact ⟨a, b, u''.take t', rfl⟩
                obtain ⟨x, y, zs, hxy⟩ := htake
                rw [hxy, hM_coeff, zero_mul]
          · intro h1; exact absurd (Finset.mem_range.2 (by rw [hlen]; omega)) h1
        · intro r _ hrne
          rw [FPS.mul_coeff]
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          by_cases ht1 : t = 1
          · subst ht1
            have htake : (a :: u').take 1 = [a] := rfl
            rw [htake, hM_coeff]
            simp only [hrne, ↓reduceIte, zero_mul]
          · by_cases ht0 : t = 0
            · subst ht0; rw [List.take_zero, hM_coeff, zero_mul]
            · have ht2 : 2 ≤ t := by omega
              cases u' with
              | nil =>
                have hrange : t < ([a] : List α).length + 1 := Finset.mem_range.1 ht
                simp only [List.length_singleton] at hrange
                omega
              | cons b u'' =>
                match t, ht2 with
                | t' + 2, _ =>
                  have htake : (a :: b :: u'').take (t' + 2) = a :: b :: u''.take t' := rfl
                  rw [htake, hM_coeff, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
  have hstar : ∀ (p q : P) (u : List α),
      ((M∗).entry p q).coeff u = if q = D.run p u then 1 else 0 := by
    intro p q u
    rw [KMatrix.kstar_fps_entry_coeff hidem M p q u]
    refine le_antisymm ?_ ?_
    · refine finSup_le hidem fun k ↦ ?_
      rw [hpow k p q u]
      by_cases hcond : u.length = k ∧ q = D.run p u
      · simp only [hcond, and_self, ↓reduceIte, le_refl]
      · simp only [hcond, ↓reduceIte, CopoSemiring.zero_le]
    · have hle := le_finSup (fun k ↦ ((M ^ k).entry p q).coeff u) u.length
      rw [hpow u.length p q u] at hle
      simpa only [true_and] using hle
  have hembed : ∀ (s : S) (u : List α),
      (embedScalar (FPS α S) s).coeff u = if u = [] then s else 0 := by
    intro s u
    have heq : embedScalar (FPS α S) s = (1 : FPS α S).smulRight s := by
      rw [← one_mul (embedScalar (FPS α S) s), ← sact_eq_mul_embedScalar]
      rfl
    rw [heq]
    simp only [FPS.smulRight_coeff, FPS.one_coeff]
    split_ifs <;> simp only [one_mul, zero_mul]
  unfold WAut.eval
  change ((KMatrix.mul (embedM (FPS α S) D.toWAut.init)
    (KMatrix.mul (M∗) (embedM (FPS α S) D.toWAut.final))).entry () ()).coeff w = _
  simp only [KMatrix.entry_mul, embedM, KMatrix.entry_map, DetWAut.toWAut, FPS.finset_sum_coeff]
  rw [Finset.sum_eq_single D.init]
  · simp only [↓reduceIte, FPS.mul_coeff, hembed]
    rw [Finset.sum_eq_single 0]
    · simp only [List.take_zero, ↓reduceIte, one_mul, List.drop_zero, FPS.finset_sum_coeff]
      rw [Finset.sum_eq_single (D.run D.init w)]
      · rw [FPS.mul_coeff, Finset.sum_eq_single w.length]
        · simp only [List.take_length, List.drop_length, hstar, hembed, ↓reduceIte, one_mul]
        · intro k hk hkne
          have hklt : k < w.length :=
            lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hkne
          have hne : w.drop k ≠ [] := by
            intro hnil
            have hlen := congrArg List.length hnil
            simp only [List.length_drop, List.length_nil] at hlen
            omega
          simp only [hembed, hne, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hm
      · intro q _ hqne
        rw [FPS.mul_coeff]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        by_cases hkw : k = w.length
        · subst hkw
          simp only [List.take_length, hstar, hqne, ↓reduceIte, zero_mul]
        · have hklt : k < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hkw
          have hne : w.drop k ≠ [] := by
            intro hnil
            have hlen := congrArg List.length hnil
            simp only [List.length_drop, List.length_nil] at hlen
            omega
          simp only [hembed, hne, ↓reduceIte, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k hk hkne
      have hkpos : 0 < k := Nat.pos_of_ne_zero hkne
      have hne : w.take k ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at hlen
        have hkle : k ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        omega
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ _)) hm
  · intro p _ hpne
    simp only [hpne, ↓reduceIte, FPS.mul_coeff, hembed]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs <;> simp only [zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end DeterminizationAndMinimization

/-! ### Main Completeness Theorems (`thm:EK` and `coro:EK`, `main.tex:165-176`) -/

universe u v w

section MainCompleteness

/-- Universe-polymorphic completeness: if two `(α, S)`-expressions have the same standard formal
power series `ℒ(e) = ℒ(f)`, then they evaluate identically in EVERY Kleene `S`-algebra `X`
(for any finite additively idempotent copo-semiring `S`). -/
theorem evalKA_eq_of_stdLang_eq {α : Type u} {S : Type v} {X : Type w}
    [Finite α] [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) [KleeneSAlgebra S X]
    {e f : KAExp α S} (hlang : stdLang hidem e = stdLang hidem f) (h : α → X) :
    evalKA h e = evalKA h f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ := kaStateFintype e
  let _ := kaStateDecidableEq e
  let _ := kaStateFintype f
  let _ := kaStateDecidableEq f
  let De := ((kaToWAutEps e).elimEps hidem).determinize
  let Df := ((kaToWAutEps f).elimEps hidem).determinize
  have hbeh : ∀ u : List α, De.out (De.run De.init u) = Df.out (Df.run Df.init u) := by
    intro u
    let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
    let hStd : α → FPS α S := fun a ↦ FPS.single [a] (1 : S)
    have he1 : (De.toWAut.eval hStd).coeff u = De.out (De.run De.init u) :=
      DetWAut.eval_fps_coeff hidem De u
    have hf1 : (Df.toWAut.eval hStd).coeff u = Df.out (Df.run Df.init u) :=
      DetWAut.eval_fps_coeff hidem Df u
    have he2 : De.toWAut.eval hStd = stdLang hidem e := by
      rw [WAut.determinize_eval, WAutEps.elimEps_eval, kaToWAutEps_eval, stdLang_eq_evalKA]
    have hf2 : Df.toWAut.eval hStd = stdLang hidem f := by
      rw [WAut.determinize_eval, WAutEps.elimEps_eval, kaToWAutEps_eval, stdLang_eq_evalKA]
    rw [← he1, ← hf1, he2, hf2, hlang]
  have hX : De.toWAut.eval h = Df.toWAut.eval h :=
    DetWAut.eval_eq_of_behavior_eq De Df hbeh h
  rw [WAut.determinize_eval, WAutEps.elimEps_eval, kaToWAutEps_eval,
    WAut.determinize_eval, WAutEps.elimEps_eval, kaToWAutEps_eval] at hX
  exact hX

/-- **Corollary 1 (`coro:EK`, `main.tex:172-173`)**: For any finite additively idempotent
copo-semiring `S`, `KA(S) ⊨ e ≈ f` if and only if `ℒ(e) = ℒ(f)`. -/
theorem esik_kuich_stdLang_completeness {α : Type u} {S : Type v}
    [Finite α] [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e f : KAExp α S) :
    KAValid S e f ↔ stdLang hidem e = stdLang hidem f := by
  constructor
  · intro hvalid
    let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
    rw [stdLang_eq_evalKA, stdLang_eq_evalKA]
    exact hvalid (FPS α S) (fun a : α ↦ FPS.single [a] (1 : S))
  · intro hlang X _ h
    exact evalKA_eq_of_stdLang_eq hidem hlang h

/-- **Theorem 1 (`thm:EK`, `main.tex:165-167`)**: Ésik and Kuich's completeness theorem for finite
additively idempotent copo-semirings `S`: `KA(S) ⊨ e ≈ f` if and only if `S^{rat}⟨⟨Σ*⟩⟩ ⊨ e ≈ f`.
-/
theorem esik_kuich_completeness {α : Type u} {S : Type v}
    [Finite α] [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e f : KAExp α S) :
    KAValid S e f ↔ RationalSeriesValid hidem e f := by
  constructor
  · intro hvalid h
    let _instRat : KleeneSAlgebra S (RationalSeries α S) :=
      RationalSeries.kleeneSAlgebraOfIdem hidem
    exact hvalid (RationalSeries α S) h
  · intro hrat
    rw [esik_kuich_stdLang_completeness hidem]
    let _instRat : KleeneSAlgebra S (RationalSeries α S) :=
      RationalSeries.kleeneSAlgebraOfIdem hidem
    have hstd : stdLangRat hidem e = stdLangRat hidem f := by
      rw [stdLangRat_eq_evalKA, stdLangRat_eq_evalKA]
      exact hrat (fun a : α ↦ ⟨FPS.single [a] 1, .of_poly (FPS.isPolynomial_single [a] 1)⟩)
    rw [← stdLangRat_val hidem e, ← stdLangRat_val hidem f, hstd]

/-- Specialization of **Theorem 1 (`thm:EK`)** to any finite copi-semiring `S`. -/
theorem esik_kuich_completeness_of_copi {α : Type u} {S : Type v}
    [Finite α] [CopiSemiring S] [Fintype S] (e f : KAExp α S) :
    KAValid S e f ↔ RationalSeriesValid CopiSemiring.add_idem e f :=
  esik_kuich_completeness CopiSemiring.add_idem e f

/-- Specialization of **Corollary 1 (`coro:EK`)** to any finite copi-semiring `S`. -/
theorem esik_kuich_stdLang_completeness_of_copi {α : Type u} {S : Type v}
    [Finite α] [CopiSemiring S] [Fintype S] (e f : KAExp α S) :
    KAValid S e f ↔ stdLang CopiSemiring.add_idem e = stdLang CopiSemiring.add_idem f :=
  esik_kuich_stdLang_completeness CopiSemiring.add_idem e f

end MainCompleteness

end Papers.arxiv_2407_07570

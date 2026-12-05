module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Papers.arxiv_2407_10232.Defs

import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_10232.ProductRings

/-!
# Morita Contexts, Formal Triangular, Krylov, and Tang–Zhou Matrix Rings

Formalization under standard Lean axioms of the generalized weakly nil-clean (`IsGWNCRing`) and
weakly nil-clean (`IsWeaklyNilCleanRing`) characterizations for Morita context rings and formal
matrix constructions in `arXiv:2407.10232v1`:

1. **Morita context rings with nilpotent trace ideals**: Decomposing `C.MatrixRing = S + K` into
   `moritaDiagSubring C ≃+* A × B` and `moritaTraceOffDiagIdeal C`, proving every element of `K`
   is nilpotent when `C.fstTraceIdeal` and `C.sndTraceIdeal` are nilpotent, and deducing
   `IsGWNCRing C.MatrixRing ↔ IsGWNCRing (A × B)` along with both directions of the Morita context
   criterion (`isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing`,
   `isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or`).
2. **Formal triangular matrix rings**: Establishing `isGWNCRing_formalTriangular_iff_prod`,
   `isWeaklyNilCleanRing_of_isGWNCRing_formalTriangular`, and
   `isGWNCRing_formalTriangular_of_isNilCleanRing_or` on `FormalTriangular R S M`.
3. **Krylov generalized matrix rings**: Constructing `krylovMoritaPairing` and `KrylovMatrixRing`,
   characterizing trace-ideal nilpotency by `IsNilpotent s`, and proving both directions of the
   GWNC criterion without nontriviality assumptions.
4. **Tang–Zhou formal matrix rings**: Defining `tangZhouExp` and `TangZhouMatrixRing n R s`,
   proving `tangZhouOneEquiv` and `tangZhouTwoEquivKrylov`, reducing GWNC to `Fin n → R` for
   central nilpotent `s`, and establishing the `2 ≤ n` forward, general converse, and `3 ≤ n`
   nil-clean characterizations with commutative and noncommutative witnesses.
5. **Trivial Morita contexts**: Constructing `trivialMoritaPairing` and `TrivialMoritaBimodule`,
   proving `(trivialMoritaPairing R₀ A B M N).MatrixRing ≃+*
   TrivSqZeroExt (A × B) (TrivialMoritaBimodule M N)`, and deducing the GWNC criteria for trivial
   Morita pairings and pairings with vanishing trace ideals.

## Main declarations

* `moritaDiagSubring`, `moritaDiagSubringEquivProd`, `moritaTraceOffDiagIdeal`,
  `isNilpotent_of_mem_moritaTraceOffDiagIdeal`, `isGWNCRing_moritaMatrixRing_iff_prod`,
  `isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing`,
  `isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or`
* `isGWNCRing_formalTriangular_iff_prod`, `isWeaklyNilCleanRing_of_isGWNCRing_formalTriangular`,
  `isGWNCRing_formalTriangular_of_isNilCleanRing_or`
* `krylovMoritaPairing`, `KrylovMatrixRing`, `isNilpotent_fstTraceIdeal_krylovMoritaPairing_iff`,
  `isWeaklyNilCleanRing_of_isGWNCRing_krylovMatrixRing`,
  `isGWNCRing_krylovMatrixRing_of_isNilCleanRing`
* `tangZhouExp`, `TangZhouMatrixRing`, `TangZhouMatrixRing.ring`, `tangZhouTwoEquivKrylov`,
  `isGWNCRing_tangZhouMatrixRing_iff_pi`,
  `isWeaklyNilCleanRing_of_isGWNCRing_tangZhouMatrixRing`,
  `isGWNCRing_tangZhouMatrixRing_of_isNilCleanRing`,
  `isGWNCRing_tangZhouMatrixRing_iff_isNilCleanRing`
* `trivialMoritaPairing`, `TrivialMoritaBimodule`, `trivialMoritaMatrixRingEquivTrivSqZeroExt`,
  `moritaMatrixRingEquivTrivSqZeroExtOfTraceEqBot`,
  `isWeaklyNilCleanRing_of_isGWNCRing_trivialMoritaMatrixRing`,
  `isGWNCRing_trivialMoritaMatrixRing_of_isNilCleanRing_or`,
  `isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing_of_traceIdeal_eq_bot`,
  `isGWNCRing_moritaMatrixRing_of_traceIdeal_eq_bot_of_isNilCleanRing_or`

## Source correspondence

In `main.tex` (`arXiv:2407.10232v1`, lines 1158–1311):

* `\label{proposition 2.49}` (lines 1158–1181): `isGWNCRing_moritaMatrixRing_iff_prod`,
  `isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing` (with `[Nontrivial A] [Nontrivial B]`),
  `isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or`.
* `\label{corollary 2.50}` (lines 1183–1204): `isGWNCRing_formalTriangular_iff_prod`,
  `isWeaklyNilCleanRing_of_isGWNCRing_formalTriangular`,
  `isGWNCRing_formalTriangular_of_isNilCleanRing_or`.
* `\label{corollary 2.51}` (lines 1206–1228): `krylovMoritaPairing`, `KrylovMatrixRing`,
  `isWeaklyNilCleanRing_of_isGWNCRing_krylovMatrixRing`,
  `isGWNCRing_krylovMatrixRing_of_isNilCleanRing`.
* `\label{corollary 2.52}` (lines 1230–1276): `tangZhouExp`, `TangZhouMatrixRing`,
  `tangZhouTwoEquivKrylov`, `isWeaklyNilCleanRing_of_isGWNCRing_tangZhouMatrixRing` (`2 ≤ n`),
  `isGWNCRing_tangZhouMatrixRing_of_isNilCleanRing`,
  `isGWNCRing_tangZhouMatrixRing_iff_isNilCleanRing`.
* `\label{corollary 2.53}` (lines 1278–1311): `trivialMoritaPairing`,
  `trivialMoritaMatrixRingEquivTrivSqZeroExt`,
  `isWeaklyNilCleanRing_of_isGWNCRing_trivialMoritaMatrixRing`,
  `isGWNCRing_trivialMoritaMatrixRing_of_isNilCleanRing_or`,
  `isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing_of_traceIdeal_eq_bot`,
  `isGWNCRing_moritaMatrixRing_of_traceIdeal_eq_bot_of_isNilCleanRing_or`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

open PaperLib

open MulOpposite

/-! ### 1. Morita Context Rings with Nilpotent Trace Ideals -/

section MoritaTraceNilpotency

variable {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
  [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
  [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]

/-- Nilpotency of `C.fstTraceIdeal` coincides with nilpotency of `C.fstTraceIdeal.asIdeal`. -/
theorem isNilpotent_fstTraceIdeal_asIdeal_iff (C : Algebra.MoritaPairing R₀ A B M N) :
    IsNilpotent C.fstTraceIdeal.asIdeal ↔ IsNilpotent C.fstTraceIdeal := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, TwoSidedIdeal.asIdeal_injective ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [TwoSidedIdeal.asIdeal_pow, hk, TwoSidedIdeal.zero_eq_bot, TwoSidedIdeal.bot_asIdeal]; rfl
  · rw [← TwoSidedIdeal.asIdeal_pow, hk, TwoSidedIdeal.zero_eq_bot, TwoSidedIdeal.bot_asIdeal]; rfl

/-- Nilpotency of `C.sndTraceIdeal` coincides with nilpotency of `C.sndTraceIdeal.asIdeal`. -/
theorem isNilpotent_sndTraceIdeal_asIdeal_iff (C : Algebra.MoritaPairing R₀ A B M N) :
    IsNilpotent C.sndTraceIdeal.asIdeal ↔ IsNilpotent C.sndTraceIdeal := by
  rw [← C.symm_fstTraceIdeal]; exact isNilpotent_fstTraceIdeal_asIdeal_iff C.symm

end MoritaTraceNilpotency

section MoritaContextsWithNilpotentTrace

private def moritaIdealSmul {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]
    (I : TwoSidedIdeal R) : AddSubgroup P :=
  AddSubgroup.closure {x : P | ∃ u ∈ I, ∃ p : P, u • p = x}

private theorem smul_mem_moritaIdealSmul {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]
    {I : TwoSidedIdeal R} {u : R} (hu : u ∈ I) (p : P) : u • p ∈ moritaIdealSmul I :=
  AddSubgroup.subset_closure ⟨u, hu, p, rfl⟩

private theorem mem_moritaIdealSmul_top {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]
    (p : P) : p ∈ moritaIdealSmul (⊤ : TwoSidedIdeal R) := by
  simpa using smul_mem_moritaIdealSmul (TwoSidedIdeal.mem_top R (x := (1 : R))) p

private theorem eq_zero_of_mem_moritaIdealSmul_bot {R P : Type*} [Ring R] [AddCommGroup P]
    [Module R P] {p : P} (hp : p ∈ moritaIdealSmul (⊥ : TwoSidedIdeal R)) : p = 0 := by
  induction hp using AddSubgroup.closure_induction with
  | mem _ hx => obtain ⟨u, hu, q, rfl⟩ := hx; rw [(TwoSidedIdeal.mem_bot R).mp hu, zero_smul]
  | zero => rfl
  | add _ _ _ _ ihx ihy => rw [ihx, ihy, add_zero]
  | neg _ _ ihx => rw [ihx, neg_zero]

private theorem smul_mem_moritaIdealSmul_mul {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]
    {I J : TwoSidedIdeal R} {a : R} (ha : a ∈ I) {p : P} (hp : p ∈ moritaIdealSmul J) :
    a • p ∈ moritaIdealSmul (I * J) := by
  induction hp using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨v, hv, q, rfl⟩ := hx; rw [smul_smul]
    exact smul_mem_moritaIdealSmul (TwoSidedIdeal.mul_mem_mul ha hv) q
  | zero => rw [smul_zero]; exact (moritaIdealSmul (I * J)).zero_mem
  | add _ _ _ _ ihx ihy => rw [smul_add]; exact (moritaIdealSmul (I * J)).add_mem ihx ihy
  | neg _ _ ihx => rw [smul_neg]; exact (moritaIdealSmul (I * J)).neg_mem ihx

private theorem fstPairing_mem_mul_fstTraceIdeal {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A]
    [Algebra R₀ A] [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M]
    [Module Bᵐᵒᵖ M] [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) {I : TwoSidedIdeal A} {m : M}
    (hm : m ∈ moritaIdealSmul I) (q : N) : C.fstPairing m q ∈ I * C.fstTraceIdeal := by
  induction hm using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨u, hu, p, rfl⟩ := hx; rw [C.fstPairing_smul_left]
    exact TwoSidedIdeal.mul_mem_mul hu (C.fstPairing_mem_fstTraceIdeal p q)
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact (I * C.fstTraceIdeal).zero_mem
  | add _ _ _ _ ihx ihy =>
    simp only [map_add, LinearMap.add_apply]; exact (I * C.fstTraceIdeal).add_mem ihx ihy
  | neg _ _ ihx =>
    simp only [map_neg, LinearMap.neg_apply]; exact (I * C.fstTraceIdeal).neg_mem ihx

private theorem op_smul_mem_moritaIdealSmul_mul_fstTraceIdeal {R₀ A B M N : Type*}
    [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
    [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) {I : TwoSidedIdeal A} {m : M}
    (hm : m ∈ moritaIdealSmul I) {b : B} (hb : b ∈ C.sndTraceIdeal) :
    op b • m ∈ moritaIdealSmul (I * C.fstTraceIdeal) := by
  obtain ⟨r, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp hb
  subst hsum; clear hb
  have hop : ∀ (s : ℕ) (f : Fin s → B), op (∑ j : Fin s, f j) • m = ∑ j : Fin s, op (f j) • m := by
    intro s; induction s with
    | zero => intro _; simp
    | succ s ih => intro f; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, op_add, add_smul, ih]
  rw [hop]
  refine sum_mem fun j _ ↦ ?_
  rw [← C.fstPairing_smul_eq_sndPairing m (p j) (q j)]
  exact smul_mem_moritaIdealSmul (fstPairing_mem_mul_fstTraceIdeal C hm (q j)) (p j)

private def moritaLevel {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B]
    [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) (l : ℕ) : Set C.MatrixRing :=
  {X | X.tl ∈ C.fstTraceIdeal ^ l ∧ X.tr ∈ moritaIdealSmul (C.fstTraceIdeal ^ l) ∧
       X.bl ∈ moritaIdealSmul (C.sndTraceIdeal ^ l) ∧ X.br ∈ C.sndTraceIdeal ^ l}

private theorem mem_moritaLevel_zero {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) (X : C.MatrixRing) : X ∈ moritaLevel C 0 := by
  simp only [moritaLevel, Set.mem_ofPred_eq, pow_zero, TwoSidedIdeal.one_eq_top]
  exact ⟨TwoSidedIdeal.mem_top A, mem_moritaIdealSmul_top X.tr,
    mem_moritaIdealSmul_top X.bl, TwoSidedIdeal.mem_top B⟩

private theorem mul_mem_moritaLevel_succ {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A]
    [Algebra R₀ A] [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M]
    [Module Bᵐᵒᵖ M] [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) {l : ℕ}
    {U W : C.MatrixRing} (hU : U ∈ moritaLevel C l) (hW : W ∈ moritaLevel C 1) :
    U * W ∈ moritaLevel C (l + 1) := by
  rcases hU with ⟨hUtl, hUtr, hUbl, hUbr⟩
  rcases hW with ⟨hWtl, hWtr, hWbl, hWbr⟩
  rw [pow_one] at hWtl hWtr hWbl hWbr
  simp only [moritaLevel, Set.mem_ofPred_eq, pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (C.fstTraceIdeal ^ l * C.fstTraceIdeal).add_mem
      (TwoSidedIdeal.mul_mem_mul hUtl hWtl) (fstPairing_mem_mul_fstTraceIdeal C hUtr W.bl)
  · exact (moritaIdealSmul _).add_mem (smul_mem_moritaIdealSmul_mul hUtl hWtr)
      (op_smul_mem_moritaIdealSmul_mul_fstTraceIdeal C hUtr hWbr)
  · have hop := op_smul_mem_moritaIdealSmul_mul_fstTraceIdeal C.symm
      (by simpa using hUbl : U.bl ∈ moritaIdealSmul (C.symm.fstTraceIdeal ^ l))
      (by simpa using hWtl : W.tl ∈ C.symm.sndTraceIdeal)
    rw [C.symm_fstTraceIdeal] at hop
    exact (moritaIdealSmul _).add_mem hop (smul_mem_moritaIdealSmul_mul hUbr hWbl)
  · have hp := fstPairing_mem_mul_fstTraceIdeal C.symm
      (by simpa using hUbl : U.bl ∈ moritaIdealSmul (C.symm.fstTraceIdeal ^ l)) W.tr
    rw [C.symm_fstPairing, C.symm_fstTraceIdeal] at hp
    exact (C.sndTraceIdeal ^ l * C.sndTraceIdeal).add_mem hp (TwoSidedIdeal.mul_mem_mul hUbr hWbr)

variable {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
  [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]

/-- The diagonal subring `S = { ⟨a, 0, 0, b⟩ }` of a Morita matrix ring `C.MatrixRing`. -/
def moritaDiagSubring (C : Algebra.MoritaPairing R₀ A B M N) : Subring C.MatrixRing where
  carrier := {X | X.tr = 0 ∧ X.bl = 0}
  mul_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  neg_mem' {X} hX := ⟨by simp [hX.1], by simp [hX.2]⟩

/-- Definitional unfolding of `moritaDiagSubring`. -/
theorem moritaDiagSubring_def (C : Algebra.MoritaPairing R₀ A B M N) :
    (moritaDiagSubring C : Set C.MatrixRing) = {X | X.tr = 0 ∧ X.bl = 0} := rfl

/-- Membership in `moritaDiagSubring C` holds if and only if both off-diagonal entries vanish. -/
@[simp, grind =]
theorem mem_moritaDiagSubring_iff {C : Algebra.MoritaPairing R₀ A B M N} {X : C.MatrixRing} :
    X ∈ moritaDiagSubring C ↔ X.tr = 0 ∧ X.bl = 0 := Iff.rfl

/-- Explicit ring isomorphism `moritaDiagSubring C ≃+* A × B` sending `⟨a, 0, 0, b⟩` to `(a, b)`. -/
def moritaDiagSubringEquivProd (C : Algebra.MoritaPairing R₀ A B M N) :
    moritaDiagSubring C ≃+* A × B where
  toFun X := (X.1.tl, X.1.br)
  invFun p := ⟨⟨p.1, 0, 0, p.2⟩, rfl, rfl⟩
  left_inv X := Subtype.ext (Algebra.MoritaPairing.MatrixRing.ext rfl X.2.1.symm X.2.2.symm rfl)
  right_inv _ := rfl
  map_mul' X Y := Prod.ext (by change (X.1 * Y.1).tl = _; simp [X.2.1])
    (by change (X.1 * Y.1).br = _; simp [X.2.2])
  map_add' _ _ := rfl

/-- Evaluation of `moritaDiagSubringEquivProd C` extracts `(X.1.tl, X.1.br)`. -/
@[simp, grind =]
theorem moritaDiagSubringEquivProd_apply (C : Algebra.MoritaPairing R₀ A B M N)
    (X : moritaDiagSubring C) : moritaDiagSubringEquivProd C X = (X.1.tl, X.1.br) := rfl

/-- Underlying matrix of `(moritaDiagSubringEquivProd C).symm p`. -/
@[simp, grind =]
theorem val_moritaDiagSubringEquivProd_symm_apply (C : Algebra.MoritaPairing R₀ A B M N)
    (p : A × B) : ((moritaDiagSubringEquivProd C).symm p).1 = ⟨p.1, 0, 0, p.2⟩ := rfl

/-- The two-sided ideal `K = { ⟨a, m, n, b⟩ | a ∈ MN ∧ b ∈ NM }` of `C.MatrixRing`. -/
def moritaTraceOffDiagIdeal (C : Algebra.MoritaPairing R₀ A B M N) : Ideal C.MatrixRing where
  carrier := {X | X.tl ∈ C.fstTraceIdeal ∧ X.br ∈ C.sndTraceIdeal}
  add_mem' {_ _} hX hY := ⟨C.fstTraceIdeal.add_mem hX.1 hY.1, C.sndTraceIdeal.add_mem hX.2 hY.2⟩
  zero_mem' := ⟨C.fstTraceIdeal.zero_mem, C.sndTraceIdeal.zero_mem⟩
  smul_mem' R {X} hX :=
    ⟨C.fstTraceIdeal.add_mem (C.fstTraceIdeal.mul_mem_left R.tl X.tl hX.1)
      (C.fstPairing_mem_fstTraceIdeal R.tr X.bl),
     C.sndTraceIdeal.add_mem (C.sndPairing_mem_sndTraceIdeal R.bl X.tr)
      (C.sndTraceIdeal.mul_mem_left R.br X.br hX.2)⟩

/-- Definitional carrier of `moritaTraceOffDiagIdeal C`. -/
theorem moritaTraceOffDiagIdeal_def (C : Algebra.MoritaPairing R₀ A B M N) :
    (moritaTraceOffDiagIdeal C : Set C.MatrixRing) =
      {X | X.tl ∈ C.fstTraceIdeal ∧ X.br ∈ C.sndTraceIdeal} := rfl

/-- Membership in `moritaTraceOffDiagIdeal C` holds iff diagonal entries lie in the trace ideals. -/
@[simp, grind =]
theorem mem_moritaTraceOffDiagIdeal_iff {C : Algebra.MoritaPairing R₀ A B M N}
    {X : C.MatrixRing} :
    X ∈ moritaTraceOffDiagIdeal C ↔ X.tl ∈ C.fstTraceIdeal ∧ X.br ∈ C.sndTraceIdeal := Iff.rfl

/-- `moritaTraceOffDiagIdeal C` is a two-sided ideal of `C.MatrixRing`. -/
instance instIsTwoSidedMoritaTraceOffDiagIdeal (C : Algebra.MoritaPairing R₀ A B M N) :
    (moritaTraceOffDiagIdeal C).IsTwoSided where
  mul_mem_of_left {X} R hX :=
    ⟨C.fstTraceIdeal.add_mem (C.fstTraceIdeal.mul_mem_right X.tl R.tl hX.1)
      (C.fstPairing_mem_fstTraceIdeal X.tr R.bl),
     C.sndTraceIdeal.add_mem (C.sndPairing_mem_sndTraceIdeal X.bl R.tr)
      (C.sndTraceIdeal.mul_mem_right X.br R.br hX.2)⟩

/-- Additive decomposition `C.MatrixRing = moritaDiagSubring C + moritaTraceOffDiagIdeal C`. -/
theorem moritaMatrixRing_eq_diag_add_traceOffDiag (C : Algebra.MoritaPairing R₀ A B M N)
    (X : C.MatrixRing) :
    ∃ s ∈ moritaDiagSubring C, ∃ k ∈ moritaTraceOffDiagIdeal C, X = s + k :=
  ⟨⟨X.tl, 0, 0, X.br⟩, ⟨rfl, rfl⟩, ⟨0, X.tr, X.bl, 0⟩,
    ⟨C.fstTraceIdeal.zero_mem, C.sndTraceIdeal.zero_mem⟩, by ext <;> simp⟩

private theorem mul_mem_moritaLevel_one (C : Algebra.MoritaPairing R₀ A B M N) {X Y : C.MatrixRing}
    (hX : X ∈ moritaTraceOffDiagIdeal C) (hY : Y ∈ moritaTraceOffDiagIdeal C) :
    X * Y ∈ moritaLevel C 1 := by
  have hXY : X * Y ∈ moritaTraceOffDiagIdeal C := (moritaTraceOffDiagIdeal C).mul_mem_left X hY
  simp only [moritaLevel, Set.mem_ofPred_eq, pow_one]
  refine ⟨hXY.1, ?_, ?_, hXY.2⟩
  · refine (moritaIdealSmul C.fstTraceIdeal).add_mem (smul_mem_moritaIdealSmul hX.1 Y.tr) ?_
    have htop := op_smul_mem_moritaIdealSmul_mul_fstTraceIdeal C
      (mem_moritaIdealSmul_top X.tr) hY.2
    rwa [TwoSidedIdeal.top_mul] at htop
  · refine (moritaIdealSmul C.sndTraceIdeal).add_mem ?_ (smul_mem_moritaIdealSmul hX.2 Y.bl)
    have htop := op_smul_mem_moritaIdealSmul_mul_fstTraceIdeal C.symm
      (mem_moritaIdealSmul_top X.bl) (by simpa using hY.1)
    rwa [TwoSidedIdeal.top_mul, C.symm_fstTraceIdeal] at htop

private theorem pow_two_mul_mem_moritaLevel (C : Algebra.MoritaPairing R₀ A B M N)
    {X : C.MatrixRing} (hX : X ∈ moritaTraceOffDiagIdeal C) :
    ∀ l : ℕ, X ^ (2 * l) ∈ moritaLevel C l
  | 0 => by rw [mul_zero, pow_zero]; exact mem_moritaLevel_zero C 1
  | l + 1 => by
    rw [Nat.mul_succ, pow_add, sq]
    exact mul_mem_moritaLevel_succ C (pow_two_mul_mem_moritaLevel C hX l)
      (mul_mem_moritaLevel_one C hX hX)

/-- When both trace ideals `C.fstTraceIdeal` and `C.sndTraceIdeal` are nilpotent, every element of
`moritaTraceOffDiagIdeal C` is nilpotent (`X ^ (2 * max k₁ k₂) = 0`). -/
theorem isNilpotent_of_mem_moritaTraceOffDiagIdeal (C : Algebra.MoritaPairing R₀ A B M N)
    (hfst : IsNilpotent C.fstTraceIdeal) (hsnd : IsNilpotent C.sndTraceIdeal) :
    ∀ X ∈ moritaTraceOffDiagIdeal C, IsNilpotent X := by
  obtain ⟨k₁, hk₁⟩ := hfst; obtain ⟨k₂, hk₂⟩ := hsnd
  intro X hX
  let l := max k₁ k₂
  have hl1 : C.fstTraceIdeal ^ l = ⊥ :=
    le_bot_iff.mp ((TwoSidedIdeal.pow_anti (le_max_left k₁ k₂)).trans
      (hk₁.trans TwoSidedIdeal.zero_eq_bot).le)
  have hl2 : C.sndTraceIdeal ^ l = ⊥ :=
    le_bot_iff.mp ((TwoSidedIdeal.pow_anti (le_max_right k₁ k₂)).trans
      (hk₂.trans TwoSidedIdeal.zero_eq_bot).le)
  rcases pow_two_mul_mem_moritaLevel C hX l with ⟨htl, htr, hbl, hbr⟩
  rw [hl1] at htl htr; rw [hl2] at hbl hbr
  exact ⟨2 * l, Algebra.MoritaPairing.MatrixRing.ext ((TwoSidedIdeal.mem_bot A).mp htl)
    (eq_zero_of_mem_moritaIdealSmul_bot htr) (eq_zero_of_mem_moritaIdealSmul_bot hbl)
    ((TwoSidedIdeal.mem_bot B).mp hbr)⟩

/-- For any Morita pairing `C` with nilpotent trace ideals, `C.MatrixRing` is GWNC if and only if
`A × B` is GWNC. -/
theorem isGWNCRing_moritaMatrixRing_iff_prod (C : Algebra.MoritaPairing R₀ A B M N)
    (hfst : IsNilpotent C.fstTraceIdeal) (hsnd : IsNilpotent C.sndTraceIdeal) :
    IsGWNCRing C.MatrixRing ↔ IsGWNCRing (A × B) :=
  (isGWNCRing_subring_iff_of_sup_isNil (moritaDiagSubring C) (moritaTraceOffDiagIdeal C)
    (isNilpotent_of_mem_moritaTraceOffDiagIdeal C hfst hsnd)
    (moritaMatrixRing_eq_diag_add_traceOffDiag C)).symm.trans
    (isGWNCRing_iff_of_ringEquiv (moritaDiagSubringEquivProd C))

/-- For any Morita pairing `C` with nilpotent trace ideals, `C.MatrixRing` is weakly nil-clean if
and only if `A × B` is weakly nil-clean. -/
theorem isWeaklyNilCleanRing_moritaMatrixRing_iff_prod (C : Algebra.MoritaPairing R₀ A B M N)
    (hfst : IsNilpotent C.fstTraceIdeal) (hsnd : IsNilpotent C.sndTraceIdeal) :
    IsWeaklyNilCleanRing C.MatrixRing ↔ IsWeaklyNilCleanRing (A × B) := by
  let S := moritaDiagSubring C
  let K := moritaTraceOffDiagIdeal C
  have hK := isNilpotent_of_mem_moritaTraceOffDiagIdeal C hfst hsnd
  let φ : S →+* C.MatrixRing ⧸ K := (Ideal.Quotient.mk K).comp S.subtype
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, hs, k, hk, rfl⟩ := moritaMatrixRing_eq_diag_add_traceOffDiag C X
    refine ⟨⟨s, hs⟩, ?_⟩
    change Ideal.Quotient.mk K s = Ideal.Quotient.mk K (s + k)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hk, add_zero]
  have _ : (RingHom.ker φ).IsTwoSided := ⟨fun {x} b hx ↦ by
    change φ (x * b) = 0; rw [map_mul, RingHom.mem_ker.mp hx, zero_mul]⟩
  have hker_nil : ∀ x ∈ RingHom.ker φ, IsNilpotent x := fun x hx ↦ by
    obtain ⟨n, hn⟩ := hK x (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx))
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  exact (isWeaklyNilCleanRing_iff_quotient_of_isNil K hK).trans <|
    (isWeaklyNilCleanRing_iff_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)).symm.trans <|
      (isWeaklyNilCleanRing_iff_quotient_of_isNil (R := S) (RingHom.ker φ) hker_nil).symm.trans
        (isWeaklyNilCleanRing_iff_of_ringEquiv (moritaDiagSubringEquivProd C))

/-- If `C` is a Morita pairing between nontrivial rings `A` and `B` with nilpotent trace ideals and
`C.MatrixRing` is GWNC, then both `A` and `B` are weakly nil-clean. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing [Nontrivial A] [Nontrivial B]
    (C : Algebra.MoritaPairing R₀ A B M N) (hfst : IsNilpotent C.fstTraceIdeal)
    (hsnd : IsNilpotent C.sndTraceIdeal) [hgwnc : IsGWNCRing C.MatrixRing] :
    IsWeaklyNilCleanRing A ∧ IsWeaklyNilCleanRing B := by
  have hprod : IsGWNCRing (A × B) := (isGWNCRing_moritaMatrixRing_iff_prod C hfst hsnd).mp hgwnc
  exact @isWeaklyNilCleanRing_of_isGWNCRing_prod A B _ _ _ _ hprod

/-- If `C` is a Morita pairing with nilpotent trace ideals and one of `A`, `B` is nil-clean while
the other is weakly nil-clean, then `C.MatrixRing` is GWNC. -/
theorem isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or (C : Algebra.MoritaPairing R₀ A B M N)
    (hfst : IsNilpotent C.fstTraceIdeal) (hsnd : IsNilpotent C.sndTraceIdeal)
    (h : (Ring.IsNilCleanRing A ∧ IsWeaklyNilCleanRing B) ∨
      (IsWeaklyNilCleanRing A ∧ Ring.IsNilCleanRing B)) :
    IsGWNCRing C.MatrixRing := by
  have _ : IsWeaklyNilCleanRing (A × B) := by
    rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact @isWeaklyNilCleanRing_prod_of_isNilCleanRing_left A B _ _ hA hB
    · exact @isWeaklyNilCleanRing_prod_of_isNilCleanRing_right A B _ _ hA hB
  exact (isGWNCRing_moritaMatrixRing_iff_prod C hfst hsnd).mpr inferInstance

end MoritaContextsWithNilpotentTrace

/-! ### 2. Formal Triangular Matrix Rings -/

section FormalTriangularMatrixRings

variable {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M]
  [SMulCommClass R Sᵐᵒᵖ M]

/-- `FormalTriangular R S M` is GWNC if and only if `R × S` is GWNC. -/
theorem isGWNCRing_formalTriangular_iff_prod :
    IsGWNCRing (FormalTriangular R S M) ↔ IsGWNCRing (R × S) := by
  have hnil : ∀ x ∈ FormalTriangular.offDiagIdeal R S M, IsNilpotent x := fun x hx ↦
    ⟨2, by rw [sq]; exact FormalTriangular.mul_eq_zero_of_mem_offDiagIdeal hx hx⟩
  exact (isGWNCRing_iff_quotient_of_isNil _ hnil).trans
    (isGWNCRing_iff_of_ringEquiv (FormalTriangular.quotientOffDiagIdealRingEquiv R S M))

/-- `FormalTriangular R S M` is weakly nil-clean if and only if `R × S` is weakly nil-clean. -/
theorem isWeaklyNilCleanRing_formalTriangular_iff_prod :
    IsWeaklyNilCleanRing (FormalTriangular R S M) ↔ IsWeaklyNilCleanRing (R × S) := by
  have hnil : ∀ x ∈ FormalTriangular.offDiagIdeal R S M, IsNilpotent x := fun x hx ↦
    ⟨2, by rw [sq]; exact FormalTriangular.mul_eq_zero_of_mem_offDiagIdeal hx hx⟩
  exact (isWeaklyNilCleanRing_iff_quotient_of_isNil _ hnil).trans
    (isWeaklyNilCleanRing_iff_of_ringEquiv (FormalTriangular.quotientOffDiagIdealRingEquiv R S M))

/-- If the formal triangular matrix ring `FormalTriangular R S M` over nontrivial rings `R` and `S`
is GWNC, then both `R` and `S` are weakly nil-clean. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_formalTriangular [Nontrivial R] [Nontrivial S]
    [hgwnc : IsGWNCRing (FormalTriangular R S M)] :
    IsWeaklyNilCleanRing R ∧ IsWeaklyNilCleanRing S := by
  have hprod : IsGWNCRing (R × S) := isGWNCRing_formalTriangular_iff_prod.mp hgwnc
  exact @isWeaklyNilCleanRing_of_isGWNCRing_prod R S _ _ _ _ hprod

/-- If one of `R`, `S` is nil-clean and the other is weakly nil-clean, then
`FormalTriangular R S M` is GWNC. -/
theorem isGWNCRing_formalTriangular_of_isNilCleanRing_or
    (h : (Ring.IsNilCleanRing R ∧ IsWeaklyNilCleanRing S) ∨
      (IsWeaklyNilCleanRing R ∧ Ring.IsNilCleanRing S)) :
    IsGWNCRing (FormalTriangular R S M) := by
  have _ : IsWeaklyNilCleanRing (R × S) := by
    rcases h with ⟨hR, hS⟩ | ⟨hR, hS⟩
    · exact @isWeaklyNilCleanRing_prod_of_isNilCleanRing_left R S _ _ hR hS
    · exact @isWeaklyNilCleanRing_prod_of_isNilCleanRing_right R S _ _ hR hS
  exact isGWNCRing_formalTriangular_iff_prod.mpr inferInstance

end FormalTriangularMatrixRings

/-! ### 3. Krylov's Generalized Matrix Ring `\mathrm{K}_s(R)` -/

section KrylovMatrixRing

/-- Krylov's `ℤ`-linear Morita pairing on `(R, R, R, R)` attached to a central multiplier
`s ∈ Subring.center R`, with context pairings `(x, y) ↦ s * x * y`. -/
def krylovMoritaPairing {R : Type*} [Ring R] (s : R) (hs : s ∈ Subring.center R) :
    Algebra.MoritaPairing ℤ R R R R where
  fstPairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s * x * y
          map_add' := fun y₁ y₂ ↦ by exact mul_add (s * x) y₁ y₂
          map_smul' := fun n y ↦ by exact mul_smul_comm n (s * x) y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [mul_add, add_mul]
      map_smul' := fun n x ↦ LinearMap.ext fun y ↦ by
        change s * (n • x) * y = n • (s * x * y)
        rw [mul_smul_comm, smul_mul_assoc] }
  sndPairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s * x * y
          map_add' := fun y₁ y₂ ↦ by exact mul_add (s * x) y₁ y₂
          map_smul' := fun n y ↦ by exact mul_smul_comm n (s * x) y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [mul_add, add_mul]
      map_smul' := fun n x ↦ LinearMap.ext fun y ↦ by
        change s * (n • x) * y = n • (s * x * y)
        rw [mul_smul_comm, smul_mul_assoc] }
  fstPairing_smul_left a p q := by
    change s * (a * p) * q = a * (s * p * q)
    rw [← mul_assoc s a p, (Subring.mem_center_iff.mp hs a).symm]; simp only [mul_assoc]
  fstPairing_smul_right a p q := by
    change s * p * (q * a) = (s * p * q) * a; exact (mul_assoc (s * p) q a).symm
  fstPairing_balance b p q := by
    change s * (p * b) * q = s * p * (b * q); simp only [mul_assoc]
  sndPairing_smul_left b q p := by
    change s * (b * q) * p = b * (s * q * p)
    rw [← mul_assoc s b q, (Subring.mem_center_iff.mp hs b).symm]; simp only [mul_assoc]
  sndPairing_smul_right b q p := by
    change s * q * (p * b) = (s * q * p) * b; exact (mul_assoc (s * q) p b).symm
  sndPairing_balance a q p := by
    change s * (q * a) * p = s * q * (a * p); simp only [mul_assoc]
  fstPairing_smul_eq_sndPairing p p' q := by
    change (s * p * q) * p' = p * (s * q * p')
    rw [← Subring.mem_center_iff.mp hs p]; simp only [mul_assoc]
  sndPairing_smul_eq_fstPairing q q' p := by
    change (s * q * p) * q' = q * (s * p * q')
    rw [← Subring.mem_center_iff.mp hs q]; simp only [mul_assoc]

/-- Evaluation of `(krylovMoritaPairing s hs).fstPairing`. -/
@[simp, grind =]
theorem krylovMoritaPairing_fstPairing_apply {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) (x y : R) :
    (krylovMoritaPairing s hs).fstPairing x y = s * x * y := rfl

/-- Evaluation of `(krylovMoritaPairing s hs).sndPairing`. -/
@[simp, grind =]
theorem krylovMoritaPairing_sndPairing_apply {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) (y x : R) :
    (krylovMoritaPairing s hs).sndPairing y x = s * y * x := rfl

/-- Krylov's generalized `2 × 2` matrix ring `\mathrm{K}_s(R)` over `R` determined by a central
element `s ∈ Subring.center R`. -/
abbrev KrylovMatrixRing (R : Type*) [Ring R] (s : R) (hs : s ∈ Subring.center R) : Type _ :=
  (krylovMoritaPairing s hs).MatrixRing

/-- Top-left `(1, 1)` entry of a product in `KrylovMatrixRing R s hs`. -/
theorem krylovMatrixRing_mul_tl {R : Type*} [Ring R] {s : R} {hs : s ∈ Subring.center R}
    (u v : KrylovMatrixRing R s hs) : (u * v).tl = u.tl * v.tl + s * u.tr * v.bl := rfl

/-- Top-right `(1, 2)` entry of a product in `KrylovMatrixRing R s hs`. -/
theorem krylovMatrixRing_mul_tr {R : Type*} [Ring R] {s : R} {hs : s ∈ Subring.center R}
    (u v : KrylovMatrixRing R s hs) : (u * v).tr = u.tl * v.tr + u.tr * v.br := rfl

/-- Bottom-left `(2, 1)` entry of a product in `KrylovMatrixRing R s hs`. -/
theorem krylovMatrixRing_mul_bl {R : Type*} [Ring R] {s : R} {hs : s ∈ Subring.center R}
    (u v : KrylovMatrixRing R s hs) : (u * v).bl = u.bl * v.tl + u.br * v.bl := rfl

/-- Bottom-right `(2, 2)` entry of a product in `KrylovMatrixRing R s hs`. -/
theorem krylovMatrixRing_mul_br {R : Type*} [Ring R] {s : R} {hs : s ∈ Subring.center R}
    (u v : KrylovMatrixRing R s hs) : (u * v).br = s * u.bl * v.tr + u.br * v.br := rfl

/-- The first trace ideal of `krylovMoritaPairing s hs` is `TwoSidedIdeal.span {s}`. -/
@[simp, grind =]
theorem fstTraceIdeal_krylovMoritaPairing {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) :
    (krylovMoritaPairing s hs).fstTraceIdeal = TwoSidedIdeal.span {s} := by
  refine le_antisymm ?_ ?_
  · rw [Algebra.MoritaPairing.fstTraceIdeal_def, TwoSidedIdeal.span_le]
    rintro _ ⟨p, q, rfl⟩
    change s * p * q ∈ TwoSidedIdeal.span ({s} : Set R)
    rw [mul_assoc]
    exact (TwoSidedIdeal.span {s}).mul_mem_right s (p * q) (TwoSidedIdeal.subset_span rfl)
  · rw [TwoSidedIdeal.span_le]
    intro x hx
    have hx' : (krylovMoritaPairing s hs).fstPairing 1 1 = x := by
      simp [Set.mem_singleton_iff.mp hx]
    rw [← hx']
    exact (krylovMoritaPairing s hs).fstPairing_mem_fstTraceIdeal 1 1

/-- The second trace ideal of `krylovMoritaPairing s hs` is `TwoSidedIdeal.span {s}`. -/
@[simp, grind =]
theorem sndTraceIdeal_krylovMoritaPairing {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) :
    (krylovMoritaPairing s hs).sndTraceIdeal = TwoSidedIdeal.span {s} := by
  have hsymm : (krylovMoritaPairing s hs).symm = krylovMoritaPairing s hs := by ext x y <;> simp
  rw [← (krylovMoritaPairing s hs).symm_fstTraceIdeal, hsymm, fstTraceIdeal_krylovMoritaPairing]

/-- Powers of the principal two-sided ideal generated by a central element `s ∈ Subring.center R`
satisfy `(span {s}) ^ k = span {s ^ k}`. -/
theorem span_singleton_center_pow {R : Type*} [Ring R] {s : R} (hs : s ∈ Subring.center R) :
    ∀ k : ℕ, TwoSidedIdeal.span ({s} : Set R) ^ k = TwoSidedIdeal.span {s ^ k}
  | 0 => by
    rw [pow_zero, pow_zero, TwoSidedIdeal.one_eq_top]
    exact (TwoSidedIdeal.eq_top _ (TwoSidedIdeal.subset_span rfl)).symm
  | k + 1 => by
    rw [pow_succ, span_singleton_center_pow hs k, TwoSidedIdeal.span_singleton_mul_span_singleton]
    refine le_antisymm ?_ ?_
    · rw [TwoSidedIdeal.span_le]
      rintro _ ⟨r, rfl⟩; dsimp only
      have heq : s ^ k * r * s = s ^ (k + 1) * r := by
        rw [mul_assoc, Subring.mem_center_iff.mp hs r, ← mul_assoc, ← pow_succ]
      rw [heq]
      exact (TwoSidedIdeal.span {s ^ (k + 1)}).mul_mem_right _ r (TwoSidedIdeal.subset_span rfl)
    · rw [TwoSidedIdeal.span_le]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]
      exact TwoSidedIdeal.subset_span ⟨1, by dsimp only; rw [mul_one, ← pow_succ]⟩

/-- The first trace ideal of `krylovMoritaPairing s hs` is nilpotent iff `s` is nilpotent. -/
theorem isNilpotent_fstTraceIdeal_krylovMoritaPairing_iff {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) :
    IsNilpotent (krylovMoritaPairing s hs).fstTraceIdeal ↔ IsNilpotent s := by
  rw [fstTraceIdeal_krylovMoritaPairing]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have hmem : s ^ k ∈ TwoSidedIdeal.span ({s} : Set R) ^ k :=
      TwoSidedIdeal.pow_mem_pow (TwoSidedIdeal.subset_span rfl) k
    rwa [hk, TwoSidedIdeal.zero_eq_bot, TwoSidedIdeal.mem_bot] at hmem
  · rw [span_singleton_center_pow hs k, hk, TwoSidedIdeal.zero_eq_bot, le_bot_iff.symm,
      TwoSidedIdeal.span_le]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact TwoSidedIdeal.zero_mem ⊥

/-- The second trace ideal of `krylovMoritaPairing s hs` is nilpotent iff `s` is nilpotent. -/
theorem isNilpotent_sndTraceIdeal_krylovMoritaPairing_iff {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) :
    IsNilpotent (krylovMoritaPairing s hs).sndTraceIdeal ↔ IsNilpotent s := by
  rw [sndTraceIdeal_krylovMoritaPairing, ← fstTraceIdeal_krylovMoritaPairing s hs]
  exact isNilpotent_fstTraceIdeal_krylovMoritaPairing_iff s hs

/-- When `s ∈ Subring.center R` is nilpotent, `KrylovMatrixRing R s hs` is GWNC iff `R × R` is. -/
theorem isGWNCRing_krylovMatrixRing_iff_prod {R : Type*} [Ring R] (s : R)
    (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) :
    IsGWNCRing (KrylovMatrixRing R s hs) ↔ IsGWNCRing (R × R) :=
  isGWNCRing_moritaMatrixRing_iff_prod (krylovMoritaPairing s hs)
    ((isNilpotent_fstTraceIdeal_krylovMoritaPairing_iff s hs).mpr hsnil)
    ((isNilpotent_sndTraceIdeal_krylovMoritaPairing_iff s hs).mpr hsnil)

/-- If `s ∈ Subring.center R` is nilpotent and `KrylovMatrixRing R s hs` is GWNC, then `R` is a
weakly nil-clean ring. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_krylovMatrixRing {R : Type*} [Ring R] {s : R}
    (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) [IsGWNCRing (KrylovMatrixRing R s hs)] :
    IsWeaklyNilCleanRing R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact inferInstance
  · exact (isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing (krylovMoritaPairing s hs)
      ((isNilpotent_fstTraceIdeal_krylovMoritaPairing_iff s hs).mpr hsnil)
      ((isNilpotent_sndTraceIdeal_krylovMoritaPairing_iff s hs).mpr hsnil)).1

/-- If `s ∈ Subring.center R` is nilpotent and `R` is nil-clean, then `KrylovMatrixRing R s hs` is
GWNC. -/
theorem isGWNCRing_krylovMatrixRing_of_isNilCleanRing {R : Type*} [Ring R] {s : R}
    (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) [hnc : Ring.IsNilCleanRing R] :
    IsGWNCRing (KrylovMatrixRing R s hs) :=
  isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or (krylovMoritaPairing s hs)
    ((isNilpotent_fstTraceIdeal_krylovMoritaPairing_iff s hs).mpr hsnil)
    ((isNilpotent_sndTraceIdeal_krylovMoritaPairing_iff s hs).mpr hsnil)
    (Or.inl ⟨hnc, inferInstance⟩)

end KrylovMatrixRing

/-! ### 4. Tang–Zhou Formal Matrix Rings `\mathrm{M}_n(R; s)` -/

section TangZhouMatrixRing

/-- The Tang–Zhou Kronecker exponent `1 + \delta_{ij} - \delta_{ik} - \delta_{kj}`. -/
def tangZhouExp {n : ℕ} (i k j : Fin n) : ℕ :=
  if i = k ∨ k = j then 0 else if i = j then 2 else 1

/-- Definitional unfolding of `tangZhouExp`. -/
theorem tangZhouExp_def {n : ℕ} (i k j : Fin n) :
    tangZhouExp i k j = if i = k ∨ k = j then 0 else if i = j then 2 else 1 := rfl

/-- `tangZhouExp i i j = 0` when the left and middle indices coincide. -/
@[simp, grind =] theorem tangZhouExp_self_left {n : ℕ} (i j : Fin n) : tangZhouExp i i j = 0 := by
  simp [tangZhouExp]

/-- `tangZhouExp i j j = 0` when the middle and right indices coincide. -/
@[simp, grind =] theorem tangZhouExp_self_right {n : ℕ} (i j : Fin n) : tangZhouExp i j j = 0 := by
  simp [tangZhouExp]

/-- Diagonal-outer evaluation `tangZhouExp i k i = 2` when `k ≠ i`. -/
theorem tangZhouExp_self_outer_of_ne {n : ℕ} {i k : Fin n} (hk : i ≠ k) :
    tangZhouExp i k i = 2 := by simp [tangZhouExp, hk, hk.symm]

/-- Positive lower bound `1 ≤ tangZhouExp i k j` whenever `i ≠ k` and `k ≠ j`. -/
theorem one_le_tangZhouExp_of_ne {n : ℕ} {i k j : Fin n} (hik : i ≠ k) (hkj : k ≠ j) :
    1 ≤ tangZhouExp i k j := by
  rw [tangZhouExp_def]
  split_ifs with h1
  · exact h1.elim (absurd · hik) (absurd · hkj)
  · omega
  · omega

/-- Kronecker-delta identity `(tangZhouExp i k j : ℤ) = 1 + δ_{ij} - δ_{ik} - δ_{kj}`. -/
@[simp]
theorem tangZhouExp_intCast {n : ℕ} (i k j : Fin n) :
    (tangZhouExp i k j : ℤ) =
      1 + (if i = j then 1 else 0) - (if i = k then 1 else 0) - (if k = j then 1 else 0) := by
  rw [tangZhouExp_def]
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne i j with rfl | hij <;> simp [*]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hik]
    · rcases eq_or_ne i j with rfl | hij
      · simp [hik, hik.symm]
      · simp [hik, hkj, hij]

/-- Associativity cocycle identity
`tangZhouExp i k l + tangZhouExp i l j = tangZhouExp i k j + tangZhouExp k l j`. -/
theorem tangZhouExp_assoc {n : ℕ} (i k l j : Fin n) :
    tangZhouExp i k l + tangZhouExp i l j = tangZhouExp i k j + tangZhouExp k l j := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [tangZhouExp_intCast, tangZhouExp_intCast, tangZhouExp_intCast, tangZhouExp_intCast]
  ring

/-- The Tang–Zhou `n × n` formal matrix carrier `\mathrm{M}_n(R; s)`. -/
@[ext]
structure TangZhouMatrixRing (n : ℕ) (R : Type*) (s : R) where
  /-- The `(i, j)` matrix entry in `R`. -/
  entry : Fin n → Fin n → R

namespace TangZhouMatrixRing

variable {n : ℕ} {R : Type*} {s : R}

/-- Zero matrix in `TangZhouMatrixRing n R s`. -/
instance instZero [Zero R] : Zero (TangZhouMatrixRing n R s) := ⟨⟨fun _ _ ↦ 0⟩⟩
/-- Inhabited instance on `TangZhouMatrixRing n R s`. -/
instance instInhabited [Zero R] : Inhabited (TangZhouMatrixRing n R s) := ⟨0⟩
/-- Kronecker-delta identity matrix in `TangZhouMatrixRing n R s`. -/
instance instOne [Zero R] [One R] : One (TangZhouMatrixRing n R s) :=
  ⟨⟨fun i j ↦ if i = j then 1 else 0⟩⟩
/-- Entrywise addition on `TangZhouMatrixRing n R s`. -/
instance instAdd [Add R] : Add (TangZhouMatrixRing n R s) :=
  ⟨fun X Y ↦ ⟨fun i j ↦ X.entry i j + Y.entry i j⟩⟩
/-- Entrywise negation on `TangZhouMatrixRing n R s`. -/
instance instNeg [Neg R] : Neg (TangZhouMatrixRing n R s) := ⟨fun X ↦ ⟨fun i j ↦ -X.entry i j⟩⟩
/-- Entrywise subtraction on `TangZhouMatrixRing n R s`. -/
instance instSub [Sub R] : Sub (TangZhouMatrixRing n R s) :=
  ⟨fun X Y ↦ ⟨fun i j ↦ X.entry i j - Y.entry i j⟩⟩
/-- Diagonal natural-number cast on `TangZhouMatrixRing n R s`. -/
instance instNatCast [Zero R] [NatCast R] : NatCast (TangZhouMatrixRing n R s) :=
  ⟨fun m ↦ ⟨fun i j ↦ if i = j then (m : R) else 0⟩⟩
/-- Diagonal integer cast on `TangZhouMatrixRing n R s`. -/
instance instIntCast [Zero R] [IntCast R] : IntCast (TangZhouMatrixRing n R s) :=
  ⟨fun m ↦ ⟨fun i j ↦ if i = j then (m : R) else 0⟩⟩
/-- Tang–Zhou deformed matrix multiplication. -/
instance instMul [Ring R] : Mul (TangZhouMatrixRing n R s) :=
  ⟨fun X Y ↦ ⟨fun i j ↦ ∑ k : Fin n, s ^ tangZhouExp i k j * X.entry i k * Y.entry k j⟩⟩

/-- Entry of `0 : TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem zero_entry [Zero R] (i j : Fin n) :
    (0 : TangZhouMatrixRing n R s).entry i j = 0 := rfl
/-- Entry of `1 : TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem one_entry [Zero R] [One R] (i j : Fin n) :
    (1 : TangZhouMatrixRing n R s).entry i j = if i = j then 1 else 0 := rfl
/-- Entry of a sum in `TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem add_entry [Add R] (X Y : TangZhouMatrixRing n R s) (i j : Fin n) :
    (X + Y).entry i j = X.entry i j + Y.entry i j := rfl
/-- Entry of a negation in `TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem neg_entry [Neg R] (X : TangZhouMatrixRing n R s) (i j : Fin n) :
    (-X).entry i j = -X.entry i j := rfl
/-- Entry of a difference in `TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem sub_entry [Sub R] (X Y : TangZhouMatrixRing n R s) (i j : Fin n) :
    (X - Y).entry i j = X.entry i j - Y.entry i j := rfl
/-- Entry of a natural-number cast in `TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem natCast_entry [Zero R] [NatCast R] (m : ℕ) (i j : Fin n) :
    (m : TangZhouMatrixRing n R s).entry i j = if i = j then (m : R) else 0 := rfl
/-- Entry of an integer cast in `TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem intCast_entry [Zero R] [IntCast R] (m : ℤ) (i j : Fin n) :
    (m : TangZhouMatrixRing n R s).entry i j = if i = j then (m : R) else 0 := rfl
/-- Entry of a product in `TangZhouMatrixRing n R s`. -/
@[simp, grind =] theorem mul_entry [Ring R] (X Y : TangZhouMatrixRing n R s) (i j : Fin n) :
    (X * Y).entry i j = ∑ k : Fin n, s ^ tangZhouExp i k j * X.entry i k * Y.entry k j := rfl

/-- Entrywise additive commutative group structure on `TangZhouMatrixRing n R s`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (TangZhouMatrixRing n R s) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul m X := ⟨fun i j ↦ m • X.entry i j⟩
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ m _ := by ext; exact succ_nsmul _ m
  zsmul m X := ⟨fun i j ↦ m • X.entry i j⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' m _ := by ext; exact SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m _ := by ext; exact SubNegMonoid.zsmul_neg' m _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Unital non-associative ring structure on `TangZhouMatrixRing n R s` over any `[Ring R]`. -/
instance instNonAssocRing [Ring R] : NonAssocRing (TangZhouMatrixRing n R s) where
  left_distrib X Y Z := by
    ext i j; simp only [mul_entry, add_entry, mul_add, Finset.sum_add_distrib]
  right_distrib X Y Z := by
    ext i j; simp only [mul_entry, add_entry, mul_add, add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  one_mul X := by
    ext i j; rw [mul_entry, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  mul_one X := by
    ext i j; rw [mul_entry, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  natCast_zero := by ext; simp
  natCast_succ m := by ext i j; simp only [natCast_entry, add_entry, one_entry]; split_ifs <;> simp
  intCast_ofNat m := by ext i j; simp only [intCast_entry, natCast_entry]; split_ifs <;> simp
  intCast_negSucc m := by
    ext i j; simp only [intCast_entry, neg_entry, natCast_entry]
    split_ifs <;> simp [Int.negSucc_eq]

/-- Associative unital ring structure on `TangZhouMatrixRing n R s` for any `[Ring R]` and central
multiplier `hs : s ∈ Subring.center R`. -/
@[instance_reducible]
def ring [Ring R] (hs : s ∈ Subring.center R) : Ring (TangZhouMatrixRing n R s) where
  __ := instNonAssocRing
  npow := npowRec
  mul_assoc X Y Z := by
    have hs_pow : ∀ (e : ℕ) (r : R), r * s ^ e = s ^ e * r := fun e r ↦
      (Commute.pow_right (Subring.mem_center_iff.mp hs r) e).eq
    ext i j
    simp only [mul_entry, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 : s ^ tangZhouExp i l j * (s ^ tangZhouExp i k l * X.entry i k * Y.entry k l) *
        Z.entry l j =
        s ^ (tangZhouExp i k l + tangZhouExp i l j) * X.entry i k * Y.entry k l * Z.entry l j := by
      rw [add_comm (tangZhouExp i k l), pow_add]; simp only [mul_assoc]
    have h2 : s ^ tangZhouExp i k j * X.entry i k *
        (s ^ tangZhouExp k l j * Y.entry k l * Z.entry l j) =
        s ^ (tangZhouExp i k j + tangZhouExp k l j) * X.entry i k * Y.entry k l * Z.entry l j := by
      calc s ^ tangZhouExp i k j * X.entry i k *
            (s ^ tangZhouExp k l j * Y.entry k l * Z.entry l j)
          = s ^ tangZhouExp i k j * (X.entry i k * s ^ tangZhouExp k l j) *
              Y.entry k l * Z.entry l j := by simp only [mul_assoc]
        _ = s ^ (tangZhouExp i k j + tangZhouExp k l j) * X.entry i k *
              Y.entry k l * Z.entry l j := by
            rw [hs_pow, ← mul_assoc (s ^ _) (s ^ _), ← pow_add]
    rw [h1, h2, tangZhouExp_assoc]

private instance instRingOfFact [Ring R] [Fact (s ∈ Subring.center R)] :
    Ring (TangZhouMatrixRing n R s) := ring Fact.out

/-- Automatic `Ring` instance on `TangZhouMatrixRing n R s` over any commutative ring `R`. -/
instance instRingOfCommRing [CommRing R] : Ring (TangZhouMatrixRing n R s) :=
  ring (Subring.mem_center_iff.mpr fun g ↦ mul_comm g s)

end TangZhouMatrixRing

/-- Explicit ring isomorphism `TangZhouMatrixRing 1 R s ≃+* R` (`\mathrm{M}_1(R; s) \cong R`). -/
def tangZhouOneEquiv {R : Type*} [Ring R] (s : R) : TangZhouMatrixRing 1 R s ≃+* R where
  toFun X := X.entry 0 0
  invFun r := ⟨fun _ _ ↦ r⟩
  left_inv X := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv _ := rfl
  map_mul' _ _ := by simp
  map_add' _ _ := rfl

/-- Evaluation of `tangZhouOneEquiv s` at `X` extracts `X.entry 0 0`. -/
@[simp, grind =]
theorem tangZhouOneEquiv_apply {R : Type*} [Ring R] (s : R) (X : TangZhouMatrixRing 1 R s) :
    tangZhouOneEquiv s X = X.entry 0 0 := rfl

/-- Explicit ring isomorphism
`TangZhouMatrixRing 2 R s ≃+* KrylovMatrixRing R (s ^ 2) (Subring.pow_mem _ hs 2)`
(`\mathrm{M}_2(R; s) \cong \mathrm{K}_{s^2}(R)`). -/
def tangZhouTwoEquivKrylov {R : Type*} [Ring R] (s : R) (hs : s ∈ Subring.center R) :
    TangZhouMatrixRing 2 R s ≃+* KrylovMatrixRing R (s ^ 2) (Subring.pow_mem _ hs 2) where
  toFun X := ⟨X.entry 0 0, X.entry 0 1, X.entry 1 0, X.entry 1 1⟩
  invFun Y := ⟨fun i j ↦
    if i = 0 then (if j = 0 then Y.tl else Y.tr) else (if j = 0 then Y.bl else Y.br)⟩
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv _ := by ext <;> simp
  map_mul' X Y := by
    have h01 : tangZhouExp (0 : Fin 2) 1 0 = 2 := tangZhouExp_self_outer_of_ne (by decide)
    have h10 : tangZhouExp (1 : Fin 2) 0 1 = 2 := tangZhouExp_self_outer_of_ne (by decide)
    ext <;> simp [Fin.sum_univ_two, h01, h10]
  map_add' _ _ := by ext <;> rfl

/-- Evaluation of `tangZhouTwoEquivKrylov s hs`. -/
@[simp, grind =]
theorem tangZhouTwoEquivKrylov_apply {R : Type*} [Ring R] (s : R) (hs : s ∈ Subring.center R)
    (X : TangZhouMatrixRing 2 R s) :
    tangZhouTwoEquivKrylov s hs X = ⟨X.entry 0 0, X.entry 0 1, X.entry 1 0, X.entry 1 1⟩ := rfl

private def tangZhouDiagSubring {n : ℕ} {R : Type*} [Ring R] {s : R} :
    Subring (TangZhouMatrixRing n R s) where
  carrier := {X | ∀ i j : Fin n, i ≠ j → X.entry i j = 0}
  mul_mem' {X Y} hX hY i j hij := by
    rw [TangZhouMatrixRing.mul_entry]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne i k with rfl | hik
    · rw [hY i j hij, mul_zero]
    · rw [hX i k hik, mul_zero, zero_mul]
  one_mem' i j hij := by simp [hij]
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' _ _ _ := rfl
  neg_mem' {X} hX i j hij := by simp [hX i j hij]

private def tangZhouDiagSubringEquivPi {n : ℕ} {R : Type*} [Ring R] {s : R}
    [Fact (s ∈ Subring.center R)] :
    tangZhouDiagSubring (n := n) (R := R) (s := s) ≃+* (Fin n → R) where
  toFun X i := X.1.entry i i
  invFun d := ⟨⟨fun i j ↦ if i = j then d i else 0⟩, fun i j hij ↦ by simp [hij]⟩
  left_inv X := by
    ext i j; change (if i = j then X.1.entry i i else 0) = X.1.entry i j
    split_ifs with hij; · subst hij; rfl
    · exact (X.2 i j hij).symm
  right_inv d := funext fun i ↦ by simp
  map_mul' X Y := funext fun i ↦ by
    change (X.1 * Y.1).entry i i = X.1.entry i i * Y.1.entry i i
    rw [TangZhouMatrixRing.mul_entry, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; rw [X.2 i k hk.symm, mul_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' _ _ := rfl

private theorem exists_pow_mul_sum {R : Type*} [Ring R] {s : R} {m : ℕ} {ι : Type*}
    (u : Finset ι) (f : ι → R) (hf : ∀ k ∈ u, ∃ t : R, f k = s ^ m * t) :
    ∃ t : R, ∑ k ∈ u, f k = s ^ m * t := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨0, (mul_zero _).symm⟩
  | insert a u ha ih =>
    obtain ⟨t₁, ht₁⟩ := hf a (Finset.mem_insert_self a u)
    obtain ⟨t₂, ht₂⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact ⟨t₁ + t₂, by rw [Finset.sum_insert ha, ht₁, ht₂, mul_add]⟩

private def tangZhouOffDiagIdeal {n : ℕ} {R : Type*} [Ring R] {s : R}
    [Fact (s ∈ Subring.center R)] : Ideal (TangZhouMatrixRing n R s) where
  carrier := {X | ∀ i : Fin n, ∃ t : R, X.entry i i = s * t}
  add_mem' {X Y} hX hY i := by
    obtain ⟨t₁, ht₁⟩ := hX i; obtain ⟨t₂, ht₂⟩ := hY i
    exact ⟨t₁ + t₂, by rw [TangZhouMatrixRing.add_entry, ht₁, ht₂, mul_add]⟩
  zero_mem' _ := ⟨0, (mul_zero s).symm⟩
  smul_mem' A {X} hX i := by
    have hs : s ∈ Subring.center R := Fact.out
    change ∃ t : R, (A * X).entry i i = s * t
    rw [TangZhouMatrixRing.mul_entry]
    simpa only [pow_one] using exists_pow_mul_sum (m := 1) Finset.univ
      (fun k ↦ s ^ tangZhouExp i k i * A.entry i k * X.entry k i) fun k _ ↦ by
        rcases eq_or_ne i k with rfl | hik
        · obtain ⟨t, ht⟩ := hX i
          refine ⟨A.entry i i * t, ?_⟩
          rw [tangZhouExp_self_left, pow_zero, one_mul, ht, ← mul_assoc,
            Subring.mem_center_iff.mp hs _, mul_assoc, pow_one]
        · rw [tangZhouExp_self_outer_of_ne hik, sq, pow_one]
          exact ⟨s * A.entry i k * X.entry k i, by simp only [mul_assoc]⟩

private instance instIsTwoSidedTangZhouOffDiagIdeal {n : ℕ} {R : Type*} [Ring R] {s : R}
    [Fact (s ∈ Subring.center R)] :
    (tangZhouOffDiagIdeal (n := n) (R := R) (s := s)).IsTwoSided where
  mul_mem_of_left {X} A hX i := by
    change ∃ t : R, (X * A).entry i i = s * t
    rw [TangZhouMatrixRing.mul_entry]
    simpa only [pow_one] using exists_pow_mul_sum (m := 1) Finset.univ
      (fun k ↦ s ^ tangZhouExp i k i * X.entry i k * A.entry k i) fun k _ ↦ by
        rcases eq_or_ne i k with rfl | hik
        · obtain ⟨t, ht⟩ := hX i
          exact ⟨t * A.entry i i, by
            rw [tangZhouExp_self_left, pow_zero, one_mul, ht, mul_assoc, pow_one]⟩
        · rw [tangZhouExp_self_outer_of_ne hik, sq, pow_one]
          exact ⟨s * X.entry i k * A.entry k i, by simp only [mul_assoc]⟩

private theorem mul_mem_tangZhouOffDiagIdeal_entry {n : ℕ} {R : Type*} [Ring R] {s : R}
    [Fact (s ∈ Subring.center R)] {X Y : TangZhouMatrixRing n R s}
    (hX : X ∈ tangZhouOffDiagIdeal) (hY : Y ∈ tangZhouOffDiagIdeal) (i j : Fin n) :
    ∃ t : R, (X * Y).entry i j = s * t := by
  have hs : s ∈ Subring.center R := Fact.out
  rw [TangZhouMatrixRing.mul_entry]
  simpa only [pow_one] using exists_pow_mul_sum (m := 1) Finset.univ
    (fun k ↦ s ^ tangZhouExp i k j * X.entry i k * Y.entry k j) fun k _ ↦ by
      rcases eq_or_ne i k with rfl | hik
      · obtain ⟨t, ht⟩ := hX i
        exact ⟨t * Y.entry i j, by
          rw [tangZhouExp_self_left, pow_zero, one_mul, ht, mul_assoc, pow_one]⟩
      · rcases eq_or_ne k j with rfl | hkj
        · obtain ⟨t, ht⟩ := hY k
          refine ⟨X.entry i k * t, ?_⟩
          rw [tangZhouExp_self_right, pow_zero, one_mul, ht, ← mul_assoc,
            Subring.mem_center_iff.mp hs _, mul_assoc, pow_one]
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (one_le_tangZhouExp_of_ne hik hkj)
          exact ⟨s ^ d * X.entry i k * Y.entry k j, by rw [hd, pow_add, pow_one]; simp [mul_assoc]⟩

private theorem pow_two_mul_tangZhouOffDiagIdeal_entry {n : ℕ} {R : Type*} [Ring R] {s : R}
    [Fact (s ∈ Subring.center R)] {X : TangZhouMatrixRing n R s}
    (hX : X ∈ tangZhouOffDiagIdeal) :
    ∀ (m : ℕ) (i j : Fin n), ∃ t : R, (X ^ (2 * m)).entry i j = s ^ m * t
  | 0, i, j => ⟨(1 : TangZhouMatrixRing n R s).entry i j, by simp⟩
  | m + 1, i, j => by
    have hs : s ∈ Subring.center R := Fact.out
    rw [Nat.mul_succ, pow_add, sq, TangZhouMatrixRing.mul_entry]
    refine exists_pow_mul_sum Finset.univ _ fun k _ ↦ ?_
    obtain ⟨t₁, ht₁⟩ := pow_two_mul_tangZhouOffDiagIdeal_entry hX m i k
    obtain ⟨t₂, ht₂⟩ := mul_mem_tangZhouOffDiagIdeal_entry hX hX k j
    have hcomm1 : s ^ tangZhouExp i k j * s ^ m = s ^ m * s ^ tangZhouExp i k j := by
      rw [← pow_add, ← pow_add, add_comm]
    refine ⟨s ^ tangZhouExp i k j * t₁ * t₂, ?_⟩
    calc s ^ tangZhouExp i k j * (X ^ (2 * m)).entry i k * (X * X).entry k j
        = (s ^ tangZhouExp i k j * s ^ m) * t₁ * (s * t₂) := by
          rw [ht₁, ht₂]; simp only [mul_assoc]
      _ = s ^ m * ((s ^ tangZhouExp i k j * t₁) * s) * t₂ := by
          rw [hcomm1]; simp only [mul_assoc]
      _ = s ^ (m + 1) * (s ^ tangZhouExp i k j * t₁ * t₂) := by
          rw [Subring.mem_center_iff.mp hs (s ^ tangZhouExp i k j * t₁), ← mul_assoc (s ^ m) s,
            ← pow_succ]
          simp only [mul_assoc]

/-- For any `n : ℕ` and nilpotent central element `s ∈ Subring.center R`, the Tang–Zhou formal
matrix ring `TangZhouMatrixRing n R s` is GWNC if and only if `Fin n → R` is GWNC. -/
theorem isGWNCRing_tangZhouMatrixRing_iff_pi {n : ℕ} {R : Type*} [Ring R] {s : R}
    (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) :
    @IsGWNCRing (TangZhouMatrixRing n R s) (TangZhouMatrixRing.ring hs) ↔
      IsGWNCRing (Fin n → R) := by
  have : Fact (s ∈ Subring.center R) := ⟨hs⟩
  have hnil : ∀ X ∈ tangZhouOffDiagIdeal (n := n) (R := R) (s := s), IsNilpotent X := by
    obtain ⟨m, hm⟩ := hsnil; intro X hX; refine ⟨2 * m, ?_⟩; ext i j
    obtain ⟨t, ht⟩ := pow_two_mul_tangZhouOffDiagIdeal_entry hX m i j
    rw [ht, hm, zero_mul, TangZhouMatrixRing.zero_entry]
  have hsum : ∀ A : TangZhouMatrixRing n R s,
      ∃ d ∈ tangZhouDiagSubring, ∃ k ∈ tangZhouOffDiagIdeal, A = d + k := fun A ↦
    ⟨⟨fun i j ↦ if i = j then A.entry i j else 0⟩, fun i j hij ↦ by simp [hij],
      ⟨fun i j ↦ if i = j then 0 else A.entry i j⟩, fun _ ↦ ⟨0, by simp⟩,
      by ext i j; simp only [TangZhouMatrixRing.add_entry]; split_ifs <;> simp⟩
  exact (isGWNCRing_subring_iff_of_sup_isNil tangZhouDiagSubring tangZhouOffDiagIdeal hnil
    hsum).symm.trans (isGWNCRing_iff_of_ringEquiv tangZhouDiagSubringEquivPi)

/-- If `2 ≤ n`, `s ∈ Subring.center R` is nilpotent, and `TangZhouMatrixRing n R s` is GWNC, then
`R` is weakly nil-clean. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_tangZhouMatrixRing {n : ℕ} (hn : 2 ≤ n) {R : Type*}
    [Ring R] {s : R} (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s)
    (hgwnc : @IsGWNCRing (TangZhouMatrixRing n R s) (TangZhouMatrixRing.ring hs)) :
    IsWeaklyNilCleanRing R := by
  have hpi : IsGWNCRing (Fin n → R) := (isGWNCRing_tangZhouMatrixRing_iff_pi hs hsnil).mp hgwnc
  rcases subsingleton_or_nontrivial R with _ | _
  · exact inferInstance
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
    let splitEquiv : (Fin n → R) ≃+* R × (∀ j : {j : Fin n // j ≠ i₀}, R) :=
      { toFun := fun x ↦ (x i₀, fun j ↦ x j.1)
        invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        left_inv := fun x ↦ funext fun i ↦ by dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun p ↦ Prod.ext (by dsimp only; simp)
          (funext fun j ↦ by dsimp only; simp [j.2])
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hnt_rest : Nontrivial (∀ j : {j : Fin n // j ≠ i₀}, R) :=
      ⟨⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h ⟨i₁, hi⟩)⟩⟩
    have hprod : IsGWNCRing (R × ∀ j : {j : Fin n // j ≠ i₀}, R) :=
      (isGWNCRing_iff_of_ringEquiv splitEquiv).mp hpi
    exact (@isWeaklyNilCleanRing_of_isGWNCRing_prod R (∀ j : {j : Fin n // j ≠ i₀}, R)
      _ _ _ hnt_rest hprod).1

/-- For any `n : ℕ`, if `s ∈ Subring.center R` is nilpotent and `R` is nil-clean, then
`TangZhouMatrixRing n R s` is GWNC. -/
theorem isGWNCRing_tangZhouMatrixRing_of_isNilCleanRing {n : ℕ} {R : Type*} [Ring R] {s : R}
    (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) [Ring.IsNilCleanRing R] :
    @IsGWNCRing (TangZhouMatrixRing n R s) (TangZhouMatrixRing.ring hs) := by
  have : Ring.IsNilCleanRing (Fin n → R) := Ring.instIsNilCleanRingPi
  exact (isGWNCRing_tangZhouMatrixRing_iff_pi hs hsnil).mpr inferInstance

/-- For `3 ≤ n` and nilpotent central `s ∈ Subring.center R`, `TangZhouMatrixRing n R s` is GWNC
if and only if `R` is nil-clean. -/
theorem isGWNCRing_tangZhouMatrixRing_iff_isNilCleanRing {n : ℕ} (hn : 3 ≤ n) {R : Type*} [Ring R]
    {s : R} (hs : s ∈ Subring.center R) (hsnil : IsNilpotent s) :
    @IsGWNCRing (TangZhouMatrixRing n R s) (TangZhouMatrixRing.ring hs) ↔
      Ring.IsNilCleanRing R :=
  (isGWNCRing_tangZhouMatrixRing_iff_pi hs hsnil).trans ((isGWNCRing_fin_pi_tfae hn R).out 1 3)

end TangZhouMatrixRing

/-! ### 5. Trivial Morita Contexts and Trivial Square-Zero Extensions -/

section TrivialMoritaContexts

/-- Characterization of vanishing first trace ideal: `C.fstTraceIdeal = ⊥ ↔ C.fstPairing = 0`. -/
@[scoped simp, scoped grind =]
theorem fstTraceIdeal_eq_bot_iff {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) : C.fstTraceIdeal = ⊥ ↔ C.fstPairing = 0 := by
  refine ⟨fun hbot ↦ LinearMap.ext₂ fun p q ↦ ?_, fun h0 ↦ ?_⟩
  · have hmem := C.fstPairing_mem_fstTraceIdeal p q; rwa [hbot, TwoSidedIdeal.mem_bot] at hmem
  · rw [Algebra.MoritaPairing.fstTraceIdeal_def, h0, le_bot_iff.symm, TwoSidedIdeal.span_le]
    rintro _ ⟨_, _, rfl⟩; exact TwoSidedIdeal.zero_mem ⊥

/-- Characterization of vanishing second trace ideal: `C.sndTraceIdeal = ⊥ ↔ C.sndPairing = 0`. -/
@[scoped simp, scoped grind =]
theorem sndTraceIdeal_eq_bot_iff {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing R₀ A B M N) : C.sndTraceIdeal = ⊥ ↔ C.sndPairing = 0 := by
  rw [← C.symm_fstTraceIdeal, ← C.symm_fstPairing]; exact fstTraceIdeal_eq_bot_iff C.symm

/-- The trivial `R₀`-linear Morita pairing on `(A, B, M, N)` with zero context pairings. -/
def trivialMoritaPairing (R₀ A B M N : Type*) [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B]
    [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N] :
    Algebra.MoritaPairing R₀ A B M N where
  fstPairing := 0
  sndPairing := 0
  fstPairing_smul_left _ _ _ := by simp
  fstPairing_smul_right _ _ _ := by simp
  fstPairing_balance _ _ _ := by simp
  sndPairing_smul_left _ _ _ := by simp
  sndPairing_smul_right _ _ _ := by simp
  sndPairing_balance _ _ _ := by simp
  fstPairing_smul_eq_sndPairing _ _ _ := by simp
  sndPairing_smul_eq_fstPairing _ _ _ := by simp

/-- The first pairing of `trivialMoritaPairing` is `0`. -/
@[simp, grind =]
theorem trivialMoritaPairing_fstPairing (R₀ A B M N : Type*) [CommSemiring R₀] [Ring A]
    [Algebra R₀ A] [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M]
    [Module Bᵐᵒᵖ M] [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N] :
    (trivialMoritaPairing R₀ A B M N).fstPairing = 0 := rfl

/-- The second pairing of `trivialMoritaPairing` is `0`. -/
@[simp, grind =]
theorem trivialMoritaPairing_sndPairing (R₀ A B M N : Type*) [CommSemiring R₀] [Ring A]
    [Algebra R₀ A] [Ring B] [Algebra R₀ B] [AddCommGroup M] [Module R₀ M] [Module A M]
    [Module Bᵐᵒᵖ M] [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N] :
    (trivialMoritaPairing R₀ A B M N).sndPairing = 0 := rfl

/-- Direct-sum `(A × B, A × B)`-bimodule carrier `M ⊕ N` attached to an `(A, B)`-bimodule `M` and a
`(B, A)`-bimodule `N`, with `(a, b) • ⟨m, n⟩ = ⟨a • m, b • n⟩` and
`op (a, b) • ⟨m, n⟩ = ⟨op b • m, op a • n⟩`. -/
@[ext]
structure TrivialMoritaBimodule (M N : Type*) where
  /-- First direct-summand component in `M`. -/
  fst : M
  /-- Second direct-summand component in `N`. -/
  snd : N

namespace TrivialMoritaBimodule

variable {A B M N : Type*}

/-- Zero element of `TrivialMoritaBimodule M N`. -/
instance instZero [Zero M] [Zero N] : Zero (TrivialMoritaBimodule M N) := ⟨⟨0, 0⟩⟩
/-- Inhabited instance on `TrivialMoritaBimodule M N`. -/
instance instInhabited [Zero M] [Zero N] : Inhabited (TrivialMoritaBimodule M N) := ⟨0⟩
/-- Componentwise addition on `TrivialMoritaBimodule M N`. -/
instance instAdd [Add M] [Add N] : Add (TrivialMoritaBimodule M N) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
/-- Componentwise negation on `TrivialMoritaBimodule M N`. -/
instance instNeg [Neg M] [Neg N] : Neg (TrivialMoritaBimodule M N) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
/-- Componentwise subtraction on `TrivialMoritaBimodule M N`. -/
instance instSub [Sub M] [Sub N] : Sub (TrivialMoritaBimodule M N) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Additive commutative group structure on `TrivialMoritaBimodule M N`. -/
instance instAddCommGroup [AddCommGroup M] [AddCommGroup N] :
    AddCommGroup (TrivialMoritaBimodule M N) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul m x := ⟨m • x.fst, m • x.snd⟩
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ m _ := by ext <;> exact succ_nsmul _ m
  zsmul m x := ⟨m • x.fst, m • x.snd⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' m _ := by ext <;> exact SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m _ := by ext <;> exact SubNegMonoid.zsmul_neg' m _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Additive equivalence `TrivialMoritaBimodule M N ≃+ M × N`. -/
def addEquivProd [AddCommGroup M] [AddCommGroup N] : TrivialMoritaBimodule M N ≃+ M × N :=
  ⟨⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Left `(A × B)`-action `(a, b) • ⟨m, n⟩ = ⟨a • m, b • n⟩` on `TrivialMoritaBimodule M N`. -/
instance instLeftModule [Semiring A] [Semiring B] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module B N] : Module (A × B) (TrivialMoritaBimodule M N) where
  smul p x := ⟨p.1 • x.fst, p.2 • x.snd⟩
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul _ _

/-- Twisted right `(A × B)`-action `op (a, b) • ⟨m, n⟩ = ⟨op b • m, op a • n⟩` on
`TrivialMoritaBimodule M N`. -/
instance instRightModule [Semiring A] [Semiring B] [AddCommGroup M] [AddCommGroup N]
    [Module Bᵐᵒᵖ M] [Module Aᵐᵒᵖ N] : Module (A × B)ᵐᵒᵖ (TrivialMoritaBimodule M N) where
  smul p x := ⟨op p.unop.2 • x.fst, op p.unop.1 • x.snd⟩
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul p q x := by
    ext
    · change op (q.unop.2 * p.unop.2) • x.fst = op p.unop.2 • op q.unop.2 • x.fst
      rw [op_mul, mul_smul]
    · change op (q.unop.1 * p.unop.1) • x.snd = op p.unop.1 • op q.unop.1 • x.snd
      rw [op_mul, mul_smul]
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul p q x := by
    ext
    · exact add_smul (op p.unop.2) (op q.unop.2) x.fst
    · exact add_smul (op p.unop.1) (op q.unop.1) x.snd
  zero_smul _ := by ext <;> exact zero_smul _ _

/-- Bimodule compatibility `(A × B)` vs `(A × B)ᵐᵒᵖ` on `TrivialMoritaBimodule M N`. -/
instance instSMulCommClass [Semiring A] [Semiring B] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N] :
    SMulCommClass (A × B) (A × B)ᵐᵒᵖ (TrivialMoritaBimodule M N) where
  smul_comm p q x := by
    ext
    · exact smul_comm p.1 (op q.unop.2) x.fst
    · exact smul_comm p.2 (op q.unop.1) x.snd

end TrivialMoritaBimodule

section TrivialMoritaEquiv

variable {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
  [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M]
  [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N]

/-- Explicit ring isomorphism between any Morita matrix ring `C.MatrixRing` with vanishing trace
ideals (`C.fstTraceIdeal = ⊥` and `C.sndTraceIdeal = ⊥`) and the trivial square-zero extension
`TrivSqZeroExt (A × B) (TrivialMoritaBimodule M N)` (`\mathrm{T}(A \times B, M \oplus N)`). -/
def moritaMatrixRingEquivTrivSqZeroExtOfTraceEqBot (C : Algebra.MoritaPairing R₀ A B M N)
    (hfst : C.fstTraceIdeal = ⊥) (hsnd : C.sndTraceIdeal = ⊥) :
    C.MatrixRing ≃+* TrivSqZeroExt (A × B) (TrivialMoritaBimodule M N) where
  toFun X := ((X.tl, X.br), ⟨X.tr, X.bl⟩)
  invFun z := ⟨z.fst.1, z.snd.fst, z.snd.snd, z.fst.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' X Y := by
    have h01 : C.fstPairing = 0 := (fstTraceIdeal_eq_bot_iff C).mp hfst
    have h02 : C.sndPairing = 0 := (sndTraceIdeal_eq_bot_iff C).mp hsnd
    refine TrivSqZeroExt.ext (Prod.ext ?_ ?_) (TrivialMoritaBimodule.ext rfl ?_)
    · change (X * Y).tl = X.tl * Y.tl; simp [h01]
    · change (X * Y).br = X.br * Y.br; simp [h02]
    · exact add_comm (op Y.tl • X.bl) (X.br • Y.bl)
  map_add' _ _ := rfl

variable (R₀ A B M N) in
/-- Explicit ring isomorphism
`(trivialMoritaPairing R₀ A B M N).MatrixRing ≃+*
TrivSqZeroExt (A × B) (TrivialMoritaBimodule M N)`. -/
def trivialMoritaMatrixRingEquivTrivSqZeroExt :
    (trivialMoritaPairing R₀ A B M N).MatrixRing ≃+*
      TrivSqZeroExt (A × B) (TrivialMoritaBimodule M N) :=
  moritaMatrixRingEquivTrivSqZeroExtOfTraceEqBot (trivialMoritaPairing R₀ A B M N)
    (by simp) (by simp)

/-- Evaluation of `trivialMoritaMatrixRingEquivTrivSqZeroExt R₀ A B M N` on `X`. -/
@[simp, grind =]
theorem trivialMoritaMatrixRingEquivTrivSqZeroExt_apply
    (X : (trivialMoritaPairing R₀ A B M N).MatrixRing) :
    trivialMoritaMatrixRingEquivTrivSqZeroExt R₀ A B M N X = ((X.tl, X.br), ⟨X.tr, X.bl⟩) := rfl

/-- Inverse evaluation of `trivialMoritaMatrixRingEquivTrivSqZeroExt R₀ A B M N`. -/
@[simp, grind =]
theorem trivialMoritaMatrixRingEquivTrivSqZeroExt_symm_apply
    (z : TrivSqZeroExt (A × B) (TrivialMoritaBimodule M N)) :
    (trivialMoritaMatrixRingEquivTrivSqZeroExt R₀ A B M N).symm z =
      ⟨z.fst.1, z.snd.fst, z.snd.snd, z.fst.2⟩ := rfl

end TrivialMoritaEquiv

section GeneralTrivialMorita

variable {R₀ A B M N : Type*} [CommSemiring R₀] [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
  [AddCommGroup M] [Module R₀ M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup N] [Module R₀ N] [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]

private theorem isGWNCRing_trivSqZeroExt_iff_base {T P : Type*} [Ring T] [AddCommGroup P]
    [Module T P] [Module Tᵐᵒᵖ P] [SMulCommClass T Tᵐᵒᵖ P] :
    IsGWNCRing (TrivSqZeroExt T P) ↔ IsGWNCRing T := by
  let S : Subring (TrivSqZeroExt T P) := (TrivSqZeroExt.inlHom T P).range
  let K : Ideal (TrivSqZeroExt T P) :=
    { carrier := {x | x.fst = 0}
      add_mem' := fun {x y} hx hy ↦ by change x.fst + y.fst = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx ↦ by change r.fst * x.fst = 0; rw [hx, mul_zero] }
  have _ : K.IsTwoSided := ⟨fun {x} r hx ↦ by change x.fst * r.fst = 0; rw [hx, zero_mul]⟩
  have hK : ∀ x ∈ K, IsNilpotent x := fun x hx ↦
    TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.mpr (hx ▸ IsNilpotent.zero)
  have hsum : ∀ z : TrivSqZeroExt T P, ∃ s ∈ S, ∃ k ∈ K, z = s + k := fun z ↦
    ⟨TrivSqZeroExt.inl z.fst, ⟨z.fst, rfl⟩, TrivSqZeroExt.inr z.snd, rfl,
      (TrivSqZeroExt.inl_fst_add_inr_snd_eq z).symm⟩
  let heq : S ≃+* T :=
    { toFun := fun x ↦ x.1.fst
      invFun := fun t ↦ ⟨TrivSqZeroExt.inl t, t, TrivSqZeroExt.inlHom_apply T P t⟩
      left_inv := fun x ↦ by
        obtain ⟨t, ht⟩ := x.2
        apply Subtype.ext
        change TrivSqZeroExt.inl x.1.fst = x.1
        rw [← ht, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl]
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (isGWNCRing_subring_iff_of_sup_isNil S K hK hsum).symm.trans
    (isGWNCRing_iff_of_ringEquiv heq)

variable (R₀ A B M N) in
/-- `(trivialMoritaPairing R₀ A B M N).MatrixRing` is GWNC if and only if `A × B` is GWNC. -/
theorem isGWNCRing_trivialMoritaMatrixRing_iff_prod :
    IsGWNCRing (trivialMoritaPairing R₀ A B M N).MatrixRing ↔ IsGWNCRing (A × B) :=
  (isGWNCRing_iff_of_ringEquiv (trivialMoritaMatrixRingEquivTrivSqZeroExt R₀ A B M N)).trans
    isGWNCRing_trivSqZeroExt_iff_base

variable (R₀ A B M N) in
/-- If the trivial Morita context `(trivialMoritaPairing R₀ A B M N).MatrixRing` over nontrivial
rings `A` and `B` is GWNC, then both `A` and `B` are weakly nil-clean. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_trivialMoritaMatrixRing [Nontrivial A] [Nontrivial B]
    [hgwnc : IsGWNCRing (trivialMoritaPairing R₀ A B M N).MatrixRing] :
    IsWeaklyNilCleanRing A ∧ IsWeaklyNilCleanRing B := by
  have hprod : IsGWNCRing (A × B) :=
    (isGWNCRing_trivialMoritaMatrixRing_iff_prod R₀ A B M N).mp hgwnc
  exact @isWeaklyNilCleanRing_of_isGWNCRing_prod A B _ _ _ _ hprod

variable (R₀ A B M N) in
/-- If one of `A`, `B` is nil-clean and the other is weakly nil-clean, then the trivial Morita
context `(trivialMoritaPairing R₀ A B M N).MatrixRing` is GWNC. -/
theorem isGWNCRing_trivialMoritaMatrixRing_of_isNilCleanRing_or
    (h : (Ring.IsNilCleanRing A ∧ IsWeaklyNilCleanRing B) ∨
      (IsWeaklyNilCleanRing A ∧ Ring.IsNilCleanRing B)) :
    IsGWNCRing (trivialMoritaPairing R₀ A B M N).MatrixRing :=
  isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or (trivialMoritaPairing R₀ A B M N)
    ⟨1, by simp⟩ ⟨1, by simp⟩ h

/-- If a Morita pairing `C` between nontrivial rings `A` and `B` has vanishing trace ideals
(`C.fstTraceIdeal = ⊥` and `C.sndTraceIdeal = ⊥`) and `C.MatrixRing` is GWNC, then both `A` and `B`
are weakly nil-clean. -/
theorem isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing_of_traceIdeal_eq_bot
    [Nontrivial A] [Nontrivial B] (C : Algebra.MoritaPairing R₀ A B M N)
    (hfst : C.fstTraceIdeal = ⊥) (hsnd : C.sndTraceIdeal = ⊥) [IsGWNCRing C.MatrixRing] :
    IsWeaklyNilCleanRing A ∧ IsWeaklyNilCleanRing B :=
  isWeaklyNilCleanRing_of_isGWNCRing_moritaMatrixRing C
    ⟨1, by rw [pow_one, hfst, TwoSidedIdeal.zero_eq_bot]⟩
    ⟨1, by rw [pow_one, hsnd, TwoSidedIdeal.zero_eq_bot]⟩

/-- If a Morita pairing `C` has vanishing trace ideals (`C.fstTraceIdeal = ⊥` and
`C.sndTraceIdeal = ⊥`) and one of `A`, `B` is nil-clean while the other is weakly nil-clean, then
`C.MatrixRing` is GWNC. -/
theorem isGWNCRing_moritaMatrixRing_of_traceIdeal_eq_bot_of_isNilCleanRing_or
    (C : Algebra.MoritaPairing R₀ A B M N) (hfst : C.fstTraceIdeal = ⊥)
    (hsnd : C.sndTraceIdeal = ⊥)
    (h : (Ring.IsNilCleanRing A ∧ IsWeaklyNilCleanRing B) ∨
      (IsWeaklyNilCleanRing A ∧ Ring.IsNilCleanRing B)) :
    IsGWNCRing C.MatrixRing :=
  isGWNCRing_moritaMatrixRing_of_isNilCleanRing_or C
    ⟨1, by rw [pow_one, hfst, TwoSidedIdeal.zero_eq_bot]⟩
    ⟨1, by rw [pow_one, hsnd, TwoSidedIdeal.zero_eq_bot]⟩ h

end GeneralTrivialMorita

end TrivialMoritaContexts

/-! ### 6. Concrete Non-Degenerate Witnesses and Dimension Separations -/

section ConcreteWitnesses

private theorem isNilCleanRing_zmod_four : Ring.IsNilCleanRing (ZMod 4) where
  isNilCleanElement x := by
    fin_cases x
    · exact ⟨0, 0, IsIdempotentElem.zero, IsNilpotent.zero, rfl⟩
    · exact ⟨1, 0, IsIdempotentElem.one, IsNilpotent.zero, (add_zero (1 : ZMod 4)).symm⟩
    · exact ⟨0, 2, IsIdempotentElem.zero, ⟨2, by decide⟩, (zero_add (2 : ZMod 4)).symm⟩
    · exact ⟨1, 2, IsIdempotentElem.one, ⟨2, by decide⟩, show (3 : ZMod 4) = 1 + 2 by decide⟩

/-- Non-degenerate Krylov witness: `KrylovMatrixRing (ZMod 4) 2 _` has a nonzero nilpotent trace
ideal (`fstTraceIdeal ≠ ⊥`) and is a GWNC ring. -/
theorem isGWNCRing_krylovMatrixRing_zmod_four_two :
    let hs : (2 : ZMod 4) ∈ Subring.center (ZMod 4) :=
      Subring.mem_center_iff.mpr fun g ↦ mul_comm g 2
    (krylovMoritaPairing (2 : ZMod 4) hs).fstTraceIdeal ≠ ⊥ ∧
      IsGWNCRing (KrylovMatrixRing (ZMod 4) 2 hs) := by
  intro hs
  have _ : Ring.IsNilCleanRing (ZMod 4) := isNilCleanRing_zmod_four
  refine ⟨fun hbot ↦ ?_, isGWNCRing_krylovMatrixRing_of_isNilCleanRing hs ⟨2, by decide⟩⟩
  have hmem : (2 : ZMod 4) ∈ (krylovMoritaPairing (2 : ZMod 4) hs).fstTraceIdeal := by
    rw [fstTraceIdeal_krylovMoritaPairing]; exact TwoSidedIdeal.subset_span rfl
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Dimension `n = 2` vs `n = 3` separation for Tang–Zhou formal matrix rings over `ZMod 3`:
`TangZhouMatrixRing 2 (ZMod 3) 0` is GWNC even though `ZMod 3` is not nil-clean, whereas
`TangZhouMatrixRing 3 (ZMod 3) 0` is not GWNC. -/
theorem isGWNCRing_tangZhouMatrixRing_two_zmod_three_and_not_three :
    IsGWNCRing (TangZhouMatrixRing 2 (ZMod 3) 0) ∧
      ¬ IsGWNCRing (TangZhouMatrixRing 3 (ZMod 3) 0) := by
  have hs0 : (0 : ZMod 3) ∈ Subring.center (ZMod 3) := (Subring.center (ZMod 3)).zero_mem
  refine ⟨?_, ?_⟩
  · rw [isGWNCRing_tangZhouMatrixRing_iff_pi hs0 IsNilpotent.zero]
    exact (isGWNCRing_iff_of_ringEquiv (RingEquiv.piFinTwo fun _ ↦ ZMod 3)).mpr
      isGWNCRing_zmod_three_prod
  · rw [isGWNCRing_tangZhouMatrixRing_iff_isNilCleanRing le_rfl hs0 IsNilpotent.zero]
    exact Ring.not_isNilCleanRing_zmod_three

/-- Noncommutative `3 × 3` Tang–Zhou witness with nonzero central nilpotent multiplier:
over the noncommutative nil-clean ring `FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)` and
`s = 2 ≠ 0` (`s ^ 2 = 0`), `TangZhouMatrixRing 3 _ 2` is GWNC. -/
theorem isGWNCRing_tangZhouMatrixRing_three_noncomm_zmod_four :
    let hs : (2 : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) ∈
        Subring.center (FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) :=
      Subring.mem_center_iff.mpr fun g ↦ (Commute.ofNat_right g 2).eq
    (2 : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) ≠ 0 ∧
      @IsGWNCRing (TangZhouMatrixRing 3 (FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) 2)
        (TangZhouMatrixRing.ring hs) := by
  intro hs
  have hncZ4 : Ring.IsNilCleanRing (ZMod 4) := isNilCleanRing_zmod_four
  have hncR : Ring.IsNilCleanRing (FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨e₁, n₁, he₁, ⟨k₁, hk₁⟩, hx₁⟩ := hncZ4.isNilCleanElement x.fst
    obtain ⟨e₂, n₂, he₂, ⟨k₂, hk₂⟩, hx₂⟩ := hncZ4.isNilCleanElement x.snd
    refine ⟨⟨e₁, 0, e₂⟩, ⟨n₁, x.offDiag, n₂⟩, ?_, ?_, ?_⟩
    · exact FormalTriangular.ext he₁.eq (by simp) he₂.eq
    · let k := max k₁ k₂
      have hy : (⟨n₁, x.offDiag, n₂⟩ : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) ^ k ∈
          FormalTriangular.offDiagIdeal (ZMod 4) (ZMod 4) (ZMod 4) :=
        ⟨by rw [FormalTriangular.pow_fst]; exact pow_eq_zero_of_le (le_max_left k₁ k₂) hk₁,
         by rw [FormalTriangular.pow_snd]; exact pow_eq_zero_of_le (le_max_right k₁ k₂) hk₂⟩
      refine ⟨k * 2, ?_⟩
      rw [pow_mul, sq]
      exact FormalTriangular.mul_eq_zero_of_mem_offDiagIdeal hy hy
    · exact FormalTriangular.ext hx₁ (zero_add x.offDiag).symm hx₂
  have h2ne : (2 : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) ≠ 0 := fun h ↦
    absurd (congrArg FormalTriangular.fst h : (2 : ZMod 4) = 0) (by decide)
  have h2nil : IsNilpotent (2 : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) := ⟨2, by
    have h2off : (2 : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)).offDiag = 0 := by
      rw [← Nat.cast_two, FormalTriangular.natCast_offDiag]
    refine FormalTriangular.ext ?_ ?_ ?_
    · rw [FormalTriangular.pow_fst]; exact (by decide : (2 : ZMod 4) ^ 2 = 0)
    · rw [sq, FormalTriangular.mul_offDiag, h2off, smul_zero, smul_zero, add_zero,
        FormalTriangular.zero_offDiag]
    · rw [FormalTriangular.pow_snd]; exact (by decide : (2 : ZMod 4) ^ 2 = 0)⟩
  exact ⟨h2ne, @isGWNCRing_tangZhouMatrixRing_of_isNilCleanRing 3 _ _ 2 hs h2nil hncR⟩

end ConcreteWitnesses

end Papers.arxiv_2407_10232

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxi Li, Zhongzhi Wang, "On propositional
   logic semirings", arXiv:2401.09043, https://arxiv.org/abs/2401.09043v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09043.SemiringAlgebra
public import Papers.arxiv_2401_09043.FiniteFree
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise

/-!
# Countably Generated Free Idempotent Complement Semiring

Formalization of Section 3 (`S_c[X] = \varinjlim_{N ∈ ℕ+} S_c[X_N]` and its freeness among
idempotent complement semirings) of Li and Wang, *On propositional logic semirings*
(`arXiv:2401.09043v1`):
1. **Direct system `(S_c[X_N], f_{NM})_{N ∈ ℕ+}`**: natural generator-preserving embeddings
   `embedRigNM` (`i_{NM}`) and induced transition homomorphisms `transNM` (`f_{NM}`) for `N ≤ M`,
   explicit minterm expansion `transNM_minterm`
   (`f_{NM}(y_k^{(N)}) = ∑_{l ≡ k (mod 2^N)} y_l^{(M)}`), injectivity `transNM_injective`,
   and functoriality (`transNM_self`, `transNM_comp`, `instDirectedSystemFiniteLogic`).
2. **Direct limit `LogicSemiring` (`S_c[X]`) and universal property**: the colimit semiring
   `DirectLimit`, stage embeddings `ofStage`, idempotent complement structure
   `instIsIdempComplementLogicSemiring`, injective generator map `genAtom`
   (`η : X ∪ X^c → S_c[X]`), and universal mapping properties `LogicSemiring.lift`,
   `LogicSemiring.liftAtom`, and `LogicSemiring.hom_ext`.

## Main declarations
* `embedRigNM`, `transNM`, `transNM_varX`, `transNM_varXc`: transition maps `f_{NM}` for `N ≤ M`.
* `transNM_minterm`, `transNM_injective`: minterm expansion formula and injectivity of `f_{NM}`.
* `transNM_self`, `transNM_comp`, `instDirectedSystemFiniteLogic`: directed system structure on
  `FiniteLogicSemiring` indexed by `ℕ+`.
* `LogicSemiring`, `ofStage`, `ofStage_transNM`, `ofStage_injective`, `exists_eq_ofStage`:
  countably generated propositional logic semiring `S_c[X]` as a direct limit.
* `instIsIdempComplementLogicSemiring`, `instNontrivialLogicSemiring`: I-C semiring and
  nontriviality instances on `LogicSemiring`.
* `genPos`, `genNeg`, `genAtom`, `genAtom_injective`: canonical generators `x_i, x_i^c` (`i ∈ ℕ+`)
  and injectivity of `η`.
* `LogicSemiring.lift`, `LogicSemiring.liftAtom`, `LogicSemiring.hom_ext`: freeness of
  `LogicSemiring` in the variety of idempotent complement semirings.

## Source correspondence
* Section 3, direct system `(S_c[X_N], f_{NM})` (`main.tex`,
  lines 184–196): `embedRigNM`, `transNM`.
* Section 3, `Proposition \ref{fnmmonic}` (`main.tex`,
  lines 197–203): `transNM_minterm`, `transNM_injective`.
* Section 3, functoriality proposition (`main.tex`,
  lines 205–208): `transNM_self`, `transNM_comp`, `instDirectedSystemFiniteLogic`.
* Section 3, direct limit `S_c[X]` and free I-C semiring proposition
  (`main.tex`, lines 211–236): `LogicSemiring`, `ofStage`,
  `instIsIdempComplementLogicSemiring`, `genAtom_injective`, `LogicSemiring.lift`,
  `LogicSemiring.liftAtom`, `LogicSemiring.hom_ext`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_09043

/-! ### Direct system `(S_c[X_N], f_{NM})_{N ∈ ℕ+}` -/

/-- Natural embedding `i_{NM} : Rig[\tilde{X}_N] →+* Rig[\tilde{X}_M]` for `N ≤ M`, mapping
`x_i ↦ x_i` and `x_i^c ↦ x_i^c`. -/
noncomputable def embedRigNM {N M : ℕ+} (h : N ≤ M) : RigTilX N →+* RigTilX M :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _)
    (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩))
      (fun i ↦ MvPolynomial.X (Sum.inr ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩)))

private theorem eval₂Hom_varXRig {S : Type*} [CommSemiring S] (n : ℕ)
    (g : Fin n ⊕ Fin n → S) (i : Fin n) :
    MvPolynomial.eval₂Hom (Nat.castRingHom S) g (varXRig n i) = g (Sum.inl i) :=
  MvPolynomial.eval₂Hom_X' (Nat.castRingHom S) g (Sum.inl i)

private theorem eval₂Hom_varXcRig {S : Type*} [CommSemiring S] (n : ℕ)
    (g : Fin n ⊕ Fin n → S) (i : Fin n) :
    MvPolynomial.eval₂Hom (Nat.castRingHom S) g (varXcRig n i) = g (Sum.inr i) :=
  MvPolynomial.eval₂Hom_X' (Nat.castRingHom S) g (Sum.inr i)

@[simp]
theorem embedRigNM_varXRig {N M : ℕ+} (h : N ≤ M) (i : Fin N) :
    embedRigNM h (varXRig N i) = varXRig M ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ :=
  eval₂Hom_varXRig _ _ i

@[simp]
theorem embedRigNM_varXcRig {N M : ℕ+} (h : N ≤ M) (i : Fin N) :
    embedRigNM h (varXcRig N i) = varXcRig M ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ :=
  eval₂Hom_varXcRig _ _ i

private theorem lift_mkFinite {S : Type*} [CommSemiring S] (n : ℕ) (f : RigTilX n →+* S)
    (hf : relRho n ≤ RingCon.ker f) (p : RigTilX n) :
    (relRho n).lift f hf (mkFinite n p) = f p := rfl

/-- Transition homomorphism `f_{NM} : S_c[X_N] →+* S_c[X_M]` for `N ≤ M`, induced by `i_{NM}`
via the quotient `S_c[X_N] = Rig[\tilde{X}_N] / ≡_ρ`. -/
noncomputable def transNM {N M : ℕ+} (h : N ≤ M) :
    FiniteLogicSemiring N →+* FiniteLogicSemiring M :=
  (relRho N).lift ((mkFinite M).comp (embedRigNM h))
    (by
      refine RingCon.ringConGen_le.mpr fun a b hab ↦ ?_
      rw [RingCon.ker_apply]
      cases hab with
      | mul_compl i => simp
      | add_compl i => simp
      | add_self_var i => simp
      | add_self_compl i => simp)

@[simp]
theorem transNM_varX {N M : ℕ+} (h : N ≤ M) (i : Fin N) :
    transNM h (varX N i) = varX M ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ := by
  rw [← mkFinite_varXRig, transNM, lift_mkFinite]
  simp

@[simp]
theorem transNM_varXc {N M : ℕ+} (h : N ≤ M) (i : Fin N) :
    transNM h (varXc N i) = varXc M ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ := by
  rw [← mkFinite_varXcRig, transNM, lift_mkFinite]
  simp

private theorem mem_val_finset_prod {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (f : ι → BoolSet α) (x : α) :
    x ∈ (∏ i ∈ s, f i).val ↔ ∀ i ∈ s, x ∈ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, BoolSemiring.val_mul, Finset.mem_inter, ih]
    simp

private theorem mod_two_pow_eq_iff_testBit {N M : ℕ+} (k : Fin (2 ^ (N : ℕ)))
    (l : Fin (2 ^ (M : ℕ))) :
    l.val % 2 ^ (N : ℕ) = k.val ↔ ∀ i : Fin N, l.val.testBit i.val = k.val.testBit i.val := by
  refine ⟨fun hmod i ↦ ?_, fun hbit ↦ Nat.eq_of_testBit_eq fun m ↦ ?_⟩
  · rw [← hmod, Nat.testBit_mod_two_pow]
    simp [i.isLt]
  · by_cases hm : m < (N : ℕ)
    · rw [Nat.testBit_mod_two_pow]
      simp [hm, hbit ⟨m, hm⟩]
    · have hNm : (N : ℕ) ≤ m := Nat.le_of_not_lt hm
      have hl : l.val % 2 ^ (N : ℕ) < 2 ^ m :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by omega) hNm)
      have hk : k.val < 2 ^ m :=
        Nat.lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) hNm)
      rw [Nat.testBit_eq_false_of_lt hl, Nat.testBit_eq_false_of_lt hk]

/-- Minterm expansion formula for `f_{NM}` (`main.tex`, line 201): each minterm `y_k^{(N)}` maps
to the sum of all minterms `y_l^{(M)}` (`l < 2^M`) satisfying `l ≡ k (mod 2^N)`. -/
theorem transNM_minterm {N M : ℕ+} (h : N ≤ M) (k : Fin (2 ^ (N : ℕ))) :
    transNM h (minterm N k) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (2 ^ (M : ℕ)) ↦ l.val % 2 ^ (N : ℕ) = k.val),
        minterm M l := by
  apply (finiteLogicSemiringEquivBoolSet M.pos).injective
  rw [finiteLogicSemiringEquivBoolSet_apply, finiteLogicSemiringEquivBoolSet_apply,
    evalBoolSet_sum_minterm, minterm_eq_prod, map_prod, map_prod]
  apply BoolSemiring.ext
  ext l
  rw [mem_val_finset_prod, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mod_two_pow_eq_iff_testBit]
  refine ⟨fun hl i ↦ ?_, fun hl i _ ↦ ?_⟩
  · have hi := hl i trivial
    by_cases hk : k.val.testBit i.val <;> simp_all
  · have hi := hl i
    by_cases hk : k.val.testBit i.val <;> simp_all

private theorem mem_evalBoolSet_transNM_sum {N M : ℕ+} (h : N ≤ M)
    (A : Finset (Fin (2 ^ (N : ℕ)))) (l : Fin (2 ^ (M : ℕ))) :
    l ∈ (evalBoolSet M (transNM h (∑ k ∈ A, minterm N k))).val ↔
      ∃ k ∈ A, l.val % 2 ^ (N : ℕ) = k.val := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert k A hk ih =>
    rw [Finset.sum_insert hk, map_add, map_add, BoolSemiring.val_add, Finset.mem_union,
      transNM_minterm h, evalBoolSet_sum_minterm, Finset.mem_filter, ih]
    simp

/-- Injectivity of the transition homomorphisms `f_{NM}` (`Proposition \ref{fnmmonic}`,
`main.tex`, lines 197–203): comparing normal forms on indices `< 2^N` identifies the support
sets of minterm expansions. -/
theorem transNM_injective {N M : ℕ+} (h : N ≤ M) : Function.Injective (transNM h) := by
  intro α β hEq
  let A : Finset (Fin (2 ^ (N : ℕ))) := (evalBoolSet N α).val
  let B : Finset (Fin (2 ^ (N : ℕ))) := (evalBoolSet N β).val
  have hα : α = ∑ k ∈ A, minterm N k := eq_sum_minterm_evalBoolSet N.pos α
  have hβ : β = ∑ k ∈ B, minterm N k := eq_sum_minterm_evalBoolSet N.pos β
  have hAB : A = B := by
    ext k
    let kM : Fin (2 ^ (M : ℕ)) :=
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) h)⟩
    have hmod : kM.val % 2 ^ (N : ℕ) = k.val := Nat.mod_eq_of_lt k.isLt
    have hmemEq :
        kM ∈ (evalBoolSet M (transNM h (∑ j ∈ A, minterm N j))).val ↔
        kM ∈ (evalBoolSet M (transNM h (∑ j ∈ B, minterm N j))).val := by
      rw [← hα, ← hβ, hEq]
    rw [mem_evalBoolSet_transNM_sum h A kM, mem_evalBoolSet_transNM_sum h B kM] at hmemEq
    refine ⟨fun hkA ↦ ?_, fun hkB ↦ ?_⟩
    · obtain ⟨j, hjB, hj⟩ := hmemEq.mp ⟨k, hkA, hmod⟩
      have hkj : j = k := Fin.ext (hj.symm.trans hmod)
      exact hkj ▸ hjB
    · obtain ⟨j, hjA, hj⟩ := hmemEq.mpr ⟨k, hkB, hmod⟩
      have hkj : j = k := Fin.ext (hj.symm.trans hmod)
      exact hkj ▸ hjA
  rw [hα, hβ, hAB]

/-- Identity law `f_{NN} = \mathrm{id}_{S_c[X_N]}` (`main.tex`, line 207). -/
theorem transNM_self (N : ℕ+) : transNM (le_refl N) = RingHom.id (FiniteLogicSemiring N) := by
  have : IsIdempComplement (FiniteLogicSemiring N) := FiniteLogicSemiring.isIdempComplement N.pos
  refine FiniteLogicSemiring.hom_ext fun i ↦ ?_
  simp

/-- Composition law `f_{NK} = f_{MK} \circ f_{NM}` for `N ≤ M ≤ K` (`main.tex`, line 207). -/
theorem transNM_comp {N M K : ℕ+} (hNM : N ≤ M) (hMK : M ≤ K) :
    transNM (le_trans hNM hMK) = (transNM hMK).comp (transNM hNM) := by
  have : IsIdempComplement (FiniteLogicSemiring K) := FiniteLogicSemiring.isIdempComplement K.pos
  refine FiniteLogicSemiring.hom_ext fun i ↦ ?_
  simp

/-- Directed system instance on `(S_c[X_N])_{N ∈ ℕ+}` with transition maps `transNM`. -/
instance instDirectedSystemFiniteLogic :
    DirectedSystem (fun N : ℕ+ ↦ FiniteLogicSemiring N) (fun _ _ h ↦ transNM h) where
  map_self {N} x := DFunLike.congr_fun (transNM_self N) x
  map_map {_ _ _} hij hjk x := (DFunLike.congr_fun (transNM_comp hij hjk) x).symm

/-! ### Direct limit `S_c[X]` and Free I-C Semiring Proposition -/

/-- The countably generated propositional logic semiring `S_c[X] = \varinjlim_{N ∈ ℕ+} S_c[X_N]`
(`main.tex`, line 213). -/
abbrev LogicSemiring :=
  DirectLimit (fun N : ℕ+ ↦ FiniteLogicSemiring N) (fun _ _ h ↦ transNM h)

/-- Canonical semiring homomorphism `S_c[X_N] →+* S_c[X]` from stage `N` into the direct limit. -/
noncomputable def ofStage (N : ℕ+) : FiniteLogicSemiring N →+* LogicSemiring :=
  DirectLimit.Ring.of (fun N : ℕ+ ↦ FiniteLogicSemiring N) (fun _ _ h ↦ transNM h) N

/-- Transition compatibility `ofStage M (transNM h x) = ofStage N x` in the direct limit. -/
@[simp]
theorem ofStage_transNM {N M : ℕ+} (h : N ≤ M) (x : FiniteLogicSemiring N) :
    ofStage M (transNM h x) = ofStage N x :=
  DirectLimit.Ring.of_f (G := fun N : ℕ+ ↦ FiniteLogicSemiring N) (f := fun _ _ h ↦ transNM h) h x

/-- Each stage homomorphism `ofStage N : S_c[X_N] →+* S_c[X]` is injective. -/
theorem ofStage_injective (N : ℕ+) : Function.Injective (ofStage N) :=
  DirectLimit.mk_injective (fun _ _ h ↦ transNM h) (fun _ _ h ↦ transNM_injective h) N

/-- Every element of `LogicSemiring` lies in the image of `ofStage N` for some `N : ℕ+`. -/
theorem exists_eq_ofStage (x : LogicSemiring) :
    ∃ (N : ℕ+) (α : FiniteLogicSemiring N), ofStage N α = x := by
  obtain ⟨N, α, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨N, α, rfl⟩

/-- `LogicSemiring` is an idempotent complement (I-C) semiring (`main.tex`, line 222). -/
instance instIsIdempComplementLogicSemiring : IsIdempComplement LogicSemiring where
  exists_compl x := by
    obtain ⟨N, α, rfl⟩ := exists_eq_ofStage x
    have : IsIdempComplement (FiniteLogicSemiring N) := FiniteLogicSemiring.isIdempComplement N.pos
    refine ⟨ofStage N (compl α), ?_, ?_, ?_, ?_⟩
    · rw [← map_mul, mul_compl_self, map_zero]
    · rw [← map_add, add_compl_self, map_one]
    · rw [← map_mul, mul_self_idemp]
    · rw [← map_add, add_self_idemp]

/-- `LogicSemiring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialLogicSemiring : Nontrivial LogicSemiring where
  exists_pair_ne := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have h1 : (0 : FiniteLogicSemiring ((1 : ℕ+) : ℕ)) = 1 :=
      ofStage_injective 1 (by rw [map_zero, map_one]; exact h)
    have h2 := congrArg (fun x ↦ (evalBoolSet ((1 : ℕ+) : ℕ) x).val) h1
    have hzero : (evalBoolSet ((1 : ℕ+) : ℕ) 0).val = ∅ := rfl
    have hone : (evalBoolSet ((1 : ℕ+) : ℕ) 1).val = Finset.univ := by rw [map_one]; rfl
    rw [hzero, hone] at h2
    exact Finset.notMem_empty _ (h2 ▸ Finset.mem_univ (0 : Fin (2 ^ ((1 : ℕ+) : ℕ))))

/-- The `i`-th positive generator `x_i = \overline{(x_i, i)}` in `LogicSemiring` (`i : ℕ+`). -/
noncomputable def genPos (i : ℕ+) : LogicSemiring :=
  ofStage i (varX i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩)

/-- The `i`-th negative generator `x_i^c = \overline{(x_i^c, i)}` in `LogicSemiring` (`i : ℕ+`). -/
noncomputable def genNeg (i : ℕ+) : LogicSemiring :=
  ofStage i (varXc i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩)

/-- Canonical embedding `η : ℕ+ ⊕ ℕ+ → LogicSemiring` sending `Sum.inl i ↦ x_i` and
`Sum.inr i ↦ x_i^c` (`main.tex`, line 224). -/
noncomputable def genAtom : ℕ+ ⊕ ℕ+ → LogicSemiring :=
  Sum.elim genPos genNeg

@[simp]
theorem genAtom_inl (i : ℕ+) : genAtom (Sum.inl i) = genPos i := rfl

@[simp]
theorem genAtom_inr (i : ℕ+) : genAtom (Sum.inr i) = genNeg i := rfl

@[simp]
theorem ofStage_varX (N : ℕ+) (j : Fin N) :
    ofStage N (varX N j) = genPos (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+) := by
  let i : ℕ+ := ⟨j.1 + 1, Nat.succ_pos j.1⟩
  have hiN : i ≤ N := j.2
  have h1 : ofStage N (transNM hiN (varX i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩)) =
      ofStage i (varX i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
    ofStage_transNM hiN _
  rw [transNM_varX] at h1
  exact h1

@[simp]
theorem ofStage_varXc (N : ℕ+) (j : Fin N) :
    ofStage N (varXc N j) = genNeg (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+) := by
  let i : ℕ+ := ⟨j.1 + 1, Nat.succ_pos j.1⟩
  have hiN : i ≤ N := j.2
  have h1 : ofStage N (transNM hiN (varXc i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩)) =
      ofStage i (varXc i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
    ofStage_transNM hiN _
  rw [transNM_varXc] at h1
  exact h1

@[simp]
theorem genPos_mul_genNeg (i : ℕ+) : genPos i * genNeg i = 0 := by
  rw [genPos, genNeg, ← map_mul, varX_mul_varXc, map_zero]

@[simp]
theorem genNeg_mul_genPos (i : ℕ+) : genNeg i * genPos i = 0 := by
  rw [mul_comm, genPos_mul_genNeg]

@[simp]
theorem genPos_add_genNeg (i : ℕ+) : genPos i + genNeg i = 1 := by
  rw [genPos, genNeg, ← map_add, varX_add_varXc, map_one]

@[simp]
theorem genNeg_add_genPos (i : ℕ+) : genNeg i + genPos i = 1 := by
  rw [add_comm, genPos_add_genNeg]

/-- In `LogicSemiring`, the negative generator `genNeg i` is the unique complement of `genPos i`. -/
theorem genNeg_eq_compl_genPos (i : ℕ+) : genNeg i = compl (genPos i) :=
  eq_compl_of_mul_eq_zero_of_add_eq_one (genPos_mul_genNeg i) (genPos_add_genNeg i)

private theorem varX_ne_varXc (k : ℕ+) (a b : Fin k) : varX k a ≠ varXc k b := by
  intro h
  have hev := congrArg (fun x ↦ (0 : Fin (2 ^ (k : ℕ))) ∈ (evalBoolSet k x).val) h
  simp at hev

private theorem varX_injective (k : ℕ+) : Function.Injective (varX k) := by
  intro a b h
  have hev := congrArg (fun x ↦
    (⟨2 ^ a.1, Nat.pow_lt_pow_right (by omega) a.2⟩ : Fin (2 ^ (k : ℕ))) ∈
      (evalBoolSet k x).val) h
  simp only [evalBoolSet_varX, mem_atomSet, Nat.testBit_two_pow, decide_eq_true_eq] at hev
  exact Fin.ext (of_eq_true hev.symm)

private theorem varXc_injective (k : ℕ+) : Function.Injective (varXc k) := by
  intro a b h
  have hev := congrArg (fun x ↦
    (⟨2 ^ a.1, Nat.pow_lt_pow_right (by omega) a.2⟩ : Fin (2 ^ (k : ℕ))) ∈
      (evalBoolSet k x).val) h
  simp only [evalBoolSet_varXc, mem_atomComplSet, Nat.testBit_two_pow] at hev
  have h1 : decide True = true := rfl
  rw [h1, Bool.true_eq_false, eq_comm, decide_eq_false_iff_not] at hev
  exact Fin.ext (Classical.not_not.mp (of_eq_false hev))

private theorem ofStage_genPos {i k : ℕ+} (hik : i ≤ k) :
    ofStage k (varX k ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos zero_lt_one) hik⟩) =
      genPos i := by
  have h1 : ofStage k (transNM hik (varX i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩)) =
      ofStage i (varX i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
    ofStage_transNM hik _
  rw [transNM_varX] at h1
  exact h1

private theorem ofStage_genNeg {i k : ℕ+} (hik : i ≤ k) :
    ofStage k (varXc k ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos zero_lt_one) hik⟩) =
      genNeg i := by
  have h1 : ofStage k (transNM hik (varXc i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩)) =
      ofStage i (varXc i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
    ofStage_transNM hik _
  rw [transNM_varXc] at h1
  exact h1

/-- Injectivity of the canonical generator map `η : ℕ+ ⊕ ℕ+ → LogicSemiring`
(`main.tex`, line 224). -/
theorem genAtom_injective : Function.Injective genAtom := by
  intro u v h
  rcases u with i | i <;> rcases v with j | j
  · let k : ℕ+ := max i j
    have hik : i ≤ k := le_max_left i j
    have hjk : j ≤ k := le_max_right i j
    have h1 : ofStage k (varX k ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos zero_lt_one) hik⟩) =
        ofStage k (varX k ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt j.pos zero_lt_one) hjk⟩) := by
      rw [ofStage_genPos hik, ofStage_genPos hjk]; exact h
    have h2 := congrArg Fin.val (varX_injective k (ofStage_injective k h1))
    dsimp only at h2
    exact congrArg Sum.inl (PNat.natPred_inj.mp h2)
  · exfalso
    let k : ℕ+ := max i j
    have hik : i ≤ k := le_max_left i j
    have hjk : j ≤ k := le_max_right i j
    have h1 : ofStage k (varX k ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos zero_lt_one) hik⟩) =
        ofStage k (varXc k ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt j.pos zero_lt_one) hjk⟩) := by
      rw [ofStage_genPos hik, ofStage_genNeg hjk]; exact h
    exact varX_ne_varXc k _ _ (ofStage_injective k h1)
  · exfalso
    let k : ℕ+ := max i j
    have hik : i ≤ k := le_max_left i j
    have hjk : j ≤ k := le_max_right i j
    have h1 : ofStage k (varXc k ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos zero_lt_one) hik⟩) =
        ofStage k (varX k ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt j.pos zero_lt_one) hjk⟩) := by
      rw [ofStage_genNeg hik, ofStage_genPos hjk]; exact h
    exact varX_ne_varXc k _ _ (ofStage_injective k h1).symm
  · let k : ℕ+ := max i j
    have hik : i ≤ k := le_max_left i j
    have hjk : j ≤ k := le_max_right i j
    have h1 : ofStage k (varXc k ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos zero_lt_one) hik⟩) =
        ofStage k (varXc k ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt j.pos zero_lt_one) hjk⟩) := by
      rw [ofStage_genNeg hik, ofStage_genNeg hjk]; exact h
    have h2 := congrArg Fin.val (varXc_injective k (ofStage_injective k h1))
    dsimp only at h2
    exact congrArg Sum.inr (PNat.natPred_inj.mp h2)

/-- Universal property of `LogicSemiring` as the free I-C semiring generated by `ℕ+`
(`main.tex`, lines 216–236): every assignment `f : ℕ+ → S` into an I-C semiring extends
uniquely to a semiring homomorphism `LogicSemiring →+* S`. -/
noncomputable def LogicSemiring.lift {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ → S) : LogicSemiring →+* S :=
  DirectLimit.Ring.lift
    (fun N : ℕ+ ↦ FiniteLogicSemiring N) (fun _ _ h ↦ transNM h) S
    (fun N ↦ FiniteLogicSemiring.lift
      (fun j : Fin N ↦ f (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))
    (by
      intro N M h x
      have : IsIdempComplement (FiniteLogicSemiring N) :=
        FiniteLogicSemiring.isIdempComplement N.pos
      have hhom :
          (FiniteLogicSemiring.lift
            (fun j : Fin M ↦ f (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+))).comp (transNM h) =
          FiniteLogicSemiring.lift
            (fun j : Fin N ↦ f (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)) := by
        refine FiniteLogicSemiring.hom_ext fun j ↦ ?_
        simp
      exact DFunLike.congr_fun hhom x)

@[simp]
theorem LogicSemiring.lift_genPos {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ → S) (i : ℕ+) : LogicSemiring.lift f (genPos i) = f i := by
  change FiniteLogicSemiring.lift
    (fun j : Fin i ↦ f (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+))
    (varX i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) = f i
  rw [FiniteLogicSemiring.lift_varX]
  congr 1
  exact Subtype.ext (Nat.sub_add_cancel i.pos)

@[simp]
theorem LogicSemiring.lift_genNeg {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ → S) (i : ℕ+) : LogicSemiring.lift f (genNeg i) = compl (f i) := by
  change FiniteLogicSemiring.lift
    (fun j : Fin i ↦ f (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+))
    (varXc i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) = compl (f i)
  rw [FiniteLogicSemiring.lift_varXc]
  congr 2
  exact Subtype.ext (Nat.sub_add_cancel i.pos)

/-- Two-sided universal property of `LogicSemiring` (`main.tex`, line 226): any map
`f : ℕ+ ⊕ ℕ+ → S` into an I-C semiring satisfying `f (inl i) * f (inr i) = 0` and
`f (inl i) + f (inr i) = 1` extends uniquely to a semiring homomorphism `LogicSemiring →+* S`. -/
noncomputable def LogicSemiring.liftAtom {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ ⊕ ℕ+ → S) (hmul : ∀ i, f (Sum.inl i) * f (Sum.inr i) = 0)
    (hadd : ∀ i, f (Sum.inl i) + f (Sum.inr i) = 1) : LogicSemiring →+* S :=
  DirectLimit.Ring.lift
    (fun N : ℕ+ ↦ FiniteLogicSemiring N) (fun _ _ h ↦ transNM h) S
    (fun N ↦ (relRho N).lift
      (MvPolynomial.eval₂Hom (Nat.castRingHom S)
        (Sum.elim (fun j : Fin N ↦ f (Sum.inl (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))
          (fun j : Fin N ↦ f (Sum.inr (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))))
      (by
        refine RingCon.ringConGen_le.mpr fun a b hab ↦ ?_
        rw [RingCon.ker_apply]
        cases hab with
        | mul_compl j =>
          simp only [map_mul, map_zero, eval₂Hom_varXRig, eval₂Hom_varXcRig,
            Sum.elim_inl, Sum.elim_inr]
          exact hmul _
        | add_compl j =>
          simp only [map_add, map_one, eval₂Hom_varXRig, eval₂Hom_varXcRig,
            Sum.elim_inl, Sum.elim_inr]
          exact hadd _
        | add_self_var j =>
          simp only [map_add, eval₂Hom_varXRig, Sum.elim_inl, add_self_idemp]
        | add_self_compl j =>
          simp only [map_add, eval₂Hom_varXcRig, Sum.elim_inr, add_self_idemp]))
    (by
      intro N M h x
      have : IsIdempComplement (FiniteLogicSemiring N) :=
        FiniteLogicSemiring.isIdempComplement N.pos
      have hhom :
          ((relRho M).lift
            (MvPolynomial.eval₂Hom (Nat.castRingHom S)
              (Sum.elim (fun j : Fin M ↦ f (Sum.inl (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))
                (fun j : Fin M ↦ f (Sum.inr (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))))
            (by
              refine RingCon.ringConGen_le.mpr fun a b hab ↦ ?_
              rw [RingCon.ker_apply]
              cases hab with
              | mul_compl j =>
                simp only [map_mul, map_zero, eval₂Hom_varXRig, eval₂Hom_varXcRig,
                  Sum.elim_inl, Sum.elim_inr]
                exact hmul _
              | add_compl j =>
                simp only [map_add, map_one, eval₂Hom_varXRig, eval₂Hom_varXcRig,
                  Sum.elim_inl, Sum.elim_inr]
                exact hadd _
              | add_self_var j =>
                simp only [map_add, eval₂Hom_varXRig, Sum.elim_inl, add_self_idemp]
              | add_self_compl j =>
                simp only [map_add, eval₂Hom_varXcRig, Sum.elim_inr, add_self_idemp])).comp
              (transNM h) =
          (relRho N).lift
            (MvPolynomial.eval₂Hom (Nat.castRingHom S)
              (Sum.elim (fun j : Fin N ↦ f (Sum.inl (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))
                (fun j : Fin N ↦ f (Sum.inr (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+)))))
            (by
              refine RingCon.ringConGen_le.mpr fun a b hab ↦ ?_
              rw [RingCon.ker_apply]
              cases hab with
              | mul_compl j =>
                simp only [map_mul, map_zero, eval₂Hom_varXRig, eval₂Hom_varXcRig,
                  Sum.elim_inl, Sum.elim_inr]
                exact hmul _
              | add_compl j =>
                simp only [map_add, map_one, eval₂Hom_varXRig, eval₂Hom_varXcRig,
                  Sum.elim_inl, Sum.elim_inr]
                exact hadd _
              | add_self_var j =>
                simp only [map_add, eval₂Hom_varXRig, Sum.elim_inl, add_self_idemp]
              | add_self_compl j =>
                simp only [map_add, eval₂Hom_varXcRig, Sum.elim_inr, add_self_idemp]) := by
        refine FiniteLogicSemiring.hom_ext fun j ↦ ?_
        rw [RingHom.comp_apply, transNM_varX]
        change (MvPolynomial.eval₂Hom (Nat.castRingHom S)
          (Sum.elim (fun j : Fin M ↦ f (Sum.inl (Nat.succPNat j.1)))
            (fun j : Fin M ↦ f (Sum.inr (Nat.succPNat j.1)))))
          (varXRig M ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩) =
          (MvPolynomial.eval₂Hom (Nat.castRingHom S)
          (Sum.elim (fun j : Fin N ↦ f (Sum.inl (Nat.succPNat j.1)))
            (fun j : Fin N ↦ f (Sum.inr (Nat.succPNat j.1)))))
          (varXRig N j)
        rw [eval₂Hom_varXRig, eval₂Hom_varXRig]
        rfl
      exact DFunLike.congr_fun hhom x)

@[simp]
theorem LogicSemiring.liftAtom_genPos {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ ⊕ ℕ+ → S) (hmul : ∀ i, f (Sum.inl i) * f (Sum.inr i) = 0)
    (hadd : ∀ i, f (Sum.inl i) + f (Sum.inr i) = 1) (i : ℕ+) :
    LogicSemiring.liftAtom f hmul hadd (genPos i) = f (Sum.inl i) := by
  change (MvPolynomial.eval₂Hom (Nat.castRingHom S)
    (Sum.elim (fun j : Fin i ↦ f (Sum.inl (Nat.succPNat j.1)))
      (fun j : Fin i ↦ f (Sum.inr (Nat.succPNat j.1)))))
    (varXRig i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) = f (Sum.inl i)
  rw [eval₂Hom_varXRig]
  exact congrArg (fun x ↦ f (Sum.inl x))
    (PNat.coe_inj.mp (show ((Nat.succPNat (i.1 - 1) : ℕ+) : ℕ) = (i : ℕ) from
      Nat.sub_add_cancel i.pos))

@[simp]
theorem LogicSemiring.liftAtom_genNeg {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ ⊕ ℕ+ → S) (hmul : ∀ i, f (Sum.inl i) * f (Sum.inr i) = 0)
    (hadd : ∀ i, f (Sum.inl i) + f (Sum.inr i) = 1) (i : ℕ+) :
    LogicSemiring.liftAtom f hmul hadd (genNeg i) = f (Sum.inr i) := by
  change (MvPolynomial.eval₂Hom (Nat.castRingHom S)
    (Sum.elim (fun j : Fin i ↦ f (Sum.inl (Nat.succPNat j.1)))
      (fun j : Fin i ↦ f (Sum.inr (Nat.succPNat j.1)))))
    (varXcRig i ⟨i.1 - 1, Nat.sub_lt i.pos zero_lt_one⟩) = f (Sum.inr i)
  rw [eval₂Hom_varXcRig]
  exact congrArg (fun x ↦ f (Sum.inr x))
    (PNat.coe_inj.mp (show ((Nat.succPNat (i.1 - 1) : ℕ+) : ℕ) = (i : ℕ) from
      Nat.sub_add_cancel i.pos))

@[simp]
theorem LogicSemiring.liftAtom_genAtom {S : Type*} [CommSemiring S] [IsIdempComplement S]
    (f : ℕ+ ⊕ ℕ+ → S) (hmul : ∀ i, f (Sum.inl i) * f (Sum.inr i) = 0)
    (hadd : ∀ i, f (Sum.inl i) + f (Sum.inr i) = 1) (a : ℕ+ ⊕ ℕ+) :
    LogicSemiring.liftAtom f hmul hadd (genAtom a) = f a := by
  rcases a with i | i <;> simp

/-- Uniqueness in the universal property of `LogicSemiring`: two semiring homomorphisms out of
`LogicSemiring` into an I-C semiring agree if they agree on all positive generators `genPos i`. -/
theorem LogicSemiring.hom_ext {S : Type*} [CommSemiring S] [IsIdempComplement S]
    {φ ψ : LogicSemiring →+* S} (h : ∀ i : ℕ+, φ (genPos i) = ψ (genPos i)) : φ = ψ := by
  refine DirectLimit.Ring.hom_ext S fun N ↦ ?_
  have : IsIdempComplement (FiniteLogicSemiring N) := FiniteLogicSemiring.isIdempComplement N.pos
  refine FiniteLogicSemiring.hom_ext (S := S) fun j ↦ ?_
  change φ (ofStage N (varX N j)) = ψ (ofStage N (varX N j))
  rw [ofStage_varX]
  exact h ⟨j.1 + 1, Nat.succ_pos j.1⟩

end Papers.arxiv_2401_09043

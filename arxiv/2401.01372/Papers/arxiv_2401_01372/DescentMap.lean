module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ChenLocalityAlgebra
public import Papers.arxiv_2401_01372.RecursiveCoproduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Recursive Coproducts, MZV Counit, and the Descent Map $\pi$

This module formalizes the remaining Section 2 computations and the Section 4.1 descent morphism
machinery from Li Guo, Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle
algebra and fractions from multiple zeta values* (`arXiv:2401.01372`), under standard Lean axioms:

1. **Explicit recursive coproduct evaluations**: all nine explicit evaluations of `recCoprod` from
   Section 2 (`[1, 1]`, `[2, 1]`, `[3, 1]`, `[2, 1, 1]`, `[1, 2]`, `[2, 2]`, `[1, 3]`,
   `[1, 2, 1]`, `[1, 1, 2]`), including the step-by-step derivation of $\Delta_{\ge 1}([1, 2])$.
2. **MZV counit $\varepsilon_{\ge 1}$**: `mzvCounit : MzvShuffleAlgebra →ₗ[ℚ] ℚ` (`eq:counit`),
   vanishing on positive-weight components, multiplicativity `mzvCounit_mul`, and
   `mzvCounitAlgHom`.
3. **Morphism $\psi$ and full-locality structures (`prop:psimorphism`)**:
   `infWordToTwoLetter : InfWordShuffleAlgebra →ₐ[ℚ] TwoLetterShuffleAlg`,
   `psiAlgHom : InfWordShuffleAlgebra →ₐ[ℚ] TwoLetterShuffleSubalg` (`eq:psi`), full-locality
   commutative algebra instances on `TwoLetterShuffleSubalg` and `MzvShuffleAlgebra`, and
   `psiLocalityHom : LocalityAlgHom ℚ DistinctWordSpace TwoLetterShuffleSubalg`.
4. **Descent projection $\pi$ and $\pi \otimes \pi$ (`coro:pi`, `rem:piotimespiishomo`)**:
   `rhoLocalityAlgEquiv`, `piHom : LocalityAlgHom ℚ ChenFractionSpace MzvShuffleAlgebra`, the
   commutative diagram `piHom_eq_comp` (`eq:phipsidiag`), basis evaluation `piHom_chenFrac`,
   surjectivity `piHom_surjective`, weight preservation `piHom_mem_mzvWeightSubmodule`, and
   multiplicativity of `piTensor` on local tensor products via `map_listTensorLmul` and
   `fullLocalityAlgebra_listTensorLmul`.

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Section 2 (`L694–729`):
  - Nine explicit coproduct evaluations and `[1, 2]` derivation (`L694–717`):
    `recCoprod_one_one`, `recCoprod_two_one`, `recCoprod_three_one`, `recCoprod_two_one_one`,
    `recCoprod_one_two_step`, `recCoprod_one_two`, `recCoprod_two_two`, `recCoprod_one_three`,
    `recCoprod_one_two_one`, `recCoprod_one_one_two`.
  - Counit $\varepsilon_{\ge 1}$ (`L721–729`, `eq:counit`): `mzvCounit`, `mzvCounit_one`,
    `mzvCounit_mzvVec`, `mzvCounit_mzvVec_cons`, `mzvCounit_mul`, `mzvCounitAlgHom`.
- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 4.1 (`L1173–1240`):
  - Proposition `prop:psimorphism` (`L1187–1199`, `eq:psi`): `infLetterToHoffman`,
    `infToTwoLetterWord`, `infWordToTwoLetter`, `psiAlgHom`, `psiLocalityHom`.
  - Corollary `coro:pi` (`L1224–1237`, `eq:phipsidiag`): `rhoLocalityAlgEquiv`, `piHom`,
    `piHom_eq_comp`, `piHom_chenFrac`, `piHom_chenFrac_ofLists`, `piHom_surjective`,
    `piHom_mem_mzvWeightSubmodule`.
  - Remark `rem:piotimespiishomo` (`L1238–1240`): `piTensor`, `piTensor_one`,
    `piTensor_tmul_lmul`, `piTensor_listTensorLmul`, `piTensor_listTensorLmul_eq_mul`,
    `chenTensorLmulSubmodule`, `piTensor_chenTensorLmulSubmodule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01372

open Locality MultipleZeta
open scoped TensorProduct

/-! ### Part 1: Explicit Section 2 Evaluations of `recCoprod` -/

private lemma pnat_one_add_one : (1 : ℕ+) + 1 = 2 := by decide
private lemma pnat_two_add_one : (2 : ℕ+) + 1 = 3 := by decide

private lemma mzvP_one_singleton (a : ℕ+) :
    mzvP 1 (mzvVec [a]) = (a.val : ℚ) • mzvVec [a + 1] := by
  simpa [incIndexAt_def] using mzvP_mzvVec_of_le [a] ⟨0, Nat.succ_pos 0⟩

private lemma mzvP_two_singleton (a : ℕ+) :
    mzvP 2 (mzvVec [a]) = -((a.val : ℚ) • mzvVec [a + 1]) := by
  have h := mzvP_mzvVec_succ_length [a]
  simpa [incIndexAt_def] using h

private lemma mzvP_one_pair (a b : ℕ+) :
    mzvP 1 (mzvVec [a, b]) = (a.val : ℚ) • mzvVec [a + 1, b] := by
  simpa [incIndexAt_def] using mzvP_mzvVec_of_le [a, b] ⟨0, Nat.succ_pos 1⟩

private lemma mzvP_two_pair (a b : ℕ+) :
    mzvP 2 (mzvVec [a, b]) = (b.val : ℚ) • mzvVec [a, b + 1] := by
  simpa [incIndexAt_def] using mzvP_mzvVec_of_le [a, b] ⟨1, Nat.succ_lt_succ (Nat.succ_pos 0)⟩

private lemma mzvP_three_pair (a b : ℕ+) :
    mzvP 3 (mzvVec [a, b]) =
      -((a.val : ℚ) • mzvVec [a + 1, b] + (b.val : ℚ) • mzvVec [a, b + 1]) := by
  have h := mzvP_mzvVec_succ_length [a, b]
  have hsum :
      (∑ r : Fin ([a, b] : List ℕ+).length,
          ([a, b][r].val : ℚ) • mzvVec (incIndexAt [a, b] r)) =
        (a.val : ℚ) • mzvVec [a + 1, b] + (b.val : ℚ) • mzvVec [a, b + 1] := by
    simp [incIndexAt_def]
  rw [hsum] at h
  exact h

private lemma mzvP_one_triple (a b c : ℕ+) :
    mzvP 1 (mzvVec [a, b, c]) = (a.val : ℚ) • mzvVec [a + 1, b, c] := by
  simpa [incIndexAt_def] using mzvP_mzvVec_of_le [a, b, c] ⟨0, Nat.succ_pos 2⟩

private lemma mzvP_two_triple (a b c : ℕ+) :
    mzvP 2 (mzvVec [a, b, c]) = (b.val : ℚ) • mzvVec [a, b + 1, c] := by
  simpa [incIndexAt_def] using
    mzvP_mzvVec_of_le [a, b, c] ⟨1, Nat.succ_lt_succ (Nat.succ_pos 1)⟩

private lemma mzvP_three_triple (a b c : ℕ+) :
    mzvP 3 (mzvVec [a, b, c]) = (c.val : ℚ) • mzvVec [a, b, c + 1] := by
  simpa [incIndexAt_def] using
    mzvP_mzvVec_of_le [a, b, c] ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 0))⟩

private lemma indexDepth_singleton (a : ℕ+) : indexDepth [a] = 1 := by
  rw [indexDepth_cons, indexDepth_nil]

private lemma indexDepth_pair (a b : ℕ+) : indexDepth [a, b] = 2 := by
  rw [indexDepth_cons, indexDepth_singleton]

private lemma indexDepth_triple (a b c : ℕ+) : indexDepth [a, b, c] = 3 := by
  rw [indexDepth_cons, indexDepth_pair]

private lemma mzvCoprodStep_mzvP_one_tmul (i : ℤ) (y : MzvShuffleAlgebra) :
    mzvCoprodStep mzvP i ((1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] y) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvP i y := by
  rw [mzvCoprodStep_tmul_one_left, mzvP_one_elem, TensorProduct.zero_tmul, add_zero]

/-- Explicit evaluation $\Delta_{\ge 1}([1, 1]) = \mathbf{1} \otimes [1, 1] + [1] \otimes [1] +
[1, 1] \otimes \mathbf{1}$. -/
theorem recCoprod_one_one :
    recCoprod (mzvVec [1, 1]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [1, 1] + mzvVec [1] ⊗ₜ[ℚ] mzvVec [1] +
        mzvVec [1, 1] ⊗ₜ[ℚ] 1 := by
  change recCoprod (mzvVec (List.replicate 2 1)) = _
  rw [recCoprod_replicate_one 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, List.replicate_zero]
  rw [← mzvShuffle_one_def]
  rfl

/-- Explicit evaluation $\Delta_{\ge 1}([2, 1]) = \mathbf{1} \otimes [2, 1] + [2] \otimes [1] +
[2, 1] \otimes \mathbf{1}$. -/
theorem recCoprod_two_one :
    recCoprod (mzvVec [2, 1]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [2, 1] + mzvVec [2] ⊗ₜ[ℚ] mzvVec [1] +
        mzvVec [2, 1] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 1] ⟨0, by decide⟩
  have hinc : incIndexAt [1, 1] ⟨0, by decide⟩ = [2, 1] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_one] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at h
  rw [show ((1 : ℕ+).val : ℚ)⁻¹ = 1 by norm_num, one_smul,
    show ((0 : ℕ) + 1 : ℤ) = 1 by norm_num] at h
  simp only [map_add, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, Nat.cast_one, Nat.cast_ofNat, sub_self,
    mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_one_pair, mzvP_mzvVec_eq_zero (Or.inl le_rfl), mzvP_one_singleton,
    pnat_one_add_one] at h
  simpa using h

/-- Explicit evaluation $\Delta_{\ge 1}([3, 1]) = \mathbf{1} \otimes [3, 1] + [3] \otimes [1] +
[3, 1] \otimes \mathbf{1}$. -/
theorem recCoprod_three_one :
    recCoprod (mzvVec [3, 1]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [3, 1] + mzvVec [3] ⊗ₜ[ℚ] mzvVec [1] +
        mzvVec [3, 1] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [2, 1] ⟨0, by decide⟩
  have hinc : incIndexAt [2, 1] ⟨0, by decide⟩ = [3, 1] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_two_one] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at h
  rw [show ((2 : ℕ+).val : ℚ)⁻¹ = (2 : ℚ)⁻¹ by norm_num,
    show ((0 : ℕ) + 1 : ℤ) = 1 by norm_num] at h
  simp only [map_add, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, Nat.cast_one, Nat.cast_ofNat, sub_self,
    mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_one_pair, mzvP_mzvVec_eq_zero (Or.inl le_rfl), mzvP_one_singleton,
    pnat_two_add_one] at h
  rw [h]
  simp only [PNat.val_ofNat, Nat.cast_ofNat, TensorProduct.tmul_zero, zero_add, smul_add,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  norm_num [one_smul, add_assoc]

private lemma recCoprod_one_one_one :
    recCoprod (mzvVec [1, 1, 1]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [1, 1, 1] + mzvVec [1] ⊗ₜ[ℚ] mzvVec [1, 1] +
        mzvVec [1, 1] ⊗ₜ[ℚ] mzvVec [1] + mzvVec [1, 1, 1] ⊗ₜ[ℚ] 1 := by
  change recCoprod (mzvVec (List.replicate 3 1)) = _
  rw [recCoprod_replicate_one 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, List.replicate_zero]
  rw [← mzvShuffle_one_def]
  rfl

/-- Explicit evaluation $\Delta_{\ge 1}([2, 1, 1]) = \mathbf{1} \otimes [2, 1, 1] +
[2] \otimes [1, 1] + [2, 1] \otimes [1] + [2, 1, 1] \otimes \mathbf{1}$. -/
theorem recCoprod_two_one_one :
    recCoprod (mzvVec [2, 1, 1]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [2, 1, 1] + mzvVec [2] ⊗ₜ[ℚ] mzvVec [1, 1] +
        mzvVec [2, 1] ⊗ₜ[ℚ] mzvVec [1] + mzvVec [2, 1, 1] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 1, 1] ⟨0, by decide⟩
  have hinc : incIndexAt [1, 1, 1] ⟨0, by decide⟩ = [2, 1, 1] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_one_one] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at h
  rw [show ((1 : ℕ+).val : ℚ)⁻¹ = 1 by norm_num, one_smul,
    show ((0 : ℕ) + 1 : ℤ) = 1 by norm_num] at h
  simp only [map_add, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, indexDepth_triple, Nat.cast_one, Nat.cast_ofNat,
    sub_self, mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_one_triple, mzvP_mzvVec_eq_zero (Or.inl le_rfl), mzvP_one_singleton,
    mzvP_mzvVec_eq_zero (Or.inl (by decide)), mzvP_one_pair, pnat_one_add_one] at h
  simpa using h

/-- Step-by-step shifted-coderivation expansion of $\Delta_{\ge 1}([1, 2])$ from
$\Delta_{\ge 1}([1, 1])$ (`Shuffle_Hopf_AlgebraMZV.tex` lines 710–715):
$\Delta_{\ge 1}([1, 2]) = \mathbf{1} \otimes p_2([1, 1]) + [1] \otimes p_1([1]) +
[1, 1] \otimes p_0(\mathbf{1}) + p_2(\mathbf{1}) \otimes [1, 1] + p_2([1]) \otimes [1] +
p_2([1, 1]) \otimes \mathbf{1}$. -/
theorem recCoprod_one_two_step :
    recCoprod (mzvVec [1, 2]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvP 2 (mzvVec [1, 1]) +
        mzvVec [1] ⊗ₜ[ℚ] mzvP 1 (mzvVec [1]) + mzvVec [1, 1] ⊗ₜ[ℚ] mzvP 0 1 +
        mzvP 2 1 ⊗ₜ[ℚ] mzvVec [1, 1] + mzvP 2 (mzvVec [1]) ⊗ₜ[ℚ] mzvVec [1] +
        mzvP 2 (mzvVec [1, 1]) ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 1] ⟨1, by decide⟩
  have hinc : incIndexAt [1, 1] ⟨1, by decide⟩ = [1, 2] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_one] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h
  rw [show ((1 : ℕ+).val : ℚ)⁻¹ = 1 by norm_num, one_smul,
    show ((1 : ℕ) + 1 : ℤ) = 2 by norm_num] at h
  simp only [map_add, mzvCoprodStep_tmul_one_left, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, Nat.cast_one, Nat.cast_ofNat, sub_self,
    show (2 : ℤ) - 1 = 1 by norm_num] at h
  rw [h]
  abel

/-- Explicit evaluation $\Delta_{\ge 1}([1, 2]) = \mathbf{1} \otimes [1, 2] + [1] \otimes [2] -
[2] \otimes [1] + [1, 2] \otimes \mathbf{1}$. -/
theorem recCoprod_one_two :
    recCoprod (mzvVec [1, 2]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [1, 2] + mzvVec [1] ⊗ₜ[ℚ] mzvVec [2] -
        mzvVec [2] ⊗ₜ[ℚ] mzvVec [1] + mzvVec [1, 2] ⊗ₜ[ℚ] 1 := by
  rw [recCoprod_one_two_step, mzvP_two_pair, mzvP_one_singleton, mzvP_one_elem, mzvP_one_elem,
    mzvP_two_singleton, pnat_one_add_one]
  simp only [PNat.val_ofNat, Nat.cast_one, one_smul, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, add_zero, TensorProduct.neg_tmul]
  abel

/-- Explicit evaluation $\Delta_{\ge 1}([2, 2]) = \mathbf{1} \otimes [2, 2] + [2] \otimes [2] -
2 [3] \otimes [1] + [2, 2] \otimes \mathbf{1}$. -/
theorem recCoprod_two_two :
    recCoprod (mzvVec [2, 2]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [2, 2] + mzvVec [2] ⊗ₜ[ℚ] mzvVec [2] -
        (2 : ℚ) • (mzvVec [3] ⊗ₜ[ℚ] mzvVec [1]) + mzvVec [2, 2] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 2] ⟨0, by decide⟩
  have hinc : incIndexAt [1, 2] ⟨0, by decide⟩ = [2, 2] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_two] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at h
  rw [show ((1 : ℕ+).val : ℚ)⁻¹ = 1 by norm_num, one_smul,
    show ((0 : ℕ) + 1 : ℤ) = 1 by norm_num] at h
  simp only [map_add, map_sub, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, Nat.cast_one, Nat.cast_ofNat, sub_self,
    show (1 : ℤ) - 2 = -1 by norm_num, mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_one_pair, mzvP_mzvVec_eq_zero (Or.inl le_rfl), mzvP_one_singleton,
    mzvP_mzvVec_eq_zero (Or.inl le_rfl), mzvP_one_singleton, pnat_one_add_one,
    pnat_two_add_one] at h
  rw [h]
  simp only [PNat.val_ofNat, Nat.cast_one, Nat.cast_ofNat, one_smul, TensorProduct.tmul_zero,
    zero_add, ← TensorProduct.smul_tmul']

/-- Explicit evaluation $\Delta_{\ge 1}([1, 3]) = \mathbf{1} \otimes [1, 3] + [1] \otimes [3] -
[2] \otimes [2] + [3] \otimes [1] + [1, 3] \otimes \mathbf{1}$. -/
theorem recCoprod_one_three :
    recCoprod (mzvVec [1, 3]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [1, 3] + mzvVec [1] ⊗ₜ[ℚ] mzvVec [3] -
        mzvVec [2] ⊗ₜ[ℚ] mzvVec [2] + mzvVec [3] ⊗ₜ[ℚ] mzvVec [1] + mzvVec [1, 3] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 2] ⟨1, by decide⟩
  have hinc : incIndexAt [1, 2] ⟨1, by decide⟩ = [1, 3] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_two] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h
  rw [show ((2 : ℕ+).val : ℚ)⁻¹ = (2 : ℚ)⁻¹ by norm_num,
    show ((1 : ℕ) + 1 : ℤ) = 2 by norm_num] at h
  simp only [map_add, map_sub, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, Nat.cast_one, Nat.cast_ofNat, sub_self,
    show (2 : ℤ) - 1 = 1 by norm_num, mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_two_pair, mzvP_one_singleton, mzvP_two_singleton, mzvP_one_singleton,
    mzvP_two_singleton, pnat_one_add_one, pnat_two_add_one] at h
  rw [h]
  simp only [PNat.val_ofNat, Nat.cast_one, Nat.cast_ofNat, one_smul, smul_add, smul_sub,
    smul_neg, TensorProduct.tmul_smul, TensorProduct.neg_tmul, ← TensorProduct.smul_tmul',
    smul_smul]
  rw [show ((2 : ℚ)⁻¹ * 2) = 1 by norm_num, one_smul]
  abel_nf
  rw [← smul_assoc (-2 : ℤ) (2 : ℚ)⁻¹, show ((-2 : ℤ) • (2 : ℚ)⁻¹) = (-1 : ℚ) by norm_num,
    neg_one_smul, neg_one_smul, one_smul, one_smul, one_smul]

/-- Explicit evaluation $\Delta_{\ge 1}([1, 2, 1]) = \mathbf{1} \otimes [1, 2, 1] +
[1] \otimes [2, 1] - [2] \otimes [1, 1] + [1, 2] \otimes [1] + [1, 2, 1] \otimes \mathbf{1}$. -/
theorem recCoprod_one_two_one :
    recCoprod (mzvVec [1, 2, 1]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [1, 2, 1] + mzvVec [1] ⊗ₜ[ℚ] mzvVec [2, 1] -
        mzvVec [2] ⊗ₜ[ℚ] mzvVec [1, 1] + mzvVec [1, 2] ⊗ₜ[ℚ] mzvVec [1] +
        mzvVec [1, 2, 1] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 1, 1] ⟨1, by decide⟩
  have hinc : incIndexAt [1, 1, 1] ⟨1, by decide⟩ = [1, 2, 1] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_one_one] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h
  rw [show ((1 : ℕ+).val : ℚ)⁻¹ = 1 by norm_num, one_smul,
    show ((1 : ℕ) + 1 : ℤ) = 2 by norm_num] at h
  simp only [map_add, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, indexDepth_triple, Nat.cast_one, Nat.cast_ofNat,
    sub_self, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) - 3 = -1 by norm_num,
    mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_two_triple, mzvP_one_pair, mzvP_two_singleton,
    mzvP_mzvVec_eq_zero (Or.inl le_rfl), mzvP_two_pair, pnat_one_add_one] at h
  rw [h]
  simp only [PNat.val_ofNat, Nat.cast_one, one_smul, TensorProduct.tmul_zero, zero_add,
    TensorProduct.neg_tmul]
  abel

/-- Explicit evaluation $\Delta_{\ge 1}([1, 1, 2]) = \mathbf{1} \otimes [1, 1, 2] +
[1] \otimes [1, 2] + [1, 1] \otimes [2] - [2, 1] \otimes [1] - [1, 2] \otimes [1] +
[1, 1, 2] \otimes \mathbf{1}$. -/
theorem recCoprod_one_one_two :
    recCoprod (mzvVec [1, 1, 2]) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] mzvVec [1, 1, 2] + mzvVec [1] ⊗ₜ[ℚ] mzvVec [1, 2] +
        mzvVec [1, 1] ⊗ₜ[ℚ] mzvVec [2] - mzvVec [2, 1] ⊗ₜ[ℚ] mzvVec [1] -
        mzvVec [1, 2] ⊗ₜ[ℚ] mzvVec [1] + mzvVec [1, 1, 2] ⊗ₜ[ℚ] 1 := by
  have h := recCoprod_set_succ [1, 1, 1] ⟨2, by decide⟩
  have hinc : incIndexAt [1, 1, 1] ⟨2, by decide⟩ = [1, 1, 2] := by
    rw [incIndexAt_def]; decide
  rw [hinc, recCoprod_one_one_one] at h
  dsimp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h
  rw [show ((1 : ℕ+).val : ℚ)⁻¹ = 1 by norm_num, one_smul,
    show ((2 : ℕ) + 1 : ℤ) = 3 by norm_num] at h
  simp only [map_add, mzvCoprodStep_mzvP_one_tmul, mzvCoprodStep_tmul_mzvVec_left,
    indexDepth_singleton, indexDepth_pair, indexDepth_triple, Nat.cast_one, Nat.cast_ofNat,
    sub_self, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num,
    mzvP_one_elem, TensorProduct.tmul_zero, zero_add] at h
  rw [mzvP_three_triple, mzvP_two_pair, mzvP_mzvVec_eq_zero (Or.inr (by decide)),
    mzvP_one_singleton, mzvP_three_pair, pnat_one_add_one] at h
  rw [h]
  simp only [PNat.val_ofNat, Nat.cast_one, one_smul, TensorProduct.zero_tmul, add_zero,
    TensorProduct.neg_tmul, TensorProduct.add_tmul]
  abel

/-! ### Part 2: Section 2 Counit $\varepsilon_{\ge 1}$ (`eq:counit`) -/

/-- The counit $\varepsilon_{\ge 1} : \mathcal{H}_{\mathbb{Z}_{\ge 1}} \to \mathbb{Q}$
(`eq:counit`), sending $\mathbf{1} \mapsto 1$ and every nonempty index $[\vec{s}] \mapsto 0$. -/
noncomputable def mzvCounit : MzvShuffleAlgebra →ₗ[ℚ] ℚ :=
  mzvBasis.constr ℚ fun s ↦ match s with | [] => 1 | _ :: _ => 0

theorem mzvCounit_def :
    mzvCounit = mzvBasis.constr ℚ fun s ↦ match s with | [] => 1 | _ :: _ => 0 := by
  rfl

/-- Evaluation of `mzvCounit` on a basis vector `mzvVec s`. -/
@[simp, grind =]
theorem mzvCounit_mzvVec (s : List ℕ+) :
    mzvCounit (mzvVec s) = if s = [] then 1 else 0 := by
  conv_lhs => rw [← mzvBasis_apply s, mzvCounit_def, Module.Basis.constr_basis]
  cases s <;> rfl

/-- Evaluation $\varepsilon_{\ge 1}(\mathbf{1}) = 1$. -/
@[simp, grind =]
theorem mzvCounit_one : mzvCounit 1 = 1 := by
  rw [mzvShuffle_one_def, mzvCounit_mzvVec, ite_eq_left rfl]

/-- Evaluation $\varepsilon_{\ge 1}([a :: s]) = 0$ on every nonempty index tuple. -/
@[grind =]
theorem mzvCounit_mzvVec_cons (a : ℕ+) (s : List ℕ+) :
    mzvCounit (mzvVec (a :: s)) = 0 := by
  rw [mzvCounit_mzvVec, ite_eq_right (List.cons_ne_nil a s)]

/-- `mzvCounit` vanishes on every positive-weight component `mzvWeightSubmodule m` ($m > 0$). -/
theorem mzvCounit_eq_zero_of_mem_mzvWeightSubmodule {m : ℕ} (hm : 0 < m)
    {x : MzvShuffleAlgebra} (hx : x ∈ mzvWeightSubmodule m) :
    mzvCounit x = 0 := by
  rw [mzvWeightSubmodule_def] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun q _ _ ha ↦ by simp [ha]) hx
  rintro _ ⟨s, rfl, rfl⟩
  cases s with
  | nil => simp at hm
  | cons a s' => exact mzvCounit_mzvVec_cons a s'

/-- `mzvCounit` coincides with the constant-term coordinate `x.toFinsupp []`. -/
theorem mzvCounit_eq_coeff_nil (x : MzvShuffleAlgebra) :
    mzvCounit x = x.toFinsupp [] := by
  have hx := mzvBasis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
  conv_lhs => rw [← hx, map_sum]
  simp only [map_smul, mzvBasis_apply, mzvCounit_mzvVec, smul_eq_mul, mzvBasis_repr]
  by_cases hmem : ([] : List ℕ+) ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single []]
    · simp
    · intro s _ hs; simp [hs]
    · intro hnot; exact absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    split_ifs with hnil
    · exact absurd (hnil ▸ hs) hmem
    · simp

/-- Kernel of $\varepsilon_{\ge 1}$ equals the direct sum of positive-weight components
$\bigoplus_{m \ge 1} \mathbb{Q} H_m$. -/
theorem ker_mzvCounit_eq_iSup_pos :
    LinearMap.ker mzvCounit = ⨆ n : ℕ, mzvWeightSubmodule (n + 1) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, mzvCounit_eq_coeff_nil] at hx
    have hlin := mzvBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [← hlin]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    have hne : s ≠ [] := fun hnil ↦ by
      rw [hnil, mzvBasis_repr, Finsupp.mem_support_iff] at hs
      exact hs hx
    cases s with
    | nil => exact absurd rfl hne
    | cons a s' =>
      have hpos : 0 < indexWeight (a :: s') := by
        rw [indexWeight_cons]; have := a.pos; omega
      have hsub : mzvWeightSubmodule (indexWeight (a :: s')) ≤
          ⨆ n : ℕ, mzvWeightSubmodule (n + 1) := by
        rw [show indexWeight (a :: s') = (indexWeight (a :: s') - 1) + 1 by omega]
        exact le_iSup (fun n ↦ mzvWeightSubmodule (n + 1)) (indexWeight (a :: s') - 1)
      rw [mzvBasis_apply]
      exact hsub (mzvVec_mem_mzvWeightSubmodule (a :: s'))
  · refine iSup_le fun n x hx ↦ ?_
    rw [LinearMap.mem_ker]
    exact mzvCounit_eq_zero_of_mem_mzvWeightSubmodule (Nat.succ_pos n) hx

/-- Multiplicativity of $\varepsilon_{\ge 1}$ on `MzvShuffleAlgebra`. -/
theorem mzvCounit_mul (x y : MzvShuffleAlgebra) :
    mzvCounit (x * y) = mzvCounit x * mzvCounit y := by
  have hbasis : ∀ s t : List ℕ+,
      mzvCounit (mzvVec s * mzvVec t) = mzvCounit (mzvVec s) * mzvCounit (mzvVec t) := by
    intro s t
    cases s with
    | nil => rw [← mzvShuffle_one_def, one_mul, mzvCounit_one, one_mul]
    | cons a s' =>
      cases t with
      | nil => rw [← mzvShuffle_one_def, mul_one, mzvCounit_one, mul_one]
      | cons b t' =>
        have hm : 0 < indexWeight (a :: s') + indexWeight (b :: t') := by
          have := a.pos
          simp only [indexWeight_cons]
          omega
        rw [mzvCounit_eq_zero_of_mem_mzvWeightSubmodule hm
          (mzvVec_mul_mem_mzvWeightSubmodule _ _), mzvCounit_mzvVec_cons, zero_mul]
  have hx := mzvBasis.linearCombination_repr x
  have hy := mzvBasis.linearCombination_repr y
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx hy
  conv_lhs => rw [← hx, ← hy, Finset.sum_mul]
  rw [map_sum]
  conv_rhs => rw [← hx, ← hy, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, mzvBasis_apply, mzvBasis_apply, hbasis,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The counit $\varepsilon_{\ge 1}$ packaged as a $\mathbb{Q}$-algebra homomorphism
`MzvShuffleAlgebra →ₐ[ℚ] ℚ`. -/
noncomputable def mzvCounitAlgHom : MzvShuffleAlgebra →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap mzvCounit mzvCounit_one mzvCounit_mul

@[simp, grind =]
theorem mzvCounitAlgHom_apply (x : MzvShuffleAlgebra) :
    mzvCounitAlgHom x = mzvCounit x := by
  rfl

/-! ### Part 3: Section 4.1 Morphism $\psi$ (`prop:psimorphism`, `eq:psi`) -/

/-- Letter projection $x_0 \mapsto x_0$, $x_i \mapsto x_1$ ($i \ge 1$) from `ℕ` to
`HoffmanLetter`. -/
def infLetterToHoffman (n : ℕ) : HoffmanLetter :=
  if n = 0 then .x else .y

theorem infLetterToHoffman_def (n : ℕ) :
    infLetterToHoffman n = if n = 0 then .x else .y := by
  rfl

@[simp, grind =]
theorem infLetterToHoffman_zero : infLetterToHoffman 0 = .x := by
  rfl

@[simp, grind =]
theorem infLetterToHoffman_succ (n : ℕ) : infLetterToHoffman (n + 1) = .y := by
  rfl

@[simp, grind =]
theorem infLetterToHoffman_pnat (i : ℕ+) : infLetterToHoffman i.val = .y :=
  ite_eq_right i.ne_zero

/-- Word projection `InfWord → TwoLetterWord` mapping $x_0 \mapsto x_0$ and $x_i \mapsto x_1$
for all $i \ge 1$. -/
def infToTwoLetterWord (w : InfWord) : TwoLetterWord :=
  FreeMonoid.ofList (w.toList.map infLetterToHoffman)

theorem infToTwoLetterWord_def (w : InfWord) :
    infToTwoLetterWord w = FreeMonoid.ofList (w.toList.map infLetterToHoffman) := by
  rfl

@[simp, grind =]
theorem infToTwoLetterWord_one : infToTwoLetterWord 1 = 1 := by
  rfl

@[simp, grind =]
theorem infToTwoLetterWord_of (n : ℕ) :
    infToTwoLetterWord (FreeMonoid.of n) = FreeMonoid.of (infLetterToHoffman n) := by
  rfl

@[simp, grind =]
theorem infToTwoLetterWord_mul (u v : InfWord) :
    infToTwoLetterWord (u * v) = infToTwoLetterWord u * infToTwoLetterWord v := by
  apply FreeMonoid.toListEquiv.injective
  simp [infToTwoLetterWord_def, FreeMonoid.toList_mul]

@[simp, grind =]
theorem infToTwoLetterWord_pow (u : InfWord) (k : ℕ) :
    infToTwoLetterWord (u ^ k) = infToTwoLetterWord u ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, infToTwoLetterWord_mul, ih, pow_succ]

/-- `infToTwoLetterWord` sends every distinct-variable word `wordOfChenIdx idx` to
`twoLetterWordOfIndex (idx.entries.map Prod.fst)`. -/
@[simp, grind =]
theorem infToTwoLetterWord_wordOfChenIdx (idx : ChenIdx) :
    infToTwoLetterWord (wordOfChenIdx idx) =
      twoLetterWordOfIndex (idx.entries.map Prod.fst) := by
  rcases idx with ⟨l, hl⟩
  induction l with
  | nil =>
    change infToTwoLetterWord (wordOfChenIdx ChenIdx.empty) = twoLetterWordOfIndex []
    simp
  | cons p rest ih =>
    rcases p with ⟨s, i⟩
    have hi : i ∉ rest.map Prod.snd := (List.nodup_cons.mp hl).1
    have hrest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hl).2
    let idxRest : ChenIdx := ⟨rest, hrest⟩
    have hcons : (⟨(s, i) :: rest, hl⟩ : ChenIdx) = idxRest.cons s i hi := rfl
    rw [hcons, wordOfChenIdx_cons, infToTwoLetterWord_mul, infToTwoLetterWord_mul,
      infToTwoLetterWord_pow, infToTwoLetterWord_of, infToTwoLetterWord_of,
      infLetterToHoffman_zero, infLetterToHoffman_pnat, ChenIdx.cons_entries, List.map_cons,
      twoLetterWordOfIndex_cons, ih hrest]

private lemma infListShuffle_map_infLetter (u v : List ℕ) :
    (infListShuffle u v).map (List.map infLetterToHoffman) =
      listShuffle (u.map infLetterToHoffman) (v.map infLetterToHoffman) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      simp only [infListShuffle_cons_cons, List.map_cons, listShuffle_cons_cons,
        List.map_append]
      congr 1
      · have h1 := congrArg (List.map (infLetterToHoffman a :: ·)) (ihu (b :: v))
        simp only [List.map_cons, List.map_map, Function.comp_def] at h1 ⊢
        exact h1
      · have h2 := congrArg (List.map (infLetterToHoffman b :: ·)) ihv
        simp only [List.map_cons, List.map_map, Function.comp_def] at h2 ⊢
        exact h2

private lemma infWordShuffleList_map_infToTwoLetterWord (u v : InfWord) :
    (infWordShuffleList u v).map infToTwoLetterWord =
      wordShuffle (infToTwoLetterWord u) (infToTwoLetterWord v) := by
  rw [infWordShuffleList_def, wordShuffle_def, infToTwoLetterWord_def, infToTwoLetterWord_def,
    FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, ← infListShuffle_map_infLetter,
    List.map_map, List.map_map]
  rfl

private noncomputable def infWordToTwoLetterLinear :
    InfWordShuffleAlgebra →ₗ[ℚ] TwoLetterShuffleAlg where
  toFun x := TwoLetterShuffleAlg.ofHoffman
    (Finsupp.linearCombination ℚ
      (fun w : InfWord ↦ MonoidAlgebra.single (infToTwoLetterWord w) (1 : ℚ))
      ((MonoidAlgebra.coeffLinearEquiv ℚ) x.toMonoidAlg))
  map_add' x y := by
    apply TwoLetterShuffleAlg.ext
    simp only [TwoLetterShuffleAlg.toHoffman_ofHoffman, InfWordShuffleAlgebra.toMonoidAlg_add,
      map_add, TwoLetterShuffleAlg.toHoffman_add]
  map_smul' q x := by
    apply TwoLetterShuffleAlg.ext
    simp only [TwoLetterShuffleAlg.toHoffman_ofHoffman, InfWordShuffleAlgebra.toMonoidAlg_smul,
      map_smul, RingHom.id_apply, TwoLetterShuffleAlg.toHoffman_smul]

private lemma infWordToTwoLetterLinear_singleWord (w : InfWord) (c : ℚ) :
    infWordToTwoLetterLinear (InfWordShuffleAlgebra.singleWord w c) =
      TwoLetterShuffleAlg.single (infToTwoLetterWord w) c := by
  apply TwoLetterShuffleAlg.ext
  rw [TwoLetterShuffleAlg.toHoffman_single]
  dsimp only [infWordToTwoLetterLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TwoLetterShuffleAlg.toHoffman_ofHoffman, InfWordShuffleAlgebra.toMonoidAlg_singleWord,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private noncomputable def ofMonoidAlgLinear :
    MonoidAlgebra ℚ InfWord →ₗ[ℚ] InfWordShuffleAlgebra where
  toFun := InfWordShuffleAlgebra.ofMonoidAlg
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma infWord_linear_eq_of_singleWord {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : InfWordShuffleAlgebra →ₗ[ℚ] V}
    (h : ∀ w : InfWord, L₁ (InfWordShuffleAlgebra.singleWord w 1) =
      L₂ (InfWordShuffleAlgebra.singleWord w 1)) : L₁ = L₂ := by
  have hcomp : L₁.comp ofMonoidAlgLinear = L₂.comp ofMonoidAlgLinear := by
    ext w
    change L₁ (InfWordShuffleAlgebra.ofMonoidAlg (MonoidAlgebra.single w 1)) =
      L₂ (InfWordShuffleAlgebra.ofMonoidAlg (MonoidAlgebra.single w 1))
    rw [← InfWordShuffleAlgebra.singleWord_def]
    exact h w
  have hof : ∀ y : InfWordShuffleAlgebra, ofMonoidAlgLinear y.toMonoidAlg = y := fun y ↦
    InfWordShuffleAlgebra.ofMonoidAlg_toMonoidAlg y
  ext x
  rw [← hof x, ← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, hof]

private lemma infWordToTwoLetterLinear_mul (f g : InfWordShuffleAlgebra) :
    infWordToTwoLetterLinear (f * g) =
      infWordToTwoLetterLinear f * infWordToTwoLetterLinear g := by
  refine LinearMap.congr_fun (infWord_linear_eq_of_singleWord
    (L₁ := infWordToTwoLetterLinear.comp (LinearMap.mul ℚ InfWordShuffleAlgebra f))
    (L₂ := (LinearMap.mul ℚ TwoLetterShuffleAlg
        (infWordToTwoLetterLinear f)).comp infWordToTwoLetterLinear)
    fun v ↦ ?_) g
  refine LinearMap.congr_fun (infWord_linear_eq_of_singleWord
    (L₁ := infWordToTwoLetterLinear.comp ((LinearMap.mul ℚ InfWordShuffleAlgebra).flip
        (InfWordShuffleAlgebra.singleWord v 1)))
    (L₂ := ((LinearMap.mul ℚ TwoLetterShuffleAlg).flip
        (infWordToTwoLetterLinear (InfWordShuffleAlgebra.singleWord v 1))).comp
        infWordToTwoLetterLinear)
    fun u ↦ ?_) f
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    infWordToTwoLetterLinear_singleWord, infWordShuffle_single,
    TwoLetterShuffleAlg.single_mul_single, mul_one, one_smul, map_list_sum, List.map_map]
  have hmap :
      ((infWordShuffleList u v).map
          (infWordToTwoLetterLinear ∘ fun w ↦ InfWordShuffleAlgebra.singleWord w 1)) =
        (wordShuffle (infToTwoLetterWord u) (infToTwoLetterWord v)).map
          fun w ↦ TwoLetterShuffleAlg.single w 1 := by
    rw [← infWordShuffleList_map_infToTwoLetterWord, List.map_map]
    refine List.map_congr_left fun w _ ↦ ?_
    exact infWordToTwoLetterLinear_singleWord w 1
  rw [hmap]

/-- The $\mathbb{Q}$-algebra homomorphism $(\mathbb{Q} W, \sha) \to
(\mathbb{Q}\langle x_0, x_1\rangle, \sha)$ sending $x_0 \mapsto x_0$ and $x_i \mapsto x_1$
($i \ge 1$). -/
noncomputable def infWordToTwoLetter : InfWordShuffleAlgebra →ₐ[ℚ] TwoLetterShuffleAlg :=
  AlgHom.ofLinearMap infWordToTwoLetterLinear
    (by
      rw [← InfWordShuffleAlgebra.singleWord_one_one, infWordToTwoLetterLinear_singleWord,
        infToTwoLetterWord_one, TwoLetterShuffleAlg.single_one_one])
    infWordToTwoLetterLinear_mul

@[simp, grind =]
theorem infWordToTwoLetter_singleWord (w : InfWord) (c : ℚ) :
    infWordToTwoLetter (InfWordShuffleAlgebra.singleWord w c) =
      TwoLetterShuffleAlg.single (infToTwoLetterWord w) c :=
  infWordToTwoLetterLinear_singleWord w c

theorem infWordToTwoLetter_singleWord_wordOfChenIdx (idx : ChenIdx) :
    infWordToTwoLetter (InfWordShuffleAlgebra.singleWord (wordOfChenIdx idx) 1) =
      TwoLetterShuffleAlg.single (twoLetterWordOfIndex (idx.entries.map Prod.fst)) 1 := by
  rw [infWordToTwoLetter_singleWord, infToTwoLetterWord_wordOfChenIdx]

/-- The algebra homomorphism $\psi : (\mathbb{Q} W, \sha) \to
(\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1, \sha)$ (`eq:psi`),
obtained by composing `infWordToTwoLetter` with the shuffle retraction
`twoLetterShuffleRetract`. -/
noncomputable def psiAlgHom : InfWordShuffleAlgebra →ₐ[ℚ] TwoLetterShuffleSubalg :=
  twoLetterShuffleRetract.comp infWordToTwoLetter

theorem psiAlgHom_def : psiAlgHom = twoLetterShuffleRetract.comp infWordToTwoLetter := by
  rfl

@[grind =]
theorem psiAlgHom_one : psiAlgHom 1 = 1 :=
  map_one psiAlgHom

@[simp, grind =]
theorem psiAlgHom_singleWord_of_endX1 {w : InfWord} (hw : IsEndX1Word (infToTwoLetterWord w))
    (c : ℚ) :
    (psiAlgHom (InfWordShuffleAlgebra.singleWord w c) : TwoLetterShuffleAlg) =
      TwoLetterShuffleAlg.single (infToTwoLetterWord w) c := by
  rw [psiAlgHom_def, AlgHom.comp_apply, infWordToTwoLetter_singleWord,
    twoLetterShuffleRetract_single_of_endX1 hw c]

@[simp, grind =]
theorem psiAlgHom_singleWord_wordOfChenIdx (idx : ChenIdx) :
    (psiAlgHom (InfWordShuffleAlgebra.singleWord (wordOfChenIdx idx) 1) : TwoLetterShuffleAlg) =
      TwoLetterShuffleAlg.single (twoLetterWordOfIndex (idx.entries.map Prod.fst)) 1 := by
  rw [psiAlgHom_singleWord_of_endX1, infToTwoLetterWord_wordOfChenIdx]
  rw [infToTwoLetterWord_wordOfChenIdx]
  exact isEndX1Word_twoLetterWordOfIndex _

/-- `psiAlgHom` maps the basis vector `distinctWordBasis idx` to `rhoAlgEquiv (mzvVec ...)`. -/
theorem psiAlgHom_coe_distinctWordBasis (idx : ChenIdx) :
    psiAlgHom (distinctWordBasis idx : InfWordShuffleAlgebra) =
      rhoAlgEquiv (mzvVec (idx.entries.map Prod.fst)) := by
  apply Subtype.ext
  rw [coe_distinctWordBasis, psiAlgHom_singleWord_wordOfChenIdx, rhoAlgEquiv_mzvVec]

/-- Full commutative locality algebra structure on `TwoLetterShuffleSubalg`. -/
noncomputable instance instLocalityCommAlgebraTwoLetterShuffleSubalg :
    LocalityCommAlgebra ℚ TwoLetterShuffleSubalg :=
  fullLocalityCommAlgebra ℚ TwoLetterShuffleSubalg

/-- Full commutative locality algebra structure on `MzvShuffleAlgebra`. -/
noncomputable instance instLocalityCommAlgebraMzvShuffleAlgebra :
    LocalityCommAlgebra ℚ MzvShuffleAlgebra :=
  fullLocalityCommAlgebra ℚ MzvShuffleAlgebra

theorem twoLetterShuffleSubalg_isLocal (x y : TwoLetterShuffleSubalg) : IsLocal x y :=
  trivial

@[simp]
theorem lmul_twoLetterShuffleSubalg (x y : TwoLetterShuffleSubalg) (h : IsLocal x y) :
    lmul x y h = x * y := by
  rfl

theorem mzvShuffleAlgebra_isLocal (x y : MzvShuffleAlgebra) : IsLocal x y :=
  trivial

@[simp]
theorem lmul_mzvShuffleAlgebra (x y : MzvShuffleAlgebra) (h : IsLocal x y) :
    lmul x y h = x * y := by
  rfl

/-- Proposition 4.1 (`prop:psimorphism`): restriction of $\psi$ to a locality algebra
homomorphism $(\mathbb{Q} W_1, \top_{\mathbb{Q} W_1}, \sha) \to
(\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1, \top_{\mathrm{full}}, \sha)$.
-/
noncomputable def psiLocalityHom :
    LocalityAlgHom ℚ DistinctWordSpace TwoLetterShuffleSubalg where
  toLinearMap := psiAlgHom.toLinearMap.comp DistinctWordSpace.subtype
  map_isLocal' _ := trivial
  map_lmul' {u v} huv := by
    change psiAlgHom ((lmul u v huv : DistinctWordSpace) : InfWordShuffleAlgebra) =
      psiAlgHom (u : InfWordShuffleAlgebra) * psiAlgHom (v : InfWordShuffleAlgebra)
    rw [coe_lmul_distinctWordSpace, map_mul]
  map_one' := by
    change psiAlgHom ((1 : DistinctWordSpace) : InfWordShuffleAlgebra) = 1
    rw [coe_one_distinctWordSpace, map_one]

@[simp, grind =]
theorem psiLocalityHom_apply (u : DistinctWordSpace) :
    psiLocalityHom u = psiAlgHom (u : InfWordShuffleAlgebra) := by
  rfl

theorem psiLocalityHom_distinctWordBasis (idx : ChenIdx) :
    psiLocalityHom (distinctWordBasis idx) = rhoAlgEquiv (mzvVec (idx.entries.map Prod.fst)) :=
  psiAlgHom_coe_distinctWordBasis idx

/-! ### Part 4: Section 4.1 Descent Projection $\pi$ and $\pi \otimes \pi$ -/

/-- Promotion of `rhoAlgEquiv` to a locality algebra isomorphism
$(\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \top_{\mathrm{full}}, \overline{\sha}) \xrightarrow{\sim}
(\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1, \top_{\mathrm{full}}, \sha)$.
-/
noncomputable def rhoLocalityAlgEquiv :
    LocalityAlgEquiv ℚ MzvShuffleAlgebra TwoLetterShuffleSubalg where
  toLinearEquiv := rhoAlgEquiv.toLinearEquiv
  map_isLocal_iff' := Iff.rfl
  map_lmul' {_ _} _ := map_mul rhoAlgEquiv _ _
  map_one' := map_one rhoAlgEquiv

@[simp, grind =]
theorem rhoLocalityAlgEquiv_apply (x : MzvShuffleAlgebra) :
    rhoLocalityAlgEquiv x = rhoAlgEquiv x := by
  rfl

@[simp, grind =]
theorem rhoLocalityAlgEquiv_symm_apply (y : TwoLetterShuffleSubalg) :
    rhoLocalityAlgEquiv.symm y = rhoAlgEquiv.symm y := by
  apply rhoAlgEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  exact rhoLocalityAlgEquiv.apply_symm_apply y

/-- Corollary 4.4 (`coro:pi`): the descent projection $\pi = \rho^{-1} \circ \psi \circ \phi :
\mathbb{Q} F^{\mathrm{Ch}} \to \mathcal{H}_{\mathbb{Z}_{\ge 1}}$ as a locality algebra
homomorphism. -/
noncomputable def piHom : LocalityAlgHom ℚ ChenFractionSpace MzvShuffleAlgebra :=
  (rhoLocalityAlgEquiv.symm.toLocalityAlgHom.comp psiLocalityHom).comp
    phiLocalityAlgEquiv.toLocalityAlgHom

theorem piHom_def :
    piHom = (rhoLocalityAlgEquiv.symm.toLocalityAlgHom.comp psiLocalityHom).comp
      phiLocalityAlgEquiv.toLocalityAlgHom := by
  rfl

theorem piHom_apply (f : ChenFractionSpace) :
    piHom f = rhoAlgEquiv.symm (psiLocalityHom (phiLocalityAlgEquiv f)) := by
  rw [piHom_def, LocalityAlgHom.comp_apply, LocalityAlgHom.comp_apply,
    LocalityAlgEquiv.coe_toLocalityAlgHom, LocalityAlgEquiv.coe_toLocalityAlgHom,
    rhoLocalityAlgEquiv_symm_apply]

/-- Commutative diagram (`eq:phipsidiag`): $\rho \circ \pi = \psi \circ \phi$. -/
theorem piHom_eq_comp (f : ChenFractionSpace) :
    rhoAlgEquiv (piHom f) = psiLocalityHom (phiLocalityAlgEquiv f) := by
  rw [piHom_apply, AlgEquiv.apply_symm_apply]

@[grind =]
theorem piHom_one : piHom 1 = 1 :=
  piHom.map_one

theorem piHom_lmul {f g : ChenFractionSpace} (hfg : IsLocal f g) :
    piHom (lmul f g hfg) = piHom f * piHom g :=
  piHom.map_lmul hfg

/-- Explicit evaluation $\pi\binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}} = [s_1, \dots, s_k]$.
-/
@[simp, grind =]
theorem piHom_chenFrac (idx : ChenIdx) :
    piHom (chenFrac idx) = mzvVec (idx.entries.map Prod.fst) := by
  rw [piHom_apply, phiLocalityAlgEquiv_chenFrac, psiLocalityHom_distinctWordBasis,
    AlgEquiv.symm_apply_apply]

private lemma map_fst_zip_eq :
    ∀ (s xs : List ℕ+), s.length = xs.length → (List.zip s xs).map Prod.fst = s
  | [], [], _ => rfl
  | a :: s, _ :: xs, h => congrArg (a :: ·) (map_fst_zip_eq s xs (Nat.succ.inj h))

/-- Evaluation of `piHom` on `chenFrac (ChenIdx.ofLists s xs hlen hnodup)`. -/
@[grind =]
theorem piHom_chenFrac_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) :
    piHom (chenFrac (ChenIdx.ofLists s xs hlen hnodup)) = mzvVec s := by
  rw [piHom_chenFrac, ChenIdx.ofLists_entries, map_fst_zip_eq s xs hlen]

/-- Surjectivity of $\pi : \mathbb{Q} F^{\mathrm{Ch}} \to \mathcal{H}_{\mathbb{Z}_{\ge 1}}$. -/
theorem piHom_surjective : Function.Surjective piHom := by
  intro x
  have hx := mzvBasis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
  let varsFor : List ℕ+ → List ℕ+ := fun s ↦
    List.ofFn fun r : Fin s.length ↦ Nat.toPNat (r.val + 1) (Nat.succ_pos r.val)
  have hlen : ∀ s : List ℕ+, s.length = (varsFor s).length := fun s ↦
    (List.length_ofFn (f := fun r : Fin s.length ↦
      Nat.toPNat (r.val + 1) (Nat.succ_pos r.val))).symm
  have hnodup : ∀ s : List ℕ+, (varsFor s).Nodup := fun s ↦ by
    refine List.nodup_ofFn.mpr fun i j hij ↦ ?_
    exact Fin.ext (Nat.succ.inj (congrArg PNat.val hij))
  refine ⟨∑ s ∈ x.toFinsupp.support,
      x.toFinsupp s • chenFrac (ChenIdx.ofLists s (varsFor s) (hlen s) (hnodup s)), ?_⟩
  change piHom.toLinearMap (∑ s ∈ x.toFinsupp.support, _) = x
  rw [map_sum]
  conv_rhs => rw [← hx, mzvBasis_repr]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul]
  change x.toFinsupp s • piHom (chenFrac (ChenIdx.ofLists s (varsFor s) (hlen s) (hnodup s))) =
    x.toFinsupp s • mzvBasis s
  rw [piHom_chenFrac_ofLists, mzvBasis_apply]

private lemma indexWeight_map_fst_eq_weight :
    ∀ (l : List (ℕ+ × ℕ+)) (hl : (l.map Prod.snd).Nodup),
      indexWeight (l.map Prod.fst) = (⟨l, hl⟩ : ChenIdx).weight
  | [], _ => by
    rw [List.map_nil, indexWeight_nil]
    exact ChenIdx.weight_empty.symm
  | (s, i) :: rest, hl => by
    have hi : i ∉ rest.map Prod.snd := (List.nodup_cons.mp hl).1
    have hrest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hl).2
    let idxRest : ChenIdx := ⟨rest, hrest⟩
    have hcons : (⟨(s, i) :: rest, hl⟩ : ChenIdx) = idxRest.cons s i hi := rfl
    rw [hcons, ChenIdx.weight_cons, List.map_cons, indexWeight_cons,
      indexWeight_map_fst_eq_weight rest hrest]

/-- Weight preservation: $\pi$ maps `chenWeightSubmodule m` into `mzvWeightSubmodule m`. -/
theorem piHom_mem_mzvWeightSubmodule {m : ℕ} {f : ChenFractionSpace}
    (hf : f ∈ chenWeightSubmodule m) :
    piHom f ∈ mzvWeightSubmodule m := by
  rw [chenWeightSubmodule_def] at hf
  change piHom.toLinearMap f ∈ mzvWeightSubmodule m
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun q _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ q ha) hf
  rintro _ ⟨idx, rfl, rfl⟩
  change piHom (chenFrac idx) ∈ mzvWeightSubmodule idx.weight
  rw [piHom_chenFrac, ← indexWeight_map_fst_eq_weight idx.entries idx.nodup_vars]
  exact mzvVec_mem_mzvWeightSubmodule (idx.entries.map Prod.fst)

/-- The tensor product linear map $\pi \otimes \pi :
\mathbb{Q} F^{\mathrm{Ch}} \otimes_{\mathbb{Q}} \mathbb{Q} F^{\mathrm{Ch}} \to
\mathcal{H}_{\mathbb{Z}_{\ge 1}} \otimes_{\mathbb{Q}} \mathcal{H}_{\mathbb{Z}_{\ge 1}}$. -/
noncomputable def piTensor :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ]
      MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  TensorProduct.map piHom.toLinearMap piHom.toLinearMap

theorem piTensor_def :
    piTensor = TensorProduct.map piHom.toLinearMap piHom.toLinearMap := by
  rfl

@[simp, grind =]
theorem piTensor_tmul (a b : ChenFractionSpace) :
    piTensor (a ⊗ₜ[ℚ] b) = piHom a ⊗ₜ[ℚ] piHom b := by
  rfl

@[grind =]
theorem piTensor_one :
    piTensor ((1 : ChenFractionSpace) ⊗ₜ[ℚ] 1) = 1 := by
  rw [piTensor_tmul, piHom_one, ← Algebra.TensorProduct.one_def]

/-- Pure-tensor multiplicativity of $\pi \otimes \pi$ on componentwise local pairs
(`rem:piotimespiishomo`). -/
theorem piTensor_tmul_lmul {a₁ a₂ b₁ b₂ : ChenFractionSpace}
    (h₁ : IsLocal a₁ b₁) (h₂ : IsLocal a₂ b₂) :
    piTensor (lmul a₁ b₁ h₁ ⊗ₜ[ℚ] lmul a₂ b₂ h₂) =
      piTensor (a₁ ⊗ₜ[ℚ] a₂) * piTensor (b₁ ⊗ₜ[ℚ] b₂) := by
  rw [piTensor_tmul, piHom_lmul h₁, piHom_lmul h₂, ← Algebra.TensorProduct.tmul_mul_tmul,
    piTensor_tmul, piTensor_tmul]

/-- Remark 4.5 (`rem:piotimespiishomo`): compatibility of $\pi \otimes \pi$ with
`listTensorLmul`, via `LocalityAlgHom.map_listTensorLmul` and
`fullLocalityAlgebra_listTensorLmul`. -/
theorem piTensor_listTensorLmul
    (s t : List (ChenFractionSpace × ChenFractionSpace))
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    piTensor (listTensorLmul s t hloc) =
      (s.map fun p ↦ piHom p.1 ⊗ₜ[ℚ] piHom p.2).sum *
        (t.map fun q ↦ piHom q.1 ⊗ₜ[ℚ] piHom q.2).sum := by
  rw [piTensor_def, piHom.map_listTensorLmul s t hloc]
  have hfull := fullLocalityAlgebra_listTensorLmul (R := ℚ) (A := MzvShuffleAlgebra)
    (s.map fun p ↦ (piHom p.1, piHom p.2)) (t.map fun q ↦ (piHom q.1, piHom q.2))
  convert hfull using 1
  simp [List.map_map, Function.comp_def]

/-- Product-of-images formulation of `piTensor_listTensorLmul`. -/
theorem piTensor_listTensorLmul_eq_mul
    (s t : List (ChenFractionSpace × ChenFractionSpace))
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    piTensor (listTensorLmul s t hloc) =
      piTensor (s.map fun p ↦ p.1 ⊗ₜ[ℚ] p.2).sum *
        piTensor (t.map fun q ↦ q.1 ⊗ₜ[ℚ] q.2).sum := by
  rw [piTensor_listTensorLmul s t hloc, map_list_sum, map_list_sum, List.map_map, List.map_map]
  rfl

/-- Componentwise local product on tensor products `(M₁ ⊗ M₂)` and `(N₁ ⊗ N₂)` of pairwise
local submodules in `ChenFractionSpace`. -/
noncomputable def chenTensorLmulSubmodule
    {M₁ N₁ M₂ N₂ : Submodule ℚ ChenFractionSpace}
    (h₁ : IsLocalPairSubmodule M₁ N₁) (h₂ : IsLocalPairSubmodule M₂ N₂) :
    (M₁ ⊗[ℚ] M₂) →ₗ[ℚ] (N₁ ⊗[ℚ] N₂) →ₗ[ℚ] ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  TensorProduct.lift
    { toFun := fun a₁ ↦
        { toFun := fun a₂ ↦ TensorProduct.map (lmulSubmodule h₁ a₁) (lmulSubmodule h₂ a₂)
          map_add' := fun x y ↦ by rw [map_add, TensorProduct.map_add_right]
          map_smul' := fun q x ↦ by
            rw [map_smul, TensorProduct.map_smul_right]; rfl }
      map_add' := fun x y ↦ LinearMap.ext fun a₂ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.map_add_left]
      map_smul' := fun q x ↦ LinearMap.ext fun a₂ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          TensorProduct.map_smul_left, RingHom.id_apply] }

@[simp]
theorem chenTensorLmulSubmodule_tmul
    {M₁ N₁ M₂ N₂ : Submodule ℚ ChenFractionSpace}
    (h₁ : IsLocalPairSubmodule M₁ N₁) (h₂ : IsLocalPairSubmodule M₂ N₂)
    (a₁ : M₁) (a₂ : M₂) (b₁ : N₁) (b₂ : N₂) :
    chenTensorLmulSubmodule h₁ h₂ (a₁ ⊗ₜ[ℚ] a₂) (b₁ ⊗ₜ[ℚ] b₂) =
      lmul a₁.1 b₁.1 (h₁ a₁.1 a₁.2 b₁.1 b₁.2) ⊗ₜ[ℚ]
        lmul a₂.1 b₂.1 (h₂ a₂.1 a₂.2 b₂.1 b₂.2) := by
  simp only [chenTensorLmulSubmodule, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.map_tmul, lmulSubmodule_apply]

/-- Multiplicativity of $\pi \otimes \pi$ on `chenTensorLmulSubmodule`
(`rem:piotimespiishomo`). -/
theorem piTensor_chenTensorLmulSubmodule
    {M₁ N₁ M₂ N₂ : Submodule ℚ ChenFractionSpace}
    (h₁ : IsLocalPairSubmodule M₁ N₁) (h₂ : IsLocalPairSubmodule M₂ N₂)
    (u : M₁ ⊗[ℚ] M₂) (v : N₁ ⊗[ℚ] N₂) :
    piTensor (chenTensorLmulSubmodule h₁ h₂ u v) =
      piTensor (TensorProduct.map M₁.subtype M₂.subtype u) *
        piTensor (TensorProduct.map N₁.subtype N₂.subtype v) := by
  induction u using TensorProduct.inductionOn with
  | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, add_mul, ihx, ihy]
  | tmul a₁ a₂ =>
    induction v using TensorProduct.inductionOn with
    | add x y ihx ihy => simp only [map_add, mul_add, ihx, ihy]
    | tmul b₁ b₂ =>
      simp only [chenTensorLmulSubmodule_tmul, TensorProduct.map_tmul, Submodule.coe_subtype]
      exact piTensor_tmul_lmul _ _

end Papers.arxiv_2401_01372

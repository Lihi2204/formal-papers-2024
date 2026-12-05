module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnauld Mesinga Mwafise, Gi-Sang Cheon,
   Hong Joon Choi, Samuele Giraudo, "Operad Structure of Poset Matrices", arXiv:2401.06814,
   https://arxiv.org/abs/2401.06814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06814.MinMaxOperads
import Mathlib.Tactic.FinCases

/-!
# Dual Poset Matrices, Operad Duality, Self-Duality, and Semi-Equiduality

Flip-transpose duality $A^* = E A^T E$ on poset matrices, compatibility of duality with the
partial composition operads $\square_i$, $\circ^{01}_i$, and $\circ^{10}_i$, self-duality under
$\square_i$, and semi-equiduality criteria from Section 3 of *Operad Structure of Poset Matrices*
(`arXiv:2401.06814`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_06814.backwardId`, `Papers.arxiv_2401_06814.flipTranspose`,
  `Papers.arxiv_2401_06814.flipTranspose_eq_mul`,
  `Papers.arxiv_2401_06814.isPosetMatrix_flipTranspose`,
  `Papers.arxiv_2401_06814.PosetMatrix.dual`,
  `Papers.arxiv_2401_06814.PosetMatrix.dualPosetOrderIso`.
* `Papers.arxiv_2401_06814.finsetFlip`, `Papers.arxiv_2401_06814.orderEmbOfFin_finsetFlip`,
  `Papers.arxiv_2401_06814.flipTranspose_submatrixFinset`,
  `Papers.arxiv_2401_06814.dual_subposetFinset`,
  `Papers.arxiv_2401_06814.flipTranspose_repRowLeft`,
  `Papers.arxiv_2401_06814.flipTranspose_repColBelow`.
* `Papers.arxiv_2401_06814.boxProj_rev`, `Papers.arxiv_2401_06814.dual_posetBox`,
  `Papers.arxiv_2401_06814.dual_posetComp01`, `Papers.arxiv_2401_06814.dual_posetComp10`,
  `Papers.arxiv_2401_06814.posetComp10_rev_eq_dual_posetComp01_dual`.
* `Papers.arxiv_2401_06814.IsSelfDual`,
  `Papers.arxiv_2401_06814.isSelfDual_posetBox_iff_of_rev_eq`,
  `Papers.arxiv_2401_06814.counterexample_cor33_mpr`,
  `Papers.arxiv_2401_06814.counterexample_cor33_mp`.
* `Papers.arxiv_2401_06814.IsSemiEquidual`, `Papers.arxiv_2401_06814.IsSemiEquidual.symm`,
  `Papers.arxiv_2401_06814.IsSemiEquidual.sum_eq`,
  `Papers.arxiv_2401_06814.isSemiEquidual_posetBox_of_interval_totallyDisconnected`,
  `Papers.arxiv_2401_06814.thm39_part1`, `Papers.arxiv_2401_06814.thm39_part2_repaired`,
  `Papers.arxiv_2401_06814.thm39_part3_repaired`,
  `Papers.arxiv_2401_06814.counterexample_thm39_part2_kn`,
  `Papers.arxiv_2401_06814.counterexample_thm39_part3`.

## Source correspondence

* Section 3 (lines 1950–1966): `backwardId`, `flipTranspose`, `flipTranspose_eq_mul`,
  `flipTranspose_flipTranspose`, `isPosetMatrix_flipTranspose`, `PosetMatrix.dual`,
  `PosetMatrix.dualPosetOrderIso`, `isDisconnectedPosetMatrix_dual_iff`,
  `isConnectedPosetMatrix_dual_iff`, `isTotallyConnected_dual_iff`,
  `isTotallyDisconnected_dual_iff`, `isMinimalElem_dual_iff`, `isMaximalElem_dual_iff`.
* Section 3, Lemma 3.1 `\label{dual2}` (lines 1967–1974): `finsetFlip`,
  `orderEmbOfFin_finsetFlip`, `flipTranspose_submatrixFinset`, `dual_subposetFinset`,
  `flipTranspose_repRowLeft`, `flipTranspose_repColBelow`.
* Section 3, Theorem 3.2 `\label{dualthm}` (lines 1976–2027): `boxProj_rev`, `dual_posetBox`,
  `dual_posetComp01`, `dual_posetComp10`.
* Section 3, Corollary 3.3 (lines 2029–2031): `IsSelfDual`, `posetBox_inj_right`,
  `posetBox_inj_left`, `isSelfDual_posetBox_iff_of_rev_eq`, `counterexample_cor33_mpr`,
  `counterexample_cor33_mp`.
* Section 3, Example 3.4 & Theorem 3.5 (lines 2035–2162): `example34A`, `example34B`,
  `posetBox_example34`, `posetBox_example34_dual`, `dual_posetBox_example34`,
  `posetComp10_rev_eq_dual_posetComp01_dual`.
* Section 3, Definition 3.6, Example 3.7, Remark 3.8 (lines 2164–2210): `IsSemiEquidual`,
  `IsSemiEquidual.symm`, `IsSemiEquidual.sum_eq`, `example37A`–`example37D`,
  `isSemiEquidual_example37AB`, `isSemiEquidual_example37CD`.
* Section 3, Theorem 3.9 `\label{semiequidual}`, Examples 3.10 & 3.12, Remarks 3.11 & 3.13
  (lines 2212–2486): `isSemiEquidual_posetBox_of_interval_totallyDisconnected`, `thm39_part1`,
  `thm39_part2_repaired`, `thm39_part3_repaired`, `counterexample_thm39_part2_kn`,
  `counterexample_thm39_part3`, `example310A`, `example312A`, `isSemiEquidual_example310`,
  `isSemiEquidual_example312`, `nonvacuity_thm39_part3_repaired`,
  `nonvacuity_isSelfDual_posetBox`.

## Formalization Notes

* In Corollary 3.3 (lines 2029–2031), $(A \square_i B)^* = A^* \square_{n-i+1} B^*$ shifts the
  insertion index $i$ to $n - i + 1$, so both directions of "$A \square_i B$ is self-dual iff $A$
  and $B$ are self-dual" fail at non-central indices even up to poset isomorphism
  (`counterexample_cor33_mpr`, `counterexample_cor33_mp`). At the central index $n - i + 1 = i$
  (`i.rev = i`, i.e., $2i_0 + 1 = n$ with $m \ge 1$), the equivalence holds
  (`isSelfDual_posetBox_iff_of_rev_eq`).
* In Theorem 3.9(2) (`\label{semiequidual}`, line 2216), the strict upper bound $k < n$ is omitted:
  at $k = n$ with $A = B = C_2$, $A \square_2 B = C_3$ has no disconnected subposet matrix and so is
  not semi-equidual to itself (`counterexample_thm39_part2_kn`). Requiring $2 \le k < n$ repairs the
  claim (`thm39_part2_repaired`).
* In Theorem 3.9(3) (`\label{semiequidual}`, line 2217), the condition on
  $D := A[\{k, \ldots, n\} \mid \{1, \ldots, k-1\}]$ was carried over from Part (2) instead of
  combining equal rows left of $\alpha = \{d, \ldots, k\}$ with equal columns below $\alpha$;
  literal Part (3) fails on $n = 4, \alpha = \{2, 3\}, B = C_2$ (`counterexample_thm39_part3`), and
  requiring equal rows in $A[\alpha \mid \{1, \ldots, d-1\}]$ together with equal columns in
  $A[\{k+1, \ldots, n\} \mid \alpha]$ repairs the statement (`thm39_part3_repaired`).
-/

public section

namespace Papers.arxiv_2401_06814

open scoped Matrix

/-- Boolean `finRange` checker for `IsPosetMatrix` with linear recursion depth `n`. -/
theorem isPosetMatrix_of_finRange_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h : ((List.finRange n).all fun i ↦
      decide (M i i = 1) &&
      (List.finRange n).all fun j ↦
        (decide (M i j = 0) || decide (M i j = 1)) &&
        (!decide (i < j) || decide (M i j = 0)) &&
        (List.finRange n).all fun k ↦
          (!decide (M i j = 1) || !decide (M j k = 1) || decide (M i k = 1))) = true) :
    IsPosetMatrix M := by
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  refine ⟨fun i j ↦ (h i trivial).2 j trivial |>.1.1, fun i j hij ↦ ?_,
    fun i ↦ (h i trivial).1, fun i j k hij hjk ↦ ?_⟩
  · exact ((h i trivial).2 j trivial |>.1.2).resolve_left
      (not_not.mpr (OrderDual.toDual_lt_toDual.mp hij))
  · rcases (h i trivial).2 j trivial |>.2 k trivial with (hni | hnj) | hik
    · exact absurd hij hni
    · exact absurd hjk hnj
    · exact hik

/-! ### 1. Backward Identity Matrix, Flip-Transpose, and Dual Poset Matrices -/

/-- The `n × n` backward identity (exchange) matrix `E` with `1`s on the anti-diagonal `i.rev = j`
and `0`s elsewhere. -/
@[expose] def backwardId (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0
theorem backwardId_def (n : ℕ) :
    backwardId n = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := rfl
@[simp, grind =] theorem backwardId_apply (n : ℕ) (i j : Fin n) :
    backwardId n i j = if i.rev = j then 1 else 0 := rfl

@[simp] theorem backwardId_transpose (n : ℕ) : (backwardId n)ᵀ = backwardId n := by
  ext i j; simp only [Matrix.transpose_apply, backwardId_apply]
  by_cases h : j.rev = i
  · subst h; simp
  · simp [h, show i.rev ≠ j from fun hij ↦ h (by rw [← hij, Fin.rev_rev])]

theorem isPermMatrix_backwardId (n : ℕ) : IsPermMatrix (backwardId n) :=
  ⟨Fin.revPerm, Matrix.ext fun i j ↦ by simp [backwardId_apply, Matrix.one_apply]⟩

@[simp] theorem backwardId_mul_backwardId (n : ℕ) : backwardId n * backwardId n = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hne; simp [Ne.symm hne]
  · simp

/-- Rectangular flip-transpose `M^F` (`M^*`) sending `(r, c)` to `M c.rev r.rev`, reflecting across
the anti-diagonal. -/
@[expose] def flipTranspose {h k : ℕ} (M : Matrix (Fin h) (Fin k) ℕ) : Matrix (Fin k) (Fin h) ℕ :=
  Matrix.of fun r c ↦ M c.rev r.rev
theorem flipTranspose_def {h k : ℕ} (M : Matrix (Fin h) (Fin k) ℕ) :
    flipTranspose M = Matrix.of fun r c ↦ M c.rev r.rev := rfl
@[simp, grind =] theorem flipTranspose_apply {h k : ℕ} (M : Matrix (Fin h) (Fin k) ℕ)
    (r : Fin k) (c : Fin h) : flipTranspose M r c = M c.rev r.rev := rfl

/-- Factorization `M^F = E_k Mᵀ E_h` via backward identity matrices. -/
theorem flipTranspose_eq_mul {h k : ℕ} (M : Matrix (Fin h) (Fin k) ℕ) :
    flipTranspose M = backwardId k * Mᵀ * backwardId h := by
  ext r c
  simp only [flipTranspose_apply, Matrix.mul_apply, backwardId_apply, Matrix.transpose_apply]
  have hL (s : Fin h) : (∑ x : Fin k, (if r.rev = x then 1 else 0) * M s x) = M s r.rev := by
    rw [Finset.sum_eq_single r.rev]; · simp
    · intro x _ hne; simp [Ne.symm hne]
    · simp
  simp_rw [hL]; rw [Finset.sum_eq_single c.rev]; · simp
  · intro s _ hne; simp [show s.rev ≠ c from fun hs ↦ hne (by rw [← hs, Fin.rev_rev])]
  · simp

@[simp] theorem flipTranspose_flipTranspose {h k : ℕ} (M : Matrix (Fin h) (Fin k) ℕ) :
    flipTranspose (flipTranspose M) = M := by ext r c; simp

/-- The flip-transpose of a poset matrix on `Fin n` is again a poset matrix. -/
theorem isPosetMatrix_flipTranspose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsPosetMatrix A) : IsPosetMatrix (flipTranspose A) :=
  ⟨fun i j ↦ hA.apply_eq_zero_or_one j.rev i.rev,
    fun _ _ hij ↦ hA.apply_eq_zero_of_lt (Fin.rev_lt_rev.mpr (OrderDual.toDual_lt_toDual.mp hij)),
    fun i ↦ hA.apply_diag i.rev, fun _ _ _ hij hjk ↦ hA.trans hjk hij⟩

/-- The dual poset matrix `A^*` of `A : PosetMatrix n`, given by `A.dual i j = A j.rev i.rev`. -/
@[expose] def PosetMatrix.dual {n : ℕ} (A : PosetMatrix n) : PosetMatrix n where
  toMatrix := flipTranspose A.toMatrix
  isPosetMatrix := isPosetMatrix_flipTranspose A.isPosetMatrix
theorem PosetMatrix.dual_def {n : ℕ} (A : PosetMatrix n) :
    A.dual = ⟨flipTranspose A.toMatrix, isPosetMatrix_flipTranspose A.isPosetMatrix⟩ := rfl
theorem PosetMatrix.dual_toMatrix {n : ℕ} (A : PosetMatrix n) :
    A.dual.toMatrix = flipTranspose A.toMatrix := rfl
@[simp, grind =] theorem PosetMatrix.dual_apply {n : ℕ} (A : PosetMatrix n) (i j : Fin n) :
    A.dual i j = A j.rev i.rev := rfl
@[simp] theorem PosetMatrix.dual_dual {n : ℕ} (A : PosetMatrix n) : A.dual.dual = A := by
  ext i j; simp
theorem PosetMatrix.dual_injective {n : ℕ} : Function.Injective (@PosetMatrix.dual n) :=
  Function.Involutive.injective PosetMatrix.dual_dual
@[simp] theorem PosetMatrix.dual_inj {n : ℕ} {A B : PosetMatrix n} : A.dual = B.dual ↔ A = B :=
  PosetMatrix.dual_injective.eq_iff
@[simp] theorem PosetMatrix.dual_idOne : PosetMatrix.idOne.dual = PosetMatrix.idOne :=
  Subsingleton.elim _ _
@[simp] theorem PosetMatrix.dual_chain (n : ℕ) :
    (PosetMatrix.chain n).dual = PosetMatrix.chain n := by ext i j; simp [Fin.rev_le_rev]
@[simp] theorem PosetMatrix.dual_antichain (n : ℕ) :
    (PosetMatrix.antichain n).dual = PosetMatrix.antichain n := by
  ext i j; simp [Fin.rev_inj, eq_comm]

/-- Canonical order isomorphism `A.dual.Poset ≃o OrderDual A.Poset` induced by `Fin.rev`, verifying
that `A.dual` represents the order-theoretic dual poset `P^*`. -/
def PosetMatrix.dualPosetOrderIso {n : ℕ} (A : PosetMatrix n) :
    A.dual.Poset ≃o OrderDual A.Poset where
  toEquiv := Poset.toFin.trans (Fin.revPerm.trans (Poset.ofFin.trans OrderDual.toDual))
  map_rel_iff' := fun {x y} ↦ by
    simp only [Equiv.trans_apply, Fin.revPerm_apply, OrderDual.toDual_le_toDual,
      Poset.le_iff, Poset.toFin_ofFin, PosetMatrix.dual_apply]

theorem isTotallyConnected_dual_iff {n : ℕ} {A : PosetMatrix n} :
    IsTotallyConnected A.dual ↔ IsTotallyConnected A := by
  rw [← eq_chain_iff_isTotallyConnected, ← eq_chain_iff_isTotallyConnected]
  exact ⟨fun h ↦ by simpa using congr_arg PosetMatrix.dual h,
    fun h ↦ by simpa using congr_arg PosetMatrix.dual h⟩

theorem isTotallyDisconnected_dual_iff {n : ℕ} {A : PosetMatrix n} :
    IsTotallyDisconnected A.dual ↔ IsTotallyDisconnected A := by
  rw [← eq_antichain_iff_isTotallyDisconnected, ← eq_antichain_iff_isTotallyDisconnected]
  exact ⟨fun h ↦ by simpa using congr_arg PosetMatrix.dual h,
    fun h ↦ by simpa using congr_arg PosetMatrix.dual h⟩

/-- Element `i` is minimal in `A.dual` iff `i.rev` is maximal in `A`. -/
theorem isMinimalElem_dual_iff {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMinimalElem A.dual i ↔ IsMaximalElem A i.rev := by
  simp only [isMinimalElem_iff_forall_lt, isMaximalElem_iff_forall_gt, PosetMatrix.dual_apply]
  refine ⟨fun h j hij ↦ ?_, fun h j hji ↦ h j.rev (Fin.rev_lt_rev.mpr hji)⟩
  simpa using h j.rev (by simpa using Fin.rev_lt_rev.mpr hij)

/-- Element `i` is maximal in `A.dual` iff `i.rev` is minimal in `A`. -/
theorem isMaximalElem_dual_iff {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMaximalElem A.dual i ↔ IsMinimalElem A i.rev := by
  simpa using (isMinimalElem_dual_iff (A := A.dual) (i := i.rev)).symm

/-! ### 2. Flipped Index Sets and Submatrix / Slice Duality -/

/-- Reversed index subset `α^F = {i.rev | i ∈ α}` of `Fin n` (1-indexed `{n - i + 1 : i ∈ α}`). -/
@[expose] def finsetFlip {n : ℕ} (α : Finset (Fin n)) : Finset (Fin n) := α.image Fin.rev
theorem finsetFlip_def {n : ℕ} (α : Finset (Fin n)) : finsetFlip α = α.image Fin.rev := rfl

@[simp, grind =] theorem mem_finsetFlip {n : ℕ} {α : Finset (Fin n)} {i : Fin n} :
    i ∈ finsetFlip α ↔ i.rev ∈ α := by
  simp only [finsetFlip, Finset.mem_image]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ by subst hji; simpa using hj, fun hi ↦ ⟨i.rev, hi, Fin.rev_rev i⟩⟩

@[simp] theorem finsetFlip_card {n : ℕ} (α : Finset (Fin n)) : (finsetFlip α).card = α.card :=
  Finset.card_image_of_injective α Fin.rev_injective
@[simp] theorem finsetFlip_finsetFlip {n : ℕ} (α : Finset (Fin n)) :
    finsetFlip (finsetFlip α) = α := by ext i; simp
@[simp] theorem finsetFlip_nonempty {n : ℕ} {α : Finset (Fin n)} :
    (finsetFlip α).Nonempty ↔ α.Nonempty := Finset.image_nonempty
@[simp] theorem finsetFlip_univ (n : ℕ) :
    finsetFlip (Finset.univ : Finset (Fin n)) = Finset.univ := by ext i; simp

private theorem isDisconnectedPosetMatrix_dual {n : ℕ} {A : PosetMatrix n}
    (hA : IsDisconnectedPosetMatrix A) : IsDisconnectedPosetMatrix A.dual := by
  obtain ⟨α, hne, huniv, hsep⟩ := hA
  refine ⟨finsetFlip α, finsetFlip_nonempty.mpr hne, fun h ↦ huniv ?_, fun k hk i hi ↦ ?_⟩
  · rw [← finsetFlip_finsetFlip α, h, finsetFlip_univ]
  · obtain ⟨h1, h2⟩ := hsep k.rev (mem_finsetFlip.mp hk) i.rev (mt mem_finsetFlip.mpr hi)
    exact ⟨h2, h1⟩

@[simp] theorem isDisconnectedPosetMatrix_dual_iff {n : ℕ} {A : PosetMatrix n} :
    IsDisconnectedPosetMatrix A.dual ↔ IsDisconnectedPosetMatrix A :=
  ⟨fun h ↦ A.dual_dual ▸ isDisconnectedPosetMatrix_dual h, isDisconnectedPosetMatrix_dual⟩

@[simp] theorem isConnectedPosetMatrix_dual_iff {n : ℕ} {A : PosetMatrix n} :
    IsConnectedPosetMatrix A.dual ↔ IsConnectedPosetMatrix A :=
  not_congr isDisconnectedPosetMatrix_dual_iff

private theorem orderEmbOfFin_apply_cast {n m₁ m₂ : ℕ} (α : Finset (Fin n))
    (h₁ : α.card = m₁) (h₂ : α.card = m₂) (hm : m₁ = m₂) (r : ℕ) (hr : r < m₁) :
    α.orderEmbOfFin h₁ ⟨r, hr⟩ = α.orderEmbOfFin h₂ ⟨r, hm ▸ hr⟩ := by
  subst hm; cases Subsingleton.elim h₁ h₂; rfl

/-- The order-preserving enumeration of `finsetFlip α` reverses both the domain and codomain of
the order-preserving enumeration of `α`. -/
theorem orderEmbOfFin_finsetFlip {n : ℕ} (α : Finset (Fin n)) (r : Fin α.card) :
    (finsetFlip α).orderEmbOfFin (finsetFlip_card α) r = (α.orderEmbOfFin rfl r.rev).rev := by
  let e : Fin α.card ↪o Fin n :=
    { toFun := fun x ↦ (α.orderEmbOfFin rfl x.rev).rev
      inj' := fun x y h ↦ Fin.rev_injective ((α.orderEmbOfFin rfl).injective (Fin.rev_injective h))
      map_rel_iff' := fun {x y} ↦
        Fin.rev_le_rev.trans (((α.orderEmbOfFin rfl).le_iff_le).trans Fin.rev_le_rev) }
  have he : e = (finsetFlip α).orderEmbOfFin (finsetFlip_card α) :=
    Finset.orderEmbOfFin_unique' (finsetFlip_card α) fun x ↦
      mem_finsetFlip.mpr (by change (α.orderEmbOfFin rfl x.rev).rev.rev ∈ α; simp)
  exact (DFunLike.congr_fun he r).symm

private theorem orderEmbOfFin_finsetFlip_rfl {n : ℕ} (α : Finset (Fin n))
    (r : ℕ) (hr : r < (finsetFlip α).card) :
    (finsetFlip α).orderEmbOfFin rfl ⟨r, hr⟩ =
      (α.orderEmbOfFin rfl (⟨r, (finsetFlip_card α) ▸ hr⟩ : Fin α.card).rev).rev := by
  rw [orderEmbOfFin_apply_cast (finsetFlip α) rfl (finsetFlip_card α) (finsetFlip_card α) r hr,
    orderEmbOfFin_finsetFlip]

private theorem matrix_heq_of_forall_apply {h₁ h₂ k₁ k₂ : ℕ}
    {M : Matrix (Fin h₁) (Fin k₁) ℕ} {N : Matrix (Fin h₂) (Fin k₂) ℕ} (hh : h₁ = h₂) (hk : k₁ = k₂)
    (h : ∀ (r c : ℕ) (hr : r < h₁) (hc : c < k₁),
      M ⟨r, hr⟩ ⟨c, hc⟩ = N ⟨r, hh ▸ hr⟩ ⟨c, hk ▸ hc⟩) : M ≍ N := by
  subst hh; subst hk; exact heq_of_eq (Matrix.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ h r c hr hc)

/-- Flip-transpose of an order-preserving submatrix: `A[α; β]^* ≍ A^*[β^F; α^F]`. -/
theorem flipTranspose_submatrixFinset {n : ℕ} (A : PosetMatrix n) (α β : Finset (Fin n)) :
    flipTranspose (submatrixFinset A.toMatrix α β) ≍
      submatrixFinset A.dual.toMatrix (finsetFlip β) (finsetFlip α) := by
  refine matrix_heq_of_forall_apply (finsetFlip_card β).symm (finsetFlip_card α).symm
    fun r c hr hc ↦ ?_
  simp only [flipTranspose_apply, submatrixFinset_apply, PosetMatrix.dual_toMatrix]
  rw [orderEmbOfFin_finsetFlip_rfl β r ((finsetFlip_card β).symm ▸ hr),
    orderEmbOfFin_finsetFlip_rfl α c ((finsetFlip_card α).symm ▸ hc)]
  simp only [Fin.rev_rev]

/-- Principal subposet duality: `(A[α])^* ≍ A^*[α^F]`. -/
theorem dual_subposetFinset {n : ℕ} (A : PosetMatrix n) (α : Finset (Fin n)) :
    (A.subposetFinset α).dual ≍ A.dual.subposetFinset (finsetFlip α) := by
  refine PosetMatrix.heq_of_forall_apply (finsetFlip_card α).symm fun r c hr hc ↦ ?_
  simp only [PosetMatrix.dual_apply, PosetMatrix.subposetFinset_apply]
  rw [orderEmbOfFin_finsetFlip_rfl α r ((finsetFlip_card α).symm ▸ hr),
    orderEmbOfFin_finsetFlip_rfl α c ((finsetFlip_card α).symm ▸ hc)]
  simp only [Fin.rev_rev]

/-- Flip-transpose exchanges replicated left-row slices with dual replicated below-column slices:
`(\mathbbm{1}_m^T ⊗ A_{(i)})^* ≍ \mathbbm{1}_m ⊗ A^{*(n-i+1)}`. -/
theorem flipTranspose_repRowLeft {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    flipTranspose (repRowLeft m A i) ≍ repColBelow m A.dual i.rev := by
  refine matrix_heq_of_forall_apply (by simp [Fin.rev]; omega) rfl fun r c hr hc ↦ ?_
  simp only [flipTranspose_apply, repRowLeft_apply, repColBelow_apply, PosetMatrix.dual_apply,
    Fin.rev_rev]
  exact A.apply_congr rfl (by simp [Fin.rev]; omega)

/-- Flip-transpose exchanges replicated below-column slices with dual replicated left-row slices:
`(\mathbbm{1}_m ⊗ A^{(i)})^* ≍ \mathbbm{1}_m^T ⊗ A^*_{(n-i+1)}`. -/
theorem flipTranspose_repColBelow {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    flipTranspose (repColBelow m A i) ≍ repRowLeft m A.dual i.rev := by
  refine matrix_heq_of_forall_apply rfl (by simp [Fin.rev]; omega) fun r c hr hc ↦ ?_
  simp only [flipTranspose_apply, repColBelow_apply, repRowLeft_apply, PosetMatrix.dual_apply,
    Fin.rev_rev]
  exact A.apply_congr (by simp [Fin.rev]; omega) rfl

/-! ### 3. Duality of Operad Partial Compositions (`\square_i`, `\circ^{01}_i`, `\circ^{10}_i`) -/

/-- `boxProj` commutes with index reversal `Fin.rev` on both domain and codomain. -/
theorem boxProj_rev {n m : ℕ} (i : Fin n) (x : Fin (n + m - 1)) :
    boxProj i.rev m x.rev = (boxProj i m x).rev := by
  have hi := i.2; have hx := x.2; apply Fin.ext
  rw [Fin.val_rev, boxProj_val_eq_if, boxProj_val_eq_if]
  simp only [Fin.val_rev]; split_ifs <;> omega

private theorem rev_boxProj_rev {n m : ℕ} (i : Fin n) (y : Fin (n + m - 1)) :
    (boxProj i.rev m y).rev = boxProj i m y.rev := by
  have h := boxProj_rev i y.rev; rw [Fin.rev_rev] at h
  exact (congr_arg Fin.rev h).trans (Fin.rev_rev _)

private theorem mid_rev_iff {n m : ℕ} (i : Fin n) (x : Fin (n + m - 1)) :
    (i.rev.1 ≤ x.1 ∧ x.1 < i.rev.1 + m) ↔ (i.1 ≤ x.rev.1 ∧ x.rev.1 < i.1 + m) := by
  have := i.2; have := x.2; simp only [Fin.val_rev]; omega

private theorem sub_rev_eq_rev_sub {n m : ℕ} (i : Fin n) {x : Fin (n + m - 1)}
    (hx₁ : i.rev.1 ≤ x.1) (hx₂ : x.1 < i.rev.1 + m) :
    (⟨x.1 - i.rev.1, by omega⟩ : Fin m).rev =
      ⟨x.rev.1 - i.1, by have := (mid_rev_iff i x).mp ⟨hx₁, hx₂⟩; omega⟩ := by
  have := i.2; have := x.2; ext; simp only [Fin.val_rev] at hx₁ hx₂ ⊢; omega

/-- Duality of the modular / box partial composition: `(B □_i C)^* = B^* □_{n-i+1} C^*`. -/
theorem dual_posetBox {n m : ℕ} (B : PosetMatrix n) (i : Fin n) (C : PosetMatrix m) :
    (posetBox B i C).dual = posetBox B.dual i.rev C.dual := by
  ext r c; rw [PosetMatrix.dual_apply]
  by_cases h : i.rev.1 ≤ r.1 ∧ r.1 < i.rev.1 + m ∧ i.rev.1 ≤ c.1 ∧ c.1 < i.rev.1 + m
  · obtain ⟨hr₁, hr₂, hc₁, hc₂⟩ := h
    obtain ⟨hr₁', hr₂'⟩ := (mid_rev_iff i r).mp ⟨hr₁, hr₂⟩
    obtain ⟨hc₁', hc₂'⟩ := (mid_rev_iff i c).mp ⟨hc₁, hc₂⟩
    rw [posetBox_apply_mid B i C hc₁' hc₂' hr₁' hr₂',
      posetBox_apply_mid B.dual i.rev C.dual hr₁ hr₂ hc₁ hc₂, PosetMatrix.dual_apply,
      sub_rev_eq_rev_sub i hc₁ hc₂, sub_rev_eq_rev_sub i hr₁ hr₂]
  · have h' : ¬ (i.1 ≤ c.rev.1 ∧ c.rev.1 < i.1 + m ∧ i.1 ≤ r.rev.1 ∧ r.rev.1 < i.1 + m) := by
      rw [← and_assoc, ← mid_rev_iff i c, and_assoc, ← mid_rev_iff i r]
      exact fun ⟨hc₁, hc₂, hr₁, hr₂⟩ ↦ h ⟨hr₁, hr₂, hc₁, hc₂⟩
    rw [posetBox_apply_of_not_mid B i C h', posetBox_apply_of_not_mid B.dual i.rev C.dual h,
      PosetMatrix.dual_apply, rev_boxProj_rev, rev_boxProj_rev]

private theorem ite_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℕ}
    (hPQ : P ↔ Q) (hab : a = b) : (if P then a else 0) = if Q then b else 0 := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hPQ.mp hP) h, hab]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      ite_eq_right_iff.mpr fun h ↦ absurd (hPQ.mpr h) hP]

/-- Duality intertwines minimal-grafting and maximal-grafting partial compositions:
`(B ∘^{01}_i C)^* = B^* ∘^{10}_{n-i+1} C^*`. -/
theorem dual_posetComp01 {n m : ℕ} (B : PosetMatrix n) (i : Fin n) (C : PosetMatrix m) :
    (posetComp01 B i C).dual = posetComp10 B.dual i.rev C.dual := by
  ext r c; rw [PosetMatrix.dual_apply]
  by_cases hr : i.rev.1 ≤ r.1 ∧ r.1 < i.rev.1 + m
  · obtain ⟨hr₁', hr₂'⟩ := (mid_rev_iff i r).mp hr
    by_cases hc : i.rev.1 ≤ c.1 ∧ c.1 < i.rev.1 + m
    · obtain ⟨hc₁', hc₂'⟩ := (mid_rev_iff i c).mp hc
      rw [posetComp01_apply_mid B i C hc₁' hc₂' hr₁' hr₂',
        posetComp10_apply_mid B.dual i.rev C.dual hr.1 hr.2 hc.1 hc.2, PosetMatrix.dual_apply,
        sub_rev_eq_rev_sub i hc.1 hc.2, sub_rev_eq_rev_sub i hr.1 hr.2]
    · have hc' : ¬ (i.1 ≤ c.rev.1 ∧ c.rev.1 < i.1 + m) := mt (mid_rev_iff i c).mpr hc
      rw [posetComp01_apply_out_midCol B i C hc' hr₁' hr₂',
        posetComp10_apply_out_midRow B.dual i.rev C.dual hr.1 hr.2 hc]
      refine ite_zero_congr ?_ ?_
      · rw [isMaximalElem_dual_iff, sub_rev_eq_rev_sub i hr.1 hr.2]
      · rw [PosetMatrix.dual_apply, Fin.rev_rev, rev_boxProj_rev]
  · have hr' : ¬ (i.1 ≤ r.rev.1 ∧ r.rev.1 < i.1 + m) := mt (mid_rev_iff i r).mpr hr
    rw [posetComp01_apply_out_nonMidCol B i C hr',
      posetComp10_apply_out_nonMidRow B.dual i.rev C.dual hr, PosetMatrix.dual_apply,
      rev_boxProj_rev, rev_boxProj_rev]

/-- Dual form of minimal/maximal composition duality:
`(B ∘^{10}_i C)^* = B^* ∘^{01}_{n-i+1} C^*`. -/
theorem dual_posetComp10 {n m : ℕ} (B : PosetMatrix n) (i : Fin n) (C : PosetMatrix m) :
    (posetComp10 B i C).dual = posetComp01 B.dual i.rev C.dual := by
  apply PosetMatrix.dual_injective
  rw [PosetMatrix.dual_dual, dual_posetComp01, PosetMatrix.dual_dual, PosetMatrix.dual_dual,
    Fin.rev_rev]

/-- Expressing maximal-grafting `A ∘^{10}_{n-i+1} B` via minimal-grafting and poset-matrix duality:
`A ∘^{10}_{n-i+1} B = (A^* ∘^{01}_i B^*)^*`. -/
theorem posetComp10_rev_eq_dual_posetComp01_dual {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) : posetComp10 A i.rev B = (posetComp01 A.dual i B.dual).dual := by
  rw [dual_posetComp01, PosetMatrix.dual_dual, PosetMatrix.dual_dual]

/-! ### 4. Self-Dual Poset Matrices, Central-Index Self-Duality, and Counterexamples -/

/-- A poset matrix `A : PosetMatrix n` is *self-dual* if `A.dual = A`. -/
@[expose] def IsSelfDual {n : ℕ} (A : PosetMatrix n) : Prop := A.dual = A
theorem isSelfDual_def {n : ℕ} (A : PosetMatrix n) : IsSelfDual A = (A.dual = A) := rfl
@[simp, grind =] theorem isSelfDual_iff {n : ℕ} {A : PosetMatrix n} :
    IsSelfDual A ↔ A.dual = A := Iff.rfl
instance instDecidablePredIsSelfDual {n : ℕ} : DecidablePred (@IsSelfDual n) :=
  fun A ↦ inferInstanceAs (Decidable (A.dual = A))
theorem isSelfDual_idOne : IsSelfDual PosetMatrix.idOne := PosetMatrix.dual_idOne
theorem isSelfDual_chain (n : ℕ) : IsSelfDual (PosetMatrix.chain n) := PosetMatrix.dual_chain n
theorem isSelfDual_antichain (n : ℕ) : IsSelfDual (PosetMatrix.antichain n) :=
  PosetMatrix.dual_antichain n

/-- Right-factor injectivity of `posetBox A i ·`. -/
theorem posetBox_inj_right {n m : ℕ} (A : PosetMatrix n) (i : Fin n) {B₁ B₂ : PosetMatrix m}
    (h : posetBox A i B₁ = posetBox A i B₂) : B₁ = B₂ := by
  ext r c
  let r' : Fin (n + m - 1) := ⟨i.1 + r.1, by omega⟩
  let c' : Fin (n + m - 1) := ⟨i.1 + c.1, by omega⟩
  have hrc := congr_arg (fun M : PosetMatrix (n + m - 1) ↦ M r' c') h
  rw [posetBox_apply_mid A i B₁ (by dsimp [r']; omega) (by dsimp [r']; omega)
      (by dsimp [c']; omega) (by dsimp [c']; omega),
    posetBox_apply_mid A i B₂ (by dsimp [r']; omega) (by dsimp [r']; omega)
      (by dsimp [c']; omega) (by dsimp [c']; omega)] at hrc
  exact (B₁.apply_congr (by dsimp [r']; omega) (by dsimp [c']; omega)).symm.trans
    (hrc.trans (B₂.apply_congr (by dsimp [r']; omega) (by dsimp [c']; omega)))

/-- Left-factor injectivity of `posetBox · i B` when `1 ≤ m` (allowing distinct right factors). -/
theorem posetBox_eq_left_of_posetBox_eq {n m : ℕ} (hm : 1 ≤ m) {A₁ A₂ : PosetMatrix n}
    (i : Fin n) {B₁ B₂ : PosetMatrix m} (h : posetBox A₁ i B₁ = posetBox A₂ i B₂) :
    A₁ = A₂ := by
  ext r c
  by_cases hrc : r = i ∧ c = i
  · rw [hrc.1, hrc.2, A₁.apply_diag, A₂.apply_diag]
  · let f : Fin n → Fin (n + m - 1) := fun x ↦
      if x.1 ≤ i.1 then ⟨x.1, by omega⟩ else ⟨x.1 + m - 1, by omega⟩
    have hf_val (x : Fin n) : (f x).1 = if x.1 ≤ i.1 then x.1 else x.1 + m - 1 := by
      dsimp [f]; split_ifs <;> rfl
    have hf_proj (x : Fin n) : boxProj i m (f x) = x := by
      apply Fin.ext; rw [boxProj_val_eq_if, hf_val]; split_ifs <;> omega
    have hf_not_mid : ¬ (i.1 ≤ (f r).1 ∧ (f r).1 < i.1 + m ∧
        i.1 ≤ (f c).1 ∧ (f c).1 < i.1 + m) := by
      rw [hf_val r, hf_val c]; rintro ⟨hr₁, hr₂, hc₁, hc₂⟩; apply hrc
      constructor <;> apply Fin.ext <;> split_ifs at hr₁ hr₂ hc₁ hc₂ <;> omega
    have hfrfc := congr_arg (fun M : PosetMatrix (n + m - 1) ↦ M (f r) (f c)) h
    rw [posetBox_apply_of_not_mid A₁ i B₁ hf_not_mid,
      posetBox_apply_of_not_mid A₂ i B₂ hf_not_mid, hf_proj, hf_proj] at hfrfc
    exact hfrfc

/-- Left-factor injectivity of `posetBox · i B` when `1 ≤ m`. -/
theorem posetBox_inj_left {n m : ℕ} (hm : 1 ≤ m) {A₁ A₂ : PosetMatrix n} (i : Fin n)
    (B : PosetMatrix m) (h : posetBox A₁ i B = posetBox A₂ i B) : A₁ = A₂ :=
  posetBox_eq_left_of_posetBox_eq hm i h

/-- Joint injectivity of `posetBox` in both matrix arguments at fixed index `i` when `1 ≤ m`. -/
theorem posetBox_eq_posetBox_iff {n m : ℕ} (hm : 1 ≤ m) {A₁ A₂ : PosetMatrix n} (i : Fin n)
    {B₁ B₂ : PosetMatrix m} : posetBox A₁ i B₁ = posetBox A₂ i B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ :=
  ⟨fun h ↦ by
    have hA : A₁ = A₂ := posetBox_eq_left_of_posetBox_eq hm i h
    subst hA; exact ⟨rfl, posetBox_inj_right A₁ i h⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩

/-- Central-index self-duality characterization for `posetBox`: when `1 ≤ m` and `i.rev = i`
(equivalently `2 * i.1 + 1 = n`, i.e., 1-indexed `n - i + 1 = i`), `posetBox A i B` is self-dual
iff both `A` and `B` are self-dual. -/
theorem isSelfDual_posetBox_iff_of_rev_eq {n m : ℕ} (hm : 1 ≤ m) {A : PosetMatrix n}
    {i : Fin n} (hi : i.rev = i) {B : PosetMatrix m} :
    IsSelfDual (posetBox A i B) ↔ IsSelfDual A ∧ IsSelfDual B := by
  rw [isSelfDual_iff, isSelfDual_iff, isSelfDual_iff, dual_posetBox, hi,
    posetBox_eq_posetBox_iff hm i]

/-- Any order isomorphism between poset-matrix posets preserves the number of minimal elements. -/
theorem card_filter_isMinimalElem_eq_of_orderIso {n₁ n₂ : ℕ} {M : PosetMatrix n₁}
    {N : PosetMatrix n₂} (e : M.Poset ≃o N.Poset) :
    (Finset.univ.filter (IsMinimalElem M)).card =
      (Finset.univ.filter (IsMinimalElem N)).card := by
  let σ : Fin n₁ ≃ Fin n₂ :=
    PosetMatrix.Poset.ofFin.trans (e.toEquiv.trans PosetMatrix.Poset.toFin)
  have hmin (x : Fin n₁) : IsMinimalElem M x ↔ IsMinimalElem N (σ x) := by
    rw [isMinimalElem_def, isMinimalElem_def]
    let xM : M.Poset := PosetMatrix.Poset.ofFin x
    change Minimal (fun _ : M.Poset ↦ True) xM ↔ Minimal (fun _ : N.Poset ↦ True) (e xM)
    simp only [Minimal, true_and, forall_const]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ e.le_iff_le.mp (h (e.le_iff_le.mpr hy))⟩
    rw [← e.apply_symm_apply y] at hy ⊢
    exact e.le_iff_le.mpr (h (e.le_iff_le.mp hy))
  have hmap : (Finset.univ.filter (IsMinimalElem M)).map σ.toEmbedding =
      Finset.univ.filter (IsMinimalElem N) := by
    ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ (hmin x).mp hx,
      fun hz ↦ ⟨σ.symm z, (hmin (σ.symm z)).mpr (by simpa using hz), σ.apply_symm_apply z⟩⟩
  rw [← hmap, Finset.card_map]

/-- Counterexample to the reverse direction of unedited self-duality under `posetBox` without
centrality of `i`: `chain 2` and `antichain 2` are self-dual, while `posetBox (chain 2) 0`
applied to `antichain 2` is neither self-dual nor poset-isomorphic to its dual. -/
theorem counterexample_cor33_mpr :
    let A := PosetMatrix.chain 2
    let B := PosetMatrix.antichain 2
    let i : Fin 2 := 0
    IsSelfDual A ∧ IsSelfDual B ∧ ¬ IsSelfDual (posetBox A i B) ∧
      ¬ Nonempty ((posetBox A i B).Poset ≃o (posetBox A i B).dual.Poset) := by
  refine ⟨by decide, by decide, by decide, fun ⟨e⟩ ↦ ?_⟩
  have hcard := card_filter_isMinimalElem_eq_of_orderIso e; revert hcard; decide

/-- `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 0 1 0; 0 0 0 1` (`∨ ⊔ C_1`). -/
@[expose] def cor33CounterexampleA : PosetMatrix 4 where
  toMatrix := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- `3 × 3` poset matrix `1 0 0; 0 1 0; 1 1 1` (`∧`). -/
@[expose] def cor33CounterexampleB : PosetMatrix 3 where
  toMatrix := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- Counterexample to the forward direction of unedited self-duality under `posetBox` without
centrality of `i`: `posetBox cor33CounterexampleA 3 cor33CounterexampleB` is strictly self-dual,
yet neither factor is self-dual or poset-isomorphic to its dual. -/
theorem counterexample_cor33_mp :
    IsSelfDual (posetBox cor33CounterexampleA 3 cor33CounterexampleB) ∧
      ¬ IsSelfDual cor33CounterexampleA ∧ ¬ IsSelfDual cor33CounterexampleB ∧
      ¬ Nonempty (cor33CounterexampleA.Poset ≃o cor33CounterexampleA.dual.Poset) ∧
      ¬ Nonempty (cor33CounterexampleB.Poset ≃o cor33CounterexampleB.dual.Poset) := by
  refine ⟨by decide, by decide, by decide, fun ⟨eA⟩ ↦ ?_, fun ⟨eB⟩ ↦ ?_⟩
  · have hA := card_filter_isMinimalElem_eq_of_orderIso eA; revert hA; decide
  · have hB := card_filter_isMinimalElem_eq_of_orderIso eB; revert hB; decide

/-! ### 5. Concrete Dual Box Composition Illustration -/

/-- `3 × 3` V-shaped poset matrix `1 0 0; 1 1 0; 1 0 1`. -/
@[expose] def example34A : PosetMatrix 3 where
  toMatrix := ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- `2 × 2` chain poset matrix `1 0; 1 1`. -/
@[expose] def example34B : PosetMatrix 2 := PosetMatrix.chain 2

theorem posetBox_example34 :
    (posetBox example34A 2 example34B).toMatrix =
      ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem example34A_dual_toMatrix :
    example34A.dual.toMatrix = ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem posetBox_example34_dual :
    (posetBox example34A.dual 0 example34B.dual).toMatrix =
      ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![1, 1, 1, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem dual_posetBox_example34 :
    (posetBox example34A 2 example34B).dual = posetBox example34A.dual 0 example34B.dual :=
  dual_posetBox example34A 2 example34B

/-! ### 6. Semi-Equidual Poset Matrices and Entry-Sum Invariance -/

/-- Two `n × n` poset matrices `A` and `B` are *semi-equidual* if there exists an index set
`α ⊆ Fin n` such that `A[α]` is disconnected, `(A[α])^* = B[α]`, and `A r c = B r c` outside
`α × α`. -/
@[expose] def IsSemiEquidual {n : ℕ} (A B : PosetMatrix n) : Prop :=
  ∃ α : Finset (Fin n),
    IsDisconnectedPosetMatrix (A.subposetFinset α) ∧
      (A.subposetFinset α).dual = B.subposetFinset α ∧
      ∀ r c : Fin n, ¬ (r ∈ α ∧ c ∈ α) → A r c = B r c

theorem isSemiEquidual_def {n : ℕ} (A B : PosetMatrix n) :
    IsSemiEquidual A B = ∃ α : Finset (Fin n),
      IsDisconnectedPosetMatrix (A.subposetFinset α) ∧
        (A.subposetFinset α).dual = B.subposetFinset α ∧
        ∀ r c : Fin n, ¬ (r ∈ α ∧ c ∈ α) → A r c = B r c := rfl

instance instDecidableRelIsSemiEquidual {n : ℕ} (A B : PosetMatrix n) :
    Decidable (IsSemiEquidual A B) :=
  decidable_of_iff
    (∃ α : Finset (Fin n),
      IsDisconnectedPosetMatrix (A.subposetFinset α) ∧
        (A.subposetFinset α).dual = B.subposetFinset α ∧
        ∀ p : Fin n × Fin n, ¬ (p.1 ∈ α ∧ p.2 ∈ α) → A p.1 p.2 = B p.1 p.2)
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h r c hrc ↦ h (r, c) hrc, fun h ⟨r, c⟩ hrc ↦ h r c hrc⟩)

/-- Semi-equiduality is a symmetric relation on `PosetMatrix n`. -/
theorem IsSemiEquidual.symm {n : ℕ} {A B : PosetMatrix n} (h : IsSemiEquidual A B) :
    IsSemiEquidual B A := by
  obtain ⟨α, hdisc, hdual, hout⟩ := h
  refine ⟨α, ?_, ?_, fun r c hrc ↦ (hout r c hrc).symm⟩
  · rw [← hdual, isDisconnectedPosetMatrix_dual_iff]; exact hdisc
  · rw [← hdual, PosetMatrix.dual_dual]

private theorem sum_dual_eq {k : ℕ} (M : PosetMatrix k) :
    (∑ i : Fin k, ∑ j : Fin k, M.dual i j) = ∑ i : Fin k, ∑ j : Fin k, M i j := by
  simp only [PosetMatrix.dual_apply]
  have h1 : ∀ i : Fin k, (∑ j : Fin k, M j.rev i.rev) = ∑ j : Fin k, M j i.rev :=
    fun i ↦ Equiv.sum_comp Fin.revPerm fun j ↦ M j i.rev
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Equiv.sum_comp Fin.revPerm fun i ↦ M j i

private theorem map_orderEmbOfFin_univ {n : ℕ} (α : Finset (Fin n)) :
    (Finset.univ : Finset (Fin α.card)).map (α.orderEmbOfFin rfl).toEmbedding = α := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp)
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.orderEmbOfFin_mem α rfl i

private theorem sum_orderEmbOfFin {n : ℕ} (α : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ i : Fin α.card, f (α.orderEmbOfFin rfl i)) = ∑ x ∈ α, f x := by
  conv_rhs => rw [← map_orderEmbOfFin_univ α, Finset.sum_map]
  rfl

private theorem sum_subposetFinset {n : ℕ} (M : PosetMatrix n) (α : Finset (Fin n)) :
    (∑ i : Fin α.card, ∑ j : Fin α.card, M.subposetFinset α i j) =
      ∑ r ∈ α, ∑ c ∈ α, M r c := by
  simp_rw [PosetMatrix.subposetFinset_apply, sum_orderEmbOfFin]
  exact sum_orderEmbOfFin α fun r ↦ ∑ c ∈ α, M r c

/-- Semi-equidual poset matrices have equal total entry sums. -/
theorem IsSemiEquidual.sum_eq {n : ℕ} {A B : PosetMatrix n} (h : IsSemiEquidual A B) :
    (∑ r : Fin n, ∑ c : Fin n, A r c) = ∑ r : Fin n, ∑ c : Fin n, B r c := by
  obtain ⟨α, _, hdual, hout⟩ := h
  have hprod (M : PosetMatrix n) :
      (∑ r : Fin n, ∑ c : Fin n, M r c) =
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ∈ α ∧ p.2 ∈ α),
          M p.1 p.2) +
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n ↦ ¬ (p.1 ∈ α ∧ p.2 ∈ α)), M p.1 p.2) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_product]
  have hin (M : PosetMatrix n) :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ∈ α ∧ p.2 ∈ α),
        M p.1 p.2) = ∑ r ∈ α, ∑ c ∈ α, M r c := by
    have hset : (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 ∈ α ∧ p.2 ∈ α) = α ×ˢ α := by ext ⟨r, c⟩; simp
    rw [hset, Finset.sum_product]
  rw [hprod A, hprod B, hin A, hin B, ← sum_subposetFinset A α, ← sum_subposetFinset B α,
    ← hdual, sum_dual_eq]
  congr 1
  exact Finset.sum_congr rfl fun p hp ↦ hout p.1 p.2 (Finset.mem_filter.mp hp).2

/-! ### 7. Interval Order Embeddings, Semi-Equiduality of Box Compositions, and Repairs -/

private def intervalOrderEmb {N : ℕ} (d L : ℕ) (h : d + L ≤ N) : Fin L ↪o Fin N where
  toFun u := ⟨d + u.1, by omega⟩
  inj' u₁ u₂ hu := Fin.ext (by have := congr_arg Fin.val hu; dsimp at this; omega)
  map_rel_iff' := fun {u₁ u₂} ↦ by change d + u₁.1 ≤ d + u₂.1 ↔ u₁.1 ≤ u₂.1; omega

@[simp] private theorem intervalOrderEmb_val {N : ℕ} (d L : ℕ) (h : d + L ≤ N) (u : Fin L) :
    (intervalOrderEmb d L h u).1 = d + u.1 := rfl

private theorem mem_map_intervalOrderEmb {N : ℕ} (d L : ℕ) (h : d + L ≤ N) (x : Fin N) :
    x ∈ (Finset.univ : Finset (Fin L)).map (intervalOrderEmb d L h).toEmbedding ↔
      d ≤ x.1 ∧ x.1 < d + L := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hxd, hxk⟩ ↦ ⟨⟨x.1 - d, by omega⟩, Fin.ext ?_⟩⟩
  · have hv : d + u.1 = x.1 := congr_arg Fin.val hu; have := u.2; omega
  · change d + (x.1 - d) = x.1; omega

private theorem heq_dual_of_heq {n₁ n₂ : ℕ} {M₁ : PosetMatrix n₁} {M₂ : PosetMatrix n₂}
    (hn : n₁ = n₂) (hM : M₁ ≍ M₂) : M₁.dual ≍ M₂.dual := by subst hn; cases hM; exact HEq.rfl
private theorem isDisconnectedPosetMatrix_of_heq {n₁ n₂ : ℕ} {M₁ : PosetMatrix n₁}
    {M₂ : PosetMatrix n₂} (hn : n₁ = n₂) (hM : M₁ ≍ M₂) (h : IsDisconnectedPosetMatrix M₂) :
    IsDisconnectedPosetMatrix M₁ := by subst hn; cases hM; exact h
private theorem isTotallyDisconnected_of_heq {n₁ n₂ : ℕ} {M₁ : PosetMatrix n₁}
    {M₂ : PosetMatrix n₂} (hn : n₁ = n₂) (hM : M₁ ≍ M₂) (h : IsTotallyDisconnected M₁) :
    IsTotallyDisconnected M₂ := by subst hn; cases hM; exact h

private theorem subposetFinset_map_orderEmb_heq {n L : ℕ} (M : PosetMatrix n)
    (emb : Fin L ↪o Fin n) :
    M.subposetFinset (Finset.univ.map emb.toEmbedding) ≍ M.subposet emb := by
  let α : Finset (Fin n) := Finset.univ.map emb.toEmbedding
  have hcard : α.card = L := by simp [α]
  have hemb : emb = α.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun x ↦ Finset.mem_map_of_mem _ (Finset.mem_univ x)
  refine PosetMatrix.heq_of_forall_apply hcard fun r c hr hc ↦ ?_
  change M (α.orderEmbOfFin rfl ⟨r, hr⟩) (α.orderEmbOfFin rfl ⟨c, hc⟩) =
    M (emb ⟨r, hcard ▸ hr⟩) (emb ⟨c, hcard ▸ hc⟩)
  rw [orderEmbOfFin_apply_cast α rfl hcard hcard r hr,
    orderEmbOfFin_apply_cast α rfl hcard hcard c hc, ← hemb]

private theorem isSemiEquidual_of_orderEmb {n L : ℕ} {A B : PosetMatrix n}
    (emb : Fin L ↪o Fin n) (hdisc : IsDisconnectedPosetMatrix (A.subposet emb))
    (hdual : (A.subposet emb).dual = B.subposet emb)
    (hout : ∀ r c : Fin n,
      ¬ (r ∈ Finset.univ.map emb.toEmbedding ∧ c ∈ Finset.univ.map emb.toEmbedding) →
      A r c = B r c) : IsSemiEquidual A B := by
  let α : Finset (Fin n) := Finset.univ.map emb.toEmbedding
  have hcard : α.card = L := by simp [α]
  have hA : A.subposetFinset α ≍ A.subposet emb := subposetFinset_map_orderEmb_heq A emb
  have hB : B.subposetFinset α ≍ B.subposet emb := subposetFinset_map_orderEmb_heq B emb
  refine ⟨α, isDisconnectedPosetMatrix_of_heq hcard hA hdisc, ?_, hout⟩
  exact eq_of_heq ((heq_dual_of_heq hcard hA).trans ((heq_of_eq hdual).trans hB.symm))

/-- First `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 1 1 0; 1 0 0 1` in the order-4 semi-equidual
pair. -/
@[expose] def example37A : PosetMatrix 4 where
  toMatrix := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 0, 0, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- Second `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 0 1 0; 1 0 1 1` in the order-4 semi-equidual
pair. -/
@[expose] def example37B : PosetMatrix 4 where
  toMatrix := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- First `5 × 5` poset matrix `1 0 0 0 0; 0 1 0 0 0; 0 1 1 0 0; 1 1 1 1 0; 1 1 1 1 1` in the
order-5 semi-equidual pair. -/
@[expose] def example37C : PosetMatrix 5 where
  toMatrix := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 1, 1, 0, 0],
    ![1, 1, 1, 1, 0], ![1, 1, 1, 1, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- Second `5 × 5` poset matrix `1 0 0 0 0; 1 1 0 0 0; 0 0 1 0 0; 1 1 1 1 0; 1 1 1 1 1` in the
order-5 semi-equidual pair. -/
@[expose] def example37D : PosetMatrix 5 where
  toMatrix := ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![1, 1, 1, 1, 0], ![1, 1, 1, 1, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- `example37A` and `example37B` are semi-equidual, witnessed by `{1, 2, 3}`
(1-indexed `{2, 3, 4}`). -/
theorem isSemiEquidual_example37AB : IsSemiEquidual example37A example37B :=
  isSemiEquidual_of_orderEmb (intervalOrderEmb (N := 4) 1 3 (by omega))
    (by decide) (by decide) fun r c ↦ by fin_cases r <;> fin_cases c <;> decide

/-- `example37C` and `example37D` are semi-equidual, witnessed by `{0, 1, 2}`
(1-indexed `{1, 2, 3}`). -/
theorem isSemiEquidual_example37CD : IsSemiEquidual example37C example37D :=
  isSemiEquidual_of_orderEmb (intervalOrderEmb (N := 5) 0 3 (by omega))
    (by decide) (by decide) fun r c ↦ by fin_cases r <;> fin_cases c <;> decide

/-- Contiguous interval subset `{x : Fin n | d ≤ x.1 ∧ x.1 < k}` of `Fin n`. -/
@[expose] def intervalFinset (n d k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ d ≤ x.1 ∧ x.1 < k

@[simp, grind =] theorem mem_intervalFinset {n d k : ℕ} {x : Fin n} :
    x ∈ intervalFinset n d k ↔ d ≤ x.1 ∧ x.1 < k :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

theorem isTotallyDisconnected_subposetFinset_intervalFinset_iff {n d k : ℕ} (hkn : k ≤ n)
    (A : PosetMatrix n) :
    IsTotallyDisconnected (A.subposetFinset (intervalFinset n d k)) ↔
      ∀ r c : Fin n, d ≤ r.1 → r.1 < k → d ≤ c.1 → c.1 < k → r ≠ c → A r c = 0 := by
  refine ⟨fun h r c hrd hrk hcd hck hne ↦ ?_, fun h i j hne ↦ ?_⟩
  · have hbound : d + (k - d) ≤ n := by omega
    let emb := intervalOrderEmb d (k - d) hbound
    have hmap : Finset.univ.map emb.toEmbedding = intervalFinset n d k := by
      ext x; rw [mem_map_intervalOrderEmb, mem_intervalFinset]; omega
    have hcard : (intervalFinset n d k).card = k - d := by rw [← hmap]; simp
    have heq : A.subposetFinset (intervalFinset n d k) ≍ A.subposet emb := by
      rw [← hmap]; exact subposetFinset_map_orderEmb_heq A emb
    have hsub : IsTotallyDisconnected (A.subposet emb) :=
      isTotallyDisconnected_of_heq hcard heq h
    let u : Fin (k - d) := ⟨r.1 - d, by omega⟩
    let v : Fin (k - d) := ⟨c.1 - d, by omega⟩
    have huv : u ≠ v := fun huv ↦ hne (Fin.ext (by
      have := congr_arg Fin.val huv; dsimp [u, v] at this; omega))
    have h0 := hsub u v huv; simp only [PosetMatrix.subposet_apply] at h0
    exact (A.apply_congr (by simp [emb, u]; omega) (by simp [emb, v]; omega)).trans h0
  · have hi := (mem_intervalFinset).mp (Finset.orderEmbOfFin_mem (intervalFinset n d k) rfl i)
    have hj := (mem_intervalFinset).mp (Finset.orderEmbOfFin_mem (intervalFinset n d k) rfl j)
    exact h _ _ hi.1 hi.2 hj.1 hj.2 fun hij ↦ hne ((OrderEmbedding.eq_iff_eq _).mp hij)

private theorem isTotallyDisconnected_intervalFinset_of_finRange {n d k : ℕ} (hkn : k ≤ n)
    (A : PosetMatrix n)
    (h : ((List.finRange n).all fun r ↦ (List.finRange n).all fun c ↦
      !decide (d ≤ r.1 ∧ r.1 < k ∧ d ≤ c.1 ∧ c.1 < k ∧ r ≠ c) || decide (A r c = 0)) = true) :
    IsTotallyDisconnected (A.subposetFinset (intervalFinset n d k)) := by
  rw [isTotallyDisconnected_subposetFinset_intervalFinset_iff hkn]
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  intro r c hr₁ hr₂ hc₁ hc₂ hne
  exact (h r trivial c trivial).resolve_left (not_not.mpr ⟨hr₁, hr₂, hc₁, hc₂, hne⟩)

/-- Unified semi-equiduality criterion for `posetBox`: if `B` is totally connected (`1 ≤ m`) and
`A` is totally disconnected on `[d, k)` (`d + 1 < k ≤ n`) with equal rows strictly left of `[d, k)`
and equal columns strictly below `[d, k)`, then `posetBox A ⟨d, _⟩ B` and `posetBox A ⟨k - 1, _⟩ B`
are semi-equidual. -/
theorem isSemiEquidual_posetBox_of_interval_totallyDisconnected {n m d k : ℕ}
    (hm : 1 ≤ m) (hdk : d + 1 < k) (hkn : k ≤ n) (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyConnected B)
    (hdisc : ∀ r c : Fin n, d ≤ r.1 → r.1 < k → d ≤ c.1 → c.1 < k → r ≠ c → A r c = 0)
    (hleft : ∀ r₁ r₂ : Fin n, d ≤ r₁.1 → r₁.1 < k → d ≤ r₂.1 → r₂.1 < k →
      ∀ c : Fin n, c.1 < d → A r₁ c = A r₂ c)
    (hbot : ∀ r : Fin n, k ≤ r.1 →
      ∀ c₁ c₂ : Fin n, d ≤ c₁.1 → c₁.1 < k → d ≤ c₂.1 → c₂.1 < k → A r c₁ = A r c₂) :
    IsSemiEquidual (posetBox A ⟨d, by omega⟩ B) (posetBox A ⟨k - 1, by omega⟩ B) := by
  have hBchain : B = PosetMatrix.chain m := eq_chain_iff_isTotallyConnected.mpr hB
  subst hBchain
  let i₁ : Fin n := ⟨d, by omega⟩
  let i₂ : Fin n := ⟨k - 1, by omega⟩
  let L : ℕ := k - d + m - 1
  let emb := intervalOrderEmb d L (by dsimp [L]; omega : d + L ≤ n + m - 1)
  have hproj₁ (w : Fin L) :
      (boxProj i₁ m (emb w)).1 = if w.1 < m then d else d + 1 + (w.1 - m) := by
    have hw := w.2; dsimp [L] at hw
    by_cases hwlt : w.1 < m
    · rw [boxProj_eq_self_of_mid i₁ m (by simp [emb, i₁]) (by simp [emb, i₁]; omega),
        ite_eq_left_iff.mpr fun h ↦ absurd hwlt h]
    · rw [boxProj_val_gt i₁ m (by simp [emb, i₁]; omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h hwlt]
      simp [emb, i₁]; omega
  have hproj₂ (w : Fin L) :
      (boxProj i₂ m (emb w)).1 = if w.1 < k - 1 - d then d + w.1 else k - 1 := by
    have hw := w.2; dsimp [L] at hw
    by_cases hwlt : w.1 < k - 1 - d
    · rw [boxProj_val_lt i₂ m (by simp [emb, i₂]; omega),
        ite_eq_left_iff.mpr fun h ↦ absurd hwlt h]; rfl
    · rw [boxProj_eq_self_of_mid i₂ m (by simp [emb, i₂]; omega) (by simp [emb, i₂]; omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h hwlt]
  have hE_sub (u v : Fin L) :
      (posetBox A i₁ (PosetMatrix.chain m)).subposet emb u v =
        if (u.1 < m ∧ v.1 ≤ u.1) ∨ u = v then 1 else 0 := by
    have hu := u.2; have hv := v.2; dsimp [L] at hu hv; simp only [PosetMatrix.subposet_apply]
    by_cases hmid : u.1 < m ∧ v.1 < m
    · rw [posetBox_apply_mid A i₁ _ (by simp [emb, i₁]) (by simp [emb, i₁]; omega)
        (by simp [emb, i₁]) (by simp [emb, i₁]; omega), PosetMatrix.chain_apply]
      refine ite_zero_congr ⟨fun h ↦ Or.inl ⟨hmid.1, ?_⟩, fun h ↦ ?_⟩ rfl
      · rw [Fin.le_def] at h; simp [emb, i₁] at h; omega
      · rcases h with ⟨_, hvu⟩ | rfl
        · rw [Fin.le_def]; simp [emb, i₁]; omega
        · exact le_rfl
    · rw [posetBox_apply_of_not_mid A i₁ _ (by simp [emb, i₁]; omega)]
      by_cases huv : u = v
      · subst huv; simp
      · rw [ite_eq_right_iff.mpr (by
          rintro (⟨hu', hvu⟩ | rfl)
          · exact False.elim (hmid ⟨hu', by omega⟩)
          · exact False.elim (huv rfl))]
        exact hdisc _ _ (by rw [hproj₁]; split_ifs <;> omega) (by rw [hproj₁]; split_ifs <;> omega)
          (by rw [hproj₁]; split_ifs <;> omega) (by rw [hproj₁]; split_ifs <;> omega) fun hp ↦
          huv (Fin.ext (by
            have hpv := congr_arg Fin.val hp; rw [hproj₁, hproj₁] at hpv
            split_ifs at hpv <;> omega))
  have hF_sub (u v : Fin L) :
      (posetBox A i₂ (PosetMatrix.chain m)).subposet emb u v =
        if (k - 1 - d ≤ v.1 ∧ v.1 ≤ u.1) ∨ u = v then 1 else 0 := by
    have hu := u.2; have hv := v.2; dsimp [L] at hu hv; simp only [PosetMatrix.subposet_apply]
    by_cases hmid : k - 1 - d ≤ u.1 ∧ k - 1 - d ≤ v.1
    · rw [posetBox_apply_mid A i₂ _ (by simp [emb, i₂]; omega) (by simp [emb, i₂]; omega)
        (by simp [emb, i₂]; omega) (by simp [emb, i₂]; omega), PosetMatrix.chain_apply]
      refine ite_zero_congr ⟨fun h ↦ Or.inl ⟨hmid.2, ?_⟩, fun h ↦ ?_⟩ rfl
      · rw [Fin.le_def] at h; simp [emb, i₂] at h; omega
      · rcases h with ⟨_, hvu⟩ | rfl
        · rw [Fin.le_def]; simp [emb, i₂]; omega
        · exact le_rfl
    · rw [posetBox_apply_of_not_mid A i₂ _ (by simp [emb, i₂]; omega)]
      by_cases huv : u = v
      · subst huv; simp
      · rw [ite_eq_right_iff.mpr (by
          rintro (⟨hv', hvu⟩ | rfl)
          · exact False.elim (hmid ⟨by omega, hv'⟩)
          · exact False.elim (huv rfl))]
        exact hdisc _ _ (by rw [hproj₂]; split_ifs <;> omega) (by rw [hproj₂]; split_ifs <;> omega)
          (by rw [hproj₂]; split_ifs <;> omega) (by rw [hproj₂]; split_ifs <;> omega) fun hp ↦
          huv (Fin.ext (by
            have hpv := congr_arg Fin.val hp; rw [hproj₂, hproj₂] at hpv
            split_ifs at hpv <;> omega))
  refine isSemiEquidual_of_orderEmb emb ?_ ?_ ?_
  · let β : Finset (Fin L) := Finset.univ.filter fun u : Fin L ↦ u.1 < m
    refine ⟨β, ⟨⟨0, by dsimp [L]; omega⟩, by simp [β]; omega⟩, fun huniv ↦ ?_,
      fun u hu v hv ↦ ?_⟩
    · have hmem : (⟨m, by dsimp [L]; omega⟩ : Fin L) ∈ β := huniv ▸ Finset.mem_univ _
      simp [β] at hmem
    · simp only [β, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu hv
      have huv : u ≠ v := fun h ↦ by subst h; omega
      rw [hE_sub v u, hE_sub u v]
      exact ⟨ite_eq_right_iff.mpr fun hc ↦ by
          rcases hc with ⟨_, _⟩ | h2 <;> [omega; exact absurd h2.symm huv],
        ite_eq_right_iff.mpr fun hc ↦ by
          rcases hc with ⟨_, _⟩ | h2 <;> [omega; exact absurd h2 huv]⟩
  · ext u v; rw [PosetMatrix.dual_apply, hE_sub v.rev u.rev, hF_sub u v]
    have hu := u.2; have hv := v.2; dsimp [L] at hu hv
    exact ite_zero_congr (by simp only [Fin.rev_inj, eq_comm, Fin.val_rev]; dsimp [L]; omega) rfl
  · intro r c hrc
    have hmem_iff (x : Fin (n + m - 1)) :
        x ∈ Finset.univ.map emb.toEmbedding ↔ d ≤ x.1 ∧ x.1 < k + m - 1 := by
      rw [mem_map_intervalOrderEmb]; dsimp [L]; omega
    rw [hmem_iff, hmem_iff] at hrc
    rw [posetBox_apply_of_not_mid A i₁ _ (by dsimp [i₁]; omega),
      posetBox_apply_of_not_mid A i₂ _ (by dsimp [i₂]; omega)]
    have hproj_out (x : Fin (n + m - 1)) (hx : ¬ (d ≤ x.1 ∧ x.1 < k + m - 1)) :
        boxProj i₁ m x = boxProj i₂ m x :=
      Fin.ext (by simp only [boxProj_val_eq_if]; dsimp [i₁, i₂]; split_ifs <;> omega)
    have hproj_in₁ (x : Fin (n + m - 1)) (hx : d ≤ x.1 ∧ x.1 < k + m - 1) :
        d ≤ (boxProj i₁ m x).1 ∧ (boxProj i₁ m x).1 < k := by
      simp only [boxProj_val_eq_if]; dsimp [i₁]; split_ifs <;> omega
    have hproj_in₂ (x : Fin (n + m - 1)) (hx : d ≤ x.1 ∧ x.1 < k + m - 1) :
        d ≤ (boxProj i₂ m x).1 ∧ (boxProj i₂ m x).1 < k := by
      simp only [boxProj_val_eq_if]; dsimp [i₂]; split_ifs <;> omega
    by_cases hr : d ≤ r.1 ∧ r.1 < k + m - 1
    · have hc : ¬ (d ≤ c.1 ∧ c.1 < k + m - 1) := fun hc ↦ hrc ⟨hr, hc⟩
      rw [hproj_out c hc]
      by_cases hcd : c.1 < d
      · exact hleft _ _ (hproj_in₁ r hr).1 (hproj_in₁ r hr).2 (hproj_in₂ r hr).1
          (hproj_in₂ r hr).2 _ (by simp only [boxProj_val_eq_if]; dsimp [i₂]; split_ifs <;> omega)
      · have hck : k ≤ (boxProj i₂ m c).1 := by
          simp only [boxProj_val_eq_if]; dsimp [i₂]; split_ifs <;> omega
        rw [A.apply_eq_zero_of_lt (by rw [Fin.lt_def]; have := (hproj_in₁ r hr).2; omega),
          A.apply_eq_zero_of_lt (by rw [Fin.lt_def]; have := (hproj_in₂ r hr).2; omega)]
    · rw [hproj_out r hr]
      by_cases hc : d ≤ c.1 ∧ c.1 < k + m - 1
      · by_cases hrd : r.1 < d
        · have hrp : (boxProj i₂ m r).1 < d := by
            simp only [boxProj_val_eq_if]; dsimp [i₂]; split_ifs <;> omega
          rw [A.apply_eq_zero_of_lt (by rw [Fin.lt_def]; have := (hproj_in₁ c hc).1; omega),
            A.apply_eq_zero_of_lt (by rw [Fin.lt_def]; have := (hproj_in₂ c hc).1; omega)]
        · exact hbot _ (by simp only [boxProj_val_eq_if]; dsimp [i₂]; split_ifs <;> omega) _ _
            (hproj_in₁ c hc).1 (hproj_in₁ c hc).2 (hproj_in₂ c hc).1 (hproj_in₂ c hc).2
      · rw [hproj_out c hc]

private theorem eq_of_adj_eq {α : Type*} {d k : ℕ} (f : ∀ p, d ≤ p → p < k → α)
    (hadj : ∀ (p : ℕ) (hdp : d ≤ p) (hpk : p + 1 < k),
      f p hdp (by omega) = f (p + 1) (by omega) hpk) :
    ∀ (x y : ℕ) (hxd : d ≤ x) (hxk : x < k) (hyd : d ≤ y) (hyk : y < k),
      f x hxd hxk = f y hyd hyk := by
  have hle : ∀ (t x : ℕ) (hxd : d ≤ x) (hxtk : x + t < k),
      f x hxd (by omega) = f (x + t) (by omega) hxtk := by
    intro t; induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro x hxd hxtk
      exact (ih x hxd (by omega)).trans (hadj (x + t) (by omega) (by omega))
  intro x y hxd hxk hyd hyk
  rcases le_total x y with hxy | hyx
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy; exact hle t x hxd hyk
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hyx; exact (hle t y hyd hxk).symm

/-- Prefix semi-equiduality criterion: if `A` is totally disconnected on the prefix
`{0, …, k - 1}` (`1 < k < n`) and adjacent columns of `A[{k, …, n - 1} | {0, …, k - 1}]` agree,
then `posetBox A 0 B` and `posetBox A ⟨k - 1, _⟩ B` are semi-equidual for every totally connected
`B : PosetMatrix m` (`1 ≤ m`). -/
theorem thm39_part1 {n m k : ℕ} (hm : 1 ≤ m) (hk₁ : 1 < k) (hkn : k < n)
    (A : PosetMatrix n) (B : PosetMatrix m) (hB : IsTotallyConnected B)
    (hα : IsTotallyDisconnected (A.subposetFinset (intervalFinset n 0 k)))
    (hD : ∀ (p : ℕ) (hp : p + 1 < k) (r : Fin n), k ≤ r.1 →
      A r ⟨p, by omega⟩ = A r ⟨p + 1, by omega⟩) :
    IsSemiEquidual (posetBox A ⟨0, by omega⟩ B) (posetBox A ⟨k - 1, by omega⟩ B) := by
  refine isSemiEquidual_posetBox_of_interval_totallyDisconnected (d := 0) (k := k) hm
    (by omega) (le_of_lt hkn) A B hB
    ((isTotallyDisconnected_subposetFinset_intervalFinset_iff (le_of_lt hkn) A).mp hα)
    (fun _ _ _ _ _ _ c hc ↦ by omega) fun r hr c₁ c₂ _ hc₁ _ hc₂ ↦ ?_
  exact eq_of_adj_eq (d := 0) (k := k) (fun p _ hp ↦ A r ⟨p, by omega⟩)
    (fun p _ hp ↦ hD p hp r hr) c₁ c₂ (Nat.zero_le _) hc₁ (Nat.zero_le _) hc₂

/-- Repaired suffix semi-equiduality criterion: if `A` is totally disconnected on the suffix
`{d, …, n - 1}` (`d + 1 < n`, covering 1-indexed `2 ≤ k < n` when `0 < d`) and adjacent rows of
`A[{d, …, n - 1} | {0, …, d - 1}]` agree, then `posetBox A ⟨d, _⟩ B` and
`posetBox A ⟨n - 1, _⟩ B` are semi-equidual for every totally connected `B : PosetMatrix m`
(`1 ≤ m`). -/
theorem thm39_part2_repaired {n m d : ℕ} (hm : 1 ≤ m) (hdn : d + 1 < n)
    (A : PosetMatrix n) (B : PosetMatrix m) (hB : IsTotallyConnected B)
    (hα : IsTotallyDisconnected (A.subposetFinset (intervalFinset n d n)))
    (hD : ∀ (p : ℕ) (hp : d + p + 1 < n) (c : Fin n), c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c) :
    IsSemiEquidual (posetBox A ⟨d, by omega⟩ B) (posetBox A ⟨n - 1, by omega⟩ B) := by
  refine isSemiEquidual_posetBox_of_interval_totallyDisconnected (d := d) (k := n) hm
    hdn le_rfl A B hB
    ((isTotallyDisconnected_subposetFinset_intervalFinset_iff le_rfl A).mp hα)
    (fun r₁ r₂ hr₁d hr₁n hr₂d hr₂n c hc ↦ ?_) (fun r hr ↦ by omega)
  exact eq_of_adj_eq (d := d) (k := n) (fun x _ hxn ↦ A ⟨x, hxn⟩ c)
    (fun x hdx hxn ↦
      (A.apply_congr (by dsimp; omega) rfl).trans
        ((hD (x - d) (by omega) c hc).trans (A.apply_congr (by dsimp; omega) rfl)))
    r₁.1 r₂.1 hr₁d hr₁n hr₂d hr₂n

/-- Repaired interior-interval semi-equiduality criterion: if `A` is totally disconnected on the
interval `{d, …, k - 1}` (`d + 1 < k`, `k < n`), adjacent rows of
`A[{d, …, k - 1} | {0, …, d - 1}]` agree, and adjacent columns of
`A[{k, …, n - 1} | {d, …, k - 1}]` agree, then `posetBox A ⟨d, _⟩ B` and
`posetBox A ⟨k - 1, _⟩ B` are semi-equidual for every totally connected `B : PosetMatrix m`
(`1 ≤ m`). -/
theorem thm39_part3_repaired {n m d k : ℕ} (hm : 1 ≤ m) (hdk : d + 1 < k)
    (hkn : k < n) (A : PosetMatrix n) (B : PosetMatrix m) (hB : IsTotallyConnected B)
    (hα : IsTotallyDisconnected (A.subposetFinset (intervalFinset n d k)))
    (hLeft : ∀ (p : ℕ) (hp : d + p + 1 < k) (c : Fin n), c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c)
    (hBot : ∀ (p : ℕ) (hp : d + p + 1 < k) (r : Fin n), k ≤ r.1 →
      A r ⟨d + p, by omega⟩ = A r ⟨d + p + 1, by omega⟩) :
    IsSemiEquidual (posetBox A ⟨d, by omega⟩ B) (posetBox A ⟨k - 1, by omega⟩ B) := by
  refine isSemiEquidual_posetBox_of_interval_totallyDisconnected (d := d) (k := k) hm
    hdk (le_of_lt hkn) A B hB
    ((isTotallyDisconnected_subposetFinset_intervalFinset_iff (le_of_lt hkn) A).mp hα)
    (fun r₁ r₂ hr₁d hr₁k hr₂d hr₂k c hc ↦ ?_) (fun r hr c₁ c₂ hc₁d hc₁k hc₂d hc₂k ↦ ?_)
  · exact eq_of_adj_eq (d := d) (k := k) (fun x _ _ ↦ A ⟨x, by omega⟩ c)
      (fun x hdx hxk ↦ (A.apply_congr (by dsimp; omega) rfl).trans
        ((hLeft (x - d) (by omega) c hc).trans (A.apply_congr (by dsimp; omega) rfl)))
      r₁.1 r₂.1 hr₁d hr₁k hr₂d hr₂k
  · exact eq_of_adj_eq (d := d) (k := k) (fun x _ _ ↦ A r ⟨x, by omega⟩)
      (fun x hdx hxk ↦ (A.apply_congr rfl (by dsimp; omega)).trans
        ((hBot (x - d) (by omega) r hr).trans (A.apply_congr rfl (by dsimp; omega))))
      c₁.1 c₂.1 hc₁d hc₁k hc₂d hc₂k

/-- No totally connected poset matrix is semi-equidual to any poset matrix, because every
principal subposet matrix of a chain is again a chain and hence connected. -/
theorem not_isSemiEquidual_of_isTotallyConnected_left {n : ℕ} {A B : PosetMatrix n}
    (hA : IsTotallyConnected A) : ¬ IsSemiEquidual A B := by
  rintro ⟨α, hdisc, _, _⟩
  have hsub : IsTotallyConnected (A.subposetFinset α) := fun i j hji ↦
    hA _ _ ((OrderEmbedding.le_iff_le _).mpr hji)
  rw [eq_chain_iff_isTotallyConnected.mpr hsub] at hdisc
  exact isConnectedPosetMatrix_chain α.card hdisc

/-- Counterexample to the unedited boundary `k = n` in the suffix semi-equiduality claim:
for `A = B = chain 2` and `i = 1` (1-indexed `k = n = 2`), all literal hypotheses hold vacuously,
yet `posetBox A 1 B = chain 3` is not semi-equidual to itself. -/
theorem counterexample_thm39_part2_kn :
    let A := PosetMatrix.chain 2
    let B := PosetMatrix.chain 2
    let i : Fin 2 := 1
    IsTotallyConnected B ∧
      IsTotallyDisconnected (A.subposetFinset (intervalFinset 2 1 2)) ∧
      ¬ IsSemiEquidual (posetBox A i B) (posetBox A i B) := by
  refine ⟨isTotallyConnected_chain 2,
    isTotallyDisconnected_intervalFinset_of_finRange le_rfl _ (by decide), ?_⟩
  have hbox : posetBox (PosetMatrix.chain 2) 1 (PosetMatrix.chain 2) = PosetMatrix.chain 3 := by
    decide
  rw [hbox]; exact not_isSemiEquidual_of_isTotallyConnected_left (isTotallyConnected_chain 3)

/-- `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 0 0 1 0; 0 0 0 1` (`C_2 ⊔ C_1 ⊔ C_1`). -/
@[expose] def thm39Part3CounterexampleA : PosetMatrix 4 where
  toMatrix := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- Counterexample to the literal interior-interval semi-equiduality condition: on `n = 4` with
1-indexed `α = {2, 3}` (`intervalFinset 4 1 3`) and `B = chain 2`, `thm39Part3CounterexampleA` is
totally disconnected on `α` and every row of `A[{3, 4} | {1, 2}]` (0-indexed rows `{2, 3}`, cols
`{0, 1}`) is the zero vector `(0, 0)`, yet `posetBox A 1 B` (entry sum `8`) and `posetBox A 2 B`
(entry sum `7`) are not semi-equidual. -/
theorem counterexample_thm39_part3 :
    let A := thm39Part3CounterexampleA
    let B := PosetMatrix.chain 2
    IsTotallyConnected B ∧
      IsTotallyDisconnected (A.subposetFinset (intervalFinset 4 1 3)) ∧
      (∀ r : Fin 4, 2 ≤ r.1 → ∀ c : Fin 4, c.1 < 2 → A r c = 0) ∧
      (∑ r : Fin 5, ∑ c : Fin 5, posetBox A 1 B r c) = 8 ∧
      (∑ r : Fin 5, ∑ c : Fin 5, posetBox A 2 B r c) = 7 ∧
      ¬ IsSemiEquidual (posetBox A 1 B) (posetBox A 2 B) := by
  refine ⟨isTotallyConnected_chain 2,
    isTotallyDisconnected_intervalFinset_of_finRange (by omega) _ (by decide),
    fun r ↦ by fin_cases r <;> decide, by decide, by decide, fun h ↦ ?_⟩
  have hsum := h.sum_eq; revert hsum; decide

/-! ### 8. Concrete Semi-Equiduality Benchmarks and Joint Non-Vacuity Witnesses -/

/-- `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 0 1 0; 1 0 0 1` illustrating suffix
semi-equiduality at 1-indexed insertion points `2` and `4`. -/
@[expose] def example310A : PosetMatrix 4 where
  toMatrix := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

theorem posetBox_example310_one :
    (posetBox example310A 1 (PosetMatrix.chain 2)).toMatrix =
      ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 1, 0, 0],
        ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem posetBox_example310_three :
    (posetBox example310A 3 (PosetMatrix.chain 2)).toMatrix =
      ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0],
        ![1, 0, 0, 1, 0], ![1, 0, 0, 1, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem isSemiEquidual_example310 :
    IsSemiEquidual (posetBox example310A 1 (PosetMatrix.chain 2))
      (posetBox example310A 3 (PosetMatrix.chain 2)) :=
  thm39_part2_repaired (n := 4) (m := 2) (d := 1) (by omega) (by omega)
    example310A (PosetMatrix.chain 2) (isTotallyConnected_chain 2)
    (isTotallyDisconnected_intervalFinset_of_finRange le_rfl _ (by decide))
    (fun p hp c hc ↦ by
      have hc0 : c = 0 := Fin.ext (by omega)
      subst hc0
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl)

/-- `4 × 4` poset matrix `1 0 0 0; 0 1 0 0; 1 1 1 0; 1 1 1 1` illustrating prefix
semi-equiduality at 1-indexed insertion points `1` and `2`. -/
@[expose] def example312A : PosetMatrix 4 where
  toMatrix := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

theorem posetBox_example312_zero :
    posetBox example312A 0 (PosetMatrix.chain 2) = example37D := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem posetBox_example312_one :
    posetBox example312A 1 (PosetMatrix.chain 2) = example37C := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem isSemiEquidual_example312 :
    IsSemiEquidual (posetBox example312A 0 (PosetMatrix.chain 2))
      (posetBox example312A 1 (PosetMatrix.chain 2)) :=
  thm39_part1 (n := 4) (m := 2) (k := 2) (by omega) (by omega) (by omega)
    example312A (PosetMatrix.chain 2) (isTotallyConnected_chain 2)
    (isTotallyDisconnected_intervalFinset_of_finRange (by omega) _ (by decide))
    (fun p hp r hr ↦ by
      rcases (by omega : p = 0) with rfl
      fin_cases r <;> first | exact absurd hr (by decide) | rfl)

private theorem isConnectedPosetMatrix_of_col_zero_eq_one {n : ℕ} (hn : 1 ≤ n)
    {M : PosetMatrix n} (h0 : ∀ r : Fin n, M r ⟨0, hn⟩ = 1) : IsConnectedPosetMatrix M := by
  rintro ⟨α, ⟨k, hk⟩, huniv, hsep⟩
  have h0mem : (⟨0, hn⟩ : Fin n) ∈ α := by
    by_cases hk0 : k = ⟨0, hn⟩
    · exact hk0 ▸ hk
    · by_contra hnot; have := (hsep k hk ⟨0, hn⟩ hnot).2; have := h0 k; omega
  refine huniv (Finset.eq_univ_iff_forall.mpr fun x ↦ ?_)
  by_contra hx; have := (hsep ⟨0, hn⟩ h0mem x hx).1; have := h0 x; omega

/-- Non-degenerate `5 × 5` connected poset matrix `1 0 0 0 0; 1 1 0 0 0; 1 0 1 0 0; 1 1 1 1 0;
1 1 1 1 1` witnessing `thm39_part3_repaired` on the interior interval `{1, 2}`
(1-indexed `{2, 3}`). -/
@[expose] def nonvacuityThm39Part3A : PosetMatrix 5 where
  toMatrix := ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0],
    ![1, 1, 1, 1, 0], ![1, 1, 1, 1, 1]]
  isPosetMatrix := isPosetMatrix_of_finRange_all _ (by decide)

/-- Joint non-vacuity witness for `thm39_part3_repaired` on a `5 × 5` connected non-chain poset
matrix at interior interval `d = 1, k = 3` with `B = chain 2` producing distinct semi-equidual
`6 × 6` poset matrices. -/
theorem nonvacuity_thm39_part3_repaired :
    IsConnectedPosetMatrix nonvacuityThm39Part3A ∧
      ¬ IsTotallyConnected nonvacuityThm39Part3A ∧
      posetBox nonvacuityThm39Part3A 1 (PosetMatrix.chain 2) ≠
        posetBox nonvacuityThm39Part3A 2 (PosetMatrix.chain 2) ∧
      IsSemiEquidual (posetBox nonvacuityThm39Part3A 1 (PosetMatrix.chain 2))
        (posetBox nonvacuityThm39Part3A 2 (PosetMatrix.chain 2)) := by
  refine ⟨isConnectedPosetMatrix_of_col_zero_eq_one (by omega) fun r ↦ by fin_cases r <;> decide,
    by decide, fun hEq ↦ ?_, ?_⟩
  · have h21 := congr_arg (fun M : PosetMatrix 6 ↦ M 2 1) hEq; revert h21; decide
  · exact thm39_part3_repaired (n := 5) (m := 2) (d := 1) (k := 3)
      (by omega) (by omega) (by omega)
      nonvacuityThm39Part3A (PosetMatrix.chain 2) (isTotallyConnected_chain 2)
      (isTotallyDisconnected_intervalFinset_of_finRange (by omega) _ (by decide))
      (fun p hp c hc ↦ by
        rcases (by omega : p = 0) with rfl
        have hc0 : c = 0 := Fin.ext (by omega); subst hc0; rfl)
      (fun p hp r hr ↦ by
        rcases (by omega : p = 0) with rfl
        fin_cases r <;> first | exact absurd hr (by decide) | rfl)

/-- Joint non-vacuity witness for `isSelfDual_posetBox_iff_of_rev_eq` at the odd-size central index
`n = 3, i = 1` (`i.rev = i`), substituting the `4 × 4` connected non-chain self-dual diamond
`example29A` into `chain 3` to obtain a `6 × 6` connected non-chain self-dual poset matrix. -/
theorem nonvacuity_isSelfDual_posetBox :
    let A := PosetMatrix.chain 3
    let B := example29A
    let i : Fin 3 := 1
    i.rev = i ∧ IsSelfDual A ∧ IsSelfDual B ∧
      IsConnectedPosetMatrix (posetBox A i B) ∧
      ¬ IsTotallyConnected (posetBox A i B) ∧
      IsSelfDual (posetBox A i B) :=
  ⟨rfl, isSelfDual_chain 3, by decide,
    isConnectedPosetMatrix_of_col_zero_eq_one (by omega) fun r ↦ by fin_cases r <;> decide,
    by decide,
    (isSelfDual_posetBox_iff_of_rev_eq (by omega : 1 ≤ 4) (rfl : (1 : Fin 3).rev = 1)).mpr
      ⟨isSelfDual_chain 3, by decide⟩⟩

end Papers.arxiv_2401_06814
end

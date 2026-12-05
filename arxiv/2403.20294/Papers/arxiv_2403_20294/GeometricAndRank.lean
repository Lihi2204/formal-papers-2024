module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Poe, Enrique Mallada, Rene Vidal,
   "Invertibility of Discrete-Time Linear Systems with Sparse Inputs", arXiv:2403.20294,
   https://arxiv.org/abs/2403.20294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_20294.Defs
public import Papers.arxiv_2403_20294.SubspaceArrangement
import Mathlib.Data.Finset.Powerset

/-!
# Geometric and Rank-Based Characterizations of Left Sparse Invertibility

This module formalizes the geometric and rank-based characterizations of left `s`-sparse
invertibility for discrete-time linear time-invariant systems under standard Lean axioms,
covering the weakly `s`-sparse unobservable arrangement `V(s)`, the strongly `s`-sparse reachable
set `T(s)`, their finite-horizon approximations and set recursions, geometric and finite-delay rank
characterizations, and explicit counterexamples witnessing the sharp stabilization and delay bounds.

## Main declarations

* `Papers.arxiv_2403_20294.LinearSystem.weaklySparseUnobsSet`, `weaklySparseStep`,
  `weaklySparseApprox`, `weakSparseObsIndex`: `V(s)`, backward step `f_s`, approximations `V_k(s)`,
  descending stabilization, finite arrangement structure, index `ν_s`, and binomial size bound.
* `Papers.arxiv_2403_20294.LinearSystem.stronglySparseReachSet`, `stronglySparseApprox`,
  `stronglySparseStep`, `strongSparseReachIndex`: `T(s)`, approximations `T_k(s)`, forward step,
  conditional finite-arrangement equivalence, and reachability index `τ_s`.
* `Papers.arxiv_2403_20294.LinearSystem.isLeftSparseInvertible_geom_tfae`,
  `isLeftSparseInvertible_iff_geom_arrangements`, `isLeftSparseInvertible_iff_ker_inter_preimage`,
  `weaklySparseUnobsSet_two_mul_eq_zero_iff_state_recovery`: geometric equivalences and initial
  state recovery under unknown `s`-sparse inputs.
* `Papers.arxiv_2403_20294.LinearSystem.IsSparseInvertibleWithDelay`, `inherentSparseDelay`,
  `rank_respSubmatrix_eq_card_sub_finrank_add`, `isLeftSparseInvertible_iff_exists_delay_le`:
  delay rank condition, kernel-dimension formula, and sharp delay bound `d_s ≤ ν_{2s}`.
* `Papers.arxiv_2403_20294.shearReachCounterexample`, `unitDelayCounterexample`: explicit `2 × 2`
  and `1 × 1` counterexamples showing `T(s)` need not stabilize and `d_s = ν_{2s}` can be attained.

## Source correspondence

* Section III.A (`cdc2024_kpoe_sparse-inversion.tex`, lines 234–370) and V.D (lines 562–564):
  Definitions 8–9, Eq. (5), Lemma 1, Propositions 1–2, repaired Proposition [2], Corollary 1, and
  strong observability remark.
* Section III.B (`cdc2024_kpoe_sparse-inversion.tex`, lines 375–399): repaired Proposition 3 and
  inherent sparse delay `d_s ≤ ν_{2s}`.

## Formalization Notes

* Section III.A (`cdc2024_kpoe_sparse-inversion.tex`, lines 329–336, unlabelled Proposition [2] in
  `arXiv:2403.20294v1`): `T_k(s)` is ascending rather than descending, so `T(s)` is a finite
  subspace arrangement iff `∃ N, T_N(s) = T_{N+1}(s)`; `shearReachCounterexample` refutes
  unconditional stabilization (`T_k(1)` is a union of `k` distinct lines for all `k ≥ 1`).
* Section III.B (`cdc2024_kpoe_sparse-inversion.tex`, lines 375–399, Proposition 3 in
  `arXiv:2403.20294v1`): `V_N(2s) = V(2s)` holds at `N = ν_{2s}`, yielding the sharp bound
  `N ≤ ν_{2s}` (`d_s ≤ ν_{2s}`) rather than `<`, with equality `d_1 = ν_2 = 1` on
  `unitDelayCounterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2403_20294
open scoped Matrix Pointwise

/-! ### Finite-arrangement cover bounds for `s`-sparse vectors -/

/-- `sparseVectors m s` equals the union of coordinate subspaces of exact size `min s m`. -/
theorem sparseVectors_eq_biUnion_powersetCard (m s : ℕ) :
    sparseVectors m s =
      ⋃ S ∈ Finset.powersetCard (min s m) (Finset.univ : Finset (Fin m)),
        (coordSubspace S : Set (Fin m → ℝ)) := by
  ext u; rw [mem_sparseVectors_iff, Set.mem_iUnion₂]; constructor
  · rintro ⟨S₀, hS₀, huS₀⟩; rw [mem_sparseSupports_iff] at hS₀
    have hcard_univ : S₀.card ≤ m := by simpa using Finset.card_le_univ S₀
    have hsdiff_card : min s m - S₀.card ≤ (Finset.univ \ S₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hsdiff_card
    have hdisj : Disjoint S₀ R :=
      Finset.disjoint_left.mpr fun x hxS₀ hxR ↦ (Finset.mem_sdiff.mp (hRsub hxR)).2 hxS₀
    refine ⟨S₀ ∪ R, ?_, coordSubspace_mono Finset.subset_union_left huS₀⟩
    rw [Finset.mem_powersetCard, Finset.card_union_of_disjoint hdisj, hRcard]
    exact ⟨Finset.subset_univ _, by omega⟩
  · rintro ⟨S, hS, huS⟩; rw [Finset.mem_powersetCard] at hS
    exact ⟨S, mem_sparseSupports_iff.mpr (hS.2.le.trans (Nat.min_le_left s m)), huS⟩
/-- For every `m` and `s`, `sparseVectors m s` is a finite subspace arrangement in `ℝ^m`. -/
theorem isFiniteSubspaceArrangement_sparseVectors (m s : ℕ) :
    IsFiniteSubspaceArrangement (sparseVectors m s) := by
  rw [sparseVectors_def]; exact isFiniteSubspaceArrangement_biUnion (sparseSupports m s) _
/-- The arrangement size of `sparseVectors m s` is at most `Nat.choose m (min s m)`. -/
theorem arrangementSize_sparseVectors_le (m s : ℕ) :
    arrangementSize (sparseVectors m s) ≤ Nat.choose m (min s m) := by
  rw [sparseVectors_eq_biUnion_powersetCard]
  exact (arrangementSize_biUnion_subspaces_le _ coordSubspace).trans (by simp)
/-- When `s ≤ m`, the arrangement size of `sparseVectors m s` is at most `Nat.choose m s`. -/
theorem arrangementSize_sparseVectors_le_choose {m s : ℕ} (hs : s ≤ m) :
    arrangementSize (sparseVectors m s) ≤ Nat.choose m s := by
  simpa [Nat.min_eq_left hs] using arrangementSize_sparseVectors_le m s
/-- The arrangement size of `sparseVectors m s` is at most `(sparseSupports m s).card`. -/
theorem arrangementSize_sparseVectors_le_card (m s : ℕ) :
    arrangementSize (sparseVectors m s) ≤ (sparseSupports m s).card := by
  rw [sparseVectors_def]; exact arrangementSize_biUnion_subspaces_le (sparseSupports m s) _

namespace LinearSystem
variable {n m p : ℕ}

/-! ### Weakly `s`-sparse unobservable set, set iteration, and finite stabilization -/

/-- Weakly `s`-sparse unobservable set `V(s)` of states with a zero-output `s`-sparse input. -/
def weaklySparseUnobsSet (sys : LinearSystem n m p) (s : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ u ∈ sparseInputSeqs m s, sys.infResponse x u = 0}
/-- Unfolding equation for `weaklySparseUnobsSet`. -/
theorem weaklySparseUnobsSet_def (sys : LinearSystem n m p) (s : ℕ) :
    sys.weaklySparseUnobsSet s = {x | ∃ u ∈ sparseInputSeqs m s, sys.infResponse x u = 0} := rfl
/-- Membership characterization for `weaklySparseUnobsSet`. -/
@[simp, grind =] theorem mem_weaklySparseUnobsSet_iff (sys : LinearSystem n m p) {s : ℕ}
    {x : Fin n → ℝ} :
    x ∈ sys.weaklySparseUnobsSet s ↔ ∃ u ∈ sparseInputSeqs m s, sys.infResponse x u = 0 := Iff.rfl
/-- The zero state belongs to `weaklySparseUnobsSet s` for every `s`. -/
theorem zero_mem_weaklySparseUnobsSet (sys : LinearSystem n m p) (s : ℕ) :
    (0 : Fin n → ℝ) ∈ sys.weaklySparseUnobsSet s :=
  ⟨0, fun _ ↦ zero_mem_sparseVectors m s, sys.infResponse_zero_zero⟩
/-- `weaklySparseUnobsSet s` is closed under scalar multiplication. -/
theorem smul_mem_weaklySparseUnobsSet (sys : LinearSystem n m p) {s : ℕ} (c : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ sys.weaklySparseUnobsSet s) : c • x ∈ sys.weaklySparseUnobsSet s := by
  obtain ⟨u, hu, hresp⟩ := hx
  exact ⟨c • u, fun k ↦ smul_mem_sparseVectors c (hu k),
    by rw [sys.infResponse_smul, hresp, smul_zero]⟩
/-- `weaklySparseUnobsSet s` is closed under negation. -/
theorem neg_mem_weaklySparseUnobsSet (sys : LinearSystem n m p) {s : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ sys.weaklySparseUnobsSet s) : -x ∈ sys.weaklySparseUnobsSet s := by
  simpa using sys.smul_mem_weaklySparseUnobsSet (-1 : ℝ) hx
/-- Monotonicity of `weaklySparseUnobsSet` in the sparsity level `s`. -/
theorem weaklySparseUnobsSet_mono (sys : LinearSystem n m p) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sys.weaklySparseUnobsSet s₁ ⊆ sys.weaklySparseUnobsSet s₂ :=
  fun _ ⟨u, hu, hresp⟩ ↦ ⟨u, sparseInputSeqs_mono hs hu, hresp⟩
/-- When `m ≤ s`, `weaklySparseUnobsSet s` coincides with `weaklyUnobsSubspace`. -/
theorem weaklySparseUnobsSet_of_le_eq (sys : LinearSystem n m p) {s : ℕ} (hms : m ≤ s) :
    sys.weaklySparseUnobsSet s = (sys.weaklyUnobsSubspace : Set (Fin n → ℝ)) := by
  ext x; simp [sparseInputSeqs_of_le hms]

/-- Backward one-step set map `f_s(A) = A ∩ [C; A]⁻¹ (0 × A + [D; B] ⟨Δ_s⟩)` for `V(s)`. -/
noncomputable def weaklySparseStep (sys : LinearSystem n m p) (s : ℕ) (A : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  A ∩ (fun x ↦ (sys.C *ᵥ x, sys.A *ᵥ x)) ⁻¹'
    (({0} ×ˢ A) + (fun u ↦ (sys.D *ᵥ u, sys.B *ᵥ u)) '' sparseVectors m s)
/-- Unfolding equation for `weaklySparseStep`. -/
theorem weaklySparseStep_def (sys : LinearSystem n m p) (s : ℕ) (A : Set (Fin n → ℝ)) :
    sys.weaklySparseStep s A =
      A ∩ (fun x ↦ (sys.C *ᵥ x, sys.A *ᵥ x)) ⁻¹'
        (({0} ×ˢ A) + (fun u ↦ (sys.D *ᵥ u, sys.B *ᵥ u)) '' sparseVectors m s) := rfl
private theorem mem_preimage_weaklySparseStep_iff (sys : LinearSystem n m p) {s : ℕ}
    {A : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ (fun y ↦ (sys.C *ᵥ y, sys.A *ᵥ y)) ⁻¹'
        (({0} ×ˢ A) + (fun u ↦ (sys.D *ᵥ u, sys.B *ᵥ u)) '' sparseVectors m s) ↔
      ∃ u ∈ sparseVectors m s, sys.C *ᵥ x + sys.D *ᵥ u = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u ∈ A := by
  rw [Set.mem_preimage, Set.mem_add]; constructor
  · rintro ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, ⟨z₁, z₂⟩, ⟨v, hv, hzv⟩, hsum⟩
    rw [Set.mem_singleton_iff] at hy₁; subst hy₁
    injection hzv with hz₁ hz₂; subst hz₁ hz₂; injection hsum with hC hA
    refine ⟨-v, neg_mem_sparseVectors hv,
      by rw [Matrix.mulVec_neg, ← hC, zero_add, add_neg_cancel], ?_⟩
    have hy₂' : sys.A *ᵥ x + sys.B *ᵥ (-v) = y₂ := by
      rw [Matrix.mulVec_neg, ← hA, add_neg_cancel_right]
    exact hy₂' ▸ hy₂
  · rintro ⟨u, hu, hCD, hAB⟩
    refine ⟨(0, sys.A *ᵥ x + sys.B *ᵥ u), ⟨Set.mem_singleton 0, hAB⟩,
      (sys.D *ᵥ (-u), sys.B *ᵥ (-u)), ⟨-u, neg_mem_sparseVectors hu, rfl⟩, ?_⟩
    ext i
    · have hi := congrFun hCD i
      simp only [Prod.fst_add, Pi.add_apply, Pi.zero_apply, zero_add, Matrix.mulVec_neg,
        Pi.neg_apply] at hi ⊢; linarith
    · simp [Matrix.mulVec_neg]

/-- Pointwise characterization of `weaklySparseStep`. -/
@[simp, grind =] theorem mem_weaklySparseStep_iff (sys : LinearSystem n m p) {s : ℕ}
    {A : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ sys.weaklySparseStep s A ↔
      x ∈ A ∧ ∃ u ∈ sparseVectors m s,
        sys.C *ᵥ x + sys.D *ᵥ u = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u ∈ A :=
  and_congr_right fun _ ↦ sys.mem_preimage_weaklySparseStep_iff
/-- `weaklySparseStep` is decreasing on every subset `A ⊆ ℝ^n`. -/
theorem weaklySparseStep_subset (sys : LinearSystem n m p) (s : ℕ) (A : Set (Fin n → ℝ)) :
    sys.weaklySparseStep s A ⊆ A := fun _ hx ↦ (sys.mem_weaklySparseStep_iff.mp hx).1
/-- `weaklySparseStep` is monotone under set inclusion. -/
theorem weaklySparseStep_mono (sys : LinearSystem n m p) (s : ℕ) {A B : Set (Fin n → ℝ)}
    (hAB : A ⊆ B) : sys.weaklySparseStep s A ⊆ sys.weaklySparseStep s B := by
  intro x hx; rw [mem_weaklySparseStep_iff] at hx ⊢
  obtain ⟨hxA, u, hu, hCD, hABx⟩ := hx; exact ⟨hAB hxA, u, hu, hCD, hAB hABx⟩
/-- Any fixed point of `weaklySparseStep s` is fixed by all iterates `(weaklySparseStep s)^[k]`. -/
theorem iterate_weaklySparseStep_of_eq (sys : LinearSystem n m p) {s : ℕ} {A : Set (Fin n → ℝ)}
    (hA : sys.weaklySparseStep s A = A) (k : ℕ) : (sys.weaklySparseStep s)^[k] A = A := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hA]
/-- Every fixed point of `weaklySparseStep s` is contained in `weaklySparseUnobsSet s`. -/
theorem subset_weaklySparseUnobsSet_of_weaklySparseStep_eq (sys : LinearSystem n m p) {s : ℕ}
    {A : Set (Fin n → ℝ)} (hA : sys.weaklySparseStep s A = A) :
    A ⊆ sys.weaklySparseUnobsSet s := by
  have hstep : ∀ y : A, ∃ u ∈ sparseVectors m s,
      sys.C *ᵥ y.1 + sys.D *ᵥ u = 0 ∧ sys.A *ᵥ y.1 + sys.B *ᵥ u ∈ A := fun y ↦
    (sys.mem_weaklySparseStep_iff.mp (by rw [hA]; exact y.2)).2
  choose nextU hnextU_sp hnextU_out hnextU_mem using hstep
  intro x₀ hx₀
  let xSeq : ℕ → A := fun k ↦
    Nat.rec ⟨x₀, hx₀⟩ (fun _ y ↦ ⟨sys.A *ᵥ y.1 + sys.B *ᵥ nextU y, hnextU_mem y⟩) k
  let u : ℕ → Fin m → ℝ := fun k ↦ nextU (xSeq k)
  have htraj : ∀ k, sys.stateTraj x₀ u k = (xSeq k).1 := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp [u, xSeq, ih]
  refine ⟨u, fun k ↦ hnextU_sp (xSeq k), ?_⟩
  ext k j; simpa [htraj k, u] using congrFun (hnextU_out (xSeq k)) j

private noncomputable def stepStateMap (sys : LinearSystem n m p) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (p + n) → ℝ) :=
  (finAppendLinearEquiv p n).toLinearMap.comp (LinearMap.prod sys.C.mulVecLin sys.A.mulVecLin)
private noncomputable def stepInputMap (sys : LinearSystem n m p) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (p + n) → ℝ) :=
  (finAppendLinearEquiv p n).toLinearMap.comp (LinearMap.prod sys.D.mulVecLin sys.B.mulVecLin)
private theorem preimage_stepStateMap_eq (sys : LinearSystem n m p) (s : ℕ) (A : Set (Fin n → ℝ)) :
    stepStateMap sys ⁻¹'
      (arrangementProd ({0} : Set (Fin p → ℝ)) A + stepInputMap sys '' sparseVectors m s) =
      (fun x ↦ (sys.C *ᵥ x, sys.A *ᵥ x)) ⁻¹'
        (({0} ×ˢ A) + (fun u ↦ (sys.D *ᵥ u, sys.B *ᵥ u)) '' sparseVectors m s) := by
  have himg : stepInputMap sys '' sparseVectors m s =
      finAppendLinearEquiv p n '' ((fun u ↦ (sys.D *ᵥ u, sys.B *ᵥ u)) '' sparseVectors m s) := by
    rw [← Set.image_comp]; rfl
  rw [arrangementProd_def, himg, ← Set.image_add (finAppendLinearEquiv p n)]
  ext x; exact (finAppendLinearEquiv p n).injective.mem_set_image

/-- `weaklySparseStep s` preserves finite subspace arrangements in `ℝ^n`. -/
theorem isFiniteSubspaceArrangement_weaklySparseStep (sys : LinearSystem n m p) (s : ℕ)
    {A : Set (Fin n → ℝ)} (hA : IsFiniteSubspaceArrangement A) :
    IsFiniteSubspaceArrangement (sys.weaklySparseStep s A) := by
  rw [weaklySparseStep_def, ← sys.preimage_stepStateMap_eq s A]
  exact hA.inter (((isFiniteSubspaceArrangement_singleton_zero.prod hA).add
    ((isFiniteSubspaceArrangement_sparseVectors m s).image (stepInputMap sys))).preimage
      (stepStateMap sys))
/-- When the preimage step lands inside `A`, `arrangementSize (sys.weaklySparseStep s A)` is at
most `arrangementSize A * arrangementSize (sparseVectors m s)`. -/
theorem arrangementSize_weaklySparseStep_le_of_subset (sys : LinearSystem n m p) (s : ℕ)
    {A : Set (Fin n → ℝ)} (hA : IsFiniteSubspaceArrangement A)
    (hsub : {x | ∃ u ∈ sparseVectors m s, sys.C *ᵥ x + sys.D *ᵥ u = 0 ∧
      sys.A *ᵥ x + sys.B *ᵥ u ∈ A} ⊆ A) :
    arrangementSize (sys.weaklySparseStep s A) ≤
      arrangementSize A * arrangementSize (sparseVectors m s) := by
  have heq : sys.weaklySparseStep s A =
      stepStateMap sys ⁻¹'
        (arrangementProd ({0} : Set (Fin p → ℝ)) A + stepInputMap sys '' sparseVectors m s) := by
    rw [weaklySparseStep_def, sys.preimage_stepStateMap_eq s A]
    exact Set.inter_eq_right.mpr fun x hx ↦ hsub (sys.mem_preimage_weaklySparseStep_iff.mp hx)
  rw [heq]
  have h0A := (isFiniteSubspaceArrangement_singleton_zero (n := p)).prod hA
  have hIm := (isFiniteSubspaceArrangement_sparseVectors m s).image (stepInputMap sys)
  refine (arrangementSize_preimage_le (h0A.add hIm) (stepStateMap sys)).trans
    ((arrangementSize_add_le h0A hIm).trans ?_)
  rw [arrangementSize_prod_eq isFiniteSubspaceArrangement_singleton_zero hA,
    arrangementSize_singleton_zero, one_mul]
  exact Nat.mul_le_mul_left _ (arrangementSize_image_le
    (isFiniteSubspaceArrangement_sparseVectors m s) (stepInputMap sys))

/-- Finite-horizon `s`-sparse unobservable approximation `V_k(s) = O_k⁻¹(Γ_k ⟨Δ_s⟩^k)`. -/
noncomputable def weaklySparseApprox (sys : LinearSystem n m p) (s k : ℕ) : Set (Fin n → ℝ) :=
  (fun x ↦ sys.obsMatrix k *ᵥ x) ⁻¹'
    ((fun w ↦ sys.respMatrix k *ᵥ w) ''
      {w : Fin k × Fin m → ℝ | ∀ i : Fin k, (fun j : Fin m ↦ w (i, j)) ∈ sparseVectors m s})
/-- Unfolding equation for `weaklySparseApprox`. -/
theorem weaklySparseApprox_def (sys : LinearSystem n m p) (s k : ℕ) :
    sys.weaklySparseApprox s k =
      (fun x ↦ sys.obsMatrix k *ᵥ x) ⁻¹'
        ((fun w ↦ sys.respMatrix k *ᵥ w) ''
          {w : Fin k × Fin m → ℝ |
            ∀ i : Fin k, (fun j : Fin m ↦ w (i, j)) ∈ sparseVectors m s}) := rfl
/-- Membership characterization for `weaklySparseApprox`. -/
theorem mem_weaklySparseApprox_iff (sys : LinearSystem n m p) {s k : ℕ} {x : Fin n → ℝ} :
    x ∈ sys.weaklySparseApprox s k ↔
      ∃ w : Fin k × Fin m → ℝ,
        (∀ i : Fin k, (fun j : Fin m ↦ w (i, j)) ∈ sparseVectors m s) ∧
          sys.respMatrix k *ᵥ w = sys.obsMatrix k *ᵥ x := Iff.rfl
private theorem mem_weaklySparseApprox_iff_add_eq_zero (sys : LinearSystem n m p) {s k : ℕ}
    {x : Fin n → ℝ} :
    x ∈ sys.weaklySparseApprox s k ↔
      ∃ w : Fin k × Fin m → ℝ,
        (∀ i : Fin k, (fun j : Fin m ↦ w (i, j)) ∈ sparseVectors m s) ∧
          sys.obsMatrix k *ᵥ x + sys.respMatrix k *ᵥ w = 0 := by
  rw [mem_weaklySparseApprox_iff]; constructor
  · rintro ⟨w, hw, heq⟩
    exact ⟨-w, fun i ↦ neg_mem_sparseVectors (hw i), by rw [Matrix.mulVec_neg, heq, add_neg_cancel]⟩
  · rintro ⟨w, hw, hsum⟩
    refine ⟨-w, fun i ↦ neg_mem_sparseVectors (hw i), ?_⟩
    ext q; have hq := congrFun hsum q
    simp only [Matrix.mulVec_neg, Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hq ⊢; linarith

/-- At horizon `0`, `weaklySparseApprox s 0` is the entire state space `ℝ^n`. -/
theorem weaklySparseApprox_zero (sys : LinearSystem n m p) (s : ℕ) :
    sys.weaklySparseApprox s 0 = Set.univ := by
  ext x; simp only [mem_weaklySparseApprox_iff, Set.mem_univ, iff_true]
  exact ⟨0, fun i ↦ i.elim0, by ext ⟨i, _⟩; exact i.elim0⟩
/-- The zero state belongs to `weaklySparseApprox s k` for all `s` and `k`. -/
theorem zero_mem_weaklySparseApprox (sys : LinearSystem n m p) (s k : ℕ) :
    (0 : Fin n → ℝ) ∈ sys.weaklySparseApprox s k := by
  rw [mem_weaklySparseApprox_iff]; exact ⟨0, fun _ ↦ zero_mem_sparseVectors m s, by simp⟩
/-- `weaklySparseApprox s` is antitone in the horizon `k`. -/
theorem antitone_weaklySparseApprox (sys : LinearSystem n m p) (s : ℕ) :
    Antitone (sys.weaklySparseApprox s) := by
  refine antitone_nat_of_succ_le fun k x hx ↦ ?_
  obtain ⟨w, hw, heq⟩ := sys.mem_weaklySparseApprox_iff.mp hx
  refine sys.mem_weaklySparseApprox_iff.mpr
    ⟨fun q ↦ w (q.1.castSucc, q.2), fun i ↦ hw i.castSucc, ?_⟩
  ext ⟨q, j⟩
  have hobs : (sys.obsMatrix (k + 1) *ᵥ x) (q.castSucc, j) = (sys.obsMatrix k *ᵥ x) (q, j) := by
    simp
  rw [← hobs, ← congrFun heq (q.castSucc, j)]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [eq_comm, Fin.sum_univ_castSucc]
  have hlast : ∑ l : Fin m,
      sys.respMatrix (k + 1) (q.castSucc, j) (Fin.last k, l) * w (Fin.last k, l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [(q.isLt).ne', not_lt_of_ge (q.isLt).le]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hrq : (r : ℕ) = (q : ℕ)
  · simp [hrq]
  · by_cases hlt : (r : ℕ) < (q : ℕ) <;> simp [hrq, hlt]
/-- `weaklySparseUnobsSet s` is contained in `weaklySparseApprox s k` for every horizon `k`. -/
theorem weaklySparseUnobsSet_subset_weaklySparseApprox (sys : LinearSystem n m p) (s k : ℕ) :
    sys.weaklySparseUnobsSet s ⊆ sys.weaklySparseApprox s k := by
  rintro x ⟨u, hu, hresp⟩
  exact sys.mem_weaklySparseApprox_iff_add_eq_zero.mpr ⟨flattenTuple (seqSlice u 0 k),
    fun i ↦ by simpa using hu i,
    by simpa [hresp] using (sys.flattenTuple_seqSlice_infResponse x u 0 k).symm⟩
/-- Explicit decomposition of `weaklySparseApprox s k` as a finite union of subspaces. -/
theorem weaklySparseApprox_eq_iUnion (sys : LinearSystem n m p) (s k : ℕ) :
    sys.weaklySparseApprox s k =
      ⋃ S : Fin k → {T : Finset (Fin m) // T ∈ sparseSupports m s},
        (Submodule.comap (sys.obsMatrix k).mulVecLin
          (LinearMap.range (sys.respSubmatrix (fun i ↦ (S i).1)).mulVecLin) :
            Set (Fin n → ℝ)) := by
  ext x
  simp only [mem_weaklySparseApprox_iff, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_comap,
    LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hsp : ∀ i : Fin k, ∃ T ∈ sparseSupports m s,
        unflattenTuple w i ∈ coordSubspace T := fun i ↦ mem_sparseVectors_iff.mp (hw i)
    choose T hT hwT using hsp
    obtain ⟨v, hv⟩ := (forall_mem_coordSubspace_iff_exists_tupleExtend (S := T)).mp hwT
    rw [flattenTuple_unflattenTuple] at hv
    exact ⟨fun i ↦ ⟨T i, hT i⟩, v, by rw [sys.respSubmatrix_mulVec_eq T v, ← hv, heq]⟩
  · rintro ⟨S, v, hv⟩
    refine ⟨tupleExtend (fun i ↦ (S i).1) v, ?_,
      by rw [← sys.respSubmatrix_mulVec_eq (fun i ↦ (S i).1) v, hv]⟩
    have hcoord : ∀ i : Fin k,
        unflattenTuple (tupleExtend (fun r ↦ (S r).1) v) i ∈ coordSubspace (S i).1 :=
      (forall_mem_coordSubspace_iff_exists_tupleExtend (S := fun r ↦ (S r).1)).mpr
        ⟨v, flattenTuple_unflattenTuple _⟩
    exact fun i ↦ mem_sparseVectors_iff.mpr ⟨(S i).1, (S i).2, hcoord i⟩
/-- For every `s` and `k`, `weaklySparseApprox s k` is a finite subspace arrangement in `ℝ^n`. -/
theorem isFiniteSubspaceArrangement_weaklySparseApprox (sys : LinearSystem n m p) (s k : ℕ) :
    IsFiniteSubspaceArrangement (sys.weaklySparseApprox s k) := by
  rw [sys.weaklySparseApprox_eq_iUnion s k]; exact isFiniteSubspaceArrangement_iUnion _

private theorem respMatrix_succ_head_blocks (sys : LinearSystem n m p) (k : ℕ)
    (u₀ : Fin m → ℝ) (w_tail : Fin k × Fin m → ℝ) :
    let w := Sum.elim u₀ w_tail ∘ (oneBlockSplitEquiv k m).symm
    (∀ j : Fin p, (sys.respMatrix (k + 1) *ᵥ w) (0, j) = (sys.D *ᵥ u₀) j) ∧
    (∀ q : Fin k, ∀ j : Fin p,
      (sys.respMatrix (k + 1) *ᵥ w) (q.succ, j) =
        ((sys.obsMatrix k * sys.B) *ᵥ u₀) (q, j) + (sys.respMatrix k *ᵥ w_tail) (q, j)) := by
  intro w
  have hresp := congrArg (fun M ↦ M *ᵥ Sum.elim u₀ w_tail) (sys.respMatrix_succ_blocks k)
  refine ⟨fun j ↦ ?_, fun q j ↦ ?_⟩
  · simpa [w, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec] using
      congrFun hresp (Sum.inl j)
  · simpa only [w, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_apply,
      oneBlockSplitEquiv_inr, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply]
      using congrFun hresp (Sum.inr (q, j))
private theorem mem_weaklySparseApprox_succ_iff (sys : LinearSystem n m p) {s k : ℕ}
    {x : Fin n → ℝ} :
    x ∈ sys.weaklySparseApprox s (k + 1) ↔
      ∃ u₀ ∈ sparseVectors m s,
        sys.C *ᵥ x + sys.D *ᵥ u₀ = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u₀ ∈ sys.weaklySparseApprox s k := by
  have hobs_succ : ∀ (q : Fin k) (j : Fin p),
      (sys.obsMatrix (k + 1) *ᵥ x) (q.succ, j) = (sys.obsMatrix k *ᵥ (sys.A *ᵥ x)) (q, j) :=
    fun q j ↦ by simp [pow_succ, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [mem_weaklySparseApprox_iff_add_eq_zero]; constructor
  · rintro ⟨w, hw, hsum⟩
    let u₀ : Fin m → ℝ := fun j ↦ w (0, j)
    let w_tail : Fin k × Fin m → ℝ := fun q ↦ w (q.1.succ, q.2)
    have hw_eq : w = Sum.elim u₀ w_tail ∘ (oneBlockSplitEquiv k m).symm :=
      (Equiv.eq_comp_symm (oneBlockSplitEquiv k m) _ _).mpr (by ext (l | ⟨r, l⟩) <;> rfl)
    obtain ⟨hr0, hrs⟩ := sys.respMatrix_succ_head_blocks k u₀ w_tail
    refine ⟨u₀, hw 0, ?_,
      sys.mem_weaklySparseApprox_iff_add_eq_zero.mpr ⟨w_tail, fun i ↦ hw i.succ, ?_⟩⟩
    · ext j; have h0 := congrFun hsum (0, j); rw [hw_eq] at h0; simpa [hr0 j] using h0
    · ext ⟨q, j⟩
      have hq : (sys.obsMatrix (k + 1) *ᵥ x) (q.succ, j) +
          (sys.respMatrix (k + 1) *ᵥ w) (q.succ, j) = 0 := by simpa using congrFun hsum (q.succ, j)
      rw [hw_eq, hobs_succ q j, hrs q j, ← Matrix.mulVec_mulVec] at hq
      simp only [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at hq ⊢; linarith
  · rintro ⟨u₀, hu₀, hCD, hAB⟩
    obtain ⟨w_tail, hw_tail, htail⟩ := sys.mem_weaklySparseApprox_iff_add_eq_zero.mp hAB
    let w : Fin (k + 1) × Fin m → ℝ := Sum.elim u₀ w_tail ∘ (oneBlockSplitEquiv k m).symm
    obtain ⟨hr0, hrs⟩ := sys.respMatrix_succ_head_blocks k u₀ w_tail
    refine ⟨w, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ ?_ i
      · have hs0 : ∀ j, (oneBlockSplitEquiv k m).symm (0, j) = Sum.inl j :=
          fun j ↦ (oneBlockSplitEquiv k m).symm_apply_eq.mpr rfl
        simpa [w, hs0] using hu₀
      · intro r
        have hsr : ∀ j, (oneBlockSplitEquiv k m).symm (r.succ, j) = Sum.inr (r, j) :=
          fun j ↦ (oneBlockSplitEquiv k m).symm_apply_eq.mpr rfl
        simpa [w, hsr] using hw_tail r
    · ext ⟨i, j⟩
      refine Fin.cases (motive := fun i : Fin (k + 1) ↦
        (sys.obsMatrix (k + 1) *ᵥ x + sys.respMatrix (k + 1) *ᵥ w) (i, j) = 0) ?_ ?_ i
      · simpa [w, hr0 j] using congrFun hCD j
      · intro q; have hq := congrFun htail (q, j)
        simp only [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at hq ⊢
        rw [hobs_succ q j, hrs q j, ← Matrix.mulVec_mulVec]; linarith
/-- One-step recursion `f_s(V_k(s)) = V_{k + 1}(s)` for `weaklySparseApprox`. -/
theorem weaklySparseStep_weaklySparseApprox (sys : LinearSystem n m p) (s k : ℕ) :
    sys.weaklySparseStep s (sys.weaklySparseApprox s k) = sys.weaklySparseApprox s (k + 1) := by
  ext x; rw [mem_weaklySparseStep_iff, ← sys.mem_weaklySparseApprox_succ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨sys.antitone_weaklySparseApprox s (Nat.le_succ k) h, h⟩⟩
/-- Iterating `weaklySparseStep s` `k` times from `ℝ^n` recovers `weaklySparseApprox s k`. -/
theorem iterate_weaklySparseStep_univ (sys : LinearSystem n m p) (s k : ℕ) :
    (sys.weaklySparseStep s)^[k] Set.univ = sys.weaklySparseApprox s k := by
  induction k with
  | zero => simp [sys.weaklySparseApprox_zero s]
  | succ k ih => rw [Function.iterate_succ_apply', ih, sys.weaklySparseStep_weaklySparseApprox s k]
/-- One-step arrangement size bound `c(V_{k + 1}(s)) ≤ c(V_k(s)) * Nat.choose m (min s m)`. -/
theorem arrangementSize_weaklySparseApprox_succ_le (sys : LinearSystem n m p) (s k : ℕ) :
    arrangementSize (sys.weaklySparseApprox s (k + 1)) ≤
      arrangementSize (sys.weaklySparseApprox s k) * Nat.choose m (min s m) := by
  rw [← sys.weaklySparseStep_weaklySparseApprox s k]
  refine (sys.arrangementSize_weaklySparseStep_le_of_subset s
    (sys.isFiniteSubspaceArrangement_weaklySparseApprox s k) fun x hx ↦ ?_).trans
    (Nat.mul_le_mul_left _ (arrangementSize_sparseVectors_le m s))
  exact sys.antitone_weaklySparseApprox s (Nat.le_succ k)
    (sys.mem_weaklySparseApprox_succ_iff.mpr hx)
/-- Horizon-`k` arrangement size bound `c(V_k(s)) ≤ (Nat.choose m (min s m)) ^ k`. -/
theorem arrangementSize_weaklySparseApprox_le (sys : LinearSystem n m p) (s k : ℕ) :
    arrangementSize (sys.weaklySparseApprox s k) ≤ (Nat.choose m (min s m)) ^ k := by
  induction k with
  | zero => simp [sys.weaklySparseApprox_zero s]
  | succ k ih =>
    exact (sys.arrangementSize_weaklySparseApprox_succ_le s k).trans
      (pow_succ (Nat.choose m (min s m)) k ▸ Nat.mul_le_mul_right _ ih)
/-- Whenever `V_N(s) = V_{N + 1}(s)`, `V_N(s)` equals `weaklySparseUnobsSet s`. -/
theorem weaklySparseApprox_eq_weaklySparseUnobsSet_of_eq_succ (sys : LinearSystem n m p) {s N : ℕ}
    (hN : sys.weaklySparseApprox s N = sys.weaklySparseApprox s (N + 1)) :
    sys.weaklySparseApprox s N = sys.weaklySparseUnobsSet s :=
  Set.Subset.antisymm
    (sys.subset_weaklySparseUnobsSet_of_weaklySparseStep_eq
      ((sys.weaklySparseStep_weaklySparseApprox s N).trans hN.symm))
    (sys.weaklySparseUnobsSet_subset_weaklySparseApprox s N)
/-- Finite stabilization: there exists `N` with `V_N(s) = V_{N + 1}(s) = V(s)`. -/
theorem exists_weaklySparseApprox_stabilize (sys : LinearSystem n m p) (s : ℕ) :
    ∃ N : ℕ, sys.weaklySparseApprox s N = sys.weaklySparseApprox s (N + 1) ∧
      sys.weaklySparseApprox s (N + 1) = sys.weaklySparseUnobsSet s := by
  obtain ⟨N, hN⟩ := exists_eq_succ_of_antitone_arrangement (sys.weaklySparseApprox s)
    (sys.isFiniteSubspaceArrangement_weaklySparseApprox s)
    (fun k ↦ ⟨0, sys.zero_mem_weaklySparseApprox s k⟩) (sys.antitone_weaklySparseApprox s)
  exact ⟨N, hN, hN.symm.trans (sys.weaklySparseApprox_eq_weaklySparseUnobsSet_of_eq_succ hN)⟩
/-- For every sparsity level `s`, `weaklySparseUnobsSet s` is a finite subspace arrangement. -/
theorem isFiniteSubspaceArrangement_weaklySparseUnobsSet (sys : LinearSystem n m p) (s : ℕ) :
    IsFiniteSubspaceArrangement (sys.weaklySparseUnobsSet s) := by
  obtain ⟨N, _, hV⟩ := sys.exists_weaklySparseApprox_stabilize s
  exact hV ▸ sys.isFiniteSubspaceArrangement_weaklySparseApprox s (N + 1)

/-- Weak `s`-sparse observability index `ν_s`, the smallest `N` with `V_N(s) = V_{N+1}(s)`. -/
noncomputable def weakSparseObsIndex (sys : LinearSystem n m p) (s : ℕ) : ℕ := by
  classical exact Nat.find (sys.exists_weaklySparseApprox_stabilize s)
/-- Defining specification of `weakSparseObsIndex`. -/
theorem weakSparseObsIndex_spec (sys : LinearSystem n m p) (s : ℕ) :
    sys.weaklySparseApprox s (sys.weakSparseObsIndex s) =
        sys.weaklySparseApprox s (sys.weakSparseObsIndex s + 1) ∧
      sys.weaklySparseApprox s (sys.weakSparseObsIndex s + 1) = sys.weaklySparseUnobsSet s := by
  classical exact Nat.find_spec (sys.exists_weaklySparseApprox_stabilize s)
/-- At `N = weakSparseObsIndex s`, `weaklySparseApprox s N` equals `weaklySparseUnobsSet s`. -/
theorem weaklySparseApprox_weakSparseObsIndex (sys : LinearSystem n m p) (s : ℕ) :
    sys.weaklySparseApprox s (sys.weakSparseObsIndex s) = sys.weaklySparseUnobsSet s :=
  (sys.weakSparseObsIndex_spec s).1.trans (sys.weakSparseObsIndex_spec s).2
/-- For every `N ≥ weakSparseObsIndex s`, `weaklySparseApprox s N = weaklySparseUnobsSet s`. -/
theorem weaklySparseApprox_eq_of_ge (sys : LinearSystem n m p) {s N : ℕ}
    (hN : sys.weakSparseObsIndex s ≤ N) :
    sys.weaklySparseApprox s N = sys.weaklySparseUnobsSet s :=
  Set.Subset.antisymm
    ((sys.antitone_weaklySparseApprox s hN).trans_eq (sys.weaklySparseApprox_weakSparseObsIndex s))
    (sys.weaklySparseUnobsSet_subset_weaklySparseApprox s N)
/-- Minimality of `weakSparseObsIndex`: `V_N(s) = V_{N+1}(s)` implies `weakSparseObsIndex s ≤ N`. -/
theorem weakSparseObsIndex_le (sys : LinearSystem n m p) {s N : ℕ}
    (hN : sys.weaklySparseApprox s N = sys.weaklySparseApprox s (N + 1)) :
    sys.weakSparseObsIndex s ≤ N := by
  classical
  have heq := sys.weaklySparseApprox_eq_weaklySparseUnobsSet_of_eq_succ hN
  exact Nat.find_min' (sys.exists_weaklySparseApprox_stabilize s) ⟨hN, hN.symm.trans heq⟩
/-- When `s ≤ m`, `arrangementSize (V(s)) ≤ (Nat.choose m s) ^ (weakSparseObsIndex s)`. -/
theorem arrangementSize_weaklySparseUnobsSet_le (sys : LinearSystem n m p) {s : ℕ} (hs : s ≤ m) :
    arrangementSize (sys.weaklySparseUnobsSet s) ≤
      (Nat.choose m s) ^ (sys.weakSparseObsIndex s) := by
  rw [← sys.weaklySparseApprox_weakSparseObsIndex s]
  simpa [Nat.min_eq_left hs] using
    sys.arrangementSize_weaklySparseApprox_le s (sys.weakSparseObsIndex s)
/-! ### Strongly `s`-sparse reachable set, forward recursion, and conditional stabilization -/
/-- Strongly `s`-sparse reachable set `T(s)` of states reached from `0` with zero output. -/
def stronglySparseReachSet (sys : LinearSystem n m p) (s : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ u ∈ sparseInputSeqs m s, ∃ N : ℕ,
    sys.respMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = 0 ∧
      sys.ctrbMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = x}
/-- Unfolding equation for `stronglySparseReachSet`. -/
theorem stronglySparseReachSet_def (sys : LinearSystem n m p) (s : ℕ) :
    sys.stronglySparseReachSet s =
      {x | ∃ u ∈ sparseInputSeqs m s, ∃ N : ℕ,
        sys.respMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = 0 ∧
          sys.ctrbMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = x} := rfl
/-- Membership characterization for `stronglySparseReachSet`. -/
@[simp, grind =] theorem mem_stronglySparseReachSet_iff (sys : LinearSystem n m p) {s : ℕ}
    {x : Fin n → ℝ} :
    x ∈ sys.stronglySparseReachSet s ↔
      ∃ u ∈ sparseInputSeqs m s, ∃ N : ℕ,
        sys.respMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = 0 ∧
          sys.ctrbMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = x := Iff.rfl
/-- The zero state belongs to `stronglySparseReachSet s` for every `s`. -/
theorem zero_mem_stronglySparseReachSet (sys : LinearSystem n m p) (s : ℕ) :
    (0 : Fin n → ℝ) ∈ sys.stronglySparseReachSet s :=
  ⟨0, fun _ ↦ zero_mem_sparseVectors m s, 0, by ext ⟨i, _⟩; exact i.elim0,
    by ext i; simp [Matrix.mulVec, dotProduct]⟩
/-- `stronglySparseReachSet s` is closed under scalar multiplication. -/
theorem smul_mem_stronglySparseReachSet (sys : LinearSystem n m p) {s : ℕ} (c : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ sys.stronglySparseReachSet s) : c • x ∈ sys.stronglySparseReachSet s := by
  obtain ⟨u, hu, N, hresp, hctrb⟩ := hx
  exact ⟨c • u, fun k ↦ smul_mem_sparseVectors c (hu k), N,
    by rw [seqSlice_smul, flattenTuple_smul, Matrix.mulVec_smul, hresp, smul_zero],
    by rw [seqSlice_smul, flattenTuple_smul, Matrix.mulVec_smul, hctrb]⟩
/-- Monotonicity of `stronglySparseReachSet` in the sparsity level `s`. -/
theorem stronglySparseReachSet_mono (sys : LinearSystem n m p) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sys.stronglySparseReachSet s₁ ⊆ sys.stronglySparseReachSet s₂ :=
  fun _ ⟨u, hu, N, hresp, hctrb⟩ ↦ ⟨u, sparseInputSeqs_mono hs hu, N, hresp, hctrb⟩
/-- When `m ≤ s`, `stronglySparseReachSet s` coincides with `stronglyReachSubspace`. -/
theorem stronglySparseReachSet_of_le_eq (sys : LinearSystem n m p) {s : ℕ} (hms : m ≤ s) :
    sys.stronglySparseReachSet s = (sys.stronglyReachSubspace : Set (Fin n → ℝ)) := by
  ext x; simp [sparseInputSeqs_of_le hms]
/-- Finite-horizon `s`-sparse strongly reachable approximation `T_k(s) = C_k(ker Γ_k ∩ ⟨Δ_s⟩^k)`. -/
noncomputable def stronglySparseApprox (sys : LinearSystem n m p) (s k : ℕ) : Set (Fin n → ℝ) :=
  (fun w ↦ sys.ctrbMatrix k *ᵥ w) ''
    ({w : Fin k × Fin m → ℝ | sys.respMatrix k *ᵥ w = 0} ∩
      {w : Fin k × Fin m → ℝ | ∀ i : Fin k, (fun j : Fin m ↦ w (i, j)) ∈ sparseVectors m s})
/-- Unfolding equation for `stronglySparseApprox`. -/
theorem stronglySparseApprox_def (sys : LinearSystem n m p) (s k : ℕ) :
    sys.stronglySparseApprox s k =
      (fun w ↦ sys.ctrbMatrix k *ᵥ w) ''
        ({w : Fin k × Fin m → ℝ | sys.respMatrix k *ᵥ w = 0} ∩
          {w : Fin k × Fin m → ℝ | ∀ i, (fun j ↦ w (i, j)) ∈ sparseVectors m s}) := rfl
/-- Membership characterization for `stronglySparseApprox`. -/
theorem mem_stronglySparseApprox_iff (sys : LinearSystem n m p) {s k : ℕ} {x : Fin n → ℝ} :
    x ∈ sys.stronglySparseApprox s k ↔
      ∃ w : Fin k × Fin m → ℝ, sys.respMatrix k *ᵥ w = 0 ∧
        (∀ i : Fin k, (fun j : Fin m ↦ w (i, j)) ∈ sparseVectors m s) ∧
          sys.ctrbMatrix k *ᵥ w = x :=
  ⟨fun ⟨w, ⟨hr, hs⟩, hc⟩ ↦ ⟨w, hr, hs, hc⟩, fun ⟨w, hr, hs, hc⟩ ↦ ⟨w, ⟨hr, hs⟩, hc⟩⟩
/-- At horizon `0`, `stronglySparseApprox s 0 = {0}`. -/
theorem stronglySparseApprox_zero (sys : LinearSystem n m p) (s : ℕ) :
    sys.stronglySparseApprox s 0 = {0} := by
  ext x; rw [mem_stronglySparseApprox_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨w, _, _, rfl⟩; ext i; simp [Matrix.mulVec, dotProduct]
  · rintro rfl; exact ⟨0, by simp, fun i ↦ i.elim0, by simp⟩
/-- The zero state belongs to `stronglySparseApprox s k` for all `s` and `k`. -/
theorem zero_mem_stronglySparseApprox (sys : LinearSystem n m p) (s k : ℕ) :
    (0 : Fin n → ℝ) ∈ sys.stronglySparseApprox s k := by
  rw [mem_stronglySparseApprox_iff]; exact ⟨0, by simp, fun _ ↦ zero_mem_sparseVectors m s, by simp⟩
/-- At horizon `1`, `stronglySparseApprox s 1 = B (ker D ∩ ⟨Δ_s⟩)`. -/
theorem stronglySparseApprox_one (sys : LinearSystem n m p) (s : ℕ) :
    sys.stronglySparseApprox s 1 =
      (fun u : Fin m → ℝ ↦ sys.B *ᵥ u) '' ({u | sys.D *ᵥ u = 0} ∩ sparseVectors m s) := by
  ext x; rw [mem_stronglySparseApprox_iff]
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨w, hresp, hsp, rfl⟩
    refine ⟨fun j ↦ w (0, j), ⟨?_, hsp 0⟩,
      by ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]⟩
    ext j; simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using congrFun hresp (0, j)
  · rintro ⟨u, ⟨hDu, hu⟩, rfl⟩
    refine ⟨fun q ↦ u q.2, ?_, fun _ ↦ hu,
      by ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]⟩
    ext ⟨q, j⟩; have hq : q = 0 := Subsingleton.elim q 0; subst hq
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using congrFun hDu j

/-- Explicit decomposition of `stronglySparseApprox s k` as a finite union of subspaces. -/
theorem stronglySparseApprox_eq_iUnion (sys : LinearSystem n m p) (s k : ℕ) :
    sys.stronglySparseApprox s k =
      ⋃ S : Fin k → {T : Finset (Fin m) // T ∈ sparseSupports m s},
        (Submodule.map (sys.ctrbSubmatrix (fun i ↦ (S i).1)).mulVecLin
          (LinearMap.ker (sys.respSubmatrix (fun i ↦ (S i).1)).mulVecLin) :
            Set (Fin n → ℝ)) := by
  ext x
  simp only [mem_stronglySparseApprox_iff, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_map,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, hresp, hw, rfl⟩
    have hsp : ∀ i : Fin k, ∃ T ∈ sparseSupports m s,
        unflattenTuple w i ∈ coordSubspace T := fun i ↦ mem_sparseVectors_iff.mp (hw i)
    choose T hT hwT using hsp
    obtain ⟨v, hv⟩ := (forall_mem_coordSubspace_iff_exists_tupleExtend (S := T)).mp hwT
    rw [flattenTuple_unflattenTuple] at hv
    exact ⟨fun i ↦ ⟨T i, hT i⟩, v,
      by rw [sys.respSubmatrix_mulVec_eq T v, ← hv, hresp],
      by rw [sys.ctrbSubmatrix_mulVec_eq T v, ← hv]⟩
  · rintro ⟨S, v, hv, rfl⟩
    refine ⟨tupleExtend (fun i ↦ (S i).1) v,
      by rw [← sys.respSubmatrix_mulVec_eq (fun i ↦ (S i).1) v, hv], ?_,
      by rw [← sys.ctrbSubmatrix_mulVec_eq (fun i ↦ (S i).1) v]⟩
    have hcoord : ∀ i : Fin k,
        unflattenTuple (tupleExtend (fun r ↦ (S r).1) v) i ∈ coordSubspace (S i).1 :=
      (forall_mem_coordSubspace_iff_exists_tupleExtend (S := fun r ↦ (S r).1)).mpr
        ⟨v, flattenTuple_unflattenTuple _⟩
    exact fun i ↦ mem_sparseVectors_iff.mpr ⟨(S i).1, (S i).2, hcoord i⟩
/-- For every `s` and `k`, `stronglySparseApprox s k` is a finite subspace arrangement in `ℝ^n`. -/
theorem isFiniteSubspaceArrangement_stronglySparseApprox (sys : LinearSystem n m p) (s k : ℕ) :
    IsFiniteSubspaceArrangement (sys.stronglySparseApprox s k) := by
  rw [sys.stronglySparseApprox_eq_iUnion s k]; exact isFiniteSubspaceArrangement_iUnion _
/-- `stronglySparseApprox s` is monotone in the horizon `k`. -/
theorem monotone_stronglySparseApprox (sys : LinearSystem n m p) (s : ℕ) :
    Monotone (sys.stronglySparseApprox s) := by
  intro k₁ k₂ hk x hx; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨w, hresp, hw, rfl⟩ := sys.mem_stronglySparseApprox_iff.mp hx
  let w' : Fin (d + k₁) × Fin m → ℝ :=
    Sum.elim (0 : Fin d × Fin m → ℝ) w ∘ (blockSplitEquiv d k₁ m).symm
  have hr := congrArg (fun M ↦ M *ᵥ Sum.elim (0 : Fin d × Fin m → ℝ) w)
    (sys.respMatrix_add_blocks d k₁)
  have hc := congrArg (fun M ↦ M *ᵥ Sum.elim (0 : Fin d × Fin m → ℝ) w)
    (sys.ctrbMatrix_add_blocks d k₁)
  refine sys.mem_stronglySparseApprox_iff.mpr ⟨w', ?_, ?_, ?_⟩
  · ext q; rcases (blockSplitEquiv d k₁ p).surjective q with ⟨q₁ | q₂, rfl⟩
    · simpa [w', Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec] using
        congrFun hr (Sum.inl q₁)
    · simpa [w', Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, hresp] using
        congrFun hr (Sum.inr q₂)
  · intro i; rcases finSumFinEquiv.surjective i with ⟨r₁ | r₂, rfl⟩
    · simp only [finSumFinEquiv_apply_left]
      have hz : (fun j : Fin m ↦ w' (Fin.castAdd k₁ r₁, j)) = 0 := by
        ext j
        have hs : (blockSplitEquiv d k₁ m).symm (Fin.castAdd k₁ r₁, j) = Sum.inl (r₁, j) :=
          (blockSplitEquiv d k₁ m).symm_apply_eq.mpr rfl
        simp [w', hs]
      rw [hz]; exact zero_mem_sparseVectors m s
    · simp only [finSumFinEquiv_apply_right]
      have hw_eq : (fun j : Fin m ↦ w' (Fin.natAdd d r₂, j)) = fun j ↦ w (r₂, j) := by
        ext j
        have hs : (blockSplitEquiv d k₁ m).symm (Fin.natAdd d r₂, j) = Sum.inr (r₂, j) :=
          (blockSplitEquiv d k₁ m).symm_apply_eq.mpr rfl
        simp [w', hs]
      rw [hw_eq]; exact hw r₂
  · simpa [w', Matrix.submatrix_mulVec_equiv, Matrix.fromCols_mulVec] using hc
/-- The countable union `⋃ k, stronglySparseApprox s k` equals `stronglySparseReachSet s`. -/
theorem iUnion_stronglySparseApprox_eq (sys : LinearSystem n m p) (s : ℕ) :
    (⋃ k : ℕ, sys.stronglySparseApprox s k) = sys.stronglySparseReachSet s := by
  ext x; simp only [Set.mem_iUnion, mem_stronglySparseApprox_iff, mem_stronglySparseReachSet_iff]
  constructor
  · rintro ⟨k, w, hresp, hw, rfl⟩
    let u : ℕ → Fin m → ℝ := fun t ↦ if h : t < k then fun j ↦ w (⟨t, h⟩, j) else 0
    have hslice : flattenTuple (seqSlice u 0 k) = w := by ext ⟨i, j⟩; simp [u, i.isLt]
    refine ⟨u, fun t ↦ ?_, k, by rw [hslice, hresp], by rw [hslice]⟩
    by_cases ht : t < k; · simpa [u, ht] using hw ⟨t, ht⟩
    · simp [u, ht]
  · rintro ⟨u, hu, N, hresp, rfl⟩
    exact ⟨N, flattenTuple (seqSlice u 0 N), hresp, fun i ↦ by simpa using hu i, rfl⟩
/-- Forward one-step set map `[A, B] ((A_set × ⟨Δ_s⟩) ∩ ker [C, D])` for `stronglySparseApprox`. -/
noncomputable def stronglySparseStep (sys : LinearSystem n m p) (s : ℕ) (A : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  (fun xu : (Fin n → ℝ) × (Fin m → ℝ) ↦ sys.A *ᵥ xu.1 + sys.B *ᵥ xu.2) ''
    ((A ×ˢ sparseVectors m s) ∩ {xu | sys.C *ᵥ xu.1 + sys.D *ᵥ xu.2 = 0})
/-- Unfolding equation for `stronglySparseStep`. -/
theorem stronglySparseStep_def (sys : LinearSystem n m p) (s : ℕ) (A : Set (Fin n → ℝ)) :
    sys.stronglySparseStep s A =
      (fun xu : (Fin n → ℝ) × (Fin m → ℝ) ↦ sys.A *ᵥ xu.1 + sys.B *ᵥ xu.2) ''
        ((A ×ˢ sparseVectors m s) ∩ {xu | sys.C *ᵥ xu.1 + sys.D *ᵥ xu.2 = 0}) := rfl
/-- Membership characterization for `stronglySparseStep`. -/
@[simp, grind =] theorem mem_stronglySparseStep_iff (sys : LinearSystem n m p) {s : ℕ}
    {A : Set (Fin n → ℝ)} {y : Fin n → ℝ} :
    y ∈ sys.stronglySparseStep s A ↔
      ∃ x ∈ A, ∃ u ∈ sparseVectors m s,
        sys.C *ᵥ x + sys.D *ᵥ u = 0 ∧ sys.A *ᵥ x + sys.B *ᵥ u = y := by
  rw [stronglySparseStep_def]
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨x, u, ⟨⟨hx, hu⟩, hCD⟩, hAB⟩ ↦ ⟨x, hx, u, hu, hCD, hAB⟩,
    fun ⟨x, hx, u, hu, hCD, hAB⟩ ↦ ⟨x, u, ⟨⟨hx, hu⟩, hCD⟩, hAB⟩⟩
private theorem respMatrix_succ_last_blocks (sys : LinearSystem n m p) (k : ℕ)
    (w_init : Fin k × Fin m → ℝ) (u_k : Fin m → ℝ) :
    let w := Sum.elim w_init u_k ∘ (lastBlockSplitEquiv k m).symm
    (∀ q : Fin k, ∀ j : Fin p,
      (sys.respMatrix (k + 1) *ᵥ w) (q.castSucc, j) = (sys.respMatrix k *ᵥ w_init) (q, j)) ∧
    (∀ j : Fin p,
      (sys.respMatrix (k + 1) *ᵥ w) (Fin.last k, j) =
        (sys.C *ᵥ (sys.ctrbMatrix k *ᵥ w_init) + sys.D *ᵥ u_k) j) := by
  intro w
  have hw_cast : ∀ (r : Fin k) (l : Fin m), w (r.castSucc, l) = w_init (r, l) := fun r l ↦ by
    have hs : (lastBlockSplitEquiv k m).symm (r.castSucc, l) = Sum.inl (r, l) :=
      (lastBlockSplitEquiv k m).symm_apply_eq.mpr rfl
    simp [w, hs]
  have hw_last : ∀ l : Fin m, w (Fin.last k, l) = u_k l := fun l ↦ by
    have hs : (lastBlockSplitEquiv k m).symm (Fin.last k, l) = Sum.inr l :=
      (lastBlockSplitEquiv k m).symm_apply_eq.mpr rfl
    simp [w, hs]
  constructor
  · intro q j; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ l : Fin m,
        sys.respMatrix (k + 1) (q.castSucc, j) (Fin.last k, l) * w (Fin.last k, l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [(q.isLt).ne', not_lt_of_ge (q.isLt).le]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hw_cast r l]
    by_cases hrq : (r : ℕ) = (q : ℕ); · simp [hrq]
    · by_cases hlt : (r : ℕ) < (q : ℕ) <;> simp [hrq, hlt]
  · intro j; rw [Pi.add_apply, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hmul : (sys.C * sys.A ^ (k - 1 - (r : ℕ)) * sys.B) j l =
          (sys.C * sys.ctrbMatrix k) j (r, l) := by
        rw [Matrix.mul_assoc]; simp [Matrix.mul_apply]
      rw [hw_cast r l]
      simp only [respMatrix_apply, Fin.val_castSucc, Fin.val_last, r.isLt.ne, ↓reduceIte, r.isLt,
        hmul]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hw_last l]; simp
/-- Forward recursion `T_{k + 1}(s) = stronglySparseStep s (T_k(s))`. -/
theorem stronglySparseApprox_succ (sys : LinearSystem n m p) (s k : ℕ) :
    sys.stronglySparseApprox s (k + 1) =
      sys.stronglySparseStep s (sys.stronglySparseApprox s k) := by
  ext y; rw [mem_stronglySparseApprox_iff, mem_stronglySparseStep_iff]; constructor
  · rintro ⟨w, hresp, hw, rfl⟩
    let w_init : Fin k × Fin m → ℝ := fun q ↦ w (q.1.castSucc, q.2)
    let u_k : Fin m → ℝ := fun l ↦ w (Fin.last k, l)
    have hw_eq : w = Sum.elim w_init u_k ∘ (lastBlockSplitEquiv k m).symm :=
      (Equiv.eq_comp_symm (lastBlockSplitEquiv k m) _ _).mpr (by ext (⟨r, l⟩ | l) <;> rfl)
    obtain ⟨hinit, hlast⟩ := sys.respMatrix_succ_last_blocks k w_init u_k
    refine ⟨sys.ctrbMatrix k *ᵥ w_init, sys.mem_stronglySparseApprox_iff.mpr
      ⟨w_init, ?_, fun i ↦ hw i.castSucc, rfl⟩, u_k, hw (Fin.last k), ?_, ?_⟩
    · ext ⟨q, j⟩; rw [← hinit q j, ← hw_eq, hresp]; rfl
    · ext j; rw [← hlast j, ← hw_eq, hresp]; rfl
    · rw [hw_eq, sys.ctrbMatrix_succ k w_init u_k]
  · rintro ⟨x, hx, u_k, hu_k, hCD, rfl⟩
    obtain ⟨w_init, hresp_init, hw_init, rfl⟩ := sys.mem_stronglySparseApprox_iff.mp hx
    let w := Sum.elim w_init u_k ∘ (lastBlockSplitEquiv k m).symm
    obtain ⟨hinit, hlast⟩ := sys.respMatrix_succ_last_blocks k w_init u_k
    refine ⟨w, ?_, ?_, sys.ctrbMatrix_succ k w_init u_k⟩
    · ext ⟨i, j⟩
      refine Fin.lastCases (motive := fun i : Fin (k + 1) ↦
        (sys.respMatrix (k + 1) *ᵥ w) (i, j) = 0) ?_ ?_ i
      · rw [hlast j, hCD]; rfl
      · intro q; rw [hinit q j, hresp_init]; rfl
    · intro i; refine Fin.lastCases ?_ ?_ i
      · have hs : ∀ l, (lastBlockSplitEquiv k m).symm (Fin.last k, l) = Sum.inr l :=
          fun l ↦ (lastBlockSplitEquiv k m).symm_apply_eq.mpr rfl
        simpa [w, hs] using hu_k
      · intro q
        have hs : ∀ l, (lastBlockSplitEquiv k m).symm (q.castSucc, l) = Sum.inl (q, l) :=
          fun l ↦ (lastBlockSplitEquiv k m).symm_apply_eq.mpr rfl
        simpa [w, hs] using hw_init q
/-- If `T_N(s) = T_{N + 1}(s)`, then `T_{N + j}(s) = T_N(s)` for all `j : ℕ`. -/
theorem stronglySparseApprox_eq_of_eq_succ (sys : LinearSystem n m p) {s N : ℕ}
    (hN : sys.stronglySparseApprox s N = sys.stronglySparseApprox s (N + 1)) (j : ℕ) :
    sys.stronglySparseApprox s (N + j) = sys.stronglySparseApprox s N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, sys.stronglySparseApprox_succ s (N + j), ih,
      ← sys.stronglySparseApprox_succ s N, hN.symm]
/-- If `T_N(s) = T_{N + 1}(s)`, then `T_N(s)` equals `stronglySparseReachSet s`. -/
theorem stronglySparseApprox_eq_stronglySparseReachSet_of_eq_succ (sys : LinearSystem n m p)
    {s N : ℕ} (hN : sys.stronglySparseApprox s N = sys.stronglySparseApprox s (N + 1)) :
    sys.stronglySparseApprox s N = sys.stronglySparseReachSet s := by
  rw [← sys.iUnion_stronglySparseApprox_eq s]
  refine Set.Subset.antisymm (Set.subset_iUnion _ N) (Set.iUnion_subset fun k ↦ ?_)
  rcases le_or_gt k N with hle | hgt
  · exact sys.monotone_stronglySparseApprox s hle
  · rw [(Nat.add_sub_of_le hgt.le).symm, sys.stronglySparseApprox_eq_of_eq_succ hN (k - N)]
/-- `stronglySparseReachSet s` is a finite subspace arrangement iff
`∃ N, T_N(s) = T_{N + 1}(s) = T(s)`. -/
theorem isFiniteSubspaceArrangement_stronglySparseReachSet_iff (sys : LinearSystem n m p) (s : ℕ) :
    IsFiniteSubspaceArrangement (sys.stronglySparseReachSet s) ↔
      ∃ N : ℕ, sys.stronglySparseApprox s N = sys.stronglySparseApprox s (N + 1) ∧
        sys.stronglySparseApprox s (N + 1) = sys.stronglySparseReachSet s := by
  constructor
  · intro hfin
    rw [← sys.iUnion_stronglySparseApprox_eq s,
      isFiniteSubspaceArrangement_iUnion_nat_iff
        (sys.isFiniteSubspaceArrangement_stronglySparseApprox s)
        (sys.monotone_stronglySparseApprox s)] at hfin
    obtain ⟨N, hN⟩ := hfin
    have hsucc : sys.stronglySparseApprox s N = sys.stronglySparseApprox s (N + 1) :=
      (hN (N + 1) (Nat.le_succ N)).symm
    exact ⟨N, hsucc,
      hsucc.symm.trans (sys.stronglySparseApprox_eq_stronglySparseReachSet_of_eq_succ hsucc)⟩
  · rintro ⟨N, _, hT⟩; exact hT ▸ sys.isFiniteSubspaceArrangement_stronglySparseApprox s (N + 1)
/-- When `m ≤ s`, `stronglySparseReachSet s` is unconditionally a finite subspace arrangement. -/
theorem isFiniteSubspaceArrangement_stronglySparseReachSet_of_le (sys : LinearSystem n m p)
    {s : ℕ} (hms : m ≤ s) : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet s) := by
  rw [sys.stronglySparseReachSet_of_le_eq hms]
  exact isFiniteSubspaceArrangement_subspace sys.stronglyReachSubspace
/-- Strong `s`-sparse reachability index `τ_s`, the smallest `N` with `T_N(s) = T_{N+1}(s)`. -/
noncomputable def strongSparseReachIndex (sys : LinearSystem n m p) (s : ℕ) : ℕ := by
  classical exact
    if h : ∃ N : ℕ, sys.stronglySparseApprox s N = sys.stronglySparseApprox s (N + 1)
    then Nat.find h else 0
/-- Specification of `strongSparseReachIndex` when `T(s)` is a finite subspace arrangement. -/
theorem strongSparseReachIndex_spec (sys : LinearSystem n m p) {s : ℕ}
    (hfin : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet s)) :
    sys.stronglySparseApprox s (sys.strongSparseReachIndex s) =
        sys.stronglySparseApprox s (sys.strongSparseReachIndex s + 1) ∧
      sys.stronglySparseApprox s (sys.strongSparseReachIndex s + 1) =
        sys.stronglySparseReachSet s := by
  classical
  obtain ⟨N, hN, _⟩ := (sys.isFiniteSubspaceArrangement_stronglySparseReachSet_iff s).mp hfin
  have hex : ∃ M : ℕ, sys.stronglySparseApprox s M = sys.stronglySparseApprox s (M + 1) := ⟨N, hN⟩
  have hidx : sys.strongSparseReachIndex s = Nat.find hex := by simp [strongSparseReachIndex, hex]
  have hspec : sys.stronglySparseApprox s (sys.strongSparseReachIndex s) =
      sys.stronglySparseApprox s (sys.strongSparseReachIndex s + 1) := hidx ▸ Nat.find_spec hex
  exact ⟨hspec,
    hspec.symm.trans (sys.stronglySparseApprox_eq_stronglySparseReachSet_of_eq_succ hspec)⟩
/-- When `T(s)` is a finite subspace arrangement, `T_{τ_s}(s) = stronglySparseReachSet s`. -/
theorem stronglySparseApprox_strongSparseReachIndex (sys : LinearSystem n m p) {s : ℕ}
    (hfin : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet s)) :
    sys.stronglySparseApprox s (sys.strongSparseReachIndex s) = sys.stronglySparseReachSet s :=
  (sys.strongSparseReachIndex_spec hfin).1.trans (sys.strongSparseReachIndex_spec hfin).2
/-- When `T(s)` is a finite subspace arrangement, `T_N(s) = T(s)` for all `N ≥ τ_s`. -/
theorem stronglySparseApprox_eq_of_strongSparseReachIndex_le (sys : LinearSystem n m p) {s N : ℕ}
    (hfin : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet s))
    (hN : sys.strongSparseReachIndex s ≤ N) :
    sys.stronglySparseApprox s N = sys.stronglySparseReachSet s := by
  rw [(Nat.add_sub_of_le hN).symm,
    sys.stronglySparseApprox_eq_of_eq_succ (sys.strongSparseReachIndex_spec hfin).1]
  exact sys.stronglySparseApprox_strongSparseReachIndex hfin
/-- Minimality of `strongSparseReachIndex`: `T_N(s) = T_{N+1}(s)` implies `τ_s ≤ N`. -/
theorem strongSparseReachIndex_le (sys : LinearSystem n m p) {s N : ℕ}
    (hN : sys.stronglySparseApprox s N = sys.stronglySparseApprox s (N + 1)) :
    sys.strongSparseReachIndex s ≤ N := by
  classical
  have hex : ∃ M : ℕ, sys.stronglySparseApprox s M = sys.stronglySparseApprox s (M + 1) := ⟨N, hN⟩
  have hidx : sys.strongSparseReachIndex s = Nat.find hex := by simp [strongSparseReachIndex, hex]
  exact hidx ▸ Nat.find_min' hex hN
/-! ### Geometric characterization of left `s`-sparse invertibility and strong observability -/
/-- Forward invariance of `stronglySparseReachSet s` under output-nulling `s`-sparse transitions. -/
theorem stronglySparseReachSet_step (sys : LinearSystem n m p) {s : ℕ} {x : Fin n → ℝ}
    {u : Fin m → ℝ} (hx : x ∈ sys.stronglySparseReachSet s) (hu : u ∈ sparseVectors m s)
    (hCD : sys.C *ᵥ x + sys.D *ᵥ u = 0) :
    sys.A *ᵥ x + sys.B *ᵥ u ∈ sys.stronglySparseReachSet s := by
  rw [← sys.iUnion_stronglySparseApprox_eq s] at hx ⊢
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx; refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
  rw [sys.stronglySparseApprox_succ s k, mem_stronglySparseStep_iff]
  exact ⟨x, hxk, u, hu, hCD, rfl⟩
/-- Every state `x₀ ∈ T(s) ∩ V(s)` admits an `s`-sparse input sequence `u` with `γ(x₀, u) = 0`
whose state trajectory remains inside `T(s) ∩ V(s)` for all time. -/
theorem exists_traj_mem_stronglySparseReachSet_inter_weaklySparseUnobsSet
    (sys : LinearSystem n m p) {s : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ sys.stronglySparseReachSet s ∩ sys.weaklySparseUnobsSet s) :
    ∃ u ∈ sparseInputSeqs m s, sys.infResponse x₀ u = 0 ∧
      ∀ k : ℕ, sys.stateTraj x₀ u k ∈
        sys.stronglySparseReachSet s ∩ sys.weaklySparseUnobsSet s := by
  obtain ⟨hxT, u, hu, hresp⟩ := hx₀
  refine ⟨u, hu, hresp, fun k ↦ ⟨?_, seqShift^[k] u, iterate_seqShift_mem_sparseInputSeqs k hu, ?_⟩⟩
  · induction k with
    | zero => exact hxT
    | succ k ih => exact sys.stronglySparseReachSet_step ih (hu k) (by simpa using congrFun hresp k)
  · have hshift := sys.iterate_seqShift_infResponse x₀ u k
    rw [← sys.stateTraj_eq_pow_add_ctrbMatrix x₀ u k, hresp, iterate_seqShift_zero] at hshift
    exact hshift.symm
private theorem isLeftSparseInvertible_imp_geom_arrangements (sys : LinearSystem n m p) {s : ℕ}
    (hinv : sys.IsLeftSparseInvertible s) :
    sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) = {0} ∧
      ∀ S ∈ sparseSupports m (2 * s),
        LinearMap.ker (Matrix.fromRows (colSubmatrix sys.D S) (colSubmatrix sys.B S)).mulVecLin =
          ⊥ := by
  have hw0 := (sys.isLeftSparseInvertible_iff_zeroResponse_eq_zero s).mp hinv
  constructor
  · refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨sys.zero_mem_stronglySparseReachSet (2 * s), sys.zero_mem_weaklySparseUnobsSet (2 * s)⟩)
    rintro x ⟨⟨w₁, hw₁, N, hresp₁, rfl⟩, ⟨w₂, hw₂, hresp₂⟩⟩
    let w : ℕ → Fin m → ℝ := fun k ↦ if k < N then w₁ k else w₂ (k - N)
    have hw_sp : w ∈ sparseInputSeqs m (2 * s) := fun k ↦ by
      by_cases hk : k < N <;> simp [w, hk, hw₁ k, hw₂ (k - N)]
    have hslice : seqSlice w 0 N = seqSlice w₁ 0 N := by ext i; simp [w, i.isLt]
    have hshift : seqShift^[N] w = w₂ := by ext k; simp [w, show ¬ k + N < N by omega]
    have hzero : sys.zeroResponse w = 0 := by
      ext k j; by_cases hk : k < N
      · have hwin := sys.flattenTuple_seqSlice_infResponse 0 w 0 N
        have hwin0 : flattenTuple (seqSlice (sys.zeroResponse w) 0 N) = 0 := by
          rw [zeroResponse_def, hwin, stateTraj_zero, Matrix.mulVec_zero, zero_add, hslice, hresp₁]
        simpa using congrFun hwin0 (⟨k, hk⟩, j)
      · have hge : N ≤ k := Nat.le_of_not_lt hk
        have hsh := sys.iterate_seqShift_infResponse 0 w N
        rw [Matrix.mulVec_zero, zero_add, hslice, hshift, hresp₂] at hsh
        rw [zeroResponse_def, (Nat.sub_add_cancel hge).symm,
          ← iterate_seqShift_apply N (sys.infResponse 0 w) (k - N), hsh]; rfl
    have hw₁_slice : seqSlice w₁ 0 N = 0 := by rw [← hslice, hw0 w hw_sp hzero, seqSlice_zero]
    simp [Set.mem_singleton_iff, hw₁_slice]
  · intro S hS; rw [Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hv
    have hDu₀ : sys.D *ᵥ coordExtend S v = 0 := by
      rw [← colSubmatrix_mulVec_eq_mulVec_coordExtend sys.D S v]
      ext j; simpa using congrFun hv (Sum.inl j)
    have hBu₀ : sys.B *ᵥ coordExtend S v = 0 := by
      rw [← colSubmatrix_mulVec_eq_mulVec_coordExtend sys.B S v]
      ext i; simpa using congrFun hv (Sum.inr i)
    let w : ℕ → Fin m → ℝ := fun _ ↦ coordExtend S v
    have hw_sp : w ∈ sparseInputSeqs m (2 * s) := fun _ ↦
      mem_sparseVectors_iff.mpr ⟨S, hS, coordExtend_mem_coordSubspace S v⟩
    have htraj : ∀ k, sys.stateTraj 0 w k = 0 := fun k ↦ by
      induction k with | zero => rfl | succ k ih => simp [w, ih, hBu₀]
    have hzero : sys.zeroResponse w = 0 := by ext k j; simp [w, htraj k, hDu₀]
    exact coordExtend_eq_zero_iff.mp (congrFun (hw0 w hw_sp hzero) 0)
private theorem geom_arrangements_imp_ker_inter_preimage (sys : LinearSystem n m p) {s : ℕ}
    (h : sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) = {0} ∧
      ∀ S ∈ sparseSupports m (2 * s),
        LinearMap.ker (Matrix.fromRows (colSubmatrix sys.D S) (colSubmatrix sys.B S)).mulVecLin =
          ⊥) :
    ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s,
      (LinearMap.ker (colSubmatrix sys.D (S ∪ T)).mulVecLin : Set (↥(S ∪ T) → ℝ)) ∩
        ((fun w ↦ colSubmatrix sys.B (S ∪ T) *ᵥ w) ⁻¹' sys.weaklySparseUnobsSet (2 * s)) =
        {0} := by
  intro S hS T hT
  have hST : S ∪ T ∈ sparseSupports m (2 * s) := by
    simpa [Nat.two_mul] using union_mem_sparseSupports hS hT
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨Submodule.zero_mem _,
    by rw [Set.mem_preimage, Matrix.mulVec_zero]; exact sys.zero_mem_weaklySparseUnobsSet (2 * s)⟩)
  rintro w ⟨hwD, hwB⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwD
  let u₀ : Fin m → ℝ := coordExtend (S ∪ T) w
  have hDu₀ : sys.D *ᵥ u₀ = 0 := by
    rwa [← colSubmatrix_mulVec_eq_mulVec_coordExtend sys.D (S ∪ T) w]
  have hBu₀_T : sys.B *ᵥ u₀ ∈ sys.stronglySparseReachSet (2 * s) := by
    rw [← sys.iUnion_stronglySparseApprox_eq (2 * s)]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩; rw [sys.stronglySparseApprox_one (2 * s)]
    exact ⟨u₀, ⟨hDu₀, mem_sparseVectors_iff.mpr
      ⟨S ∪ T, hST, coordExtend_mem_coordSubspace (S ∪ T) w⟩⟩, rfl⟩
  have hBw_zero : colSubmatrix sys.B (S ∪ T) *ᵥ w = 0 := by
    have hmem : colSubmatrix sys.B (S ∪ T) *ᵥ w ∈
        sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) :=
      ⟨(colSubmatrix_mulVec_eq_mulVec_coordExtend sys.B (S ∪ T) w).symm ▸ hBu₀_T, hwB⟩
    rwa [h.1, Set.mem_singleton_iff] at hmem
  have hw_ker : w ∈ LinearMap.ker
      (Matrix.fromRows (colSubmatrix sys.D (S ∪ T)) (colSubmatrix sys.B (S ∪ T))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, hwD, hBw_zero]
    ext (j | i) <;> rfl
  rw [h.2 (S ∪ T) hST, Submodule.mem_bot] at hw_ker
  exact Set.mem_singleton_iff.mpr hw_ker
private theorem ker_inter_preimage_imp_coordSubspace_eq_zero (sys : LinearSystem n m p) {s : ℕ}
    (h : ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s,
      (LinearMap.ker (colSubmatrix sys.D (S ∪ T)).mulVecLin : Set (↥(S ∪ T) → ℝ)) ∩
        ((fun w ↦ colSubmatrix sys.B (S ∪ T) *ᵥ w) ⁻¹' sys.weaklySparseUnobsSet (2 * s)) =
        {0}) :
    ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s, ∀ u ∈ coordSubspace (S ∪ T),
      sys.D *ᵥ u = 0 → sys.B *ᵥ u ∈ sys.weaklySparseUnobsSet (2 * s) → u = 0 := by
  intro S hS T hT u hu hDu hBu
  let w : ↥(S ∪ T) → ℝ := (coordSubspaceLinearEquiv (S ∪ T)).symm ⟨u, hu⟩
  have hcw : coordExtend (S ∪ T) w = u :=
    (coe_coordSubspaceLinearEquiv_apply (S ∪ T) w).symm.trans
      (congrArg Subtype.val ((coordSubspaceLinearEquiv (S ∪ T)).apply_symm_apply ⟨u, hu⟩))
  have hw_mem : w ∈ (LinearMap.ker (colSubmatrix sys.D (S ∪ T)).mulVecLin : Set (↥(S ∪ T) → ℝ)) ∩
      ((fun v ↦ colSubmatrix sys.B (S ∪ T) *ᵥ v) ⁻¹' sys.weaklySparseUnobsSet (2 * s)) :=
    ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
          colSubmatrix_mulVec_eq_mulVec_coordExtend, hcw, hDu],
      by rw [Set.mem_preimage, colSubmatrix_mulVec_eq_mulVec_coordExtend, hcw]; exact hBu⟩
  rw [h S hS T hT, Set.mem_singleton_iff] at hw_mem
  rw [← hcw, hw_mem, coordExtend_zero]
private theorem coordSubspace_eq_zero_imp_isLeftSparseInvertible (sys : LinearSystem n m p) {s : ℕ}
    (h : ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s, ∀ u ∈ coordSubspace (S ∪ T),
      sys.D *ᵥ u = 0 → sys.B *ᵥ u ∈ sys.weaklySparseUnobsSet (2 * s) → u = 0) :
    sys.IsLeftSparseInvertible s := by
  have hstep0 : ∀ w ∈ sparseInputSeqs m (2 * s), sys.zeroResponse w = 0 → w 0 = 0 := by
    intro w hw hzw
    obtain ⟨S₀, hS₀, hwS₀⟩ := mem_sparseVectors_iff.mp (hw 0)
    obtain ⟨S, hS, T, hT, hST⟩ := exists_union_eq_of_mem_sparseSupports_two_mul hS₀
    rw [← hST] at hwS₀
    exact h S hS T hT (w 0) hwS₀ (by simpa using congrFun hzw 0)
      ⟨seqShift w, iterate_seqShift_mem_sparseInputSeqs 1 hw,
        by rw [← sys.seqShift_zeroResponse w, hzw, seqShift_zero]⟩
  rw [sys.isLeftSparseInvertible_iff_zeroResponse_eq_zero s]
  have hall : ∀ k : ℕ, ∀ w ∈ sparseInputSeqs m (2 * s), sys.zeroResponse w = 0 → w k = 0 := by
    intro k; induction k with
    | zero => exact hstep0
    | succ k ih =>
      intro w hw hzw; have hsh := sys.seqShift_zeroResponse w
      rw [hstep0 w hw hzw, Matrix.mulVec_zero, hzw, seqShift_zero, ← zeroResponse_def] at hsh
      exact ih (seqShift w) (iterate_seqShift_mem_sparseInputSeqs 1 hw) hsh.symm
  intro w hw hzw; ext k j; exact congrFun (hall k w hw hzw) j

/-- Geometric characterization of left `s`-sparse invertibility via `T(2s) ∩ V(2s) = {0}` and
triviality of `ker [D_S; B_S]` on `2s`-sparse supports. -/
theorem isLeftSparseInvertible_iff_geom_arrangements (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔
      sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) = {0} ∧
        ∀ S ∈ sparseSupports m (2 * s),
          LinearMap.ker (Matrix.fromRows (colSubmatrix sys.D S) (colSubmatrix sys.B S)).mulVecLin =
            ⊥ :=
  ⟨sys.isLeftSparseInvertible_imp_geom_arrangements, fun h ↦
    sys.coordSubspace_eq_zero_imp_isLeftSparseInvertible
      (sys.ker_inter_preimage_imp_coordSubspace_eq_zero
        (sys.geom_arrangements_imp_ker_inter_preimage h))⟩
/-- Geometric characterization via `ker D_{S ∪ T} ∩ B_{S ∪ T}⁻¹(V(2s)) = {0}` for `S, T ∈ Δ_s`. -/
theorem isLeftSparseInvertible_iff_ker_inter_preimage (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔
      ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s,
        (LinearMap.ker (colSubmatrix sys.D (S ∪ T)).mulVecLin : Set (↥(S ∪ T) → ℝ)) ∩
          ((fun w ↦ colSubmatrix sys.B (S ∪ T) *ᵥ w) ⁻¹' sys.weaklySparseUnobsSet (2 * s)) =
          {0} :=
  ⟨fun h ↦ sys.geom_arrangements_imp_ker_inter_preimage
      (sys.isLeftSparseInvertible_imp_geom_arrangements h),
    fun h ↦ sys.coordSubspace_eq_zero_imp_isLeftSparseInvertible
      (sys.ker_inter_preimage_imp_coordSubspace_eq_zero h)⟩
/-- Ambient-vector geometric characterization on `coordSubspace (S ∪ T)` for `S, T ∈ Δ_s`. -/
theorem isLeftSparseInvertible_iff_coordSubspace_eq_zero (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔
      ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s, ∀ u ∈ coordSubspace (S ∪ T),
        sys.D *ᵥ u = 0 → sys.B *ᵥ u ∈ sys.weaklySparseUnobsSet (2 * s) → u = 0 :=
  ⟨fun h ↦ sys.ker_inter_preimage_imp_coordSubspace_eq_zero
      ((sys.isLeftSparseInvertible_iff_ker_inter_preimage s).mp h),
    sys.coordSubspace_eq_zero_imp_isLeftSparseInvertible⟩
/-- Three-way equivalence of left `s`-sparse invertibility with its geometric characterizations. -/
theorem isLeftSparseInvertible_geom_tfae (sys : LinearSystem n m p) (s : ℕ) :
    [sys.IsLeftSparseInvertible s,
      sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) = {0} ∧
        ∀ S ∈ sparseSupports m (2 * s),
          LinearMap.ker (Matrix.fromRows (colSubmatrix sys.D S) (colSubmatrix sys.B S)).mulVecLin =
            ⊥,
      ∀ S ∈ sparseSupports m s, ∀ T ∈ sparseSupports m s,
        (LinearMap.ker (colSubmatrix sys.D (S ∪ T)).mulVecLin : Set (↥(S ∪ T) → ℝ)) ∩
          ((fun w ↦ colSubmatrix sys.B (S ∪ T) *ᵥ w) ⁻¹' sys.weaklySparseUnobsSet (2 * s)) =
          {0}].TFAE := by
  refine List.tfae_of_forall (b := sys.IsLeftSparseInvertible s) ?_
  rintro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (sys.isLeftSparseInvertible_iff_geom_arrangements s).symm
  · exact (sys.isLeftSparseInvertible_iff_ker_inter_preimage s).symm
/-- Triviality `V(2s) = {0}` is necessary and sufficient for unique initial-state recovery in the
presence of unknown pointwise `s`-sparse inputs. -/
theorem weaklySparseUnobsSet_two_mul_eq_zero_iff_state_recovery
    (sys : LinearSystem n m p) (s : ℕ) :
    sys.weaklySparseUnobsSet (2 * s) = {0} ↔
      ∀ (x₀ x₀' : Fin n → ℝ), ∀ u ∈ sparseInputSeqs m s, ∀ u' ∈ sparseInputSeqs m s,
        sys.infResponse x₀ u = sys.infResponse x₀' u' → x₀ = x₀' := by
  constructor
  · intro hV x₀ x₀' u hu u' hu' hresp
    have hmem : x₀ - x₀' ∈ sys.weaklySparseUnobsSet (2 * s) :=
      ⟨u - u', sub_mem_sparseInputSeqs_two_mul hu hu',
        by rw [sys.infResponse_sub, hresp, sub_self]⟩
    rwa [hV, Set.mem_singleton_iff, sub_eq_zero] at hmem
  · intro hrec
    refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr (sys.zero_mem_weaklySparseUnobsSet (2 * s)))
    rintro x ⟨w, hw, hzw⟩
    obtain ⟨u, hu, u', hu', rfl⟩ := mem_sparseInputSeqs_two_mul_iff_exists_sub.mp hw
    have heq : sys.infResponse x u = sys.infResponse 0 u' := by
      have hsub := sys.infResponse_sub x 0 u u'
      rwa [sub_zero, hzw, eq_comm, sub_eq_zero] at hsub
    exact Set.mem_singleton_iff.mpr (hrec x 0 u hu u' hu' heq)

/-! ### Rank-based characterization and inherent sparse delay -/

/-- Left `s`-sparse invertibility with finite delay `N`: `rank Γ_S - rank Γ_{σ(S)} = |S_0|`. -/
def IsSparseInvertibleWithDelay (sys : LinearSystem n m p) (s N : ℕ) : Prop :=
  ∀ S : Fin (N + 1) → Finset (Fin m),
    (∀ i, S i ∈ sparseSupports m (2 * s)) →
      (sys.respSubmatrix S).rank - (sys.respSubmatrix (tupleShift S)).rank = (S 0).card
/-- Unfolding equation for `IsSparseInvertibleWithDelay`. -/
theorem isSparseInvertibleWithDelay_def (sys : LinearSystem n m p) (s N : ℕ) :
    sys.IsSparseInvertibleWithDelay s N =
      (∀ S : Fin (N + 1) → Finset (Fin m),
        (∀ i, S i ∈ sparseSupports m (2 * s)) →
          (sys.respSubmatrix S).rank - (sys.respSubmatrix (tupleShift S)).rank = (S 0).card) := rfl
/-- Logical equivalence form of `IsSparseInvertibleWithDelay`. -/
theorem isSparseInvertibleWithDelay_iff (sys : LinearSystem n m p) (s N : ℕ) :
    sys.IsSparseInvertibleWithDelay s N ↔
      ∀ S : Fin (N + 1) → Finset (Fin m),
        (∀ i, S i ∈ sparseSupports m (2 * s)) →
          (sys.respSubmatrix S).rank - (sys.respSubmatrix (tupleShift S)).rank = (S 0).card :=
  Iff.rfl
private noncomputable def sumFunLinearEquiv (α β : Type*) :
    ((α → ℝ) × (β → ℝ)) ≃ₗ[ℝ] (α ⊕ β → ℝ) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  map_add' _ _ := by ext (_ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _) <;> rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext (_ | _) <;> rfl
/-- Exact rank-nullity decomposition of `respSubmatrix S` for `S : Fin (N + 1) → Finset (Fin m)`. -/
theorem rank_respSubmatrix_eq_card_sub_finrank_add (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin (N + 1) → Finset (Fin m)) :
    (sys.respSubmatrix S).rank =
      (S 0).card -
        Module.finrank ℝ
          (Submodule.comap
            (LinearMap.prod
              (colSubmatrix sys.D (S 0)).mulVecLin
              ((sys.obsMatrix N * colSubmatrix sys.B (S 0)).mulVecLin))
            (Submodule.prod ⊥ (LinearMap.range (sys.respSubmatrix (tupleShift S)).mulVecLin))) +
        (sys.respSubmatrix (tupleShift S)).rank := by
  let E₁ := S 0 → ℝ; let E₂ := (Σ i : Fin N, ↥(tupleShift S i)) → ℝ
  let fD := (colSubmatrix sys.D (S 0)).mulVecLin
  let fOB := (sys.obsMatrix N * colSubmatrix sys.B (S 0)).mulVecLin
  let fΓ := (sys.respSubmatrix (tupleShift S)).mulVecLin
  let M := Matrix.fromBlocks (colSubmatrix sys.D (S 0)) 0
    (sys.obsMatrix N * colSubmatrix sys.B (S 0)) (sys.respSubmatrix (tupleShift S))
  let K₀ : Submodule ℝ E₁ :=
    Submodule.comap (LinearMap.prod fD fOB) (Submodule.prod ⊥ (LinearMap.range fΓ))
  let e := sumFunLinearEquiv (S 0) (Σ i : Fin N, ↥(tupleShift S i))
  let K : Submodule ℝ (E₁ × E₂) := (LinearMap.ker M.mulVecLin).comap e.toLinearMap
  have hmemK : ∀ p : E₁ × E₂, p ∈ K ↔ fD p.1 = 0 ∧ fOB p.1 + fΓ p.2 = 0 := fun ⟨v₁, v₂⟩ ↦ by
    have hev : e (v₁, v₂) = Sum.elim v₁ v₂ := rfl
    simp only [K, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hev, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, M, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero]
    exact ⟨fun h ↦ ⟨funext fun j ↦ congrFun h (Sum.inl j), funext fun q ↦ congrFun h (Sum.inr q)⟩,
      fun ⟨h1, h2⟩ ↦ by ext (j | q); · exact congrFun h1 j
                        · exact congrFun h2 q⟩
  have hK_equiv : K ≃ₗ[ℝ] LinearMap.ker M.mulVecLin :=
    (e.submoduleMap K).trans (LinearEquiv.ofEq _ _ (by
      ext v; simp only [K, Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨p, hp, heq⟩ ↦ heq ▸ hp, fun hv ↦
        ⟨e.symm v, by change e (e.symm v) ∈ _; rwa [e.apply_symm_apply], e.apply_symm_apply v⟩⟩))
  let π₁ : K →ₗ[ℝ] E₁ := (LinearMap.fst ℝ E₁ E₂).comp K.subtype
  have hrange_π₁ : LinearMap.range π₁ = K₀ := by
    ext v₁
    have hK₀_mem : v₁ ∈ K₀ ↔ fD v₁ = 0 ∧ ∃ w₂, fΓ w₂ = fOB v₁ := by
      rw [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_bot, LinearMap.mem_range]; rfl
    rw [hK₀_mem]
    simp only [LinearMap.mem_range, Subtype.exists, Prod.exists, π₁, LinearMap.coe_comp,
      Submodule.coe_subtype, Function.comp_apply, LinearMap.fst_apply, hmemK]
    exact ⟨fun ⟨_, v₂, ⟨hD, hOB⟩, h⟩ ↦ h ▸ ⟨hD, -v₂, by
        ext q; have hq := congrFun hOB q
        simp only [map_neg, Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hq ⊢; linarith⟩,
      fun ⟨hD, w₂, hw₂⟩ ↦ ⟨v₁, -w₂, ⟨hD, by rw [map_neg, hw₂, add_neg_cancel]⟩, rfl⟩⟩
  let kerEquiv : LinearMap.ker fΓ ≃ₗ[ℝ] LinearMap.ker π₁ :=
    { toFun := fun v₂ ↦ ⟨⟨(0, v₂.1),
        (hmemK (0, v₂.1)).mpr ⟨map_zero fD, by rw [map_zero fOB, zero_add, v₂.2]⟩⟩, rfl⟩
      invFun := fun x ↦ ⟨x.1.1.2, by
        have hx0 : x.1.1.1 = 0 := x.2; have hxK := (hmemK x.1.1).mp x.1.2
        rw [hx0, map_zero fOB, zero_add] at hxK; exact hxK.2⟩
      map_add' := fun _ _ ↦ by ext1; ext1; exact Prod.ext (by simp) rfl
      map_smul' := fun _ _ ↦ by ext1; ext1; exact Prod.ext (by simp) rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun x ↦ by ext1; ext1; exact Prod.ext x.2.symm rfl }
  have hfin_π₁ := LinearMap.finrank_range_add_finrank_ker π₁
  rw [hrange_π₁, ← kerEquiv.finrank_eq, hK_equiv.finrank_eq] at hfin_π₁
  have hfin_M := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hfin_Γ := LinearMap.finrank_range_add_finrank_ker fΓ
  have hdom_M : Module.finrank ℝ ((S 0 ⊕ (Σ i : Fin N, ↥(tupleShift S i))) → ℝ) =
      (S 0).card + Fintype.card (Σ i : Fin N, ↥(tupleShift S i)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe]
  have hrank_M : (sys.respSubmatrix S).rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) :=
    sys.rank_respSubmatrix_succ S
  rw [← hrank_M, hdom_M] at hfin_M
  rw [show Module.finrank ℝ (LinearMap.range fΓ) = (sys.respSubmatrix (tupleShift S)).rank from rfl,
    Module.finrank_fintype_fun_eq_card ℝ] at hfin_Γ
  have hK₀_le : Module.finrank ℝ K₀ ≤ (S 0).card := by
    have hE₁ : Module.finrank ℝ E₁ = (S 0).card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hE₁ ▸ K₀.finrank_le
  change (sys.respSubmatrix S).rank =
    (S 0).card - Module.finrank ℝ K₀ + (sys.respSubmatrix (tupleShift S)).rank
  omega
/-- `IsSparseInvertibleWithDelay s N` holds iff `ker D_{S₀} ∩ B_{S₀}⁻¹(V_N(2s)) = {0}` for all
`S₀ ∈ Δ_{2s}`. -/
theorem isSparseInvertibleWithDelay_iff_ker_inter_weaklySparseApprox
    (sys : LinearSystem n m p) (s N : ℕ) :
    sys.IsSparseInvertibleWithDelay s N ↔
      ∀ S₀ ∈ sparseSupports m (2 * s),
        (LinearMap.ker (colSubmatrix sys.D S₀).mulVecLin : Set (S₀ → ℝ)) ∩
          ((fun w ↦ colSubmatrix sys.B S₀ *ᵥ w) ⁻¹' sys.weaklySparseApprox (2 * s) N) = {0} := by
  have hsingle : ∀ S : Fin (N + 1) → Finset (Fin m),
      ((sys.respSubmatrix S).rank - (sys.respSubmatrix (tupleShift S)).rank = (S 0).card) ↔
        Submodule.comap
          (LinearMap.prod
            (colSubmatrix sys.D (S 0)).mulVecLin
            ((sys.obsMatrix N * colSubmatrix sys.B (S 0)).mulVecLin))
          (Submodule.prod ⊥ (LinearMap.range (sys.respSubmatrix (tupleShift S)).mulVecLin)) =
          ⊥ := fun S ↦ by
    have hformula := sys.rank_respSubmatrix_eq_card_sub_finrank_add S
    set K₀ := Submodule.comap
      (LinearMap.prod (colSubmatrix sys.D (S 0)).mulVecLin
        ((sys.obsMatrix N * colSubmatrix sys.B (S 0)).mulVecLin))
      (Submodule.prod ⊥ (LinearMap.range (sys.respSubmatrix (tupleShift S)).mulVecLin))
    have hK₀_le : Module.finrank ℝ K₀ ≤ (S 0).card := by
      have hcard : Module.finrank ℝ (S 0 → ℝ) = (S 0).card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact hcard ▸ K₀.finrank_le
    rw [← Submodule.finrank_eq_zero (S := K₀)]; omega
  rw [isSparseInvertibleWithDelay_iff]; constructor
  · intro h S₀ hS₀
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨Submodule.zero_mem _, by
      rw [Set.mem_preimage, Matrix.mulVec_zero]
      exact sys.zero_mem_weaklySparseApprox (2 * s) N⟩)
    rintro w ⟨hwD, hwB⟩
    rw [Set.mem_preimage, sys.weaklySparseApprox_eq_iUnion (2 * s) N, Set.mem_iUnion] at hwB
    obtain ⟨Stail, hwStail⟩ := hwB
    let S : Fin (N + 1) → Finset (Fin m) := Fin.cons S₀ (fun i ↦ (Stail i).1)
    have hS_sp : ∀ i, S i ∈ sparseSupports m (2 * s) := Fin.cases hS₀ (fun i ↦ (Stail i).2)
    have hS0 : S 0 = S₀ := rfl
    have htail_eq : tupleShift S = fun i ↦ (Stail i).1 := by ext i; simp [S]
    have hbot := (hsingle S).mp (h S hS_sp); rw [hS0, htail_eq] at hbot
    have hw_mem : w ∈ Submodule.comap
        (LinearMap.prod (colSubmatrix sys.D S₀).mulVecLin
          ((sys.obsMatrix N * colSubmatrix sys.B S₀).mulVecLin))
        (Submodule.prod ⊥
          (LinearMap.range (sys.respSubmatrix (fun i ↦ (Stail i).1)).mulVecLin)) := by
      rw [Submodule.mem_comap, LinearMap.prod_apply, Submodule.mem_prod, Submodule.mem_bot]
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hwD
      rw [SetLike.mem_coe, Submodule.mem_comap] at hwStail
      exact ⟨hwD, by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hwStail⟩
    rw [hbot, Submodule.mem_bot] at hw_mem
    exact Set.mem_singleton_iff.mpr hw_mem
  · intro h S hS
    rw [hsingle S, Submodule.eq_bot_iff]; intro w hw
    rw [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_bot] at hw
    obtain ⟨hw1, hw2⟩ := hw
    change (sys.obsMatrix N * colSubmatrix sys.B (S 0)) *ᵥ w ∈
      LinearMap.range (sys.respSubmatrix (tupleShift S)).mulVecLin at hw2
    have hSi : ∀ i : Fin N, tupleShift S i ∈ sparseSupports m (2 * s) := fun i ↦ by
      rw [tupleShift_apply]; exact hS i.succ
    have hwB : colSubmatrix sys.B (S 0) *ᵥ w ∈ sys.weaklySparseApprox (2 * s) N := by
      rw [sys.weaklySparseApprox_eq_iUnion (2 * s) N, Set.mem_iUnion]
      refine ⟨fun i ↦ ⟨tupleShift S i, hSi i⟩, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_range]
      simpa only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hw2
    have hmem : w ∈ (LinearMap.ker (colSubmatrix sys.D (S 0)).mulVecLin : Set (S 0 → ℝ)) ∩
        ((fun v ↦ colSubmatrix sys.B (S 0) *ᵥ v) ⁻¹' sys.weaklySparseApprox (2 * s) N) :=
      ⟨hw1, hwB⟩
    rwa [h (S 0) (hS 0), Set.mem_singleton_iff] at hmem
/-- Monotonicity of `IsSparseInvertibleWithDelay` in the delay horizon `N`. -/
theorem IsSparseInvertibleWithDelay.mono {sys : LinearSystem n m p} {s N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (h : sys.IsSparseInvertibleWithDelay s N₁) :
    sys.IsSparseInvertibleWithDelay s N₂ := by
  rw [sys.isSparseInvertibleWithDelay_iff_ker_inter_weaklySparseApprox] at h ⊢
  intro S₀ hS₀
  refine Set.Subset.antisymm
    ((Set.inter_subset_inter_right _
      (Set.preimage_mono (sys.antitone_weaklySparseApprox (2 * s) hN))).trans (h S₀ hS₀).le)
    (Set.singleton_subset_iff.mpr ⟨Submodule.zero_mem _, ?_⟩)
  rw [Set.mem_preimage, Matrix.mulVec_zero]; exact sys.zero_mem_weaklySparseApprox (2 * s) N₂
/-- Any finite-delay rank certificate implies left `s`-sparse invertibility. -/
theorem IsSparseInvertibleWithDelay.isLeftSparseInvertible {sys : LinearSystem n m p} {s N : ℕ}
    (hN : sys.IsSparseInvertibleWithDelay s N) : sys.IsLeftSparseInvertible s := by
  rw [sys.isLeftSparseInvertible_iff_ker_inter_preimage s]
  rw [sys.isSparseInvertibleWithDelay_iff_ker_inter_weaklySparseApprox] at hN
  intro S hS T hT
  have hST : S ∪ T ∈ sparseSupports m (2 * s) := by
    simpa [Nat.two_mul] using union_mem_sparseSupports hS hT
  refine Set.Subset.antisymm
    ((Set.inter_subset_inter_right _
      (Set.preimage_mono (sys.weaklySparseUnobsSet_subset_weaklySparseApprox (2 * s) N))).trans
      (hN (S ∪ T) hST).le)
    (Set.singleton_subset_iff.mpr ⟨Submodule.zero_mem _, ?_⟩)
  rw [Set.mem_preimage, Matrix.mulVec_zero]; exact sys.zero_mem_weaklySparseUnobsSet (2 * s)
/-- Rank-based characterization with bounded delay `N ≤ weakSparseObsIndex (2 * s)`. -/
theorem isLeftSparseInvertible_iff_exists_delay_le (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔
      ∃ N ≤ sys.weakSparseObsIndex (2 * s), sys.IsSparseInvertibleWithDelay s N := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hN⟩ ↦ hN.isLeftSparseInvertible⟩
  rw [sys.isLeftSparseInvertible_iff_ker_inter_preimage s] at h
  refine ⟨sys.weakSparseObsIndex (2 * s), le_rfl, ?_⟩
  rw [sys.isSparseInvertibleWithDelay_iff_ker_inter_weaklySparseApprox,
    sys.weaklySparseApprox_weakSparseObsIndex (2 * s)]
  intro S₀ hS₀
  obtain ⟨S, hS, T, hT, rfl⟩ := exists_union_eq_of_mem_sparseSupports_two_mul hS₀
  exact h S hS T hT
/-- Unbounded existential rank-based characterization of left `s`-sparse invertibility. -/
theorem isLeftSparseInvertible_iff_exists_delay (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔ ∃ N : ℕ, sys.IsSparseInvertibleWithDelay s N :=
  ⟨fun h ↦ let ⟨N, _, hN⟩ := (sys.isLeftSparseInvertible_iff_exists_delay_le s).mp h; ⟨N, hN⟩,
    fun ⟨_, hN⟩ ↦ hN.isLeftSparseInvertible⟩
/-- Inherent `s`-sparse delay `d_s`, the smallest `N` with `IsSparseInvertibleWithDelay s N`. -/
noncomputable def inherentSparseDelay (sys : LinearSystem n m p) (s : ℕ) : ℕ := by
  classical exact
    if h : ∃ N : ℕ, sys.IsSparseInvertibleWithDelay s N then Nat.find h else 0
/-- Specification of `inherentSparseDelay` when `sys` is left `s`-sparse invertible. -/
theorem inherentSparseDelay_spec (sys : LinearSystem n m p) {s : ℕ}
    (h : sys.IsLeftSparseInvertible s) :
    sys.IsSparseInvertibleWithDelay s (sys.inherentSparseDelay s) := by
  classical
  have hex := (sys.isLeftSparseInvertible_iff_exists_delay s).mp h
  have hidx : sys.inherentSparseDelay s = Nat.find hex := by simp [inherentSparseDelay, hex]
  exact hidx ▸ Nat.find_spec hex
/-- Minimality of `inherentSparseDelay`: `IsSparseInvertibleWithDelay s N` implies `d_s ≤ N`. -/
theorem inherentSparseDelay_le (sys : LinearSystem n m p) {s N : ℕ}
    (hN : sys.IsSparseInvertibleWithDelay s N) :
    sys.inherentSparseDelay s ≤ N := by
  classical
  have hex : ∃ M : ℕ, sys.IsSparseInvertibleWithDelay s M := ⟨N, hN⟩
  have hidx : sys.inherentSparseDelay s = Nat.find hex := by simp [inherentSparseDelay, hex]
  exact hidx ▸ Nat.find_min' hex hN
/-- When `sys` is left `s`-sparse invertible, `IsSparseInvertibleWithDelay s N` holds for all
`N ≥ d_s`. -/
theorem isSparseInvertibleWithDelay_of_inherentSparseDelay_le (sys : LinearSystem n m p) {s N : ℕ}
    (h : sys.IsLeftSparseInvertible s) (hN : sys.inherentSparseDelay s ≤ N) :
    sys.IsSparseInvertibleWithDelay s N :=
  (sys.inherentSparseDelay_spec h).mono hN
/-- Sharp upper bound `d_s ≤ ν_{2s}` for any left `s`-sparse invertible system. -/
theorem inherentSparseDelay_le_weakSparseObsIndex (sys : LinearSystem n m p) {s : ℕ}
    (h : sys.IsLeftSparseInvertible s) :
    sys.inherentSparseDelay s ≤ sys.weakSparseObsIndex (2 * s) := by
  obtain ⟨N, hNle, hN⟩ := (sys.isLeftSparseInvertible_iff_exists_delay_le s).mp h
  exact (sys.inherentSparseDelay_le hN).trans hNle
end LinearSystem

/-! ### Explicit counterexamples for `T(s)` stabilization and `d_s = ν_{2s}` -/

/-- Explicit `2 × 2` linear system whose `1`-sparse strongly reachable sets form a strictly
increasing union of lines in `ℝ^2`. -/
def shearReachCounterexample : LinearSystem 2 2 1 where
  A := Matrix.of ![![1, 1], ![0, 1]]
  B := Matrix.of ![![0, 0], ![1, 0]]
  C := Matrix.of ![![0, 1]]
  D := Matrix.of ![![0, 1]]
private theorem mem_sparseVectors_two_one_iff {u : Fin 2 → ℝ} :
    u ∈ sparseVectors 2 1 ↔ u 0 = 0 ∨ u 1 = 0 := by
  rw [mem_sparseVectors_iff_card_support]; constructor
  · intro hcard; by_contra! hne
    have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter (fun i : Fin 2 ↦ u i ≠ 0) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [hne.1, hne.2]
    have h2 : 2 ≤ (Finset.univ.filter (fun i : Fin 2 ↦ u i ≠ 0)).card := by
      simpa using Finset.card_le_card hsub
    omega
  · rintro (h0 | h1)
    · refine (Finset.card_le_card (t := {1}) fun i hi ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      fin_cases i; · exact absurd h0 hi
      · rfl
    · refine (Finset.card_le_card (t := {0}) fun i hi ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      fin_cases i; · rfl
      · exact absurd h1 hi
/-- For every `k ≥ 1`, `T_k(1) = ⋃ j : Fin k, span {![j, 1]}` on `shearReachCounterexample`. -/
theorem shearReachCounterexample_stronglySparseApprox_eq {k : ℕ} (hk : 1 ≤ k) :
    shearReachCounterexample.stronglySparseApprox 1 k =
      ⋃ j : Fin k, (Submodule.span ℝ {![(j : ℝ), 1]} : Set (Fin 2 → ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero =>
    change shearReachCounterexample.stronglySparseApprox 1 1 =
      ⋃ j : Fin 1, (Submodule.span ℝ {![(j : ℝ), 1]} : Set (Fin 2 → ℝ))
    rw [shearReachCounterexample.stronglySparseApprox_one 1]; ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sparseVectors_two_one_iff,
      Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, ⟨_, _⟩, rfl⟩; refine ⟨0, u 0, ?_⟩; ext i
      fin_cases i <;> simp [shearReachCounterexample, Matrix.mulVec, dotProduct]
    · rintro ⟨_, c, rfl⟩
      refine ⟨![c, 0], ⟨by ext j; fin_cases j; simp [shearReachCounterexample], Or.inr rfl⟩,
        by ext i; fin_cases i <;> simp [shearReachCounterexample]⟩
  | succ m ih =>
    have hk_eq : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hk_eq, shearReachCounterexample.stronglySparseApprox_succ 1 (1 + m), ih]; ext y
    simp only [LinearSystem.mem_stronglySparseStep_iff, Set.mem_iUnion, SetLike.mem_coe,
      Submodule.mem_span_singleton, mem_sparseVectors_two_one_iff]
    constructor
    · rintro ⟨x, ⟨j, c, rfl⟩, u, hu, hCD, rfl⟩
      have hCD0 : c + u 1 = 0 := by
        simpa [shearReachCounterexample, Matrix.mulVec, dotProduct] using congrFun hCD 0
      rcases hu with hu0 | hu1
      · refine ⟨j.succ, c, ?_⟩; ext i; fin_cases i
        · simp [shearReachCounterexample, dotProduct, Fin.val_succ, Nat.cast_add]; ring
        · simp [shearReachCounterexample, dotProduct, hu0]
      · have hc0 : c = 0 := by linarith
        exact ⟨0, u 0, by ext i; fin_cases i <;> simp [shearReachCounterexample, dotProduct, hc0]⟩
    · rintro ⟨j', c, rfl⟩; refine Fin.cases ?_ ?_ j'
      · exact ⟨0, ⟨0, 0, by simp⟩, ![c, 0], Or.inr rfl,
          by ext l; fin_cases l; simp [shearReachCounterexample],
          by ext i; fin_cases i <;> simp [shearReachCounterexample]⟩
      · intro j
        refine ⟨c • ![(j : ℝ), 1], ⟨j, c, rfl⟩, ![0, -c], Or.inl rfl,
          by ext l; fin_cases l; simp [shearReachCounterexample], ?_⟩
        ext i; fin_cases i
        · simp [shearReachCounterexample, Fin.val_succ, Nat.cast_add]; ring
        · simp [shearReachCounterexample]
/-- For every `N ≥ 1`, `T_N(1) ≠ T_{N + 1}(1)` on `shearReachCounterexample`. -/
theorem counterexample_stronglySparseReach_not_stabilize :
    ∀ N ≥ 1, shearReachCounterexample.stronglySparseApprox 1 N ≠
      shearReachCounterexample.stronglySparseApprox 1 (N + 1) := by
  intro N hN heq; let v : Fin 2 → ℝ := ![(N : ℝ), 1]
  have hv_succ : v ∈ shearReachCounterexample.stronglySparseApprox 1 (N + 1) := by
    rw [shearReachCounterexample_stronglySparseApprox_eq (by omega)]
    exact Set.mem_iUnion.mpr ⟨Fin.last N, Submodule.mem_span_singleton.mpr
      ⟨1, by ext i; fin_cases i <;> simp [v]⟩⟩
  rw [← heq, shearReachCounterexample_stronglySparseApprox_eq hN] at hv_succ
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv_succ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj
  have hc1 : c = 1 := by simpa [v] using congrFun hc 1
  have hjN : (j : ℝ) = (N : ℝ) := by simpa [v, hc1] using congrFun hc 0
  exact j.isLt.ne (Nat.cast_injective hjN)
/-- `T(1)` of `shearReachCounterexample` is not a finite subspace arrangement. -/
theorem counterexample_stronglySparseReach_not_finite :
    ¬ IsFiniteSubspaceArrangement (shearReachCounterexample.stronglySparseReachSet 1) := by
  intro hfin
  obtain ⟨N, hN, _⟩ :=
    (shearReachCounterexample.isFiniteSubspaceArrangement_stronglySparseReachSet_iff 1).mp hfin
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have hv1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈
        shearReachCounterexample.stronglySparseApprox 1 1 := by
      rw [shearReachCounterexample_stronglySparseApprox_eq (le_refl 1)]
      exact Set.mem_iUnion.mpr ⟨0, Submodule.mem_span_singleton.mpr ⟨1, by simp⟩⟩
    rw [← hN, shearReachCounterexample.stronglySparseApprox_zero 1, Set.mem_singleton_iff] at hv1
    have h01 : (1 : ℝ) = 0 := congrFun hv1 1; norm_num at h01
  · exact counterexample_stronglySparseReach_not_stabilize N hpos hN
/-- The `1 × 1` pure unit-delay system `Σ = (0, 1, 1, 0)` attaining `d_1 = ν_2 = 1`. -/
def unitDelayCounterexample : LinearSystem 1 1 1 where
  A := 0; B := 1; C := 1; D := 0
/-- `unitDelayCounterexample` is left `1`-sparse invertible. -/
theorem unitDelayCounterexample_isLeftSparseInvertible :
    unitDelayCounterexample.IsLeftSparseInvertible 1 := by
  rw [unitDelayCounterexample.isLeftSparseInvertible_of_le_iff_isLeftInvertible (le_refl 1),
    unitDelayCounterexample.isLeftInvertible_iff_eq_zero]
  intro u hu; ext k j; simpa [unitDelayCounterexample] using congrFun (congrFun hu (k + 1)) j
/-- For every `k > 0`, `weaklySparseApprox 2 k = {0}` on `unitDelayCounterexample`. -/
theorem unitDelayCounterexample_weaklySparseApprox_pos {k : ℕ} (hk : 0 < k) :
    unitDelayCounterexample.weaklySparseApprox 2 k = {0} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr (unitDelayCounterexample.zero_mem_weaklySparseApprox 2 k))
  intro x hx
  obtain ⟨w, _, heq⟩ := (unitDelayCounterexample.mem_weaklySparseApprox_iff).mp
    (unitDelayCounterexample.antitone_weaklySparseApprox 2 hk hx)
  have hx0 : x 0 = 0 := by
    simpa [unitDelayCounterexample, Matrix.mulVec, dotProduct] using (congrFun heq (0, 0)).symm
  rw [Set.mem_singleton_iff]; ext i; fin_cases i; exact hx0
/-- On `unitDelayCounterexample`, the weak `2`-sparse observability index equals `1`. -/
theorem unitDelayCounterexample_weakSparseObsIndex :
    unitDelayCounterexample.weakSparseObsIndex 2 = 1 := by
  have hle : unitDelayCounterexample.weakSparseObsIndex 2 ≤ 1 := by
    refine unitDelayCounterexample.weakSparseObsIndex_le ?_
    rw [unitDelayCounterexample_weaklySparseApprox_pos Nat.one_pos,
      unitDelayCounterexample_weaklySparseApprox_pos (by omega)]
  have hne0 : unitDelayCounterexample.weakSparseObsIndex 2 ≠ 0 := by
    intro h0; have hspec := (unitDelayCounterexample.weakSparseObsIndex_spec 2).1
    rw [h0, unitDelayCounterexample.weaklySparseApprox_zero 2,
      unitDelayCounterexample_weaklySparseApprox_pos Nat.one_pos] at hspec
    have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ (Set.univ : Set (Fin 1 → ℝ)) := Set.mem_univ _
    rw [hspec, Set.mem_singleton_iff] at hmem
    have h10 : (1 : ℝ) = 0 := congrFun hmem 0; norm_num at h10
  omega
/-- `unitDelayCounterexample` is not `1`-sparse invertible with delay `0`. -/
theorem unitDelayCounterexample_not_delay_zero :
    ¬ unitDelayCounterexample.IsSparseInvertibleWithDelay 1 0 := by
  rw [LinearSystem.isSparseInvertibleWithDelay_iff]; intro h
  let S : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  have hrank := h S (fun _ ↦ by simp [S])
  have hzero_mat : unitDelayCounterexample.respSubmatrix S = 0 := by
    ext ⟨q, j⟩ r; simp [unitDelayCounterexample, Subsingleton.elim q 0, Subsingleton.elim r.1 0]
  rw [hzero_mat, Matrix.rank_zero] at hrank; simp [S] at hrank
/-- `unitDelayCounterexample` is `1`-sparse invertible with delay `1`. -/
theorem unitDelayCounterexample_delay_one :
    unitDelayCounterexample.IsSparseInvertibleWithDelay 1 1 := by
  obtain ⟨N, hNle, hN⟩ := (unitDelayCounterexample.isLeftSparseInvertible_iff_exists_delay_le 1).mp
    unitDelayCounterexample_isLeftSparseInvertible
  rw [unitDelayCounterexample_weakSparseObsIndex] at hNle
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact absurd hN unitDelayCounterexample_not_delay_zero
  · exact (by omega : N = 1) ▸ hN
/-- On `unitDelayCounterexample`, the inherent `1`-sparse delay equals `1`. -/
theorem unitDelayCounterexample_inherentSparseDelay :
    unitDelayCounterexample.inherentSparseDelay 1 = 1 := by
  have hle : unitDelayCounterexample.inherentSparseDelay 1 ≤ 1 :=
    unitDelayCounterexample.inherentSparseDelay_le unitDelayCounterexample_delay_one
  have hspec := unitDelayCounterexample.inherentSparseDelay_spec
    unitDelayCounterexample_isLeftSparseInvertible
  rcases Nat.eq_zero_or_pos (unitDelayCounterexample.inherentSparseDelay 1) with h0 | hpos
  · rw [h0] at hspec; exact absurd hspec unitDelayCounterexample_not_delay_zero
  · omega
/-- On `unitDelayCounterexample`, no delay `N < weakSparseObsIndex 2` satisfies
`IsSparseInvertibleWithDelay 1 N`, refuting the strict bound `N < ν_{2s}`. -/
theorem counterexample_not_exists_delay_lt_weakSparseObsIndex :
    ¬ ∃ N < unitDelayCounterexample.weakSparseObsIndex 2,
      unitDelayCounterexample.IsSparseInvertibleWithDelay 1 N := by
  rw [unitDelayCounterexample_weakSparseObsIndex]
  rintro ⟨N, hNlt, hN⟩; exact unitDelayCounterexample_not_delay_zero ((by omega : N = 0) ▸ hN)

end Papers.arxiv_2403_20294

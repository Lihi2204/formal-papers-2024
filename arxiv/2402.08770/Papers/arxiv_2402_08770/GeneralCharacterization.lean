module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Unitarily equivalent
   bilateral weighted shifts with operator weights", arXiv:2402.08770,
   https://arxiv.org/abs/2402.08770, DOI: https://doi.org/10.7494/OpMath.2024.44.5.651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08770.ShiftLemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Algebra.Spectrum.Basic
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# General Characterization of Unitary Equivalence of Bilateral Weighted Shifts

This module formalizes the general characterization of unitarily equivalent bilateral weighted
shifts with quasi-invertible operator weights on `ℓ²(ℤ, H)` over `ℂ`, together with its
consequences for uniqueness from a fixed column, unitary weights, doubly commuting weights,
unitaries of diagonal form, finite-dimensional normal commuting weights, and polar decompositions.

## Main declarations

* `shiftPow`: signed integer powers `T^{[k]}` (`T^k` for `k > 0`, `1` for `k = 0`, `(T†)^(-k)` for
  `k < 0`), together with action on single-coordinate vectors for bilateral weighted shifts.
* `colOp`: the `n`-th column operator `U_n x = U x^{(n)}` of an operator `U` on `l2Z H`, with
  isometry, pairwise orthogonality, completeness, and Hilbert-sum assembly from columns.
* `unitaryEquivalence_bilateralShift_iff_forward`, `unitaryEquivalence_bilateralShift_iff_backward`,
  `unitaryEquivalence_bilateralShift_iff`: general characterization of unitary equivalence of
  bilateral weighted shifts with quasi-invertible operator weights.
* `colOp_eq_of_comp_bilateralShift_eq_natCast`, `colOp_eq_of_comp_bilateralShift_eq_neg_natCast`,
  `eq_of_comp_bilateralShift_eq_of_colOp_eq`: explicit column formulas and uniqueness of an
  intertwining unitary from any single column.
* `isUnitarilyEquivalent_bilateralShift_of_mem_unitary`: all bilateral weighted shifts with
  unitary weights are unitarily equivalent.
* `unitaryEquivalence_bilateralShift_doublyCommuting_forward`,
  `unitaryEquivalence_bilateralShift_doublyCommuting_backward`,
  `unitaryEquivalence_bilateralShift_doublyCommuting_iff`: simplified characterization for doubly
  commuting weights.
* `unitaryEquivalence_bilateralShift_diagonalForm_iff`,
  `isUnitarilyEquivalent_modulus_of_isDiagonalForm`,
  `unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis`: characterization and necessary
  spectral condition for equivalence via a unitary of diagonal form, and the finite-dimensional
  normal commuting weights criterion.
* `comp_bilateralShift_eq_iff_modulus_and_polarFactor`: characterization of unitary intertwining
  via the modulus and polar factor.

## Source correspondence

Formalizes Section 3 (`unitary_equivalence.tex`, from the beginning of the section through the
polar-decomposition characterization of unitary equivalence) of `arXiv:2402.08770`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08770

open scoped InnerProduct InnerProductSpace ENNReal ComplexOrder lp
open ContinuousLinearMap

/-! ### Signed operator powers `shiftPow` -/

section ShiftPow

/-- Intertwining `U ∘L A = B ∘L U` extends to all nonnegative powers `A^n` and `B^n`. -/
theorem comp_pow_eq_pow_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B U : E →L[ℂ] E} (h : U ∘L A = B ∘L U) (n : ℕ) : U ∘L (A ^ n) = (B ^ n) ∘L U := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    calc U ∘L (A ^ (n + 1)) = (U ∘L A) ∘L (A ^ n) := by rw [pow_succ', mul_def, comp_assoc]
      _ = B ∘L (U ∘L (A ^ n)) := by rw [h, comp_assoc]
      _ = (B ∘L (B ^ n)) ∘L U := by rw [ih, comp_assoc]
      _ = (B ^ (n + 1)) ∘L U := by rw [← mul_def B (B ^ n), ← pow_succ']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Signed integer power `T^{[k]}`: `T^k` (`k > 0`), `1` (`k = 0`), `(T†)^(-k)` (`k < 0`). -/
noncomputable def shiftPow (T : E →L[ℂ] E) (k : ℤ) : E →L[ℂ] E :=
  if 0 < k then T ^ k.toNat else if k < 0 then (T†) ^ (-k).toNat else 1

/-- Definitional unfolding of `shiftPow`. -/
theorem shiftPow_def (T : E →L[ℂ] E) (k : ℤ) :
    shiftPow T k = if 0 < k then T ^ k.toNat else if k < 0 then (T†) ^ (-k).toNat else 1 := rfl

/-- Zero signed power `T^{[0]} = 1`. -/
@[simp] theorem shiftPow_zero (T : E →L[ℂ] E) : shiftPow T 0 = 1 := by simp [shiftPow_def]

/-- Positive signed power `T^{[k]} = T^k` for `0 < k`. -/
theorem shiftPow_pos (T : E →L[ℂ] E) {k : ℤ} (hk : 0 < k) :
    shiftPow T k = T ^ k.toNat := by rw [shiftPow_def, ite_eq_left]; exact hk

/-- Signed power at a natural number `n : ℤ` equals `T ^ n`. -/
@[simp] theorem shiftPow_natCast (T : E →L[ℂ] E) (n : ℕ) : shiftPow T (n : ℤ) = T ^ n := by
  rcases n with _ | n
  · simp
  · rw [shiftPow_pos T (by positivity), Int.toNat_natCast]

/-- Negative signed power `T^{[k]} = (T†)^(-k)` for `k < 0`. -/
theorem shiftPow_neg (T : E →L[ℂ] E) {k : ℤ} (hk : k < 0) :
    shiftPow T k = (T†) ^ (-k).toNat := by
  rw [shiftPow_def, ite_eq_right (not_lt.2 hk.le), ite_eq_left hk]

/-- Signed power at a negated natural number `-(n : ℤ)` equals `(T†) ^ n`. -/
@[simp] theorem shiftPow_neg_natCast (T : E →L[ℂ] E) (n : ℕ) :
    shiftPow T (-(n : ℤ)) = (T†) ^ n := by
  rcases n with _ | n
  · simp
  · rw [shiftPow_neg T (by omega), neg_neg, Int.toNat_natCast]

/-- Signed power `T^{[1]} = T`. -/
@[simp] theorem shiftPow_one (T : E →L[ℂ] E) : shiftPow T 1 = T := by
  simpa using shiftPow_natCast T 1

/-- Signed power `T^{[-1]} = T†`. -/
@[simp] theorem shiftPow_neg_one (T : E →L[ℂ] E) : shiftPow T (-1) = T† := by
  simpa using shiftPow_neg_natCast T 1

/-- Adjoint of `shiftPow T k` is `shiftPow T (-k)`. -/
@[simp] theorem shiftPow_adjoint (T : E →L[ℂ] E) (k : ℤ) : (shiftPow T k)† = shiftPow T (-k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg, hk', shiftPow_natCast, shiftPow_neg_natCast]
    simp only [← star_eq_adjoint, star_pow, star_star]
  · simp only [shiftPow_zero, neg_zero, ← star_eq_adjoint, star_one]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [shiftPow_natCast, shiftPow_neg_natCast]; simp only [← star_eq_adjoint, star_pow]

/-- Signed power of `T†` at `k` equals `shiftPow T (-k)`. -/
theorem shiftPow_adjoint_op (T : E →L[ℂ] E) (k : ℤ) : shiftPow (T†) k = shiftPow T (-k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg, hk', shiftPow_neg_natCast, shiftPow_natCast, adjoint_adjoint]
  · simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [shiftPow_natCast, shiftPow_neg_natCast]

/-- Unitary intertwining preserves `shiftPow`. -/
theorem comp_shiftPow_eq_shiftPow_comp_of_mem_unitary {U T S : E →L[ℂ] E}
    (hU : U ∈ unitary (E →L[ℂ] E)) (h : U ∘L S = T ∘L U) (k : ℤ) :
    U ∘L shiftPow S k = shiftPow T k ∘L U := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hk', shiftPow_neg_natCast, shiftPow_neg_natCast]
    exact comp_pow_eq_pow_comp (comp_adjoint_eq_adjoint_comp_of_mem_unitary hU h) (n + 1)
  · simp [one_def]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [shiftPow_natCast, shiftPow_natCast]; exact comp_pow_eq_pow_comp h n

section BilateralShiftPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Action of a nonnegative signed power of a bilateral weighted shift on a singleton. -/
theorem shiftPow_bilateralShift_natCast_single (T : ℤ → H →L[ℂ] H) (hT : IsUniformlyBounded T)
    (n : ℕ) (j : ℤ) (x : H) :
    shiftPow (bilateralShift T hT) (n : ℤ) (lp.single 2 j x) =
      lp.single 2 (j + n) (posProd T j n x) := by rw [shiftPow_natCast, bilateralShift_pow_single]

/-- Action of a nonpositive signed power of a bilateral weighted shift on a singleton. -/
theorem shiftPow_bilateralShift_neg_natCast_single (T : ℤ → H →L[ℂ] H) (hT : IsUniformlyBounded T)
    (n : ℕ) (j : ℤ) (x : H) :
    shiftPow (bilateralShift T hT) (-(n : ℤ)) (lp.single 2 j x) =
      lp.single 2 (j - n) (((posProd T (j - n) n)†) x) := by
  rw [shiftPow_neg_natCast, bilateralShift_adjoint_pow_single]

/-- Unified action of `shiftPow (bilateralShift T hT) k` on `lp.single 2 j x`. -/
theorem shiftPow_bilateralShift_single (T : ℤ → H →L[ℂ] H) (hT : IsUniformlyBounded T)
    (k j : ℤ) (x : H) :
    shiftPow (bilateralShift T hT) k (lp.single 2 j x) =
      if 0 < k then lp.single 2 (j + k) (posProd T j k.toNat x)
      else if k < 0 then lp.single 2 (j + k) (((posProd T (j + k) (-k).toNat)†) x)
      else lp.single 2 j x := by
  split_ifs with hk1 hk2
  · rw [shiftPow_pos _ hk1, bilateralShift_pow_single, Int.toNat_of_nonneg hk1.le]
  · rw [shiftPow_neg _ hk2, bilateralShift_adjoint_pow_single, Int.toNat_of_nonneg (by omega)]
    have hsub : j - (-k) = j + k := by ring
    rw [hsub]
  · have hk0 : k = 0 := by omega
    subst hk0; simp [one_def]

end BilateralShiftPow

end ShiftPow

/-! ### Column operators and Hilbert-sum assembly -/

section ColumnOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `n`-th column operator `U_n x = U x^{(n)}` of an operator `U : l2Z H →L[ℂ] l2Z H`. -/
noncomputable def colOp (U : l2Z H →L[ℂ] l2Z H) (n : ℤ) : H →L[ℂ] l2Z H := U ∘L coordSingleZ n

/-- Evaluation of the column operator `colOp U n`. -/
@[simp] theorem colOp_apply (U : l2Z H →L[ℂ] l2Z H) (n : ℤ) (x : H) :
    colOp U n x = U (lp.single 2 n x) := rfl

/-- Matrix entry `(i, j)` in terms of `colOp U j`. -/
theorem matrixEntry_eq_coordProjZ_comp_colOp (U : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry U i j = coordProjZ i ∘L colOp U j := rfl

/-- Composing a column operator with `coordSingleZ` recovers the action of `U` on singletons. -/
theorem colOp_zero_eq (U : l2Z H →L[ℂ] l2Z H) : colOp U 0 = U ∘L coordSingleZ 0 := rfl

/-- For a diagonal operator `diagOp A hA`, composition with `coordSingleZ n` scales by `A n`. -/
@[simp] theorem diagOp_comp_coordSingleZ (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) (n : ℤ) :
    diagOp A hA ∘L coordSingleZ n = coordSingleZ n ∘L A n := by ext x; simp

/-- Composing `coordProjZ n` with `coordSingleZ n` yields the identity. -/
@[simp] theorem coordProjZ_comp_coordSingleZ (n : ℤ) :
    coordProjZ (H := H) n ∘L coordSingleZ n = 1 := by ext x; simp

private theorem diagOp_eq_one_of_eq {A : ℤ → H →L[ℂ] H} (hA : IsUniformlyBounded A)
    (h : ∀ i : ℤ, A i = 1) : diagOp A hA = 1 :=
  diagOp_one (H := H) ▸ diagOp_congr (funext h) _ _

private theorem diagOp_comp_eq {A B C : ℤ → H →L[ℂ] H} (hA : IsUniformlyBounded A)
    (hB : IsUniformlyBounded B) (hC : IsUniformlyBounded C)
    (h : ∀ i : ℤ, A i ∘L B i = C i) : diagOp A hA ∘L diagOp B hB = diagOp C hC :=
  (diagOp_comp A B hA hB).trans (diagOp_congr (funext h) _ _)

/-- Precomposition by an operator with dense range preserves the closure of the range. -/
theorem range_comp_topologicalClosure_eq_of_denseRange (A : H →L[ℂ] l2Z H) {B : H →L[ℂ] H}
    (hB : DenseRange B) : (A ∘L B).range.topologicalClosure = A.range.topologicalClosure := by
  refine le_antisymm (Submodule.topologicalClosure_mono ?_)
      (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
  · rintro _ ⟨x, rfl⟩; exact ⟨B x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (Set.range B) := by rw [hB.closure_range]; exact Set.mem_univ x
    have hmem := image_closure_subset_closure_image A.continuous (Set.mem_image_of_mem A hx)
    rw [← Set.range_comp] at hmem
    have hsub : Set.range (⇑A ∘ ⇑B) = ((A ∘L B).range : Set (l2Z H)) := by
      rw [LinearMap.coe_range]; ext y; simp
    rwa [hsub] at hmem

private theorem iSup_range_topologicalClosure_eq_of_denseRange_comp {A B : ℤ → H →L[ℂ] l2Z H}
    {C : ℤ → H →L[ℂ] H} (hC : ∀ i : ℤ, DenseRange (C i)) (h : ∀ i : ℤ, A i ∘L C i = B i) :
    (⨆ i : ℤ, (B i).range).topologicalClosure = (⨆ i : ℤ, (A i).range).topologicalClosure := by
  refine le_antisymm (Submodule.topologicalClosure_mono (iSup_mono fun i ↦ ?_))
    (Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (Submodule.isClosed_topologicalClosure _))
  · rw [← h i]; rintro _ ⟨x, rfl⟩; exact ⟨C i x, rfl⟩
  · have hle : (A i).range ≤ (B i).range.topologicalClosure := by
      rw [← h i, range_comp_topologicalClosure_eq_of_denseRange (A i) (hC i)]
      exact Submodule.le_topologicalClosure _
    exact hle.trans (Submodule.topologicalClosure_mono (le_iSup (fun j ↦ (B j).range) i))

section HilbertColumns

variable [CompleteSpace H]

/-- Every column operator of a unitary operator preserves norms. -/
theorem norm_colOp_apply {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (n : ℤ) (x : H) : ‖colOp U n x‖ = ‖x‖ := by
  rw [colOp_apply, norm_map_of_mem_unitary hU]
  simpa only [coordSingleZ_apply] using
    (AddMonoidHomClass.isometry_iff_norm (coordSingleZ (H := H) n)).1 (isometry_coordSingleZ n) x

/-- Every column operator of a unitary operator is an isometry. -/
theorem isometry_colOp_of_mem_unitary {U : l2Z H →L[ℂ] l2Z H}
    (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H)) (n : ℤ) : Isometry (colOp U n) :=
  (AddMonoidHomClass.isometry_iff_norm (colOp U n)).2 (norm_colOp_apply hU n)

/-- For a unitary operator `U`, `(colOp U n)† ∘L colOp U n = 1`. -/
theorem colOp_adjoint_colOp_of_mem_unitary {U : l2Z H →L[ℂ] l2Z H}
    (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H)) (n : ℤ) : (colOp U n)† ∘L colOp U n = 1 :=
  (colOp U n).isometry_iff_adjoint_comp_self.1 (isometry_colOp_of_mem_unitary hU n)

/-- Distinct columns of a unitary operator on `l2Z H` have orthogonal ranges. -/
theorem orthog_range_colOp_of_mem_unitary {U : l2Z H →L[ℂ] l2Z H}
    (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H)) {k m : ℤ} (hkm : k ≠ m) :
    (colOp U k).range ⟂ (colOp U m).range := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  change ⟪colOp U k x, colOp U m y⟫_ℂ = 0
  rw [colOp_apply, colOp_apply, inner_map_map_of_mem_unitary hU, lp.inner_single_left,
    lp.single_apply, Pi.single_eq_of_ne hkm, inner_zero_right]

/-- The closed linear span of the ranges of all columns of a unitary operator is `⊤`. -/
theorem iSup_range_colOp_topologicalClosure_eq_top {U : l2Z H →L[ℂ] l2Z H}
    (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H)) :
    (⨆ i : ℤ, (colOp U i).range).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; rintro y -
  have hU' := Unitary.mem_iff.1 hU; simp only [star_eq_adjoint, mul_def, one_def] at hU'
  have hU2 : U ∘L U† = 1 := hU'.2
  have hy : U ((U†) y) = y := congr($hU2 y)
  have hsum : HasSum (fun j : ℤ ↦ colOp U j (((U†) y) j)) y := by
    simpa only [colOp_apply, hy] using hasSum_apply_single U ((U†) y)
  exact mem_closure_of_tendsto hsum <| Filter.Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)

/-- Assemble a unitary operator `U` on `l2Z H` from a family of isometric column operators
`Ucol : ℤ → H →L[ℂ] l2Z H` with pairwise orthogonal ranges spanning a dense subspace. -/
theorem exists_unitary_of_colOp (Ucol : ℤ → H →L[ℂ] l2Z H) (hiso : ∀ n : ℤ, Isometry (Ucol n))
    (hortho : Pairwise fun k m : ℤ ↦ (Ucol k).range ⟂ (Ucol m).range)
    (hdense : (⨆ i : ℤ, (Ucol i).range).topologicalClosure = ⊤) :
    ∃ U ∈ unitary (l2Z H →L[ℂ] l2Z H), ∀ n : ℤ, colOp U n = Ucol n := by
  let V : ∀ _ : ℤ, H →ₗᵢ[ℂ] l2Z H := fun n ↦
    ⟨(Ucol n : H →ₗ[ℂ] l2Z H), (AddMonoidHomClass.isometry_iff_norm (Ucol n)).1 (hiso n)⟩
  have hVortho : OrthogonalFamily ℂ (fun _ : ℤ ↦ H) V := fun k m hkm x y ↦
    (hortho hkm).inner_eq (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ y)
  have hHS : IsHilbertSum ℂ (fun _ : ℤ ↦ H) V := IsHilbertSum.mk hVortho hdense.ge
  let e : l2Z H ≃ₗᵢ[ℂ] l2Z H := hHS.linearIsometryEquiv.symm
  refine ⟨(e : l2Z H →L[ℂ] l2Z H), (Unitary.linearIsometryEquiv.symm e).property, fun n ↦ ?_⟩
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change e (lp.single 2 n x) = V n x; exact hHS.linearIsometryEquiv_symm_apply_single x

end HilbertColumns

end ColumnOperators

/-! ### Auxiliary modulus, polar, spectral, and intertwining lemmas -/

private noncomputable abbrev Fz (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℤ) : l2Z H →L[ℂ] l2Z H :=
  ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H)

section IntertwiningHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem fz_comp_neg (k : ℤ) : Fz H k ∘L Fz H (-k) = 1 := by
  rw [Fz, Fz, ← mul_def, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- An invertible operator is quasi-invertible. -/
theorem isQuasiInvertible_of_isUnit {A : H →L[ℂ] H} (hA : IsUnit A) : IsQuasiInvertible A := by
  obtain ⟨u, rfl⟩ := hA
  have h1 : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ∘L (u : H →L[ℂ] H) = 1 := by
    rw [← mul_def, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : (u : H →L[ℂ] H) ∘L ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
    rw [← mul_def, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [isQuasiInvertible_iff_injective]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hx := congr($h1 x); have hy := congr($h1 y)
    simp only [comp_apply, one_apply_eq_self] at hx hy; rw [← hx, ← hy, hxy]
  · have hinv : (((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)†) ∘L ((u : H →L[ℂ] H)†) = 1 := by
      rw [← adjoint_comp, h2, adjoint_one]
    have hx := congr($hinv x); have hy := congr($hinv y)
    simp only [comp_apply, one_apply_eq_self] at hx hy; rw [← hx, ← hy, hxy]

/-- Powers of a quasi-invertible operator are quasi-invertible. -/
theorem IsQuasiInvertible.pow {A : H →L[ℂ] H} (hA : IsQuasiInvertible A) (n : ℕ) :
    IsQuasiInvertible (A ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, one_def] using isQuasiInvertible_id
  | succ n ih => simpa only [pow_succ, mul_def] using ih.comp hA

/-- Unitarily equivalent operators have equal complex spectra. -/
theorem IsUnitarilyEquivalent.spectrum_eq {A B : H →L[ℂ] H} (h : IsUnitarilyEquivalent A B) :
    spectrum ℂ B = spectrum ℂ A := by
  obtain ⟨U, hU, hUBA⟩ := h; let u : (H →L[ℂ] H)ˣ := Unitary.toUnits ⟨U, hU⟩
  have hU' := Unitary.mem_iff.1 hU; simp only [star_eq_adjoint, mul_def, one_def] at hU'
  have huinv : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = U† := by
    change (star (⟨U, hU⟩ : unitary (H →L[ℂ] H))).val = U†; rw [Unitary.coe_star, star_eq_adjoint]
  have hconj : (u : H →L[ℂ] H) * B * ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = A := by
    change U * B * ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = A
    rw [huinv, mul_def, mul_def, hUBA, comp_assoc, hU'.2, comp_id]
  rw [← hconj]; exact (spectrum.units_conjugate (R := ℂ) (a := B) (u := u)).symm

/-- A normal operator has the same modulus as its adjoint. -/
theorem modulus_adjoint_eq_modulus_of_isStarNormal {A : H →L[ℂ] H} (hA : IsStarNormal A) :
    (A†).modulus = A.modulus := by
  refine (eq_modulus_iff.2 ⟨A.isPositive_modulus, ?_⟩).symm
  rw [modulus_comp_modulus, adjoint_adjoint]
  have hc : Commute (star A) A := hA.star_comm_self
  rw [Commute, SemiconjBy, star_eq_adjoint, mul_def, mul_def] at hc; exact hc

/-- If `‖A v‖ = ‖B (U v)‖` for a unitary `U`, then `U ∘L A.modulus = B.modulus ∘L U`. -/
theorem unitary_comp_modulus_eq_of_norm_eq {U A B : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hnorm : ∀ v : H, ‖A v‖ = ‖B (U v)‖) :
    U ∘L A.modulus = B.modulus ∘L U := by
  let e : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have hgram : A† ∘L A = (B ∘L U)† ∘L (B ∘L U) :=
    adjoint_comp_self_eq_adjoint_comp_self_iff.2 fun v ↦ hnorm v
  have hmod : A.modulus = (B ∘L (e : H →L[ℂ] H)).modulus :=
    eq_modulus_iff.2 ⟨A.isPositive_modulus, (modulus_comp_modulus A).trans hgram⟩
  have hconj := ContinuousLinearMap.modulus_conj (E' := H) (F' := H)
    (LinearIsometryEquiv.refl ℂ H) e.symm B
  rw [LinearIsometryEquiv.symm_symm] at hconj
  have hleft : (LinearIsometryEquiv.refl ℂ H : H →L[ℂ] H) ∘L B ∘L (e : H →L[ℂ] H) =
      B ∘L (e : H →L[ℂ] H) := by ext x; simp
  have he_val : (e : H →L[ℂ] H) = U := rfl
  have he_symm : (e.symm : H →L[ℂ] H) = U† := by
    rw [← LinearIsometryEquiv.adjoint_eq_symm, he_val]
  rw [hleft] at hconj; rw [hconj, he_val, he_symm] at hmod
  have hU' := Unitary.mem_iff.1 hU; simp only [star_eq_adjoint, mul_def, one_def] at hU'
  rw [hmod, ← comp_assoc, hU'.2, id_comp]

private theorem polarFactor_comp_adjoint_self (A : H →L[ℂ] H) :
    A.polarFactor ∘L A† = (A†).modulus := by
  have h : A.polarFactor = ((A†).polarFactor)† := by rw [polarFactor_adjoint, adjoint_adjoint]
  rw [h, (A†).adjoint_polarFactor_comp]

private theorem posProd_mem_unitary {S : ℤ → H →L[ℂ] H}
    (hS : ∀ i : ℤ, S i ∈ unitary (H →L[ℂ] H)) (j : ℤ) (n : ℕ) :
    posProd S j n ∈ unitary (H →L[ℂ] H) := by
  induction n with
  | zero => rw [posProd_zero]; exact one_mem _
  | succ n ih => rw [posProd_succ, ← mul_def]; exact (unitary (H →L[ℂ] H)).mul_mem (hS _) ih

private theorem posProd_modulus_intertwining_all {S T : ℤ → H →L[ℂ] H}
    (hT : IsUniformlyBounded T) {U₀ : H →L[ℂ] l2Z H}
    (hPos : ∀ n : ℕ, 1 ≤ n → U₀ ∘L (posProd S 0 n).modulus =
      diagOp (fun i ↦ (posProd T i n).modulus) (posProd_isUniformlyBounded hT n).modulus ∘L U₀)
    (n : ℕ) : U₀ ∘L (posProd S 0 n).modulus =
      diagOp (fun i ↦ (posProd T i n).modulus)
        (posProd_isUniformlyBounded hT n).modulus ∘L U₀ := by
  rcases n with _ | n
  · have h1 : (1 : H →L[ℂ] H).modulus = 1 := isPositive_one.modulus_eq
    rw [posProd_zero, h1, diagOp_eq_one_of_eq _ (fun i ↦ by rw [posProd_zero, h1])]
    simp only [one_def, comp_id, id_comp]
  · exact hPos (n + 1) (Nat.succ_pos n)

private theorem adjoint_posProd_modulus_intertwining_all {S T : ℤ → H →L[ℂ] H}
    (hT : IsUniformlyBounded T) {U₀ : H →L[ℂ] l2Z H}
    (hNeg : ∀ n : ℕ, 1 ≤ n → U₀ ∘L ((posProd S (-n) n)†).modulus =
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀) (n : ℕ) :
    U₀ ∘L ((posProd S (-n) n)†).modulus = diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀ := by
  rcases n with _ | n
  · have h1 : (1 : H →L[ℂ] H).modulus = 1 := isPositive_one.modulus_eq
    rw [Nat.cast_zero, neg_zero, posProd_zero, adjoint_one, h1,
      diagOp_eq_one_of_eq _ (fun i ↦ by rw [posProd_zero, adjoint_one, h1])]
    simp only [one_def, comp_id, id_comp]
  · exact hNeg (n + 1) (Nat.succ_pos n)

private theorem wandering_and_span_of_shiftPow_eq
    {T : ℤ → H →L[ℂ] H} (hT : IsUniformlyBounded T) {U₀ : H →L[ℂ] l2Z H} (p : ℤ)
    (hcol_rel : ∀ k : ℤ, ∃ B : H →L[ℂ] H, IsQuasiInvertible B ∧
      shiftPow (bilateralShift T hT) k ∘L U₀ = coordSingleZ (p + k) ∘L B) :
    (∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L U₀).range ⟂
      (shiftPow (bilateralShift T hT) m ∘L U₀).range) ∧
      (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤ := by
  refine ⟨fun k m hkm ↦ ?_, ?_⟩
  · obtain ⟨Bk, _, hk⟩ := hcol_rel k; obtain ⟨Bm, _, hm⟩ := hcol_rel m
    rw [hk, hm, Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hne : p + k ≠ p + m := fun h ↦ hkm (by omega)
    change ⟪coordSingleZ (p + k) (Bk x), coordSingleZ (p + m) (Bm y)⟫_ℂ = 0
    rw [coordSingleZ_apply, coordSingleZ_apply, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne hne, inner_zero_right]
  · rw [eq_top_iff]; rintro y -
    have hmem : ∀ j : ℤ, lp.single 2 j (y j) ∈
        (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure := by
      intro j; obtain ⟨B, hB, hrel⟩ := hcol_rel (j - p)
      have hpj : p + (j - p) = j := by ring
      have hsing : coordSingleZ j (y j) ∈ (coordSingleZ (H := H) (p + (j - p))).range :=
        ⟨y j, congrArg (fun k ↦ coordSingleZ k (y j)) hpj⟩
      have hsub : (coordSingleZ (H := H) (p + (j - p))).range ≤
          (shiftPow (bilateralShift T hT) (j - p) ∘L U₀).range.topologicalClosure := by
        rw [hrel, range_comp_topologicalClosure_eq_of_denseRange _ hB.denseRange]
        exact Submodule.le_topologicalClosure _
      exact (Submodule.topologicalClosure_mono
        (le_iSup (fun i ↦ (shiftPow (bilateralShift T hT) i ∘L U₀).range) (j - p)))
        (hsub hsing)
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (lp.hasSum_single ENNReal.ofNat_ne_top y)
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦ hmem j)

/-- If `U` is unitary and intertwines `S` and `T`, then `colOp U 0` intertwines
`(posProd S 0 n).modulus` and `D[(|posProd T i n|)_{i ∈ ℤ}]`. -/
theorem colOp_zero_comp_posProd_modulus {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T}
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (n : ℕ) :
    colOp U 0 ∘L (posProd S 0 n).modulus = diagOp (fun i ↦ (posProd T i n).modulus)
        (posProd_isUniformlyBounded hT n).modulus ∘L colOp U 0 := by
  have hmod := comp_modulus_eq_modulus_comp_of_mem_unitary hU (comp_pow_eq_pow_comp hUST n)
  rw [bilateralShift_pow_modulus, bilateralShift_pow_modulus] at hmod
  simpa only [comp_assoc, diagOp_comp_coordSingleZ, colOp_zero_eq] using
    congrArg (fun M ↦ M ∘L coordSingleZ 0) hmod

/-- If `U` is unitary and intertwines `S` and `T`, then `colOp U 0` intertwines
`((posProd S (-n) n)†).modulus` and `D[(|(posProd T (i - n) n)†|)_{i ∈ ℤ}]`. -/
theorem colOp_zero_comp_adjoint_posProd_modulus {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T}
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (n : ℕ) :
    colOp U 0 ∘L ((posProd S (-n) n)†).modulus =
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L colOp U 0 := by
  have hpow := comp_pow_eq_pow_comp (comp_adjoint_eq_adjoint_comp_of_mem_unitary hU hUST) n
  have hmod := comp_modulus_eq_modulus_comp_of_mem_unitary hU hpow
  rw [bilateralShift_adjoint_pow_modulus, bilateralShift_adjoint_pow_modulus] at hmod
  simpa only [comp_assoc, diagOp_comp_coordSingleZ, zero_sub, colOp_zero_eq] using
    congrArg (fun M ↦ M ∘L coordSingleZ 0) hmod

/-- Intertwining identity
`colOp U n ∘L posProd S 0 n = shiftPow (bilateralShift T hT) n ∘L colOp U 0` for `n : ℕ`. -/
theorem colOp_comp_posProd_eq {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T}
    {U : l2Z H →L[ℂ] l2Z H} (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U)
    (n : ℕ) : colOp U n ∘L posProd S 0 n = shiftPow (bilateralShift T hT) n ∘L colOp U 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hpow := congr($(comp_pow_eq_pow_comp hUST n) (lp.single 2 0 x))
  simp only [comp_apply, bilateralShift_pow_single, zero_add] at hpow
  rw [comp_apply, comp_apply, colOp_apply, colOp_apply, shiftPow_natCast]; exact hpow

/-- Intertwining identity
`colOp U (-n) ∘L (posProd S (-n) n)† = shiftPow (bilateralShift T hT) (-n) ∘L colOp U 0`
for `n : ℕ`. -/
theorem colOp_comp_adjoint_posProd_eq {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T}
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (n : ℕ) :
    colOp U (-n) ∘L (posProd S (-n) n)† = shiftPow (bilateralShift T hT) (-n) ∘L colOp U 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hadj := comp_adjoint_eq_adjoint_comp_of_mem_unitary hU hUST
  have hpow := congr($(comp_pow_eq_pow_comp hadj n) (lp.single 2 0 x))
  simp only [comp_apply, bilateralShift_adjoint_pow_single, zero_sub] at hpow
  rw [comp_apply, comp_apply, colOp_apply, colOp_apply, shiftPow_neg_natCast]; exact hpow

end IntertwiningHelpers

/-! ### Main characterization theorem and uniqueness from a fixed column -/

section GeneralCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit column formula for `n ≥ 0` when a unitary `U` intertwines `bilateralShift S hS` and
`bilateralShift T hT` with quasi-invertible weights on `S`. -/
theorem colOp_eq_of_comp_bilateralShift_eq_natCast {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T} (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (n : ℕ) :
    colOp U n =
      ((unweightedShiftUnit H ^ (n : ℤ) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        diagOp (fun i ↦ (posProd T i n).polarFactor)
          (isUniformlyBounded_polarFactor fun i ↦ posProd T i n) ∘L
        colOp U 0 ∘L ((posProd S 0 n).polarFactor)† := by
  let hD_ub := isUniformlyBounded_polarFactor fun i ↦ posProd T i n
  have hdiag : Fz H n ∘L (diagOp (fun i ↦ (posProd T i n).polarFactor) hD_ub ∘L
      diagOp (fun i ↦ (posProd T i n).modulus) (posProd_isUniformlyBounded hT n).modulus) =
      shiftPow (bilateralShift T hT) n := by
    rw [diagOp_comp_eq _ _ (posProd_isUniformlyBounded hT n)
        (fun i ↦ (posProd T i n).polarFactor_comp_modulus),
      ← bilateralShift_pow_eq_zpow_comp_diagOp, shiftPow_natCast]
  have hcomp : (Fz H n ∘L diagOp (fun i ↦ (posProd T i n).polarFactor) hD_ub ∘L
        colOp U 0 ∘L ((posProd S 0 n).polarFactor)†) ∘L posProd S 0 n =
      colOp U n ∘L posProd S 0 n := by
    rw [comp_assoc, comp_assoc, comp_assoc, (posProd S 0 n).adjoint_polarFactor_comp,
      colOp_zero_comp_posProd_modulus hU hUST n, ← comp_assoc _ _ (colOp U 0),
      ← comp_assoc (Fz H n) _ (colOp U 0), hdiag, ← colOp_comp_posProd_eq hUST n]
  exact ((posProd_isQuasiInvertible hqS 0 n).eq_of_comp_eq hcomp).symm

/-- Explicit column formula for `-n` (`n : ℕ`) when a unitary `U` intertwines `bilateralShift S hS`
and `bilateralShift T hT` with quasi-invertible weights on `S`. -/
theorem colOp_eq_of_comp_bilateralShift_eq_neg_natCast {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T} (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (n : ℕ) :
    colOp U (-n) =
      ((unweightedShiftUnit H ^ (-(n : ℤ)) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
        diagOp (fun i ↦ ((posProd T (i - n) n).polarFactor)†)
          (isUniformlyBounded_polarFactor fun i ↦ posProd T (i - n) n).adjoint ∘L
        colOp U 0 ∘L (posProd S (-n) n).polarFactor := by
  let hD_ub := (isUniformlyBounded_polarFactor fun i ↦ posProd T (i - n) n).adjoint
  let hM_ub := ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus
  have hdiag : Fz H (-n) ∘L (diagOp (fun i ↦ ((posProd T (i - n) n).polarFactor)†) hD_ub ∘L
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus) hM_ub) =
      shiftPow (bilateralShift T hT) (-n) := by
    rw [diagOp_comp_eq _ _ ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint
        (fun i ↦ by rw [← (posProd T (i - n) n).polarFactor_adjoint,
          ((posProd T (i - n) n)†).polarFactor_comp_modulus]),
      ← bilateralShift_adjoint_pow_eq_zpow_comp_diagOp, shiftPow_neg_natCast]
  have hcomp : (Fz H (-n) ∘L diagOp (fun i ↦ ((posProd T (i - n) n).polarFactor)†) hD_ub ∘L
        colOp U 0 ∘L (posProd S (-n) n).polarFactor) ∘L (posProd S (-n) n)† =
      colOp U (-n) ∘L (posProd S (-n) n)† := by
    rw [comp_assoc, comp_assoc, comp_assoc, polarFactor_comp_adjoint_self,
      colOp_zero_comp_adjoint_posProd_modulus hU hUST n, ← comp_assoc _ _ (colOp U 0),
      ← comp_assoc (Fz H (-n)) _ (colOp U 0), hdiag, ← colOp_comp_adjoint_posProd_eq hU hUST n]
  exact ((posProd_isQuasiInvertible hqS (-n) n).adjoint.eq_of_comp_eq hcomp).symm

/-- Matrix entry `(i + n, n)` in terms of column `0` for `n : ℕ`. -/
theorem matrixEntry_eq_of_comp_bilateralShift_eq_natCast {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T} (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (i : ℤ) (n : ℕ) :
    matrixEntry U (i + n) n =
      (posProd T i n).polarFactor ∘L matrixEntry U i 0 ∘L ((posProd S 0 n).polarFactor)† := by
  ext x
  have hcol := congrArg (fun M : H →L[ℂ] l2Z H ↦ (M x) (i + n))
    (colOp_eq_of_comp_bilateralShift_eq_natCast hqS hU hUST n)
  simpa only [matrixEntry_apply, colOp_apply, comp_apply, unweightedShift_zpow_apply,
    add_sub_cancel_right, diagOp_apply] using hcol

/-- Matrix entry `(i - n, -n)` in terms of column `0` for `n : ℕ`. -/
theorem matrixEntry_eq_of_comp_bilateralShift_eq_neg_natCast {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T} (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) (i : ℤ) (n : ℕ) :
    matrixEntry U (i - n) (-n) =
      ((posProd T (i - n) n).polarFactor)† ∘L matrixEntry U i 0 ∘L
        (posProd S (-n) n).polarFactor := by
  ext x
  have hcol := congrArg (fun M : H →L[ℂ] l2Z H ↦ (M x) (i - n))
    (colOp_eq_of_comp_bilateralShift_eq_neg_natCast hqS hU hUST n)
  simpa only [matrixEntry_apply, colOp_apply, comp_apply, unweightedShift_zpow_apply,
    sub_neg_eq_add, sub_add_cancel, diagOp_apply] using hcol

/-- Uniqueness of an intertwining unitary from any fixed column `k : ℤ`. -/
theorem eq_of_comp_bilateralShift_eq_of_colOp_eq {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T} (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U U' : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hU' : U' ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U)
    (hU'ST : U' ∘L bilateralShift S hS = bilateralShift T hT ∘L U')
    (k : ℤ) (hcol : colOp U k = colOp U' k) : U = U' := by
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun j ↦ ?_
  change colOp U j = colOp U' j
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · let n : ℕ := (k - j).toNat; have hkn : k - (n : ℤ) = j := by omega
    refine (posProd_isQuasiInvertible hqS j n).adjoint.eq_of_comp_eq
      (ContinuousLinearMap.ext fun x ↦ ?_)
    have h1 := congr($(comp_shiftPow_eq_shiftPow_comp_of_mem_unitary hU hUST (-(n : ℤ)))
      (lp.single 2 k x))
    have h2 := congr($(comp_shiftPow_eq_shiftPow_comp_of_mem_unitary hU' hU'ST (-(n : ℤ)))
      (lp.single 2 k x))
    simp only [comp_apply, shiftPow_bilateralShift_neg_natCast_single, hkn] at h1 h2
    exact h1.trans ((congrArg _ (congr($hcol x))).trans h2.symm)
  · exact hcol
  · let n : ℕ := (j - k).toNat; have hkn : k + (n : ℤ) = j := by omega
    refine (posProd_isQuasiInvertible hqS k n).eq_of_comp_eq (ContinuousLinearMap.ext fun x ↦ ?_)
    have h1 := congr($(comp_shiftPow_eq_shiftPow_comp_of_mem_unitary hU hUST (n : ℤ))
      (lp.single 2 k x))
    have h2 := congr($(comp_shiftPow_eq_shiftPow_comp_of_mem_unitary hU' hU'ST (n : ℤ))
      (lp.single 2 k x))
    simp only [comp_apply, shiftPow_bilateralShift_natCast_single, hkn] at h1 h2
    exact h1.trans ((congrArg _ (congr($hcol x))).trans h2.symm)

/-- Uniqueness of an intertwining unitary from its zeroth column `colOp U 0`. -/
theorem eq_of_comp_bilateralShift_eq_of_colOp_zero_eq {S T : ℤ → H →L[ℂ] H}
    {hS : IsUniformlyBounded S} {hT : IsUniformlyBounded T} (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U U' : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hU' : U' ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U)
    (hU'ST : U' ∘L bilateralShift S hS = bilateralShift T hT ∘L U')
    (hcol : colOp U 0 = colOp U' 0) : U = U' :=
  eq_of_comp_bilateralShift_eq_of_colOp_eq hqS hU hU' hUST hU'ST 0 hcol

/-- Forward direction of the general characterization of unitary equivalence of bilateral weighted
shifts with quasi-invertible weights (generalizing the paper statement by not requiring
quasi-invertibility of `T`). -/
theorem unitaryEquivalence_bilateralShift_iff_forward
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) {U : l2Z H →L[ℂ] l2Z H}
    (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) :
    Isometry (colOp U 0) ∧
      (∀ n : ℕ, 1 ≤ n → colOp U 0 ∘L (posProd S 0 n).modulus =
        diagOp (fun i ↦ (posProd T i n).modulus)
          (posProd_isUniformlyBounded hT n).modulus ∘L colOp U 0) ∧
      (∀ n : ℕ, 1 ≤ n → colOp U 0 ∘L ((posProd S (-n) n)†).modulus =
        diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
          ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L colOp U 0) ∧
      (∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L colOp U 0).range ⟂
        (shiftPow (bilateralShift T hT) m ∘L colOp U 0).range) ∧
      (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L colOp U 0).range).topologicalClosure = ⊤ := by
  have hcol_rel : ∀ k : ℤ, ∃ B : H →L[ℂ] H, IsQuasiInvertible B ∧
      colOp U k ∘L B = shiftPow (bilateralShift T hT) k ∘L colOp U 0 := by
    intro k; rcases lt_trichotomy k 0 with hk | rfl | hk
    · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
      have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      exact ⟨(posProd S (-((n + 1 : ℕ) : ℤ)) (n + 1))†,
        (posProd_isQuasiInvertible hqS _ _).adjoint,
        hk' ▸ colOp_comp_adjoint_posProd_eq hU hUST (n + 1)⟩
    · exact ⟨1, isQuasiInvertible_id, by simp [one_def]⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      exact ⟨posProd S 0 n, posProd_isQuasiInvertible hqS 0 n, colOp_comp_posProd_eq hUST n⟩
  choose B hB hBeq using hcol_rel
  refine ⟨isometry_colOp_of_mem_unitary hU 0, fun n _ ↦ colOp_zero_comp_posProd_modulus hU hUST n,
    fun n _ ↦ colOp_zero_comp_adjoint_posProd_modulus hU hUST n, ?_, ?_⟩
  · intro k m hkm; rw [← hBeq k, ← hBeq m]
    exact (orthog_range_colOp_of_mem_unitary hU hkm).mono
      (by rintro _ ⟨x, rfl⟩; exact ⟨B k x, rfl⟩) (by rintro _ ⟨x, rfl⟩; exact ⟨B m x, rfl⟩)
  · exact (iSup_range_topologicalClosure_eq_of_denseRange_comp
      (fun i ↦ (hB i).denseRange) hBeq).trans (iSup_range_colOp_topologicalClosure_eq_top hU)

section BackwardConstruction

private noncomputable def constructedColPos (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H)
    (n : ℕ) : H →L[ℂ] l2Z H :=
  Fz H n ∘L diagOp (fun i ↦ (posProd T i n).polarFactor)
    (isUniformlyBounded_polarFactor fun i ↦ posProd T i n) ∘L U₀ ∘L ((posProd S 0 n).polarFactor)†

private noncomputable def constructedColNeg (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H)
    (n : ℕ) : H →L[ℂ] l2Z H :=
  Fz H (-n) ∘L diagOp (fun i ↦ ((posProd T (i - n) n).polarFactor)†)
    (isUniformlyBounded_polarFactor fun i ↦ posProd T (i - n) n).adjoint ∘L
    U₀ ∘L (posProd S (-n) n).polarFactor

private noncomputable def constructedCol (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H)
    (k : ℤ) : H →L[ℂ] l2Z H :=
  if 0 ≤ k then constructedColPos S T U₀ k.toNat else constructedColNeg S T U₀ (-k).toNat

private theorem constructedColPos_zero (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H) :
    constructedColPos S T U₀ 0 = U₀ := by
  have h1 : (1 : H →L[ℂ] H).polarFactor = 1 := polarFactor_eq_self_of_mem_unitary (one_mem _)
  rw [constructedColPos, Fz, Nat.cast_zero, zpow_zero, Units.val_one,
    diagOp_eq_one_of_eq _ (fun i ↦ by rw [posProd_zero, h1]), one_def, id_comp, id_comp,
    posProd_zero, h1, adjoint_one, one_def, comp_id]

private theorem constructedCol_natCast (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H) (n : ℕ) :
    constructedCol S T U₀ n = constructedColPos S T U₀ n := by
  rw [constructedCol, ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast]

private theorem constructedCol_neg_natCast (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H) (n : ℕ) :
    constructedCol S T U₀ (-(n : ℤ)) = constructedColNeg S T U₀ n := by
  rcases n with _ | n
  · have h1 : (1 : H →L[ℂ] H).polarFactor = 1 := polarFactor_eq_self_of_mem_unitary (one_mem _)
    have hneg0 : constructedColNeg S T U₀ 0 = U₀ := by
      rw [constructedColNeg, Fz, Nat.cast_zero, neg_zero, zpow_zero, Units.val_one,
        diagOp_eq_one_of_eq _ (fun i ↦ by rw [posProd_zero, h1, adjoint_one]),
        one_def, id_comp, id_comp, posProd_zero, h1, one_def, comp_id]
    rw [Nat.cast_zero, neg_zero, ← Nat.cast_zero, constructedCol_natCast, constructedColPos_zero,
      hneg0]
  · rw [constructedCol, ite_eq_right (by omega), neg_neg, Int.toNat_natCast]

private theorem constructedCol_zero (S T : ℤ → H →L[ℂ] H) (U₀ : H →L[ℂ] l2Z H) :
    constructedCol S T U₀ 0 = U₀ := by
  simpa only [Nat.cast_zero] using
    (constructedCol_natCast S T U₀ 0).trans (constructedColPos_zero S T U₀)

private theorem isometry_constructedColPos {S T : ℤ → H →L[ℂ] H} {U₀ : H →L[ℂ] l2Z H}
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i))
    (hU₀ : Isometry U₀) (n : ℕ) : Isometry (constructedColPos S T U₀ n) := by
  have hF := unweightedShiftUnit_zpow_mem_unitary (H := H) (n : ℤ)
  have hD : diagOp (fun i ↦ (posProd T i n).polarFactor)
      (isUniformlyBounded_polarFactor fun i ↦ posProd T i n) ∈ unitary (l2Z H →L[ℂ] l2Z H) :=
    (diagOp_mem_unitary_iff _ _).2 fun i ↦
      (posProd_isQuasiInvertible hqT i n).polarFactor_mem_unitary
  have hV : ((posProd S 0 n).polarFactor)† ∈ unitary (H →L[ℂ] H) := by
    simpa only [← star_eq_adjoint] using
      Unitary.star_mem (posProd_isQuasiInvertible hqS 0 n).polarFactor_mem_unitary
  refine (AddMonoidHomClass.isometry_iff_norm (constructedColPos S T U₀ n)).2 fun x ↦ ?_
  rw [constructedColPos, comp_apply, comp_apply, comp_apply, norm_map_of_mem_unitary hF,
    norm_map_of_mem_unitary hD, (AddMonoidHomClass.isometry_iff_norm U₀).1 hU₀,
    norm_map_of_mem_unitary hV]

private theorem isometry_constructedColNeg {S T : ℤ → H →L[ℂ] H} {U₀ : H →L[ℂ] l2Z H}
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i))
    (hU₀ : Isometry U₀) (n : ℕ) : Isometry (constructedColNeg S T U₀ n) := by
  have hF := unweightedShiftUnit_zpow_mem_unitary (H := H) (-(n : ℤ))
  have hD : diagOp (fun i ↦ ((posProd T (i - n) n).polarFactor)†)
      (isUniformlyBounded_polarFactor fun i ↦ posProd T (i - n) n).adjoint ∈
      unitary (l2Z H →L[ℂ] l2Z H) :=
    (diagOp_mem_unitary_iff _ _).2 fun i ↦ by
      simpa only [← star_eq_adjoint] using
        Unitary.star_mem (posProd_isQuasiInvertible hqT (i - n) n).polarFactor_mem_unitary
  have hV := (posProd_isQuasiInvertible hqS (-n) n).polarFactor_mem_unitary
  refine (AddMonoidHomClass.isometry_iff_norm (constructedColNeg S T U₀ n)).2 fun x ↦ ?_
  rw [constructedColNeg, comp_apply, comp_apply, comp_apply, norm_map_of_mem_unitary hF,
    norm_map_of_mem_unitary hD, (AddMonoidHomClass.isometry_iff_norm U₀).1 hU₀,
    norm_map_of_mem_unitary hV]

private theorem constructedColPos_comp_posProd {S T : ℤ → H →L[ℂ] H} (hT : IsUniformlyBounded T)
    {U₀ : H →L[ℂ] l2Z H}
    (hPos : ∀ n : ℕ, 1 ≤ n →
      U₀ ∘L (posProd S 0 n).modulus =
        diagOp (fun i ↦ (posProd T i n).modulus)
          (posProd_isUniformlyBounded hT n).modulus ∘L U₀) (n : ℕ) :
    constructedColPos S T U₀ n ∘L posProd S 0 n = shiftPow (bilateralShift T hT) n ∘L U₀ := by
  rw [constructedColPos, comp_assoc, comp_assoc, comp_assoc,
    (posProd S 0 n).adjoint_polarFactor_comp, posProd_modulus_intertwining_all hT hPos n,
    ← comp_assoc _ _ U₀, ← comp_assoc (Fz H n) _ U₀,
    diagOp_comp_eq _ _ (posProd_isUniformlyBounded hT n)
      (fun i ↦ (posProd T i n).polarFactor_comp_modulus),
    ← bilateralShift_pow_eq_zpow_comp_diagOp T hT n, shiftPow_natCast]

private theorem constructedColNeg_comp_adjoint_posProd {S T : ℤ → H →L[ℂ] H}
    (hT : IsUniformlyBounded T) {U₀ : H →L[ℂ] l2Z H}
    (hNeg : ∀ n : ℕ, 1 ≤ n →
      U₀ ∘L ((posProd S (-n) n)†).modulus =
        diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
          ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀)
    (n : ℕ) :
    constructedColNeg S T U₀ n ∘L (posProd S (-n) n)† =
      shiftPow (bilateralShift T hT) (-n) ∘L U₀ := by
  rw [constructedColNeg, comp_assoc, comp_assoc, comp_assoc, polarFactor_comp_adjoint_self,
    adjoint_posProd_modulus_intertwining_all hT hNeg n, ← comp_assoc _ _ U₀,
    ← comp_assoc (Fz H (-n)) _ U₀,
    diagOp_comp_eq _ _ ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint
      (fun i ↦ by rw [← (posProd T (i - n) n).polarFactor_adjoint,
        ((posProd T (i - n) n)†).polarFactor_comp_modulus]),
    ← bilateralShift_adjoint_pow_eq_zpow_comp_diagOp T hT n, shiftPow_neg_natCast]

private theorem constructedColNeg_adjoint_comp_adjoint_pow {S T : ℤ → H →L[ℂ] H}
    (hT : IsUniformlyBounded T) {U₀ : H →L[ℂ] l2Z H}
    (hNeg : ∀ n : ℕ, 1 ≤ n →
      U₀ ∘L ((posProd S (-n) n)†).modulus =
        diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
          ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀)
    (n : ℕ) :
    (constructedColNeg S T U₀ n)† ∘L ((bilateralShift T hT)† ^ n) =
      (posProd S (-n) n)† ∘L U₀† := by
  let hM_ub := ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus
  have hNegAdj : ((posProd S (-n) n)†).modulus ∘L U₀† =
      U₀† ∘L diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus) hM_ub := by
    have h := congrArg ContinuousLinearMap.adjoint
      (adjoint_posProd_modulus_intertwining_all hT hNeg n)
    rw [adjoint_comp, adjoint_comp, adjoint_modulus, diagOp_adjoint] at h
    exact h.trans (congrArg (U₀† ∘L ·) (diagOp_congr (funext fun i ↦ adjoint_modulus _) _ _))
  have hF : (Fz H (-n))† = Fz H n := by rw [Fz, Fz, unweightedShift_zpow_adjoint, neg_neg]
  have hFz : ((unweightedShiftUnit H ^ (-(n : ℤ)) : (l2Z H →L[ℂ] l2Z H)ˣ) :
      l2Z H →L[ℂ] l2Z H) = Fz H (-n) := rfl
  rw [constructedColNeg, bilateralShift_adjoint_pow_eq_zpow_comp_diagOp T hT n, hFz,
    adjoint_comp, adjoint_comp, adjoint_comp, diagOp_adjoint, hF]
  simp only [comp_assoc]
  rw [← comp_assoc (Fz H n) (Fz H (-n)), fz_comp_neg, one_def, id_comp,
    diagOp_comp_eq _ _ hM_ub (fun i ↦ by rw [adjoint_adjoint, polarFactor_comp_adjoint_self]),
    ← hNegAdj, ← comp_assoc, ← (posProd S (-n) n).polarFactor_adjoint,
    ((posProd S (-n) n)†).polarFactor_comp_modulus]

end BackwardConstruction

/-- Strengthened backward direction of the general characterization: the constructed unitary `U`
intertwining `S` and `T` has `colOp U 0 = U₀`. -/
theorem exists_unitary_comp_bilateralShift_eq_and_colOp_zero_eq
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i))
    {U₀ : H →L[ℂ] l2Z H} (hU₀ : Isometry U₀)
    (hPos : ∀ n : ℕ, 1 ≤ n → U₀ ∘L (posProd S 0 n).modulus =
      diagOp (fun i ↦ (posProd T i n).modulus) (posProd_isUniformlyBounded hT n).modulus ∘L U₀)
    (hNeg : ∀ n : ℕ, 1 ≤ n → U₀ ∘L ((posProd S (-n) n)†).modulus =
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀)
    (hWand : ∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L U₀).range ⟂
      (shiftPow (bilateralShift T hT) m ∘L U₀).range)
    (hSpan : (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤) :
    ∃ U ∈ unitary (l2Z H →L[ℂ] l2Z H),
      U ∘L bilateralShift S hS = bilateralShift T hT ∘L U ∧ colOp U 0 = U₀ := by
  let Ucol := constructedCol S T U₀
  have hcol_rel : ∀ k : ℤ, ∃ B : H →L[ℂ] H, IsQuasiInvertible B ∧
      Ucol k ∘L B = shiftPow (bilateralShift T hT) k ∘L U₀ := by
    intro k; rcases lt_trichotomy k 0 with hk | rfl | hk
    · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
      have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      refine ⟨(posProd S (-((n + 1 : ℕ) : ℤ)) (n + 1))†,
        (posProd_isQuasiInvertible hqS _ _).adjoint, ?_⟩
      dsimp only [Ucol]; rw [hk', constructedCol_neg_natCast]
      exact constructedColNeg_comp_adjoint_posProd hT hNeg (n + 1)
    · refine ⟨1, isQuasiInvertible_id, ?_⟩
      dsimp only [Ucol]; rw [constructedCol_zero, shiftPow_zero]
      simp only [one_def, id_comp, comp_id]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      refine ⟨posProd S 0 n, posProd_isQuasiInvertible hqS 0 n, ?_⟩
      dsimp only [Ucol]; rw [constructedCol_natCast]; exact constructedColPos_comp_posProd hT hPos n
  choose B hB hBeq using hcol_rel
  have hiso : ∀ k : ℤ, Isometry (Ucol k) := fun k ↦ by
    dsimp only [Ucol]; rw [constructedCol]; split_ifs
    · exact isometry_constructedColPos hqS hqT hU₀ _
    · exact isometry_constructedColNeg hqS hqT hU₀ _
  have hortho : Pairwise fun k m : ℤ ↦ (Ucol k).range ⟂ (Ucol m).range := fun k m hkm ↦ by
    have hsub : (Ucol k ∘L B k).range.topologicalClosure ⟂
        (Ucol m ∘L B m).range.topologicalClosure := by
      rw [hBeq k, hBeq m, Submodule.isOrtho_iff_le]
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rw [Submodule.orthogonal_closure]; exact hWand k m hkm
    exact hsub.mono
      (range_comp_topologicalClosure_eq_of_denseRange (Ucol k) (hB k).denseRange ▸
        Submodule.le_topologicalClosure _)
      (range_comp_topologicalClosure_eq_of_denseRange (Ucol m) (hB m).denseRange ▸
        Submodule.le_topologicalClosure _)
  have hdense : (⨆ i : ℤ, (Ucol i).range).topologicalClosure = ⊤ :=
    (iSup_range_topologicalClosure_eq_of_denseRange_comp
      (fun i ↦ (hB i).denseRange) hBeq).symm.trans hSpan
  obtain ⟨U, hU, hUcol⟩ := exists_unitary_of_colOp Ucol hiso hortho hdense
  refine ⟨U, hU, ?_, (hUcol 0).trans (constructedCol_zero S T U₀)⟩
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun k ↦ ContinuousLinearMap.ext fun x ↦ ?_
  change U (bilateralShift S hS (lp.single 2 k x)) = bilateralShift T hT (U (lp.single 2 k x))
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    have hk_eq : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    have hstep : -((m + 1 : ℕ) : ℤ) + 1 = -((m : ℕ) : ℤ) := by omega
    have hU_m : colOp U (-((m : ℕ) : ℤ)) = constructedColNeg S T U₀ m :=
      (hUcol _).trans (constructedCol_neg_natCast S T U₀ m)
    have hU_m1 : colOp U (-((m + 1 : ℕ) : ℤ)) = constructedColNeg S T U₀ (m + 1) :=
      (hUcol _).trans (constructedCol_neg_natCast S T U₀ (m + 1))
    have hqTm := IsQuasiInvertible.pow (isQuasiInvertible_bilateralShift T hT hqT).adjoint m
    have hcomp_pow : ((S (-((m : ℕ) : ℤ)))† ∘L (colOp U (-((m : ℕ) : ℤ)))†) ∘L
        ((bilateralShift T hT)† ^ m) =
        ((colOp U (-((m + 1 : ℕ) : ℤ)))† ∘L (bilateralShift T hT)†) ∘L
          ((bilateralShift T hT)† ^ m) := by
      rw [hU_m, comp_assoc, constructedColNeg_adjoint_comp_adjoint_pow hT hNeg m, ← comp_assoc,
        ← hstep, ← posProd_adjoint_succ_left S (-((m + 1 : ℕ) : ℤ)) m,
        ← constructedColNeg_adjoint_comp_adjoint_pow hT hNeg (m + 1), ← hU_m1, pow_succ', mul_def,
        comp_assoc]
    have hcol_eq : colOp U (-((m : ℕ) : ℤ)) ∘L S (-((m : ℕ) : ℤ)) =
        bilateralShift T hT ∘L colOp U (-((m + 1 : ℕ) : ℤ)) := by
      simpa only [adjoint_comp, adjoint_adjoint] using
        congrArg ContinuousLinearMap.adjoint (hqTm.eq_of_comp_eq hcomp_pow)
    rw [hk_eq, bilateralShift_single, hstep]; exact congr($hcol_eq x)
  · have hU1' : colOp U 1 = constructedColPos S T U₀ 1 :=
      (hUcol 1).trans (constructedCol_natCast S T U₀ 1)
    have hU0' : colOp U 0 = U₀ := (hUcol 0).trans (constructedCol_zero S T U₀)
    have hMod1 : U₀ ((S 1).modulus x) =
        diagOp (fun i ↦ (T (i + 1)).modulus) (hT.shift 1).modulus (U₀ x) := by
      simpa only [comp_apply, posProd_one, zero_add] using congr($(hPos 1 le_rfl) x)
    have hd1 : diagOp (fun i ↦ (posProd T i 1).polarFactor)
        (isUniformlyBounded_polarFactor fun i ↦ posProd T i 1) =
        diagOp (fun i ↦ (T (i + 1)).polarFactor) ((isUniformlyBounded_polarFactor T).shift 1) :=
      diagOp_congr (funext fun i ↦ by rw [posProd_one]) _ _
    have hpol1 : (((S 1).polarFactor)†) (S 1 x) = (S 1).modulus x :=
      congr($((S 1).adjoint_polarFactor_comp) x)
    have hdiag1 := diagOp_comp_eq ((isUniformlyBounded_polarFactor T).shift 1)
      (hT.shift 1).modulus (hT.shift 1) (fun i ↦ (T (i + 1)).polarFactor_comp_modulus)
    rw [bilateralShift_single, zero_add]
    change colOp U 1 (S 1 x) = bilateralShift T hT (colOp U 0 x)
    rw [congr($hU1' (S 1 x)), congr($hU0' x), constructedColPos, Fz, Nat.cast_one, zpow_one,
      unweightedShiftUnit_val, hd1, posProd_one, zero_add, comp_apply, comp_apply, comp_apply,
      hpol1, hMod1, ← comp_apply (diagOp _ _) (diagOp _ _), hdiag1,
      ← comp_apply (unweightedShift H) (diagOp (fun i ↦ T (i + 1)) (hT.shift 1)),
      ← bilateralShift_eq_unweightedShift_comp_diagOp T hT]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hU_n : colOp U (n : ℤ) = constructedColPos S T U₀ n :=
      (hUcol _).trans (constructedCol_natCast S T U₀ n)
    have hU_succ : colOp U ((n : ℤ) + 1) = constructedColPos S T U₀ (n + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hUcol _).trans (constructedCol_natCast S T U₀ (n + 1))
    have hpos_eq : (colOp U ((n : ℤ) + 1) ∘L S ((n : ℤ) + 1)) ∘L posProd S 0 n =
        (bilateralShift T hT ∘L colOp U (n : ℤ)) ∘L posProd S 0 n := by
      rw [hU_succ, comp_assoc, ← zero_add (n : ℤ), ← posProd_succ S 0 n, zero_add,
        constructedColPos_comp_posProd hT hPos (n + 1), shiftPow_natCast, pow_succ', mul_def,
        comp_assoc, ← shiftPow_natCast _ n, ← constructedColPos_comp_posProd hT hPos n,
        ← hU_n, comp_assoc]
    have hcol_eq := (posProd_isQuasiInvertible hqS 0 n).eq_of_comp_eq hpos_eq
    rw [bilateralShift_single]; exact congr($hcol_eq x)

/-- Backward direction of the general characterization of unitary equivalence of bilateral weighted
shifts with quasi-invertible weights. -/
theorem unitaryEquivalence_bilateralShift_iff_backward
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i))
    {U₀ : H →L[ℂ] l2Z H} (hU₀ : Isometry U₀)
    (hPos : ∀ n : ℕ, 1 ≤ n → U₀ ∘L (posProd S 0 n).modulus =
      diagOp (fun i ↦ (posProd T i n).modulus) (posProd_isUniformlyBounded hT n).modulus ∘L U₀)
    (hNeg : ∀ n : ℕ, 1 ≤ n → U₀ ∘L ((posProd S (-n) n)†).modulus =
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀)
    (hWand : ∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L U₀).range ⟂
      (shiftPow (bilateralShift T hT) m ∘L U₀).range)
    (hSpan : (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤) :
    IsUnitarilyEquivalent (bilateralShift T hT) (bilateralShift S hS) := by
  obtain ⟨U, hU, hUST, _⟩ := exists_unitary_comp_bilateralShift_eq_and_colOp_zero_eq
    hS hT hqS hqT hU₀ hPos hNeg hWand hSpan
  exact ⟨U, hU, hUST⟩

/-- General characterization of unitary equivalence of bilateral weighted shifts with
quasi-invertible operator weights. -/
theorem unitaryEquivalence_bilateralShift_iff
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i)) :
    IsUnitarilyEquivalent (bilateralShift T hT) (bilateralShift S hS) ↔
      ∃ U₀ : H →L[ℂ] l2Z H, Isometry U₀ ∧
        (∀ n : ℕ, 1 ≤ n → U₀ ∘L (posProd S 0 n).modulus =
          diagOp (fun i ↦ (posProd T i n).modulus)
            (posProd_isUniformlyBounded hT n).modulus ∘L U₀) ∧
        (∀ n : ℕ, 1 ≤ n → U₀ ∘L ((posProd S (-n) n)†).modulus =
          diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
            ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀) ∧
        (∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L U₀).range ⟂
          (shiftPow (bilateralShift T hT) m ∘L U₀).range) ∧
        (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤ := by
  refine ⟨fun ⟨U, hU, hUST⟩ ↦ ⟨colOp U 0,
    unitaryEquivalence_bilateralShift_iff_forward hS hT hqS hU hUST⟩, ?_⟩
  rintro ⟨U₀, hU₀, hPos, hNeg, hWand, hSpan⟩
  exact unitaryEquivalence_bilateralShift_iff_backward hS hT hqS hqT hU₀ hPos hNeg hWand hSpan

end GeneralCharacterization

/-! ### Unitary weights and doubly commuting weights corollaries -/

section UnitaryAndDoublyCommutingCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any two bilateral weighted shifts with unitary operator weights are unitarily equivalent. -/
theorem isUnitarilyEquivalent_bilateralShift_of_mem_unitary {S T : ℤ → H →L[ℂ] H}
    (huS : ∀ i : ℤ, S i ∈ unitary (H →L[ℂ] H)) (huT : ∀ i : ℤ, T i ∈ unitary (H →L[ℂ] H)) :
    IsUnitarilyEquivalent
      (bilateralShift T (isUniformlyBounded_of_mem_unitary huT))
      (bilateralShift S (isUniformlyBounded_of_mem_unitary huS)) := by
  have hS := isUniformlyBounded_of_mem_unitary huS; have hT := isUniformlyBounded_of_mem_unitary huT
  have hqS : ∀ i : ℤ, IsQuasiInvertible (S i) := fun i ↦ mem_unitary_isQuasiInvertible (huS i)
  have hqT : ∀ i : ℤ, IsQuasiInvertible (T i) := fun i ↦ mem_unitary_isQuasiInvertible (huT i)
  let U₀ : H →L[ℂ] l2Z H := coordSingleZ 0
  have hPos : ∀ n : ℕ, 1 ≤ n → U₀ ∘L (posProd S 0 n).modulus =
      diagOp (fun i ↦ (posProd T i n).modulus)
        (posProd_isUniformlyBounded hT n).modulus ∘L U₀ := fun n _ ↦ by
    rw [modulus_eq_one_of_mem_unitary (posProd_mem_unitary huS 0 n),
      diagOp_eq_one_of_eq _ (fun i ↦ modulus_eq_one_of_mem_unitary (posProd_mem_unitary huT i n))]
    simp only [one_def, comp_id, id_comp]
  have hNeg : ∀ n : ℕ, 1 ≤ n → U₀ ∘L ((posProd S (-n) n)†).modulus =
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀ :=
    fun n _ ↦ by
      have hS1 : ((posProd S (-n) n)†).modulus = 1 := modulus_eq_one_of_mem_unitary <| by
        simpa only [← star_eq_adjoint] using Unitary.star_mem (posProd_mem_unitary huS (-n) n)
      rw [hS1, diagOp_eq_one_of_eq _ (fun i ↦ modulus_eq_one_of_mem_unitary <| by
          simpa only [← star_eq_adjoint] using Unitary.star_mem (posProd_mem_unitary huT _ n))]
      simp only [one_def, comp_id, id_comp]
  have hcol_rel : ∀ k : ℤ, ∃ B : H →L[ℂ] H, IsQuasiInvertible B ∧
      shiftPow (bilateralShift T hT) k ∘L U₀ = coordSingleZ (0 + k) ∘L B := by
    intro k; rcases lt_trichotomy k 0 with hk | rfl | hk
    · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
      have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      exact ⟨(posProd T (-((n + 1 : ℕ) : ℤ)) (n + 1))†,
        (posProd_isQuasiInvertible hqT _ _).adjoint, by
        ext x; simp only [U₀, comp_apply, coordSingleZ_apply, hk',
          shiftPow_bilateralShift_neg_natCast_single, zero_sub, zero_add]⟩
    · exact ⟨1, isQuasiInvertible_id, by
        rw [shiftPow_zero, add_zero]; simp only [one_def, id_comp, comp_id]; rfl⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      exact ⟨posProd T 0 n, posProd_isQuasiInvertible hqT 0 n, by
        ext x; simp only [U₀, comp_apply, coordSingleZ_apply,
          shiftPow_bilateralShift_natCast_single, zero_add]⟩
  obtain ⟨hWand, hSpan⟩ := wandering_and_span_of_shiftPow_eq hT 0 hcol_rel
  exact unitaryEquivalence_bilateralShift_iff_backward hS hT hqS hqT
    (isometry_coordSingleZ 0) hPos hNeg hWand hSpan

private theorem posProd_adjoint_modulus_succ_neg {A : ℤ → H →L[ℂ] H}
    (hA : IsDoublyCommuting A) (j : ℤ) (m : ℕ) :
    ((posProd A (j - ((m + 1 : ℕ) : ℤ)) (m + 1))†).modulus =
      ((A (j - (m : ℤ)))†).modulus ∘L ((posProd A (j - (m : ℤ)) m)†).modulus := by
  have hstep : j - ((m + 1 : ℕ) : ℤ) + 1 = j - (m : ℤ) := by push_cast; ring
  rw [posProd_adjoint_modulus_of_isDoublyCommuting hA, posProd_succ_left, hstep,
    ← posProd_adjoint_modulus_of_isDoublyCommuting hA]
  have hcomm := commute_posProd_left (fun k ↦ hA.adjoint.modulus.commute k (j - (m : ℤ)))
    (j - (m : ℤ)) m
  rw [← posProd_adjoint_modulus_of_isDoublyCommuting hA] at hcomm
  rw [← mul_def, hcomm.eq, mul_def]

private theorem diagOp_posProd_modulus_succ {T : ℤ → H →L[ℂ] H} (hT : IsUniformlyBounded T)
    (hdT : IsDoublyCommuting T) (m : ℕ) :
    diagOp (fun i ↦ (posProd T i (m + 1)).modulus) (posProd_isUniformlyBounded hT (m + 1)).modulus =
      diagOp (fun i ↦ (T (i + ↑(m + 1))).modulus) (hT.shift ↑(m + 1)).modulus ∘L
        diagOp (fun i ↦ (posProd T i m).modulus) (posProd_isUniformlyBounded hT m).modulus := by
  rw [diagOp_comp]; refine diagOp_congr (funext fun i ↦ ?_) _ _
  rw [posProd_modulus_of_isDoublyCommuting hdT, posProd_modulus_of_isDoublyCommuting hdT,
    posProd_succ, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem diagOp_adjoint_posProd_modulus_succ {T : ℤ → H →L[ℂ] H}
    (hdT : IsDoublyCommuting T) (m : ℕ)
    {hL : IsUniformlyBounded fun i ↦ ((posProd T (i - ((m + 1 : ℕ) : ℤ)) (m + 1))†).modulus}
    {hR₁ : IsUniformlyBounded fun i ↦ ((T (i - ((m + 1 : ℕ) : ℤ) + 1))†).modulus}
    {hR₂ : IsUniformlyBounded fun i ↦ ((posProd T (i - (m : ℤ)) m)†).modulus} :
    diagOp (fun i ↦ ((posProd T (i - ((m + 1 : ℕ) : ℤ)) (m + 1))†).modulus) hL =
      diagOp (fun i ↦ ((T (i - ((m + 1 : ℕ) : ℤ) + 1))†).modulus) hR₁ ∘L
        diagOp (fun i ↦ ((posProd T (i - (m : ℤ)) m)†).modulus) hR₂ := by
  rw [diagOp_comp]; refine diagOp_congr (funext fun i ↦ ?_) _ _
  have hi : i - ((m + 1 : ℕ) : ℤ) + 1 = i - (m : ℤ) := by push_cast; ring
  rw [posProd_adjoint_modulus_succ_neg hdT i m, hi]

/-- Forward direction of the unitary equivalence characterization for doubly commuting weights. -/
theorem unitaryEquivalence_bilateralShift_doublyCommuting_forward
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    (hdS : IsDoublyCommuting S) (hdT : IsDoublyCommuting T)
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) :
    Isometry (colOp U 0) ∧
      (∀ n : ℕ, 1 ≤ n → colOp U 0 ∘L (S n).modulus =
        diagOp (fun i ↦ (T (i + n)).modulus) (hT.shift n).modulus ∘L colOp U 0) ∧
      (∀ n : ℕ, 1 ≤ n → colOp U 0 ∘L ((S (-(n : ℤ) + 1))†).modulus =
        diagOp (fun i ↦ ((T (i - n + 1))†).modulus)
          (hT.comp_index fun i ↦ i - (n : ℤ) + 1).adjoint.modulus ∘L colOp U 0) ∧
      (∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L colOp U 0).range ⟂
        (shiftPow (bilateralShift T hT) m ∘L colOp U 0).range) ∧
      (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L colOp U 0).range).topologicalClosure = ⊤ := by
  obtain ⟨hIso, hPos, hNeg, hWand, hSpan⟩ :=
    unitaryEquivalence_bilateralShift_iff_forward hS hT hqS hU hUST
  have hPosAll := posProd_modulus_intertwining_all hT hPos
  have hNegAll := adjoint_posProd_modulus_intertwining_all hT hNeg
  refine ⟨hIso, ?_, ?_, hWand, hSpan⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    have hstep := hPosAll (m + 1); have hm_idx : (m : ℤ) + 1 = ↑(m + 1) := by push_cast; ring
    rw [posProd_modulus_of_isDoublyCommuting hdS, posProd_succ, zero_add, hm_idx,
      ← posProd_modulus_of_isDoublyCommuting hdS, diagOp_posProd_modulus_succ hT hdT m,
      ← comp_assoc (colOp U 0), comp_assoc _ _ (colOp U 0), ← hPosAll m,
      ← comp_assoc _ (colOp U 0)] at hstep
    exact (posProd_isQuasiInvertible hqS 0 m).eq_of_comp_modulus_eq hstep
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    have hstep := hNegAll (m + 1)
    have hs_eq := posProd_adjoint_modulus_succ_neg hdS 0 m; simp only [zero_sub] at hs_eq
    have hm_idx : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    have hadj := diagOp_adjoint_posProd_modulus_succ hdT m
      (hL := ((posProd_isUniformlyBounded hT (m + 1)).comp_index
        fun i ↦ i - ((m + 1 : ℕ) : ℤ)).adjoint.modulus)
      (hR₁ := (hT.comp_index fun i ↦ i - ((m + 1 : ℕ) : ℤ) + 1).adjoint.modulus)
      (hR₂ := ((posProd_isUniformlyBounded hT m).comp_index (· - (m : ℤ))).adjoint.modulus)
    rw [hs_eq, ← comp_assoc (colOp U 0), hadj, comp_assoc _ _ (colOp U 0),
      ← hNegAll m, ← comp_assoc _ (colOp U 0)] at hstep
    rw [hm_idx]; exact ((posProd_isQuasiInvertible hqS (-m) m).adjoint).eq_of_comp_modulus_eq hstep

/-- Backward direction of the unitary equivalence characterization for doubly commuting weights. -/
theorem unitaryEquivalence_bilateralShift_doublyCommuting_backward
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i))
    (hdS : IsDoublyCommuting S) (hdT : IsDoublyCommuting T) {U₀ : H →L[ℂ] l2Z H} (hU₀ : Isometry U₀)
    (hPosDC : ∀ n : ℕ, 1 ≤ n → U₀ ∘L (S n).modulus =
      diagOp (fun i ↦ (T (i + n)).modulus) (hT.shift n).modulus ∘L U₀)
    (hNegDC : ∀ n : ℕ, 1 ≤ n → U₀ ∘L ((S (-(n : ℤ) + 1))†).modulus =
      diagOp (fun i ↦ ((T (i - n + 1))†).modulus)
        (hT.comp_index fun i ↦ i - (n : ℤ) + 1).adjoint.modulus ∘L U₀)
    (hWand : ∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L U₀).range ⟂
      (shiftPow (bilateralShift T hT) m ∘L U₀).range)
    (hSpan : (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤) :
    IsUnitarilyEquivalent (bilateralShift T hT) (bilateralShift S hS) := by
  have hPosAll : ∀ n : ℕ, U₀ ∘L (posProd S 0 n).modulus = diagOp (fun i ↦ (posProd T i n).modulus)
      (posProd_isUniformlyBounded hT n).modulus ∘L U₀ := by
    intro n; induction n with
    | zero =>
      have h1 : (1 : H →L[ℂ] H).modulus = 1 := isPositive_one.modulus_eq
      rw [posProd_zero, h1, diagOp_eq_one_of_eq _ (fun i ↦ by rw [posProd_zero, h1])]
      simp only [one_def, comp_id, id_comp]
    | succ m ih =>
      have hm_idx : (m : ℤ) + 1 = ↑(m + 1) := by push_cast; ring
      have hs : (posProd S 0 (m + 1)).modulus =
          (S ↑(m + 1)).modulus ∘L (posProd S 0 m).modulus := by
        rw [posProd_modulus_of_isDoublyCommuting hdS, posProd_succ, zero_add, hm_idx,
          ← posProd_modulus_of_isDoublyCommuting hdS]
      rw [hs, ← comp_assoc, hPosDC (m + 1) (Nat.succ_pos m), comp_assoc, ih, ← comp_assoc,
        ← diagOp_posProd_modulus_succ hT hdT m]
  have hNegAll : ∀ n : ℕ, U₀ ∘L ((posProd S (-n) n)†).modulus =
      diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
        ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀ := by
    intro n; induction n with
    | zero =>
      have h1 : (1 : H →L[ℂ] H).modulus = 1 := isPositive_one.modulus_eq
      rw [Nat.cast_zero, neg_zero, posProd_zero, adjoint_one, h1,
        diagOp_eq_one_of_eq _ (fun i ↦ by rw [posProd_zero, adjoint_one, h1])]
      simp only [one_def, comp_id, id_comp]
    | succ m ih =>
      have hm_idx : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      have hs : ((posProd S (-↑(m + 1)) (m + 1))†).modulus =
          ((S (-↑(m + 1) + 1))†).modulus ∘L ((posProd S (-↑m) m)†).modulus := by
        have hs0 := posProd_adjoint_modulus_succ_neg hdS 0 m; simp only [zero_sub] at hs0
        rw [hs0, hm_idx]
      rw [hs, ← comp_assoc, hNegDC (m + 1) (Nat.succ_pos m), comp_assoc, ih, ← comp_assoc,
        ← diagOp_adjoint_posProd_modulus_succ hdT m]
  exact unitaryEquivalence_bilateralShift_iff_backward hS hT hqS hqT hU₀
    (fun n _ ↦ hPosAll n) (fun n _ ↦ hNegAll n) hWand hSpan

/-- Characterization of unitary equivalence of bilateral weighted shifts with doubly commuting
quasi-invertible weights. -/
theorem unitaryEquivalence_bilateralShift_doublyCommuting_iff
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i))
    (hdS : IsDoublyCommuting S) (hdT : IsDoublyCommuting T) :
    IsUnitarilyEquivalent (bilateralShift T hT) (bilateralShift S hS) ↔
      ∃ U₀ : H →L[ℂ] l2Z H, Isometry U₀ ∧
        (∀ n : ℕ, 1 ≤ n → U₀ ∘L (S n).modulus =
          diagOp (fun i ↦ (T (i + n)).modulus) (hT.shift n).modulus ∘L U₀) ∧
        (∀ n : ℕ, 1 ≤ n → U₀ ∘L ((S (-(n : ℤ) + 1))†).modulus =
          diagOp (fun i ↦ ((T (i - n + 1))†).modulus)
            (hT.comp_index fun i ↦ i - (n : ℤ) + 1).adjoint.modulus ∘L U₀) ∧
        (∀ k m : ℤ, k ≠ m → (shiftPow (bilateralShift T hT) k ∘L U₀).range ⟂
          (shiftPow (bilateralShift T hT) m ∘L U₀).range) ∧
        (⨆ i : ℤ, (shiftPow (bilateralShift T hT) i ∘L U₀).range).topologicalClosure = ⊤ := by
  refine ⟨fun ⟨U, hU, hUST⟩ ↦ ⟨colOp U 0,
    unitaryEquivalence_bilateralShift_doublyCommuting_forward hS hT hqS hdS hdT hU hUST⟩, ?_⟩
  rintro ⟨U₀, hU₀, hPosDC, hNegDC, hWand, hSpan⟩
  exact unitaryEquivalence_bilateralShift_doublyCommuting_backward
    hS hT hqS hqT hdS hdT hU₀ hPosDC hNegDC hWand hSpan

end UnitaryAndDoublyCommutingCorollaries

/-! ### Diagonal-form equivalence, spectral condition, normal commuting weights, and polar form -/

section DiagonalFormAndPolar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem diagOp_mem_unitary_of_unweightedShift_zpow_comp_mem_unitary
    (k : ℤ) {A : ℤ → H →L[ℂ] H} (hA : IsUniformlyBounded A)
    (hU : Fz H k ∘L diagOp A hA ∈ unitary (l2Z H →L[ℂ] l2Z H)) :
    ∀ i : ℤ, A i ∈ unitary (H →L[ℂ] H) := by
  rw [← diagOp_mem_unitary_iff A hA]
  have hFk := Unitary.star_mem (unweightedShiftUnit_zpow_mem_unitary (H := H) k)
  have hFk' := Unitary.mem_iff.1 (unweightedShiftUnit_zpow_mem_unitary (H := H) k)
  simp only [star_eq_adjoint, mul_def, one_def] at hFk'
  have hmul := (unitary (l2Z H →L[ℂ] l2Z H)).mul_mem hFk hU
  change (Fz H k)† ∘L (Fz H k ∘L diagOp A hA) ∈ _ at hmul
  rw [Fz, ← comp_assoc, hFk'.1, id_comp] at hmul; exact hmul

/-- Characterization of unitary equivalence of bilateral weighted shifts by a unitary operator of
diagonal form. -/
theorem unitaryEquivalence_bilateralShift_diagonalForm_iff
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i)) (hqT : ∀ i : ℤ, IsQuasiInvertible (T i)) :
    (∃ U ∈ unitary (l2Z H →L[ℂ] l2Z H),
        IsDiagonalForm U ∧ U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) ↔
      ∃ (p : ℤ) (U₀ : H →L[ℂ] H), U₀ ∈ unitary (H →L[ℂ] H) ∧
        (∀ (v : H) (n : ℕ), 1 ≤ n → ‖posProd S 0 n v‖ = ‖posProd T p n (U₀ v)‖) ∧
        (∀ (v : H) (n : ℕ), 1 ≤ n →
          ‖((posProd S (-n) n)†) v‖ = ‖((posProd T (p - n) n)†) (U₀ v)‖) := by
  constructor
  · rintro ⟨U, hU, hdiag, hUST⟩; obtain ⟨p, A, hA, rfl⟩ := isDiagonalForm_def.1 hdiag
    have hA_unit := diagOp_mem_unitary_of_unweightedShift_zpow_comp_mem_unitary p hA hU
    have hU0 : colOp (Fz H p ∘L diagOp A hA) 0 = coordSingleZ p ∘L A 0 := by ext x i; simp [Fz]
    obtain ⟨_, hPos, hNeg, _, _⟩ :=
      unitaryEquivalence_bilateralShift_iff_forward hS hT hqS hU hUST
    refine ⟨p, A 0, hA_unit 0, fun v n hn ↦ ?_, fun v n hn ↦ ?_⟩
    · have hp := congrArg (fun M : H →L[ℂ] l2Z H ↦ coordProjZ p (M v)) (hPos n hn)
      simp only [hU0, comp_apply, coordSingleZ_apply, diagOp_single, coordProjZ_apply,
        lp.single_apply_self] at hp
      have hnrm := congrArg norm hp
      rwa [norm_map_of_mem_unitary (hA_unit 0), norm_modulus_apply, norm_modulus_apply] at hnrm
    · have hp := congrArg (fun M : H →L[ℂ] l2Z H ↦ coordProjZ p (M v)) (hNeg n hn)
      simp only [hU0, comp_apply, coordSingleZ_apply, diagOp_single, coordProjZ_apply,
        lp.single_apply_self] at hp
      have hnrm := congrArg norm hp
      rwa [norm_map_of_mem_unitary (hA_unit 0), norm_modulus_apply, norm_modulus_apply] at hnrm
  · rintro ⟨p, Up0, hUp0, hPosNorm, hNegNorm⟩
    let U₀ : H →L[ℂ] l2Z H := coordSingleZ p ∘L Up0
    have hU₀ : Isometry U₀ := (isometry_coordSingleZ p).comp
      ((AddMonoidHomClass.isometry_iff_norm Up0).2 (norm_map_of_mem_unitary hUp0))
    have hPos : ∀ n : ℕ, 1 ≤ n → U₀ ∘L (posProd S 0 n).modulus =
        diagOp (fun i ↦ (posProd T i n).modulus)
          (posProd_isUniformlyBounded hT n).modulus ∘L U₀ := fun n hn ↦ by
      have hmod := unitary_comp_modulus_eq_of_norm_eq hUp0 (fun v ↦ hPosNorm v n hn)
      rw [comp_assoc, hmod, ← comp_assoc, ← diagOp_comp_coordSingleZ
        (fun i ↦ (posProd T i n).modulus) (posProd_isUniformlyBounded hT n).modulus p, comp_assoc]
    have hNeg : ∀ n : ℕ, 1 ≤ n → U₀ ∘L ((posProd S (-n) n)†).modulus =
        diagOp (fun i ↦ ((posProd T (i - n) n)†).modulus)
          ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus ∘L U₀ :=
      fun n hn ↦ by
        have hmod := unitary_comp_modulus_eq_of_norm_eq hUp0 (fun v ↦ hNegNorm v n hn)
        rw [comp_assoc, hmod, ← comp_assoc,
          ← diagOp_comp_coordSingleZ (fun i ↦ ((posProd T (i - n) n)†).modulus)
            ((posProd_isUniformlyBounded hT n).comp_index (· - n)).adjoint.modulus p, comp_assoc]
    have hcol_rel : ∀ k : ℤ, ∃ B : H →L[ℂ] H, IsQuasiInvertible B ∧
        shiftPow (bilateralShift T hT) k ∘L U₀ = coordSingleZ (p + k) ∘L B := by
      intro k; have hqUp0 : IsQuasiInvertible Up0 := mem_unitary_isQuasiInvertible hUp0
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
        have hk' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        refine ⟨(posProd T (p - (n + 1 : ℕ)) (n + 1))† ∘L Up0,
          (posProd_isQuasiInvertible hqT _ _).adjoint.comp hqUp0, ?_⟩
        ext x; simp only [U₀, comp_apply, coordSingleZ_apply, hk',
          shiftPow_bilateralShift_neg_natCast_single, sub_eq_add_neg]
      · exact ⟨Up0, hqUp0, by rw [shiftPow_zero, one_def, id_comp, add_zero]⟩
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
        exact ⟨posProd T p n ∘L Up0, (posProd_isQuasiInvertible hqT p n).comp hqUp0, by
          ext x; simp only [U₀, comp_apply, coordSingleZ_apply,
            shiftPow_bilateralShift_natCast_single]⟩
    obtain ⟨hWand, hSpan⟩ := wandering_and_span_of_shiftPow_eq hT p hcol_rel
    obtain ⟨U, hU, hUST, hcol0⟩ := exists_unitary_comp_bilateralShift_eq_and_colOp_zero_eq
      hS hT hqS hqT hU₀ hPos hNeg hWand hSpan
    refine ⟨U, hU, ?_, hUST⟩; rw [isDiagonalForm_iff]; refine ⟨p, fun i j hij ↦ ?_⟩
    have hcolj : ∃ C : H →L[ℂ] H, colOp U j = coordSingleZ (p + j) ∘L C := by
      rcases le_or_gt 0 j with hj | hj
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        have hformula := colOp_eq_of_comp_bilateralShift_eq_natCast hqS hU hUST n
        rw [hcol0] at hformula
        refine ⟨(posProd T p n).polarFactor ∘L Up0 ∘L ((posProd S 0 n).polarFactor)†, ?_⟩
        rw [hformula]; ext x r
        simp only [U₀, comp_apply, diagOp_single, unweightedShift_zpow_single, coordSingleZ_apply]
      · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hj
        have hj_eq : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        have hformula := colOp_eq_of_comp_bilateralShift_eq_neg_natCast hqS hU hUST (n + 1)
        rw [hcol0, ← hj_eq] at hformula
        refine ⟨((posProd T (p - ↑(n + 1)) (n + 1)).polarFactor)† ∘L
          Up0 ∘L (posProd S (-↑(n + 1)) (n + 1)).polarFactor, ?_⟩
        rw [hformula]; ext x r; simp only [U₀, comp_apply, diagOp_single,
          unweightedShift_zpow_single, coordSingleZ_apply, hj_eq, sub_eq_add_neg]
    obtain ⟨C, hC⟩ := hcolj; ext x
    have hme := congrArg (fun M : H →L[ℂ] l2Z H ↦ (M x) i) hC
    simp only [matrixEntry_eq_coordProjZ_comp_colOp, comp_apply, coordProjZ_apply,
      coordSingleZ_apply, zero_apply] at hme ⊢
    rw [hme, lp.single_apply, Pi.single_eq_of_ne (fun h ↦ hij (by omega))]

/-- Necessary condition for two bilateral weighted shifts to be unitarily equivalent by an
operator of diagonal form: shifted weight moduli are unitarily equivalent and therefore have
equal spectra (generalizing the paper statement by not requiring quasi-invertibility). -/
theorem isUnitarilyEquivalent_modulus_of_isDiagonalForm
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hdiag : IsDiagonalForm U) (hUST : U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) :
    ∃ p : ℤ, ∀ i : ℤ, IsUnitarilyEquivalent (T (i + p)).modulus (S i).modulus ∧
      spectrum ℂ (S i).modulus = spectrum ℂ (T (i + p)).modulus := by
  obtain ⟨p, A, hA, rfl⟩ := isDiagonalForm_def.1 hdiag
  have hA_unit := diagOp_mem_unitary_of_unweightedShift_zpow_comp_mem_unitary p hA hU
  have hmod := comp_modulus_eq_modulus_comp_of_mem_unitary hU hUST
  rw [bilateralShift_modulus, bilateralShift_modulus] at hmod
  refine ⟨p, fun i ↦ ?_⟩
  have h0 := congrArg (fun M : l2Z H →L[ℂ] l2Z H ↦
    coordProjZ (i - 1 + p) ∘L M ∘L coordSingleZ (i - 1)) hmod
  have hLHS : coordProjZ (i - 1 + p) ∘L ((Fz H p ∘L diagOp A hA) ∘L
      diagOp (fun k ↦ (S (k + 1)).modulus) (hS.shift 1).modulus) ∘L coordSingleZ (i - 1) =
      A (i - 1) ∘L (S i).modulus := by ext x; simp [Fz, sub_add_cancel]
  have hRHS : coordProjZ (i - 1 + p) ∘L
      (diagOp (fun k ↦ (T (k + 1)).modulus) (hT.shift 1).modulus ∘L (Fz H p ∘L diagOp A hA)) ∘L
      coordSingleZ (i - 1) = (T (i + p)).modulus ∘L A (i - 1) := by
    have hidx : i - 1 + p + 1 = i + p := by ring
    ext x; simp [Fz, hidx]
  rw [hLHS, hRHS] at h0
  have heq : IsUnitarilyEquivalent (T (i + p)).modulus (S i).modulus :=
    ⟨A (i - 1), hA_unit (i - 1), h0⟩
  exact ⟨heq, heq.spectrum_eq⟩

private theorem modulus_intertwine_of_diagonalForm_doublyCommuting
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    (hnS : ∀ i : ℤ, IsStarNormal (S i)) (hnT : ∀ i : ℤ, IsStarNormal (T i))
    (hdS : IsDoublyCommuting S) (hdT : IsDoublyCommuting T)
    {p : ℤ} {A : ℤ → H →L[ℂ] H} (hA : IsUniformlyBounded A)
    (hU : Fz H p ∘L diagOp A hA ∈ unitary (l2Z H →L[ℂ] l2Z H))
    (hUST : (Fz H p ∘L diagOp A hA) ∘L bilateralShift S hS =
      bilateralShift T hT ∘L (Fz H p ∘L diagOp A hA)) :
    ∀ i : ℤ, A 0 ∘L (S i).modulus = (T (i + p)).modulus ∘L A 0 := by
  obtain ⟨_, hPosDC, hNegDC, _, _⟩ :=
    unitaryEquivalence_bilateralShift_doublyCommuting_forward hS hT hqS hdS hdT hU hUST
  have hU0 : colOp (Fz H p ∘L diagOp A hA) 0 = coordSingleZ p ∘L A 0 := by ext x i; simp [Fz]
  have hproj : ∀ {D : ℤ → H →L[ℂ] H} {hD : IsUniformlyBounded D} {B : H →L[ℂ] H},
      (coordSingleZ p ∘L A 0) ∘L B = diagOp D hD ∘L (coordSingleZ p ∘L A 0) →
      A 0 ∘L B = D p ∘L A 0 := by
    intro D hD B h
    have hp := congrArg (fun M : H →L[ℂ] l2Z H ↦ coordProjZ p ∘L M) h
    simp only [← comp_assoc] at hp
    rw [coordProjZ_comp_coordSingleZ, comp_assoc (coordProjZ p) (diagOp D hD),
      diagOp_comp_coordSingleZ, ← comp_assoc (coordProjZ p) (coordSingleZ p),
      coordProjZ_comp_coordSingleZ] at hp
    simpa only [one_def, id_comp] using hp
  intro i; rcases le_or_gt 1 i with hi | hi
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hp := hPosDC n (by omega); rw [hU0] at hp
    simpa only [← hn, add_comm p i] using hproj hp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 1 - i)
    have hi_eq : -(n : ℤ) + 1 = i := by omega
    have hidx : p - (n : ℤ) + 1 = i + p := by omega
    have hp := hNegDC n (by omega); rw [hU0] at hp
    simpa only [hi_eq, hidx, modulus_adjoint_eq_modulus_of_isStarNormal (hnS i),
      modulus_adjoint_eq_modulus_of_isStarNormal (hnT (i + p))] using hproj hp

private theorem norm_posProd_eq_of_modulus_intertwine
    {S T : ℤ → H →L[ℂ] H} {p : ℤ} {Up0 : H →L[ℂ] H} (hUp0 : Up0 ∈ unitary (H →L[ℂ] H))
    (hdS : IsDoublyCommuting S) (hdT : IsDoublyCommuting T)
    (hMod : ∀ i : ℤ, Up0 ∘L (S i).modulus = (T (i + p)).modulus ∘L Up0) (x : H) (n : ℕ) :
    ‖posProd S 0 n x‖ = ‖posProd T p n (Up0 x)‖ := by
  have hmp : Up0 ∘L (posProd S 0 n).modulus = (posProd T p n).modulus ∘L Up0 := by
    rw [posProd_modulus_of_isDoublyCommuting hdS, posProd_modulus_of_isDoublyCommuting hdT]
    induction n with
    | zero => simp [one_def]
    | succ m ih =>
      have hidx : (0 : ℤ) + ↑m + 1 + p = p + ↑m + 1 := by ring
      rw [posProd_succ, posProd_succ, ← comp_assoc, hMod, hidx, comp_assoc, ih, ← comp_assoc]
  rw [← norm_modulus_apply, ← norm_map_of_mem_unitary hUp0 ((posProd S 0 n).modulus x),
    ← comp_apply Up0, hmp, comp_apply, norm_modulus_apply]

private theorem norm_adjoint_posProd_eq_of_modulus_intertwine
    {S T : ℤ → H →L[ℂ] H} {p : ℤ} {Up0 : H →L[ℂ] H} (hUp0 : Up0 ∈ unitary (H →L[ℂ] H))
    (hnS : ∀ i : ℤ, IsStarNormal (S i)) (hnT : ∀ i : ℤ, IsStarNormal (T i))
    (hdS : IsDoublyCommuting S) (hdT : IsDoublyCommuting T)
    (hMod : ∀ i : ℤ, Up0 ∘L (S i).modulus = (T (i + p)).modulus ∘L Up0) (x : H) (n : ℕ) :
    ‖((posProd S (-n) n)†) x‖ = ‖((posProd T (p - n) n)†) (Up0 x)‖ := by
  have hmp : Up0 ∘L ((posProd S (-n) n)†).modulus = ((posProd T (p - n) n)†).modulus ∘L Up0 := by
    induction n with
    | zero =>
      have h1 : (1 : H →L[ℂ] H).modulus = 1 := isPositive_one.modulus_eq
      rw [Nat.cast_zero, neg_zero, sub_zero, posProd_zero, posProd_zero, adjoint_one, h1]
      simp only [one_def, comp_id, id_comp]
    | succ m ih =>
      have hs := posProd_adjoint_modulus_succ_neg hdS 0 m
      have ht := posProd_adjoint_modulus_succ_neg hdT p m; simp only [zero_sub] at hs
      have hidx : -(m : ℤ) + p = p - (m : ℤ) := by ring
      rw [hs, ht, ← comp_assoc, modulus_adjoint_eq_modulus_of_isStarNormal (hnS _),
        modulus_adjoint_eq_modulus_of_isStarNormal (hnT _), hMod, hidx, comp_assoc, ih,
        ← comp_assoc]
  rw [← norm_modulus_apply, ← norm_map_of_mem_unitary hUp0 (((posProd S (-n) n)†).modulus x),
    ← comp_apply Up0, hmp, comp_apply, norm_modulus_apply]

/-- Characterization of unitary equivalence by a unitary of diagonal form for bilateral weighted
shifts on `ℂ^m` with normal, invertible, commuting weights (generalizing the paper statement to
any `m : ℕ`). -/
theorem unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis {m : ℕ}
    {S T : ℤ → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hnS : ∀ i : ℤ, IsStarNormal (S i)) (hnT : ∀ i : ℤ, IsStarNormal (T i))
    (huS : ∀ i : ℤ, IsUnit (S i)) (huT : ∀ i : ℤ, IsUnit (T i))
    (hcS : ∀ i j : ℤ, Commute (S i) (S j)) (hcT : ∀ i j : ℤ, Commute (T i) (T j)) :
    (∃ U ∈ unitary (l2Z (EuclideanSpace ℂ (Fin m)) →L[ℂ] l2Z (EuclideanSpace ℂ (Fin m))),
        IsDiagonalForm U ∧ U ∘L bilateralShift S hS = bilateralShift T hT ∘L U) ↔
      ∃ (p : ℤ) (v w : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))),
        (∀ (i : ℤ) (n : Fin m), ∃ μ : ℂ, (S i).modulus (v n) = μ • v n) ∧
        (∀ (i : ℤ) (n : Fin m), ∃ μ : ℂ, (T i).modulus (w n) = μ • w n) ∧
        (∀ (lam : ℂ) (n : Fin m) (i : ℤ),
          (S i).modulus (v n) = lam • v n ↔ (T (i + p)).modulus (w n) = lam • w n) := by
  have hdS := isDoublyCommuting_of_pairwise_commute_isStarNormal hnS hcS
  have hdT := isDoublyCommuting_of_pairwise_commute_isStarNormal hnT hcT
  have hqS : ∀ i : ℤ, IsQuasiInvertible (S i) := fun i ↦ isQuasiInvertible_of_isUnit (huS i)
  have hqT : ∀ i : ℤ, IsQuasiInvertible (T i) := fun i ↦ isQuasiInvertible_of_isUnit (huT i)
  constructor
  · rintro ⟨U, hU, hdiag, hUST⟩; obtain ⟨p, A, hA, rfl⟩ := isDiagonalForm_def.1 hdiag
    have hA_unit := diagOp_mem_unitary_of_unweightedShift_zpow_comp_mem_unitary p hA hU
    have hModIntertwine :=
      modulus_intertwine_of_diagonalForm_doublyCommuting hS hT hqS hnS hnT hdS hdT hA hU hUST
    have hnMod : ∀ i : ℤ, IsStarNormal ((S i).modulus).toLinearMap := fun i ↦
      ((ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff (S i).modulus).2
        (S i).isSelfAdjoint_modulus).isStarNormal
    have hcMod : Pairwise fun i j : ℤ ↦
        Commute ((S i).modulus).toLinearMap ((S j).modulus).toLinearMap := fun i j _ ↦ by
      dsimp only; rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp,
        ← mul_def, ← mul_def, (hdS.modulus.commute i j).eq]
    have hcard : Fintype.card (Fin m) = Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) := by simp
    obtain ⟨v, μ, hv⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (fun i : ℤ ↦ ((S i).modulus).toLinearMap) hnMod hcMod hcard
    let e := Unitary.linearIsometryEquiv ⟨A 0, hA_unit 0⟩
    let w : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) := v.map e
    have hw_apply : ∀ n : Fin m, w n = A 0 (v n) := fun n ↦ rfl
    have heq_iff : ∀ (lam : ℂ) (n : Fin m) (i : ℤ),
        (S i).modulus (v n) = lam • v n ↔ (T (i + p)).modulus (w n) = lam • w n := by
      intro lam n i
      have hcomm := congr($(hModIntertwine i) (v n)); simp only [comp_apply] at hcomm
      rw [hw_apply n, ← hcomm, ← map_smul (A 0)]
      exact ⟨fun h ↦ congrArg (A 0) h,
        fun h ↦ (mem_unitary_isQuasiInvertible (hA_unit 0)).injective h⟩
    refine ⟨p, v, w, fun i n ↦ ⟨μ i n, hv i n⟩, fun i n ↦ ?_, heq_iff⟩
    have hp := (heq_iff (μ (i - p) n) n (i - p)).1 (hv (i - p) n)
    rw [sub_add_cancel] at hp; exact ⟨μ (i - p) n, hp⟩
  · rintro ⟨p, v, w, hv, _, heq_iff⟩
    let e := v.equiv w (Equiv.refl (Fin m))
    let Up0 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
      (e : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    have hUp0 : Up0 ∈ unitary (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
      (Unitary.linearIsometryEquiv.symm e).property
    have hModIntertwine : ∀ i : ℤ, Up0 ∘L (S i).modulus = (T (i + p)).modulus ∘L Up0 := fun i ↦ by
      refine ContinuousLinearMap.coe_injective (v.toBasis.ext fun n ↦ ?_)
      obtain ⟨μ, hμ⟩ := hv i n
      have hμT : (T (i + p)).modulus (w n) = μ • w n := (heq_iff μ n i).1 hμ
      have hev : Up0 (v n) = w n := v.equiv_apply_basis w (Equiv.refl (Fin m)) n
      change Up0 ((S i).modulus (v n)) = (T (i + p)).modulus (Up0 (v n))
      rw [hμ, map_smul, hev, hμT]
    exact (unitaryEquivalence_bilateralShift_diagonalForm_iff hS hT hqS hqT).2 ⟨p, Up0, hUp0,
      fun x n _ ↦ norm_posProd_eq_of_modulus_intertwine hUp0 hdS hdT hModIntertwine x n,
      fun x n _ ↦
        norm_adjoint_posProd_eq_of_modulus_intertwine hUp0 hnS hnT hdS hdT hModIntertwine x n⟩

/-- Characterization of unitary intertwining `U ∘L S = T ∘L U` of bilateral weighted shifts with
quasi-invertible weights on `S` in terms of their moduli and polar factors (generalizing the paper
statement by not requiring quasi-invertibility of `T`). -/
theorem comp_bilateralShift_eq_iff_modulus_and_polarFactor
    {S T : ℤ → H →L[ℂ] H} (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T)
    (hqS : ∀ i : ℤ, IsQuasiInvertible (S i))
    {U : l2Z H →L[ℂ] l2Z H} (hU : U ∈ unitary (l2Z H →L[ℂ] l2Z H)) :
    U ∘L bilateralShift S hS = bilateralShift T hT ∘L U ↔
      U ∘L (bilateralShift S hS).modulus = (bilateralShift T hT).modulus ∘L U ∧
        U ∘L (bilateralShift S hS).polarFactor = (bilateralShift T hT).polarFactor ∘L U := by
  have hS_eq := (bilateralShift S hS).polarFactor_comp_modulus
  have hT_eq := (bilateralShift T hT).polarFactor_comp_modulus
  constructor
  · intro hUST
    have hmod := comp_modulus_eq_modulus_comp_of_mem_unitary hU hUST
    refine ⟨hmod, ?_⟩
    have hTU := (congrArg (· ∘L U) hT_eq).symm
    have hcomp : (U ∘L (bilateralShift S hS).polarFactor) ∘L (bilateralShift S hS).modulus =
        ((bilateralShift T hT).polarFactor ∘L U) ∘L (bilateralShift S hS).modulus := by
      rw [comp_assoc, hS_eq, hUST, hTU, comp_assoc, ← hmod, ← comp_assoc]
    exact (isQuasiInvertible_bilateralShift S hS hqS).eq_of_comp_modulus_eq hcomp
  · rintro ⟨hmod, hpol⟩
    have hLHS : U ∘L bilateralShift S hS =
        (U ∘L (bilateralShift S hS).polarFactor) ∘L (bilateralShift S hS).modulus := by
      rw [comp_assoc, hS_eq]
    rw [hLHS, hpol, comp_assoc, hmod, ← comp_assoc, hT_eq]

end DiagonalFormAndPolar

end Papers.arxiv_2402_08770

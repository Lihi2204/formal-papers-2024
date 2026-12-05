module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v1),
https://arxiv.org/abs/2410.22196v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.BasisDeterminant

/-!
# The LLL Basis Reduction Algorithm, Loop Invariants, and Scalar Equivariance

State-machine formalization of the Lenstra–Lenstra–Lovász (LLL) lattice basis reduction algorithm
in real inner product spaces and `ℝ^k`, Gram–Schmidt invariance and size-reduction bounds for the
descending inner reduction loop, prefix LLL loop invariants and output correctness, and
scalar-multiplication equivariance from Sections 2, 3, and 4 of Alex Kalbach and Ted Chinburg,
*LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v1`).

## Main declarations

- **Residual projection**: `Papers.arxiv_2410_22196.projectionCoeff_sub_smul`,
  `Papers.arxiv_2410_22196.abs_projectionCoeff_sub_nearestInt_le_half`.
- **Reduction step and GSO invariance**: `Papers.arxiv_2410_22196.lllReducePair`,
  `Papers.arxiv_2410_22196.lllReduceFrom`, `Papers.arxiv_2410_22196.lllReduceStep`,
  `Papers.arxiv_2410_22196.lllReduceStepWithGSO`,
  `Papers.arxiv_2410_22196.lllReduceStepWithGSO_gsoVec_eq`,
  `Papers.arxiv_2410_22196.gsoVec_lllReduceStep`,
  `Papers.arxiv_2410_22196.abs_gsoMu_lllReduceStep_le_half`,
  `Papers.arxiv_2410_22196.latticeOf_lllReduceStep`,
  `Papers.arxiv_2410_22196.linearIndependent_lllReduceStep_iff`,
  `Papers.arxiv_2410_22196.basisSize_lllReduceStep`.
- **State machine, trace, invariants, and output**: `Papers.arxiv_2410_22196.lllOrderingCond`,
  `Papers.arxiv_2410_22196.lllDidSwap`, `Papers.arxiv_2410_22196.lllStep`,
  `Papers.arxiv_2410_22196.lllStep_of_not_cond`,
  `Papers.arxiv_2410_22196.lllTrace`, `Papers.arxiv_2410_22196.LLLTerminates`,
  `Papers.arxiv_2410_22196.lllStopTime`, `Papers.arxiv_2410_22196.lllOutput`,
  `Papers.arxiv_2410_22196.IsLLLOutput`, `Papers.arxiv_2410_22196.latticeOf_lllOutput`,
  `Papers.arxiv_2410_22196.linearIndependent_lllOutput_iff`,
  `Papers.arxiv_2410_22196.basisSize_lllStep_eq_of_not_didSwap`,
  `Papers.arxiv_2410_22196.IsPrefixLLLReduced`,
  `Papers.arxiv_2410_22196.isPrefixLLLReduced_lllTrace`,
  `Papers.arxiv_2410_22196.isDeltaLLLReduced_of_isLLLOutput`,
  `Papers.arxiv_2410_22196.isDeltaLLLReduced_lllOutput`.
- **Scalar equivariance**: `Papers.arxiv_2410_22196.lllReduceStep_smul`,
  `Papers.arxiv_2410_22196.lllOrderingCond_smul_iff`,
  `Papers.arxiv_2410_22196.lllTrace_basis_smul`, `Papers.arxiv_2410_22196.lllTrace_idx_smul`,
  `Papers.arxiv_2410_22196.lllTerminates_smul_iff`,
  `Papers.arxiv_2410_22196.lllStopTime_smul`, `Papers.arxiv_2410_22196.lllOutput_smul`.

## Source correspondence

Corresponds to Sections 2, 3, and 4 of `main.tex`
(`arXiv:2410.22196v1`):
- Section 2 (`main.tex:204`): `Papers.arxiv_2410_22196.projectionCoeff_sub_smul`,
  `Papers.arxiv_2410_22196.abs_projectionCoeff_sub_nearestInt_le_half`.
- Section 3 (`main.tex:268-369`): `Papers.arxiv_2410_22196.lllReduceStep`,
  `Papers.arxiv_2410_22196.lllReduceStepWithGSO_gsoVec_eq`, `Papers.arxiv_2410_22196.lllStep`,
  `Papers.arxiv_2410_22196.lllTrace`, `Papers.arxiv_2410_22196.LLLTerminates`,
  `Papers.arxiv_2410_22196.lllStopTime`, `Papers.arxiv_2410_22196.lllOutput`,
  `Papers.arxiv_2410_22196.latticeOf_lllOutput`,
  `Papers.arxiv_2410_22196.gsoVec_lllReduceStep`,
  `Papers.arxiv_2410_22196.abs_gsoMu_lllReduceStep_le_half`,
  `Papers.arxiv_2410_22196.isPrefixLLLReduced_lllTrace`,
  `Papers.arxiv_2410_22196.isDeltaLLLReduced_of_isLLLOutput`,
  `Papers.arxiv_2410_22196.isDeltaLLLReduced_lllOutput`.
- Section 4 (`main.tex:533-540, 570, 626`): `Papers.arxiv_2410_22196.basisSize_lllReduceStep`,
  `Papers.arxiv_2410_22196.basisSize_lllStep_eq_of_not_didSwap`,
  `Papers.arxiv_2410_22196.lllTrace_basis_smul`, `Papers.arxiv_2410_22196.lllTrace_idx_smul`,
  `Papers.arxiv_2410_22196.lllStopTime_smul`, `Papers.arxiv_2410_22196.lllOutput_smul`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2410_22196
open ZLattice

section ReductionInner
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Subtracting `c • v` from `u` shifts `projectionCoeff u v` by `-c` whenever `v ≠ 0`. -/
theorem projectionCoeff_sub_smul (u : E) (c : ℝ) {v : E} (hv : v ≠ 0) :
    projectionCoeff (u - c • v) v = projectionCoeff u v - c := by
  rw [projectionCoeff_def, projectionCoeff_def, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, sub_div, mul_div_cancel_right₀ c (real_inner_self_pos.mpr hv).ne']
/-- Subtracting `nearestInt (projectionCoeff u v) • v` leaves residual `|projectionCoeff| ≤ 1/2`. -/
theorem abs_projectionCoeff_sub_nearestInt_le_half (u v : E) :
    |projectionCoeff (u - (nearestInt (projectionCoeff u v) : ℝ) • v) v| ≤ 1 / 2 := by
  by_cases hv : v = 0
  · subst hv; simp only [projectionCoeff_def, inner_zero_right, div_zero, abs_zero]; norm_num
  · rw [projectionCoeff_sub_smul u _ hv]; exact abs_sub_nearestInt_le_half _
/-- Pairwise size-reduction update replacing `B i` by `B i - nearestInt (gsoMu B i j) • B j`. -/
noncomputable def lllReducePair (B : Fin n → E) (i j : Fin n) : Fin n → E :=
  Function.update B i (B i - (nearestInt (gsoMu B i j) : ℝ) • B j)
theorem lllReducePair_def (B : Fin n → E) (i j : Fin n) :
    lllReducePair B i j = Function.update B i (B i - (nearestInt (gsoMu B i j) : ℝ) • B j) := rfl
@[simp, grind =] theorem lllReducePair_apply_same (B : Fin n → E) (i j : Fin n) :
    lllReducePair B i j i = B i - (nearestInt (gsoMu B i j) : ℝ) • B j := Function.update_self i _ B
@[simp, grind =] theorem lllReducePair_apply_ne (B : Fin n → E) (i j : Fin n) {r : Fin n}
    (hr : r ≠ i) : lllReducePair B i j r = B r := Function.update_of_ne hr _ B
/-- Descending size-reduction loop at index `i` reducing against `j = m - 1, …, 0` in order. -/
noncomputable def lllReduceFrom (B : Fin n → E) (i : Fin n) : (m : ℕ) → m ≤ i.1 → Fin n → E
  | 0, _ => B | m + 1, hm => lllReduceFrom
    (lllReducePair B i ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩)
    i m (Nat.le_of_succ_le hm)
/-- Full inner size-reduction step at index `i`, reducing `B i` against `B (i - 1), …, B 0`. -/
noncomputable def lllReduceStep (B : Fin n → E) (i : Fin n) : Fin n → E :=
  lllReduceFrom B i i.1 le_rfl
theorem lllReduceStep_def (B : Fin n → E) (i : Fin n) :
    lllReduceStep B i = lllReduceFrom B i i.1 le_rfl := rfl
/-- Descending size-reduction loop at index `i` using a fixed orthogonalized family `Bstar`. -/
noncomputable def lllReduceFromWithGSO (Bstar B : Fin n → E) (i : Fin n) :
    (m : ℕ) → m ≤ i.1 → Fin n → E
  | 0, _ => B | m + 1, hm =>
    let j : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    lllReduceFromWithGSO Bstar
      (Function.update B i (B i - (nearestInt (projectionCoeff (B i) (Bstar j)) : ℝ) • B j))
      i m (Nat.le_of_succ_le hm)
/-- Inner reduction step at index `i` using a fixed orthogonalized family `Bstar`. -/
noncomputable def lllReduceStepWithGSO (Bstar B : Fin n → E) (i : Fin n) : Fin n → E :=
  lllReduceFromWithGSO Bstar B i i.1 le_rfl

private lemma inner_apply_gsoVec_self (B : Fin n → E) (j : Fin n) :
    inner ℝ (B j) (gsoVec B j) = ‖gsoVec B j‖ ^ 2 := by
  conv_lhs => rw [eq_gsoVec_add_sum B j]
  rw [inner_add_left, real_inner_self_eq_norm_sq, sum_inner, Finset.sum_eq_zero fun r hr ↦ by
    rw [inner_smul_left, gsoVec_orthogonal B (Finset.mem_Iio.mp hr).ne, mul_zero], add_zero]
private lemma gsoMu_self_smul_gsoVec (B : Fin n → E) (j : Fin n) :
    gsoMu B j j • gsoVec B j = gsoVec B j := by
  by_cases hj : gsoVec B j = 0
  · rw [hj, smul_zero]
  · rw [gsoMu_def, inner_apply_gsoVec_self,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)), one_smul]
private lemma gsoVec_update_sub_smul (B : Fin n → E) {i j : Fin n} (hji : j < i) (c : ℝ) :
    gsoVec (Function.update B i (B i - c • B j)) = gsoVec B := by
  set B' := Function.update B i (B i - c • B j)
  suffices h : ∀ (m : ℕ) (hm : m < n), gsoVec B' ⟨m, hm⟩ = gsoVec B ⟨m, hm⟩ from
    funext fun r ↦ h r.1 r.2
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm; let r : Fin n := ⟨m, hm⟩
    have hg : ∀ s ∈ Finset.Iio r, gsoVec B' s = gsoVec B s := fun s hs ↦
      ih s.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hs)) s.2
    by_cases hri : r = i
    · subst hri; rw [gsoVec_eq_sub_sum B' r, gsoVec_eq_sub_sum B r]
      have hBi : B' r = B r - c • B j := Function.update_self r _ B
      have hsum : ∑ s ∈ Finset.Iio r, gsoMu B r s • gsoVec B s -
          ∑ s ∈ Finset.Iio r, gsoMu B' r s • gsoVec B' s = c • B j := by
        rw [← Finset.sum_sub_distrib, show ∑ s ∈ Finset.Iio r,
            (gsoMu B r s • gsoVec B s - gsoMu B' r s • gsoVec B' s) =
            ∑ s ∈ Finset.Iio r, (c * gsoMu B j s) • gsoVec B s from
          Finset.sum_congr rfl fun s hs ↦ by
            rw [hg s hs, ← sub_smul]; congr 1; rw [gsoMu_def, gsoMu_def, gsoMu_def, hg s hs, hBi,
              inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring,
          ← Finset.sum_subset (s₁ := Finset.Iic j)
            (fun s hs ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hs).trans_lt hji)) fun s _ hs ↦ by
              rw [gsoMu_eq_zero_of_lt B (not_le.mp (by simpa using hs)), mul_zero, zero_smul],
          show Finset.Iic j = insert j (Finset.Iio j) by ext; simp [le_iff_eq_or_lt],
          Finset.sum_insert (by simp)]
        simp_rw [mul_smul]
        rw [gsoMu_self_smul_gsoVec, ← Finset.smul_sum, ← smul_add, ← eq_gsoVec_add_sum]
      rw [hBi, ← hsum]; abel
    · have hBr : B' r = B r := Function.update_of_ne hri _ B
      rw [gsoVec_eq_sub_sum B' r, gsoVec_eq_sub_sum B r, hBr]; congr 1
      exact Finset.sum_congr rfl fun s hs ↦ by rw [gsoMu_def, gsoMu_def, hg s hs, hBr]
/-- Pairwise size reduction at `j < i` leaves all Gram–Schmidt orthogonalized vectors unchanged. -/
theorem gsoVec_lllReducePair {B : Fin n → E} {i j : Fin n} (hji : j < i) :
    gsoVec (lllReducePair B i j) = gsoVec B := gsoVec_update_sub_smul B hji _
/-- Any prefix of the descending size-reduction loop at index `i` preserves `gsoVec`. -/
theorem gsoVec_lllReduceFrom (B : Fin n → E) (i : Fin n) (m : ℕ) (hm : m ≤ i.1) :
    gsoVec (lllReduceFrom B i m hm) = gsoVec B := by
  induction m generalizing B with | zero => rfl | succ m ih =>
    exact (ih _ _).trans (gsoVec_lllReducePair (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm))
/-- The inner reduction step `lllReduceStep B i` preserves all Gram–Schmidt vectors `gsoVec B`. -/
theorem gsoVec_lllReduceStep (B : Fin n → E) (i : Fin n) :
    gsoVec (lllReduceStep B i) = gsoVec B := gsoVec_lllReduceFrom B i i.1 le_rfl
private lemma lllReduceFromWithGSO_gsoVec_eq (B : Fin n → E) (i : Fin n) (m : ℕ) (hm : m ≤ i.1) :
    lllReduceFromWithGSO (gsoVec B) B i m hm = lllReduceFrom B i m hm := by
  induction m generalizing B with | zero => rfl | succ m ih =>
    let j : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    have hji : j < i := Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    change lllReduceFromWithGSO (gsoVec B)
        (Function.update B i (B i - (nearestInt (projectionCoeff (B i) (gsoVec B j)) : ℝ) • B j))
        i m (Nat.le_of_succ_le hm) = lllReduceFrom (lllReducePair B i j) i m (Nat.le_of_succ_le hm)
    rw [← gsoMu_eq_projectionCoeff B i j, ← lllReducePair_def B i j,
      ← gsoVec_lllReducePair hji, ih (lllReducePair B i j)]
/-- Executing the inner reduction step against a fixed initial `gsoVec B` equals `lllReduceStep`. -/
theorem lllReduceStepWithGSO_gsoVec_eq (B : Fin n → E) (i : Fin n) :
    lllReduceStepWithGSO (gsoVec B) B i = lllReduceStep B i :=
  lllReduceFromWithGSO_gsoVec_eq B i i.1 le_rfl
private lemma lllReduceFrom_apply_ne {B : Fin n → E} {i r : Fin n} (hr : r ≠ i)
    (m : ℕ) (hm : m ≤ i.1) : lllReduceFrom B i m hm r = B r := by
  induction m generalizing B with | zero => rfl | succ _ ih =>
    exact (ih _).trans (lllReducePair_apply_ne B i _ hr)
/-- The reduction step at index `i` leaves every vector `B r` with `r ≠ i` unchanged. -/
theorem lllReduceStep_apply_ne {B : Fin n → E} {i r : Fin n} (hr : r ≠ i) :
    lllReduceStep B i r = B r := lllReduceFrom_apply_ne hr i.1 le_rfl
/-- For `r ≠ i`, `gsoMu _ r s` is unchanged by `lllReduceStep B i`. -/
theorem gsoMu_lllReduceStep_of_ne {B : Fin n → E} {i r : Fin n} (hr : r ≠ i) (s : Fin n) :
    gsoMu (lllReduceStep B i) r s = gsoMu B r s := by
  rw [gsoMu_def, gsoMu_def, lllReduceStep_apply_ne hr, gsoVec_lllReduceStep]
private lemma gsoMu_lllReducePair_same (B : Fin n → E) {i k : Fin n} (hki : k < i) (s : Fin n) :
    gsoMu (lllReducePair B i k) i s =
      gsoMu B i s - (nearestInt (gsoMu B i k) : ℝ) * gsoMu B k s := by
  conv_lhs => rw [gsoMu_def]
  rw [gsoVec_lllReducePair hki, lllReducePair_apply_same, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, sub_div, mul_div_assoc, ← gsoMu_def, ← gsoMu_def]
private lemma abs_gsoMu_lllReducePair_self_le_half (B : Fin n → E) {i j : Fin n} (hji : j < i) :
    |gsoMu (lllReducePair B i j) i j| ≤ 1 / 2 := by
  by_cases hj : gsoVec B j = 0
  · rw [gsoMu_def, gsoVec_lllReducePair hji, hj, inner_zero_right, zero_div, abs_zero]; norm_num
  · have hjj : gsoMu B j j = 1 := by
      rw [gsoMu_def, inner_apply_gsoVec_self, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj))]
    rw [gsoMu_lllReducePair_same B hji j, hjj, mul_one]; exact abs_sub_nearestInt_le_half _
private lemma gsoMu_lllReduceFrom_of_le (B : Fin n → E) (i j : Fin n) (m : ℕ) (hm : m ≤ i.1)
    (hmj : m ≤ j.1) : gsoMu (lllReduceFrom B i m hm) i j = gsoMu B i j := by
  induction m generalizing B with | zero => rfl | succ m ih =>
    let k : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    have hki : k < i := Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    have hkj : k < j := Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmj)
    exact (ih (lllReducePair B i k) (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmj)).trans <| by
      rw [gsoMu_lllReducePair_same B hki j, gsoMu_eq_zero_of_lt B hkj, mul_zero, sub_zero]
private lemma abs_gsoMu_lllReduceFrom_le_half (B : Fin n → E) (i j : Fin n) (m : ℕ)
    (hm : m ≤ i.1) (hjm : j.1 < m) : |gsoMu (lllReduceFrom B i m hm) i j| ≤ 1 / 2 := by
  induction m generalizing B with | zero => exact absurd hjm (Nat.not_lt_zero _) | succ m ih =>
    let k : Fin n := ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩
    have hki : k < i := Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
    change |gsoMu (lllReduceFrom (lllReducePair B i k) i m (Nat.le_of_succ_le hm)) i j| ≤ 1 / 2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
    · exact ih (lllReducePair B i k) (Nat.le_of_succ_le hm) hlt
    · have hkj : k = j := Fin.ext heq.symm
      rw [hkj, gsoMu_lllReduceFrom_of_le (lllReducePair B i j) i j m
        (Nat.le_of_succ_le hm) (Nat.le_of_eq heq.symm)]
      exact abs_gsoMu_lllReducePair_self_le_half B (hkj ▸ hki)
/-- After `lllReduceStep B i`, every `gsoMu` entry at `(i, j)` with `j < i` has `|·| ≤ 1/2`. -/
theorem abs_gsoMu_lllReduceStep_le_half (B : Fin n → E) (i j : Fin n) (hji : j < i) :
    |gsoMu (lllReduceStep B i) i j| ≤ 1 / 2 :=
  abs_gsoMu_lllReduceFrom_le_half B i j i.1 le_rfl hji

omit [InnerProductSpace ℝ E] in
private lemma latticeOf_update_sub_zsmul_le (B : Fin n → E) (i j : Fin n) (m : ℤ) :
    latticeOf (Function.update B i (B i - m • B j)) ≤ latticeOf B := by
  rw [latticeOf_def, Submodule.span_le, Set.range_subset_iff]; intro r; by_cases hri : r = i
  · subst hri; rw [Function.update_self]; exact Submodule.sub_mem _ (basis_mem_latticeOf B r)
      (Submodule.smul_mem _ m (basis_mem_latticeOf B j))
  · rw [Function.update_of_ne hri]; exact basis_mem_latticeOf B r
private lemma latticeOf_lllReducePair {B : Fin n → E} {i j : Fin n} (hji : j ≠ i) :
    latticeOf (lllReducePair B i j) = latticeOf B := by
  let m : ℤ := nearestInt (gsoMu B i j)
  have hB : B = Function.update (lllReducePair B i j) i
      (lllReducePair B i j i - (-m) • lllReducePair B i j j) := by
    ext r; by_cases hri : r = i
    · subst hri; rw [Function.update_self, lllReducePair_apply_same, lllReducePair_apply_ne B r j
        hji, neg_zsmul, sub_neg_eq_add, Int.cast_smul_eq_zsmul ℝ m (B j), sub_add_cancel]
    · rw [Function.update_of_ne hri, lllReducePair_apply_ne B i j hri]
  refine le_antisymm ?_ ?_
  · rw [lllReducePair_def, Int.cast_smul_eq_zsmul ℝ m (B j)]
    exact latticeOf_update_sub_zsmul_le B i j m
  · conv_lhs => rw [hB]
    exact latticeOf_update_sub_zsmul_le (lllReducePair B i j) i j (-m)
private lemma latticeOf_lllReduceFrom (B : Fin n → E) (i : Fin n) (m : ℕ) (hm : m ≤ i.1) :
    latticeOf (lllReduceFrom B i m hm) = latticeOf B := by
  induction m generalizing B with | zero => rfl | succ m ih =>
    exact (ih _ _).trans
      (latticeOf_lllReducePair (Fin.ne_of_val_ne (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).ne))
/-- The inner reduction step `lllReduceStep B i` preserves `latticeOf B`. -/
theorem latticeOf_lllReduceStep (B : Fin n → E) (i : Fin n) :
    latticeOf (lllReduceStep B i) = latticeOf B := latticeOf_lllReduceFrom B i i.1 le_rfl

private lemma linearIndependent_iff_gsoVec_ne_zero {B : Fin n → E} :
    LinearIndependent ℝ B ↔ ∀ j : Fin n, gsoVec B j ≠ 0 := by
  refine ⟨fun hB j ↦ gsoVec_ne_zero hB j, fun hg ↦ Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  by_contra hnot; push Not at hnot; classical
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hs : s.Nonempty := let ⟨j, hj⟩ := hnot; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let k : Fin n := s.max' hs
  have hck : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hnorm : ‖gsoVec B k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg k))
  have hin : inner ℝ (∑ j : Fin n, c j • B j) (gsoVec B k) = c k * ‖gsoVec B k‖ ^ 2 := by
    rw [sum_inner, Finset.sum_eq_single k]
    · rw [inner_smul_left, RCLike.conj_to_real, inner_apply_gsoVec_self]
    · intro j _ hjk; rw [inner_smul_left, RCLike.conj_to_real]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have h0 := gsoMu_eq_zero_of_lt B hlt
        rw [gsoMu_def, div_eq_zero_iff] at h0; rw [h0.resolve_right hnorm, mul_zero]
      · have hcj : c j = 0 := by
          by_contra hne; exact not_lt_of_ge
            (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hgt
        rw [hcj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hc, inner_zero_left] at hin; exact mul_ne_zero hck hnorm hin.symm
/-- The inner reduction step `lllReduceStep B i` preserves `ℝ`-linear independence. -/
theorem linearIndependent_lllReduceStep_iff {B : Fin n → E} (i : Fin n) :
    LinearIndependent ℝ (lllReduceStep B i) ↔ LinearIndependent ℝ B := by
  simp only [linearIndependent_iff_gsoVec_ne_zero, gsoVec_lllReduceStep]
end ReductionInner

section ReductionEuclidean
variable {n k : ℕ}
private lemma isIntBasis_of_latticeOf_le {B B' : Fin n → EuclideanSpace ℝ (Fin k)}
    (h : IsIntBasis B) (hle : latticeOf B' ≤ latticeOf B) : IsIntBasis B' := by
  rw [isIntBasis_iff] at h ⊢; choose z hz using h; intro j r
  obtain ⟨c, hc⟩ := (mem_latticeOf_iff B (B' j)).mp (hle (basis_mem_latticeOf B' j))
  exact ⟨∑ s : Fin n, c s * z s r, by rw [← hc]; simp [hz, zsmul_eq_mul]⟩
private lemma isRatBasis_of_latticeOf_le {B B' : Fin n → EuclideanSpace ℝ (Fin k)}
    (h : IsRatBasis B) (hle : latticeOf B' ≤ latticeOf B) : IsRatBasis B' := by
  rw [isRatBasis_iff] at h ⊢; choose q hq using h; intro j r
  obtain ⟨c, hc⟩ := (mem_latticeOf_iff B (B' j)).mp (hle (basis_mem_latticeOf B' j))
  exact ⟨∑ s : Fin n, (c s : ℚ) * q s r, by rw [← hc]; simp [hq, zsmul_eq_mul]⟩
/-- The inner reduction step preserves integer coordinates in `ℝ^k`. -/
theorem IsIntBasis.lllReduceStep {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsIntBasis B)
    (i : Fin n) : IsIntBasis (Papers.arxiv_2410_22196.lllReduceStep B i) :=
  isIntBasis_of_latticeOf_le h (latticeOf_lllReduceStep B i).le
/-- The inner reduction step preserves rational coordinates in `ℝ^k`. -/
theorem IsRatBasis.lllReduceStep {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsRatBasis B)
    (i : Fin n) : IsRatBasis (Papers.arxiv_2410_22196.lllReduceStep B i) :=
  isRatBasis_of_latticeOf_le h (latticeOf_lllReduceStep B i).le
/-- The inner reduction step leaves the prefix-determinant basis size `basisSize B` unchanged. -/
theorem basisSize_lllReduceStep (B : Fin n → EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    basisSize (lllReduceStep B i) = basisSize B :=
  basisSize_eq_of_gsoVec_eq (gsoVec_lllReduceStep B i)
end ReductionEuclidean

section StateMachine
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Adjacent Lovász ordering condition at index `i` (`1 ≤ i.1`) with parameter `δ`. -/
def lllOrderingCond (δ : ℝ) (B : Fin n → E) (i : Fin n) (hi : 1 ≤ i.1) : Prop :=
  let hiprev := (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) Nat.zero_lt_one).trans i.2
  (δ - gsoMu B i ⟨i.1 - 1, hiprev⟩ ^ 2) * ‖gsoVec B ⟨i.1 - 1, hiprev⟩‖ ^ 2 ≤ ‖gsoVec B i‖ ^ 2
theorem lllOrderingCond_def (δ : ℝ) (B : Fin n → E) (i : Fin n) (hi : 1 ≤ i.1) :
    lllOrderingCond δ B i hi =
      ((δ - gsoMu B i ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ ^ 2) *
        ‖gsoVec B ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩‖ ^ 2 ≤
        ‖gsoVec B i‖ ^ 2) := rfl
@[simp, grind =] theorem lllOrderingCond_iff (δ : ℝ) (B : Fin n → E) (i : Fin n) (hi : 1 ≤ i.1) :
    lllOrderingCond δ B i hi ↔
      (δ - gsoMu B i ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ ^ 2) *
        ‖gsoVec B ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩‖ ^ 2 ≤
        ‖gsoVec B i‖ ^ 2 := Iff.rfl
/-- Predicate recording that one LLL iteration from state `s` performs an adjacent swap. -/
def lllDidSwap (δ : ℝ) (s : LLLState n E) : Prop :=
  ∃ (h1 : 1 ≤ s.idx) (hn : s.idx < n),
    ¬ lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1
theorem lllDidSwap_def (δ : ℝ) (s : LLLState n E) :
    lllDidSwap δ s = ∃ (h1 : 1 ≤ s.idx) (hn : s.idx < n),
      ¬ lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 := rfl
@[simp, grind =] theorem lllDidSwap_iff (δ : ℝ) (s : LLLState n E) :
    lllDidSwap δ s ↔ ∃ (h1 : 1 ≤ s.idx) (hn : s.idx < n),
      ¬ lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 := Iff.rfl
/-- If `lllDidSwap δ s` holds, then `s.idx < n`. -/
theorem lllDidSwap.idx_lt {δ : ℝ} {s : LLLState n E} (h : lllDidSwap δ s) : s.idx < n :=
  let ⟨_, hn, _⟩ := h; hn
/-- Single iteration of the LLL algorithm with parameter `δ`. -/
noncomputable def lllStep (δ : ℝ) (s : LLLState n E) : LLLState n E := by
  classical exact if h : 1 ≤ s.idx ∧ s.idx < n then
      let i : Fin n := ⟨s.idx, h.2⟩
      let iprev : Fin n := ⟨s.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.idx 1) h.2⟩
      let B' := lllReduceStep s.basis i
      if lllOrderingCond δ B' i h.1 then ⟨B', s.idx + 1⟩
      else ⟨B' ∘ Equiv.swap iprev i, max 1 (s.idx - 1)⟩
    else s
/-- Outside `1 ≤ s.idx ∧ s.idx < n`, `lllStep δ s` leaves `s` unchanged. -/
theorem lllStep_of_not_cond {δ : ℝ} {s : LLLState n E} (h : ¬ (1 ≤ s.idx ∧ s.idx < n)) :
    lllStep δ s = s := by classical unfold lllStep; simp only [h, ↓reduceDIte]
/-- Once `n ≤ s.idx`, `lllStep δ s` is a fixed point. -/
theorem lllStep_of_not_lt {δ : ℝ} {s : LLLState n E} (h : n ≤ s.idx) : lllStep δ s = s :=
  lllStep_of_not_cond fun ⟨_, hlt⟩ ↦ not_lt_of_ge h hlt
/-- When `1 ≤ s.idx < n` and `lllOrderingCond` holds after reducing, `lllStep` advances `idx`. -/
theorem lllStep_of_ordering {δ : ℝ} {s : LLLState n E} (h1 : 1 ≤ s.idx) (hn : s.idx < n)
    (hord : lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1) :
    lllStep δ s = ⟨lllReduceStep s.basis ⟨s.idx, hn⟩, s.idx + 1⟩ := by
  classical unfold lllStep; simp only [h1, hn, and_self, ↓reduceDIte, hord, ↓reduceIte]
/-- When `lllDidSwap δ s` holds, `lllStep` swaps `s.idx - 1` and `s.idx` and updates `idx`. -/
theorem lllStep_of_didSwap {δ : ℝ} {s : LLLState n E} (h : lllDidSwap δ s) :
    lllStep δ s = ⟨lllReduceStep s.basis ⟨s.idx, h.idx_lt⟩ ∘
      Equiv.swap ⟨s.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.idx 1) h.idx_lt⟩ ⟨s.idx, h.idx_lt⟩,
      max 1 (s.idx - 1)⟩ := by
  classical obtain ⟨h1, hn, hnot⟩ := h
  unfold lllStep; simp only [h1, hn, and_self, ↓reduceDIte, hnot, ↓reduceIte]
/-- Execution trace of the LLL algorithm starting from `lllInitState B`. -/
noncomputable def lllTrace (δ : ℝ) (B : Fin n → E) : ℕ → LLLState n E
  | 0 => lllInitState B | t + 1 => lllStep δ (lllTrace δ B t)
@[simp, grind =] theorem lllTrace_zero (δ : ℝ) (B : Fin n → E) :
    lllTrace δ B 0 = lllInitState B := rfl
@[simp, grind =] theorem lllTrace_succ (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    lllTrace δ B (t + 1) = lllStep δ (lllTrace δ B t) := rfl
private lemma lllTrace_eq_of_idx_ge {δ : ℝ} {B : Fin n → E} {t₀ t : ℕ}
    (ht₀ : n ≤ (lllTrace δ B t₀).idx) (hle : t₀ ≤ t) : lllTrace δ B t = lllTrace δ B t₀ := by
  induction hle with | refl => rfl | step _ ih => rw [lllTrace_succ, ih, lllStep_of_not_lt ht₀]
/-- Termination predicate for the LLL algorithm: eventually `n ≤ (lllTrace δ B t).idx`. -/
def LLLTerminates (δ : ℝ) (B : Fin n → E) : Prop := ∃ t : ℕ, n ≤ (lllTrace δ B t).idx
theorem lllTerminates_def (δ : ℝ) (B : Fin n → E) :
    LLLTerminates δ B = ∃ t : ℕ, n ≤ (lllTrace δ B t).idx := rfl
@[simp, grind =] theorem lllTerminates_iff (δ : ℝ) (B : Fin n → E) :
    LLLTerminates δ B ↔ ∃ t : ℕ, n ≤ (lllTrace δ B t).idx := Iff.rfl
/-- First iteration count `t` at which `n ≤ (lllTrace δ B t).idx`. -/
noncomputable def lllStopTime (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) : ℕ := by
  classical exact Nat.find h
/-- At `lllStopTime δ B h`, the termination condition `n ≤ idx` holds. -/
theorem lllStopTime_spec (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) :
    n ≤ (lllTrace δ B (lllStopTime δ B h)).idx := by classical exact Nat.find_spec h
/-- Strictly before `lllStopTime δ B h`, `(lllTrace δ B t).idx < n`. -/
theorem lllTrace_idx_lt_of_lt_stopTime {δ : ℝ} {B : Fin n → E} {h : LLLTerminates δ B} {t : ℕ}
    (ht : t < lllStopTime δ B h) : (lllTrace δ B t).idx < n := by
  classical exact not_le.mp (Nat.find_min h ht)
/-- `lllStopTime δ B h` is at most any `t` satisfying `n ≤ (lllTrace δ B t).idx`. -/
theorem lllStopTime_le_of_idx_ge {δ : ℝ} {B : Fin n → E} (h : LLLTerminates δ B) {t : ℕ}
    (ht : n ≤ (lllTrace δ B t).idx) : lllStopTime δ B h ≤ t := by
  classical exact Nat.find_min' h ht
/-- Characterization of `lllStopTime δ B h = T` by termination at `T` and `< n` before `T`. -/
theorem lllStopTime_eq_iff (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) (T : ℕ) :
    lllStopTime δ B h = T ↔
      n ≤ (lllTrace δ B T).idx ∧ ∀ t : Fin T, (lllTrace δ B t.1).idx < n := by
  refine ⟨fun heq ↦ heq ▸ ⟨lllStopTime_spec δ B h, fun t ↦ lllTrace_idx_lt_of_lt_stopTime t.2⟩,
    fun ⟨hT, hlt⟩ ↦ le_antisymm (lllStopTime_le_of_idx_ge h hT) ?_⟩
  by_contra hnot
  exact not_lt_of_ge (lllStopTime_spec δ B h) (hlt ⟨lllStopTime δ B h, not_le.mp hnot⟩)
/-- Output basis returned by the LLL algorithm at `lllStopTime δ B h`. -/
noncomputable def lllOutput (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) : Fin n → E :=
  (lllTrace δ B (lllStopTime δ B h)).basis
theorem lllOutput_def (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) :
    lllOutput δ B h = (lllTrace δ B (lllStopTime δ B h)).basis := rfl
/-- Any terminated state along `lllTrace δ B` has basis equal to `lllOutput δ B h`. -/
theorem lllOutput_eq_trace_of_idx_ge {δ : ℝ} {B : Fin n → E} (h : LLLTerminates δ B) {T : ℕ}
    (hT : n ≤ (lllTrace δ B T).idx) : lllOutput δ B h = (lllTrace δ B T).basis := by
  rw [lllOutput_def, lllTrace_eq_of_idx_ge (lllStopTime_spec δ B h) (lllStopTime_le_of_idx_ge h hT)]
/-- Relational predicate stating that `B_out` arises at a terminated step of `lllTrace δ B`. -/
def IsLLLOutput (δ : ℝ) (B B_out : Fin n → E) : Prop :=
  ∃ t : ℕ, n ≤ (lllTrace δ B t).idx ∧ (lllTrace δ B t).basis = B_out
theorem isLLLOutput_def (δ : ℝ) (B B_out : Fin n → E) :
    IsLLLOutput δ B B_out = ∃ t : ℕ, n ≤ (lllTrace δ B t).idx ∧ (lllTrace δ B t).basis = B_out :=
  rfl
@[simp, grind =] theorem isLLLOutput_iff (δ : ℝ) (B B_out : Fin n → E) :
    IsLLLOutput δ B B_out ↔ ∃ t : ℕ, n ≤ (lllTrace δ B t).idx ∧ (lllTrace δ B t).basis = B_out :=
  Iff.rfl
/-- `IsLLLOutput δ B B_out` holds iff the algorithm terminates and `B_out = lllOutput δ B h`. -/
theorem isLLLOutput_iff_exists_terminates (δ : ℝ) (B B_out : Fin n → E) :
    IsLLLOutput δ B B_out ↔ ∃ h : LLLTerminates δ B, B_out = lllOutput δ B h :=
  ⟨fun ⟨t, ht, hb⟩ ↦ ⟨⟨t, ht⟩, by rw [← hb, lllOutput_eq_trace_of_idx_ge ⟨t, ht⟩ ht]⟩,
    fun ⟨h, hB⟩ ↦ hB ▸ ⟨lllStopTime δ B h, lllStopTime_spec δ B h, rfl⟩⟩
/-- At every step `t`, `1 ≤ (lllTrace δ B t).idx`. -/
theorem one_le_lllTrace_idx (δ : ℝ) (B : Fin n → E) (t : ℕ) : 1 ≤ (lllTrace δ B t).idx := by
  induction t with | zero => simp | succ t ih =>
    rw [lllTrace_succ]; set s := lllTrace δ B t; by_cases hn : s.idx < n
    · by_cases hswap : lllDidSwap δ s
      · rw [lllStep_of_didSwap hswap]; exact le_max_left 1 _
      · have hord : lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ ih := by
          by_contra hnot; exact hswap ⟨ih, hn, hnot⟩
        rw [lllStep_of_ordering ih hn hord]; exact Nat.le_succ_of_le ih
    · rw [lllStep_of_not_lt (not_lt.mp hn)]; exact ih
/-- On an active non-swapping iteration of `lllTrace δ B`, `idx` increments by `1`. -/
theorem lllTrace_idx_succ_of_not_didSwap {δ : ℝ} {B : Fin n → E} {t : ℕ}
    (hn : (lllTrace δ B t).idx < n) (hnswap : ¬ lllDidSwap δ (lllTrace δ B t)) :
    (lllTrace δ B (t + 1)).idx = (lllTrace δ B t).idx + 1 := by
  have h1 := one_le_lllTrace_idx δ B t
  have hord : lllOrderingCond δ (lllReduceStep (lllTrace δ B t).basis ⟨_, hn⟩) ⟨_, hn⟩ h1 := by
    by_contra hnot; exact hnswap ⟨h1, hn, hnot⟩
  rw [lllTrace_succ, lllStep_of_ordering h1 hn hord]
/-- On a swapping iteration of `lllTrace δ B`, `idx` updates to `max 1 (idx - 1)`. -/
theorem lllTrace_idx_succ_of_didSwap {δ : ℝ} {B : Fin n → E} {t : ℕ}
    (hswap : lllDidSwap δ (lllTrace δ B t)) :
    (lllTrace δ B (t + 1)).idx = max 1 ((lllTrace δ B t).idx - 1) := by
  rw [lllTrace_succ, lllStep_of_didSwap hswap]
private lemma latticeOf_lllStep (δ : ℝ) (s : LLLState n E) :
    latticeOf (lllStep δ s).basis = latticeOf s.basis := by
  by_cases hc : 1 ≤ s.idx ∧ s.idx < n
  · by_cases hord : lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hc.2⟩) ⟨s.idx, hc.2⟩ hc.1
    · rw [lllStep_of_ordering hc.1 hc.2 hord, latticeOf_lllReduceStep]
    · rw [lllStep_of_didSwap ⟨hc.1, hc.2, hord⟩, latticeOf_comp_equiv, latticeOf_lllReduceStep]
  · rw [lllStep_of_not_cond hc]
/-- Every step of `lllTrace δ B` preserves `latticeOf B`. -/
theorem latticeOf_lllTrace (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    latticeOf (lllTrace δ B t).basis = latticeOf B := by
  induction t with | zero => rfl | succ _ ih => rw [lllTrace_succ, latticeOf_lllStep, ih]
/-- Whenever the LLL algorithm terminates on `B`, `lllOutput δ B h` generates `latticeOf B`. -/
theorem latticeOf_lllOutput (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) :
    latticeOf (lllOutput δ B h) = latticeOf B := latticeOf_lllTrace δ B (lllStopTime δ B h)
private lemma linearIndependent_lllStep_iff (δ : ℝ) (s : LLLState n E) :
    LinearIndependent ℝ (lllStep δ s).basis ↔ LinearIndependent ℝ s.basis := by
  by_cases hc : 1 ≤ s.idx ∧ s.idx < n
  · by_cases hord : lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hc.2⟩) ⟨s.idx, hc.2⟩ hc.1
    · rw [lllStep_of_ordering hc.1 hc.2 hord, linearIndependent_lllReduceStep_iff]
    · rw [lllStep_of_didSwap ⟨hc.1, hc.2, hord⟩]
      exact (linearIndependent_equiv (Equiv.swap _ _)).trans (linearIndependent_lllReduceStep_iff _)
  · rw [lllStep_of_not_cond hc]
/-- Every step of `lllTrace δ B` preserves `ℝ`-linear independence. -/
theorem linearIndependent_lllTrace_iff (δ : ℝ) {B : Fin n → E} (t : ℕ) :
    LinearIndependent ℝ (lllTrace δ B t).basis ↔ LinearIndependent ℝ B := by
  induction t with | zero => exact Iff.rfl | succ _ ih =>
    rw [lllTrace_succ, linearIndependent_lllStep_iff, ih]
/-- Whenever LLL terminates on `B`, `lllOutput δ B h` is `ℝ`-linearly independent iff `B` is. -/
theorem linearIndependent_lllOutput_iff (δ : ℝ) {B : Fin n → E} (h : LLLTerminates δ B) :
    LinearIndependent ℝ (lllOutput δ B h) ↔ LinearIndependent ℝ B :=
  linearIndependent_lllTrace_iff δ (lllStopTime δ B h)

/-- Prefix LLL loop invariant at 0-indexed `idx`: size-reduced and Lovász-ordered below `idx`. -/
def IsPrefixLLLReduced (δ : ℝ) (B : Fin n → E) (idx : ℕ) : Prop :=
  (∀ r s : Fin n, r.1 < idx → s < r → |gsoMu B r s| ≤ 1 / 2) ∧
    ∀ (r : Fin n) (hr : r.1 + 1 < n), r.1 + 1 < idx →
      (δ - gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2) * ‖gsoVec B r‖ ^ 2 ≤ ‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2
theorem isPrefixLLLReduced_def (δ : ℝ) (B : Fin n → E) (idx : ℕ) :
    IsPrefixLLLReduced δ B idx =
      ((∀ r s : Fin n, r.1 < idx → s < r → |gsoMu B r s| ≤ 1 / 2) ∧
        ∀ (r : Fin n) (hr : r.1 + 1 < n), r.1 + 1 < idx →
          (δ - gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2) * ‖gsoVec B r‖ ^ 2 ≤
            ‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2) := rfl
@[simp, grind =] theorem isPrefixLLLReduced_iff (δ : ℝ) (B : Fin n → E) (idx : ℕ) :
    IsPrefixLLLReduced δ B idx ↔
      (∀ r s : Fin n, r.1 < idx → s < r → |gsoMu B r s| ≤ 1 / 2) ∧
        ∀ (r : Fin n) (hr : r.1 + 1 < n), r.1 + 1 < idx →
          (δ - gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2) * ‖gsoVec B r‖ ^ 2 ≤
            ‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2 := Iff.rfl
private lemma isPrefixLLLReduced_one (δ : ℝ) (B : Fin n → E) : IsPrefixLLLReduced δ B 1 :=
  ⟨fun r s hr hsr ↦ by have : s.1 < r.1 := hsr; omega, fun _ _ hr1 ↦ by omega⟩
private lemma gsoVec_eq_of_lt_bound {B₁ B₂ : Fin n → E} {m : ℕ}
    (h : ∀ j : Fin n, j.1 < m → B₁ j = B₂ j) {r : Fin n} (hr : r.1 < m) :
    gsoVec B₁ r = gsoVec B₂ r := by
  suffices haux : ∀ (q : ℕ) (hqn : q < n), q < m → gsoVec B₁ ⟨q, hqn⟩ = gsoVec B₂ ⟨q, hqn⟩ from
    haux r.1 r.2 hr
  intro q; induction q using Nat.strong_induction_on with | ind q ih =>
    intro hqn hqm; let r' : Fin n := ⟨q, hqn⟩
    rw [gsoVec_eq_sub_sum B₁ r', gsoVec_eq_sub_sum B₂ r', h r' hqm]; congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsq : s.1 < q := Fin.lt_def.mp (Finset.mem_Iio.mp hs)
    rw [gsoMu_def, gsoMu_def, h r' hqm, ih s.1 hsq s.2 (hsq.trans hqm)]
private lemma gsoMu_eq_of_lt_bound {B₁ B₂ : Fin n → E} {m : ℕ}
    (h : ∀ j : Fin n, j.1 < m → B₁ j = B₂ j) {r s : Fin n} (hr : r.1 < m) (hs : s.1 < m) :
    gsoMu B₁ r s = gsoMu B₂ r s := by rw [gsoMu_def, gsoMu_def, h r hr, gsoVec_eq_of_lt_bound h hs]
private lemma isPrefixLLLReduced_lllStep {δ : ℝ} {s : LLLState n E}
    (hinv : IsPrefixLLLReduced δ s.basis s.idx) :
    IsPrefixLLLReduced δ (lllStep δ s).basis (lllStep δ s).idx := by
  by_cases hc : 1 ≤ s.idx ∧ s.idx < n
  · obtain ⟨h1, hn⟩ := hc; let i : Fin n := ⟨s.idx, hn⟩
    let iprev : Fin n := ⟨s.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.idx 1) hn⟩
    by_cases hord : lllOrderingCond δ (lllReduceStep s.basis i) i h1
    · rw [lllStep_of_ordering h1 hn hord]; refine ⟨fun r q hr hqr ↦ ?_, fun r hr hlt ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | hr_eq
        · rw [gsoMu_lllReduceStep_of_ne (Fin.ne_of_val_ne (by dsimp [i]; omega))]
          exact hinv.1 r q hr_lt hqr
        · have hri : r = i := Fin.ext hr_eq
          rw [hri]; exact abs_gsoMu_lllReduceStep_le_half s.basis i q (hri ▸ hqr)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hr_lt | hr_eq
        · rw [gsoMu_lllReduceStep_of_ne (Fin.ne_of_val_ne (by dsimp [i]; omega)),
            gsoVec_lllReduceStep]; exact hinv.2 r hr hr_lt
        · rw [show (⟨r.1 + 1, hr⟩ : Fin n) = i from Fin.ext hr_eq,
            show r = iprev from Fin.ext (by dsimp [iprev]; omega)]
          exact (lllOrderingCond_iff δ (lllReduceStep s.basis i) i h1).mp hord
    · rw [lllStep_of_didSwap ⟨h1, hn, hord⟩]; dsimp only
      rcases Nat.lt_or_ge s.idx 2 with hidx2 | hidx2
      · rw [show max 1 (s.idx - 1) = 1 by omega]; exact isPrefixLLLReduced_one δ _
      · rw [show max 1 (s.idx - 1) = s.idx - 1 by omega]
        have hprefix : ∀ j : Fin n, j.1 < s.idx - 1 →
            (lllReduceStep s.basis i ∘ Equiv.swap iprev i) j = s.basis j := fun j hj ↦ by
          have hj_i : j ≠ i := Fin.ne_of_val_ne (by dsimp [i]; omega)
          change lllReduceStep s.basis i (Equiv.swap iprev i j) = s.basis j
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [iprev]; omega)) hj_i,
            lllReduceStep_apply_ne hj_i]
        refine ⟨fun r q hr hqr ↦ ?_, fun r hr hlt ↦ ?_⟩
        · rw [gsoMu_eq_of_lt_bound hprefix hr (lt_trans (show q.1 < r.1 from hqr) hr)]
          exact hinv.1 r q (by omega) hqr
        · have hr' : r.1 < s.idx - 1 := by omega
          rw [gsoMu_eq_of_lt_bound hprefix (r := ⟨r.1 + 1, hr⟩) hlt hr',
            gsoVec_eq_of_lt_bound hprefix hr', gsoVec_eq_of_lt_bound hprefix (r := ⟨r.1 + 1, hr⟩)
              hlt]; exact hinv.2 r hr (by omega)
  · rw [lllStep_of_not_cond hc]; exact hinv
/-- Every state along `lllTrace δ B` satisfies `IsPrefixLLLReduced`. -/
theorem isPrefixLLLReduced_lllTrace (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    IsPrefixLLLReduced δ (lllTrace δ B t).basis (lllTrace δ B t).idx := by
  induction t with | zero => exact isPrefixLLLReduced_one δ B | succ _ ih =>
    rw [lllTrace_succ]; exact isPrefixLLLReduced_lllStep ih
/-- Any output of the LLL algorithm with parameter `δ` is Lovász-reduced with parameter `δ`. -/
theorem isLovaszReduced_of_isLLLOutput {δ : ℝ} {B B_out : Fin n → E}
    (hout : IsLLLOutput δ B B_out) : IsLovaszReduced δ B_out := by
  obtain ⟨t, ht, rfl⟩ := (isLLLOutput_iff δ B B_out).mp hout
  have hinv := isPrefixLLLReduced_lllTrace δ B t; rw [isLovaszReduced_iff, isSizeReduced_iff]
  exact ⟨fun r s hsr ↦ hinv.1 r s (r.2.trans_le ht) hsr, fun r hr ↦ hinv.2 r hr (hr.trans_le ht)⟩
/-- For `δ ∈ (1/4, 1)`, any output of the LLL algorithm is `δ`-LLL reduced. -/
theorem isDeltaLLLReduced_of_isLLLOutput {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1)
    {B B_out : Fin n → E} (hout : IsLLLOutput δ B B_out) : IsDeltaLLLReduced δ B_out :=
  (isDeltaLLLReduced_iff δ B_out).mpr ⟨hδ, isLovaszReduced_of_isLLLOutput hout⟩
/-- For `δ ∈ (1/4, 1)`, whenever LLL terminates on `B`, `lllOutput δ B h` is `δ`-LLL reduced. -/
theorem isDeltaLLLReduced_lllOutput {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (B : Fin n → E)
    (h : LLLTerminates δ B) : IsDeltaLLLReduced δ (lllOutput δ B h) :=
  isDeltaLLLReduced_of_isLLLOutput hδ ((isLLLOutput_iff_exists_terminates δ B _).mpr ⟨h, rfl⟩)
end StateMachine

section StateEuclidean
variable {n k : ℕ}
/-- Every basis along `lllTrace δ B` retains integer coordinates when `B` is integral. -/
theorem IsIntBasis.lllTrace {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsIntBasis B) (δ : ℝ)
    (t : ℕ) : IsIntBasis (Papers.arxiv_2410_22196.lllTrace δ B t).basis :=
  isIntBasis_of_latticeOf_le h (latticeOf_lllTrace δ B t).le
/-- `lllOutput δ B hT` retains integer coordinates when `B` has integer coordinates. -/
theorem IsIntBasis.lllOutput {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsIntBasis B) (δ : ℝ)
    (hT : LLLTerminates δ B) : IsIntBasis (Papers.arxiv_2410_22196.lllOutput δ B hT) :=
  h.lllTrace δ (lllStopTime δ B hT)
/-- Every basis along `lllTrace δ B` retains rational coordinates when `B` is rational. -/
theorem IsRatBasis.lllTrace {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsRatBasis B) (δ : ℝ)
    (t : ℕ) : IsRatBasis (Papers.arxiv_2410_22196.lllTrace δ B t).basis :=
  isRatBasis_of_latticeOf_le h (latticeOf_lllTrace δ B t).le
/-- `lllOutput δ B hT` retains rational coordinates when `B` has rational coordinates. -/
theorem IsRatBasis.lllOutput {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsRatBasis B) (δ : ℝ)
    (hT : LLLTerminates δ B) : IsRatBasis (Papers.arxiv_2410_22196.lllOutput δ B hT) :=
  h.lllTrace δ (lllStopTime δ B hT)
/-- On any non-swapping iteration of `lllTrace δ B`, `basisSize` is unchanged. -/
theorem basisSize_lllStep_eq_of_not_didSwap {δ : ℝ} {B : Fin n → EuclideanSpace ℝ (Fin k)} {t : ℕ}
    (hnswap : ¬ lllDidSwap δ (lllTrace δ B t)) :
    basisSize (lllTrace δ B (t + 1)).basis = basisSize (lllTrace δ B t).basis := by
  set s := lllTrace δ B t; have h1 : 1 ≤ s.idx := one_le_lllTrace_idx δ B t
  rw [lllTrace_succ]; by_cases hn : s.idx < n
  · have hord : lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 := by
      by_contra hnot; exact hnswap ⟨h1, hn, hnot⟩
    rw [lllStep_of_ordering h1 hn hord, basisSize_lllReduceStep]
  · rw [lllStep_of_not_lt (not_lt.mp hn)]
end StateEuclidean

section ScalarEquivariance
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Pairwise size reduction commutes with nonzero real scalar multiplication. -/
theorem lllReducePair_smul {c : ℝ} (hc : c ≠ 0) (B : Fin n → E) (i j : Fin n) :
    lllReducePair (c • B) i j = c • lllReducePair B i j := by
  ext r; by_cases hri : r = i
  · subst hri; change lllReducePair (c • B) r j r = c • lllReducePair B r j r
    rw [lllReducePair_apply_same, lllReducePair_apply_same, gsoMu_smul hc,
      Pi.smul_apply, Pi.smul_apply, smul_sub, smul_comm]
  · change lllReducePair (c • B) i j r = c • lllReducePair B i j r
    rw [lllReducePair_apply_ne _ i j hri, lllReducePair_apply_ne _ i j hri, Pi.smul_apply]
/-- Every prefix of the descending reduction loop commutes with nonzero scalar multiplication. -/
theorem lllReduceFrom_smul {c : ℝ} (hc : c ≠ 0) (B : Fin n → E) (i : Fin n) (m : ℕ)
    (hm : m ≤ i.1) : lllReduceFrom (c • B) i m hm = c • lllReduceFrom B i m hm := by
  induction m generalizing B with | zero => rfl | succ _ ih =>
    change lllReduceFrom (lllReducePair (c • B) i _) i _ _ = _
    rw [lllReducePair_smul hc]; exact ih _ _
/-- The inner reduction step commutes with nonzero real scalar multiplication. -/
theorem lllReduceStep_smul {c : ℝ} (hc : c ≠ 0) (B : Fin n → E) (i : Fin n) :
    lllReduceStep (c • B) i = c • lllReduceStep B i := lllReduceFrom_smul hc B i i.1 le_rfl
/-- `lllOrderingCond` is invariant under nonzero real scalar multiplication. -/
theorem lllOrderingCond_smul_iff {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (i : Fin n)
    (hi : 1 ≤ i.1) : lllOrderingCond δ (c • B) i hi ↔ lllOrderingCond δ B i hi := by
  let iprev : Fin n := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩
  rw [lllOrderingCond_iff, lllOrderingCond_iff]
  change (δ - gsoMu (c • B) i iprev ^ 2) * ‖gsoVec (c • B) iprev‖ ^ 2 ≤ ‖gsoVec (c • B) i‖ ^ 2 ↔
    (δ - gsoMu B i iprev ^ 2) * ‖gsoVec B iprev‖ ^ 2 ≤ ‖gsoVec B i‖ ^ 2
  rw [gsoMu_smul hc, gsoVec_smul]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (δ - gsoMu B i iprev ^ 2) * (c ^ 2 * ‖gsoVec B iprev‖ ^ 2) =
      c ^ 2 * ((δ - gsoMu B i iprev ^ 2) * ‖gsoVec B iprev‖ ^ 2) by ring]
  exact mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hc)
/-- `lllDidSwap` is invariant under scaling the state's basis by `c ≠ 0`. -/
theorem lllDidSwap_smul_iff {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (s : LLLState n E) :
    lllDidSwap δ ⟨c • s.basis, s.idx⟩ ↔ lllDidSwap δ s := by
  rw [lllDidSwap_iff, lllDidSwap_iff]; exact exists_congr fun _ ↦ exists_congr fun _ ↦
    not_congr <| by rw [lllReduceStep_smul hc, lllOrderingCond_smul_iff hc]
private lemma lllStep_smul {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (s : LLLState n E) :
    lllStep δ ⟨c • s.basis, s.idx⟩ = ⟨c • (lllStep δ s).basis, (lllStep δ s).idx⟩ := by
  by_cases h : 1 ≤ s.idx ∧ s.idx < n
  · obtain ⟨h1, hn⟩ := h
    by_cases hord : lllOrderingCond δ (lllReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1
    · have hord_c : lllOrderingCond δ (lllReduceStep (c • s.basis) ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 := by
        rwa [lllReduceStep_smul hc, lllOrderingCond_smul_iff hc]
      rw [lllStep_of_ordering (s := ⟨c • s.basis, s.idx⟩) h1 hn hord_c,
        lllStep_of_ordering h1 hn hord, lllReduceStep_smul hc]
    · rw [lllStep_of_didSwap ((lllDidSwap_smul_iff hc δ s).mpr ⟨h1, hn, hord⟩),
        lllStep_of_didSwap ⟨h1, hn, hord⟩, lllReduceStep_smul hc]; rfl
  · rw [lllStep_of_not_cond (s := ⟨c • s.basis, s.idx⟩) h, lllStep_of_not_cond h]
private lemma lllTrace_smul_eq {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    lllTrace δ (c • B) t = ⟨c • (lllTrace δ B t).basis, (lllTrace δ B t).idx⟩ := by
  induction t with | zero => rfl | succ _ ih => rw [lllTrace_succ, lllTrace_succ, ih,
    lllStep_smul hc]
/-- Scaling `B` by `c ≠ 0` scales `(lllTrace δ B t).basis` by `c` at every step `t`. -/
theorem lllTrace_basis_smul {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    (lllTrace δ (c • B) t).basis = c • (lllTrace δ B t).basis := by rw [lllTrace_smul_eq hc]
/-- Scaling `B` by `c ≠ 0` preserves `(lllTrace δ B t).idx` at every step `t`. -/
theorem lllTrace_idx_smul {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    (lllTrace δ (c • B) t).idx = (lllTrace δ B t).idx := by rw [lllTrace_smul_eq hc]
/-- Termination of the LLL algorithm is invariant under scaling `B` by `c ≠ 0`. -/
theorem lllTerminates_smul_iff {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) :
    LLLTerminates δ (c • B) ↔ LLLTerminates δ B := by
  simp only [lllTerminates_iff, lllTrace_idx_smul hc]
/-- Scaling `B` by `c ≠ 0` preserves `lllStopTime`. -/
theorem lllStopTime_smul {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) :
    lllStopTime δ (c • B) ((lllTerminates_smul_iff hc δ B).mpr h) = lllStopTime δ B h := by
  let hcB := (lllTerminates_smul_iff hc δ B).mpr h
  exact le_antisymm
    (lllStopTime_le_of_idx_ge hcB (by rw [lllTrace_idx_smul hc]; exact lllStopTime_spec δ B h))
    (lllStopTime_le_of_idx_ge h (by rw [← lllTrace_idx_smul hc]; exact lllStopTime_spec δ _ hcB))
/-- Scaling `B` by `c ≠ 0` scales `lllOutput` by `c`. -/
theorem lllOutput_smul {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (h : LLLTerminates δ B) :
    lllOutput δ (c • B) ((lllTerminates_smul_iff hc δ B).mpr h) = c • lllOutput δ B h := by
  rw [lllOutput_def, lllOutput_def, lllStopTime_smul hc, lllTrace_basis_smul hc]
end ScalarEquivariance

end Papers.arxiv_2410_22196

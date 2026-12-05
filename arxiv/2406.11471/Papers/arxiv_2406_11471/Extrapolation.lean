module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471 (v1), https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2406_11471.Preliminaries
public import Papers.arxiv_2406_11471.Decompositions
public import Papers.arxiv_2406_11471.NonnegFactorization
public import Papers.arxiv_2406_11471.UnmixingOptimization

/-!
# Tensor Extrapolation Methods (RRE, TET, ENTF-RRE, and ENTF-TET)

This module formalizes forward tensor differences, normalized linear extrapolation, Toeplitz limit
consistency, the $\gamma$-difference parameterization, Petrov–Galerkin projection methods (MPE, RRE,
and MMPE), Tensor Reduced Rank Extrapolation (RRE) via Einstein QR, Tensor Topological
$\varepsilon$-Transformation (TET) via matrix QR, finite-termination (Shanks) exact limit recovery,
and the accelerated ENTF-RRE and ENTF-TET unmixing cycles under standard Lean axioms for
`arXiv:2406.11471v1`.

## Main declarations

- `Papers.«arxiv-2406.11471».fwdDiff`, `Papers.«arxiv-2406.11471».fwdDiff2`,
  `Papers.«arxiv-2406.11471».stackSlices`, `Papers.«arxiv-2406.11471».stackFwdDiffs`,
  `Papers.«arxiv-2406.11471».stackFwdDiffs2`, `Papers.«arxiv-2406.11471».linearExtrapolate`:
  first and second forward differences, mode-`(N + 1)` slice stacking, and linear extrapolation.
- `Papers.«arxiv-2406.11471».tendsto_linearExtrapolate_var_of_sum_eq_one`,
  `Papers.«arxiv-2406.11471».tendsto_linearExtrapolate_of_sum_eq_one`,
  `Papers.«arxiv-2406.11471».forall_tendsto_linearExtrapolate_iff_sum_eq_one`: Toeplitz limit
  consistency sufficiency and necessity of $\sum_{j=0}^k \alpha_j = 1$.
- `Papers.«arxiv-2406.11471».gammaExtrapolate`, `Papers.«arxiv-2406.11471».alphaToGamma`,
  `Papers.«arxiv-2406.11471».gammaToAlpha`, `Papers.«arxiv-2406.11471».IsPetrovGalerkinProj`,
  `Papers.«arxiv-2406.11471».mpeTestFamily`, `Papers.«arxiv-2406.11471».rreTestFamily`,
  `Papers.«arxiv-2406.11471».mmpeTestFamily`: $\gamma$-parameterization bijection, summation by
  parts, Petrov–Galerkin projections, and RRE/MMPE equations.
- `Papers.«arxiv-2406.11471».rreObjective`, `Papers.«arxiv-2406.11471».eqrLeastSquaresSol`,
  `Papers.«arxiv-2406.11471».eqrLeastSquaresSol_unique_min`,
  `Papers.«arxiv-2406.11471».tensorRRE`, `Papers.«arxiv-2406.11471».tensorRRE_eq_limit`:
  Pythagorean E-QR least-squares optimality, Tensor RRE, and finite-termination limit recovery.
- `Papers.«arxiv-2406.11471».tetHankelMatrix`, `Papers.«arxiv-2406.11471».tetRhsVec`,
  `Papers.«arxiv-2406.11471».qrLeastSquaresSol`, `Papers.«arxiv-2406.11471».tensorTET`,
  `Papers.«arxiv-2406.11471».tensorTET_eq_limit`: Hankel moment system, QR optimality, Tensor TET,
  finite-termination limit recovery, and geometric-sequence Aitken benchmark.
- `Papers.«arxiv-2406.11471».entfRREStep`, `Papers.«arxiv-2406.11471».entfTETStep`,
  `Papers.«arxiv-2406.11471».entfRREIter`, `Papers.«arxiv-2406.11471».entfTETIter`:
  accelerated ENTF-RRE and ENTF-TET outer cycles with relative Frobenius stopping guard.

## Source correspondence

- Section 5, linear extrapolation and limit consistency (lines 676–681): `linearExtrapolate`,
  `tendsto_linearExtrapolate_var_of_sum_eq_one`, `tendsto_linearExtrapolate_of_sum_eq_one`,
  `forall_tendsto_linearExtrapolate_iff_sum_eq_one`.
- Section 5, Petrov–Galerkin orthogonality and $\gamma$-formulation (lines 682–699): `fwdDiff`,
  `fwdDiff2`, `stackSlices`, `stackFwdDiffs`, `stackFwdDiffs2`, `gammaExtrapolate`, `alphaToGamma`,
  `gammaToAlpha`, `gammaExtrapolate_eq_linearExtrapolate`,
  `linearExtrapolate_fwdDiff_eq_sub_stackFwdDiffs2`, `IsPetrovGalerkinProj`, `mpeTestFamily`,
  `rreTestFamily`, `mmpeTestFamily`, `isPetrovGalerkinProj_rre_gammaToAlpha_iff`,
  `isPetrovGalerkinProj_mmpe_iff`.
- Section 5, Tensor RRE and Algorithm 3 (lines 701–705, 720–741): `rreObjective`,
  `eqrLeastSquaresSol`, `frobNorm_lastModeVecProd_sub_sq_of_isEinsteinQR`,
  `eqrLeastSquaresSol_unique_min`, `tensorRRE`, `rreObjective_unique_min_of_einsteinRank_eq`,
  `tensorRRE_eq_limit`.
- Section 5, Tensor TET and Algorithm 4 (lines 706–719, 742–754): `tetHankelMatrix`, `tetRhsVec`,
  `qrLeastSquaresSol`, `qrLeastSquaresSol_eq_inv_mulVec`, `qrLeastSquaresSol_unique_min`,
  `tensorTET`, `tensorTET_eq_limit`.
- Section 5, Algorithms 5 and 6 (lines 755–792): `entfRREStep`, `entfTETStep`, `entfRREIter`,
  `entfTETIter`.
-/

@[expose] public section
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2406_11471

/-! ### 1. Forward Differences, Slice Stacking, and Normalized Linear Extrapolation -/

section ForwardDiffAndLinearExtrap
variable {N k : ℕ} {I : Fin N → ℕ}

/-- First forward difference `Δ X_n = X_{n+1} - X_n` of a tensor sequence `X : ℕ → Tensor I`. -/
def fwdDiff (X : ℕ → Tensor I) (n : ℕ) : Tensor I := X (n + 1) - X n
theorem fwdDiff_def (X : ℕ → Tensor I) (n : ℕ) : fwdDiff X n = X (n + 1) - X n := rfl
@[simp, grind =] theorem fwdDiff_apply (X : ℕ → Tensor I) (n : ℕ) (idx : MultiIdx I) :
    fwdDiff X n idx = X (n + 1) idx - X n idx := rfl
/-- Second forward difference `Δ² X_n = Δ(Δ X)_n` of a tensor sequence `X : ℕ → Tensor I`. -/
def fwdDiff2 (X : ℕ → Tensor I) (n : ℕ) : Tensor I := fwdDiff (fwdDiff X) n
theorem fwdDiff2_def (X : ℕ → Tensor I) (n : ℕ) : fwdDiff2 X n = fwdDiff (fwdDiff X) n := rfl
@[simp, grind =] theorem fwdDiff2_apply (X : ℕ → Tensor I) (n : ℕ) (idx : MultiIdx I) :
    fwdDiff2 X n idx = X (n + 2) idx - (X (n + 1) idx + X (n + 1) idx) + X n idx := by
  simp only [fwdDiff2_def, fwdDiff_apply]; ring
/-- Explicit three-point expansion `Δ² X_n = X_{n+2} - 2 • X_{n+1} + X_n`. -/
theorem fwdDiff2_eq (X : ℕ → Tensor I) (n : ℕ) :
    fwdDiff2 X n = X (n + 2) - (2 : ℝ) • X (n + 1) + X n := by
  ext idx; simp only [fwdDiff2_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Stack `k` order-`N` tensors `F : Fin k → Tensor I` along mode `N + 1`. -/
def stackSlices (F : Fin k → Tensor I) : Tensor (Fin.append I ![k]) :=
  fun idx ↦ let p := splitIdxEquiv I ![k] idx; F (singleIdxEquiv k p.2) p.1
theorem stackSlices_def (F : Fin k → Tensor I) :
    stackSlices F = fun idx ↦ let p := splitIdxEquiv I ![k] idx; F (singleIdxEquiv k p.2) p.1 := rfl
@[simp, grind =] theorem stackSlices_apply_joinIdx (F : Fin k → Tensor I) (i : MultiIdx I)
    (j : MultiIdx ![k]) : stackSlices F (joinIdx i j) = F (singleIdxEquiv k j) i := by
  simp [stackSlices_def]
/-- Right slice of `stackSlices F` at `j : MultiIdx ![k]` recovers `F (singleIdxEquiv k j)`. -/
@[simp] theorem rightSlice_stackSlices (F : Fin k → Tensor I) (j : MultiIdx ![k]) :
    rightSlice (stackSlices F) j = F (singleIdxEquiv k j) := by ext i; simp
/-- Contracting `stackSlices F` along mode `N + 1` with `γ : Fin k → ℝ` forms `∑ j, γ j • F j`. -/
theorem lastModeVecProd_stackSlices (F : Fin k → Tensor I) (γ : Fin k → ℝ) :
    lastModeVecProd (stackSlices F) γ = ∑ j : Fin k, γ j • F j := by
  ext i; simp [Finset.sum_apply, mul_comm]
/-- Stacked first forward-difference tensor `[Δ X_n, …, Δ X_{n+k-1}]`. -/
def stackFwdDiffs (X : ℕ → Tensor I) (n k : ℕ) : Tensor (Fin.append I ![k]) :=
  stackSlices fun j : Fin k ↦ fwdDiff X (n + j.1)
theorem stackFwdDiffs_def (X : ℕ → Tensor I) (n k : ℕ) :
    stackFwdDiffs X n k = stackSlices fun j : Fin k ↦ fwdDiff X (n + j.1) := rfl
/-- Stacked second forward-difference tensor `[Δ² X_n, …, Δ² X_{n+k-1}]`. -/
def stackFwdDiffs2 (X : ℕ → Tensor I) (n k : ℕ) : Tensor (Fin.append I ![k]) :=
  stackSlices fun j : Fin k ↦ fwdDiff2 X (n + j.1)
theorem stackFwdDiffs2_def (X : ℕ → Tensor I) (n k : ℕ) :
    stackFwdDiffs2 X n k = stackSlices fun j : Fin k ↦ fwdDiff2 X (n + j.1) := rfl
/-- Linear extrapolation `T_n^k = ∑_{j=0}^k α_j X_{n+j}` of a tensor sequence `X`. -/
def linearExtrapolate (X : ℕ → Tensor I) (α : Fin (k + 1) → ℝ) (n : ℕ) : Tensor I :=
  ∑ j : Fin (k + 1), α j • X (n + j.1)
theorem linearExtrapolate_def (X : ℕ → Tensor I) (α : Fin (k + 1) → ℝ) (n : ℕ) :
    linearExtrapolate X α n = ∑ j : Fin (k + 1), α j • X (n + j.1) := rfl
@[simp, grind =] theorem linearExtrapolate_apply (X : ℕ → Tensor I) (α : Fin (k + 1) → ℝ) (n : ℕ)
    (idx : MultiIdx I) :
    linearExtrapolate X α n idx = ∑ j : Fin (k + 1), α j * X (n + j.1) idx := by
  simp [linearExtrapolate_def, Finset.sum_apply]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Bounded variable-weight Toeplitz consistency.** If `∑ j, α n j = 1` for all `n` and `|α n j|`
is uniformly bounded, then `X_n → Xbar` implies `linearExtrapolate X (α n) n → Xbar`. -/
theorem tendsto_linearExtrapolate_var_of_sum_eq_one {X : ℕ → Tensor I} {Xbar : Tensor I}
    {α : ℕ → Fin (k + 1) → ℝ} (hsum : ∀ n, ∑ j : Fin (k + 1), α n j = 1)
    (hbdd : ∃ C : ℝ, ∀ n (j : Fin (k + 1)), |α n j| ≤ C)
    (hX : Filter.Tendsto X Filter.atTop (nhds Xbar)) :
    Filter.Tendsto (fun n ↦ linearExtrapolate X (α n) n) Filter.atTop (nhds Xbar) := by
  obtain ⟨C, hC⟩ := hbdd
  rw [tendsto_pi_nhds] at hX ⊢; intro idx
  have hshift : ∀ j : Fin (k + 1),
      Filter.Tendsto (fun n ↦ |C| * |X (n + j.1) idx - Xbar idx|) Filter.atTop (nhds 0) := by
    intro j; have hj := (hX idx).comp (Filter.tendsto_add_atTop_nat j.1)
    have hsub : Filter.Tendsto (fun n ↦ |X (n + j.1) idx - Xbar idx|) Filter.atTop (nhds 0) := by
      simpa using (hj.sub (tendsto_const_nhds (x := Xbar idx))).abs
    simpa using hsub.const_mul |C|
  have hzero : Filter.Tendsto
      (fun n ↦ ∑ j : Fin (k + 1), |C| * |X (n + j.1) idx - Xbar idx|) Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ hshift j
  have habs : ∀ n, |linearExtrapolate X (α n) n idx - Xbar idx| ≤
      ∑ j : Fin (k + 1), |C| * |X (n + j.1) idx - Xbar idx| := by
    intro n
    have hid : linearExtrapolate X (α n) n idx - Xbar idx =
        ∑ j : Fin (k + 1), α n j * (X (n + j.1) idx - Xbar idx) := by
      simp [linearExtrapolate_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum n]
    rw [hid]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hC n j).trans (le_abs_self C)) (abs_nonneg _)
  have hdiff : Filter.Tendsto
      (fun n ↦ linearExtrapolate X (α n) n idx - Xbar idx) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero
      (Filter.Eventually.of_forall fun n ↦ neg_le_of_abs_le (habs n))
      (Filter.Eventually.of_forall fun n ↦ (le_abs_self _).trans (habs n))
  simpa using hdiff.add (tendsto_const_nhds (x := Xbar idx))

/-- **Fixed-weight Toeplitz consistency.** If `∑ j, α j = 1` and `X_n → Xbar`, then
`linearExtrapolate X α n → Xbar`. -/
theorem tendsto_linearExtrapolate_of_sum_eq_one {X : ℕ → Tensor I} {Xbar : Tensor I}
    {α : Fin (k + 1) → ℝ} (hsum : ∑ j : Fin (k + 1), α j = 1)
    (hX : Filter.Tendsto X Filter.atTop (nhds Xbar)) :
    Filter.Tendsto (linearExtrapolate X α) Filter.atTop (nhds Xbar) :=
  tendsto_linearExtrapolate_var_of_sum_eq_one (fun _ ↦ hsum)
    ⟨∑ i : Fin (k + 1), |α i|, fun _ j ↦
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (α i)) (Finset.mem_univ j)⟩ hX

/-- **Toeplitz normalization necessity and sufficiency.** On a nonempty tensor carrier
(`0 < ∏ m, I m`), `linearExtrapolate · α` preserves the limit of every convergent sequence if and
only if `∑ j, α j = 1`. -/
theorem forall_tendsto_linearExtrapolate_iff_sum_eq_one (hI : 0 < ∏ m : Fin N, I m)
    (α : Fin (k + 1) → ℝ) :
    (∀ (X : ℕ → Tensor I) (Xbar : Tensor I),
      Filter.Tendsto X Filter.atTop (nhds Xbar) →
        Filter.Tendsto (linearExtrapolate X α) Filter.atTop (nhds Xbar)) ↔
      ∑ j : Fin (k + 1), α j = 1 := by
  refine ⟨fun h ↦ ?_, fun hsum _ _ hX ↦ tendsto_linearExtrapolate_of_sum_eq_one hsum hX⟩
  obtain ⟨idx₀⟩ : Nonempty (MultiIdx I) := by rwa [← Fintype.card_pos_iff, card_multiIdx]
  have h1 := h (fun _ ↦ 1) 1 tendsto_const_nhds
  have hcoord : Filter.Tendsto (fun _ : ℕ ↦ ∑ j : Fin (k + 1), α j) Filter.atTop (nhds 1) := by
    simpa [linearExtrapolate_apply] using (tendsto_pi_nhds.mp h1) idx₀
  exact tendsto_nhds_unique tendsto_const_nhds hcoord
end ForwardDiffAndLinearExtrap

/-! ### 2. $\gamma$-Difference Parameterization and Petrov–Galerkin Projections -/

section GammaAndPetrovGalerkin
variable {N k : ℕ} {I : Fin N → ℕ}
/-- $\gamma$-difference extrapolation `T_n^k = X_n - [Δ X_n, …, Δ X_{n+k-1}] \bar{×}_{N+1} γ`. -/
def gammaExtrapolate (X : ℕ → Tensor I) (n : ℕ) (γ : Fin k → ℝ) : Tensor I :=
  X n - lastModeVecProd (stackFwdDiffs X n k) γ
theorem gammaExtrapolate_def (X : ℕ → Tensor I) (n : ℕ) (γ : Fin k → ℝ) :
    gammaExtrapolate X n γ = X n - lastModeVecProd (stackFwdDiffs X n k) γ := rfl
/-- Map normalized weights `α : Fin (k + 1) → ℝ` to difference weights `γ_i = -∑_{j ≥ i+1} α_j`. -/
def alphaToGamma (α : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun i ↦ -∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.1 + 1 ≤ j.1), α j
theorem alphaToGamma_def (α : Fin (k + 1) → ℝ) : alphaToGamma α =
    fun i ↦ -∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.1 + 1 ≤ j.1), α j := rfl
@[simp, grind =] theorem alphaToGamma_apply (α : Fin (k + 1) → ℝ) (i : Fin k) :
    alphaToGamma α i =
      -∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ i.1 + 1 ≤ j.1), α j := rfl
/-- Map difference weights `γ : Fin k → ℝ` to normalized weights `α : Fin (k + 1) → ℝ`
(`1 + γ_0` at `0`, `γ_j - γ_{j-1}` for `0 < j < k`, `-γ_{k-1}` at `k`, and `1` when `k = 0`). -/
def gammaToAlpha (γ : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  fun j ↦ (if j.1 = 0 then (1 : ℝ) else 0) +
    (if h₁ : j.1 < k then γ ⟨j.1, h₁⟩ else 0) -
    (if h₂ : 0 < j.1 then γ ⟨j.1 - 1, by omega⟩ else 0)
theorem gammaToAlpha_def (γ : Fin k → ℝ) :
    gammaToAlpha γ = fun j ↦ (if j.1 = 0 then (1 : ℝ) else 0) +
      (if h₁ : j.1 < k then γ ⟨j.1, h₁⟩ else 0) -
      (if h₂ : 0 < j.1 then γ ⟨j.1 - 1, by omega⟩ else 0) := rfl
/-- Entry `0` of `gammaToAlpha γ` when `0 < k` equals `1 + γ_0`. -/
theorem gammaToAlpha_zero_of_pos (γ : Fin k → ℝ) (hk : 0 < k) :
    gammaToAlpha γ 0 = 1 + γ ⟨0, hk⟩ := by simp [gammaToAlpha_def, hk]
/-- Interior entry `0 < j < k` of `gammaToAlpha γ` equals `γ_j - γ_{j-1}`. -/
theorem gammaToAlpha_interior (γ : Fin k → ℝ) {j : Fin (k + 1)} (h0 : 0 < j.1) (hk : j.1 < k) :
    gammaToAlpha γ j = γ ⟨j.1, hk⟩ - γ ⟨j.1 - 1, by omega⟩ := by
  simp [gammaToAlpha_def, h0.ne', h0, hk]
/-- Final entry `Fin.last k` of `gammaToAlpha γ` when `0 < k` equals `-γ_{k-1}`. -/
theorem gammaToAlpha_last_of_pos (γ : Fin k → ℝ) (hk : 0 < k) :
    gammaToAlpha γ (Fin.last k) = -γ ⟨k - 1, by omega⟩ := by simp [gammaToAlpha_def, hk.ne', hk]

private lemma sum_ite_val_eq_zero {M : Type*} [AddCommMonoid M] (v : M) :
    (∑ j : Fin (k + 1), if j.1 = 0 then v else 0) = v := by rw [Fin.sum_univ_succ]; simp
private lemma sum_dite_val_lt {M : Type*} [AddCommMonoid M] (f : Fin k → M) :
    (∑ j : Fin (k + 1), if h : j.1 < k then f ⟨j.1, h⟩ else 0) = ∑ i : Fin k, f i := by
  rw [Fin.sum_univ_castSucc]; simp
private lemma sum_dite_val_pos {M : Type*} [AddCommMonoid M] (f : Fin k → M) :
    (∑ j : Fin (k + 1), if h : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0) = ∑ i : Fin k, f i := by
  rw [Fin.sum_univ_succ]; simp

/-- Every `gammaToAlpha γ` satisfies the normalization condition `∑ j, gammaToAlpha γ j = 1`. -/
@[simp] theorem sum_gammaToAlpha (γ : Fin k → ℝ) :
    ∑ j : Fin (k + 1), gammaToAlpha γ j = 1 := by
  simp only [gammaToAlpha_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_ite_val_eq_zero, sum_dite_val_lt, sum_dite_val_pos, add_sub_cancel_right]

/-- `alphaToGamma` is a left inverse to `gammaToAlpha`. -/
@[simp] theorem alphaToGamma_gammaToAlpha (γ : Fin k → ℝ) :
    alphaToGamma (gammaToAlpha γ) = γ := by
  ext i
  let u : ℕ → ℝ := fun m ↦ if i.1 + 1 ≤ m then -1 else 0
  have hlhs : alphaToGamma (gammaToAlpha γ) i =
      ∑ j : Fin (k + 1), gammaToAlpha γ j * u j.1 := by
    rw [alphaToGamma_apply, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [u]; split_ifs <;> ring
  rw [hlhs]
  simp only [gammaToAlpha_def, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin (k + 1), (if j.1 = 0 then (1 : ℝ) else 0) * u j.1) = 0 := by
    rw [Fin.sum_univ_succ]; simp [u]
  have h2 : (∑ j : Fin (k + 1), (if h₁ : j.1 < k then γ ⟨j.1, h₁⟩ else 0) * u j.1) =
      ∑ r : Fin k, γ r * u r.1 := by rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  have h3 : (∑ j : Fin (k + 1), (if h₂ : 0 < j.1 then γ ⟨j.1 - 1, by omega⟩ else 0) * u j.1) =
      ∑ r : Fin k, γ r * u (r.1 + 1) := by rw [Fin.sum_univ_succ]; simp
  rw [h1, zero_add, h2, h3, ← Finset.sum_sub_distrib]
  have hdiff : ∀ r : Fin k, γ r * u r.1 - γ r * u (r.1 + 1) = if r = i then γ i else 0 := by
    intro r; by_cases hri : r = i
    · subst hri; simp [u]
    · have hval : r.1 ≠ i.1 := Fin.val_ne_of_ne hri
      dsimp only [u]; simp only [hri, ↓reduceIte]; split_ifs <;> [ring; omega; omega; ring]
  simp [hdiff]

/-- On the affine hyperplane `∑ j, α j = 1`, `gammaToAlpha` is a left inverse to `alphaToGamma`. -/
theorem gammaToAlpha_alphaToGamma {α : Fin (k + 1) → ℝ} (hsum : ∑ j : Fin (k + 1), α j = 1) :
    gammaToAlpha (alphaToGamma α) = α := by
  let S : ℕ → ℝ := fun m ↦ ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) ↦ m ≤ x.1), α x
  ext j
  have hpart1 : (if j.1 = 0 then (1 : ℝ) else 0) -
      (if h₂ : 0 < j.1 then alphaToGamma α ⟨j.1 - 1, by omega⟩ else 0) = S j.1 := by
    by_cases hj0 : j.1 = 0
    · simp [hj0, S, hsum]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hsub : j.1 - 1 + 1 = j.1 := by omega
      simp [hj0, hjpos, alphaToGamma_apply, hsub, S]
  have hpart2 : (if h₁ : j.1 < k then alphaToGamma α ⟨j.1, h₁⟩ else 0) = -S (j.1 + 1) := by
    by_cases hjk : j.1 < k
    · simp [hjk, alphaToGamma_apply, S]
    · have hjk_eq : j.1 = k := by omega
      simp only [hjk_eq, lt_self_iff_false, ↓reduceDIte, S]; symm; rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun x hx ↦ absurd (Finset.mem_filter.mp hx).2 (by omega)
  have hstep : S j.1 - S (j.1 + 1) = α j := by
    have hunion : Finset.univ.filter (fun x : Fin (k + 1) ↦ j.1 ≤ x.1) =
        insert j (Finset.univ.filter (fun x : Fin (k + 1) ↦ j.1 + 1 ≤ x.1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun hle ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (Fin.ext heq.symm)
        · exact Or.inr hlt
      · rintro (rfl | hlt) <;> omega
    have hnotmem : j ∉ Finset.univ.filter (fun x : Fin (k + 1) ↦ j.1 + 1 ≤ x.1) := by simp
    dsimp only [S]; rw [hunion, Finset.sum_insert hnotmem, add_sub_cancel_right]
  calc gammaToAlpha (alphaToGamma α) j
      = ((if j.1 = 0 then (1 : ℝ) else 0) -
          (if h₂ : 0 < j.1 then alphaToGamma α ⟨j.1 - 1, by omega⟩ else 0)) +
        (if h₁ : j.1 < k then alphaToGamma α ⟨j.1, h₁⟩ else 0) := by rw [gammaToAlpha_def]; ring
    _ = S j.1 - S (j.1 + 1) := by rw [hpart1, hpart2]; ring
    _ = α j := hstep

/-- General summation-by-parts identity for `linearExtrapolate V (gammaToAlpha γ) n`. -/
theorem linearExtrapolate_gammaToAlpha_eq_sub_sum_fwdDiff (V : ℕ → Tensor I) (n : ℕ)
    (γ : Fin k → ℝ) :
    linearExtrapolate V (gammaToAlpha γ) n = V n - ∑ i : Fin k, γ i • fwdDiff V (n + i.1) := by
  rw [linearExtrapolate_def]
  simp only [gammaToAlpha_def, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin (k + 1), (if j.1 = 0 then (1 : ℝ) else 0) • V (n + j.1)) = V n := by
    rw [Fin.sum_univ_succ]; simp
  have h2 : (∑ j : Fin (k + 1),
      (if h₁ : j.1 < k then γ ⟨j.1, h₁⟩ else 0) • V (n + j.1)) =
      ∑ i : Fin k, γ i • V (n + i.1) := by rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  have h3 : (∑ j : Fin (k + 1),
      (if h₂ : 0 < j.1 then γ ⟨j.1 - 1, by omega⟩ else 0) • V (n + j.1)) =
      ∑ i : Fin k, γ i • V (n + i.1 + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add, Fin.val_succ,
      Nat.add_pos_right _ Nat.one_pos, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]
  have hdiff : (∑ i : Fin k, γ i • V (n + i.1)) - (∑ i : Fin k, γ i • V (n + i.1 + 1)) =
      -∑ i : Fin k, γ i • fwdDiff V (n + i.1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fwdDiff_def, smul_sub, neg_sub]
  rw [h1, h2, h3, add_sub_assoc, hdiff, sub_eq_add_neg]

/-- **Summation-by-parts equivalence between `gammaExtrapolate` and `linearExtrapolate`.** -/
theorem gammaExtrapolate_eq_linearExtrapolate (X : ℕ → Tensor I) (n : ℕ) (γ : Fin k → ℝ) :
    gammaExtrapolate X n γ = linearExtrapolate X (gammaToAlpha γ) n := by
  rw [linearExtrapolate_gammaToAlpha_eq_sub_sum_fwdDiff, gammaExtrapolate_def, stackFwdDiffs_def,
    lastModeVecProd_stackSlices]
/-- Every normalized linear extrapolation `∑ j, α j = 1` equals `gammaExtrapolate` at
`alphaToGamma α`. -/
theorem linearExtrapolate_eq_gammaExtrapolate_alphaToGamma (X : ℕ → Tensor I) (n : ℕ)
    {α : Fin (k + 1) → ℝ} (hsum : ∑ j : Fin (k + 1), α j = 1) :
    linearExtrapolate X α n = gammaExtrapolate X n (alphaToGamma α) := by
  rw [gammaExtrapolate_eq_linearExtrapolate, gammaToAlpha_alphaToGamma hsum]
/-- **First-difference residual identity.** Applying `gammaToAlpha γ` to first differences produces
`Δ X_n - [Δ² X_n, …, Δ² X_{n+k-1}] \bar{×}_{N+1} γ`. -/
theorem linearExtrapolate_fwdDiff_eq_sub_stackFwdDiffs2 (X : ℕ → Tensor I) (n : ℕ)
    (γ : Fin k → ℝ) :
    ∑ j : Fin (k + 1), gammaToAlpha γ j • fwdDiff X (n + j.1) =
      fwdDiff X n - lastModeVecProd (stackFwdDiffs2 X n k) γ := by
  simpa only [linearExtrapolate_def, stackFwdDiffs2_def, lastModeVecProd_stackSlices, fwdDiff2_def]
    using linearExtrapolate_gammaToAlpha_eq_sub_sum_fwdDiff (fwdDiff X) n γ

private lemma tensorInner_sum_left {d : ℕ} {D : Fin d → ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Tensor D) (V : Tensor D) :
    tensorInner (∑ a ∈ s, f a) V = ∑ a ∈ s, tensorInner (f a) V := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, tensorInner_add_left, ih, Finset.sum_insert ha]
private lemma tensorInner_sum_right {d : ℕ} {D : Fin d → ℕ} {ι : Type*} (U : Tensor D)
    (s : Finset ι) (f : ι → Tensor D) :
    tensorInner U (∑ a ∈ s, f a) = ∑ a ∈ s, tensorInner U (f a) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, tensorInner_add_right, ih, Finset.sum_insert ha]

/-- Petrov–Galerkin projection condition for normalized extrapolation weights `α` against `k` test
tensors `Y : Fin k → Tensor I`. -/
def IsPetrovGalerkinProj (Y : Fin k → Tensor I) (X : ℕ → Tensor I) (n : ℕ)
    (α : Fin (k + 1) → ℝ) : Prop :=
  (∑ j : Fin (k + 1), α j = 1) ∧
    ∀ i : Fin k, tensorInner (Y i) (∑ j : Fin (k + 1), α j • fwdDiff X (n + j.1)) = 0
theorem isPetrovGalerkinProj_def (Y : Fin k → Tensor I) (X : ℕ → Tensor I) (n : ℕ)
    (α : Fin (k + 1) → ℝ) : IsPetrovGalerkinProj Y X n α =
      ((∑ j : Fin (k + 1), α j = 1) ∧
        ∀ i : Fin k, tensorInner (Y i) (∑ j : Fin (k + 1), α j • fwdDiff X (n + j.1)) = 0) := rfl
@[simp, grind =] theorem isPetrovGalerkinProj_iff {Y : Fin k → Tensor I} {X : ℕ → Tensor I}
    {n : ℕ} {α : Fin (k + 1) → ℝ} :
    IsPetrovGalerkinProj Y X n α ↔
      (∑ j : Fin (k + 1), α j = 1) ∧
        ∀ i : Fin k, tensorInner (Y i) (∑ j : Fin (k + 1), α j • fwdDiff X (n + j.1)) = 0 :=
  Iff.rfl
/-- Scalar-sum expansion of the Petrov–Galerkin orthogonality equations. -/
theorem isPetrovGalerkinProj_iff_sum_inner {Y : Fin k → Tensor I} {X : ℕ → Tensor I}
    {n : ℕ} {α : Fin (k + 1) → ℝ} :
    IsPetrovGalerkinProj Y X n α ↔
      (∑ j : Fin (k + 1), α j = 1) ∧
        ∀ i : Fin k, ∑ j : Fin (k + 1), tensorInner (Y i) (fwdDiff X (n + j.1)) * α j = 0 := by
  rw [isPetrovGalerkinProj_iff]; refine and_congr_right' (forall_congr' fun i ↦ ?_)
  have hexp : tensorInner (Y i) (∑ j : Fin (k + 1), α j • fwdDiff X (n + j.1)) =
      ∑ j : Fin (k + 1), tensorInner (Y i) (fwdDiff X (n + j.1)) * α j := by
    rw [tensorInner_sum_right]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tensorInner_smul_right, mul_comm]
  rw [hexp]
/-- Minimal Polynomial Extrapolation (MPE) test family `Y_i = Δ X_{n+i}`. -/
def mpeTestFamily (X : ℕ → Tensor I) (n k : ℕ) : Fin k → Tensor I := fun i ↦ fwdDiff X (n + i.1)
theorem mpeTestFamily_def (X : ℕ → Tensor I) (n k : ℕ) :
    mpeTestFamily X n k = fun i ↦ fwdDiff X (n + i.1) := rfl
@[simp, grind =] theorem mpeTestFamily_apply (X : ℕ → Tensor I) (n k : ℕ) (i : Fin k) :
    mpeTestFamily X n k i = fwdDiff X (n + i.1) := rfl
/-- Reduced Rank Extrapolation (RRE) test family `Y_i = Δ² X_{n+i}`. -/
def rreTestFamily (X : ℕ → Tensor I) (n k : ℕ) : Fin k → Tensor I := fun i ↦ fwdDiff2 X (n + i.1)
theorem rreTestFamily_def (X : ℕ → Tensor I) (n k : ℕ) :
    rreTestFamily X n k = fun i ↦ fwdDiff2 X (n + i.1) := rfl
@[simp, grind =] theorem rreTestFamily_apply (X : ℕ → Tensor I) (n k : ℕ) (i : Fin k) :
    rreTestFamily X n k i = fwdDiff2 X (n + i.1) := rfl
/-- Modified Minimal Polynomial Extrapolation (MMPE) canonical-basis test family at `e`. -/
def mmpeTestFamily (e : Fin k → MultiIdx I) : Fin k → Tensor I :=
  fun i idx ↦ if idx = e i then 1 else 0
theorem mmpeTestFamily_def (e : Fin k → MultiIdx I) :
    mmpeTestFamily e = fun i idx ↦ if idx = e i then 1 else 0 := rfl
@[simp, grind =] theorem mmpeTestFamily_apply (e : Fin k → MultiIdx I) (i : Fin k)
    (idx : MultiIdx I) : mmpeTestFamily e i idx = if idx = e i then 1 else 0 := rfl
/-- MMPE enforces exact vanishing of the weighted difference residual at the `k` indices `e i`. -/
theorem isPetrovGalerkinProj_mmpe_iff (e : Fin k → MultiIdx I) (X : ℕ → Tensor I) (n : ℕ)
    (α : Fin (k + 1) → ℝ) :
    IsPetrovGalerkinProj (mmpeTestFamily e) X n α ↔
      (∑ j : Fin (k + 1), α j = 1) ∧
        ∀ i : Fin k, (∑ j : Fin (k + 1), α j • fwdDiff X (n + j.1)) (e i) = 0 := by
  rw [isPetrovGalerkinProj_iff]; refine and_congr_right' (forall_congr' fun i ↦ ?_)
  rw [tensorInner_def, Finset.sum_eq_single (e i)]
  · simp
  · intro idx _ hne; simp [hne]
  · simp

/-- **Petrov–Galerkin / RRE normal-equation equivalence.** Under the $\gamma$-parameterization,
`IsPetrovGalerkinProj (rreTestFamily X n k) X n (gammaToAlpha γ)` is equivalent to the normal
equations `⟨Δ² X_{n+i}, [Δ² X_n, …, Δ² X_{n+k-1}] \bar{×}_{N+1} γ - Δ X_n⟩ = 0` for all `i`. -/
theorem isPetrovGalerkinProj_rre_gammaToAlpha_iff (X : ℕ → Tensor I) (n : ℕ) (γ : Fin k → ℝ) :
    IsPetrovGalerkinProj (rreTestFamily X n k) X n (gammaToAlpha γ) ↔
      ∀ i : Fin k, tensorInner (fwdDiff2 X (n + i.1))
        (lastModeVecProd (stackFwdDiffs2 X n k) γ - fwdDiff X n) = 0 := by
  rw [isPetrovGalerkinProj_iff, and_iff_right (sum_gammaToAlpha γ)]
  refine forall_congr' fun i ↦ ?_
  rw [rreTestFamily_apply, linearExtrapolate_fwdDiff_eq_sub_stackFwdDiffs2,
    tensorInner_sub_right, tensorInner_sub_right, sub_eq_zero, sub_eq_zero, eq_comm]
end GammaAndPetrovGalerkin

/-! ### 3. Tensor RRE and E-QR Least-Squares Optimality (Algorithm 3) -/

section TensorRRE
variable {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
/-- Contracting `Q^T` with `B` along modes `I` yields the slice inner products `⟨Q_i, B⟩`. -/
theorem einsteinContractRight_einsteinTranspose_apply (Q : Tensor (Fin.append I ![k]))
    (B : Tensor I) (i : Fin k) :
    einsteinContractRight (einsteinTranspose Q) B ((singleIdxEquiv k).symm i) =
      tensorInner (rightSlice Q ((singleIdxEquiv k).symm i)) B := by simp [tensorInner_def]
/-- Tensor RRE Frobenius least-squares objective `‖A \bar{×}_{N+1} x - Δ X_n‖_F`. -/
noncomputable def rreObjective (X : ℕ → Tensor I) (n : ℕ) (x : Fin k → ℝ) : ℝ :=
  frobNorm (lastModeVecProd (stackFwdDiffs2 X n k) x - fwdDiff X n)
theorem rreObjective_def (X : ℕ → Tensor I) (n : ℕ) (x : Fin k → ℝ) :
    rreObjective X n x = frobNorm (lastModeVecProd (stackFwdDiffs2 X n k) x - fwdDiff X n) := rfl
/-- E-QR least-squares solver `γ = R⁻¹ y` where `y_i = ⟨Q_i, B⟩ = (Q^T *_N B)_i`. -/
noncomputable def eqrLeastSquaresSol (Q : Tensor (Fin.append I ![k])) (R : Matrix (Fin k) (Fin k) ℝ)
    (B : Tensor I) : Fin k → ℝ :=
  R⁻¹ *ᵥ fun i : Fin k ↦ tensorInner (rightSlice Q ((singleIdxEquiv k).symm i)) B
theorem eqrLeastSquaresSol_def (Q : Tensor (Fin.append I ![k])) (R : Matrix (Fin k) (Fin k) ℝ)
    (B : Tensor I) : eqrLeastSquaresSol Q R B =
      R⁻¹ *ᵥ fun i : Fin k ↦ tensorInner (rightSlice Q ((singleIdxEquiv k).symm i)) B := rfl
/-- Agreement between the slice inner-product vector and `einsteinContractRight (Q^T) B`. -/
theorem sliceInnerVec_eq_einsteinContractRight (Q : Tensor (Fin.append I ![k])) (B : Tensor I) :
    (fun i : Fin k ↦ tensorInner (rightSlice Q ((singleIdxEquiv k).symm i)) B) =
      einsteinContractRight (einsteinTranspose Q) B ∘ (singleIdxEquiv k).symm :=
  funext fun i ↦ (einsteinContractRight_einsteinTranspose_apply Q B i).symm
/-- Decomposition of `lastModeVecProd Q x` as a linear combination of the right slices of `Q`. -/
theorem lastModeVecProd_eq_sum_rightSlice (Q : Tensor (Fin.append I ![k])) (x : Fin k → ℝ) :
    lastModeVecProd Q x = ∑ i : Fin k, x i • rightSlice Q ((singleIdxEquiv k).symm i) := by
  ext m; simp [Finset.sum_apply, mul_comm]
/-- Mode-`(N + 1)` vector contraction after `lastModeProd Q Rᵀ` equals `lastModeVecProd Q (R *ᵥ x)`.
-/
theorem lastModeVecProd_lastModeProd_transpose (Q : Tensor (Fin.append I ![k]))
    (R : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) :
    lastModeVecProd (lastModeProd Q Rᵀ) x = lastModeVecProd Q (R *ᵥ x) := by
  ext m; simp only [lastModeVecProd_apply, lastModeProd_apply_joinIdx, Equiv.apply_symm_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]

private lemma frobNorm_lastModeVecProd_sq_of_orthonormal {Q : Tensor (Fin.append I ![k])}
    (hQ : einsteinProd (einsteinTranspose Q) Q = einsteinId ![k]) (w : Fin k → ℝ) :
    frobNorm (lastModeVecProd Q w) ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
  have horth := einsteinTranspose_einsteinProd_self_eq_id_iff.mp hQ
  rw [frobNorm_sq_eq_tensorInner, lastModeVecProd_eq_sum_rightSlice, tensorInner_sum_left,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorInner_sum_right, Finset.sum_eq_single i]
  · rw [tensorInner_smul_left, tensorInner_smul_right, horth i i, Real.norm_eq_abs, sq_abs, sq]
    simp only [↓reduceIte, mul_one]
  · intro j _ hji; rw [tensorInner_smul_left, tensorInner_smul_right, horth i j]
    simp only [hji.symm, ↓reduceIte, mul_zero]
  · simp

/-- **Pythagorean E-QR least-squares residual splitting.** Whenever `IsEinsteinQR A Q R` and
`IsUnit R`, the squared Frobenius residual decomposes orthogonally around `eqrLeastSquaresSol`. -/
theorem frobNorm_lastModeVecProd_sub_sq_of_isEinsteinQR {A Q : Tensor (Fin.append I ![k])}
    {R : Matrix (Fin k) (Fin k) ℝ} (B : Tensor I) (hQR : IsEinsteinQR A Q R) (hR : IsUnit R)
    (x : Fin k → ℝ) :
    frobNorm (lastModeVecProd A x - B) ^ 2 =
      frobNorm (lastModeVecProd A (eqrLeastSquaresSol Q R B) - B) ^ 2 +
        ‖WithLp.toLp 2 (R *ᵥ (x - eqrLeastSquaresSol Q R B))‖ ^ 2 := by
  rcases isEinsteinQR_iff.mp hQR with ⟨hQ, -, -, hA⟩
  have horth := einsteinTranspose_einsteinProd_self_eq_id_iff.mp hQ
  have hdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  let y : Fin k → ℝ := fun i ↦ tensorInner (rightSlice Q ((singleIdxEquiv k).symm i)) B
  let γstar : Fin k → ℝ := eqrLeastSquaresSol Q R B
  have hRγ : R *ᵥ γstar = y := by
    dsimp [γstar, eqrLeastSquaresSol]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
  let U : Tensor I := lastModeVecProd Q (R *ᵥ (x - γstar))
  let V : Tensor I := lastModeVecProd A γstar - B
  have hV : V = lastModeVecProd Q y - B := by
    dsimp [V]; rw [hA, lastModeVecProd_lastModeProd_transpose, hRγ]
  have hsplit : lastModeVecProd A x - B = U + V := by
    dsimp [U]; rw [hV, hA, lastModeVecProd_lastModeProd_transpose, Matrix.mulVec_sub, hRγ]
    have hneg : (-y) = (-1 : ℝ) • y := by ext; simp
    rw [sub_eq_add_neg (R *ᵥ x) y, lastModeVecProd_add_right, hneg, lastModeVecProd_smul_right,
      neg_one_smul, ← sub_eq_add_neg]; abel
  have hUV_orth : tensorInner U V = 0 := by
    dsimp [U]; rw [hV, lastModeVecProd_eq_sum_rightSlice, tensorInner_sum_left]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [tensorInner_smul_left, tensorInner_sub_right, lastModeVecProd_eq_sum_rightSlice,
      tensorInner_sum_right]
    have hyi : (∑ j : Fin k, tensorInner (rightSlice Q ((singleIdxEquiv k).symm i))
        (y j • rightSlice Q ((singleIdxEquiv k).symm j))) = y i := by
      rw [Finset.sum_eq_single i]
      · rw [tensorInner_smul_right, horth i i]; simp only [↓reduceIte, mul_one]
      · intro j _ hji; rw [tensorInner_smul_right, horth i j]
        simp only [hji.symm, ↓reduceIte, mul_zero]
      · simp
    rw [hyi]; dsimp [y]; ring
  have hpyth : frobNorm (U + V) ^ 2 = frobNorm V ^ 2 + frobNorm U ^ 2 := by
    rw [frobNorm_sq_eq_tensorInner, frobNorm_sq_eq_tensorInner, frobNorm_sq_eq_tensorInner,
      tensorInner_add_left, tensorInner_add_right, tensorInner_add_right, tensorInner_comm V U,
      hUV_orth]; ring
  rw [hsplit, hpyth, frobNorm_lastModeVecProd_sq_of_orthonormal hQ]

/-- **Unique global optimality of E-QR least squares.** Whenever `IsEinsteinQR A Q R` and
`IsUnit R`, `eqrLeastSquaresSol Q R B` strictly minimizes `frobNorm (lastModeVecProd A x - B)`. -/
theorem eqrLeastSquaresSol_unique_min {A Q : Tensor (Fin.append I ![k])}
    {R : Matrix (Fin k) (Fin k) ℝ} (B : Tensor I) (hQR : IsEinsteinQR A Q R) (hR : IsUnit R)
    {x : Fin k → ℝ} (hx : x ≠ eqrLeastSquaresSol Q R B) :
    frobNorm (lastModeVecProd A (eqrLeastSquaresSol Q R B) - B) <
      frobNorm (lastModeVecProd A x - B) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRx_ne : R *ᵥ (x - eqrLeastSquaresSol Q R B) ≠ 0 := fun h0 ↦ hx <| sub_eq_zero.mp <| by
    calc x - eqrLeastSquaresSol Q R B
        = (R⁻¹ * R) *ᵥ (x - eqrLeastSquaresSol Q R B) := by
            rw [Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec]
      _ = R⁻¹ *ᵥ (R *ᵥ (x - eqrLeastSquaresSol Q R B)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hpos : 0 < ‖WithLp.toLp 2 (R *ᵥ (x - eqrLeastSquaresSol Q R B))‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hRx_ne))
  refine lt_of_pow_lt_pow_left₀ 2 (frobNorm_nonneg _) ?_
  rw [frobNorm_lastModeVecProd_sub_sq_of_isEinsteinQR B hQR hR x]; linarith
/-- Non-strict global optimality of `eqrLeastSquaresSol Q R B`. -/
theorem eqrLeastSquaresSol_le {A Q : Tensor (Fin.append I ![k])} {R : Matrix (Fin k) (Fin k) ℝ}
    (B : Tensor I) (hQR : IsEinsteinQR A Q R) (hR : IsUnit R) (x : Fin k → ℝ) :
    frobNorm (lastModeVecProd A (eqrLeastSquaresSol Q R B) - B) ≤
      frobNorm (lastModeVecProd A x - B) := by
  by_cases hx : x = eqrLeastSquaresSol Q R B
  · rw [hx]
  · exact (eqrLeastSquaresSol_unique_min B hQR hR hx).le
/-- Tensor Reduced Rank Extrapolation (`tensorRRE`) using Gram–Schmidt Einstein QR on
`stackFwdDiffs2 X n k`. -/
noncomputable def tensorRRE (X : ℕ → Tensor I) (n k : ℕ) : Tensor I :=
  let A := stackFwdDiffs2 X n k
  gammaExtrapolate X n (eqrLeastSquaresSol (einsteinQRQ A) (einsteinQRR A) (fwdDiff X n))
theorem tensorRRE_def (X : ℕ → Tensor I) (n k : ℕ) : tensorRRE X n k =
    let A := stackFwdDiffs2 X n k
    gammaExtrapolate X n (eqrLeastSquaresSol (einsteinQRQ A) (einsteinQRR A) (fwdDiff X n)) := rfl
/-- Under full second-difference rank `einsteinRank (stackFwdDiffs2 X n k) = k`, the E-QR
coefficient vector strictly minimizes `rreObjective X n`. -/
theorem rreObjective_unique_min_of_einsteinRank_eq {X : ℕ → Tensor I} {n : ℕ}
    (hA : einsteinRank (stackFwdDiffs2 X n k) = k) {x : Fin k → ℝ}
    (hx : x ≠ eqrLeastSquaresSol (einsteinQRQ (stackFwdDiffs2 X n k))
      (einsteinQRR (stackFwdDiffs2 X n k)) (fwdDiff X n)) :
    rreObjective X n (eqrLeastSquaresSol (einsteinQRQ (stackFwdDiffs2 X n k))
      (einsteinQRR (stackFwdDiffs2 X n k)) (fwdDiff X n)) < rreObjective X n x := by
  have hli := linearIndependent_rightSlice_iff_einsteinRank_eq.mpr hA
  exact eqrLeastSquaresSol_unique_min (fwdDiff X n) (isEinsteinQR_einsteinQR hli)
    (isUnit_einsteinQRR hli) hx
/-- **Shanks / finite-termination exact limit recovery for Tensor RRE.** If `X_n - Xbar` and `Δ X_n`
lie in the `γ₀`-combination of first and second forward differences with full rank
`einsteinRank (stackFwdDiffs2 X n k) = k`, then `tensorRRE X n k = Xbar`. -/
theorem tensorRRE_eq_limit {X : ℕ → Tensor I} {Xbar : Tensor I} {n : ℕ}
    (hrec : ∃ γ₀ : Fin k → ℝ,
      X n - Xbar = lastModeVecProd (stackFwdDiffs X n k) γ₀ ∧
        fwdDiff X n = lastModeVecProd (stackFwdDiffs2 X n k) γ₀)
    (hrank : einsteinRank (stackFwdDiffs2 X n k) = k) : tensorRRE X n k = Xbar := by
  obtain ⟨γ₀, herr, hdiff⟩ := hrec
  let A := stackFwdDiffs2 X n k
  let γstar := eqrLeastSquaresSol (einsteinQRQ A) (einsteinQRR A) (fwdDiff X n)
  have hzero : rreObjective X n γ₀ = 0 := by rw [rreObjective_def, hdiff, sub_self, frobNorm_zero]
  have hnn : 0 ≤ rreObjective X n γstar := by rw [rreObjective_def]; exact frobNorm_nonneg _
  have hγeq : γstar = γ₀ := by
    by_contra hne; linarith [rreObjective_unique_min_of_einsteinRank_eq hrank (Ne.symm hne)]
  change gammaExtrapolate X n γstar = Xbar; rw [hγeq, gammaExtrapolate_def, ← herr]; abel
end TensorRRE

/-! ### 4. Tensor TET, Matrix QR Optimality, and Geometric-Sequence Benchmark (Algorithm 4) -/
section TensorTET
variable {N k : ℕ} {I : Fin N → ℕ}
/-- Hankel moment matrix `A_{i,j} = ⟨Y, Δ² X_{n+i+j}⟩` of the Tensor TET method. -/
def tetHankelMatrix (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ tensorInner Y (fwdDiff2 X (n + i.1 + j.1))
theorem tetHankelMatrix_def (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) :
    tetHankelMatrix Y X n k = Matrix.of fun i j ↦ tensorInner Y (fwdDiff2 X (n + i.1 + j.1)) := rfl
@[simp, grind =] theorem tetHankelMatrix_apply (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ)
    (i j : Fin k) : tetHankelMatrix Y X n k i j = tensorInner Y (fwdDiff2 X (n + i.1 + j.1)) := rfl
/-- First-difference right-hand side vector `b_i = ⟨Y, Δ X_{n+i}⟩` of the Tensor TET method. -/
def tetRhsVec (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) : Fin k → ℝ :=
  fun i ↦ tensorInner Y (fwdDiff X (n + i.1))
theorem tetRhsVec_def (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) :
    tetRhsVec Y X n k = fun i ↦ tensorInner Y (fwdDiff X (n + i.1)) := rfl
@[simp, grind =] theorem tetRhsVec_apply (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) (i : Fin k) :
    tetRhsVec Y X n k i = tensorInner Y (fwdDiff X (n + i.1)) := rfl
/-- Erratum witness: multiplying `tetHankelMatrix` by `e_0` yields the second-difference moments
`⟨Y, Δ² X_{n+i}⟩`, confirming that `b` must use `Δ X_{n+i}` (`tetRhsVec`) rather than `Δ² X_{n+i}`.
-/
theorem tetHankelMatrix_mulVec_single_zero (Y : Tensor I) (X : ℕ → Tensor I) (n : ℕ) (hk : 0 < k) :
    tetHankelMatrix Y X n k *ᵥ Pi.single ⟨0, hk⟩ 1 =
      fun i : Fin k ↦ tensorInner Y (fwdDiff2 X (n + i.1)) := by
  ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp
  · intro j hj; simp [hj]
/-- Square matrix QR least-squares solver `γ = R⁻¹ (Qᵀ b)`. -/
noncomputable def qrLeastSquaresSol (Q R : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) : Fin k → ℝ :=
  R⁻¹ *ᵥ (Qᵀ *ᵥ b)
theorem qrLeastSquaresSol_def (Q R : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    qrLeastSquaresSol Q R b = R⁻¹ *ᵥ (Qᵀ *ᵥ b) := rfl
/-- Tensor Topological $\varepsilon$-Transformation (`tensorTET`) using the nonsingular Hankel
moment inverse on `tetRhsVec`. -/
noncomputable def tensorTET (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) : Tensor I :=
  gammaExtrapolate X n ((tetHankelMatrix Y X n k)⁻¹ *ᵥ tetRhsVec Y X n k)
theorem tensorTET_def (Y : Tensor I) (X : ℕ → Tensor I) (n k : ℕ) :
    tensorTET Y X n k = gammaExtrapolate X n ((tetHankelMatrix Y X n k)⁻¹ *ᵥ tetRhsVec Y X n k) :=
  rfl
/-- **Matrix QR inverse agreement.** Whenever `A = Q * R`, `Qᵀ * Q = 1`, and `IsUnit R`,
`qrLeastSquaresSol Q R b` equals `A⁻¹ *ᵥ b`. -/
theorem qrLeastSquaresSol_eq_inv_mulVec {A Q R : Matrix (Fin k) (Fin k) ℝ} (b : Fin k → ℝ)
    (hA : A = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) : qrLeastSquaresSol Q R b = A⁻¹ *ᵥ b := by
  have hdetR := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hleft : (R⁻¹ * Qᵀ) * A = 1 := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQ, Matrix.one_mul,
      Matrix.nonsing_inv_mul R hdetR]
  rw [Matrix.inv_eq_left_inv hleft, qrLeastSquaresSol_def, Matrix.mulVec_mulVec]
/-- **Matrix QR unique least-squares optimality.** Whenever `A = Q * R`, `Qᵀ * Q = 1`, and
`IsUnit R`, `qrLeastSquaresSol Q R b` achieves zero residual and strictly minimizes
`‖WithLp.toLp 2 (A *ᵥ x - b)‖` over `Fin k → ℝ`. -/
theorem qrLeastSquaresSol_unique_min {A Q R : Matrix (Fin k) (Fin k) ℝ} (b : Fin k → ℝ)
    (hA : A = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) :
    ‖WithLp.toLp 2 (A *ᵥ qrLeastSquaresSol Q R b - b)‖ = 0 ∧
      ∀ x : Fin k → ℝ, x ≠ qrLeastSquaresSol Q R b →
        ‖WithLp.toLp 2 (A *ᵥ qrLeastSquaresSol Q R b - b)‖ < ‖WithLp.toLp 2 (A *ᵥ x - b)‖ := by
  have hdetR := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hdetQ : IsUnit Q.det := ⟨⟨Q.det, Qᵀ.det,
    by simpa [Matrix.det_transpose, mul_comm] using congrArg Matrix.det hQ,
    by simpa [Matrix.det_transpose] using congrArg Matrix.det hQ⟩, rfl⟩
  have hQQ : Q * Qᵀ = 1 := by
    simpa [Matrix.inv_eq_left_inv hQ] using Matrix.mul_nonsing_inv Q hdetQ
  have hsol : A *ᵥ qrLeastSquaresSol Q R b = b := by
    rw [hA, qrLeastSquaresSol_def, Matrix.mulVec_mulVec b R⁻¹ Qᵀ,
      Matrix.mulVec_mulVec b (Q * R) (R⁻¹ * Qᵀ), Matrix.mul_assoc Q R (R⁻¹ * Qᵀ),
      ← Matrix.mul_assoc R R⁻¹ Qᵀ, Matrix.mul_nonsing_inv R hdetR, Matrix.one_mul, hQQ,
      Matrix.one_mulVec]
  have hleft : (R⁻¹ * Qᵀ) * A = 1 := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQ, Matrix.one_mul,
      Matrix.nonsing_inv_mul R hdetR]
  have hres0 : ‖WithLp.toLp 2 (A *ᵥ qrLeastSquaresSol Q R b - b)‖ = 0 := by simp [hsol]
  refine ⟨hres0, fun x hx ↦ ?_⟩
  rw [hres0]; refine norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr fun hsub ↦ hx ?_)
  have hAx : A *ᵥ x = b := sub_eq_zero.mp hsub
  calc x = ((R⁻¹ * Qᵀ) * A) *ᵥ x := by rw [hleft, Matrix.one_mulVec]
    _ = R⁻¹ *ᵥ (Qᵀ *ᵥ (A *ᵥ x)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = qrLeastSquaresSol Q R b := by rw [hAx, qrLeastSquaresSol_def]

/-- **Shanks / finite-termination exact limit recovery for Tensor TET.** If `X_n - Xbar` and shifted
first differences `Δ X_{n+i}` satisfy the `γ₀` linear recurrence and `tetHankelMatrix Y X n k` is
invertible, then `tensorTET Y X n k = Xbar`. -/
theorem tensorTET_eq_limit {Y : Tensor I} {X : ℕ → Tensor I} {Xbar : Tensor I} {n : ℕ}
    (hrec : ∃ γ₀ : Fin k → ℝ,
      X n - Xbar = lastModeVecProd (stackFwdDiffs X n k) γ₀ ∧
        ∀ i : Fin k, fwdDiff X (n + i.1) = ∑ j : Fin k, γ₀ j • fwdDiff2 X (n + i.1 + j.1))
    (hH : IsUnit (tetHankelMatrix Y X n k)) :
    tensorTET Y X n k = Xbar := by
  obtain ⟨γ₀, herr, hdiff⟩ := hrec
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hmul : tetHankelMatrix Y X n k *ᵥ γ₀ = tetRhsVec Y X n k := by
    ext i; rw [tetRhsVec_apply, hdiff i, tensorInner_sum_right, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [tetHankelMatrix_apply, tensorInner_smul_right, mul_comm]
  have hγ : (tetHankelMatrix Y X n k)⁻¹ *ᵥ tetRhsVec Y X n k = γ₀ := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [tensorTET_def, hγ, gammaExtrapolate_def, ← herr]; abel

/-- Geometric single-mode error sequence `X_m = Xbar + r^m • E`. -/
def geomTensorSeq (Xbar E : Tensor I) (r : ℝ) (m : ℕ) : Tensor I := Xbar + (r ^ m) • E
theorem geomTensorSeq_def (Xbar E : Tensor I) (r : ℝ) (m : ℕ) :
    geomTensorSeq Xbar E r m = Xbar + (r ^ m) • E := rfl
@[simp, grind =] theorem geomTensorSeq_apply (Xbar E : Tensor I) (r : ℝ) (m : ℕ)
    (idx : MultiIdx I) : geomTensorSeq Xbar E r m idx = Xbar idx + r ^ m * E idx := rfl
private lemma fwdDiff_geomTensorSeq (Xbar E : Tensor I) (r : ℝ) (m : ℕ) :
    fwdDiff (geomTensorSeq Xbar E r) m = ((r - 1) * r ^ m) • E := by
  ext idx; simp only [fwdDiff_apply, geomTensorSeq_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
  ring
private lemma fwdDiff2_geomTensorSeq (Xbar E : Tensor I) (r : ℝ) (m : ℕ) :
    fwdDiff2 (geomTensorSeq Xbar E r) m = ((r - 1) ^ 2 * r ^ m) • E := by
  ext idx
  simp only [fwdDiff2_def, fwdDiff_apply, geomTensorSeq_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
  ring

/-- Every iterate of `geomTensorSeq Xbar E r` is distinct from `Xbar` when `E ≠ 0` and `r ≠ 0`. -/
theorem geomTensorSeq_ne_limit {Xbar E : Tensor I} (hE : E ≠ 0) {r : ℝ} (hr0 : r ≠ 0) (m : ℕ) :
    geomTensorSeq Xbar E r m ≠ Xbar := fun heq ↦ hE <| by
  have hsmul : (r ^ m) • E = 0 := by
    simpa [geomTensorSeq_def] using congrArg (fun T ↦ T - Xbar) heq
  exact (smul_eq_zero.mp hsmul).resolve_left (pow_ne_zero m hr0)

/-- **Aitken `k = 1` exact one-step recovery for `tensorRRE`** on `X_m = Xbar + r^m • E`. -/
theorem tensorRRE_geomTensorSeq_one {Xbar E : Tensor I} (hE : E ≠ 0) {r : ℝ} (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) (n : ℕ) : tensorRRE (geomTensorSeq Xbar E r) n 1 = Xbar := by
  let X := geomTensorSeq Xbar E r
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hrec : ∃ γ₀ : Fin 1 → ℝ,
      X n - Xbar = lastModeVecProd (stackFwdDiffs X n 1) γ₀ ∧
        fwdDiff X n = lastModeVecProd (stackFwdDiffs2 X n 1) γ₀ := by
    refine ⟨fun _ ↦ 1 / (r - 1), ?_, ?_⟩
    · rw [stackFwdDiffs_def, lastModeVecProd_stackSlices, Fin.sum_univ_one]
      simp only [X, geomTensorSeq_def, add_sub_cancel_left, Fin.val_zero, add_zero,
        fwdDiff_geomTensorSeq, smul_smul]; congr 1; field_simp [hsub]
    · rw [stackFwdDiffs2_def, lastModeVecProd_stackSlices, Fin.sum_univ_one]
      simp only [X, Fin.val_zero, add_zero, fwdDiff_geomTensorSeq, fwdDiff2_geomTensorSeq,
        smul_smul]; congr 1; field_simp [hsub]
  have hrank : einsteinRank (stackFwdDiffs2 X n 1) = 1 := by
    rw [← linearIndependent_rightSlice_iff_einsteinRank_eq, linearIndependent_unique_iff,
      stackFwdDiffs2_def, rightSlice_stackSlices]
    simp only [Equiv.apply_symm_apply, Fin.default_eq_zero, Fin.val_zero, add_zero, X,
      fwdDiff2_geomTensorSeq]
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsub) (pow_ne_zero n hr0)) hE
  exact tensorRRE_eq_limit hrec hrank

/-- **Aitken `k = 1` exact one-step recovery for `tensorTET`** on `X_m = Xbar + r^m • E`. -/
theorem tensorTET_geomTensorSeq_one {Y Xbar E : Tensor I} {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hYE : tensorInner Y E ≠ 0) (n : ℕ) : tensorTET Y (geomTensorSeq Xbar E r) n 1 = Xbar := by
  let X := geomTensorSeq Xbar E r
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hrec : ∃ γ₀ : Fin 1 → ℝ,
      X n - Xbar = lastModeVecProd (stackFwdDiffs X n 1) γ₀ ∧
        ∀ i : Fin 1, fwdDiff X (n + i.1) = ∑ j : Fin 1, γ₀ j • fwdDiff2 X (n + i.1 + j.1) := by
    refine ⟨fun _ ↦ 1 / (r - 1), ?_, fun i ↦ ?_⟩
    · rw [stackFwdDiffs_def, lastModeVecProd_stackSlices, Fin.sum_univ_one]
      simp only [X, geomTensorSeq_def, add_sub_cancel_left, Fin.val_zero, add_zero,
        fwdDiff_geomTensorSeq, smul_smul]; congr 1; field_simp [hsub]
    · rw [Fin.sum_univ_one, Subsingleton.elim i 0]
      simp only [X, Fin.val_zero, add_zero, fwdDiff_geomTensorSeq, fwdDiff2_geomTensorSeq,
        smul_smul]; congr 1; field_simp [hsub]
  have hH : IsUnit (tetHankelMatrix Y X n 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
    simp only [tetHankelMatrix_apply, Fin.val_zero, add_zero, X, fwdDiff2_geomTensorSeq,
      tensorInner_smul_right]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsub) (pow_ne_zero n hr0)) hYE
  exact tensorTET_eq_limit hrec hH

/-- Concrete contractive benchmark on `EndmemberTensor 2 2` (`r = 1 / 2`) witnessing exact one-step
limit recovery for both `tensorRRE` and `tensorTET` while every raw iterate remains distinct from
the limit. -/
theorem exists_contractive_rre_tet_exact_recovery :
    ∃ (X : ℕ → EndmemberTensor 2 2) (Xbar Y : EndmemberTensor 2 2),
      (∀ m, X m ≠ Xbar) ∧ Filter.Tendsto X Filter.atTop (nhds Xbar) ∧
      ∀ n, tensorRRE X n 1 = Xbar ∧ tensorTET Y X n 1 = Xbar := by
  let Xbar : EndmemberTensor 2 2 := 1
  let E : EndmemberTensor 2 2 := matToTensor 1
  let X : ℕ → EndmemberTensor 2 2 := geomTensorSeq Xbar E (1 / 2)
  have hE : E ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun T ↦ matToTensor.symm T 0 0) h; simp [E] at h00
  have hEE : tensorInner E E ≠ 0 := by
    rw [← frobNorm_sq_eq_tensorInner]; exact pow_ne_zero 2 (frobNorm_eq_zero_iff.not.mpr hE)
  have hconv : Filter.Tendsto X Filter.atTop (nhds Xbar) := by
    rw [tendsto_pi_nhds]; intro idx
    have hpow : Filter.Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) * E idx)
        Filter.atTop (nhds (0 * E idx)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (E idx)
    simpa [X, geomTensorSeq_apply] using (tendsto_const_nhds (x := Xbar idx)).add hpow
  exact ⟨X, Xbar, E, geomTensorSeq_ne_limit hE (by norm_num), hconv, fun n ↦
    ⟨tensorRRE_geomTensorSeq_one hE (by norm_num) (by norm_num) n,
      tensorTET_geomTensorSeq_one (by norm_num) (by norm_num) hEE n⟩⟩
end TensorTET

/-! ### 5. Accelerated ENTF-RRE and ENTF-TET Outer Cycles (Algorithms 5 and 6) -/

section AcceleratedENTF
variable {I₀ J₀ K₀ r : ℕ}
/-- Single outer cycle of ENTF-RRE: runs `entfIter` to generate inner endmember and abundance
iterates, applies `tensorRRE` of order `k` starting at iterate `1`, and halts when `IsStoppingMet`
holds. -/
noncomputable def entfRREStep (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k : ℕ) (st : EntfQuad I₀ J₀ K₀ r) : EntfQuad I₀ J₀ K₀ r :=
  let traj : ℕ → EntfQuad I₀ J₀ K₀ r := fun m ↦ entfIter A lamS lamX lamY rX m st
  let TX := tensorRRE (fun m ↦ (traj m).1) 1 k
  let TY := tensorRRE (fun m ↦ (traj m).2.1) 1 k
  let last := traj k
  have : Decidable (IsStoppingMet ε st.1 TX st.2.1 TY) := Classical.propDecidable _
  if IsStoppingMet ε st.1 TX st.2.1 TY then st else (TX, TY, last.2.2.1, last.2.2.2)
theorem entfRREStep_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ) (rX k : ℕ)
    (st : EntfQuad I₀ J₀ K₀ r) : entfRREStep A lamS lamX lamY ε rX k st =
      let traj : ℕ → EntfQuad I₀ J₀ K₀ r := fun m ↦ entfIter A lamS lamX lamY rX m st
      let TX := tensorRRE (fun m ↦ (traj m).1) 1 k
      let TY := tensorRRE (fun m ↦ (traj m).2.1) 1 k
      let last := traj k
      have : Decidable (IsStoppingMet ε st.1 TX st.2.1 TY) := Classical.propDecidable _
      if IsStoppingMet ε st.1 TX st.2.1 TY then st else (TX, TY, last.2.2.1, last.2.2.2) := rfl
/-- `N_out`-cycle iterate of `entfRREStep`. -/
noncomputable def entfRREIter (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k N_out : ℕ) (init : EntfQuad I₀ J₀ K₀ r) : EntfQuad I₀ J₀ K₀ r :=
  (entfRREStep A lamS lamX lamY ε rX k)^[N_out] init
theorem entfRREIter_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k N_out : ℕ) (init : EntfQuad I₀ J₀ K₀ r) : entfRREIter A lamS lamX lamY ε rX k N_out init =
      (entfRREStep A lamS lamX lamY ε rX k)^[N_out] init := rfl
/-- Absorbing halting property of `entfRREStep` when `IsStoppingMet` holds. -/
theorem entfRREStep_of_isStoppingMet (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k : ℕ) (st : EntfQuad I₀ J₀ K₀ r)
    (hstop : IsStoppingMet ε st.1 (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k)
      st.2.1 (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k)) :
    entfRREStep A lamS lamX lamY ε rX k st = st := by
  rw [entfRREStep_def]; dsimp only; split_ifs; rfl
/-- Multi-cycle halting property of `entfRREIter` when `IsStoppingMet` holds. -/
theorem entfRREIter_of_isStoppingMet (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k N_out : ℕ) (st : EntfQuad I₀ J₀ K₀ r)
    (hstop : IsStoppingMet ε st.1 (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k)
      st.2.1 (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k)) :
    entfRREIter A lamS lamX lamY ε rX k N_out st = st :=
  Function.iterate_fixed (entfRREStep_of_isStoppingMet A lamS lamX lamY ε rX k st hstop) N_out
/-- Extrapolated continuation of `entfRREStep` when `IsStoppingMet` does not hold. -/
theorem entfRREStep_of_not_isStoppingMet (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k : ℕ) (st : EntfQuad I₀ J₀ K₀ r)
    (hnot : ¬ IsStoppingMet ε st.1 (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k)
      st.2.1 (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k)) :
    entfRREStep A lamS lamX lamY ε rX k st =
      (tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k,
       tensorRRE (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k,
       (entfIter A lamS lamX lamY rX k st).2.2.1,
       (entfIter A lamS lamX lamY rX k st).2.2.2) := by
  rw [entfRREStep_def]; dsimp only; split_ifs; rfl

/-- Single outer cycle of ENTF-TET: runs `entfIter` over `2 * k` inner steps, applies `tensorTET`
of order `k` with test tensors `(YX, YY)` starting at iterate `1`, and halts when `IsStoppingMet`
holds. -/
noncomputable def entfTETStep (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k : ℕ) (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀)
    (st : EntfQuad I₀ J₀ K₀ r) : EntfQuad I₀ J₀ K₀ r :=
  let traj : ℕ → EntfQuad I₀ J₀ K₀ r := fun m ↦ entfIter A lamS lamX lamY rX m st
  let TX := tensorTET YX (fun m ↦ (traj m).1) 1 k
  let TY := tensorTET YY (fun m ↦ (traj m).2.1) 1 k
  let last := traj (2 * k)
  have : Decidable (IsStoppingMet ε st.1 TX st.2.1 TY) := Classical.propDecidable _
  if IsStoppingMet ε st.1 TX st.2.1 TY then st else (TX, TY, last.2.2.1, last.2.2.2)
theorem entfTETStep_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ) (rX k : ℕ)
    (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀) (st : EntfQuad I₀ J₀ K₀ r) :
    entfTETStep A lamS lamX lamY ε rX k YX YY st =
      let traj : ℕ → EntfQuad I₀ J₀ K₀ r := fun m ↦ entfIter A lamS lamX lamY rX m st
      let TX := tensorTET YX (fun m ↦ (traj m).1) 1 k
      let TY := tensorTET YY (fun m ↦ (traj m).2.1) 1 k
      let last := traj (2 * k)
      have : Decidable (IsStoppingMet ε st.1 TX st.2.1 TY) := Classical.propDecidable _
      if IsStoppingMet ε st.1 TX st.2.1 TY then st else (TX, TY, last.2.2.1, last.2.2.2) := rfl
/-- `N_out`-cycle iterate of `entfTETStep`. -/
noncomputable def entfTETIter (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k N_out : ℕ) (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀)
    (init : EntfQuad I₀ J₀ K₀ r) : EntfQuad I₀ J₀ K₀ r :=
  (entfTETStep A lamS lamX lamY ε rX k YX YY)^[N_out] init
theorem entfTETIter_def (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k N_out : ℕ) (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀)
    (init : EntfQuad I₀ J₀ K₀ r) :
    entfTETIter A lamS lamX lamY ε rX k N_out YX YY init =
      (entfTETStep A lamS lamX lamY ε rX k YX YY)^[N_out] init := rfl
/-- Absorbing halting property of `entfTETStep` when `IsStoppingMet` holds. -/
theorem entfTETStep_of_isStoppingMet (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k : ℕ) (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀)
    (st : EntfQuad I₀ J₀ K₀ r)
    (hstop : IsStoppingMet ε st.1
      (tensorTET YX (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k) st.2.1
      (tensorTET YY (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k)) :
    entfTETStep A lamS lamX lamY ε rX k YX YY st = st := by
  rw [entfTETStep_def]; dsimp only; split_ifs; rfl
/-- Multi-cycle halting property of `entfTETIter` when `IsStoppingMet` holds. -/
theorem entfTETIter_of_isStoppingMet (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k N_out : ℕ) (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀)
    (st : EntfQuad I₀ J₀ K₀ r)
    (hstop : IsStoppingMet ε st.1
      (tensorTET YX (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k) st.2.1
      (tensorTET YY (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k)) :
    entfTETIter A lamS lamX lamY ε rX k N_out YX YY st = st :=
  Function.iterate_fixed (entfTETStep_of_isStoppingMet A lamS lamX lamY ε rX k YX YY st hstop) N_out
/-- Extrapolated continuation of `entfTETStep` when `IsStoppingMet` does not hold. -/
theorem entfTETStep_of_not_isStoppingMet (A : HyperspectralTensor I₀ J₀ K₀) (lamS lamX lamY ε : ℝ)
    (rX k : ℕ) (YX : EndmemberTensor I₀ r) (YY : AbundanceTensor r J₀ K₀)
    (st : EntfQuad I₀ J₀ K₀ r)
    (hnot : ¬ IsStoppingMet ε st.1
      (tensorTET YX (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k) st.2.1
      (tensorTET YY (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k)) :
    entfTETStep A lamS lamX lamY ε rX k YX YY st =
      (tensorTET YX (fun m ↦ (entfIter A lamS lamX lamY rX m st).1) 1 k,
       tensorTET YY (fun m ↦ (entfIter A lamS lamX lamY rX m st).2.1) 1 k,
       (entfIter A lamS lamX lamY rX (2 * k) st).2.2.1,
       (entfIter A lamS lamX lamY rX (2 * k) st).2.2.2) := by
  rw [entfTETStep_def]; dsimp only; split_ifs; rfl
end AcceleratedENTF

end Papers.arxiv_2406_11471

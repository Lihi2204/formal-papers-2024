module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyuan Ouyang, Kyle Yates, "On the Hardness
   of the $L_1-L_2$ Regularization Problem", arXiv:2411.03216, https://arxiv.org/abs/2411.03216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03216.Complexity
public import Papers.arxiv_2411_03216.Constrained
public import Papers.arxiv_2411_03216.Unconstrained

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional $\mathrm{NP}$-Hardness Theorems for $L_1 - L_2$ Regularization

Combines the variational reduction equivalences of Sections 2 and 3 (`Constrained.lean` and
`Unconstrained.lean`) with the deterministic polynomial-time reduction `partitionToLinearOpt`
(`Complexity.lean`) to establish unconditional $\mathrm{NP}$-hardness (`Computability.IsNPHard`)
of all four rational decision problems under `encodeLinearOpt`, together with concrete YES/NO
separation witnesses.

## Main declarations

- `thm_NCP_isNPHard`, `thm_NCP_one_isNPHard`: Theorem 1, $\mathrm{NP}$-hardness
  of nonnegative constrained $L_1 - \tau L_2$ minimization for every rational $\tau > 0$ (and
  $\tau = 1$).
- `thm_CP_isNPHard`, `thm_CP_one_isNPHard`: Theorem 2, $\mathrm{NP}$-hardness
  of constrained $L_1 - \tau L_2$ minimization for every rational $\tau \in (0, \sqrt{2})$ (and
  $\tau = 1$).
- `thm_NP_hard_NUP_isNPHard`: Theorem 3, $\mathrm{NP}$-hardness of
  nonnegative unconstrained $L_1 - L_2$ minimization for every rational $\lambda \in (0, 2)$.
- `thm_NP_hard_up_isNPHard`: Theorem 4, $\mathrm{NP}$-hardness of
  unconstrained $L_1 - L_2$ minimization for every rational $\lambda \in (0, 2)$.
- `thm_NP_hard_up_sq_isNPHard`, `thm_NP_hard_NUP_sq_isNPHard`,
  `thm_NP_hard_up_pos_isNPHard`, `thm_NP_hard_NUP_pos_isNPHard`: Subsection 3.3 scaling
  $\mathrm{NP}$-hardness results for $\lambda = s^2$ ($s \in \mathbb{Q}_{>0}$) and for every
  rational $\lambda > 0$ (including all rational $\lambda \ge 2$).
- `trivialYesLinearOptInstance`: concrete YES witness in all four decision languages, pairing
  with `dummyNoLinearOptInstance` to rule out triviality.

## Source correspondence

- `main.tex` (`arXiv:2411.03216`): Theorem 2.1 (`thm_NCP_*`), Theorem 2.2 (`thm_CP_*`), Theorem 3.1
  (`thm_NP_hard_NUP_*`), Theorem 3.2 (`thm_NP_hard_up_*`), and Subsection 3.3 (`\lambda \ge 2`).

## Formalization Notes

- **Rational parameter specialization (`τ, lam : ℚ`)**: In `main.tex`, Theorems 2.1, 2.2, 3.1,
  3.2 (here `thm_NCP_isNPHard`, `thm_CP_isNPHard`, `thm_NP_hard_NUP_isNPHard`,
  `thm_NP_hard_up_isNPHard`) and Subsection 3.3 state $\mathrm{NP}$-hardness for real parameters
  $\tau$ and $\lambda$. Because `Computability.IsNPHard encodeLinearOpt` reduces to rational
  bit-string instances `LinearOptInstance` (`mat`, `rhs`, `bound` over `ℚ`), the formal
  `IsNPHard` theorems specialize $\tau$ and $\lambda$ to `ℚ` in those exact intervals (arbitrary
  uncomputable real thresholds cannot be computed in polynomial time), while all underlying
  variational reductions in `Constrained.lean` and `Unconstrained.lean` hold over arbitrary `ℝ`.
- **Rational scaling for $\lambda \ge 2$**: In Subsection 3.3, `main.tex` scales $(A, b)$ by
  $\sqrt{\lambda}$. Alongside `thm_NP_hard_up_sq_isNPHard` / `thm_NP_hard_NUP_sq_isNPHard`
  ($\lambda = s^2$, $s \in \mathbb{Q}_{>0}$), `thm_NP_hard_up_pos_isNPHard` and
  `thm_NP_hard_NUP_pos_isNPHard` scale $(A, b)$ by $s = 1$ when $\lambda < 2$ and $s = \lambda$
  when $\lambda \ge 2$ (`s : ℚ := if lam < 2 then 1 else lam`) so that
  $\lambda' = \lambda / s^2 \in (0, 2) \cap \mathbb{Q}$ and the reduction produces rational
  matrices for every rational $\lambda > 0$.
-/

public section

namespace Papers.arxiv_2411_03216

open Computability

/-! ### Section 1: Concrete YES Separation Witnesses for Non-Vacuity -/

/-- Canonical feasible zero-matrix instance `(0, 0, 0)` belonging to all four decision languages
for nonnegative parameters. -/
@[expose] def trivialYesLinearOptInstance : LinearOptInstance where
  rows := 1
  cols := 1
  mat := 0
  rhs := 0
  bound := 0

/-- Non-vacuity YES witness: `trivialYesLinearOptInstance` belongs to constrained (`CP`). -/
lemma trivialYesLinearOptInstance_mem_constrainedL1L2Language (τ : ℝ) :
    trivialYesLinearOptInstance ∈ constrainedL1L2Language τ := by
  rw [mem_constrainedL1L2Language_iff]
  dsimp only [trivialYesLinearOptInstance]
  refine ⟨0, ?_, ?_⟩
  · ext i
    simp [Matrix.mulVec, dotProduct]
  · simp [cpObjective_zero]

/-- Non-vacuity YES witness: `trivialYesLinearOptInstance` belongs to nonnegative constrained
(`NCP`). -/
lemma trivialYesLinearOptInstance_mem_nonnegConstrainedL1L2Language (τ : ℝ) :
    trivialYesLinearOptInstance ∈ nonnegConstrainedL1L2Language τ := by
  rw [mem_nonnegConstrainedL1L2Language_iff]
  dsimp only [trivialYesLinearOptInstance]
  refine ⟨0, ?_, fun _ ↦ le_refl 0, ?_⟩
  · ext i
    simp [Matrix.mulVec, dotProduct]
  · simp [cpObjective_zero]

/-- Non-vacuity YES witness: `trivialYesLinearOptInstance` belongs to unconstrained (`UP`). -/
lemma trivialYesLinearOptInstance_mem_unconstrainedL1L2Language (lam : ℝ) :
    trivialYesLinearOptInstance ∈ unconstrainedL1L2Language lam := by
  rw [mem_unconstrainedL1L2Language_iff]
  dsimp only [trivialYesLinearOptInstance]
  refine ⟨0, ?_⟩
  simp [upObjective_zero]

/-- Non-vacuity YES witness: `trivialYesLinearOptInstance` belongs to nonnegative unconstrained
(`NUP`). -/
lemma trivialYesLinearOptInstance_mem_nonnegUnconstrainedL1L2Language (lam : ℝ) :
    trivialYesLinearOptInstance ∈ nonnegUnconstrainedL1L2Language lam := by
  rw [mem_nonnegUnconstrainedL1L2Language_iff]
  dsimp only [trivialYesLinearOptInstance]
  refine ⟨0, fun _ ↦ le_refl 0, ?_⟩
  simp [upObjective_zero]

/-! ### Section 2: Helper Identities for Square-Padded Reduction Instances -/

private lemma sqrt_sq_natCast (k : ℕ) : Real.sqrt ((k * k : ℕ) : ℝ) = (k : ℝ) := by
  have hcast : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hcast, Real.sqrt_sq (Nat.cast_nonneg k)]

private lemma cast_constrained_bound (τ : ℚ) (k : ℕ) :
    (((1 : ℚ) * (k : ℚ) ^ 2 + (-τ) * (k : ℚ) + 0 : ℚ) : ℝ) =
      ((k * k : ℕ) : ℝ) - (τ : ℝ) * Real.sqrt ((k * k : ℕ) : ℝ) := by
  rw [sqrt_sq_natCast k]
  push_cast
  ring

private lemma cast_scaled_unconstrained_bound (s lam' : ℚ) (k : ℕ) :
    ((((s ^ 2 * lam' * (1 - lam' / 4)) * (k : ℚ) ^ 2 +
      (s ^ 2 * lam' * (lam' / 2 - 1)) * (k : ℚ) + (-s ^ 2 * lam' ^ 2 / 4)) : ℚ) : ℝ) =
      (s : ℝ) ^ 2 * optValG (k * k) (lam' : ℝ) := by
  rw [optValG_def, sqrt_sq_natCast k]
  push_cast
  ring

private lemma not_mem_posPartitionLanguage_of_not_valid {ds : List ℕ}
    (hv : ¬ (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d)) :
    ds ∉ posPartitionLanguage := by
  rw [mem_posPartitionLanguage_iff]
  exact fun h ↦ hv ⟨h.1, h.2.1⟩

private lemma upObjective_scaled_eq {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (s lam' : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    upObjective (s • A) (fun r ↦ s * b r) (s ^ 2 * lam') x =
      s ^ 2 * upObjective A b lam' x := by
  have h := upObjective_smul_matrix_rhs A b s x
  simp only [upObjective_def] at h ⊢
  linear_combination h

private lemma scaled_unconstrained_partitionToLinearOpt_iff {s lam' : ℚ}
    (hs : 0 < s) (hlam'0 : 0 < lam') (hlam'2 : lam' < 2) (ds : List ℕ) :
    ds ∈ posPartitionLanguage ↔
      partitionToLinearOpt s
        (s ^ 2 * lam' * (1 - lam' / 4))
        (s ^ 2 * lam' * (lam' / 2 - 1))
        (-s ^ 2 * lam' ^ 2 / 4) ds ∈
        unconstrainedL1L2Language ((s : ℝ) ^ 2 * (lam' : ℝ)) := by
  set c₂ : ℚ := s ^ 2 * lam' * (1 - lam' / 4)
  set c₁ : ℚ := s ^ 2 * lam' * (lam' / 2 - 1)
  set c₀ : ℚ := -s ^ 2 * lam' ^ 2 / 4
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · set k := ds.length + 1
    set m' := k * k
    have hm' : 1 ≤ m' := Nat.mul_pos (by omega) (by omega)
    have hvalid := partitionToLinearOpt_of_valid s c₂ c₁ c₀ hv
    have hs_sq_pos : (0 : ℝ) < (s : ℝ) ^ 2 := sq_pos_of_pos (Rat.cast_pos.mpr hs)
    rw [pad_partitionLanguage_iff ds hv.1 hv.2,
      unconstrained_reduction_iff hm' (Rat.cast_pos.mpr hlam'0) (by exact_mod_cast hlam'2),
      mem_unconstrainedL1L2Language_iff, hvalid]
    dsimp only
    rw [partitionMatrixRat_map_cast, partitionRhsRat_cast, cast_scaled_unconstrained_bound]
    simp only [Rat.cast_natCast, upObjective_scaled_eq]
    exact exists_congr fun x ↦ (mul_le_mul_iff_of_pos_left hs_sq_pos).symm
  · rw [partitionToLinearOpt_of_not_valid s c₂ c₁ c₀ hv]
    exact ⟨fun h ↦ False.elim (not_mem_posPartitionLanguage_of_not_valid hv h), fun h ↦
      False.elim (dummyNoLinearOptInstance_not_mem_unconstrainedL1L2Language
        (mul_nonneg (sq_nonneg _) (Rat.cast_nonneg.mpr hlam'0.le)) h)⟩

private lemma scaled_nonnegUnconstrained_partitionToLinearOpt_iff {s lam' : ℚ}
    (hs : 0 < s) (hlam'0 : 0 < lam') (hlam'2 : lam' < 2) (ds : List ℕ) :
    ds ∈ posPartitionLanguage ↔
      partitionToLinearOpt s
        (s ^ 2 * lam' * (1 - lam' / 4))
        (s ^ 2 * lam' * (lam' / 2 - 1))
        (-s ^ 2 * lam' ^ 2 / 4) ds ∈
        nonnegUnconstrainedL1L2Language ((s : ℝ) ^ 2 * (lam' : ℝ)) := by
  set c₂ : ℚ := s ^ 2 * lam' * (1 - lam' / 4)
  set c₁ : ℚ := s ^ 2 * lam' * (lam' / 2 - 1)
  set c₀ : ℚ := -s ^ 2 * lam' ^ 2 / 4
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · set k := ds.length + 1
    set m' := k * k
    have hm' : 1 ≤ m' := Nat.mul_pos (by omega) (by omega)
    have hvalid := partitionToLinearOpt_of_valid s c₂ c₁ c₀ hv
    have hs_sq_pos : (0 : ℝ) < (s : ℝ) ^ 2 := sq_pos_of_pos (Rat.cast_pos.mpr hs)
    rw [pad_partitionLanguage_iff ds hv.1 hv.2,
      nonnegUnconstrained_reduction_iff hm' (Rat.cast_pos.mpr hlam'0) (by exact_mod_cast hlam'2),
      mem_nonnegUnconstrainedL1L2Language_iff, hvalid]
    dsimp only
    rw [partitionMatrixRat_map_cast, partitionRhsRat_cast, cast_scaled_unconstrained_bound]
    simp only [Rat.cast_natCast, upObjective_scaled_eq]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦
      (mul_le_mul_iff_of_pos_left hs_sq_pos).symm
  · rw [partitionToLinearOpt_of_not_valid s c₂ c₁ c₀ hv]
    exact ⟨fun h ↦ False.elim (not_mem_posPartitionLanguage_of_not_valid hv h), fun h ↦
      False.elim (dummyNoLinearOptInstance_not_mem_nonnegUnconstrainedL1L2Language
        (mul_nonneg (sq_nonneg _) (Rat.cast_nonneg.mpr hlam'0.le)) h)⟩

/-! ### Section 3: Constrained $L_1 - \tau L_2$ $\mathrm{NP}$-Hardness (Theorems 1 & 2) -/

/-- **Theorem 1**: For any rational $\tau > 0$, the nonnegative constrained
$L_1 - \tau L_2$ decision problem `nonnegConstrainedL1L2Language τ` is unconditionally
$\mathrm{NP}$-hard under `encodeLinearOpt`. -/
theorem thm_NCP_isNPHard {τ : ℚ} (hτ : 0 < τ) :
    IsNPHard encodeLinearOpt (nonnegConstrainedL1L2Language (τ : ℝ)) := by
  refine isNPHard_of_partitionToLinearOpt_iff 1 1 (-τ) 0 _ fun ds ↦ ?_
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · set k := ds.length + 1
    set m' := k * k
    have hvalid := partitionToLinearOpt_of_valid 1 1 (-τ) 0 hv
    rw [pad_partitionLanguage_iff ds hv.1 hv.2,
      nonnegConstrained_reduction_iff (Rat.cast_pos.mpr hτ),
      mem_nonnegConstrainedL1L2Language_iff, hvalid]
    dsimp only
    rw [partitionMatrixRat_map_cast, partitionRhsRat_cast, cast_constrained_bound]
    simp only [Rat.cast_one, one_smul, one_mul, Rat.cast_natCast]
  · rw [partitionToLinearOpt_of_not_valid 1 1 (-τ) 0 hv]
    exact ⟨fun h ↦ False.elim (not_mem_posPartitionLanguage_of_not_valid hv h),
      fun h ↦ False.elim (dummyNoLinearOptInstance_not_mem_nonnegConstrainedL1L2Language (τ : ℝ) h)⟩

/-- Corollary of Theorem 1 for $\tau = 1$ (Eq. (1) with nonnegativity constraints):
nonnegative constrained $L_1 - L_2$ minimization is $\mathrm{NP}$-hard. -/
theorem thm_NCP_one_isNPHard :
    IsNPHard encodeLinearOpt (nonnegConstrainedL1L2Language 1) := by
  simpa using thm_NCP_isNPHard (τ := 1) zero_lt_one

/-- **Theorem 2**: For any rational $\tau \in (0, \sqrt{2})$, the constrained
$L_1 - \tau L_2$ decision problem `constrainedL1L2Language τ` is unconditionally
$\mathrm{NP}$-hard under `encodeLinearOpt`. -/
theorem thm_CP_isNPHard {τ : ℚ} (hτ0 : 0 < τ) (hτ2 : (τ : ℝ) < Real.sqrt 2) :
    IsNPHard encodeLinearOpt (constrainedL1L2Language (τ : ℝ)) := by
  refine isNPHard_of_partitionToLinearOpt_iff 1 1 (-τ) 0 _ fun ds ↦ ?_
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · set k := ds.length + 1
    set m' := k * k
    have hvalid := partitionToLinearOpt_of_valid 1 1 (-τ) 0 hv
    rw [pad_partitionLanguage_iff ds hv.1 hv.2,
      constrained_reduction_iff (Rat.cast_pos.mpr hτ0) hτ2,
      mem_constrainedL1L2Language_iff, hvalid]
    dsimp only
    rw [partitionMatrixRat_map_cast, partitionRhsRat_cast, cast_constrained_bound]
    simp only [Rat.cast_one, one_smul, one_mul, Rat.cast_natCast]
  · rw [partitionToLinearOpt_of_not_valid 1 1 (-τ) 0 hv]
    exact ⟨fun h ↦ False.elim (not_mem_posPartitionLanguage_of_not_valid hv h),
      fun h ↦ False.elim (dummyNoLinearOptInstance_not_mem_constrainedL1L2Language (τ : ℝ) h)⟩

/-- Corollary of Theorem 2 for $\tau = 1$ (Eq. (1)): constrained $L_1 - L_2$
minimization is $\mathrm{NP}$-hard. -/
theorem thm_CP_one_isNPHard :
    IsNPHard encodeLinearOpt (constrainedL1L2Language 1) := by
  have h1 : ((1 : ℚ) : ℝ) < Real.sqrt 2 := by
    rw [Rat.cast_one]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  simpa using thm_CP_isNPHard (τ := 1) zero_lt_one h1

/-! ### Section 4: Unconstrained $L_1 - L_2$ $\mathrm{NP}$-Hardness (Theorems 3 & 4) -/

/-- **Theorem 3**: For any rational $\lambda \in (0, 2)$,
`nonnegUnconstrainedL1L2Language lam` is unconditionally $\mathrm{NP}$-hard under
`encodeLinearOpt`. -/
theorem thm_NP_hard_NUP_isNPHard {lam : ℚ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    IsNPHard encodeLinearOpt (nonnegUnconstrainedL1L2Language (lam : ℝ)) := by
  have hiff := scaled_nonnegUnconstrained_partitionToLinearOpt_iff zero_lt_one hlam0 hlam2
  simp only [Rat.cast_one, one_pow, one_mul] at hiff
  exact isNPHard_of_partitionToLinearOpt_iff 1 _ _ _ _ hiff

/-- **Theorem 4**: For any rational $\lambda \in (0, 2)$, the
unconstrained $L_1 - L_2$ decision problem `unconstrainedL1L2Language lam` is unconditionally
$\mathrm{NP}$-hard under `encodeLinearOpt`. -/
theorem thm_NP_hard_up_isNPHard {lam : ℚ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    IsNPHard encodeLinearOpt (unconstrainedL1L2Language (lam : ℝ)) := by
  have hiff := scaled_unconstrained_partitionToLinearOpt_iff zero_lt_one hlam0 hlam2
  simp only [Rat.cast_one, one_pow, one_mul] at hiff
  exact isNPHard_of_partitionToLinearOpt_iff 1 _ _ _ _ hiff

/-- **Subsection 3.3 ($\lambda = s^2$, `(UP)`)**: For any rational $s > 0$ (so
$\sqrt{\lambda} = s \in \mathbb{Q}$, covering arbitrarily large $\lambda \ge 2$), scaling
$(A, b)$ by $s$ yields an unconditional $\mathrm{NP}$-hardness proof for
`unconstrainedL1L2Language (s^2)`. -/
theorem thm_NP_hard_up_sq_isNPHard {s : ℚ} (hs : 0 < s) :
    IsNPHard encodeLinearOpt (unconstrainedL1L2Language ((s : ℝ) ^ 2)) := by
  have hiff := scaled_unconstrained_partitionToLinearOpt_iff hs zero_lt_one (by norm_num)
  simp only [Rat.cast_one, mul_one] at hiff
  exact isNPHard_of_partitionToLinearOpt_iff s _ _ _ _ hiff

/-- **Subsection 3.3 ($\lambda = s^2$, `(NUP)`)**: For any rational $s > 0$, scaling $(A, b)$
by $s$ yields an unconditional $\mathrm{NP}$-hardness proof for
`nonnegUnconstrainedL1L2Language (s^2)`. -/
theorem thm_NP_hard_NUP_sq_isNPHard {s : ℚ} (hs : 0 < s) :
    IsNPHard encodeLinearOpt (nonnegUnconstrainedL1L2Language ((s : ℝ) ^ 2)) := by
  have hiff := scaled_nonnegUnconstrained_partitionToLinearOpt_iff hs zero_lt_one (by norm_num)
  simp only [Rat.cast_one, mul_one] at hiff
  exact isNPHard_of_partitionToLinearOpt_iff s _ _ _ _ hiff

private lemma rational_scale_param_props {lam : ℚ} (hlam : 0 < lam) :
    let s : ℚ := if lam < 2 then 1 else lam
    let lam' : ℚ := lam / s ^ 2
    0 < s ∧ 0 < lam' ∧ lam' < 2 ∧ (s : ℝ) ^ 2 * (lam' : ℝ) = (lam : ℝ) := by
  dsimp only
  split_ifs with hlt
  · refine ⟨zero_lt_one, by simpa using hlam, by simpa using hlt, ?_⟩
    simp
  · push Not at hlt
    have hs : 0 < lam := hlam
    have hlam'_pos : 0 < lam / lam ^ 2 := div_pos hlam (sq_pos_of_pos hlam)
    have hlam'_lt2 : lam / lam ^ 2 < 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hlam)]
      nlinarith
    refine ⟨hs, hlam'_pos, hlam'_lt2, ?_⟩
    push_cast
    have hne : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam.ne'
    field_simp [hne]

/-- **Subsection 3.3 (All rational $\lambda > 0$, `(UP)`)**: For *every* rational $\lambda > 0$
(including all rational $\lambda \ge 2$ regardless of whether $\sqrt{\lambda} \in \mathbb{Q}$),
scaling $(A, b)$ by $s = 1$ ($\lambda < 2$) or $s = \lambda$ ($\lambda \ge 2$) reduces $\lambda$ to
$\lambda' = \lambda / s^2 \in (0, 2)$ and proves `unconstrainedL1L2Language lam` is
unconditionally $\mathrm{NP}$-hard. -/
theorem thm_NP_hard_up_pos_isNPHard {lam : ℚ} (hlam : 0 < lam) :
    IsNPHard encodeLinearOpt (unconstrainedL1L2Language (lam : ℝ)) := by
  let s : ℚ := if lam < 2 then 1 else lam
  let lam' : ℚ := lam / s ^ 2
  obtain ⟨hs, hlam'0, hlam'2, hprod⟩ := rational_scale_param_props hlam
  have hiff := scaled_unconstrained_partitionToLinearOpt_iff hs hlam'0 hlam'2
  rw [hprod] at hiff
  exact isNPHard_of_partitionToLinearOpt_iff s _ _ _ _ hiff

/-- **Subsection 3.3 (All rational $\lambda > 0$, `(NUP)`)**: For *every* rational $\lambda > 0$
(including all rational $\lambda \ge 2$), scaling $(A, b)$ by $s = 1$ ($\lambda < 2$) or
$s = \lambda$ ($\lambda \ge 2$) proves `nonnegUnconstrainedL1L2Language lam` is unconditionally
$\mathrm{NP}$-hard. -/
theorem thm_NP_hard_NUP_pos_isNPHard {lam : ℚ} (hlam : 0 < lam) :
    IsNPHard encodeLinearOpt (nonnegUnconstrainedL1L2Language (lam : ℝ)) := by
  let s : ℚ := if lam < 2 then 1 else lam
  let lam' : ℚ := lam / s ^ 2
  obtain ⟨hs, hlam'0, hlam'2, hprod⟩ := rational_scale_param_props hlam
  have hiff := scaled_nonnegUnconstrained_partitionToLinearOpt_iff hs hlam'0 hlam'2
  rw [hprod] at hiff
  exact isNPHard_of_partitionToLinearOpt_iff s _ _ _ _ hiff

end Papers.arxiv_2411_03216

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v2), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.NonsingularWeiszfeld
public import Papers.arxiv_2412_15546.SingularDescent

/-!
# $q$P$p$NWAWS Algorithm, Backtracking, Boundedness, and Cluster Points

Formalization of the $q$P$p$NWAWS sequence predicates, Algorithm 1 backtracking step-size
selection, monotonicity and boundedness of iterates, and existence of cluster points on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.IsQPpNWAWSSeq` (`isQPpNWAWSSeq_def`, `isQPpNWAWSSeq_iff`),
  `Papers.arxiv_2412_15546.IsRepairedQPpNWAWSSeq` (`isRepairedQPpNWAWSSeq_def`,
  `isRepairedQPpNWAWSSeq_iff`),
  `Papers.arxiv_2412_15546.IsQPpNWAWSSeq.isRepairedQPpNWAWSSeq`: sequence predicates.
- `Papers.arxiv_2412_15546.backtrackExponent` (`backtrackExponent_def`,
  `backtrackExponent_spec`), `Papers.arxiv_2412_15546.desingDir_ne_zero_of_not_isMinOn`,
  `Papers.arxiv_2412_15546.repairedDesingDir_ne_zero_of_not_isMinOn`,
  `Papers.arxiv_2412_15546.exists_backtrackExponent_desingDir_lt`,
  `Papers.arxiv_2412_15546.exists_backtrackExponent_repairedDesingDir_lt`,
  `Papers.arxiv_2412_15546.qPpNWAWSStep` (`qPpNWAWSStep_def`),
  `Papers.arxiv_2412_15546.qPpNWAWSSeq` (`qPpNWAWSSeq_def`, `qPpNWAWSSeq_zero`,
  `qPpNWAWSSeq_succ`), `Papers.arxiv_2412_15546.repairedQPpNWAWSStep`
  (`repairedQPpNWAWSStep_def`), `Papers.arxiv_2412_15546.repairedQPpNWAWSSeq`
  (`repairedQPpNWAWSSeq_def`, `repairedQPpNWAWSSeq_zero`, `repairedQPpNWAWSSeq_succ`),
  `Papers.arxiv_2412_15546.isQPpNWAWSSeq_qPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.isRepairedQPpNWAWSSeq_repairedQPpNWAWSSeq`: Algorithm 1 backtracking.
- `Papers.arxiv_2412_15546.antitone_weberCost_of_isRepairedQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.antitone_weberCost_of_isQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.isBounded_range_of_isRepairedQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.isBounded_range_of_isQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.nonempty_clusterPts_of_isRepairedQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.nonempty_clusterPts_of_isQPpNWAWSSeq`: monotonicity, boundedness,
  and cluster-point existence.

## Source correspondence

- `arXiv:2412.15546v2` (`AAAI_qppnwaws.tex`):
  - Section 3.2 & Supplementary Section A (Eq. (17), Eq. (18), Algorithm 1):
    `IsQPpNWAWSSeq`, `backtrackExponent`, `qPpNWAWSStep`, `qPpNWAWSSeq`.
  - Section 3.3 & Supplementary Section B.6 (Lemma 9):
    `isBounded_range_of_isQPpNWAWSSeq`, `nonempty_clusterPts_of_isQPpNWAWSSeq`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Sequence Predicates and Algorithm 1 Backtracking -/

section AlgorithmAndSequences

private def rawSeqWithDir {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (dir : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) : Prop := by
  classical exact ∀ k : ℕ,
    if IsMinOn (weberCost p q x ξ) Set.univ (y k) then y (k + 1) = y k
    else if y k ∉ singularSet x then y (k + 1) = weiszfeldOp p q x ξ (y k)
    else ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • dir (y k) ∧
      weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)

private lemma ite_seq_iff_aux {m d : ℕ} {p q : ℝ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} {dir : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → EuclideanSpace ℝ (Fin d)} :
    rawSeqWithDir p q x ξ dir y ↔ ∀ k : ℕ,
      (IsMinOn (weberCost p q x ξ) Set.univ (y k) → y (k + 1) = y k) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∉ singularSet x →
        y (k + 1) = weiszfeldOp p q x ξ (y k)) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∈ singularSet x →
        ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • dir (y k) ∧
          weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)) := by
  classical rw [rawSeqWithDir]; refine forall_congr' fun k ↦ ?_
  by_cases hmin : IsMinOn (weberCost p q x ξ) Set.univ (y k)
  · simp [hmin]
  · by_cases hns : y k ∉ singularSet x
    · simp [hmin, hns]
    · rw [ite_eq_right hmin, ite_eq_right hns]
      exact ⟨fun h ↦ ⟨fun h' ↦ False.elim (hmin h'), fun _ h' ↦ False.elim (hns h'), fun _ _ ↦ h⟩,
        fun ⟨_, _, h⟩ ↦ h hmin (not_not.1 hns)⟩

/-- A sequence `y : ℕ → EuclideanSpace ℝ (Fin d)` satisfies the $q$P$p$NWAWS recurrence if
minimizers stay fixed, nonsingular non-minimizers use `weiszfeldOp`, and singular non-minimizers
take a strictly descending positive step along `-desingDir`. -/
def IsQPpNWAWSSeq {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) : Prop := by
  classical exact ∀ k : ℕ,
    if IsMinOn (weberCost p q x ξ) Set.univ (y k) then y (k + 1) = y k
    else if y k ∉ singularSet x then y (k + 1) = weiszfeldOp p q x ξ (y k)
    else ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • desingDir p q x ξ (y k) ∧
      weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)

/-- Definitional unfolding of `IsQPpNWAWSSeq`. -/
theorem isQPpNWAWSSeq_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsQPpNWAWSSeq p q x ξ y = by
      classical exact ∀ k : ℕ,
        if IsMinOn (weberCost p q x ξ) Set.univ (y k) then y (k + 1) = y k
        else if y k ∉ singularSet x then y (k + 1) = weiszfeldOp p q x ξ (y k)
        else ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • desingDir p q x ξ (y k) ∧
          weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k) := by
  rfl

/-- Elementwise characterization of `IsQPpNWAWSSeq`. -/
@[simp, grind =]
theorem isQPpNWAWSSeq_iff {m d : ℕ} {p q : ℝ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsQPpNWAWSSeq p q x ξ y ↔ ∀ k : ℕ,
      (IsMinOn (weberCost p q x ξ) Set.univ (y k) → y (k + 1) = y k) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∉ singularSet x →
        y (k + 1) = weiszfeldOp p q x ξ (y k)) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∈ singularSet x →
        ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • desingDir p q x ξ (y k) ∧
          weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)) :=
  ite_seq_iff_aux (dir := desingDir p q x ξ)

/-- Repaired $q$P$p$NWAWS recurrence predicate using `repairedDesingDir` at singular
non-minimizers. -/
def IsRepairedQPpNWAWSSeq {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)) : Prop := by
  classical exact ∀ k : ℕ,
    if IsMinOn (weberCost p q x ξ) Set.univ (y k) then y (k + 1) = y k
    else if y k ∉ singularSet x then y (k + 1) = weiszfeldOp p q x ξ (y k)
    else ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • repairedDesingDir p q x ξ (y k) ∧
      weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)

/-- Definitional unfolding of `IsRepairedQPpNWAWSSeq`. -/
theorem isRepairedQPpNWAWSSeq_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsRepairedQPpNWAWSSeq p q x ξ y = by
      classical exact ∀ k : ℕ,
        if IsMinOn (weberCost p q x ξ) Set.univ (y k) then y (k + 1) = y k
        else if y k ∉ singularSet x then y (k + 1) = weiszfeldOp p q x ξ (y k)
        else ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • repairedDesingDir p q x ξ (y k) ∧
          weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k) := by
  rfl

/-- Elementwise characterization of `IsRepairedQPpNWAWSSeq`. -/
@[simp, grind =]
theorem isRepairedQPpNWAWSSeq_iff {m d : ℕ} {p q : ℝ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsRepairedQPpNWAWSSeq p q x ξ y ↔ ∀ k : ℕ,
      (IsMinOn (weberCost p q x ξ) Set.univ (y k) → y (k + 1) = y k) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∉ singularSet x →
        y (k + 1) = weiszfeldOp p q x ξ (y k)) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∈ singularSet x →
        ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • repairedDesingDir p q x ξ (y k) ∧
          weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)) :=
  ite_seq_iff_aux (dir := repairedDesingDir p q x ξ)

/-- When `1 < p`, every `IsQPpNWAWSSeq` is also an `IsRepairedQPpNWAWSSeq`. -/
theorem IsQPpNWAWSSeq.isRepairedQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp : 1 < p)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) : IsRepairedQPpNWAWSSeq p q x ξ y := by
  rw [isRepairedQPpNWAWSSeq_iff]; intro k; rcases (isQPpNWAWSSeq_iff.1 hy) k with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun hmin hs ↦ by
    simpa only [repairedDesingDir_eq_desingDir_of_one_lt_p hp q x ξ (y k)] using h3 hmin hs⟩

/-- Smallest backtracking exponent `w : ℕ` such that `ρ ^ w * lpNorm p dir` strictly decreases
`weberCost p q x ξ` along `-dir` from `y`, defaulting to `0` if no such `w` exists. -/
noncomputable def backtrackExponent {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (dir y : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical exact if h : ∃ w : ℕ,
      weberCost p q x ξ (y - (ρ ^ w * lpNorm p dir) • dir) < weberCost p q x ξ y then
    Nat.find h else 0

/-- Definitional unfolding of `backtrackExponent`. -/
theorem backtrackExponent_def {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (dir y : EuclideanSpace ℝ (Fin d)) :
    backtrackExponent p q ρ x ξ dir y = by
      classical exact if h : ∃ w : ℕ,
          weberCost p q x ξ (y - (ρ ^ w * lpNorm p dir) • dir) < weberCost p q x ξ y then
        Nat.find h else 0 := by
  rfl

/-- Whenever a strictly descending backtracking exponent exists, `backtrackExponent` attains strict
descent of `weberCost p q x ξ`. -/
theorem backtrackExponent_spec {m d : ℕ} {p q ρ : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} {dir y : EuclideanSpace ℝ (Fin d)}
    (h : ∃ w : ℕ, weberCost p q x ξ (y - (ρ ^ w * lpNorm p dir) • dir) < weberCost p q x ξ y) :
    weberCost p q x ξ (y - (ρ ^ backtrackExponent p q ρ x ξ dir y * lpNorm p dir) • dir) <
      weberCost p q x ξ y := by
  classical rw [backtrackExponent_def, dite_eq_left h]; exact Nat.find_spec h

private lemma dir_ne_zero_of_exists_step {m d : ℕ} {p q : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} {y dir : EuclideanSpace ℝ (Fin d)}
    (hstep : ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost p q x ξ (y - lam • dir) < weberCost p q x ξ y) : dir ≠ 0 := fun hzero ↦ by
  obtain ⟨lam_star, hpos, hlt⟩ := hstep
  have hlt' := hlt lam_star hpos le_rfl; rw [hzero, smul_zero, sub_zero] at hlt'
  exact lt_irrefl _ hlt'

private lemma exists_backtrack_of_exists_step {m d : ℕ} {p q ρ : ℝ} (hp0 : 0 < p) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ}
    {dir y : EuclideanSpace ℝ (Fin d)} (hdir : dir ≠ 0)
    (hstep : ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost p q x ξ (y - lam • dir) < weberCost p q x ξ y) :
    ∃ w : ℕ, weberCost p q x ξ (y - (ρ ^ w * lpNorm p dir) • dir) < weberCost p q x ξ y := by
  obtain ⟨lam_star, hlam_pos, hlt⟩ := hstep
  have htend : Tendsto (fun w : ℕ ↦ ρ ^ w * lpNorm p dir) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const (lpNorm p dir)
  obtain ⟨w, hw⟩ := (htend.eventually (eventually_lt_nhds hlam_pos)).exists
  exact ⟨w, hlt _ (mul_pos (pow_pos hρ0 w) ((lpNorm_pos_iff hp0).2 hdir)) hw.le⟩

/-- For `1 < p < 2`, `1 ≤ q ≤ p`, injective `x`, and positive `ξ`, `desingDir p q x ξ y` is
nonzero at every non-minimal singular point `y`. -/
theorem desingDir_ne_zero_of_not_isMinOn {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hmin : ¬ IsMinOn (weberCost p q x ξ) Set.univ y) : desingDir p q x ξ y ≠ 0 :=
  dir_ne_zero_of_exists_step
    (exists_step_weberCost_desingDir_lt_of_one_lt_p hp1 hp2 hq1 hqp x hinj hξ hy hmin)

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, injective `x`, and positive `ξ`, `repairedDesingDir p q x ξ y`
is nonzero at every non-minimal singular point `y`. -/
theorem repairedDesingDir_ne_zero_of_not_isMinOn {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hmin : ¬ IsMinOn (weberCost p q x ξ) Set.univ y) : repairedDesingDir p q x ξ y ≠ 0 :=
  dir_ne_zero_of_exists_step
    (exists_step_weberCost_repairedDesingDir_lt hp1 hp2 hq1 hqp x hinj hξ hy hmin)

/-- For `1 < p < 2`, `1 ≤ q ≤ p`, injective `x`, positive `ξ`, and `0 < ρ < 1`, backtracking
along `-desingDir p q x ξ y` strictly decreases `weberCost` at some exponent `w : ℕ`. -/
theorem exists_backtrackExponent_desingDir_lt {m d : ℕ} {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hmin : ¬ IsMinOn (weberCost p q x ξ) Set.univ y) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ w : ℕ, weberCost p q x ξ
      (y - (ρ ^ w * lpNorm p (desingDir p q x ξ y)) • desingDir p q x ξ y) <
      weberCost p q x ξ y :=
  exists_backtrack_of_exists_step (zero_lt_one.trans hp1) hρ0 hρ1
    (desingDir_ne_zero_of_not_isMinOn hp1 hp2 hq1 hqp x hinj hξ hy hmin)
    (exists_step_weberCost_desingDir_lt_of_one_lt_p hp1 hp2 hq1 hqp x hinj hξ hy hmin)

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, injective `x`, positive `ξ`, and `0 < ρ < 1`, backtracking
along `-repairedDesingDir p q x ξ y` strictly decreases `weberCost` at some exponent `w : ℕ`. -/
theorem exists_backtrackExponent_repairedDesingDir_lt {m d : ℕ} {p q ρ : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hmin : ¬ IsMinOn (weberCost p q x ξ) Set.univ y) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ w : ℕ, weberCost p q x ξ
      (y - (ρ ^ w * lpNorm p (repairedDesingDir p q x ξ y)) • repairedDesingDir p q x ξ y) <
      weberCost p q x ξ y :=
  exists_backtrack_of_exists_step (zero_lt_one.trans_le hp1) hρ0 hρ1
    (repairedDesingDir_ne_zero_of_not_isMinOn hp1 hp2 hq1 hqp x hinj hξ hy hmin)
    (exists_step_weberCost_repairedDesingDir_lt hp1 hp2 hq1 hqp x hinj hξ hy hmin)

/-- One backtracking iteration step of $q$P$p$NWAWS with line-search factor `ρ`. -/
noncomputable def qPpNWAWSStep {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical exact if IsMinOn (weberCost p q x ξ) Set.univ y then y
    else if y ∉ singularSet x then weiszfeldOp p q x ξ y
    else y - (ρ ^ backtrackExponent p q ρ x ξ (desingDir p q x ξ y) y *
      lpNorm p (desingDir p q x ξ y)) • desingDir p q x ξ y

/-- Definitional unfolding of `qPpNWAWSStep`. -/
theorem qPpNWAWSStep_def {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    qPpNWAWSStep p q ρ x ξ y = by
      classical exact if IsMinOn (weberCost p q x ξ) Set.univ y then y
        else if y ∉ singularSet x then weiszfeldOp p q x ξ y
        else y - (ρ ^ backtrackExponent p q ρ x ξ (desingDir p q x ξ y) y *
          lpNorm p (desingDir p q x ξ y)) • desingDir p q x ξ y := by
  rfl

/-- Backtracking $q$P$p$NWAWS iterate sequence starting at `y₀`. -/
noncomputable def qPpNWAWSSeq {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (qPpNWAWSStep p q ρ x ξ)^[k] y₀

/-- Definitional unfolding of `qPpNWAWSSeq`. -/
theorem qPpNWAWSSeq_def {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    qPpNWAWSSeq p q ρ x ξ y₀ k = (qPpNWAWSStep p q ρ x ξ)^[k] y₀ := by
  rfl

/-- Initial iterate of `qPpNWAWSSeq`. -/
@[simp, grind =]
theorem qPpNWAWSSeq_zero {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) : qPpNWAWSSeq p q ρ x ξ y₀ 0 = y₀ :=
  Function.iterate_zero_apply _ y₀

/-- Successor iterate of `qPpNWAWSSeq`. -/
@[simp, grind =]
theorem qPpNWAWSSeq_succ {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    qPpNWAWSSeq p q ρ x ξ y₀ (k + 1) = qPpNWAWSStep p q ρ x ξ (qPpNWAWSSeq p q ρ x ξ y₀ k) :=
  Function.iterate_succ_apply' _ k y₀

/-- One repaired backtracking step using `repairedDesingDir` at singular iterates. -/
noncomputable def repairedQPpNWAWSStep {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical exact if IsMinOn (weberCost p q x ξ) Set.univ y then y
    else if y ∉ singularSet x then weiszfeldOp p q x ξ y
    else y - (ρ ^ backtrackExponent p q ρ x ξ (repairedDesingDir p q x ξ y) y *
      lpNorm p (repairedDesingDir p q x ξ y)) • repairedDesingDir p q x ξ y

/-- Definitional unfolding of `repairedQPpNWAWSStep`. -/
theorem repairedQPpNWAWSStep_def {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    repairedQPpNWAWSStep p q ρ x ξ y = by
      classical exact if IsMinOn (weberCost p q x ξ) Set.univ y then y
        else if y ∉ singularSet x then weiszfeldOp p q x ξ y
        else y - (ρ ^ backtrackExponent p q ρ x ξ (repairedDesingDir p q x ξ y) y *
          lpNorm p (repairedDesingDir p q x ξ y)) • repairedDesingDir p q x ξ y := by
  rfl

/-- Repaired backtracking iterate sequence starting at `y₀`. -/
noncomputable def repairedQPpNWAWSSeq {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (repairedQPpNWAWSStep p q ρ x ξ)^[k] y₀

/-- Definitional unfolding of `repairedQPpNWAWSSeq`. -/
theorem repairedQPpNWAWSSeq_def {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    repairedQPpNWAWSSeq p q ρ x ξ y₀ k = (repairedQPpNWAWSStep p q ρ x ξ)^[k] y₀ := by
  rfl

/-- Initial iterate of `repairedQPpNWAWSSeq`. -/
@[simp, grind =]
theorem repairedQPpNWAWSSeq_zero {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    repairedQPpNWAWSSeq p q ρ x ξ y₀ 0 = y₀ := Function.iterate_zero_apply _ y₀

/-- Successor iterate of `repairedQPpNWAWSSeq`. -/
@[simp, grind =]
theorem repairedQPpNWAWSSeq_succ {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    repairedQPpNWAWSSeq p q ρ x ξ y₀ (k + 1) =
      repairedQPpNWAWSStep p q ρ x ξ (repairedQPpNWAWSSeq p q ρ x ξ y₀ k) :=
  Function.iterate_succ_apply' _ k y₀

private noncomputable def stepWithDir {m d : ℕ} (p q ρ : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (dir : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical exact if IsMinOn (weberCost p q x ξ) Set.univ y then y
    else if y ∉ singularSet x then weiszfeldOp p q x ξ y
    else y - (ρ ^ backtrackExponent p q ρ x ξ (dir y) y * lpNorm p (dir y)) • dir y

private lemma isSeqWithDir_of_step {m d : ℕ} {p q ρ : ℝ} (hp0 : 0 < p) (hρ0 : 0 < ρ)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ}
    {dir : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hstep : ∀ k, y (k + 1) = stepWithDir p q ρ x ξ dir (y k))
    (hdir : ∀ z ∈ singularSet x, ¬ IsMinOn (weberCost p q x ξ) Set.univ z → dir z ≠ 0 ∧ ∃ w : ℕ,
      weberCost p q x ξ (z - (ρ ^ w * lpNorm p (dir z)) • dir z) < weberCost p q x ξ z) :
    ∀ k : ℕ, (IsMinOn (weberCost p q x ξ) Set.univ (y k) → y (k + 1) = y k) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∉ singularSet x →
        y (k + 1) = weiszfeldOp p q x ξ (y k)) ∧
      (¬ IsMinOn (weberCost p q x ξ) Set.univ (y k) → y k ∈ singularSet x →
        ∃ lam : ℝ, 0 < lam ∧ y (k + 1) = y k - lam • dir (y k) ∧
          weberCost p q x ξ (y (k + 1)) < weberCost p q x ξ (y k)) := by
  classical intro k; refine ⟨fun hmin ↦ ?_, fun hmin hns ↦ ?_, fun hmin hs ↦ ?_⟩
  · rw [hstep k, stepWithDir, ite_eq_left hmin]
  · rw [hstep k, stepWithDir, ite_eq_right hmin, ite_eq_left hns]
  · rw [hstep k, stepWithDir, ite_eq_right hmin, ite_eq_right (not_not.2 hs)]
    obtain ⟨hne, hex⟩ := hdir (y k) hs hmin
    exact ⟨_, mul_pos (pow_pos hρ0 _) ((lpNorm_pos_iff hp0).2 hne), rfl,
      backtrackExponent_spec hex⟩

/-- For `1 < p < 2`, `1 ≤ q ≤ p`, injective `x`, positive `ξ`, and `0 < ρ < 1`,
`qPpNWAWSSeq p q ρ x ξ y₀` satisfies `IsQPpNWAWSSeq p q x ξ`. -/
theorem isQPpNWAWSSeq_qPpNWAWSSeq {m d : ℕ} {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y₀ : EuclideanSpace ℝ (Fin d)) :
    IsQPpNWAWSSeq p q x ξ (qPpNWAWSSeq p q ρ x ξ y₀) :=
  isQPpNWAWSSeq_iff.2 <| isSeqWithDir_of_step (zero_lt_one.trans hp1) hρ0
    (fun k ↦ by rw [qPpNWAWSSeq_succ, qPpNWAWSStep_def]; rfl) fun _ hz hmin ↦
      ⟨desingDir_ne_zero_of_not_isMinOn hp1 hp2 hq1 hqp x hinj hξ hz hmin,
       exists_backtrackExponent_desingDir_lt hp1 hp2 hq1 hqp x hinj hξ hz hmin hρ0 hρ1⟩

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, injective `x`, positive `ξ`, and `0 < ρ < 1`,
`repairedQPpNWAWSSeq p q ρ x ξ y₀` satisfies `IsRepairedQPpNWAWSSeq p q x ξ`. -/
theorem isRepairedQPpNWAWSSeq_repairedQPpNWAWSSeq {m d : ℕ} {p q ρ : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y₀ : EuclideanSpace ℝ (Fin d)) :
    IsRepairedQPpNWAWSSeq p q x ξ (repairedQPpNWAWSSeq p q ρ x ξ y₀) :=
  isRepairedQPpNWAWSSeq_iff.2 <| isSeqWithDir_of_step (zero_lt_one.trans_le hp1) hρ0
    (fun k ↦ by rw [repairedQPpNWAWSSeq_succ, repairedQPpNWAWSStep_def]; rfl) fun _ hz hmin ↦
      ⟨repairedDesingDir_ne_zero_of_not_isMinOn hp1 hp2 hq1 hqp x hinj hξ hz hmin,
       exists_backtrackExponent_repairedDesingDir_lt hp1 hp2 hq1 hqp x hinj hξ hz hmin hρ0 hρ1⟩

end AlgorithmAndSequences

/-! ### Monotonicity, Boundedness, and Existence of Cluster Points -/

section Boundedness

/-- Objective values along any `IsRepairedQPpNWAWSSeq` are antitone when `1 ≤ p < 2`, `1 ≤ q ≤ p`,
`0 < m`, and `∀ i, 0 < ξ i`. -/
theorem antitone_weberCost_of_isRepairedQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsRepairedQPpNWAWSSeq p q x ξ y) : Antitone (fun k ↦ weberCost p q x ξ (y k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases (isRepairedQPpNWAWSSeq_iff.1 hy) k with ⟨h1, h2, h3⟩
  by_cases hmin : IsMinOn (weberCost p q x ξ) Set.univ (y k)
  · rw [h1 hmin]
  · by_cases hns : y k ∉ singularSet x
    · rw [h2 hmin hns]; exact weberCost_weiszfeldOp_le hp1 hp2 hq1 hqp hm x hξ hns
    · obtain ⟨_, _, _, hlt⟩ := h3 hmin (not_not.1 hns); exact hlt.le

/-- Objective values along any `IsQPpNWAWSSeq` are antitone for `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`,
and `∀ i, 0 < ξ i`. -/
theorem antitone_weberCost_of_isQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) : Antitone (fun k ↦ weberCost p q x ξ (y k)) :=
  antitone_weberCost_of_isRepairedQPpNWAWSSeq hp1.le hp2 hq1 hqp hm hξ
    (hy.isRepairedQPpNWAWSSeq hp1)

/-- Every `IsRepairedQPpNWAWSSeq` has bounded range for `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, and
`∀ i, 0 < ξ i`. -/
theorem isBounded_range_of_isRepairedQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsRepairedQPpNWAWSSeq p q x ξ y) : Bornology.IsBounded (Set.range y) := by
  have hanti := antitone_weberCost_of_isRepairedQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  refine (isCompact_sublevel_weberCost hp1 hq1 hm x hξ
    (weberCost p q x ξ (y 0))).isBounded.subset fun _ ⟨k, hk⟩ ↦ hk ▸ hanti (Nat.zero_le k)

/-- Every `IsQPpNWAWSSeq` has bounded range for `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, and
`∀ i, 0 < ξ i`. -/
theorem isBounded_range_of_isQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) : Bornology.IsBounded (Set.range y) :=
  isBounded_range_of_isRepairedQPpNWAWSSeq hp1.le hp2 hq1 hqp hm hξ (hy.isRepairedQPpNWAWSSeq hp1)

/-- Every `IsRepairedQPpNWAWSSeq` admits a cluster point for `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`,
and `∀ i, 0 < ξ i`. -/
theorem nonempty_clusterPts_of_isRepairedQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsRepairedQPpNWAWSSeq p q x ξ y) :
    ∃ z : EuclideanSpace ℝ (Fin d), MapClusterPt z atTop y := by
  have hanti := antitone_weberCost_of_isRepairedQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  obtain ⟨z, -, hz⟩ := (isCompact_sublevel_weberCost hp1 hq1 hm x hξ
    (weberCost p q x ξ (y 0))).exists_mapClusterPt (f := atTop) (u := y)
    (tendsto_principal.2 (Eventually.of_forall fun k ↦ hanti (Nat.zero_le k)))
  exact ⟨z, hz⟩

/-- Every `IsQPpNWAWSSeq` admits a cluster point for `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, and
`∀ i, 0 < ξ i`. -/
theorem nonempty_clusterPts_of_isQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) : ∃ z : EuclideanSpace ℝ (Fin d), MapClusterPt z atTop y :=
  nonempty_clusterPts_of_isRepairedQPpNWAWSSeq hp1.le hp2 hq1 hqp hm hξ
    (hy.isRepairedQPpNWAWSSeq hp1)

end Boundedness

end Papers.arxiv_2412_15546

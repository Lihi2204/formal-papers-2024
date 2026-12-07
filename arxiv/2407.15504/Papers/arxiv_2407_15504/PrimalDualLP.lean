module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v2), https://arxiv.org/abs/2407.15504v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15504.Defs
public import Mathlib.Data.Finset.Max

import PaperLib.Optimization.LinearProgramming.StrongDuality
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Primal and Dual Linear Programs for Prompt Compression

General separable simplex-constrained linear programming duality, Lagrangian minimax equivalence,
and primal/dual linear programming characterizations of the query-agnostic distortion-rate
function for black-box language models (`arXiv:2407.15504v2`).

## Main declarations

* **Separable simplex-constrained LP and dual LP**: `IsSeparableLPFeasible`, `separableLPObj`,
  `separableLPVal`, `separableLPValEReal`, `separableDualObj`, `separableDualVal`,
  `separableDualValEReal`, `separableMinRate`, `separableMinRate_le_of_feasible`,
  `exists_separableLPFeasible_of_ge`, `separable_weak_duality`,
  `separableDualVal_le_of_forall_le`, `separableDualObj_le_separableDualVal`,
  `exists_separableLP_and_dual_optimal`, `separableLPVal_eq_separableDualVal`.
* **Lagrangian and Sion minimax derivation**: `SimplexProd`, `isCompact_simplexProd`,
  `convex_simplexProd`, `nonempty_simplexProd`, `separableLagrangian_minimax`,
  `iInf_simplexProd_separableLagrangian_eq`, `iSup_nonneg_separableLagrangian_eq`,
  `iInf_simplexProd_iSup_nonneg_separableLagrangian_eq`,
  `iSup_nonneg_iInf_simplexProd_separableLagrangian_eq`,
  `separableLPValEReal_eq_separableDualValEReal`, `fullSeparableLagrangian`,
  `iSup_fullSeparableLagrangian_eq`, `iInf_nonneg_fullSeparableLagrangian_eq`,
  `iSup_iInf_fullSeparableLagrangian_eq`, `fullSeparableLagrangian_minimax`.
* **Query-agnostic prompt compression primal and dual LPs**: `agnosticDistVec`,
  `agnosticDistVec_eq_marginalX_mul_expected`, `agnosticRateVec`,
  `card_image_agnosticRateVec_le_len`, `agnosticPrimalLP`, `agnosticDualLP`,
  `agnosticDistVec_nonneg`, `agnosticRateVec_nonneg`, `separableMinRate_agnosticRateVec_eq`,
  `distortionRate_eq_agnosticPrimalLP`, `distortionRateEReal_eq_agnosticPrimalLPEReal`,
  `distortionRate_eq_agnosticDualLP`, `distortionRateEReal_eq_agnosticDualLPEReal`.

## Source correspondence

* Section 3.2 Proposition 1, `(LP)`, Eq. (4) (`sections/rate_dist.tex`): `agnosticDistVec`,
  `agnosticDistVec_eq_marginalX_mul_expected`, `agnosticRateVec`,
  `card_image_agnosticRateVec_le_len`, `agnosticPrimalLP`, `distortionRate_eq_agnosticPrimalLP`,
  `distortionRateEReal_eq_agnosticPrimalLPEReal`.
* Section 3.2 Theorem 1, `(dual-LP)` (`sections/rate_dist.tex`): `agnosticDualLP`,
  `distortionRate_eq_agnosticDualLP`,
  `distortionRateEReal_eq_agnosticDualLPEReal`.
* Appendix A.1 (`sections/app-proofs.tex`): `SimplexProd`,
  `isCompact_simplexProd`, `convex_simplexProd`, `nonempty_simplexProd`,
  `separableLagrangian_minimax`, `iInf_simplexProd_separableLagrangian_eq`,
  `iSup_nonneg_separableLagrangian_eq`, `iInf_simplexProd_iSup_nonneg_separableLagrangian_eq`,
  `iSup_nonneg_iInf_simplexProd_separableLagrangian_eq`,
  `separableLPValEReal_eq_separableDualValEReal`, `fullSeparableLagrangian`,
  `iSup_fullSeparableLagrangian_eq`, `iInf_nonneg_fullSeparableLagrangian_eq`,
  `iSup_iInf_fullSeparableLagrangian_eq`, `fullSeparableLagrangian_minimax`.

## Formalization Notes

* Section 3.2 Proposition 1 (`sections/rate_dist.tex`) defines `\calM_x` as
  prompts strictly shorter than `x`, omitting the identity prompt `x`. The primal and dual LPs
  here use the repaired active candidate set `activePrompts len x = {m | len m < len x ∨ m = x}`,
  matching Eq. (3); compiling counterexamples to the literal statement appear in
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2407_15504

/-! ### General separable simplex-constrained LP and dual LP -/

section SeparableLP

/-- Feasibility of a block-simplex decision vector `z` for a separable linear program with rate
coefficients `r` and rate budget `R`. -/
def IsSeparableLPFeasible {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) : Prop :=
  (∀ i m, 0 ≤ z i m) ∧ (∀ i, ∑ m, z i m = 1) ∧ (∑ i, ∑ m, r i m * z i m ≤ R)

theorem isSeparableLPFeasible_def {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) :
    IsSeparableLPFeasible r R z =
      ((∀ i m, 0 ≤ z i m) ∧ (∀ i, ∑ m, z i m = 1) ∧ (∑ i, ∑ m, r i m * z i m ≤ R)) :=
  (rfl)

@[simp, grind =]
theorem isSeparableLPFeasible_iff {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) :
    IsSeparableLPFeasible r R z ↔
      (∀ i m, 0 ≤ z i m) ∧ (∀ i, ∑ m, z i m = 1) ∧ (∑ i, ∑ m, r i m * z i m ≤ R) :=
  Iff.rfl

noncomputable instance instDecidableIsSeparableLPFeasible {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, Fintype (M i)] (r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) :
    Decidable (IsSeparableLPFeasible r R z) :=
  Classical.propDecidable _

/-- Coordinatewise nonnegativity of a feasible vector for a separable simplex LP. -/
theorem IsSeparableLPFeasible.nonneg {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] {r : ∀ i, M i → ℝ} {R : ℝ} {z : ∀ i, M i → ℝ}
    (hz : IsSeparableLPFeasible r R z) (i : ι) (m : M i) : 0 ≤ z i m :=
  hz.1 i m

/-- Block-wise simplex sum equality of a feasible vector for a separable simplex LP. -/
theorem IsSeparableLPFeasible.sum_eq_one {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] {r : ∀ i, M i → ℝ} {R : ℝ} {z : ∀ i, M i → ℝ}
    (hz : IsSeparableLPFeasible r R z) (i : ι) : ∑ m, z i m = 1 :=
  hz.2.1 i

/-- Rate budget inequality of a feasible vector for a separable simplex LP. -/
theorem IsSeparableLPFeasible.rate_le {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] {r : ∀ i, M i → ℝ} {R : ℝ} {z : ∀ i, M i → ℝ}
    (hz : IsSeparableLPFeasible r R z) : ∑ i, ∑ m, r i m * z i m ≤ R :=
  hz.2.2

/-- Objective function of a separable simplex-constrained linear program. -/
def separableLPObj {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d : ∀ i, M i → ℝ) (z : ∀ i, M i → ℝ) : ℝ :=
  ∑ i, ∑ m, d i m * z i m

theorem separableLPObj_def {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d : ∀ i, M i → ℝ) (z : ∀ i, M i → ℝ) :
    separableLPObj d z = ∑ i, ∑ m, d i m * z i m :=
  (rfl)

/-- Real-valued optimal value of a separable simplex-constrained linear program. -/
noncomputable def separableLPVal {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z, IsSeparableLPFeasible r R z ∧ separableLPObj d z = v}

theorem separableLPVal_def {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) :
    separableLPVal d r R =
      sInf {v : ℝ | ∃ z, IsSeparableLPFeasible r R z ∧ separableLPObj d z = v} :=
  (rfl)

/-- Extended real-valued optimal value of a separable simplex-constrained linear program. -/
noncomputable def separableLPValEReal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) : EReal :=
  ⨅ z : {z // IsSeparableLPFeasible r R z}, (separableLPObj d z.1 : EReal)

theorem separableLPValEReal_def {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) :
    separableLPValEReal d r R =
      ⨅ z : {z // IsSeparableLPFeasible r R z}, (separableLPObj d z.1 : EReal) :=
  (rfl)

/-- Dual objective function of a separable simplex-constrained linear program at multiplier
`lam`. -/
noncomputable def separableDualObj {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R lam : ℝ) : ℝ :=
  - lam * R +
    ∑ i, (Finset.univ.image fun m ↦ d i m + lam * r i m).min' (Finset.univ_nonempty.image _)

theorem separableDualObj_def {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R lam : ℝ) :
    separableDualObj d r R lam =
      - lam * R +
        ∑ i, (Finset.univ.image fun m ↦ d i m + lam * r i m).min' (Finset.univ_nonempty.image _) :=
  (rfl)

/-- Real-valued optimal value of the dual of a separable simplex-constrained linear program. -/
noncomputable def separableDualVal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ separableDualObj d r R lam = v}

theorem separableDualVal_def {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) :
    separableDualVal d r R =
      sSup {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ separableDualObj d r R lam = v} :=
  (rfl)

/-- Extended real-valued optimal value of the dual of a separable simplex-constrained linear
program. -/
noncomputable def separableDualValEReal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) : EReal :=
  ⨆ lam : {lam : ℝ // 0 ≤ lam}, (separableDualObj d r R lam.1 : EReal)

theorem separableDualValEReal_def {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) :
    separableDualValEReal d r R =
      ⨆ lam : {lam : ℝ // 0 ≤ lam}, (separableDualObj d r R lam.1 : EReal) :=
  (rfl)

/-- Minimum rate achievable by any block-simplex vector for rate coefficients `r`. -/
noncomputable def separableMinRate {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (r : ∀ i, M i → ℝ) : ℝ :=
  ∑ i, (Finset.univ.image fun m ↦ r i m).min' (Finset.univ_nonempty.image _)

theorem separableMinRate_def {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (r : ∀ i, M i → ℝ) :
    separableMinRate r =
      ∑ i, (Finset.univ.image fun m ↦ r i m).min' (Finset.univ_nonempty.image _) :=
  (rfl)

/-- Every feasible point of a separable simplex-constrained LP has rate at least
`separableMinRate r`. -/
theorem separableMinRate_le_of_feasible {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] {r : ∀ i, M i → ℝ} {R : ℝ}
    {z : ∀ i, M i → ℝ} (hz : IsSeparableLPFeasible r R z) :
    separableMinRate r ≤ R := by
  rw [isSeparableLPFeasible_iff] at hz
  rw [separableMinRate_def]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hz.2.2
  let rMin : ℝ := (Finset.univ.image fun m ↦ r i m).min' (Finset.univ_nonempty.image _)
  calc
    rMin = (∑ m, z i m) * rMin := by rw [hz.2.1 i, one_mul]
    _ = ∑ m, rMin * z i m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ m, r i m * z i m := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (hz.1 i m)
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))

/-- Whenever `separableMinRate r ≤ R`, the separable simplex-constrained LP is feasible. -/
theorem exists_separableLPFeasible_of_ge {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] {r : ∀ i, M i → ℝ} {R : ℝ}
    (hR : separableMinRate r ≤ R) :
    ∃ z, IsSeparableLPFeasible r R z := by
  classical
  have hpick : ∀ i : ι, ∃ m : M i,
      r i m = (Finset.univ.image fun m' ↦ r i m').min' (Finset.univ_nonempty.image _) := by
    intro i
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image fun m' ↦ r i m') (Finset.univ_nonempty.image _))
    exact ⟨m, hm⟩
  let mStar : ∀ i, M i := fun i ↦ (hpick i).choose
  let z : ∀ i, M i → ℝ := fun i m ↦ if m = mStar i then 1 else 0
  refine ⟨z, (isSeparableLPFeasible_iff r R z).mpr ⟨fun i m ↦ ?_, fun i ↦ ?_, ?_⟩⟩
  · dsimp only [z]
    split_ifs <;> norm_num
  · dsimp only [z]
    simp
  · have hsum : ∑ i, ∑ m, r i m * z i m = separableMinRate r := by
      rw [separableMinRate_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [z]
      rw [Finset.sum_eq_single (mStar i)]
      · simp only [↓reduceIte, mul_one]
        exact (hpick i).choose_spec
      · intro m _ hm
        simp [hm]
      · simp
    exact hsum.trans_le hR

/-- Weak duality for a separable simplex-constrained LP: for every primal feasible `z` and
nonnegative multiplier `lam`, `separableDualObj d r R lam ≤ separableLPObj d z`. -/
theorem separable_weak_duality {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] {d r : ∀ i, M i → ℝ} {R lam : ℝ}
    {z : ∀ i, M i → ℝ} (hz : IsSeparableLPFeasible r R z) (hlam : 0 ≤ lam) :
    separableDualObj d r R lam ≤ separableLPObj d z := by
  rw [isSeparableLPFeasible_iff] at hz
  rw [separableDualObj_def, separableLPObj_def]
  have hblock : ∀ i : ι,
      (Finset.univ.image fun m ↦ d i m + lam * r i m).min' (Finset.univ_nonempty.image _) ≤
        (∑ m, d i m * z i m) + lam * (∑ m, r i m * z i m) := by
    intro i
    let gMin : ℝ :=
      (Finset.univ.image fun m ↦ d i m + lam * r i m).min' (Finset.univ_nonempty.image _)
    calc
      gMin = (∑ m, z i m) * gMin := by rw [hz.2.1 i, one_mul]
      _ = ∑ m, gMin * z i m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ m, (d i m + lam * r i m) * z i m := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (hz.1 i m)
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
      _ = (∑ m, d i m * z i m) + lam * (∑ m, r i m * z i m) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hsum :
      ∑ i : ι, (Finset.univ.image fun m ↦ d i m + lam * r i m).min'
          (Finset.univ_nonempty.image _) ≤
        ∑ i : ι, ((∑ m, d i m * z i m) + lam * (∑ m, r i m * z i m)) :=
    Finset.sum_le_sum fun i _ ↦ hblock i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hrate : lam * (∑ i, ∑ m, r i m * z i m) ≤ lam * R :=
    mul_le_mul_of_nonneg_left hz.2.2 hlam
  linarith

/-- Any uniform upper bound over nonnegative multipliers bounds `separableDualVal d r R`. -/
theorem separableDualVal_le_of_forall_le {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] {d r : ∀ i, M i → ℝ} {R B : ℝ}
    (hB : ∀ lam : ℝ, 0 ≤ lam → separableDualObj d r R lam ≤ B) :
    separableDualVal d r R ≤ B := by
  rw [separableDualVal_def]
  refine csSup_le ⟨separableDualObj d r R 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hB lam hlam

/-- Whenever `separableMinRate r ≤ R`, every nonnegative multiplier `lam` gives a lower bound
`separableDualObj d r R lam ≤ separableDualVal d r R`. -/
theorem separableDualObj_le_separableDualVal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] {d r : ∀ i, M i → ℝ} {R lam : ℝ}
    (hR : separableMinRate r ≤ R) (hlam : 0 ≤ lam) :
    separableDualObj d r R lam ≤ separableDualVal d r R := by
  rw [separableDualVal_def]
  obtain ⟨z, hz⟩ := exists_separableLPFeasible_of_ge hR
  refine le_csSup ⟨separableLPObj d z, ?_⟩ ⟨lam, hlam, rfl⟩
  rintro _ ⟨lam', hlam', rfl⟩
  exact separable_weak_duality hz hlam'

/-- Strong duality with primal and dual attainment for a separable simplex-constrained LP with
nonnegative cost coefficients whenever `separableMinRate r ≤ R`. -/
theorem exists_separableLP_and_dual_optimal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) {R : ℝ}
    (hd : ∀ i m, 0 ≤ d i m) (hR : separableMinRate r ≤ R) :
    ∃ (z : ∀ i, M i → ℝ) (lam : ℝ),
      IsSeparableLPFeasible r R z ∧ 0 ≤ lam ∧
        separableLPObj d z = separableDualObj d r R lam := by
  classical
  let A : Matrix (ι ⊕ Unit) ((Σ i, M i) ⊕ Unit) ℝ := Matrix.of fun row col ↦
    match row, col with
    | .inl i, .inl ⟨i', _⟩ => if i = i' then 1 else 0
    | .inl _, .inr () => 0
    | .inr (), .inl ⟨i', m⟩ => r i' m
    | .inr (), .inr () => 1
  let b : ι ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ R)
  let c : (Σ i, M i) ⊕ Unit → ℝ := Sum.elim (fun p ↦ d p.1 p.2) (fun _ ↦ 0)
  have hmulVec_inl : ∀ (x : (Σ i, M i) ⊕ Unit → ℝ) (i : ι),
      (A *ᵥ x) (.inl i) = ∑ m : M i, x (.inl ⟨i, m⟩) := by
    intro x i
    simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.of_apply, zero_mul, add_zero, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [hi'.symm]
    · simp
  have hmulVec_inr : ∀ (x : (Σ i, M i) ⊕ Unit → ℝ),
      (A *ᵥ x) (.inr ()) = (∑ i : ι, ∑ m : M i, r i m * x (.inl ⟨i, m⟩)) + x (.inr ()) := by
    intro x
    simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.of_apply, one_mul, Fintype.sum_sigma]
  have hdot_c : ∀ (x : (Σ i, M i) ⊕ Unit → ℝ),
      c ⬝ᵥ x = ∑ i : ι, ∑ m : M i, d i m * x (.inl ⟨i, m⟩) := by
    intro x
    simp [c, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  obtain ⟨z₀, hz₀⟩ := exists_separableLPFeasible_of_ge hR
  rw [isSeparableLPFeasible_iff] at hz₀
  let x₀ : (Σ i, M i) ⊕ Unit → ℝ :=
    Sum.elim (fun p ↦ z₀ p.1 p.2) (fun _ ↦ R - ∑ i, ∑ m, r i m * z₀ i m)
  have hx₀ : LinearProgramming.IsPrimalFeasible A b x₀ := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun row ↦ ?_, fun col ↦ ?_⟩
    · rcases row with i | ⟨⟩
      · rw [hmulVec_inl]
        simpa [x₀, b] using hz₀.2.1 i
      · rw [hmulVec_inr]
        simp only [x₀, b, Sum.elim_inl, Sum.elim_inr]
        ring
    · rcases col with ⟨i, m⟩ | ⟨⟩
      · exact hz₀.1 i m
      · exact sub_nonneg.mpr hz₀.2.2
  have hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A b x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hdot_c]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hd i m) (hx.nonneg (.inl ⟨i, m⟩))
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨x₀, hx₀⟩ hbdd
  let z : ∀ i, M i → ℝ := fun i m ↦ x (.inl ⟨i, m⟩)
  let lam : ℝ := - y (.inr ())
  have hz : IsSeparableLPFeasible r R z := by
    rw [isSeparableLPFeasible_iff]
    refine ⟨fun i m ↦ hx.isPrimalFeasible.nonneg (.inl ⟨i, m⟩), fun i ↦ ?_, ?_⟩
    · have hi := congrFun hx.isPrimalFeasible.mulVec_eq (.inl i)
      rw [hmulVec_inl] at hi
      simpa [b] using hi
    · have hr := congrFun hx.isPrimalFeasible.mulVec_eq (.inr ())
      rw [hmulVec_inr] at hr
      have hs : 0 ≤ x (.inr ()) := hx.isPrimalFeasible.nonneg (.inr ())
      have hb : b (.inr ()) = R := rfl
      linarith
  have hlam : 0 ≤ lam := by
    have hdual_inr := hy.isDualFeasible.le (.inr ())
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, one_mul,
      Sum.elim_inr] at hdual_inr
    exact neg_nonneg.mpr hdual_inr
  have hle_dual : separableLPObj d z ≤ separableDualObj d r R lam := by
    rw [separableLPObj_def, ← hdot_c x, hEq, separableDualObj_def]
    have hby : b ⬝ᵥ y = - lam * R + ∑ i : ι, y (.inl i) := by
      simp only [b, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr, one_mul, lam]
      ring
    rw [hby]
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦
      Finset.le_min' _ (Finset.univ_nonempty.image _) _ fun v hv ↦ ?_) _
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    have hdual_inl := hy.isDualFeasible.le (.inl ⟨i, m⟩)
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.of_apply, Sum.elim_inl] at hdual_inl
    rw [Finset.sum_eq_single i] at hdual_inl
    · simp only [↓reduceIte, one_mul] at hdual_inl
      dsimp only [lam]
      linarith
    · intro i' _ hi'
      simp [hi']
    · simp
  exact ⟨z, lam, hz, hlam, le_antisymm hle_dual (separable_weak_duality hz hlam)⟩

/-- Real-valued strong duality for a separable simplex-constrained LP with nonnegative cost
coefficients whenever `separableMinRate r ≤ R`. -/
theorem separableLPVal_eq_separableDualVal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) {R : ℝ}
    (hd : ∀ i m, 0 ≤ d i m) (hR : separableMinRate r ≤ R) :
    separableLPVal d r R = separableDualVal d r R := by
  obtain ⟨z, lam, hz, hlam, hEq⟩ := exists_separableLP_and_dual_optimal d r hd hR
  have hP : IsLeast {v : ℝ | ∃ z', IsSeparableLPFeasible r R z' ∧ separableLPObj d z' = v}
      (separableLPObj d z) := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    exact hEq.trans_le (separable_weak_duality hz' hlam)
  have hD : IsGreatest {v : ℝ | ∃ lam' : ℝ, 0 ≤ lam' ∧ separableDualObj d r R lam' = v}
      (separableDualObj d r R lam) := by
    refine ⟨⟨lam, hlam, rfl⟩, ?_⟩
    rintro _ ⟨lam', hlam', rfl⟩
    exact (separable_weak_duality hz hlam').trans_eq hEq
  rw [separableLPVal_def, separableDualVal_def, hP.csInf_eq, hD.csSup_eq, hEq]

end SeparableLP

/-! ### Lagrangian and Sion minimax derivation -/

section LagrangianMinimax

/-- Product of standard simplices over all index blocks `i : ι`. -/
def SimplexProd {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)] : Set (∀ i, M i → ℝ) :=
  {z : ∀ i, M i → ℝ | (∀ i m, 0 ≤ z i m) ∧ (∀ i, ∑ m, z i m = 1)}

theorem simplexProd_def {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)] :
    SimplexProd M = {z : ∀ i, M i → ℝ | (∀ i m, 0 ≤ z i m) ∧ (∀ i, ∑ m, z i m = 1)} :=
  (rfl)

@[simp, grind =]
theorem mem_simplexProd_iff {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)]
    (z : ∀ i, M i → ℝ) :
    z ∈ SimplexProd M ↔ (∀ i m, 0 ≤ z i m) ∧ (∀ i, ∑ m, z i m = 1) :=
  Iff.rfl

private def singleSimplex (N : Type*) [Fintype N] : Set (N → ℝ) :=
  {w : N → ℝ | (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1}

private lemma isCompact_singleSimplex (N : Type*) [Fintype N] : IsCompact (singleSimplex N) := by
  have hsub : singleSimplex N ⊆ Set.pi Set.univ (fun _ : N ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw m _
    refine ⟨hw.1 m, ?_⟩
    calc
      w m ≤ ∑ m', w m' := Finset.single_le_sum (fun m' _ ↦ hw.1 m') (Finset.mem_univ m)
      _ = 1 := hw.2
  have hclosed_nonneg : IsClosed {w : N → ℝ | ∀ m, 0 ≤ w m} := by
    have heq : {w : N → ℝ | ∀ m, 0 ≤ w m} = ⋂ m : N, (fun w : N → ℝ ↦ w m) ⁻¹' Set.Ici 0 := by
      ext w
      simp
    rw [heq]
    exact isClosed_iInter fun m ↦ isClosed_Ici.preimage (continuous_apply m)
  have hclosed_sum : IsClosed {w : N → ℝ | ∑ m, w m = 1} :=
    isClosed_singleton.preimage (by fun_prop : Continuous fun w : N → ℝ ↦ ∑ m, w m)
  have hclosed : IsClosed (singleSimplex N) := hclosed_nonneg.inter hclosed_sum
  exact (isCompact_univ_pi fun _ : N ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma convex_singleSimplex (N : Type*) [Fintype N] : Convex ℝ (singleSimplex N) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun m ↦ add_nonneg (mul_nonneg ha (hw₁.1 m)) (mul_nonneg hb (hw₂.1 m)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one]
  exact hab

private lemma nonempty_singleSimplex (N : Type*) [Fintype N] [Nonempty N] :
    (singleSimplex N).Nonempty := by
  classical
  let m₀ : N := Classical.arbitrary N
  refine ⟨fun m ↦ if m = m₀ then 1 else 0, fun m ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp

private lemma simplexProd_eq_pi {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)] :
    SimplexProd M = Set.pi Set.univ (fun i ↦ singleSimplex (M i)) := by
  ext z
  simp only [mem_simplexProd_iff, Set.mem_univ_pi, singleSimplex, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- The product of standard simplices `SimplexProd M` is compact in the product topology. -/
theorem isCompact_simplexProd {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)] :
    IsCompact (SimplexProd M) := by
  rw [simplexProd_eq_pi]
  exact isCompact_univ_pi fun i ↦ isCompact_singleSimplex (M i)

/-- The product of standard simplices `SimplexProd M` is convex over `ℝ`. -/
theorem convex_simplexProd {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)] :
    Convex ℝ (SimplexProd M) := by
  rw [simplexProd_eq_pi]
  exact convex_pi fun i _ ↦ convex_singleSimplex (M i)

/-- Whenever each block `M i` is nonempty, `SimplexProd M` is nonempty. -/
theorem nonempty_simplexProd {ι : Type*} (M : ι → Type*) [∀ i, Fintype (M i)]
    [∀ i, Nonempty (M i)] :
    (SimplexProd M).Nonempty := by
  rw [simplexProd_eq_pi]
  exact ⟨fun i ↦ (nonempty_singleSimplex (M i)).choose,
    fun i _ ↦ (nonempty_singleSimplex (M i)).choose_spec⟩

private lemma ereal_neg_iSup {α : Sort*} (f : α → EReal) : -(⨆ a, f a) = ⨅ a, -f a := by
  refine le_antisymm (le_iInf fun a ↦ EReal.neg_le_neg_iff.mpr (le_iSup f a)) ?_
  rw [← neg_neg (⨅ a, -f a), EReal.neg_le_neg_iff]
  refine iSup_le fun a ↦ ?_
  rw [← neg_neg (f a), EReal.neg_le_neg_iff]
  exact iInf_le (fun a' ↦ -f a') a

private lemma ereal_neg_iInf {α : Sort*} (f : α → EReal) : -(⨅ a, f a) = ⨆ a, -f a := by
  have h := congrArg Neg.neg (ereal_neg_iSup (fun a ↦ -f a))
  simpa using h.symm

/-- Sion minimax equality for the Lagrangian of a separable simplex-constrained LP. -/
theorem separableLagrangian_minimax {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) :
    (⨆ lam ∈ Set.Ici (0 : ℝ), ⨅ z ∈ SimplexProd M,
      ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal)) =
      ⨅ z ∈ SimplexProd M, ⨆ lam ∈ Set.Ici (0 : ℝ),
        ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal) := by
  let L : (∀ i, M i → ℝ) → ℝ → ℝ := fun z lam ↦
    separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R)
  let K : ℝ → (∀ i, M i → ℝ) → ℝ := fun lam z ↦ -L z lam
  have hcont_lam : ∀ z ∈ SimplexProd M, ContinuousOn (fun lam ↦ K lam z) (Set.Ici (0 : ℝ)) := by
    intro z _
    refine Continuous.continuousOn ?_
    dsimp only [K, L]
    fun_prop
  have hconv_lam : ∀ z ∈ SimplexProd M, ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun lam ↦ K lam z) := by
    intro z _
    let slope : ℝ := -(∑ i, ∑ m, r i m * z i m - R)
    let offset : ℝ := -separableLPObj d z
    have heq : (fun lam ↦ K lam z) = fun lam ↦ slope * lam + offset := by
      ext lam
      dsimp only [K, L, slope, offset]
      ring
    rw [heq]
    exact ((LinearMap.mul ℝ ℝ slope).convexOn (convex_Ici 0)).add
      (convexOn_const offset (convex_Ici 0))
  have hcont_z : ∀ lam ∈ Set.Ici (0 : ℝ), ContinuousOn (fun z ↦ K lam z) (SimplexProd M) := by
    intro lam _
    refine Continuous.continuousOn ?_
    dsimp only [K, L, separableLPObj]
    fun_prop
  have hconc_z : ∀ lam ∈ Set.Ici (0 : ℝ), ConcaveOn ℝ (SimplexProd M) (fun z ↦ K lam z) := by
    intro lam _
    let φ : (∀ i, M i → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ -(∑ i, ∑ m, (d i m + lam * r i m) * z i m)
        map_add' := fun z₁ z₂ ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
        map_smul' := fun a z ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum,
            RingHom.id_apply, mul_neg] }
    have heq : (fun z ↦ K lam z) = fun z ↦ φ z + lam * R := by
      ext z
      dsimp only [K, L, φ]
      change -(separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R)) =
        -(∑ i, ∑ m, (d i m + lam * r i m) * z i m) + lam * R
      rw [separableLPObj_def]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    rw [heq]
    exact (φ.concaveOn (convex_simplexProd M)).add
      (concaveOn_const (lam * R) (convex_simplexProd M))
  have hSion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (nonempty_simplexProd M) (convex_simplexProd M) (isCompact_simplexProd M)
    hcont_lam hconv_lam hcont_z hconc_z
  have hneg := congrArg Neg.neg hSion
  have hlhs :
      -(⨆ z ∈ SimplexProd M, ⨅ lam ∈ Set.Ici (0 : ℝ), (K lam z : EReal)) =
        ⨅ z ∈ SimplexProd M, ⨆ lam ∈ Set.Ici (0 : ℝ), (L z lam : EReal) := by
    simp only [ereal_neg_iSup, ereal_neg_iInf, K, EReal.coe_neg, neg_neg]
  have hrhs :
      -(⨅ lam ∈ Set.Ici (0 : ℝ), ⨆ z ∈ SimplexProd M, (K lam z : EReal)) =
        ⨆ lam ∈ Set.Ici (0 : ℝ), ⨅ z ∈ SimplexProd M, (L z lam : EReal) := by
    simp only [ereal_neg_iInf, ereal_neg_iSup, K, EReal.coe_neg, neg_neg]
  exact hrhs.symm.trans (hneg.symm.trans hlhs)

/-- For every real multiplier `lam`, the infimum of the Lagrangian over `SimplexProd M`
equals `separableDualObj d r R lam`. -/
theorem iInf_simplexProd_separableLagrangian_eq {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
    (d r : ∀ i, M i → ℝ) (R lam : ℝ) :
    (⨅ z ∈ SimplexProd M,
      ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal)) =
      (separableDualObj d r R lam : EReal) := by
  classical
  let L : (∀ i, M i → ℝ) → ℝ := fun z ↦
    separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R)
  have hle : ∀ z ∈ SimplexProd M, separableDualObj d r R lam ≤ L z := by
    intro z hz
    rw [mem_simplexProd_iff] at hz
    rw [separableDualObj_def]
    dsimp only [L]
    rw [separableLPObj_def]
    have hblock : ∀ i : ι,
        (Finset.univ.image fun m ↦ d i m + lam * r i m).min' (Finset.univ_nonempty.image _) ≤
          (∑ m, d i m * z i m) + lam * (∑ m, r i m * z i m) := by
      intro i
      let gMin : ℝ :=
        (Finset.univ.image fun m ↦ d i m + lam * r i m).min' (Finset.univ_nonempty.image _)
      calc
        gMin = (∑ m, z i m) * gMin := by rw [hz.2 i, one_mul]
        _ = ∑ m, gMin * z i m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ m, (d i m + lam * r i m) * z i m := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (hz.1 i m)
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
        _ = (∑ m, d i m * z i m) + lam * (∑ m, r i m * z i m) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hsum :
        ∑ i : ι, (Finset.univ.image fun m ↦ d i m + lam * r i m).min'
            (Finset.univ_nonempty.image _) ≤
          ∑ i : ι, ((∑ m, d i m * z i m) + lam * (∑ m, r i m * z i m)) :=
      Finset.sum_le_sum fun i _ ↦ hblock i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hpick : ∀ i : ι, ∃ m : M i,
      d i m + lam * r i m =
        (Finset.univ.image fun m' ↦ d i m' + lam * r i m').min'
          (Finset.univ_nonempty.image _) := by
    intro i
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image fun m' ↦ d i m' + lam * r i m')
        (Finset.univ_nonempty.image _))
    exact ⟨m, hm⟩
  let mStar : ∀ i, M i := fun i ↦ (hpick i).choose
  let zStar : ∀ i, M i → ℝ := fun i m ↦ if m = mStar i then 1 else 0
  have hzStar : zStar ∈ SimplexProd M := by
    rw [mem_simplexProd_iff]
    refine ⟨fun i m ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [zStar]
      split_ifs <;> norm_num
    · dsimp only [zStar]
      simp
  have hat : L zStar = separableDualObj d r R lam := by
    dsimp only [L]
    rw [separableLPObj_def, separableDualObj_def]
    have hd_sum : ∑ i, ∑ m, d i m * zStar i m = ∑ i, d i (mStar i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [zStar]
      rw [Finset.sum_eq_single (mStar i)]
      · simp
      · intro m _ hm
        simp [hm]
      · simp
    have hr_sum : ∑ i, ∑ m, r i m * zStar i m = ∑ i, r i (mStar i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [zStar]
      rw [Finset.sum_eq_single (mStar i)]
      · simp
      · intro m _ hm
        simp [hm]
      · simp
    rw [hd_sum, hr_sum]
    have hmin_sum :
        ∑ i, (Finset.univ.image fun m' ↦ d i m' + lam * r i m').min'
            (Finset.univ_nonempty.image _) =
          ∑ i, (d i (mStar i) + lam * r i (mStar i)) :=
      Finset.sum_congr rfl fun i _ ↦ (hpick i).choose_spec.symm
    rw [hmin_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le zStar hzStar ?_
    exact EReal.coe_le_coe_iff.mpr hat.le
  · refine le_iInf₂ fun z hz ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (hle z hz)

/-- Maximizing the Lagrangian over nonnegative multipliers enforces the rate budget constraint:
it returns `(separableLPObj d z : EReal)` when `∑ i, ∑ m, r i m * z i m ≤ R` and `⊤` otherwise. -/
theorem iSup_nonneg_separableLagrangian_eq {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) :
    (⨆ lam ∈ Set.Ici (0 : ℝ),
      ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal)) =
      if ∑ i, ∑ m, r i m * z i m ≤ R then (separableLPObj d z : EReal) else ⊤ := by
  by_cases hrate : ∑ i, ∑ m, r i m * z i m ≤ R
  · simp only [hrate, ↓reduceIte]
    refine le_antisymm (iSup₂_le fun lam hlam ↦ ?_) ?_
    · have hlam0 : (0 : ℝ) ≤ lam := hlam
      exact EReal.coe_le_coe_iff.mpr (by nlinarith)
    · refine le_iSup₂_of_le (0 : ℝ) (le_rfl : (0 : ℝ) ≤ 0) ?_
      simp
  · simp only [hrate, ↓reduceIte]
    push Not at hrate
    have hpos : 0 < ∑ i, ∑ m, r i m * z i m - R := sub_pos.mpr hrate
    rw [eq_top_iff, top_le_iff, iSup_eq_top]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      refine ⟨0, lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun _ : (0 : ℝ) ∈ Set.Ici 0 ↦
        ((separableLPObj d z + 0 * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal))
        (le_rfl : (0 : ℝ) ≤ 0))⟩
    | coe c =>
      let δ : ℝ := ∑ i, ∑ m, r i m * z i m - R
      let lamVal : ℝ := max 0 ((c + 1 - separableLPObj d z) / δ)
      have hlam0 : lamVal ∈ Set.Ici (0 : ℝ) := le_max_left _ _
      have hlam_ge : (c + 1 - separableLPObj d z) / δ ≤ lamVal := le_max_right _ _
      have hmul : c + 1 - separableLPObj d z ≤ lamVal * δ := by
        rwa [div_le_iff₀ hpos] at hlam_ge
      have hlt : (c : EReal) <
          ((separableLPObj d z + lamVal * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by dsimp only [δ] at hmul; linarith)
      exact ⟨lamVal, lt_of_lt_of_le hlt (le_iSup (fun _ : lamVal ∈ Set.Ici (0 : ℝ) ↦
        ((separableLPObj d z + lamVal * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal)) hlam0)⟩
    | top => exact absurd hb (lt_irrefl _)

/-- The minimax primal Lagrangian value over `SimplexProd M` and `lam ≥ 0` equals
`separableLPValEReal d r R`. -/
theorem iInf_simplexProd_iSup_nonneg_separableLagrangian_eq {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, Fintype (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) :
    (⨅ z ∈ SimplexProd M, ⨆ lam ∈ Set.Ici (0 : ℝ),
      ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal)) =
      separableLPValEReal d r R := by
  simp_rw [iSup_nonneg_separableLagrangian_eq]
  rw [separableLPValEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    refine iInf₂_le_of_le z.1 ⟨z.2.1, z.2.2.1⟩ ?_
    simp only [z.2.2.2, ↓reduceIte, le_rfl]
  · refine le_iInf₂ fun z hz ↦ ?_
    split_ifs with hrate
    · exact iInf_le_of_le ⟨z, hz.1, hz.2, hrate⟩ le_rfl
    · exact le_top

/-- The maximin dual Lagrangian value over `lam ≥ 0` and `SimplexProd M` equals
`separableDualValEReal d r R`. -/
theorem iSup_nonneg_iInf_simplexProd_separableLagrangian_eq {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) :
    (⨆ lam ∈ Set.Ici (0 : ℝ), ⨅ z ∈ SimplexProd M,
      ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal)) =
      separableDualValEReal d r R := by
  simp_rw [iInf_simplexProd_separableLagrangian_eq]
  rw [separableDualValEReal_def]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun lam hlam ↦ le_iSup_of_le ⟨lam, hlam⟩ le_rfl
  · exact iSup_le fun lam ↦ le_iSup₂_of_le lam.1 lam.2 le_rfl

/-- Extended real-valued strong duality for a separable simplex-constrained LP for all `R : ℝ`
(including infeasible `R < separableMinRate r`, where both sides equal `⊤`), derived directly from
Sion's minimax theorem on `SimplexProd M`. -/
theorem separableLPValEReal_eq_separableDualValEReal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) :
    separableLPValEReal d r R = separableDualValEReal d r R := by
  rw [← iInf_simplexProd_iSup_nonneg_separableLagrangian_eq d r R,
    ← iSup_nonneg_iInf_simplexProd_separableLagrangian_eq d r R,
    separableLagrangian_minimax d r R]

/-- Full Lagrangian introducing equality multipliers `μ : ι → ℝ` for the block-simplex sum
constraints together with the nonnegative multiplier `lam` for the rate budget constraint. -/
def fullSeparableLagrangian {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) (μ : ι → ℝ) (lam : ℝ) : ℝ :=
  (∑ i, ∑ m, (d i m + lam * r i m + μ i) * z i m) - lam * R - ∑ i, μ i

theorem fullSeparableLagrangian_def {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Fintype (M i)]
    (d r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) (μ : ι → ℝ) (lam : ℝ) :
    fullSeparableLagrangian d r R z μ lam =
      (∑ i, ∑ m, (d i m + lam * r i m + μ i) * z i m) - lam * R - ∑ i, μ i :=
  (rfl)

private lemma fullSeparableLagrangian_eq_primal {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) (z : ∀ i, M i → ℝ) (μ : ι → ℝ)
    (lam : ℝ) :
    fullSeparableLagrangian d r R z μ lam =
      separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) +
        ∑ i, μ i * (∑ m, z i m - 1) := by
  rw [fullSeparableLagrangian_def, separableLPObj_def]
  have hsum : ∑ i, ∑ m, (d i m + lam * r i m + μ i) * z i m =
      (∑ i, ∑ m, d i m * z i m) + lam * (∑ i, ∑ m, r i m * z i m) +
        ∑ i, μ i * ∑ m, z i m := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hμ : ∑ i, μ i * (∑ m, z i m - 1) = (∑ i, μ i * ∑ m, z i m) - ∑ i, μ i := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hsum, hμ]
  ring

/-- For any nonnegative vector `z`, maximizing `fullSeparableLagrangian` over `μ ∈ ℝ^ι` and
`lam ≥ 0` enforces both the simplex sum constraints and the rate budget constraint, returning
`(separableLPObj d z : EReal)` when feasible and `⊤` otherwise. -/
theorem iSup_fullSeparableLagrangian_eq {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) {z : ∀ i, M i → ℝ}
    (hz0 : ∀ i m, 0 ≤ z i m) :
    (⨆ (μ : ι → ℝ) (lam ∈ Set.Ici (0 : ℝ)),
      (fullSeparableLagrangian d r R z μ lam : EReal)) =
      if IsSeparableLPFeasible r R z then (separableLPObj d z : EReal) else ⊤ := by
  by_cases hz : IsSeparableLPFeasible r R z
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
    rw [isSeparableLPFeasible_iff] at hz
    refine le_antisymm (iSup_le fun μ ↦ iSup₂_le fun lam hlam ↦ ?_) ?_
    · rw [fullSeparableLagrangian_eq_primal]
      have hμ0 : ∑ i, μ i * (∑ m, z i m - 1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hz.2.1 i, sub_self, mul_zero]
      have hlam0 : (0 : ℝ) ≤ lam := hlam
      exact EReal.coe_le_coe_iff.mpr (by rw [hμ0]; nlinarith [hz.2.2])
    · refine le_iSup_of_le 0 (le_iSup₂_of_le (0 : ℝ) (le_rfl : (0 : ℝ) ≤ 0) ?_)
      simp [fullSeparableLagrangian_eq_primal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    by_cases hsum1 : ∀ i, ∑ m, z i m = 1
    · have hrate : ¬ (∑ i, ∑ m, r i m * z i m ≤ R) := fun hr ↦
        hz ((isSeparableLPFeasible_iff r R z).mpr ⟨hz0, hsum1, hr⟩)
      rw [eq_top_iff]
      calc
        (⊤ : EReal) = ⨆ lam ∈ Set.Ici (0 : ℝ),
            ((separableLPObj d z + lam * (∑ i, ∑ m, r i m * z i m - R) : ℝ) : EReal) := by
              rw [iSup_nonneg_separableLagrangian_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hrate)]
        _ ≤ ⨆ (μ : ι → ℝ) (lam ∈ Set.Ici (0 : ℝ)),
            (fullSeparableLagrangian d r R z μ lam : EReal) := by
              refine le_iSup_of_le 0 (iSup₂_mono fun lam _ ↦ ?_)
              simp [fullSeparableLagrangian_eq_primal]
    · push Not at hsum1
      obtain ⟨i₀, hi₀⟩ := hsum1
      have hδ : ∑ m, z i₀ m - 1 ≠ 0 := sub_ne_zero.mpr hi₀
      rw [eq_top_iff, top_le_iff, iSup_eq_top]
      intro b hb
      induction b using EReal.rec with
      | bot =>
        exact ⟨0, lt_of_lt_of_le (EReal.bot_lt_coe (fullSeparableLagrangian d r R z 0 0))
          (le_iSup₂_of_le (0 : ℝ) (le_rfl : (0 : ℝ) ≤ 0) le_rfl)⟩
      | coe c =>
        classical
        let t : ℝ := (c + 1 - separableLPObj d z) / (∑ m, z i₀ m - 1)
        let μ₀ : ι → ℝ := fun i ↦ if i = i₀ then t else 0
        refine ⟨μ₀, ?_⟩
        have hval : fullSeparableLagrangian d r R z μ₀ 0 = c + 1 := by
          rw [fullSeparableLagrangian_eq_primal]
          have hμsum : ∑ i, μ₀ i * (∑ m, z i m - 1) = t * (∑ m, z i₀ m - 1) :=
            (Fintype.sum_eq_single i₀ fun i hi ↦ by simp [μ₀, hi]).trans (by simp [μ₀])
          rw [hμsum, zero_mul, add_zero, div_mul_cancel₀ _ hδ]
          ring
        have hlt : (c : EReal) < (fullSeparableLagrangian d r R z μ₀ 0 : EReal) := by
          rw [hval]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        exact lt_of_lt_of_le hlt (le_iSup₂_of_le (0 : ℝ) (le_rfl : (0 : ℝ) ≤ 0) le_rfl)
      | top => exact absurd hb (lt_irrefl _)

/-- Minimizing `fullSeparableLagrangian` over the nonnegative orthant `{z | ∀ i m, 0 ≤ z i m}`
returns `(- lam * R - ∑ i, μ i : EReal)` when `∀ i m, 0 ≤ d i m + lam * r i m + μ i` and `⊥`
otherwise. -/
theorem iInf_nonneg_fullSeparableLagrangian_eq {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) (μ : ι → ℝ) (lam : ℝ) :
    (⨅ z ∈ {z : ∀ i, M i → ℝ | ∀ i m, 0 ≤ z i m},
      (fullSeparableLagrangian d r R z μ lam : EReal)) =
      if ∀ i m, 0 ≤ d i m + lam * r i m + μ i then
        ((- lam * R - ∑ i, μ i : ℝ) : EReal)
      else ⊥ := by
  by_cases hnn : ∀ i m, 0 ≤ d i m + lam * r i m + μ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnn)]
    refine le_antisymm ?_ (le_iInf₂ fun z hz ↦ EReal.coe_le_coe_iff.mpr ?_)
    · refine iInf₂_le_of_le 0 (fun _ _ ↦ le_rfl) ?_
      simp [fullSeparableLagrangian_def]
    · rw [fullSeparableLagrangian_def]
      have hpos : 0 ≤ ∑ i, ∑ m, (d i m + lam * r i m + μ i) * z i m :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn i m) (hz i m)
      linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnn)]
    push Not at hnn
    obtain ⟨i₀, m₀, hneg⟩ := hnn
    have hγ : 0 < -(d i₀ m₀ + lam * r i₀ m₀ + μ i₀) := neg_pos.mpr hneg
    rw [eq_bot_iff, le_bot_iff, iInf_eq_bot]
    intro b hb
    induction b using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | coe c =>
      classical
      let γ : ℝ := -(d i₀ m₀ + lam * r i₀ m₀ + μ i₀)
      let t : ℝ := max 0 ((- lam * R - ∑ i, μ i - c + 1) / γ)
      have ht0 : 0 ≤ t := le_max_left _ _
      let z₀ : ∀ i, M i → ℝ := fun i m ↦
        if hi : i = i₀ then (if m = hi ▸ m₀ then t else 0) else 0
      have hz₀ : z₀ ∈ {z : ∀ i, M i → ℝ | ∀ i m, 0 ≤ z i m} := by
        intro i m
        dsimp only [z₀]
        split_ifs <;> linarith
      have hsum : ∑ i, ∑ m, (d i m + lam * r i m + μ i) * z₀ i m =
          (d i₀ m₀ + lam * r i₀ m₀ + μ i₀) * t := by
        refine (Fintype.sum_eq_single i₀ fun i hi ↦
          Finset.sum_eq_zero fun m _ ↦ by simp [z₀, hi]).trans ?_
        have hi₀_z : ∀ m : M i₀, z₀ i₀ m = if m = m₀ then t else 0 := fun m ↦ by simp [z₀]
        simp_rw [hi₀_z]
        exact (Fintype.sum_eq_single m₀ fun m hm ↦ by simp [hm]).trans (by simp)
      have hdiv : (- lam * R - ∑ i, μ i - c + 1) / γ ≤ t := le_max_right _ _
      have hmul : - lam * R - ∑ i, μ i - c + 1 ≤ t * γ := (div_le_iff₀ hγ).mp hdiv
      have hlt : (fullSeparableLagrangian d r R z₀ μ lam : EReal) < (c : EReal) := by
        rw [fullSeparableLagrangian_def, hsum]
        exact EReal.coe_lt_coe_iff.mpr (by dsimp only [γ] at hmul; linarith)
      exact ⟨z₀, lt_of_le_of_lt (iInf_le _ hz₀) hlt⟩
    | top =>
      refine ⟨0, ?_⟩
      exact lt_of_le_of_lt
        (iInf_le (fun _ : (0 : ∀ i, M i → ℝ) ∈ {z | ∀ i m, 0 ≤ z i m} ↦
          (fullSeparableLagrangian d r R 0 μ lam : EReal)) (fun _ _ ↦ le_rfl))
        (EReal.coe_lt_top _)

/-- Optimizing the dual of `fullSeparableLagrangian` over `(μ, lam)` with `lam ≥ 0` eliminates `μ`
via `μ i = - min_m (d i m + lam * r i m)` and equals `separableDualValEReal d r R`. -/
theorem iSup_iInf_fullSeparableLagrangian_eq {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) :
    (⨆ (μ : ι → ℝ) (lam ∈ Set.Ici (0 : ℝ)),
      ⨅ z ∈ {z : ∀ i, M i → ℝ | ∀ i m, 0 ≤ z i m},
        (fullSeparableLagrangian d r R z μ lam : EReal)) =
      separableDualValEReal d r R := by
  simp_rw [iInf_nonneg_fullSeparableLagrangian_eq]
  rw [separableDualValEReal_def]
  refine le_antisymm (iSup_le fun μ ↦ iSup₂_le fun lam hlam ↦ ?_) (iSup_le fun lam ↦ ?_)
  · split_ifs with hnn
    · refine le_iSup_of_le ⟨lam, hlam⟩ (EReal.coe_le_coe_iff.mpr ?_)
      rw [separableDualObj_def]
      have hμ_le : ∀ i : ι,
          - μ i ≤ (Finset.univ.image fun m ↦ d i m + lam * r i m).min'
            (Finset.univ_nonempty.image _) :=
        fun i ↦ Finset.le_min' _ _ _ fun v hv ↦ by
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
          linarith [hnn i m]
      have hsum : - ∑ i, μ i ≤
          ∑ i, (Finset.univ.image fun m ↦ d i m + lam * r i m).min'
            (Finset.univ_nonempty.image _) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hμ_le i
      linarith
    · exact bot_le
  · let μStar : ι → ℝ := fun i ↦
      -(Finset.univ.image fun m ↦ d i m + lam.1 * r i m).min' (Finset.univ_nonempty.image _)
    have hnn : ∀ i m, 0 ≤ d i m + lam.1 * r i m + μStar i := fun i m ↦ by
      dsimp only [μStar]
      have hmin := Finset.min'_le (Finset.univ.image fun m' ↦ d i m' + lam.1 * r i m') _
        (Finset.mem_image_of_mem _ (Finset.mem_univ m))
      linarith
    refine le_iSup_of_le μStar (le_iSup₂_of_le lam.1 lam.2 ?_)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hnn)]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [separableDualObj_def]
    dsimp only [μStar]
    rw [Finset.sum_neg_distrib]
    linarith

/-- Minimax identity for the full `(μ, lam)`-Lagrangian over the nonnegative orthant. -/
theorem fullSeparableLagrangian_minimax {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)] (d r : ∀ i, M i → ℝ) (R : ℝ) :
    (⨅ z ∈ {z : ∀ i, M i → ℝ | ∀ i m, 0 ≤ z i m},
      ⨆ (μ : ι → ℝ) (lam ∈ Set.Ici (0 : ℝ)),
        (fullSeparableLagrangian d r R z μ lam : EReal)) =
      ⨆ (μ : ι → ℝ) (lam ∈ Set.Ici (0 : ℝ)),
        ⨅ z ∈ {z : ∀ i, M i → ℝ | ∀ i m, 0 ≤ z i m},
          (fullSeparableLagrangian d r R z μ lam : EReal) := by
  have hlhs :
      (⨅ z ∈ {z : ∀ i, M i → ℝ | ∀ i m, 0 ≤ z i m},
        ⨆ (μ : ι → ℝ) (lam ∈ Set.Ici (0 : ℝ)),
          (fullSeparableLagrangian d r R z μ lam : EReal)) =
        separableLPValEReal d r R := by
    rw [separableLPValEReal_def]
    refine le_antisymm (le_iInf fun z ↦ ?_) (le_iInf₂ fun z hz0 ↦ ?_)
    · refine iInf₂_le_of_le z.1 z.2.1 ?_
      rw [iSup_fullSeparableLagrangian_eq d r R z.2.1, ite_eq_left_of_eq_true _ _ (eq_true z.2)]
    · rw [iSup_fullSeparableLagrangian_eq d r R hz0]
      by_cases hfeas : IsSeparableLPFeasible r R z
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfeas)]
        exact iInf_le_of_le ⟨z, hfeas⟩ le_rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hfeas)]
        exact le_top
  rw [hlhs, iSup_iInf_fullSeparableLagrangian_eq, separableLPValEReal_eq_separableDualValEReal]

end LagrangianMinimax

/-! ### Query-agnostic prompt compression primal LP and dual LP -/

section QueryAgnosticLP

instance instNonemptyActivePrompts {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (x : X) : Nonempty (activePrompts len x) :=
  ⟨⟨x, self_mem_activePrompts len x⟩⟩

/-- Expected distortion vector `d_{x, m}` indexed by prompt `x` and active candidate `m`. -/
noncomputable def agnosticDistVec {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (x : X) (m : activePrompts len x) : ℝ :=
  ∑ q : Q, ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m.1 q)

theorem agnosticDistVec_def {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (x : X) (m : activePrompts len x) :
    agnosticDistVec len P_XQY llm d x m =
      ∑ q : Q, ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m.1 q) :=
  (rfl)

/-- Whenever `0 < marginalX P_XQY x`, `agnosticDistVec` factors as `P_X(x)` times the conditional
expectation of `d(Y, llm(m, Q))` under `condQYGivenX P_XQY x hx`. -/
theorem agnosticDistVec_eq_marginalX_mul_expected {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) {x : X} (hx : 0 < marginalX P_XQY x) (m : activePrompts len x) :
    agnosticDistVec len P_XQY llm d x m =
      (marginalX P_XQY x).toReal *
        ∑ qy : Q × Y, (condQYGivenX P_XQY x hx qy).toReal * d qy.2 (llm m.1 qy.1) := by
  rw [agnosticDistVec_def, Fintype.sum_prod_type, Finset.mul_sum]
  have hne : (marginalX P_XQY x).toReal ≠ 0 :=
    (ENNReal.toReal_pos hx.ne' (PMF.apply_ne_top _ _)).ne'
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_condQYGivenX_apply, ← mul_assoc, mul_div_cancel₀ _ hne]

/-- Expected compression rate vector `r_{x, m}` indexed by prompt `x` and active candidate `m`. -/
noncomputable def agnosticRateVec {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (x : X)
    (m : activePrompts len x) : ℝ :=
  (marginalX P_XQY x).toReal * ((len m.1 : ℝ) / (len x : ℝ))

theorem agnosticRateVec_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (x : X) (m : activePrompts len x) :
    agnosticRateVec len P_XQY x m =
      (marginalX P_XQY x).toReal * ((len m.1 : ℝ) / (len x : ℝ)) :=
  (rfl)

/-- When all prompts have positive length, `agnosticRateVec len P_XQY x` takes at most `len x`
distinct values across all `m : activePrompts len x`. -/
theorem card_image_agnosticRateVec_le_len {X Q Y : Type*} [Fintype X] [DecidableEq X]
    {len : X → ℕ} (hlen : ∀ y, 0 < len y) (P_XQY : PMF (X × Q × Y)) (x : X) :
    (Finset.univ.image (agnosticRateVec len P_XQY x)).card ≤ len x := by
  classical
  let f : ℕ → ℝ := fun k ↦ (marginalX P_XQY x).toReal * ((k : ℝ) / (len x : ℝ))
  have hsub : Finset.univ.image (agnosticRateVec len P_XQY x) ⊆
      (Finset.Icc 1 (len x)).image f := by
    intro v hv
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr
      ⟨len m.1, Finset.mem_Icc.mpr ⟨hlen m.1, len_le_of_mem_activePrompts m.2⟩, rfl⟩
  calc
    (Finset.univ.image (agnosticRateVec len P_XQY x)).card
        ≤ ((Finset.Icc 1 (len x)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (len x)).card := Finset.card_image_le
    _ = len x := by simp

/-- Primal linear program value for query-agnostic prompt compression at rate budget `R`. -/
noncomputable def agnosticPrimalLP {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : ℝ :=
  separableLPVal (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R

theorem agnosticPrimalLP_def {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    agnosticPrimalLP len P_XQY llm d R =
      separableLPVal (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R :=
  (rfl)

/-- Dual linear program value for query-agnostic prompt compression at rate budget `R`. -/
noncomputable def agnosticDualLP {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : ℝ :=
  separableDualVal (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R

theorem agnosticDualLP_def {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    agnosticDualLP len P_XQY llm d R =
      separableDualVal (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R :=
  (rfl)

/-- Every entry of `agnosticDistVec` is nonnegative whenever the distortion measure `d` is
nonnegative. -/
theorem agnosticDistVec_nonneg {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    {d : Y → PMF Y → ℝ} (hd : ∀ y p, 0 ≤ d y p) (x : X) (m : activePrompts len x) :
    0 ≤ agnosticDistVec len P_XQY llm d x m := by
  rw [agnosticDistVec_def]
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hd y (llm m.1 q))

/-- Every entry of `agnosticRateVec` is always nonnegative. -/
theorem agnosticRateVec_nonneg {X Q Y : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (x : X)
    (m : activePrompts len x) :
    0 ≤ agnosticRateVec len P_XQY x m := by
  rw [agnosticRateVec_def]
  exact mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Nat.cast_nonneg (len m.1)) (Nat.cast_nonneg (len x)))

/-- The minimum LP rate `separableMinRate (agnosticRateVec len P_XQY)` coincides with
`minAchievableRate len P_XQY`. -/
theorem separableMinRate_agnosticRateVec_eq {X Q Y : Type*} [Fintype X]
    [DecidableEq X] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) :
    separableMinRate (agnosticRateVec len P_XQY) = minAchievableRate len P_XQY := by
  rw [separableMinRate_def, minAchievableRate_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_div_assoc]
  let rMinNat : ℕ := ((activePrompts len x).image len).min'
    ((activePrompts_nonempty len x).image len)
  refine le_antisymm ?_ ?_
  · obtain ⟨mStar, hmStar, hmStar_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((activePrompts len x).image len)
        ((activePrompts_nonempty len x).image len))
    have hmem : (marginalX P_XQY x).toReal * ((rMinNat : ℝ) / (len x : ℝ)) ∈
        Finset.univ.image (fun m : activePrompts len x ↦ agnosticRateVec len P_XQY x m) := by
      refine Finset.mem_image.mpr ⟨⟨mStar, hmStar⟩, Finset.mem_univ _, ?_⟩
      rw [agnosticRateVec_def, hmStar_eq]
    exact Finset.min'_le _ _ hmem
  · refine Finset.le_min' _ (Finset.univ_nonempty.image _) _ fun v hv ↦ ?_
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    rw [agnosticRateVec_def]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (len x))
    exact Nat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem len m.2))

private lemma sum_activePrompts_eq_sum_univ {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) {comp : X → PMF X} (hcomp : IsCompressor len comp) (x : X) (f : X → ℝ) :
    ∑ m : activePrompts len x, (comp x m.1).toReal * f m.1 =
      ∑ m : X, (comp x m).toReal * f m := by
  rw [Finset.sum_coe_sort (activePrompts len x) (fun m ↦ (comp x m).toReal * f m)]
  refine Finset.sum_subset (Finset.subset_univ (activePrompts len x)) fun m _ hm ↦ ?_
  have hzero : comp x m = 0 := by
    by_contra hne
    exact hm ((isCompressor_iff_mem_activePrompts len comp).mp hcomp x m hne)
  simp [hzero]

private noncomputable def compressorToSimplex {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (comp : X → PMF X) : ∀ x : X, activePrompts len x → ℝ :=
  fun x m ↦ (comp x m.1).toReal

private noncomputable def simplexToCompressor {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1) : X → PMF X :=
  fun x ↦ PMF.ofFintype
    (fun m ↦ if hm : m ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m, hm⟩) else 0)
    (by
      have hsub :
          ∑ m : X, (if hm : m ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m, hm⟩) else 0) =
            ∑ m ∈ activePrompts len x,
              (if hm : m ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m, hm⟩) else 0) := by
        refine (Finset.sum_subset (Finset.subset_univ (activePrompts len x)) fun m _ hm ↦ ?_).symm
        split_ifs
        rfl
      rw [hsub, ← Finset.sum_coe_sort (activePrompts len x)]
      have hcoe :
          ∑ m : activePrompts len x,
              (if hm : m.1 ∈ activePrompts len x then ENNReal.ofReal (z x ⟨m.1, hm⟩) else 0) =
            ∑ m : activePrompts len x, ENNReal.ofReal (z x m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · rfl
        · exact False.elim (hm m.2)
      rw [hcoe, ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hz_nonneg x m, hz_sum x,
        ENNReal.ofReal_one])

private lemma simplexToCompressor_isCompressor {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1) :
    IsCompressor len (simplexToCompressor len z hz_nonneg hz_sum) := by
  rw [isCompressor_iff_mem_activePrompts]
  intro x m hm
  dsimp only [simplexToCompressor] at hm
  rw [PMF.ofFintype_apply] at hm
  split_ifs at hm with h
  · exact h
  · exact False.elim (hm rfl)

private lemma simplexToCompressor_toReal_eq {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (z : ∀ x : X, activePrompts len x → ℝ)
    (hz_nonneg : ∀ x m, 0 ≤ z x m) (hz_sum : ∀ x, ∑ m, z x m = 1)
    (x : X) (m : activePrompts len x) :
    (simplexToCompressor len z hz_nonneg hz_sum x m.1).toReal = z x m := by
  dsimp only [simplexToCompressor]
  rw [PMF.ofFintype_apply]
  split_ifs with hm
  · exact ENNReal.toReal_ofReal (hz_nonneg x ⟨m.1, hm⟩)
  · exact False.elim (hm m.2)

private lemma compressorRate_eq_separableRate {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    {comp : X → PMF X} (hcomp : IsCompressor len comp) :
    compressorRate len P_XQY comp =
      ∑ x : X, ∑ m : activePrompts len x,
        agnosticRateVec len P_XQY x m * compressorToSimplex len comp x m := by
  rw [compressorRate_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← sum_activePrompts_eq_sum_univ len hcomp x (fun m ↦ (len m : ℝ) / (len x : ℝ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [agnosticRateVec_def, compressorToSimplex]
  ring

private lemma compressorDistortion_eq_separableLPObj {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    {comp : X → PMF X} (hcomp : IsCompressor len comp) :
    compressorDistortion P_XQY llm d comp =
      separableLPObj (agnosticDistVec len P_XQY llm d) (compressorToSimplex len comp) := by
  rw [compressorDistortion_eq_sum, separableLPObj_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← sum_activePrompts_eq_sum_univ len hcomp x
    (fun m ↦ ∑ q : Q, ∑ y : Y, (P_XQY (x, q, y)).toReal * d y (llm m q))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [agnosticDistVec_def, compressorToSimplex, mul_comm]

private lemma compressorToSimplex_feasible {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    {comp : X → PMF X} (hcomp : IsCompressor len comp) {R : ℝ}
    (hrate : compressorRate len P_XQY comp ≤ R) :
    IsSeparableLPFeasible (agnosticRateVec len P_XQY) R (compressorToSimplex len comp) := by
  rw [isSeparableLPFeasible_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_, ?_⟩
  · have h1 := sum_activePrompts_eq_sum_univ len hcomp x (fun _ ↦ 1)
    simp only [mul_one, PMF.sum_toReal_eq_one] at h1
    exact h1
  · rwa [← compressorRate_eq_separableRate len P_XQY hcomp]

private lemma simplexToCompressor_feasible {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ) {R : ℝ}
    {z : ∀ x : X, activePrompts len x → ℝ}
    (hz : IsSeparableLPFeasible (agnosticRateVec len P_XQY) R z) :
    ∃ comp, IsCompressor len comp ∧
      compressorRate len P_XQY comp ≤ R ∧
      compressorDistortion P_XQY llm d comp =
        separableLPObj (agnosticDistVec len P_XQY llm d) z := by
  rw [isSeparableLPFeasible_iff] at hz
  let comp := simplexToCompressor len z hz.1 hz.2.1
  have hcomp : IsCompressor len comp := simplexToCompressor_isCompressor len z hz.1 hz.2.1
  have hcs : compressorToSimplex len comp = z := by
    ext x m
    exact simplexToCompressor_toReal_eq len z hz.1 hz.2.1 x m
  refine ⟨comp, hcomp, ?_, ?_⟩
  · rw [compressorRate_eq_separableRate len P_XQY hcomp, hcs]
    exact hz.2.2
  · rw [compressorDistortion_eq_separableLPObj len P_XQY llm d hcomp, hcs]

/-- Equivalence between the operational distortion-rate function and the query-agnostic primal LP
optimal value. -/
theorem distortionRate_eq_agnosticPrimalLP {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    distortionRate len P_XQY llm d R = agnosticPrimalLP len P_XQY llm d R := by
  rw [distortionRate_def, agnosticPrimalLP_def, separableLPVal_def]
  congr 1
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨comp, hcomp, hrate, rfl⟩
    refine ⟨compressorToSimplex len comp, compressorToSimplex_feasible len P_XQY hcomp hrate, ?_⟩
    exact (compressorDistortion_eq_separableLPObj len P_XQY llm d hcomp).symm
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨comp, hcomp, hrate, hdist⟩ := simplexToCompressor_feasible len P_XQY llm d hz
    exact ⟨comp, hcomp, hrate, hdist⟩

/-- Equivalence between the extended real-valued operational distortion-rate function and the
extended real-valued query-agnostic primal LP optimal value. -/
theorem distortionRateEReal_eq_agnosticPrimalLPEReal {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    distortionRateEReal len P_XQY llm d R =
      separableLPValEReal (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R := by
  rw [distortionRateEReal_def, separableLPValEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    obtain ⟨comp, hcomp, hrate, hdist⟩ := simplexToCompressor_feasible len P_XQY llm d z.2
    refine iInf_le_of_le ⟨comp, hcomp, hrate⟩ ?_
    rw [hdist]
  · refine le_iInf fun comp ↦ ?_
    refine iInf_le_of_le
      ⟨compressorToSimplex len comp.1,
        compressorToSimplex_feasible len P_XQY comp.2.1 comp.2.2⟩ ?_
    rw [compressorDistortion_eq_separableLPObj len P_XQY llm d comp.2.1]

/-- Strong LP duality for query-agnostic prompt compression: whenever `d` is nonnegative and
`minAchievableRate len P_XQY ≤ R`, `distortionRate` equals `agnosticDualLP` and is attained by some
nonnegative dual multiplier `lam`. -/
theorem distortionRate_eq_agnosticDualLP {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    distortionRate len P_XQY llm d R = agnosticDualLP len P_XQY llm d R ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        distortionRate len P_XQY llm d R =
          separableDualObj (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R lam := by
  rw [distortionRate_eq_agnosticPrimalLP, agnosticPrimalLP_def, agnosticDualLP_def]
  have hd' : ∀ (x : X) (m : activePrompts len x), 0 ≤ agnosticDistVec len P_XQY llm d x m :=
    agnosticDistVec_nonneg len P_XQY llm hd
  have hR' : separableMinRate (agnosticRateVec len P_XQY) ≤ R := by
    rwa [separableMinRate_agnosticRateVec_eq]
  refine ⟨separableLPVal_eq_separableDualVal _ _ hd' hR', ?_⟩
  obtain ⟨z, lam, hz, hlam, hEq⟩ := exists_separableLP_and_dual_optimal _ _ hd' hR'
  have hP : IsLeast
      {v : ℝ | ∃ z', IsSeparableLPFeasible (agnosticRateVec len P_XQY) R z' ∧
        separableLPObj (agnosticDistVec len P_XQY llm d) z' = v}
      (separableLPObj (agnosticDistVec len P_XQY llm d) z) := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    exact hEq.trans_le (separable_weak_duality hz' hlam)
  refine ⟨lam, hlam, ?_⟩
  rw [separableLPVal_def, hP.csInf_eq, hEq]

/-- Extended real-valued strong LP duality for query-agnostic prompt compression for all `R : ℝ`,
including infeasible rates `R < minAchievableRate len P_XQY`. -/
theorem distortionRateEReal_eq_agnosticDualLPEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    distortionRateEReal len P_XQY llm d R =
      separableDualValEReal (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R := by
  rw [distortionRateEReal_eq_agnosticPrimalLPEReal]
  exact separableLPValEReal_eq_separableDualValEReal
    (agnosticDistVec len P_XQY llm d) (agnosticRateVec len P_XQY) R

end QueryAgnosticLP

end Papers.arxiv_2407_15504

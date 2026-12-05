module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Sokota, Dylan Sam, Christian
   Schroeder de Witt, Spencer Compton, Jakob Foerster, J. Zico Kolter, "Computing Low-Entropy
   Couplings for Large-Support Distributions", arXiv:2405.19540 (v1),
   https://arxiv.org/abs/2405.19540v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Couplings, Minimum-Entropy Couplings, Set Partitions, and Block-Lifted Posterior Updates

Formalization of the foundational definitions and structural lemmas of Sokota, Sam, Schroeder de
Witt, Compton, Foerster, and Kolter, *Computing Low-Entropy Couplings for Large-Support
Distributions* (`arXiv:2405.19540v1`):

1. **Couplings, Joint Entropy, and Minimum-Entropy Couplings**:
   probability mass function couplings $\Gamma(\mu, \nu)$, independent coupling $\mu \otimes \nu$,
   joint Shannon entropy $\mathcal{H}(\gamma)$, marginal and independence bounds
   $\max(\mathcal{H}(\mu), \mathcal{H}(\nu)) \le \mathcal{H}(\gamma) \le
   \mathcal{H}(\mu) + \mathcal{H}(\nu)$ and maximum entropy-reduction bound
   $\mathcal{H}(\mu \otimes \nu) - \mathcal{H}(\gamma) \le
   \min(\mathcal{H}(\mu), \mathcal{H}(\nu))$, exact and $\varepsilon$-approximate minimum-entropy
   couplings, and existence of an exact minimum-entropy coupling on finite types by compactness of
   the coupling polytope.
2. **Partitions of Sets, Block Functions, and Maximum-Entropy Partitions**:
   finite set partitions $\mathcal{P}$ of $\mathbb{X}$, block membership map
   $\mathcal{B}_{\mathcal{P}}$, pushforward block distribution $\mu(B_{\mathcal{P}})$, induced
   partition entropy $\mathcal{H}(\mu(B_{\mathcal{P}}))$, singleton partition
   $\mathcal{P}_{\mathrm{sing}}$, and the characterization of maximum-entropy partitions over all
   partitions of $\mathbb{X}$ as those equivalent to the singleton partition up to zero-probability
   elements.
3. **One-Step Partition-Lifted Couplings and Bayes Posterior Updates**:
   the canonical one-step coupling lift
   $\gamma(x, y) = \frac{p(x)}{p(\mathcal{B}_{\mathcal{P}}(x))}
   \gamma_{\mathcal{P}}(\mathcal{B}_{\mathcal{P}}(x), y)$ from a block coupling
   $\gamma_{\mathcal{P}} \in \Gamma(p(B_{\mathcal{P}}), q)$, preservation of marginals and block
   pushforward, entropy invariance for zero-probability singleton-equivalent partitions, and
   Bayes posterior updates.

## Main declarations

- `Papers.arxiv_2405_19540.IsPMFCoupling`, `Papers.arxiv_2405_19540.couplings`,
  `Papers.arxiv_2405_19540.indepCoupling`, `Papers.arxiv_2405_19540.jointEntropy`.
- `Papers.arxiv_2405_19540.max_pmfShannonEntropyReal_le_jointEntropy`,
  `Papers.arxiv_2405_19540.jointEntropy_le_add_pmfShannonEntropyReal`,
  `Papers.arxiv_2405_19540.jointEntropy_indepCoupling_sub_le_min`.
- `Papers.arxiv_2405_19540.IsMinimumEntropyCoupling`,
  `Papers.arxiv_2405_19540.IsApproxMEC`,
  `Papers.arxiv_2405_19540.exists_isMinimumEntropyCoupling`,
  `Papers.arxiv_2405_19540.exactMEC`.
- `Papers.arxiv_2405_19540.SetPartition`, `Papers.arxiv_2405_19540.SetPartition.blockOf`,
  `Papers.arxiv_2405_19540.SetPartition.blockFun`,
  `Papers.arxiv_2405_19540.SetPartition.blockPMF`,
  `Papers.arxiv_2405_19540.SetPartition.partitionEntropy`,
  `Papers.arxiv_2405_19540.singletonPartition`,
  `Papers.arxiv_2405_19540.SetPartition.IsZeroProbEquivSingleton`.
- `Papers.arxiv_2405_19540.SetPartition.partitionEntropy_le_pmfShannonEntropyReal`,
  `Papers.arxiv_2405_19540.SetPartition.partitionEntropy_eq_pmfShannonEntropyReal_iff`,
  `Papers.arxiv_2405_19540.SetPartition.forall_partitionEntropy_le_iff_isZeroProbEquivSingleton`.
- `Papers.arxiv_2405_19540.liftBlockCoupling`,
  `Papers.arxiv_2405_19540.isPMFCoupling_liftBlockCoupling`,
  `Papers.arxiv_2405_19540.jointEntropy_liftBlockCoupling_eq_of_isZeroProbEquivSingleton`,
  `Papers.arxiv_2405_19540.posteriorPMF`,
  `Papers.arxiv_2405_19540.blockPMF_posteriorPMF_liftBlockCoupling`.

## Source correspondence

In `uai2024-template.tex`:
- Section 2.1 (Definition 2.1, Definition 2.2, Definition 2.3, lines 148–175) and Footnote 3
  (lines 287–288): `IsPMFCoupling`, `isPMFCoupling_iff_sum_fintype`, `couplings`, `indepCoupling`,
  `jointEntropy`, `max_pmfShannonEntropyReal_le_jointEntropy`,
  `jointEntropy_le_add_pmfShannonEntropyReal`, `jointEntropy_indepCoupling_sub_le_min`,
  `IsMinimumEntropyCoupling`, `IsApproxMEC`, `exists_isMinimumEntropyCoupling`, `exactMEC`.
- Section 2.5 (Definition 2.4, Definition 2.5, lines 252–270) and Appendix B.4 (Lemma B.1, lines
  814–830): `SetPartition`, `SetPartition.blockOf`,
  `SetPartition.blockFun`, `SetPartition.blockMass`, `SetPartition.blockMassReal`,
  `SetPartition.blockPMF`, `SetPartition.partitionEntropy`, `singletonPartition`,
  `SetPartition.IsZeroProbEquivSingleton`,
  `SetPartition.partitionEntropy_le_pmfShannonEntropyReal`,
  `SetPartition.partitionEntropy_eq_pmfShannonEntropyReal_iff`,
  `SetPartition.forall_partitionEntropy_le_iff_isZeroProbEquivSingleton`.
- Section 3 and Appendix B.2–B.5 (one-step partition-lifted coupling and posterior update,
  lines 279–308, 760–810, 832–852): `liftBlockCoupling`, `isPMFCoupling_liftBlockCoupling`,
  `sum_block_liftBlockCoupling`, `map_blockFun_prod_liftBlockCoupling`,
  `jointEntropy_liftBlockCoupling_eq_of_isZeroProbEquivSingleton`, `posteriorPMF`,
  `posteriorPMF_liftBlockCoupling_apply`, `blockPMF_posteriorPMF_liftBlockCoupling`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2405_19540

/-! ## Section 2.1: Couplings, Joint Entropy, and Minimum-Entropy Couplings -/

section CouplingsAndMEC

variable {X Y : Type*}

/-- A bivariate probability mass function $\gamma : \mathrm{PMF}(X \times Y)$ is a coupling of
marginals $\mu : \mathrm{PMF}(X)$ and $\nu : \mathrm{PMF}(Y)$ if its first and second pushforward
marginals equal $\mu$ and $\nu$, respectively. -/
def IsPMFCoupling (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) : Prop :=
  γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

/-- Definitional unfolding of `IsPMFCoupling`. -/
lemma isPMFCoupling_def (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsPMFCoupling γ μ ν = (γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν) := rfl

/-- Characterization of `IsPMFCoupling` by first and second pushforward marginals. -/
@[simp, grind =]
lemma isPMFCoupling_iff (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsPMFCoupling γ μ ν ↔ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν := Iff.rfl

/-- First marginal projection of a coupling `IsPMFCoupling γ μ ν`. -/
lemma IsPMFCoupling.map_fst {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) : γ.map Prod.fst = μ := h.1

/-- Second marginal projection of a coupling `IsPMFCoupling γ μ ν`. -/
lemma IsPMFCoupling.map_snd {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) : γ.map Prod.snd = ν := h.2

/-- On finite types $X$ and $Y$, $\gamma$ is a coupling of $\mu$ and $\nu$ if and only if
$\sum_{x \in X} \gamma(x, y) = \nu(y)$ for all $y \in Y$ and
$\sum_{y \in Y} \gamma(x, y) = \mu(x)$ for all $x \in X$. -/
theorem isPMFCoupling_iff_sum_fintype [Fintype X] [Fintype Y]
    (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsPMFCoupling γ μ ν ↔
      (∀ y : Y, ∑ x : X, γ (x, y) = ν y) ∧ (∀ x : X, ∑ y : Y, γ (x, y) = μ x) := by
  rw [isPMFCoupling_iff, γ.map_fst_eq_iff_fintype μ, γ.map_snd_eq_iff_fintype ν, and_comm]

/-- Column sum identity $\sum_{x \in X} \gamma(x, y) = \nu(y)$ for a coupling $\gamma$. -/
theorem IsPMFCoupling.sum_fst_eq [Fintype X] {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) (y : Y) : ∑ x : X, γ (x, y) = ν y :=
  (γ.map_snd_eq_iff_fintype ν).1 h.2 y

/-- Row sum identity $\sum_{y \in Y} \gamma(x, y) = \mu(x)$ for a coupling $\gamma$. -/
theorem IsPMFCoupling.sum_snd_eq [Fintype Y] {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) (x : X) : ∑ y : Y, γ (x, y) = μ x :=
  (γ.map_fst_eq_iff_fintype μ).1 h.1 x

/-- Real-valued column sum identity $\sum_{x \in X} \gamma(x, y) = \nu(y)$ for a coupling
$\gamma$. -/
theorem IsPMFCoupling.sum_toReal_fst_eq [Fintype X] {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) (y : Y) : ∑ x : X, (γ (x, y)).toReal = (ν y).toReal := by
  rw [← ENNReal.toReal_sum fun x _ ↦ γ.apply_ne_top (x, y), h.sum_fst_eq y]

/-- Real-valued row sum identity $\sum_{y \in Y} \gamma(x, y) = \mu(x)$ for a coupling $\gamma$. -/
theorem IsPMFCoupling.sum_toReal_snd_eq [Fintype Y] {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) (x : X) : ∑ y : Y, (γ (x, y)).toReal = (μ x).toReal := by
  rw [← ENNReal.toReal_sum fun y _ ↦ γ.apply_ne_top (x, y), h.sum_snd_eq x]

/-- Swapping coordinates sends a coupling of $(\mu, \nu)$ to a coupling of $(\nu, \mu)$. -/
theorem IsPMFCoupling.swap {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsPMFCoupling γ μ ν) : IsPMFCoupling (γ.map Prod.swap) ν μ :=
  ⟨(PMF.map_comp Prod.swap γ Prod.fst).trans h.2,
    (PMF.map_comp Prod.swap γ Prod.snd).trans h.1⟩

/-- The set $\Gamma(\mu, \nu)$ of all couplings of $\mu : \mathrm{PMF}(X)$ and
$\nu : \mathrm{PMF}(Y)$. -/
def couplings (μ : PMF X) (ν : PMF Y) : Set (PMF (X × Y)) :=
  {γ | IsPMFCoupling γ μ ν}

/-- Definitional unfolding of `couplings`. -/
lemma couplings_def (μ : PMF X) (ν : PMF Y) :
    couplings μ ν = {γ | IsPMFCoupling γ μ ν} := rfl

/-- Membership in `couplings μ ν` is equivalent to `IsPMFCoupling γ μ ν`. -/
@[simp, grind =]
lemma mem_couplings_iff {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} :
    γ ∈ couplings μ ν ↔ IsPMFCoupling γ μ ν := Iff.rfl

/-- The independent (product) coupling $\mu \otimes \nu : \mathrm{PMF}(X \times Y)$ of
$\mu : \mathrm{PMF}(X)$ and $\nu : \mathrm{PMF}(Y)$. -/
def indepCoupling (μ : PMF X) (ν : PMF Y) : PMF (X × Y) :=
  μ.bind fun x ↦ ν.map fun y ↦ (x, y)

/-- Definitional unfolding of `indepCoupling`. -/
lemma indepCoupling_def (μ : PMF X) (ν : PMF Y) :
    indepCoupling μ ν = μ.bind fun x ↦ ν.map fun y ↦ (x, y) := rfl

/-- Pointwise evaluation of `indepCoupling μ ν` at `z = (z.1, z.2)`. -/
@[simp, grind =]
lemma indepCoupling_apply (μ : PMF X) (ν : PMF Y) (z : X × Y) :
    indepCoupling μ ν z = μ z.1 * ν z.2 := by
  classical
  rcases z with ⟨x, y⟩
  rw [indepCoupling_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · intro x' hx'
    rw [PMF.map_apply, (tsum_congr fun y' ↦ by simp [hx'.symm]).trans tsum_zero, mul_zero]

/-- The independent distribution `indepCoupling μ ν` is a coupling of `μ` and `ν`. -/
theorem isPMFCoupling_indepCoupling (μ : PMF X) (ν : PMF Y) :
    IsPMFCoupling (indepCoupling μ ν) μ ν := by
  refine ⟨(PMF.map_fst_eq_iff _ μ).2 fun x ↦ ?_, (PMF.map_snd_eq_iff _ ν).2 fun y ↦ ?_⟩
  · simp_rw [indepCoupling_apply, ENNReal.tsum_mul_left, ν.tsum_coe, mul_one]
  · simp_rw [indepCoupling_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- The independent distribution `indepCoupling μ ν` belongs to `couplings μ ν`. -/
theorem mem_couplings_indepCoupling (μ : PMF X) (ν : PMF Y) :
    indepCoupling μ ν ∈ couplings μ ν :=
  isPMFCoupling_indepCoupling μ ν

/-- The coupling set $\Gamma(\mu, \nu)$ is always nonempty. -/
theorem couplings_nonempty (μ : PMF X) (ν : PMF Y) : (couplings μ ν).Nonempty :=
  ⟨indepCoupling μ ν, mem_couplings_indepCoupling μ ν⟩

/-- Joint Shannon entropy $\mathcal{H}(\gamma) = -\sum_{(x, y) \in X \times Y} \gamma(x, y)
\log \gamma(x, y)$ of a joint distribution $\gamma : \mathrm{PMF}(X \times Y)$ on finite types. -/
def jointEntropy [Fintype X] [Fintype Y] (γ : PMF (X × Y)) : ℝ :=
  pmfShannonEntropyReal γ

/-- Definitional unfolding of `jointEntropy`. -/
lemma jointEntropy_def [Fintype X] [Fintype Y] (γ : PMF (X × Y)) :
    jointEntropy γ = pmfShannonEntropyReal γ := rfl

/-- Iterated finite-sum expression for `jointEntropy γ`. -/
theorem jointEntropy_eq_sum [Fintype X] [Fintype Y] (γ : PMF (X × Y)) :
    jointEntropy γ = ∑ x : X, ∑ y : Y, Real.negMulLog (γ (x, y)).toReal := by
  rw [jointEntropy_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type]

/-- Joint Shannon entropy is nonnegative. -/
theorem jointEntropy_nonneg [Fintype X] [Fintype Y] (γ : PMF (X × Y)) :
    0 ≤ jointEntropy γ :=
  pmfShannonEntropyReal_nonneg γ

/-- The joint entropy of the independent coupling $\mu \otimes \nu$ equals
$\mathcal{H}(\mu) + \mathcal{H}(\nu)$. -/
theorem jointEntropy_indepCoupling [Fintype X] [Fintype Y] (μ : PMF X) (ν : PMF Y) :
    jointEntropy (indepCoupling μ ν) =
      pmfShannonEntropyReal μ + pmfShannonEntropyReal ν := by
  rw [jointEntropy_eq_sum]
  have hpoint : ∀ (x : X) (y : Y),
      Real.negMulLog (indepCoupling μ ν (x, y)).toReal =
        (ν y).toReal * Real.negMulLog (μ x).toReal +
          (μ x).toReal * Real.negMulLog (ν y).toReal := fun x y ↦ by
    rw [indepCoupling_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ν.sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul, pmfShannonEntropyReal_def]

/-- For any coupling $\gamma \in \Gamma(\mu, \nu)$, $\mathcal{H}(\mu) \le \mathcal{H}(\gamma)$. -/
theorem pmfShannonEntropyReal_fst_le_jointEntropy [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    pmfShannonEntropyReal μ ≤ jointEntropy γ := by
  rw [← hγ.map_fst, jointEntropy_def]
  exact pmfShannonEntropyReal_map_le γ Prod.fst

/-- For any coupling $\gamma \in \Gamma(\mu, \nu)$, $\mathcal{H}(\nu) \le \mathcal{H}(\gamma)$. -/
theorem pmfShannonEntropyReal_snd_le_jointEntropy [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    pmfShannonEntropyReal ν ≤ jointEntropy γ := by
  rw [← hγ.map_snd, jointEntropy_def]
  exact pmfShannonEntropyReal_map_le γ Prod.snd

/-- Lower bound $\max(\mathcal{H}(\mu), \mathcal{H}(\nu)) \le \mathcal{H}(\gamma)$ for any
coupling $\gamma \in \Gamma(\mu, \nu)$. -/
theorem max_pmfShannonEntropyReal_le_jointEntropy [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    max (pmfShannonEntropyReal μ) (pmfShannonEntropyReal ν) ≤ jointEntropy γ :=
  max_le (pmfShannonEntropyReal_fst_le_jointEntropy hγ)
    (pmfShannonEntropyReal_snd_le_jointEntropy hγ)

/-- Subadditivity upper bound $\mathcal{H}(\gamma) \le \mathcal{H}(\mu) + \mathcal{H}(\nu)$ for any
coupling $\gamma \in \Gamma(\mu, \nu)$. -/
theorem jointEntropy_le_add_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    jointEntropy γ ≤ pmfShannonEntropyReal μ + pmfShannonEntropyReal ν := by
  let p : X × Y → ℝ := fun z ↦ (γ z).toReal
  let q : X × Y → ℝ := fun z ↦ (indepCoupling μ ν z).toReal
  have hle_fst : ∀ (x : X) (y : Y), (γ (x, y)).toReal ≤ (μ x).toReal := fun x y ↦ by
    rw [← hγ.sum_toReal_snd_eq x]
    exact Finset.single_le_sum (f := fun y' ↦ (γ (x, y')).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
  have hle_snd : ∀ (x : X) (y : Y), (γ (x, y)).toReal ≤ (ν y).toReal := fun x y ↦ by
    rw [← hγ.sum_toReal_fst_eq y]
    exact Finset.single_le_sum (f := fun x' ↦ (γ (x', y)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hsupp : ∀ z : X × Y, q z = 0 → p z = 0 := fun ⟨x, y⟩ hqz ↦ by
    dsimp [q] at hqz
    rw [indepCoupling_apply, ENNReal.toReal_mul, mul_eq_zero] at hqz
    rcases hqz with hμ0 | hν0
    · exact le_antisymm ((hle_fst x y).trans_eq hμ0) ENNReal.toReal_nonneg
    · exact le_antisymm ((hle_snd x y).trans_eq hν0) ENNReal.toReal_nonneg
  have hkl_nn : 0 ≤ discreteKLDiv p q :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      γ.sum_toReal_eq_one (indepCoupling μ ν).sum_toReal_eq_one hsupp
  have hpoint : ∀ (x : X) (y : Y),
      p (x, y) * Real.log (p (x, y) / q (x, y)) =
        -Real.negMulLog (γ (x, y)).toReal -
          (γ (x, y)).toReal * Real.log (μ x).toReal -
          (γ (x, y)).toReal * Real.log (ν y).toReal := fun x y ↦ by
    dsimp [p, q]
    by_cases hγ0 : (γ (x, y)).toReal = 0
    · simp [hγ0]
    · have hq0 : (indepCoupling μ ν (x, y)).toReal ≠ 0 := mt (hsupp (x, y)) hγ0
      rw [indepCoupling_apply, ENNReal.toReal_mul] at hq0 ⊢
      have hμ0 : (μ x).toReal ≠ 0 := left_ne_zero_of_mul hq0
      have hν0 : (ν y).toReal ≠ 0 := right_ne_zero_of_mul hq0
      rw [Real.log_div hγ0 hq0, Real.log_mul hμ0 hν0, Real.negMulLog]
      ring
  rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type] at hkl_nn
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hkl_nn
  have hsum_μ : (∑ x : X, ∑ y : Y, (γ (x, y)).toReal * Real.log (μ x).toReal) =
      -pmfShannonEntropyReal μ := by
    simp_rw [← Finset.sum_mul, hγ.sum_toReal_snd_eq]
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring
  have hsum_ν : (∑ x : X, ∑ y : Y, (γ (x, y)).toReal * Real.log (ν y).toReal) =
      -pmfShannonEntropyReal ν := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hγ.sum_toReal_fst_eq]
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Real.negMulLog]; ring
  rw [← jointEntropy_eq_sum, hsum_μ, hsum_ν] at hkl_nn
  linarith

private lemma add_sub_max_eq_min (a b : ℝ) : a + b - max a b = min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

/-- The joint entropy reduction $\mathcal{H}(\mu \otimes \nu) - \mathcal{H}(\gamma)$ achieved by any
coupling $\gamma \in \Gamma(\mu, \nu)$ relative to the independent coupling is at most
$\min(\mathcal{H}(\mu), \mathcal{H}(\nu))$. -/
theorem jointEntropy_indepCoupling_sub_le_min [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    jointEntropy (indepCoupling μ ν) - jointEntropy γ ≤
      min (pmfShannonEntropyReal μ) (pmfShannonEntropyReal ν) := by
  have hmax := max_pmfShannonEntropyReal_le_jointEntropy hγ
  have hind := jointEntropy_indepCoupling μ ν
  have hmin := add_sub_max_eq_min (pmfShannonEntropyReal μ) (pmfShannonEntropyReal ν)
  linarith

/-- A joint distribution $\gamma : \mathrm{PMF}(X \times Y)$ is a minimum-entropy coupling of
$\mu$ and $\nu$ if $\gamma \in \Gamma(\mu, \nu)$ and $\mathcal{H}(\gamma) \le \mathcal{H}(\gamma')$
for all $\gamma' \in \Gamma(\mu, \nu)$. -/
def IsMinimumEntropyCoupling [Fintype X] [Fintype Y]
    (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) : Prop :=
  IsPMFCoupling γ μ ν ∧ ∀ γ' ∈ couplings μ ν, jointEntropy γ ≤ jointEntropy γ'

/-- Definitional unfolding of `IsMinimumEntropyCoupling`. -/
lemma isMinimumEntropyCoupling_def [Fintype X] [Fintype Y]
    (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsMinimumEntropyCoupling γ μ ν =
      (IsPMFCoupling γ μ ν ∧ ∀ γ' ∈ couplings μ ν, jointEntropy γ ≤ jointEntropy γ') := rfl

/-- Characterization of `IsMinimumEntropyCoupling`. -/
@[simp, grind =]
lemma isMinimumEntropyCoupling_iff [Fintype X] [Fintype Y]
    (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsMinimumEntropyCoupling γ μ ν ↔
      IsPMFCoupling γ μ ν ∧ ∀ γ' ∈ couplings μ ν, jointEntropy γ ≤ jointEntropy γ' := Iff.rfl

/-- Every minimum-entropy coupling of $\mu$ and $\nu$ is a coupling of $\mu$ and $\nu$. -/
lemma IsMinimumEntropyCoupling.isPMFCoupling [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (h : IsMinimumEntropyCoupling γ μ ν) :
    IsPMFCoupling γ μ ν := h.1

/-- Optimality inequality $\mathcal{H}(\gamma) \le \mathcal{H}(\gamma')$ of a minimum-entropy
coupling $\gamma$ against any coupling $\gamma' \in \Gamma(\mu, \nu)$. -/
lemma IsMinimumEntropyCoupling.jointEntropy_le [Fintype X] [Fintype Y]
    {γ γ' : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (h : IsMinimumEntropyCoupling γ μ ν) (hγ' : IsPMFCoupling γ' μ ν) :
    jointEntropy γ ≤ jointEntropy γ' :=
  h.2 γ' hγ'

/-- An $\varepsilon$-approximate minimum-entropy coupling of $\mu$ and $\nu$ is a coupling
$\gamma \in \Gamma(\mu, \nu)$ whose joint entropy is within $\varepsilon$ of every coupling
$\gamma' \in \Gamma(\mu, \nu)$. -/
def IsApproxMEC [Fintype X] [Fintype Y]
    (ε : ℝ) (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) : Prop :=
  IsPMFCoupling γ μ ν ∧ ∀ γ' ∈ couplings μ ν, jointEntropy γ ≤ jointEntropy γ' + ε

/-- Definitional unfolding of `IsApproxMEC`. -/
lemma isApproxMEC_def [Fintype X] [Fintype Y]
    (ε : ℝ) (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsApproxMEC ε γ μ ν =
      (IsPMFCoupling γ μ ν ∧ ∀ γ' ∈ couplings μ ν, jointEntropy γ ≤ jointEntropy γ' + ε) := rfl

/-- Characterization of `IsApproxMEC`. -/
@[simp, grind =]
lemma isApproxMEC_iff [Fintype X] [Fintype Y]
    (ε : ℝ) (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsApproxMEC ε γ μ ν ↔
      IsPMFCoupling γ μ ν ∧ ∀ γ' ∈ couplings μ ν, jointEntropy γ ≤ jointEntropy γ' + ε := Iff.rfl

/-- At $\varepsilon = 0$, `IsApproxMEC 0 γ μ ν` coincides with `IsMinimumEntropyCoupling γ μ ν`. -/
@[grind =]
lemma isApproxMEC_zero_iff [Fintype X] [Fintype Y]
    (γ : PMF (X × Y)) (μ : PMF X) (ν : PMF Y) :
    IsApproxMEC 0 γ μ ν ↔ IsMinimumEntropyCoupling γ μ ν := by
  simp [IsApproxMEC, IsMinimumEntropyCoupling]

/-- Every exact minimum-entropy coupling is an $\varepsilon$-approximate minimum-entropy coupling
for all $\varepsilon \ge 0$. -/
theorem IsMinimumEntropyCoupling.isApproxMEC [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (h : IsMinimumEntropyCoupling γ μ ν)
    {ε : ℝ} (hε : 0 ≤ ε) : IsApproxMEC ε γ μ ν :=
  ⟨h.1, fun γ' hγ' ↦ (h.2 γ' hγ').trans (le_add_of_nonneg_right hε)⟩

/-- On finite types $X$ and $Y$, every pair of marginals $\mu : \mathrm{PMF}(X)$ and
$\nu : \mathrm{PMF}(Y)$ admits an exact minimum-entropy coupling. -/
theorem exists_isMinimumEntropyCoupling [Fintype X] [Fintype Y] (μ : PMF X) (ν : PMF Y) :
    ∃ γ : PMF (X × Y), IsMinimumEntropyCoupling γ μ ν := by
  let S : Set (X × Y → ℝ) :=
    {w | (∀ z, 0 ≤ w z) ∧ (∀ x, ∑ y, w (x, y) = (μ x).toReal) ∧
      (∀ y, ∑ x, w (x, y) = (ν y).toReal)}
  let B : Set (X × Y → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hSB : S ⊆ B := fun w ⟨hw0, hwx, _⟩ ⟨x, y⟩ _ ↦ by
    refine ⟨hw0 (x, y), ?_⟩
    have hle : w (x, y) ≤ ∑ y', w (x, y') :=
      Finset.single_le_sum (f := fun y' ↦ w (x, y')) (fun y' _ ↦ hw0 (x, y')) (Finset.mem_univ y)
    exact hle.trans ((hwx x).trans_le (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)))
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ z : X × Y, {w : X × Y → ℝ | 0 ≤ w z}) ∩
        ((⋂ x : X, {w : X × Y → ℝ | ∑ y : Y, w (x, y) = (μ x).toReal}) ∩
          (⋂ y : Y, {w : X × Y → ℝ | ∑ x : X, w (x, y) = (ν y).toReal})) := by
      ext w; simp [S]
    rw [hS_eq]
    have h1 : IsClosed (⋂ z : X × Y, {w : X × Y → ℝ | 0 ≤ w z}) :=
      isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)
    have h2 : IsClosed (⋂ x : X, {w : X × Y → ℝ | ∑ y : Y, w (x, y) = (μ x).toReal}) :=
      isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed (⋂ y : Y, {w : X × Y → ℝ | ∑ x : X, w (x, y) = (ν y).toReal}) :=
      isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hSB
  have h_mem_S : ∀ {γ' : PMF (X × Y)}, IsPMFCoupling γ' μ ν → (fun z ↦ (γ' z).toReal) ∈ S :=
    fun hγ' ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, hγ'.sum_toReal_snd_eq, hγ'.sum_toReal_fst_eq⟩
  have hS_nonempty : S.Nonempty := ⟨_, h_mem_S (isPMFCoupling_indepCoupling μ ν)⟩
  let H : (X × Y → ℝ) → ℝ := fun w ↦ ∑ z : X × Y, Real.negMulLog (w z)
  have hH_cont : Continuous H := by
    dsimp [H]
    fun_prop
  obtain ⟨w, hwS, hw_min⟩ := hS_compact.exists_isMinOn hS_nonempty hH_cont.continuousOn
  rcases hwS with ⟨hw0, hwx, hwy⟩
  have hrow : ∀ x : X, ∑ y : Y, ENNReal.ofReal (w (x, y)) = μ x := fun x ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw0 (x, y), hwx x,
      ENNReal.ofReal_toReal (μ.apply_ne_top x)]
  have hcol : ∀ y : Y, ∑ x : X, ENNReal.ofReal (w (x, y)) = ν y := fun y ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw0 (x, y), hwy y,
      ENNReal.ofReal_toReal (ν.apply_ne_top y)]
  have hsum1 : ∑ z : X × Y, ENNReal.ofReal (w z) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    exact (tsum_fintype fun x ↦ μ x).symm.trans μ.tsum_coe
  let γ : PMF (X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) hsum1
  have hγ_apply : ∀ z : X × Y, γ z = ENNReal.ofReal (w z) := fun _ ↦ rfl
  have hγ_toReal : ∀ z : X × Y, (γ z).toReal = w z := fun z ↦ by
    rw [hγ_apply, ENNReal.toReal_ofReal (hw0 z)]
  have hγ_coup : IsPMFCoupling γ μ ν :=
    (isPMFCoupling_iff_sum_fintype γ μ ν).2 ⟨hcol, hrow⟩
  refine ⟨γ, hγ_coup, fun γ' hγ' ↦ ?_⟩
  have hmin' : ∑ z : X × Y, Real.negMulLog (w z) ≤
      ∑ z : X × Y, Real.negMulLog (γ' z).toReal :=
    isMinOn_iff.1 hw_min (fun z ↦ (γ' z).toReal) (h_mem_S hγ')
  simp_rw [← hγ_toReal] at hmin'
  exact hmin'

/-- Canonical choice of an exact minimum-entropy coupling of $\mu$ and $\nu$ on finite types. -/
def exactMEC [Fintype X] [Fintype Y] (μ : PMF X) (ν : PMF Y) : PMF (X × Y) :=
  (exists_isMinimumEntropyCoupling μ ν).choose

/-- `exactMEC μ ν` is a minimum-entropy coupling of `μ` and `ν`. -/
theorem isMinimumEntropyCoupling_exactMEC [Fintype X] [Fintype Y] (μ : PMF X) (ν : PMF Y) :
    IsMinimumEntropyCoupling (exactMEC μ ν) μ ν :=
  (exists_isMinimumEntropyCoupling μ ν).choose_spec

/-- `exactMEC μ ν` is a valid coupling of `μ` and `ν`. -/
theorem isPMFCoupling_exactMEC [Fintype X] [Fintype Y] (μ : PMF X) (ν : PMF Y) :
    IsPMFCoupling (exactMEC μ ν) μ ν :=
  (isMinimumEntropyCoupling_exactMEC μ ν).isPMFCoupling

/-- `exactMEC μ ν` achieves joint entropy less than or equal to every coupling
$\gamma' \in \Gamma(\mu, \nu)$. -/
theorem jointEntropy_exactMEC_le [Fintype X] [Fintype Y] {γ' : PMF (X × Y)}
    {μ : PMF X} {ν : PMF Y} (hγ' : IsPMFCoupling γ' μ ν) :
    jointEntropy (exactMEC μ ν) ≤ jointEntropy γ' :=
  (isMinimumEntropyCoupling_exactMEC μ ν).jointEntropy_le hγ'

end CouplingsAndMEC

/-! ## Section 2.5 & Appendix B.4: Partitions of Sets, Block Functions, and Lemma B.1 -/

/-- A finite set partition $\mathcal{P}$ of a finite type $X$ consists of a finite collection of
pairwise disjoint blocks covering $X$. -/
@[ext]
structure SetPartition (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The finite set of blocks of the partition. -/
  blocks : Finset (Finset X)
  /-- Distinct blocks in `blocks` are disjoint. -/
  pairwiseDisjoint : (blocks : Set (Finset X)).PairwiseDisjoint id
  /-- Every element of `X` belongs to some block in `blocks`. -/
  cover : ∀ x : X, ∃ B ∈ blocks, x ∈ B

section Partitions

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace SetPartition

/-- Every element $x \in X$ belongs to a unique block $B \in \mathcal{P}$. -/
theorem existsUnique_mem_blocks (P : SetPartition X) (x : X) :
    ∃! B, B ∈ P.blocks ∧ x ∈ B := by
  obtain ⟨B, hB, hxB⟩ := P.cover x
  refine ⟨B, ⟨hB, hxB⟩, fun B' ⟨hB', hxB'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.1 (P.pairwiseDisjoint hB' hB hne) hxB' hxB

/-- The unique block of $P$ containing $x$. -/
def blockOf (P : SetPartition X) (x : X) : Finset X := (P.cover x).choose

/-- `P.blockOf x` belongs to `P.blocks`. -/
@[simp] lemma blockOf_mem_blocks (P : SetPartition X) (x : X) : P.blockOf x ∈ P.blocks :=
  (P.cover x).choose_spec.1

/-- Every element $x \in X$ belongs to `P.blockOf x`. -/
@[simp] lemma mem_blockOf_self (P : SetPartition X) (x : X) : x ∈ P.blockOf x :=
  (P.cover x).choose_spec.2

/-- For any block $B \in P.\mathrm{blocks}$, `P.blockOf x = B` if and only if $x \in B$. -/
lemma blockOf_eq_iff (P : SetPartition X) {x : X} {B : Finset X} (hB : B ∈ P.blocks) :
    P.blockOf x = B ↔ x ∈ B := by
  refine ⟨fun h ↦ h ▸ P.mem_blockOf_self x, fun hxB ↦ ?_⟩
  exact (P.existsUnique_mem_blocks x).unique
    ⟨P.blockOf_mem_blocks x, P.mem_blockOf_self x⟩ ⟨hB, hxB⟩

/-- Filtering `Finset.univ` by `P.blockOf x = B` for $B \in P.\mathrm{blocks}$ recovers $B$. -/
@[simp] lemma filter_blockOf_eq (P : SetPartition X) {B : Finset X} (hB : B ∈ P.blocks) :
    Finset.univ.filter (fun x ↦ P.blockOf x = B) = B := by
  ext x; simp [P.blockOf_eq_iff hB]

/-- The block function $\mathcal{B}_{\mathcal{P}} : X \to \mathcal{P}$ mapping each $x \in X$ to the
subtype element of `P.blocks` containing $x$. -/
def blockFun (P : SetPartition X) (x : X) : P.blocks :=
  ⟨P.blockOf x, P.blockOf_mem_blocks x⟩

/-- Definitional unfolding of `SetPartition.blockFun`. -/
lemma blockFun_def (P : SetPartition X) (x : X) :
    P.blockFun x = ⟨P.blockOf x, P.blockOf_mem_blocks x⟩ := rfl

/-- Coercion of `P.blockFun x` to `Finset X` is `P.blockOf x`. -/
@[simp, grind =] lemma coe_blockFun (P : SetPartition X) (x : X) :
    (P.blockFun x : Finset X) = P.blockOf x := rfl

/-- For any $B : P.\mathrm{blocks}$, `P.blockFun x = B` if and only if $x \in B.1$. -/
lemma blockFun_eq_iff (P : SetPartition X) {x : X} (B : P.blocks) :
    P.blockFun x = B ↔ x ∈ B.1 := by
  rw [Subtype.ext_iff, coe_blockFun, P.blockOf_eq_iff B.2]

/-- Extended-real probability mass $\mu(B) = \sum_{x \in B} \mu(x)$ of a subset $B \subseteq X$. -/
def blockMass (_P : SetPartition X) (μ : PMF X) (B : Finset X) : ℝ≥0∞ := ∑ x ∈ B, μ x

/-- Definitional unfolding of `SetPartition.blockMass`. -/
lemma blockMass_def (P : SetPartition X) (μ : PMF X) (B : Finset X) :
    P.blockMass μ B = ∑ x ∈ B, μ x := rfl

/-- Real-valued probability mass $\mu(B) = \sum_{x \in B} \mu(x)$ of a subset $B \subseteq X$. -/
def blockMassReal (_P : SetPartition X) (μ : PMF X) (B : Finset X) : ℝ := ∑ x ∈ B, (μ x).toReal

/-- Definitional unfolding of `SetPartition.blockMassReal`. -/
lemma blockMassReal_def (P : SetPartition X) (μ : PMF X) (B : Finset X) :
    P.blockMassReal μ B = ∑ x ∈ B, (μ x).toReal := rfl

/-- `(P.blockMass μ B).toReal = P.blockMassReal μ B`. -/
@[simp, grind =]
lemma toReal_blockMass (P : SetPartition X) (μ : PMF X) (B : Finset X) :
    (P.blockMass μ B).toReal = P.blockMassReal μ B := by
  rw [blockMass_def, blockMassReal_def, ENNReal.toReal_sum fun x _ ↦ μ.apply_ne_top x]

/-- The block masses $\mu(B)$ over $B \in P.\mathrm{blocks}$ sum to $1$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem sum_blockMass_eq_one (P : SetPartition X) (μ : PMF X) :
    ∑ B ∈ P.blocks, P.blockMass μ B = 1 := by
  simp_rw [blockMass_def]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P.blocks)
    (g := P.blockOf) (f := fun x ↦ μ x) (fun x _ ↦ P.blockOf_mem_blocks x)
  have hcongr : (∑ B ∈ P.blocks, ∑ x ∈ Finset.univ with P.blockOf x = B, μ x) =
      ∑ B ∈ P.blocks, ∑ x ∈ B, μ x :=
    Finset.sum_congr rfl fun B hB ↦ by rw [P.filter_blockOf_eq hB]
  rw [← hcongr, hfib]
  exact (tsum_fintype fun x ↦ μ x).symm.trans μ.tsum_coe

/-- The real block masses $\mu(B)$ over $B \in P.\mathrm{blocks}$ sum to $1$. -/
theorem sum_blockMassReal_eq_one (P : SetPartition X) (μ : PMF X) :
    ∑ B ∈ P.blocks, P.blockMassReal μ B = 1 := by
  simp_rw [← P.toReal_blockMass μ]
  have hne : ∀ B ∈ P.blocks, P.blockMass μ B ≠ ∞ := fun B _ ↦
    ENNReal.sum_ne_top.2 fun x _ ↦ μ.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, P.sum_blockMass_eq_one μ, ENNReal.toReal_one]

/-- The pushforward distribution $\mu(B_{\mathcal{P}}) = (\mathcal{B}_{\mathcal{P}})_\# \mu$ over
the blocks of $P$. -/
def blockPMF (P : SetPartition X) (μ : PMF X) : PMF P.blocks :=
  μ.map P.blockFun

/-- Definitional unfolding of `SetPartition.blockPMF`. -/
lemma blockPMF_def (P : SetPartition X) (μ : PMF X) :
    P.blockPMF μ = μ.map P.blockFun := rfl

/-- Pointwise evaluation of `P.blockPMF μ` at a block $B \in P.\mathrm{blocks}$ equals
$\sum_{x \in B} \mu(x)$. -/
@[simp, grind =]
lemma blockPMF_apply (P : SetPartition X) (μ : PMF X) (B : P.blocks) :
    P.blockPMF μ B = ∑ x ∈ B.1, μ x := by
  rw [blockPMF_def, PMF.map_apply, tsum_fintype, ← P.filter_blockOf_eq B.2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : B = P.blockFun x
  · have h' : P.blockOf x = B.1 := by rw [← coe_blockFun, ← h]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : P.blockOf x ≠ B.1 := fun heq ↦ h (Subtype.ext heq.symm)
    rw [ite_eq_right h, ite_eq_right h']

/-- Real-valued evaluation `(P.blockPMF μ B).toReal = P.blockMassReal μ B.1`. -/
@[grind =]
lemma toReal_blockPMF_apply (P : SetPartition X) (μ : PMF X) (B : P.blocks) :
    (P.blockPMF μ B).toReal = P.blockMassReal μ B.1 := by
  rw [blockPMF_apply, ← blockMass_def P, toReal_blockMass]

/-- The entropy $\mathcal{H}(\mu(B_{\mathcal{P}}))$ induced by a partition $P$ under a distribution
$\mu : \mathrm{PMF}(X)$. -/
def partitionEntropy (P : SetPartition X) (μ : PMF X) : ℝ :=
  pmfShannonEntropyReal (P.blockPMF μ)

/-- Definitional unfolding of `SetPartition.partitionEntropy`. -/
lemma partitionEntropy_def (P : SetPartition X) (μ : PMF X) :
    P.partitionEntropy μ = pmfShannonEntropyReal (P.blockPMF μ) := rfl

/-- Partition entropy is always nonnegative. -/
theorem partitionEntropy_nonneg (P : SetPartition X) (μ : PMF X) :
    0 ≤ P.partitionEntropy μ :=
  pmfShannonEntropyReal_nonneg (P.blockPMF μ)

/-- Explicit sum formula $\mathcal{H}(\mu(B_{\mathcal{P}})) =
\sum_{B \in \mathcal{P}} -\mu(B) \log \mu(B)$. -/
theorem partitionEntropy_eq_sum_blocks (P : SetPartition X) (μ : PMF X) :
    P.partitionEntropy μ = ∑ B ∈ P.blocks, Real.negMulLog (P.blockMassReal μ B) := by
  rw [partitionEntropy_def, pmfShannonEntropyReal_def]
  simp_rw [toReal_blockPMF_apply]
  exact Finset.sum_coe_sort P.blocks fun B ↦ Real.negMulLog (P.blockMassReal μ B)

end SetPartition

end Partitions

/-- The partition of singletons $\mathcal{P}_{\mathrm{sing}} = \{\{x\} \mid x \in X\}$ of a finite
type $X$. -/
def singletonPartition (X : Type*) [Fintype X] [DecidableEq X] : SetPartition X where
  blocks := Finset.univ.image fun x : X ↦ ({x} : Finset X)
  pairwiseDisjoint := by
    rintro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨x₂, -, rfl⟩
    change Disjoint ({x₁} : Finset X) {x₂}
    rw [Finset.disjoint_singleton]
    rintro rfl
    exact hne rfl
  cover := fun x ↦
    ⟨{x}, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩, Finset.mem_singleton_self x⟩

section Partitions

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The blocks of `singletonPartition X` are the singletons `{x}` for `x : X`. -/
lemma singletonPartition_blocks :
    (singletonPartition X).blocks = Finset.univ.image fun x : X ↦ ({x} : Finset X) := rfl

/-- Under `singletonPartition X`, `blockOf x = {x}`. -/
@[simp, grind =]
lemma blockOf_singletonPartition (x : X) :
    (singletonPartition X).blockOf x = {x} :=
  ((singletonPartition X).blockOf_eq_iff
    (Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩)).2 (Finset.mem_singleton_self x)

/-- The block function of `singletonPartition X` is injective. -/
theorem injective_blockFun_singletonPartition :
    Function.Injective (singletonPartition X).blockFun := fun x₁ x₂ h ↦ by
  have h1 := congrArg (fun B : (singletonPartition X).blocks ↦ (B : Finset X)) h
  simp only [SetPartition.coe_blockFun, blockOf_singletonPartition,
    Finset.singleton_inj] at h1
  exact h1

/-- The partition entropy of `singletonPartition X` under $\mu$ equals $\mathcal{H}(\mu)$. -/
@[simp, grind =]
theorem partitionEntropy_singletonPartition (μ : PMF X) :
    (singletonPartition X).partitionEntropy μ = pmfShannonEntropyReal μ :=
  pmfShannonEntropyReal_map_of_injective μ injective_blockFun_singletonPartition

namespace SetPartition

/-- A partition $P$ is equivalent to the partition of singletons up to zero-probability elements
under $\mu$ if every block $B \in P.\mathrm{blocks}$ contains at most one element of positive
$\mu$-mass. -/
def IsZeroProbEquivSingleton (P : SetPartition X) (μ : PMF X) : Prop :=
  ∀ B ∈ P.blocks, ∀ x₁ ∈ B, ∀ x₂ ∈ B, μ x₁ ≠ 0 → μ x₂ ≠ 0 → x₁ = x₂

/-- Definitional unfolding of `SetPartition.IsZeroProbEquivSingleton`. -/
lemma isZeroProbEquivSingleton_def (P : SetPartition X) (μ : PMF X) :
    P.IsZeroProbEquivSingleton μ =
      (∀ B ∈ P.blocks, ∀ x₁ ∈ B, ∀ x₂ ∈ B, μ x₁ ≠ 0 → μ x₂ ≠ 0 → x₁ = x₂) := rfl

/-- `P.IsZeroProbEquivSingleton μ` holds if and only if `P.blockFun` is injective on `μ.support`. -/
theorem isZeroProbEquivSingleton_iff_injOn (P : SetPartition X) (μ : PMF X) :
    P.IsZeroProbEquivSingleton μ ↔ Set.InjOn P.blockFun μ.support := by
  refine ⟨fun h x₁ hx₁ x₂ hx₂ hEq ↦ ?_, fun hinj B hB x₁ hx₁ x₂ hx₂ hμ₁ hμ₂ ↦ ?_⟩
  · have hx₂_mem : x₂ ∈ P.blockOf x₁ := by
      have := congrArg (fun B : P.blocks ↦ (B : Finset X)) hEq
      dsimp at this
      rw [this]
      exact P.mem_blockOf_self x₂
    exact h (P.blockOf x₁) (P.blockOf_mem_blocks x₁) x₁ (P.mem_blockOf_self x₁) x₂ hx₂_mem
      ((μ.mem_support_iff x₁).1 hx₁) ((μ.mem_support_iff x₂).1 hx₂)
  · refine hinj ((μ.mem_support_iff x₁).2 hμ₁) ((μ.mem_support_iff x₂).2 hμ₂) ?_
    ext
    rw [coe_blockFun, coe_blockFun, (P.blockOf_eq_iff hB).2 hx₁, (P.blockOf_eq_iff hB).2 hx₂]

/-- The singleton partition is equivalent to singletons up to zero-probability elements for every
distribution $\mu$. -/
theorem isZeroProbEquivSingleton_singletonPartition (μ : PMF X) :
    (singletonPartition X).IsZeroProbEquivSingleton μ :=
  ((singletonPartition X).isZeroProbEquivSingleton_iff_injOn μ).2
    injective_blockFun_singletonPartition.injOn

/-- Every partition $P$ of $X$ satisfies
$\mathcal{H}(\mu(B_{\mathcal{P}})) \le \mathcal{H}(\mu)$. -/
theorem partitionEntropy_le_pmfShannonEntropyReal (P : SetPartition X) (μ : PMF X) :
    P.partitionEntropy μ ≤ pmfShannonEntropyReal μ :=
  pmfShannonEntropyReal_map_le μ P.blockFun

/-- A partition $P$ achieves $\mathcal{H}(\mu(B_{\mathcal{P}})) = \mathcal{H}(\mu)$ if and only if
$P$ is equivalent to the partition of singletons up to zero-probability elements under $\mu$. -/
theorem partitionEntropy_eq_pmfShannonEntropyReal_iff (P : SetPartition X) (μ : PMF X) :
    P.partitionEntropy μ = pmfShannonEntropyReal μ ↔ P.IsZeroProbEquivSingleton μ :=
  (pmfShannonEntropyReal_map_eq_iff μ P.blockFun).trans
    (P.isZeroProbEquivSingleton_iff_injOn μ).symm

/-- Among all partitions of $X$, a partition $P$ maximizes partition entropy under $\mu$ if and only
if $P$ is equivalent to the partition of singletons up to zero-probability elements under $\mu$. -/
theorem forall_partitionEntropy_le_iff_isZeroProbEquivSingleton (P : SetPartition X) (μ : PMF X) :
    (∀ Q : SetPartition X, Q.partitionEntropy μ ≤ P.partitionEntropy μ) ↔
      P.IsZeroProbEquivSingleton μ := by
  rw [← P.partitionEntropy_eq_pmfShannonEntropyReal_iff μ]
  refine ⟨fun h ↦ le_antisymm (P.partitionEntropy_le_pmfShannonEntropyReal μ) ?_,
    fun h Q ↦ h ▸ Q.partitionEntropy_le_pmfShannonEntropyReal μ⟩
  simpa only [partitionEntropy_singletonPartition] using h (singletonPartition X)

end SetPartition

end Partitions

/-! ## One-Step Partition-Lifted Coupling and Posterior Update -/

section LiftAndPosterior

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

private lemma sum_snd_liftBlockWeight (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) (x : X) :
    ∑ y : Y, p x * (P.blockPMF p (P.blockFun x))⁻¹ * γB (P.blockFun x, y) = p x := by
  rw [← Finset.mul_sum, hγB.sum_snd_eq (P.blockFun x)]
  by_cases hB0 : P.blockPMF p (P.blockFun x) = 0
  · have hpx0 : p x = 0 := by
      have hle : p x ≤ P.blockPMF p (P.blockFun x) := by
        rw [SetPartition.blockPMF_apply]
        exact Finset.single_le_sum (fun _ _ ↦ zero_le) (P.mem_blockOf_self x)
      exact le_antisymm (hle.trans_eq hB0) zero_le
    simp [hpx0]
  · rw [mul_assoc, ENNReal.inv_mul_cancel hB0 ((P.blockPMF p).apply_ne_top _), mul_one]

private lemma sum_liftBlockWeight_eq_one (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) :
    ∑ z : X × Y, p z.1 * (P.blockPMF p (P.blockFun z.1))⁻¹ * γB (P.blockFun z.1, z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_snd_liftBlockWeight P p γB hγB]
  exact (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe

/-- Canonical one-step partition-lifted coupling
$\gamma(x, y) = p(x) \cdot p(\mathcal{B}_{\mathcal{P}}(x))^{-1} \cdot
\gamma_{\mathcal{P}}(\mathcal{B}_{\mathcal{P}}(x), y)$ induced by a partition $P$ of $X$, marginal
$p : \mathrm{PMF}(X)$, marginal $q : \mathrm{PMF}(Y)$, and block coupling
$\gamma_{\mathcal{P}} \in \Gamma(p(B_{\mathcal{P}}), q)$. -/
def liftBlockCoupling (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) : PMF (X × Y) :=
  PMF.ofFintype
    (fun z ↦ p z.1 * (P.blockPMF p (P.blockFun z.1))⁻¹ * γB (P.blockFun z.1, z.2))
    (by exact sum_liftBlockWeight_eq_one P p γB hγB)

/-- Definitional unfolding of `liftBlockCoupling`. -/
lemma liftBlockCoupling_def (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) :
    liftBlockCoupling P p γB hγB =
      PMF.ofFintype
        (fun z ↦ p z.1 * (P.blockPMF p (P.blockFun z.1))⁻¹ * γB (P.blockFun z.1, z.2))
        (by exact sum_liftBlockWeight_eq_one P p γB hγB) := rfl

/-- Pointwise evaluation of `liftBlockCoupling P p γB hγB` at `z : X × Y`. -/
@[simp, grind =]
lemma liftBlockCoupling_apply (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) (z : X × Y) :
    liftBlockCoupling P p γB hγB z =
      p z.1 * (P.blockPMF p (P.blockFun z.1))⁻¹ * γB (P.blockFun z.1, z.2) := rfl

/-- Summing `liftBlockCoupling P p γB hγB (x, y)` over $x \in B.1$ recovers $\gamma_B(B, y)$. -/
theorem sum_block_liftBlockCoupling (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q)
    (B : P.blocks) (y : Y) :
    ∑ x ∈ B.1, liftBlockCoupling P p γB hγB (x, y) = γB (B, y) := by
  have hcongr : ∀ x ∈ B.1,
      liftBlockCoupling P p γB hγB (x, y) = p x * ((P.blockPMF p B)⁻¹ * γB (B, y)) := fun x hx ↦ by
    rw [liftBlockCoupling_apply, (P.blockFun_eq_iff B).2 hx, mul_assoc]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← P.blockPMF_apply p B, ← mul_assoc]
  by_cases hB0 : P.blockPMF p B = 0
  · have hγ0 : γB (B, y) = 0 := by
      have hle : γB (B, y) ≤ ∑ y' : Y, γB (B, y') :=
        Finset.single_le_sum (f := fun y' ↦ γB (B, y')) (fun _ _ ↦ zero_le) (Finset.mem_univ y)
      exact le_antisymm (hle.trans_eq ((hγB.sum_snd_eq B).trans hB0)) zero_le
    simp [hB0, hγ0]
  · rw [ENNReal.mul_inv_cancel hB0 ((P.blockPMF p).apply_ne_top B), one_mul]

/-- The lifted distribution `liftBlockCoupling P p γB hγB` is a coupling of $p$ and $q$. -/
theorem isPMFCoupling_liftBlockCoupling (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) :
    IsPMFCoupling (liftBlockCoupling P p γB hγB) p q := by
  refine (isPMFCoupling_iff_sum_fintype _ p q).2 ⟨fun y ↦ ?_, sum_snd_liftBlockWeight P p γB hγB⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := P.blockFun) (f := fun x ↦ liftBlockCoupling P p γB hγB (x, y))
    (fun x _ ↦ Finset.mem_univ _)
  rw [← hfib]
  have hinner : ∀ B : P.blocks,
      (∑ x ∈ Finset.univ with P.blockFun x = B, liftBlockCoupling P p γB hγB (x, y)) =
        γB (B, y) := fun B ↦ by
    have hfilt : Finset.univ.filter (fun x ↦ P.blockFun x = B) = B.1 := by
      ext x
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x), P.blockFun_eq_iff B]
    rw [hfilt, sum_block_liftBlockCoupling P p γB hγB B y]
  simp_rw [hinner]
  exact hγB.sum_fst_eq y

/-- Pushing `liftBlockCoupling P p γB hγB` forward along $(x, y) \mapsto (\mathcal{B}_P(x), y)$
recovers the block coupling $\gamma_B$. -/
theorem map_blockFun_prod_liftBlockCoupling (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) :
    (liftBlockCoupling P p γB hγB).map (fun z : X × Y ↦ (P.blockFun z.1, z.2)) = γB := by
  classical
  ext ⟨B, y⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    ← sum_block_liftBlockCoupling P p γB hγB B y, ← P.filter_blockOf_eq B.2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · by_cases hBx : P.blockOf x = B.1
    · have hpair : (B, y) = (P.blockFun x, y) := Prod.ext (Subtype.ext hBx.symm) rfl
      rw [ite_eq_left hpair, ite_eq_left hBx]
    · have hpair : (B, y) ≠ (P.blockFun x, y) :=
        fun h ↦ hBx (congrArg Subtype.val (congrArg Prod.fst h)).symm
      rw [ite_eq_right hpair, ite_eq_right hBx]
  · intro y' _ hy'
    exact ite_eq_right fun h ↦ hy' (congrArg Prod.snd h).symm
  · intro hy; exact (hy (Finset.mem_univ y)).elim

/-- When $P$ is equivalent to the partition of singletons up to zero-probability elements under $p$,
the lifted coupling `liftBlockCoupling P p γB hγB` has the same joint entropy as the block coupling
$\gamma_B$. -/
theorem jointEntropy_liftBlockCoupling_eq_of_isZeroProbEquivSingleton
    (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q)
    (hP : P.IsZeroProbEquivSingleton p) :
    jointEntropy (liftBlockCoupling P p γB hγB) = jointEntropy γB := by
  let f : X × Y → P.blocks × Y := fun z ↦ (P.blockFun z.1, z.2)
  conv_rhs => rw [← map_blockFun_prod_liftBlockCoupling P p γB hγB]
  rw [jointEntropy_def, jointEntropy_def]
  refine ((pmfShannonEntropyReal_map_eq_iff (liftBlockCoupling P p γB hγB) f).2 ?_).symm
  rintro ⟨x₁, y₁⟩ hz₁ ⟨x₂, y₂⟩ hz₂ hEq
  have hp₁ : p x₁ ≠ 0 := by
    rw [PMF.mem_support_iff, liftBlockCoupling_apply] at hz₁
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hz₁)
  have hp₂ : p x₂ ≠ 0 := by
    rw [PMF.mem_support_iff, liftBlockCoupling_apply] at hz₂
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hz₂)
  have hinj := (P.isZeroProbEquivSingleton_iff_injOn p).1 hP
  have hx : x₁ = x₂ :=
    hinj ((p.mem_support_iff x₁).2 hp₁) ((p.mem_support_iff x₂).2 hp₂) (congrArg Prod.fst hEq)
  have hy : y₁ = y₂ := congrArg Prod.snd hEq
  exact Prod.ext hx hy

end LiftAndPosterior

section PosteriorGeneral

variable {X Y : Type*} [Fintype X]

/-- Conditional posterior probability mass function $\gamma(X \mid Y = y)$ of $X$ given $Y = y$
under a joint distribution $\gamma : \mathrm{PMF}(X \times Y)$ (falling back to the first marginal
$\gamma_X$ when $\gamma_Y(y) = 0$). -/
def posteriorPMF (γ : PMF (X × Y)) (y : Y) : PMF X :=
  if hy : γ.map Prod.snd y ≠ 0 then
    PMF.ofFintype (fun x ↦ γ (x, y) * (γ.map Prod.snd y)⁻¹) (by
      rw [← Finset.sum_mul, ← γ.map_snd_apply_fintype y,
        ENNReal.mul_inv_cancel hy ((γ.map Prod.snd).apply_ne_top y)])
  else
    γ.map Prod.fst

/-- Definitional unfolding of `posteriorPMF`. -/
lemma posteriorPMF_def (γ : PMF (X × Y)) (y : Y) :
    posteriorPMF γ y =
      if hy : γ.map Prod.snd y ≠ 0 then
        PMF.ofFintype (fun x ↦ γ (x, y) * (γ.map Prod.snd y)⁻¹) (by
          rw [← Finset.sum_mul, ← γ.map_snd_apply_fintype y,
            ENNReal.mul_inv_cancel hy ((γ.map Prod.snd).apply_ne_top y)])
      else
        γ.map Prod.fst := rfl

/-- Pointwise evaluation of `posteriorPMF γ y` when $\gamma_Y(y) \ne 0$. -/
@[grind =]
lemma posteriorPMF_apply_of_ne_zero
    {γ : PMF (X × Y)} {y : Y} (hy : γ.map Prod.snd y ≠ 0) (x : X) :
    posteriorPMF γ y x = γ (x, y) * (γ.map Prod.snd y)⁻¹ := by
  rw [posteriorPMF_def, dite_eq_left hy, PMF.ofFintype_apply]

/-- For a coupling $\gamma \in \Gamma(\mu, \nu)$ and $y \in Y$ with $\nu(y) \ne 0$,
`posteriorPMF γ y x = γ (x, y) * (ν y)⁻¹`. -/
lemma posteriorPMF_apply_of_isPMFCoupling
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν)
    {y : Y} (hy : ν y ≠ 0) (x : X) :
    posteriorPMF γ y x = γ (x, y) * (ν y)⁻¹ := by
  have hy' : γ.map Prod.snd y ≠ 0 := by rwa [hγ.map_snd]
  rw [posteriorPMF_apply_of_ne_zero hy', hγ.map_snd]

end PosteriorGeneral

section LiftAndPosterior

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-- Under a partition-lifted coupling `liftBlockCoupling P p γB hγB` and observation $y \in Y$ with
$q(y) \ne 0$, the posterior mass at $x \in X$ factors through the block posterior at
$\mathcal{B}_P(x)$. -/
theorem posteriorPMF_liftBlockCoupling_apply (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q)
    {y : Y} (hy : q y ≠ 0) (x : X) :
    posteriorPMF (liftBlockCoupling P p γB hγB) y x =
      p x * (P.blockPMF p (P.blockFun x))⁻¹ * posteriorPMF γB y (P.blockFun x) := by
  rw [posteriorPMF_apply_of_isPMFCoupling (isPMFCoupling_liftBlockCoupling P p γB hγB) hy x,
    posteriorPMF_apply_of_isPMFCoupling hγB hy (P.blockFun x), liftBlockCoupling_apply, mul_assoc]

/-- Under a partition-lifted coupling `liftBlockCoupling P p γB hγB` and observation $y \in Y$ with
$q(y) \ne 0$, the block distribution of the updated posterior equals the block posterior
`posteriorPMF γB y`. -/
theorem blockPMF_posteriorPMF_liftBlockCoupling (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q)
    {y : Y} (hy : q y ≠ 0) :
    P.blockPMF (posteriorPMF (liftBlockCoupling P p γB hγB) y) = posteriorPMF γB y := by
  ext B
  rw [SetPartition.blockPMF_apply, posteriorPMF_apply_of_isPMFCoupling hγB hy B]
  have hpoint : ∀ x ∈ B.1,
      posteriorPMF (liftBlockCoupling P p γB hγB) y x =
        liftBlockCoupling P p γB hγB (x, y) * (q y)⁻¹ := fun x _ ↦
    posteriorPMF_apply_of_isPMFCoupling (isPMFCoupling_liftBlockCoupling P p γB hγB) hy x
  rw [Finset.sum_congr rfl hpoint, ← Finset.sum_mul, sum_block_liftBlockCoupling P p γB hγB B y]

/-- The support of the posterior `posteriorPMF (liftBlockCoupling P p γB hγB) y` is contained in
`p.support` for every $y \in Y$. -/
theorem posteriorPMF_support_subset (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) (y : Y) :
    (posteriorPMF (liftBlockCoupling P p γB hγB) y).support ⊆ p.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  rw [posteriorPMF_def] at hx
  split_ifs at hx with hy
  · rw [PMF.ofFintype_apply] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  · rwa [(isPMFCoupling_liftBlockCoupling P p γB hγB).map_fst] at hx

end LiftAndPosterior

end Papers.arxiv_2405_19540

end

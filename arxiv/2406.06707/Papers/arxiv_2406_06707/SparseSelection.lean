module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2406_06707.HybridRegression

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Defs

/-!
# Sparse Candidate Libraries, Smoothed $\ell_0$ Penalty, BIC, and Cross-Validation

Lean 4 formalization of the linear-in-parameters candidate library, binary subset masking, the
Mohimani smoothed $\ell_0$ penalty and its zero-temperature $\ell_0$ limit, Schwarz Bayesian and
Akaike information criteria, the hybrid regression BIC score, cardinality-stratified BIC
minimization, and cross-validation hyperparameter selection from Sections 3.0–3.3 (and the
Section 5 logarithmic validation grid) of Teddy Meissner and Karl Glasner, *Simultaneous model
discovery and state estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06707.linearLibraryResidual`,
  `Papers.arxiv_2406_06707.linearLibraryLinearMap`, `Papers.arxiv_2406_06707.maskParam`:
  linear-in-parameters residual $N_0(u) + \sum_{k=1}^p \theta_k N_k(u)$ and binary coordinate
  masking $\theta \odot M'$, with `linearLibraryResidual_maskParam`, `card_image_maskParam_univ`,
  and `l0Norm_maskParam_le_card` on canonical `EuclideanSpace.l0Norm`.
* `Papers.arxiv_2406_06707.mohimaniPenalty`: Mohimani smoothed $\ell_0$ penalty
  $\|\theta\|_\varepsilon = \sum_i (1 - \exp(-\theta_i^2 / (2\varepsilon^2)))$, with smoothness
  `contDiff_mohimaniPenalty`, bounds `mohimaniPenalty_nonneg` and `mohimaniPenalty_le_l0Norm`, and
  exact zero-width limits `tendsto_mohimaniPenalty_nhdsWithin_zero` and
  `tendsto_mohimaniPenalty_nhdsWithin_Ioi_zero`.
* `Papers.arxiv_2406_06707.schwarzBIC`, `Papers.arxiv_2406_06707.akaikeAIC`,
  `Papers.arxiv_2406_06707.hybridBIC`, `Papers.arxiv_2406_06707.sparsityStratifiedInf`:
  Schwarz BIC, AIC penalty comparison (`akaikeAIC_lt_schwarzBIC_iff`,
  `akaikeAIC_lt_schwarzBIC_of_eight_le`), exact bridge
  `hybridBIC_eq_schwarzBIC_approxLogLikelihood`, fixed-sparsity equivalence
  `hybridBIC_le_iff_hybridLoss_le`, and cardinality-stratified infimum
  `iInf_eq_iInf_sparsityStratifiedInf`.
* `Papers.arxiv_2406_06707.validationMisfitSq`,
  `Papers.arxiv_2406_06707.benchmarkHyperparamGrid`: validation-set squared error and finite
  grid-search existence (`exists_isMinOn_validationMisfitSq`, `card_benchmarkHyperparamGrid`).

## Source correspondence

*  and subset count (lines 408–420, 463, 497, 503–504):
  `linearLibraryResidual`, `linearLibraryLinearMap`, `maskParam`, `maskParam_idem`,
  `support_maskParam_subset`, `linearLibraryResidual_maskParam`, `card_image_maskParam_univ`.
* Smoothed $\ell_0$ penalty (lines 422–438): `l0Norm_maskParam_le_card`, `mohimaniPenalty`,
  `mohimaniPenalty_nonneg`, `mohimaniPenalty_le_l0Norm`, `mohimaniPenalty_le_card`,
  `contDiff_mohimaniPenalty`, `tendsto_mohimaniPenalty_nhdsWithin_zero`,
  `tendsto_mohimaniPenalty_nhdsWithin_Ioi_zero`.
*  and  (lines 440–460, 479–482): `schwarzBIC`, `akaikeAIC`,
  `akaikeAIC_lt_schwarzBIC_iff`, `akaikeAIC_lt_schwarzBIC_of_eight_le`, `hybridBIC`,
  `hybridBIC_eq_schwarzBIC_approxLogLikelihood`, `hybridBIC_le_iff_hybridLoss_le`,
  `sparsityStratifiedInf`, `iInf_eq_iInf_sparsityStratifiedInf`.
*  and logarithmic grid (lines 543–560, 734): `validationMisfitSq`,
  `validationMisfitSq_eq_sum`, `exists_isMinOn_validationMisfitSq`, `benchmarkExponentGrid`,
  `benchmarkHyperparamGrid`, `card_benchmarkHyperparamGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06707

open EuclideanSpace Filter Set
open scoped ContDiff Topology

noncomputable section

/-! ### 1. Linear-in-parameters candidate library and binary subset masking -/

section LinearLibrary

variable {U κ : Type*} {p : ℕ}

/-- Linear-in-parameters candidate model residual
$N(u; \theta) = N_0(u) + \sum_{k=1}^p \theta_k N_k(u)$. -/
def linearLibraryResidual (N₀ : U → EuclideanSpace ℝ κ)
    (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ κ :=
  N₀ u + ∑ k : Fin p, θ k • lib k u

theorem linearLibraryResidual_def (N₀ : U → EuclideanSpace ℝ κ)
    (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) (θ : EuclideanSpace ℝ (Fin p)) :
    linearLibraryResidual N₀ lib u θ = N₀ u + ∑ k : Fin p, θ k • lib k u := by rfl

@[simp, grind =]
theorem linearLibraryResidual_zero_param (N₀ : U → EuclideanSpace ℝ κ)
    (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) :
    linearLibraryResidual N₀ lib u 0 = N₀ u := by
  simp [linearLibraryResidual_def]

/-- Subtracting the base operator $N_0(u)$ isolates the homogeneous linear library combination. -/
theorem linearLibraryResidual_sub_base (N₀ : U → EuclideanSpace ℝ κ)
    (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) (θ : EuclideanSpace ℝ (Fin p)) :
    linearLibraryResidual N₀ lib u θ - N₀ u = ∑ k : Fin p, θ k • lib k u :=
  add_sub_cancel_left (N₀ u) _

/-- Linear map $\theta \mapsto \sum_{k=1}^p \theta_k N_k(u)$ evaluating the homogeneous candidate
library at state $u$. -/
def linearLibraryLinearMap (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun θ := ∑ k : Fin p, θ k • lib k u
  map_add' θ₁ θ₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c θ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

theorem linearLibraryLinearMap_def (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) :
    (linearLibraryLinearMap lib u : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ κ) =
      fun θ ↦ ∑ k : Fin p, θ k • lib k u := by rfl

@[simp, grind =]
theorem linearLibraryLinearMap_apply (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U)
    (θ : EuclideanSpace ℝ (Fin p)) :
    linearLibraryLinearMap lib u θ = ∑ k : Fin p, θ k • lib k u := by rfl

/-- Decomposition of `linearLibraryResidual` as base term plus `linearLibraryLinearMap`, certifying
that $\theta \mapsto N(u; \theta) - N_0(u)$ is $\mathbb{R}$-linear (hence $N(u; \cdot)$ is
affine). -/
theorem linearLibraryResidual_eq_add_linearMap (N₀ : U → EuclideanSpace ℝ κ)
    (lib : Fin p → U → EuclideanSpace ℝ κ) (u : U) (θ : EuclideanSpace ℝ (Fin p)) :
    linearLibraryResidual N₀ lib u θ = N₀ u + linearLibraryLinearMap lib u θ := by rfl

end LinearLibrary

section MaskParam

variable {ι : Type*} [DecidableEq ι]

/-- Binary coordinate mask $\theta \odot M$ zeroing out coordinates outside $M \subseteq \iota$. -/
def maskParam (M : Finset ι) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ if i ∈ M then θ i else 0)

theorem maskParam_def (M : Finset ι) (θ : EuclideanSpace ℝ ι) :
    maskParam M θ = WithLp.toLp 2 (fun i : ι ↦ if i ∈ M then θ i else 0) := by rfl

@[simp, grind =]
theorem maskParam_apply (M : Finset ι) (θ : EuclideanSpace ℝ ι) (i : ι) :
    maskParam M θ i = if i ∈ M then θ i else 0 := by rfl

@[simp]
theorem maskParam_univ [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    maskParam Finset.univ θ = θ := by
  ext i; simp

@[simp]
theorem maskParam_empty (θ : EuclideanSpace ℝ ι) :
    maskParam (∅ : Finset ι) θ = 0 := by
  ext i; simp

@[simp]
theorem maskParam_zero (M : Finset ι) :
    maskParam M (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i; simp

@[simp]
theorem maskParam_maskParam (M₁ M₂ : Finset ι) (θ : EuclideanSpace ℝ ι) :
    maskParam M₁ (maskParam M₂ θ) = maskParam (M₁ ∩ M₂) θ := by
  ext i; simp [Finset.mem_inter]; aesop

/-- Coordinate masking is idempotent: $(\theta \odot M) \odot M = \theta \odot M$. -/
theorem maskParam_idem (M : Finset ι) (θ : EuclideanSpace ℝ ι) :
    maskParam M (maskParam M θ) = maskParam M θ := by
  rw [maskParam_maskParam, Finset.inter_self]

/-- Every nonzero coordinate of `maskParam M θ` belongs to $M$. -/
theorem support_maskParam_subset (M : Finset ι) (θ : EuclideanSpace ℝ ι) :
    {i : ι | maskParam M θ i ≠ 0} ⊆ (M : Set ι) := by
  intro i hi
  rw [Set.mem_ofPred_eq, maskParam_apply] at hi
  by_contra hni
  exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hni)

/-- If every nonzero coordinate of $\theta$ already lies in $M$, masking by $M$ fixes $\theta$. -/
theorem maskParam_eq_self_of_support_subset {M : Finset ι} {θ : EuclideanSpace ℝ ι}
    (h : ∀ i : ι, θ i ≠ 0 → i ∈ M) :
    maskParam M θ = θ := by
  ext i
  simp only [maskParam_apply]
  split_ifs with hi
  · rfl
  · exact (Classical.not_not.mp fun hne ↦ hi (h i hne)).symm

/-- For any fully active parameter vector ($\theta_i \ne 0$ for all $i$), binary masking over all
subsets $M \subseteq \{0, \ldots, p - 1\}$ yields $2^p$ distinct masked parameter vectors. -/
theorem card_image_maskParam_univ {p : ℕ} {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : ∀ i : Fin p, θ i ≠ 0) :
    ((Finset.univ : Finset (Finset (Fin p))).image fun M ↦ maskParam M θ).card = 2 ^ p := by
  classical
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  intro M₁ M₂ h
  ext i
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) h
  simp only [maskParam_apply] at hi
  by_cases h1 : i ∈ M₁ <;> by_cases h2 : i ∈ M₂ <;> simp [h1, h2, hθ i, (hθ i).symm] at hi ⊢

/-- Evaluating `linearLibraryResidual` at `maskParam M θ` restricts the library sum to $M$. -/
theorem linearLibraryResidual_maskParam {U κ : Type*} {p : ℕ}
    (N₀ : U → EuclideanSpace ℝ κ) (lib : Fin p → U → EuclideanSpace ℝ κ)
    (u : U) (M : Finset (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) :
    linearLibraryResidual N₀ lib u (maskParam M θ) =
      N₀ u + ∑ k ∈ M, θ k • lib k u := by
  rw [linearLibraryResidual_def]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ M)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  · intro k _ hkM
    simp [hkM]

end MaskParam

/-! ### 2. Exact $\ell_0$ support count and Mohimani smoothed $\ell_0$ penalty -/

section MohimaniPenalty

/-- Masking $\theta$ by $M$ bounds the exact $\ell_0$ support count by $|M|$. -/
theorem l0Norm_maskParam_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset ι) (θ : EuclideanSpace ℝ ι) :
    l0Norm (maskParam M θ) ≤ M.card := by
  classical
  rw [l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact support_maskParam_subset M θ hi.2

/-- Masking $\theta$ by $M$ never increases its $\ell_0$ support count. -/
theorem l0Norm_maskParam_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset ι) (θ : EuclideanSpace ℝ ι) :
    l0Norm (maskParam M θ) ≤ l0Norm θ := by
  classical
  rw [l0Norm_def, l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun h0 ↦ hi.2 ?_⟩
  simp [h0]

/-- When every active coordinate $i \in M$ of $\theta$ is nonzero, `maskParam M θ` has exact
$\ell_0$ count $|M|$. -/
theorem l0Norm_maskParam_eq_card_of_forall_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Finset ι} {θ : EuclideanSpace ℝ ι} (h : ∀ i ∈ M, θ i ≠ 0) :
    l0Norm (maskParam M θ) = M.card := by
  classical
  rw [l0Norm_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskParam_apply]
  split_ifs with hi
  · exact iff_of_true (h i hi) hi
  · exact iff_of_false (not_not.mpr rfl) hi

/-- Mohimani smoothed $\ell_0$ penalty
$\|\theta\|_\varepsilon = \sum_{i \in \iota} (1 - \exp(-\theta_i^2 / (2\varepsilon^2)))$. -/
def mohimaniPenalty {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, (1 - Real.exp (-(θ i) ^ 2 / (2 * ε ^ 2)))

theorem mohimaniPenalty_def {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) :
    mohimaniPenalty ε θ = ∑ i : ι, (1 - Real.exp (-(θ i) ^ 2 / (2 * ε ^ 2))) := by rfl

@[simp, grind =]
theorem mohimaniPenalty_zero_param {ι : Type*} [Fintype ι] (ε : ℝ) :
    mohimaniPenalty ε (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [mohimaniPenalty_def]

@[simp]
theorem mohimaniPenalty_even {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) :
    mohimaniPenalty ε (-θ) = mohimaniPenalty ε θ := by
  simp [mohimaniPenalty_def]

@[simp]
theorem mohimaniPenalty_neg_eps {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) :
    mohimaniPenalty (-ε) θ = mohimaniPenalty ε θ := by
  simp [mohimaniPenalty_def]

private lemma one_sub_exp_neg_sq_div_nonneg (ε t : ℝ) :
    0 ≤ 1 - Real.exp (-t ^ 2 / (2 * ε ^ 2)) := by
  have hexp : Real.exp (-t ^ 2 / (2 * ε ^ 2)) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
      (mul_nonneg zero_le_two (sq_nonneg ε))
  linarith

private lemma one_sub_exp_neg_sq_div_le_one (ε t : ℝ) :
    1 - Real.exp (-t ^ 2 / (2 * ε ^ 2)) ≤ 1 := by
  linarith [Real.exp_pos (-t ^ 2 / (2 * ε ^ 2))]

/-- The Mohimani smoothed $\ell_0$ penalty is everywhere nonnegative. -/
theorem mohimaniPenalty_nonneg {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) :
    0 ≤ mohimaniPenalty ε θ :=
  Finset.sum_nonneg fun i _ ↦ one_sub_exp_neg_sq_div_nonneg ε (θ i)

/-- The Mohimani smoothed $\ell_0$ penalty is bounded above by the exact $\ell_0$ count
$\|\theta\|_0$. -/
theorem mohimaniPenalty_le_l0Norm {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) :
    mohimaniPenalty ε θ ≤ (l0Norm θ : ℝ) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ θ i ≠ 0
  rw [mohimaniPenalty_def, l0Norm_def]
  have hsub : ∑ i : ι, (1 - Real.exp (-(θ i) ^ 2 / (2 * ε ^ 2))) =
      ∑ i ∈ S, (1 - Real.exp (-(θ i) ^ 2 / (2 * ε ^ 2))) := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro i _ hi
    have h0 : θ i = 0 := by simpa [S] using hi
    simp [h0]
  rw [hsub]
  exact (Finset.sum_le_sum fun i _ ↦ one_sub_exp_neg_sq_div_le_one ε (θ i)).trans_eq (by simp [S])

/-- The Mohimani smoothed $\ell_0$ penalty is at most the ambient parameter dimension $|\iota|$. -/
theorem mohimaniPenalty_le_card {ι : Type*} [Fintype ι] (ε : ℝ) (θ : EuclideanSpace ℝ ι) :
    mohimaniPenalty ε θ ≤ (Fintype.card ι : ℝ) :=
  (mohimaniPenalty_le_l0Norm ε θ).trans (Nat.cast_le.mpr (l0Norm_le_card θ))

/-- For every smoothing width $\varepsilon \in \mathbb{R}$, `mohimaniPenalty ε` is $C^\infty$
smooth on `EuclideanSpace ℝ ι`. -/
theorem contDiff_mohimaniPenalty {ι : Type*} [Fintype ι] (ε : ℝ) :
    ContDiff ℝ ∞ (mohimaniPenalty ε : EuclideanSpace ℝ ι → ℝ) := by
  rw [show (mohimaniPenalty ε : EuclideanSpace ℝ ι → ℝ) =
      fun θ ↦ ∑ i : ι, (1 - Real.exp (-(θ i) ^ 2 / (2 * ε ^ 2))) from
    funext (mohimaniPenalty_def ε)]
  refine ContDiff.sum fun i _ ↦ contDiff_const.sub ?_
  have hcoord : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ ι ↦ θ i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((hcoord.pow 2).neg).div_const (2 * ε ^ 2)).exp

private lemma tendsto_two_mul_sq_nhdsWithin_zero :
    Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun ε : ℝ ↦ 2 * ε ^ 2) := by fun_prop
    exact (hcont.tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos zero_lt_two (sq_pos_of_ne_zero hε)

private lemma tendsto_mohimaniTerm_nhdsWithin_zero (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ 1 - Real.exp (-t ^ 2 / (2 * ε ^ 2)))
      (nhdsWithin 0 {0}ᶜ) (nhds (if t ≠ 0 then (1 : ℝ) else 0)) := by
  by_cases ht : t = 0
  · subst ht
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_div, Real.exp_zero, sub_self]
    exact tendsto_const_nhds
  · simp only [ne_eq, ht, not_false_eq_true, ↓reduceIte]
    have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hdiv : Tendsto (fun ε : ℝ ↦ t ^ 2 / (2 * ε ^ 2)) (nhdsWithin 0 {0}ᶜ) atTop :=
      (Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero).comp
        tendsto_two_mul_sq_nhdsWithin_zero
    have hneg : Tendsto (fun ε : ℝ ↦ -t ^ 2 / (2 * ε ^ 2)) (nhdsWithin 0 {0}ᶜ) atBot := by
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hdiv
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-t ^ 2 / (2 * ε ^ 2)))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.sub hexp

private lemma tendsto_sum_finset {α : Type*} {l : Filter ℝ} (s : Finset α)
    {f : α → ℝ → ℝ} {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (nhds (g a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Zero-width limit of the Mohimani smoothed $\ell_0$ penalty over $\varepsilon \to 0$
($\varepsilon \ne 0$): $\lim_{\varepsilon \to 0} \|\theta\|_\varepsilon = \|\theta\|_0$. -/
theorem tendsto_mohimaniPenalty_nhdsWithin_zero {ι : Type*} [Fintype ι]
    (θ : EuclideanSpace ℝ ι) :
    Tendsto (fun ε : ℝ ↦ mohimaniPenalty ε θ) (nhdsWithin 0 {0}ᶜ) (nhds (l0Norm θ : ℝ)) := by
  classical
  have hsum : (∑ i : ι, if θ i ≠ 0 then (1 : ℝ) else 0) = (l0Norm θ : ℝ) := by
    rw [l0Norm_def, Finset.sum_boole]
  rw [← hsum]
  simpa only [mohimaniPenalty_def] using
    tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_mohimaniTerm_nhdsWithin_zero (θ i)

/-- Right-hand zero-width limit
$\lim_{\varepsilon \to 0^+} \|\theta\|_\varepsilon = \|\theta\|_0$. -/
theorem tendsto_mohimaniPenalty_nhdsWithin_Ioi_zero {ι : Type*} [Fintype ι]
    (θ : EuclideanSpace ℝ ι) :
    Tendsto (fun ε : ℝ ↦ mohimaniPenalty ε θ) (nhdsWithin 0 (Ioi 0)) (nhds (l0Norm θ : ℝ)) :=
  (tendsto_mohimaniPenalty_nhdsWithin_zero θ).mono_left
    (nhdsWithin_mono 0 fun _ hε ↦ ne_of_gt hε)

end MohimaniPenalty

/-! ### 3. Schwarz BIC, Akaike AIC comparison, and hybrid regression BIC -/

section InformationCriteria

/-- Schwarz Bayesian Information Criterion $\mathrm{BIC} = \ln(n) d - 2 \log L$ for sample size $n$,
parameter count $d$, and log-likelihood $\log L$. -/
def schwarzBIC (n d : ℕ) (logL : ℝ) : ℝ :=
  Real.log (n : ℝ) * (d : ℝ) - 2 * logL

theorem schwarzBIC_def (n d : ℕ) (logL : ℝ) :
    schwarzBIC n d logL = Real.log (n : ℝ) * (d : ℝ) - 2 * logL := by rfl

/-- Akaike Information Criterion $\mathrm{AIC} = 2 d - 2 \log L$ for parameter count $d$ and
log-likelihood $\log L$. -/
def akaikeAIC (d : ℕ) (logL : ℝ) : ℝ :=
  2 * (d : ℝ) - 2 * logL

theorem akaikeAIC_def (d : ℕ) (logL : ℝ) :
    akaikeAIC d logL = 2 * (d : ℝ) - 2 * logL := by rfl

/-- Exact complexity-penalty difference between Schwarz BIC and Akaike AIC. -/
theorem schwarzBIC_sub_akaikeAIC (n d : ℕ) (logL : ℝ) :
    schwarzBIC n d logL - akaikeAIC d logL = (Real.log (n : ℝ) - 2) * (d : ℝ) := by
  rw [schwarzBIC_def, akaikeAIC_def]; ring

/-- For $n > 0$ and $d > 0$, Schwarz BIC imposes a strictly larger complexity penalty than Akaike
AIC if and only if $e^2 < n$. -/
theorem akaikeAIC_lt_schwarzBIC_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (logL : ℝ) :
    akaikeAIC d logL < schwarzBIC n d logL ↔ Real.exp 2 < (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← sub_pos, schwarzBIC_sub_akaikeAIC, mul_pos_iff_of_pos_right hdR, sub_pos,
    Real.lt_log_iff_exp_lt hnR]

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- For every sample size $n \ge 8$ and positive parameter count $d > 0$, Schwarz BIC strictly
exceeds Akaike AIC at the same log-likelihood. -/
theorem akaikeAIC_lt_schwarzBIC_of_eight_le {n d : ℕ} (hn : 8 ≤ n) (hd : 0 < d) (logL : ℝ) :
    akaikeAIC d logL < schwarzBIC n d logL := by
  rw [akaikeAIC_lt_schwarzBIC_iff (by omega) hd]
  exact exp_two_lt_eight.trans_le (by exact_mod_cast hn)

end InformationCriteria

section HybridBIC

variable {ι κ P : Type*} [Fintype κ] [Fintype P]
  (N : EuclideanSpace ℝ ι → EuclideanSpace ℝ P → EuclideanSpace ℝ κ)
  (D : Finset ι) (uhat : EuclideanSpace ℝ D)

/-- Hybrid regression Bayesian Information Criterion
$\mathrm{BIC}(\theta, u) = \ln(|D|) \|\theta\|_0 + |D| \ln \mathcal{L}_\lambda(\theta, u)$. -/
def hybridBIC (lam : ℝ) (θ : EuclideanSpace ℝ P) (u : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (D.card : ℝ) * (l0Norm θ : ℝ) +
    (D.card : ℝ) * Real.log (hybridLoss N D uhat lam θ u)

theorem hybridBIC_def (lam : ℝ) (θ : EuclideanSpace ℝ P) (u : EuclideanSpace ℝ ι) :
    hybridBIC N D uhat lam θ u =
      Real.log (D.card : ℝ) * (l0Norm θ : ℝ) +
        (D.card : ℝ) * Real.log (hybridLoss N D uhat lam θ u) := by rfl

/-- Exact algebraic equivalence between `hybridBIC` and `schwarzBIC` evaluated at
`approxLogLikelihood |D| (hybridLoss N D uhat lam θ u)`. -/
theorem hybridBIC_eq_schwarzBIC_approxLogLikelihood (lam : ℝ) (θ : EuclideanSpace ℝ P)
    (u : EuclideanSpace ℝ ι) :
    hybridBIC N D uhat lam θ u =
      schwarzBIC D.card (l0Norm θ)
        (approxLogLikelihood D.card (hybridLoss N D uhat lam θ u)) := by
  rw [hybridBIC_def, schwarzBIC_def, approxLogLikelihood_def]
  ring

/-- At fixed sparsity $\|\theta_1\|_0 = \|\theta_2\|_0$ and positive hybrid losses with $|D| > 0$,
comparing `hybridBIC` is equivalent to comparing the unpenalized `hybridLoss`. -/
theorem hybridBIC_le_iff_hybridLoss_le {lam : ℝ} (hD : 0 < D.card)
    {θ₁ θ₂ : EuclideanSpace ℝ P} {u₁ u₂ : EuclideanSpace ℝ ι}
    (hl0 : l0Norm θ₁ = l0Norm θ₂)
    (hL₁ : 0 < hybridLoss N D uhat lam θ₁ u₁)
    (hL₂ : 0 < hybridLoss N D uhat lam θ₂ u₂) :
    hybridBIC N D uhat lam θ₁ u₁ ≤ hybridBIC N D uhat lam θ₂ u₂ ↔
      hybridLoss N D uhat lam θ₁ u₁ ≤ hybridLoss N D uhat lam θ₂ u₂ := by
  have hDR : 0 < (D.card : ℝ) := Nat.cast_pos.mpr hD
  rw [hybridBIC_def, hybridBIC_def, hl0, add_le_add_iff_left, mul_le_mul_iff_right₀ hDR,
    Real.log_le_log_iff hL₁ hL₂]

/-- Strict fixed-sparsity comparison between `hybridBIC` and `hybridLoss`. -/
theorem hybridBIC_lt_iff_hybridLoss_lt {lam : ℝ} (hD : 0 < D.card)
    {θ₁ θ₂ : EuclideanSpace ℝ P} {u₁ u₂ : EuclideanSpace ℝ ι}
    (hl0 : l0Norm θ₁ = l0Norm θ₂)
    (hL₁ : 0 < hybridLoss N D uhat lam θ₁ u₁)
    (hL₂ : 0 < hybridLoss N D uhat lam θ₂ u₂) :
    hybridBIC N D uhat lam θ₁ u₁ < hybridBIC N D uhat lam θ₂ u₂ ↔
      hybridLoss N D uhat lam θ₁ u₁ < hybridLoss N D uhat lam θ₂ u₂ := by
  have hDR : 0 < (D.card : ℝ) := Nat.cast_pos.mpr hD
  rw [hybridBIC_def, hybridBIC_def, hl0, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hDR,
    Real.log_lt_log_iff hL₁ hL₂]

end HybridBIC

section SparsityStratifiedInf

/-- Every sparsity level $n \in \{0, \ldots, q\}$ is realized by a concrete parameter vector in
`EuclideanSpace ℝ (Fin q)`. -/
theorem exists_l0Norm_eq {q : ℕ} (n : Fin (q + 1)) :
    ∃ θ : EuclideanSpace ℝ (Fin q), l0Norm θ = n.1 := by
  let M : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.1 < n.1
  refine ⟨maskParam M (WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)), ?_⟩
  rw [l0Norm_maskParam_eq_card_of_forall_ne_zero fun _ _ ↦ one_ne_zero]
  have hbij : M.card = (Finset.range n.1).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h) ?_
    · rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, Nat.lt_of_lt_of_le hk (Nat.lt_succ_iff.mp n.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  simpa using hbij

/-- Sparsity-stratified infimum $B(n) = \inf_{(\theta, u) : \|\theta\|_0 = n} f(\theta, u)$ over
models with $n$ active library terms. -/
def sparsityStratifiedInf {U : Type*} {q : ℕ} (f : EuclideanSpace ℝ (Fin q) × U → ℝ)
    (n : Fin (q + 1)) : ℝ :=
  ⨅ x : {x : EuclideanSpace ℝ (Fin q) × U // l0Norm x.1 = n.1}, f x.1

theorem sparsityStratifiedInf_def {U : Type*} {q : ℕ} (f : EuclideanSpace ℝ (Fin q) × U → ℝ)
    (n : Fin (q + 1)) :
    sparsityStratifiedInf f n =
      ⨅ x : {x : EuclideanSpace ℝ (Fin q) × U // l0Norm x.1 = n.1}, f x.1 := by rfl

/-- Stratifying any bounded-below joint objective (such as `hybridBIC`) by parameter sparsity
$n = \|\theta\|_0 \in \{0, \ldots, q\}$ preserves the global infimum:
$\inf_{\theta, u} f(\theta, u) = \inf_{0 \le n \le q} B(n)$. -/
theorem iInf_eq_iInf_sparsityStratifiedInf {U : Type*} [Nonempty U] {q : ℕ}
    {f : EuclideanSpace ℝ (Fin q) × U → ℝ} (hbdd : BddBelow (range f)) :
    (⨅ x : EuclideanSpace ℝ (Fin q) × U, f x) =
      ⨅ n : Fin (q + 1), sparsityStratifiedInf f n := by
  have hne : ∀ n : Fin (q + 1),
      Nonempty {x : EuclideanSpace ℝ (Fin q) × U // l0Norm x.1 = n.1} := by
    intro n
    obtain ⟨θ, hθ⟩ := exists_l0Norm_eq n
    exact ⟨⟨(θ, Classical.arbitrary U), hθ⟩⟩
  have hbdd_n : ∀ n : Fin (q + 1),
      BddBelow (range fun x : {x : EuclideanSpace ℝ (Fin q) × U // l0Norm x.1 = n.1} ↦ f x.1) := by
    intro n
    obtain ⟨c, hc⟩ := hbdd
    exact ⟨c, by rintro _ ⟨x, rfl⟩; exact hc (mem_range_self x.1)⟩
  have hbdd_fin : BddBelow (range (sparsityStratifiedInf f)) :=
    (Set.finite_range (sparsityStratifiedInf f)).bddBelow
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    have := hne n
    rw [sparsityStratifiedInf_def]
    exact le_ciInf fun x ↦ ciInf_le hbdd x.1
  · refine le_ciInf fun x ↦ ?_
    let n : Fin (q + 1) :=
      ⟨l0Norm x.1, Nat.lt_succ_of_le ((l0Norm_le_card x.1).trans_eq (Fintype.card_fin q))⟩
    refine (ciInf_le hbdd_fin n).trans ?_
    rw [sparsityStratifiedInf_def]
    exact ciInf_le (hbdd_n n) ⟨x, rfl⟩

end SparsityStratifiedInf

/-! ### 4. Cross-validation hyperparameter selection -/

section CrossValidation

/-- Squared validation-set generalization misfit $\|\hat{u}_V - u|_V\|_2^2$ on held-out indices
$V$. -/
def validationMisfitSq {ι : Type*} (V : Finset ι) (uhatV : EuclideanSpace ℝ V)
    (u : EuclideanSpace ℝ ι) : ℝ :=
  ‖uhatV - obsRestrict V u‖ ^ 2

theorem validationMisfitSq_def {ι : Type*} (V : Finset ι) (uhatV : EuclideanSpace ℝ V)
    (u : EuclideanSpace ℝ ι) :
    validationMisfitSq V uhatV u = ‖uhatV - obsRestrict V u‖ ^ 2 := by rfl

/-- Coordinate sum-of-squares expansion $\sum_{i \in V} (\hat{u}_i - u_i)^2$ of the validation
misfit. -/
theorem validationMisfitSq_eq_sum {ι : Type*} (V : Finset ι) (uhatV : EuclideanSpace ℝ V)
    (u : EuclideanSpace ℝ ι) :
    validationMisfitSq V uhatV u = ∑ i : V, (uhatV i - u i.1) ^ 2 := by
  rw [validationMisfitSq_def, norm_sub_obsRestrict_sq]

/-- Nonnegativity of the squared validation misfit. -/
theorem validationMisfitSq_nonneg {ι : Type*} (V : Finset ι) (uhatV : EuclideanSpace ℝ V)
    (u : EuclideanSpace ℝ ι) :
    0 ≤ validationMisfitSq V uhatV u :=
  sq_nonneg _

/-- The squared validation misfit vanishes if and only if $u|_V = \hat{u}_V$. -/
theorem validationMisfitSq_eq_zero_iff {ι : Type*} (V : Finset ι) (uhatV : EuclideanSpace ℝ V)
    (u : EuclideanSpace ℝ ι) :
    validationMisfitSq V uhatV u = 0 ↔ obsRestrict V u = uhatV := by
  rw [validationMisfitSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- For disjoint training and validation index sets $D \cap V = \emptyset$, squared state-error
norms over $D \cup V$ decompose additively across $D$ and $V$. -/
theorem norm_obsRestrict_union_sq {ι : Type*} [DecidableEq ι] {D V : Finset ι}
    (hDV : Disjoint D V) (e : EuclideanSpace ℝ ι) :
    ‖obsRestrict (D ∪ V) e‖ ^ 2 = ‖obsRestrict D e‖ ^ 2 + ‖obsRestrict V e‖ ^ 2 := by
  rw [norm_obsRestrict_sq, norm_obsRestrict_sq, norm_obsRestrict_sq, Finset.sum_union hDV]

/-- Every nonempty finite hyperparameter grid $G \subseteq \mathbb{R} \times \mathbb{R}$ admits an
optimal regularization weight pair $(\lambda^*, R^*) \in G$ minimizing validation misfit for any
training-set solver `solveD`. -/
theorem exists_isMinOn_validationMisfitSq {ι : Type*} (V : Finset ι)
    (uhatV : EuclideanSpace ℝ V) (solveD : ℝ × ℝ → EuclideanSpace ℝ ι)
    {G : Finset (ℝ × ℝ)} (hG : G.Nonempty) :
    ∃ w ∈ G, IsMinOn (fun p ↦ validationMisfitSq V uhatV (solveD p)) (G : Set (ℝ × ℝ)) w := by
  obtain ⟨w, hw, hmin⟩ :=
    G.exists_min_image (fun p ↦ validationMisfitSq V uhatV (solveD p)) hG
  exact ⟨w, hw, fun p hp ↦ hmin p hp⟩

/-- Exponent grid $\{-3, \ldots, 3\} \times \{-4, \ldots, 0\}$ parametrizing the $7 \times 5$
logarithmic hyperparameter sweep. -/
def benchmarkExponentGrid : Finset (ℤ × ℤ) :=
  Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-4 : ℤ) 0

theorem benchmarkExponentGrid_def :
    benchmarkExponentGrid = Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-4 : ℤ) 0 := by rfl

/-- Logarithmic hyperparameter grid $\{ (10^i, 10^j) : i \in \{-3, \ldots, 3\},\,
j \in \{-4, \ldots, 0\} \}$ used in cross-validation. -/
def benchmarkHyperparamGrid : Finset (ℝ × ℝ) :=
  benchmarkExponentGrid.image fun ij : ℤ × ℤ ↦ ((10 : ℝ) ^ ij.1, (10 : ℝ) ^ ij.2)

theorem benchmarkHyperparamGrid_def :
    benchmarkHyperparamGrid =
      benchmarkExponentGrid.image fun ij : ℤ × ℤ ↦ ((10 : ℝ) ^ ij.1, (10 : ℝ) ^ ij.2) := by rfl

/-- The exponent grid $\{-3, \ldots, 3\} \times \{-4, \ldots, 0\}$ contains $7 \times 5 = 35$
pairs. -/
theorem card_benchmarkExponentGrid : benchmarkExponentGrid.card = 35 := by
  rw [benchmarkExponentGrid_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
  decide

/-- The logarithmic hyperparameter grid $\{(10^i, 10^j)\}$ contains 35 distinct positive weight
pairs. -/
theorem card_benchmarkHyperparamGrid : benchmarkHyperparamGrid.card = 35 := by
  rw [benchmarkHyperparamGrid_def, Finset.card_image_of_injective]
  · exact card_benchmarkExponentGrid
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (zpow_right_injective₀ (by norm_num) (by norm_num) h.1)
      (zpow_right_injective₀ (by norm_num) (by norm_num) h.2)

/-- The 35-model benchmark hyperparameter grid is nonempty. -/
theorem benchmarkHyperparamGrid_nonempty : benchmarkHyperparamGrid.Nonempty :=
  Finset.card_pos.mp (by rw [card_benchmarkHyperparamGrid]; omega)

end CrossValidation

end

end Papers.arxiv_2406_06707

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v1),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19389.BiasedGradient
public import Papers.arxiv_2407_19389.PartialAveraging

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Convergence Assumptions, Local Drift, and Gradient Discrepancy

Formalization of Assumptions 5.1–5.3 (`main/convergence.tex` Section 5, `\label{ass:l-smooth}`,
`\label{ass:variance}`, `\label{ass:mask_reduction}`) and the sharp repaired technical bounds
Lemmas C.3–C.4 (`appendix/proof.tex` Appendix C.2, `\label{lemma:2}`, `\label{lemma:3}`) for
FIARSE convergence analysis.

## Main declarations

- **Assumptions 5.1–5.3 (`main/convergence.tex` Section 5)**:
  `Papers.«arxiv-2407.19389».globalGrad`,
  `Papers.«arxiv-2407.19389».blockRestrict_globalGrad`,
  `Papers.«arxiv-2407.19389».IsMaskedLSmooth`,
  `Papers.«arxiv-2407.19389».IsBoundedBlockVariance`,
  `Papers.«arxiv-2407.19389».IsMaskedReductionAt`,
  `Papers.«arxiv-2407.19389».IsBlockMaskAligned`,
  `Papers.«arxiv-2407.19389».IsBlockGradConsistent`,
  `Papers.«arxiv-2407.19389».isBlockGradConsistent_of_eq_univ`.
- **Repaired Lemma C.3 (local drift, `\label{lemma:2}`, Eq. (28) `\label{eq:12}`)**:
  `Papers.«arxiv-2407.19389».localDriftSum_le`,
  `Papers.«arxiv-2407.19389».localDriftSum_le_cube`.
- **Repaired Lemma C.4 (gradient-estimation discrepancy, `\label{lemma:3}`, Eqs. (47)–(48)
  `\label{eq2:47}`, `\label{eq:27}`)**:
  `Papers.«arxiv-2407.19389».blockGradErrorVec`,
  `Papers.«arxiv-2407.19389».weighted_blockGradErrorVec_sq_sum_le`,
  `Papers.«arxiv-2407.19389».weighted_blockGradErrorVec_sq_sum_le_stepsize`.

## Source correspondence

Formalizes `main/convergence.tex` Section 5 (Assumption 5.1 `\label{ass:l-smooth}`,
Assumption 5.2 `\label{ass:variance}`, Assumption 5.3 `\label{ass:mask_reduction}`),
`appendix/proof.tex` Appendix C.2 (Lemma C.3 `\label{lemma:2}`, Eq. (28) `\label{eq:12}`;
Lemma C.4 `\label{lemma:3}`, Eqs. (47)–(48) `\label{eq2:47}`, `\label{eq:27}`), and
`appendix/proof.tex` Appendix C.3 Eq. (98) (`IsBlockGradConsistent`) of
`arXiv:2407.19389v1`.

Lemmas C.3–C.4 contain statement discrepancies in `arXiv:2407.19389v1`:
1. Lemma C.3 (`appendix/proof.tex` Appendix C.2, `\label{lemma:2}`, Eq. (28) `\label{eq:12}`)
   drops a factor of `K` when summing the unrolled geometric drift bound (`18 (K - 1) K (K + 1)
   η_l^2 ≤ 18 K^3 η_l^2` vs `36 K^2 η_l^2`); disproved at `K = 300` in
   `Papers/arxiv-2407.19389/LemmaCounterexamples.lean` and repaired in `localDriftSum_le` and
   `localDriftSum_le_cube`.
2. Lemma C.4 (`appendix/proof.tex` Appendix C.2, `\label{lemma:3}`, Eqs. (47)–(48)
   `\label{eq2:47}`, `\label{eq:27}`) inherits the missing `K` factor and additionally omits the
   block-gradient consistency equality `∇F^{[γ'_{j-1}:γ'_j]}(x_t) = |N_j|⁻¹ ∑_{i ∈ N_j}
   ∇F_i^{[γ'_{j-1}:γ'_j]}(x_t)` (`appendix/proof.tex` Appendix C.3 Eq. (98)) and nonemptiness
   of `N_j`; disproved in `Papers/arxiv-2407.19389/LemmaCounterexamples.lean` and repaired in
   `weighted_blockGradErrorVec_sq_sum_le_stepsize`.
See `README.md#formalization-notes`, `Papers/arxiv-2407.19389/LemmaCounterexamples.lean`, and
`Papers/arxiv-2407.19389/TheoremCounterexamplesAndWitness.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Global gradient operator and convergence assumptions -/

section Assumptions

/-- Average gradient `(Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, g i x` across all clients `i : κ`. -/
def globalGrad {κ ι : Type*} [Fintype κ]
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, g i x

/-- Definitional unfolding of `globalGrad`. -/
theorem globalGrad_def {κ ι : Type*} [Fintype κ]
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    globalGrad g x = (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, g i x := rfl

/-- On any block `B`, `blockRestrict B (globalGrad g x)` equals the average across all clients
`i : κ` of `blockRestrict B (g i x)`. -/
theorem blockRestrict_globalGrad {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (B : Finset ι) (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    blockRestrict B (globalGrad g x) =
      (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, blockRestrict B (g i x) := by
  ext j
  by_cases hj : j ∈ B
  · simp [globalGrad_def, hj, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [hj]

/-- Masked `L`-smoothness condition: `0 ≤ L` and for every client `i : κ`, the biased masked
gradient map `tcbGrad (g i) (M i) (θ i)` is globally `L`-Lipschitz on `EuclideanSpace ℝ ι`. -/
def IsMaskedLSmooth {κ ι : Type*} [Fintype ι]
    (L : ℝ) (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ) : Prop :=
  0 ≤ L ∧ ∀ i : κ, ∀ w v : EuclideanSpace ℝ ι,
    ‖tcbGrad (g i) (M i) (θ i) w - tcbGrad (g i) (M i) (θ i) v‖ ≤ L * ‖w - v‖

/-- Definitional unfolding of `IsMaskedLSmooth`. -/
theorem isMaskedLSmooth_def {κ ι : Type*} [Fintype ι]
    (L : ℝ) (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ) :
    IsMaskedLSmooth L g M θ =
      (0 ≤ L ∧ ∀ i : κ, ∀ w v : EuclideanSpace ℝ ι,
        ‖tcbGrad (g i) (M i) (θ i) w - tcbGrad (g i) (M i) (θ i) v‖ ≤ L * ‖w - v‖) := rfl

/-- Characterization of `IsMaskedLSmooth`. -/
@[simp, grind =]
theorem isMaskedLSmooth_iff {κ ι : Type*} [Fintype ι]
    {L : ℝ} {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} :
    IsMaskedLSmooth L g M θ ↔
      0 ≤ L ∧ ∀ i : κ, ∀ w v : EuclideanSpace ℝ ι,
        ‖tcbGrad (g i) (M i) (θ i) w - tcbGrad (g i) (M i) (θ i) v‖ ≤ L * ‖w - v‖ := Iff.rfl

/-- Bounded blockwise global variance condition: for every coordinate block `b ∈ s`, `0 ≤ σSq b`
and whenever `Nset b` is nonempty, the average squared norm of
`blockRestrict (B b) (g i w) - blockRestrict (B b) (globalGrad g w)` over `i ∈ Nset b` is bounded
above by `σSq b` for all `w`. -/
def IsBoundedBlockVariance {κ ι β : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σSq : β → ℝ) : Prop :=
  (∀ b ∈ s, 0 ≤ σSq b) ∧
    ∀ b ∈ s, (Nset b).Nonempty → ∀ w : EuclideanSpace ℝ ι,
      ((Nset b).card : ℝ)⁻¹ *
        ∑ i ∈ Nset b, ‖blockRestrict (B b) (g i w) - blockRestrict (B b) (globalGrad g w)‖ ^ 2 ≤
          σSq b

/-- Definitional unfolding of `IsBoundedBlockVariance`. -/
theorem isBoundedBlockVariance_def {κ ι β : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σSq : β → ℝ) :
    IsBoundedBlockVariance s B Nset g σSq =
      ((∀ b ∈ s, 0 ≤ σSq b) ∧
        ∀ b ∈ s, (Nset b).Nonempty → ∀ w : EuclideanSpace ℝ ι,
          ((Nset b).card : ℝ)⁻¹ *
            ∑ i ∈ Nset b,
              ‖blockRestrict (B b) (g i w) - blockRestrict (B b) (globalGrad g w)‖ ^ 2 ≤
            σSq b) := rfl

/-- Characterization of `IsBoundedBlockVariance`. -/
@[simp, grind =]
theorem isBoundedBlockVariance_iff {κ ι β : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {σSq : β → ℝ} :
    IsBoundedBlockVariance s B Nset g σSq ↔
      (∀ b ∈ s, 0 ≤ σSq b) ∧
        ∀ b ∈ s, (Nset b).Nonempty → ∀ w : EuclideanSpace ℝ ι,
          ((Nset b).card : ℝ)⁻¹ *
            ∑ i ∈ Nset b,
              ‖blockRestrict (B b) (g i w) - blockRestrict (B b) (globalGrad g w)‖ ^ 2 ≤
            σSq b := Iff.rfl

/-- Masked-reduction error condition at iterate `x`: `0 ≤ δSq < 1` and for every client `i : κ`,
the squared discrepancy `‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2` is at
most `δSq * ‖x‖ ^ 2`. -/
def IsMaskedReductionAt {κ ι : Type*} [Fintype ι]
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    (δSq : ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  0 ≤ δSq ∧ δSq < 1 ∧ ∀ i : κ,
    ‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤ δSq * ‖x‖ ^ 2

/-- Definitional unfolding of `IsMaskedReductionAt`. -/
theorem isMaskedReductionAt_def {κ ι : Type*} [Fintype ι]
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    (δSq : ℝ) (x : EuclideanSpace ℝ ι) :
    IsMaskedReductionAt g M θ δSq x =
      (0 ≤ δSq ∧ δSq < 1 ∧ ∀ i : κ,
        ‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤ δSq * ‖x‖ ^ 2) := rfl

/-- Characterization of `IsMaskedReductionAt`. -/
@[simp, grind =]
theorem isMaskedReductionAt_iff {κ ι : Type*} [Fintype ι]
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ}
    {δSq : ℝ} {x : EuclideanSpace ℝ ι} :
    IsMaskedReductionAt g M θ δSq x ↔
      0 ≤ δSq ∧ δSq < 1 ∧ ∀ i : κ,
        ‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤ δSq * ‖x‖ ^ 2 := Iff.rfl

/-- Block-mask alignment at point `x`: the blocks `{B b | b ∈ s}` form a pairwise disjoint cover
of `Finset.univ` such that on each block `B b` (`b ∈ s`), client `i`'s mask entry `M i x j`
equals `1` if `i ∈ Nset b` and `0` otherwise. -/
def IsBlockMaskAligned {κ ι β : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Prop :=
  s.biUnion B = Finset.univ ∧
    (s : Set β).Pairwise (Function.onFun Disjoint B) ∧
    ∀ b ∈ s, ∀ j ∈ B b, ∀ i : κ, M i x j =
      @ite ℝ (i ∈ Nset b) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `IsBlockMaskAligned`. -/
theorem isBlockMaskAligned_def {κ ι β : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    IsBlockMaskAligned s B Nset M x =
      (s.biUnion B = Finset.univ ∧
        (s : Set β).Pairwise (Function.onFun Disjoint B) ∧
        ∀ b ∈ s, ∀ j ∈ B b, ∀ i : κ, M i x j =
          @ite ℝ (i ∈ Nset b) (Classical.propDecidable _) 1 0) := rfl

/-- Characterization of `IsBlockMaskAligned`. -/
@[simp, grind =]
theorem isBlockMaskAligned_iff {κ ι β : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} :
    IsBlockMaskAligned s B Nset M x ↔
      s.biUnion B = Finset.univ ∧
        (s : Set β).Pairwise (Function.onFun Disjoint B) ∧
        ∀ b ∈ s, ∀ j ∈ B b, ∀ i : κ, M i x j =
          @ite ℝ (i ∈ Nset b) (Classical.propDecidable _) 1 0 := Iff.rfl

/-- Blockwise gradient averaging consistency at point `x`: on every active block `b ∈ s`,
`blockRestrict (B b) (globalGrad g x)` equals the average over the clients `i ∈ Nset b` holding
that block. -/
def IsBlockGradConsistent {κ ι β : Type*} [Fintype κ] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ b ∈ s,
    blockRestrict (B b) (globalGrad g x) =
      ((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, blockRestrict (B b) (g i x)

/-- Definitional unfolding of `IsBlockGradConsistent`. -/
theorem isBlockGradConsistent_def {κ ι β : Type*} [Fintype κ] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    IsBlockGradConsistent s B Nset g x =
      (∀ b ∈ s,
        blockRestrict (B b) (globalGrad g x) =
          ((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, blockRestrict (B b) (g i x)) := rfl

/-- Characterization of `IsBlockGradConsistent`. -/
@[simp, grind =]
theorem isBlockGradConsistent_iff {κ ι β : Type*} [Fintype κ] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} :
    IsBlockGradConsistent s B Nset g x ↔
      ∀ b ∈ s,
        blockRestrict (B b) (globalGrad g x) =
          ((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, blockRestrict (B b) (g i x) := Iff.rfl

/-- In the homogeneous case where `Nset b = Finset.univ` for all `b ∈ s`, block-gradient
consistency holds automatically. -/
theorem isBlockGradConsistent_of_eq_univ {κ ι β : Type*} [Fintype κ] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    (huniv : ∀ b ∈ s, Nset b = Finset.univ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    IsBlockGradConsistent s B Nset g x := by
  intro b hb
  rw [huniv b hb, Finset.card_univ, blockRestrict_globalGrad]

end Assumptions

/-! ### Elementary inner-product, norm, and exponential helpers -/

section Helpers

private lemma norm_sub_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {K : ℕ} (hK : 1 ≤ K) :
    ‖u - v‖ ^ 2 ≤ (1 + (K : ℝ)⁻¹) * ‖u‖ ^ 2 + (1 + (K : ℝ)) * ‖v‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hexp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hcs : -⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm u v)
  have hyoung : 2 * (‖u‖ * ‖v‖) ≤ (K : ℝ)⁻¹ * ‖u‖ ^ 2 + (K : ℝ) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (‖u‖ - (K : ℝ) * ‖v‖) ^ 2 := sq_nonneg _
    have hid : ((K : ℝ)⁻¹ * ‖u‖ ^ 2 + (K : ℝ) * ‖v‖ ^ 2) - 2 * (‖u‖ * ‖v‖) =
        (K : ℝ)⁻¹ * (‖u‖ - (K : ℝ) * ‖v‖) ^ 2 := by
      field_simp [hK_pos.ne']
      ring
    linarith [mul_nonneg (inv_nonneg.mpr hK_pos.le) hsq]
  linarith

private lemma norm_sum_four_sq_le {E : Type*} [NormedAddCommGroup E]
    (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have htri : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h4 : (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
      sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
  exact hsq.trans h4

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E]
    (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E]
    (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two a (-b)

private lemma norm_finsetSum_sq_le {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) (f : α → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  exact h1.trans sq_sum_le_card_mul_sum_sq

private lemma one_add_two_div_pow_le_nine {K m : ℕ} (hK : 1 ≤ K) (hm : m ≤ K) :
    (1 + 2 / (K : ℝ)) ^ m ≤ 9 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbase_ge : (1 : ℝ) ≤ 1 + 2 / (K : ℝ) := le_add_of_nonneg_right (by positivity)
  have hmono : (1 + 2 / (K : ℝ)) ^ m ≤ (1 + 2 / (K : ℝ)) ^ K :=
    pow_le_pow_right₀ hbase_ge hm
  have hexp_step : (1 + 2 / (K : ℝ)) ≤ Real.exp (2 / (K : ℝ)) := by
    linarith [Real.add_one_le_exp (2 / (K : ℝ))]
  have hexp_pow : (1 + 2 / (K : ℝ)) ^ K ≤ Real.exp 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hexp_step K
    have hmul : (Real.exp (2 / (K : ℝ))) ^ K = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hK_pos.ne']
    exact hpow.trans_eq hmul
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  exact hmono.trans (hexp_pow.trans hexp2)

/-- Under block-mask alignment, every mask entry satisfies `|M i x j| ≤ 1`. -/
theorem mask_block_abs_le_one {κ ι β : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (halign : IsBlockMaskAligned s B Nset M x) (i : κ) (j : ι) :
    |M i x j| ≤ 1 := by
  classical
  have hj_univ : j ∈ s.biUnion B := halign.1 ▸ Finset.mem_univ j
  obtain ⟨b, hb, hjb⟩ := Finset.mem_biUnion.mp hj_univ
  have hM : M i x j = @ite ℝ (i ∈ Nset b) (Classical.propDecidable _) 1 0 :=
    halign.2.2 b hb j hjb i
  change |M i x j| ≤ 1
  rw [hM]
  split_ifs <;> norm_num

/-- On block `B b`, masking a vector `v` by `M i x` acts as identity when `i ∈ Nset b`. -/
theorem blockRestrict_hadamard_mask_of_mem {κ ι β : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (halign : IsBlockMaskAligned s B Nset M x) {b : β} (hb : b ∈ s) {i : κ} (hi : i ∈ Nset b)
    (v : EuclideanSpace ℝ ι) :
    blockRestrict (B b) (hadamard v (M i x)) = blockRestrict (B b) v := by
  ext j
  by_cases hj : j ∈ B b
  · have hM : M i x j = 1 := by
      have h1 := halign.2.2 b hb j hj i
      rw [h1]
      exact @ite_eq_left_iff _ (i ∈ Nset b) (Classical.propDecidable _) 1 0 |>.mpr
        fun hnot ↦ False.elim (hnot hi)
    simp [hj, hM]
  · simp [hj]

/-- On block `B b`, masking a vector `v` by `M i x` vanishes when `i ∉ Nset b`. -/
theorem blockRestrict_hadamard_mask_of_notMem {κ ι β : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (halign : IsBlockMaskAligned s B Nset M x) {b : β} (hb : b ∈ s) {i : κ} (hi : i ∉ Nset b)
    (v : EuclideanSpace ℝ ι) :
    blockRestrict (B b) (hadamard v (M i x)) = 0 := by
  ext j
  by_cases hj : j ∈ B b
  · have hM : M i x j = 0 := by
      have h1 := halign.2.2 b hb j hj i
      rw [h1]
      exact @ite_eq_right_iff _ (i ∈ Nset b) (Classical.propDecidable _) 1 0 |>.mpr
        fun hmem ↦ False.elim (hi hmem)
    simp [hj, hM]
  · simp [hj]

private lemma sum_norm_hadamard_grad_diff_le_sigmaSq {κ ι β : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {σSq : β → ℝ} {x : EuclideanSpace ℝ ι}
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (halign : IsBlockMaskAligned s B Nset M x) :
    (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2 ≤
      ∑ b ∈ s, σSq b := by
  classical
  have hblock_term : ∀ i : κ,
      ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2 =
        ∑ b ∈ s, if i ∈ Nset b then
          ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2
        else 0 := by
    intro i
    rw [norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [blockRestrict_sub]
    by_cases hi : i ∈ Nset b
    · simp [hi, blockRestrict_hadamard_mask_of_mem halign hb hi]
    · simp [hi, blockRestrict_hadamard_mask_of_notMem halign hb hi]
  simp_rw [hblock_term]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hfilt : (∑ i : κ, if i ∈ Nset b then
      ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 else 0) =
      ∑ i ∈ Nset b, ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  rw [hfilt]
  by_cases hne : (Nset b).Nonempty
  · have hcard_pos : (0 : ℝ) < ((Nset b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcard_le : ((Nset b).card : ℝ) ≤ (Fintype.card κ : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Nset b))
    have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := hcard_pos.trans_le hcard_le
    have hratio_le : ((Nset b).card : ℝ) / (Fintype.card κ : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr hcard_le
    have hvar_b := hvar.2 b hb hne x
    have hmul_eq :
        (Fintype.card κ : ℝ)⁻¹ *
          ∑ i ∈ Nset b,
            ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 =
          (((Nset b).card : ℝ) / (Fintype.card κ : ℝ)) *
            (((Nset b).card : ℝ)⁻¹ *
              ∑ i ∈ Nset b,
                ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2) := by
      field_simp [hN_pos.ne', hcard_pos.ne']
    rw [hmul_eq]
    calc (((Nset b).card : ℝ) / (Fintype.card κ : ℝ)) *
            (((Nset b).card : ℝ)⁻¹ *
              ∑ i ∈ Nset b,
                ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2)
        ≤ 1 * σSq b := mul_le_mul hratio_le hvar_b (by positivity) zero_le_one
      _ = σSq b := one_mul _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsig : 0 ≤ σSq b := hvar.1 b hb
    simpa [hne] using hsig

end Helpers

/-! ### Local client drift bound -/

section Lemma2

private lemma localDriftStep_rec {ι : Type*} [Fintype ι] {K : ℕ}
    {L ηl δSq : ℝ} (hK : 1 ≤ K)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : ℝ}
    {x : EuclideanSpace ℝ ι} (hM_abs : ∀ j : ι, |M x j| ≤ 1)
    (hsmooth : ∀ w v : EuclideanSpace ℝ ι,
      ‖tcbGrad g M θ w - tcbGrad g M θ v‖ ≤ L * ‖w - v‖)
    (hred : ‖hadamard (g x) (M x) - tcbGrad g M θ x‖ ^ 2 ≤ δSq * ‖x‖ ^ 2)
    (gGlobal : EuclideanSpace ℝ ι)
    (hstep : 4 * (1 + (K : ℝ)) * ηl ^ 2 * L ^ 2 ≤ (K : ℝ)⁻¹)
    (k : ℕ) :
    ‖localUpdateSeq g M θ ηl x (k + 1) - x‖ ^ 2 ≤
      (1 + 2 / (K : ℝ)) * ‖localUpdateSeq g M θ ηl x k - x‖ ^ 2 +
        4 * (1 + (K : ℝ)) * ηl ^ 2 *
          (δSq * ‖x‖ ^ 2 + ‖hadamard (g x) (M x) - hadamard gGlobal (M x)‖ ^ 2 +
            ‖gGlobal‖ ^ 2) := by
  let xk := localUpdateSeq g M θ ηl x k
  let gk := tcbGrad g M θ xk
  have hsub : localUpdateSeq g M θ ηl x (k + 1) - x = (xk - x) - ηl • gk := by
    rw [localUpdateSeq_succ]
    abel
  rw [hsub]
  have hyoung := norm_sub_sq_le_young (xk - x) (ηl • gk) hK
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hyoung
  have hdec : gk =
      (gk - tcbGrad g M θ x) +
        (tcbGrad g M θ x - hadamard (g x) (M x)) +
        (hadamard (g x) (M x) - hadamard gGlobal (M x)) +
        hadamard gGlobal (M x) := by
    abel
  have hfour := norm_sum_four_sq_le
    (gk - tcbGrad g M θ x)
    (tcbGrad g M θ x - hadamard (g x) (M x))
    (hadamard (g x) (M x) - hadamard gGlobal (M x))
    (hadamard gGlobal (M x))
  rw [← hdec] at hfour
  have ht1 : ‖gk - tcbGrad g M θ x‖ ^ 2 ≤ L ^ 2 * ‖xk - x‖ ^ 2 := by
    have h1 := hsmooth xk x
    have h2 : ‖gk - tcbGrad g M θ x‖ ^ 2 ≤ (L * ‖xk - x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [mul_pow] using h2
  have ht2 : ‖tcbGrad g M θ x - hadamard (g x) (M x)‖ ^ 2 ≤ δSq * ‖x‖ ^ 2 := by
    simpa [norm_sub_rev] using hred
  have ht4 : ‖hadamard gGlobal (M x)‖ ^ 2 ≤ ‖gGlobal‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_hadamard_le_of_abs_le_one gGlobal (M x) hM_abs) 2
  have hgk_bound : ‖gk‖ ^ 2 ≤
      4 * L ^ 2 * ‖xk - x‖ ^ 2 +
        4 * (δSq * ‖x‖ ^ 2 + ‖hadamard (g x) (M x) - hadamard gGlobal (M x)‖ ^ 2 +
          ‖gGlobal‖ ^ 2) := by
    linarith
  have hcoef_nonneg : 0 ≤ (1 + (K : ℝ)) * ηl ^ 2 := by positivity
  have hterm2 :
      (1 + (K : ℝ)) * (ηl ^ 2 * ‖gk‖ ^ 2) ≤
        (4 * (1 + (K : ℝ)) * ηl ^ 2 * L ^ 2) * ‖xk - x‖ ^ 2 +
          4 * (1 + (K : ℝ)) * ηl ^ 2 *
            (δSq * ‖x‖ ^ 2 + ‖hadamard (g x) (M x) - hadamard gGlobal (M x)‖ ^ 2 +
              ‖gGlobal‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hgk_bound hcoef_nonneg
    linarith
  have ha_step : (4 * (1 + (K : ℝ)) * ηl ^ 2 * L ^ 2) * ‖xk - x‖ ^ 2 ≤
      (K : ℝ)⁻¹ * ‖xk - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
  have hK_inv : (K : ℝ)⁻¹ + (K : ℝ)⁻¹ = 2 / (K : ℝ) := by ring
  have h1 := hyoung.trans (add_le_add_right hterm2 ((1 + (K : ℝ)⁻¹) * ‖xk - x‖ ^ 2))
  calc ‖xk - x - ηl • gk‖ ^ 2
      ≤ (1 + (K : ℝ)⁻¹) * ‖xk - x‖ ^ 2 +
          ((4 * (1 + (K : ℝ)) * ηl ^ 2 * L ^ 2) * ‖xk - x‖ ^ 2 +
            4 * (1 + (K : ℝ)) * ηl ^ 2 *
              (δSq * ‖x‖ ^ 2 + ‖hadamard (g x) (M x) - hadamard gGlobal (M x)‖ ^ 2 +
                ‖gGlobal‖ ^ 2)) := h1
    _ ≤ (1 + (K : ℝ)⁻¹) * ‖xk - x‖ ^ 2 +
          ((K : ℝ)⁻¹ * ‖xk - x‖ ^ 2 +
            4 * (1 + (K : ℝ)) * ηl ^ 2 *
              (δSq * ‖x‖ ^ 2 + ‖hadamard (g x) (M x) - hadamard gGlobal (M x)‖ ^ 2 +
                ‖gGlobal‖ ^ 2)) :=
        add_le_add_right (add_le_add_left ha_step _) _
    _ = (1 + 2 / (K : ℝ)) * ‖localUpdateSeq g M θ ηl x k - x‖ ^ 2 +
          4 * (1 + (K : ℝ)) * ηl ^ 2 *
            (δSq * ‖x‖ ^ 2 + ‖hadamard (g x) (M x) - hadamard gGlobal (M x)‖ ^ 2 +
              ‖gGlobal‖ ^ 2) := by
        dsimp only [xk]
        rw [← hK_inv]
        ring

private lemma seq_le_of_rec {K : ℕ} (hK : 1 ≤ K) (B : ℝ) (hB : 0 ≤ B)
    (a : ℕ → ℝ) (ha0 : a 0 = 0)
    (hrec : ∀ k, a (k + 1) ≤ (1 + 2 / (K : ℝ)) * a k + B) :
    ∀ k ≤ K, a k ≤ 9 * (k : ℝ) * B := by
  have hgeom : ∀ k, a k ≤ B * ∑ m ∈ Finset.range k, (1 + 2 / (K : ℝ)) ^ m := by
    intro k
    induction k with
    | zero => simp [ha0]
    | succ k ih =>
        have hstep := hrec k
        have hmul := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + 2 / (K : ℝ))
        have hsum_eq :
            (1 + 2 / (K : ℝ)) * (B * ∑ m ∈ Finset.range k, (1 + 2 / (K : ℝ)) ^ m) + B =
              B * ∑ m ∈ Finset.range (k + 1), (1 + 2 / (K : ℝ)) ^ m := by
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, Finset.mul_sum]
          have hpow : ∀ m ∈ Finset.range k,
              (1 + 2 / (K : ℝ)) * (B * (1 + 2 / (K : ℝ)) ^ m) =
                B * (1 + 2 / (K : ℝ)) ^ (m + 1) := fun m _ ↦ by
            rw [pow_succ']
            ring
          rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
          ring
        linarith
  intro k hk
  refine (hgeom k).trans ?_
  have hsum_le : ∑ m ∈ Finset.range k, (1 + 2 / (K : ℝ)) ^ m ≤ 9 * (k : ℝ) := by
    calc ∑ m ∈ Finset.range k, (1 + 2 / (K : ℝ)) ^ m
        ≤ ∑ _m ∈ Finset.range k, (9 : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          exact one_add_two_div_pow_le_nine hK ((Finset.mem_range.mp hm).le.trans hk)
      _ = 9 * (k : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le hB
  linarith

private lemma sum_range_nat_cast_eq (K : ℕ) :
    2 * (∑ k ∈ Finset.range K, (k : ℝ)) = ((K : ℝ) - 1) * (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- Cumulative local client drift bound: under `IsMaskedLSmooth`, `IsBoundedBlockVariance`,
`IsMaskedReductionAt`, and `IsBlockMaskAligned` at `x`, if `1 ≤ K`, `0 < L`, and
`0 ≤ ηl ≤ 1 / (2 * L * Real.sqrt (K * (K + 1)))`, then the client-averaged sum of squared local
drifts over `k ∈ Finset.range K` is at most
`18 * ((K : ℝ) - 1) * K * (K + 1) * ηl ^ 2 * (δSq * ‖x‖ ^ 2 + ∑ b ∈ s, σSq b +
‖globalGrad g x‖ ^ 2)`. -/
theorem localDriftSum_le {κ ι β : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {K : ℕ} {L ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hK : 1 ≤ K) (hL : 0 < L) (hηl_nonneg : 0 ≤ ηl)
    (hηl : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x) :
    (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, ∑ k ∈ Finset.range K,
          ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 ≤
      18 * ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) * ηl ^ 2 *
        (δSq * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKK1_pos : (0 : ℝ) < (K : ℝ) * ((K : ℝ) + 1) := by positivity
  have hstep : 4 * (1 + (K : ℝ)) * ηl ^ 2 * L ^ 2 ≤ (K : ℝ)⁻¹ := by
    have hsq : ηl ^ 2 ≤ (1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)))) ^ 2 :=
      pow_le_pow_left₀ hηl_nonneg hηl 2
    have hsqrt_sq : (Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))) ^ 2 = (K : ℝ) * ((K : ℝ) + 1) :=
      Real.sq_sqrt hKK1_pos.le
    have hrhs_eq :
        (1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)))) ^ 2 =
          (4 * L ^ 2 * ((K : ℝ) * ((K : ℝ) + 1)))⁻¹ := by
      rw [one_div, inv_pow, mul_pow, mul_pow, hsqrt_sq]
      ring
    rw [hrhs_eq] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * (1 + (K : ℝ)) * L ^ 2)
    have hid : 4 * (1 + (K : ℝ)) * L ^ 2 * (4 * L ^ 2 * ((K : ℝ) * ((K : ℝ) + 1)))⁻¹ =
        (K : ℝ)⁻¹ := by
      field_simp [hL.ne', hK_pos.ne']
      ring
    linarith
  have hclient : ∀ i : κ,
      ∑ k ∈ Finset.range K, ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 ≤
        18 * ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) * ηl ^ 2 *
          (δSq * ‖x‖ ^ 2 +
            ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2 +
            ‖globalGrad g x‖ ^ 2) := by
    intro i
    let Ci : ℝ :=
      δSq * ‖x‖ ^ 2 +
        ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2 +
        ‖globalGrad g x‖ ^ 2
    have hCi : 0 ≤ Ci := by
      have := hred.1
      positivity
    have hrec : ∀ k,
        ‖localUpdateSeq (g i) (M i) (θ i) ηl x (k + 1) - x‖ ^ 2 ≤
          (1 + 2 / (K : ℝ)) * ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 +
            4 * (1 + (K : ℝ)) * ηl ^ 2 * Ci := fun k ↦
      localDriftStep_rec hK (mask_block_abs_le_one halign i) (hsmooth.2 i)
        (hred.2.2 i) (globalGrad g x) hstep k
    have ha0 : ‖localUpdateSeq (g i) (M i) (θ i) ηl x 0 - x‖ ^ 2 = 0 := by
      simp
    have hpoint := seq_le_of_rec hK (4 * (1 + (K : ℝ)) * ηl ^ 2 * Ci)
      (by positivity) (fun k ↦ ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2)
      ha0 hrec
    have hsum :
        ∑ k ∈ Finset.range K, ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 ≤
          ∑ k ∈ Finset.range K, 9 * (k : ℝ) * (4 * (1 + (K : ℝ)) * ηl ^ 2 * Ci) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact hpoint k (Finset.mem_range.mp hk).le
    refine hsum.trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hkk := sum_range_nat_cast_eq K
    calc (9 * ∑ k ∈ Finset.range K, (k : ℝ)) * (4 * (1 + (K : ℝ)) * ηl ^ 2 * Ci)
        = 18 * (2 * ∑ k ∈ Finset.range K, (k : ℝ)) * ((K : ℝ) + 1) * ηl ^ 2 * Ci := by ring
      _ = 18 * (((K : ℝ) - 1) * (K : ℝ)) * ((K : ℝ) + 1) * ηl ^ 2 * Ci := by rw [hkk]
      _ = _ := by ring
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg :
      (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, ∑ k ∈ Finset.range K,
          ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 ≤
      18 * ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) * ηl ^ 2 *
        (δSq * ‖x‖ ^ 2 +
          ((Fintype.card κ : ℝ)⁻¹ *
            ∑ i : κ, ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2) +
          ‖globalGrad g x‖ ^ 2) := by
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset κ)) fun i _ ↦ hclient i
    have hmul := mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hN_pos.le)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at hmul
    refine hmul.trans_eq ?_
    have hinvN : (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ : ℝ) = 1 :=
      inv_mul_cancel₀ hN_pos.ne'
    calc (Fintype.card κ : ℝ)⁻¹ *
            (18 * ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) * ηl ^ 2 *
              ((Fintype.card κ : ℝ) * (δSq * ‖x‖ ^ 2) +
                ∑ i : κ, ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2 +
                (Fintype.card κ : ℝ) * ‖globalGrad g x‖ ^ 2))
        = 18 * ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) * ηl ^ 2 *
            (((Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ : ℝ)) * (δSq * ‖x‖ ^ 2) +
              (Fintype.card κ : ℝ)⁻¹ *
                ∑ i : κ, ‖hadamard (g i x) (M i x) - hadamard (globalGrad g x) (M i x)‖ ^ 2 +
              ((Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ : ℝ)) * ‖globalGrad g x‖ ^ 2) := by
          ring
      _ = _ := by rw [hinvN, one_mul, one_mul]
  refine havg.trans ?_
  have hvar_sum := sum_norm_hadamard_grad_diff_le_sigmaSq hvar halign
  have hK_m1_nonneg : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Cubic-horizon form of the cumulative local drift bound, bounding
`((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1)` by `(K : ℝ) ^ 3`. -/
theorem localDriftSum_le_cube {κ ι β : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {K : ℕ} {L ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hK : 1 ≤ K) (hL : 0 < L) (hηl_nonneg : 0 ≤ ηl)
    (hηl : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x) :
    (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, ∑ k ∈ Finset.range K,
          ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 ≤
      18 * (K : ℝ) ^ 3 * ηl ^ 2 *
        (δSq * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) := by
  refine (localDriftSum_le hK hL hηl_nonneg hηl hsmooth hvar hred halign).trans ?_
  have hKm1 : ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) ≤ (K : ℝ) ^ 3 := by
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have hC : 0 ≤ δSq * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2 := by
    have := hred.1
    have hsig : 0 ≤ ∑ b ∈ s, σSq b := Finset.sum_nonneg hvar.1
    positivity
  have hcoef :
      18 * ((K : ℝ) - 1) * (K : ℝ) * ((K : ℝ) + 1) * ηl ^ 2 ≤ 18 * (K : ℝ) ^ 3 * ηl ^ 2 := by
    nlinarith [sq_nonneg ηl]
  exact mul_le_mul_of_nonneg_right hcoef hC

end Lemma2

/-! ### Block gradient estimation discrepancy -/

section Lemma3

/-- Blockwise gradient estimation discrepancy vector between `blockRestrict B (globalGrad g x)`
and the average of `blockRestrict B (tcbGrad (g i) (M i) (θ i) (localUpdateSeq ... k))` over
`i ∈ Nset` and `k ∈ Finset.range K`. -/
def blockGradErrorVec {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (B : Finset ι) (Nset : Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    (K : ℕ) (ηl : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  blockRestrict B (globalGrad g x) -
    (((Nset.card : ℝ) * (K : ℝ))⁻¹) •
      ∑ i ∈ Nset, ∑ k ∈ Finset.range K,
        blockRestrict B (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))

/-- Definitional unfolding of `blockGradErrorVec`. -/
theorem blockGradErrorVec_def {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (B : Finset ι) (Nset : Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    (K : ℕ) (ηl : ℝ) (x : EuclideanSpace ℝ ι) :
    blockGradErrorVec B Nset g M θ K ηl x =
      blockRestrict B (globalGrad g x) -
        (((Nset.card : ℝ) * (K : ℝ))⁻¹) •
          ∑ i ∈ Nset, ∑ k ∈ Finset.range K,
            blockRestrict B
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)) := rfl

/-- Weighted squared block-gradient discrepancy bound: under `IsMaskedLSmooth`,
`IsBoundedBlockVariance`, `IsMaskedReductionAt`, `IsBlockMaskAligned`, `IsBlockGradConsistent`,
and nonempty client subsets `Nset b` for all `b ∈ s`, the inclusion-probability-weighted sum of
`‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2` is at most
`(2 * A + 36 * K ^ 2 * A * ηl ^ 2 * L ^ 2) * δSq * ‖x‖ ^ 2 +
36 * K ^ 2 * A * ηl ^ 2 * L ^ 2 * (∑ b ∈ s, σSq b + ‖globalGrad g x‖ ^ 2)`. -/
theorem weighted_blockGradErrorVec_sq_sum_le {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {A K : ℕ} {L ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hN : ∀ b ∈ s, (Nset b).Nonempty)
    (hK : 1 ≤ K) (hL : 0 < L) (hηl_nonneg : 0 ≤ ηl)
    (hηl : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x)
    (hcons : IsBlockGradConsistent s B Nset g x) :
    ∑ b ∈ s,
        (((Nat.choose (Fintype.card κ) A : ℝ) -
          (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
          (Nat.choose (Fintype.card κ) A : ℝ)) *
          ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 ≤
      (2 * (A : ℝ) + 36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2) * δSq * ‖x‖ ^ 2 +
        36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 *
          ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hblock_bound : ∀ b ∈ s,
      ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 ≤
        2 * ((Nset b).card : ℝ)⁻¹ *
            ∑ i ∈ Nset b,
              ‖blockRestrict (B b)
                (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 +
          2 * (((Nset b).card : ℝ) * (K : ℝ))⁻¹ *
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                  tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 := by
    intro b hb
    have hNb_pos : (0 : ℝ) < ((Nset b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hN b hb))
    let ghat : κ → EuclideanSpace ℝ ι := fun i ↦
      blockRestrict (B b) (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)
    let gtilde : κ → ℕ → EuclideanSpace ℝ ι := fun i k ↦
      blockRestrict (B b)
        (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
          tcbGrad (g i) (M i) (θ i) x)
    have herr_eq : blockGradErrorVec (B b) (Nset b) g M θ K ηl x =
        (((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, ghat i) -
          ((((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K, gtilde i k) := by
      rw [blockGradErrorVec_def, hcons b hb]
      have hsub1 : ∀ i ∈ Nset b, ghat i =
          blockRestrict (B b) (g i x) - blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x) := by
        intro i hi
        dsimp only [ghat]
        rw [blockRestrict_sub, blockRestrict_hadamard_mask_of_mem halign hb hi]
      have hconst_sum :
          ∑ i ∈ Nset b, ∑ _k ∈ Finset.range K, blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x) =
            (K : ℝ) • ∑ i ∈ Nset b, blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x) := by
        simp only [Finset.sum_const, Finset.card_range, ← Finset.smul_sum]
        rw [← Nat.cast_smul_eq_nsmul ℝ K]
      have hterm1 :
          ((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, ghat i =
            ((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, blockRestrict (B b) (g i x) -
              ((Nset b).card : ℝ)⁻¹ •
                ∑ i ∈ Nset b, blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x) := by
        rw [Finset.sum_congr rfl hsub1, Finset.sum_sub_distrib, smul_sub]
      have hterm2 :
          (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
              ∑ i ∈ Nset b, ∑ k ∈ Finset.range K, gtilde i k =
            (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
              ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)) -
              ((Nset b).card : ℝ)⁻¹ •
                ∑ i ∈ Nset b, blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x) := by
        have hsub2 : ∀ i ∈ Nset b, ∑ k ∈ Finset.range K, gtilde i k =
            (∑ k ∈ Finset.range K, blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))) -
              ∑ _k ∈ Finset.range K, blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x) := by
          intro i _
          simp_rw [gtilde, blockRestrict_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl hsub2, Finset.sum_sub_distrib, smul_sub, hconst_sum, smul_smul]
        congr 2
        field_simp [hNb_pos.ne', hK_pos.ne']
      rw [hterm1, hterm2]
      abel
    rw [herr_eq]
    have h2 := norm_sub_sq_le_two
      (((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, ghat i)
      ((((Nset b).card : ℝ) * (K : ℝ))⁻¹ • ∑ i ∈ Nset b, ∑ k ∈ Finset.range K, gtilde i k)
    have hb1 :
        ‖((Nset b).card : ℝ)⁻¹ • ∑ i ∈ Nset b, ghat i‖ ^ 2 ≤
          ((Nset b).card : ℝ)⁻¹ * ∑ i ∈ Nset b, ‖ghat i‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNb_pos.le), mul_pow]
      have hcs := norm_finsetSum_sq_le (Nset b) ghat
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((Nset b).card : ℝ)⁻¹)
      refine hm.trans_eq ?_
      field_simp [hNb_pos.ne']
    have hb2 :
        ‖(((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K, gtilde i k‖ ^ 2 ≤
          (((Nset b).card : ℝ) * (K : ℝ))⁻¹ *
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K, ‖gtilde i k‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow]
      let p : Finset (κ × ℕ) := Nset b ×ˢ Finset.range K
      have hprod_sum : (∑ i ∈ Nset b, ∑ k ∈ Finset.range K, gtilde i k) =
          ∑ ik ∈ p, gtilde ik.1 ik.2 := (Finset.sum_product' (Nset b) (Finset.range K) gtilde).symm
      have hprod_sq : (∑ i ∈ Nset b, ∑ k ∈ Finset.range K, ‖gtilde i k‖ ^ 2) =
          ∑ ik ∈ p, ‖gtilde ik.1 ik.2‖ ^ 2 :=
        (Finset.sum_product' (Nset b) (Finset.range K) (fun i k ↦ ‖gtilde i k‖ ^ 2)).symm
      have hcard_p : (p.card : ℝ) = ((Nset b).card : ℝ) * (K : ℝ) := by
        simp [p, Finset.card_product]
      rw [hprod_sum, hprod_sq]
      have hcs := norm_finsetSum_sq_le p (fun ik ↦ gtilde ik.1 ik.2)
      rw [hcard_p] at hcs
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg (((Nset b).card : ℝ) * (K : ℝ))⁻¹)
      refine hm.trans_eq ?_
      field_simp [hNb_pos.ne', hK_pos.ne']
    linarith
  have hprob_bound : ∀ b ∈ s,
      (((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
        (Nat.choose (Fintype.card κ) A : ℝ)) * ((Nset b).card : ℝ)⁻¹ ≤
      (A : ℝ) / (Fintype.card κ : ℝ) := by
    intro b hb
    have hNb_pos : 1 ≤ (Nset b).card := Finset.card_pos.mpr (hN b hb)
    have hNb_le : (Nset b).card ≤ Fintype.card κ := Finset.card_le_univ (Nset b)
    have hlem := choose_sub_choose_div_le_div_of_le hA1 hAN hNb_pos hNb_le
    refine hlem.trans_eq' ?_
    ring
  have hprob_nonneg : ∀ b ∈ s,
      0 ≤ ((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
        (Nat.choose (Fintype.card κ) A : ℝ) := by
    intro b hb
    have hNb_pos : 1 ≤ (Nset b).card := Finset.card_pos.mpr (hN b hb)
    have hlb := div_le_choose_sub_choose_div hAN (c := (Nset b).card) hNb_pos
    exact (by positivity : (0 : ℝ) ≤ (A : ℝ) / (Fintype.card κ : ℝ)).trans hlb
  have hsum_step1 :
      ∑ b ∈ s,
          (((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (Nat.choose (Fintype.card κ) A : ℝ)) *
            ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 ≤
        (2 * (A : ℝ) / (Fintype.card κ : ℝ)) *
            ∑ b ∈ s, ∑ i ∈ Nset b,
              ‖blockRestrict (B b)
                (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 +
          (2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ))) *
            ∑ b ∈ s, ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                  tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 := by
    have h1 :
        ∑ b ∈ s,
            (((Nat.choose (Fintype.card κ) A : ℝ) -
              (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
              (Nat.choose (Fintype.card κ) A : ℝ)) *
              ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 ≤
          ∑ b ∈ s,
            ((2 * (A : ℝ) / (Fintype.card κ : ℝ)) *
                ∑ i ∈ Nset b,
                  ‖blockRestrict (B b)
                    (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 +
              (2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ))) *
                ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                      tcbGrad (g i) (M i) (θ i) x)‖ ^ 2) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hbb := hblock_bound b hb
      have hm1 := mul_le_mul_of_nonneg_left hbb (hprob_nonneg b hb)
      have hp := hprob_bound b hb
      have hsum_t1_nonneg : 0 ≤ ∑ i ∈ Nset b,
          ‖blockRestrict (B b) (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum_t2_nonneg : 0 ≤ ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
          ‖blockRestrict (B b)
            (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
              tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hinv_eq :
          (((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (Nat.choose (Fintype.card κ) A : ℝ)) *
            (2 * ((Nset b).card : ℝ)⁻¹) ≤ 2 * (A : ℝ) / (Fintype.card κ : ℝ) := by
        calc (((Nat.choose (Fintype.card κ) A : ℝ) -
              (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
              (Nat.choose (Fintype.card κ) A : ℝ)) *
              (2 * ((Nset b).card : ℝ)⁻¹)
            = 2 * ((((Nat.choose (Fintype.card κ) A : ℝ) -
                (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
                (Nat.choose (Fintype.card κ) A : ℝ)) *
                ((Nset b).card : ℝ)⁻¹) := by ring
          _ ≤ 2 * ((A : ℝ) / (Fintype.card κ : ℝ)) :=
              mul_le_mul_of_nonneg_left hp zero_le_two
          _ = 2 * (A : ℝ) / (Fintype.card κ : ℝ) := by ring
      have hinv_eq2 :
          (((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (Nat.choose (Fintype.card κ) A : ℝ)) *
            (2 * (((Nset b).card : ℝ) * (K : ℝ))⁻¹) ≤
            2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ)) := by
        have hid1 :
            (((Nat.choose (Fintype.card κ) A : ℝ) -
              (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
              (Nat.choose (Fintype.card κ) A : ℝ)) *
              (2 * (((Nset b).card : ℝ) * (K : ℝ))⁻¹) =
              ((((Nat.choose (Fintype.card κ) A : ℝ) -
                (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
                (Nat.choose (Fintype.card κ) A : ℝ)) *
                ((Nset b).card : ℝ)⁻¹) * (2 * (K : ℝ)⁻¹) := by
          ring
        have hid2 : 2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ)) =
            ((A : ℝ) / (Fintype.card κ : ℝ)) * (2 * (K : ℝ)⁻¹) := by
          ring
        rw [hid1, hid2]
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      calc _ ≤ _ := hm1
        _ ≤ _ := by
          have hc1 := mul_le_mul_of_nonneg_right hinv_eq hsum_t1_nonneg
          have hc2 := mul_le_mul_of_nonneg_right hinv_eq2 hsum_t2_nonneg
          linarith
    refine h1.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsub_t1 :
      ∑ b ∈ s, ∑ i ∈ Nset b,
          ‖blockRestrict (B b) (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 ≤
        ∑ i : κ, ‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2 := by
    have hsplit : ∀ b ∈ s,
        ∑ i ∈ Nset b,
            ‖blockRestrict (B b) (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 ≤
          ∑ i : κ,
            ‖blockRestrict (B b) (hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 :=
      fun b _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    refine (Finset.sum_le_sum hsplit).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1 _).symm
  have hsub_t2 :
      ∑ b ∈ s, ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
          ‖blockRestrict (B b)
            (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
              tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 ≤
        ∑ i : κ, ∑ k ∈ Finset.range K,
          ‖tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
            tcbGrad (g i) (M i) (θ i) x‖ ^ 2 := by
    have hsplit : ∀ b ∈ s,
        ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
            ‖blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 ≤
          ∑ i : κ, ∑ k ∈ Finset.range K,
            ‖blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 :=
      fun b _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (Finset.sum_le_sum hsplit).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1 _).symm
  have hred_sum :
      (2 * (A : ℝ) / (Fintype.card κ : ℝ)) *
          ∑ i : κ, ‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤
        2 * (A : ℝ) * δSq * ‖x‖ ^ 2 := by
    have hle : ∑ i : κ, ‖hadamard (g i x) (M i x) - tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤
        (Fintype.card κ : ℝ) * (δSq * ‖x‖ ^ 2) := by
      calc _ ≤ ∑ _i : κ, δSq * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hred.2.2 i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ 2 * (A : ℝ) / (Fintype.card κ : ℝ))
    refine hm.trans_eq ?_
    field_simp [hN_pos.ne']
  have hdrift_sum :
      (2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ))) *
          ∑ i : κ, ∑ k ∈ Finset.range K,
            ‖tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
              tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤
        36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 *
          (δSq * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) := by
    have hlip_sum :
        ∑ i : κ, ∑ k ∈ Finset.range K,
            ‖tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
              tcbGrad (g i) (M i) (θ i) x‖ ^ 2 ≤
          L ^ 2 *
            ∑ i : κ, ∑ k ∈ Finset.range K,
              ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := hsmooth.2 i (localUpdateSeq (g i) (M i) (θ i) ηl x k) x
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using h2
    have hlem2 := localDriftSum_le_cube hK hL hηl_nonneg hηl hsmooth hvar hred halign
    have hmul_lip := mul_le_mul_of_nonneg_left hlip_sum
      (by positivity : 0 ≤ 2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ)))
    have hrew :
        (2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ))) *
            (L ^ 2 * ∑ i : κ, ∑ k ∈ Finset.range K,
              ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2) =
          (2 * (A : ℝ) * L ^ 2 / (K : ℝ)) *
            ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∑ k ∈ Finset.range K,
              ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2) := by
      ring
    rw [hrew] at hmul_lip
    have hmul2 := mul_le_mul_of_nonneg_left hlem2
      (by positivity : 0 ≤ 2 * (A : ℝ) * L ^ 2 / (K : ℝ))
    refine (hmul_lip.trans hmul2).trans_eq ?_
    field_simp [hK_pos.ne']
    ring
  have h1 := mul_le_mul_of_nonneg_left hsub_t1
    (by positivity : 0 ≤ 2 * (A : ℝ) / (Fintype.card κ : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hsub_t2
    (by positivity : 0 ≤ 2 * (A : ℝ) / ((Fintype.card κ : ℝ) * (K : ℝ)))
  linarith

/-- Stepsize-absorbed weighted squared block-gradient discrepancy bound: assuming additionally
`ηl ≤ 1 / (6 * K * L * Real.sqrt A)`, so that `36 * K ^ 2 * A * ηl ^ 2 * L ^ 2 ≤ 1 ≤ 2 * A`, the
coefficient of `δSq * ‖x‖ ^ 2` simplifies to `4 * A`. -/
theorem weighted_blockGradErrorVec_sq_sum_le_stepsize {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {A K : ℕ} {L ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hN : ∀ b ∈ s, (Nset b).Nonempty)
    (hK : 1 ≤ K) (hL : 0 < L) (hηl_nonneg : 0 ≤ ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x)
    (hcons : IsBlockGradConsistent s B Nset g x) :
    ∑ b ∈ s,
        (((Nat.choose (Fintype.card κ) A : ℝ) -
          (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
          (Nat.choose (Fintype.card κ) A : ℝ)) *
          ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 ≤
      4 * (A : ℝ) * δSq * ‖x‖ ^ 2 +
        36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 *
          ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) := by
  have hbase := weighted_blockGradErrorVec_sq_sum_le hA1 hAN hN hK hL hηl_nonneg hηl1
    hsmooth hvar hred halign hcons
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h36 : 36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ hηl_nonneg hηl2 2
    have hsqA : (Real.sqrt (A : ℝ)) ^ 2 = (A : ℝ) := Real.sq_sqrt hA_pos.le
    have hrhs : (1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ))) ^ 2 =
        (36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2)⁻¹ := by
      rw [one_div, inv_pow, mul_pow, mul_pow, mul_pow, hsqA]
      ring
    rw [hrhs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2)
    have h36_id : 36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2 *
        (36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2)⁻¹ = 1 := by
      field_simp [hK_pos.ne', hA_pos.ne', hL.ne']
    linarith
  have hA_ge : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hcoef_le : (2 * (A : ℝ) + 36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2) ≤ 4 * (A : ℝ) := by
    linarith
  have hδ : 0 ≤ δSq * ‖x‖ ^ 2 := mul_nonneg hred.1 (sq_nonneg _)
  nlinarith

end Lemma3

end Papers.arxiv_2407_19389

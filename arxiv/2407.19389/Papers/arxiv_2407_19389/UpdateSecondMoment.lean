module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v3),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19389.ConvergenceLemmas

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Global Update Displacement and Second-Moment Bound

Formalization of the single-round FIARSE global update vector `roundUpdateVec` and the sharp
repaired second-moment bound Lemma C.5 (`appendix/proof.tex` Appendix C.2, `\label{lemma:4}`,
Eqs. (64)–(92)).

## Main declarations

- **Single-round update displacement**: `Papers.«arxiv-2407.19389».roundUpdateVec`,
  `Papers.«arxiv-2407.19389».roundUpdateVec_def`.
- **Repaired Lemma C.5 (`\label{lemma:4}`)**:
  `Papers.«arxiv-2407.19389».integral_norm_roundUpdateVec_sq_le`,
  `Papers.«arxiv-2407.19389».integral_norm_roundUpdateVec_sq_le_stepsize`.

## Source correspondence

Formalizes `appendix/proof.tex` Appendix C.2, Lemma C.5 (`\label{lemma:4}`, Eqs. (64)–(92),
including Eq. (64), `\label{eq2:69}`–`\label{eq2:70}` Eqs. (69)–(70), and
`\label{eq2:77}`–`\label{eq2:80}` Eqs. (77)–(80)) of `arXiv:2407.19389`
(`arXiv:2407.19389v3`). Lemma C.5's proof in `appendix/proof.tex:220-319` substitutes Lemma C.3's
drift bound (`appendix/proof.tex:315`, Eq. (92), writing `L` instead of `L^2` and omitting the
factor of `K` from Lemma C.3), so the un-repaired bound under `η_l ≤ 1 / (6 L √((K+1)A))` is
false (disproved in `Papers/arxiv-2407.19389/UpdateSecondMomentCounterexample.lean`). Using the
repaired Lemma C.3 bound (`18 (K - 1) K (K + 1) η_l^2 ≤ 18 K^3 η_l^2`) yields
`integral_norm_roundUpdateVec_sq_le` and `integral_norm_roundUpdateVec_sq_le_stepsize` under
`η_l ≤ 1 / (6 K L √A)`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Second moment of the global update displacement -/

section Lemma4

/-- Single-round global update displacement `-(ηs * ηl) • blockPartialAgg ...` for sampled
client subset `Aset : Finset κ` after `K` local steps from `x`. -/
def roundUpdateVec {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ) (Aset : Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    (K : ℕ) (ηs ηl : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -(ηs * ηl) • blockPartialAgg s B Nset Aset
    (fun i ↦ ∑ k ∈ Finset.range K,
      tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))

/-- Definitional unfolding of `roundUpdateVec`. -/
theorem roundUpdateVec_def {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ) (Aset : Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : κ → ℝ)
    (K : ℕ) (ηs ηl : ℝ) (x : EuclideanSpace ℝ ι) :
    roundUpdateVec s B Nset Aset g M θ K ηs ηl x =
      -(ηs * ηl) • blockPartialAgg s B Nset Aset
        (fun i ↦ ∑ k ∈ Finset.range K,
          tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)) := rfl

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

private lemma norm_finsetSum_sq_le {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) (f : α → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  exact h1.trans sq_sum_le_card_mul_sum_sq

private lemma blockRestrict_subsetAvg {κ ι : Type*} [DecidableEq ι]
    (B : Finset ι) (S : Finset κ) (v : κ → EuclideanSpace ℝ ι) :
    blockRestrict B (subsetAvg S v) = subsetAvg S (fun i ↦ blockRestrict B (v i)) := by
  rw [subsetAvg_def, subsetAvg_def]
  by_cases hS : S.card = 0
  · simp [hS]
  · simp only [hS, ↓reduceIte, blockRestrict_smul]
    congr 1
    ext j
    by_cases hj : j ∈ B
    · simp [hj, Finset.sum_apply]
    · simp [hj]

private lemma norm_sq_blockPartialAgg_eq {κ ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {s : Finset β} {B : β → Finset ι}
    (hcov : s.biUnion B = Finset.univ)
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (Nset : β → Finset κ) (Aset : Finset κ) (v : κ → EuclideanSpace ℝ ι) :
    ‖blockPartialAgg s B Nset Aset v‖ ^ 2 =
      ∑ b ∈ s, ‖subsetAvg (Aset ∩ Nset b) (fun i ↦ blockRestrict (B b) (v i))‖ ^ 2 := by
  classical
  rw [norm_sq_eq_sum_blockRestrict s B hcov hdisj]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h1 : blockRestrict (B b) (blockPartialAgg s B Nset Aset v) =
      blockRestrict (B b) (subsetAvg (Aset ∩ Nset b) v) := by
    ext j
    by_cases hj : j ∈ B b
    · rw [blockRestrict_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hj),
        blockPartialAgg_apply_of_mem hdisj Nset Aset v hb hj,
        blockRestrict_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hj)]
    · simp [hj]
  rw [h1, blockRestrict_subsetAvg]

/-- Second-moment bound on the single-round global update displacement under uniform
without-replacement `A`-subset sampling `uniformSubsetMeasure κ A`: assuming
`1 ≤ A ≤ Fintype.card κ`, `1 ≤ K`, `0 < L`,
`0 ≤ ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)))`, `IsMaskedLSmooth`,
`IsBoundedBlockVariance`, `IsMaskedReductionAt`, and `IsBlockMaskAligned` at `x`, the expected
squared norm `∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
∂(uniformSubsetMeasure κ A)` is at most
`4 * ηs ^ 2 * ηl ^ 2 * K ^ 2 * (A * (1 + 18 * K ^ 2 * ηl ^ 2 * L ^ 2) * δSq * ‖x‖ ^ 2 +
(1 + 18 * A * K ^ 2 * ηl ^ 2 * L ^ 2) * (∑ b ∈ s, σSq b + ‖globalGrad g x‖ ^ 2))`. -/
theorem integral_norm_roundUpdateVec_sq_le {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {A K : ℕ} {L ηs ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ)
    (hK : 1 ≤ K) (hL : 0 < L) (hηl_nonneg : 0 ≤ ηl)
    (hηl : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x) :
    ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
        ∂(uniformSubsetMeasure κ A) ≤
      4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
        ((A : ℝ) * (1 + 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) * δSq * ‖x‖ ^ 2 +
          (1 + 18 * (A : ℝ) * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) *
            ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2)) := by
  classical
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure κ A) :=
    isProbabilityMeasure_uniformSubsetMeasure hAN
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let v : κ → EuclideanSpace ℝ ι := fun i ↦
    ∑ k ∈ Finset.range K,
      tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)
  have hrewrite : ∀ Aset : Finset κ,
      ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2 =
        (ηs * ηl) ^ 2 *
          ∑ b ∈ s, ‖subsetAvg (Aset ∩ Nset b) (fun i ↦ blockRestrict (B b) (v i))‖ ^ 2 := by
    intro Aset
    rw [roundUpdateVec_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
      norm_sq_blockPartialAgg_eq halign.1 halign.2.1 Nset Aset v]
  simp_rw [hrewrite]
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum s fun _ _ ↦ Integrable.of_finite]
  have hblock_sm : ∀ b ∈ s,
      ∫ Aset, ‖subsetAvg (Aset ∩ Nset b) (fun i ↦ blockRestrict (B b) (v i))‖ ^ 2
          ∂(uniformSubsetMeasure κ A) ≤
        (((Nat.choose (Fintype.card κ) A : ℝ) -
          (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
          (Nat.choose (Fintype.card κ) A : ℝ)) *
          ((K : ℝ) * (((Nset b).card : ℝ)⁻¹ *
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2)) := by
    intro b _
    by_cases hne : (Nset b).Nonempty
    · have hNb_pos : (0 : ℝ) < ((Nset b).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hsec := integral_norm_subsetAvg_sq_le hne hAN (fun i ↦ blockRestrict (B b) (v i))
      have hv_bound : ∀ i ∈ Nset b,
          ‖blockRestrict (B b) (v i)‖ ^ 2 ≤
            (K : ℝ) * ∑ k ∈ Finset.range K,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2 := by
        intro i _
        have hbr : blockRestrict (B b) (v i) =
            ∑ k ∈ Finset.range K,
              blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)) := by
          ext j
          by_cases hj : j ∈ B b <;> simp [v, hj, Finset.sum_apply]
        rw [hbr]
        have hcs := norm_finsetSum_sq_le (Finset.range K)
          (fun k ↦ blockRestrict (B b)
            (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)))
        simpa [Finset.card_range] using hcs
      have hprob_nonneg :
          0 ≤ ((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (((Nset b).card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ)) := by
        have hlb := div_le_choose_sub_choose_div hAN (c := (Nset b).card)
          (Finset.card_pos.mpr hne)
        have h1 : 0 ≤ ((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (Nat.choose (Fintype.card κ) A : ℝ) :=
          (by positivity : (0 : ℝ) ≤ (A : ℝ) / (Fintype.card κ : ℝ)).trans hlb
        have heq :
            ((Nat.choose (Fintype.card κ) A : ℝ) -
              (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
              (((Nset b).card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ)) =
            (((Nat.choose (Fintype.card κ) A : ℝ) -
              (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
              (Nat.choose (Fintype.card κ) A : ℝ)) * ((Nset b).card : ℝ)⁻¹ := by ring
        rw [heq]
        exact mul_nonneg h1 (inv_nonneg.mpr hNb_pos.le)
      have hsum_v := Finset.sum_le_sum fun i hi ↦ hv_bound i hi
      rw [← Finset.mul_sum] at hsum_v
      refine hsec.trans ?_
      refine (mul_le_mul_of_nonneg_left hsum_v hprob_nonneg).trans_eq ?_
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hfour_term : ∀ b ∈ s, ∀ i ∈ Nset b, ∀ k ∈ Finset.range K,
      ‖blockRestrict (B b)
        (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2 ≤
        4 * ‖blockRestrict (B b)
            (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
              tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 +
          4 * ‖blockRestrict (B b)
            (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 +
          4 * ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
          4 * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
    intro b hb i hi k _
    let xik := localUpdateSeq (g i) (M i) (θ i) ηl x k
    have hsplit :
        blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) xik) =
          blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) xik - tcbGrad (g i) (M i) (θ i) x) +
            blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x)) +
            (blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)) +
            blockRestrict (B b) (globalGrad g x) := by
      rw [blockRestrict_sub, blockRestrict_sub,
        blockRestrict_hadamard_mask_of_mem halign hb hi]
      abel
    rw [hsplit]
    linarith [norm_sum_four_sq_le
      (blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) xik - tcbGrad (g i) (M i) (θ i) x))
      (blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x)))
      (blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x))
      (blockRestrict (B b) (globalGrad g x))]
  have hsum_inner :
      ∑ b ∈ s,
          ∫ Aset, ‖subsetAvg (Aset ∩ Nset b) (fun i ↦ blockRestrict (B b) (v i))‖ ^ 2
              ∂(uniformSubsetMeasure κ A) ≤
        4 * (K : ℝ) ^ 2 *
          ((A : ℝ) * (1 + 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) * δSq * ‖x‖ ^ 2 +
            (1 + 18 * (A : ℝ) * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) *
              ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2)) := by
    have h1 := Finset.sum_le_sum fun b hb ↦ hblock_sm b hb
    let pb : β → ℝ := fun b ↦
      ((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
        (Nat.choose (Fintype.card κ) A : ℝ)
    have hpb_nonneg : ∀ b ∈ s, 0 ≤ pb b := by
      intro b _
      by_cases hne : (Nset b).Nonempty
      · have hlb := div_le_choose_sub_choose_div hAN (c := (Nset b).card)
          (Finset.card_pos.mpr hne)
        exact (by positivity : (0 : ℝ) ≤ (A : ℝ) / (Fintype.card κ : ℝ)).trans hlb
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [pb, hne]
    have hpb_le_one : ∀ b ∈ s, pb b ≤ 1 := fun b _ ↦
      choose_sub_choose_div_le_one (Fintype.card κ) A (Nset b).card
    have hpb_div_le : ∀ b ∈ s, (Nset b).Nonempty →
        pb b * ((Nset b).card : ℝ)⁻¹ ≤ (A : ℝ) / (Fintype.card κ : ℝ) := by
      intro b _ hne
      have hNb_pos : 1 ≤ (Nset b).card := Finset.card_pos.mpr hne
      have hNb_le : (Nset b).card ≤ Fintype.card κ := Finset.card_le_univ (Nset b)
      have hlem := choose_sub_choose_div_le_div_of_le hA1 hAN hNb_pos hNb_le
      refine hlem.trans_eq' ?_
      dsimp only [pb]
      ring
    have hterm_expand : ∀ b ∈ s,
        pb b * ((K : ℝ) * (((Nset b).card : ℝ)⁻¹ *
          ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
            ‖blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2)) ≤
          4 * (K : ℝ) * (A : ℝ) / (Fintype.card κ : ℝ) *
              ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                ‖blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                    tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 +
            4 * (K : ℝ) ^ 2 * (A : ℝ) / (Fintype.card κ : ℝ) *
              ∑ i ∈ Nset b,
                ‖blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 +
            4 * (K : ℝ) ^ 2 * σSq b +
            4 * (K : ℝ) ^ 2 * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
      intro b hb
      by_cases hne : (Nset b).Nonempty
      · have hNb_pos : (0 : ℝ) < ((Nset b).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        have hsum4 :
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                ‖blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2 ≤
              4 * ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                      tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 +
                4 * (K : ℝ) * ∑ i ∈ Nset b,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 +
                4 * (K : ℝ) * ∑ i ∈ Nset b,
                  ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
                4 * (K : ℝ) * ((Nset b).card : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
          have hpt := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦
            hfour_term b hb i hi k hk
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
          have hc2 : ∑ i ∈ Nset b, ∑ _k ∈ Finset.range K,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 =
              (K : ℝ) * ∑ i ∈ Nset b,
                ‖blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 := by
            simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          have hc3 : ∑ i ∈ Nset b, ∑ _k ∈ Finset.range K,
              ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 =
              (K : ℝ) * ∑ i ∈ Nset b,
                ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
            simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          have hc4 : ∑ _i ∈ Nset b, ∑ _k ∈ Finset.range K,
              ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 =
              (K : ℝ) * ((Nset b).card : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
          rw [hc2, hc3, hc4] at hpt
          linarith
        have hcoef_nonneg : 0 ≤ pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹ :=
          mul_nonneg (mul_nonneg (hpb_nonneg b hb) hK_pos.le) (inv_nonneg.mpr hNb_pos.le)
        have hscaled := mul_le_mul_of_nonneg_left hsum4 hcoef_nonneg
        have hpb_div := hpb_div_le b hb hne
        have hpb1 := hpb_le_one b hb
        have ht1_nn : 0 ≤ ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
            ‖blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have ht2_nn : 0 ≤ ∑ i ∈ Nset b,
            ‖blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hvar_b := hvar.2 b hb hne x
        have hb1 :
            (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                (4 * ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                      tcbGrad (g i) (M i) (θ i) x)‖ ^ 2) ≤
              4 * (K : ℝ) * (A : ℝ) / (Fintype.card κ : ℝ) *
                ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                      tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 := by
          have hid :
              (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) * 4 =
                4 * (K : ℝ) * (pb b * ((Nset b).card : ℝ)⁻¹) := by ring
          have hm := mul_le_mul_of_nonneg_left hpb_div (by positivity : 0 ≤ 4 * (K : ℝ))
          calc _ = (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹ * 4) * _ := by ring
            _ ≤ (4 * (K : ℝ) * ((A : ℝ) / (Fintype.card κ : ℝ))) * _ :=
                mul_le_mul_of_nonneg_right (hid ▸ hm) ht1_nn
            _ = _ := by ring
        have hb2 :
            (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                (4 * (K : ℝ) * ∑ i ∈ Nset b,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2) ≤
              4 * (K : ℝ) ^ 2 * (A : ℝ) / (Fintype.card κ : ℝ) *
                ∑ i ∈ Nset b,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 := by
          have hid :
              (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) * (4 * (K : ℝ)) =
                4 * (K : ℝ) ^ 2 * (pb b * ((Nset b).card : ℝ)⁻¹) := by ring
          have hm := mul_le_mul_of_nonneg_left hpb_div (by positivity : 0 ≤ 4 * (K : ℝ) ^ 2)
          calc _ = (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹ * (4 * (K : ℝ))) * _ := by ring
            _ ≤ (4 * (K : ℝ) ^ 2 * ((A : ℝ) / (Fintype.card κ : ℝ))) * _ :=
                mul_le_mul_of_nonneg_right (hid ▸ hm) ht2_nn
            _ = _ := by ring
        have hb3 :
            (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                (4 * (K : ℝ) * ∑ i ∈ Nset b,
                  ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2) ≤
              4 * (K : ℝ) ^ 2 * σSq b := by
          have hid :
              (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                (4 * (K : ℝ) * ∑ i ∈ Nset b,
                  ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2) =
              4 * (K : ℝ) ^ 2 * pb b * (((Nset b).card : ℝ)⁻¹ *
                ∑ i ∈ Nset b,
                  ‖blockRestrict (B b) (g i x) - blockRestrict (B b) (globalGrad g x)‖ ^ 2) := by
            ring
          rw [hid]
          calc 4 * (K : ℝ) ^ 2 * pb b * _
              ≤ 4 * (K : ℝ) ^ 2 * 1 * σSq b := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hpb1 (by positivity))
                  hvar_b (by positivity) (by positivity)
            _ = 4 * (K : ℝ) ^ 2 * σSq b := by ring
        have hb4 :
            (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                (4 * (K : ℝ) * ((Nset b).card : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2) ≤
              4 * (K : ℝ) ^ 2 * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
          have hid :
              (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                (4 * (K : ℝ) * ((Nset b).card : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2) =
              4 * (K : ℝ) ^ 2 * pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
            field_simp [hNb_pos.ne']
          rw [hid]
          have hm : 4 * (K : ℝ) ^ 2 * pb b ≤ 4 * (K : ℝ) ^ 2 := by
            nlinarith [hpb1, sq_nonneg (K : ℝ)]
          exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
        calc pb b * ((K : ℝ) * (((Nset b).card : ℝ)⁻¹ *
              ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                ‖blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2))
            = (pb b * (K : ℝ) * ((Nset b).card : ℝ)⁻¹) *
                ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  ‖blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))‖ ^ 2 := by
              ring
          _ ≤ _ := hscaled
          _ ≤ _ := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero]
        have hsig : 0 ≤ 4 * (K : ℝ) ^ 2 * σSq b := mul_nonneg (by positivity) (hvar.1 b hb)
        positivity
    have h2 := Finset.sum_le_sum hterm_expand
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have hsum_s1 :
        ∑ b ∈ s, ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
            ‖blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                tcbGrad (g i) (M i) (θ i) x)‖ ^ 2 ≤
          L ^ 2 * ∑ i : κ, ∑ k ∈ Finset.range K,
            ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 := by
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
      refine (Finset.sum_le_sum hsplit).trans ?_
      rw [Finset.sum_comm]
      calc ∑ i : κ, ∑ b ∈ s, ∑ k ∈ Finset.range K, _
          = ∑ i : κ, ∑ k ∈ Finset.range K,
              ‖tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k) -
                tcbGrad (g i) (M i) (θ i) x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact (norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1 _).symm
        _ ≤ ∑ i : κ, ∑ k ∈ Finset.range K,
              L ^ 2 * ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := hsmooth.2 i (localUpdateSeq (g i) (M i) (θ i) ηl x k) x
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            simpa [mul_pow] using h2
        _ = L ^ 2 * ∑ i : κ, ∑ k ∈ Finset.range K,
              ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
    have hsum_s2 :
        ∑ b ∈ s, ∑ i ∈ Nset b,
            ‖blockRestrict (B b) (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 ≤
          (Fintype.card κ : ℝ) * (δSq * ‖x‖ ^ 2) := by
      have hsplit : ∀ b ∈ s,
          ∑ i ∈ Nset b,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 ≤
            ∑ i : κ,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2 :=
        fun b _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      refine (Finset.sum_le_sum hsplit).trans ?_
      rw [Finset.sum_comm]
      calc ∑ i : κ, ∑ b ∈ s,
              ‖blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x))‖ ^ 2
          = ∑ i : κ, ‖tcbGrad (g i) (M i) (θ i) x - hadamard (g i x) (M i x)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1 _).symm
        _ ≤ ∑ _i : κ, δSq * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa [norm_sub_rev] using hred.2.2 i
        _ = (Fintype.card κ : ℝ) * (δSq * ‖x‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_s4 :
        ∑ b ∈ s, ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 = ‖globalGrad g x‖ ^ 2 :=
      (norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1 _).symm
    have hlem2 := localDriftSum_le_cube hK hL hηl_nonneg hηl hsmooth hvar hred halign
    have hm1 := mul_le_mul_of_nonneg_left hsum_s1
      (by positivity : 0 ≤ 4 * (K : ℝ) * (A : ℝ) / (Fintype.card κ : ℝ))
    have hm1' :
        4 * (K : ℝ) * (A : ℝ) / (Fintype.card κ : ℝ) *
            (L ^ 2 * ∑ i : κ, ∑ k ∈ Finset.range K,
              ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2) ≤
          4 * (K : ℝ) * (A : ℝ) * L ^ 2 *
            (18 * (K : ℝ) ^ 3 * ηl ^ 2 *
              (δSq * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2)) := by
      have hid :
          4 * (K : ℝ) * (A : ℝ) / (Fintype.card κ : ℝ) *
              (L ^ 2 * ∑ i : κ, ∑ k ∈ Finset.range K,
                ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2) =
            (4 * (K : ℝ) * (A : ℝ) * L ^ 2) *
              ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ∑ k ∈ Finset.range K,
                ‖localUpdateSeq (g i) (M i) (θ i) ηl x k - x‖ ^ 2) := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hlem2 (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hsum_s2
      (by positivity : 0 ≤ 4 * (K : ℝ) ^ 2 * (A : ℝ) / (Fintype.card κ : ℝ))
    have hm2_eq :
        4 * (K : ℝ) ^ 2 * (A : ℝ) / (Fintype.card κ : ℝ) *
            ((Fintype.card κ : ℝ) * (δSq * ‖x‖ ^ 2)) =
          4 * (K : ℝ) ^ 2 * (A : ℝ) * δSq * ‖x‖ ^ 2 := by
      field_simp [hN_pos.ne']
    rw [hm2_eq] at hm2
    calc ∑ b ∈ s,
            ∫ Aset, ‖subsetAvg (Aset ∩ Nset b) (fun i ↦ blockRestrict (B b) (v i))‖ ^ 2
              ∂(uniformSubsetMeasure κ A)
        ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ 4 * (K : ℝ) * (A : ℝ) * L ^ 2 *
              (18 * (K : ℝ) ^ 3 * ηl ^ 2 *
                (δSq * ‖x‖ ^ 2 + (∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2)) +
            4 * (K : ℝ) ^ 2 * (A : ℝ) * δSq * ‖x‖ ^ 2 +
            4 * (K : ℝ) ^ 2 * ∑ b ∈ s, σSq b +
            4 * (K : ℝ) ^ 2 * ‖globalGrad g x‖ ^ 2 := by
          rw [hsum_s4]
          linarith [hm1, hm1', hm2]
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left hsum_inner (sq_nonneg (ηs * ηl))).trans_eq ?_
  ring

/-- Stepsize-absorbed second-moment bound on the single-round global update displacement:
assuming additionally `ηl ≤ 1 / (6 * K * L * Real.sqrt A)`, so that
`18 * A * K ^ 2 * ηl ^ 2 * L ^ 2 ≤ 1`, the expected squared norm under `uniformSubsetMeasure κ A`
is at most
`8 * ηs ^ 2 * ηl ^ 2 * K ^ 2 * (A * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b)`. -/
theorem integral_norm_roundUpdateVec_sq_le_stepsize {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {A K : ℕ} {L ηs ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ)
    (hK : 1 ≤ K) (hL : 0 < L) (hηl_nonneg : 0 ≤ ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x) :
    ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
        ∂(uniformSubsetMeasure κ A) ≤
      8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
        ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) := by
  have hbase := integral_norm_roundUpdateVec_sq_le (ηs := ηs) hA1 hAN hK hL hηl_nonneg hηl1
    hsmooth hvar hred halign
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h18A : 18 * (A : ℝ) * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ hηl_nonneg hηl2 2
    have hsqA : (Real.sqrt (A : ℝ)) ^ 2 = (A : ℝ) := Real.sq_sqrt hA_pos.le
    have hrhs : (1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ))) ^ 2 =
        (36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2)⁻¹ := by
      rw [one_div, inv_pow, mul_pow, mul_pow, mul_pow, hsqA]
      ring
    rw [hrhs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2)
    have h36 : 36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2 *
        (36 * (K : ℝ) ^ 2 * (A : ℝ) * L ^ 2)⁻¹ = 1 := by
      field_simp [hK_pos.ne', hA_pos.ne', hL.ne']
    linarith
  have hA_ge : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have h18 : 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 ≤ 1 := by
    have hm : 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 ≤
        18 * (A : ℝ) * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 := by
      have hpos_rest : 0 ≤ 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 := by positivity
      calc 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2
          = 1 * (18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) := by ring
        _ ≤ (A : ℝ) * (18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_right hA_ge hpos_rest
        _ = 18 * (A : ℝ) * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 := by ring
    exact hm.trans h18A
  have hδ : 0 ≤ (A : ℝ) * δSq * ‖x‖ ^ 2 :=
    mul_nonneg (mul_nonneg hA_pos.le hred.1) (sq_nonneg _)
  have hsig : 0 ≤ ∑ b ∈ s, σSq b := Finset.sum_nonneg hvar.1
  have hg : 0 ≤ ‖globalGrad g x‖ ^ 2 := sq_nonneg _
  have hinner :
      (A : ℝ) * (1 + 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) * δSq * ‖x‖ ^ 2 +
          (1 + 18 * (A : ℝ) * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) *
            ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2) ≤
        2 * ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) := by
    nlinarith
  refine hbase.trans ?_
  calc 4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * _
      ≤ 4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 *
          (2 * ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = _ := by ring

end Lemma4

end Papers.arxiv_2407_19389

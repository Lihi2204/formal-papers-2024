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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2407_19389.UpdateSecondMoment

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Non-Convex Convergence Rate of FIARSE

Formalization of the single-round expected descent bound (`appendix/proof.tex` Appendix C.3,
Eqs. (93)–(112)), multi-round stochastic trajectory over `Measure.pi`, and the repaired main
convergence theorem Theorem 5.4 (`main/convergence.tex` Section 5, `\label{theo:algo}`, Eq. (4)
`\label{eq:theorem_main}`). Corollary 5.5 and Remark 5.6 live in
`Papers/arxiv-2407.19389/ConvergenceCorollary.lean`.

## Main declarations

- **Single-round expected descent (`appendix/proof.tex` Appendix C.3, Eqs. (93)–(112))**:
  `Papers.«arxiv-2407.19389».integral_inner_globalGrad_roundUpdateVec_eq`,
  `Papers.«arxiv-2407.19389».expected_inner_globalGrad_roundUpdateVec_le`,
  `Papers.«arxiv-2407.19389».oneRound_objective_descent_le`.
- **Multi-round FIARSE stochastic trajectory (`main/algo.tex` Section 4.2, Algorithm 1
  `\label{algo}`)**:
  `Papers.«arxiv-2407.19389».fiarseTrajectory`,
  `Papers.«arxiv-2407.19389».fiarseTrajectory_zero`,
  `Papers.«arxiv-2407.19389».fiarseTrajectory_step`,
  `Papers.«arxiv-2407.19389».fiarseTrajectory_succ`,
  `Papers.«arxiv-2407.19389».fiarseTrajectory_indep_at`,
  `Papers.«arxiv-2407.19389».fiarseUniformRunMeasure`,
  `Papers.«arxiv-2407.19389».fiarseUniformRunMeasure_def`.
- **Repaired Theorem 5.4 (`main/convergence.tex` Section 5, `\label{theo:algo}`, Eq. (4)
  `\label{eq:theorem_main}`)**:
  `Papers.«arxiv-2407.19389».fiarse_nonconvex_convergence_avg`,
  `Papers.«arxiv-2407.19389».fiarse_nonconvex_convergence_min`.

## Source correspondence

Formalizes `main/convergence.tex` Section 5 (Theorem 5.4 `\label{theo:algo}`, Eq. (4)
`\label{eq:theorem_main}`) and `appendix/proof.tex` Appendix C.3 (Eqs. (93)–(112), including
`\label{eq:46}` Eq. (93), `\label{eq:54}` Eq. (103), `\label{eq:57}` Eq. (107),
`\label{eq:59}` Eq. (108), and `\label{eq:60}` Eq. (109)) of `arXiv:2407.19389`
(`arXiv:2407.19389v3`), along with the multi-round client sampling trajectory from
`main/algo.tex` Section 4.2 (Algorithm 1, `\label{algo}`).

Theorem 5.4 requires three repairs documented in `README.md#formalization-notes` and proved
false without repair in `Papers/arxiv-2407.19389/TheoremCounterexamplesAndWitness.lean`:
1. Block-averaging consistency (`IsBlockGradConsistent`) and nonemptiness `(Nset t x b).Nonempty`
   must hold on active blocks (`appendix/proof.tex:353`, Eq. (98); `appendix/proof.tex`
   Appendix C.1 Table 1 `\label{tab:client_set}` allows empty block client sets when
   `max_i γ_i < 1`).
2. Local stepsize bounds `η_l ≤ 1 / (6 L √((K+1)A))`, `η_s / (9 L)`, and `1 / (12 L √(KN))` must
   include the missing factor of `K` (and `A` in `η_s / (9 A K L)` from `appendix/proof.tex:384`,
   Eq. (109) `\label{eq:60}`), becoming
   `η_l ≤ min(1/(2L√(K(K+1))), 1/(6KL√A), η_s/(9AKL), 1/(12KL√N), A/(32KNLη_s))`.
3. Under `η_l = 1 / (K √T)` and `η_s = 1` in Corollary 5.5 (`ConvergenceCorollary.lean`), `K`
   cancels out of every repaired stepsize constraint, yielding a `K`-independent horizon threshold
   `T ≥ T₀(L, A, N)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Single-round expected inner product and descent bound -/

section OneRoundDescent

/-- Exact identity for the expected inner product between `globalGrad g x` and
`roundUpdateVec s B Nset Aset g M θ K ηs ηl x` under `uniformSubsetMeasure κ A`, when `A ≤
Fintype.card κ`, every block `b ∈ s` has nonempty client set `Nset b`, `1 ≤ K`, and
`IsBlockMaskAligned s B Nset M x` holds. -/
theorem integral_inner_globalGrad_roundUpdateVec_eq {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ}
    {A K : ℕ} {ηs ηl : ℝ} {x : EuclideanSpace ℝ ι}
    (hAN : A ≤ Fintype.card κ) (hN : ∀ b ∈ s, (Nset b).Nonempty)
    (hK : 1 ≤ K) (halign : IsBlockMaskAligned s B Nset M x) :
    ∫ Aset, ⟪globalGrad g x, roundUpdateVec s B Nset Aset g M θ K ηs ηl x⟫
        ∂(uniformSubsetMeasure κ A) =
      -(ηs * ηl * (K : ℝ)) *
        ∑ b ∈ s,
          (((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (Nat.choose (Fintype.card κ) A : ℝ)) *
            ⟪blockRestrict (B b) (globalGrad g x),
              (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
                ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫ := by
  classical
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure κ A) :=
    isProbabilityMeasure_uniformSubsetMeasure hAN
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let v : κ → EuclideanSpace ℝ ι := fun i ↦
    ∑ k ∈ Finset.range K,
      tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)
  have hmean_vec :
      ∫ Aset, blockPartialAgg s B Nset Aset v ∂(uniformSubsetMeasure κ A) =
        ∑ b ∈ s, blockRestrict (B b)
          ((((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (((Nset b).card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ))) •
              ∑ i ∈ Nset b, v i) :=
    integral_blockPartialAgg_uniformSubsetMeasure s B Nset hN hAN v
  have hint_inner :
      ∫ Aset, ⟪globalGrad g x, roundUpdateVec s B Nset Aset g M θ K ηs ηl x⟫
          ∂(uniformSubsetMeasure κ A) =
        ⟪globalGrad g x,
          -(ηs * ηl) • ∫ Aset, blockPartialAgg s B Nset Aset v
            ∂(uniformSubsetMeasure κ A)⟫ := by
    simp_rw [roundUpdateVec_def, inner_smul_right]
    rw [integral_const_mul, integral_inner Integrable.of_finite]
  rw [hint_inner, hmean_vec, inner_smul_right, inner_sum]
  have hterm : ∀ b ∈ s,
      ⟪globalGrad g x,
        blockRestrict (B b)
          ((((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (((Nset b).card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ))) •
              ∑ i ∈ Nset b, v i)⟫ =
      (K : ℝ) *
        ((((Nat.choose (Fintype.card κ) A : ℝ) -
          (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
          (Nat.choose (Fintype.card κ) A : ℝ)) *
          ⟪blockRestrict (B b) (globalGrad g x),
            (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
              ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                blockRestrict (B b)
                  (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫) := by
    intro b hb
    have hNb_pos : (0 : ℝ) < ((Nset b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hN b hb))
    have hinner_blk : ∀ u : EuclideanSpace ℝ ι,
        ⟪globalGrad g x, blockRestrict (B b) u⟫ =
          ⟪blockRestrict (B b) (globalGrad g x), blockRestrict (B b) u⟫ := by
      intro u
      rw [inner_eq_sum_blockRestrict s B halign.1 halign.2.1 (globalGrad g x)
        (blockRestrict (B b) u), Finset.sum_eq_single b]
      · simp
      · intro b' hb' hne
        have hzero : blockRestrict (B b') (blockRestrict (B b) u) = 0 := by
          ext j
          by_cases hj : j ∈ B b'
          · have hj2 : j ∉ B b := Finset.disjoint_left.mp (halign.2.1 hb' hb hne) hj
            simp [hj, hj2]
          · simp [hj]
        rw [hzero, inner_zero_right]
      · intro hnot
        exact False.elim (hnot hb)
    have hbr_sum :
        blockRestrict (B b) (∑ i ∈ Nset b, v i) =
          ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
            blockRestrict (B b)
              (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k)) := by
      ext j
      by_cases hj : j ∈ B b <;> simp [v, hj, Finset.sum_apply]
    rw [blockRestrict_smul, inner_smul_right, hinner_blk, hbr_sum, inner_smul_right]
    have hscalar :
        ((Nat.choose (Fintype.card κ) A : ℝ) -
          (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
          (((Nset b).card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ)) =
        (K : ℝ) *
          ((((Nat.choose (Fintype.card κ) A : ℝ) -
            (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
            (Nat.choose (Fintype.card κ) A : ℝ)) *
            (((Nset b).card : ℝ) * (K : ℝ))⁻¹) := by
      field_simp [hNb_pos.ne', hK_pos.ne']
    rw [hscalar]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- Upper bound on the expected inner product between `globalGrad g x` and
`roundUpdateVec s B Nset Aset g M θ K ηs ηl x` under `uniformSubsetMeasure κ A`: assuming
`1 ≤ A ≤ Fintype.card κ`, nonempty active block client sets, `1 ≤ K`, `0 < L`, `0 ≤ ηs`,
`0 ≤ ηl ≤ min (1 / (2 * L * Real.sqrt (K * (K + 1)))) (min (1 / (6 * K * L * Real.sqrt A))
(1 / (12 * K * L * Real.sqrt (Fintype.card κ))))`, `IsMaskedLSmooth`, `IsBoundedBlockVariance`,
`IsMaskedReductionAt`, `IsBlockMaskAligned`, and `IsBlockGradConsistent`, the expectation is at
most
`-(ηs * ηl * K * A / (4 * Fintype.card κ)) * ‖globalGrad g x‖ ^ 2 +
2 * ηs * ηl * K * A * δSq * ‖x‖ ^ 2 + 18 * K ^ 3 * A * ηs * ηl ^ 3 * L ^ 2 * ∑ b ∈ s, σSq b`. -/
theorem expected_inner_globalGrad_roundUpdateVec_le {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {A K : ℕ} {L ηs ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hN : ∀ b ∈ s, (Nset b).Nonempty)
    (hK : 1 ≤ K) (hL : 0 < L) (hηs_nonneg : 0 ≤ ηs) (hηl_nonneg : 0 ≤ ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hηl3 : ηl ≤ 1 / (12 * (K : ℝ) * L * Real.sqrt (Fintype.card κ : ℝ)))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x)
    (hcons : IsBlockGradConsistent s B Nset g x) :
    ∫ Aset, ⟪globalGrad g x, roundUpdateVec s B Nset Aset g M θ K ηs ηl x⟫
        ∂(uniformSubsetMeasure κ A) ≤
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 +
        2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 +
        18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 * (∑ b ∈ s, σSq b) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hid := integral_inner_globalGrad_roundUpdateVec_eq
    (g := g) (θ := θ) (ηs := ηs) (ηl := ηl) hAN hN hK halign
  let pb : β → ℝ := fun b ↦
    ((Nat.choose (Fintype.card κ) A : ℝ) -
      (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
      (Nat.choose (Fintype.card κ) A : ℝ)
  have hpb_nonneg : ∀ b ∈ s, 0 ≤ pb b := by
    intro b hb
    have hlb := div_le_choose_sub_choose_div hAN (c := (Nset b).card)
      (Finset.card_pos.mpr (hN b hb))
    exact (by positivity : (0 : ℝ) ≤ (A : ℝ) / (Fintype.card κ : ℝ)).trans hlb
  have hpb_lb : ∀ b ∈ s, (A : ℝ) / (Fintype.card κ : ℝ) ≤ pb b := by
    intro b hb
    exact div_le_choose_sub_choose_div hAN (c := (Nset b).card) (Finset.card_pos.mpr (hN b hb))
  have hinner_ineq : ∀ b ∈ s,
      -⟪blockRestrict (B b) (globalGrad g x),
          (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
            ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
              blockRestrict (B b)
                (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫ ≤
        -(1 / 2 : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 := by
    intro b _
    let u := blockRestrict (B b) (globalGrad g x)
    let w := (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
      ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
        blockRestrict (B b)
          (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))
    have herr : blockGradErrorVec (B b) (Nset b) g M θ K ηl x = u - w := rfl
    have hsq : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real u w
    rw [herr]
    nlinarith [sq_nonneg ‖w‖]
  have hsum_step :
      -(ηs * ηl * (K : ℝ)) *
          ∑ b ∈ s, pb b *
            ⟪blockRestrict (B b) (globalGrad g x),
              (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
                ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫ ≤
        -(ηs * ηl * (K : ℝ) / 2) * ∑ b ∈ s, pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
          (ηs * ηl * (K : ℝ) / 2) *
            ∑ b ∈ s, pb b * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 := by
    have h1 :
        ∑ b ∈ s, pb b *
            (-⟪blockRestrict (B b) (globalGrad g x),
                (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
                  ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                    blockRestrict (B b)
                      (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫) ≤
          ∑ b ∈ s, pb b *
            (-(1 / 2 : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
              (1 / 2 : ℝ) * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2) :=
      Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hinner_ineq b hb) (hpb_nonneg b hb)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ηs * ηl * (K : ℝ))
    have hlhs_eq :
        (ηs * ηl * (K : ℝ)) *
          ∑ b ∈ s, pb b *
            (-⟪blockRestrict (B b) (globalGrad g x),
                (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
                  ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                    blockRestrict (B b)
                      (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫) =
        -(ηs * ηl * (K : ℝ)) *
          ∑ b ∈ s, pb b *
            ⟪blockRestrict (B b) (globalGrad g x),
              (((Nset b).card : ℝ) * (K : ℝ))⁻¹ •
                ∑ i ∈ Nset b, ∑ k ∈ Finset.range K,
                  blockRestrict (B b)
                    (tcbGrad (g i) (M i) (θ i) (localUpdateSeq (g i) (M i) (θ i) ηl x k))⟫ := by
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    have hrhs_eq :
        (ηs * ηl * (K : ℝ)) *
          ∑ b ∈ s, pb b *
            (-(1 / 2 : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
              (1 / 2 : ℝ) * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2) =
        -(ηs * ηl * (K : ℝ) / 2) * ∑ b ∈ s, pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
          (ηs * ηl * (K : ℝ) / 2) *
            ∑ b ∈ s, pb b * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 := by
      have hsplit :
          (∑ b ∈ s, pb b *
            (-(1 / 2 : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
              (1 / 2 : ℝ) * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2)) =
          -(1 / 2 : ℝ) * ∑ b ∈ s, pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
            (1 / 2 : ℝ) *
              ∑ b ∈ s, pb b * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 := by
        have hpt : ∀ b ∈ s,
            pb b *
              (-(1 / 2 : ℝ) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 +
                (1 / 2 : ℝ) * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2) =
            -(1 / 2 : ℝ) * (pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2) +
              (1 / 2 : ℝ) * (pb b * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2) := by
          intro b _
          ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsplit]
      ring
    rw [← hlhs_eq, ← hrhs_eq]
    exact hmul
  have hgrad_lb :
      ((A : ℝ) / (Fintype.card κ : ℝ)) * ‖globalGrad g x‖ ^ 2 ≤
        ∑ b ∈ s, pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 := by
    have hsum_le :
        ∑ b ∈ s, ((A : ℝ) / (Fintype.card κ : ℝ)) * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 ≤
          ∑ b ∈ s, pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 :=
      Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hpb_lb b hb) (sq_nonneg _)
    rw [← Finset.mul_sum, ← norm_sq_eq_sum_blockRestrict s B halign.1 halign.2.1] at hsum_le
    exact hsum_le
  have hlem3 := weighted_blockGradErrorVec_sq_sum_le_stepsize hA1 hAN hN hK hL hηl_nonneg
    hηl1 hηl2 hsmooth hvar hred halign hcons
  have hstep3 : 18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2 ≤ (4 * (Fintype.card κ : ℝ))⁻¹ := by
    have hsq := pow_le_pow_left₀ hηl_nonneg hηl3 2
    have hsqN : (Real.sqrt (Fintype.card κ : ℝ)) ^ 2 = (Fintype.card κ : ℝ) :=
      Real.sq_sqrt hN_pos.le
    have hrhs : (1 / (12 * (K : ℝ) * L * Real.sqrt (Fintype.card κ : ℝ))) ^ 2 =
        (144 * (K : ℝ) ^ 2 * (Fintype.card κ : ℝ) * L ^ 2)⁻¹ := by
      rw [one_div, inv_pow, mul_pow, mul_pow, mul_pow, hsqN]
      ring
    rw [hrhs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 18 * (K : ℝ) ^ 2 * L ^ 2)
    have hcalc : 18 * (K : ℝ) ^ 2 * L ^ 2 *
        (144 * (K : ℝ) ^ 2 * (Fintype.card κ : ℝ) * L ^ 2)⁻¹ =
        (8 * (Fintype.card κ : ℝ))⁻¹ := by
      field_simp [hK_pos.ne', hN_pos.ne', hL.ne']
      ring
    have h8_le_4 : (8 * (Fintype.card κ : ℝ))⁻¹ ≤ (4 * (Fintype.card κ : ℝ))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    linarith
  have ht1_bound :
      -(ηs * ηl * (K : ℝ) / 2) * ∑ b ∈ s, pb b * ‖blockRestrict (B b) (globalGrad g x)‖ ^ 2 ≤
        -(ηs * ηl * (K : ℝ) * (A : ℝ) / (2 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hgrad_lb (by positivity : 0 ≤ ηs * ηl * (K : ℝ) / 2)
    have hid1 :
        (ηs * ηl * (K : ℝ) / 2) * ((A : ℝ) / (Fintype.card κ : ℝ) * ‖globalGrad g x‖ ^ 2) =
          (ηs * ηl * (K : ℝ) * (A : ℝ) / (2 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 := by
      ring
    linarith
  have ht2_bound :
      (ηs * ηl * (K : ℝ) / 2) *
          ∑ b ∈ s, pb b * ‖blockGradErrorVec (B b) (Nset b) g M θ K ηl x‖ ^ 2 ≤
        2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 +
          18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 * (∑ b ∈ s, σSq b) +
          (ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hlem3 (by positivity : 0 ≤ ηs * ηl * (K : ℝ) / 2)
    have hgrad_err :
        (ηs * ηl * (K : ℝ) / 2) *
            (36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 * ‖globalGrad g x‖ ^ 2) ≤
          (ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 := by
      have hid :
          (ηs * ηl * (K : ℝ) / 2) *
              (36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 * ‖globalGrad g x‖ ^ 2) =
            (ηs * ηl * (K : ℝ) * (A : ℝ)) *
              ((18 * (K : ℝ) ^ 2 * ηl ^ 2 * L ^ 2) * ‖globalGrad g x‖ ^ 2) := by
        ring
      have hid2 :
          (ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 =
            (ηs * ηl * (K : ℝ) * (A : ℝ)) *
              ((4 * (Fintype.card κ : ℝ))⁻¹ * ‖globalGrad g x‖ ^ 2) := by
        ring
      rw [hid, hid2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hstep3 (sq_nonneg _)) (by positivity)
    have hexp :
        (ηs * ηl * (K : ℝ) / 2) *
            (4 * (A : ℝ) * δSq * ‖x‖ ^ 2 +
              36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 *
                ((∑ b ∈ s, σSq b) + ‖globalGrad g x‖ ^ 2)) =
          2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 +
            18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 * (∑ b ∈ s, σSq b) +
            (ηs * ηl * (K : ℝ) / 2) *
              (36 * (K : ℝ) ^ 2 * (A : ℝ) * ηl ^ 2 * L ^ 2 * ‖globalGrad g x‖ ^ 2) := by
      ring
    linarith
  have hcombine :
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (2 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 +
          (2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 +
            18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 * (∑ b ∈ s, σSq b) +
            (ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2) =
        -(ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 +
          2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 +
          18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 * (∑ b ∈ s, σSq b) := by
    ring
  rw [hid]
  exact hsum_step.trans (by linarith)

/-- One-round expected objective descent bound under `uniformSubsetMeasure κ A`: assuming
`1 ≤ A ≤ Fintype.card κ`, nonempty active block client sets, `1 ≤ K`, `0 < L`, `0 ≤ ηs`,
`0 ≤ ηl` satisfying the five stepsize bounds, client-wise `L`-smoothness
`TauCeti.HasLipschitzGrad L (F i) (g i)`, `IsMaskedLSmooth`, `IsBoundedBlockVariance`,
`IsMaskedReductionAt`, `IsBlockMaskAligned`, and `IsBlockGradConsistent`, the expected decrease
`∫ Aset, globalObjective F (x + roundUpdateVec ...) ∂(uniformSubsetMeasure κ A) -
globalObjective F x` is at most
`-(ηs * ηl * K * A / (8 * Fintype.card κ)) * ‖globalGrad g x‖ ^ 2 +
4 * ηs * ηl * K * A * δSq * ‖x‖ ^ 2 + 8 * ηs ^ 2 * ηl ^ 2 * K ^ 2 * L * ∑ b ∈ s, σSq b`. -/
theorem oneRound_objective_descent_le {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : Finset β} {B : β → Finset ι} {Nset : β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {σSq : β → ℝ}
    {A K : ℕ} {L ηs ηl δSq : ℝ} {x : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ) (hN : ∀ b ∈ s, (Nset b).Nonempty)
    (hK : 1 ≤ K) (hL : 0 < L) (hηs_nonneg : 0 ≤ ηs) (hηl_nonneg : 0 ≤ ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hηl3 : ηl ≤ ηs / (9 * (A : ℝ) * (K : ℝ) * L))
    (hηl4 : ηl ≤ 1 / (12 * (K : ℝ) * L * Real.sqrt (Fintype.card κ : ℝ)))
    (hηl5 : ηl ≤ (A : ℝ) / (32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs))
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsmooth : IsMaskedLSmooth L g M θ)
    (hvar : IsBoundedBlockVariance s B Nset g σSq)
    (hred : IsMaskedReductionAt g M θ δSq x)
    (halign : IsBlockMaskAligned s B Nset M x)
    (hcons : IsBlockGradConsistent s B Nset g x) :
    (∫ Aset, globalObjective F (x + roundUpdateVec s B Nset Aset g M θ K ηs ηl x)
        ∂(uniformSubsetMeasure κ A)) - globalObjective F x ≤
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 +
        4 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 +
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * (∑ b ∈ s, σSq b) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure κ A) :=
    isProbabilityMeasure_uniformSubsetMeasure hAN
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hF_lip : TauCeti.HasLipschitzGrad L (globalObjective F) (globalGrad g) :=
    hasLipschitzGrad_globalObjective F g hFsmooth
  have hpt_quad : ∀ Aset : Finset κ,
      globalObjective F (x + roundUpdateVec s B Nset Aset g M θ K ηs ηl x) ≤
        globalObjective F x +
          ⟪globalGrad g x, roundUpdateVec s B Nset Aset g M θ K ηs ηl x⟫ +
          (L / 2) * ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2 := by
    intro Aset
    have hq := hF_lip.apply_le_add_inner_add_div_norm_sq x
      (x + roundUpdateVec s B Nset Aset g M θ K ηs ηl x)
    simpa [add_sub_cancel_left] using hq
  have hint_quad :
      ∫ Aset, globalObjective F (x + roundUpdateVec s B Nset Aset g M θ K ηs ηl x)
          ∂(uniformSubsetMeasure κ A) ≤
        globalObjective F x +
          (∫ Aset, ⟪globalGrad g x, roundUpdateVec s B Nset Aset g M θ K ηs ηl x⟫
            ∂(uniformSubsetMeasure κ A)) +
          (L / 2) *
            ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
              ∂(uniformSubsetMeasure κ A) := by
    have hsum1 := integral_mono (μ := uniformSubsetMeasure κ A)
      Integrable.of_finite Integrable.of_finite hpt_quad
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_const_mul] at hsum1
    exact hsum1
  have hinner := expected_inner_globalGrad_roundUpdateVec_le hA1 hAN hN hK hL hηs_nonneg
    hηl_nonneg hηl1 hηl2 hηl4 hsmooth hvar hred halign hcons
  have hlem4 := integral_norm_roundUpdateVec_sq_le_stepsize
    (ηs := ηs) hA1 hAN hK hL hηl_nonneg hηl1 hηl2 hsmooth hvar hred halign
  have hL2_lem4 :
      (L / 2) *
          ∫ Aset, ‖roundUpdateVec s B Nset Aset g M θ K ηs ηl x‖ ^ 2
            ∂(uniformSubsetMeasure κ A) ≤
        4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L *
          ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) := by
    have hm := mul_le_mul_of_nonneg_left hlem4 (by positivity : 0 ≤ L / 2)
    refine hm.trans_eq ?_
    ring
  have hgrad_quad :
      4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * ‖globalGrad g x‖ ^ 2 ≤
        (ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 := by
    have hcoef : 4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L ≤
        ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ)) := by
      rcases hηs_nonneg.eq_or_lt with rfl | hηs_pos
      · simp
      · have hprod : 32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs * ηl ≤ (A : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hηl5
            (by positivity : 0 ≤ 32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs)
          have hcancel :
              32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs *
                ((A : ℝ) / (32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs)) = (A : ℝ) := by
            field_simp [hK_pos.ne', hN_pos.ne', hL.ne', hηs_pos.ne']
          linarith
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hηs_pos.le (mul_nonneg hηl_nonneg hK_pos.le)]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hdelta_quad :
      4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * ((A : ℝ) * δSq * ‖x‖ ^ 2) ≤
        2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2 := by
    have hprod : 2 * ηs * ηl * (K : ℝ) * L ≤ 1 := by
      have hA_ge : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      have hN_ge : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
      rcases hηs_nonneg.eq_or_lt with rfl | hηs_pos
      · simp
      · have hm := mul_le_mul_of_nonneg_left hηl5
          (by positivity : 0 ≤ 32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs)
        have hcancel :
            32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs *
              ((A : ℝ) / (32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs)) = (A : ℝ) := by
          field_simp [hK_pos.ne', hN_pos.ne', hL.ne', hηs_pos.ne']
        have h32 : 32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs * ηl ≤ (A : ℝ) := by linarith
        have hAN_le : (A : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hAN
        nlinarith [mul_nonneg (mul_nonneg hK_pos.le hL.le) (mul_nonneg hηs_pos.le hηl_nonneg)]
    have hid :
        4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * ((A : ℝ) * δSq * ‖x‖ ^ 2) =
          (2 * ηs * ηl * (K : ℝ) * L) * (2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2) := by
      ring
    rw [hid]
    have hδ_nonneg : 0 ≤ δSq := hred.1
    calc (2 * ηs * ηl * (K : ℝ) * L) * (2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2)
        ≤ 1 * (2 * ηs * ηl * (K : ℝ) * (A : ℝ) * δSq * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = _ := one_mul _
  have hexp_all :
      4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L *
          ((A : ℝ) * δSq * ‖x‖ ^ 2 + ‖globalGrad g x‖ ^ 2 + ∑ b ∈ s, σSq b) =
        4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * ((A : ℝ) * δSq * ‖x‖ ^ 2) +
          4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * ‖globalGrad g x‖ ^ 2 +
          4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * (∑ b ∈ s, σSq b) := by
    ring
  have hsig_le :
      18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 * (∑ b ∈ s, σSq b) +
          4 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * (∑ b ∈ s, σSq b) ≤
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * (∑ b ∈ s, σSq b) := by
    have hsig_nonneg : 0 ≤ ∑ b ∈ s, σSq b := Finset.sum_nonneg fun b hb ↦ hvar.1 b hb
    have h9_le : 9 * (A : ℝ) * (K : ℝ) ^ 2 * ηl * L ^ 2 ≤ ηs * (K : ℝ) * L := by
      have hm := mul_le_mul_of_nonneg_left hηl3
        (by positivity : 0 ≤ 9 * (A : ℝ) * (K : ℝ) ^ 2 * L ^ 2)
      have hid :
          9 * (A : ℝ) * (K : ℝ) ^ 2 * L ^ 2 * (ηs / (9 * (A : ℝ) * (K : ℝ) * L)) =
            ηs * (K : ℝ) * L := by
        field_simp [hK_pos.ne', hA_pos.ne', hL.ne']
      linarith
    have h18_le :
        18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 ≤
          2 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L := by
      have hid1 :
          18 * (K : ℝ) ^ 3 * (A : ℝ) * ηs * ηl ^ 3 * L ^ 2 =
            (2 * ηs * ηl ^ 2 * (K : ℝ)) * (9 * (A : ℝ) * (K : ℝ) ^ 2 * ηl * L ^ 2) := by
        ring
      have hid2 :
          2 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L =
            (2 * ηs * ηl ^ 2 * (K : ℝ)) * (ηs * (K : ℝ) * L) := by
        ring
      rw [hid1, hid2]
      exact mul_le_mul_of_nonneg_left h9_le (by positivity)
    have h18_sig := mul_le_mul_of_nonneg_right h18_le hsig_nonneg
    have hsig_pos :
        0 ≤ ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * (∑ b ∈ s, σSq b) :=
      mul_nonneg (by positivity) hsig_nonneg
    linarith
  have hgrad_comb :
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (4 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 +
          (ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 =
        -(ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) * ‖globalGrad g x‖ ^ 2 := by
    ring
  linarith

end OneRoundDescent

/-! ### Multi-round stochastic trajectory and convergence bounds -/

section MultiRoundConvergence

/-- Multi-round iterate trajectory on `ω : Fin T → Finset κ`, starting from `x0` and advancing
for `t < T` by adding `roundUpdateVec` with round- and state-dependent partitions
`(s t xt, B t xt, Nset t xt)` and masks `(M t, θ t)`. -/
def fiarseTrajectory {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) {T : ℕ} (ω : Fin T → Finset κ) : ℕ → EuclideanSpace ℝ ι
  | 0 => x0
  | t + 1 =>
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      if ht : t < T then
        xt + roundUpdateVec (s t xt) (B t xt) (Nset t xt) (ω ⟨t, ht⟩) g (M t) (θ t) K ηs ηl xt
      else
        xt

/-- At `t = 0`, `fiarseTrajectory` equals the initial point `x0`. -/
@[simp]
theorem fiarseTrajectory_zero {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) {T : ℕ} (ω : Fin T → Finset κ) :
    fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω 0 = x0 := rfl

/-- One-step recursion formula for `fiarseTrajectory` at `t + 1`. -/
theorem fiarseTrajectory_step {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) {T : ℕ} (ω : Fin T → Finset κ) (t : ℕ) :
    fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω (t + 1) =
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      if ht : t < T then
        xt + roundUpdateVec (s t xt) (B t xt) (Nset t xt) (ω ⟨t, ht⟩) g (M t) (θ t) K ηs ηl xt
      else
        xt := rfl

/-- For `t < T`, `fiarseTrajectory` advances at step `t + 1` using the sampled client subset
`ω ⟨t, ht⟩`. -/
theorem fiarseTrajectory_succ {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) {T : ℕ} (ω : Fin T → Finset κ) {t : ℕ} (ht : t < T) :
    fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω (t + 1) =
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      xt + roundUpdateVec (s t xt) (B t xt) (Nset t xt) (ω ⟨t, ht⟩) g (M t) (θ t) K ηs ηl xt := by
  simp [fiarseTrajectory_step, ht]

/-- Causal filtration property of `fiarseTrajectory`: iterate `x_t(ω)` depends only on
coordinates `j < t` of `ω`, hence is invariant under modifying coordinate `⟨t, ht⟩`. -/
theorem fiarseTrajectory_indep_at {κ ι β : Type*} [DecidableEq κ] [DecidableEq ι]
    (s : ℕ → EuclideanSpace ℝ ι → Finset β)
    (B : ℕ → EuclideanSpace ℝ ι → β → Finset ι)
    (Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : ℕ → κ → ℝ) (K : ℕ) (ηs ηl : ℝ)
    (x0 : EuclideanSpace ℝ ι) {T' t : ℕ} (ht : t < T' + 1) (a : Finset κ)
    (ω' : Fin T' → Finset κ) :
    fiarseTrajectory s B Nset g M θ K ηs ηl x0
        ((⟨t, ht⟩ : Fin (T' + 1)).insertNth (α := fun _ ↦ Finset κ) a ω') t =
      fiarseTrajectory s B Nset g M θ K ηs ηl x0
        ((⟨t, ht⟩ : Fin (T' + 1)).insertNth (α := fun _ ↦ Finset κ) ∅ ω') t := by
  have hgen : ∀ k ≤ t,
      fiarseTrajectory s B Nset g M θ K ηs ηl x0
          ((⟨t, ht⟩ : Fin (T' + 1)).insertNth (α := fun _ ↦ Finset κ) a ω') k =
        fiarseTrajectory s B Nset g M θ K ηs ηl x0
          ((⟨t, ht⟩ : Fin (T' + 1)).insertNth (α := fun _ ↦ Finset κ) ∅ ω') k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hkT : k < T' + 1 := Nat.lt_trans hk ht
        have hidx_ne : (⟨k, hkT⟩ : Fin (T' + 1)) ≠ ⟨t, ht⟩ := by
          intro h
          have : k = t := congr_arg Fin.val h
          omega
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hidx_ne
        have hcoord :
            ((⟨t, ht⟩ : Fin (T' + 1)).insertNth (α := fun _ ↦ Finset κ) a ω') ⟨k, hkT⟩ =
              ((⟨t, ht⟩ : Fin (T' + 1)).insertNth (α := fun _ ↦ Finset κ) ∅ ω') ⟨k, hkT⟩ := by
          rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        rw [fiarseTrajectory_succ s B Nset g M θ K ηs ηl x0 _ hkT,
          fiarseTrajectory_succ s B Nset g M θ K ηs ηl x0 _ hkT,
          ih (Nat.le_of_succ_le hk), hcoord]
  exact hgen t le_rfl

/-- Product probability measure over `T` independent rounds of uniform without-replacement
`A`-client subset sampling `uniformSubsetMeasure κ A`. -/
def fiarseUniformRunMeasure (κ : Type*) [Fintype κ] (A T : ℕ) :
    Measure (Fin T → Finset κ) :=
  Measure.pi fun _ : Fin T ↦ uniformSubsetMeasure κ A

/-- Definitional unfolding of `fiarseUniformRunMeasure`. -/
theorem fiarseUniformRunMeasure_def (κ : Type*) [Fintype κ] (A T : ℕ) :
    fiarseUniformRunMeasure κ A T = Measure.pi fun _ : Fin T ↦ uniformSubsetMeasure κ A := rfl

private lemma isProbabilityMeasure_fiarseUniformRunMeasure {κ : Type*} [Fintype κ]
    {A : ℕ} (hAN : A ≤ Fintype.card κ) (T : ℕ) :
    IsProbabilityMeasure (fiarseUniformRunMeasure κ A T) :=
  @Measure.pi.instIsProbabilityMeasure _ _ inferInstance (fun _ ↦ inferInstance)
    (fun _ : Fin T ↦ uniformSubsetMeasure κ A)
    (fun _ ↦ isProbabilityMeasure_uniformSubsetMeasure hAN)

private lemma integral_fiarse_round_step {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K T : ℕ} {L ηs ηl : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ)
    (hK : 1 ≤ K) (hL : 0 < L) (hηs_nonneg : 0 ≤ ηs) (hηl_nonneg : 0 ≤ ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hηl3 : ηl ≤ ηs / (9 * (A : ℝ) * (K : ℝ) * L))
    (hηl4 : ηl ≤ 1 / (12 * (K : ℝ) * L * Real.sqrt (Fintype.card κ : ℝ)))
    (hηl5 : ηl ≤ (A : ℝ) / (32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs))
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    {t : ℕ} (ht : t < T)
    (hN : ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred : ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsMaskedReductionAt g (M t) (θ t) (δSq t) xt)
    (halign : ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    (∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω (t + 1))
        ∂(fiarseUniformRunMeasure κ A T)) -
      (∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)
        ∂(fiarseUniformRunMeasure κ A T)) ≤
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) *
          (∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T)) +
        4 * ηs * ηl * (K : ℝ) * (A : ℝ) * (δSq t) *
          (∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T)) +
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L *
          (∫ ω, ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t), σSq t b
            ∂(fiarseUniformRunMeasure κ A T)) := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 :=
    ⟨T - 1, (Nat.succ_pred_eq_of_pos (lt_of_le_of_lt (Nat.zero_le t) ht)).symm⟩
  let idx : Fin (T' + 1) := ⟨t, ht⟩
  let μ0 : Measure (Finset κ) := uniformSubsetMeasure κ A
  let μrest : Measure (Fin T' → Finset κ) := Measure.pi fun _ : Fin T' ↦ uniformSubsetMeasure κ A
  have : IsProbabilityMeasure μ0 := isProbabilityMeasure_uniformSubsetMeasure hAN
  have : IsProbabilityMeasure μrest :=
    @Measure.pi.instIsProbabilityMeasure _ _ inferInstance (fun _ ↦ inferInstance)
      (fun _ : Fin T' ↦ uniformSubsetMeasure κ A)
      (fun _ ↦ isProbabilityMeasure_uniformSubsetMeasure hAN)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (T' + 1) ↦ uniformSubsetMeasure κ A) idx
  let xbase : (Fin T' → Finset κ) → EuclideanSpace ℝ ι := fun ω' ↦
    fiarseTrajectory s B Nset g M θ K ηs ηl x0
      (idx.insertNth (α := fun _ ↦ Finset κ) ∅ ω') t
  have hx_eq : ∀ (a : Finset κ) (ω' : Fin T' → Finset κ),
      fiarseTrajectory s B Nset g M θ K ηs ηl x0
          (idx.insertNth (α := fun _ ↦ Finset κ) a ω') t = xbase ω' :=
    fun a ω' ↦ fiarseTrajectory_indep_at s B Nset g M θ K ηs ηl x0 ht a ω'
  have hrew : ∀ (f : (Fin (T' + 1) → Finset κ) → ℝ),
      ∫ ω, f ω ∂(fiarseUniformRunMeasure κ A (T' + 1)) =
        ∫ ω', ∫ a, f (idx.insertNth (α := fun _ ↦ Finset κ) a ω') ∂μ0 ∂μrest := by
    intro f
    calc ∫ ω, f ω ∂(fiarseUniformRunMeasure κ A (T' + 1))
        = ∫ ω, f (idx.insertNth (α := fun _ ↦ Finset κ)
            (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Finset κ) idx ω).1
            (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Finset κ) idx ω).2)
            ∂(Measure.pi fun _ : Fin (T' + 1) ↦ uniformSubsetMeasure κ A) := by
          simp [fiarseUniformRunMeasure_def]
      _ = ∫ y : Finset κ × (Fin T' → Finset κ),
            f (idx.insertNth (α := fun _ ↦ Finset κ) y.1 y.2) ∂(μ0.prod μrest) :=
          hmp.integral_comp' (fun y : Finset κ × (Fin T' → Finset κ) ↦
            f (idx.insertNth (α := fun _ ↦ Finset κ) y.1 y.2))
      _ = ∫ ω', ∫ a, f (idx.insertNth (α := fun _ ↦ Finset κ) a ω') ∂μ0 ∂μrest :=
          MeasureTheory.integral_prod_symm _ Integrable.of_finite
  rw [hrew (fun ω ↦ globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω (t + 1))),
    hrew (fun ω ↦ globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)),
    hrew (fun ω ↦ ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2),
    hrew (fun ω ↦ ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2),
    hrew (fun ω ↦ ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t), σSq t b)]
  have hinner_const : ∀ (g0 : EuclideanSpace ℝ ι → ℝ),
      (∫ ω', ∫ a, g0 (fiarseTrajectory s B Nset g M θ K ηs ηl x0
        (idx.insertNth (α := fun _ ↦ Finset κ) a ω') t) ∂μ0 ∂μrest) =
      ∫ ω', g0 (xbase ω') ∂μrest := by
    intro g0
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    simp_rw [hx_eq _ ω']
    rw [integral_const, probReal_univ, one_smul]
  rw [hinner_const (fun z ↦ globalObjective F z),
    hinner_const (fun z ↦ ‖globalGrad g z‖ ^ 2),
    hinner_const (fun z ↦ ‖z‖ ^ 2),
    hinner_const (fun z ↦ ∑ b ∈ s t z, σSq t b),
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  have hpt_ω' : ∀ ω' : Fin T' → Finset κ,
      (∫ a, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0
          (idx.insertNth (α := fun _ ↦ Finset κ) a ω') (t + 1)) ∂μ0) -
        globalObjective F (xbase ω') ≤
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) *
          ‖globalGrad g (xbase ω')‖ ^ 2 +
        4 * ηs * ηl * (K : ℝ) * (A : ℝ) * (δSq t) * ‖xbase ω'‖ ^ 2 +
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L *
          (∑ b ∈ s t (xbase ω'), σSq t b) := by
    intro ω'
    let ω0 : Fin (T' + 1) → Finset κ := idx.insertNth (α := fun _ ↦ Finset κ) ∅ ω'
    have hstep_a : ∀ a : Finset κ,
        fiarseTrajectory s B Nset g M θ K ηs ηl x0
            (idx.insertNth (α := fun _ ↦ Finset κ) a ω') (t + 1) =
          xbase ω' +
            roundUpdateVec (s t (xbase ω')) (B t (xbase ω')) (Nset t (xbase ω')) a
              g (M t) (θ t) K ηs ηl (xbase ω') := by
      intro a
      rw [fiarseTrajectory_succ s B Nset g M θ K ηs ηl x0 _ ht]
      dsimp only
      rw [hx_eq a ω']
      have hat : (idx.insertNth (α := fun _ ↦ Finset κ) a ω') idx = a :=
        Fin.insertNth_apply_same (α := fun _ ↦ Finset κ) idx a ω'
      rw [hat]
    simp_rw [hstep_a]
    have hω0_x : fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω0 t = xbase ω' := rfl
    have hN' := hN ω0
    have hvar' := hvar ω0
    have hred' := hred ω0
    have halign' := halign ω0
    have hcons' := hcons ω0
    dsimp only at hN' hvar' hred' halign' hcons'
    rw [hω0_x] at hN' hvar' hred' halign' hcons'
    exact oneRound_objective_descent_le hA1 hAN hN' hK hL hηs_nonneg hηl_nonneg
      hηl1 hηl2 hηl3 hηl4 hηl5 hFsmooth hsmooth hvar' hred' halign' hcons'
  have hint_ω' := integral_mono (μ := μrest) Integrable.of_finite Integrable.of_finite hpt_ω'
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite] at hint_ω'
  simp_rw [integral_const_mul] at hint_ω'
  exact hint_ω'

/-- Average-iterate non-convex convergence bound over `T` communication rounds: for `1 ≤ T`,
`1 ≤ A ≤ Fintype.card κ`, `1 ≤ K`, `0 < L`, `0 < ηs`, `0 < ηl` satisfying the five stepsize
bounds, if `FStar` is a global lower bound on `globalObjective F`, every client objective `F i`
has `L`-Lipschitz gradient `g i`, and along every round `t < T` and trajectory `ω` the total
block variance bound `sigmaTotSq`, nonempty active block client sets, `IsMaskedLSmooth`,
`IsBoundedBlockVariance`, `IsMaskedReductionAt`, `IsBlockMaskAligned`, and
`IsBlockGradConsistent` hold, then the time-averaged expected squared gradient norm is at most
`(8 * (globalObjective F x0 - FStar) * Fintype.card κ) / (ηs * ηl * K * A * T) +
(64 * Fintype.card κ / A) * ηs * ηl * K * L * sigmaTotSq +
(32 * Fintype.card κ / T) * ∑ t ∈ Finset.range T, δSq t * ∫ ω, ‖fiarseTrajectory ... ω t‖ ^ 2
∂(fiarseUniformRunMeasure κ A T)`. -/
theorem fiarse_nonconvex_convergence_avg {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K T : ℕ} {L ηs ηl FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hT : 1 ≤ T) (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ)
    (hK : 1 ≤ K) (hL : 0 < L) (hηs : 0 < ηs) (hηl : 0 < ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hηl3 : ηl ≤ ηs / (9 * (A : ℝ) * (K : ℝ) * L))
    (hηl4 : ηl ≤ 1 / (12 * (K : ℝ) * L * Real.sqrt (Fintype.card κ : ℝ)))
    (hηl5 : ηl ≤ (A : ℝ) / (32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsMaskedReductionAt g (M t) (θ t) (δSq t) xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) ≤
      (8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ)) /
          (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ)) +
        (64 * (Fintype.card κ : ℝ) / (A : ℝ)) * ηs * ηl * (K : ℝ) * L * sigmaTotSq +
        (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            (δSq t) *
              ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2
                ∂(fiarseUniformRunMeasure κ A T) := by
  let μ := fiarseUniformRunMeasure κ A T
  have : IsProbabilityMeasure μ := isProbabilityMeasure_fiarseUniformRunMeasure hAN T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hstep : ∀ t ∈ Finset.range T,
      (∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω (t + 1)) ∂μ) -
        (∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t) ∂μ) ≤
      -(ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) *
          (∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2 ∂μ) +
        4 * ηs * ηl * (K : ℝ) * (A : ℝ) * (δSq t) *
          (∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2 ∂μ) +
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * sigmaTotSq := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have h1 := integral_fiarse_round_step hA1 hAN hK hL hηs.le hηl.le
      hηl1 hηl2 hηl3 hηl4 hηl5 hFsmooth ht
      (hN t ht) (hsmooth t ht) (hvar t ht) (hred t ht) (halign t ht) (hcons t ht)
    have hsig_int :
        (∫ ω, ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t), σSq t b ∂μ) ≤
          sigmaTotSq := by
      have hm := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite (hsigma_tot t ht)
      rw [integral_const, probReal_univ, one_smul] at hm
      exact hm
    have hcoef_sig : 0 ≤ 8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L := by positivity
    linarith [mul_le_mul_of_nonneg_left hsig_int hcoef_sig]
  have hsum_all := Finset.sum_le_sum hstep
  have htele :
      ∑ t ∈ Finset.range T,
          ((∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω (t + 1)) ∂μ) -
            (∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t) ∂μ)) =
        (∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω T) ∂μ) -
          globalObjective F x0 := by
    rw [Finset.sum_range_sub (fun t ↦
      ∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t) ∂μ)]
    simp [fiarseTrajectory_zero, integral_const, probReal_univ]
  rw [htele, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum_all
  have hsum_sigma :
      8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * ∑ _t ∈ Finset.range T, sigmaTotSq =
        8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * sigmaTotSq * (T : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum_sigma] at hsum_all
  have hFStar_int :
      FStar ≤ ∫ ω, globalObjective F (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω T) ∂μ := by
    have hm := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
      (fun ω ↦ hFStar (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω T))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hmain_raw :
      (ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2 ∂μ ≤
        (globalObjective F x0 - FStar) +
          8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * sigmaTotSq * (T : ℝ) +
          4 * ηs * ηl * (K : ℝ) * (A : ℝ) *
            ∑ t ∈ Finset.range T,
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2 ∂μ := by
    have hsum_push :
        ∑ t ∈ Finset.range T,
            4 * ηs * ηl * (K : ℝ) * (A : ℝ) * (δSq t) *
              ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2 ∂μ =
          (4 * ηs * ηl * (K : ℝ) * (A : ℝ)) *
            ∑ t ∈ Finset.range T,
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    linarith
  have hscale_pos :
      0 < (8 * (Fintype.card κ : ℝ)) / (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ)) := by
    positivity
  have hmul_scale := mul_le_mul_of_nonneg_left hmain_raw hscale_pos.le
  have hlhs_cancel :
      ((8 * (Fintype.card κ : ℝ)) / (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ))) *
          ((ηs * ηl * (K : ℝ) * (A : ℝ) / (8 * (Fintype.card κ : ℝ))) *
            ∑ t ∈ Finset.range T,
              ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2 ∂μ) =
        (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.range T,
            ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2 ∂μ := by
    field_simp [hT_pos.ne', hA_pos.ne', hK_pos.ne', hN_pos.ne', hηs.ne', hηl.ne']
  have hrhs_expand :
      ((8 * (Fintype.card κ : ℝ)) / (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ))) *
          ((globalObjective F x0 - FStar) +
            8 * ηs ^ 2 * ηl ^ 2 * (K : ℝ) ^ 2 * L * sigmaTotSq * (T : ℝ) +
            4 * ηs * ηl * (K : ℝ) * (A : ℝ) *
              ∑ t ∈ Finset.range T,
                (δSq t) *
                  ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2 ∂μ) =
        (8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ)) /
            (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ)) +
          (64 * (Fintype.card κ : ℝ) / (A : ℝ)) * ηs * ηl * (K : ℝ) * L * sigmaTotSq +
          (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
            ∑ t ∈ Finset.range T,
              (δSq t) *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t‖ ^ 2 ∂μ := by
    field_simp [hT_pos.ne', hA_pos.ne', hK_pos.ne', hN_pos.ne', hηs.ne', hηl.ne']
    ring
  rw [hlhs_cancel, hrhs_expand] at hmul_scale
  exact hmul_scale

/-- Minimum-over-rounds non-convex convergence bound: under the hypotheses of
`fiarse_nonconvex_convergence_avg`, there exists a communication round `t < T` at which
`∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
∂(fiarseUniformRunMeasure κ A T)` satisfies the same upper bound. -/
theorem fiarse_nonconvex_convergence_min {κ ι β : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {s : ℕ → EuclideanSpace ℝ ι → Finset β}
    {B : ℕ → EuclideanSpace ℝ ι → β → Finset ι}
    {Nset : ℕ → EuclideanSpace ℝ ι → β → Finset κ}
    {F : κ → EuclideanSpace ℝ ι → ℝ}
    {g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : ℕ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {θ : ℕ → κ → ℝ} {σSq : ℕ → β → ℝ} {δSq : ℕ → ℝ}
    {A K T : ℕ} {L ηs ηl FStar sigmaTotSq : ℝ} {x0 : EuclideanSpace ℝ ι}
    (hT : 1 ≤ T) (hA1 : 1 ≤ A) (hAN : A ≤ Fintype.card κ)
    (hK : 1 ≤ K) (hL : 0 < L) (hηs : 0 < ηs) (hηl : 0 < ηl)
    (hηl1 : ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))))
    (hηl2 : ηl ≤ 1 / (6 * (K : ℝ) * L * Real.sqrt (A : ℝ)))
    (hηl3 : ηl ≤ ηs / (9 * (A : ℝ) * (K : ℝ) * L))
    (hηl4 : ηl ≤ 1 / (12 * (K : ℝ) * L * Real.sqrt (Fintype.card κ : ℝ)))
    (hηl5 : ηl ≤ (A : ℝ) / (32 * (K : ℝ) * (Fintype.card κ : ℝ) * L * ηs))
    (hFStar : ∀ x : EuclideanSpace ℝ ι, FStar ≤ globalObjective F x)
    (hFsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i))
    (hsigma_tot : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      ∑ b ∈ s t xt, σSq t b ≤ sigmaTotSq)
    (hN : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty)
    (hsmooth : ∀ t < T, IsMaskedLSmooth L g (M t) (θ t))
    (hvar : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t))
    (hred : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsMaskedReductionAt g (M t) (θ t) (δSq t) xt)
    (halign : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt)
    (hcons : ∀ t < T, ∀ ω : Fin T → Finset κ,
      let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) :
    ∃ t < T,
      (∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure κ A T)) ≤
        (8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ)) /
            (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ)) +
          (64 * (Fintype.card κ : ℝ) / (A : ℝ)) * ηs * ηl * (K : ℝ) * L * sigmaTotSq +
          (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
            ∑ t' ∈ Finset.range T,
              (δSq t') *
                ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t'‖ ^ 2
                  ∂(fiarseUniformRunMeasure κ A T) := by
  have havg := fiarse_nonconvex_convergence_avg hT hA1 hAN hK hL hηs hηl
    hηl1 hηl2 hηl3 hηl4 hηl5 hFStar hFsmooth hsigma_tot
    hN hsmooth hvar hred halign hcons
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  by_contra! hall
  have hgt :
      (T : ℝ) *
          ((8 * (globalObjective F x0 - FStar) * (Fintype.card κ : ℝ)) /
              (ηs * ηl * (K : ℝ) * (A : ℝ) * (T : ℝ)) +
            (64 * (Fintype.card κ : ℝ) / (A : ℝ)) * ηs * ηl * (K : ℝ) * L * sigmaTotSq +
            (32 * (Fintype.card κ : ℝ) / (T : ℝ)) *
              ∑ t' ∈ Finset.range T,
                (δSq t') *
                  ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t'‖ ^ 2
                    ∂(fiarseUniformRunMeasure κ A T)) <
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure κ A T) := by
    have hsum := Finset.sum_lt_sum_of_nonempty hne fun t ht ↦ hall t (Finset.mem_range.mp ht)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hlt := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hT_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hlt
  linarith

end MultiRoundConvergence

end Papers.arxiv_2407_19389

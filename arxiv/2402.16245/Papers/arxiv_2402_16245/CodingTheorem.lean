module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v2), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Papers.arxiv_2402_16245.BIOSChannel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random Coding Theorem for Staircase Generator Matrix Code Ensembles

Formalization of the random coding error-exponent bound (Theorem 1) and capacity-achieving
existence theorem (Theorem 2) for staircase generator matrix codes (SGMCs) over binary-input
output-symmetric (BIOS) discrete memoryless channels under standard Lean axioms:

- Layer-wise error events `layerErrorEvent`, ensemble layer error probabilities
  `ensembleLayerErrProb`, and the union bound across staircase layers.
- Gallager's union-to-power inequality `min 1 x ≤ x ^ γ` for `0 ≤ γ ≤ 1` and Markov's
  likelihood-ratio bound at `s = 1 / (1 + γ)` for the conditional layer pairwise error probability
  `layerCondPEP`.
- Three-block memoryless Gallager factorization across the random prefix `[0, staircaseStart w ℓ)`,
  deterministic all-ones block `[staircaseStart w ℓ, staircaseEnd w ℓ)`, and deterministic
  all-zeros suffix `[staircaseEnd w ℓ, n)`.
- Random coding upper bound `ensembleAvgMlErrProb_le` (Theorem 1) and existence of
  capacity-achieving staircase generator matrices `exists_staircaseMatrix_mlErrProb_le`
  (Theorem 2) via nearly uniform profiles `nuProfile`.

## Main declarations

- `Papers.arxiv_2402_16245.layerErrorEvent`,
  `Papers.arxiv_2402_16245.ensembleLayerErrProb`,
  `Papers.arxiv_2402_16245.layerCondPEP`.
- `Papers.arxiv_2402_16245.ensembleAvgMlErrProb_le` (Theorem 1).
- `Papers.arxiv_2402_16245.exists_staircaseMatrix_mlErrProb_le` (Theorem 2).

## Source correspondence

Corresponds to Section 2.C (Eqs. (6)–(19), Theorems 1 and 2) of
*Random Staircase Generator Matrix Codes: Performance Analysis and Construction*.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter InformationTheory Matrix ProbabilityTheory

namespace Papers.arxiv_2402_16245

/-! ### Layer error events and union bound (Eq. (9)) -/

section LayerUnionBound

/-- Layer-`ℓ` error event $A_\ell$ at received word `y` for ensemble matrix `G`: some message
`u ∈ rightmostOneSet ℓ` has codeword `u ᵥ* G.1` at least as likely as the all-zero codeword `0`. -/
def layerErrorEvent {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y) (w : Fin k → ℕ)
    (ℓ : Fin k) (G : StaircaseEnsemble n k w) (y : Fin n → Y) : Prop :=
  ∃ u ∈ rightmostOneSet ℓ, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y

/-- Definitional unfolding of `layerErrorEvent`. -/
lemma layerErrorEvent_def {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (ℓ : Fin k) (G : StaircaseEnsemble n k w) (y : Fin n → Y) :
    layerErrorEvent W w ℓ G y =
      ∃ u ∈ rightmostOneSet ℓ, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y := rfl

/-- Characterization of `layerErrorEvent`. -/
@[simp, grind =]
theorem layerErrorEvent_iff {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (ℓ : Fin k) (G : StaircaseEnsemble n k w) (y : Fin n → Y) :
    layerErrorEvent W w ℓ G y ↔
      ∃ u ∈ rightmostOneSet ℓ, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y := Iff.rfl

/-- If `y` triggers an ML decoding error against the all-zero message `(msgEquivFin k).symm 0` for
generator matrix `G.1`, then `layerErrorEvent W w ℓ G y` holds for some layer `ℓ : Fin k`. -/
theorem exists_layerErrorEvent_of_mlErr {Y : Type*} {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) {w : Fin k → ℕ} (G : StaircaseEnsemble n k w)
    {y : Fin n → Y}
    (herr : ∃ idx' : Fin (2 ^ k), idx' ≠ (msgEquivFin k).symm 0 ∧
      dmcExtend n W (msgEquivFin k ((msgEquivFin k).symm 0) ᵥ* G.1) y ≤
        dmcExtend n W (msgEquivFin k idx' ᵥ* G.1) y) :
    ∃ ℓ : Fin k, layerErrorEvent W w ℓ G y := by
  obtain ⟨idx', hne, hle⟩ := herr
  have hu_ne : msgEquivFin k idx' ≠ 0 := by
    intro h0
    exact hne ((msgEquivFin k).injective (by simp [h0]))
  obtain ⟨ℓ, hu_mem, _⟩ := existsUnique_rightmostOneSet hu_ne
  refine ⟨ℓ, msgEquivFin k idx', hu_mem, ?_⟩
  have hzero : msgEquivFin k ((msgEquivFin k).symm 0) ᵥ* G.1 = 0 := by simp
  rwa [hzero] at hle

/-- Ensemble probability `Pr { A_ℓ(y) }` that layer `ℓ` triggers an error at output `y`. -/
noncomputable def ensembleLayerErrProb {Y : Type*} {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (w : Fin k → ℕ) (ℓ : Fin k) (y : Fin n → Y) : ℝ :=
  ((@Finset.filter (StaircaseEnsemble n k w)
      (fun G ↦ layerErrorEvent W w ℓ G y) (Classical.decPred _) univ).card : ℝ) /
    (Fintype.card (StaircaseEnsemble n k w) : ℝ)

/-- Definitional unfolding of `ensembleLayerErrProb`. -/
lemma ensembleLayerErrProb_def {Y : Type*} {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (w : Fin k → ℕ) (ℓ : Fin k) (y : Fin n → Y) :
    ensembleLayerErrProb W w ℓ y =
      ((@Finset.filter (StaircaseEnsemble n k w)
          (fun G ↦ layerErrorEvent W w ℓ G y) (Classical.decPred _) univ).card : ℝ) /
        (Fintype.card (StaircaseEnsemble n k w) : ℝ) := rfl

/-- Union bound decomposing the all-zero message ML error probability of a fixed staircase
generator matrix `G` across the `k` layers (Eq. (9)). -/
theorem mlErrProb_zero_le_sum_layerErrorEvent {Y : Type*} [Fintype Y] {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) {w : Fin k → ℕ} (G : StaircaseEnsemble n k w) :
    mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1) ((msgEquivFin k).symm 0) ≤
      ∑ ℓ : Fin k, ∑ y : Fin n → Y,
        @ite ℝ (layerErrorEvent W w ℓ G y) (Classical.propDecidable _)
          (dmcExtend n W 0 y).toReal 0 := by
  classical
  rw [mlErrProb_def, Finset.sum_comm]
  refine sum_le_sum fun y _ ↦ ?_
  have hzero : msgEquivFin k ((msgEquivFin k).symm 0) ᵥ* G.1 = 0 := by simp
  by_cases herr : ∃ idx' : Fin (2 ^ k), idx' ≠ (msgEquivFin k).symm 0 ∧
      dmcExtend n W (msgEquivFin k ((msgEquivFin k).symm 0) ᵥ* G.1) y ≤
        dmcExtend n W (msgEquivFin k idx' ᵥ* G.1) y
  · rw [ite_eq_left herr, hzero]
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_layerErrorEvent_of_mlErr W G herr
    have hnonneg : ∀ ℓ ∈ (univ : Finset (Fin k)),
        0 ≤ @ite ℝ (layerErrorEvent W w ℓ G y) (Classical.propDecidable _)
          (dmcExtend n W 0 y).toReal 0 := by
      intro ℓ _
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    refine le_trans ?_ (single_le_sum hnonneg (mem_univ ℓ₀))
    rw [ite_eq_left hℓ₀]
  · rw [ite_eq_right herr]
    refine sum_nonneg fun ℓ _ ↦ ?_
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Ensemble union bound over layers `ℓ : Fin k` for a BIOS channel (Eq. (9)). -/
theorem ensembleAvgMlErrProb_le_sum_layer {Y : Type*} [Fintype Y] {n k : ℕ}
    {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W) (w : Fin k → ℕ) :
    ensembleAvgMlErrProb W n w ≤
      ∑ ℓ : Fin k, ∑ y : Fin n → Y,
        (dmcExtend n W 0 y).toReal * ensembleLayerErrProb W w ℓ y := by
  classical
  rw [hW.ensembleAvgMlErrProb_eq_mlErrProb_zero]
  have hcard_pos : (0 : ℝ) < Fintype.card (StaircaseEnsemble n k w) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := StaircaseEnsemble n k w))
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun G _ ↦ mlErrProb_zero_le_sum_layerErrorEvent W G) hcard_pos.le).trans_eq ?_
  rw [Finset.sum_comm, sum_div]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_comm, sum_div]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [ensembleLayerErrProb_def]
  have hsum_ite : (∑ G : StaircaseEnsemble n k w,
      @ite ℝ (layerErrorEvent W w ℓ G y) (Classical.propDecidable _)
        (dmcExtend n W 0 y).toReal 0) =
      ((@Finset.filter (StaircaseEnsemble n k w)
          (fun G ↦ layerErrorEvent W w ℓ G y) (Classical.decPred _) univ).card : ℝ) *
        (dmcExtend n W 0 y).toReal := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hsum_ite]
  ring

end LayerUnionBound

/-! ### Gallager union-to-power lemma (Eq. (10)) and Markov bound (Eq. (11)) -/

section GallagerAndMarkov

/-- Gallager's elementary inequality `min 1 x ≤ x ^ γ` for `0 ≤ x` and `0 ≤ γ ≤ 1`. -/
theorem min_one_le_rpow {x γ : ℝ} (hx : 0 ≤ x) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    min 1 x ≤ x ^ γ := by
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_right hx1]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact Real.rpow_nonneg le_rfl γ
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hγ1
  · rw [min_eq_left hx1]
    exact Real.one_le_rpow hx1 hγ0

/-- Conditional pairwise error probability `Pr { P(y | c) ≥ P(y | 0) }` under the uniform
distribution over layer-`ℓ` codewords `{ c : Fin n → ZMod 2 | IsLayerCodeword w ℓ c }`. -/
noncomputable def layerCondPEP {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (ℓ : Fin k) (y : Fin n → Y) : ℝ :=
  ∑ c : Fin n → ZMod 2,
    @ite ℝ (IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
      (Classical.propDecidable _) ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0

/-- Definitional unfolding of `layerCondPEP`. -/
lemma layerCondPEP_def {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (ℓ : Fin k) (y : Fin n → Y) :
    layerCondPEP W w ℓ y =
      ∑ c : Fin n → ZMod 2,
        @ite ℝ (IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
          (Classical.propDecidable _) ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0 := rfl

/-- `layerCondPEP W w ℓ y` is nonnegative. -/
theorem layerCondPEP_nonneg {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (ℓ : Fin k) (y : Fin n → Y) :
    0 ≤ layerCondPEP W w ℓ y := by
  classical
  rw [layerCondPEP_def]
  refine sum_nonneg fun c _ ↦ ?_
  split_ifs
  · exact Real.rpow_nonneg zero_le_two _
  · exact le_rfl

/-- The number of free ensemble coordinates strictly below row `ℓ` is at most the total number
of below-staircase coordinates. -/
theorem staircaseStart_le_card_belowStaircaseCoord {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    staircaseStart w ℓ ≤ Fintype.card (BelowStaircaseCoord n k w) := by
  let f : Fin (staircaseStart w ℓ) → BelowStaircaseCoord n k w := fun j ↦
    ⟨(ℓ, ⟨j.1, by
      have h1 := hw.1 ℓ
      have h2 := staircaseEnd_le_length hw ℓ
      rw [staircaseEnd_eq_start_add] at h2
      omega⟩), j.2⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ h
    have hval := congr_arg (fun p : BelowStaircaseCoord n k w ↦ p.1.2.1) h
    exact Fin.ext hval
  simpa using Fintype.card_le_of_injective f hf

/-- Gallager's union-to-power bound for layer `ℓ` (Eq. (10)): for `0 ≤ γ ≤ 1`,
`ensembleLayerErrProb W w ℓ y ≤ (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) * layerCondPEP W w ℓ y ^ γ`. -/
theorem ensembleLayerErrProb_le_rpow_layerCondPEP {Y : Type*} {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w)
    (ℓ : Fin k) (y : Fin n → Y) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ensembleLayerErrProb W w ℓ y ≤
      (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) * layerCondPEP W w ℓ y ^ γ := by
  classical
  have hcard_ens : (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
      (2 : ℝ) ^ Fintype.card (BelowStaircaseCoord n k w) := by
    rw [card_staircaseEnsemble, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_pos : (0 : ℝ) < Fintype.card (StaircaseEnsemble n k w) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := StaircaseEnsemble n k w))
  have hle_one : ensembleLayerErrProb W w ℓ y ≤ 1 := by
    rw [ensembleLayerErrProb_def]
    refine (div_le_one hcard_pos).mpr ?_
    exact_mod_cast (card_le_univ _)
  have hsingle_u : ∀ u ∈ rightmostOneSet ℓ,
      ((univ.filter fun G : StaircaseEnsemble n k w ↦
        dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y).card : ℝ) /
          (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
        layerCondPEP W w ℓ y := by
    intro u hu
    let S := univ.filter fun G : StaircaseEnsemble n k w ↦
      dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y
    have hfib := card_eq_sum_card_fiberwise
      (f := fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1) (s := S) (t := univ)
      (fun _ _ ↦ mem_univ _)
    have hcard_c : ∀ c : Fin n → ZMod 2,
        ((S.filter fun G ↦ u ᵥ* G.1 = c).card : ℝ) /
          (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
          @ite ℝ (IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
            (Classical.propDecidable _) ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0 := by
      intro c
      by_cases hml : dmcExtend n W 0 y ≤ dmcExtend n W c y
      · have hfilt : S.filter (fun G ↦ u ᵥ* G.1 = c) =
            univ.filter (fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1 = c) := by
          ext G
          simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rwa [h], h⟩⟩
        rw [hfilt, card_staircaseEnsemble_vecMul_eq hw hu c]
        by_cases hlay : IsLayerCodeword w ℓ c
        · rw [ite_eq_left hlay, ite_eq_left ⟨hlay, hml⟩, Nat.cast_pow, Nat.cast_ofNat, hcard_ens]
          have hsub : ((Fintype.card (BelowStaircaseCoord n k w) - staircaseStart w ℓ : ℕ) : ℝ) =
              (Fintype.card (BelowStaircaseCoord n k w) : ℝ) - (staircaseStart w ℓ : ℝ) :=
            Nat.cast_sub (staircaseStart_le_card_belowStaircaseCoord hw ℓ)
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
            ← Real.rpow_sub zero_lt_two, hsub]
          ring_nf
        · rw [ite_eq_right hlay, ite_eq_right (fun h ↦ hlay h.1)]
          simp
      · have hempty : S.filter (fun G ↦ u ᵥ* G.1 = c) = ∅ := by
          ext G
          simp only [S, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩
          exact hml h1
        rw [hempty, card_empty, Nat.cast_zero, zero_div, ite_eq_right (fun h ↦ hml h.2)]
    rw [hfib, Nat.cast_sum, sum_div]
    simp_rw [hcard_c]
    rfl
  have hle_sum : ensembleLayerErrProb W w ℓ y ≤ (2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y := by
    rw [ensembleLayerErrProb_def]
    have hcard_union :
        ((@Finset.filter (StaircaseEnsemble n k w)
            (fun G ↦ layerErrorEvent W w ℓ G y) (Classical.decPred _) univ).card : ℝ) ≤
          ∑ u ∈ rightmostOneSet ℓ,
            ((univ.filter fun G : StaircaseEnsemble n k w ↦
              dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y).card : ℝ) := by
      have hsub : (@Finset.filter (StaircaseEnsemble n k w)
            (fun G ↦ layerErrorEvent W w ℓ G y) (Classical.decPred _) univ) ⊆
          (rightmostOneSet ℓ).biUnion fun u ↦
            univ.filter fun G : StaircaseEnsemble n k w ↦
              dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y := by
        intro G hG
        rcases mem_filter.mp hG with ⟨_, u, hu, hle⟩
        exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ G, hle⟩⟩
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    refine (div_le_div_of_nonneg_right hcard_union hcard_pos.le).trans ?_
    rw [sum_div]
    have hcongr : ∑ u ∈ rightmostOneSet ℓ,
        ((univ.filter fun G : StaircaseEnsemble n k w ↦
          dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y).card : ℝ) /
            (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
        ∑ _u ∈ rightmostOneSet ℓ, layerCondPEP W w ℓ y :=
      sum_congr rfl fun u hu ↦ hsingle_u u hu
    rw [hcongr, sum_const, card_rightmostOneSet ℓ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hmin : ensembleLayerErrProb W w ℓ y ≤ min 1 ((2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y) :=
    le_min hle_one hle_sum
  have hx_nn : 0 ≤ (2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y :=
    mul_nonneg (pow_nonneg zero_le_two _) (layerCondPEP_nonneg W w ℓ y)
  refine hmin.trans ((min_one_le_rpow hx_nn hγ0 hγ1).trans_eq ?_)
  rw [Real.mul_rpow (pow_nonneg zero_le_two _) (layerCondPEP_nonneg W w ℓ y),
    ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two]

/-- Markov's likelihood-ratio bound at `s = 1 / (1 + γ)` for `layerCondPEP` (Eq. (11)). -/
theorem layerCondPEP_le_markov {Y : Type*} {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (w : Fin k → ℕ) (ℓ : Fin k) {y : Fin n → Y}
    (hy0 : 0 < (dmcExtend n W 0 y).toReal) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    layerCondPEP W w ℓ y ≤
      ∑ c : Fin n → ZMod 2,
        (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
          ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
          ((dmcExtend n W c y).toReal / (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ)) := by
  classical
  rw [layerCondPEP_def]
  refine sum_le_sum fun c _ ↦ ?_
  have hs_nn : 0 ≤ 1 / (1 + γ) := one_div_nonneg.mpr (by linarith)
  by_cases hlay : IsLayerCodeword w ℓ c
  · rw [ite_eq_left hlay]
    by_cases hml : dmcExtend n W 0 y ≤ dmcExtend n W c y
    · rw [ite_eq_left ⟨hlay, hml⟩]
      have hreal : (dmcExtend n W 0 y).toReal ≤ (dmcExtend n W c y).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hml
      have hge1 : 1 ≤ (dmcExtend n W c y).toReal / (dmcExtend n W 0 y).toReal :=
        (one_le_div hy0).mpr hreal
      have hpow : 1 ≤ ((dmcExtend n W c y).toReal / (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ)) :=
        Real.one_le_rpow hge1 hs_nn
      calc
        (2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))
          = (2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ)) *
              ((dmcExtend n W c y).toReal / (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ)) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two _)
    · rw [ite_eq_right (fun h ↦ hml h.2)]
      exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hy0.le) _)
  · rw [ite_eq_right hlay, ite_eq_right (fun h ↦ hlay h.1), zero_mul]

end GallagerAndMarkov

/-! ### Three-block memoryless Gallager factorization (Eq. (12)) -/

section MemorylessFactorization

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma toReal_dmcExtend_eq_prod {Y : Type*} {n : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (x : Fin n → ZMod 2) (y : Fin n → Y) :
    (dmcExtend n W x y).toReal = ∏ i : Fin n, (W (x i) (y i)).toReal := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

private lemma sum_zmodTwo_local {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ z : ZMod 2, f z = f 0 + f 1 := by
  rw [← add_sum_erase univ f (mem_univ (0 : ZMod 2))]
  have herase : (univ : Finset (ZMod 2)).erase 0 = {1} := by decide
  rw [herase, sum_singleton]

/-- Three-block memoryless Gallager factorization (Eq. (12)): splitting `Fin n` into the random
prefix `[0, staircaseStart w ℓ)`, the all-ones staircase block
`[staircaseStart w ℓ, staircaseEnd w ℓ)`, and the all-zeros suffix `[staircaseEnd w ℓ, n)`
factors the Gallager sum into
`gallagerZ W (1 / 2) γ ^ staircaseStart w ℓ * gallagerZ W 1 γ ^ w ℓ`. -/
theorem gallager_layer_factorization {Y : Type*} [Fintype Y] {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w)
    (ℓ : Fin k) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ∑ y : Fin n → Y,
      (dmcExtend n W 0 y).toReal ^ (1 / (1 + γ)) *
        (∑ c : Fin n → ZMod 2,
          (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
            ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
            (dmcExtend n W c y).toReal ^ (1 / (1 + γ))) ^ γ =
      gallagerZ W (1 / 2) γ ^ staircaseStart w ℓ * gallagerZ W 1 γ ^ w ℓ := by
  classical
  let a := staircaseStart w ℓ
  let b := staircaseEnd w ℓ
  let s : ℝ := 1 / (1 + γ)
  have hb_eq : b = a + w ℓ := staircaseEnd_eq_start_add w ℓ
  have hb_le : b ≤ n := staircaseEnd_le_length hw ℓ
  have hs_pos : 0 < s := one_div_pos.mpr (by linarith)
  let S₁ : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < a
  let S₂ : Finset (Fin n) := univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b
  let S₃ : Finset (Fin n) := univ.filter fun i : Fin n ↦ b ≤ i.1
  have hcard_S₁ : S₁.card = a := by
    let e₁ : {i : Fin n // i ∈ S₁} ≃ Fin a :=
      { toFun := fun i ↦ ⟨i.1.1, (mem_filter.mp i.2).2⟩
        invFun := fun j ↦ ⟨⟨j.1, by dsimp [a, b] at hb_eq hb_le ⊢; omega⟩,
          mem_filter.mpr ⟨mem_univ _, j.2⟩⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun j ↦ by ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e₁, Fintype.card_fin]
  have hcard_S₂ : S₂.card = w ℓ := by
    let e₂ : {i : Fin n // i ∈ S₂} ≃ Fin (w ℓ) :=
      { toFun := fun i ↦ ⟨i.1.1 - a, by
          have h := (mem_filter.mp i.2).2
          dsimp [a, b] at hb_eq hb_le h ⊢
          omega⟩
        invFun := fun j ↦ ⟨⟨a + j.1, by dsimp [a, b] at hb_eq hb_le ⊢; omega⟩,
          mem_filter.mpr ⟨mem_univ _,
            by dsimp [a, b] at hb_eq hb_le ⊢; omega,
            by dsimp [a, b] at hb_eq hb_le ⊢; omega⟩⟩
        left_inv := fun i ↦ by
          have h := (mem_filter.mp i.2).2
          ext
          dsimp
          omega
        right_inv := fun j ↦ by ext; dsimp; omega }
    rw [← Fintype.card_coe, Fintype.card_congr e₂, Fintype.card_fin]
  have hS₁₂_disj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro i hi₁ hi₂
    have h1 := (mem_filter.mp hi₁).2
    have h2 := (mem_filter.mp hi₂).2
    omega
  have hS₁₂₃_disj : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [disjoint_left]
    intro i hi₁₂ hi₃
    have h3 := (mem_filter.mp hi₃).2
    rcases mem_union.mp hi₁₂ with hi₁ | hi₂
    · have h1 := (mem_filter.mp hi₁).2; omega
    · have h2 := (mem_filter.mp hi₂).2; omega
  have huniv_eq : (univ : Finset (Fin n)) = (S₁ ∪ S₂) ∪ S₃ := by
    ext i
    simp only [S₁, S₂, S₃, mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  let q : Fin n → ZMod 2 → ℝ := fun i z ↦
    if i.1 < a then 1 / 2
    else if i.1 < b then (if z = 1 then 1 else 0)
    else (if z = 0 then 1 else 0)
  have hq_nn : ∀ (i : Fin n) (z : ZMod 2), 0 ≤ q i z := by
    intro i z
    dsimp [q]
    split_ifs <;> norm_num
  have hprod_q : ∀ c : Fin n → ZMod 2,
      (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
        ((2 : ℝ) ^ (-(a : ℝ))) 0) = ∏ i : Fin n, q i (c i) := by
    intro c
    have hsplit_prod : ∏ i : Fin n, q i (c i) =
        (∏ i ∈ S₁, q i (c i)) * (∏ i ∈ S₂, q i (c i)) * (∏ i ∈ S₃, q i (c i)) := by
      conv_lhs => rw [huniv_eq, prod_union hS₁₂₃_disj, prod_union hS₁₂_disj]
    have hp₁ : ∏ i ∈ S₁, q i (c i) = (2 : ℝ) ^ (-(a : ℝ)) := by
      have hcongr : ∏ i ∈ S₁, q i (c i) = ∏ _i ∈ S₁, (1 / 2 : ℝ) :=
        prod_congr rfl fun i hi ↦ by simp [q, (mem_filter.mp hi).2]
      rw [hcongr, prod_const, hcard_S₁, one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_neg zero_le_two]
    by_cases hc : IsLayerCodeword w ℓ c
    · rw [ite_eq_left hc, hsplit_prod, hp₁]
      have hp₂ : ∏ i ∈ S₂, q i (c i) = 1 :=
        prod_eq_one fun i hi ↦ by
          rcases (mem_filter.mp hi).2 with ⟨hlo, hhi⟩
          simp [q, not_lt.mpr hlo, hhi, hc.1 i hlo hhi]
      have hp₃ : ∏ i ∈ S₃, q i (c i) = 1 :=
        prod_eq_one fun i hi ↦ by
          have hhi := (mem_filter.mp hi).2
          have h1 : ¬ i.1 < a := by omega
          have h2 : ¬ i.1 < b := not_lt.mpr hhi
          simp [q, h1, h2, hc.2 i hhi]
      rw [hp₂, hp₃, mul_one, mul_one]
    · rw [ite_eq_right hc, hsplit_prod]
      by_cases hmid : ∀ i : Fin n, a ≤ i.1 → i.1 < b → c i = 1
      · have hnot_end : ¬ ∀ i : Fin n, b ≤ i.1 → c i = 0 := fun hend ↦ hc ⟨hmid, hend⟩
        push Not at hnot_end
        obtain ⟨i₀, hi₀_b, hi₀_ne⟩ := hnot_end
        have hi₀_mem : i₀ ∈ S₃ := mem_filter.mpr ⟨mem_univ _, hi₀_b⟩
        have h1 : ¬ i₀.1 < a := by omega
        have h2 : ¬ i₀.1 < b := not_lt.mpr hi₀_b
        have hq0 : q i₀ (c i₀) = 0 := by simp [q, h1, h2, hi₀_ne]
        rw [prod_eq_zero hi₀_mem hq0, mul_zero]
      · push Not at hmid
        obtain ⟨i₀, hi₀_a, hi₀_b, hi₀_ne⟩ := hmid
        have hi₀_mem : i₀ ∈ S₂ := mem_filter.mpr ⟨mem_univ _, hi₀_a, hi₀_b⟩
        have hq0 : q i₀ (c i₀) = 0 := by simp [q, not_lt.mpr hi₀_a, hi₀_b, hi₀_ne]
        rw [prod_eq_zero hi₀_mem hq0, mul_zero, zero_mul]
  let B : Fin n → Y → ℝ := fun i yi ↦ ∑ z : ZMod 2, q i z * (W z yi).toReal ^ s
  have hB_nn : ∀ (i : Fin n) (yi : Y), 0 ≤ B i yi := fun i yi ↦
    sum_nonneg fun z _ ↦ mul_nonneg (hq_nn i z) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hinner : ∀ y : Fin n → Y,
      ∑ c : Fin n → ZMod 2,
        (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
          ((2 : ℝ) ^ (-(a : ℝ))) 0) *
          (dmcExtend n W c y).toReal ^ s = ∏ i : Fin n, B i (y i) := by
    intro y
    have hterm : ∀ c : Fin n → ZMod 2,
        (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
          ((2 : ℝ) ^ (-(a : ℝ))) 0) *
          (dmcExtend n W c y).toReal ^ s =
          ∏ i : Fin n, (q i (c i) * (W (c i) (y i)).toReal ^ s) := by
      intro c
      rw [hprod_q c, toReal_dmcExtend_eq_prod,
        finset_prod_rpow univ _ (fun _ _ ↦ ENNReal.toReal_nonneg), prod_mul_distrib]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun (i : Fin n) (z : ZMod 2) ↦ q i z * (W z (y i)).toReal ^ s).symm
  have houter : ∀ y : Fin n → Y,
      (dmcExtend n W 0 y).toReal ^ s * (∏ i : Fin n, B i (y i)) ^ γ =
        ∏ i : Fin n, ((W 0 (y i)).toReal ^ s * B i (y i) ^ γ) := by
    intro y
    rw [toReal_dmcExtend_eq_prod,
      finset_prod_rpow univ _ (fun _ _ ↦ ENNReal.toReal_nonneg),
      finset_prod_rpow univ _ (fun i _ ↦ hB_nn i (y i)),
      ← prod_mul_distrib]
    rfl
  change ∑ y : Fin n → Y,
      (dmcExtend n W 0 y).toReal ^ s *
        (∑ c : Fin n → ZMod 2,
          (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
            ((2 : ℝ) ^ (-(a : ℝ))) 0) *
            (dmcExtend n W c y).toReal ^ s) ^ γ = _
  simp_rw [hinner]
  simp_rw [houter]
  rw [← Fintype.prod_sum fun (i : Fin n) (yi : Y) ↦ (W 0 yi).toReal ^ s * B i yi ^ γ]
  rw [huniv_eq, prod_union hS₁₂₃_disj, prod_union hS₁₂_disj]
  have hblk₁ : ∏ i ∈ S₁, ∑ yi : Y, (W 0 yi).toReal ^ s * B i yi ^ γ =
      gallagerZ W (1 / 2) γ ^ a := by
    have hcongr : ∀ i ∈ S₁, ∑ yi : Y, (W 0 yi).toReal ^ s * B i yi ^ γ =
        gallagerZ W (1 / 2) γ := by
      intro i hi
      have hia : i.1 < a := (mem_filter.mp hi).2
      refine sum_congr rfl fun yi _ ↦ ?_
      have hB_eq : B i yi =
          (1 - (1 / 2 : ℝ)) * (W 0 yi).toReal ^ s + (1 / 2 : ℝ) * (W 1 yi).toReal ^ s := by
        dsimp [B]
        rw [sum_zmodTwo_local]
        simp only [q, hia, ↓reduceIte]
        ring
      rw [hB_eq]
    rw [prod_congr rfl hcongr, prod_const, hcard_S₁]
  have hblk₂ : ∏ i ∈ S₂, ∑ yi : Y, (W 0 yi).toReal ^ s * B i yi ^ γ =
      gallagerZ W 1 γ ^ w ℓ := by
    have hcongr : ∀ i ∈ S₂, ∑ yi : Y, (W 0 yi).toReal ^ s * B i yi ^ γ =
        gallagerZ W 1 γ := by
      intro i hi
      rcases (mem_filter.mp hi).2 with ⟨hia, hib⟩
      refine sum_congr rfl fun yi _ ↦ ?_
      have hB_eq : B i yi =
          (1 - (1 : ℝ)) * (W 0 yi).toReal ^ s + (1 : ℝ) * (W 1 yi).toReal ^ s := by
        dsimp [B]
        rw [sum_zmodTwo_local]
        simp only [q, not_lt.mpr hia, hib, ↓reduceIte, zero_ne_one]
        ring
      rw [hB_eq]
    rw [prod_congr rfl hcongr, prod_const, hcard_S₂]
  have hblk₃ : ∏ i ∈ S₃, ∑ yi : Y, (W 0 yi).toReal ^ s * B i yi ^ γ = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    have hib : b ≤ i.1 := (mem_filter.mp hi).2
    have h1 : ¬ i.1 < a := by omega
    have h2 : ¬ i.1 < b := not_lt.mpr hib
    have hcongr : ∑ yi : Y, (W 0 yi).toReal ^ s * B i yi ^ γ =
        ∑ yi : Y, (W 0 yi).toReal := by
      refine sum_congr rfl fun yi _ ↦ ?_
      have hB_eq : B i yi = (W 0 yi).toReal ^ s := by
        dsimp [B, q]
        rw [sum_zmodTwo_local]
        simp only [h1, h2, ↓reduceIte, one_ne_zero]
        ring
      have hexp : s + s * γ = 1 := by
        dsimp [s]
        field_simp
      rw [hB_eq, ← Real.rpow_mul ENNReal.toReal_nonneg,
        ← Real.rpow_add' ENNReal.toReal_nonneg (by rw [hexp]; exact one_ne_zero), hexp,
        Real.rpow_one]
    rw [hcongr, PMF.sum_toReal_eq_one (W 0)]
  rw [hblk₁, hblk₂, hblk₃, mul_one]

end MemorylessFactorization

/-! ### Theorem 1: Random coding upper bound on ensemble average FER (Eq. (6)) -/

section TheoremOne

private lemma gallagerZ_one_nonneg {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (γ : ℝ) :
    0 ≤ gallagerZ W 1 γ := by
  refine sum_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ?_
  refine Real.rpow_nonneg ?_ _
  simp only [sub_self, zero_mul, zero_add, one_mul]
  exact Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Fixed-`γ` Gallager upper bound on the layer-`ℓ` ensemble error contribution for `0 ≤ γ ≤ 1`. -/
theorem layer_errProb_le_at {Y : Type*} [Fintype Y] {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w)
    (ℓ : Fin k) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * ensembleLayerErrProb W w ℓ y ≤
      (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) *
        gallagerZ W (1 / 2) γ ^ staircaseStart w ℓ * gallagerZ W 1 γ ^ w ℓ := by
  classical
  have hs_pos : 0 < 1 / (1 + γ) := one_div_pos.mpr (by linarith)
  have hterm : ∀ y : Fin n → Y,
      (dmcExtend n W 0 y).toReal * ensembleLayerErrProb W w ℓ y ≤
        (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) *
          ((dmcExtend n W 0 y).toReal ^ (1 / (1 + γ)) *
            (∑ c : Fin n → ZMod 2,
              (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
                ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
                (dmcExtend n W c y).toReal ^ (1 / (1 + γ))) ^ γ) := by
    intro y
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := dmcExtend n W 0 y)) with hy0 | hy0
    · rw [← hy0, zero_mul, Real.zero_rpow hs_pos.ne', zero_mul, mul_zero]
    · set p₀ : ℝ := (dmcExtend n W 0 y).toReal
      set s : ℝ := 1 / (1 + γ)
      have hstep1 := mul_le_mul_of_nonneg_left
        (ensembleLayerErrProb_le_rpow_layerCondPEP W hw ℓ y hγ0 hγ1) hy0.le
      have hmarkov_pow : layerCondPEP W w ℓ y ^ γ ≤
          (∑ c : Fin n → ZMod 2,
            (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
              ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
              ((dmcExtend n W c y).toReal / p₀) ^ s) ^ γ :=
        Real.rpow_le_rpow (layerCondPEP_nonneg W w ℓ y)
          (layerCondPEP_le_markov W w ℓ hy0 hγ0) hγ0
      have hsum_pull :
          (∑ c : Fin n → ZMod 2,
            (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
              ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
              ((dmcExtend n W c y).toReal / p₀) ^ s) =
          (∑ c : Fin n → ZMod 2,
            (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
              ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
              (dmcExtend n W c y).toReal ^ s) * p₀ ^ (-s) := by
        rw [sum_mul]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [Real.div_rpow ENNReal.toReal_nonneg hy0.le, div_eq_mul_inv,
          ← Real.rpow_neg hy0.le]
        ring
      have hsum_nn : 0 ≤ ∑ c : Fin n → ZMod 2,
          (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
            ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
            (dmcExtend n W c y).toReal ^ s := by
        refine sum_nonneg fun c _ ↦ mul_nonneg ?_ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        split_ifs
        · exact Real.rpow_nonneg zero_le_two _
        · exact le_rfl
      have hpow_pull :
          ((∑ c : Fin n → ZMod 2,
            (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
              ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
              (dmcExtend n W c y).toReal ^ s) * p₀ ^ (-s)) ^ γ =
          (∑ c : Fin n → ZMod 2,
            (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
              ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
              (dmcExtend n W c y).toReal ^ s) ^ γ * p₀ ^ (-s * γ) := by
        rw [Real.mul_rpow hsum_nn (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le]
      have hp_comb : p₀ * p₀ ^ (-s * γ) = p₀ ^ s := by
        have hexp : (1 : ℝ) + (-s * γ) = s := by
          dsimp [s]
          field_simp
          ring
        conv_lhs =>
          arg 1
          rw [← Real.rpow_one p₀]
        rw [← Real.rpow_add hy0, hexp]
      calc
        p₀ * ensembleLayerErrProb W w ℓ y
          ≤ p₀ * ((2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) * layerCondPEP W w ℓ y ^ γ) := hstep1
        _ ≤ p₀ * ((2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) *
              ((∑ c : Fin n → ZMod 2,
                (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
                  ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
                  (dmcExtend n W c y).toReal ^ s) ^ γ * p₀ ^ (-s * γ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
              (Real.rpow_nonneg zero_le_two _)) hy0.le
            rwa [hsum_pull, hpow_pull] at hmarkov_pow
        _ = (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) * ((p₀ * p₀ ^ (-s * γ)) *
              (∑ c : Fin n → ZMod 2,
                (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
                  ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
                  (dmcExtend n W c y).toReal ^ s) ^ γ) := by ring
        _ = (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) * (p₀ ^ s *
              (∑ c : Fin n → ZMod 2,
                (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
                  ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
                  (dmcExtend n W c y).toReal ^ s) ^ γ) := by rw [hp_comb]
  calc
    ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * ensembleLayerErrProb W w ℓ y
      ≤ ∑ y : Fin n → Y, (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) *
          ((dmcExtend n W 0 y).toReal ^ (1 / (1 + γ)) *
            (∑ c : Fin n → ZMod 2,
              (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
                ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
                (dmcExtend n W c y).toReal ^ (1 / (1 + γ))) ^ γ) :=
        sum_le_sum fun y _ ↦ hterm y
    _ = (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) *
          (∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal ^ (1 / (1 + γ)) *
            (∑ c : Fin n → ZMod 2,
              (@ite ℝ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
                ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) *
                (dmcExtend n W c y).toReal ^ (1 / (1 + γ))) ^ γ) := by rw [← mul_sum]
    _ = (2 : ℝ) ^ ((ℓ.1 : ℝ) * γ) *
          gallagerZ W (1 / 2) γ ^ staircaseStart w ℓ * gallagerZ W 1 γ ^ w ℓ := by
        rw [gallager_layer_factorization W hw ℓ hγ0, mul_assoc]

/-- **Theorem 1 (Random coding error-exponent bound for SGMCs, Eq. (6))**: for any BIOS discrete
memoryless channel `W` and any staircase profile `w`, the ensemble average ML frame error
probability is bounded by
`∑ ℓ : Fin k, (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ)`. -/
theorem ensembleAvgMlErrProb_le {Y : Type*} [Fintype Y] {n k : ℕ}
    {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) :
    ensembleAvgMlErrProb W n w ≤
      ∑ ℓ : Fin k, (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ) := by
  refine (ensembleAvgMlErrProb_le_sum_layer hW w).trans (sum_le_sum fun ℓ _ ↦ ?_)
  set L : ℝ := ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * ensembleLayerErrProb W w ℓ y
  have hn_pos : (0 : ℝ) < staircaseEnd w ℓ := Nat.cast_pos.mpr (staircaseEnd_pos hw ℓ)
  have hall_γ : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      L ≤ (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponentAt W w ℓ γ) := by
    rintro γ ⟨hγ0, hγ1⟩
    have hstep := layer_errProb_le_at W hw ℓ hγ0 hγ1
    rcases eq_or_lt_of_le (gallagerZ_one_nonneg W γ) with hZ1 | hZ1
    · have hw_ne : w ℓ ≠ 0 := by have := hw.1 ℓ; omega
      rw [← hZ1, zero_pow hw_ne, mul_zero] at hstep
      exact hstep.trans (Real.rpow_nonneg zero_le_two _)
    · have hZ0 : 0 < gallagerZ W (1 / 2) γ := (gallagerZ_half_pos_and_le_one W hγ0 hγ1).1
      have hpow0 : gallagerZ W (1 / 2) γ ^ staircaseStart w ℓ =
          (2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ) * gallagerE0 W (1 / 2) γ) := by
        have hE : -gallagerE0 W (1 / 2) γ = Real.logb 2 (gallagerZ W (1 / 2) γ) := neg_neg _
        have hbase : gallagerZ W (1 / 2) γ = (2 : ℝ) ^ (-gallagerE0 W (1 / 2) γ) := by
          rw [hE, Real.rpow_logb zero_lt_two (by norm_num) hZ0]
        rw [hbase, ← Real.rpow_natCast ((2 : ℝ) ^ (-gallagerE0 W (1 / 2) γ)),
          ← Real.rpow_mul zero_le_two]
        ring_nf
      have hpow1 : gallagerZ W 1 γ ^ w ℓ =
          (2 : ℝ) ^ (-(w ℓ : ℝ) * gallagerE0 W 1 γ) := by
        have hE : -gallagerE0 W 1 γ = Real.logb 2 (gallagerZ W 1 γ) := neg_neg _
        have hbase : gallagerZ W 1 γ = (2 : ℝ) ^ (-gallagerE0 W 1 γ) := by
          rw [hE, Real.rpow_logb zero_lt_two (by norm_num) hZ1]
        rw [hbase, ← Real.rpow_natCast ((2 : ℝ) ^ (-gallagerE0 W 1 γ)),
          ← Real.rpow_mul zero_le_two]
        ring_nf
      rw [hpow0, hpow1, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two] at hstep
      refine hstep.trans_eq ?_
      congr 1
      have hdef : sgmcExponentAt W w ℓ γ =
          ((staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W (1 / 2) γ +
            ((w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W 1 γ -
              γ * partialRate w ℓ := rfl
      rw [hdef, partialRate_def]
      field_simp [hn_pos.ne']
      ring
  rcases le_or_gt L 0 with hL_le | hL_pos
  · exact hL_le.trans (Real.rpow_nonneg zero_le_two _)
  · have hsup_le : sgmcExponent W w ℓ ≤ -Real.logb 2 L / (staircaseEnd w ℓ : ℝ) := by
      refine csSup_le ⟨sgmcExponentAt W w ℓ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      have h2 := hall_γ γ hγ
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hL_pos h2
      rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
      rw [le_div_iff₀ hn_pos]
      linarith
    have hexp_le : Real.logb 2 L ≤ -(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ := by
      rw [le_div_iff₀ hn_pos] at hsup_le
      linarith
    calc
      L = (2 : ℝ) ^ Real.logb 2 L :=
        (Real.rpow_logb zero_lt_two (by norm_num) hL_pos).symm
      _ ≤ (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le

end TheoremOne

/-! ### Theorem 2: Capacity-achieving existence theorem for SGMCs -/

section TheoremTwo

private lemma infoCapacity_le_one_of_isBIOSChannel {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W) :
    infoCapacity W ≤ 1 := by
  rw [hW.infoCapacity_eq_partialMutualInfoZero_half, partialMutualInfoZero_def,
    ← PMF.sum_toReal_eq_one (W 0)]
  refine sum_le_sum fun y _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W 0 y)) with ha0 | ha_pos
  · simp [← ha0]
  · have hout_ge : (1 / 2 : ℝ) * (W 0 y).toReal ≤ outputProbAt W (1 / 2) y := by
      rw [outputProbAt_def]
      have h1 : 0 ≤ (1 / 2 : ℝ) * (W 1 y).toReal :=
        mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      linarith
    have hout_pos : 0 < outputProbAt W (1 / 2) y :=
      lt_of_lt_of_le (mul_pos (by norm_num) ha_pos) hout_ge
    have hdiv_le2 : (W 0 y).toReal / outputProbAt W (1 / 2) y ≤ 2 := by
      rw [div_le_iff₀ hout_pos]
      linarith
    have hlog_le1 : Real.logb 2 ((W 0 y).toReal / outputProbAt W (1 / 2) y) ≤ 1 := by
      calc
        Real.logb 2 ((W 0 y).toReal / outputProbAt W (1 / 2) y)
          ≤ Real.logb 2 2 :=
            Real.logb_le_logb_of_le (by norm_num) (div_pos ha_pos hout_pos) hdiv_le2
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hlog_le1 ha_pos.le

private lemma tendsto_natCast_mul_two_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ (-α * (n : ℝ))) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < α * Real.log 2 := mul_pos hα hlog2
  have hbase : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlin : Tendsto (fun n : ℕ ↦ (α * Real.log 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have hcomp : Tendsto (fun n : ℕ ↦
      (1 / (α * Real.log 2)) * (((α * Real.log 2) * (n : ℝ)) ^ 1 *
        Real.exp (-((α * Real.log 2) * (n : ℝ))))) atTop (𝓝 0) := by
    simpa using (hbase.comp hlin).const_mul (1 / (α * Real.log 2))
  refine hcomp.congr fun n ↦ ?_
  rw [Real.rpow_def_of_pos zero_lt_two, pow_one]
  have hexp : Real.log 2 * (-α * (n : ℝ)) = -((α * Real.log 2) * (n : ℝ)) := by ring
  rw [hexp]
  field_simp [hc.ne']

private lemma exists_ensemble_avgMlErrProb_le {Y : Type*} [Fintype Y] {n k : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (w : Fin k → ℕ) {ε : ℝ}
    (hens : ensembleAvgMlErrProb W n w ≤ ε) :
    ∃ G : StaircaseEnsemble n k w,
      avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1) ≤ ε := by
  by_contra hall
  push Not at hall
  have hcard_pos : (0 : ℝ) < Fintype.card (StaircaseEnsemble n k w) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := StaircaseEnsemble n k w))
  have hsum_gt : (Fintype.card (StaircaseEnsemble n k w) : ℝ) * ε <
      ∑ G : StaircaseEnsemble n k w,
        avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1) := by
    have hconst : (Fintype.card (StaircaseEnsemble n k w) : ℝ) * ε =
        ∑ _G : StaircaseEnsemble n k w, ε := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [hconst]
    exact sum_lt_sum_of_nonempty univ_nonempty fun G _ ↦ hall G
  rw [ensembleAvgMlErrProb_def, div_le_iff₀ hcard_pos, mul_comm] at hens
  linarith

private lemma eq_zero_or_eq_one_zmodTwo (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma avgMlErrProb_eq_zero_of_gallagerZ_one_one_eq_zero {Y : Type*} [Fintype Y]
    {n k : ℕ} {W : DiscreteChannel (ZMod 2) Y} (hZ1 : gallagerZ W 1 1 = 0)
    {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) (G : StaircaseEnsemble n k w) :
    avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1) = 0 := by
  classical
  have hprod_zero : ∀ y : Y, W 0 y = 0 ∨ W 1 y = 0 := by
    intro y
    have hterm0 : (W 0 y).toReal ^ (1 / (1 + (1 : ℝ))) *
        ((1 - (1 : ℝ)) * (W 0 y).toReal ^ (1 / (1 + (1 : ℝ))) +
          (1 : ℝ) * (W 1 y).toReal ^ (1 / (1 + (1 : ℝ)))) ^ (1 : ℝ) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun y' _ ↦ mul_nonneg
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (by
          simp only [sub_self, zero_mul, zero_add, one_mul]
          exact Real.rpow_nonneg ENNReal.toReal_nonneg _) _)).mp hZ1 y (mem_univ y)
    simp only [sub_self, zero_mul, zero_add, one_mul, Real.rpow_one] at hterm0
    rcases mul_eq_zero.mp hterm0 with h0 | h1
    · left
      have hr0 := (Real.rpow_eq_zero ENNReal.toReal_nonneg (by norm_num)).mp h0
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.zero_ne_top).mp hr0
    · right
      have hr1 := (Real.rpow_eq_zero ENNReal.toReal_nonneg (by norm_num)).mp h1
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.zero_ne_top).mp hr1
  have hlin := Fintype.linearIndependent_iff.mp (G.2.linearIndependent_rows hw)
  rw [avgMlErrProb_def]
  have hzero_m : ∀ m : Fin (2 ^ k),
      mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1) m = 0 := by
    intro m
    rw [mlErrProb_def]
    refine sum_eq_zero fun y _ ↦ ?_
    split_ifs with hex
    · obtain ⟨m', hm'_ne, hle⟩ := hex
      have hu_ne : msgEquivFin k m ≠ msgEquivFin k m' := fun h ↦
        hm'_ne ((msgEquivFin k).injective h).symm
      have hc_ne : msgEquivFin k m ᵥ* G.1 ≠ msgEquivFin k m' ᵥ* G.1 := by
        intro hc_eq
        have hsub : (msgEquivFin k m - msgEquivFin k m') ᵥ* G.1 = 0 := by
          rw [Matrix.sub_vecMul, hc_eq, sub_self]
        have h0 : msgEquivFin k m - msgEquivFin k m' = 0 := by
          ext i
          refine hlin (msgEquivFin k m - msgEquivFin k m') ?_ i
          ext j
          have hj := congr_fun hsub j
          simpa [Matrix.vecMul, dotProduct, mul_comm] using hj
        exact hu_ne (sub_eq_zero.mp h0)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hc_ne
      have hdisj : dmcExtend n W (msgEquivFin k m ᵥ* G.1) y = 0 ∨
          dmcExtend n W (msgEquivFin k m' ᵥ* G.1) y = 0 := by
        rcases hprod_zero (y j) with hw0 | hw1
        · rcases eq_zero_or_eq_one_zmodTwo ((msgEquivFin k m ᵥ* G.1) j) with ha0 | ha1
          · left
            rw [dmcExtend_apply, PMF.pi_apply]
            exact prod_eq_zero (mem_univ j) (by rw [ha0, hw0])
          · have hb0 : (msgEquivFin k m' ᵥ* G.1) j = 0 := by
              rcases eq_zero_or_eq_one_zmodTwo ((msgEquivFin k m' ᵥ* G.1) j) with hb0 | hb1
              · exact hb0
              · exact absurd (ha1.trans hb1.symm) hj
            right
            rw [dmcExtend_apply, PMF.pi_apply]
            exact prod_eq_zero (mem_univ j) (by rw [hb0, hw0])
        · rcases eq_zero_or_eq_one_zmodTwo ((msgEquivFin k m ᵥ* G.1) j) with ha0 | ha1
          · have hb1 : (msgEquivFin k m' ᵥ* G.1) j = 1 := by
              rcases eq_zero_or_eq_one_zmodTwo ((msgEquivFin k m' ᵥ* G.1) j) with hb0 | hb1
              · exact absurd (ha0.trans hb0.symm) hj
              · exact hb1
            right
            rw [dmcExtend_apply, PMF.pi_apply]
            exact prod_eq_zero (mem_univ j) (by rw [hb1, hw1])
          · left
            rw [dmcExtend_apply, PMF.pi_apply]
            exact prod_eq_zero (mem_univ j) (by rw [ha1, hw1])
      have hcm0 : dmcExtend n W (msgEquivFin k m ᵥ* G.1) y = 0 := by
        rcases hdisj with h0 | h0'
        · exact h0
        · rw [h0'] at hle
          exact le_bot_iff.mp hle
      rw [hcm0]
      simp
    · rfl
  simp [hzero_m]

/-- **Theorem 2 (Capacity-achieving existence theorem for SGMCs)**: for any non-degenerate BIOS
discrete memoryless channel `W` (`W 0 ≠ W 1`) and any `ε > 0` and `0 < δ < infoCapacity W`, there
exists a threshold blocklength `n_T : ℕ` such that for every `n ≥ n_T`, letting
`k := Nat.ceil ((n : ℝ) * (infoCapacity W - δ))`, we have
`infoCapacity W - δ ≤ (k : ℝ) / (n : ℝ)` and `(k : ℝ) / (n : ℝ) < infoCapacity W`, and there
exist a staircase profile `w` (`IsStaircaseProfile n k w`) and a staircase generator matrix `G`
(`IsStaircaseMatrix w G`) whose average ML frame error probability satisfies
`avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G) ≤ ε`. -/
theorem exists_staircaseMatrix_mlErrProb_le {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W) (hne : W 0 ≠ W 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδC : δ < infoCapacity W) :
    ∃ n_T : ℕ, ∀ n : ℕ, n_T ≤ n →
      let k := Nat.ceil ((n : ℝ) * (infoCapacity W - δ))
      infoCapacity W - δ ≤ (k : ℝ) / (n : ℝ) ∧
        (k : ℝ) / (n : ℝ) < infoCapacity W ∧
        ∃ (w : Fin k → ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)),
          IsStaircaseProfile n k w ∧ IsStaircaseMatrix w G ∧
            avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G) ≤ ε := by
  have hC_pos : 0 < infoCapacity W := hW.infoCapacity_pos_of_ne hne
  have hC_le1 : infoCapacity W ≤ 1 := infoCapacity_le_one_of_isBIOSChannel hW
  set R₀ : ℝ := infoCapacity W - δ
  set R_bound : ℝ := infoCapacity W - δ / 2
  have hR₀_pos : 0 < R₀ := sub_pos.mpr hδC
  have hR_bound_lt_C : R_bound < infoCapacity W := by dsimp [R_bound]; linarith
  have hR_bound_lt1 : R_bound < 1 := lt_of_lt_of_le hR_bound_lt_C hC_le1
  have h1mR_pos : 0 < 1 - R_bound := sub_pos.mpr hR_bound_lt1
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge
    (max 1 (max (2 / δ) (max (2 / R₀) (max (2 / (1 - R_bound)) (1 / (R₀ * (1 - R_bound)))))))
  have hrate_props : ∀ n : ℕ, N₀ ≤ n →
      let k := Nat.ceil ((n : ℝ) * R₀)
      (infoCapacity W - δ ≤ (k : ℝ) / (n : ℝ)) ∧
        ((k : ℝ) / (n : ℝ) ≤ R_bound) ∧
        (2 ≤ k) ∧
        (k + 2 ≤ n) ∧
        ((n : ℝ) ≤ (k : ℝ) / R₀) := by
    intro n hn
    have hn_ge : max 1 (max (2 / δ) (max (2 / R₀)
        (max (2 / (1 - R_bound)) (1 / (R₀ * (1 - R_bound)))))) ≤ (n : ℝ) :=
      hN₀.trans (Nat.cast_le.mpr hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_δ : 2 / δ ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
    have hn_R₀ : 2 / R₀ ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_ge
    have hn_1mR : 2 / (1 - R_bound) ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_ge
    set k := Nat.ceil ((n : ℝ) * R₀)
    have hk_ge : (n : ℝ) * R₀ ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < (n : ℝ) * R₀ + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hR₀_pos.le)
    have hlow : infoCapacity W - δ ≤ (k : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      dsimp [R₀] at hk_ge
      linarith
    have hup : (k : ℝ) / (n : ℝ) ≤ R_bound := by
      rw [div_le_iff₀ hn_pos, div_le_iff₀ hδ0] at *
      dsimp [R₀, R_bound] at hk_lt ⊢
      linarith
    have hk2 : 2 ≤ k := by
      have h2_le : (2 : ℝ) ≤ (k : ℝ) := by
        rw [div_le_iff₀ hR₀_pos] at hn_R₀
        linarith
      exact_mod_cast h2_le
    have hk_n2 : k + 2 ≤ n := by
      have hk_le_Rn : (k : ℝ) ≤ R_bound * (n : ℝ) := (div_le_iff₀ hn_pos).mp hup
      have h2_le : 2 ≤ (n : ℝ) * (1 - R_bound) := (div_le_iff₀ h1mR_pos).mp hn_1mR
      have hreal : (k : ℝ) + 2 ≤ (n : ℝ) := by linarith
      exact_mod_cast hreal
    have hn_kR₀ : (n : ℝ) ≤ (k : ℝ) / R₀ := by
      rw [le_div_iff₀ hR₀_pos]
      linarith
    exact ⟨hlow, hup, hk2, hk_n2, hn_kR₀⟩
  rcases eq_or_lt_of_le (gallagerZ_one_nonneg W 1) with hZ1_zero | hZ1_pos
  · refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hlow, hup, hk2, hk_n2, _⟩ := hrate_props n hn
    set k := Nat.ceil ((n : ℝ) * R₀)
    let w := nuProfile n k 1
    have hw : IsStaircaseProfile n k w := isStaircaseProfile_nuProfile hk2 le_rfl (by omega)
    let G : StaircaseEnsemble n k w := Classical.arbitrary (StaircaseEnsemble n k w)
    refine ⟨hlow, lt_of_le_of_lt hup hR_bound_lt_C, w, G.1, hw, G.2, ?_⟩
    rw [avgMlErrProb_eq_zero_of_gallagerZ_one_one_eq_zero hZ1_zero.symm hw G]
    exact hε.le
  · obtain ⟨E_star, hE_pos, hE_spec⟩ :=
      exists_pos_sgmcExponent_of_lt_capacity hW hZ1_pos hR_bound_lt_C
    set c : ℝ := (1 - R_bound) / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hα_pos : 0 < E_star * c := mul_pos hE_pos hc_pos
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp ((tendsto_natCast_mul_two_rpow_neg hα_pos).eventually (Iic_mem_nhds hε))
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    obtain ⟨hlow, hup, hk2, hk_n2, hn_kR₀⟩ := hrate_props n (le_trans (le_max_left _ _) hn)
    set k := Nat.ceil ((n : ℝ) * R₀)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk_n2
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let w₀ := max (Nat.ceil ((n : ℝ) / (k : ℝ))) (Nat.ceil (((n - (k - 1) : ℕ) : ℝ) / 2))
    have hw₀_pos : 1 ≤ w₀ := by
      have hceil1 : 1 ≤ Nat.ceil ((n : ℝ) / (k : ℝ)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hn_pos hk_pos)).ne'
      exact le_trans hceil1 (le_max_left _ _)
    have hw₀_ceil : n ≤ k * w₀ := by
      have hle_w₀ : (Nat.ceil ((n : ℝ) / (k : ℝ)) : ℝ) ≤ (w₀ : ℝ) :=
        Nat.cast_le.mpr (le_max_left _ _)
      have hdiv_le : (n : ℝ) / (k : ℝ) ≤ (w₀ : ℝ) := (Nat.le_ceil _).trans hle_w₀
      have hdiv_mul : (n : ℝ) ≤ (w₀ : ℝ) * (k : ℝ) := (div_le_iff₀ hk_pos).mp hdiv_le
      have hreal : (n : ℝ) ≤ (k : ℝ) * (w₀ : ℝ) := by linarith
      exact_mod_cast hreal
    have hw₀_hi : w₀ + (k - 1) ≤ n := by
      have hn_prod : 1 / (R₀ * (1 - R_bound)) ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          (hN₀.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
      have hk_le_Rn : (k : ℝ) ≤ R_bound * (n : ℝ) := (div_le_iff₀ hn_pos).mp hup
      have h1_le : 1 ≤ (1 - R_bound) * (n : ℝ) * R₀ := by
        have h1' : 1 ≤ (n : ℝ) * (R₀ * (1 - R_bound)) :=
          (div_le_iff₀ (mul_pos hR₀_pos h1mR_pos)).mp hn_prod
        linarith
      have hdiv_le_inv : (n : ℝ) / (k : ℝ) ≤ 1 / R₀ := by
        rw [div_le_div_iff₀ hk_pos hR₀_pos, one_mul]
        exact (le_div_iff₀ hR₀_pos).mp hn_kR₀
      have hsub_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ k)
      have hbranch1 : Nat.ceil ((n : ℝ) / (k : ℝ)) + (k - 1) ≤ n := by
        have hlt1 : (Nat.ceil ((n : ℝ) / (k : ℝ)) : ℝ) < (n : ℝ) / (k : ℝ) + 1 :=
          Nat.ceil_lt_add_one (div_nonneg hn_pos.le hk_pos.le)
        have hreal : (Nat.ceil ((n : ℝ) / (k : ℝ)) : ℝ) + ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          rw [hsub_k]
          have h1_le' : 1 / R₀ ≤ (1 - R_bound) * (n : ℝ) := by
            rw [div_le_iff₀ hR₀_pos]
            linarith
          linarith
        exact_mod_cast hreal
      have hbranch2 : Nat.ceil (((n - (k - 1) : ℕ) : ℝ) / 2) + (k - 1) ≤ n := by
        have hlt2 : (Nat.ceil (((n - (k - 1) : ℕ) : ℝ) / 2) : ℝ) <
            ((n - (k - 1) : ℕ) : ℝ) / 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hsub1 : ((n - (k - 1) : ℕ) : ℝ) = (n : ℝ) - ((k - 1 : ℕ) : ℝ) :=
          Nat.cast_sub (by omega : k - 1 ≤ n)
        have hk_n2' : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk_n2
        have hreal :
            (Nat.ceil (((n - (k - 1) : ℕ) : ℝ) / 2) : ℝ) + ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          rw [hsub1, hsub_k] at hlt2 ⊢
          linarith
        exact_mod_cast hreal
      dsimp [w₀]
      omega
    let w := nuProfile n k w₀
    have hw : IsStaircaseProfile n k w := isStaircaseProfile_nuProfile hk2 hw₀_pos hw₀_hi
    have hant : Antitone w := antitone_nuProfile hk2 hw₀_ceil
    have hw₀_lb : c * (n : ℝ) ≤ (w₀ : ℝ) := by
      have hceil_le : (((n - (k - 1) : ℕ) : ℝ) / 2) ≤
          (Nat.ceil (((n - (k - 1) : ℕ) : ℝ) / 2) : ℝ) := Nat.le_ceil _
      have hle_w₀ : (Nat.ceil (((n - (k - 1) : ℕ) : ℝ) / 2) : ℝ) ≤ (w₀ : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      have hsub1 : ((n - (k - 1) : ℕ) : ℝ) = (n : ℝ) - ((k - 1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega : k - 1 ≤ n)
      have hsub2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ k)
      have hk_le_Rn : (k : ℝ) ≤ R_bound * (n : ℝ) := (div_le_iff₀ hn_pos).mp hup
      have h1 : c * (n : ℝ) ≤ (((n - (k - 1) : ℕ) : ℝ) / 2) := by
        rw [hsub1, hsub2]
        dsimp [c]
        linarith
      exact h1.trans (hceil_le.trans hle_w₀)
    have hend_lb : ∀ ℓ : Fin k, c * (n : ℝ) ≤ (staircaseEnd w ℓ : ℝ) := by
      intro ℓ
      have h0_le : w₀ ≤ staircaseEnd w ℓ := by
        have hzero_mem : (⟨0, by omega⟩ : Fin k) ∈ univ.filter (· ≤ ℓ) :=
          mem_filter.mpr ⟨mem_univ _, Nat.zero_le _⟩
        have h0_val : w ⟨0, by omega⟩ = w₀ := by simp [w, nuProfile_def]
        rw [← h0_val, staircaseEnd_def]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hzero_mem
      exact hw₀_lb.trans (Nat.cast_le.mpr h0_le)
    have hens_le : ensembleAvgMlErrProb W n w ≤ ε := by
      have hsum_bound :
          ∑ ℓ : Fin k, (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ) ≤
            (n : ℝ) * (2 : ℝ) ^ (-(E_star * c) * (n : ℝ)) := by
        have hterm_le : ∀ ℓ : Fin k,
            (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ) ≤
              (2 : ℝ) ^ (-(E_star * c) * (n : ℝ)) := by
          intro ℓ
          have hR_le : partialRate w ℓ ≤ R_bound :=
            (partialRate_lt_rate hw hant ℓ).le.trans hup
          have hE_le : E_star ≤ sgmcExponent W w ℓ := hE_spec hw ℓ hR_le
          have hprod_le : (E_star * c) * (n : ℝ) ≤
              (staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ := by
            calc
              (E_star * c) * (n : ℝ) = E_star * (c * (n : ℝ)) := by ring
              _ ≤ E_star * (staircaseEnd w ℓ : ℝ) :=
                  mul_le_mul_of_nonneg_left (hend_lb ℓ) hE_pos.le
              _ ≤ sgmcExponent W w ℓ * (staircaseEnd w ℓ : ℝ) :=
                  mul_le_mul_of_nonneg_right hE_le (Nat.cast_nonneg _)
              _ = (staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ := by ring
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          linarith
        calc
          ∑ ℓ : Fin k, (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ)
            ≤ ∑ _ℓ : Fin k, (2 : ℝ) ^ (-(E_star * c) * (n : ℝ)) :=
              sum_le_sum fun ℓ _ ↦ hterm_le ℓ
          _ = (k : ℝ) * (2 : ℝ) ^ (-(E_star * c) * (n : ℝ)) := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(E_star * c) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
                (Real.rpow_nonneg zero_le_two _)
      exact (ensembleAvgMlErrProb_le hW hw).trans
        (hsum_bound.trans (hN₁ n (le_trans (le_max_right _ _) hn)))
    obtain ⟨G, hG⟩ := exists_ensemble_avgMlErrProb_le W w hens_le
    exact ⟨hlow, lt_of_le_of_lt hup hR_bound_lt_C, w, G.1, hw, G.2, hG⟩

end TheoremTwo

end Papers.arxiv_2402_16245

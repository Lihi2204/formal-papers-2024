module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v1), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16245.CodingTheorem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partially Random Coding Union (RCU) Upper Bounds for Random SGMCs

Formalization of the partially Random Coding Union (RCU) finite-length upper bounds for random
staircase generator matrix code (SGMC) ensembles over binary-input output-symmetric (BIOS)
discrete memoryless channels (Section 3.C, `\label{Eq:RCU}`–`\label{Eq:UpperBound}`), proved under
standard Lean axioms:

- **Ensemble identification of conditional layer PEP**: `layerCondPEP_eq_ensemble_prob` proving
  that `layerCondPEP W w ℓ y` equals the uniform ensemble fraction of staircase generator matrices
  whose layer-`ℓ` codeword has likelihood at least `W^n(y | 0)`.
- **Layer RCU terms and bounds**: `partialRCUTerm` and `partialRCUBound`,
  `repetitionCodeErrProb` and `tightenedPartialRCUBound` replacing the
  $\ell = 0$ term with the exact repetition-code frame error probability,
  `tightenedUnionPartialRCUBound` using the exact layer message count $|\mathcal{U}_\ell| = 2^\ell$
  for $\ell \ge 1$, the unconditional upper bound
  `ensembleAvgMlErrProb_le_tightenedUnionPartialRCUBound`, and the Gallager exponential bound
  `partialRCUTerm_le_gallager`.

## Main declarations

- `Papers.arxiv_2402_16245.layerCondPEP_eq_ensemble_prob`,
  `Papers.arxiv_2402_16245.layerCondPEP_le_one`,
  `Papers.arxiv_2402_16245.partialRCUTerm`, `Papers.arxiv_2402_16245.partialRCUBound`,
  `Papers.arxiv_2402_16245.repetitionCodeErrProb`,
  `Papers.arxiv_2402_16245.tightenedPartialRCUBound`,
  `Papers.arxiv_2402_16245.tightenedUnionPartialRCUBound`,
  `Papers.arxiv_2402_16245.ensembleAvgMlErrProb_le_tightenedUnionPartialRCUBound`,
  `Papers.arxiv_2402_16245.partialRCUTerm_le_gallager`.

## Source correspondence

Corresponds to `Random_Staircase_Generator_Matrix_Code_Ensembles.tex`
(`arXiv:2402.16245v1`), Section `\label{sec3}` Subsection C
(`\label{Eq:RCU}`–`\label{Eq:UpperBound}`).

## Formalization Notes

In `\label{Eq:RCU}` (line 769), the prefactor $(2^{n_\ell R_\ell} - 1)$ treats $\mathcal{U}_\ell$
as having $2^\ell - 1$ nonzero messages (as in a totally random code) rather than
$|\mathcal{U}_\ell| = 2^\ell$. In particular, at $\ell = 0$ we have $n_0 R_0 = 0$, so
$2^{n_0 R_0} - 1 = 0$ makes $\mathrm{RCU}_0[n_0, R_0] = 0$ instead of the repetition-code FER
(`repetitionCodeErrProb`), and for $\ell \ge 1$ the union bound over $\mathcal{U}_\ell$ carries
prefactor $2^\ell$. `ensembleAvgMlErrProb_le_tightenedUnionPartialRCUBound` proves the unconditional
repaired upper bound; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory Matrix ProbabilityTheory

namespace Papers.arxiv_2402_16245

/-! ### Section 3.C: Partially Random Coding Union (RCU) Bound -/

section PartiallyRCU

/-- Equivalent cardinality-quotient form of `layerCondPEP` over layer-`ℓ` codewords. -/
theorem layerCondPEP_eq_card_div {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (ℓ : Fin k) (y : Fin n → Y) :
    layerCondPEP W w ℓ y =
      ((@Finset.filter (Fin n → ZMod 2)
          (fun c ↦ IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
          (Classical.decPred _) univ).card : ℝ) /
        (2 : ℝ) ^ staircaseStart w ℓ := by
  classical
  rw [layerCondPEP_def]
  have hsum_ite :
      (∑ c : Fin n → ZMod 2,
        @ite ℝ (IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
          (Classical.propDecidable _) ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) 0) =
      ∑ c : Fin n → ZMod 2,
        if IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y
        then ((2 : ℝ) ^ (-(staircaseStart w ℓ : ℝ))) else 0 := by
    refine sum_congr rfl fun c _ ↦ ?_
    congr 1
  rw [hsum_ite, ← sum_filter, sum_const, nsmul_eq_mul, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, div_eq_mul_inv]
  congr 3
  ext c
  simp only [mem_filter]

private lemma staircaseStart_le_card_below {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    staircaseStart w ℓ ≤ Fintype.card (BelowStaircaseCoord n k w) := by
  let f : Fin (staircaseStart w ℓ) → BelowStaircaseCoord n k w := fun i ↦
    ⟨(ℓ, ⟨i.1, lt_of_lt_of_le i.2 (by
      have h := staircaseEnd_le_length hw ℓ
      rw [staircaseEnd_eq_start_add] at h
      omega)⟩), i.2⟩
  have hf : Function.Injective f := by
    intro i j hij
    ext
    exact congr_arg (fun p : BelowStaircaseCoord n k w ↦ p.1.2.1) hij
  simpa using Fintype.card_le_of_injective f hf

/-- **Ensemble identification of conditional layer PEP**: for any valid staircase profile `w` and
any message `u ∈ rightmostOneSet ℓ`, `layerCondPEP W w ℓ y` equals the uniform ensemble
probability over `G : StaircaseEnsemble n k w` that `dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y`
(Eq. (31)). -/
theorem layerCondPEP_eq_ensemble_prob {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) {ℓ : Fin k} {u : Fin k → ZMod 2}
    (hu : u ∈ rightmostOneSet ℓ) (y : Fin n → Y) :
    layerCondPEP W w ℓ y =
      ((@Finset.filter (StaircaseEnsemble n k w)
          (fun G ↦ dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y)
          (Classical.decPred _) univ).card : ℝ) /
        (Fintype.card (StaircaseEnsemble n k w) : ℝ) := by
  classical
  let B := Fintype.card (BelowStaircaseCoord n k w)
  let S := staircaseStart w ℓ
  have hSB : S ≤ B := staircaseStart_le_card_below hw ℓ
  let E_G : Finset (StaircaseEnsemble n k w) :=
    univ.filter fun G ↦ dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y
  let E_c : Finset (Fin n → ZMod 2) :=
    univ.filter fun c ↦ IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y
  have hfib : E_G.card = E_c.card * 2 ^ (B - S) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1)
      (t := E_c)]
    · have hterm : ∀ c ∈ E_c,
          (E_G.filter fun G ↦ u ᵥ* G.1 = c).card = 2 ^ (B - S) := by
        intro c hc
        rcases mem_filter.mp hc with ⟨_, hlayer, _⟩
        have hfilt : E_G.filter (fun G ↦ u ᵥ* G.1 = c) =
            univ.filter (fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1 = c) := by
          ext G
          simp only [E_G, mem_filter, mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rwa [h], h⟩⟩
        rw [hfilt, card_staircaseEnsemble_vecMul_eq hw hu c, ite_eq_left hlayer]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    · intro G hG
      rcases mem_filter.mp hG with ⟨_, hle⟩
      exact mem_filter.mpr ⟨mem_univ _, isLayerCodeword_vecMul G.2 hu, hle⟩
  have hcard_ens : (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
      (2 : ℝ) ^ S * (2 : ℝ) ^ (B - S) := by
    rw [card_staircaseEnsemble w]
    norm_cast
    rw [← pow_add, Nat.add_sub_of_le hSB]
  have hnum : (E_G.card : ℝ) = (E_c.card : ℝ) * (2 : ℝ) ^ (B - S) := by
    exact_mod_cast hfib
  have h2pos : (2 : ℝ) ^ (B - S) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [layerCondPEP_eq_card_div]
  have hEc_eq :
      (@Finset.filter (Fin n → ZMod 2)
        (fun c ↦ IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
        (Classical.decPred _) univ) = E_c := by
    dsimp only [E_c]
    congr 1
  have hEG_eq :
      (@Finset.filter (StaircaseEnsemble n k w)
        (fun G ↦ dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y)
        (Classical.decPred _) univ) = E_G := by
    dsimp only [E_G]
    congr 1
  rw [hEc_eq, hEG_eq]
  change (E_c.card : ℝ) / (2 : ℝ) ^ S =
    (E_G.card : ℝ) / (Fintype.card (StaircaseEnsemble n k w) : ℝ)
  rw [hnum, hcard_ens, mul_div_mul_right _ _ h2pos]

/-- `layerCondPEP W w ℓ y` is at most `1` on any valid staircase profile. -/
theorem layerCondPEP_le_one {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) (ℓ : Fin k) (y : Fin n → Y) :
    layerCondPEP W w ℓ y ≤ 1 := by
  classical
  obtain ⟨u, hu⟩ : (rightmostOneSet ℓ).Nonempty := by
    rw [← Finset.card_pos, card_rightmostOneSet]
    exact Nat.two_pow_pos ℓ.1
  rw [layerCondPEP_eq_ensemble_prob W hw hu y]
  have hpos : (0 : ℝ) < (Fintype.card (StaircaseEnsemble n k w) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ _

/-- Layer-`ℓ` partially RCU term
$\mathrm{RCU}_\ell[n_\ell, R_\ell] = \sum_{\bm{y}} W^n(\bm{y} \mid \bm{0})
\min\{1, (2^\ell - 1)\,\mathrm{PEP}_\ell(\bm{y})\}$ (Eq. (30)). -/
noncomputable def partialRCUTerm {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) : ℝ :=
  ∑ y : Fin n → Y,
    (dmcExtend n W 0 y).toReal * min 1 (((2 : ℝ) ^ ℓ.1 - 1) * layerCondPEP W w ℓ y)

/-- Definitional unfolding of `partialRCUTerm`. -/
lemma partialRCUTerm_def {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    partialRCUTerm W n w ℓ =
      ∑ y : Fin n → Y,
        (dmcExtend n W 0 y).toReal * min 1 (((2 : ℝ) ^ ℓ.1 - 1) * layerCondPEP W w ℓ y) := rfl

/-- `partialRCUTerm W n w ℓ` is always nonnegative. -/
theorem partialRCUTerm_nonneg {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    0 ≤ partialRCUTerm W n w ℓ := by
  rw [partialRCUTerm_def]
  refine sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_min zero_le_one ?_)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ.1 := one_le_pow₀ one_le_two
  exact mul_nonneg (sub_nonneg.mpr h2) (layerCondPEP_nonneg W w ℓ y)

/-- At layer `ℓ = 0`, `(2 : ℝ) ^ 0 - 1 = 0`, so `partialRCUTerm W n w ⟨0, hk⟩ = 0`. -/
@[simp]
theorem partialRCUTerm_zero_eq_zero {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) :
    partialRCUTerm W n w ⟨0, hk⟩ = 0 := by
  simp [partialRCUTerm_def]

/-- Partially RCU upper bound $\sum_{\ell = 0}^{k - 1} \mathrm{RCU}_\ell[n_\ell, R_\ell]$
(Eq. (32)). -/
noncomputable def partialRCUBound {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  ∑ ℓ : Fin k, partialRCUTerm W n w ℓ

/-- Definitional unfolding of `partialRCUBound`. -/
lemma partialRCUBound_def {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    partialRCUBound W n w = ∑ ℓ : Fin k, partialRCUTerm W n w ℓ := rfl

/-- `partialRCUBound W n w` is always nonnegative. -/
theorem partialRCUBound_nonneg {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    0 ≤ partialRCUBound W n w :=
  sum_nonneg fun ℓ _ ↦ partialRCUTerm_nonneg W n w ℓ

/-- Frame error probability of the initial repetition block of length `w₀` embedded into length
`n` (the exact $\ell = 0$ error term replacing $\mathrm{RCU}_0[w_0, R_0]$). -/
noncomputable def repetitionCodeErrProb {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n w₀ : ℕ) : ℝ :=
  ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
    @ite ℝ (dmcExtend n W 0 y ≤
      dmcExtend n W (fun j : Fin n ↦ if j.1 < w₀ then 1 else 0) y)
      (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `repetitionCodeErrProb`. -/
lemma repetitionCodeErrProb_def {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n w₀ : ℕ) :
    repetitionCodeErrProb W n w₀ =
      ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
        @ite ℝ (dmcExtend n W 0 y ≤
          dmcExtend n W (fun j : Fin n ↦ if j.1 < w₀ then 1 else 0) y)
          (Classical.propDecidable _) 1 0 := rfl

/-- `repetitionCodeErrProb W n w₀` is always nonnegative. -/
theorem repetitionCodeErrProb_nonneg {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n w₀ : ℕ) :
    0 ≤ repetitionCodeErrProb W n w₀ := by
  classical
  rw [repetitionCodeErrProb_def]
  refine sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs <;> norm_num

/-- At layer `ℓ = 0`, `layerCondPEP W w ⟨0, hk⟩ y` equals the repetition-code indicator at `y`. -/
theorem layerCondPEP_zero_eq_ite {Y : Type*} {n k : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (w : Fin k → ℕ) (hk : 0 < k) (y : Fin n → Y) :
    layerCondPEP W w ⟨0, hk⟩ y =
      @ite ℝ (dmcExtend n W 0 y ≤
        dmcExtend n W (fun j : Fin n ↦ if j.1 < w ⟨0, hk⟩ then 1 else 0) y)
        (Classical.propDecidable _) 1 0 := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let ℓ₀ : Fin k := ⟨0, hk⟩
  let c₀ : Fin n → ZMod 2 := fun j ↦ if j.1 < w ℓ₀ then 1 else 0
  have hstart : staircaseStart w ℓ₀ = 0 := by
    change staircaseStart w 0 = 0
    exact staircaseStart_zero w
  have hend : staircaseEnd w ℓ₀ = w ℓ₀ := by
    rw [staircaseEnd_eq_start_add, hstart, zero_add]
  have hlayer_iff : ∀ c : Fin n → ZMod 2, IsLayerCodeword w ℓ₀ c ↔ c = c₀ := by
    intro c
    constructor
    · rintro ⟨h1, h0⟩
      ext j
      dsimp only [c₀]
      split_ifs with hj
      · exact h1 j (by omega) (by omega)
      · exact h0 j (by omega)
    · rintro rfl
      refine ⟨fun j _ hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj' : j.1 < w ℓ₀ := by omega
        simp [c₀, hj']
      · have hj' : ¬ j.1 < w ℓ₀ := by omega
        simp [c₀, hj']
  have hfilt :
      (univ.filter fun c : Fin n → ZMod 2 ↦
        IsLayerCodeword w ℓ₀ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y) =
      if dmcExtend n W 0 y ≤ dmcExtend n W c₀ y then {c₀} else ∅ := by
    split_ifs with hle
    · ext c
      simp only [mem_filter, mem_univ, mem_singleton, hlayer_iff]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h ↦ ⟨trivial, h, h ▸ hle⟩⟩
    · ext c
      simp only [mem_filter, mem_univ, notMem_empty, hlayer_iff]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ hle (h1 ▸ h2), False.elim⟩
  rw [layerCondPEP_eq_card_div]
  have hfilt_dec :
      (@Finset.filter (Fin n → ZMod 2)
        (fun c ↦ IsLayerCodeword w ℓ₀ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
        (Classical.decPred _) univ) =
      (univ.filter fun c : Fin n → ZMod 2 ↦
        IsLayerCodeword w ℓ₀ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y) := by
    congr 1
  change ((@Finset.filter (Fin n → ZMod 2)
      (fun c ↦ IsLayerCodeword w ℓ₀ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
      (Classical.decPred _) univ).card : ℝ) /
    (2 : ℝ) ^ staircaseStart w ℓ₀ =
    @ite ℝ (dmcExtend n W 0 y ≤ dmcExtend n W c₀ y) (Classical.propDecidable _) 1 0
  rw [hfilt_dec, hstart, pow_zero, div_one, hfilt]
  split_ifs <;> simp

/-- Tightened partially RCU bound replacing $\mathrm{RCU}_0[w_0, R_0]$ with the exact repetition
code error probability `repetitionCodeErrProb W n (w ⟨0, hk⟩)` for `0 < k`. -/
noncomputable def tightenedPartialRCUBound {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  if hk : 0 < k then
    repetitionCodeErrProb W n (w ⟨0, hk⟩) +
      ∑ ℓ ∈ univ.erase ⟨0, hk⟩, partialRCUTerm W n w ℓ
  else 0

/-- Definitional unfolding of `tightenedPartialRCUBound`. -/
lemma tightenedPartialRCUBound_def {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    tightenedPartialRCUBound W n w =
      if hk : 0 < k then
        repetitionCodeErrProb W n (w ⟨0, hk⟩) +
          ∑ ℓ ∈ univ.erase ⟨0, hk⟩, partialRCUTerm W n w ℓ
      else 0 := rfl

/-- `partialRCUBound W n w ≤ tightenedPartialRCUBound W n w` for every channel and profile. -/
theorem partialRCUBound_le_tightenedPartialRCUBound {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    partialRCUBound W n w ≤ tightenedPartialRCUBound W n w := by
  rw [partialRCUBound_def, tightenedPartialRCUBound_def]
  split_ifs with hk
  · rw [← add_sum_erase univ (partialRCUTerm W n w) (mem_univ ⟨0, hk⟩),
      partialRCUTerm_zero_eq_zero, zero_add]
    exact le_add_of_nonneg_left (repetitionCodeErrProb_nonneg W n _)
  · have hemp : IsEmpty (Fin k) := ⟨fun ℓ ↦ hk (Fin.pos ℓ)⟩
    simp

/-- Union-scaled tightened partially RCU bound using the exact layer message count
$|\mathcal{U}_\ell| = 2^\ell$ for $\ell \ge 1$ and the repetition code error probability at
$\ell = 0$. -/
noncomputable def tightenedUnionPartialRCUBound {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  if hk : 0 < k then
    repetitionCodeErrProb W n (w ⟨0, hk⟩) +
      ∑ ℓ ∈ univ.erase ⟨0, hk⟩,
        ∑ y : Fin n → Y,
          (dmcExtend n W 0 y).toReal * min 1 ((2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y)
  else 0

private lemma ensembleAvgMlErrProb_le_rep_add_layers {Y : Type*} [Fintype Y]
    {n k : ℕ} (hk : 0 < k) {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W)
    {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) :
    ensembleAvgMlErrProb W n w ≤
      repetitionCodeErrProb W n (w ⟨0, hk⟩) +
        ∑ ℓ ∈ univ.erase ⟨0, hk⟩,
          ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
            (((@Finset.filter (StaircaseEnsemble n k w)
              (fun G ↦ ∃ u ∈ rightmostOneSet ℓ,
                dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y)
              (Classical.decPred _) univ).card : ℝ) /
              (Fintype.card (StaircaseEnsemble n k w) : ℝ)) := by
  classical
  rw [hW.ensembleAvgMlErrProb_eq_mlErrProb_zero n w]
  let N_ens : ℝ := (Fintype.card (StaircaseEnsemble n k w) : ℝ)
  have hN_pos : 0 < N_ens := Nat.cast_pos.mpr Fintype.card_pos
  let ℓ₀ : Fin k := ⟨0, hk⟩
  let Bad (ℓ : Fin k) (y : Fin n → Y) : Finset (StaircaseEnsemble n k w) :=
    univ.filter fun G ↦ ∃ u ∈ rightmostOneSet ℓ, dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y
  have hstep1 :
      (∑ G : StaircaseEnsemble n k w,
        mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1) ((msgEquivFin k).symm 0)) /
          N_ens ≤
      ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
        ∑ ℓ : Fin k, ((Bad ℓ y).card : ℝ) / N_ens := by
    simp_rw [mlErrProb_def, Equiv.apply_symm_apply, Matrix.zero_vecMul]
    rw [Finset.sum_comm, sum_div]
    refine sum_le_sum fun y _ ↦ ?_
    have hsplit :
        (∑ G : StaircaseEnsemble n k w,
          if ∃ k' : Fin (2 ^ k), k' ≠ (msgEquivFin k).symm 0 ∧
            dmcExtend n W 0 y ≤ dmcExtend n W (msgEquivFin k k' ᵥ* G.1) y
          then (dmcExtend n W 0 y).toReal else 0) =
        (dmcExtend n W 0 y).toReal *
          ((univ.filter fun G : StaircaseEnsemble n k w ↦
            ∃ k' : Fin (2 ^ k), k' ≠ (msgEquivFin k).symm 0 ∧
              dmcExtend n W 0 y ≤ dmcExtend n W (msgEquivFin k k' ᵥ* G.1) y).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hsplit, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← sum_div, div_le_div_iff_of_pos_right hN_pos]
    norm_cast
    calc
      (univ.filter fun G : StaircaseEnsemble n k w ↦
        ∃ k' : Fin (2 ^ k), k' ≠ (msgEquivFin k).symm 0 ∧
          dmcExtend n W 0 y ≤ dmcExtend n W (msgEquivFin k k' ᵥ* G.1) y).card
        ≤ (univ.biUnion fun ℓ : Fin k ↦ Bad ℓ y).card := by
            refine card_le_card fun G hG ↦ ?_
            rcases mem_filter.mp hG with ⟨_, k', hk', hle⟩
            have hu_ne : msgEquivFin k k' ≠ 0 := fun h ↦
              hk' ((msgEquivFin k).injective (by simp [h]))
            obtain ⟨ℓ, hℓ, _⟩ := existsUnique_rightmostOneSet hu_ne
            exact mem_biUnion.mpr ⟨ℓ, mem_univ ℓ,
              mem_filter.mpr ⟨mem_univ G, msgEquivFin k k', hℓ, hle⟩⟩
      _ ≤ ∑ ℓ : Fin k, (Bad ℓ y).card := card_biUnion_le
  have hℓ₀_eq :
      ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * (((Bad ℓ₀ y).card : ℝ) / N_ens) =
        repetitionCodeErrProb W n (w ℓ₀) := by
    rw [repetitionCodeErrProb_def]
    refine sum_congr rfl fun y _ ↦ ?_
    congr 1
    obtain ⟨u₀, hu₀⟩ : (rightmostOneSet ℓ₀).Nonempty := by
      rw [← Finset.card_pos, card_rightmostOneSet]
      exact Nat.two_pow_pos ℓ₀.1
    have huniq : rightmostOneSet ℓ₀ = {u₀} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hu₀, fun u hu ↦ ?_⟩
      have hcard1 : (rightmostOneSet ℓ₀).card = 1 := by
        rw [card_rightmostOneSet]
        simp [ℓ₀]
      rcases Finset.card_eq_one.mp hcard1 with ⟨v, hv⟩
      rw [hv] at hu₀ hu
      exact (mem_singleton.mp hu).trans (mem_singleton.mp hu₀).symm
    have hbad_eq : Bad ℓ₀ y =
        univ.filter fun G : StaircaseEnsemble n k w ↦
          dmcExtend n W 0 y ≤ dmcExtend n W (u₀ ᵥ* G.1) y := by
      dsimp only [Bad]
      rw [huniq]
      ext G
      simp only [mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left]
    rw [hbad_eq, ← layerCondPEP_zero_eq_ite W w hk y,
      layerCondPEP_eq_ensemble_prob W hw hu₀ y]
    dsimp only [N_ens]
    congr 3
    ext G
    simp only [mem_filter]
  refine hstep1.trans ?_
  simp_rw [mul_sum]
  rw [Finset.sum_comm, ← add_sum_erase univ _ (mem_univ ℓ₀), hℓ₀_eq]
  refine add_le_add le_rfl (sum_le_sum fun ℓ _ ↦ sum_le_sum fun y _ ↦ le_of_eq ?_)
  dsimp only [Bad, N_ens]
  congr 4
  ext G
  simp only [mem_filter]

/-- **Unconditional Partially RCU Bound**: for every BIOS discrete channel `W` and valid
staircase profile `w` with `0 < k`, `ensembleAvgMlErrProb W n w` is bounded above by
`tightenedUnionPartialRCUBound W n w`. -/
theorem ensembleAvgMlErrProb_le_tightenedUnionPartialRCUBound {Y : Type*} [Fintype Y]
    {n k : ℕ} (hk : 0 < k) {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W)
    {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) :
    ensembleAvgMlErrProb W n w ≤ tightenedUnionPartialRCUBound W n w := by
  classical
  rw [tightenedUnionPartialRCUBound, dite_eq_left hk]
  refine (ensembleAvgMlErrProb_le_rep_add_layers hk hW hw).trans
    (add_le_add le_rfl (sum_le_sum fun ℓ _ ↦ sum_le_sum fun y _ ↦ ?_))
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) ENNReal.toReal_nonneg
  · rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · let N_ens : ℝ := (Fintype.card (StaircaseEnsemble n k w) : ℝ)
    have hN_pos : 0 < N_ens := Nat.cast_pos.mpr Fintype.card_pos
    have hbad_union :
        (@Finset.filter (StaircaseEnsemble n k w)
          (fun G ↦ ∃ u ∈ rightmostOneSet ℓ,
            dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y)
          (Classical.decPred _) univ) =
        (rightmostOneSet ℓ).biUnion fun u ↦
          univ.filter fun G : StaircaseEnsemble n k w ↦
            dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y := by
      ext G
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    have hcard_le :
        ((@Finset.filter (StaircaseEnsemble n k w)
          (fun G ↦ ∃ u ∈ rightmostOneSet ℓ,
            dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y)
          (Classical.decPred _) univ).card : ℝ) ≤
        ∑ u ∈ rightmostOneSet ℓ,
          ((univ.filter fun G : StaircaseEnsemble n k w ↦
            dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y).card : ℝ) := by
      rw [hbad_union]
      exact_mod_cast card_biUnion_le
    calc
      ((@Finset.filter (StaircaseEnsemble n k w)
          (fun G ↦ ∃ u ∈ rightmostOneSet ℓ,
            dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y)
          (Classical.decPred _) univ).card : ℝ) / N_ens
        ≤ (∑ u ∈ rightmostOneSet ℓ,
            ((univ.filter fun G : StaircaseEnsemble n k w ↦
              dmcExtend n W 0 y ≤ dmcExtend n W (u ᵥ* G.1) y).card : ℝ)) / N_ens :=
          div_le_div_of_nonneg_right hcard_le hN_pos.le
      _ = ∑ u ∈ rightmostOneSet ℓ, layerCondPEP W w ℓ y := by
          rw [sum_div]
          refine sum_congr rfl fun u hu ↦ ?_
          rw [layerCondPEP_eq_ensemble_prob W hw hu y]
          dsimp only [N_ens]
          congr 3
          ext G
          simp only [mem_filter]
      _ = (2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y := by
          rw [sum_const, card_rightmostOneSet, nsmul_eq_mul]
          norm_cast

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, prod_insert ha, Real.mul_rpow hfa (prod_nonneg hfs), ih hfs]

private lemma prod_fin_split3 {n S N : ℕ} (hSN : S ≤ N) (f : Fin n → ℝ) :
    ∏ j : Fin n, f j =
      (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), f j) *
      ((∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N), f j) *
        (∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), f j)) := by
  have h1 := (prod_filter_mul_prod_filter_not univ (fun j : Fin n ↦ j.1 < S) f).symm
  have h2 := (prod_filter_mul_prod_filter_not
    (univ.filter fun j : Fin n ↦ ¬ j.1 < S) (fun j : Fin n ↦ j.1 < N) f).symm
  have hf1 : (univ.filter fun j : Fin n ↦ ¬ j.1 < S).filter (fun j : Fin n ↦ j.1 < N) =
      univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N) := by
    ext j
    simp [not_lt]
  have hf2 : (univ.filter fun j : Fin n ↦ ¬ j.1 < S).filter (fun j : Fin n ↦ ¬ j.1 < N) =
      univ.filter (fun j : Fin n ↦ ¬ j.1 < N) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hN⟩ ↦ hN, fun hN ↦ ⟨by omega, hN⟩⟩
  rw [h1, h2, hf1, hf2]

/-- **Gallager exponential upper bound on layer RCU terms**: for any channel `W` with
`0 < gallagerZ W 1 1`, valid staircase profile `w`, and layer `ℓ`,
`partialRCUTerm W n w ℓ ≤ (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ)`. -/
theorem partialRCUTerm_le_gallager {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) {k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hZ1 : 0 < gallagerZ W 1 1) (ℓ : Fin k) :
    partialRCUTerm W n w ℓ ≤
      (2 : ℝ) ^ (-(staircaseEnd w ℓ : ℝ) * sgmcExponent W w ℓ) := by
  classical
  have _ := hZ1
  let S := staircaseStart w ℓ
  let Wℓ := w ℓ
  let N := staircaseEnd w ℓ
  have hN_eq : N = S + Wℓ := staircaseEnd_eq_start_add w ℓ
  have hN_le : N ≤ n := staircaseEnd_le_length hw ℓ
  have hSN : S ≤ N := by omega
  suffices hforall : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      partialRCUTerm W n w ℓ ≤ (2 : ℝ) ^ (-(N : ℝ) * sgmcExponentAt W w ℓ γ) by
    by_cases hterm0 : partialRCUTerm W n w ℓ = 0
    · rw [hterm0]
      exact Real.rpow_nonneg zero_le_two _
    · have hterm_pos : 0 < partialRCUTerm W n w ℓ :=
        lt_of_le_of_ne (partialRCUTerm_nonneg W n w ℓ) (Ne.symm hterm0)
      have hlog_le : Real.logb 2 (partialRCUTerm W n w ℓ) ≤
          -(N : ℝ) * sgmcExponent W w ℓ := by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (staircaseEnd_pos hw ℓ)
        have hsup_le : sgmcExponent W w ℓ ≤
            (-Real.logb 2 (partialRCUTerm W n w ℓ)) / (N : ℝ) := by
          rw [sgmcExponent_def]
          refine csSup_le ⟨sgmcExponentAt W w ℓ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
          rintro _ ⟨γ, hγ, rfl⟩
          have hγ_le := hforall γ hγ
          rw [← Real.logb_le_iff_le_rpow one_lt_two hterm_pos, neg_mul] at hγ_le
          rw [le_div_iff₀ hN_pos, mul_comm (sgmcExponentAt W w ℓ γ) (N : ℝ)]
          have hγ_neg := neg_le_neg hγ_le
          rw [neg_neg] at hγ_neg
          exact hγ_neg
        have hmul := (le_div_iff₀ hN_pos).mp hsup_le
        rw [mul_comm (sgmcExponent W w ℓ) (N : ℝ)] at hmul
        rw [neg_mul]
        have hmul_neg := neg_le_neg hmul
        rw [neg_neg] at hmul_neg
        exact hmul_neg
      exact (Real.logb_le_iff_le_rpow one_lt_two hterm_pos).mp hlog_le
  intro γ ⟨hγ0, hγ1⟩
  have h1γ_pos : 0 < 1 + γ := by linarith
  let prefixToLayer : (Fin S → ZMod 2) → (Fin n → ZMod 2) := fun v j ↦
    if hj1 : j.1 < S then v ⟨j.1, hj1⟩
    else if j.1 < N then 1 else 0
  have hlayer_bij : ∀ c : Fin n → ZMod 2, IsLayerCodeword w ℓ c →
      ∃! v : Fin S → ZMod 2, prefixToLayer v = c := by
    rintro c ⟨hc1, hc0⟩
    refine ⟨fun i ↦ c ⟨i.1, by omega⟩, ?_, ?_⟩
    · ext j
      dsimp only [prefixToLayer]
      split_ifs with h1 h2
      · rfl
      · exact (hc1 j (not_lt.mp h1) h2).symm
      · exact (hc0 j (not_lt.mp h2)).symm
    · intro v hv
      ext i
      have hj := congr_fun hv ⟨i.1, by omega⟩
      simpa [prefixToLayer, i.2] using hj
  have hpep_bound : ∀ y : Fin n → Y, 0 < (dmcExtend n W 0 y).toReal →
      layerCondPEP W w ℓ y ≤
        (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
            ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ)))) *
        (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
          ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) := by
    intro y hy_pos
    have hyj_pos : ∀ j : Fin n, 0 < (W 0 (y j)).toReal := by
      rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod] at hy_pos
      intro j
      by_contra hle
      have h0 : (W 0 (y j)).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
      rw [prod_eq_zero (mem_univ j) h0] at hy_pos
      exact lt_irrefl 0 hy_pos
    let LSet := univ.filter fun c : Fin n → ZMod 2 ↦
      IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y
    have hcard_le : (LSet.card : ℝ) ≤
        ∑ v : Fin S → ZMod 2,
          ((dmcExtend n W (prefixToLayer v) y).toReal / (dmcExtend n W 0 y).toReal) ^
            (1 / (1 + γ)) := by
      let φ : (Fin n → ZMod 2) → (Fin S → ZMod 2) := fun c ↦
        if hc : IsLayerCodeword w ℓ c then (hlayer_bij c hc).choose else 0
      have hφ_spec : ∀ c ∈ LSet, prefixToLayer (φ c) = c := by
        intro c hc
        have hlc := (mem_filter.mp hc).2.1
        simp only [φ, dite_eq_left hlc]
        exact (hlayer_bij c hlc).choose_spec.1
      have hφ_inj : Set.InjOn φ LSet := by
        intro c₁ hc₁ c₂ hc₂ h12
        rw [← hφ_spec c₁ hc₁, ← hφ_spec c₂ hc₂, h12]
      calc
        (LSet.card : ℝ) = ∑ _c ∈ LSet, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ LSet,
              ((dmcExtend n W (prefixToLayer (φ c)) y).toReal /
                (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ)) := by
            refine sum_le_sum fun c hc ↦ ?_
            rw [hφ_spec c hc]
            have hle : (dmcExtend n W 0 y).toReal ≤ (dmcExtend n W c y).toReal :=
              ENNReal.toReal_mono (PMF.apply_ne_top _ _) (mem_filter.mp hc).2.2
            have hge1 : 1 ≤ (dmcExtend n W c y).toReal / (dmcExtend n W 0 y).toReal :=
              (one_le_div hy_pos).mpr hle
            simpa using Real.rpow_le_rpow zero_le_one hge1 (div_nonneg zero_le_one h1γ_pos.le)
        _ = ∑ v ∈ LSet.image φ,
              ((dmcExtend n W (prefixToLayer v) y).toReal /
                (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ)) :=
            (sum_image (f := fun v : Fin S → ZMod 2 ↦
              ((dmcExtend n W (prefixToLayer v) y).toReal /
                (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ))) hφ_inj).symm
        _ ≤ ∑ v : Fin S → ZMod 2,
              ((dmcExtend n W (prefixToLayer v) y).toReal /
                (dmcExtend n W 0 y).toReal) ^ (1 / (1 + γ)) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
              Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hy_pos.le) _
    have hprod_expand : ∀ v : Fin S → ZMod 2,
        ((dmcExtend n W (prefixToLayer v) y).toReal / (dmcExtend n W 0 y).toReal) ^
          (1 / (1 + γ)) =
        (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
          ((W (prefixToLayer v j) (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) *
        (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
          ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) := by
      intro v
      let f : Fin n → ℝ := fun j ↦
        ((W (prefixToLayer v j) (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))
      have hbase_eq :
          (dmcExtend n W (prefixToLayer v) y).toReal / (dmcExtend n W 0 y).toReal =
            ∏ j : Fin n, ((W (prefixToLayer v j) (y j)).toReal / (W 0 (y j)).toReal) := by
        rw [dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
          ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
        simp only [Pi.zero_apply]
      rw [hbase_eq, prod_rpow_nonneg univ
        (fun j : Fin n ↦ (W (prefixToLayer v j) (y j)).toReal / (W 0 (y j)).toReal)
        (fun j _ ↦ div_nonneg ENNReal.toReal_nonneg (hyj_pos j).le) (1 / (1 + γ))]
      change ∏ j : Fin n, f j = _
      rw [prod_fin_split3 hSN f]
      have hright_one :
          ∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), f j = 1 := by
        apply prod_eq_one
        intro j hj
        have hN : ¬ j.1 < N := (mem_filter.mp hj).2
        have hS : ¬ j.1 < S := by omega
        simp [f, prefixToLayer, hS, hN, div_self (hyj_pos j).ne']
      rw [hright_one, mul_one]
      congr 1
      refine prod_congr rfl fun j hj ↦ ?_
      obtain ⟨_, hS, hN⟩ := mem_filter.mp hj
      simp [f, prefixToLayer, not_lt.mpr hS, hN]
    let eS : Fin S ≃ {j : Fin n // j ∈ univ.filter (fun j : Fin n ↦ j.1 < S)} :=
      { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩⟩
        invFun := fun j ↦ ⟨j.1.1, (mem_filter.mp j.2).2⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun j ↦ by ext; rfl }
    have hsum_v :
        (∑ v : Fin S → ZMod 2,
          ∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
            ((W (prefixToLayer v j) (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) =
        ∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
          (1 + ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) := by
      let g : {j : Fin n // j ∈ univ.filter (fun j : Fin n ↦ j.1 < S)} → ZMod 2 → ℝ :=
        fun j b ↦ ((W b (y j.1)).toReal / (W 0 (y j.1)).toReal) ^ (1 / (1 + γ))
      have hrew1 :
          (∑ v : Fin S → ZMod 2,
            ∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
              ((W (prefixToLayer v j) (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) =
          ∑ w' : {j : Fin n // j ∈ univ.filter (fun j : Fin n ↦ j.1 < S)} → ZMod 2,
            ∏ j, g j (w' j) := by
        refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) eS) _ _ fun v ↦ ?_
        rw [← prod_coe_sort (univ.filter (fun j : Fin n ↦ j.1 < S))]
        refine prod_congr rfl fun j _ ↦ ?_
        have hj_lt : j.1.1 < S := (mem_filter.mp j.2).2
        have hval : prefixToLayer v j.1 =
            Equiv.piCongrLeft' (fun _ ↦ ZMod 2) eS v j := by
          simp [prefixToLayer, hj_lt, eS, Equiv.piCongrLeft']
        simp only [g, hval]
      rw [hrew1, ← Fintype.prod_sum,
        ← prod_coe_sort (univ.filter (fun j : Fin n ↦ j.1 < S))]
      refine prod_congr rfl fun j _ ↦ ?_
      have h2 : ∑ b : ZMod 2, g j b = g j 0 + g j 1 := by
        have hfin : (univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [hfin, sum_pair (by decide)]
      rw [h2]
      simp [g, div_self (hyj_pos j.1).ne']
    have hLSet_eq :
        (@Finset.filter (Fin n → ZMod 2)
          (fun c ↦ IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
          (Classical.decPred _) univ) = LSet := by
      dsimp only [LSet]
      congr 1
    rw [layerCondPEP_eq_card_div, hLSet_eq]
    change (LSet.card : ℝ) / (2 : ℝ) ^ S ≤ _
    calc
      ((LSet.card : ℝ) / (2 : ℝ) ^ S)
        ≤ ((∑ v : Fin S → ZMod 2,
            ((dmcExtend n W (prefixToLayer v) y).toReal / (dmcExtend n W 0 y).toReal) ^
              (1 / (1 + γ))) / (2 : ℝ) ^ S) :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = ((∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
            (1 + ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ)))) /
            (2 : ℝ) ^ S) *
          (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
            ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) := by
          simp_rw [hprod_expand, ← sum_mul, hsum_v, mul_div_right_comm]
      _ = (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
              ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ)))) *
          (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
            ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) := by
          congr 1
          have hcardS : (univ.filter (fun j : Fin n ↦ j.1 < S)).card = S := by
            rw [← Fintype.card_coe, ← Fintype.card_congr eS, Fintype.card_fin]
          have h2S : (2 : ℝ) ^ S =
              ∏ _j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), (2 : ℝ) := by
            rw [prod_const, hcardS]
          rw [h2S, ← Finset.prod_div_distrib]
          refine prod_congr rfl fun j _ ↦ ?_
          ring
  have hsum_y :
      ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * (layerCondPEP W w ℓ y) ^ γ ≤
        gallagerZ W (1 / 2) γ ^ S * gallagerZ W 1 γ ^ Wℓ := by
    let termY : Fin n → Y → ℝ := fun j yj ↦
      if j.1 < S then
        (W 0 yj).toReal ^ (1 / (1 + γ)) *
          ((1 / 2 : ℝ) * (W 0 yj).toReal ^ (1 / (1 + γ)) +
            (1 / 2 : ℝ) * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ
      else if j.1 < N then
        (W 0 yj).toReal ^ (1 / (1 + γ)) *
          ((1 - (1 : ℝ)) * (W 0 yj).toReal ^ (1 / (1 + γ)) +
            1 * (W 1 yj).toReal ^ (1 / (1 + γ))) ^ γ
      else (W 0 yj).toReal
    have hpt : ∀ y : Fin n → Y,
        (dmcExtend n W 0 y).toReal * (layerCondPEP W w ℓ y) ^ γ ≤
          ∏ j : Fin n, termY j (y j) := by
      intro y
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := dmcExtend n W 0 y)) with hy0 | hy_pos
      · rw [← hy0, zero_mul]
        refine prod_nonneg fun j _ ↦ ?_
        dsimp only [termY]
        split_ifs
        · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            (Real.rpow_nonneg (by positivity) _)
        · simp only [sub_self, zero_mul, zero_add, one_mul]
          exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            (Real.rpow_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) _)
        · exact ENNReal.toReal_nonneg
      · have hyj_pos : ∀ j : Fin n, 0 < (W 0 (y j)).toReal := by
          rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod] at hy_pos
          intro j
          by_contra hle
          have h0 : (W 0 (y j)).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
          rw [prod_eq_zero (mem_univ j) h0] at hy_pos
          exact lt_irrefl 0 hy_pos
        have hpep_rpow : (layerCondPEP W w ℓ y) ^ γ ≤
            (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
              ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ) *
            (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
              (((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ) := by
          calc
            (layerCondPEP W w ℓ y) ^ γ
              ≤ ((∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
                    ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                      ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ)))) *
                  (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
                    ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ)))) ^ γ :=
                Real.rpow_le_rpow (layerCondPEP_nonneg W w ℓ y) (hpep_bound y hy_pos) hγ0
            _ = _ := by
                rw [Real.mul_rpow (prod_nonneg fun _ _ ↦ by positivity)
                    (prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _),
                  prod_rpow_nonneg _ _ fun _ _ ↦ by positivity,
                  prod_rpow_nonneg _ _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _]
        have hdmc_split : (dmcExtend n W 0 y).toReal =
            (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), (W 0 (y j)).toReal) *
            ((∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N), (W 0 (y j)).toReal) *
              (∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), (W 0 (y j)).toReal)) := by
          rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
          exact prod_fin_split3 hSN (fun j : Fin n ↦ (W 0 (y j)).toReal)
        have h_eq1 :
            (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), (W 0 (y j)).toReal) *
              (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
                ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                  ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ) =
              ∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), termY j (y j) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun j hj ↦ ?_
          have hjS : j.1 < S := (mem_filter.mp hj).2
          have hw0p : 0 < (W 0 (y j)).toReal := hyj_pos j
          have hexp1 : (W 0 (y j)).toReal =
              (W 0 (y j)).toReal ^ (1 / (1 + γ)) * (W 0 (y j)).toReal ^ (γ / (1 + γ)) := by
            rw [← Real.rpow_add hw0p,
              show 1 / (1 + γ) + γ / (1 + γ) = 1 by field_simp, Real.rpow_one]
          have hexp2 : (W 0 (y j)).toReal ^ (γ / (1 + γ)) =
              ((W 0 (y j)).toReal ^ (1 / (1 + γ))) ^ γ := by
            rw [← Real.rpow_mul hw0p.le, one_div_mul_eq_div]
          have hinner : (W 0 (y j)).toReal ^ (1 / (1 + γ)) *
              ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) =
              (1 / 2 : ℝ) * (W 0 (y j)).toReal ^ (1 / (1 + γ)) +
                (1 / 2 : ℝ) * (W 1 (y j)).toReal ^ (1 / (1 + γ)) := by
            rw [Real.div_rpow ENNReal.toReal_nonneg hw0p.le]
            have hne : (W 0 (y j)).toReal ^ (1 / (1 + γ)) ≠ 0 :=
              (Real.rpow_pos_of_pos hw0p _).ne'
            field_simp [hne]
          calc
            (W 0 (y j)).toReal *
                ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                  ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ
              = (W 0 (y j)).toReal ^ (1 / (1 + γ)) *
                  (((W 0 (y j)).toReal ^ (1 / (1 + γ))) ^ γ *
                    ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
                      ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ) := by
                  conv_lhs => arg 1; rw [hexp1, hexp2]
                  rw [mul_assoc]
            _ = termY j (y j) := by
                  rw [← Real.mul_rpow (Real.rpow_nonneg hw0p.le _) (by positivity), hinner]
                  simp [termY, hjS]
        have h_eq2 :
            (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N), (W 0 (y j)).toReal) *
              (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
                (((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ) =
              ∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N), termY j (y j) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun j hj ↦ ?_
          obtain ⟨_, hS, hN⟩ := mem_filter.mp hj
          have hw0p : 0 < (W 0 (y j)).toReal := hyj_pos j
          have hexp1 : (W 0 (y j)).toReal =
              (W 0 (y j)).toReal ^ (1 / (1 + γ)) * (W 0 (y j)).toReal ^ (γ / (1 + γ)) := by
            rw [← Real.rpow_add hw0p,
              show 1 / (1 + γ) + γ / (1 + γ) = 1 by field_simp, Real.rpow_one]
          have hexp2 : (W 0 (y j)).toReal ^ (γ / (1 + γ)) =
              ((W 0 (y j)).toReal ^ (1 / (1 + γ))) ^ γ := by
            rw [← Real.rpow_mul hw0p.le, one_div_mul_eq_div]
          have hinner : (W 0 (y j)).toReal ^ (1 / (1 + γ)) *
              ((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ)) =
              (W 1 (y j)).toReal ^ (1 / (1 + γ)) := by
            rw [Real.div_rpow ENNReal.toReal_nonneg hw0p.le,
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos hw0p _).ne']
          calc
            (W 0 (y j)).toReal *
                (((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ
              = (W 0 (y j)).toReal ^ (1 / (1 + γ)) *
                  (((W 0 (y j)).toReal ^ (1 / (1 + γ))) ^ γ *
                    (((W 1 (y j)).toReal / (W 0 (y j)).toReal) ^ (1 / (1 + γ))) ^ γ) := by
                  conv_lhs => arg 1; rw [hexp1, hexp2]
                  rw [mul_assoc]
            _ = termY j (y j) := by
                  rw [← Real.mul_rpow (Real.rpow_nonneg hw0p.le _)
                    (Real.rpow_nonneg (by positivity) _), hinner]
                  simp [termY, not_lt.mpr hS, hN]
        have h_eq3 :
            ∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), (W 0 (y j)).toReal =
              ∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), termY j (y j) := by
          refine prod_congr rfl fun j hj ↦ ?_
          have hN : ¬ j.1 < N := (mem_filter.mp hj).2
          have hS : ¬ j.1 < S := by omega
          simp [termY, hS, hN]
        refine (mul_le_mul_of_nonneg_left hpep_rpow ENNReal.toReal_nonneg).trans ?_
        rw [hdmc_split, prod_fin_split3 hSN (fun j : Fin n ↦ termY j (y j)),
          ← h_eq1, ← h_eq2, ← h_eq3]
        ring_nf
        exact le_rfl
    calc
      ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * (layerCondPEP W w ℓ y) ^ γ
        ≤ ∑ y : Fin n → Y, ∏ j : Fin n, termY j (y j) := sum_le_sum fun y _ ↦ hpt y
      _ = ∏ j : Fin n, ∑ yj : Y, termY j yj := (Fintype.prod_sum termY).symm
      _ = (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), ∑ yj : Y, termY j yj) *
          ((∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N), ∑ yj : Y, termY j yj) *
            (∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), ∑ yj : Y, termY j yj)) :=
          prod_fin_split3 hSN (fun j : Fin n ↦ ∑ yj : Y, termY j yj)
      _ = gallagerZ W (1 / 2) γ ^ S * gallagerZ W 1 γ ^ Wℓ := by
          have hcard1 : (univ.filter (fun j : Fin n ↦ j.1 < S)).card = S := by
            let e1 : Fin S ≃ {j : Fin n // j ∈ univ.filter (fun j : Fin n ↦ j.1 < S)} :=
              { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩⟩
                invFun := fun j ↦ ⟨j.1.1, (mem_filter.mp j.2).2⟩
                left_inv := fun i ↦ by ext; rfl
                right_inv := fun j ↦ by ext; rfl }
            rw [← Fintype.card_coe, ← Fintype.card_congr e1, Fintype.card_fin]
          have hcard2 : (univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N)).card = Wℓ := by
            clear hcard1
            let e2 : Fin Wℓ ≃
                {j : Fin n // j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N)} :=
              { toFun := fun i ↦
                  ⟨⟨S + i.1, by omega⟩,
                    mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
                invFun := fun j ↦ ⟨j.1.1 - S, by
                  have h := (mem_filter.mp j.2).2
                  have hN := h.2
                  omega⟩
                left_inv := fun i ↦ by ext; dsimp; omega
                right_inv := fun j ↦ by
                  ext
                  have h := (mem_filter.mp j.2).2
                  have hS := h.1
                  change S + (j.1.1 - S) = j.1.1
                  omega }
            rw [← Fintype.card_coe, ← Fintype.card_congr e2, Fintype.card_fin]
          have hp1 : (∏ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S), ∑ yj : Y, termY j yj) =
              gallagerZ W (1 / 2) γ ^ S := by
            have hcongr : ∀ j ∈ univ.filter (fun j : Fin n ↦ j.1 < S),
                ∑ yj : Y, termY j yj = gallagerZ W (1 / 2) γ := by
              intro j hj
              have hjS : j.1 < S := (mem_filter.mp hj).2
              simp only [termY, hjS, ↓reduceIte, gallagerZ_def]
              ring_nf
            rw [prod_congr rfl hcongr, prod_const, hcard1]
          have hp2 :
              (∏ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N), ∑ yj : Y, termY j yj) =
                gallagerZ W 1 γ ^ Wℓ := by
            have hcongr : ∀ j ∈ univ.filter (fun j : Fin n ↦ S ≤ j.1 ∧ j.1 < N),
                ∑ yj : Y, termY j yj = gallagerZ W 1 γ := by
              intro j hj
              obtain ⟨_, hS, hN⟩ := mem_filter.mp hj
              simp only [termY, not_lt.mpr hS, ↓reduceIte, hN, gallagerZ_def]
            rw [prod_congr rfl hcongr, prod_const, hcard2]
          have hp3 : (∏ j ∈ univ.filter (fun j : Fin n ↦ ¬ j.1 < N), ∑ yj : Y, termY j yj) = 1 := by
            apply prod_eq_one
            intro j hj
            have hN : ¬ j.1 < N := (mem_filter.mp hj).2
            have hS : ¬ j.1 < S := by omega
            simp only [termY, hS, hN, ↓reduceIte]
            exact PMF.sum_toReal_eq_one (W 0)
          rw [hp1, hp2, hp3, mul_one]
  have hrcu_le : partialRCUTerm W n w ℓ ≤
      (2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) * (gallagerZ W (1 / 2) γ ^ S * gallagerZ W 1 γ ^ Wℓ) := by
    calc
      partialRCUTerm W n w ℓ
        ≤ ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
            (((2 : ℝ) ^ ℓ.1 - 1) * layerCondPEP W w ℓ y) ^ γ := by
          rw [partialRCUTerm_def]
          refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ.1 := one_le_pow₀ one_le_two
          exact min_one_le_rpow (mul_nonneg (sub_nonneg.mpr h2) (layerCondPEP_nonneg W w ℓ y))
            hγ0 hγ1
      _ ≤ ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
            ((2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) * (layerCondPEP W w ℓ y) ^ γ) := by
          refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hbase : ((2 : ℝ) ^ ℓ.1 - 1) * layerCondPEP W w ℓ y ≤
              (2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y :=
            mul_le_mul_of_nonneg_right (by linarith) (layerCondPEP_nonneg W w ℓ y)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ.1 := one_le_pow₀ one_le_two
          calc
            (((2 : ℝ) ^ ℓ.1 - 1) * layerCondPEP W w ℓ y) ^ γ
              ≤ ((2 : ℝ) ^ ℓ.1 * layerCondPEP W w ℓ y) ^ γ :=
                Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr h2) (layerCondPEP_nonneg W w ℓ y))
                  hbase hγ0
            _ = ((2 : ℝ) ^ (ℓ.1 : ℝ)) ^ γ * (layerCondPEP W w ℓ y) ^ γ := by
                rw [Real.mul_rpow (by positivity) (layerCondPEP_nonneg W w ℓ y),
                  Real.rpow_natCast]
            _ = (2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) * (layerCondPEP W w ℓ y) ^ γ := by
                rw [← Real.rpow_mul zero_le_two, mul_comm (ℓ.1 : ℝ) γ]
      _ = (2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) *
            ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal * (layerCondPEP W w ℓ y) ^ γ := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ by ring
      _ ≤ (2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) * (gallagerZ W (1 / 2) γ ^ S * gallagerZ W 1 γ ^ Wℓ) :=
          mul_le_mul_of_nonneg_left hsum_y (Real.rpow_nonneg zero_le_two _)
  have hZ1_nn : 0 ≤ gallagerZ W 1 γ := by
    refine sum_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ?_ _)
    simp only [sub_self, zero_mul, zero_add, one_mul]
    exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  rcases eq_or_lt_of_le hZ1_nn with hZ1_0 | hZ1_pos
  · have hWℓ_ne : Wℓ ≠ 0 := Nat.ne_of_gt (hw.1 ℓ)
    rw [← hZ1_0, zero_pow hWℓ_ne, mul_zero, mul_zero] at hrcu_le
    exact hrcu_le.trans (Real.rpow_nonneg zero_le_two _)
  · obtain ⟨hZhalf_pos, _⟩ := gallagerZ_half_pos_and_le_one W hγ0 hγ1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (staircaseEnd_pos hw ℓ)
    have hZhalf_eq : gallagerZ W (1 / 2) γ = (2 : ℝ) ^ (-gallagerE0 W (1 / 2) γ) := by
      rw [gallagerE0_def, neg_neg, Real.rpow_logb zero_lt_two one_lt_two.ne' hZhalf_pos]
    have hZ1_eq : gallagerZ W 1 γ = (2 : ℝ) ^ (-gallagerE0 W 1 γ) := by
      rw [gallagerE0_def, neg_neg, Real.rpow_logb zero_lt_two one_lt_two.ne' hZ1_pos]
    have hexp_eq :
        (2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) * (gallagerZ W (1 / 2) γ ^ S * gallagerZ W 1 γ ^ Wℓ) =
          (2 : ℝ) ^ (-(N : ℝ) * sgmcExponentAt W w ℓ γ) := by
      rw [hZhalf_eq, hZ1_eq, ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1
      rw [sgmcExponentAt_def, partialRate_def]
      dsimp only [N, S, Wℓ] at hN_pos ⊢
      field_simp [hN_pos.ne']
      ring
    rwa [hexp_eq] at hrcu_le

end PartiallyRCU

end Papers.arxiv_2402_16245

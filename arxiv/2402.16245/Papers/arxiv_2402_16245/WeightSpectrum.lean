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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2402_16245.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ensemble Weight Spectrum and Second-Layer Minimum Distance PMF for Random SGMCs

Formalization of the ensemble weight enumerator analysis and the probability mass function of the
two-row sub-code minimum Hamming distance $d_{\min,2}$ for random staircase generator matrix
codes (SGMCs) over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, proved under standard Lean axioms:

- **Layer codeword weight distribution**: Exact count of binary vectors in layer
  $\mathscr{C}_\ell$ (`layerCodewordSet`) of Hamming weight $d$, together with the layer
  generating polynomial identity
  $\sum_{c \in \mathscr{C}_\ell} X^{w_H(c)} = X^{w_\ell}(1 + X)^{n_\ell - w_\ell}$.
- **Partial and complete ensemble weight spectrum (Eqs. (25)–(27), Table I, Example 2)**:
  Definitions and ensemble average identities for the partial weight spectrum polynomial
  $B^{(\ell)}(X)$ (`partialEnsembleWeightPoly`, `avg_partialWeightPoly_eq`), the complete ensemble
  weight spectrum polynomial $B(X)$ (`ensembleWeightPoly`, `avg_codeWeightPoly_eq`), the totally
  random linear code weight spectrum $A(X)$ (`totallyRandomWeightPoly`), and their total codeword
  count evaluations $B(1) = A(1) = 2^k$.
- **Sub-code minimum distance chain**: Definitions `subcodeSpan` and `subcodeMinDist`, equality
  `subcodeMinDist G k = Set.hammingMinDist G.generatedBy`, monotonicity
  $d_{\min,k} \le \dots \le d_{\min,1}$, and the base value $d_{\min,1} = w_0$.
- **Ensemble PMF of $d_{\min,2}$ and Example 3 (Eqs. (28)–(29))**: Exact formula for
  $d_{\min,2}(G)$ in terms of the prefix overlap weight of row $1$ on $[0, w_0)$, support bounds
  $w_1 \le d_{\min,2} \le w_1 + \min(\lfloor w_0/2 \rfloor, w_0 - w_1)$, the exact ensemble PMF
  formulas (`prob_subcodeMinDist_two_eq_of_lt`, `prob_subcodeMinDist_two_eq_of_eq`), and the
  $[128, 64]$ Reed–Muller profile bound $\Pr\{d_{\min,2} \ge 13\} > 9/10$ for
  $(w_0, w_1) = (16, 8)$.

## Main declarations

- `Papers.arxiv_2402_16245.layerCodewordSet`,
  `Papers.arxiv_2402_16245.weightDistribution_layerCodewordSet`,
  `Papers.arxiv_2402_16245.sum_X_pow_hammingNorm_layerCodeword`.
- `Papers.arxiv_2402_16245.partialEnsembleWeightPoly`,
  `Papers.arxiv_2402_16245.avg_partialWeightPoly_eq`,
  `Papers.arxiv_2402_16245.ensembleWeightPoly`,
  `Papers.arxiv_2402_16245.avg_codeWeightPoly_eq`,
  `Papers.arxiv_2402_16245.totallyRandomWeightPoly`,
  `Papers.arxiv_2402_16245.eval_one_ensembleWeightPoly`,
  `Papers.arxiv_2402_16245.eval_one_totallyRandomWeightPoly`.
- `Papers.arxiv_2402_16245.subcodeSpan`, `Papers.arxiv_2402_16245.subcodeMinDist`,
  `Papers.arxiv_2402_16245.subcodeSpan_eq_generatedBy_of_le`,
  `Papers.arxiv_2402_16245.subcodeMinDist_antitone`,
  `Papers.arxiv_2402_16245.subcodeMinDist_one_eq`.
- `Papers.arxiv_2402_16245.subcodeMinDist_two_eq`,
  `Papers.arxiv_2402_16245.subcodeMinDist_two_mem_Icc`,
  `Papers.arxiv_2402_16245.prob_subcodeMinDist_two_eq_of_lt`,
  `Papers.arxiv_2402_16245.prob_subcodeMinDist_two_eq_of_eq`,
  `Papers.arxiv_2402_16245.rmExample_dmin2_tail_gt`.

## Source correspondence

Corresponds to Section 3.B (Equations (25)–(29), Table I, Example 2, and Example 3).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Finset Matrix Polynomial TauCeti

namespace Papers.arxiv_2402_16245

/-! ### Layer codeword weight distribution -/

section LayerWeightDistribution

/-- The set of all binary vectors `c : Fin n → ZMod 2` satisfying the layer-`ℓ` support
condition `IsLayerCodeword w ℓ c`. -/
def layerCodewordSet (n : ℕ) {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) : Set (Fin n → ZMod 2) :=
  {c | IsLayerCodeword w ℓ c}

/-- Definitional unfolding of `layerCodewordSet`. -/
lemma layerCodewordSet_def (n : ℕ) {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    layerCodewordSet n w ℓ = {c | IsLayerCodeword w ℓ c} := rfl

/-- Membership characterization for `layerCodewordSet`. -/
@[simp, grind =]
theorem mem_layerCodewordSet_iff {n k : ℕ} {w : Fin k → ℕ} {ℓ : Fin k} {c : Fin n → ZMod 2} :
    c ∈ layerCodewordSet n w ℓ ↔ IsLayerCodeword w ℓ c := Iff.rfl

/-- Starting index `staircaseStart w ℓ` is bounded above by the code length `n`. -/
lemma staircaseStart_le_length {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    staircaseStart w ℓ ≤ n := by
  have h := staircaseEnd_le_length hw ℓ
  rw [staircaseEnd_eq_start_add] at h
  omega

private lemma card_finset_card_eq (m r : ℕ) :
    (univ.filter fun s : Finset (Fin m) ↦ s.card = r).card = m.choose r := by
  have h : univ.filter (fun s : Finset (Fin m) ↦ s.card = r) =
      (univ : Finset (Fin m)).powersetCard r := by
    ext s
    simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma hammingNorm_eq_add_of_isLayerCodeword {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {ℓ : Fin k} {c : Fin n → ZMod 2}
    (hc : IsLayerCodeword w ℓ c) :
    hammingNorm c =
      w ℓ + (univ.filter fun i : Fin (staircaseStart w ℓ) ↦
        c ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw ℓ)⟩ ≠ 0).card := by
  have hend_le : staircaseEnd w ℓ ≤ n := staircaseEnd_le_length hw ℓ
  have hend_eq : staircaseEnd w ℓ = staircaseStart w ℓ + w ℓ := staircaseEnd_eq_start_add w ℓ
  rw [hammingNorm]
  let supp := univ.filter fun j : Fin n ↦ c j ≠ 0
  let suppLo := supp.filter fun j : Fin n ↦ j.1 < staircaseStart w ℓ
  let suppMid := supp.filter fun j : Fin n ↦ ¬ j.1 < staircaseStart w ℓ
  have hsplit : supp.card = suppLo.card + suppMid.card :=
    (card_filter_add_card_filter_not (s := supp) (fun j : Fin n ↦ j.1 < staircaseStart w ℓ)).symm
  have hLo : suppLo.card =
      (univ.filter fun i : Fin (staircaseStart w ℓ) ↦
        c ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw ℓ)⟩ ≠ 0).card := by
    let eLo : {j : Fin n // j ∈ suppLo} ≃
        {i : Fin (staircaseStart w ℓ) //
          c ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw ℓ)⟩ ≠ 0} :=
      { toFun := fun j ↦
          let hj := mem_filter.mp j.2
          ⟨⟨j.1.1, hj.2⟩, (mem_filter.mp hj.1).2⟩
        invFun := fun i ↦
          ⟨⟨i.1.1, lt_of_lt_of_le i.1.2 (staircaseStart_le_length hw ℓ)⟩,
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, i.2⟩, i.1.2⟩⟩
        left_inv := fun j ↦ by ext; rfl
        right_inv := fun i ↦ by ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eLo, Fintype.card_subtype]
  have hMid : suppMid.card = w ℓ := by
    let eMid : {j : Fin n // j ∈ suppMid} ≃ Fin (w ℓ) :=
      { toFun := fun j ↦
          let hj := mem_filter.mp j.2
          have hc0 : c j.1 ≠ 0 := (mem_filter.mp hj.1).2
          have hlo : staircaseStart w ℓ ≤ j.1.1 := not_lt.mp hj.2
          have hhi : j.1.1 < staircaseEnd w ℓ := by
            by_contra hge
            exact hc0 (hc.2 j.1 (not_lt.mp hge))
          ⟨j.1.1 - staircaseStart w ℓ, by omega⟩
        invFun := fun m ↦
          ⟨⟨staircaseStart w ℓ + m.1, by omega⟩, by
            have hlo : staircaseStart w ℓ ≤ staircaseStart w ℓ + m.1 := Nat.le_add_right _ _
            have hhi : staircaseStart w ℓ + m.1 < staircaseEnd w ℓ := by omega
            have hc1 : c ⟨staircaseStart w ℓ + m.1, by omega⟩ = 1 := hc.1 _ hlo hhi
            simp only [suppMid, supp, mem_filter, mem_univ, true_and, hc1, ne_eq, one_ne_zero,
              not_false_eq_true]
            omega⟩
        left_inv := fun j ↦ by
          have hlo : staircaseStart w ℓ ≤ j.1.1 := not_lt.mp (mem_filter.mp j.2).2
          ext
          dsimp
          omega
        right_inv := fun m ↦ by ext; dsimp; omega }
    rw [← Fintype.card_coe, Fintype.card_congr eMid, Fintype.card_fin]
  rw [hsplit, hLo, hMid, add_comm]

/-- Bijection between layer-`ℓ` codewords of Hamming weight `d` (for `w ℓ ≤ d`) and subsets of
`Fin (staircaseStart w ℓ)` of cardinality `d - w ℓ`. -/
def layerCodewordWeightEquiv {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) {d : ℕ} (hd : w ℓ ≤ d) :
    {c : Fin n → ZMod 2 // IsLayerCodeword w ℓ c ∧ hammingNorm c = d} ≃
      {s : Finset (Fin (staircaseStart w ℓ)) // s.card = d - w ℓ} where
  toFun c :=
    ⟨univ.filter fun i : Fin (staircaseStart w ℓ) ↦
      c.1 ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw ℓ)⟩ ≠ 0, by
      have hnorm := hammingNorm_eq_add_of_isLayerCodeword hw c.2.1
      rw [c.2.2] at hnorm
      omega⟩
  invFun s :=
    ⟨fun j : Fin n ↦
      if hj : j.1 < staircaseStart w ℓ then
        if ⟨j.1, hj⟩ ∈ s.1 then 1 else 0
      else if j.1 < staircaseEnd w ℓ then 1 else 0, by
      have hend : staircaseEnd w ℓ = staircaseStart w ℓ + w ℓ := staircaseEnd_eq_start_add w ℓ
      have hlayer : IsLayerCodeword w ℓ (fun j : Fin n ↦
          if hj : j.1 < staircaseStart w ℓ then
            if ⟨j.1, hj⟩ ∈ s.1 then 1 else 0
          else if j.1 < staircaseEnd w ℓ then 1 else 0) := by
        refine ⟨fun j hlo hhi ↦ ?_, fun j hhi ↦ ?_⟩
        · have h1 : ¬ j.1 < staircaseStart w ℓ := not_lt.mpr hlo
          simp only [h1, ↓reduceDIte, hhi, ↓reduceIte]
        · have h1 : ¬ j.1 < staircaseStart w ℓ := by omega
          have h2 : ¬ j.1 < staircaseEnd w ℓ := not_lt.mpr hhi
          simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      refine ⟨hlayer, ?_⟩
      rw [hammingNorm_eq_add_of_isLayerCodeword hw hlayer]
      have hfilt : (univ.filter fun i : Fin (staircaseStart w ℓ) ↦
          (if hj : i.1 < staircaseStart w ℓ then
            if ⟨i.1, hj⟩ ∈ s.1 then (1 : ZMod 2) else 0
          else if i.1 < staircaseEnd w ℓ then 1 else 0) ≠ 0) = s.1 := by
        ext i
        simp only [mem_filter, mem_univ, true_and, i.2, ↓reduceDIte, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, Decidable.not_not]
      rw [hfilt, s.2]
      omega⟩
  left_inv c := by
    ext j
    by_cases hj : j.1 < staircaseStart w ℓ
    · simp only [hj, ↓reduceDIte, mem_filter, mem_univ, true_and]
      split_ifs with hne
      · have hcases : c.1 j = 0 ∨ c.1 j = 1 := by
          generalize c.1 j = x
          fin_cases x <;> [left; right] <;> rfl
        exact (hcases.resolve_left hne).symm
      · push Not at hne
        exact hne.symm
    · by_cases hj2 : j.1 < staircaseEnd w ℓ
      · simp only [hj, ↓reduceDIte, hj2, ↓reduceIte]
        exact (c.2.1.1 j (not_lt.mp hj) hj2).symm
      · simp only [hj, ↓reduceDIte, hj2, ↓reduceIte]
        exact (c.2.1.2 j (not_lt.mp hj2)).symm
  right_inv s := by
    ext i
    simp only [mem_filter, mem_univ, true_and, i.2, ↓reduceDIte, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Decidable.not_not]

/-- Exact weight distribution of layer `ℓ`: the number of codewords in `layerCodewordSet n w ℓ` of
Hamming weight `d` is `Choose (staircaseStart w ℓ) (d - w ℓ)` for `w ℓ ≤ d ≤ staircaseEnd w ℓ`,
and `0` otherwise. -/
theorem weightDistribution_layerCodewordSet {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) (d : ℕ) :
    (layerCodewordSet n w ℓ).weightDistribution d =
      if w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ then (staircaseStart w ℓ).choose (d - w ℓ) else 0 := by
  rw [Set.weightDistribution_def]
  by_cases hd_lo : w ℓ ≤ d
  · have hcongr := Nat.card_congr (layerCodewordWeightEquiv hw ℓ hd_lo)
    change Nat.card {c : Fin n → ZMod 2 // IsLayerCodeword w ℓ c ∧ hammingNorm c = d} = _
    rw [hcongr, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_finset_card_eq (staircaseStart w ℓ) (d - w ℓ)]
    split_ifs with hd_hi
    · rfl
    · have hend : staircaseEnd w ℓ = staircaseStart w ℓ + w ℓ := staircaseEnd_eq_start_add w ℓ
      exact Nat.choose_eq_zero_of_lt (by omega)
  · have hemp :
        IsEmpty {x : Fin n → ZMod 2 // x ∈ layerCodewordSet n w ℓ ∧ hammingNorm x = d} := by
      refine ⟨fun ⟨c, hc, hnorm⟩ ↦ ?_⟩
      have h := hammingNorm_eq_add_of_isLayerCodeword hw hc
      omega
    rw [Nat.card_of_isEmpty]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 hd_lo).symm

/-- Generating polynomial identity for layer `ℓ` over `ℝ`:
$\sum_{c \in \mathscr{C}_\ell} X^{w_H(c)} = X^{w_\ell}(1 + X)^{n_\ell - w_\ell}$. -/
theorem sum_X_pow_hammingNorm_layerCodeword {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    ∑ c ∈ @Finset.filter (Fin n → ZMod 2) (IsLayerCodeword w ℓ) (Classical.decPred _) univ,
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm c =
      (Polynomial.X : Polynomial ℝ) ^ w ℓ *
        (1 + (Polynomial.X : Polynomial ℝ)) ^ staircaseStart w ℓ := by
  classical
  have hmaps : ∀ c ∈ (univ : Finset (Fin n → ZMod 2)).filter (IsLayerCodeword w ℓ),
      hammingNorm c ∈ Finset.range (n + 1) := by
    intro c _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using (hammingNorm_le_card_fintype (x := c)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ d ∈ Finset.range (n + 1),
      (∑ c ∈ ((univ : Finset (Fin n → ZMod 2)).filter (IsLayerCodeword w ℓ)).filter
          (fun c ↦ hammingNorm c = d),
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm c) =
        ((layerCodewordSet n w ℓ).weightDistribution d : ℝ) •
          (Polynomial.X : Polynomial ℝ) ^ d := by
    intro d _
    have hcongr : ∑ c ∈ ((univ : Finset (Fin n → ZMod 2)).filter (IsLayerCodeword w ℓ)).filter
          (fun c ↦ hammingNorm c = d),
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm c =
        ∑ _c ∈ ((univ : Finset (Fin n → ZMod 2)).filter (IsLayerCodeword w ℓ)).filter
          (fun c ↦ hammingNorm c = d),
          (Polynomial.X : Polynomial ℝ) ^ d := by
      refine sum_congr rfl fun c hc ↦ ?_
      rw [(mem_filter.mp hc).2]
    rw [hcongr, sum_const, Nat.cast_smul_eq_nsmul]
    congr 1
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    congr 1
    ext c
    simp [mem_layerCodewordSet_iff]
  rw [sum_congr rfl hfiber]
  simp_rw [weightDistribution_layerCodewordSet hw ℓ]
  have hend_le : staircaseEnd w ℓ ≤ n := staircaseEnd_le_length hw ℓ
  have hend_eq : staircaseEnd w ℓ = staircaseStart w ℓ + w ℓ := staircaseEnd_eq_start_add w ℓ
  have hfilt : ∑ d ∈ Finset.range (n + 1),
      ((if w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ then
          (staircaseStart w ℓ).choose (d - w ℓ) else 0 : ℕ) : ℝ) •
        (Polynomial.X : Polynomial ℝ) ^ d =
      ∑ d ∈ (Finset.range (n + 1)).filter (fun d ↦ w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ),
        ((staircaseStart w ℓ).choose (d - w ℓ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ d := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun d ↦ w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ)]
    have hzero : ∑ d ∈ (Finset.range (n + 1)).filter
        (fun d ↦ ¬ (w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ)),
        ((if w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ then
          (staircaseStart w ℓ).choose (d - w ℓ) else 0 : ℕ) : ℝ) •
          (Polynomial.X : Polynomial ℝ) ^ d = 0 := by
      refine sum_eq_zero fun d hd ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hd).2, Nat.cast_zero, zero_smul]
    rw [hzero, add_zero]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hd).2 h]
  rw [hfilt]
  have hreindex : ∑ d ∈ (Finset.range (n + 1)).filter (fun d ↦ w ℓ ≤ d ∧ d ≤ staircaseEnd w ℓ),
      ((staircaseStart w ℓ).choose (d - w ℓ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ d =
      ∑ j ∈ Finset.range (staircaseStart w ℓ + 1),
        ((staircaseStart w ℓ).choose j : ℝ) •
          (Polynomial.X : Polynomial ℝ) ^ (w ℓ + j) := by
    symm
    refine Finset.sum_nbij (fun j ↦ w ℓ + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [mem_filter, Finset.mem_range]
      omega
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
    · intro d hd
      simp only [Finset.mem_coe, mem_filter, Finset.mem_range] at hd
      refine ⟨d - w ℓ, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · dsimp only
        omega
    · intro j _
      rw [Nat.add_sub_cancel_left]
  rw [hreindex]
  simp_rw [pow_add, ← mul_smul_comm]
  rw [← Finset.mul_sum]
  congr 1
  rw [add_comm (1 : Polynomial ℝ), add_pow (Polynomial.X : Polynomial ℝ) 1 (staircaseStart w ℓ)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, ← smul_eq_C_mul]

end LayerWeightDistribution

/-! ### Partial and complete ensemble weight spectrum (Eqs. (25)–(27), Table I, Example 2) -/

section EnsembleWeightSpectrum

/-- Partial ensemble weight spectrum polynomial for layer `ℓ` (Eq. (25) and Table I):
$B^{(\ell)}(X) = 2^\ell X^{w_\ell} (1/2 + (1/2) X)^{n_\ell - w_\ell}$. -/
noncomputable def partialEnsembleWeightPoly {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) : Polynomial ℝ :=
  ((2 : ℝ) ^ ℓ.1) • ((Polynomial.X : Polynomial ℝ) ^ w ℓ *
    (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
      (Polynomial.X : Polynomial ℝ)) ^ staircaseStart w ℓ)

/-- Definitional unfolding of `partialEnsembleWeightPoly`. -/
lemma partialEnsembleWeightPoly_def {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    partialEnsembleWeightPoly w ℓ =
      ((2 : ℝ) ^ ℓ.1) • ((Polynomial.X : Polynomial ℝ) ^ w ℓ *
        (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.X : Polynomial ℝ)) ^ staircaseStart w ℓ) := rfl

private lemma staircaseStart_zero_of_lt {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) :
    staircaseStart w ⟨0, hk⟩ = 0 := by
  rw [staircaseStart_def]
  have hempty : univ.filter (· < (⟨0, hk⟩ : Fin k)) = ∅ := by
    ext i
    simp [Fin.lt_def]
  rw [hempty, sum_empty]

/-- Starting index at layer `1` equals `w 0` (Table I, row `u ∈ U_1`). -/
@[simp]
theorem staircaseStart_one {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℕ) :
    staircaseStart w ⟨1, hk⟩ = w ⟨0, by omega⟩ := by
  rw [staircaseStart_def]
  have hfilter : univ.filter (· < (⟨1, hk⟩ : Fin k)) = {⟨0, by omega⟩} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.lt_def, Fin.ext_iff]
    omega
  rw [hfilter, sum_singleton]

/-- Starting index at layer `2` equals `w 0 + w 1` (Table I, row `u ∈ U_2`). -/
@[simp]
theorem staircaseStart_two {k : ℕ} (hk : 3 ≤ k) (w : Fin k → ℕ) :
    staircaseStart w ⟨2, hk⟩ = w ⟨0, by omega⟩ + w ⟨1, by omega⟩ := by
  rw [staircaseStart_def]
  have hfilter : univ.filter (· < (⟨2, hk⟩ : Fin k)) =
      insert ⟨0, by omega⟩ {⟨1, by omega⟩} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.lt_def, Fin.ext_iff]
    omega
  rw [hfilter, sum_insert (by simp [Fin.ext_iff]), sum_singleton]

/-- Table I specialization at layer `0`: $B^{(0)}(X) = X^{w_0}$. -/
theorem partialEnsembleWeightPoly_zero {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) :
    partialEnsembleWeightPoly w ⟨0, hk⟩ = (Polynomial.X : Polynomial ℝ) ^ w ⟨0, hk⟩ := by
  rw [partialEnsembleWeightPoly_def, staircaseStart_zero_of_lt hk]
  simp

/-- Table I specialization at layer `1`: $B^{(1)}(X) = 2 X^{w_1} (1/2 + (1/2) X)^{w_0}$. -/
theorem partialEnsembleWeightPoly_one {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℕ) :
    partialEnsembleWeightPoly w ⟨1, hk⟩ =
      (2 : ℝ) • ((Polynomial.X : Polynomial ℝ) ^ w ⟨1, hk⟩ *
        (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.X : Polynomial ℝ)) ^ w ⟨0, by omega⟩) := by
  rw [partialEnsembleWeightPoly_def, staircaseStart_one hk]
  simp

/-- Table I specialization at layer `2`:
$B^{(2)}(X) = 2^2 X^{w_2} (1/2 + (1/2) X)^{w_0 + w_1}$. -/
theorem partialEnsembleWeightPoly_two {k : ℕ} (hk : 3 ≤ k) (w : Fin k → ℕ) :
    partialEnsembleWeightPoly w ⟨2, hk⟩ =
      ((2 : ℝ) ^ 2) • ((Polynomial.X : Polynomial ℝ) ^ w ⟨2, hk⟩ *
        (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.X : Polynomial ℝ)) ^ (w ⟨0, by omega⟩ + w ⟨1, by omega⟩)) := by
  rw [partialEnsembleWeightPoly_def, staircaseStart_two hk]

private lemma staircaseStart_le_card_belowStaircaseCoord {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    staircaseStart w ℓ ≤ Fintype.card (BelowStaircaseCoord n k w) := by
  let f : Fin (staircaseStart w ℓ) → BelowStaircaseCoord n k w := fun i ↦
    ⟨(ℓ, ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw ℓ)⟩), i.2⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ h
    have hval := congr_arg (fun p : BelowStaircaseCoord n k w ↦ p.1.2.1) h
    exact Fin.ext hval
  simpa using Fintype.card_le_of_injective f hfinj

/-- **Ensemble partial weight spectrum identity (Eq. (25))**: for any staircase profile `w`, the
average over `G : StaircaseEnsemble n k w` of the layer-`ℓ` weight polynomial
$\sum_{u \in \mathcal{U}_\ell} X^{w_H(u G)}$ equals `partialEnsembleWeightPoly w ℓ`. -/
theorem avg_partialWeightPoly_eq {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    ((Fintype.card (StaircaseEnsemble n k w) : ℝ))⁻¹ •
      ∑ G : StaircaseEnsemble n k w,
        ∑ u ∈ rightmostOneSet ℓ, (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1) =
      partialEnsembleWeightPoly w ℓ := by
  classical
  let B := Fintype.card (BelowStaircaseCoord n k w)
  let s := staircaseStart w ℓ
  have hsB : s ≤ B := staircaseStart_le_card_belowStaircaseCoord hw ℓ
  have hswap :
      (∑ G : StaircaseEnsemble n k w,
        ∑ u ∈ rightmostOneSet ℓ, (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1)) =
      ∑ u ∈ rightmostOneSet ℓ,
        ∑ G : StaircaseEnsemble n k w,
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1) := Finset.sum_comm
  have hinner : ∀ u ∈ rightmostOneSet ℓ,
      (∑ G : StaircaseEnsemble n k w,
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1)) =
        ((2 : ℝ) ^ (B - s)) •
          ((Polynomial.X : Polynomial ℝ) ^ w ℓ *
            (1 + (Polynomial.X : Polynomial ℝ)) ^ s) := by
    intro u hu
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Fin n → ZMod 2)))
      (g := fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1) (fun _ _ ↦ mem_univ _)]
    have hterm : ∀ c : Fin n → ZMod 2,
        (∑ G ∈ univ.filter (fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1 = c),
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1)) =
          ((if IsLayerCodeword w ℓ c then (2 : ℝ) ^ (B - s) else 0)) •
            (Polynomial.X : Polynomial ℝ) ^ hammingNorm c := by
      intro c
      have hcongr : ∑ G ∈ univ.filter (fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1 = c),
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1) =
          ∑ _G ∈ univ.filter (fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1 = c),
            (Polynomial.X : Polynomial ℝ) ^ hammingNorm c := by
        refine sum_congr rfl fun G hG ↦ ?_
        rw [(mem_filter.mp hG).2]
      rw [hcongr, sum_const, card_staircaseEnsemble_vecMul_eq hw hu c]
      by_cases hc : IsLayerCodeword w ℓ c
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
          ite_eq_left_iff.mpr fun h ↦ absurd hc h, ← Nat.cast_smul_eq_nsmul ℝ,
          Nat.cast_pow, Nat.cast_ofNat]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc, zero_smul, zero_smul]
    rw [sum_congr rfl fun c _ ↦ hterm c]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n → ZMod 2))
      (IsLayerCodeword w ℓ)]
    have hzero : ∑ c ∈ (univ : Finset (Fin n → ZMod 2)).filter
        (fun c ↦ ¬ IsLayerCodeword w ℓ c),
        (if IsLayerCodeword w ℓ c then (2 : ℝ) ^ (B - s) else 0) •
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm c = 0 := by
      refine sum_eq_zero fun c hc ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hc).2, zero_smul]
    rw [hzero, add_zero]
    have hpos : ∑ c ∈ (univ : Finset (Fin n → ZMod 2)).filter (IsLayerCodeword w ℓ),
        (if IsLayerCodeword w ℓ c then (2 : ℝ) ^ (B - s) else 0) •
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm c =
        ((2 : ℝ) ^ (B - s)) •
          ∑ c ∈ (univ : Finset (Fin n → ZMod 2)).filter (IsLayerCodeword w ℓ),
            (Polynomial.X : Polynomial ℝ) ^ hammingNorm c := by
      rw [Finset.smul_sum]
      refine sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hc).2 h]
    rw [hpos]
    congr 1
    convert sum_X_pow_hammingNorm_layerCodeword hw ℓ
  rw [hswap, sum_congr rfl hinner, sum_const, card_rightmostOneSet ℓ, card_staircaseEnsemble w,
    Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have hB : ((2 : ℝ) ^ B)⁻¹ = ((2 : ℝ) ^ (B - s))⁻¹ * ((2 : ℝ) ^ s)⁻¹ := by
    have hpow : (2 : ℝ) ^ B = (2 : ℝ) ^ (B - s) * (2 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsB]
    rw [hpow, mul_inv]
  have hhalf : (1 + (Polynomial.X : Polynomial ℝ)) ^ s =
      ((2 : ℝ) ^ s) • (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
        (Polynomial.X : Polynomial ℝ)) ^ s := by
    have hC : Polynomial.C ((2 : ℝ) ^ s) *
        (Polynomial.C (1 / 2 : ℝ) +
          Polynomial.C (1 / 2 : ℝ) * (Polynomial.X : Polynomial ℝ)) ^ s =
        (Polynomial.C (2 : ℝ) *
          (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
            (Polynomial.X : Polynomial ℝ))) ^ s := by
      rw [Polynomial.C_pow, mul_pow]
    rw [smul_eq_C_mul, hC]
    congr 1
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  rw [hB, hhalf, mul_smul_comm, smul_smul, smul_smul, smul_smul, partialEnsembleWeightPoly_def]
  congr 1
  have hne1 : (2 : ℝ) ^ (B - s) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hne1, hne2]

/-- Complete ensemble weight spectrum polynomial (Eq. (26)):
$B(X) = 1 + \sum_{\ell = 0}^{k-1} B^{(\ell)}(X)$. -/
noncomputable def ensembleWeightPoly {k : ℕ} (w : Fin k → ℕ) : Polynomial ℝ :=
  1 + ∑ ℓ : Fin k, partialEnsembleWeightPoly w ℓ

/-- Definitional unfolding of `ensembleWeightPoly`. -/
lemma ensembleWeightPoly_def {k : ℕ} (w : Fin k → ℕ) :
    ensembleWeightPoly w = 1 + ∑ ℓ : Fin k, partialEnsembleWeightPoly w ℓ := rfl

private lemma weightPolynomial_generatedBy_map_eq {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : IsStaircaseMatrix w G) :
    ((G.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial).map (Int.castRingHom ℝ) =
      1 + ∑ ℓ : Fin k, ∑ u ∈ rightmostOneSet ℓ,
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G) := by
  classical
  let C : Set (Fin n → ZMod 2) := G.generatedBy
  have hC_fin : C.Finite := Set.toFinite C
  rw [Set.weightPolynomial_def, Polynomial.map_sum]
  have hmon : ∀ d ∈ Finset.range (n + 1),
      (Polynomial.monomial d (C.weightDistribution d : ℤ)).map (Int.castRingHom ℝ) =
        ∑ c ∈ hC_fin.toFinset.filter (fun c ↦ hammingNorm c = d),
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm c := by
    intro d _
    rw [Polynomial.map_monomial, eq_intCast, Int.cast_natCast,
      Set.weightDistribution_eq_card_filter hC_fin d]
    have hcongr : ∑ c ∈ hC_fin.toFinset.filter (fun c ↦ hammingNorm c = d),
        (Polynomial.X : Polynomial ℝ) ^ hammingNorm c =
        ∑ _c ∈ hC_fin.toFinset.filter (fun c ↦ hammingNorm c = d),
          (Polynomial.X : Polynomial ℝ) ^ d := by
      refine sum_congr rfl fun c hc ↦ ?_
      rw [(mem_filter.mp hc).2]
    rw [hcongr, sum_const, ← Polynomial.C_mul_X_pow_eq_monomial, ← smul_eq_C_mul,
      Nat.cast_smul_eq_nsmul]
  rw [Fintype.card_fin, sum_congr rfl hmon]
  have hmaps : ∀ c ∈ hC_fin.toFinset, hammingNorm c ∈ Finset.range (n + 1) := by
    intro c _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using (hammingNorm_le_card_fintype (x := c)))
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  have henc : ∑ c ∈ hC_fin.toFinset, (Polynomial.X : Polynomial ℝ) ^ hammingNorm c =
      ∑ u : Fin k → ZMod 2, (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G) := by
    symm
    refine Finset.sum_nbij (fun u : Fin k → ZMod 2 ↦ u ᵥ* G) ?_ ?_ ?_ ?_
    · intro u _
      rw [Set.Finite.mem_toFinset]
      exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
    · intro u₁ _ u₂ _ h
      dsimp only at h
      have hsub : (u₁ - u₂) ᵥ* G = 0 := by
        rw [Matrix.sub_vecMul, h, sub_self]
      rw [Matrix.vecMul_eq_sum] at hsub
      have h0 := Fintype.linearIndependent_iff.mp (hG.linearIndependent_rows hw) (u₁ - u₂) hsub
      ext i
      exact sub_eq_zero.mp (h0 i)
    · intro c hc
      have hc' : c ∈ hC_fin.toFinset := hc
      rw [Set.Finite.mem_toFinset] at hc'
      obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp hc'
      exact ⟨u, mem_univ u, hu⟩
    · intro _ _
      rfl
  rw [henc, ← Finset.add_sum_erase univ _ (mem_univ (0 : Fin k → ZMod 2))]
  have h0 : (Polynomial.X : Polynomial ℝ) ^ hammingNorm ((0 : Fin k → ZMod 2) ᵥ* G) = 1 := by
    simp
  rw [h0]
  congr 1
  have herase : univ.erase (0 : Fin k → ZMod 2) =
      (univ : Finset (Fin k)).biUnion rightmostOneSet := by
    ext u
    simp only [mem_erase, ne_eq, mem_univ, and_true, mem_biUnion, true_and]
    constructor
    · intro hu
      obtain ⟨ℓ, hℓ, _⟩ := existsUnique_rightmostOneSet hu
      exact ⟨ℓ, hℓ⟩
    · rintro ⟨ℓ, hℓ⟩ h0'
      have h1 := (mem_filter.mp hℓ).2.1
      rw [h0', Pi.zero_apply] at h1
      exact zero_ne_one h1
  have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint rightmostOneSet := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have hu0 : u ≠ 0 := by
      intro h0'
      have h1 := (mem_filter.mp hu₁).2.1
      rw [h0', Pi.zero_apply] at h1
      exact zero_ne_one h1
    obtain ⟨_, _, huniq⟩ := existsUnique_rightmostOneSet hu0
    exact hne ((huniq ℓ₁ hu₁).trans (huniq ℓ₂ hu₂).symm)
  rw [herase, Finset.sum_biUnion hdisj]

/-- **Complete ensemble weight spectrum theorem (Eq. (26))**: for any staircase profile `w`, the
average over `G : StaircaseEnsemble n k w` of the code weight enumerator polynomial
$A_G(X) = \sum_{c \in \mathscr{C}(G)} X^{w_H(c)}$ equals `ensembleWeightPoly w`. -/
theorem avg_codeWeightPoly_eq {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) :
    ((Fintype.card (StaircaseEnsemble n k w) : ℝ))⁻¹ •
      ∑ G : StaircaseEnsemble n k w,
        ((G.1.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial).map
          (Int.castRingHom ℝ) =
      ensembleWeightPoly w := by
  have hsummand : ∀ G : StaircaseEnsemble n k w,
      ((G.1.generatedBy : Set (Fin n → ZMod 2)).weightPolynomial).map (Int.castRingHom ℝ) =
        1 + ∑ ℓ : Fin k, ∑ u ∈ rightmostOneSet ℓ,
          (Polynomial.X : Polynomial ℝ) ^ hammingNorm (u ᵥ* G.1) :=
    fun G ↦ weightPolynomial_generatedBy_map_eq hw G.2
  simp_rw [hsummand]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.sum_comm, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hcard_ne : (Fintype.card (StaircaseEnsemble n k w) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hcard_ne, one_smul, Finset.smul_sum, ensembleWeightPoly_def]
  congr 1
  refine sum_congr rfl fun ℓ _ ↦ ?_
  exact avg_partialWeightPoly_eq hw ℓ

/-- Ensemble weight spectrum polynomial of a totally random `[n, k]` binary linear code
(Eq. (27), Example 2): $A(X) = 1 + (2^k - 1)(1/2 + (1/2) X)^n$. -/
noncomputable def totallyRandomWeightPoly (n k : ℕ) : Polynomial ℝ :=
  1 + ((2 : ℝ) ^ k - 1) • (Polynomial.C (1 / 2 : ℝ) +
    Polynomial.C (1 / 2 : ℝ) * (Polynomial.X : Polynomial ℝ)) ^ n

/-- Definitional unfolding of `totallyRandomWeightPoly`. -/
lemma totallyRandomWeightPoly_def (n k : ℕ) :
    totallyRandomWeightPoly n k =
      1 + ((2 : ℝ) ^ k - 1) • (Polynomial.C (1 / 2 : ℝ) +
        Polynomial.C (1 / 2 : ℝ) * (Polynomial.X : Polynomial ℝ)) ^ n := rfl

private lemma sum_fin_two_pow (k : ℕ) :
    ∑ ℓ : Fin k, (2 : ℝ) ^ ℓ.1 = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

/-- Evaluating the complete SGMC ensemble weight spectrum at `X = 1` yields total codeword count
$B(1) = 2^k$. -/
@[simp]
theorem eval_one_ensembleWeightPoly {k : ℕ} (w : Fin k → ℕ) :
    (ensembleWeightPoly w).eval 1 = (2 : ℝ) ^ k := by
  rw [ensembleWeightPoly_def, Polynomial.eval_add, Polynomial.eval_one,
    ← Polynomial.coe_evalRingHom, map_sum]
  have hterm : ∀ ℓ : Fin k, (Polynomial.evalRingHom 1) (partialEnsembleWeightPoly w ℓ) =
      (2 : ℝ) ^ ℓ.1 := by
    intro ℓ
    rw [Polynomial.coe_evalRingHom, partialEnsembleWeightPoly_def]
    simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, smul_eq_mul]
    norm_num
  simp_rw [hterm, sum_fin_two_pow]
  ring

/-- Evaluating the totally random linear code weight spectrum at `X = 1` yields $A(1) = 2^k$. -/
@[simp]
theorem eval_one_totallyRandomWeightPoly (n k : ℕ) :
    (totallyRandomWeightPoly n k).eval 1 = (2 : ℝ) ^ k := by
  rw [totallyRandomWeightPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, smul_eq_mul]
  norm_num

/-- Example 2 specialization: for length `n = 128` and dimension `k = 64`, both the random SGMC
ensemble weight spectrum and the totally random code weight spectrum evaluate to `2 ^ 64` at
`1`. -/
theorem example2_eval_one_eq (w : Fin 64 → ℕ) :
    (ensembleWeightPoly w).eval 1 = (totallyRandomWeightPoly 128 64).eval 1 := by
  rw [eval_one_ensembleWeightPoly, eval_one_totallyRandomWeightPoly]

end EnsembleWeightSpectrum

/-! ### Sub-code minimum Hamming distance chain -/

section SubcodeMinimumDistance

/-- The linear sub-code $\mathcal{D}_j \cup \{\bm{0}\}$ spanned by the first `j` rows of `G`. -/
def subcodeSpan {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {r | ∃ i : Fin k, i.1 < j ∧ G i = r}

/-- Definitional unfolding of `subcodeSpan`. -/
lemma subcodeSpan_def {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) :
    subcodeSpan G j = Submodule.span (ZMod 2) {r | ∃ i : Fin k, i.1 < j ∧ G i = r} := rfl

/-- Minimum Hamming distance $d_{\min,j}$ of the `j`-th sub-code `subcodeSpan G j`. -/
noncomputable def subcodeMinDist {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) : ℕ :=
  Set.hammingMinDist (subcodeSpan G j : Set (Fin n → ZMod 2))

/-- Definitional unfolding of `subcodeMinDist`. -/
lemma subcodeMinDist_def {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) :
    subcodeMinDist G j = Set.hammingMinDist (subcodeSpan G j : Set (Fin n → ZMod 2)) := rfl

/-- For `k ≤ j`, `subcodeSpan G j` equals the full linear code `G.generatedBy`. -/
theorem subcodeSpan_eq_generatedBy_of_le {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {j : ℕ} (hj : k ≤ j) :
    subcodeSpan G j = G.generatedBy := by
  rw [subcodeSpan_def, Matrix.generatedBy_eq_span_rows]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, lt_of_lt_of_le i.2 hj, hi⟩⟩

/-- For `k ≤ j` (in particular `j = k`), `subcodeMinDist G j` equals the full minimum Hamming
distance `Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2))`. -/
theorem subcodeMinDist_eq_minDist {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {j : ℕ} (hj : k ≤ j) :
    subcodeMinDist G j = Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod 2)) := by
  rw [subcodeMinDist_def, subcodeSpan_eq_generatedBy_of_le G hj]

/-- Monotonicity chain $d_{\min,j_2} \le d_{\min,j_1}$ for $1 \le j_1 \le j_2 \le k$. -/
theorem subcodeMinDist_antitone {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : IsStaircaseMatrix w G) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ k) :
    subcodeMinDist G j₂ ≤ subcodeMinDist G j₁ := by
  rw [subcodeMinDist_def, subcodeMinDist_def]
  have hsub : (subcodeSpan G j₁ : Set (Fin n → ZMod 2)) ⊆
      (subcodeSpan G j₂ : Set (Fin n → ZMod 2)) := by
    intro x hx
    rw [SetLike.mem_coe, subcodeSpan_def] at hx ⊢
    refine Submodule.span_mono ?_ hx
    rintro r ⟨i, hi, rfl⟩
    exact ⟨i, lt_of_lt_of_le hi hj₁₂, rfl⟩
  have hnt : (subcodeSpan G j₁ : Set (Fin n → ZMod 2)).Nontrivial := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hi₀_mem : G i₀ ∈ subcodeSpan G j₁ := by
      rw [subcodeSpan_def]
      refine Submodule.subset_span ⟨i₀, ?_, rfl⟩
      dsimp only [i₀]
      omega
    have hi₀_ne : G i₀ ≠ 0 := (hG.linearIndependent_rows hw).ne_zero i₀
    exact ⟨0, (subcodeSpan G j₁).zero_mem, G i₀, hi₀_mem, hi₀_ne.symm⟩
  exact Set.hammingMinDist_le_of_subset hnt hsub

/-- Base value $d_{\min,1} = w_0$ for any staircase generator matrix with `1 ≤ k`. -/
theorem subcodeMinDist_one_eq {n k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : IsStaircaseMatrix w G) :
    subcodeMinDist G 1 = w ⟨0, hk⟩ := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hnorm0 : hammingNorm (G i₀) = w i₀ := by
    have hlayer : IsLayerCodeword w i₀ (G i₀) :=
      ⟨fun j hlo hhi ↦ hG.apply_staircase i₀ j hlo hhi, fun j hhi ↦ hG.apply_right i₀ j hhi⟩
    have h := hammingNorm_eq_add_of_isLayerCodeword hw hlayer
    have hs0 : staircaseStart w i₀ = 0 := staircaseStart_zero_of_lt hk w
    have hcard0 : (univ.filter fun i : Fin (staircaseStart w i₀) ↦
        G i₀ ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw i₀)⟩ ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi := i.2
      omega
    rw [hcard0, add_zero] at h
    exact h
  have hi₀_mem : G i₀ ∈ subcodeSpan G 1 := by
    rw [subcodeSpan_def]
    exact Submodule.subset_span ⟨i₀, by simp [i₀], rfl⟩
  have hi₀_ne : G i₀ ≠ 0 := (hG.linearIndependent_rows hw).ne_zero i₀
  have hne_bot : (subcodeSpan G 1).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hmem : G i₀ ∈ (subcodeSpan G 1).toAddSubgroup := hi₀_mem
    rw [hbot] at hmem
    exact hi₀_ne hmem
  rw [subcodeMinDist_def]
  apply le_antisymm
  · rw [← hnorm0]
    exact Set.hammingMinDist_le_hammingNorm (subcodeSpan G 1).zero_mem hi₀_mem hi₀_ne
  · change w i₀ ≤ Set.hammingMinDist ((subcodeSpan G 1).toAddSubgroup : Set (Fin n → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro x hx hx0
    have hspan_le : subcodeSpan G 1 ≤ Submodule.span (ZMod 2) {G i₀} := by
      rw [subcodeSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro r ⟨i, hi, rfl⟩
      have hi_eq : i = i₀ := by
        ext
        dsimp only [i₀]
        omega
      rw [hi_eq]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan_le hx)
    fin_cases a
    · have ha0 : (0 : ZMod 2) • G i₀ = x := ha
      rw [zero_smul] at ha0
      exact absurd ha0.symm hx0
    · have ha1 : (1 : ZMod 2) • G i₀ = x := ha
      rw [one_smul] at ha1
      rw [← ha1, hnorm0]

end SubcodeMinimumDistance

/-! ### Ensemble PMF of $d_{\min,2}$ and Example 3 (Eqs. (28)–(29)) -/

section SecondLayerMinDistPMF

private lemma w0_add_w1_le_length {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) :
    w ⟨0, by omega⟩ + w ⟨1, hk⟩ ≤ n := by
  have h1 := staircaseEnd_le_length hw ⟨1, hk⟩
  rw [staircaseEnd_eq_start_add, staircaseStart_one hk] at h1
  exact h1

/-- Exact formula for $d_{\min,2}(G)$ in terms of the prefix overlap weight of row `1` on
`[0, w 0)` whenever `2 ≤ k` and `w 1 ≤ w 0`. -/
theorem subcodeMinDist_two_eq {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hanti : w ⟨1, hk⟩ ≤ w ⟨0, by omega⟩)
    (G : StaircaseEnsemble n k w) :
    subcodeMinDist G.1 2 =
      w ⟨1, hk⟩ +
        min (w ⟨0, by omega⟩ - w ⟨1, hk⟩)
          (min
            (hammingNorm (fun j : Fin (w ⟨0, by omega⟩) ↦
              G.1 ⟨1, hk⟩ ⟨j.1, lt_of_lt_of_le j.2 (by
                have h := w0_add_w1_le_length hk hw
                omega)⟩))
            (w ⟨0, by omega⟩ -
              hammingNorm (fun j : Fin (w ⟨0, by omega⟩) ↦
                G.1 ⟨1, hk⟩ ⟨j.1, lt_of_lt_of_le j.2 (by
                  have h := w0_add_w1_le_length hk hw
                  omega)⟩))) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hlen : w i₀ + w i₁ ≤ n := w0_add_w1_le_length hk hw
  let m := hammingNorm (fun j : Fin (w i₀) ↦ G.1 i₁ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)
  have hnorm0 : hammingNorm (G.1 i₀) = w i₀ := by
    have hlayer : IsLayerCodeword w i₀ (G.1 i₀) :=
      ⟨fun j hlo hhi ↦ G.2.apply_staircase i₀ j hlo hhi, fun j hhi ↦ G.2.apply_right i₀ j hhi⟩
    have h := hammingNorm_eq_add_of_isLayerCodeword hw hlayer
    have hs0 : staircaseStart w i₀ = 0 := staircaseStart_zero_of_lt (by omega) w
    have hcard0 : (univ.filter fun i : Fin (staircaseStart w i₀) ↦
        G.1 i₀ ⟨i.1, lt_of_lt_of_le i.2 (staircaseStart_le_length hw i₀)⟩ ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi := i.2
      omega
    rw [hcard0, add_zero] at h
    exact h
  have hnorm1 : hammingNorm (G.1 i₁) = w i₁ + m := by
    rw [hammingNorm]
    let supp := univ.filter fun c : Fin n ↦ G.1 i₁ c ≠ 0
    let suppLo := supp.filter fun c : Fin n ↦ c.1 < w i₀
    let suppHi := supp.filter fun c : Fin n ↦ ¬ c.1 < w i₀
    have hsplit : supp.card = suppLo.card + suppHi.card :=
      (card_filter_add_card_filter_not (s := supp) (fun c : Fin n ↦ c.1 < w i₀)).symm
    have hLo : suppLo.card = m := by
      dsimp only [m]
      rw [hammingNorm]
      let eLo : {c : Fin n // c ∈ suppLo} ≃
          {j : Fin (w i₀) // G.1 i₁ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ ≠ 0} :=
        { toFun := fun c ↦
            let hc := mem_filter.mp c.2
            ⟨⟨c.1.1, hc.2⟩, (mem_filter.mp hc.1).2⟩
          invFun := fun j ↦
            ⟨⟨j.1.1, lt_of_lt_of_le j.1.2 (by omega)⟩,
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, j.2⟩, j.1.2⟩⟩
          left_inv := fun c ↦ by ext; rfl
          right_inv := fun j ↦ by ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr eLo, Fintype.card_subtype]
    have hHi : suppHi.card = w i₁ := by
      have hs1 : staircaseStart w i₁ = w i₀ := staircaseStart_one hk w
      have hend1 : staircaseEnd w i₁ = w i₀ + w i₁ := by
        rw [staircaseEnd_eq_start_add, hs1]
      let eHi : {c : Fin n // c ∈ suppHi} ≃ Fin (w i₁) :=
        { toFun := fun c ↦
            let hc := mem_filter.mp c.2
            have hc0 : G.1 i₁ c.1 ≠ 0 := (mem_filter.mp hc.1).2
            have hlo : w i₀ ≤ c.1.1 := not_lt.mp hc.2
            have hlt : c.1.1 < w i₀ + w i₁ := by
              by_contra hge
              exact hc0 (G.2.apply_right i₁ c.1 (by omega))
            ⟨c.1.1 - w i₀, by omega⟩
          invFun := fun r ↦
            ⟨⟨w i₀ + r.1, by omega⟩, by
              have h1 : G.1 i₁ ⟨w i₀ + r.1, by omega⟩ = 1 :=
                G.2.apply_staircase i₁ ⟨w i₀ + r.1, by omega⟩
                  (by dsimp only; omega) (by dsimp only; omega)
              simp only [suppHi, supp, mem_filter, mem_univ, true_and, h1, ne_eq, one_ne_zero,
                not_false_eq_true]
              omega⟩
          left_inv := fun c ↦ by
            have hlo : w i₀ ≤ c.1.1 := not_lt.mp (mem_filter.mp c.2).2
            ext
            dsimp
            omega
          right_inv := fun r ↦ by ext; dsimp; omega }
      rw [← Fintype.card_coe, Fintype.card_congr eHi, Fintype.card_fin]
    rw [hsplit, hLo, hHi, add_comm]
  have hnorm01 : hammingNorm (G.1 i₀ + G.1 i₁) = w i₁ + (w i₀ - m) := by
    rw [hammingNorm]
    let supp := univ.filter fun c : Fin n ↦ (G.1 i₀ + G.1 i₁) c ≠ 0
    let suppLo := supp.filter fun c : Fin n ↦ c.1 < w i₀
    let suppHi := supp.filter fun c : Fin n ↦ ¬ c.1 < w i₀
    have hsplit : supp.card = suppLo.card + suppHi.card :=
      (card_filter_add_card_filter_not (s := supp) (fun c : Fin n ↦ c.1 < w i₀)).symm
    have hLo : suppLo.card = w i₀ - m := by
      have hs0 : staircaseStart w i₀ = 0 := staircaseStart_zero_of_lt (by omega) w
      have hend0 : staircaseEnd w i₀ = w i₀ := by rw [staircaseEnd_eq_start_add, hs0, zero_add]
      have hcard_cpl := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin (w i₀))))
        (fun j : Fin (w i₀) ↦ G.1 i₁ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ ≠ 0)
      rw [card_univ, Fintype.card_fin] at hcard_cpl
      have hm_eq : (univ.filter fun j : Fin (w i₀) ↦
          G.1 i₁ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ ≠ 0).card = m := by
        dsimp only [m]
        rw [hammingNorm]
      let eLo : {c : Fin n // c ∈ suppLo} ≃
          {j : Fin (w i₀) // ¬ G.1 i₁ ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩ ≠ 0} :=
        { toFun := fun c ↦ by
            have hc := mem_filter.mp c.2
            have hc0 : (G.1 i₀ + G.1 i₁) c.1 ≠ 0 := (mem_filter.mp hc.1).2
            have h0 : G.1 i₀ c.1 = 1 :=
              G.2.apply_staircase i₀ c.1 (by omega) (by omega)
            refine ⟨⟨c.1.1, hc.2⟩, fun hne ↦ ?_⟩
            have h1 : G.1 i₁ c.1 = 1 := by
              have hcases : G.1 i₁ c.1 = 0 ∨ G.1 i₁ c.1 = 1 := by
                generalize G.1 i₁ c.1 = x
                fin_cases x <;> [left; right] <;> rfl
              exact hcases.resolve_left hne
            apply hc0
            simp only [Pi.add_apply, h0, h1]
            decide
          invFun := fun j ↦ by
            have hjlt := j.1.2
            have hval : (⟨j.1.1, lt_of_lt_of_le hjlt (by omega)⟩ : Fin n).1 = j.1.1 := rfl
            have h0 : G.1 i₀ ⟨j.1.1, lt_of_lt_of_le hjlt (by omega)⟩ = 1 :=
              G.2.apply_staircase i₀ _ (by omega) (by omega)
            have h1 : G.1 i₁ ⟨j.1.1, lt_of_lt_of_le hjlt (by omega)⟩ = 0 :=
              Decidable.not_not.mp j.2
            exact ⟨⟨j.1.1, lt_of_lt_of_le hjlt (by omega)⟩, by
              simp [suppLo, supp, Pi.add_apply, h0, h1, hjlt]⟩
          left_inv := fun c ↦ by ext; rfl
          right_inv := fun j ↦ by ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr eLo, Fintype.card_subtype]
      omega
    have hHi : suppHi.card = w i₁ := by
      have hs0 : staircaseStart w i₀ = 0 := staircaseStart_zero_of_lt (by omega) w
      have hend0 : staircaseEnd w i₀ = w i₀ := by rw [staircaseEnd_eq_start_add, hs0, zero_add]
      have hs1 : staircaseStart w i₁ = w i₀ := staircaseStart_one hk w
      have hend1 : staircaseEnd w i₁ = w i₀ + w i₁ := by
        rw [staircaseEnd_eq_start_add, hs1]
      let eHi : {c : Fin n // c ∈ suppHi} ≃ Fin (w i₁) :=
        { toFun := fun c ↦
            let hc := mem_filter.mp c.2
            have hc0 : (G.1 i₀ + G.1 i₁) c.1 ≠ 0 := (mem_filter.mp hc.1).2
            have hlo : w i₀ ≤ c.1.1 := not_lt.mp hc.2
            have h0 : G.1 i₀ c.1 = 0 := G.2.apply_right i₀ c.1 (by omega)
            have hlt : c.1.1 < w i₀ + w i₁ := by
              by_contra hge
              have h1 : G.1 i₁ c.1 = 0 := G.2.apply_right i₁ c.1 (by omega)
              apply hc0
              simp [Pi.add_apply, h0, h1]
            ⟨c.1.1 - w i₀, by omega⟩
          invFun := fun r ↦
            ⟨⟨w i₀ + r.1, by omega⟩, by
              have h0 : G.1 i₀ ⟨w i₀ + r.1, by omega⟩ = 0 :=
                G.2.apply_right i₀ ⟨w i₀ + r.1, by omega⟩ (by dsimp only; omega)
              have h1 : G.1 i₁ ⟨w i₀ + r.1, by omega⟩ = 1 :=
                G.2.apply_staircase i₁ ⟨w i₀ + r.1, by omega⟩
                  (by dsimp only; omega) (by dsimp only; omega)
              simp only [suppHi, supp, mem_filter, mem_univ, true_and, Pi.add_apply, h0, h1,
                zero_add, ne_eq, one_ne_zero, not_false_eq_true]
              omega⟩
          left_inv := fun c ↦ by
            have hlo : w i₀ ≤ c.1.1 := not_lt.mp (mem_filter.mp c.2).2
            ext
            dsimp
            omega
          right_inv := fun r ↦ by ext; dsimp; omega }
      rw [← Fintype.card_coe, Fintype.card_congr eHi, Fintype.card_fin]
    rw [hsplit, hLo, hHi, add_comm]
  have hi₀_mem : G.1 i₀ ∈ subcodeSpan G.1 2 := by
    rw [subcodeSpan_def]
    exact Submodule.subset_span ⟨i₀, by simp [i₀], rfl⟩
  have hi₁_mem : G.1 i₁ ∈ subcodeSpan G.1 2 := by
    rw [subcodeSpan_def]
    exact Submodule.subset_span ⟨i₁, by simp [i₁], rfl⟩
  have hi₀₁_mem : G.1 i₀ + G.1 i₁ ∈ subcodeSpan G.1 2 :=
    (subcodeSpan G.1 2).add_mem hi₀_mem hi₁_mem
  have hi₀_ne : G.1 i₀ ≠ 0 := (G.2.linearIndependent_rows hw).ne_zero i₀
  have hi₁_ne : G.1 i₁ ≠ 0 := (G.2.linearIndependent_rows hw).ne_zero i₁
  have hi₀₁_ne : G.1 i₀ + G.1 i₁ ≠ 0 := by
    intro hsum
    let u : Fin k → ZMod 2 := Pi.single i₀ 1 + Pi.single i₁ 1
    have hlin := Fintype.linearIndependent_iff.mp (G.2.linearIndependent_rows hw) u
    have hvec : ∑ i : Fin k, u i • G.1.row i = 0 := by
      change ∑ i : Fin k, u i • G.1 i = 0
      rw [← Matrix.vecMul_eq_sum]
      dsimp only [u]
      rw [Matrix.add_vecMul, Matrix.single_vecMul, Matrix.single_vecMul, one_smul, one_smul]
      exact hsum
    have hcoeff := hlin hvec i₀
    have hne01 : i₀ ≠ i₁ := by
      simp [Fin.ext_iff, i₀, i₁]
    simp [u, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne01] at hcoeff
  have hne_bot : (subcodeSpan G.1 2).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hmem : G.1 i₀ ∈ (subcodeSpan G.1 2).toAddSubgroup := hi₀_mem
    rw [hbot] at hmem
    exact hi₀_ne hmem
  have hd_eq : subcodeMinDist G.1 2 =
      min (hammingNorm (G.1 i₀))
        (min (hammingNorm (G.1 i₁)) (hammingNorm (G.1 i₀ + G.1 i₁))) := by
    rw [subcodeMinDist_def]
    apply le_antisymm
    · refine le_min ?_ (le_min ?_ ?_)
      · exact Set.hammingMinDist_le_hammingNorm (subcodeSpan G.1 2).zero_mem hi₀_mem hi₀_ne
      · exact Set.hammingMinDist_le_hammingNorm (subcodeSpan G.1 2).zero_mem hi₁_mem hi₁_ne
      · exact Set.hammingMinDist_le_hammingNorm (subcodeSpan G.1 2).zero_mem hi₀₁_mem hi₀₁_ne
    · change _ ≤ Set.hammingMinDist ((subcodeSpan G.1 2).toAddSubgroup : Set (Fin n → ZMod 2))
      rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
      intro x hx hx0
      have hspan_le : subcodeSpan G.1 2 ≤ Submodule.span (ZMod 2) {G.1 i₀, G.1 i₁} := by
        rw [subcodeSpan_def]
        refine Submodule.span_le.mpr ?_
        rintro r ⟨i, hi, rfl⟩
        have hor : i = i₀ ∨ i = i₁ := by
          simp only [Fin.ext_iff, i₀, i₁]
          omega
        rcases hor with rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hspan_le hx)
      fin_cases a <;> fin_cases b
      · have hab0 : (0 : ZMod 2) • G.1 i₀ + (0 : ZMod 2) • G.1 i₁ = x := hab
        rw [zero_smul, zero_smul, add_zero] at hab0
        exact absurd hab0.symm hx0
      · have hab1 : (0 : ZMod 2) • G.1 i₀ + (1 : ZMod 2) • G.1 i₁ = x := hab
        rw [zero_smul, one_smul, zero_add] at hab1
        rw [← hab1]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      · have hab2 : (1 : ZMod 2) • G.1 i₀ + (0 : ZMod 2) • G.1 i₁ = x := hab
        rw [one_smul, zero_smul, add_zero] at hab2
        rw [← hab2]
        exact min_le_left _ _
      · have hab3 : (1 : ZMod 2) • G.1 i₀ + (1 : ZMod 2) • G.1 i₁ = x := hab
        rw [one_smul, one_smul] at hab3
        rw [← hab3]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
  rw [hd_eq, hnorm0, hnorm1, hnorm01]
  dsimp only [m, i₀, i₁] at hanti ⊢
  omega

/-- Support interval for $d_{\min,2}$: for every `G : StaircaseEnsemble n k w` with `2 ≤ k` and
`w 1 ≤ w 0`, $w_1 \le d_{\min,2}(G) \le w_1 + \min(\lfloor w_0/2 \rfloor, w_0 - w_1)$. -/
theorem subcodeMinDist_two_mem_Icc {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hanti : w ⟨1, hk⟩ ≤ w ⟨0, by omega⟩)
    (G : StaircaseEnsemble n k w) :
    w ⟨1, hk⟩ ≤ subcodeMinDist G.1 2 ∧
      subcodeMinDist G.1 2 ≤
        w ⟨1, hk⟩ + min (w ⟨0, by omega⟩ / 2) (w ⟨0, by omega⟩ - w ⟨1, hk⟩) := by
  rw [subcodeMinDist_two_eq hk hw hanti G]
  let m := hammingNorm (fun j : Fin (w ⟨0, by omega⟩) ↦
    G.1 ⟨1, hk⟩ ⟨j.1, lt_of_lt_of_le j.2 (by
      have h := w0_add_w1_le_length hk hw
      omega)⟩)
  have hm_le : m ≤ w ⟨0, by omega⟩ := by
    simpa [m] using (hammingNorm_le_card_fintype (x := fun j : Fin (w ⟨0, by omega⟩) ↦
      G.1 ⟨1, hk⟩ ⟨j.1, lt_of_lt_of_le j.2 (by
        have h := w0_add_w1_le_length hk hw
        omega)⟩))
  change w ⟨1, hk⟩ ≤ w ⟨1, hk⟩ + min (w ⟨0, by omega⟩ - w ⟨1, hk⟩) (min m (w ⟨0, by omega⟩ - m)) ∧
    w ⟨1, hk⟩ + min (w ⟨0, by omega⟩ - w ⟨1, hk⟩) (min m (w ⟨0, by omega⟩ - m)) ≤
      w ⟨1, hk⟩ + min (w ⟨0, by omega⟩ / 2) (w ⟨0, by omega⟩ - w ⟨1, hk⟩)
  omega

private def rowOnePrefix {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (G : StaircaseEnsemble n k w) :
    Fin (w ⟨0, by omega⟩) → ZMod 2 := fun j ↦
  G.1 ⟨1, hk⟩ ⟨j.1, lt_of_lt_of_le j.2 (by
    have h := w0_add_w1_le_length hk hw
    omega)⟩

private lemma card_fiber_rowOnePrefix {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (v : Fin (w ⟨0, by omega⟩) → ZMod 2) :
    (univ.filter fun G : StaircaseEnsemble n k w ↦ rowOnePrefix hk hw G = v).card =
      2 ^ (Fintype.card (BelowStaircaseCoord n k w) - w ⟨0, by omega⟩) := by
  let i₁ : Fin k := ⟨1, hk⟩
  have hs1 : staircaseStart w i₁ = w ⟨0, by omega⟩ := staircaseStart_one hk w
  let Row1 := {p : BelowStaircaseCoord n k w // p.1.1 = i₁}
  let Rest := {p : BelowStaircaseCoord n k w // p.1.1 ≠ i₁}
  have hcard_row1 : Fintype.card Row1 = w ⟨0, by omega⟩ := by
    let eR : Row1 ≃ Fin (w ⟨0, by omega⟩) :=
      { toFun := fun p ↦ ⟨p.1.1.2.1, by
          have hp := p.2
          have hlt := p.1.2
          rw [hp, hs1] at hlt
          exact hlt⟩
        invFun := fun j ↦
          ⟨⟨(i₁, ⟨j.1, lt_of_lt_of_le j.2 (by
            have h := w0_add_w1_le_length hk hw
            omega)⟩), by rw [hs1]; exact j.2⟩, rfl⟩
        left_inv := fun p ↦ by
          obtain ⟨⟨⟨r, c⟩, hc⟩, hr⟩ := p
          dsimp only at hr
          subst hr
          rfl
        right_inv := fun j ↦ by ext; rfl }
    rw [Fintype.card_congr eR, Fintype.card_fin]
  have hcard_sum : Fintype.card Rest + w ⟨0, by omega⟩ =
      Fintype.card (BelowStaircaseCoord n k w) := by
    have hcpl := Fintype.card_subtype_compl (fun p : BelowStaircaseCoord n k w ↦ p.1.1 = i₁)
    change Fintype.card Rest =
      Fintype.card (BelowStaircaseCoord n k w) - Fintype.card Row1 at hcpl
    have hle : Fintype.card Row1 ≤ Fintype.card (BelowStaircaseCoord n k w) :=
      Fintype.card_subtype_le _
    omega
  let eFib : {G : StaircaseEnsemble n k w // rowOnePrefix hk hw G = v} ≃ (Rest → ZMod 2) :=
    { toFun := fun G q ↦ (staircaseEnsembleEquiv w G.1) q.1
      invFun := fun g ↦
        let f : BelowStaircaseCoord n k w → ZMod 2 := fun p ↦
          if hp : p.1.1 = i₁ then
            v ⟨p.1.2.1, by
              have hlt := p.2
              rw [hp, hs1] at hlt
              exact hlt⟩
          else g ⟨p, hp⟩
        ⟨(staircaseEnsembleEquiv w).symm f, by
          ext j
          have hj_lt : j.1 < staircaseStart w i₁ := by rw [hs1]; exact j.2
          let p : BelowStaircaseCoord n k w :=
            ⟨(i₁, ⟨j.1, lt_of_lt_of_le j.2 (by
              have h := w0_add_w1_le_length hk hw
              omega)⟩), hj_lt⟩
          have happ := congr_fun ((staircaseEnsembleEquiv w).apply_symm_apply f) p
          change (staircaseEnsembleEquiv w ((staircaseEnsembleEquiv w).symm f)) p = v j
          rw [happ]
          simp only [f, p, ↓reduceDIte]⟩
      left_inv := fun G ↦ by
        ext1
        apply (staircaseEnsembleEquiv w).injective
        rw [(staircaseEnsembleEquiv w).apply_symm_apply]
        ext p
        by_cases hp : p.1.1 = i₁
        · simp only [hp, ↓reduceDIte]
          have hlt : p.1.2.1 < w ⟨0, by omega⟩ := by
            have h := p.2
            rw [hp, hs1] at h
            exact h
          have hv := congr_fun G.2 ⟨p.1.2.1, hlt⟩
          change v ⟨p.1.2.1, _⟩ = G.1.1 p.1.1 p.1.2
          rw [← hv]
          dsimp only [rowOnePrefix]
          obtain ⟨⟨r, c⟩, hc⟩ := p
          dsimp only at hp
          have hr : r = ⟨1, hk⟩ := hp
          subst hr
          rfl
        · simp only [hp, ↓reduceDIte]
      right_inv := fun g ↦ by
        ext q
        dsimp only
        rw [(staircaseEnsembleEquiv w).apply_symm_apply]
        have hne : q.1.1.1 ≠ i₁ := q.2
        simp only [hne, ↓reduceDIte]
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_fun, ZMod.card,
    Nat.eq_sub_of_add_eq hcard_sum]

private lemma card_fin_fun_hammingNorm_eq (m r : ℕ) :
    (univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v = r).card = m.choose r := by
  let e : {v : Fin m → ZMod 2 // hammingNorm v = r} ≃ {s : Finset (Fin m) // s.card = r} :=
    { toFun := fun v ↦ ⟨univ.filter (fun j ↦ v.1 j ≠ 0), by simpa [hammingNorm] using v.2⟩
      invFun := fun s ↦ ⟨fun j ↦ if j ∈ s.1 then 1 else 0, by
        have hfilt : (univ.filter fun j : Fin m ↦
            (if j ∈ s.1 then (1 : ZMod 2) else 0) ≠ 0) = s.1 := by
          ext j
          simp
        rw [hammingNorm, hfilt, s.2]⟩
      left_inv := fun v ↦ by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with hne
        · have hcases : v.1 j = 0 ∨ v.1 j = 1 := by
            generalize v.1 j = x
            fin_cases x <;> [left; right] <;> rfl
          exact (hcases.resolve_left hne).symm
        · push Not at hne
          exact hne.symm
      right_inv := fun s ↦ by
        ext j
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype, card_finset_card_eq m r]

/-- **Ensemble PMF of $d_{\min,2}$ for interior values (Eq. (28))**: for $2 \le k$, $w_1 \le w_0$,
and $0 \le i < \min(\lfloor w_0/2 \rfloor, w_0 - w_1)$,
$\Pr\{d_{\min,2} = w_1 + i\} = \binom{w_0}{i} 2^{-w_0 + 1}$. -/
theorem prob_subcodeMinDist_two_eq_of_lt {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hanti : w ⟨1, hk⟩ ≤ w ⟨0, by omega⟩) {i : ℕ}
    (hi : i < min (w ⟨0, by omega⟩ / 2) (w ⟨0, by omega⟩ - w ⟨1, hk⟩)) :
    ((univ.filter fun G : StaircaseEnsemble n k w ↦
      subcodeMinDist G.1 2 = w ⟨1, hk⟩ + i).card : ℝ) /
        (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
      ((w ⟨0, by omega⟩).choose i : ℝ) * (2 : ℝ) ^ (-(w ⟨0, by omega⟩ : ℤ) + 1) := by
  let w₀ := w ⟨0, by omega⟩
  let w₁ := w ⟨1, hk⟩
  let B := Fintype.card (BelowStaircaseCoord n k w)
  have hw₀_pos : 1 ≤ w₀ := hw.1 ⟨0, by omega⟩
  have hw₀_le_B : w₀ ≤ B := by
    have h := staircaseStart_le_card_belowStaircaseCoord hw ⟨1, hk⟩
    rwa [staircaseStart_one hk] at h
  let P : (Fin w₀ → ZMod 2) → Prop := fun v ↦
    min (w₀ - w₁) (min (hammingNorm v) (w₀ - hammingNorm v)) = i
  have hcond : ∀ G : StaircaseEnsemble n k w,
      (subcodeMinDist G.1 2 = w₁ + i) ↔ P (rowOnePrefix hk hw G) := by
    intro G
    rw [subcodeMinDist_two_eq hk hw hanti G]
    have hm_eq : hammingNorm (fun j : Fin (w ⟨0, by omega⟩) ↦
        G.1 ⟨1, hk⟩ ⟨j.1, lt_of_lt_of_le j.2 (by
          have h := w0_add_w1_le_length hk hw
          omega)⟩) = hammingNorm (rowOnePrefix hk hw G) := rfl
    rw [hm_eq]
    change _ ↔ min (w₀ - w₁)
      (min (hammingNorm (rowOnePrefix hk hw G)) (w₀ - hammingNorm (rowOnePrefix hk hw G))) = i
    dsimp only [w₀, w₁]
    omega
  have hcard_G : (univ.filter fun G : StaircaseEnsemble n k w ↦
      subcodeMinDist G.1 2 = w₁ + i).card =
      (univ.filter P).card * 2 ^ (B - w₀) := by
    have hfilt_eq : (univ.filter fun G : StaircaseEnsemble n k w ↦
        subcodeMinDist G.1 2 = w₁ + i) =
        (univ.filter P).biUnion
          (fun v ↦ univ.filter fun G : StaircaseEnsemble n k w ↦ rowOnePrefix hk hw G = v) := by
      ext G
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, hcond]
      exact ⟨fun hP ↦ ⟨rowOnePrefix hk hw G, hP, rfl⟩, fun ⟨v, hP, hv⟩ ↦ hv ▸ hP⟩
    have hdisj :
        ((univ.filter P : Finset (Fin w₀ → ZMod 2)) : Set (Fin w₀ → ZMod 2)).PairwiseDisjoint
          (fun v ↦ univ.filter fun G : StaircaseEnsemble n k w ↦ rowOnePrefix hk hw G = v) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro G hG₁ hG₂
      exact hne ((mem_filter.mp hG₁).2.symm.trans (mem_filter.mp hG₂).2)
    rw [hfilt_eq, Finset.card_biUnion hdisj]
    simp_rw [card_fiber_rowOnePrefix hk hw]
    rw [sum_const, smul_eq_mul]
  have hcard_P : (univ.filter P).card = 2 * w₀.choose i := by
    have hsplit_P : univ.filter P =
        (univ.filter fun v : Fin w₀ → ZMod 2 ↦ hammingNorm v = i) ∪
          (univ.filter fun v : Fin w₀ → ZMod 2 ↦ hammingNorm v = w₀ - i) := by
      ext v
      simp only [P, mem_filter, mem_univ, true_and, mem_union]
      have hm_le : hammingNorm v ≤ w₀ := by
        simpa using (hammingNorm_le_card_fintype (x := v))
      dsimp only [w₀, w₁] at hi ⊢
      omega
    have hdisj_P : Disjoint
        (univ.filter fun v : Fin w₀ → ZMod 2 ↦ hammingNorm v = i)
        (univ.filter fun v : Fin w₀ → ZMod 2 ↦ hammingNorm v = w₀ - i) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (mem_filter.mp hv₁).2
      have h2 := (mem_filter.mp hv₂).2
      omega
    rw [hsplit_P, Finset.card_union_of_disjoint hdisj_P, card_fin_fun_hammingNorm_eq,
      card_fin_fun_hammingNorm_eq, Nat.choose_symm (by omega), two_mul]
  change ((univ.filter fun G : StaircaseEnsemble n k w ↦
    subcodeMinDist G.1 2 = w₁ + i).card : ℝ) /
      (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
    (w₀.choose i : ℝ) * (2 : ℝ) ^ (-(w₀ : ℤ) + 1)
  rw [hcard_G, hcard_P, card_staircaseEnsemble w]
  push_cast
  have hB : (2 : ℝ) ^ B = (2 : ℝ) ^ (B - w₀) * (2 : ℝ) ^ w₀ := by
    rw [← pow_add, Nat.sub_add_cancel hw₀_le_B]
  have hzpow : (2 : ℝ) ^ (-(w₀ : ℤ) + 1) = 2 / (2 : ℝ) ^ w₀ := by
    rw [zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv, mul_comm]
  rw [hB, hzpow]
  have hne : (2 : ℝ) ^ (B - w₀) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hne]

/-- **Ensemble PMF of $d_{\min,2}$ at the upper boundary (Eq. (29))**: for $2 \le k$,
$w_1 \le w_0$, and $i = \min(\lfloor w_0/2 \rfloor, w_0 - w_1)$,
$\Pr\{d_{\min,2} = w_1 + i\} = 1 - \sum_{j < i} \binom{w_0}{j} 2^{-w_0 + 1}$. -/
theorem prob_subcodeMinDist_two_eq_of_eq {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hanti : w ⟨1, hk⟩ ≤ w ⟨0, by omega⟩) {i : ℕ}
    (hi : i = min (w ⟨0, by omega⟩ / 2) (w ⟨0, by omega⟩ - w ⟨1, hk⟩)) :
    ((univ.filter fun G : StaircaseEnsemble n k w ↦
      subcodeMinDist G.1 2 = w ⟨1, hk⟩ + i).card : ℝ) /
        (Fintype.card (StaircaseEnsemble n k w) : ℝ) =
      1 - ∑ j ∈ Finset.range i,
        ((w ⟨0, by omega⟩).choose j : ℝ) * (2 : ℝ) ^ (-(w ⟨0, by omega⟩ : ℤ) + 1) := by
  let w₀ := w ⟨0, by omega⟩
  let w₁ := w ⟨1, hk⟩
  let N : ℝ := Fintype.card (StaircaseEnsemble n k w)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpart : (univ : Finset (StaircaseEnsemble n k w)) =
      (Finset.range (i + 1)).biUnion
        (fun j ↦
          univ.filter fun G : StaircaseEnsemble n k w ↦ subcodeMinDist G.1 2 = w₁ + j) := by
    ext G
    simp only [mem_univ, true_iff, mem_biUnion, Finset.mem_range, mem_filter, true_and]
    obtain ⟨hlo, hhi⟩ := subcodeMinDist_two_mem_Icc hk hw hanti G
    refine ⟨subcodeMinDist G.1 2 - w₁, ?_, ?_⟩
    · dsimp only [w₀, w₁] at hi hlo hhi ⊢
      omega
    · dsimp only [w₀, w₁] at hlo ⊢
      omega
  have hdisj : ((Finset.range (i + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦
        univ.filter fun G : StaircaseEnsemble n k w ↦ subcodeMinDist G.1 2 = w₁ + j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro G hG₁ hG₂
    have e1 := (mem_filter.mp hG₁).2
    have e2 := (mem_filter.mp hG₂).2
    omega
  have hsum_card : (∑ j ∈ Finset.range (i + 1),
      ((univ.filter fun G : StaircaseEnsemble n k w ↦
        subcodeMinDist G.1 2 = w₁ + j).card : ℝ)) / N = 1 := by
    have hcard_eq : Fintype.card (StaircaseEnsemble n k w) =
        ∑ j ∈ Finset.range (i + 1),
          (univ.filter fun G : StaircaseEnsemble n k w ↦ subcodeMinDist G.1 2 = w₁ + j).card := by
      have h := congr_arg Finset.card hpart
      rw [Finset.card_univ, Finset.card_biUnion hdisj] at h
      exact h
    have hcast : ∑ j ∈ Finset.range (i + 1),
        ((univ.filter fun G : StaircaseEnsemble n k w ↦
          subcodeMinDist G.1 2 = w₁ + j).card : ℝ) = N := by
      dsimp only [N]
      exact_mod_cast hcard_eq.symm
    rw [hcast, div_self hN_pos.ne']
  rw [Finset.sum_range_succ, add_div, div_eq_mul_inv, Finset.sum_mul] at hsum_card
  have hlt_terms : ∑ j ∈ Finset.range i,
      ((univ.filter fun G : StaircaseEnsemble n k w ↦
        subcodeMinDist G.1 2 = w₁ + j).card : ℝ) * N⁻¹ =
      ∑ j ∈ Finset.range i,
        ((w₀).choose j : ℝ) * (2 : ℝ) ^ (-(w₀ : ℤ) + 1) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← div_eq_mul_inv]
    exact prob_subcodeMinDist_two_eq_of_lt hk hw hanti (by omega)
  rw [hlt_terms] at hsum_card
  change ((univ.filter fun G : StaircaseEnsemble n k w ↦
    subcodeMinDist G.1 2 = w₁ + i).card : ℝ) / N =
    1 - ∑ j ∈ Finset.range i, ((w₀).choose j : ℝ) * (2 : ℝ) ^ (-(w₀ : ℤ) + 1)
  linarith

/-- Concrete Example 3 tail bound: for $w_0 = 16$ and $w_1 = 8$,
$\Pr\{d_{\min,2} \ge 13\} = 1 - \sum_{j=0}^{4} \binom{16}{j} 2^{-15} = 30251/32768 > 9/10$. -/
theorem rmExample_dmin2_tail_gt :
    (9 / 10 : ℝ) <
      1 - ∑ j ∈ Finset.range 5, ((16 : ℕ).choose j : ℝ) * (2 : ℝ) ^ (-(16 : ℤ) + 1) := by
  have hc2 : (16 : ℕ).choose 2 = 120 := by decide
  have hc3 : (16 : ℕ).choose 3 = 560 := by decide
  have hc4 : (16 : ℕ).choose 4 = 1820 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, hc2, hc3, hc4]
  norm_num

/-- Ensemble version of Example 3: for any staircase profile `w` with `2 ≤ k`, `w 0 = 16`, and
`w 1 = 8`, strictly more than $90\%$ of random SGMCs in `StaircaseEnsemble n k w` satisfy
$d_{\min,2}(G) \ge 13$. -/
theorem prob_subcodeMinDist_two_ge_thirteen_of_rmExample {n k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hw0 : w ⟨0, by omega⟩ = 16) (hw1 : w ⟨1, hk⟩ = 8) :
    (9 / 10 : ℝ) <
      ((univ.filter fun G : StaircaseEnsemble n k w ↦ 13 ≤ subcodeMinDist G.1 2).card : ℝ) /
        (Fintype.card (StaircaseEnsemble n k w) : ℝ) := by
  have hanti : w ⟨1, hk⟩ ≤ w ⟨0, by omega⟩ := by omega
  let N : ℝ := Fintype.card (StaircaseEnsemble n k w)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcompl : (univ.filter fun G : StaircaseEnsemble n k w ↦ 13 ≤ subcodeMinDist G.1 2).card +
      (univ.filter fun G : StaircaseEnsemble n k w ↦ ¬ 13 ≤ subcodeMinDist G.1 2).card =
      Fintype.card (StaircaseEnsemble n k w) :=
    card_filter_add_card_filter_not (s := (univ : Finset (StaircaseEnsemble n k w)))
      (fun G : StaircaseEnsemble n k w ↦ 13 ≤ subcodeMinDist G.1 2)
  have hlt_part : (univ.filter fun G : StaircaseEnsemble n k w ↦ ¬ 13 ≤ subcodeMinDist G.1 2) =
      (Finset.range 5).biUnion
        (fun j ↦ univ.filter fun G : StaircaseEnsemble n k w ↦ subcodeMinDist G.1 2 = 8 + j) := by
    ext G
    simp only [mem_filter, mem_univ, true_and, not_le, mem_biUnion, Finset.mem_range]
    have hlo : 8 ≤ subcodeMinDist G.1 2 := by
      rw [← hw1]
      exact (subcodeMinDist_two_mem_Icc hk hw hanti G).1
    constructor
    · intro hlt
      exact ⟨subcodeMinDist G.1 2 - 8, by omega, by omega⟩
    · rintro ⟨j, hj, heq⟩
      omega
  have hdisj : ((Finset.range 5 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ univ.filter fun G : StaircaseEnsemble n k w ↦ subcodeMinDist G.1 2 = 8 + j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro G hG₁ hG₂
    have e1 := (mem_filter.mp hG₁).2
    have e2 := (mem_filter.mp hG₂).2
    omega
  have hlt_prob : ((univ.filter fun G : StaircaseEnsemble n k w ↦
      ¬ 13 ≤ subcodeMinDist G.1 2).card : ℝ) / N =
      ∑ j ∈ Finset.range 5, ((16 : ℕ).choose j : ℝ) * (2 : ℝ) ^ (-(16 : ℤ) + 1) := by
    rw [hlt_part, Finset.card_biUnion hdisj, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← div_eq_mul_inv]
    have hpmf := prob_subcodeMinDist_two_eq_of_lt hk hw hanti
      (i := j) (by rw [hw0, hw1]; omega)
    rw [hw0, hw1] at hpmf
    exact hpmf
  have hcompl_real : ((univ.filter fun G : StaircaseEnsemble n k w ↦
      13 ≤ subcodeMinDist G.1 2).card : ℝ) / N +
      ((univ.filter fun G : StaircaseEnsemble n k w ↦
        ¬ 13 ≤ subcodeMinDist G.1 2).card : ℝ) / N = 1 := by
    have hcast : ((univ.filter fun G : StaircaseEnsemble n k w ↦
        13 ≤ subcodeMinDist G.1 2).card : ℝ) +
        ((univ.filter fun G : StaircaseEnsemble n k w ↦
          ¬ 13 ≤ subcodeMinDist G.1 2).card : ℝ) = N := by
      dsimp only [N]
      exact_mod_cast hcompl
    rw [← add_div, hcast, div_self hN_pos.ne']
  have htail := rmExample_dmin2_tail_gt
  change ((univ.filter fun G : StaircaseEnsemble n k w ↦
    13 ≤ subcodeMinDist G.1 2).card : ℝ) / N > 9 / 10
  linarith

end SecondLayerMinDistPMF

end Papers.arxiv_2402_16245

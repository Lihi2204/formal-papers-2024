module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "Constructions of Turán
   systems that are tight up to a multiplicative constant", arXiv:2406.07443,
   https://arxiv.org/abs/2406.07443, DOI: https://doi.org/10.1016/j.aim.2025.110148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem
public import Papers.arxiv_2406_07443.RightExtension

import PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph
import Mathlib.Tactic.Positivity
import Papers.arxiv_2406_07443.AsymptoticRoot
import Papers.arxiv_2406_07443.RandomSubset

/-!
# Pikhurko's Main Covering Lemma and Explicit `s = r + 1` Turán Upper Bound

First-moment probabilistic right-extension recursion, inductive construction of Turán
`(n, r + 1, r)`-systems with edge density `≤ μ / (r + 1)`, explicit constant `6.239 / (r + 1)`
valid for all `n, r ≥ 0`, refutation of de Caen's conjecture `r · t(r + 1, r) → ∞`, the base
remark `T(n, 3, 2) ≤ (1 / 2) * n.choose 2`, and an active inductive witness.

## Main declarations

1. **Probabilistic first-moment right-extension union step**:
   - `Papers.arxiv_2406_07443.exists_isTuranSystem_rightExtend_union_le`
2. **Inductive Turán `(n, r + 1, r)`-system upper bound**:
   - `Papers.arxiv_2406_07443.exists_isTuranSystem_succ_card_edges_le`
   - `Papers.arxiv_2406_07443.exists_isTuranSystem_succ_card_edges_le_of_natFloor`
   - `Papers.arxiv_2406_07443.turanSystemNumber_succ_le_of_feasible`
   - `Papers.arxiv_2406_07443.turanSystemDensity_succ_le_of_feasible`
3. **Explicit `6.239 / (r + 1)` bound and de Caen conjecture refutation**:
   - `Papers.arxiv_2406_07443.exists_isTuranSystem_succ_mainPartOne`
   - `Papers.arxiv_2406_07443.turanSystemNumber_succ_le_mainPartOne`
   - `Papers.arxiv_2406_07443.turanSystemDensity_succ_le_mainPartOne`
   - `Papers.arxiv_2406_07443.mul_turanSystemDensity_succ_le_mainPartOne`
   - `Papers.arxiv_2406_07443.not_tendsto_mul_turanSystemDensity_succ_atTop`
4. **Graph base bound and active non-vacuity witness**:
   - `Papers.arxiv_2406_07443.turanSystemNumber_three_two_le`
   - `Papers.arxiv_2406_07443.mainLemma_active_witness`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{lm:main}` (`\label{eq:mu1}`, `main.tex:231-292`):
  `exists_isTuranSystem_rightExtend_union_le`, `exists_isTuranSystem_succ_card_edges_le`,
  `exists_isTuranSystem_succ_card_edges_le_of_natFloor`, `turanSystemNumber_succ_le_of_feasible`,
  `turanSystemDensity_succ_le_of_feasible`.
- `\label{th:main}` (first part, `main.tex:157, 297-309`) and de Caen refutation
  (`main.tex:101, 103-104, 147-152`): `exists_isTuranSystem_succ_mainPartOne`,
  `turanSystemNumber_succ_le_mainPartOne`, `turanSystemDensity_succ_le_mainPartOne`,
  `mul_turanSystemDensity_succ_le_mainPartOne`, `not_tendsto_mul_turanSystemDensity_succ_atTop`.
- Remark on `T(n, 3, 2)` (`main.tex:311`): `turanSystemNumber_three_two_le`.

## Formalization Notes

None.
-/

public section

open Finset hiding bernoulliWeight
open Filter TauCeti TauCeti.UniformHypergraph PaperLib.UniformHypergraph

namespace Papers.arxiv_2406_07443

/-! ### 1. Probabilistic first-moment right-extension union step -/

section FirstMomentRightExtend

private lemma expectation_rightExtendComplete_edges {n r R k : ℕ} {p : ℝ} (hkr : k ≤ r) :
    (∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
      bernoulliWeight p Q *
        (#(rightExtendComplete (toUniformHypergraphOfSubsets Q) r).edges : ℝ)) =
      p * (n.choose r : ℝ) := by
  have hcard_eq :
      (∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
        bernoulliWeight p Q *
          (#(rightExtendComplete (toUniformHypergraphOfSubsets Q) r).edges : ℝ)) =
        ∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
          bernoulliWeight p Q *
            (#(((univ : Finset (Fin n)).powersetCard r).filter fun X ↦
              initSegment (k - R) X ∈ (toUniformHypergraphOfSubsets Q).edges) : ℝ) := by
    refine sum_congr rfl fun Q _ ↦ ?_
    rw [edges_rightExtendComplete]
  rw [hcard_eq, sum_bernoulliWeight_mul_card_eq_sum]
  calc
    ∑ X ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)) with
          initSegment (k - R) X ∈ (toUniformHypergraphOfSubsets Q).edges,
          bernoulliWeight p Q
        = ∑ _ ∈ (univ : Finset (Fin n)).powersetCard r, p := by
          refine sum_congr rfl fun X hX ↦ ?_
          have hXr : #X = r := (mem_powersetCard.mp hX).2
          have hinit : #(initSegment (k - R) X) = k - R :=
            card_initSegment_of_le (hXr ▸ (Nat.sub_le k R).trans hkr)
          exact sum_bernoulliWeight_mem_toUniformHypergraphOfSubsets hinit p
    _ = (#((univ : Finset (Fin n)).powersetCard r) : ℝ) * p := by
          rw [sum_const, nsmul_eq_mul]
    _ = p * (n.choose r : ℝ) := by
          rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]

private lemma filter_powersetCardWithMax_eq_uncovered_inter {n R k : ℕ}
    (Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R))) (y : Fin n) :
    uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩ powersetCardWithMax k y =
      (powersetCardWithMax k y).filter fun Y ↦
        ∀ e ∈ Y.powersetCard (k - R), e ∉ (toUniformHypergraphOfSubsets Q).edges := by
  ext Y
  simp only [mem_inter, mem_filter, mem_uncoveredSubsets_iff, mem_powersetCardWithMax_iff]
  tauto

private lemma expectation_rightExtendFamily_uncovered_le {n r R k : ℕ} {p B : ℝ}
    (hk : 1 ≤ k) (hRk : R ≤ k) (hkr : k ≤ r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m))
    (hG_card : ∀ m, (#(G m).edges : ℝ) ≤ B * (m.choose (r - k) : ℝ)) :
    (∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
      bernoulliWeight p Q *
        ∑ y : Fin n,
          (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
            powersetCardWithMax k y) : ℝ) *
            (#(G (n - 1 - y.val)).edges : ℝ)) ≤
      (1 - p) ^ (k.choose R) * B * (n.choose r : ℝ) := by
  have hQ_le :
      ∀ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
        (∑ y : Fin n,
          (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
            powersetCardWithMax k y) : ℝ) *
            (#(G (n - 1 - y.val)).edges : ℝ)) ≤
          ∑ y : Fin n,
            (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
              powersetCardWithMax k y) : ℝ) *
              (B * ((n - 1 - y.val).choose (r - k) : ℝ)) := by
    intro Q
    refine sum_le_sum fun y _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hG_card (n - 1 - y.val)) (Nat.cast_nonneg _)
  calc
    (∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
      bernoulliWeight p Q *
        ∑ y : Fin n,
          (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
            powersetCardWithMax k y) : ℝ) *
            (#(G (n - 1 - y.val)).edges : ℝ))
        ≤ ∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
            bernoulliWeight p Q *
              ∑ y : Fin n,
                (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
                  powersetCardWithMax k y) : ℝ) *
                  (B * ((n - 1 - y.val).choose (r - k) : ℝ)) :=
          sum_bernoulliWeight_mul_le_of_le hp0 hp1 hQ_le
    _ = ∑ y : Fin n,
          (∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
            bernoulliWeight p Q *
              (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
                powersetCardWithMax k y) : ℝ)) *
            (B * ((n - 1 - y.val).choose (r - k) : ℝ)) := by
          rw [sum_bernoulliWeight_mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          simp_rw [← mul_assoc, ← sum_mul]
    _ = ∑ y : Fin n,
          ((y.val.choose (k - 1) : ℝ) * (1 - p) ^ (k.choose R)) *
            (B * ((n - 1 - y.val).choose (r - k) : ℝ)) := by
          refine sum_congr rfl fun y _ ↦ ?_
          congr 1
          have hrew :
              (∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
                bernoulliWeight p Q *
                  (#(uncoveredSubsets (toUniformHypergraphOfSubsets Q) k ∩
                    powersetCardWithMax k y) : ℝ)) =
                ∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
                  bernoulliWeight p Q *
                    (#((powersetCardWithMax k y).filter fun Y ↦
                      ∀ e ∈ Y.powersetCard (k - R),
                        e ∉ (toUniformHypergraphOfSubsets Q).edges) : ℝ) := by
            refine sum_congr rfl fun Q _ ↦ ?_
            rw [filter_powersetCardWithMax_eq_uncovered_inter]
          rw [hrew, sum_bernoulliWeight_mul_card_eq_sum]
          calc
            ∑ Y ∈ powersetCardWithMax k y,
                ∑ Q : Finset ((univ : Finset (Fin n)).powersetCard (k - R)) with
                  ∀ e ∈ Y.powersetCard (k - R), e ∉ (toUniformHypergraphOfSubsets Q).edges,
                  bernoulliWeight p Q
                = ∑ _ ∈ powersetCardWithMax k y, (1 - p) ^ (k.choose R) := by
                  refine sum_congr rfl fun Y hY ↦ ?_
                  have hYk : #Y = k := (mem_powersetCardWithMax_iff.mp hY).1
                  exact sum_bernoulliWeight_forall_powersetCard_notMem_of_card hYk hRk p
            _ = (#(powersetCardWithMax k y) : ℝ) * (1 - p) ^ (k.choose R) := by
                  rw [sum_const, nsmul_eq_mul]
            _ = (y.val.choose (k - 1) : ℝ) * (1 - p) ^ (k.choose R) := by
                  rw [card_powersetCardWithMax hk y]
    _ = (1 - p) ^ (k.choose R) * B *
          ∑ y : Fin n, (y.val.choose (k - 1) : ℝ) * ((n - 1 - y.val).choose (r - k) : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          ring
    _ = (1 - p) ^ (k.choose R) * B * (n.choose r : ℝ) := by
          have hid :
              ∑ y : Fin n, (y.val.choose (k - 1) : ℝ) * ((n - 1 - y.val).choose (r - k) : ℝ) =
                (n.choose r : ℝ) := by
            exact_mod_cast sum_choose_max_mul_choose_above (n := n) hk hkr
          rw [hid]

/-- **Probabilistic first-moment right-extension union step**: given `1 ≤ k`, `R ≤ k ≤ r`,
`0 ≤ p ≤ 1`, and a size-indexed family `G m` of Turán `(r - k + R, r - k)`-systems on `Fin m`
with `#(G m).edges ≤ B * m.choose (r - k)`, there exists a Turán `(r + R, r)`-system `H` on `Fin n`
with `#H.edges ≤ (p + (1 - p) ^ (k.choose R) * B) * n.choose r`. -/
theorem exists_isTuranSystem_rightExtend_union_le {n r R k : ℕ} {p B : ℝ}
    (hk : 1 ≤ k) (hRk : R ≤ k) (hkr : k ≤ r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : (m : ℕ) → UniformHypergraph (r - k) (Fin m))
    (hG_turan : ∀ m, (G m).IsTuranSystem (r - k + R))
    (hG_card : ∀ m, (#(G m).edges : ℝ) ≤ B * (m.choose (r - k) : ℝ)) :
    ∃ H : UniformHypergraph r (Fin n), H.IsTuranSystem (r + R) ∧
      (#H.edges : ℝ) ≤ (p + (1 - p) ^ (k.choose R) * B) * (n.choose r : ℝ) := by
  let S_of : Finset ((univ : Finset (Fin n)).powersetCard (k - R)) →
      UniformHypergraph (k - R) (Fin n) :=
    toUniformHypergraphOfSubsets
  let f : Finset ((univ : Finset (Fin n)).powersetCard (k - R)) → ℝ := fun Q ↦
    (#(rightExtendComplete (S_of Q) r).edges : ℝ) +
      ∑ y : Fin n,
        (#(uncoveredSubsets (S_of Q) k ∩ powersetCardWithMax k y) : ℝ) *
          (#(G (n - 1 - y.val)).edges : ℝ)
  obtain ⟨Q, hQ⟩ := exists_le_sum_bernoulliWeight_mul hp0 hp1 f
  let H := (rightExtendComplete (S_of Q) r).union
    (rightExtendFamily r k (uncoveredSubsets (S_of Q) k) G)
  refine ⟨H, isTuranSystem_rightExtendComplete_union_rightExtendFamily hk hRk hkr (S_of Q) hG_turan,
    ?_⟩
  have hH_le : (#H.edges : ℝ) ≤ f Q := by
    have hnat := card_edges_rightExtendComplete_union_rightExtendFamily_le hkr (S_of Q) G
    have hreal : (#H.edges : ℝ) ≤ ((#(rightExtendComplete (S_of Q) r).edges +
        ∑ y : Fin n, #(uncoveredSubsets (S_of Q) k ∩ powersetCardWithMax k y) *
          #(G (n - 1 - y.val)).edges : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [f] using hreal
  have hexp_split :
      (∑ Q' : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
        bernoulliWeight p Q' * f Q') =
        (∑ Q' : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
          bernoulliWeight p Q' * (#(rightExtendComplete (S_of Q') r).edges : ℝ)) +
        ∑ Q' : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
          bernoulliWeight p Q' *
            ∑ y : Fin n,
              (#(uncoveredSubsets (S_of Q') k ∩ powersetCardWithMax k y) : ℝ) *
                (#(G (n - 1 - y.val)).edges : ℝ) := by
    simp_rw [f, mul_add, sum_add_distrib]
  have hA := expectation_rightExtendComplete_edges (n := n) (r := r) (R := R) (k := k) (p := p) hkr
  have hB := expectation_rightExtendFamily_uncovered_le (n := n) hk hRk hkr hp0 hp1 G hG_card
  have hsum_le :
      (∑ Q' : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
        bernoulliWeight p Q' * f Q') ≤
        (p + (1 - p) ^ (k.choose R) * B) * (n.choose r : ℝ) := by
    rw [hexp_split]
    calc
      (∑ Q' : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
          bernoulliWeight p Q' * (#(rightExtendComplete (S_of Q') r).edges : ℝ)) +
          ∑ Q' : Finset ((univ : Finset (Fin n)).powersetCard (k - R)),
            bernoulliWeight p Q' *
              ∑ y : Fin n,
                (#(uncoveredSubsets (S_of Q') k ∩ powersetCardWithMax k y) : ℝ) *
                  (#(G (n - 1 - y.val)).edges : ℝ)
          ≤ p * (n.choose r : ℝ) + (1 - p) ^ (k.choose R) * B * (n.choose r : ℝ) :=
            add_le_add hA.le hB
      _ = (p + (1 - p) ^ (k.choose R) * B) * (n.choose r : ℝ) := by ring
  exact hH_le.trans (hQ.trans hsum_le)

end FirstMomentRightExtend

/-! ### 2. Inductive Turán `(n, r + 1, r)`-system upper bound -/

section MainCoveringLemma

private lemma inductive_density_step {β c μ : ℝ} {r k : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 1 < c) (hμ : 1 < μ)
    (hr_gt : μ < (r : ℝ) + 1) (hk_def : k = ⌊β * ((r : ℝ) + 1)⌋₊)
    (hck : c ≤ (k : ℝ)) (hkr : k ≤ r) (hbm : 1 < β * μ)
    (hineq : c / (β * μ - 1) + Real.exp (-c) / (1 - β) ≤ 1) :
    c / (k : ℝ) + (1 - c / (k : ℝ)) ^ k * (μ / (((r - k : ℕ) : ℝ) + 1)) ≤ μ / ((r : ℝ) + 1) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hc_pos hck
  have hck_le_one : c / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hck
  have hexp_pow : (1 - c / (k : ℝ)) ^ k ≤ Real.exp (-c) := by
    have hbase : 1 - c / (k : ℝ) ≤ Real.exp (-(c / (k : ℝ))) := by
      linarith [Real.add_one_le_exp (-(c / (k : ℝ)))]
    have hpow : (1 - c / (k : ℝ)) ^ k ≤ (Real.exp (-(c / (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hck_le_one) hbase k
    have hexp_mul : (Real.exp (-(c / (k : ℝ)))) ^ k = Real.exp (-c) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hk_pos.ne']
    exact hpow.trans_eq hexp_mul
  have hk_lower : ((r : ℝ) + 1) * (β * μ - 1) / μ ≤ (k : ℝ) := by
    have hlt : β * ((r : ℝ) + 1) < (k : ℝ) + 1 := by
      rw [hk_def]
      exact Nat.lt_floor_add_one _
    have hmid : ((r : ℝ) + 1) * (β * μ - 1) / μ ≤ β * ((r : ℝ) + 1) - 1 := by
      rw [div_le_iff₀ hμ_pos]
      nlinarith
    linarith
  have hbm_pos : 0 < β * μ - 1 := sub_pos.mpr hbm
  have hden1_pos : 0 < ((r : ℝ) + 1) * (β * μ - 1) / μ := by positivity
  have hterm1 : c / (k : ℝ) ≤ (μ / ((r : ℝ) + 1)) * (c / (β * μ - 1)) := by
    calc
      c / (k : ℝ) ≤ c / (((r : ℝ) + 1) * (β * μ - 1) / μ) :=
        div_le_div_of_nonneg_left hc_pos.le hden1_pos hk_lower
      _ = (μ / ((r : ℝ) + 1)) * (c / (β * μ - 1)) := by
        field_simp [hr1_pos.ne', hμ_pos.ne', hbm_pos.ne']
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hrk_cast : ((r - k : ℕ) : ℝ) + 1 = (r : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub hkr]
    ring
  have hrk_lower : ((r : ℝ) + 1) * (1 - β) ≤ ((r - k : ℕ) : ℝ) + 1 := by
    have hk_le : (k : ℝ) ≤ β * ((r : ℝ) + 1) := by
      rw [hk_def]
      exact Nat.floor_le (mul_nonneg hβ0.le hr1_pos.le)
    rw [hrk_cast]
    linarith
  have hden2_pos : 0 < ((r : ℝ) + 1) * (1 - β) := mul_pos hr1_pos h1β_pos
  have hrk_pos : 0 < ((r - k : ℕ) : ℝ) + 1 := lt_of_lt_of_le hden2_pos hrk_lower
  have hterm2 :
      (1 - c / (k : ℝ)) ^ k * (μ / (((r - k : ℕ) : ℝ) + 1)) ≤
        (μ / ((r : ℝ) + 1)) * (Real.exp (-c) / (1 - β)) := by
    have hfrac : μ / (((r - k : ℕ) : ℝ) + 1) ≤ (μ / ((r : ℝ) + 1)) * (1 / (1 - β)) := by
      calc
        μ / (((r - k : ℕ) : ℝ) + 1) ≤ μ / (((r : ℝ) + 1) * (1 - β)) :=
          div_le_div_of_nonneg_left hμ_pos.le hden2_pos hrk_lower
        _ = (μ / ((r : ℝ) + 1)) * (1 / (1 - β)) := by
          field_simp [hr1_pos.ne', h1β_pos.ne']
    calc
      (1 - c / (k : ℝ)) ^ k * (μ / (((r - k : ℕ) : ℝ) + 1))
          ≤ Real.exp (-c) * (μ / (((r - k : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hexp_pow (div_nonneg hμ_pos.le hrk_pos.le)
      _ ≤ Real.exp (-c) * ((μ / ((r : ℝ) + 1)) * (1 / (1 - β))) :=
            mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = (μ / ((r : ℝ) + 1)) * (Real.exp (-c) / (1 - β)) := by ring
  calc
    c / (k : ℝ) + (1 - c / (k : ℝ)) ^ k * (μ / (((r - k : ℕ) : ℝ) + 1))
        ≤ (μ / ((r : ℝ) + 1)) * (c / (β * μ - 1)) +
            (μ / ((r : ℝ) + 1)) * (Real.exp (-c) / (1 - β)) := add_le_add hterm1 hterm2
    _ = (μ / ((r : ℝ) + 1)) * (c / (β * μ - 1) + Real.exp (-c) / (1 - β)) := by ring
    _ ≤ (μ / ((r : ℝ) + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hineq (div_nonneg hμ_pos.le hr1_pos.le)
    _ = μ / ((r : ℝ) + 1) := mul_one _

/-- **Inductive covering construction**: for fixed reals `β ∈ (0, 1)` and `c, μ > 1` satisfying
`c ≤ ⌊β * μ⌋` and `c / (β * μ - 1) + Real.exp (-c) / (1 - β) ≤ 1`, every `(n, r)` admits a Turán
`(r + 1, r)`-system on `Fin n` with at most `μ / (r + 1) * n.choose r` hyperedges. -/
theorem exists_isTuranSystem_succ_card_edges_le {β c μ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 1 < c) (hμ : 1 < μ)
    (hfloor : c ≤ (⌊β * μ⌋ : ℝ))
    (hineq : c / (β * μ - 1) + Real.exp (-c) / (1 - β) ≤ 1)
    (n r : ℕ) :
    ∃ G : UniformHypergraph r (Fin n), G.IsTuranSystem (r + 1) ∧
      (#G.edges : ℝ) ≤ μ / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  have hmain :
      ∀ r : ℕ, ∀ n : ℕ,
        ∃ G : UniformHypergraph r (Fin n), G.IsTuranSystem (r + 1) ∧
          (#G.edges : ℝ) ≤ μ / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro n
      by_cases hbase : (r : ℝ) + 1 ≤ μ
      · refine ⟨complete r (Fin n), isTuranSystem_complete (Nat.le_succ r), ?_⟩
        rw [card_edges_complete, Fintype.card_fin]
        have h1 : 1 ≤ μ / ((r : ℝ) + 1) := (one_le_div (by positivity)).mpr hbase
        calc
          (n.choose r : ℝ) = 1 * (n.choose r : ℝ) := (one_mul _).symm
          _ ≤ μ / ((r : ℝ) + 1) * (n.choose r : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      · have hr_gt : μ < (r : ℝ) + 1 := lt_of_not_ge hbase
        have hμ_pos : 0 < μ := zero_lt_one.trans hμ
        have hc_pos : 0 < c := zero_lt_one.trans hc
        have hβμ_pos : 0 ≤ β * μ := mul_nonneg hβ0.le hμ_pos.le
        have hbm : 1 < β * μ := by
          have hfl : (⌊β * μ⌋ : ℝ) ≤ β * μ := Int.floor_le (β * μ)
          linarith
        let k : ℕ := ⌊β * ((r : ℝ) + 1)⌋₊
        have hck : c ≤ (k : ℝ) := by
          have hmul : β * μ ≤ β * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hr_gt.le hβ0.le
          have hfl_int : ⌊β * μ⌋ ≤ ⌊β * ((r : ℝ) + 1)⌋ := Int.floor_mono hmul
          have hfl_eq : (⌊β * ((r : ℝ) + 1)⌋ : ℝ) = (k : ℝ) :=
            (natCast_floor_eq_intCast_floor (hβμ_pos.trans hmul)).symm
          have hfl_real : (⌊β * μ⌋ : ℝ) ≤ (k : ℝ) := by
            rw [← hfl_eq]
            exact_mod_cast hfl_int
          exact hfloor.trans hfl_real
        have hk1 : 1 ≤ k := by
          have hk_gt : (1 : ℝ) < (k : ℝ) := lt_of_lt_of_le hc hck
          have hk_nat : 1 < k := by exact_mod_cast hk_gt
          exact hk_nat.le
        have hkr : k ≤ r := by
          have hk_le : (k : ℝ) ≤ β * ((r : ℝ) + 1) :=
            Nat.floor_le (mul_nonneg hβ0.le (by positivity))
          have hlt : (k : ℝ) < (r : ℝ) + 1 :=
            lt_of_le_of_lt hk_le (mul_lt_of_lt_one_left (by positivity) hβ1)
          have hlt_nat : k < r + 1 := by exact_mod_cast hlt
          exact Nat.lt_succ_iff.mp hlt_nat
        have hrk_lt : r - k < r := Nat.sub_lt_self hk1 hkr
        have hIH := ih (r - k) hrk_lt
        let G : (m : ℕ) → UniformHypergraph (r - k) (Fin m) := fun m ↦ Classical.choose (hIH m)
        have hG_turan : ∀ m, (G m).IsTuranSystem (r - k + 1) := fun m ↦
          (Classical.choose_spec (hIH m)).1
        have hG_card : ∀ m, (#(G m).edges : ℝ) ≤ (μ / (((r - k : ℕ) : ℝ) + 1)) *
            (m.choose (r - k) : ℝ) := fun m ↦ (Classical.choose_spec (hIH m)).2
        have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hc_pos hck
        have hp0 : 0 ≤ c / (k : ℝ) := div_nonneg hc_pos.le hk_pos.le
        have hp1 : c / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hck
        obtain ⟨H, hH_turan, hH_card⟩ := exists_isTuranSystem_rightExtend_union_le
          (n := n) (r := r) (R := 1) (k := k) hk1 hk1 hkr hp0 hp1 G hG_turan hG_card
        have hstep := inductive_density_step hβ0 hβ1 hc hμ hr_gt rfl hck hkr hbm hineq
        rw [Nat.choose_one_right] at hH_card
        refine ⟨H, hH_turan, hH_card.trans ?_⟩
        exact mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
  exact hmain r n

/-- Natural-floor variant of `exists_isTuranSystem_succ_card_edges_le`. -/
theorem exists_isTuranSystem_succ_card_edges_le_of_natFloor {β c μ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 1 < c) (hμ : 1 < μ)
    (hfloor : c ≤ (⌊β * μ⌋₊ : ℝ))
    (hineq : c / (β * μ - 1) + Real.exp (-c) / (1 - β) ≤ 1)
    (n r : ℕ) :
    ∃ G : UniformHypergraph r (Fin n), G.IsTuranSystem (r + 1) ∧
      (#G.edges : ℝ) ≤ μ / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  have hfl_eq : (⌊β * μ⌋₊ : ℝ) = (⌊β * μ⌋ : ℝ) :=
    natCast_floor_eq_intCast_floor (mul_nonneg hβ0.le (zero_lt_one.trans hμ).le)
  have hfloor' : c ≤ (⌊β * μ⌋ : ℝ) := hfl_eq ▸ hfloor
  exact exists_isTuranSystem_succ_card_edges_le hβ0 hβ1 hc hμ hfloor' hineq n r

/-- Quantitative covering number bound `T(n, r + 1, r) ≤ μ / (r + 1) * n.choose r` under feasible
parameters `(β, c, μ)`. -/
theorem turanSystemNumber_succ_le_of_feasible {β c μ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 1 < c) (hμ : 1 < μ)
    (hfloor : c ≤ (⌊β * μ⌋ : ℝ))
    (hineq : c / (β * μ - 1) + Real.exp (-c) / (1 - β) ≤ 1)
    (n r : ℕ) :
    (turanSystemNumber (r + 1) r n : ℝ) ≤ μ / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  obtain ⟨G, hG_turan, hG_card⟩ :=
    exists_isTuranSystem_succ_card_edges_le hβ0 hβ1 hc hμ hfloor hineq n r
  have hle : (turanSystemNumber (r + 1) r n : ℝ) ≤ (#G.edges : ℝ) := by
    exact_mod_cast turanSystemNumber_le_card_edges hG_turan
  exact hle.trans hG_card

/-- Quantitative covering density bound `t(r + 1, r) ≤ μ / (r + 1)` under feasible parameters
`(β, c, μ)`. -/
theorem turanSystemDensity_succ_le_of_feasible {β c μ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 1 < c) (hμ : 1 < μ)
    (hfloor : c ≤ (⌊β * μ⌋ : ℝ))
    (hineq : c / (β * μ - 1) + Real.exp (-c) / (1 - β) ≤ 1)
    (r : ℕ) :
    turanSystemDensity (r + 1) r ≤ μ / ((r : ℝ) + 1) :=
  turanSystemDensity_le_of_eventually_le
    (Eventually.of_forall fun n ↦
      turanSystemNumber_succ_le_of_feasible hβ0 hβ1 hc hμ hfloor hineq n r)

end MainCoveringLemma

/-! ### 3. Explicit `6.239 / (r + 1)` bound and de Caen conjecture refutation -/

section MainPartOne

/-- Explicit Turán `(r + 1, r)`-system construction on `Fin n` with at most
`(6239 / 1000) / (r + 1) * n.choose r` hyperedges for all `n, r : ℕ`. -/
theorem exists_isTuranSystem_succ_mainPartOne (n r : ℕ) :
    ∃ G : UniformHypergraph r (Fin n), G.IsTuranSystem (r + 1) ∧
      (#G.edges : ℝ) ≤ (6239 / 1000 : ℝ) / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  rcases mainPartOne_params_feasible with ⟨hβ0, hβ1, hc, hμ, _, hfloor, hineq⟩
  exact exists_isTuranSystem_succ_card_edges_le hβ0 hβ1 hc hμ hfloor hineq n r

/-- Unconditional explicit Turán covering number bound
`T(n, r + 1, r) ≤ (6239 / 1000) / (r + 1) * n.choose r` for all `n, r : ℕ`. -/
theorem turanSystemNumber_succ_le_mainPartOne (n r : ℕ) :
    (turanSystemNumber (r + 1) r n : ℝ) ≤
      (6239 / 1000 : ℝ) / ((r : ℝ) + 1) * (n.choose r : ℝ) := by
  rcases mainPartOne_params_feasible with ⟨hβ0, hβ1, hc, hμ, _, hfloor, hineq⟩
  exact turanSystemNumber_succ_le_of_feasible hβ0 hβ1 hc hμ hfloor hineq n r

/-- Unconditional explicit Turán covering density bound `t(r + 1, r) ≤ (6239 / 1000) / (r + 1)`. -/
theorem turanSystemDensity_succ_le_mainPartOne (r : ℕ) :
    turanSystemDensity (r + 1) r ≤ (6239 / 1000 : ℝ) / ((r : ℝ) + 1) := by
  rcases mainPartOne_params_feasible with ⟨hβ0, hβ1, hc, hμ, _, hfloor, hineq⟩
  exact turanSystemDensity_succ_le_of_feasible hβ0 hβ1 hc hμ hfloor hineq r

/-- Uniform linear upper bound `r * t(r + 1, r) ≤ 6239 / 1000` for all `r : ℕ`. -/
theorem mul_turanSystemDensity_succ_le_mainPartOne (r : ℕ) :
    (r : ℝ) * turanSystemDensity (r + 1) r ≤ 6239 / 1000 := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1 : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc
    (r : ℝ) * turanSystemDensity (r + 1) r
        ≤ (r : ℝ) * ((6239 / 1000 : ℝ) / ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (turanSystemDensity_succ_le_mainPartOne r) hr0
    _ = (6239 / 1000 : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) := by ring
    _ ≤ (6239 / 1000 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 6239 / 1000 := mul_one _

/-- **Refutation of de Caen's conjecture**: `r * t(r + 1, r)` does not diverge to `+∞` as
`r → ∞`. -/
theorem not_tendsto_mul_turanSystemDensity_succ_atTop :
    ¬ Tendsto (fun r : ℕ ↦ (r : ℝ) * turanSystemDensity (r + 1) r) atTop atTop := by
  intro ht
  rcases ((tendsto_atTop.mp ht) (7 : ℝ)).exists with ⟨r, hr⟩
  linarith [mul_turanSystemDensity_succ_le_mainPartOne r]

end MainPartOne

/-! ### 4. Graph base bound and active non-vacuity witness -/

section RemarkAndWitness

/-- Exact graph base upper bound `T(n, 3, 2) ≤ (1 / 2) * n.choose 2` valid for all `n : ℕ`. -/
theorem turanSystemNumber_three_two_le (n : ℕ) :
    (turanSystemNumber 3 2 n : ℝ) ≤ (1 / 2 : ℝ) * (n.choose 2 : ℝ) := by
  by_cases hn : 2 ≤ n
  · have hdiv := turanSystemNumber_div_choose_le_turanSystemDensity (k := 3) (r := 2) hn
    rw [turanSystemDensity_two_three] at hdiv
    have hc_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    exact (div_le_iff₀ hc_pos).mp hdiv
  · have hlt : n < 3 := by omega
    rw [turanSystemNumber_eq_zero_of_lt hlt, Nat.cast_zero]
    positivity

/-- Active witness demonstrating both feasibility of `(784 / 1000, 289 / 100, 6239 / 1000)` and
an inductive-regime `(8, 7)` Turán system on `Fin 8` with strictly fewer than `(8).choose 7`
edges. -/
theorem mainLemma_active_witness :
    (0 < (784 / 1000 : ℝ) ∧ (784 / 1000 : ℝ) < 1 ∧
      1 < (289 / 100 : ℝ) ∧ 1 < (6239 / 1000 : ℝ) ∧
      (289 / 100 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋ : ℝ) ∧
      (289 / 100 : ℝ) / ((784 / 1000 : ℝ) * (6239 / 1000 : ℝ) - 1) +
        Real.exp (-(289 / 100 : ℝ)) / (1 - (784 / 1000 : ℝ)) ≤ 1) ∧
    ((6239 / 1000 : ℝ) < (7 : ℝ) + 1) ∧
    ∃ H : UniformHypergraph 7 (Fin 8), H.IsTuranSystem 8 ∧
      (#H.edges : ℝ) < ((8 : ℕ).choose 7 : ℝ) := by
  rcases mainPartOne_params_feasible with ⟨hβ0, hβ1, hc, hμ, _, hfloor, hineq⟩
  refine ⟨⟨hβ0, hβ1, hc, hμ, hfloor, hineq⟩, by norm_num, ?_⟩
  obtain ⟨H, hH_turan, hH_card⟩ := exists_isTuranSystem_succ_mainPartOne 8 7
  refine ⟨H, hH_turan, ?_⟩
  have h87 : ((8 : ℕ).choose 7 : ℝ) = 8 := by norm_num
  have hlt : (6239 / 1000 : ℝ) / ((7 : ℝ) + 1) * ((8 : ℕ).choose 7 : ℝ) <
      ((8 : ℕ).choose 7 : ℝ) := by
    rw [h87]
    norm_num
  exact hH_card.trans_lt hlt

end RemarkAndWitness

end Papers.arxiv_2406_07443

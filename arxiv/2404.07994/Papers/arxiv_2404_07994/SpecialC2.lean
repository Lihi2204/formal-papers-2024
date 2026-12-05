module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.Aggregation
public import Papers.arxiv_2404_07994.Aggregation
public import Papers.arxiv_2404_07994.MulOps
public import TauCeti.Topology.UnitInterval.NNReal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dissimilarity-Based Type-II Operators and Appendix C Nonexistence

This module formalizes Section 4.2.1 (`Sec:4.2.1`, Corollaries 4.13 and 4.14) and Appendix C
(`prop:takac` construction and the nonexistence proof) of Boczek, Józefiak, Kaluszka, and
Okolewski (`arXiv:2404.07994v1`).

## Main declarations

- `DissimAddCond`: the dissimilarity additivity identity `d(x₁, 0) + d(x₂, x₁) = d(x₂, 0)` for
  `x₁ ≤ x₂` (equation `(dis:2)`).
- `isChoquetMonoBoundary_II_dissim_iff`, `isChoquetAggregation_II_dissim_iff`: Corollary 4.13
  (`cor:4.13`) for `G(x₁, x₂, b) = b ⊙ d(x₁, x₂)` with `3 ≤ n`.
- `TakacMonoCond`, `cor_4_14_a_iff_b`, `cor_4_14_b_iff_c`, `cor_4_14_a_iff_c`: Corollary 4.14
  (`cor:4.14`) in the interval-valued setting with `(α, β)`-orders (unconditional, proving range
  closure into `ivUnitK` automatically from `DissimAddCond`).
- `ivWidth`, `maxWidthAt`, `lambdaAlpha`, `kAlphaUnit`, `lambdaAlphaUnit`,
  `IsStrictlyMonotoneRealDissim`, `takacMap`: Appendix C interval width, relative width
  functional `λ_α`, and the `(K_α, λ_α)` interval map from Proposition 5.2 (`prop:takac`), along
  with its core algebraic, boundary, symmetry, and monotonicity properties.
- `takacMap_not_dissimAddCond`: Appendix C nonexistence theorem proving that no map constructed
  by `takacMap` from a symmetric binary aggregation `M` and a strictly monotone real dissimilarity
  `δ` with `δ([0, 1], 0) = [0, 1]` satisfies `DissimAddCond` w.r.t. any `(α, β)`-order.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Section 4.2.1 (`Sec:4.2.1`, `cor:4.13`, `cor:4.14`): `DissimAddCond`,
    `isChoquetMonoBoundary_II_dissim_iff`, `isChoquetAggregation_II_dissim_iff`,
    `TakacMonoCond`, `cor_4_14_a_iff_b`, `cor_4_14_b_iff_c`, `cor_4_14_a_iff_c`.
  - Appendix C (`dis:0`, `prop:takac`, `tak:1`–`tak:5`): `ivWidth`, `maxWidthAt`, `lambdaAlpha`,
    `kAlphaUnit`, `lambdaAlphaUnit`, `IsStrictlyMonotoneRealDissim`, `takacMap`,
    `takacMap_not_dissimAddCond`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1 for general `K`-valued range closure in Corollary
4.13; Corollary 4.14 on `ivUnitK` holds unconditionally without any extra range hypothesis).
-/

public section

namespace Papers.arxiv_2404_07994

section Section421

variable {U : Type*}

/-- Dissimilarity additivity condition `d(x₁, 0) + d(x₂, x₁) = d(x₂, 0)` for `x₁ ≤ x₂`
(Section 4.2.1, equation `(dis:2)`). -/
def DissimAddCond [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U} (zeroK : K)
    (d : K → K → K) : Prop :=
  ∀ x₁ x₂ : K, leA.le x₁.1 x₂.1 → (d x₁ zeroK : U) + (d x₂ x₁ : U) = (d x₂ zeroK).1

/-- Definitional unfolding of `DissimAddCond`. -/
@[simp, grind =]
lemma dissimAddCond_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U} {zeroK : K}
    {d : K → K → K} :
    DissimAddCond leA zeroK d ↔
      ∀ x₁ x₂ : K, leA.le x₁.1 x₂.1 → (d x₁ zeroK : U) + (d x₂ x₁ : U) = (d x₂ zeroK).1 :=
  Iff.rfl

private lemma finSum_ite_zero_eq_first [AddCommSemigroup U] {zeroK oneK : U}
    (h10 : oneK + zeroK = oneK) :
    ∀ {n : ℕ} (hn : 0 < n),
      finSum hn (fun i : Fin n ↦ if i.val = 0 then oneK else zeroK) = oneK
  | 1, _ => by rw [finSum_one]; simp
  | k + 2, _ => by
    rw [finSum_succ]
    have ih := finSum_ite_zero_eq_first h10 (Nat.succ_pos k)
    have hcast :
        (fun i : Fin (k + 1) ↦ if (i.castSucc).val = 0 then oneK else zeroK) =
          (fun i : Fin (k + 1) ↦ if i.val = 0 then oneK else zeroK) := by
      ext i; rfl
    have hlast : (if (Fin.last (k + 1)).val = 0 then oneK else zeroK) = zeroK := by
      simp [Fin.last]
    rw [hcast, ih, hlast, h10]

/-- Telescoping sum identity under `DissimAddCond`: along any `leA`-non-decreasing tuple
`y : Fin k → K`, the sum of successive dissimilarities `d(y_i, y_{i-1})` (with `y_{-1} = zeroK`)
equals `d(y_{k-1}, zeroK)`. -/
lemma finSum_dissim_telescope [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {zeroK : K} {d : K → K → K} (hdis : DissimAddCond leA zeroK d) :
    ∀ {k : ℕ} (hk : 0 < k) (y : Fin k → K),
      (∀ i j : Fin k, i ≤ j → leA.le (y i).1 (y j).1) →
      finSum hk
        (fun i : Fin k ↦
          (d (y i) (if i.val = 0 then zeroK else y ⟨i.val - 1, by omega⟩)).1) =
        (d (y ⟨k - 1, by omega⟩) zeroK).1
  | 1, _, y, _ => by
    rw [finSum_one]
    rfl
  | m + 2, _, y, hmono => by
    rw [finSum_succ]
    have hmono' : ∀ i j : Fin (m + 1), i ≤ j → leA.le (y i.castSucc).1 (y j.castSucc).1 :=
      fun i j hij ↦ hmono i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
    have ih := finSum_dissim_telescope hdis (Nat.succ_pos m) (fun i ↦ y i.castSucc) hmono'
    have hcongr :
        finSum (Nat.succ_pos m)
          (fun i : Fin (m + 1) ↦
            (d (y i.castSucc)
              (if (i.castSucc).val = 0 then zeroK else y ⟨(i.castSucc).val - 1, by omega⟩)).1) =
        finSum (Nat.succ_pos m)
          (fun i : Fin (m + 1) ↦
            (d (y i.castSucc)
              (if i.val = 0 then zeroK
                else y (⟨i.val - 1, by omega⟩ : Fin (m + 1)).castSucc)).1) :=
      finSum_congr (Nat.succ_pos m) fun _ ↦ rfl
    rw [hcongr, ih]
    have hlast :
        (d (y (Fin.last (m + 1)))
          (if (Fin.last (m + 1)).val = 0 then zeroK
            else y ⟨(Fin.last (m + 1)).val - 1, by omega⟩)).1 =
          (d (y ⟨m + 1, by omega⟩) (y ⟨m, by omega⟩)).1 := by
      simp [Fin.last]
    rw [hlast]
    have hstep : leA.le (y ⟨m, by omega⟩).1 (y ⟨m + 1, by omega⟩).1 :=
      hmono ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (by simp [Fin.le_def])
    simpa using hdis (y ⟨m, by omega⟩) (y ⟨m + 1, by omega⟩) hstep

/-- Corollary 4.13 (`cor:4.13`), monotonicity and boundary characterization: for `3 ≤ n` and
`G(x₁, x₂, b) = b ⊙ d(x₁, x₂)`, `IsChoquetMonoBoundary` holds if and only if `d` satisfies
`DissimAddCond` `(dis:2)`. -/
theorem isChoquetMonoBoundary_II_dissim_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (hzero_add : ∀ x : K, zeroK + x.1 = x.1) {n : ℕ} (hn : 3 ≤ n)
    (mul : NNReal → K → U)
    (hmem : ∀ (c : unitInterval) (x : K), mul (unitInterval.toNNReal c) x ∈ K)
    (hmul : IsMulOp ⟨zeroK, hK.zero_mem⟩ mul) (hldist : IsMulLeftDistrib mul)
    (hcompat : IsOrderCompatMul leA.toPartialOrder mul) (hc1 : CondC1 leA mul)
    (d : K → K → K)
    (hd : IsDissimilarityFun leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ d) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦ ⟨mul (unitInterval.toNNReal b₁) (d x₁ x₂), hmem b₁ (d x₁ x₂)⟩) ↔
      DissimAddCond leA ⟨zeroK, hK.zero_mem⟩ d := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let G : K → K → unitInterval → K :=
    fun x₁ x₂ b ↦ ⟨mul (unitInterval.toNNReal b) (d x₁ x₂), hmem b (d x₁ x₂)⟩
  have hdsym := (isDissimilarityFun_iff.mp hd).1
  have hd01 := (isDissimilarityFun_iff.mp hd).2.1
  have hddiag := (isDissimilarityFun_iff.mp hd).2.2.1
  have hdmono := (isDissimilarityFun_iff.mp hd).2.2.2
  have hmul1 := (isMulOp_iff.mp hmul).1
  have hmul0 := (isMulOp_iff.mp hmul).2
  have hto1 : unitInterval.toNNReal (1 : unitInterval) = 1 := unitInterval.toNNReal_one
  have hGdiag : ∀ (x : K) (b : unitInterval), (G x x b : U) = zeroK := by
    intro x b
    change mul (unitInterval.toNNReal b) (d x x) = zeroK
    rw [hddiag x]
    exact hmul0 b
  have ha : ∀ (x : K) (b : unitInterval), G x x b = G x x 0 :=
    fun x b ↦ Subtype.ext ((hGdiag x b).trans (hGdiag x 0).symm)
  have hc : ∀ (u : K) (b : unitInterval),
      IsNonDecreasingOn leA (orderIcc leA u oK) (fun x ↦ (G x u b : U)) := by
    intro u b
    refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ _ h12 ↦ ?_
    have hd12 : leA.le (d u x₁).1 (d u x₂).1 := (hdmono (mem_orderIcc_iff.mp hx₁).1 h12).1
    rw [hdsym u x₁, hdsym u x₂] at hd12
    exact isOrderCompatMul_iff.mp hcompat b (d x₁ u) (d x₂ u) hd12
  have hd_sum : finSum (by omega : 0 < n) (fun _ : Fin n ↦ (G zK zK 0 : U)) = zeroK := by
    have hcongr : finSum (by omega : 0 < n) (fun _ : Fin n ↦ (G zK zK 0 : U)) =
        finSum (by omega : 0 < n) (fun _ : Fin n ↦ zeroK) :=
      finSum_congr (by omega) fun _ ↦ hGdiag zK 0
    rw [hcongr]
    exact finSum_const_of_idempotent (hzero_add zK) (by omega)
  have he_sum : finSum (by omega : 0 < n) (fun i : Fin n ↦
      if i.val = 0 then (G oK zK 1 : U) else (G oK oK 0 : U)) = oneK := by
    have hGoK : (G oK zK 1 : U) = oneK := by
      change mul (unitInterval.toNNReal 1) (d oK zK) = oneK
      rw [hto1, hdsym oK zK, hd01]
      exact hmul1 oK
    have hcongr : finSum (by omega : 0 < n) (fun i : Fin n ↦
        if i.val = 0 then (G oK zK 1 : U) else (G oK oK 0 : U)) =
        finSum (by omega : 0 < n) (fun i : Fin n ↦ if i.val = 0 then oneK else zeroK) :=
      finSum_congr (by omega) fun i ↦ by
        split_ifs with hi
        · exact hGoK
        · exact hGdiag oK 0
    rw [hcongr]
    have h10 : oneK + zeroK = oneK := by rw [add_comm]; exact hzero_add oK
    exact finSum_ite_zero_eq_first h10 (by omega)
  rw [isChoquetMonoBoundary_II_ge_three_iff hK hadm hstrict hn G]
  constructor
  · rintro ⟨_, hb, _, _, _⟩
    refine dissimAddCond_iff.mpr fun x₁ x₂ hx12 ↦ ?_
    have hz_x₁ : leA.le zK.1 x₁.1 := (hK.le_admissible hadm x₁.2).1
    have hz_x₂ : leA.le zK.1 x₂.1 := (hK.le_admissible hadm x₂.2).1
    have hb1 := isNonDecreasingOn_iff.mp (hb zK x₂ hz_x₂ 1 1 le_rfl)
    have hmem_z : zK ∈ orderIcc leA zK x₂ := mem_orderIcc_iff.mpr ⟨leA.le_refl _, hz_x₂⟩
    have hmem_1 : x₁ ∈ orderIcc leA zK x₂ := mem_orderIcc_iff.mpr ⟨hz_x₁, hx12⟩
    have hmem_2 : x₂ ∈ orderIcc leA zK x₂ := mem_orderIcc_iff.mpr ⟨hz_x₂, leA.le_refl _⟩
    have hlow := hb1 hmem_z hmem_1 hz_x₁
    have hhigh := hb1 hmem_1 hmem_2 hx12
    have hG1 : ∀ u v : K, (G u v 1 : U) = (d u v).1 := by
      intro u v
      change mul (unitInterval.toNNReal 1) (d u v) = (d u v).1
      rw [hto1]
      exact hmul1 (d u v)
    rw [hG1, hG1, hG1, hG1, hddiag zK, hzero_add (d x₂ zK)] at hlow
    rw [hG1, hG1, hG1, hG1, hddiag x₂, add_comm (d x₂ zK).1 zeroK, hzero_add (d x₂ zK)] at hhigh
    exact leA.le_antisymm _ _ hhigh hlow
  · intro hdis
    refine ⟨ha, ?_, hc, hd_sum, he_sum⟩
    intro u v _ b₁ b₂ hb
    refine isNonDecreasingOn_iff.mpr fun x₁ x₂ hx₁ hx₂ hx12 ↦ ?_
    rcases mem_orderIcc_iff.mp hx₁ with ⟨hx₁l, hx₁r⟩
    rcases mem_orderIcc_iff.mp hx₂ with ⟨hx₂l, hx₂r⟩
    have hz_u : leA.le zK.1 u.1 := (hK.le_admissible hadm u.2).1
    have hz_x₁ : leA.le zK.1 x₁.1 := leA.le_trans _ _ _ hz_u hx₁l
    have heq1 : (d x₁ zK : U) + (d v x₁ : U) = (d v zK).1 := hdis x₁ v hx₁r
    have heq2 : (d x₂ zK : U) + (d v x₂ : U) = (d v zK).1 := hdis x₂ v hx₂r
    have hu_le : leA.le (d x₁ zK).1 (d x₂ zK).1 := by
      rw [hdsym x₁ zK, hdsym x₂ zK]
      exact (hdmono hz_x₁ hx12).1
    have hv_le : leA.le (d v x₂).1 (d v x₁).1 := by
      rw [hdsym v x₂, hdsym v x₁]
      exact (hdmono hx12 hx₂r).2
    have hLP : leA.le
        (mul (unitInterval.toNNReal b₁) (d x₁ zK) + mul (unitInterval.toNNReal b₂) (d v x₁))
        (mul (unitInterval.toNNReal b₁) (d x₂ zK) + mul (unitInterval.toNNReal b₂) (d v x₂)) :=
      condC1_iff.mp hc1 b₁ b₂ hb (d x₁ zK) (d x₂ zK) (d v x₂) (d v x₁) hu_le hv_le
        (heq1.trans heq2.symm) (heq1.symm ▸ (d v zK).2)
    have hmb3_1 : (d u zK : U) + (d x₁ u : U) = (d x₁ zK).1 := hdis u x₁ hx₁l
    have hmb3_2 : (d u zK : U) + (d x₂ u : U) = (d x₂ zK).1 := hdis u x₂ hx₂l
    have hdist1 : mul (unitInterval.toNNReal b₁) (d x₁ zK) =
        mul (unitInterval.toNNReal b₁) (d u zK) + mul (unitInterval.toNNReal b₁) (d x₁ u) := by
      have hsub1 : d x₁ zK = ⟨(d u zK : U) + (d x₁ u : U), hmb3_1.symm ▸ (d x₁ zK).2⟩ :=
        Subtype.ext hmb3_1.symm
      rw [hsub1]
      exact isMulLeftDistrib_iff.mp hldist b₁ (d u zK) (d x₁ u) (hmb3_1.symm ▸ (d x₁ zK).2)
    have hdist2 : mul (unitInterval.toNNReal b₁) (d x₂ zK) =
        mul (unitInterval.toNNReal b₁) (d u zK) + mul (unitInterval.toNNReal b₁) (d x₂ u) := by
      have hsub2 : d x₂ zK = ⟨(d u zK : U) + (d x₂ u : U), hmb3_2.symm ▸ (d x₂ zK).2⟩ :=
        Subtype.ext hmb3_2.symm
      rw [hsub2]
      exact isMulLeftDistrib_iff.mp hldist b₁ (d u zK) (d x₂ u) (hmb3_2.symm ▸ (d x₂ zK).2)
    rw [hdist1, hdist2, add_assoc, add_assoc] at hLP
    exact le_of_add_le_add_left_of_strictCompat hstrict hLP

/-- Corollary 4.13 (`cor:4.13`), repaired `K`-valued aggregation characterization: for `3 ≤ n` and
`G(x₁, x₂, b) = b ⊙ d(x₁, x₂)`, `IsChoquetAggregation` holds iff `d` satisfies `DissimAddCond`
and `choquetOp` is range-closed into `K`. -/
theorem isChoquetAggregation_II_dissim_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (hzero_add : ∀ x : K, zeroK + x.1 = x.1) {n : ℕ} (hn : 3 ≤ n)
    (mul : NNReal → K → U)
    (hmem : ∀ (c : unitInterval) (x : K), mul (unitInterval.toNNReal c) x ∈ K)
    (hmul : IsMulOp ⟨zeroK, hK.zero_mem⟩ mul) (hldist : IsMulLeftDistrib mul)
    (hcompat : IsOrderCompatMul leA.toPartialOrder mul) (hc1 : CondC1 leA mul)
    (d : K → K → K)
    (hd : IsDissimilarityFun leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ d) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦ ⟨mul (unitInterval.toNNReal b₁) (d x₁ x₂), hmem b₁ (d x₁ x₂)⟩) ↔
      DissimAddCond leA ⟨zeroK, hK.zero_mem⟩ d ∧
        ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n)
          (fun x₁ x₂ b₁ _ ↦ ⟨mul (unitInterval.toNNReal b₁) (d x₁ x₂), hmem b₁ (d x₁ x₂)⟩) := by
  rw [isChoquetAggregation_iff,
    isChoquetMonoBoundary_II_dissim_iff hK hadm hstrict hzero_add hn mul hmem hmul hldist hcompat
      hc1 d hd]

/-- Condition `(c)` of Corollary 4.14 (`cor:4.14`, after Takač et al.): monotonicity of partial
sums of successive interval dissimilarities along sorted prefixes of length `k ∈ {1, ..., n}`
with respect to `alphaBetaOrder α β hαβ`. -/
def TakacMonoCond (α β : unitInterval) (hαβ : α ≠ β) (n : ℕ)
    (d : ivUnitK → ivUnitK → ivUnitK) : Prop :=
  ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Z : Fin n → ivUnitK),
    (∀ i j : Fin k, i ≤ j →
      (alphaBetaOrder α β hαβ).le (X ⟨i.val, by have := i.isLt; omega⟩).1
        (X ⟨j.val, by have := j.isLt; omega⟩).1) →
    (∀ i j : Fin k, i ≤ j →
      (alphaBetaOrder α β hαβ).le (Z ⟨i.val, by have := i.isLt; omega⟩).1
        (Z ⟨j.val, by have := j.isLt; omega⟩).1) →
    (∀ i : Fin k,
      (alphaBetaOrder α β hαβ).le (X ⟨i.val, by have := i.isLt; omega⟩).1
        (Z ⟨i.val, by have := i.isLt; omega⟩).1) →
    (alphaBetaOrder α β hαβ).le
      (finSum (by omega : 0 < k)
        (fun i : Fin k ↦
          (d (if i.val = 0 then ⟨ivZero, ivZero_mem_ivUnitK⟩
              else X ⟨i.val - 1, by have := i.isLt; omega⟩)
            (X ⟨i.val, by have := i.isLt; omega⟩)).1))
      (finSum (by omega : 0 < k)
        (fun i : Fin k ↦
          (d (if i.val = 0 then ⟨ivZero, ivZero_mem_ivUnitK⟩
              else Z ⟨i.val - 1, by have := i.isLt; omega⟩)
            (Z ⟨i.val, by have := i.isLt; omega⟩)).1))

/-- Definitional unfolding of `TakacMonoCond`. -/
@[simp, grind =]
lemma takacMonoCond_iff {α β : unitInterval} {hαβ : α ≠ β} {n : ℕ}
    {d : ivUnitK → ivUnitK → ivUnitK} :
    TakacMonoCond α β hαβ n d ↔
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Z : Fin n → ivUnitK),
        (∀ i j : Fin k, i ≤ j →
          (alphaBetaOrder α β hαβ).le (X ⟨i.val, by have := i.isLt; omega⟩).1
            (X ⟨j.val, by have := j.isLt; omega⟩).1) →
        (∀ i j : Fin k, i ≤ j →
          (alphaBetaOrder α β hαβ).le (Z ⟨i.val, by have := i.isLt; omega⟩).1
            (Z ⟨j.val, by have := j.isLt; omega⟩).1) →
        (∀ i : Fin k,
          (alphaBetaOrder α β hαβ).le (X ⟨i.val, by have := i.isLt; omega⟩).1
            (Z ⟨i.val, by have := i.isLt; omega⟩).1) →
        (alphaBetaOrder α β hαβ).le
          (finSum (by omega : 0 < k)
            (fun i : Fin k ↦
              (d (if i.val = 0 then ⟨ivZero, ivZero_mem_ivUnitK⟩
                  else X ⟨i.val - 1, by have := i.isLt; omega⟩)
                (X ⟨i.val, by have := i.isLt; omega⟩)).1))
          (finSum (by omega : 0 < k)
            (fun i : Fin k ↦
              (d (if i.val = 0 then ⟨ivZero, ivZero_mem_ivUnitK⟩
                  else Z ⟨i.val - 1, by have := i.isLt; omega⟩)
                (Z ⟨i.val, by have := i.isLt; omega⟩)).1)) :=
  Iff.rfl

/-- On `ivUnitK`, `DissimAddCond` automatically implies range closure of the dissimilarity-based
Type-II Choquet-like operator into `ivUnitK`. -/
theorem choquetRangeClosed_iv_of_dissimAddCond {n : ℕ} (hn : 0 < n) (α β : unitInterval)
    (hαβ : α ≠ β) (d : ivUnitK → ivUnitK → ivUnitK)
    (hdis : DissimAddCond (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩ d) :
    ChoquetRangeClosed (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩ hn
      (fun x₁ x₂ b₁ _ ↦
        ⟨ivMul (unitInterval.toNNReal b₁) (d x₁ x₂).1,
          ivMul_mem_ivUnitK (unitInterval.toNNReal_le_one _) (d x₁ x₂).2⟩) := by
  let zK : ivUnitK := ⟨ivZero, ivZero_mem_ivUnitK⟩
  refine choquetRangeClosed_iff.mpr fun X μ σ hσ ↦ ?_
  rw [choquetOp_def, mem_ivUnitK_iff, finSum_iv_snd]
  let y : Fin n → ivUnitK := fun i ↦ X (σ i)
  have hy_mono : ∀ i j : Fin n, i ≤ j → (alphaBetaOrder α β hαβ).le (y i).1 (y j).1 :=
    fun i j hij ↦ isAdmissiblePerm_iff.mp hσ hij
  have hprev_eq : ∀ i : Fin n,
      prevVal zK X σ i = if i.val = 0 then zK else y ⟨i.val - 1, by omega⟩ := by
    intro i
    rw [prevVal_def]
    split_ifs <;> rfl
  have hsum_le :
      ∑ i : Fin n,
          (ivMul (unitInterval.toNNReal (μ (upperSet σ i))) (d (y i) (prevVal zK X σ i)).1).snd ≤
        ∑ i : Fin n,
          (d (y i) (if i.val = 0 then zK else y ⟨i.val - 1, by omega⟩)).1.snd := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ivMul_snd, hprev_eq i]
    have hc : unitInterval.toNNReal (μ (upperSet σ i)) ≤ 1 :=
      unitInterval.toNNReal_le_one (μ (upperSet σ i))
    calc unitInterval.toNNReal (μ (upperSet σ i)) *
          (d (y i) (if i.val = 0 then zK else y ⟨i.val - 1, by omega⟩)).1.snd
        ≤ 1 * (d (y i) (if i.val = 0 then zK else y ⟨i.val - 1, by omega⟩)).1.snd := by gcongr
      _ = (d (y i) (if i.val = 0 then zK else y ⟨i.val - 1, by omega⟩)).1.snd := one_mul _
  have htel := finSum_dissim_telescope hdis hn y hy_mono
  have htel_snd :
      ∑ i : Fin n, (d (y i) (if i.val = 0 then zK else y ⟨i.val - 1, by omega⟩)).1.snd =
        (d (y ⟨n - 1, by omega⟩) zK).1.snd := by
    rw [← finSum_iv_snd hn, htel]
  exact hsum_le.trans (htel_snd.trans_le (mem_ivUnitK_iff.mp (d (y ⟨n - 1, by omega⟩) zK).2))

/-- Corollary 4.14 (`cor:4.14`), `(a) ↔ (b)`: for `3 ≤ n`, the Type-II Choquet-like operator on
`ivUnitK` with `G(x₁, x₂, b) = b ⊙_iv d(x₁, x₂)` is an `n`-ary IV aggregation function w.r.t.
`alphaBetaOrder α β hαβ` if and only if `d` satisfies `DissimAddCond`. -/
theorem cor_4_14_a_iff_b {n : ℕ} (hn : 3 ≤ n) (α β : unitInterval) (hαβ : α ≠ β)
    (d : ivUnitK → ivUnitK → ivUnitK)
    (hd : IsDissimilarityFun (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ d) :
    IsChoquetAggregation (alphaBetaOrder α β hαβ)
        ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦
          ⟨ivMul (unitInterval.toNNReal b₁) (d x₁ x₂).1,
            ivMul_mem_ivUnitK (unitInterval.toNNReal_le_one _) (d x₁ x₂).2⟩) ↔
      DissimAddCond (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩ d := by
  rw [isChoquetAggregation_II_dissim_iff isBoundedSubset_ivUnitK
    (isAdmissibleOrder_alphaBetaOrder α β hαβ)
    (isStrictOrderCompatAdd_alphaBetaOrder α β hαβ)
    (fun x ↦ ivZero_add x.1) hn (fun c x ↦ ivMul c x.1)
    (fun c x ↦ ivMul_mem_ivUnitK (unitInterval.toNNReal_le_one c) x.2)
    isMulOp_ivMul isMulLeftDistrib_ivMul (isOrderCompatMul_alphaBetaOrder_ivMul α β hαβ)
    (condC1_alphaBetaOrder_ivMul α β hαβ) d hd]
  exact ⟨fun h ↦ h.1, fun hdis ↦ ⟨hdis, choquetRangeClosed_iv_of_dissimAddCond (by omega) α β hαβ
    d hdis⟩⟩

/-- Corollary 4.14 (`cor:4.14`), `(b) ↔ (c)`: for `3 ≤ n` and any IV dissimilarity function `d`
with respect to `alphaBetaOrder α β hαβ`, `DissimAddCond` is equivalent to `TakacMonoCond`. -/
theorem cor_4_14_b_iff_c {n : ℕ} (hn : 3 ≤ n) (α β : unitInterval) (hαβ : α ≠ β)
    (d : ivUnitK → ivUnitK → ivUnitK)
    (hd : IsDissimilarityFun (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ d) :
    DissimAddCond (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩ d ↔
      TakacMonoCond α β hαβ n d := by
  let zK : ivUnitK := ⟨ivZero, ivZero_mem_ivUnitK⟩
  let leA := alphaBetaOrder α β hαβ
  have hdsym := (isDissimilarityFun_iff.mp hd).1
  have hddiag := (isDissimilarityFun_iff.mp hd).2.2.1
  have hdmono := (isDissimilarityFun_iff.mp hd).2.2.2
  have hz_le : ∀ u : ivUnitK, leA.le zK.1 u.1 :=
    fun u ↦ (isBoundedSubset_ivUnitK.le_admissible (isAdmissibleOrder_alphaBetaOrder α β hαβ)
      u.2).1
  constructor
  · intro hdis
    refine takacMonoCond_iff.mpr fun k hk1 hkn X Z hX hZ hXZ ↦ ?_
    let yX : Fin k → ivUnitK := fun i ↦ X ⟨i.val, by have := i.isLt; omega⟩
    let yZ : Fin k → ivUnitK := fun i ↦ Z ⟨i.val, by have := i.isLt; omega⟩
    have hcongrX :
        finSum (by omega : 0 < k)
          (fun i : Fin k ↦
            (d (if i.val = 0 then zK else X ⟨i.val - 1, by have := i.isLt; omega⟩)
              (X ⟨i.val, by have := i.isLt; omega⟩)).1) =
        finSum (by omega : 0 < k)
          (fun i : Fin k ↦
            (d (yX i) (if i.val = 0 then zK else yX ⟨i.val - 1, by omega⟩)).1) :=
      finSum_congr (by omega) fun i ↦ by rw [hdsym]
    have hcongrZ :
        finSum (by omega : 0 < k)
          (fun i : Fin k ↦
            (d (if i.val = 0 then zK else Z ⟨i.val - 1, by have := i.isLt; omega⟩)
              (Z ⟨i.val, by have := i.isLt; omega⟩)).1) =
        finSum (by omega : 0 < k)
          (fun i : Fin k ↦
            (d (yZ i) (if i.val = 0 then zK else yZ ⟨i.val - 1, by omega⟩)).1) :=
      finSum_congr (by omega) fun i ↦ by rw [hdsym]
    rw [hcongrX, hcongrZ, finSum_dissim_telescope hdis (by omega) yX hX,
      finSum_dissim_telescope hdis (by omega) yZ hZ]
    have hlast_le : leA.le (yX ⟨k - 1, by omega⟩).1 (yZ ⟨k - 1, by omega⟩).1 :=
      hXZ ⟨k - 1, by omega⟩
    have hm := (hdmono (hz_le (yX ⟨k - 1, by omega⟩)) hlast_le).1
    rwa [hdsym zK (yX ⟨k - 1, by omega⟩), hdsym zK (yZ ⟨k - 1, by omega⟩)] at hm
  · intro hc
    refine dissimAddCond_iff.mpr fun x₁ x₂ hx12 ↦ ?_
    have hc' := takacMonoCond_iff.mp hc 2 (by decide) (by omega)
    let X₁ : Fin n → ivUnitK := fun i ↦ if i.val = 0 then x₁ else x₂
    let Z₁ : Fin n → ivUnitK := fun _ ↦ x₂
    have hX₁ : ∀ i j : Fin 2, i ≤ j →
        leA.le (X₁ ⟨i.val, by have := i.isLt; omega⟩).1
          (X₁ ⟨j.val, by have := j.isLt; omega⟩).1 := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [X₁]
      split_ifs
      all_goals first | exact leA.le_refl _ | exact hx12 | omega
    have hZ₁ : ∀ i j : Fin 2, i ≤ j →
        leA.le (Z₁ ⟨i.val, by have := i.isLt; omega⟩).1
          (Z₁ ⟨j.val, by have := j.isLt; omega⟩).1 :=
      fun _ _ _ ↦ leA.le_refl _
    have hXZ₁ : ∀ i : Fin 2,
        leA.le (X₁ ⟨i.val, by have := i.isLt; omega⟩).1
          (Z₁ ⟨i.val, by have := i.isLt; omega⟩).1 := by
      intro i
      dsimp only [X₁, Z₁]
      split_ifs
      · exact hx12
      · exact leA.le_refl _
    have hle1 := hc' X₁ Z₁ hX₁ hZ₁ hXZ₁
    rw [finSum_two, finSum_two] at hle1
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Nat.sub_self, X₁, Z₁] at hle1
    rw [hdsym zK x₁, hdsym x₁ x₂, hdsym zK x₂, hddiag x₂] at hle1
    have hle1' : leA.le ((d x₁ zK).1 + (d x₂ x₁).1) (d x₂ zK).1 := by
      simpa [zK] using hle1
    let X₂ : Fin n → ivUnitK := fun i ↦ if i.val = 0 then zK else x₂
    have hX₂ : ∀ i j : Fin 2, i ≤ j →
        leA.le (X₂ ⟨i.val, by have := i.isLt; omega⟩).1
          (X₂ ⟨j.val, by have := j.isLt; omega⟩).1 := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [X₂]
      split_ifs
      all_goals first | exact leA.le_refl _ | exact hz_le x₂ | omega
    have hXZ₂ : ∀ i : Fin 2,
        leA.le (X₂ ⟨i.val, by have := i.isLt; omega⟩).1
          (X₁ ⟨i.val, by have := i.isLt; omega⟩).1 := by
      intro i
      dsimp only [X₂, X₁]
      split_ifs
      · exact hz_le x₁
      · exact leA.le_refl _
    have hle2 := hc' X₂ X₁ hX₂ hX₁ hXZ₂
    rw [finSum_two, finSum_two] at hle2
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Nat.sub_self, X₂, X₁] at hle2
    rw [hddiag zK, hdsym zK x₂, hdsym zK x₁, hdsym x₁ x₂] at hle2
    have hle2' : leA.le (d x₂ zK).1 ((d x₁ zK).1 + (d x₂ x₁).1) := by
      simpa [zK] using hle2
    exact leA.le_antisymm _ _ hle1' hle2'

/-- Corollary 4.14 (`cor:4.14`), `(a) ↔ (c)`: for `3 ≤ n` and any IV dissimilarity function `d`
with respect to `alphaBetaOrder α β hαβ`, `IsChoquetAggregation` holds if and only if `d`
satisfies `TakacMonoCond`. -/
theorem cor_4_14_a_iff_c {n : ℕ} (hn : 3 ≤ n) (α β : unitInterval) (hαβ : α ≠ β)
    (d : ivUnitK → ivUnitK → ivUnitK)
    (hd : IsDissimilarityFun (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ d) :
    IsChoquetAggregation (alphaBetaOrder α β hαβ)
        ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦
          ⟨ivMul (unitInterval.toNNReal b₁) (d x₁ x₂).1,
            ivMul_mem_ivUnitK (unitInterval.toNNReal_le_one _) (d x₁ x₂).2⟩) ↔
      TakacMonoCond α β hαβ n d :=
  (cor_4_14_a_iff_b hn α β hαβ d hd).trans (cor_4_14_b_iff_c hn α β hαβ d hd)

end Section421

section AppendixC

/-- Width `w([x^l, x^u]) = x^u - x^l` of an interval in `ivUnitK` (Appendix C). -/
def ivWidth (x : ivUnitK) : ℝ := (x.1.snd : ℝ) - (x.1.fst : ℝ)

/-- Evaluation formula for `ivWidth`. -/
@[simp, grind =]
lemma ivWidth_apply (x : ivUnitK) : ivWidth x = (x.1.snd : ℝ) - (x.1.fst : ℝ) := by
  rfl

/-- Every interval in `ivUnitK` has nonnegative width. -/
lemma ivWidth_nonneg (x : ivUnitK) : 0 ≤ ivWidth x :=
  sub_nonneg.mpr (NNReal.coe_le_coe.mpr x.1.fst_le_snd)

/-- Every interval in `ivUnitK` has width at most `1`. -/
lemma ivWidth_le_one (x : ivUnitK) : ivWidth x ≤ 1 := by
  rw [ivWidth_apply]
  have h0 : 0 ≤ (x.1.fst : ℝ) := x.1.fst.coe_nonneg
  have h1 : (x.1.snd : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (mem_ivUnitK_iff.mp x.2)
  linarith

/-- Any degenerate interval `[a, a]` in `ivUnitK` has width `0`. -/
lemma ivWidth_pure (a : NNReal) (ha : NonemptyInterval.pure a ∈ ivUnitK) :
    ivWidth ⟨NonemptyInterval.pure a, ha⟩ = 0 := by
  simp [ivWidth_apply]

/-- Difference identity `K_β(x) - K_α(x) = (β - α) w(x)` for any `x ∈ ivUnitK`. -/
lemma kAlpha_sub_kAlpha (β α : unitInterval) (x : ivUnitK) :
    kAlpha β x.1 - kAlpha α x.1 = ((β : ℝ) - (α : ℝ)) * ivWidth x := by
  rw [kAlpha_apply, kAlpha_apply, ivWidth_apply]
  ring

/-- Maximum admissible width `(t / α) ∧ ((1 - t) / (1 - α))` among intervals in `ivUnitK` with
`K_α`-value equal to `t` (Appendix C, denominator of `(dis:0)`). -/
noncomputable def maxWidthAt (α : unitInterval) (t : ℝ) : ℝ :=
  min (t / (α : ℝ)) ((1 - t) / (1 - (α : ℝ)))

/-- Definitional equality for `maxWidthAt`. -/
lemma maxWidthAt_def (α : unitInterval) (t : ℝ) :
    maxWidthAt α t = min (t / (α : ℝ)) ((1 - t) / (1 - (α : ℝ))) := by
  rfl

/-- `maxWidthAt α t` is nonnegative whenever `0 ≤ t ≤ 1`. -/
lemma maxWidthAt_nonneg (α : unitInterval) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ maxWidthAt α t :=
  le_min (div_nonneg ht0 α.2.1) (div_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr α.2.2))

/-- `maxWidthAt α t` is strictly positive when `0 < α < 1` and `0 < t < 1`. -/
lemma maxWidthAt_pos {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : 0 < maxWidthAt α t :=
  lt_min (div_pos ht0 hα0) (div_pos (sub_pos.mpr ht1) (sub_pos.mpr hα1))

/-- Characterization of which branch achieves `maxWidthAt α t` for `0 < α < 1`
(Appendix C, equation `(tak:5)`). -/
lemma maxWidthAt_eq_left_iff {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (t : ℝ) : maxWidthAt α t = t / (α : ℝ) ↔ t ≤ (α : ℝ) := by
  rw [maxWidthAt_def, min_eq_left_iff, div_le_div_iff₀ hα0 (sub_pos.mpr hα1)]
  constructor <;> intro h <;> linarith

/-- Right-branch evaluation of `maxWidthAt α t` when `α ≤ t` and `0 < α < 1`. -/
lemma maxWidthAt_eq_right_of_le {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {t : ℝ} (ht : (α : ℝ) ≤ t) : maxWidthAt α t = (1 - t) / (1 - (α : ℝ)) := by
  rw [maxWidthAt_def, min_eq_right_iff, div_le_div_iff₀ (sub_pos.mpr hα1) hα0]
  linarith

/-- Sharp upper bound `w(x) ≤ maxWidthAt α (K_α(x))` for every `x ∈ ivUnitK` and `0 < α < 1`. -/
lemma ivWidth_le_maxWidthAt {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : ivUnitK) : ivWidth x ≤ maxWidthAt α (kAlpha α x.1) := by
  rw [maxWidthAt_def, ivWidth_apply, kAlpha_apply]
  have hl0 : 0 ≤ (x.1.fst : ℝ) := x.1.fst.coe_nonneg
  have hu1 : (x.1.snd : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (mem_ivUnitK_iff.mp x.2)
  refine le_min ?_ ?_
  · rw [le_div_iff₀ hα0]
    nlinarith
  · rw [le_div_iff₀ (sub_pos.mpr hα1)]
    nlinarith

/-- Relative width `λ_α(x) = w(x) / maxWidthAt α (K_α(x))` with Lean's `0 / 0 = 0` matching the
convention of equation `(dis:0)` in Appendix C. -/
noncomputable def lambdaAlpha (α : unitInterval) (x : ivUnitK) : ℝ :=
  ivWidth x / maxWidthAt α (kAlpha α x.1)

/-- Definitional equality for `lambdaAlpha`. -/
lemma lambdaAlpha_def (α : unitInterval) (x : ivUnitK) :
    lambdaAlpha α x = ivWidth x / maxWidthAt α (kAlpha α x.1) := by
  rfl

/-- `lambdaAlpha α` vanishes on `ivZero`. -/
lemma lambdaAlpha_ivZero (α : unitInterval) :
    lambdaAlpha α ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 := by
  simp [lambdaAlpha_def]

/-- `K_α` packaged as a `unitInterval`-valued functional on `ivUnitK`. -/
def kAlphaUnit (α : unitInterval) (x : ivUnitK) : unitInterval :=
  ⟨kAlpha α x.1, kAlpha_mem_unitInterval α x.2⟩

/-- Real coercion of `kAlphaUnit`. -/
@[simp, grind =]
lemma coe_kAlphaUnit (α : unitInterval) (x : ivUnitK) :
    (kAlphaUnit α x : ℝ) = kAlpha α x.1 := by
  rfl

/-- `lambdaAlpha` packaged as a `unitInterval`-valued functional on `ivUnitK` for `0 < α < 1`. -/
noncomputable def lambdaAlphaUnit (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : ivUnitK) : unitInterval :=
  ⟨lambdaAlpha α x, by
    have hk := kAlpha_mem_unitInterval α x.2
    have hm := maxWidthAt_nonneg α hk.1 hk.2
    exact ⟨div_nonneg (ivWidth_nonneg x) hm,
      div_le_one_of_le₀ (ivWidth_le_maxWidthAt hα0 hα1 x) hm⟩⟩

/-- Real coercion of `lambdaAlphaUnit`. -/
@[simp, grind =]
lemma coe_lambdaAlphaUnit (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : ivUnitK) : (lambdaAlphaUnit α hα0 hα1 x : ℝ) = lambdaAlpha α x := by
  rfl

/-- A real dissimilarity function `δ : [0, 1]² → [0, 1]` that is strictly monotone away from the
diagonal: `x ≤ y < z → δ(x, y) < δ(x, z)` and `x < y ≤ z → δ(y, z) < δ(x, z)`
(Appendix C, Proposition 5.2 / `prop:takac`). -/
def IsStrictlyMonotoneRealDissim (δ : unitInterval → unitInterval → unitInterval) : Prop :=
  IsDissimilarityFun (inferInstance : LinearOrder ℝ) (0 : unitInterval) (1 : unitInterval) δ ∧
    (∀ ⦃x y z : unitInterval⦄, x ≤ y → y < z → δ x y < δ x z) ∧
    (∀ ⦃x y z : unitInterval⦄, x < y → y ≤ z → δ y z < δ x z)

/-- Definitional unfolding of `IsStrictlyMonotoneRealDissim`. -/
@[simp, grind =]
lemma isStrictlyMonotoneRealDissim_iff {δ : unitInterval → unitInterval → unitInterval} :
    IsStrictlyMonotoneRealDissim δ ↔
      IsDissimilarityFun (inferInstance : LinearOrder ℝ) (0 : unitInterval) (1 : unitInterval) δ ∧
        (∀ ⦃x y z : unitInterval⦄, x ≤ y → y < z → δ x y < δ x z) ∧
        (∀ ⦃x y z : unitInterval⦄, x < y → y ≤ z → δ y z < δ x z) :=
  Iff.rfl

/-- The interval-valued map `d : ivUnitK → ivUnitK → ivUnitK` constructed from `M` and `δ` via
equation `(tak:1)` in Proposition 5.2 (`prop:takac`). -/
noncomputable def takacMap (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M : unitInterval → unitInterval → unitInterval)
    (δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK) : ivUnitK :=
  let A : ℝ := (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ)
  let m : ℝ := (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ)
  let w : ℝ := m * maxWidthAt α A
  have hA0 : 0 ≤ A := (δ (kAlphaUnit α x) (kAlphaUnit α y)).2.1
  have hA1 : A ≤ 1 := (δ (kAlphaUnit α x) (kAlphaUnit α y)).2.2
  have hm0 : 0 ≤ m := (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y)).2.1
  have hm1 : m ≤ 1 := (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y)).2.2
  have hmax0 : 0 ≤ maxWidthAt α A := maxWidthAt_nonneg α hA0 hA1
  have hw0 : 0 ≤ w := mul_nonneg hm0 hmax0
  have hw_le : w ≤ maxWidthAt α A := mul_le_of_le_one_left hmax0 hm1
  have hl0 : 0 ≤ A - (α : ℝ) * w := by
    have h1 : w ≤ A / (α : ℝ) := hw_le.trans (min_le_left _ _)
    have h2 : (α : ℝ) * w ≤ A := by
      calc (α : ℝ) * w ≤ (α : ℝ) * (A / (α : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hα0.le
        _ = A := mul_div_cancel₀ A hα0.ne'
    linarith
  have hu0 : 0 ≤ A + (1 - (α : ℝ)) * w := by
    have := α.2.2
    nlinarith
  have hlu : (⟨A - (α : ℝ) * w, hl0⟩ : NNReal) ≤ ⟨A + (1 - (α : ℝ)) * w, hu0⟩ :=
    NNReal.coe_le_coe.mp (by
      change A - (α : ℝ) * w ≤ A + (1 - (α : ℝ)) * w
      linarith)
  have hu1 : (⟨A + (1 - (α : ℝ)) * w, hu0⟩ : NNReal) ≤ 1 :=
    NNReal.coe_le_coe.mp (by
      change A + (1 - (α : ℝ)) * w ≤ 1
      have h1 : w ≤ (1 - A) / (1 - (α : ℝ)) := hw_le.trans (min_le_right _ _)
      have h1a : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
      have h2 : (1 - (α : ℝ)) * w ≤ 1 - A := by
        calc (1 - (α : ℝ)) * w ≤ (1 - (α : ℝ)) * ((1 - A) / (1 - (α : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 h1a.le
          _ = 1 - A := mul_div_cancel₀ (1 - A) h1a.ne'
      linarith)
  ⟨⟨(⟨A - (α : ℝ) * w, hl0⟩, ⟨A + (1 - (α : ℝ)) * w, hu0⟩), hlu⟩, mem_ivUnitK_iff.mpr hu1⟩

private lemma takacMap_fst_coe (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK) :
    (((takacMap α hα0 hα1 M δ x y).1.fst : NNReal) : ℝ) =
      (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ) -
        (α : ℝ) * ((M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ) *
          maxWidthAt α (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ)) := by
  rfl

private lemma takacMap_snd_coe (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK) :
    (((takacMap α hα0 hα1 M δ x y).1.snd : NNReal) : ℝ) =
      (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ) +
        (1 - (α : ℝ)) * ((M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ) *
          maxWidthAt α (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ)) := by
  rfl

/-- `K_α` of `takacMap` recovers `δ(K_α(x), K_α(y))` (first equation of Proposition 5.2). -/
lemma kAlpha_takacMap (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK) :
    kAlpha α (takacMap α hα0 hα1 M δ x y).1 =
      (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ) := by
  rw [kAlpha_apply, takacMap_fst_coe, takacMap_snd_coe]
  ring

/-- Width of `takacMap` equals `M(λ_α(x), λ_α(y)) · maxWidthAt α (δ(K_α(x), K_α(y)))`. -/
lemma ivWidth_takacMap (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK) :
    ivWidth (takacMap α hα0 hα1 M δ x y) =
      (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ) *
        maxWidthAt α (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ) := by
  rw [ivWidth_apply, takacMap_fst_coe, takacMap_snd_coe]
  ring

/-- When `0 < δ(K_α(x), K_α(y)) < 1`, `λ_α` of `takacMap` recovers `M(λ_α(x), λ_α(y))`
(second equation of Proposition 5.2). -/
lemma lambdaAlpha_takacMap (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK)
    (h0 : 0 < (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ))
    (h1 : (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ) < 1) :
    lambdaAlpha α (takacMap α hα0 hα1 M δ x y) =
      (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ) := by
  rw [lambdaAlpha_def, ivWidth_takacMap, kAlpha_takacMap]
  exact mul_div_cancel_right₀ _ (maxWidthAt_pos hα0 hα1 h0 h1).ne'

/-- Symmetry of `takacMap` when `M` and `δ` are symmetric. -/
lemma takacMap_symm (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {M δ : unitInterval → unitInterval → unitInterval}
    (hMsym : ∀ u v, M u v = M v u) (hδsym : ∀ u v, δ u v = δ v u) (x y : ivUnitK) :
    takacMap α hα0 hα1 M δ x y = takacMap α hα0 hα1 M δ y x := by
  apply Subtype.ext
  apply NonemptyInterval.toProd_injective
  refine Prod.ext (NNReal.coe_injective ?_) (NNReal.coe_injective ?_)
  · rw [takacMap_fst_coe, takacMap_fst_coe, hMsym, hδsym]
  · rw [takacMap_snd_coe, takacMap_snd_coe, hMsym, hδsym]

/-- Boundary evaluation `takacMap(ivZero, ivOne) = ivOne` when `δ(0, 1) = 1`. -/
lemma takacMap_zero_one (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M : unitInterval → unitInterval → unitInterval)
    {δ : unitInterval → unitInterval → unitInterval} (h01 : δ 0 1 = 1) :
    takacMap α hα0 hα1 M δ ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ =
      ⟨ivOne, ivOne_mem_ivUnitK⟩ := by
  have hk0 : kAlphaUnit α ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 :=
    Subtype.ext (by
      rw [coe_kAlphaUnit]; change kAlpha α ivZero = 0; rw [ivZero_def, kAlpha_pure]; rfl)
  have hk1 : kAlphaUnit α ⟨ivOne, ivOne_mem_ivUnitK⟩ = 1 :=
    Subtype.ext (by
      rw [coe_kAlphaUnit]; change kAlpha α ivOne = 1; rw [ivOne_def, kAlpha_pure]; rfl)
  have hmw1 : maxWidthAt α 1 = 0 := by
    rw [maxWidthAt_eq_right_of_le hα0 hα1 hα1.le]
    simp
  apply Subtype.ext
  apply NonemptyInterval.toProd_injective
  refine Prod.ext (NNReal.coe_injective ?_) (NNReal.coe_injective ?_)
  · rw [takacMap_fst_coe, hk0, hk1, h01, ivOne_fst]
    change (1 : ℝ) - (α : ℝ) * (_ * maxWidthAt α 1) = 1
    rw [hmw1]; ring
  · rw [takacMap_snd_coe, hk0, hk1, h01, ivOne_snd]
    change (1 : ℝ) + (1 - (α : ℝ)) * (_ * maxWidthAt α 1) = 1
    rw [hmw1]; ring

private lemma takacMap_eq_ivZero_of_delta_eq_zero (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (M δ : unitInterval → unitInterval → unitInterval) (x y : ivUnitK)
    (h0 : δ (kAlphaUnit α x) (kAlphaUnit α y) = 0) :
    takacMap α hα0 hα1 M δ x y = ⟨ivZero, ivZero_mem_ivUnitK⟩ := by
  have hmw0 : maxWidthAt α 0 = 0 := by
    rw [(maxWidthAt_eq_left_iff hα0 hα1 0).mpr hα0.le, zero_div]
  apply Subtype.ext
  apply NonemptyInterval.toProd_injective
  refine Prod.ext (NNReal.coe_injective ?_) (NNReal.coe_injective ?_)
  · rw [takacMap_fst_coe, h0, ivZero_fst]
    change (0 : ℝ) - (α : ℝ) * (_ * maxWidthAt α 0) = 0
    rw [hmw0]; ring
  · rw [takacMap_snd_coe, h0, ivZero_snd]
    change (0 : ℝ) + (1 - (α : ℝ)) * (_ * maxWidthAt α 0) = 0
    rw [hmw0]; ring

/-- Diagonal vanishing `takacMap(x, x) = ivZero` when `δ(t, t) = 0` for all `t ∈ [0, 1]`. -/
lemma takacMap_diag (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (M : unitInterval → unitInterval → unitInterval)
    {δ : unitInterval → unitInterval → unitInterval} (hdiag : ∀ t : unitInterval, δ t t = 0)
    (x : ivUnitK) :
    takacMap α hα0 hα1 M δ x x = ⟨ivZero, ivZero_mem_ivUnitK⟩ :=
  takacMap_eq_ivZero_of_delta_eq_zero α hα0 hα1 M δ x x (hdiag (kAlphaUnit α x))

/-- Strict right-monotonicity of `takacMap` when `K_α(y) < K_α(z)` and `x ≤_(α, β) y`. -/
lemma takacMap_mono_right_of_lt (α β : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hαβ : α ≠ β) (M : unitInterval → unitInterval → unitInterval)
    {δ : unitInterval → unitInterval → unitInterval} (hδ : IsStrictlyMonotoneRealDissim δ)
    {x y z : ivUnitK} (hxy : (alphaBetaOrder α β hαβ).le x.1 y.1)
    (hyz : kAlpha α y.1 < kAlpha α z.1) :
    (alphaBetaOrder α β hαβ).lt
      (takacMap α hα0 hα1 M δ x y).1 (takacMap α hα0 hα1 M δ x z).1 := by
  have hkxy : kAlphaUnit α x ≤ kAlphaUnit α y := by
    rw [← Subtype.coe_le_coe, coe_kAlphaUnit, coe_kAlphaUnit]
    rcases (alphaBetaOrder_le_iff hαβ).mp hxy with h | ⟨h, _⟩ <;> linarith
  have hkyz : kAlphaUnit α y < kAlphaUnit α z := by
    rwa [← Subtype.coe_lt_coe, coe_kAlphaUnit, coe_kAlphaUnit]
  have hlt := (isStrictlyMonotoneRealDissim_iff.mp hδ).2.1 hkxy hkyz
  rw [alphaBetaOrder_lt_iff]
  left
  rw [kAlpha_takacMap, kAlpha_takacMap]
  exact Subtype.coe_lt_coe.mpr hlt

/-- Strict left-antitonicity of `takacMap` when `K_α(x) < K_α(y)` and `y ≤_(α, β) z`. -/
lemma takacMap_antitone_left_of_lt (α β : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hαβ : α ≠ β) (M : unitInterval → unitInterval → unitInterval)
    {δ : unitInterval → unitInterval → unitInterval} (hδ : IsStrictlyMonotoneRealDissim δ)
    {x y z : ivUnitK} (hxy : kAlpha α x.1 < kAlpha α y.1)
    (hyz : (alphaBetaOrder α β hαβ).le y.1 z.1) :
    (alphaBetaOrder α β hαβ).lt
      (takacMap α hα0 hα1 M δ y z).1 (takacMap α hα0 hα1 M δ x z).1 := by
  have hkxy : kAlphaUnit α x < kAlphaUnit α y := by
    rwa [← Subtype.coe_lt_coe, coe_kAlphaUnit, coe_kAlphaUnit]
  have hkyz : kAlphaUnit α y ≤ kAlphaUnit α z := by
    rw [← Subtype.coe_le_coe, coe_kAlphaUnit, coe_kAlphaUnit]
    rcases (alphaBetaOrder_le_iff hαβ).mp hyz with h | ⟨h, _⟩ <;> linarith
  have hlt := (isStrictlyMonotoneRealDissim_iff.mp hδ).2.2 hkxy hkyz
  rw [alphaBetaOrder_lt_iff]
  left
  rw [kAlpha_takacMap, kAlpha_takacMap]
  exact Subtype.coe_lt_coe.mpr hlt

/-- Right-monotonicity `takacMap(x, y) ≤_(α, β) takacMap(x, z)` for all `x ≤_(α, β) y ≤_(α, β) z`
when `M` is a binary aggregation function and `δ` is a strictly monotone real dissimilarity. -/
theorem takacMap_mono_right (α β : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hαβ : α ≠ β) {M : unitInterval → unitInterval → unitInterval} (hM : IsBinaryAggregation M)
    {δ : unitInterval → unitInterval → unitInterval} (hδ : IsStrictlyMonotoneRealDissim δ)
    {x y z : ivUnitK} (hxy : (alphaBetaOrder α β hαβ).le x.1 y.1)
    (hyz : (alphaBetaOrder α β hαβ).le y.1 z.1) :
    (alphaBetaOrder α β hαβ).le
      (takacMap α hα0 hα1 M δ x y).1 (takacMap α hα0 hα1 M δ x z).1 := by
  rcases (alphaBetaOrder_le_iff hαβ).mp hyz with hyz_lt | ⟨hyz_eq, hyz_b⟩
  · exact (((alphaBetaOrder α β hαβ).lt_iff_le_not_ge _ _).mp
      (takacMap_mono_right_of_lt α β hα0 hα1 hαβ M hδ hxy hyz_lt)).1
  · have hyz_unit : kAlphaUnit α y = kAlphaUnit α z := Subtype.ext hyz_eq
    rcases (alphaBetaOrder_le_iff hαβ).mp hxy with hxy_lt | ⟨hxy_eq, _⟩
    · by_cases hy1 : kAlpha α y.1 = 1
      · have hmw1 : maxWidthAt α 1 = 0 := by
          rw [maxWidthAt_eq_right_of_le hα0 hα1 hα1.le]; simp
        have hwy : ivWidth y = 0 := le_antisymm
          ((ivWidth_le_maxWidthAt hα0 hα1 y).trans_eq (hy1.symm ▸ hmw1)) (ivWidth_nonneg y)
        have hwz : ivWidth z = 0 := le_antisymm
          ((ivWidth_le_maxWidthAt hα0 hα1 z).trans_eq ((hyz_eq.symm.trans hy1).symm ▸ hmw1))
          (ivWidth_nonneg z)
        have hkb : kAlpha β y.1 = kAlpha β z.1 := by
          have h1 := kAlpha_sub_kAlpha β α y
          have h2 := kAlpha_sub_kAlpha β α z
          rw [hwy, mul_zero] at h1
          rw [hwz, mul_zero] at h2
          linarith
        have heq_yz : y = z := Subtype.ext (eq_of_kAlpha_eq_of_ne hαβ hyz_eq hkb)
        subst heq_yz
        exact (alphaBetaOrder α β hαβ).le_refl _
      · have hy_pos : 0 < kAlpha α y.1 :=
          lt_of_le_of_lt (kAlpha_mem_unitInterval α x.2).1 hxy_lt
        have hy_lt1 : kAlpha α y.1 < 1 :=
          lt_of_le_of_ne (kAlpha_mem_unitInterval α y.2).2 hy1
        have hmpos : 0 < maxWidthAt α (kAlpha α y.1) := maxWidthAt_pos hα0 hα1 hy_pos hy_lt1
        have hD_ineq : ((β : ℝ) - (α : ℝ)) * ivWidth y ≤ ((β : ℝ) - (α : ℝ)) * ivWidth z := by
          have h1 := kAlpha_sub_kAlpha β α y
          have h2 := kAlpha_sub_kAlpha β α z
          linarith
        have hne : (β : ℝ) ≠ (α : ℝ) := Subtype.coe_ne_coe.mpr hαβ.symm
        let A : ℝ := (δ (kAlphaUnit α x) (kAlphaUnit α y) : ℝ)
        have hmwA : 0 ≤ maxWidthAt α A := maxWidthAt_nonneg α
          (δ (kAlphaUnit α x) (kAlphaUnit α y)).2.1
          (δ (kAlphaUnit α x) (kAlphaUnit α y)).2.2
        have hD_out :
            ((β : ℝ) - (α : ℝ)) * ivWidth (takacMap α hα0 hα1 M δ x y) ≤
              ((β : ℝ) - (α : ℝ)) * ivWidth (takacMap α hα0 hα1 M δ x z) := by
          rcases lt_or_gt_of_ne hne with hba | hab
          · have hneg : (β : ℝ) - (α : ℝ) < 0 := sub_neg.mpr hba
            have hzy_w : ivWidth z ≤ ivWidth y := by nlinarith
            have hzy_lam : lambdaAlphaUnit α hα0 hα1 z ≤ lambdaAlphaUnit α hα0 hα1 y := by
              rw [← Subtype.coe_le_coe, coe_lambdaAlphaUnit, coe_lambdaAlphaUnit,
                lambdaAlpha_def, lambdaAlpha_def, ← hyz_eq]
              exact div_le_div_of_nonneg_right hzy_w hmpos.le
            have hM_le :
                (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 z) : ℝ) ≤
                  (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ) :=
              Subtype.coe_le_coe.mpr (hM.mono le_rfl hzy_lam)
            have hw_le : ivWidth (takacMap α hα0 hα1 M δ x z) ≤
                ivWidth (takacMap α hα0 hα1 M δ x y) := by
              rw [ivWidth_takacMap, ivWidth_takacMap, ← hyz_unit]
              exact mul_le_mul_of_nonneg_right hM_le hmwA
            nlinarith
          · have hpos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hab
            have hyz_w : ivWidth y ≤ ivWidth z := by nlinarith
            have hyz_lam : lambdaAlphaUnit α hα0 hα1 y ≤ lambdaAlphaUnit α hα0 hα1 z := by
              rw [← Subtype.coe_le_coe, coe_lambdaAlphaUnit, coe_lambdaAlphaUnit,
                lambdaAlpha_def, lambdaAlpha_def, ← hyz_eq]
              exact div_le_div_of_nonneg_right hyz_w hmpos.le
            have hM_le :
                (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 y) : ℝ) ≤
                  (M (lambdaAlphaUnit α hα0 hα1 x) (lambdaAlphaUnit α hα0 hα1 z) : ℝ) :=
              Subtype.coe_le_coe.mpr (hM.mono le_rfl hyz_lam)
            have hw_le : ivWidth (takacMap α hα0 hα1 M δ x y) ≤
                ivWidth (takacMap α hα0 hα1 M δ x z) := by
              rw [ivWidth_takacMap, ivWidth_takacMap, ← hyz_unit]
              exact mul_le_mul_of_nonneg_right hM_le hmwA
            nlinarith
        rw [alphaBetaOrder_le_iff]
        right
        have hka_eq :
            kAlpha α (takacMap α hα0 hα1 M δ x y).1 =
              kAlpha α (takacMap α hα0 hα1 M δ x z).1 := by
          rw [kAlpha_takacMap, kAlpha_takacMap, hyz_unit]
        refine ⟨hka_eq, ?_⟩
        have hb1 := kAlpha_sub_kAlpha β α (takacMap α hα0 hα1 M δ x y)
        have hb2 := kAlpha_sub_kAlpha β α (takacMap α hα0 hα1 M δ x z)
        linarith
    · have hxy_unit : kAlphaUnit α x = kAlphaUnit α y := Subtype.ext hxy_eq
      have hxz_unit : kAlphaUnit α x = kAlphaUnit α z := hxy_unit.trans hyz_unit
      have hddiag := (isDissimilarityFun_iff.mp (isStrictlyMonotoneRealDissim_iff.mp hδ).1).2.2.1
      have h1 : takacMap α hα0 hα1 M δ x y = ⟨ivZero, ivZero_mem_ivUnitK⟩ :=
        takacMap_eq_ivZero_of_delta_eq_zero α hα0 hα1 M δ x y
          (hxy_unit ▸ hddiag (kAlphaUnit α x))
      have h2 : takacMap α hα0 hα1 M δ x z = ⟨ivZero, ivZero_mem_ivUnitK⟩ :=
        takacMap_eq_ivZero_of_delta_eq_zero α hα0 hα1 M δ x z
          (hxz_unit ▸ hddiag (kAlphaUnit α x))
      rw [h1, h2]
      exact (alphaBetaOrder α β hαβ).le_refl _

/-- Maximal-width test interval in `ivUnitK` with prescribed `K_α`-value `t ∈ [0, 1]`, attaining
`λ_α = 1` for every `t ∈ (0, 1)`. -/
private noncomputable def testInterval (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (t : unitInterval) : ivUnitK :=
  if ht : (t : ℝ) ≤ (α : ℝ) then
    have hu0 : 0 ≤ (t : ℝ) / (α : ℝ) := div_nonneg t.2.1 hα0.le
    have hu1 : (⟨(t : ℝ) / (α : ℝ), hu0⟩ : NNReal) ≤ 1 :=
      NNReal.coe_le_coe.mp ((div_le_one hα0).mpr ht)
    ⟨⟨(0, ⟨(t : ℝ) / (α : ℝ), hu0⟩), zero_le⟩, mem_ivUnitK_iff.mpr hu1⟩
  else
    have hta : (α : ℝ) < (t : ℝ) := lt_of_not_ge ht
    have h1a : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
    have hl0 : 0 ≤ ((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)) :=
      div_nonneg (sub_nonneg.mpr hta.le) h1a.le
    have hl1 : (⟨((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)), hl0⟩ : NNReal) ≤ 1 :=
      NNReal.coe_le_coe.mp ((div_le_one h1a).mpr (by linarith [t.2.2]))
    ⟨⟨(⟨((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)), hl0⟩, 1), hl1⟩, mem_ivUnitK_iff.mpr le_rfl⟩

private lemma kAlpha_testInterval (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (t : unitInterval) : kAlpha α (testInterval α hα0 hα1 t).1 = (t : ℝ) := by
  dsimp only [testInterval]
  split_ifs with ht
  · rw [kAlpha_apply]
    change (1 - (α : ℝ)) * 0 + (α : ℝ) * ((t : ℝ) / (α : ℝ)) = (t : ℝ)
    rw [mul_zero, zero_add, mul_div_cancel₀ (t : ℝ) hα0.ne']
  · rw [kAlpha_apply]
    have h1a : 1 - (α : ℝ) ≠ 0 := (sub_pos.mpr hα1).ne'
    change (1 - (α : ℝ)) * (((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ))) + (α : ℝ) * 1 = (t : ℝ)
    rw [mul_div_cancel₀ _ h1a]
    ring

private lemma kAlphaUnit_testInterval (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (t : unitInterval) :
    kAlphaUnit α (testInterval α hα0 hα1 t) = t :=
  Subtype.ext (kAlpha_testInterval α hα0 hα1 t)

private lemma lambdaAlphaUnit_testInterval (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    lambdaAlphaUnit α hα0 hα1 (testInterval α hα0 hα1 t) = 1 := by
  apply Subtype.ext
  rw [coe_lambdaAlphaUnit, lambdaAlpha_def, kAlpha_testInterval]
  have hw : ivWidth (testInterval α hα0 hα1 t) = maxWidthAt α (t : ℝ) := by
    dsimp only [testInterval]
    split_ifs with ht
    · rw [ivWidth_apply, (maxWidthAt_eq_left_iff hα0 hα1 (t : ℝ)).mpr ht]
      change (t : ℝ) / (α : ℝ) - 0 = (t : ℝ) / (α : ℝ)
      ring
    · have hta : (α : ℝ) ≤ (t : ℝ) := le_of_not_ge ht
      rw [ivWidth_apply, maxWidthAt_eq_right_of_le hα0 hα1 hta]
      have h1a : 1 - (α : ℝ) ≠ 0 := (sub_pos.mpr hα1).ne'
      change (1 : ℝ) - ((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)) = (1 - (t : ℝ)) / (1 - (α : ℝ))
      field_simp
      ring
  rw [hw]
  exact div_self (maxWidthAt_pos hα0 hα1 ht0 ht1).ne'

/-- Appendix C Nonexistence Theorem: for any distinct `α, β ∈ [0, 1]` with `0 < α < 1`, any
symmetric binary aggregation function `M : [0, 1]² → [0, 1]`, and any strictly monotone real
dissimilarity function `δ : [0, 1]² → [0, 1]` satisfying `δ([0, 1], 0) = [0, 1]`, the map
`takacMap α hα0 hα1 M δ` does not satisfy `DissimAddCond` w.r.t. `alphaBetaOrder α β hαβ`. -/
theorem takacMap_not_dissimAddCond (α β : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hαβ : α ≠ β) (M : unitInterval → unitInterval → unitInterval) (hM : IsBinaryAggregation M)
    (hMsym : ∀ u v, M u v = M v u) (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsStrictlyMonotoneRealDissim δ)
    (hsurj : ∀ t : unitInterval, ∃ s : unitInterval, δ s 0 = t) :
    ¬ DissimAddCond (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩
        (takacMap α hα0 hα1 M δ) := by
  intro hdis
  let zK : ivUnitK := ⟨ivZero, ivZero_mem_ivUnitK⟩
  let d := takacMap α hα0 hα1 M δ
  have hδsym := (isDissimilarityFun_iff.mp (isStrictlyMonotoneRealDissim_iff.mp hδ).1).1
  have hδ01 := (isDissimilarityFun_iff.mp (isStrictlyMonotoneRealDissim_iff.mp hδ).1).2.1
  have hδdiag := (isDissimilarityFun_iff.mp (isStrictlyMonotoneRealDissim_iff.mp hδ).1).2.2.1
  have hδstrict_r := (isStrictlyMonotoneRealDissim_iff.mp hδ).2.1
  have hstrict0 : StrictMono (fun s : unitInterval ↦ δ s 0) := by
    intro u v huv
    dsimp only
    rw [hδsym u 0, hδsym v 0]
    exact hδstrict_r (unitInterval.nonneg u) huv
  have hδ_zero : δ 0 0 = 0 := hδdiag 0
  have hδ_one : δ 1 0 = 1 := by rw [hδsym 1 0]; exact hδ01
  have hk_zK : kAlphaUnit α zK = 0 :=
    Subtype.ext (by
      rw [coe_kAlphaUnit]
      change kAlpha α ivZero = 0
      rw [ivZero_def, kAlpha_pure]; rfl)
  have hlam_zK : lambdaAlphaUnit α hα0 hα1 zK = 0 :=
    Subtype.ext (lambdaAlpha_ivZero α)
  have hmaster : ∀ {y₁ y₂ : unitInterval},
      0 < (y₁ : ℝ) → (y₁ : ℝ) < (y₂ : ℝ) → (y₂ : ℝ) < 1 →
      (M 1 0 : ℝ) * maxWidthAt α (y₂ : ℝ) =
        (M 1 0 : ℝ) * maxWidthAt α (y₁ : ℝ) + maxWidthAt α ((y₂ : ℝ) - (y₁ : ℝ)) := by
    intro y₁ y₂ hy1_pos hy12 hy2_lt1
    obtain ⟨s₁, hs₁⟩ := hsurj y₁
    obtain ⟨s₂, hs₂⟩ := hsurj y₂
    have hs1_pos : 0 < (s₁ : ℝ) := by
      by_contra hle
      have hs10 : s₁ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) s₁.2.1)
      rw [hs10, hδ_zero] at hs₁
      exact hy1_pos.ne (congrArg Subtype.val hs₁)
    have hs2_lt1 : (s₂ : ℝ) < 1 := by
      by_contra hge
      have hs21 : s₂ = 1 := Subtype.ext (le_antisymm s₂.2.2 (not_lt.mp hge))
      rw [hs21, hδ_one] at hs₂
      exact hy2_lt1.ne' (congrArg Subtype.val hs₂)
    have hs12 : s₁ < s₂ := by
      by_contra hge
      have hle : δ s₂ 0 ≤ δ s₁ 0 := hstrict0.monotone (not_lt.mp hge)
      rw [hs₁, hs₂] at hle
      exact (not_le_of_gt hy12) (Subtype.coe_le_coe.mpr hle)
    have hs1_lt1 : (s₁ : ℝ) < 1 := lt_trans (Subtype.coe_lt_coe.mpr hs12) hs2_lt1
    have hs2_pos : 0 < (s₂ : ℝ) := lt_trans hs1_pos (Subtype.coe_lt_coe.mpr hs12)
    let x₁ := testInterval α hα0 hα1 s₁
    let x₂ := testInterval α hα0 hα1 s₂
    have hx12 : (alphaBetaOrder α β hαβ).le x₁.1 x₂.1 := by
      rw [alphaBetaOrder_le_iff]
      left
      rw [kAlpha_testInterval, kAlpha_testInterval]
      exact Subtype.coe_lt_coe.mpr hs12
    have hsum : (d x₁ zK).1 + (d x₁ x₂).1 = (d x₂ zK).1 := by
      have h := hdis x₁ x₂ hx12
      rwa [takacMap_symm α hα0 hα1 hMsym hδsym x₂ x₁] at h
    have hA_eq : (δ s₁ s₂ : ℝ) = (y₂ : ℝ) - (y₁ : ℝ) := by
      have hk := congrArg (kAlpha α) hsum
      rw [kAlpha_add, kAlpha_takacMap, kAlpha_takacMap, kAlpha_takacMap,
        kAlphaUnit_testInterval, kAlphaUnit_testInterval, hk_zK, hs₁, hs₂] at hk
      linarith
    have hw_eq : ivWidth (d x₁ zK) + ivWidth (d x₁ x₂) = ivWidth (d x₂ zK) := by
      have hf := congrArg (fun u : NonemptyInterval NNReal ↦ (u.fst : ℝ)) hsum
      have hs := congrArg (fun u : NonemptyInterval NNReal ↦ (u.snd : ℝ)) hsum
      simp only [NonemptyInterval.fst_add, NonemptyInterval.snd_add, NNReal.coe_add] at hf hs
      rw [ivWidth_apply, ivWidth_apply, ivWidth_apply]
      linarith
    rw [ivWidth_takacMap, ivWidth_takacMap, ivWidth_takacMap,
      kAlphaUnit_testInterval, kAlphaUnit_testInterval, hk_zK,
      lambdaAlphaUnit_testInterval α hα0 hα1 hs1_pos hs1_lt1,
      lambdaAlphaUnit_testInterval α hα0 hα1 hs2_pos hs2_lt1,
      hlam_zK, hs₁, hs₂, hA_eq, hM.map_one_one] at hw_eq
    change (M 1 0 : ℝ) * maxWidthAt α (y₁ : ℝ) +
        (1 : ℝ) * maxWidthAt α ((y₂ : ℝ) - (y₁ : ℝ)) =
      (M 1 0 : ℝ) * maxWidthAt α (y₂ : ℝ) at hw_eq
    linarith
  let halfAlpha : unitInterval := ⟨(α : ℝ) / 2, ⟨by linarith, by linarith⟩⟩
  have hM10 : (M 1 0 : ℝ) = 1 := by
    have hstep1 := hmaster (y₁ := halfAlpha) (y₂ := α)
      (by change 0 < (α : ℝ) / 2; linarith)
      (by change (α : ℝ) / 2 < (α : ℝ); linarith) hα1
    have hmw1 : maxWidthAt α (halfAlpha : ℝ) = 1 / 2 := by
      change maxWidthAt α ((α : ℝ) / 2) = 1 / 2
      rw [(maxWidthAt_eq_left_iff hα0 hα1 ((α : ℝ) / 2)).mpr (by linarith)]
      field_simp
    have hmw2 : maxWidthAt α (α : ℝ) = 1 := by
      rw [(maxWidthAt_eq_left_iff hα0 hα1 (α : ℝ)).mpr le_rfl, div_self hα0.ne']
    have hdiff : (α : ℝ) - (halfAlpha : ℝ) = (halfAlpha : ℝ) := by
      change (α : ℝ) - (α : ℝ) / 2 = (α : ℝ) / 2; ring
    rw [hdiff, hmw1, hmw2] at hstep1
    linarith
  let midAlphaOne : unitInterval := ⟨((α : ℝ) + 1) / 2, ⟨by linarith, by linarith⟩⟩
  have hstep2 := hmaster (y₁ := halfAlpha) (y₂ := midAlphaOne)
    (by change 0 < (α : ℝ) / 2; linarith)
    (by change (α : ℝ) / 2 < ((α : ℝ) + 1) / 2; linarith)
    (by change ((α : ℝ) + 1) / 2 < 1; linarith)
  have hmw1 : maxWidthAt α (halfAlpha : ℝ) = 1 / 2 := by
    change maxWidthAt α ((α : ℝ) / 2) = 1 / 2
    rw [(maxWidthAt_eq_left_iff hα0 hα1 ((α : ℝ) / 2)).mpr (by linarith)]
    field_simp
  have hmw2 : maxWidthAt α (midAlphaOne : ℝ) = 1 / 2 := by
    change maxWidthAt α (((α : ℝ) + 1) / 2) = 1 / 2
    rw [maxWidthAt_eq_right_of_le hα0 hα1 (by linarith)]
    have h1a : 1 - (α : ℝ) ≠ 0 := (sub_pos.mpr hα1).ne'
    field_simp
    ring
  have hdiff2 : (midAlphaOne : ℝ) - (halfAlpha : ℝ) = 1 / 2 := by
    change ((α : ℝ) + 1) / 2 - (α : ℝ) / 2 = 1 / 2
    ring
  have hmwhalf : 0 < maxWidthAt α (1 / 2) :=
    maxWidthAt_pos hα0 hα1 (by positivity) (by linarith)
  rw [hM10, hdiff2, hmw1, hmw2] at hstep2
  linarith

end AppendixC

end Papers.arxiv_2404_07994

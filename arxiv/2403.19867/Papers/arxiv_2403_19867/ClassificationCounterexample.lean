module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19867.Classification
public import Papers.arxiv_2403_19867.Concentration
public import Papers.arxiv_2403_19867.Defs
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Linear `1 / ε` Sampling in Algorithm 4 and 1-Round MPC Classification

This module formalizes the counterexamples to Algorithm 4 (`main.tex:672–747`) with
`p = C log N / (ε m)` and to 1-round uniform sampling at `p = C log N / √m` in MPC Theorem 11 (1)
(`main.tex:912–923`):

- `alg4_linear_eps_counterexample`: for every `N ≥ 3` and every `C > 0`, constructs a dataset
  `(x, y)` on `{1, 2, 3} ⊆ [1, N]` with `ε ∈ (0, 1 / 24]` and `p = C log N / (ε m)` such that
  with constant probability at least `729 / 4194304`, split `j = 2` appears in the sample and is
  the strict unique minimizer of `alg4SampledLoss` across all `j ∈ [1, N]` while incurring true
  loss `classLoss x y 2 = classOpt N x y + 4 * ε > classOpt N x y + ε`.
- `alg4_linear_eps_fails_high_prob`: for every `N ≥ 6000` and every `C > 0`, concludes that
  Algorithm 4 with `p = C log N / (ε m)` fails to attain the claimed `1 - 1 / N` success
  probability.
- `mpc_classification_one_round_sampling_counterexample`: for every `N ≥ 3` and every `C > 0`,
  constructs a square stream length `m = (12 * R) ^ 2` with `p = C log N / √m` where 1-round
  uniform sampling selects `j = 2` with probability at least `729 / 4194304` while incurring true
  loss `classOpt N x y + 48 / √m > classOpt N x y + 1 / √m`.
-/

public section

namespace Papers.arxiv_2403_19867

open scoped unitInterval
open Finset
open Cslib.Probability.PMF

/-! ### Counterexamples to linear `1 / ε` sampling (`main.tex:672–747`, `912–923`) -/

private theorem bernoulliSamplePMF_sum_eq_one (n : ℕ) (p : I) :
    ∑ ω : Fin n → Bool, (bernoulliSamplePMF n p ω).toReal = 1 := by
  have h1 := toOuterMeasure_apply_toReal (bernoulliSamplePMF n p) (Set.univ : Set (Fin n → Bool))
  have huniv : ((bernoulliSamplePMF n p).toOuterMeasure Set.univ).toReal = 1 := by
    have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF n p) (∅ : Set (Fin n → Bool))
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add, Set.compl_empty] at hcomp
    exact hcomp
  rw [huniv] at h1
  simpa using h1.symm

/-- Expected value of `sampleCount Finset.univ` under `bernoulliSamplePMF n p` is `n * p`. -/
private theorem expected_totalSampled (n : ℕ) (p : I) :
    ∑ ω : Fin n → Bool, (bernoulliSamplePMF n p ω).toReal * (totalSampled ω : ℝ) =
      (n : ℝ) * (p : ℝ) := by
  have hsum : ∀ ω : Fin n → Bool,
      (totalSampled ω : ℝ) = ∑ i : Fin n, if ω i = true then (1 : ℝ) else 0 := by
    intro ω
    rw [totalSampled_eq_sampleCount, sampleCount_eq_card]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord (i : Fin n) :
      ∑ ω : Fin n → Bool,
        (bernoulliSamplePMF n p ω).toReal * (if ω i = true then (1 : ℝ) else 0) = (p : ℝ) := by
    have h2 : ∑ ω : Fin n → Bool,
          (bernoulliSamplePMF n p ω).toReal * (if ω i = true then (1 : ℝ) else 0) =
        ((bernoulliSamplePMF n p).toOuterMeasure {ω | ω i = true}).toReal := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ω i = true <;> simp [h]
    rw [h2]
    have heval : (bernoulliSamplePMF n p).toOuterMeasure {ω | ω i = true} =
        Cslib.Probability.PMF.coin p true := by
      have hpre : {ω : Fin n → Bool | ω i = true} = (fun ω => ω i) ⁻¹' {true} := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, bernoulliSamplePMF_map_eval,
        PMF.toOuterMeasure_apply_singleton]
    rw [heval]
    simp [Cslib.Probability.PMF.coin_apply, p.2.1]
  simp_rw [hcoord]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Markov's inequality for `totalSampled` under `bernoulliSamplePMF n p`: for `t > 0`,
`P(totalSampled ω ≤ t) ≥ 1 - (n * p) / t`. -/
private theorem bernoulliSamplePMF_totalSampled_le_prob (n : ℕ) (p : I) {t : ℝ} (ht : 0 < t) :
    1 - (n : ℝ) * (p : ℝ) / t ≤
      ((bernoulliSamplePMF n p).toOuterMeasure {ω | (totalSampled ω : ℝ) ≤ t}).toReal := by
  set Egt : Set (Fin n → Bool) := {ω | t < (totalSampled ω : ℝ)}
  have hmarkov : t * ((bernoulliSamplePMF n p).toOuterMeasure Egt).toReal ≤ (n : ℝ) * (p : ℝ) := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum, ← expected_totalSampled n p]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ω ∈ Egt
    · rw [ite_eq_left h]
      have hlt : t < (totalSampled ω : ℝ) := h
      exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg |> fun h' => by linarith
    · rw [ite_eq_right h, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hle : ((bernoulliSamplePMF n p).toOuterMeasure Egt).toReal ≤ (n : ℝ) * (p : ℝ) / t :=
    (le_div_iff₀' ht).mpr hmarkov
  have hcomp_eq : Egtᶜ = {ω | (totalSampled ω : ℝ) ≤ t} := by
    ext ω; simp [Egt, not_lt]
  have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF n p) Egt
  rw [hcomp_eq] at hcomp
  linarith

/-- Symmetry of `symmBinomDiff`: `P(symmBinomDiff ω ≤ -t) = P(t ≤ symmBinomDiff ω)`. -/
private theorem symmBinomDiff_neg_prob_eq (n : ℕ) (p : I) (t : ℝ) :
    ((bernoulliPairPMF n p).toOuterMeasure {ω | symmBinomDiff ω ≤ -t}).toReal =
      ((bernoulliPairPMF n p).toOuterMeasure {ω | t ≤ symmBinomDiff ω}).toReal := by
  let swap : (Fin n → Bool × Bool) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun ω i => ((ω i).2, (ω i).1)
      invFun := fun ω i => ((ω i).2, (ω i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpmf (ω : Fin n → Bool × Bool) :
      (bernoulliPairPMF n p (swap ω)).toReal = (bernoulliPairPMF n p ω).toReal := by
    rw [bernoulliPairPMF_apply, bernoulliPairPMF_apply, ENNReal.toReal_prod,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [swap, mul_comm]
  have hdiff (ω : Fin n → Bool × Bool) : symmBinomDiff (swap ω) = -symmBinomDiff ω := by
    rw [symmBinomDiff_eq_sub, symmBinomDiff_eq_sub]
    simp only [swap, Equiv.coe_fn_mk]
    ring
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  refine Fintype.sum_equiv swap _ _ fun ω => ?_
  rw [hpmf]
  have hiff : symmBinomDiff ω ≤ -t ↔ t ≤ symmBinomDiff (swap ω) := by
    rw [hdiff]; constructor <;> intro h <;> linarith
  by_cases h : symmBinomDiff ω ≤ -t
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Block-product factorization of `bernoulliSamplePMF`: partitioning `Fin m` via an equivalence
into 5 independent blocks `(Fin n1 → Bool × Bool) × (Fin k1 → Bool) × (Fin n2 → Bool × Bool) ×
(Fin k2 → Bool) × (Fin n3 → Bool × Bool)` factors the probability of a product event into the
product of the 5 marginal probabilities. -/
private theorem bernoulliSamplePMF_five_block_prod {m n1 k1 n2 k2 n3 : ℕ} (p : I)
    (e : Fin m ≃ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n2 ⊕ Fin n2) ⊕ Fin k2 ⊕ (Fin n3 ⊕ Fin n3))
    (E1 : Set (Fin n1 → Bool × Bool))
    (E2 : Set (Fin n2 → Bool × Bool))
    (Ek2 : Set (Fin k2 → Bool))
    (E3 : Set (Fin n3 → Bool × Bool)) :
    let proj1 : (Fin m → Bool) → (Fin n1 → Bool × Bool) :=
      fun ω i => (ω (e.symm (Sum.inl (Sum.inl i))), ω (e.symm (Sum.inl (Sum.inr i))))
    let proj2 : (Fin m → Bool) → (Fin n2 → Bool × Bool) :=
      fun ω i => (ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))),
                  ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))))
    let projk2 : (Fin m → Bool) → (Fin k2 → Bool) :=
      fun ω i => ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    let proj3 : (Fin m → Bool) → (Fin n3 → Bool × Bool) :=
      fun ω i => (ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
                  ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
    ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | proj1 ω ∈ E1 ∧ proj2 ω ∈ E2 ∧ projk2 ω ∈ Ek2 ∧ proj3 ω ∈ E3}).toReal =
      ((bernoulliPairPMF n1 p).toOuterMeasure E1).toReal *
      ((bernoulliPairPMF n2 p).toOuterMeasure E2).toReal *
      ((bernoulliSamplePMF k2 p).toOuterMeasure Ek2).toReal *
      ((bernoulliPairPMF n3 p).toOuterMeasure E3).toReal := by
  classical
  intro proj1 proj2 projk2 proj3
  let projk1 : (Fin m → Bool) → (Fin k1 → Bool) :=
    fun ω i => ω (e.symm (Sum.inr (Sum.inl i)))
  let pack : (Fin m → Bool) →
      (Fin n1 → Bool × Bool) × (Fin k1 → Bool) × (Fin n2 → Bool × Bool) ×
        (Fin k2 → Bool) × (Fin n3 → Bool × Bool) :=
    fun ω => (proj1 ω, projk1 ω, proj2 ω, projk2 ω, proj3 ω)
  let unpack : (Fin n1 → Bool × Bool) × (Fin k1 → Bool) × (Fin n2 → Bool × Bool) ×
        (Fin k2 → Bool) × (Fin n3 → Bool × Bool) → (Fin m → Bool) :=
    fun t j =>
      match e j with
      | Sum.inl (Sum.inl i) => (t.1 i).1
      | Sum.inl (Sum.inr i) => (t.1 i).2
      | Sum.inr (Sum.inl i) => t.2.1 i
      | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) => (t.2.2.1 i).1
      | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) => (t.2.2.1 i).2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => t.2.2.2.1 i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => (t.2.2.2.2 i).1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => (t.2.2.2.2 i).2
  let eqv : (Fin m → Bool) ≃
      (Fin n1 → Bool × Bool) × (Fin k1 → Bool) × (Fin n2 → Bool × Bool) ×
        (Fin k2 → Bool) × (Fin n3 → Bool × Bool) :=
    { toFun := pack
      invFun := unpack
      left_inv := fun ω => by
        funext j
        dsimp only [unpack, pack, proj1, projk1, proj2, projk2, proj3]
        cases h : e j with
        | inl s => cases s <;> simp [← h]
        | inr s =>
          cases s with
          | inl i => simp [← h]
          | inr s =>
            cases s with
            | inl s => cases s <;> simp [← h]
            | inr s =>
              cases s with
              | inl i => simp [← h]
              | inr s => cases s <;> simp [← h]
      right_inv := fun ⟨a1, b1, a2, b2, a3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · funext i; simp [pack, unpack, proj1]
        · funext i; simp [pack, unpack, projk1]
        · funext i; simp [pack, unpack, proj2]
        · funext i; simp [pack, unpack, projk2]
        · funext i; simp [pack, unpack, proj3] }
  have hpmf (t : (Fin n1 → Bool × Bool) × (Fin k1 → Bool) × (Fin n2 → Bool × Bool) ×
        (Fin k2 → Bool) × (Fin n3 → Bool × Bool)) :
      (bernoulliSamplePMF m p (eqv.symm t)).toReal =
        (bernoulliPairPMF n1 p t.1).toReal * (bernoulliSamplePMF k1 p t.2.1).toReal *
        (bernoulliPairPMF n2 p t.2.2.1).toReal * (bernoulliSamplePMF k2 p t.2.2.2.1).toReal *
        (bernoulliPairPMF n3 p t.2.2.2.2).toReal := by
    have hprod : bernoulliSamplePMF m p (eqv.symm t) =
        bernoulliPairPMF n1 p t.1 * bernoulliSamplePMF k1 p t.2.1 *
        bernoulliPairPMF n2 p t.2.2.1 * bernoulliSamplePMF k2 p t.2.2.2.1 *
        bernoulliPairPMF n3 p t.2.2.2.2 := by
      simp only [bernoulliSamplePMF_apply, bernoulliPairPMF_apply]
      rw [← Equiv.prod_comp e.symm]
      simp only [Fintype.prod_sum_type, eqv, Equiv.coe_fn_symm_mk, unpack, Equiv.apply_symm_apply,
        Finset.prod_mul_distrib]
      ring
    rw [hprod]
    simp only [ENNReal.toReal_mul]
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  rw [← Equiv.sum_comp eqv.symm]
  trans ∑ t : (Fin n1 → Bool × Bool) × (Fin k1 → Bool) × (Fin n2 → Bool × Bool) ×
          (Fin k2 → Bool) × (Fin n3 → Bool × Bool),
        ((if t.1 ∈ E1 then (bernoulliPairPMF n1 p t.1).toReal else 0) *
         (bernoulliSamplePMF k1 p t.2.1).toReal *
         (if t.2.2.1 ∈ E2 then (bernoulliPairPMF n2 p t.2.2.1).toReal else 0) *
         (if t.2.2.2.1 ∈ Ek2 then (bernoulliSamplePMF k2 p t.2.2.2.1).toReal else 0) *
         (if t.2.2.2.2 ∈ E3 then (bernoulliPairPMF n3 p t.2.2.2.2).toReal else 0))
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hmem : eqv.symm t ∈ {ω | proj1 ω ∈ E1 ∧ proj2 ω ∈ E2 ∧ projk2 ω ∈ Ek2 ∧ proj3 ω ∈ E3} ↔
        t.1 ∈ E1 ∧ t.2.2.1 ∈ E2 ∧ t.2.2.2.1 ∈ Ek2 ∧ t.2.2.2.2 ∈ E3 := by
      have hrt := eqv.apply_symm_apply t
      have h1 : proj1 (eqv.symm t) = t.1 := congrArg Prod.fst hrt
      have h2 : proj2 (eqv.symm t) = t.2.2.1 := congrArg (fun z => z.2.2.1) hrt
      have hk2 : projk2 (eqv.symm t) = t.2.2.2.1 := congrArg (fun z => z.2.2.2.1) hrt
      have h3 : proj3 (eqv.symm t) = t.2.2.2.2 := congrArg (fun z => z.2.2.2.2) hrt
      simp only [Set.mem_ofPred_eq, h1, h2, hk2, h3]
    rw [hpmf t]
    by_cases h1 : t.1 ∈ E1 <;> by_cases h2 : t.2.2.1 ∈ E2 <;>
      by_cases hk2 : t.2.2.2.1 ∈ Ek2 <;> by_cases h3 : t.2.2.2.2 ∈ E3 <;>
      simp [hmem, h1, h2, hk2, h3]
  · simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum,
      bernoulliSamplePMF_sum_eq_one, mul_one]

private noncomputable def fiveBlockEquiv {R K : ℕ} (hR24 : 24 < R) :
    Fin (12 * R * K) ≃
      (Fin ((2 * R - 24) * K) ⊕ Fin ((2 * R - 24) * K)) ⊕ Fin (48 * K) ⊕
      (Fin ((2 * R - 24) * K) ⊕ Fin ((2 * R - 24) * K)) ⊕ Fin (48 * K) ⊕
      (Fin (2 * R * K) ⊕ Fin (2 * R * K)) :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_fin, Fintype.card_sum]
    have h1 : (2 * R - 24) * K = 2 * (R * K) - 24 * K := by rw [Nat.sub_mul, mul_assoc]
    have h2 : 12 * R * K = 12 * (R * K) := by ring
    have h3 : 2 * R * K = 2 * (R * K) := by ring
    have h4 : 24 * K ≤ 2 * (R * K) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right K (by omega)
    omega

private def fiveBlockX {m n1 k1 n3 : ℕ}
    (e : Fin m ≃ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n3 ⊕ Fin n3)) :
    Fin m → ℕ := fun i =>
  match e i with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 3

private def fiveBlockY {m n1 k1 n3 : ℕ}
    (e : Fin m ≃ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n3 ⊕ Fin n3)) :
    Fin m → Bool := fun i =>
  match e i with
  | Sum.inl (Sum.inl _) => true
  | Sum.inl (Sum.inr _) => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => true
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => false

private theorem fiveBlock_true_losses {N R K : ℕ} (hN : 3 ≤ N) (hR24 : 24 < R) (hK_pos : 0 < K)
    (e : Fin (12 * R * K) ≃
      (Fin ((2 * R - 24) * K) ⊕ Fin ((2 * R - 24) * K)) ⊕ Fin (48 * K) ⊕
      (Fin ((2 * R - 24) * K) ⊕ Fin ((2 * R - 24) * K)) ⊕ Fin (48 * K) ⊕
      (Fin (2 * R * K) ⊕ Fin (2 * R * K))) :
    (∀ i, 1 ≤ fiveBlockX e i ∧ fiveBlockX e i ≤ N) ∧
    classOpt N (fiveBlockX e) (fiveBlockY e) = 1 / 2 - 4 / (R : ℝ) ∧
    classLoss (fiveBlockX e) (fiveBlockY e) 2 = 1 / 2 := by
  let m : ℕ := 12 * R * K
  let n1 : ℕ := (2 * R - 24) * K
  let k1 : ℕ := 48 * K
  let n3 : ℕ := 2 * R * K
  let x := fiveBlockX e
  let y := fiveBlockY e
  have hR_pos : 0 < R := by omega
  have hn1_eq : n1 = 2 * (R * K) - 24 * K := by simp only [n1, Nat.sub_mul, mul_assoc]
  have hn3_eq : n3 = 2 * (R * K) := by simp only [n3, mul_assoc]
  have h24RK : 24 * K ≤ 2 * (R * K) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right K (by omega)
  have hx_bnd : ∀ i, 1 ≤ x i ∧ x i ≤ N := fun i => by
    dsimp only [x, fiveBlockX]
    rcases e i with _ | _ | _ | _ | _ <;> dsimp only <;> omega
  have hsum_count (P : ((Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕
      (Fin n3 ⊕ Fin n3)) → Prop) [DecidablePred P] :
      #{z | P z} =
        (#{i : Fin n1 | P (Sum.inl (Sum.inl i))} + #{i : Fin n1 | P (Sum.inl (Sum.inr i))}) +
        (#{i : Fin k1 | P (Sum.inr (Sum.inl i))} +
          ((#{i : Fin n1 | P (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))} +
            #{i : Fin n1 | P (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))}) +
          (#{i : Fin k1 | P (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))} +
            (#{i : Fin n3 | P (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))} +
             #{i : Fin n3 | P (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))})))) := by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  have hcntL (j : ℕ) (u : Bool) :
      classCountLeft x y u j =
        #{z : (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n3 ⊕ Fin n3) |
          x (e.symm z) ≤ j ∧ y (e.symm z) = u} := by
    rw [classCountLeft_eq_card]
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply] at hi ⊢; exact hi
    · intro i1 _ i2 _ h; exact e.injective h
    · intro z hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
  have hcntR (j : ℕ) (u : Bool) :
      classCountRight x y u j =
        #{z : (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n3 ⊕ Fin n3) |
          j < x (e.symm z) ∧ y (e.symm z) = u} := by
    rw [classCountRight_eq_card]
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply] at hi ⊢; exact hi
    · intro i1 _ i2 _ h; exact e.injective h
    · intro z hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
  have hL1_f : classCountLeft x y false 1 = n1 := by
    rw [hcntL, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]
  have hL1_t : classCountLeft x y true 1 = n1 + k1 := by
    rw [hcntL, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]
  have hR1_f : classCountRight x y false 1 = n1 + k1 + n3 := by
    rw [hcntR, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]; omega
  have hR1_t : classCountRight x y true 1 = n1 + n3 := by
    rw [hcntR, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]
  have hL2_f : classCountLeft x y false 2 = n1 + n1 + k1 := by
    rw [hcntL, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]; omega
  have hL2_t : classCountLeft x y true 2 = n1 + k1 + n1 := by
    rw [hcntL, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]; omega
  have hR2_f : classCountRight x y false 2 = n3 := by
    rw [hcntR, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]
  have hR2_t : classCountRight x y true 2 = n3 := by
    rw [hcntR, hsum_count]; simp [x, y, fiveBlockX, fiveBlockY]
  have hL3_f (j : ℕ) (hj : 3 ≤ j) : classCountLeft x y false j = n1 + n1 + k1 + n3 := by
    rw [hcntL, hsum_count]
    simp [x, y, fiveBlockX, fiveBlockY, show 1 ≤ j by omega, show 2 ≤ j by omega, hj]; omega
  have hL3_t (j : ℕ) (hj : 3 ≤ j) : classCountLeft x y true j = n1 + k1 + n1 + n3 := by
    rw [hcntL, hsum_count]
    simp [x, y, fiveBlockX, fiveBlockY, show 1 ≤ j by omega, show 2 ≤ j by omega, hj]; omega
  have hR3_f (j : ℕ) (hj : 3 ≤ j) : classCountRight x y false j = 0 := by
    rw [hcntR, hsum_count]
    simp [x, y, fiveBlockX, fiveBlockY, show ¬(j < 1) by omega, show ¬(j < 2) by omega,
      show ¬(j < 3) by omega]
  have hR3_t (j : ℕ) (hj : 3 ≤ j) : classCountRight x y true j = 0 := by
    rw [hcntR, hsum_count]
    simp [x, y, fiveBlockX, fiveBlockY, show ¬(j < 1) by omega, show ¬(j < 2) by omega,
      show ¬(j < 3) by omega]
  have hloss1 : classLoss x y 1 = 1 / 2 - 4 / (R : ℝ) := by
    rw [classLoss_eq_div, classErrLeft_eq_min, classErrRight_eq_min, hL1_f, hL1_t, hR1_f, hR1_t]
    have hm1 : min n1 (n1 + k1) = n1 := min_eq_left (by omega)
    have hm2 : min (n1 + k1 + n3) (n1 + n3) = n1 + n3 := min_eq_right (by omega)
    rw [hm1, hm2]
    have hnum : n1 + (n1 + n3) = (6 * R - 48) * K := by
      have h6 : (6 * R - 48) * K = 6 * (R * K) - 48 * K := by rw [Nat.sub_mul, mul_assoc]
      omega
    have hnumR : (n1 : ℝ) + ((n1 + n3 : ℕ) : ℝ) = (6 * (R : ℝ) - 48) * (K : ℝ) := by
      have hcast : ((6 * R - 48 : ℕ) : ℝ) = 6 * (R : ℝ) - 48 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h1 : (n1 : ℝ) + ((n1 + n3 : ℕ) : ℝ) = ((n1 + (n1 + n3) : ℕ) : ℝ) := by
        push_cast; ring
      rw [h1, hnum, Nat.cast_mul, hcast]
    rw [hnumR]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp
    ring
  have hloss2 : classLoss x y 2 = 1 / 2 := by
    rw [classLoss_eq_div, classErrLeft_eq_min, classErrRight_eq_min, hL2_f, hL2_t, hR2_f, hR2_t]
    have hm1 : min (n1 + n1 + k1) (n1 + k1 + n1) = n1 + n1 + k1 := by
      rw [show n1 + k1 + n1 = n1 + n1 + k1 by omega, min_self]
    rw [hm1, min_self]
    have hnum : (n1 + n1 + k1) + n3 = 6 * R * K := by
      have h6 : 6 * R * K = 6 * (R * K) := by ring
      omega
    have hnumR : ((n1 + n1 + k1 : ℕ) : ℝ) + (n3 : ℝ) = 6 * (R : ℝ) * (K : ℝ) := by
      have h1 : ((n1 + n1 + k1 : ℕ) : ℝ) + (n3 : ℝ) = (((n1 + n1 + k1) + n3 : ℕ) : ℝ) := by
        push_cast; ring
      rw [h1, hnum]; push_cast; ring
    rw [hnumR]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp
    ring
  have hloss3 (j : ℕ) (hj : 3 ≤ j) : classLoss x y j = 1 / 2 := by
    rw [classLoss_eq_div, classErrLeft_eq_min, classErrRight_eq_min,
      hL3_f j hj, hL3_t j hj, hR3_f j hj, hR3_t j hj, min_self]
    have hm1 : min (n1 + n1 + k1 + n3) (n1 + k1 + n1 + n3) = n1 + n1 + k1 + n3 := by
      rw [show n1 + k1 + n1 + n3 = n1 + n1 + k1 + n3 by omega, min_self]
    rw [hm1, Nat.cast_zero, add_zero]
    have hnum : n1 + n1 + k1 + n3 = 6 * R * K := by
      have h6 : 6 * R * K = 6 * (R * K) := by ring
      omega
    rw [hnum]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp
    ring
  have hopt : classOpt N x y = 1 / 2 - 4 / (R : ℝ) := by
    have h4R : 0 ≤ 4 / (R : ℝ) := by positivity
    refine le_antisymm (hloss1 ▸ classOpt_le x y le_rfl (by omega)) ?_
    obtain ⟨j, hj1, _, hj⟩ := exists_classLoss_eq_classOpt (N := N) (by omega) x y
    rw [← hj]
    rcases lt_or_ge j 3 with hlt | hge
    · interval_cases j
      · linarith [hloss1]
      · linarith [hloss2, h4R]
    · linarith [hloss3 j hge, h4R]
  exact ⟨hx_bnd, hopt, hloss2⟩

private theorem fiveBlock_event_implies {N m n1 k1 n3 : ℕ} (hN : 3 ≤ N) (hm : 0 < m)
    (p : I) (hp_pos : 0 < (p : ℝ)) {T : ℝ}
    (e : Fin m ≃ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n3 ⊕ Fin n3))
    (hvar1 : 1 ≤ 2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
    (hvar3 : 1 ≤ 2 * (n3 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
    (hsqrt1_gt : T < Real.sqrt (2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2)
    (ω : Fin m → Bool)
    (h1 : Real.sqrt (2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 ≤
      symmBinomDiff fun i : Fin n1 =>
        (ω (e.symm (Sum.inl (Sum.inl i))), ω (e.symm (Sum.inl (Sum.inr i)))))
    (h2 : Real.sqrt (2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 ≤
      symmBinomDiff fun i : Fin n1 =>
        (ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))),
         ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))))
    (hk2 : (totalSampled (fun i : Fin k1 =>
      ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) : ℝ) ≤ T)
    (h3 : symmBinomDiff (fun i : Fin n3 =>
      (ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
       ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) ≤
      -(Real.sqrt (2 * (n3 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2)) :
    let x := fiveBlockX e
    let y := fiveBlockY e
    (∃ i, x i = 2 ∧ ω i = true) ∧
    (∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
      alg4SampledLoss x y (p : ℝ) ω 2 < alg4SampledLoss x y (p : ℝ) ω j) ∧
    alg4SelectSplit N x y (p : ℝ) ω = 2 := by
  intro x y
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let a1 : ℕ := sampleCount (Finset.univ.filter fun i : Fin m => x i = 1 ∧ y i = true) ω
  let b1 : ℕ := sampleCount (Finset.univ.filter fun i : Fin m => x i = 1 ∧ y i = false) ω
  let a2 : ℕ := sampleCount (Finset.univ.filter fun i : Fin m => x i = 2 ∧ y i = true) ω
  let b2 : ℕ := sampleCount (Finset.univ.filter fun i : Fin m => x i = 2 ∧ y i = false) ω
  let a3 : ℕ := sampleCount (Finset.univ.filter fun i : Fin m => x i = 3 ∧ y i = true) ω
  let b3 : ℕ := sampleCount (Finset.univ.filter fun i : Fin m => x i = 3 ∧ y i = false) ω
  have hsc_e (P : Fin m → Prop) [DecidablePred P] :
      (sampleCount (Finset.univ.filter P) ω : ℝ) =
        ∑ z : (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n1 ⊕ Fin n1) ⊕ Fin k1 ⊕ (Fin n3 ⊕ Fin n3),
          if P (e.symm z) ∧ ω (e.symm z) = true then (1 : ℝ) else 0 := by
    rw [sampleCount_eq_card]
    simp only [Finset.filter_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    exact (Equiv.sum_comp e.symm _).symm
  have hdiff1 : (b1 : ℝ) < (a1 : ℝ) := by
    have ha1 : (a1 : ℝ) =
        (∑ i : Fin n1, if ω (e.symm (Sum.inl (Sum.inl i))) = true then (1 : ℝ) else 0) +
        ∑ i : Fin k1, if ω (e.symm (Sum.inr (Sum.inl i))) = true then (1 : ℝ) else 0 := by
      dsimp only [a1]; rw [hsc_e]
      simp only [Fintype.sum_sum_type, x, y, fiveBlockX, fiveBlockY, Equiv.apply_symm_apply]
      simp
    have hb1 : (b1 : ℝ) =
        ∑ i : Fin n1, if ω (e.symm (Sum.inl (Sum.inr i))) = true then (1 : ℝ) else 0 := by
      dsimp only [b1]; rw [hsc_e]
      simp only [Fintype.sum_sum_type, x, y, fiveBlockX, fiveBlockY, Equiv.apply_symm_apply]
      simp
    have hge : 0 < symmBinomDiff fun i : Fin n1 =>
        (ω (e.symm (Sum.inl (Sum.inl i))), ω (e.symm (Sum.inl (Sum.inr i)))) := by
      have : 0 < Real.sqrt (2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        Real.sqrt_pos.mpr (by linarith)
      linarith
    have hexc_nn : 0 ≤ ∑ i : Fin k1,
        if ω (e.symm (Sum.inr (Sum.inl i))) = true then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rw [ha1, hb1]
    linarith [symmBinomDiff_eq_sub fun i : Fin n1 =>
      (ω (e.symm (Sum.inl (Sum.inl i))), ω (e.symm (Sum.inl (Sum.inr i))))]
  have hdiff2 : (b2 : ℝ) < (a2 : ℝ) := by
    have ha2 : (a2 : ℝ) =
        ∑ i : Fin n1,
          if ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) = true then (1 : ℝ) else 0 := by
      dsimp only [a2]; rw [hsc_e]
      simp only [Fintype.sum_sum_type, x, y, fiveBlockX, fiveBlockY, Equiv.apply_symm_apply]
      simp
    have hb2 : (b2 : ℝ) =
        (∑ i : Fin n1,
          if ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))) = true then (1 : ℝ) else 0) +
        (totalSampled (fun i : Fin k1 =>
          ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) : ℝ) := by
      dsimp only [b2]; rw [hsc_e, totalSampled_eq_sampleCount, sampleCount_eq_card]
      simp only [Fintype.sum_sum_type, x, y, fiveBlockX, fiveBlockY, Equiv.apply_symm_apply,
        Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp
    have hd2 : T < symmBinomDiff fun i : Fin n1 =>
        (ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))),
         ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))) := lt_of_lt_of_le hsqrt1_gt h2
    rw [ha2, hb2]
    linarith [symmBinomDiff_eq_sub fun i : Fin n1 =>
      (ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))),
       ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))))]
  have hdiff3 : (a3 : ℝ) < (b3 : ℝ) := by
    have ha3 : (a3 : ℝ) =
        ∑ i : Fin n3,
          if ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) = true then (1 : ℝ)
          else 0 := by
      dsimp only [a3]; rw [hsc_e]
      simp only [Fintype.sum_sum_type, x, y, fiveBlockX, fiveBlockY, Equiv.apply_symm_apply]
      simp
    have hb3 : (b3 : ℝ) =
        ∑ i : Fin n3,
          if ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) = true then (1 : ℝ)
          else 0 := by
      dsimp only [b3]; rw [hsc_e]
      simp only [Fintype.sum_sum_type, x, y, fiveBlockX, fiveBlockY, Equiv.apply_symm_apply]
      simp
    have hneg : symmBinomDiff (fun i : Fin n3 =>
        (ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
         ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) < 0 := by
      have : 0 < Real.sqrt (2 * (n3 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        Real.sqrt_pos.mpr (by linarith)
      linarith
    rw [ha3, hb3]
    linarith [symmBinomDiff_eq_sub fun i : Fin n3 =>
      (ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
       ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))]
  have hhas2 : ∃ i, x i = 2 ∧ ω i = true := by
    have ha2_pos : 0 < a2 := by exact_mod_cast (lt_of_le_of_lt (Nat.cast_nonneg b2) hdiff2)
    rw [show a2 = ((Finset.univ.filter fun i : Fin m => x i = 2 ∧ y i = true).filter
        fun i => ω i = true).card from sampleCount_eq_card _ _] at ha2_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp ha2_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi.1.1, hi.2⟩
  have hdisj_sc {s t : Finset (Fin m)} (hd : Disjoint s t) :
      sampleCount (s ∪ t) ω = sampleCount s ω + sampleCount t ω := by
    rw [sampleCount_eq_card, sampleCount_eq_card, sampleCount_eq_card,
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  have hx_vals (i : Fin m) : x i = 1 ∨ x i = 2 ∨ x i = 3 := by
    dsimp only [x, fiveBlockX]
    rcases e i with _ | _ | _ | _ | _ <;> dsimp only
    · left; rfl
    · left; rfl
    · right; left; rfl
    · right; left; rfl
    · right; right; rfl
  have hSL1_t : sampledClassCountLeft x y true 1 ω = a1 := by
    rw [sampledClassCountLeft_eq]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSL1_f : sampledClassCountLeft x y false 1 ω = b1 := by
    rw [sampledClassCountLeft_eq]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSR1_t : sampledClassCountRight x y true 1 ω = a2 + a3 := by
    rw [sampledClassCountRight_eq]
    rw [← hdisj_sc (by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSR1_f : sampledClassCountRight x y false 1 ω = b2 + b3 := by
    rw [sampledClassCountRight_eq]
    rw [← hdisj_sc (by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSL2_t : sampledClassCountLeft x y true 2 ω = a1 + a2 := by
    rw [sampledClassCountLeft_eq]
    rw [← hdisj_sc (by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSL2_f : sampledClassCountLeft x y false 2 ω = b1 + b2 := by
    rw [sampledClassCountLeft_eq]
    rw [← hdisj_sc (by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSR2_t : sampledClassCountRight x y true 2 ω = a3 := by
    rw [sampledClassCountRight_eq]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSR2_f : sampledClassCountRight x y false 2 ω = b3 := by
    rw [sampledClassCountRight_eq]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h]
  have hSL3_t (j : ℕ) (hj : 3 ≤ j) : sampledClassCountLeft x y true j ω = a1 + a2 + a3 := by
    rw [sampledClassCountLeft_eq]
    rw [← hdisj_sc (by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega),
      ← hdisj_sc (by
        rw [Finset.disjoint_left]; intro i h1' h2'
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
        rcases h1' with h1' | h1' <;> omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h, show 1 ≤ j by omega, show 2 ≤ j by omega, hj]
  have hSL3_f (j : ℕ) (hj : 3 ≤ j) : sampledClassCountLeft x y false j ω = b1 + b2 + b3 := by
    rw [sampledClassCountLeft_eq]
    rw [← hdisj_sc (by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; omega),
      ← hdisj_sc (by
        rw [Finset.disjoint_left]; intro i h1' h2'
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
        rcases h1' with h1' | h1' <;> omega)]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx_vals i with h | h | h <;> simp [h, show 1 ≤ j by omega, show 2 ≤ j by omega, hj]
  have hSR3_t (j : ℕ) (hj : 3 ≤ j) : sampledClassCountRight x y true j ω = 0 := by
    rw [sampledClassCountRight_eq, sampleCount_eq_card]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hx_vals i with h | h | h <;> omega
  have hSR3_f (j : ℕ) (hj : 3 ≤ j) : sampledClassCountRight x y false j ω = 0 := by
    rw [sampledClassCountRight_eq, sampleCount_eq_card]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hx_vals i with h | h | h <;> omega
  have hLtilde2 : alg4SampledLoss x y (p : ℝ) ω 2 =
      ((b1 : ℝ) + (b2 : ℝ) + (a3 : ℝ)) / ((p : ℝ) * (m : ℝ)) := by
    rw [alg4SampledLoss_eq, hSL2_f, hSL2_t, hSR2_f, hSR2_t]
    have hmL : min (((b1 + b2 : ℕ) : ℝ) / (p : ℝ)) (((a1 + a2 : ℕ) : ℝ) / (p : ℝ)) =
        (((b1 + b2 : ℕ) : ℝ) / (p : ℝ)) :=
      min_eq_left (div_le_div_of_nonneg_right (by push_cast; linarith) hp_pos.le)
    have hmR' : min ((b3 : ℝ) / (p : ℝ)) ((a3 : ℝ) / (p : ℝ)) = (a3 : ℝ) / (p : ℝ) :=
      min_eq_right (div_le_div_of_nonneg_right hdiff3.le hp_pos.le)
    rw [hmL, hmR', Nat.cast_add]
    field_simp
  have hstrict : ∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
      alg4SampledLoss x y (p : ℝ) ω 2 < alg4SampledLoss x y (p : ℝ) ω j := by
    intro j hj1 _ hjne
    rcases lt_or_ge j 3 with hlt | hge
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      rw [hLtilde2, alg4SampledLoss_eq, hSL1_f, hSL1_t, hSR1_f, hSR1_t]
      have hmL : min ((b1 : ℝ) / (p : ℝ)) ((a1 : ℝ) / (p : ℝ)) = (b1 : ℝ) / (p : ℝ) :=
        min_eq_left (div_le_div_of_nonneg_right hdiff1.le hp_pos.le)
      have hmin_gt : ((b2 : ℝ) + (a3 : ℝ)) / (p : ℝ) <
          min (((b2 + b3 : ℕ) : ℝ) / (p : ℝ)) (((a2 + a3 : ℕ) : ℝ) / (p : ℝ)) := by
        rw [lt_min_iff]
        constructor
        · exact div_lt_div_of_pos_right (by push_cast; linarith) hp_pos
        · exact div_lt_div_of_pos_right (by push_cast; linarith) hp_pos
      rw [hmL]
      have hsum_gt : ((b1 : ℝ) + (b2 : ℝ) + (a3 : ℝ)) / (p : ℝ) <
          (b1 : ℝ) / (p : ℝ) +
            min (((b2 + b3 : ℕ) : ℝ) / (p : ℝ)) (((a2 + a3 : ℕ) : ℝ) / (p : ℝ)) := by
        have : ((b1 : ℝ) + (b2 : ℝ) + (a3 : ℝ)) / (p : ℝ) =
            (b1 : ℝ) / (p : ℝ) + ((b2 : ℝ) + (a3 : ℝ)) / (p : ℝ) := by ring
        linarith
      have hdiv := div_lt_div_of_pos_right hsum_gt hmR
      rwa [div_div] at hdiv
    · rw [hLtilde2, alg4SampledLoss_eq, hSL3_f j hge, hSL3_t j hge, hSR3_f j hge, hSR3_t j hge]
      simp only [Nat.cast_zero, zero_div, min_self, add_zero]
      have hmin_gt : ((b1 : ℝ) + (b2 : ℝ) + (a3 : ℝ)) / (p : ℝ) <
          min (((b1 + b2 + b3 : ℕ) : ℝ) / (p : ℝ)) (((a1 + a2 + a3 : ℕ) : ℝ) / (p : ℝ)) := by
        rw [lt_min_iff]
        constructor
        · exact div_lt_div_of_pos_right (by push_cast; linarith) hp_pos
        · exact div_lt_div_of_pos_right (by push_cast; linarith) hp_pos
      have hdiv := div_lt_div_of_pos_right hmin_gt hmR
      rwa [div_div] at hdiv
  exact ⟨hhas2, hstrict, alg4SelectSplit_eq_of_strict_min (by omega) (by omega) hstrict⟩

/-- Shared 5-block anti-concentration core used by both `alg4_linear_eps_counterexample` and
`mpc_classification_one_round_sampling_counterexample`. -/
private theorem alg4_five_block_core {N R K : ℕ} (hN : 3 ≤ N) (hR24 : 24 < R) (hK_pos : 0 < K)
    (p : I) (hp_pos : 0 < (p : ℝ)) (hp_le_half : (p : ℝ) ≤ 1 / 2)
    {T : ℝ} (hT_pos : 0 < T)
    (e : Fin (12 * R * K) ≃
      (Fin ((2 * R - 24) * K) ⊕ Fin ((2 * R - 24) * K)) ⊕ Fin (48 * K) ⊕
      (Fin ((2 * R - 24) * K) ⊕ Fin ((2 * R - 24) * K)) ⊕ Fin (48 * K) ⊕
      (Fin (2 * R * K) ⊕ Fin (2 * R * K)))
    (hvar1 : 1 ≤ 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
    (hT_bias : 2 * ((48 * K : ℕ) : ℝ) * (p : ℝ) ≤ T)
    (hsqrt1_gt :
      T < Real.sqrt (2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2) :
    ∃ (x : Fin (12 * R * K) → ℕ) (_ : ∀ i, 1 ≤ x i ∧ x i ≤ N) (y : Fin (12 * R * K) → Bool),
      classOpt N x y = 1 / 2 - 4 / (R : ℝ) ∧
      classLoss x y 2 = 1 / 2 ∧
      (729 / 4194304 : ℝ) ≤
        ((bernoulliSamplePMF (12 * R * K) p).toOuterMeasure
          {ω | (∃ i, x i = 2 ∧ ω i = true) ∧
               (∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
                 alg4SampledLoss x y (p : ℝ) ω 2 < alg4SampledLoss x y (p : ℝ) ω j) ∧
               alg4SelectSplit N x y (p : ℝ) ω = 2}).toReal := by
  set m : ℕ := 12 * R * K
  set n1 : ℕ := (2 * R - 24) * K
  set k1 : ℕ := 48 * K
  set n3 : ℕ := 2 * R * K
  have hR_pos : 0 < R := by omega
  have hm_pos : 0 < m := by positivity
  obtain ⟨hx_bnd, hopt, hloss2⟩ := fiveBlock_true_losses hN hR24 hK_pos e
  let proj1 : (Fin m → Bool) → (Fin n1 → Bool × Bool) :=
    fun ω i => (ω (e.symm (Sum.inl (Sum.inl i))), ω (e.symm (Sum.inl (Sum.inr i))))
  let proj2 : (Fin m → Bool) → (Fin n1 → Bool × Bool) :=
    fun ω i => (ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))),
                ω (e.symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))))
  let projk2 : (Fin m → Bool) → (Fin k1 → Bool) :=
    fun ω i => ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
  let proj3 : (Fin m → Bool) → (Fin n3 → Bool × Bool) :=
    fun ω i => (ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
                ω (e.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
  let E1 : Set (Fin n1 → Bool × Bool) :=
    {ω | Real.sqrt (2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 ≤ symmBinomDiff ω}
  let E2 : Set (Fin n1 → Bool × Bool) :=
    {ω | Real.sqrt (2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 ≤ symmBinomDiff ω}
  let Ek2 : Set (Fin k1 → Bool) := {ω | (totalSampled ω : ℝ) ≤ T}
  let E3 : Set (Fin n3 → Bool × Bool) :=
    {ω | symmBinomDiff ω ≤ -(Real.sqrt (2 * (n3 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2)}
  have h1mp : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hvar3 : 1 ≤ 2 * (n3 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hle : (n1 : ℝ) ≤ (n3 : ℝ) := by
      exact_mod_cast (show (2 * R - 24) * K ≤ 2 * R * K from Nat.mul_le_mul_right K (by omega))
    have hfac : 0 ≤ 2 * (p : ℝ) * (1 - (p : ℝ)) := by nlinarith
    have hdiff_eq : 2 * (n3 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) -
        2 * (n1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
        ((n3 : ℝ) - (n1 : ℝ)) * (2 * (p : ℝ) * (1 - (p : ℝ))) := by ring
    nlinarith
  have hP1 : (9 / 128 : ℝ) ≤ ((bernoulliPairPMF n1 p).toOuterMeasure E1).toReal :=
    symmBinomDiff_ge_prob_lower_bound n1 p hvar1
  have hP2 : (9 / 128 : ℝ) ≤ ((bernoulliPairPMF n1 p).toOuterMeasure E2).toReal :=
    symmBinomDiff_ge_prob_lower_bound n1 p hvar1
  have hPk2 : (1 / 2 : ℝ) ≤ ((bernoulliSamplePMF k1 p).toOuterMeasure Ek2).toReal := by
    have hmk := bernoulliSamplePMF_totalSampled_le_prob k1 p hT_pos
    have hle_half : (k1 : ℝ) * (p : ℝ) / T ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      linarith
    linarith
  have hP3 : (9 / 128 : ℝ) ≤ ((bernoulliPairPMF n3 p).toOuterMeasure E3).toReal := by
    rw [symmBinomDiff_neg_prob_eq]
    exact symmBinomDiff_ge_prob_lower_bound n3 p hvar3
  set Eblock : Set (Fin m → Bool) :=
    {ω | proj1 ω ∈ E1 ∧ proj2 ω ∈ E2 ∧ projk2 ω ∈ Ek2 ∧ proj3 ω ∈ E3}
  set Etarget : Set (Fin m → Bool) :=
    {ω | (∃ i, fiveBlockX e i = 2 ∧ ω i = true) ∧
         (∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
           alg4SampledLoss (fiveBlockX e) (fiveBlockY e) (p : ℝ) ω 2 <
             alg4SampledLoss (fiveBlockX e) (fiveBlockY e) (p : ℝ) ω j) ∧
         alg4SelectSplit N (fiveBlockX e) (fiveBlockY e) (p : ℝ) ω = 2}
  have hsub : Eblock ⊆ Etarget := fun ω ⟨h1, h2, hk2, h3⟩ =>
    fiveBlock_event_implies hN hm_pos p hp_pos e hvar1 hvar3 hsqrt1_gt ω h1 h2 hk2 h3
  have hprob_block : (729 / 4194304 : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure Eblock).toReal := by
    have hfac := bernoulliSamplePMF_five_block_prod p e E1 E2 Ek2 E3
    rw [hfac]
    have h12 : (9 / 128 : ℝ) * (9 / 128) ≤
        ((bernoulliPairPMF n1 p).toOuterMeasure E1).toReal *
          ((bernoulliPairPMF n1 p).toOuterMeasure E2).toReal :=
      mul_le_mul hP1 hP2 (by norm_num) ENNReal.toReal_nonneg
    have h12k : (9 / 128 : ℝ) * (9 / 128) * (1 / 2) ≤
        ((bernoulliPairPMF n1 p).toOuterMeasure E1).toReal *
          ((bernoulliPairPMF n1 p).toOuterMeasure E2).toReal *
          ((bernoulliSamplePMF k1 p).toOuterMeasure Ek2).toReal :=
      mul_le_mul h12 hPk2 (by norm_num) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have h12k3 : (9 / 128 : ℝ) * (9 / 128) * (1 / 2) * (9 / 128) ≤
        ((bernoulliPairPMF n1 p).toOuterMeasure E1).toReal *
          ((bernoulliPairPMF n1 p).toOuterMeasure E2).toReal *
          ((bernoulliSamplePMF k1 p).toOuterMeasure Ek2).toReal *
          ((bernoulliPairPMF n3 p).toOuterMeasure E3).toReal :=
      mul_le_mul h12k hP3 (by norm_num)
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    linarith
  have hprob_target : ((bernoulliSamplePMF m p).toOuterMeasure Eblock).toReal ≤
      ((bernoulliSamplePMF m p).toOuterMeasure Etarget).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hsub)
  exact ⟨fiveBlockX e, hx_bnd, fiveBlockY e, hopt, hloss2, hprob_block.trans hprob_target⟩

/-- **Counterexample to Algorithm 4 with sampling rate `p = C log N / (ε m)` (`main.tex:672–747`)**:
For every universe size `N ≥ 3` and every sampling constant `C > 0`, there exist a stream length
`m > 0`, accuracy parameter `ε ∈ (0, 1 / 24]`, sampling probability `p : I` satisfying
`p = C * Real.log N / (ε * m)`, and a binary classification dataset `(x, y)` on `{1, 2, 3} ⊆ [1, N]`
such that `classOpt N x y = 1 / 2 - 4 * ε`, `classLoss x y 2 = 1 / 2 = classOpt N x y + 4 * ε`,
and with probability at least `729 / 4194304`, split `j = 2` appears in the sample and is the
strict unique minimizer of `alg4SampledLoss x y p ω` across all `j ∈ [1, N]` (hence
`alg4SelectSplit N x y p ω = 2`, incurring additive error `4 * ε > ε`). -/
theorem alg4_linear_eps_counterexample {N : ℕ} (hN : 3 ≤ N) {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ) (_ : 0 < m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1 / 24)
      (p : I) (_ : (p : ℝ) = C * Real.log (N : ℝ) / (ε * (m : ℝ)))
      (x : Fin m → ℕ) (_ : ∀ i, 1 ≤ x i ∧ x i ≤ N) (y : Fin m → Bool),
      classOpt N x y = 1 / 2 - 4 * ε ∧
      classLoss x y 2 = classOpt N x y + 4 * ε ∧
      (729 / 4194304 : ℝ) ≤
        ((bernoulliSamplePMF m p).toOuterMeasure
          {ω | (∃ i, x i = 2 ∧ ω i = true) ∧
               (∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
                 alg4SampledLoss x y (p : ℝ) ω 2 < alg4SampledLoss x y (p : ℝ) ω j) ∧
               alg4SelectSplit N x y (p : ℝ) ω = 2 ∧
               classOpt N x y + ε < classLoss x y (alg4SelectSplit N x y (p : ℝ) ω)}).toReal := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set L : ℝ := C * Real.log (N : ℝ)
  have hL : 0 < L := mul_pos hC hlogN
  set R : ℕ := max 25 (max (⌈12 / L⌉₊ + 13) (⌈1600 * L⌉₊ + 13))
  have hR24 : 24 < R := by omega
  have hR_pos : 0 < R := by omega
  set K : ℕ := max 1 (⌈L / 6⌉₊)
  have hK_pos : 0 < K := by omega
  set m : ℕ := 12 * R * K
  have hm_pos : 0 < m := by positivity
  set ε : ℝ := 1 / (R : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 24 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact_mod_cast hR24.le
  have hεm : ε * (m : ℝ) = 12 * (K : ℝ) := by
    simp only [ε, m, Nat.cast_mul, Nat.cast_ofNat]
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    field_simp
  have hp_le_half : L / (12 * (K : ℝ)) ≤ 1 / 2 := by
    have hK_ge : L / 6 ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp_pos : 0 < L / (12 * (K : ℝ)) := by positivity
  let p : I := ⟨L / (12 * (K : ℝ)), hp_pos.le, hp_le_half.trans (by norm_num)⟩
  have hp_eq : (p : ℝ) = C * Real.log (N : ℝ) / (ε * (m : ℝ)) := by
    change L / (12 * (K : ℝ)) = _
    rw [hεm]
  have h1mp : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith [hp_le_half]
  have hKp : (K : ℝ) * (p : ℝ) = L / 12 := by
    change (K : ℝ) * (L / (12 * (K : ℝ))) = L / 12
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp
  have h2R24_ge1 : 12 / L ≤ ((2 * R - 24 : ℕ) : ℝ) := by
    have hR_ge : ⌈12 / L⌉₊ + 13 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : (⌈12 / L⌉₊ : ℝ) ≤ ((R - 12 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈12 / L⌉₊ ≤ R - 12 by omega)
    have h2 : ((2 * R - 24 : ℕ) : ℝ) = 2 * ((R - 12 : ℕ) : ℝ) := by
      have : 2 * R - 24 = 2 * (R - 12) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have h3 : 12 / L ≤ (⌈12 / L⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have h2R24_ge2 : 3200 * L < ((2 * R - 24 : ℕ) : ℝ) := by
    have hR_ge : ⌈1600 * L⌉₊ + 13 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : (⌈1600 * L⌉₊ : ℝ) + 1 ≤ ((R - 12 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈1600 * L⌉₊ + 1 ≤ R - 12 by omega)
    have h2 : ((2 * R - 24 : ℕ) : ℝ) = 2 * ((R - 12 : ℕ) : ℝ) := by
      have : 2 * R - 24 = 2 * (R - 12) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have h3 : 1600 * L ≤ (⌈1600 * L⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hn1p : (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) = ((2 * R - 24 : ℕ) : ℝ) * (L / 12) := by
    rw [Nat.cast_mul, mul_assoc, hKp]
  have hvar1 : 1 ≤ 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hrew : 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
        2 * ((((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) := by ring
    rw [hrew, hn1p]
    have hge1 : 1 ≤ ((2 * R - 24 : ℕ) : ℝ) * (L / 12) := by
      have := mul_le_mul_of_nonneg_right h2R24_ge1 (show (0 : ℝ) ≤ L / 12 by positivity)
      refine le_trans ?_ this
      field_simp; rfl
    nlinarith
  have hT_bias : 2 * ((48 * K : ℕ) : ℝ) * (p : ℝ) ≤ 8 * L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_assoc, hKp]; linarith
  have hsqrt1_gt :
      8 * L < Real.sqrt (2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 := by
    have hvar_gt :
        (16 * L) ^ 2 < 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      have hrew : 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
          2 * ((((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) := by ring
      rw [hrew, hn1p]
      have hmul : 3200 * L * (L / 12) < ((2 * R - 24 : ℕ) : ℝ) * (L / 12) :=
        mul_lt_mul_of_pos_right h2R24_ge2 (by positivity)
      nlinarith
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hvar_gt
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  obtain ⟨x, hx, y, hopt, hloss2, hprob⟩ := alg4_five_block_core hN hR24 hK_pos p hp_pos
    hp_le_half (T := 8 * L) (by positivity) (fiveBlockEquiv hR24) hvar1 hT_bias hsqrt1_gt
  have h4ε : 4 / (R : ℝ) = 4 * ε := by simp only [ε]; ring
  rw [h4ε] at hopt
  refine ⟨m, hm_pos, ε, hε_pos, hε_le, p, hp_eq, x, hx, y, hopt, by linarith, ?_⟩
  refine hprob.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) fun ω hω => ?_))
  exact ⟨hω.1, hω.2.1, hω.2.2, by rw [hω.2.2, hloss2, hopt]; linarith⟩

/-- **Failure of the claimed `1 - 1 / N` probability bound for Algorithm 4 (`main.tex:675, 708`)**:
For every `N ≥ 6000` and every `C > 0`, the dataset from `alg4_linear_eps_counterexample` causes
Algorithm 4 with `p = C log N / (ε m)` to succeed with probability strictly less than
`1 - 1 / N`. -/
theorem alg4_linear_eps_fails_high_prob {N : ℕ} (hN : 6000 ≤ N) {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ) (_ : 0 < m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1 / 24)
      (p : I) (_ : (p : ℝ) = C * Real.log (N : ℝ) / (ε * (m : ℝ)))
      (x : Fin m → ℕ) (_ : ∀ i, 1 ≤ x i ∧ x i ≤ N) (y : Fin m → Bool),
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | classLoss x y (alg4SelectSplit N x y (p : ℝ) ω) ≤ classOpt N x y + ε}).toReal <
        1 - 1 / (N : ℝ) := by
  obtain ⟨m, hm, ε, hε0, hε1, p, hp, x, hx, y, _, _, hfail⟩ :=
    alg4_linear_eps_counterexample (by omega : 3 ≤ N) hC
  refine ⟨m, hm, ε, hε0, hε1, p, hp, x, hx, y, ?_⟩
  set Esucc : Set (Fin m → Bool) :=
    {ω | classLoss x y (alg4SelectSplit N x y (p : ℝ) ω) ≤ classOpt N x y + ε}
  set Ebad : Set (Fin m → Bool) :=
    {ω | (∃ i, x i = 2 ∧ ω i = true) ∧
         (∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
           alg4SampledLoss x y (p : ℝ) ω 2 < alg4SampledLoss x y (p : ℝ) ω j) ∧
         alg4SelectSplit N x y (p : ℝ) ω = 2 ∧
         classOpt N x y + ε < classLoss x y (alg4SelectSplit N x y (p : ℝ) ω)}
  have hsub : Ebad ⊆ Esuccᶜ := fun ω hω hle => not_lt_of_ge hle hω.2.2.2
  have hle_compl : ((bernoulliSamplePMF m p).toOuterMeasure Ebad).toReal ≤
      ((bernoulliSamplePMF m p).toOuterMeasure Esuccᶜ).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hsub)
  have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Esucc
  have hNR : (6000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hinv : 1 / (N : ℝ) < 729 / 4194304 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Counterexample to 1-round `p = C log N / √m` sampling in MPC Theorem 11 (1)
(`main.tex:912, 919`)**: For every universe size `N ≥ 3` and every sampling constant `C > 0`,
there exist a stream length `m > 0`, sampling probability `p : I` with
`p = C * Real.log N / Real.sqrt m`, and a binary classification dataset `(x, y)` on
`{1, 2, 3} ⊆ [1, N]` such that `classLoss x y 2 = classOpt N x y + 48 / Real.sqrt m`, and with
probability at least `729 / 4194304`, split `j = 2` is the strict unique minimizer of
`alg4SampledLoss x y p ω` (incurring error `48 / √m > 1 / √m`, hence failing `OPT + 1 / √m`
with constant probability, and succeeding with probability `< 1 - 1 / N` for `N ≥ 6000`). -/
theorem mpc_classification_one_round_sampling_counterexample {N : ℕ} (hN : 3 ≤ N)
    {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ) (_ : 0 < m) (p : I) (_ : (p : ℝ) = C * Real.log (N : ℝ) / Real.sqrt (m : ℝ))
      (x : Fin m → ℕ) (_ : ∀ i, 1 ≤ x i ∧ x i ≤ N) (y : Fin m → Bool),
      classOpt N x y = 1 / 2 - 48 / Real.sqrt (m : ℝ) ∧
      classLoss x y 2 = classOpt N x y + 48 / Real.sqrt (m : ℝ) ∧
      (729 / 4194304 : ℝ) ≤
        ((bernoulliSamplePMF m p).toOuterMeasure
          {ω | (∃ i, x i = 2 ∧ ω i = true) ∧
               (∀ j, 1 ≤ j → j ≤ N → j ≠ 2 →
                 alg4SampledLoss x y (p : ℝ) ω 2 < alg4SampledLoss x y (p : ℝ) ω j) ∧
               alg4SelectSplit N x y (p : ℝ) ω = 2 ∧
               classOpt N x y + 1 / Real.sqrt (m : ℝ) <
                 classLoss x y (alg4SelectSplit N x y (p : ℝ) ω)}).toReal := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set L : ℝ := C * Real.log (N : ℝ)
  have hL : 0 < L := mul_pos hC hlogN
  set R : ℕ := max 25 (max (⌈1 / L⌉₊ + 13) (max (⌈L / 6⌉₊ + 1) (⌈18432 * L⌉₊ + 13)))
  have hR24 : 24 < R := by omega
  have hR_pos : 0 < R := by omega
  set K : ℕ := 12 * R
  have hK_pos : 0 < K := by positivity
  set m : ℕ := 12 * R * K
  have hm_pos : 0 < m := by positivity
  have hsqrt_m : Real.sqrt (m : ℝ) = 12 * (R : ℝ) := by
    have hm_sq : (m : ℝ) = (12 * (R : ℝ)) * (12 * (R : ℝ)) := by
      simp only [m, K, Nat.cast_mul, Nat.cast_ofNat]
    rw [hm_sq, Real.sqrt_mul_self (by positivity)]
  have hp_le_half : L / (12 * (R : ℝ)) ≤ 1 / 2 := by
    have hR_ge : ⌈L / 6⌉₊ + 1 ≤ R := (le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : L / 6 ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈L / 6⌉₊ ≤ R by omega))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp_pos : 0 < L / (12 * (R : ℝ)) := by positivity
  let p : I := ⟨L / (12 * (R : ℝ)), hp_pos.le, hp_le_half.trans (by norm_num)⟩
  have hp_eq : (p : ℝ) = C * Real.log (N : ℝ) / Real.sqrt (m : ℝ) := by
    change L / (12 * (R : ℝ)) = _
    rw [hsqrt_m]
  have h1mp : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith [hp_le_half]
  have hKp : (K : ℝ) * (p : ℝ) = L := by
    change ((12 * R : ℕ) : ℝ) * (L / (12 * (R : ℝ))) = L
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    field_simp
  have h2R24_ge1 : 1 / L ≤ ((2 * R - 24 : ℕ) : ℝ) := by
    have hR_ge : ⌈1 / L⌉₊ + 13 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : (⌈1 / L⌉₊ : ℝ) ≤ ((R - 12 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈1 / L⌉₊ ≤ R - 12 by omega)
    have h2 : ((2 * R - 24 : ℕ) : ℝ) = 2 * ((R - 12 : ℕ) : ℝ) := by
      have : 2 * R - 24 = 2 * (R - 12) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have h3 : 1 / L ≤ (⌈1 / L⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have h2R24_ge2 : 36864 * L < ((2 * R - 24 : ℕ) : ℝ) := by
    have hR_ge : ⌈18432 * L⌉₊ + 13 ≤ R := (le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : (⌈18432 * L⌉₊ : ℝ) + 1 ≤ ((R - 12 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈18432 * L⌉₊ + 1 ≤ R - 12 by omega)
    have h2 : ((2 * R - 24 : ℕ) : ℝ) = 2 * ((R - 12 : ℕ) : ℝ) := by
      have : 2 * R - 24 = 2 * (R - 12) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have h3 : 18432 * L ≤ (⌈18432 * L⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hn1p : (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) = ((2 * R - 24 : ℕ) : ℝ) * L := by
    rw [Nat.cast_mul, mul_assoc, hKp]
  have hvar1 : 1 ≤ 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hrew : 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
        2 * ((((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) := by ring
    rw [hrew, hn1p]
    have hge1 : 1 ≤ ((2 * R - 24 : ℕ) : ℝ) * L := by
      have := mul_le_mul_of_nonneg_right h2R24_ge1 hL.le
      refine le_trans ?_ this
      field_simp; rfl
    nlinarith
  have hT_bias : 2 * ((48 * K : ℕ) : ℝ) * (p : ℝ) ≤ 96 * L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_assoc, hKp]; linarith
  have hsqrt1_gt :
      96 * L < Real.sqrt (2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 := by
    have hvar_gt :
        (192 * L) ^ 2 < 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      have hrew : 2 * (((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) =
          2 * ((((2 * R - 24) * K : ℕ) : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) := by ring
      rw [hrew, hn1p]
      have hmul : 36864 * L * L < ((2 * R - 24 : ℕ) : ℝ) * L :=
        mul_lt_mul_of_pos_right h2R24_ge2 hL
      nlinarith
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hvar_gt
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  obtain ⟨x, hx, y, hopt, hloss2, hprob⟩ := alg4_five_block_core hN hR24 hK_pos p hp_pos
    hp_le_half (T := 96 * L) (by positivity) (fiveBlockEquiv hR24) hvar1 hT_bias hsqrt1_gt
  have h48 : 4 / (R : ℝ) = 48 / Real.sqrt (m : ℝ) := by
    rw [hsqrt_m]
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    field_simp
    ring
  rw [h48] at hopt
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := by rw [hsqrt_m]; positivity
  have h1lt48 : 1 / Real.sqrt (m : ℝ) < 48 / Real.sqrt (m : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) hsq_pos
  refine ⟨m, hm_pos, p, hp_eq, x, hx, y, hopt, by linarith, ?_⟩
  refine hprob.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) fun ω hω => ?_))
  exact ⟨hω.1, hω.2.1, hω.2.2, by rw [hω.2.2, hloss2, hopt]; linarith⟩

end Papers.arxiv_2403_19867

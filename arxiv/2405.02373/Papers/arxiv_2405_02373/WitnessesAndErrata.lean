module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang
   Q. Zhao, Gennady Shaikhet, Amirhossein Asgharnia, "Exponentially Weighted Algorithm for
   Online Network Resource Allocation with Long-Term Constraints", arXiv:2405.02373,
   https://arxiv.org/abs/2405.02373. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02373.Algorithm
public import Papers.arxiv_2405_02373.ConstraintBounds
public import Papers.arxiv_2405_02373.NetworkModel
public import Papers.arxiv_2405_02373.RegretBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Benchmark Instantiation and Counterexamples

This module provides a concrete instantiation of the three-node quadratic communication network
benchmark and formal Lean counterexamples on single-server networks with strictly positive cost
functions demonstrating three mathematical discrepancies in `arXiv:2405.02373v1`.

## Main declarations

- `threeNodeCapacities`, `nonempty_threeNodeReservation`, `card_threeNodeReservation`,
  `threeNodeTransferCoeff`, `threeNodeBenchmarkModel`, `threeNodeBenchmarkModel_isNonneg`,
  `threeNodeBenchmark_joint_nonvacuity`: constructive instantiation of the three-node quadratic
  network model and proof of joint satisfiability of cost boundedness and hindsight/randomized
  feasibility.
- `counterexampleNetworkModel`, `counterexampleNetworkModel_strictly_pos`: single-server network
  cost model with strictly positive reservation, violation, and transfer cost functions.
- `erratum_lim_const_counterexample`: counterexample showing that constant `lam = 2` satisfies
  `lam = o(T ^ (1 / 4))` yet yields constant time-averaged expected violation penalty `1 / 4`.
- `erratum_exp_regret_randomized_counterexample`: counterexample showing that the optimal
  randomized static policy can strictly outperform the best deterministic static policy
  (`3 / 2 < 2`) and violate the claimed randomized expected regret bound.
- `erratum_hindsight_constraint_infeasible_counterexample`: counterexample showing that the
  unscaled cumulative hindsight constraint becomes empty for horizons `T ≥ 2` under strictly
  positive costs.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2405_02373

/-! ### Three-Node Quadratic Benchmark Network -/

section ThreeNodeBenchmark

/-- Per-server resource capacities `m_n = 4` for the three-node benchmark network. -/
def threeNodeCapacities : Fin 3 → ℕ := fun _ ↦ 4

/-- The three-node benchmark reservation space is nonempty. -/
theorem nonempty_threeNodeReservation :
    Nonempty (NetworkReservation threeNodeCapacities) :=
  nonempty_networkReservation fun _ ↦ (by decide : 1 ≤ 4)

/-- The three-node benchmark reservation space has cardinality `4 ^ 3 = 64`. -/
theorem card_threeNodeReservation :
    Fintype.card (NetworkReservation threeNodeCapacities) = 64 := by
  rw [card_networkReservation]
  decide

/-- Symmetric link transfer cost coefficients `k_{n,m}` for the three-node benchmark network:
`0` on the diagonal, `0.02` on adjacent pairs `(0, 1)` and `(1, 2)`, and `0.03` on `(0, 2)`. -/
def threeNodeTransferCoeff (n m : Fin 3) : ℝ :=
  if n = m then 0
  else if (n = 0 ∧ m = 2) ∨ (n = 2 ∧ m = 0) then 0.03
  else 0.02

/-- Symmetry of `threeNodeTransferCoeff`. -/
theorem threeNodeTransferCoeff_symm (n m : Fin 3) :
    threeNodeTransferCoeff n m = threeNodeTransferCoeff m n := by
  fin_cases n <;> fin_cases m <;> simp [threeNodeTransferCoeff]

/-- Nonnegativity of `threeNodeTransferCoeff`. -/
theorem threeNodeTransferCoeff_nonneg (n m : Fin 3) :
    0 ≤ threeNodeTransferCoeff n m := by
  unfold threeNodeTransferCoeff
  split_ifs <;> norm_num

/-- Quadratic reservation, violation, and link transfer cost model on the three-node benchmark
network. -/
noncomputable def threeNodeBenchmarkModel : NetworkCostModel 3 where
  fR _ x := (1 / 20 : ℝ) * x ^ 2
  fV _ x := (1 / 20 : ℝ) * (max 0 x) ^ 2
  fT n m x := threeNodeTransferCoeff n m * x ^ 2

/-- All reservation, violation, and link transfer cost functions of `threeNodeBenchmarkModel`
are nonnegative. -/
theorem threeNodeBenchmarkModel_isNonneg : threeNodeBenchmarkModel.IsNonneg := by
  refine NetworkCostModel.IsNonneg.mk (fun _ x ↦ ?_) (fun _ x ↦ ?_) (fun n m x ↦ ?_)
  · exact mul_nonneg (by norm_num) (sq_nonneg x)
  · exact mul_nonneg (by norm_num) (sq_nonneg _)
  · exact mul_nonneg (threeNodeTransferCoeff_nonneg n m) (sq_nonneg x)

/-- Joint satisfiability of all cost-boundedness and hindsight/randomized feasibility assumptions
on the three-node quadratic benchmark network with budget `v = 1`, cost bound `Θ = 3`, and
constant request vector `(2, 2, 2)`. -/
theorem threeNodeBenchmark_joint_nonvacuity :
    let B : ℕ → NetworkReservation threeNodeCapacities :=
      fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), (by decide : 2 ≤ 4)⟩
    (∀ a : NetworkReservation threeNodeCapacities,
      0 ≤ reservationCost threeNodeBenchmarkModel a.toNat ∧
        reservationCost threeNodeBenchmarkModel a.toNat ≤ 3) ∧
    (∀ a b : NetworkReservation threeNodeCapacities,
      |combinedCost threeNodeBenchmarkModel a.toNat b.toNat| ≤ 3) ∧
    (∀ t : ℕ,
      (hindsightFeasibleSet
        (fun a b : NetworkReservation threeNodeCapacities ↦
          combinedCost threeNodeBenchmarkModel a.toNat b.toNat) B 1 t).Nonempty) ∧
    (∀ t : ℕ,
      (randFeasibleSet
        (fun a b : NetworkReservation threeNodeCapacities ↦
          combinedCost threeNodeBenchmarkModel a.toNat b.toNat) B 1 t).Nonempty) := by
  intro B
  have hRes : ∀ a : NetworkReservation threeNodeCapacities,
      0 ≤ reservationCost threeNodeBenchmarkModel a.toNat ∧
        reservationCost threeNodeBenchmarkModel a.toNat ≤ 3 := by
    intro a
    refine ⟨reservationCost_nonneg threeNodeBenchmarkModel threeNodeBenchmarkModel_isNonneg _, ?_⟩
    rw [reservationCost_def]
    have hterm : ∀ n : Fin 3,
        threeNodeBenchmarkModel.fR n (a.toNat n) ≤ (4 / 5 : ℝ) := by
      intro n
      have ha_nonneg : (0 : ℝ) ≤ (a.toNat n : ℝ) := Nat.cast_nonneg _
      have ha_le : (a.toNat n : ℝ) ≤ 4 := by
        exact_mod_cast a.toNat_le n
      have hsq : (a.toNat n : ℝ) ^ 2 ≤ 16 := by nlinarith
      dsimp [threeNodeBenchmarkModel]
      calc
        (1 / 20 : ℝ) * (a.toNat n : ℝ) ^ 2
          ≤ (1 / 20 : ℝ) * 16 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 4 / 5 := by norm_num
    calc
      ∑ n : Fin 3, threeNodeBenchmarkModel.fR n (a.toNat n)
        ≤ ∑ _ : Fin 3, (4 / 5 : ℝ) := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = 3 * (4 / 5 : ℝ) := by simp
      _ ≤ 3 := by norm_num
  have hComb : ∀ a b : NetworkReservation threeNodeCapacities,
      |combinedCost threeNodeBenchmarkModel a.toNat b.toNat| ≤ 3 := by
    intro a b
    have hnonneg : 0 ≤ combinedCost threeNodeBenchmarkModel a.toNat b.toNat :=
      combinedCost_nonneg threeNodeBenchmarkModel threeNodeBenchmarkModel_isNonneg _ _
    rw [abs_of_nonneg hnonneg]
    have hT0 : ∀ n m : Fin 3, threeNodeBenchmarkModel.fT n m 0 = 0 := by
      intro n m
      simp [threeNodeBenchmarkModel]
    have hle : combinedCost threeNodeBenchmarkModel a.toNat b.toNat ≤
        violationCost threeNodeBenchmarkModel a.toNat b.toNat 0 :=
      combinedCost_le_violationCost_zero threeNodeBenchmarkModel
        threeNodeBenchmarkModel_isNonneg hT0 a.toNat b.toNat
    have hterm : ∀ n : Fin 3,
        threeNodeBenchmarkModel.fV n ((b.toNat n : ℝ) - (a.toNat n : ℝ)) ≤ (9 / 20 : ℝ) := by
      intro n
      have ha1 : (1 : ℝ) ≤ (a.toNat n : ℝ) := by
        exact_mod_cast a.one_le_toNat n
      have hb4 : (b.toNat n : ℝ) ≤ 4 := by
        exact_mod_cast b.toNat_le n
      have hdiff : (b.toNat n : ℝ) - (a.toNat n : ℝ) ≤ 3 := by linarith
      have hmax_le : max 0 ((b.toNat n : ℝ) - (a.toNat n : ℝ)) ≤ 3 :=
        max_le (by norm_num) hdiff
      have hmax_nonneg : 0 ≤ max 0 ((b.toNat n : ℝ) - (a.toNat n : ℝ)) :=
        le_max_left 0 _
      have hsq : (max 0 ((b.toNat n : ℝ) - (a.toNat n : ℝ))) ^ 2 ≤ 9 := by nlinarith
      dsimp [threeNodeBenchmarkModel]
      calc
        (1 / 20 : ℝ) * (max 0 ((b.toNat n : ℝ) - (a.toNat n : ℝ))) ^ 2
          ≤ (1 / 20 : ℝ) * 9 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 9 / 20 := by norm_num
    have hviol : violationCost threeNodeBenchmarkModel a.toNat b.toNat 0 ≤ 3 := by
      rw [violationCost_zero]
      calc
        ∑ n : Fin 3, threeNodeBenchmarkModel.fV n ((b.toNat n : ℝ) - (a.toNat n : ℝ))
          ≤ ∑ _ : Fin 3, (9 / 20 : ℝ) := Finset.sum_le_sum fun n _ ↦ hterm n
        _ = 3 * (9 / 20 : ℝ) := by simp
        _ ≤ 3 := by norm_num
    exact hle.trans hviol
  have hFeas : ∃ a₀ : NetworkReservation threeNodeCapacities,
      ∀ s : ℕ, ∑ r ∈ Finset.range s,
        combinedCost threeNodeBenchmarkModel a₀.toNat (B r).toNat ≤ 1 * (s : ℝ) := by
    let a₀ : NetworkReservation threeNodeCapacities :=
      fun _ ↦ ⟨2, (by decide : 1 ≤ 2), (by decide : 2 ≤ 4)⟩
    refine ⟨a₀, fun s ↦ ?_⟩
    have hzero : ∀ r : ℕ,
        combinedCost threeNodeBenchmarkModel a₀.toNat (B r).toNat = 0 := by
      intro r
      have hnonneg : 0 ≤ combinedCost threeNodeBenchmarkModel a₀.toNat (B r).toNat :=
        combinedCost_nonneg threeNodeBenchmarkModel threeNodeBenchmarkModel_isNonneg _ _
      have hT0 : ∀ n m : Fin 3, threeNodeBenchmarkModel.fT n m 0 = 0 := by
        intro n m
        simp [threeNodeBenchmarkModel]
      have hle : combinedCost threeNodeBenchmarkModel a₀.toNat (B r).toNat ≤
          violationCost threeNodeBenchmarkModel a₀.toNat (B r).toNat 0 :=
        combinedCost_le_violationCost_zero threeNodeBenchmarkModel
          threeNodeBenchmarkModel_isNonneg hT0 a₀.toNat (B r).toNat
      have hviol0 : violationCost threeNodeBenchmarkModel a₀.toNat (B r).toNat 0 = 0 := by
        simp [violationCost_zero, threeNodeBenchmarkModel, a₀, B]
      exact le_antisymm (hle.trans hviol0.le) hnonneg
    simp only [hzero, Finset.sum_const_zero]
    exact mul_nonneg zero_le_one (Nat.cast_nonneg s)
  obtain ⟨a₀, ha₀⟩ := hFeas
  refine ⟨hRes, hComb, fun t ↦ ⟨a₀, ?_⟩, fun t ↦ ?_⟩
  · rw [mem_hindsightFeasibleSet_iff]
    intro s _
    exact ha₀ s
  · exact nonempty_randFeasibleSet_of_exists ⟨a₀, fun s _ ↦ ha₀ s⟩

/-- Boundedness of `penalizedLoss` in `[0, (1 + 2 * lam) * Θ]` on the three-node benchmark
network for `v = 1`, `Θ = 3`, and `lam = 32`. -/
theorem threeNodeBenchmark_penalizedLoss_mem_Icc (t : ℕ)
    (a : NetworkReservation threeNodeCapacities) :
    penalizedLoss
      (fun x : NetworkReservation threeNodeCapacities ↦
        reservationCost threeNodeBenchmarkModel x.toNat)
      (fun x y : NetworkReservation threeNodeCapacities ↦
        combinedCost threeNodeBenchmarkModel x.toNat y.toNat)
      (fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), (by decide : 2 ≤ 4)⟩) 1 32 t a ∈
      Set.Icc 0 ((1 + 2 * (32 : ℝ)) * 3) := by
  obtain ⟨hRes, hComb, _, _⟩ := threeNodeBenchmark_joint_nonvacuity
  refine penalizedLoss_mem_Icc (v := 1) (Θ := 3) (lam := 32)
    (fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), (by decide : 2 ≤ 4)⟩)
    (fun x ↦ (hRes x).1) (fun x ↦ (hRes x).2) (fun x y ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num) t a
  exact (le_abs_self _).trans ((hComb x y).trans (by norm_num))

/-- Direct instantiation of `network_regret_high_prob` and `network_constraint_violation_bound`
on the concrete three-node quadratic benchmark network `threeNodeBenchmarkModel`. -/
theorem threeNodeBenchmark_regret_and_violation_bounds
    {T : ℕ} (hT1 : 1 ≤ T) {η lam δ : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let B : ℕ → NetworkReservation threeNodeCapacities :=
      fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), (by decide : 2 ≤ 4)⟩
    let C : NetworkReservation threeNodeCapacities → ℝ :=
      fun A ↦ reservationCost threeNodeBenchmarkModel A.toNat
    let C₀ : NetworkReservation threeNodeCapacities →
        NetworkReservation threeNodeCapacities → ℝ :=
      fun A B' ↦ combinedCost threeNodeBenchmarkModel A.toNat B'.toNat
    have hG : (hindsightFeasibleSet C₀ B 1 T).Nonempty :=
      threeNodeBenchmark_joint_nonvacuity.2.2.1 T
    (1 - δ ≤ (trajMeasure (@expAlgoDist (NetworkReservation threeNodeCapacities) _
      nonempty_threeNodeReservation C C₀ B 1 η lam)).real
      {ω : TrajSpace (NetworkReservation threeNodeCapacities) |
        (∑ t ∈ Finset.range T, C (ω t)) - (T : ℝ) * optimalStaticCost C
          (hindsightFeasibleSet C₀ B 1 T) hG ≤
        kappaParam η lam 3 * (T : ℝ) +
          Real.log (∏ n : Fin 3, threeNodeCapacities n) / η +
          3 * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ))}) ∧
    (timeAvgExpectedViolation C₀ B 1
      (@expAlgoDist (NetworkReservation threeNodeCapacities) _
        nonempty_threeNodeReservation C C₀ B 1 η lam) T ≤
      optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG / lam +
        Real.log (∏ n : Fin 3, threeNodeCapacities n) / ((T : ℝ) * lam * η) +
        kappaParam η lam 3 / lam) := by
  intro B C C₀ hG
  have hm : ∀ n : Fin 3, 1 ≤ threeNodeCapacities n := fun _ ↦ (by decide : 1 ≤ 4)
  have hV : ∀ n : Fin 3, Continuous (threeNodeBenchmarkModel.fV n) := by
    intro n
    dsimp [threeNodeBenchmarkModel]
    fun_prop
  have hT : ∀ n m' : Fin 3, Continuous (threeNodeBenchmarkModel.fT n m') := by
    intro n m'
    dsimp [threeNodeBenchmarkModel]
    fun_prop
  have hRΘ : ∀ A : NetworkReservation threeNodeCapacities,
      reservationCost threeNodeBenchmarkModel A.toNat ≤ 3 :=
    fun A ↦ (threeNodeBenchmark_joint_nonvacuity.1 A).2
  have hVΘ : ∀ (A B' : NetworkReservation threeNodeCapacities) (d : Fin 3 → Fin 3 → ℝ),
      IsFeasibleTransfer A.toNat B'.toNat d →
      IsMinOn (transferObjective threeNodeBenchmarkModel A.toNat B'.toNat)
        {d' | IsFeasibleTransfer A.toNat B'.toNat d'} d →
      violationCost threeNodeBenchmarkModel A.toNat B'.toNat d ≤ 3 := by
    intro A B' d hd _
    rw [violationCost_def]
    have hterm : ∀ n : Fin 3,
        threeNodeBenchmarkModel.fV n
          ((B'.toNat n : ℝ) - (A.toNat n : ℝ) - ∑ m' ∈ Finset.univ.erase n, d n m') ≤
          (9 / 20 : ℝ) := by
      intro n
      have ha1 : (1 : ℝ) ≤ (A.toNat n : ℝ) := by exact_mod_cast A.one_le_toNat n
      have hb4 : (B'.toNat n : ℝ) ≤ 4 := by exact_mod_cast B'.toNat_le n
      have hd_sum : 0 ≤ ∑ m' ∈ Finset.univ.erase n, d n m' :=
        Finset.sum_nonneg fun m' _ ↦ hd.nonneg n m'
      have hdiff :
          (B'.toNat n : ℝ) - (A.toNat n : ℝ) - ∑ m' ∈ Finset.univ.erase n, d n m' ≤ 3 := by
        linarith
      have hmax_le :
          max 0 ((B'.toNat n : ℝ) - (A.toNat n : ℝ) -
            ∑ m' ∈ Finset.univ.erase n, d n m') ≤ 3 :=
        max_le (by norm_num) hdiff
      have hmax_nonneg :
          0 ≤ max 0 ((B'.toNat n : ℝ) - (A.toNat n : ℝ) -
            ∑ m' ∈ Finset.univ.erase n, d n m') :=
        le_max_left 0 _
      have hsq :
          (max 0 ((B'.toNat n : ℝ) - (A.toNat n : ℝ) -
            ∑ m' ∈ Finset.univ.erase n, d n m')) ^ 2 ≤ 9 := by
        nlinarith
      dsimp [threeNodeBenchmarkModel]
      calc
        (1 / 20 : ℝ) * (max 0 ((B'.toNat n : ℝ) - (A.toNat n : ℝ) -
            ∑ m' ∈ Finset.univ.erase n, d n m')) ^ 2
          ≤ (1 / 20 : ℝ) * 9 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 9 / 20 := by norm_num
    calc
      ∑ n : Fin 3, threeNodeBenchmarkModel.fV n
          ((B'.toNat n : ℝ) - (A.toNat n : ℝ) - ∑ m' ∈ Finset.univ.erase n, d n m')
        ≤ ∑ _ : Fin 3, (9 / 20 : ℝ) := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = 3 * (9 / 20 : ℝ) := by simp
      _ ≤ 3 := by norm_num
  have hTΘ : ∀ (A B' : NetworkReservation threeNodeCapacities) (d : Fin 3 → Fin 3 → ℝ),
      IsFeasibleTransfer A.toNat B'.toNat d →
      IsMinOn (transferObjective threeNodeBenchmarkModel A.toNat B'.toNat)
        {d' | IsFeasibleTransfer A.toNat B'.toNat d'} d →
      transferCost threeNodeBenchmarkModel d ≤ 3 := by
    intro A B' d hd _
    rw [transferCost_def]
    have hterm : ∀ n m' : Fin 3, m' ∈ Finset.univ.erase n →
        threeNodeBenchmarkModel.fT n m' (d n m') ≤ (27 / 100 : ℝ) := by
      intro n m' hm'
      have hne : n ≠ m' := (Finset.mem_erase.1 hm').1.symm
      have hd_nonneg : 0 ≤ d n m' := hd.nonneg n m'
      have hb4 : (B'.toNat n : ℝ) ≤ 4 := by exact_mod_cast B'.toNat_le n
      have ha1 : (1 : ℝ) ≤ (A.toNat n : ℝ) := by exact_mod_cast A.one_le_toNat n
      have hd_le : d n m' ≤ 3 := by
        calc
          d n m' ≤ min (max 0 ((B'.toNat n : ℝ) - A.toNat n))
              (max 0 ((A.toNat m' : ℝ) - B'.toNat m')) := hd.le_min hne
          _ ≤ max 0 ((B'.toNat n : ℝ) - A.toNat n) := min_le_left _ _
          _ ≤ 3 := max_le (by norm_num) (by linarith)
      have hsq : d n m' ^ 2 ≤ 9 := by nlinarith
      have hk_le : threeNodeTransferCoeff n m' ≤ (3 / 100 : ℝ) := by
        fin_cases n <;> fin_cases m' <;> norm_num [threeNodeTransferCoeff]
      dsimp [threeNodeBenchmarkModel]
      calc
        threeNodeTransferCoeff n m' * d n m' ^ 2
          ≤ (3 / 100 : ℝ) * 9 :=
            mul_le_mul hk_le hsq (sq_nonneg _) (by norm_num)
        _ = 27 / 100 := by norm_num
    have hrow : ∀ n : Fin 3,
        ∑ m' ∈ Finset.univ.erase n, threeNodeBenchmarkModel.fT n m' (d n m') ≤
          (27 / 50 : ℝ) := by
      intro n
      have hcard : (Finset.univ.erase n).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
      calc
        ∑ m' ∈ Finset.univ.erase n, threeNodeBenchmarkModel.fT n m' (d n m')
          ≤ ∑ _ ∈ Finset.univ.erase n, (27 / 100 : ℝ) := Finset.sum_le_sum (hterm n)
        _ = 2 * (27 / 100 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
        _ = 27 / 50 := by norm_num
    calc
      ∑ n : Fin 3, ∑ m' ∈ Finset.univ.erase n, threeNodeBenchmarkModel.fT n m' (d n m')
        ≤ ∑ _ : Fin 3, (27 / 50 : ℝ) := Finset.sum_le_sum fun n _ ↦ hrow n
      _ = 3 * (27 / 50 : ℝ) := by simp
      _ ≤ 3 := by norm_num
  refine ⟨?_, ?_⟩
  · exact network_regret_high_prob threeNodeCapacities hm threeNodeBenchmarkModel
      threeNodeBenchmarkModel_isNonneg hV hT B 1 3 η lam T δ zero_lt_one
      hRΘ hVΘ hTΘ (by norm_num) hlam.le hη hδ0 hδ1 hG
  · exact network_constraint_violation_bound threeNodeCapacities hm threeNodeBenchmarkModel
      threeNodeBenchmarkModel_isNonneg hV hT B 1 3 η lam hT1 zero_lt_one
      hRΘ hVΘ hTΘ (by norm_num) hη hlam hG

end ThreeNodeBenchmark

/-! ### Single-Server Counterexamples with Strictly Positive Costs -/

section Counterexamples

private lemma combinedCost_finOne_eq (M : NetworkCostModel 1) (A B : Fin 1 → ℕ) :
    combinedCost M A B = M.fV 0 ((B 0 : ℝ) - (A 0 : ℝ)) := by
  rw [combinedCost_def, optimalTransferCost_def]
  have hobj : ∀ δ : Fin 1 → Fin 1 → ℝ,
      transferObjective M A B δ = M.fV 0 ((B 0 : ℝ) - (A 0 : ℝ)) := by
    intro δ
    rw [transferObjective_def, transferCost_def, violationCost_def]
    simp
  have hset :
      {y : ℝ | ∃ δ, IsFeasibleTransfer A B δ ∧ y = transferObjective M A B δ} =
        {M.fV 0 ((B 0 : ℝ) - (A 0 : ℝ))} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, _, rfl⟩
      exact hobj δ
    · rintro rfl
      exact ⟨0, isFeasibleTransfer_zero A B, (hobj 0).symm⟩
  rw [hset, csInf_singleton]

/-- Single-server network cost model with strictly positive reservation, violation, and link
transfer cost functions used to construct explicit counterexamples. -/
noncomputable def counterexampleNetworkModel : NetworkCostModel 1 where
  fR _ x := if x ≤ 1 then 1 else 2
  fV _ x := if x ≤ 0 then 1 / 2 else 3 / 2
  fT _ _ _ := 1

/-- All reservation, violation, and transfer cost functions of `counterexampleNetworkModel` are
strictly positive everywhere. -/
theorem counterexampleNetworkModel_strictly_pos :
    (∀ n x, 0 < counterexampleNetworkModel.fR n x) ∧
    (∀ n x, 0 < counterexampleNetworkModel.fV n x) ∧
    (∀ n m x, 0 < counterexampleNetworkModel.fT n m x) := by
  refine ⟨fun _ x ↦ ?_, fun _ x ↦ ?_, fun _ _ _ ↦ ?_⟩
  · dsimp [counterexampleNetworkModel]
    split_ifs <;> norm_num
  · dsimp [counterexampleNetworkModel]
    split_ifs <;> norm_num
  · dsimp [counterexampleNetworkModel]
    norm_num

/-- All cost functions of `counterexampleNetworkModel` are nonnegative. -/
theorem counterexampleNetworkModel_isNonneg : counterexampleNetworkModel.IsNonneg :=
  NetworkCostModel.IsNonneg.mk
    (fun n x ↦ (counterexampleNetworkModel_strictly_pos.1 n x).le)
    (fun n x ↦ (counterexampleNetworkModel_strictly_pos.2.1 n x).le)
    (fun n m x ↦ (counterexampleNetworkModel_strictly_pos.2.2 n m x).le)

private lemma eq_low_or_high (a : NetworkReservation (fun _ : Fin 1 ↦ 2)) :
    a = (fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩) ∨
      a = (fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩) := by
  have h1 : 1 ≤ (a 0).1 := (a 0).one_le
  have h2 : (a 0).1 ≤ 2 := (a 0).le
  rcases (by omega : (a 0).1 = 1 ∨ (a 0).1 = 2) with h | h
  · left
    ext n
    fin_cases n
    exact h
  · right
    ext n
    fin_cases n
    exact h

private lemma sum_finOneTwo_eq (f : NetworkReservation (fun _ : Fin 1 ↦ 2) → ℝ) :
    (∑ a : NetworkReservation (fun _ : Fin 1 ↦ 2), f a) =
      f (fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩) +
        f (fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩) := by
  let aLow : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩
  let aHigh : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  have hne : aLow ≠ aHigh := by
    intro h
    have h0 := congrArg (fun x ↦ (x 0).1) h
    simp [aLow, aHigh] at h0
  have huniv :
      (Finset.univ : Finset (NetworkReservation (fun _ : Fin 1 ↦ 2))) = {aLow, aHigh} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_low_or_high a
  rw [huniv, Finset.sum_pair hne]

/-- Reservation cost of the low reservation `1` on `counterexampleNetworkModel` equals `1`. -/
theorem reservationCost_counterexample_low :
    reservationCost counterexampleNetworkModel
      (NetworkReservation.toNat (m := fun _ : Fin 1 ↦ 2)
        fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩) = 1 := by
  let aLow : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩
  change reservationCost counterexampleNetworkModel aLow.toNat = 1
  rw [reservationCost_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    NetworkReservation.toNat_apply]
  dsimp [counterexampleNetworkModel, aLow]
  norm_num

/-- Reservation cost of the high reservation `2` on `counterexampleNetworkModel` equals `2`. -/
theorem reservationCost_counterexample_high :
    reservationCost counterexampleNetworkModel
      (NetworkReservation.toNat (m := fun _ : Fin 1 ↦ 2)
        fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩) = 2 := by
  let aHigh : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  change reservationCost counterexampleNetworkModel aHigh.toNat = 2
  rw [reservationCost_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    NetworkReservation.toNat_apply]
  dsimp [counterexampleNetworkModel, aHigh]
  norm_num

/-- Combined cost of reservation `1` against request `2` on `counterexampleNetworkModel`
equals `3 / 2`. -/
theorem combinedCost_counterexample_low_high :
    combinedCost counterexampleNetworkModel
      (NetworkReservation.toNat (m := fun _ : Fin 1 ↦ 2)
        fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩)
      (NetworkReservation.toNat (m := fun _ : Fin 1 ↦ 2)
        fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩) = 3 / 2 := by
  let aLow : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩
  let aHigh : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  change combinedCost counterexampleNetworkModel aLow.toNat aHigh.toNat = 3 / 2
  rw [combinedCost_finOne_eq, NetworkReservation.toNat_apply, NetworkReservation.toNat_apply]
  dsimp [counterexampleNetworkModel, aLow, aHigh]
  norm_num

/-- Combined cost of reservation `2` against request `2` on `counterexampleNetworkModel`
equals `1 / 2`. -/
theorem combinedCost_counterexample_high_high :
    combinedCost counterexampleNetworkModel
      (NetworkReservation.toNat (m := fun _ : Fin 1 ↦ 2)
        fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩)
      (NetworkReservation.toNat (m := fun _ : Fin 1 ↦ 2)
        fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩) = 1 / 2 := by
  let aHigh : NetworkReservation (fun _ : Fin 1 ↦ 2) :=
    fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  change combinedCost counterexampleNetworkModel aHigh.toNat aHigh.toNat = 1 / 2
  rw [combinedCost_finOne_eq, NetworkReservation.toNat_apply]
  dsimp [counterexampleNetworkModel, aHigh]
  norm_num

private lemma counterexample_cost_bounds :
    let A₁ := NetworkReservation (fun _ : Fin 1 ↦ 2)
    (∀ a : A₁, 0 ≤ reservationCost counterexampleNetworkModel a.toNat ∧
      reservationCost counterexampleNetworkModel a.toNat ≤ 2) ∧
    (∀ a b : A₁, 0 ≤ combinedCost counterexampleNetworkModel a.toNat b.toNat ∧
      combinedCost counterexampleNetworkModel a.toNat b.toNat ≤ 2) := by
  intro A₁
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · rcases eq_low_or_high a with rfl | rfl
    · rw [reservationCost_counterexample_low]
      norm_num
    · rw [reservationCost_counterexample_high]
      norm_num
  · rw [combinedCost_finOne_eq]
    dsimp [counterexampleNetworkModel]
    split_ifs <;> norm_num

private lemma counterexample_hindsight_nonempty :
    let A₁ := NetworkReservation (fun _ : Fin 1 ↦ 2)
    let C₀ : A₁ → A₁ → ℝ := fun a b ↦ combinedCost counterexampleNetworkModel a.toNat b.toNat
    let B : ℕ → A₁ := fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
    ∀ t : ℕ, (hindsightFeasibleSet C₀ B 1 t).Nonempty := by
  intro A₁ C₀ B t
  let aHigh : A₁ := fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  refine ⟨aHigh, (mem_hindsightFeasibleSet_iff C₀ B 1 t aHigh).2 fun s _ ↦ ?_⟩
  have hterm : ∀ r : ℕ, C₀ aHigh (B r) = 1 / 2 :=
    fun _ ↦ combinedCost_counterexample_high_high
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [Nat.cast_nonneg (α := ℝ) s]

private lemma counterexample_cumViolation_low (s : ℕ) :
    let A₁ := NetworkReservation (fun _ : Fin 1 ↦ 2)
    let C₀ : A₁ → A₁ → ℝ := fun a b ↦ combinedCost counterexampleNetworkModel a.toNat b.toNat
    let B : ℕ → A₁ := fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
    let aLow : A₁ := fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩
    cumViolationPenalty C₀ B 1 (s + 1) aLow = 1 / 2 := by
  intro A₁ C₀ B aLow
  rw [cumViolationPenalty_def]
  have hterm : ∀ r : ℕ, C₀ aLow (B r) - 1 = 1 / 2 := by
    intro r
    change combinedCost counterexampleNetworkModel aLow.toNat (B r).toNat - 1 = 1 / 2
    rw [combinedCost_counterexample_low_high]
    norm_num
  have hs : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hs]
  norm_num

private lemma counterexample_cumViolation_high (s : ℕ) :
    let A₁ := NetworkReservation (fun _ : Fin 1 ↦ 2)
    let C₀ : A₁ → A₁ → ℝ := fun a b ↦ combinedCost counterexampleNetworkModel a.toNat b.toNat
    let B : ℕ → A₁ := fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
    let aHigh : A₁ := fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
    cumViolationPenalty C₀ B 1 (s + 1) aHigh = 0 := by
  intro A₁ C₀ B aHigh
  rw [cumViolationPenalty_def]
  have hterm : ∀ r : ℕ, C₀ aHigh (B r) - 1 = -(1 / 2) := by
    intro r
    change combinedCost counterexampleNetworkModel aHigh.toNat (B r).toNat - 1 = -(1 / 2)
    rw [combinedCost_counterexample_high_high]
    norm_num
  have hs : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hs]
  norm_num

/-- Counterexample showing that choosing constant `lam = 2` satisfies `lam = o(T ^ (1 / 4))`
while yielding a constant time-averaged expected constraint violation penalty of `1 / 4` for all
horizons `T ≥ 1`. -/
theorem erratum_lim_const_counterexample :
    let A₁ := NetworkReservation (fun _ : Fin 1 ↦ 2)
    let _ : Nonempty A₁ := nonempty_networkReservation fun _ ↦ (by decide : 1 ≤ 2)
    let C : A₁ → ℝ := fun a ↦ reservationCost counterexampleNetworkModel a.toNat
    let C₀ : A₁ → A₁ → ℝ := fun a b ↦ combinedCost counterexampleNetworkModel a.toNat b.toNat
    let B : ℕ → A₁ := fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
    (∀ a, 0 ≤ C a ∧ C a ≤ 2) ∧
    (∀ a b, 0 ≤ C₀ a b ∧ C₀ a b ≤ 2) ∧
    (∀ t : ℕ, (hindsightFeasibleSet C₀ B 1 t).Nonempty) ∧
    Filter.Tendsto (fun T : ℕ ↦ (2 : ℝ) / (T : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) ∧
    (∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B 1 (t + 1) a)
          (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t)) / (T : ℝ) = 1 / 4) ∧
    ¬ Filter.Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B 1 (t + 1) a)
          (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t)) / (T : ℝ))
      Filter.atTop (nhds 0) := by
  intro A₁ _ C C₀ B
  let aLow : A₁ := fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩
  let aHigh : A₁ := fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  have htend_rpow : Filter.Tendsto (fun T : ℕ ↦ (2 : ℝ) / (T : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have hloss : ∀ s : ℕ, ∀ a : A₁, penalizedLoss C C₀ B 1 2 s a = 2 := by
    intro s a
    rw [penalizedLoss_def]
    rcases eq_low_or_high a with rfl | rfl
    · have hC : C aLow = 1 := reservationCost_counterexample_low
      have hV : cumViolationPenalty C₀ B 1 (s + 1) aLow = 1 / 2 :=
        counterexample_cumViolation_low s
      rw [hC, hV]
      norm_num
    · have hC : C aHigh = 2 := reservationCost_counterexample_high
      have hV : cumViolationPenalty C₀ B 1 (s + 1) aHigh = 0 :=
        counterexample_cumViolation_high s
      rw [hC, hV]
      norm_num
  have havg : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B 1 (t + 1) a)
          (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t)) / (T : ℝ) = 1 / 4 := by
    intro T hT
    have hstep : ∀ t : ℕ,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B 1 (t + 1) a)
          (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t) = 1 / 4 := by
      intro t
      let w : ℝ := Real.exp (-(1 / Real.sqrt T) * ∑ _ ∈ Finset.range t, (2 : ℝ))
      have hw_pos : 0 < w := Real.exp_pos _
      have hw_eq : ∀ a : A₁, expWeight C C₀ B 1 (1 / Real.sqrt T) 2 t a = w := by
        intro a
        rw [expWeight_def]
        congr 2
        exact Finset.sum_congr rfl fun s _ ↦ hloss s a
      have hp_eq : ∀ a : A₁,
          (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t a).toReal = 1 / 2 := by
        intro a
        rw [toReal_expAlgoDist_eq, sum_finOneTwo_eq, hw_eq a, hw_eq aLow, hw_eq aHigh]
        field_simp [hw_pos.ne']
        norm_num
      rw [expectedCost_def, sum_finOneTwo_eq, hp_eq aLow, hp_eq aHigh]
      have hVLow : cumViolationPenalty C₀ B 1 (t + 1) aLow = 1 / 2 :=
        counterexample_cumViolation_low t
      have hVHigh : cumViolationPenalty C₀ B 1 (t + 1) aHigh = 0 :=
        counterexample_cumViolation_high t
      rw [hVLow, hVHigh]
      norm_num
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hT_ne]
  have hnot : ¬ Filter.Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B 1 (t + 1) a)
          (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t)) / (T : ℝ))
      Filter.atTop (nhds 0) := by
    intro htend
    have hev : ∀ᶠ T in Filter.atTop,
        (∑ t ∈ Finset.range T,
          expectedCost (fun a ↦ cumViolationPenalty C₀ B 1 (t + 1) a)
            (expAlgoDist C C₀ B 1 (1 / Real.sqrt T) 2 t)) / (T : ℝ) = 1 / 4 :=
      Filter.eventually_atTop.2 ⟨1, havg⟩
    have htend' : Filter.Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
      htend.congr' hev
    have hzero : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend'
    norm_num at hzero
  exact ⟨counterexample_cost_bounds.1, counterexample_cost_bounds.2,
    counterexample_hindsight_nonempty, htend_rpow, havg, hnot⟩

private lemma exp_neg_div_100_lt (t : ℕ) (ht : 1000 ≤ t) :
    Real.exp (-(t : ℝ) / 100) < 1 / 100 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp10 : (100 : ℝ) < Real.exp 10 := by
    calc
      (100 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
      _ < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hle : -(t : ℝ) / 100 ≤ -10 := by
    have ht' : (1000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  calc
    Real.exp (-(t : ℝ) / 100) ≤ Real.exp (-10) := Real.exp_le_exp.2 hle
    _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
    _ < (100 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp10
    _ = 1 / 100 := by norm_num

/-- Counterexample showing that the optimal static randomized policy `PStar` can achieve a
strictly lower expected reservation cost (`3 / 2`) than the optimal deterministic hindsight policy
(`2`), and that at `T = 10000`, `η = 1 / 100`, `lam = 4` the expected regret against `PStar`
exceeds the bound `kappaParam η lam Θ * T + Real.log |A| / η`. -/
theorem erratum_exp_regret_randomized_counterexample :
    let A₁ := NetworkReservation (fun _ : Fin 1 ↦ 2)
    let _ : Nonempty A₁ := nonempty_networkReservation fun _ ↦ (by decide : 1 ≤ 2)
    let C : A₁ → ℝ := fun a ↦ reservationCost counterexampleNetworkModel a.toNat
    let C₀ : A₁ → A₁ → ℝ := fun a b ↦ combinedCost counterexampleNetworkModel a.toNat b.toNat
    let B : ℕ → A₁ := fun _ _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
    ∃ PStar : PMF A₁,
      (∀ T : ℕ, PStar ∈ randFeasibleSet C₀ B 1 T) ∧
      expectedCost C PStar = 3 / 2 ∧
      (∀ (T : ℕ), 1 ≤ T → ∀ (hG : (hindsightFeasibleSet C₀ B 1 T).Nonempty),
        optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG = 2 ∧
        expectedCost C PStar < optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG) ∧
      kappaParam (1 / 100) 4 2 * (10000 : ℝ) +
          Real.log (Fintype.card A₁) / (1 / 100 : ℝ) <
        expectedRegret C (expAlgoDist C C₀ B 1 (1 / 100) 4) PStar 10000 := by
  intro A₁ _ C C₀ B
  let aLow : A₁ := fun _ ↦ ⟨1, le_rfl, (by decide : 1 ≤ 2)⟩
  let aHigh : A₁ := fun _ ↦ ⟨2, (by decide : 1 ≤ 2), le_rfl⟩
  let pHalf : {p : A₁ → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a : A₁, p a = 1} :=
    ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by rw [sum_finOneTwo_eq]; norm_num⟩
  let PStar : PMF A₁ := (simplexEquiv A₁).symm pHalf
  have hPStar_apply : ∀ a : A₁, (PStar a).toReal = 1 / 2 := fun a ↦ by
    simp [PStar, pHalf]
  have hPStar_cost : expectedCost C PStar = 3 / 2 := by
    rw [expectedCost_def, sum_finOneTwo_eq, hPStar_apply aLow, hPStar_apply aHigh]
    change (1 / 2 : ℝ) * reservationCost counterexampleNetworkModel aLow.toNat +
      (1 / 2 : ℝ) * reservationCost counterexampleNetworkModel aHigh.toNat = 3 / 2
    rw [reservationCost_counterexample_low, reservationCost_counterexample_high]
    norm_num
  refine ⟨PStar, ?_, hPStar_cost, ?_, ?_⟩
  · intro T
    rw [mem_randFeasibleSet_iff]
    intro s _
    have hpair : ∀ r : ℕ, expectedPairCost C₀ PStar (B r) = 1 := by
      intro r
      rw [expectedPairCost_def, sum_finOneTwo_eq, hPStar_apply aLow, hPStar_apply aHigh]
      change (1 / 2 : ℝ) * combinedCost counterexampleNetworkModel aLow.toNat (B r).toNat +
        (1 / 2 : ℝ) * combinedCost counterexampleNetworkModel aHigh.toNat (B r).toNat = 1
      rw [combinedCost_counterexample_low_high, combinedCost_counterexample_high_high]
      norm_num
    simp only [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, le_refl]
  · intro T hT hG
    have haHigh_mem : aHigh ∈ hindsightFeasibleSet C₀ B 1 T := by
      rw [mem_hindsightFeasibleSet_iff]
      intro s _
      have hterm : ∀ r : ℕ, C₀ aHigh (B r) = 1 / 2 :=
        fun _ ↦ combinedCost_counterexample_high_high
      simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith [Nat.cast_nonneg (α := ℝ) s]
    have hle2 : optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG ≤ 2 := by
      calc
        optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG
          ≤ C aHigh := optimalStaticCost_le C hG haHigh_mem
        _ = 2 := reservationCost_counterexample_high
    have hge2 : 2 ≤ optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG := by
      refine le_optimalStaticCost C hG fun a ha ↦ ?_
      rcases eq_low_or_high a with ha_eq | ha_eq
      · exfalso
        have haLow : a = aLow := ha_eq
        rw [haLow, mem_hindsightFeasibleSet_iff] at ha
        have h1 := ha 1 (Finset.mem_Icc.2 ⟨le_rfl, hT⟩)
        have hlow : C₀ aLow (B 0) = 3 / 2 := combinedCost_counterexample_low_high
        simp only [Finset.range_one, Finset.sum_singleton, hlow] at h1
        norm_num at h1
      · have haHigh : a = aHigh := ha_eq
        rw [haHigh]
        exact (reservationCost_counterexample_high).ge
    have heq2 : optimalStaticCost C (hindsightFeasibleSet C₀ B 1 T) hG = 2 :=
      le_antisymm hle2 hge2
    refine ⟨heq2, ?_⟩
    rw [heq2, hPStar_cost]
    norm_num
  · have hlossLow : ∀ s : ℕ, penalizedLoss C C₀ B 1 4 s aLow = 3 := by
      intro s
      rw [penalizedLoss_def]
      have hC : C aLow = 1 := reservationCost_counterexample_low
      have hV : cumViolationPenalty C₀ B 1 (s + 1) aLow = 1 / 2 :=
        counterexample_cumViolation_low s
      rw [hC, hV]
      norm_num
    have hlossHigh : ∀ s : ℕ, penalizedLoss C C₀ B 1 4 s aHigh = 2 := by
      intro s
      rw [penalizedLoss_def]
      have hC : C aHigh = 2 := reservationCost_counterexample_high
      have hV : cumViolationPenalty C₀ B 1 (s + 1) aHigh = 0 :=
        counterexample_cumViolation_high s
      rw [hC, hV]
      norm_num
    have hpHigh_eq : ∀ t : ℕ,
        (expAlgoDist C C₀ B 1 (1 / 100) 4 t aHigh).toReal =
          1 / (1 + Real.exp (-(t : ℝ) / 100)) := by
      intro t
      rw [toReal_expAlgoDist_eq, sum_finOneTwo_eq]
      have hwH : expWeight C C₀ B 1 (1 / 100) 4 t aHigh =
          Real.exp (-(1 / 100 : ℝ) * ((t : ℝ) * 2)) := by
        rw [expWeight_def]
        simp only [hlossHigh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hwL : expWeight C C₀ B 1 (1 / 100) 4 t aLow =
          Real.exp (-(1 / 100 : ℝ) * ((t : ℝ) * 2)) * Real.exp (-(t : ℝ) / 100) := by
        rw [expWeight_def]
        simp only [hlossLow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Real.exp_add]
        congr 1
        ring
      have hexp_pos : 0 < Real.exp (-(1 / 100 : ℝ) * ((t : ℝ) * 2)) := Real.exp_pos _
      change expWeight C C₀ B 1 (1 / 100) 4 t aHigh /
        (expWeight C C₀ B 1 (1 / 100) 4 t aLow +
          expWeight C C₀ B 1 (1 / 100) 4 t aHigh) =
        1 / (1 + Real.exp (-(t : ℝ) / 100))
      rw [hwH, hwL]
      field_simp [hexp_pos.ne']
      ring
    have hdiff_eq : ∀ t : ℕ,
        expectedCost C (expAlgoDist C C₀ B 1 (1 / 100) 4 t) - expectedCost C PStar =
          (expAlgoDist C C₀ B 1 (1 / 100) 4 t aHigh).toReal - 1 / 2 := by
      intro t
      have hsum1 : (expAlgoDist C C₀ B 1 (1 / 100) 4 t aLow).toReal +
          (expAlgoDist C C₀ B 1 (1 / 100) 4 t aHigh).toReal = 1 := by
        rw [← sum_finOneTwo_eq (fun a ↦ (expAlgoDist C C₀ B 1 (1 / 100) 4 t a).toReal)]
        exact PMF.sum_toReal_eq_one _
      have hpL : (expAlgoDist C C₀ B 1 (1 / 100) 4 t aLow).toReal =
          1 - (expAlgoDist C C₀ B 1 (1 / 100) 4 t aHigh).toReal := by linarith
      rw [expectedCost_def, sum_finOneTwo_eq, hPStar_cost]
      have hCL : C aLow = 1 := reservationCost_counterexample_low
      have hCH : C aHigh = 2 := reservationCost_counterexample_high
      change (expAlgoDist C C₀ B 1 (1 / 100) 4 t aLow).toReal * C aLow +
        (expAlgoDist C C₀ B 1 (1 / 100) 4 t aHigh).toReal * C aHigh - 3 / 2 =
        (expAlgoDist C C₀ B 1 (1 / 100) 4 t aHigh).toReal - 1 / 2
      rw [hCL, hCH, hpL]
      ring
    have hterm_nonneg : ∀ t : ℕ,
        0 ≤ expectedCost C (expAlgoDist C C₀ B 1 (1 / 100) 4 t) - expectedCost C PStar := by
      intro t
      rw [hdiff_eq, hpHigh_eq]
      have hexp_le : Real.exp (-(t : ℝ) / 100) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [Nat.cast_nonneg (α := ℝ) t]
      have hpos : (0 : ℝ) < 1 + Real.exp (-(t : ℝ) / 100) := by positivity
      have hge : (1 / 2 : ℝ) ≤ 1 / (1 + Real.exp (-(t : ℝ) / 100)) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      linarith
    have hterm_tail : ∀ t : ℕ, 1000 ≤ t →
        (99 / 202 : ℝ) ≤
          expectedCost C (expAlgoDist C C₀ B 1 (1 / 100) 4 t) - expectedCost C PStar := by
      intro t ht
      rw [hdiff_eq, hpHigh_eq]
      have hexp_lt : Real.exp (-(t : ℝ) / 100) < 1 / 100 := exp_neg_div_100_lt t ht
      have hpos : (0 : ℝ) < 1 + Real.exp (-(t : ℝ) / 100) := by positivity
      have hge : (100 / 101 : ℝ) ≤ 1 / (1 + Real.exp (-(t : ℝ) / 100)) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      linarith
    have hreg_ge : (9000 : ℝ) * (99 / 202) ≤
        expectedRegret C (expAlgoDist C C₀ B 1 (1 / 100) 4) PStar 10000 := by
      rw [expectedRegret_def, ← Finset.sum_range_add_sum_Ico _ (by omega : 1000 ≤ 10000)]
      have h1 : 0 ≤ ∑ t ∈ Finset.range 1000,
          (expectedCost C (expAlgoDist C C₀ B 1 (1 / 100) 4 t) - expectedCost C PStar) :=
        Finset.sum_nonneg fun t _ ↦ hterm_nonneg t
      have h2 : (9000 : ℝ) * (99 / 202) ≤ ∑ t ∈ Finset.Ico 1000 10000,
          (expectedCost C (expAlgoDist C C₀ B 1 (1 / 100) 4 t) - expectedCost C PStar) := by
        calc
          (9000 : ℝ) * (99 / 202)
            = ∑ _ ∈ Finset.Ico 1000 10000, (99 / 202 : ℝ) := by
              simp [Nat.card_Ico]
          _ ≤ ∑ t ∈ Finset.Ico 1000 10000,
              (expectedCost C (expAlgoDist C C₀ B 1 (1 / 100) 4 t) - expectedCost C PStar) :=
            Finset.sum_le_sum fun t ht ↦ hterm_tail t (Finset.mem_Ico.1 ht).1
      linarith
    have hcard : Fintype.card A₁ = 2 := by
      simp [A₁]
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlhs : kappaParam (1 / 100) 4 2 * (10000 : ℝ) +
        Real.log (Fintype.card A₁) / (1 / 100 : ℝ) < (9000 : ℝ) * (99 / 202) := by
      rw [kappaParam_def, hcard]
      norm_num
      linarith
    exact hlhs.trans_le hreg_ge

/-- Counterexample showing that under strictly positive cost functions (`M₀.fR = M₀.fV = M₀.fT = 1`)
and budget `v = 1`, the scaled hindsight feasible set `hindsightFeasibleSet` is nonempty for all
horizons `t`, whereas the unscaled cumulative constraint `strictHindsightFeasibleSet` is empty at
horizon `T = 2`. -/
theorem erratum_hindsight_constraint_infeasible_counterexample :
    let A₀ := NetworkReservation (fun _ : Fin 1 ↦ 1)
    let M₀ : NetworkCostModel 1 := ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ 1⟩
    let C₀ : A₀ → A₀ → ℝ := fun a b ↦ combinedCost M₀ a.toNat b.toNat
    let B : ℕ → A₀ := fun _ _ ↦ ⟨1, le_rfl, le_rfl⟩
    (∀ n x, 0 < M₀.fR n x) ∧
    (∀ n x, 0 < M₀.fV n x) ∧
    (∀ n m x, 0 < M₀.fT n m x) ∧
    (∀ t : ℕ, (hindsightFeasibleSet C₀ B 1 t).Nonempty) ∧
    strictHindsightFeasibleSet C₀ B 1 2 = ∅ := by
  intro A₀ M₀ C₀ B
  have hC₀ : ∀ a b : A₀, C₀ a b = 1 := by
    intro a b
    dsimp [C₀]
    rw [combinedCost_finOne_eq]
  refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ zero_lt_one, ?_, ?_⟩
  · intro t
    let a₀ : A₀ := fun _ ↦ ⟨1, le_rfl, le_rfl⟩
    refine ⟨a₀, (mem_hindsightFeasibleSet_iff C₀ B 1 t a₀).2 fun s _ ↦ ?_⟩
    simp [hC₀]
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_strictHindsightFeasibleSet_iff] at ha
    have h2 := ha 2 (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    simp only [hC₀, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    norm_num at h2

end Counterexamples

end Papers.arxiv_2405_02373

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.MultipartyAndBLQ
public import Papers.arxiv_2410_20094.Problems

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_20094.RandomProjections

/-!
# Communication and Bilinear Query Upper Bounds for Matrix Rank

Formalization of Section 3.7 and `thm:RANK-upperbound` (Section 1.1) of Alexander A. Sherstov and
Andrey A. Storozhenko, *The Communication Complexity of Approximating Matrix Rank*
(`arXiv:2410.20094`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.rankTotalMulti`: total `t`-party matrix rank problem
  `RANK_r^{F, n, m, t}`.

## Main results

* `nihRcc_min_rank_le` (`thm:RANK-upperbound-high-accuracy`): `t`-party upper bound for
  `min(rk(∑ A_i), R)`.
* `nihRcc_rankTotalMulti_le`, `rcc_rankTotal_le` (`cor:RANK-upperbound-high-accuracy`):
  high-accuracy multiparty and two-party upper bounds for total rank.
* `blq_rankTotal_le` (`thm:BLQ-upper`): bilinear query upper bound for total rank.
* `rcc_rankTotal_two_bit` (`thm:RANK-upperbound-2bit`): 2-bit randomized upper bound with
  advantage `Ω(q^{-r})`.
* `rcc_rankTotal_upperbound` (`thm:RANK-upperbound`): combined two-party upper bound.
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib Cslib.Communication Cslib.Probability

/-! ### Section 3.7: Communication and bilinear query upper bounds for the rank problem -/

section RankUpperBounds

/-- Core random-sketching bound (`eq:lower-bound-tight-rank-protocol`, `ff-rank.tex:3349`):
for `A ∈ F^{n × m}`, `R ≤ min n m`, `ε ∈ (0, 1)`, and `Δ = ⌈log_q(8 / ε)⌉₊`,
uniform random `X ∈ F^{(R + Δ) × n}` and `Y ∈ F^{m × (R + Δ)}` satisfy
`Pr[rk(X A Y) < min(rk A, R)] ≤ ε`, while `rk(X A Y) ≤ rk A` deterministically. -/
private theorem prob_rank_sketch_lt_le (F : Type*) [Field F] [Fintype F]
    {n m R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : Matrix (Fin n) (Fin m) F) :
    let d := R + Nat.ceil (Real.logb (Fintype.card F : ℝ) (8 / ε))
    (((PMF.uniformOfFintype (Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F)).toOuterMeasure
        {XY | (XY.1 * A * XY.2).rank < min A.rank R}).toReal) ≤ ε := by
  classical
  intro d
  set q : ℝ := (Fintype.card F : ℝ)
  set Δ : ℕ := Nat.ceil (Real.logb q (8 / ε))
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqΔ : 8 / ε ≤ q ^ Δ := by
    have hle : Real.logb q (8 / ε) ≤ (Δ : ℝ) := Nat.le_ceil _
    calc 8 / ε = q ^ Real.logb q (8 / ε) := (Real.rpow_logb hq0 hq1.ne' (by positivity)).symm
      _ ≤ q ^ (Δ : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le hle
      _ = q ^ Δ := Real.rpow_natCast q Δ
  have h4q : 4 * q ^ (-((Δ + 1 : ℕ) : ℤ)) ≤ ε / 2 := by
    rw [_root_.zpow_neg, zpow_natCast, pow_succ, ← div_eq_mul_inv]
    have hden : 8 / ε * 2 ≤ q ^ Δ * q := mul_le_mul hqΔ hq2 (by norm_num) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : 4 ≤ (ε / 2) * (8 / ε * 2) := by field_simp [hε0.ne']; norm_num
    nlinarith
  have hN1_pos : (0 : ℝ) < Fintype.card (Matrix (Fin d) (Fin n) F) := by
    exact_mod_cast Fintype.card_pos
  have hN2_pos : (0 : ℝ) < Fintype.card (Matrix (Fin m) (Fin d) F) := by
    exact_mod_cast Fintype.card_pos
  have hleft :
      (#{X : Matrix (Fin d) (Fin n) F | (X * A).rank < min A.rank R} : ℝ) /
        (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤ ε / 2 := by
    set t : ℤ := (min A.rank R : ℤ) - 1
    have ht : t ≤ min (A.rank : ℤ) (d : ℤ) := by dsimp only [t, d]; omega
    have hfilt : #{X : Matrix (Fin d) (Fin n) F | (X * A).rank < min A.rank R} =
        #{X : Matrix (Fin d) (Fin n) F | ((X * A).rank : ℤ) ≤ t} := by
      congr 1; ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]; omega
    rw [hfilt]
    refine (prob_rank_mul_left_le F (d := d) A ht).trans ?_
    have hexp : -(((A.rank : ℤ) - t) * ((d : ℤ) - t)) ≤ -((Δ + 1 : ℕ) : ℤ) := by
      have ha : (1 : ℤ) ≤ (A.rank : ℤ) - t := by dsimp only [t]; omega
      have hb : ((Δ + 1 : ℕ) : ℤ) ≤ (d : ℤ) - t := by dsimp only [t, d, Δ, q]; omega
      nlinarith
    exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq1.le hexp) (by norm_num)).trans h4q
  have hright (X : Matrix (Fin d) (Fin n) F) :
      (#{Y : Matrix (Fin m) (Fin d) F | (X * A * Y).rank < min (X * A).rank R} : ℝ) /
        (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ) ≤ ε / 2 := by
    set t : ℤ := (min (X * A).rank R : ℤ) - 1
    have ht : t ≤ min ((X * A).rank : ℤ) (d : ℤ) := by dsimp only [t, d]; omega
    have hfilt : #{Y : Matrix (Fin m) (Fin d) F | (X * A * Y).rank < min (X * A).rank R} =
        #{Y : Matrix (Fin m) (Fin d) F | ((X * A * Y).rank : ℤ) ≤ t} := by
      congr 1; ext Y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]; omega
    rw [hfilt]
    refine (prob_rank_mul_right_le F (d := d) (X * A) ht).trans ?_
    have hexp : -((((X * A).rank : ℤ) - t) * ((d : ℤ) - t)) ≤ -((Δ + 1 : ℕ) : ℤ) := by
      have ha : (1 : ℤ) ≤ ((X * A).rank : ℤ) - t := by dsimp only [t]; omega
      have hb : ((Δ + 1 : ℕ) : ℤ) ≤ (d : ℤ) - t := by dsimp only [t, d, Δ, q]; omega
      nlinarith
    exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq1.le hexp) (by norm_num)).trans h4q
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hunif (XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F) :
      ((PMF.uniformOfFintype (Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F)) XY).toReal =
        ((Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ))⁻¹ := by
    simp [PMF.uniformOfFintype_apply, Fintype.card_prod]
  simp_rw [hunif, Set.mem_ofPred_eq]
  have hsum_card :
      (∑ XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F,
        if (XY.1 * A * XY.2).rank < min A.rank R then
          ((Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) *
            (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ))⁻¹
        else 0) =
      (#{XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F |
          (XY.1 * A * XY.2).rank < min A.rank R} : ℝ) /
        ((Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [hsum_card]
  have hbad_le :
      (#{XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F |
          (XY.1 * A * XY.2).rank < min A.rank R} : ℝ) ≤
      (#{X : Matrix (Fin d) (Fin n) F | (X * A).rank < min A.rank R} : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ) +
      ∑ X : Matrix (Fin d) (Fin n) F,
        (#{Y : Matrix (Fin m) (Fin d) F | (X * A * Y).rank < min (X * A).rank R} : ℝ) := by
    have hnat :
        #{XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F |
            (XY.1 * A * XY.2).rank < min A.rank R} ≤
        #{X : Matrix (Fin d) (Fin n) F | (X * A).rank < min A.rank R} *
          Fintype.card (Matrix (Fin m) (Fin d) F) +
        ∑ X : Matrix (Fin d) (Fin n) F,
          #{Y : Matrix (Fin m) (Fin d) F | (X * A * Y).rank < min (X * A).rank R} := by
      have hsub :
          Finset.univ.filter (fun XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F ↦
              (XY.1 * A * XY.2).rank < min A.rank R) ⊆
          (Finset.univ.filter fun X : Matrix (Fin d) (Fin n) F ↦ (X * A).rank < min A.rank R) ×ˢ
              Finset.univ ∪
          Finset.univ.biUnion (fun X : Matrix (Fin d) (Fin n) F ↦
            ({X} : Finset _) ×ˢ Finset.univ.filter (fun Y : Matrix (Fin m) (Fin d) F ↦
              (X * A * Y).rank < min (X * A).rank R)) := by
        intro ⟨X, Y⟩ hXY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hXY
        change (X * A * Y).rank < min A.rank R at hXY
        rw [Finset.mem_union]
        by_cases hX : (X * A).rank < min A.rank R
        · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩,
            Finset.mem_univ _⟩)
        · push Not at hX
          refine Or.inr (Finset.mem_biUnion.mpr ⟨X, Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_singleton_self X,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le hXY (le_min hX (min_le_right _ _))⟩⟩⟩)
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_univ]
      refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
      refine Finset.sum_le_sum fun X _ ↦ ?_
      rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact_mod_cast hnat
  calc (#{XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F |
          (XY.1 * A * XY.2).rank < min A.rank R} : ℝ) /
        ((Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ))
      ≤ ((#{X : Matrix (Fin d) (Fin n) F | (X * A).rank < min A.rank R} : ℝ) *
            (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ) +
          ∑ X : Matrix (Fin d) (Fin n) F,
            (#{Y : Matrix (Fin m) (Fin d) F | (X * A * Y).rank < min (X * A).rank R} : ℝ)) /
        ((Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ)) :=
        div_le_div_of_nonneg_right hbad_le (by positivity)
    _ = (#{X : Matrix (Fin d) (Fin n) F | (X * A).rank < min A.rank R} : ℝ) /
          (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) +
        (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ)⁻¹ *
          ∑ X : Matrix (Fin d) (Fin n) F,
            (#{Y : Matrix (Fin m) (Fin d) F | (X * A * Y).rank < min (X * A).rank R} : ℝ) /
              (Fintype.card (Matrix (Fin m) (Fin d) F) : ℝ) := by
        rw [add_div, mul_div_mul_right _ _ hN2_pos.ne', Finset.mul_sum, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun X _ ↦ by ring
    _ ≤ ε / 2 + (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ)⁻¹ *
          ∑ _X : Matrix (Fin d) (Fin n) F, (ε / 2) := by
        refine add_le_add hleft (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun X _ ↦ hright X) (by positivity))
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN1_pos.ne', one_mul]; ring

private theorem rank_mul_le_left {F : Type*} [Field F] {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) F) (N : Matrix (Fin b) (Fin c) F) :
    (M * N).rank ≤ N.rank := by
  change finrank F (LinearMap.range (M * N).mulVecLin) ≤ finrank F (LinearMap.range N.mulVecLin)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

private theorem rank_mul_le_right {F : Type*} [Field F] {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) F) (N : Matrix (Fin b) (Fin c) F) :
    (M * N).rank ≤ M.rank := by
  rw [← Matrix.rank_transpose (M * N), Matrix.transpose_mul, ← Matrix.rank_transpose M]
  exact rank_mul_le_left Nᵀ Mᵀ

private theorem clog_two_card_matrix_le {F : Type*} [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    (Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℝ) ≤
      2 * (d : ℝ) ^ 2 * Real.logb 2 (Fintype.card F) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq2
  have hcard : Fintype.card (Matrix (Fin d) (Fin d) F) = Fintype.card F ^ (d ^ 2) := by
    change Fintype.card (Fin d → Fin d → F) = Fintype.card F ^ d ^ 2
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]
  rw [hcard]
  have hle : Nat.clog 2 (Fintype.card F ^ (d ^ 2)) ≤
      Nat.ceil ((d : ℝ) ^ 2 * Real.logb 2 q) := by
    refine Nat.clog_le_iff_le_pow one_lt_two |>.mpr ?_
    have hR : q ^ (d ^ 2) ≤ (2 : ℝ) ^ (Nat.ceil ((d : ℝ) ^ 2 * Real.logb 2 q) : ℕ) := by
      have h1 : q ^ (d ^ 2) = (2 : ℝ) ^ ((d : ℝ) ^ 2 * Real.logb 2 q) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith), ← Real.rpow_natCast]
        congr 1; push_cast; rfl
      rw [h1, ← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil _)
    dsimp only [q] at hR
    exact_mod_cast hR
  have hceil : (Nat.ceil ((d : ℝ) ^ 2 * Real.logb 2 q) : ℝ) <
      (d : ℝ) ^ 2 * Real.logb 2 q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have h1 : (Nat.clog 2 (Fintype.card F ^ (d ^ 2)) : ℝ) ≤
      (Nat.ceil ((d : ℝ) ^ 2 * Real.logb 2 q) : ℝ) := by exact_mod_cast hle
  nlinarith

/-- **Multiparty high-accuracy rank upper bound** (`thm:RANK-upperbound-high-accuracy`,
`ff-rank.tex:3320`): there is an absolute constant `C > 0` such that for any finite field `F`,
`R ≤ min n m`, `t ≥ 2`, and `ε ∈ (0, 1)`, the `t`-party NIH randomized communication complexity of
computing `min(rk(∑ A_i), R)` with error `ε` is at most
`C * t * (R + ⌈log_q(1 / ε)⌉₊)^2 * log₂ q`. -/
theorem nihRcc_min_rank_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m R t : ℕ} {ε : ℝ},
      R ≤ min n m → 2 ≤ t → 0 < ε → ε < 1 →
      nihRccFun (t := t) ε
          (fun A : Fin t → Matrix (Fin n) (Fin m) F ↦ min (∑ i : Fin t, A i).rank R) ≤
        Nat.ceil (C * (t : ℝ) *
          ((R + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (Fintype.card F)) := by
  refine ⟨32, by norm_num, fun F _ _ n m R t ε _ _ hε0 hε1 ↦ ?_⟩
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set Δ : ℕ := Nat.ceil (Real.logb q (8 / ε))
  set d : ℕ := R + Δ
  let protOf : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F →
      NIHProtocol t (Matrix (Fin n) (Fin m) F) ℕ :=
    fun XY ↦ NIHProtocol.broadcastAll
      (fun _ A ↦ XY.1 * A * XY.2)
      (fun Ms ↦ min (∑ i : Fin t, Ms i).rank R)
  let μ : PMF (NIHProtocol t (Matrix (Fin n) (Fin m) F) ℕ) :=
    (PMF.uniformOfFintype (Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F)).map protOf
  have heval (XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F)
      (A : Fin t → Matrix (Fin n) (Fin m) F) :
      (protOf XY).eval A = min (XY.1 * (∑ i : Fin t, A i) * XY.2).rank R := by
    simp only [protOf, NIHProtocol.eval_broadcastAll, Matrix.mul_sum, Matrix.sum_mul]
  have hsol : (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) ℕ).Solves μ ε
      (fun A z ↦ min (∑ i : Fin t, A i).rank R = z) Set.univ := by
    intro A _
    rw [RandomizedCost.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply]
    have hsub : protOf ⁻¹' {p | ¬min (∑ i : Fin t, A i).rank R = p.eval A} ⊆
        {XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F |
          (XY.1 * (∑ i : Fin t, A i) * XY.2).rank < min (∑ i : Fin t, A i).rank R} := by
      intro XY hXY
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, heval] at hXY ⊢
      have hle : (XY.1 * (∑ i : Fin t, A i) * XY.2).rank ≤ (∑ i : Fin t, A i).rank :=
        (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
      omega
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub))).trans
      (prob_rank_sketch_lt_le F hε0 hε1 (∑ i : Fin t, A i))
  have hΔ_ge1 : 1 ≤ Δ := by
    have hgt : 1 < 8 / ε := by rw [one_lt_div hε0]; linarith
    have hpos : 0 < Real.logb q (8 / ε) := Real.logb_pos hq1 hgt
    exact Nat.ceil_pos.mpr hpos
  have hΔ0_ge1 : 1 ≤ Nat.ceil (Real.logb q (1 / ε)) := by
    have hgt : 1 < 1 / ε := by rw [one_lt_div hε0]; linarith
    exact Nat.ceil_pos.mpr (Real.logb_pos hq1 hgt)
  have hΔ_le : Δ ≤ Nat.ceil (Real.logb q (1 / ε)) + 3 := by
    have hlog8 : Real.logb q 8 ≤ 3 := by
      have : (8 : ℝ) ≤ q ^ (3 : ℕ) := by
        have h23 : (2 : ℝ) ^ (3 : ℕ) ≤ q ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2 3
        linarith [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
      calc Real.logb q 8 ≤ Real.logb q (q ^ (3 : ℕ)) :=
            Real.logb_le_logb_of_le hq1 (by norm_num) this
        _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one hq1]; norm_num
    have hlogeq : Real.logb q (8 / ε) = Real.logb q 8 + Real.logb q (1 / ε) := by
      rw [show (8 : ℝ) / ε = 8 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity)]
    have hle1 : Real.logb q (8 / ε) ≤ (Nat.ceil (Real.logb q (1 / ε)) + 3 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (Real.logb q (1 / ε))]
    exact Nat.ceil_le.mpr hle1
  have hdepth_le :
      (t * Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℕ) ≤
      Nat.ceil (32 * (t : ℝ) *
        ((R + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
    have hd_ge1 : 1 ≤ d := by dsimp only [d]; omega
    have hd_le : d ≤ 4 * (R + Nat.ceil (Real.logb q (1 / ε))) := by dsimp only [d]; omega
    have hd_leR : (d : ℝ) ≤ 4 * ((R + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) := by
      exact_mod_cast hd_le
    have hlog2_nn : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1.le
    have hclog : (Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℝ) ≤
        2 * (d : ℝ) ^ 2 * Real.logb 2 q := clog_two_card_matrix_le (F := F) d hd_ge1
    have hreal : ((t * Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℕ) : ℝ) ≤
        32 * (t : ℝ) * ((R + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q := by
      rw [Nat.cast_mul]
      have hsq : (d : ℝ) ^ 2 ≤ 16 * ((R + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hclog' : (Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℝ) ≤
          32 * ((R + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hclog' (Nat.cast_nonneg (α := ℝ) t)
      linarith
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  have hmax : PMF.maxCost (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) ℕ).cost μ ≤
      (t * Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℕ∞) := by
    refine Cslib.Probability.PMF.maxCost_map_le_of_le NIHProtocol.depth protOf _ fun XY _ ↦ ?_
    exact_mod_cast NIHProtocol.depth_broadcastAll_le _ _
  calc nihRccFun (t := t) ε
        (fun A : Fin t → Matrix (Fin n) (Fin m) F ↦ min (∑ i : Fin t, A i).rank R)
      ≤ PMF.maxCost (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) ℕ).cost μ :=
        RandomizedCost.ecomplexity_le_maxCost hsol
    _ ≤ (t * Nat.clog 2 (Fintype.card (Matrix (Fin d) (Fin d) F)) : ℕ∞) := hmax
    _ ≤ Nat.ceil (32 * (t : ℝ) *
          ((R + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
        exact_mod_cast hdepth_le

/-- Total `t`-party matrix rank problem `RANK_r^{F, n, m, t}(A_1, ..., A_t)`:
`-1` (`false`) iff `rk(∑ A_i) ≤ r`, `+1` (`true`) iff `rk(∑ A_i) > r` (`ff-rank.tex:3359`). -/
@[expose] noncomputable def rankTotalMulti (F : Type*) [Field F] (n m r t : ℕ)
    (A : Fin t → Matrix (Fin n) (Fin m) F) : Option Bool :=
  some (decide (r < (∑ i : Fin t, A i).rank))

/-- Convert a 2-party NIH protocol into a standard two-party `Protocol` with identical depth. -/
private def nihTwoToProtocol {X Z : Type*} : NIHProtocol 2 X Z → Protocol X X Z
  | NIHProtocol.output z => Protocol.output z
  | NIHProtocol.speak i send p₀ p₁ =>
      if i = 0 then Protocol.alice send (nihTwoToProtocol p₀) (nihTwoToProtocol p₁)
      else Protocol.bob send (nihTwoToProtocol p₀) (nihTwoToProtocol p₁)

private theorem run_nihTwoToProtocol {X Z : Type*} (p : NIHProtocol 2 X Z) (x y : X) :
    (nihTwoToProtocol p).run x y = p.eval ![x, y] := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [nihTwoToProtocol, NIHProtocol.eval_speak]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, Protocol.run_alice, Matrix.cons_val_zero]
      by_cases hx : send x = true <;> simp [hx, ih₀, ih₁]
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Protocol.run_bob,
        Matrix.cons_val_one]
      by_cases hy : send y = true <;> simp [hy, ih₀, ih₁]

private theorem depth_nihTwoToProtocol {X Z : Type*} (p : NIHProtocol 2 X Z) :
    (nihTwoToProtocol p).depth = p.depth := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [nihTwoToProtocol, NIHProtocol.depth_speak]
    split_ifs <;> simp [Protocol.depth, ih₀, ih₁]

/-- **Multiparty high-accuracy upper bound for total rank** (`cor:RANK-upperbound-high-accuracy`,
`eq:RANK-upper-total-multiparty`, `ff-rank.tex:3374`):
`R_ε(RANK_r^{F, n, m, t}) ≤ C * t * (r + ⌈log_q(1 / ε)⌉₊)^2 * log₂ q`. -/
theorem nihRcc_rankTotalMulti_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r t : ℕ} {ε : ℝ},
      r < min n m → 2 ≤ t → 0 < ε → ε < 1 / 2 →
      nihRcc (t := t) ε (rankTotalMulti F n m r t) ≤
        Nat.ceil (C * (t : ℝ) *
          ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (Fintype.card F)) := by
  obtain ⟨C, hC, hmin⟩ := nihRcc_min_rank_le
  refine ⟨4 * C, by positivity, fun F _ _ n m r t ε hr ht hε0 hε1 ↦ ?_⟩
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hR : r + 1 ≤ min n m := Nat.succ_le_of_lt hr
  have hbd := hmin F hR ht hε0 (by linarith)
  obtain ⟨μ, hsol, hmax⟩ := RandomizedCost.ecomplexity_le_iff.mp hbd
  let μ' : PMF (NIHProtocol t (Matrix (Fin n) (Fin m) F) Bool) :=
    μ.map (NIHProtocol.map fun k ↦ decide (r < k))
  have hsol' : (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) Bool).Solves μ' ε
      (nihPartialRel (rankTotalMulti F n m r t)) Set.univ := by
    rw [nih_solves_partialRel_iff hε0.le]
    intro A b hF
    simp only [rankTotalMulti, Option.some.injEq] at hF
    subst hF
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (NIHProtocol.map fun k ↦ decide (r < k)) ⁻¹'
          {p | p.eval A ≠ decide (r < (∑ i : Fin t, A i).rank)} ⊆
        {p : NIHProtocol t (Matrix (Fin n) (Fin m) F) ℕ |
          ¬min (∑ i : Fin t, A i).rank (r + 1) = p.eval A} := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, NIHProtocol.eval_map] at hp ⊢
      intro heq
      rw [← heq] at hp
      apply hp
      simp only [decide_eq_decide]
      omega
    have hA := hsol A trivial
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub))).trans hA
  have hmax' : PMF.maxCost (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) Bool).cost μ' ≤
      PMF.maxCost (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) ℕ).cost μ := by
    refine Cslib.Probability.PMF.maxCost_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    change ((NIHProtocol.map (fun k ↦ decide (r < k)) q').depth : ℕ∞) ≤
      PMF.maxCost NIHProtocol.depth μ
    rw [NIHProtocol.depth_map]
    exact Cslib.Probability.PMF.le_maxCost hq'
  have hΔ_ge1 : 1 ≤ Nat.ceil (Real.logb q (1 / ε)) := by
    have hgt : 1 < 1 / ε := by rw [one_lt_div hε0]; linarith
    exact Nat.ceil_pos.mpr (Real.logb_pos hq1 hgt)
  have hceil_le :
      Nat.ceil (C * (t : ℝ) *
        ((r + 1 + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q) ≤
      Nat.ceil (4 * C * (t : ℝ) *
        ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
    refine Nat.ceil_mono ?_
    have hle : (r + 1 + Nat.ceil (Real.logb q (1 / ε)) : ℕ) ≤
        2 * (r + Nat.ceil (Real.logb q (1 / ε))) := by omega
    have hleR : ((r + 1 + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ≤
        2 * ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) := by exact_mod_cast hle
    have hsq : ((r + 1 + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 ≤
        4 * ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (r + 1 + Nat.ceil (Real.logb q (1 / ε)))]
    have hlog2 : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1.le
    have hCt : 0 ≤ C * (t : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hCt]
  calc nihRcc (t := t) ε (rankTotalMulti F n m r t)
      ≤ PMF.maxCost (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) Bool).cost μ' :=
        RandomizedCost.ecomplexity_le_maxCost hsol'
    _ ≤ PMF.maxCost (NIHProtocol.randomizedCost t (Matrix (Fin n) (Fin m) F) ℕ).cost μ := hmax'
    _ ≤ Nat.ceil (C * (t : ℝ) *
          ((r + 1 + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := hmax
    _ ≤ Nat.ceil (4 * C * (t : ℝ) *
          ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
        exact_mod_cast hceil_le

/-- **Two-party high-accuracy upper bound for total rank** (`cor:RANK-upperbound-high-accuracy`,
`eq:RANK-upper-total`, `ff-rank.tex:3366`):
`R_ε(RANK_0^{F, n, m}) ≤ C log₂(1 / ε)` and for `r ≥ 1`,
`R_ε(RANK_r^{F, n, m}) ≤ C (r + ⌈log_q(1 / ε)⌉₊)^2 log₂ q`. -/
theorem rcc_rankTotal_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r : ℕ} {ε : ℝ},
      r < min n m → 0 < ε → ε < 1 / 2 →
      (r = 0 → rcc ε (rankTotal F n m 0) ≤ Nat.ceil (C * Real.logb 2 (1 / ε))) ∧
      (1 ≤ r → rcc ε (rankTotal F n m r) ≤
        Nat.ceil (C * ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (Fintype.card F))) := by
  obtain ⟨Cm, hCm, hmulti⟩ := nihRcc_rankTotalMulti_le
  refine ⟨max 4 (2 * Cm), by positivity, fun F _ _ n m r ε hr hε0 hε1 ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    classical
    have hred : CommReduces (rankTotal F n m 0)
        (fun A B : Matrix (Fin n) (Fin m) F ↦ (some (decide (A = B))).map (! ·)) := by
      refine ⟨id, Neg.neg, fun A B b h ↦ ?_⟩
      simp only [rankTotal_apply, id_eq, Option.map_some, Option.some.injEq] at h ⊢
      have hrk : (0 < (A + B).rank) ↔ (A ≠ -B) := by
        constructor
        · intro hpos heq; rw [heq, neg_add_cancel, Matrix.rank_zero] at hpos; omega
        · intro hne
          by_contra h0
          have hzr : (A + B).rank = 0 := by omega
          have hzero : A + B = 0 := by
            ext i j
            have hlin : (A + B).mulVecLin = 0 := by
              rw [LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hzr)]
            have hv := congrFun (congrArg (fun f : (Fin m → F) →ₗ[F] (Fin n → F) ↦
              f (Pi.single j 1)) hlin) i
            simpa [Matrix.mulVec_single] using hv
          exact hne (eq_neg_of_add_eq_zero_left hzero)
      rw [← h]
      cases hdec : decide (A = -B) <;> simp_all
    have h1 := (rcc_le_of_reduction hε0.le hred).trans (le_of_eq (rcc_neg hε0.le))
    have h2 := h1.trans (rcc_equality_le (X := Matrix (Fin n) (Fin m) F) hε0)
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (1 / ε) :=
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (1 / ε) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    have hceil : 2 * Nat.ceil (Real.logb 2 (1 / ε)) ≤
        Nat.ceil (max 4 (2 * Cm) * Real.logb 2 (1 / ε)) := by
      have h1' : (2 * Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) ≤
          4 * Real.logb 2 (1 / ε) := by
        have hlt := Nat.ceil_lt_add_one (a := Real.logb 2 (1 / ε)) (by linarith)
        linarith
      have h2' : 4 * Real.logb 2 (1 / ε) ≤ max 4 (2 * Cm) * Real.logb 2 (1 / ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have hR : ((2 * Nat.ceil (Real.logb 2 (1 / ε)) : ℕ) : ℝ) ≤
          (Nat.ceil (max 4 (2 * Cm) * Real.logb 2 (1 / ε)) : ℝ) := by
        push_cast; exact (h1'.trans h2').trans (Nat.le_ceil _)
      exact_mod_cast hR
    exact h2.trans (by exact_mod_cast hceil)
  · intro _
    have hbd := hmulti F (t := 2) hr le_rfl hε0 hε1
    obtain ⟨μ, hsol, hmax⟩ := RandomizedCost.ecomplexity_le_iff.mp hbd
    let μ' : PublicCoin (Matrix (Fin n) (Fin m) F) (Matrix (Fin n) (Fin m) F) Bool :=
      μ.map nihTwoToProtocol
    have hsol' : μ'.Solves ε (partialRel (rankTotal F n m r)) Set.univ Set.univ := by
      rw [publicCoin_solves_partialRel_iff hε0.le]
      intro A B b hF
      have hF2 : rankTotalMulti F n m r 2 ![A, B] = some b := by
        simpa [rankTotalMulti, rankTotal_apply, Fin.sum_univ_two] using hF
      have hμ := (nih_solves_partialRel_iff hε0.le).mp hsol ![A, B] b hF2
      have hpre : nihTwoToProtocol ⁻¹' {p | p.run A B ≠ b} =
          {p : NIHProtocol 2 (Matrix (Fin n) (Fin m) F) Bool | p.eval ![A, B] ≠ b} := by
        ext p; simp [run_nihTwoToProtocol]
      simpa [μ', PMF.toOuterMeasure_map_apply, hpre] using hμ
    have hdepth' : μ'.depth ≤
        PMF.maxCost (NIHProtocol.randomizedCost 2 (Matrix (Fin n) (Fin m) F) Bool).cost μ := by
      refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
      obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      change ((nihTwoToProtocol q').depth : ℕ∞) ≤ PMF.maxCost NIHProtocol.depth μ
      rw [depth_nihTwoToProtocol]
      exact Cslib.Probability.PMF.le_maxCost hq'
    have hceil :
        Nat.ceil (Cm * (2 : ℝ) *
          ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (Fintype.card F)) ≤
        Nat.ceil (max 4 (2 * Cm) *
          ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (Fintype.card F)) := by
      refine Nat.ceil_mono ?_
      have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
      have hlog2 : 0 ≤ Real.logb 2 (Fintype.card F : ℝ) := Real.logb_nonneg (by norm_num) hq1.le
      have hle : Cm * 2 ≤ max 4 (2 * Cm) := by linarith [le_max_right (4 : ℝ) (2 * Cm)]
      have hfac : 0 ≤ ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (Fintype.card F) := by positivity
      calc Cm * 2 * ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
            Real.logb 2 (Fintype.card F)
          = (Cm * 2) * (((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
            Real.logb 2 (Fintype.card F)) := by ring
        _ ≤ max 4 (2 * Cm) *
            (((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
              Real.logb 2 (Fintype.card F)) := mul_le_mul_of_nonneg_right hle hfac
        _ = _ := by ring
    calc rcc ε (rankTotal F n m r)
        ≤ μ'.depth := rcc_le_depth hsol'
      _ ≤ PMF.maxCost (NIHProtocol.randomizedCost 2 (Matrix (Fin n) (Fin m) F) Bool).cost μ :=
          hdepth'
      _ ≤ Nat.ceil (Cm * (2 : ℝ) *
            ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
            Real.logb 2 (Fintype.card F)) := by simpa using hmax
      _ ≤ Nat.ceil (max 4 (2 * Cm) *
            ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2 *
            Real.logb 2 (Fintype.card F)) := by exact_mod_cast hceil

/-- **Bilinear query upper bound for total rank** (`thm:BLQ-upper`, `ff-rank.tex:3398`):
there is an absolute constant `C > 0` such that for any finite field `F`, `r < min n m`, and
`ε ∈ (0, 1/2)`, `BLQ_ε(A ↦ [rk A > r]) ≤ C (r + ⌈log_q(1 / ε)⌉₊)^2`. -/
theorem blq_rankTotal_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r : ℕ} {ε : ℝ},
      r < min n m → 0 < ε → ε < 1 / 2 →
      blq ε (fun A : Matrix (Fin n) (Fin m) F ↦ some (decide (r < A.rank))) ≤
        Nat.ceil (C * ((r + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / ε)) : ℕ) : ℝ) ^ 2) := by
  refine ⟨64, by norm_num, fun F _ _ n m r ε _ hε0 hε1 ↦ ?_⟩
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  set R : ℕ := r + 1
  set Δ : ℕ := Nat.ceil (Real.logb q (8 / ε))
  set d : ℕ := R + Δ
  let e : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm
  let treeOf : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F → BLQTree F n m Bool :=
    fun XY ↦ BLQTree.ofQueries
      (fun idx ↦ fun i ↦ XY.1 (e idx).1 i)
      (fun idx ↦ fun j ↦ XY.2 j (e idx).2)
      (fun ans ↦ decide (r < (Matrix.of fun a b ↦ ans (e.symm (a, b))).rank))
  have heval (XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F)
      (A : Matrix (Fin n) (Fin m) F) :
      (treeOf XY).eval A = decide (r < (XY.1 * A * XY.2).rank) := by
    rcases XY with ⟨X, Y⟩
    simp only [treeOf, BLQTree.eval_ofQueries]
    have hM : (Matrix.of fun a b ↦ dotProduct (fun i ↦ X (e (e.symm (a, b))).1 i)
        (A *ᵥ fun j ↦ Y j (e (e.symm (a, b))).2)) = X * A * Y := by
      ext a b
      simp only [Matrix.of_apply, Equiv.apply_symm_apply, Matrix.mul_apply, Matrix.mulVec,
        dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hM]
  let μ : PMF (BLQTree F n m Bool) :=
    (PMF.uniformOfFintype (Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F)).map treeOf
  have hsol : (BLQTree.randomizedCost F n m Bool).Solves μ ε
      (blqPartialRel (fun A : Matrix (Fin n) (Fin m) F ↦ some (decide (r < A.rank)))) Set.univ := by
    rw [blq_solves_partialRel_iff hε0.le]
    intro A b hb
    simp only [Option.some.injEq] at hb
    subst hb
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : treeOf ⁻¹' {T | T.eval A ≠ decide (r < A.rank)} ⊆
        {XY : Matrix (Fin d) (Fin n) F × Matrix (Fin m) (Fin d) F |
          (XY.1 * A * XY.2).rank < min A.rank R} := by
      intro XY hXY
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, heval] at hXY ⊢
      have hle : (XY.1 * A * XY.2).rank ≤ A.rank :=
        (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
      by_contra hge
      apply hXY
      simp only [decide_eq_decide]
      dsimp only [R] at hge
      omega
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub))).trans
      (prob_rank_sketch_lt_le F hε0 (by linarith) A)
  have hΔ0_ge1 : 1 ≤ Nat.ceil (Real.logb q (1 / ε)) := by
    have hgt : 1 < 1 / ε := by rw [one_lt_div hε0]; linarith
    exact Nat.ceil_pos.mpr (Real.logb_pos hq1 hgt)
  have hΔ_le : Δ ≤ Nat.ceil (Real.logb q (1 / ε)) + 3 := by
    have hlog8 : Real.logb q 8 ≤ 3 := by
      have : (8 : ℝ) ≤ q ^ (3 : ℕ) := by
        have h23 : (2 : ℝ) ^ (3 : ℕ) ≤ q ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2 3
        linarith [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
      calc Real.logb q 8 ≤ Real.logb q (q ^ (3 : ℕ)) :=
            Real.logb_le_logb_of_le hq1 (by norm_num) this
        _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one hq1]; norm_num
    have hlogeq : Real.logb q (8 / ε) = Real.logb q 8 + Real.logb q (1 / ε) := by
      rw [show (8 : ℝ) / ε = 8 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity)]
    exact Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil (Real.logb q (1 / ε))])
  have hdd : d * d ≤ 64 * (r + Nat.ceil (Real.logb q (1 / ε))) ^ 2 := by
    have hd_le : d ≤ 8 * (r + Nat.ceil (Real.logb q (1 / ε))) := by dsimp only [d, R]; omega
    calc d * d ≤ (8 * (r + Nat.ceil (Real.logb q (1 / ε)))) *
            (8 * (r + Nat.ceil (Real.logb q (1 / ε)))) := Nat.mul_le_mul hd_le hd_le
      _ = 64 * (r + Nat.ceil (Real.logb q (1 / ε))) ^ 2 := by ring
  have hmax : PMF.maxCost (BLQTree.randomizedCost F n m Bool).cost μ ≤ (d * d : ℕ∞) := by
    refine Cslib.Probability.PMF.maxCost_map_le_of_le BLQTree.depth treeOf _ fun XY _ ↦ ?_
    simp [treeOf, BLQTree.depth_ofQueries]
  have hdd_ceil : d * d ≤
      Nat.ceil (64 * ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2) := by
    have hR : ((d * d : ℕ) : ℝ) ≤
        (Nat.ceil (64 * ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2) : ℝ) :=
      (by exact_mod_cast hdd : ((d * d : ℕ) : ℝ) ≤ _).trans (Nat.le_ceil _)
    exact_mod_cast hR
  calc blq ε (fun A : Matrix (Fin n) (Fin m) F ↦ some (decide (r < A.rank)))
      ≤ PMF.maxCost (BLQTree.randomizedCost F n m Bool).cost μ :=
        RandomizedCost.ecomplexity_le_maxCost hsol
    _ ≤ (d * d : ℕ∞) := hmax
    _ ≤ Nat.ceil (64 * ((r + Nat.ceil (Real.logb q (1 / ε)) : ℕ) : ℝ) ^ 2) := by
        exact_mod_cast hdd_ceil

/-- **Two-bit upper bound for total matrix rank** (`thm:RANK-upperbound-2bit`, `ff-rank.tex:3423`):
for any finite field `F` and `r < min n m`,
`R_{1/2 - 1/(32 |F|^r)}(RANK_r^{F, n, m}) ≤ 2`. -/
theorem rcc_rankTotal_two_bit (F : Type*) [Field F] [Fintype F] {n m r : ℕ}
    (_hr : r < min n m) :
    rcc (1 / 2 - 1 / (32 * (Fintype.card F : ℝ) ^ r)) (rankTotal F n m r) ≤ 2 := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let Sample := (Fin n → F) × (Fin m → F) × (F → Bool)
  let protOf : Sample → Protocol (Matrix (Fin n) (Fin m) F) (Matrix (Fin n) (Fin m) F) Bool :=
    fun s ↦
      Protocol.alice (fun A ↦ s.2.2 (dotProduct s.1 (A *ᵥ s.2.1)))
        (Protocol.bob (fun B ↦ s.2.2 (-dotProduct s.1 (B *ᵥ s.2.1)))
          (Protocol.output false) (Protocol.output true))
        (Protocol.bob (fun B ↦ s.2.2 (-dotProduct s.1 (B *ᵥ s.2.1)))
          (Protocol.output true) (Protocol.output false))
  have hrun (s : Sample) (A B : Matrix (Fin n) (Fin m) F) :
      (protOf s).run A B =
        xor (s.2.2 (dotProduct s.1 (A *ᵥ s.2.1))) (s.2.2 (-dotProduct s.1 (B *ᵥ s.2.1))) := by
    simp only [protOf, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
    cases s.2.2 (dotProduct s.1 (A *ᵥ s.2.1)) <;>
      cases s.2.2 (-dotProduct s.1 (B *ᵥ s.2.1)) <;> rfl
  have hdepth_p (s : Sample) : (protOf s).depth = 2 := rfl
  let μ : PublicCoin (Matrix (Fin n) (Fin m) F) (Matrix (Fin n) (Fin m) F) Bool :=
    (PMF.uniformOfFintype Sample).map protOf
  have hdepth : μ.depth ≤ 2 := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp [hdepth_p]
  have hcard_H_ne (a b : F) (hab : a ≠ b) :
      #{H : F → Bool | H a ≠ H b} * 2 = Fintype.card (F → Bool) := by
    have hbij : #{H : F → Bool | H a = H b} = #{H : F → Bool | H a ≠ H b} := by
      refine Finset.card_bij (fun H _ ↦ Function.update H a (!H a))
        (fun H hH ↦ ?_) (fun H₁ _ H₂ _ heq ↦ ?_) (fun H hH ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
        simp [Function.update_self, Function.update_of_ne (Ne.symm hab), hH]
      · ext z
        by_cases hza : z = a
        · subst hza
          have := congrFun heq z
          simp only [Function.update_self, Bool.not_inj_iff] at this
          exact this
        · have := congrFun heq z
          simpa [Function.update_of_ne hza] using this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
        refine ⟨Function.update H a (!H a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [Function.update_self, Function.update_of_ne (Ne.symm hab)]
          cases h1 : H a <;> cases h2 : H b <;> simp_all
        · ext z
          by_cases hza : z = a
          · subst hza; simp
          · simp [Function.update_of_ne hza]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F → Bool)))
      (fun H : F → Bool ↦ H a = H b)
    rw [Finset.card_univ] at htot
    simp only [← ne_eq] at htot
    omega
  have hexp (A B : Matrix (Fin n) (Fin m) F) :
      expectedSign μ A B = -1 / q - (q - 1) / q ^ ((A + B).rank + 1) := by
    set M := A + B
    have hprob :
        (μ.toOuterMeasure {p | p.run A B = true}).toReal =
        (1 - (1 / q + (q - 1) / q ^ (M.rank + 1))) / 2 := by
      rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hunif (s : Sample) :
          ((PMF.uniformOfFintype Sample) s).toReal = (Fintype.card Sample : ℝ)⁻¹ := by
        simp [PMF.uniformOfFintype_apply]
      simp_rw [hunif]
      have hcardS : (Fintype.card Sample : ℝ) = q ^ n * q ^ m * (Fintype.card (F → Bool) : ℝ) := by
        simp only [Sample, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_pow, q]
        ring
      have hsum_s :
          (∑ s : Sample, if s ∈ protOf ⁻¹' {p | p.run A B = true} then
              (Fintype.card Sample : ℝ)⁻¹ else 0) =
          (#{xy : (Fin n → F) × (Fin m → F) | dotProduct xy.1 (M *ᵥ xy.2) ≠ 0} : ℝ) /
            (2 * (q ^ n * q ^ m)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcount :
            #{s : Sample | s ∈ protOf ⁻¹' {p | p.run A B = true}} * 2 =
            #{xy : (Fin n → F) × (Fin m → F) | dotProduct xy.1 (M *ᵥ xy.2) ≠ 0} *
              Fintype.card (F → Bool) := by
          have hstep :
              #{s : Sample | s ∈ protOf ⁻¹' {p | p.run A B = true}} =
              ∑ x : Fin n → F, ∑ y : Fin m → F,
                #{H : F → Bool | H (dotProduct x (A *ᵥ y)) ≠ H (-dotProduct x (B *ᵥ y))} := by
            have hpred (s : Sample) :
                (s ∈ protOf ⁻¹' {p | p.run A B = true}) ↔
                  s.2.2 (dotProduct s.1 (A *ᵥ s.2.1)) ≠ s.2.2 (-dotProduct s.1 (B *ᵥ s.2.1)) := by
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, hrun]
              cases s.2.2 (dotProduct s.1 (A *ᵥ s.2.1)) <;>
                cases s.2.2 (-dotProduct s.1 (B *ᵥ s.2.1)) <;> simp
            rw [Finset.card_filter]
            simp_rw [hpred]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.card_filter]
          rw [hstep, Finset.sum_mul]
          simp_rw [Finset.sum_mul]
          have hpair :
              ∑ x : Fin n → F, ∑ y : Fin m → F,
                  #{H : F → Bool | H (dotProduct x (A *ᵥ y)) ≠ H (-dotProduct x (B *ᵥ y))} * 2 =
              ∑ x : Fin n → F, ∑ y : Fin m → F,
                  if dotProduct x (M *ᵥ y) ≠ 0 then Fintype.card (F → Bool) else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            have hiff : dotProduct x (A *ᵥ y) ≠ -dotProduct x (B *ᵥ y) ↔
                dotProduct x (M *ᵥ y) ≠ 0 := by
              have hadd : dotProduct x (M *ᵥ y) =
                  dotProduct x (A *ᵥ y) + dotProduct x (B *ᵥ y) := by
                simp only [M, Matrix.add_mulVec, dotProduct_add]
              rw [hadd, ne_eq, ne_eq, add_eq_zero_iff_eq_neg]
            by_cases h0 : dotProduct x (M *ᵥ y) = 0
            · have heq : dotProduct x (A *ᵥ y) = -dotProduct x (B *ᵥ y) := by
                by_contra hne; exact (hiff.mp hne) h0
              simp [h0, heq]
            · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
              exact hcard_H_ne _ _ (hiff.mpr h0)
          rw [hpair,
            ← Fintype.sum_prod_type (f := fun xy : (Fin n → F) × (Fin m → F) ↦
              if dotProduct xy.1 (M *ᵥ xy.2) ≠ 0 then Fintype.card (F → Bool) else 0),
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        have hcountR :
            (#{s : Sample | s ∈ protOf ⁻¹' {p | p.run A B = true}} : ℝ) * 2 =
            (#{xy : (Fin n → F) × (Fin m → F) | dotProduct xy.1 (M *ᵥ xy.2) ≠ 0} : ℝ) *
              (Fintype.card (F → Bool) : ℝ) := by exact_mod_cast hcount
        have hH_pos : (0 : ℝ) < Fintype.card (F → Bool) := by exact_mod_cast Fintype.card_pos
        rw [hcardS]
        have hS_ne : q ^ n * q ^ m * (Fintype.card (F → Bool) : ℝ) ≠ 0 := by positivity
        field_simp [hS_ne, hH_pos.ne']
        linarith
      rw [hsum_s]
      -- Count `{(x, y) | xᵀ M y ≠ 0}` via `xᵀ M ≠ 0`.
      have hcard_nz :
          (#{xy : (Fin n → F) × (Fin m → F) | dotProduct xy.1 (M *ᵥ xy.2) ≠ 0} : ℝ) =
          (q ^ n - q ^ (n - M.rank)) * (q ^ m - q ^ (m - 1)) := by
        have hm1 : 1 ≤ m := by omega
        have hker_card : #{x : Fin n → F | M.vecMul x = 0} = Fintype.card F ^ (n - M.rank) := by
          have hfin_ker : finrank F (LinearMap.ker Mᵀ.mulVecLin) = n - M.rank := by
            have h1 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
            have hr : finrank F (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
              rw [← Matrix.rank_transpose M]; rfl
            rw [finrank_fin_fun, hr] at h1
            omega
          let eK : {x : Fin n → F // M.vecMul x = 0} ≃ (LinearMap.ker Mᵀ.mulVecLin) :=
            { toFun := fun x ↦ ⟨x.1, by
                rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
                exact x.2⟩
              invFun := fun x ↦ ⟨x.1, by
                have hx := x.2
                rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hx
                exact hx⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have hfinK : Fintype.card (LinearMap.ker Mᵀ.mulVecLin) =
              Fintype.card F ^ (n - M.rank) := by
            let eb := (finBasis F (LinearMap.ker Mᵀ.mulVecLin)).equivFun
            rw [Fintype.card_congr eb.toEquiv, Fintype.card_fun, Fintype.card_fin, hfin_ker]
          rw [← Fintype.card_subtype, Fintype.card_congr eK, hfinK]
        have hrow_nz (v : Fin m → F) (hv : v ≠ 0) :
            #{y : Fin m → F | dotProduct v y ≠ 0} =
              Fintype.card F ^ m - Fintype.card F ^ (m - 1) := by
          let φ : (Fin m → F) →ₗ[F] F :=
            { toFun := fun y ↦ dotProduct v y
              map_add' := fun y₁ y₂ ↦ dotProduct_add v y₁ y₂
              map_smul' := fun c y ↦ by simp [dotProduct_smul] }
          have hsurj : Function.Surjective φ := by
            have hex : ∃ j : Fin m, v j ≠ 0 := by
              by_contra h; push Not at h; exact hv (funext h)
            obtain ⟨j, hj⟩ := hex
            intro a
            refine ⟨Pi.single j (a / v j), ?_⟩
            simp [φ, dotProduct_single, mul_div_cancel₀ _ hj]
          have hker_dim : finrank F (LinearMap.ker φ) = m - 1 := by
            have h1 := LinearMap.finrank_range_add_finrank_ker φ
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self, finrank_fin_fun] at h1
            omega
          have hker_c : #{y : Fin m → F | dotProduct v y = 0} = Fintype.card F ^ (m - 1) := by
            let eK : {y : Fin m → F // dotProduct v y = 0} ≃ (LinearMap.ker φ) :=
              { toFun := fun y ↦ ⟨y.1, y.2⟩
                invFun := fun y ↦ ⟨y.1, y.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            let eb := (finBasis F (LinearMap.ker φ)).equivFun
            rw [← Fintype.card_subtype, Fintype.card_congr eK, Fintype.card_congr eb.toEquiv,
              Fintype.card_fun, Fintype.card_fin, hker_dim]
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m → F)))
            (fun y : Fin m → F ↦ dotProduct v y = 0)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
          simp only [← ne_eq] at htot
          omega
        have hnat :
            #{xy : (Fin n → F) × (Fin m → F) | dotProduct xy.1 (M *ᵥ xy.2) ≠ 0} =
            (Fintype.card F ^ n - Fintype.card F ^ (n - M.rank)) *
              (Fintype.card F ^ m - Fintype.card F ^ (m - 1)) := by
          have hsum_xy :
              #{xy : (Fin n → F) × (Fin m → F) | dotProduct xy.1 (M *ᵥ xy.2) ≠ 0} =
              ∑ x : Fin n → F, #{y : Fin m → F | dotProduct (M.vecMul x) y ≠ 0} := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Matrix.dotProduct_mulVec]
          rw [hsum_xy]
          have hterm (x : Fin n → F) :
              #{y : Fin m → F | dotProduct (M.vecMul x) y ≠ 0} =
              if M.vecMul x ≠ 0 then Fintype.card F ^ m - Fintype.card F ^ (m - 1) else 0 := by
            split_ifs with hne
            · exact hrow_nz _ hne
            · push Not at hne; simp [hne]
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          congr 1
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n → F)))
            (fun x : Fin n → F ↦ M.vecMul x = 0)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hker_card] at htot
          simp only [← ne_eq] at htot
          omega
        have hrk_le : M.rank ≤ n := by
          simpa [Matrix.rank, finrank_fin_fun] using
            Submodule.finrank_le (LinearMap.range M.mulVecLin)
        have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
        rw [hnat, Nat.cast_mul,
          Nat.cast_sub (Nat.pow_le_pow_right hq_pos (Nat.sub_le n M.rank)),
          Nat.cast_sub (Nat.pow_le_pow_right hq_pos (Nat.sub_le m 1))]
        push_cast; rfl
      rw [hcard_nz]
      have hm1 : 1 ≤ m := by omega
      have hrk_le : M.rank ≤ n := by
        simpa [Matrix.rank, finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range M.mulVecLin)
      have hqm : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hm1]
      have hqn : q ^ n = q ^ (n - M.rank) * q ^ M.rank := by
        rw [← pow_add, Nat.sub_add_cancel hrk_le]
      have hqpow_ne : q ^ (M.rank + 1) ≠ 0 := (pow_pos hq0 _).ne'
      have hqm1_ne : q ^ (m - 1) ≠ 0 := (pow_pos hq0 _).ne'
      have hqnr_ne : q ^ (n - M.rank) ≠ 0 := (pow_pos hq0 _).ne'
      rw [hqm, hqn, pow_succ]
      field_simp [hq0.ne', hqm1_ne, hqnr_ne, (pow_pos hq0 M.rank).ne']
      ring
    rw [expectedSign_eq_two_mul_sub_one, hprob]
    ring
  set α : ℝ := -1 / q - (q - 1) / q ^ (r + 1)
  set β : ℝ := -1 / q - (q - 1) / q ^ (r + 2)
  have hα_ge : -1 ≤ α := by
    dsimp only [α]
    have hqpow : q ≤ q ^ (r + 1) := by
      simpa using pow_le_pow_right₀ hq1.le (Nat.succ_pos r)
    have hdiv : (q - 1) / q ^ (r + 1) ≤ (q - 1) / q :=
      div_le_div_of_nonneg_left (by linarith) hq0 hqpow
    have hsum : 1 / q + (q - 1) / q = 1 := by field_simp [hq0.ne']; ring
    rw [neg_div]
    linarith
  have hαβ : α ≤ β := by
    dsimp only [α, β]
    have hle : (q - 1) / q ^ (r + 2) ≤ (q - 1) / q ^ (r + 1) :=
      div_le_div_of_nonneg_left (by linarith) (pow_pos hq0 _)
        (pow_le_pow_right₀ hq1.le (Nat.le_succ _))
    linarith
  have hβ_le : β ≤ 1 := by
    dsimp only [β]
    have h1 : 0 ≤ 1 / q := by positivity
    have h2 : 0 ≤ (q - 1) / q ^ (r + 2) := div_nonneg (by linarith) (by positivity)
    rw [neg_div]
    linarith
  have hdist := rcc_le_of_distinguisher (F := rankTotal F n m r) hdepth hα_ge hαβ hβ_le
    (fun A B hF ↦ by
      simp only [rankTotal_apply, Option.some.injEq, decide_eq_false_iff_not, not_lt] at hF
      rw [hexp]
      dsimp only [α]
      have hle : (q - 1) / q ^ (r + 1) ≤ (q - 1) / q ^ ((A + B).rank + 1) :=
        div_le_div_of_nonneg_left (by linarith) (pow_pos hq0 _)
          (pow_le_pow_right₀ hq1.le (Nat.add_le_add_right hF 1))
      linarith)
    (fun A B hF ↦ by
      simp only [rankTotal_apply, Option.some.injEq, decide_eq_true_eq] at hF
      rw [hexp]
      dsimp only [β]
      have hle : (q - 1) / q ^ ((A + B).rank + 1) ≤ (q - 1) / q ^ (r + 2) :=
        div_le_div_of_nonneg_left (by linarith) (pow_pos hq0 _)
          (pow_le_pow_right₀ hq1.le (by omega))
      linarith)
  refine (rcc_anti ?_).trans hdist
  have hgap : (β - α) / 8 ≥ 1 / (32 * q ^ r) := by
    have hba : β - α = (q - 1) ^ 2 / q ^ (r + 2) := by
      dsimp only [α, β]
      rw [show q ^ (r + 2) = q ^ (r + 1) * q by rw [pow_succ]]
      field_simp [hq0.ne', (pow_pos hq0 (r + 1)).ne']
      ring
    rw [hba, ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    have hqpow : q ^ (r + 2) = q ^ r * q ^ 2 := by rw [← pow_add]
    rw [hqpow]
    have hsq : q ^ 2 ≤ 4 * (q - 1) ^ 2 := by nlinarith
    have hsimp : (q - 1) ^ 2 / (q ^ r * q ^ 2) * (32 * q ^ r) = 32 * (q - 1) ^ 2 / q ^ 2 := by
      field_simp [hq0.ne', (pow_pos hq0 r).ne']
    rw [hsimp, one_mul, le_div_iff₀ (pow_pos hq0 2)]
    nlinarith
  linarith

/-- **Upper bound for the total matrix rank problem** (`thm:RANK-upperbound`, `ff-rank.tex:460`):
there is an absolute constant `c > 0` such that for all finite fields `F` and `r < min n m`,
`R_{1/3}(RANK_r^{F, n, m}) ≤ c (1 + r^2 log₂ |F|)` and
`R_{1/2 - 1/(32 |F|^r)}(RANK_r^{F, n, m}) ≤ 2`. -/
theorem rcc_rankTotal_upperbound :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r : ℕ},
      r < min n m →
      rcc (1 / 3) (rankTotal F n m r) ≤
        Nat.ceil (c * (1 + (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) ∧
      rcc (1 / 2 - 1 / (32 * (Fintype.card F : ℝ) ^ r)) (rankTotal F n m r) ≤ 2 := by
  obtain ⟨C, hC, htot⟩ := rcc_rankTotal_le
  refine ⟨9 * C, by positivity, fun F _ _ n m r hr ↦ ⟨?_, rcc_rankTotal_two_bit F hr⟩⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq2
  have ⟨h0, h1⟩ := htot F hr (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2)
  by_cases hr0 : r = 0
  · subst hr0
    refine (h0 rfl).trans ?_
    exact_mod_cast Nat.ceil_mono (by
      have hlog3 : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
        rw [show (1 : ℝ) / (1 / 3) = 3 by norm_num]
        calc Real.logb 2 3 ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        add_zero, mul_one]
      nlinarith)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    refine (h1 hr1).trans ?_
    have hΔ : Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) ≤ 2 := by
      rw [show (1 : ℝ) / (1 / 3) = 3 by norm_num]
      refine Nat.ceil_le.mpr ?_
      have h3le : (3 : ℝ) ≤ q ^ (2 : ℕ) := by nlinarith
      calc Real.logb q 3 ≤ Real.logb q (q ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le hq1 (by norm_num) h3le
        _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one hq1]; norm_num
    have hsum : r + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) ≤ 3 * r := by omega
    have hsumR : ((r + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by
      exact_mod_cast hsum
    have hsq : ((r + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast Nat.ceil_mono (by
      have hmul : C * ((r + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ^ 2 *
            Real.logb 2 q ≤ 9 * C * ((r : ℝ) ^ 2 * Real.logb 2 q) := by
        have : 0 ≤ C * Real.logb 2 q := by positivity
        nlinarith
      dsimp only [q] at hmul
      push_cast at hmul ⊢
      linarith)

end RankUpperBounds


end Papers.arxiv_2410_20094

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v1), https://arxiv.org/abs/2411.09535v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09535.AntisymmetricInvariants
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.Mem1AntisymmDynamics
public import Papers.arxiv_2411_09535.ModelAndMarkov
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Papers.arxiv_2411_09535.ActionPlayerSymmetries
import Papers.arxiv_2411_09535.ReactiveAndMem1Appendix
import Papers.arxiv_2411_09535.Z2SymmetryDynamics

/-!
# Anti-Symmetric Dynamics, Tit-for-Tat, Reparameterization, and Invariants (Section 5)

This module formalizes Section 5 (`main.tex:1653-2043`) of `arXiv:2411.09535v1` under standard
Lean axioms (building on `AntisymmetricInvariants` for Section 5's eigenspaces and gradient
orthogonality):

* **Lemma 5.1 (`main.tex:1659-1676`)**: exact telescoping identity (`tftPotential`) proving
  `pressDysonDet N (f - J_N^2 f) p TFT = 0` and `antisymmPayoffDet N f p TFT = 0` for all
  $N \ge 1$, stage payoff matrices `U`, and strategies `p`; non-vanishing and strict negativity
  of the denominator at `(p, TFT)` for `p ∈ C_N` (`pressDysonDet_onesVec_tft_right_lt_zero`);
  polynomial stationarity (`desingAntisymmField_tft_eq_zero`); vanishing of the self-play
  denominator at `(TFT, TFT)` (`pressDysonDet_onesVec_tft_self_eq_zero`); and the
  direction-dependent singular limit at $N = 1$ (`counterexample_lemma5_1_singular_tft`).
* **Remark 5.2 (`main.tex:1678-1680`)**: explicit $N = 2$ interior donation-game witness `p₀` and
  local Picard–Lindelöf trajectory failing equidistance from `tftStrategy 2`, certified via the
  rank-1 nullspace derivative identity `hasDerivAt_det_add_smul_of_left_right_null`.
* **Lemma 5.4 & Eq. (5.3) (`main.tex:1697-1725`)**: reparameterization identity relating
  `antisymmAdaptiveField` and `desingAntisymmField`.
* **Proposition 5.5 (`st: invariants of the skew symmetric`, `main.tex:1732-1745`)**: gradient
  orthogonality for `antisymmAdaptiveField` and constancy of $p_{CD\, I} - p_{DC\, I}$ along
  trajectories for all $N \ge 1$ and arbitrary $\mathbf{f}$.
* **Joint standing-hypothesis non-vacuity (`standing_hypotheses_jointly_nonvacuous`)**: explicit
  witnesses for all $N \ge 1$ satisfying `IsPrisonersDilemma`, `HasEqualGains`, interior
  membership in $C_N$, and strict negativity of the Press–Dyson denominator.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Lemma 5.1: Tit-for-Tat, Telescoping Identity, and Singular Memory-1 Limits -/

private noncomputable def p1Coop (N : ℕ) (i : Fin (2 ^ (2 * N))) (m : Fin N) : ℝ :=
  if (roundPair N i m).val < 2 then 1 else 0

private noncomputable def p2Coop (N : ℕ) (i : Fin (2 ^ (2 * N))) (m : Fin N) : ℝ :=
  if (roundPair N i m).val % 2 = 0 then 1 else 0

/-- Telescoping potential `z_i` in $\mathbb{R}^{2^{2N}}$ satisfying
$(\mathbf{M}_N(\mathbf{p}, \mathrm{TFT}) - I) \mathbf{z} = \sum_m (p_1\text{-coop}_m -
p_2\text{-coop}_m)$ and $z_{\mathrm{last}} = 0$ (`main.tex:1659-1676`). -/
noncomputable def tftPotential (N : ℕ) (i : Fin (2 ^ (2 * N))) : ℝ :=
  ∑ m : Fin N, ((m.val + 1 : ℝ) * (if (roundPair N i m).val % 2 = 0 then 1 else 0) -
    if m.val + 1 < N then (m.val + 1 : ℝ) * (if (roundPair N i m).val < 2 then 1 else 0) else 0)

theorem tftPotential_def (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    tftPotential N i = ∑ m : Fin N,
      ((m.val + 1 : ℝ) * (if (roundPair N i m).val % 2 = 0 then 1 else 0) -
        if m.val + 1 < N then
          (m.val + 1 : ℝ) * (if (roundPair N i m).val < 2 then 1 else 0) else 0) := by rfl

private theorem tftPotential_succ_eq (n : ℕ) (i : Fin (2 ^ (2 * (n + 1)))) :
    tftPotential (n + 1) i =
      (∑ m : Fin (n + 1), (m.val + 1 : ℝ) * p2Coop (n + 1) i m) -
        ∑ k : Fin n, (k.val + 1 : ℝ) * p1Coop (n + 1) i k.castSucc := by
  rw [tftPotential_def, Finset.sum_sub_distrib]; congr 1
  rw [Fin.sum_univ_castSucc]; simp [p1Coop, Fin.val_last, Fin.val_castSucc]

/-- At `lastState N = DD...DD`, every round outcome is `3` ($DD$), so `tftPotential` vanishes. -/
@[simp]
theorem tftPotential_lastState (N : ℕ) : tftPotential N (lastState N) = 0 := by
  have hL : ∀ k : Fin N, roundPair N (lastState N) k = 3 := fun k ↦ by
    have hz : roundPair N (0 : Fin (2 ^ (2 * N))) k = 0 := by ext; simp [val_roundPair]
    rw [← rev_zero_eq_lastState, roundPair_rev, hz]; rfl
  simp [tftPotential_def, hL]

private theorem four_pow_eq_two_pow (k : ℕ) : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]

private theorem roundPair_dualState (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin N) :
    roundPair N (dualState N i) k = swapCDDC (roundPair N i k) := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    have hsp : splitOldestRound n (dualState (n + 1) i) =
        (swapCDDC (splitOldestRound n i).1, dualState n (splitOldestRound n i).2) := by
      rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.prodCongr_apply]; rfl
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · have h0 : ∀ j : Fin (2 ^ (2 * (n + 1))),
          roundPair (n + 1) j 0 = (splitOldestRound n j).1 := fun j ↦ Fin.ext <| by
        rw [val_roundPair, splitOldestRound_fst_val, Nat.add_sub_cancel, Fin.val_zero,
          Nat.sub_zero, four_pow_eq_two_pow]
        have hj : j.val < 2 ^ (2 * n) * 4 :=
          lt_of_lt_of_eq j.isLt (by rw [Nat.mul_add, pow_add]; rfl)
        exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hj)
      rw [h0, h0, hsp]
    · have hs : ∀ j : Fin (2 ^ (2 * (n + 1))),
          roundPair (n + 1) j m.succ =
            roundPair n (splitOldestRound n j).2 m := fun j ↦ Fin.ext <| by
        rw [val_roundPair, val_roundPair, splitOldestRound_snd_val,
          show n + 1 - 1 - m.succ.val = n - 1 - m.val by rw [Fin.val_succ]; have := m.isLt; omega,
          four_pow_eq_two_pow]
        obtain ⟨K, hK⟩ : 4 * 2 ^ (2 * (n - 1 - m.val)) ∣ 2 ^ (2 * n) := by
          rw [show 4 * 2 ^ (2 * (n - 1 - m.val)) = 2 ^ (2 * (n - 1 - m.val + 1)) by
            rw [Nat.mul_add, pow_add]; ring]
          exact Nat.pow_dvd_pow 2 (by have := m.isLt; omega)
        conv_lhs => rw [show j.val = j.val % 2 ^ (2 * n) +
          j.val / 2 ^ (2 * n) * K * 4 * 2 ^ (2 * (n - 1 - m.val)) by
          calc j.val = 2 ^ (2 * n) * (j.val / 2 ^ (2 * n)) + j.val % 2 ^ (2 * n) :=
              (Nat.div_add_mod _ _).symm
            _ = _ := by rw [hK]; ring]
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      rw [hs, hs, hsp]; exact ih _ m

private theorem roundPair_newest {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 ^ (2 * N))) :
    roundPair N i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (by simp [val_roundPair])

private theorem tft_dualState_eq_p1Coop {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 ^ (2 * N))) :
    (tftStrategy N).ofLp (dualState N i) = p1Coop N i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  rw [tftStrategy_apply, p1Coop, roundPair_newest hN]
  have hmod : (dualState N i).val % 2 = ((dualState N i).val % 4) % 2 := by omega
  have hmod4 : (⟨(dualState N i).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
      swapCDDC (roundPair N i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by
    rw [← roundPair_newest hN, roundPair_dualState]
  have hval := congrArg Fin.val hmod4; dsimp only at hval; rw [roundPair_newest hN] at hval
  rcases hd : (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) with ⟨d, hd4⟩
  have hdual4 : (dualState N i).val % 4 = (swapCDDC ⟨d, hd4⟩).val := by simpa [← hd] using hval
  interval_cases d <;> simp [hmod, hdual4]

private theorem roundPair_shift_last (n : ℕ) (r : Fin (2 ^ (2 * n))) (d : Fin 4) :
    roundPair (n + 1) ((splitNewestRound (Nat.succ_pos n)).symm (r, d)) (Fin.last n) = d := by
  apply Fin.ext
  rw [show (Fin.last n : Fin (n + 1)) = ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩
      from Fin.ext (by simp), roundPair_newest (Nat.succ_pos n) _, splitNewestRound_symm_val]
  dsimp only; omega

private theorem roundPair_shift_cast (n : ℕ) (i : Fin (2 ^ (2 * (n + 1)))) (d : Fin 4)
    (k : Fin n) :
    roundPair (n + 1) ((splitNewestRound (Nat.succ_pos n)).symm (dropOldestRound (n + 1) i, d))
      k.castSucc = roundPair (n + 1) i k.succ := by
  apply Fin.ext
  rw [val_roundPair, val_roundPair, splitNewestRound_symm_val, val_dropOldestRound,
    Nat.add_sub_cancel, show n - k.castSucc.val = n - k.val by rw [Fin.val_castSucc],
    show n - k.succ.val = n - 1 - k.val by rw [Fin.val_succ]; have := k.isLt; omega]
  let B := 4 ^ (n - 1 - k.val)
  have hpow : 4 ^ (n - k.val) = 4 * B := by
    rw [show n - k.val = n - 1 - k.val + 1 by have := k.isLt; omega, pow_succ, mul_comm]
  rw [hpow, ← Nat.div_div_eq_div_mul,
    show (4 * (i.val % 2 ^ (2 * n)) + d.val) / 4 = i.val % 2 ^ (2 * n) by omega]
  obtain ⟨K, hK⟩ : 4 * B ∣ 2 ^ (2 * n) := by
    rw [← four_pow_eq_two_pow, ← hpow]; exact Nat.pow_dvd_pow 4 (by omega)
  conv_rhs => rw [show i.val = i.val % 2 ^ (2 * n) + i.val / 2 ^ (2 * n) * K * 4 * B by
    calc i.val = 2 ^ (2 * n) * (i.val / 2 ^ (2 * n)) + i.val % 2 ^ (2 * n) :=
        (Nat.div_add_mod _ _).symm
      _ = _ := by rw [hK]; ring]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

private theorem transitionMatrix_tft_mulVec_tftPotential {N : ℕ} (hN : 1 ≤ N)
    (p : StrategySpace N) (i : Fin (2 ^ (2 * N))) :
    ((transitionMatrix N p (tftStrategy N) - 1) *ᵥ tftPotential N) i =
      ∑ m : Fin N, (p1Coop N i m - p2Coop N i m) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hm : (transitionMatrix (n + 1) p (tftStrategy (n + 1)) *ᵥ tftPotential (n + 1)) i =
      ∑ d : Fin 4, quadrupleProb (p.ofLp i) ((tftStrategy (n + 1)).ofLp (dualState (n + 1) i)) d *
        tftPotential (n + 1)
          ((splitNewestRound (Nat.succ_pos n)).symm (dropOldestRound (n + 1) i, d)) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (splitNewestRound (Nat.succ_pos n)).symm,
      Fintype.sum_prod_type]
    let r₀ := dropOldestRound (n + 1) i
    have hterm : ∀ (r : Fin (2 ^ (2 * n))) (d : Fin 4),
        transitionMatrix (n + 1) p (tftStrategy (n + 1)) i
            ((splitNewestRound (Nat.succ_pos n)).symm (r, d)) *
            tftPotential (n + 1) ((splitNewestRound (Nat.succ_pos n)).symm (r, d)) =
          if r = r₀ then quadrupleProb (p.ofLp i)
            ((tftStrategy (n + 1)).ofLp (dualState (n + 1) i)) d *
            tftPotential (n + 1) ((splitNewestRound (Nat.succ_pos n)).symm (r₀, d)) else 0 := by
      intro r d; rw [transitionMatrix_apply]
      have hdiv : ((splitNewestRound (Nat.succ_pos n)).symm (r, d)).val / 4 = r.val := by
        rw [splitNewestRound_symm_val]; omega
      have hmod : ⟨((splitNewestRound (Nat.succ_pos n)).symm (r, d)).val % 4,
          Nat.mod_lt _ (by decide)⟩ = d := Fin.ext (by dsimp; rw [splitNewestRound_symm_val]; omega)
      have hcond : (r.val = i.val % 2 ^ (2 * (n + 1 - 1))) ↔ r = r₀ := by
        simp [r₀, val_dropOldestRound, Fin.ext_iff]
      simp only [hdiv, hmod, hcond]; split_ifs with hr <;> [subst hr; exact zero_mul _]; rfl
    simp_rw [hterm]; rw [Finset.sum_comm]; simp [r₀]
  have hpot_d : ∀ d : Fin 4,
      tftPotential (n + 1)
          ((splitNewestRound (Nat.succ_pos n)).symm (dropOldestRound (n + 1) i, d)) =
        (n + 1 : ℝ) * (if d.val % 2 = 0 then 1 else 0) +
          ∑ k : Fin n, (k.val + 1 : ℝ) * (p2Coop (n + 1) i k.succ - p1Coop (n + 1) i k.succ) := by
    intro d; rw [tftPotential_succ_eq, Fin.sum_univ_castSucc, Fin.val_last]
    have hlast : p2Coop (n + 1) ((splitNewestRound (Nat.succ_pos n)).symm
        (dropOldestRound (n + 1) i, d)) (Fin.last n) = if d.val % 2 = 0 then 1 else 0 := by
      rw [p2Coop, roundPair_shift_last]
    have h1 : (∑ x : Fin n, (x.castSucc.val + 1 : ℝ) * p2Coop (n + 1) ((splitNewestRound
        (Nat.succ_pos n)).symm (dropOldestRound (n + 1) i, d)) x.castSucc) =
        ∑ k : Fin n, (k.val + 1 : ℝ) * p2Coop (n + 1) i k.succ :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [p2Coop, roundPair_shift_cast, Fin.val_castSucc]
    have h2 : (∑ x : Fin n, (x.val + 1 : ℝ) * p1Coop (n + 1) ((splitNewestRound
        (Nat.succ_pos n)).symm (dropOldestRound (n + 1) i, d)) x.castSucc) =
        ∑ k : Fin n, (k.val + 1 : ℝ) * p1Coop (n + 1) i k.succ :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [p1Coop, roundPair_shift_cast]
    rw [hlast, h1, h2]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hm]; simp_rw [hpot_d, mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ d : Fin 4, quadrupleProb (p.ofLp i)
        ((tftStrategy (n + 1)).ofLp (dualState (n + 1) i)) d *
      ((n + 1 : ℝ) * (if d.val % 2 = 0 then 1 else 0)) =
      (n + 1 : ℝ) * p1Coop (n + 1) i (Fin.last n) := by
    rw [tft_dualState_eq_p1Coop (Nat.succ_pos n) i, show (⟨n + 1 - 1,
        Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp),
      Fin.sum_univ_four]; simp; ring
  have hsum2 : ∑ d : Fin 4, quadrupleProb (p.ofLp i)
        ((tftStrategy (n + 1)).ofLp (dualState (n + 1) i)) d *
      ∑ k : Fin n, (k.val + 1 : ℝ) * (p2Coop (n + 1) i k.succ - p1Coop (n + 1) i k.succ) =
      ∑ k : Fin n, (k.val + 1 : ℝ) * (p2Coop (n + 1) i k.succ - p1Coop (n + 1) i k.succ) := by
    rw [← Finset.sum_mul, sum_quadrupleProb, one_mul]
  rw [hsum1, hsum2, tftPotential_succ_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  have htel : ∀ g : Fin (n + 1) → ℝ,
      (∑ m : Fin (n + 1), (m.val + 1 : ℝ) * g m) - ∑ k : Fin n, (k.val + 1 : ℝ) * g k.succ =
        ∑ m : Fin (n + 1), g m := fun g ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_sub_assoc, ← Finset.sum_sub_distrib]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul, Fin.val_succ]; push_cast
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hp1 := htel (p1Coop (n + 1) i)
  have hp2 := htel (p2Coop (n + 1) i)
  have hp1_split : ∑ m : Fin (n + 1), (m.val + 1 : ℝ) * p1Coop (n + 1) i m =
      (n + 1 : ℝ) * p1Coop (n + 1) i (Fin.last n) +
        ∑ k : Fin n, (k.val + 1 : ℝ) * p1Coop (n + 1) i k.castSucc := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.val_last]; ring
  linarith [hp1, hp2, hp1_split]

private theorem payoff_sub_playerSwap_eq_mul_tftPotential {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix (Fin 2) (Fin 2) ℝ) (p : StrategySpace N) (i : Fin (2 ^ (2 * N))) :
    (payoffVec N U - matVec (playerSwapMatrix N) (payoffVec N U)).ofLp i =
      ((U 0 1 - U 1 0) / (N : ℝ)) *
        ((transitionMatrix N p (tftStrategy N) - 1) *ᵥ tftPotential N) i := by
  rw [transitionMatrix_tft_mulVec_tftPotential hN p i, PiLp.sub_apply, matVec_apply,
    playerSwapMatrix_mulVec_apply, payoffVec_apply, payoffVec_apply]; simp_rw [roundPair_dualState]
  have hdiff : ∀ d : Fin 4, stageRoundPayoff U d - stageRoundPayoff U (swapCDDC d) =
      (U 0 1 - U 1 0) * ((if d.val < 2 then 1 else 0) - (if d.val % 2 = 0 then 1 else 0)) := by
    intro d; fin_cases d <;> simp
  rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [hdiff, ← Finset.mul_sum, p1Coop, p2Coop]; ring

/-- **Lemma 5.1 (Press–Dyson determinant identity, `main.tex:1659-1676`)**: for every $N \ge 1$,
every $2 \times 2$ stage payoff matrix $U$, and every $\mathbf{p} \in \mathbb{R}^{2^{2N}}$,
$\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathrm{TFT}), \mathbf{f}_N - J_N^2 \mathbf{f}_N)
= 0$. -/
theorem pressDysonDet_antisymm_tft_right {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (p : StrategySpace N) :
    pressDysonDet N (payoffVec N U - matVec (playerSwapMatrix N) (payoffVec N U))
      p (tftStrategy N) = 0 := by
  rw [pressDysonDet_def, ← Matrix.exists_mulVec_eq_zero_iff]
  let c : ℝ := (U 0 1 - U 1 0) / (N : ℝ)
  let v : Fin (2 ^ (2 * N)) → ℝ := Function.update (fun j ↦ c * tftPotential N j) (lastState N) (-1)
  refine ⟨v, fun hv ↦ by simpa [v] using congr_fun hv (lastState N), ?_⟩
  ext i; simp only [Matrix.mulVec, dotProduct, pressDysonMatrix_apply, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastState N))]
  simp only [↓reduceIte, v, Function.update_self, mul_neg_one]
  have htail : ∑ j ∈ Finset.univ.erase (lastState N), (if j = lastState N then
        (payoffVec N U - matVec (playerSwapMatrix N) (payoffVec N U)).ofLp i
      else (transitionMatrix N p (tftStrategy N) - 1) i j) *
      Function.update (fun j ↦ c * tftPotential N j) (lastState N) (-1) j =
      c * ((transitionMatrix N p (tftStrategy N) - 1) *ᵥ tftPotential N) i := by
    have hs : ∀ j ∈ Finset.univ.erase (lastState N),
        (if j = lastState N then
            (payoffVec N U - matVec (playerSwapMatrix N) (payoffVec N U)).ofLp i
          else (transitionMatrix N p (tftStrategy N) - 1) i j) *
          Function.update (fun j ↦ c * tftPotential N j) (lastState N) (-1) j =
          c * ((transitionMatrix N p (tftStrategy N) - 1) i j * tftPotential N j) := by
      intro j hj; have hne := Finset.ne_of_mem_erase hj
      simp only [hne, ↓reduceIte, Function.update_of_ne hne]; ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastState N)), tftPotential_lastState, mul_zero,
      zero_add]
  rw [htail, payoff_sub_playerSwap_eq_mul_tftPotential hN U p i]; dsimp [c]; ring

/-- **Lemma 5.1(a) (`main.tex:1661-1664`)**: for all $N \ge 1$, stage payoff matrices $U$, and
co-player strategies $\mathbf{p}$, $A_a(\mathbf{p}, \mathrm{TFT}) = 0$. -/
theorem antisymmPayoffDet_tft_right {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (p : StrategySpace N) :
    antisymmPayoffDet N (payoffVec N U) p (tftStrategy N) = 0 := by
  rw [antisymmPayoffDet_eq_det_div, pressDysonDet_antisymm_tft_right hN, zero_div, mul_zero]

/-- **Lemma 5.1 (payoff equality, `main.tex:1671`)**:
$A(\mathbf{p}, \mathrm{TFT}) = A(\mathrm{TFT}, \mathbf{p})$. -/
theorem payoffDet_tft_comm {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (p : StrategySpace N) :
    payoffDet N (payoffVec N U) p (tftStrategy N) =
      payoffDet N (payoffVec N U) (tftStrategy N) p := by
  have h := antisymmPayoffDet_tft_right hN U p; rw [antisymmPayoffDet_def] at h; linarith

/-- **Lemma 5.1(b) (`main.tex:1673`)**: the gradient of $\mathbf{x} \mapsto
A_a(\mathbf{x}, \mathrm{TFT})$ vanishes at every $\mathbf{p}$. On the non-singular locus
$\{\mathbf{p} \mid \det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathrm{TFT}), \mathbf{1}_N) \ne
0\}$ (in particular all $\mathbf{p} \in C_N$, see `pressDysonDet_onesVec_tft_right_ne_zero`),
$A_a(\mathbf{x}, \mathrm{TFT}) = 0$ holds genuinely without division by zero on a neighborhood of
$\mathbf{p}$, whereas at $\mathbf{p} = \mathrm{TFT}$ the Press–Dyson denominator vanishes
(`pressDysonDet_onesVec_tft_self_eq_zero`). -/
theorem gradient_antisymmPayoffDet_tft_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix (Fin 2) (Fin 2) ℝ) (p : StrategySpace N) :
    gradient (fun x ↦ antisymmPayoffDet N (payoffVec N U) x (tftStrategy N)) p = 0 := by
  rw [show (fun x ↦ antisymmPayoffDet N (payoffVec N U) x (tftStrategy N)) = fun _ ↦ 0 from
    funext (antisymmPayoffDet_tft_right hN U)]
  exact (hasGradientAt_const p (0 : ℝ)).gradient

/-- **Lemma 5.1(b) (desingularized field at TFT)**: $\mathrm{TFT}$ is a stationary point of
`desingAntisymmField` for every $N \ge 1$ and $U$. -/
theorem desingAntisymmField_tft_eq_zero {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    desingAntisymmField N (payoffVec N U) (tftStrategy N) = 0 := by
  rw [desingAntisymmField_def, show (fun x ↦ pressDysonDet N
    (payoffVec N U - matVec (playerSwapMatrix N) (payoffVec N U)) x (tftStrategy N)) = fun _ ↦ 0
    from funext (pressDysonDet_antisymm_tft_right hN U)]
  exact (hasGradientAt_const (tftStrategy N) (0 : ℝ)).gradient

/-- At $\mathbf{p} = \mathbf{q} = \mathrm{TFT}$, the Press–Dyson denominator vanishes for all
$N \ge 1$ (so $\mathrm{TFT}$ lies on the singular boundary where the ratio in `payoffDet` is
$0/0$). -/
theorem pressDysonDet_onesVec_tft_self_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    pressDysonDet N (onesVec N) (tftStrategy N) (tftStrategy N) = 0 := by
  rw [pressDysonDet_def]
  have h4 : 2 ^ (2 * N) = 4 * 2 ^ (2 * (N - 1)) := by
    rw [show 2 * N = 2 * (N - 1) + 2 by omega, pow_add]; ring
  have hpos : 0 < 2 ^ (2 * (N - 1)) := by positivity
  have hne : (0 : Fin (2 ^ (2 * N))) ≠ lastState N := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero, val_lastState] at hv; omega
  have hq11 : ∀ d : Fin 4, quadrupleProb 1 1 d = if d.val = 0 then 1 else 0 := fun d ↦ by
    fin_cases d <;> simp
  have hq00 : ∀ d : Fin 4, quadrupleProb 0 0 d = if d.val = 3 then 1 else 0 := fun d ↦ by
    fin_cases d <;> simp
  refine Matrix.det_zero_of_row_eq hne ?_; ext j
  by_cases hj : j = lastState N
  · subst hj; simp [pressDysonMatrix_apply]
  · have hLval : (lastState N).val = 4 * 2 ^ (2 * (N - 1)) - 1 := by rw [val_lastState, h4]
    have hLmod : (lastState N).val % 2 ^ (2 * (N - 1)) = 2 ^ (2 * (N - 1)) - 1 := by
      rw [hLval, show 4 * 2 ^ (2 * (N - 1)) - 1 = 3 * 2 ^ (2 * (N - 1)) +
        (2 ^ (2 * (N - 1)) - 1) by omega, add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hLodd : (lastState N).val % 2 = 1 := by rw [hLval]; omega
    simp only [pressDysonMatrix_apply, hj, ↓reduceIte, Matrix.sub_apply, transitionMatrix_apply,
      Matrix.one_apply, tftStrategy_apply, dualState_zero_state, dualState_lastState, Fin.val_zero,
      Nat.zero_mod, hq11, hLodd, one_ne_zero, hq00, hLmod]
    have h0_eq : (j.val / 4 = 0 ∧ j.val % 4 = 0) ↔ ((0 : Fin (2 ^ (2 * N))) = j) := by
      rw [Fin.ext_iff, Fin.val_zero]; omega
    have hL_eq : ¬(j.val / 4 = 2 ^ (2 * (N - 1)) - 1 ∧ j.val % 4 = 3) := fun ⟨_, _⟩ ↦
      hj (Fin.ext (by rw [hLval]; omega))
    have hLj : lastState N ≠ j := fun h ↦ hj h.symm
    split_ifs <;> simp_all

private def shiftStepTft {N : ℕ} (hN : 1 ≤ N) (x : Fin (2 ^ (2 * N))) (d : Fin 4) :
    Fin (2 ^ (2 * N)) :=
  (splitNewestRound hN).symm (⟨x.val % 2 ^ (2 * (N - 1)), Nat.mod_lt _ (by positivity)⟩, d)

private theorem transitionMatrix_tft_shiftStep {N : ℕ} (hN : 1 ≤ N) (p : StrategySpace N)
    (x : Fin (2 ^ (2 * N))) (d : Fin 4) :
    transitionMatrix N p (tftStrategy N) x (shiftStepTft hN x d) =
      quadrupleProb (p.ofLp x) (if x.val % 4 < 2 then 1 else 0) d := by
  rw [transitionMatrix_apply]
  have hdiv : (shiftStepTft hN x d).val / 4 = x.val % 2 ^ (2 * (N - 1)) := by
    rw [shiftStepTft, splitNewestRound_symm_val]; dsimp only; omega
  have hmod : ⟨(shiftStepTft hN x d).val % 4, Nat.mod_lt _ (by decide)⟩ = d := by
    apply Fin.ext; dsimp only; rw [shiftStepTft, splitNewestRound_symm_val]; omega
  have htft : (tftStrategy N).ofLp (dualState N x) = if x.val % 4 < 2 then 1 else 0 := by
    rw [tft_dualState_eq_p1Coop hN x, p1Coop, roundPair_newest hN]
  simp only [hdiv, ↓reduceIte, hmod, htft]

private theorem pow_transitionMatrix_tft_pos_zero {N : ℕ} (hN : 1 ≤ N) {p : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (i : Fin (2 ^ (2 * N))) :
    0 < ((transitionMatrix N p (tftStrategy N)) ^ (N + 1)) i 0 := by
  let M := transitionMatrix N p (tftStrategy N)
  have hM_nn : ∀ a b, 0 ≤ M a b := transitionMatrix_nonneg
    (openStrategyCube_subset_closedStrategyCube N hp) (tftStrategy_mem_closedStrategyCube N)
  let d₁ : Fin 4 := if i.val % 4 < 2 then 0 else 1
  let j₁ : Fin (2 ^ (2 * N)) := shiftStepTft hN i d₁
  have hj₁_mod : j₁.val % 4 < 2 := by
    have hv : j₁.val = 4 * (i.val % 2 ^ (2 * (N - 1))) + d₁.val :=
      splitNewestRound_symm_val hN _ _
    dsimp [d₁] at hv ⊢; split_ifs at hv ⊢ <;> omega
  have hstep1 : 0 < (M ^ 1) i j₁ := by
    rw [pow_one]
    change 0 < transitionMatrix N p (tftStrategy N) i (shiftStepTft hN i d₁)
    rw [transitionMatrix_tft_shiftStep hN p i d₁]
    have hp_i := (mem_openStrategyCube_iff.mp hp i).1
    dsimp [d₁]; split_ifs <;> simp [hp_i]
  let g : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N)) := fun x ↦ shiftStepTft hN x 0
  have hg_mod4 : ∀ x, (g x).val % 4 = 0 := fun x ↦ by
    have hv : (g x).val = 4 * (x.val % 2 ^ (2 * (N - 1))) + (0 : Fin 4).val :=
      splitNewestRound_symm_val hN _ _
    simp only [Fin.val_zero, add_zero] at hv; omega
  have hg_iter_mod4 : ∀ k, (g^[k] j₁).val % 4 < 2 := fun k ↦ by
    cases k with
    | zero => exact hj₁_mod
    | succ m => rw [Function.iterate_succ_apply', hg_mod4]; decide
  have hg_iter_pos : ∀ k, 0 < (M ^ k) j₁ (g^[k] j₁) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hstep : 0 < (M ^ 1) (g^[m] j₁) (g (g^[m] j₁)) := by
        rw [pow_one]
        change 0 < transitionMatrix N p (tftStrategy N) (g^[m] j₁)
          (shiftStepTft hN (g^[m] j₁) 0)
        rw [transitionMatrix_tft_shiftStep hN p (g^[m] j₁) 0]
        simp only [hg_iter_mod4 m, ↓reduceIte, quadrupleProb_zero, mul_one]
        exact (mem_openStrategyCube_iff.mp hp (g^[m] j₁)).1
      exact Matrix.pow_apply_add_pos_of_pos hM_nn ih hstep
  have hg_iter_zero_mod : ∀ k, k ≤ N → (g^[k] j₁).val % 2 ^ (2 * k) = 0 := fun k hk ↦ by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hm : (g^[m] j₁).val % 2 ^ (2 * m) = 0 := ih (by omega)
      have hv : (g (g^[m] j₁)).val = 4 * ((g^[m] j₁).val % 2 ^ (2 * (N - 1))) := by
        dsimp only [g, shiftStepTft]
        simp [splitNewestRound_symm_val]
      rcases eq_or_lt_of_le hk with hmeq | hmlt
      · have hmN : m = N - 1 := by omega
        rw [hv, ← hmN, hm]; simp
      · have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by rw [Nat.mul_add, pow_add]; ring
        rw [hv, hpow, Nat.mul_mod_mul_left,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), hm]
  have hg_N : g^[N] j₁ = 0 := by
    apply Fin.ext
    have h0 := hg_iter_zero_mod N le_rfl
    rw [Nat.mod_eq_of_lt (g^[N] j₁).isLt] at h0; exact h0
  have hstepN : 0 < (M ^ N) j₁ 0 := hg_N ▸ hg_iter_pos N
  simpa [Nat.add_comm 1 N] using Matrix.pow_apply_add_pos_of_pos hM_nn hstep1 hstepN

private theorem exists_eq_smul_ones_of_transitionMatrix_tft_mulVec {N : ℕ} (hN : 1 ≤ N)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N)
    {w : Fin (2 ^ (2 * N)) → ℝ} (hw : transitionMatrix N p (tftStrategy N) *ᵥ w = w) :
    ∃ c : ℝ, w = c • (onesVec N).ofLp := by
  let M := transitionMatrix N p (tftStrategy N)
  have hM_stoch : M ∈ Matrix.rowStochastic ℝ (Fin (2 ^ (2 * N))) :=
    transitionMatrix_mem_rowStochastic hN (openStrategyCube_subset_closedStrategyCube N hp)
      (tftStrategy_mem_closedStrategyCube N)
  let A := M ^ (N + 1)
  have hA_stoch : A ∈ Matrix.rowStochastic ℝ (Fin (2 ^ (2 * N))) := pow_mem hM_stoch (N + 1)
  have hA_nn : ∀ i j, 0 ≤ A i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hA_stoch
  have hA_sum : ∀ i, ∑ j, A i j = 1 := Matrix.sum_row_of_mem_rowStochastic hA_stoch
  have hA_pos0 : ∀ i, 0 < A i 0 := pow_transitionMatrix_tft_pos_zero hN hp
  have hpow_mul : ∀ k : ℕ, (M ^ k) *ᵥ w = w := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      change (M ^ m) *ᵥ (M *ᵥ w) = w
      rw [hw, ih]
  have hAw : A *ᵥ w = w := hpow_mul (N + 1)
  have hne : (Finset.univ : Finset (Fin (2 ^ (2 * N)))).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  have hle0 : ∀ u : Fin (2 ^ (2 * N)) → ℝ, A *ᵥ u = u → ∀ j, u j ≤ u 0 := by
    intro u hu
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ u hne
    have hdiff : ∑ j, A i₀ j * (u i₀ - u j) = 0 := by
      have hrow : ∑ j, A i₀ j * u j = u i₀ := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hu i₀
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hA_sum i₀, one_mul, hrow,
        sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hA_nn i₀ j)
      (sub_nonneg.mpr (hi₀ j (Finset.mem_univ j)))).mp hdiff 0 (Finset.mem_univ 0)
    have heq0 : u i₀ = u 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hA_pos0 i₀).ne')
    intro j; exact (hi₀ j (Finset.mem_univ j)).trans_eq heq0
  have hupper := hle0 w hAw
  have hlower := hle0 (-w) (by rw [Matrix.mulVec_neg, hAw])
  have hj_lo : ∀ j, -w j ≤ -w 0 := hlower
  refine ⟨w 0, ?_⟩
  ext j; simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  exact le_antisymm (hupper j) (by linarith [hj_lo j])

private theorem isCompact_closedStrategyCube (N : ℕ) : IsCompact (closedStrategyCube N) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have heq : closedStrategyCube N =
        ⋂ i : Fin (2 ^ (2 * N)), (fun q : StrategySpace N ↦ q.ofLp i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext q; simp [mem_closedStrategyCube_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  · have hb : Bornology.IsBounded
        (Metric.closedBall (0 : StrategySpace N) (Real.sqrt (2 ^ (2 * N) : ℝ))) :=
      Metric.isBounded_closedBall
    refine hb.subset fun q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin (2 ^ (2 * N)), ‖q.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin (2 ^ (2 * N)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hqi := mem_closedStrategyCube_iff.mp hq i
          rw [Real.norm_eq_abs, sq_abs]; nlinarith [hqi.1, hqi.2]
      _ = (2 ^ (2 * N) : ℝ) := by simp

private theorem exists_stationary_tft_right {N : ℕ} (hN : 1 ≤ N) {p : StrategySpace N}
    (hp : p ∈ openStrategyCube N) :
    ∃ ν₀ : StrategySpace N, (∀ i, 0 ≤ ν₀.ofLp i) ∧ ∑ i, ν₀.ofLp i = 1 ∧
      ν₀.ofLp ᵥ* transitionMatrix N p (tftStrategy N) = ν₀.ofLp := by
  let q₀ : StrategySpace N := (1 / 2 : ℝ) • onesVec N
  let q : ℕ → StrategySpace N := fun k ↦
    (1 - 1 / ((k : ℝ) + 2)) • tftStrategy N + (1 / ((k : ℝ) + 2)) • q₀
  have hqk : ∀ k : ℕ, q k ∈ openStrategyCube N := fun k ↦ by
    rw [mem_openStrategyCube_iff]; intro i
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    simp only [q, q₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tftStrategy_apply,
      onesVec_apply]
    split_ifs <;> constructor <;> linarith
  have hε : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    exact h1.congr fun k ↦ by dsimp [Function.comp_def]; push_cast; ring
  have hq_tend : Filter.Tendsto q Filter.atTop (nhds (tftStrategy N)) := by
    have hlim : Filter.Tendsto q Filter.atTop
        (nhds ((1 - (0 : ℝ)) • tftStrategy N + (0 : ℝ) • q₀)) :=
      ((tendsto_const_nhds.sub hε).smul tendsto_const_nhds).add (hε.smul tendsto_const_nhds)
    simpa using hlim
  let ν : ℕ → StrategySpace N := fun k ↦ stationaryDist N p (q k)
  have hν_mem : ∀ k : ℕ, ν k ∈ closedStrategyCube N := fun k ↦ by
    rw [mem_closedStrategyCube_iff]; intro i
    have hpos := fun j ↦ (stationaryDist_pos hN hp (hqk k) j).le
    have hle : (ν k).ofLp i ≤ ∑ j, (ν k).ofLp j :=
      Finset.single_le_sum (fun j _ ↦ hpos j) (Finset.mem_univ i)
    exact ⟨hpos i, hle.trans_eq (sum_stationaryDist_eq_one hN hp (hqk k))⟩
  obtain ⟨ν₀, hν₀_mem, φ, hφ_mono, hν_tend⟩ :=
    (isCompact_closedStrategyCube N).tendsto_subseq hν_mem
  have hqφ_tend : Filter.Tendsto (fun n ↦ q (φ n)) Filter.atTop (nhds (tftStrategy N)) :=
    hq_tend.comp hφ_mono.tendsto_atTop
  have hcoord : ∀ i : Fin (2 ^ (2 * N)),
      Filter.Tendsto (fun n ↦ (ν (φ n)).ofLp i) Filter.atTop (nhds (ν₀.ofLp i)) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto ν₀).comp hν_tend
  have hν₀_sum : ∑ i, ν₀.ofLp i = 1 := by
    have hsum_tend := tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
    have hconst : Filter.Tendsto (fun n ↦ ∑ i, (ν (φ n)).ofLp i) Filter.atTop (nhds 1) := by
      dsimp only [ν]
      simp_rw [sum_stationaryDist_eq_one hN hp (hqk _)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum_tend hconst
  have hM_tend : ∀ i j : Fin (2 ^ (2 * N)),
      Filter.Tendsto (fun n ↦ transitionMatrix N p (q (φ n)) i j) Filter.atTop
        (nhds (transitionMatrix N p (tftStrategy N) i j)) := fun i j ↦ by
    have hcont : Continuous fun z : StrategySpace N ↦ transitionMatrix N p z i j := by
      simp only [transitionMatrix_apply]; split_ifs
      · have hproj : Continuous fun z : StrategySpace N ↦ z.ofLp (dualState N i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (dualState N i)).continuous
        have hq_cont : ∀ d : Fin 4, Continuous fun z : StrategySpace N ↦
            quadrupleProb (p.ofLp i) (z.ofLp (dualState N i)) d := by
          intro d
          rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with
            rfl | rfl | rfl | rfl
          · simp only [quadrupleProb_zero]; exact continuous_const.mul hproj
          · simp only [quadrupleProb_one]
            exact continuous_const.mul (continuous_const.sub hproj)
          · simp only [quadrupleProb_two]; exact continuous_const.mul hproj
          · simp only [quadrupleProb_three]
            exact continuous_const.mul (continuous_const.sub hproj)
        exact hq_cont ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
      · exact continuous_const
    exact (hcont.tendsto (tftStrategy N)).comp hqφ_tend
  have hν₀_vec : ν₀.ofLp ᵥ* transitionMatrix N p (tftStrategy N) = ν₀.ofLp := by
    ext j
    have hlhs : Filter.Tendsto
        (fun n ↦ ∑ i, (ν (φ n)).ofLp i * transitionMatrix N p (q (φ n)) i j)
        Filter.atTop (nhds ((ν₀.ofLp ᵥ* transitionMatrix N p (tftStrategy N)) j)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ (hcoord i).mul (hM_tend i j)
    have hrhs : Filter.Tendsto
        (fun n ↦ ∑ i, (ν (φ n)).ofLp i * transitionMatrix N p (q (φ n)) i j)
        Filter.atTop (nhds (ν₀.ofLp j)) := by
      have heq : (fun n ↦ ∑ i, (ν (φ n)).ofLp i * transitionMatrix N p (q (φ n)) i j) =
          fun n ↦ (ν (φ n)).ofLp j := funext fun n ↦ by
        simpa [Matrix.vecMul, dotProduct] using
          congr_fun (stationaryDist_vecMul hN hp (hqk (φ n))) j
      rw [heq]; exact hcoord j
    exact tendsto_nhds_unique hlhs hrhs
  exact ⟨ν₀, fun i ↦ (mem_closedStrategyCube_iff.mp hν₀_mem i).1, hν₀_sum, hν₀_vec⟩

/-- Non-vanishing of the Press–Dyson denominator at $(\mathbf{p}, \mathrm{TFT})$ for every
interior strategy $\mathbf{p} \in C_N$ ($N \ge 1$). -/
theorem pressDysonDet_onesVec_tft_right_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    pressDysonDet N (onesVec N) p (tftStrategy N) ≠ 0 := by
  obtain ⟨ν₀, _, hν₀_sum, hν₀_vec⟩ := exists_stationary_tft_right hN hp
  rw [pressDysonDet_def]; intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := x (lastState N)
  let x' : Fin (2 ^ (2 * N)) → ℝ := Function.update x (lastState N) 0
  have hrel : (transitionMatrix N p (tftStrategy N) - 1) *ᵥ x' = (-c) • (onesVec N).ofLp := by
    ext i; have hrow := congr_fun hMx i
    simp only [Matrix.mulVec, dotProduct, pressDysonMatrix_apply, Pi.zero_apply] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastState N))] at hrow
    have htail : ∑ j ∈ Finset.univ.erase (lastState N),
        (if j = lastState N then 1 else
          (transitionMatrix N p (tftStrategy N) - 1) i j) * x j =
        ((transitionMatrix N p (tftStrategy N) - 1) *ᵥ x') i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastState N))]
      have hz : (transitionMatrix N p (tftStrategy N) - 1) i (lastState N) *
          x' (lastState N) = 0 := by simp [x']
      rw [hz, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
    simp only [↓reduceIte, onesVec_apply, one_mul] at hrow; rw [htail] at hrow
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]; linarith
  have hc0 : c = 0 := by
    have hdot := congrArg (ν₀.ofLp ⬝ᵥ ·) hrel
    rw [Matrix.dotProduct_mulVec] at hdot
    have hνM : ν₀.ofLp ᵥ* (transitionMatrix N p (tftStrategy N) - 1) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, hν₀_vec, sub_self]
    rw [hνM, zero_dotProduct] at hdot
    have hrhs : ν₀.ofLp ⬝ᵥ ((-c) • (onesVec N).ofLp) = -c := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, mul_neg,
        Finset.sum_neg_distrib, ← Finset.sum_mul, hν₀_sum, one_mul]
    linarith
  have hx'_eq : x' = x := by dsimp [x']; rw [← hc0, Function.update_eq_self]
  rw [hx'_eq, hc0, neg_zero, zero_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hrel
  obtain ⟨α, hα⟩ := exists_eq_smul_ones_of_transitionMatrix_tft_mulVec hN hp hrel
  have hα0 : α = 0 := by
    have h := congr_fun hα (lastState N)
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at h; exact h.symm.trans hc0
  exact hx0 (by simp [hα, hα0])

/-- Strict negativity of the Press–Dyson denominator at $(\mathbf{p}, \mathrm{TFT})$ for every
interior strategy $\mathbf{p} \in C_N$ ($N \ge 1$). -/
theorem pressDysonDet_onesVec_tft_right_lt_zero {N : ℕ} (hN : 1 ≤ N)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    pressDysonDet N (onesVec N) p (tftStrategy N) < 0 := by
  by_contra hge; push Not at hge
  let q₀ : StrategySpace N := (1 / 2 : ℝ) • onesVec N
  have hq₀ : q₀ ∈ openStrategyCube N := by
    rw [mem_openStrategyCube_iff]; intro i; simp [q₀]; norm_num
  let γ : ℝ → StrategySpace N := fun s ↦ (1 - s) • q₀ + s • tftStrategy N
  let g : ℝ → ℝ := fun s ↦ pressDysonDet N (onesVec N) p (γ s)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg_cont : Continuous g :=
    (contDiff_pressDysonDet N (onesVec N)).continuous.comp (continuous_const.prodMk hγ_cont)
  have hg0 : g 0 < 0 := by
    simpa [g, γ] using pressDysonDet_onesVec_lt_zero hN hp hq₀
  have hg1 : 0 ≤ g 1 := by simpa [g, γ] using hge
  obtain ⟨s, hs, hgs⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    hg_cont.continuousOn continuousOn_const (by linarith) hg1
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · exact pressDysonDet_onesVec_tft_right_ne_zero hN hp (by simpa [g, γ] using hgs)
  · have hγs : γ s ∈ openStrategyCube N := by
      rw [mem_openStrategyCube_iff]; intro i
      simp only [γ, q₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tftStrategy_apply,
        onesVec_apply]
      split_ifs <;> constructor <;> linarith [hs.1, hs_lt]
    exact pressDysonDet_onesVec_ne_zero hN hp hγs hgs

/-- **Lemma 5.1 (direction-dependent singular limit at $N = 1$, `main.tex:1671-1676`)**:
although $\mathrm{TFT}$ is a stationary point of `desingAntisymmField` and of
$\mathbf{x} \mapsto A_a(\mathbf{x}, \mathrm{TFT})$, at $\mathbf{p} = \mathbf{q} = \mathrm{TFT}$
the denominator vanishes and approaching $\mathrm{TFT}$ along distinct rays inside $C_1 = (0, 1)^4$
yields distinct limiting values of $(\dot{\mathbf{p}}_a)_{CC}$ whenever $f_{CD} \ne f_{DC}$. -/
theorem mem1_antisymmAdaptiveField_tft_directional_limits (f : StrategySpace 1) :
    (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4),
      (tftStrategy 1 + t • toStrategy (![-1, 1, -1, 1] : Fin 4 → ℝ)) ∈ openStrategyCube 1 ∧
      (tftStrategy 1 + t • toStrategy (![-1, 2, -1, 3] : Fin 4 → ℝ)) ∈ openStrategyCube 1 ∧
      (antisymmAdaptiveField 1 f
        (tftStrategy 1 + t • toStrategy (![-1, 1, -1, 1] : Fin 4 → ℝ))).ofLp 0 =
        (f.ofLp 1 - f.ofLp 2) / (16 * (1 - t)) ∧
      (antisymmAdaptiveField 1 f
        (tftStrategy 1 + t • toStrategy (![-1, 2, -1, 3] : Fin 4 → ℝ))).ofLp 0 =
        (f.ofLp 1 - f.ofLp 2) * (3 * (4 - 7 * t)) / (4 * (72 * t ^ 2 - 87 * t + 26))) ∧
    Filter.Tendsto (fun t : ℝ ↦ (antisymmAdaptiveField 1 f
        (tftStrategy 1 + t • toStrategy (![-1, 1, -1, 1] : Fin 4 → ℝ))).ofLp 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((f.ofLp 1 - f.ofLp 2) / 16)) ∧
    Filter.Tendsto (fun t : ℝ ↦ (antisymmAdaptiveField 1 f
        (tftStrategy 1 + t • toStrategy (![-1, 2, -1, 3] : Fin 4 → ℝ))).ofLp 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * (f.ofLp 1 - f.ofLp 2) / 26)) := by
  let p₁ : ℝ → StrategySpace 1 :=
    fun t ↦ tftStrategy 1 + t • toStrategy (![-1, 1, -1, 1] : Fin 4 → ℝ)
  let p₂ : ℝ → StrategySpace 1 :=
    fun t ↦ tftStrategy 1 + t • toStrategy (![-1, 2, -1, 3] : Fin 4 → ℝ)
  have hval : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4), p₁ t ∈ openStrategyCube 1 ∧ p₂ t ∈ openStrategyCube 1 ∧
      (antisymmAdaptiveField 1 f (p₁ t)).ofLp 0 = (f.ofLp 1 - f.ofLp 2) / (16 * (1 - t)) ∧
      (antisymmAdaptiveField 1 f (p₂ t)).ofLp 0 =
        (f.ofLp 1 - f.ofLp 2) * (3 * (4 - 7 * t)) / (4 * (72 * t ^ 2 - 87 * t + 26)) := by
    intro t ht
    have h1 : p₁ t ∈ openStrategyCube 1 := mem_openStrategyCube_iff.mpr fun i ↦ by
      fin_cases i <;> simp [p₁, tftStrategy_apply, toStrategy_apply] <;> constructor <;>
        linarith [ht.1, ht.2]
    have h2 : p₂ t ∈ openStrategyCube 1 := mem_openStrategyCube_iff.mpr fun i ↦ by
      fin_cases i <;> simp [p₂, tftStrategy_apply, toStrategy_apply] <;> constructor <;>
        linarith [ht.1, ht.2]
    have hd1 := pressDysonDet_onesVec_ne_zero (by decide) h1 h1
    have hd2 := pressDysonDet_onesVec_ne_zero (by decide) h2 h2
    refine ⟨h1, h2, ?_, ?_⟩
    · have hc1 : (p₁ t).ofLp 0 = 1 - t ∧ (p₁ t).ofLp 1 = t ∧ (p₁ t).ofLp 2 = 1 - t ∧
          (p₁ t).ofLp 3 = t := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₁, tftStrategy_apply, toStrategy_apply] <;> ring
      rw [antisymmAdaptiveField_one_eq_explicit f hd1, mem1AntisymmFormula_def, toStrategy_apply,
        Matrix.cons_val_zero,
        show mem1AntisymmDenom (p₁ t) = 32 * t ^ 2 * (1 - t) ^ 2 by
          rw [mem1AntisymmDenom_def, mem1DenomQuad_def, hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2]; ring,
        hc1.2.1, hc1.2.2.1, hc1.2.2.2]
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [ht.1.ne', h1mt]; ring
    · have hc2 : (p₂ t).ofLp 0 = 1 - t ∧ (p₂ t).ofLp 1 = 2 * t ∧ (p₂ t).ofLp 2 = 1 - t ∧
          (p₂ t).ofLp 3 = 3 * t := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [p₂, tftStrategy_apply, toStrategy_apply] <;> ring
      rw [antisymmAdaptiveField_one_eq_explicit f hd2, mem1AntisymmFormula_def, toStrategy_apply,
        Matrix.cons_val_zero,
        show mem1AntisymmDenom (p₂ t) = 4 * t ^ 2 * (3 * t - 2) * (24 * t - 13) by
          rw [mem1AntisymmDenom_def, mem1DenomQuad_def, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2]; ring,
        show 72 * t ^ 2 - 87 * t + 26 = (3 * t - 2) * (24 * t - 13) by ring,
        hc2.2.1, hc2.2.2.1, hc2.2.2.2]
      have hfac1 : 3 * t - 2 ≠ 0 := by linarith [ht.2]
      have hfac2 : 24 * t - 13 ≠ 0 := by linarith [ht.2]
      field_simp [ht.1.ne', hfac1, hfac2]; ring
  refine ⟨hval, ?_, ?_⟩
  · refine Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (by norm_num))
      fun t ht ↦ (hval t ht).2.2.1.symm) ?_
    simpa using (by fun_prop (disch := norm_num) : ContinuousAt (fun t : ℝ ↦
      (f.ofLp 1 - f.ofLp 2) / (16 * (1 - t))) 0).tendsto.mono_left nhdsWithin_le_nhds
  · refine Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (by norm_num))
      fun t ht ↦ (hval t ht).2.2.2.symm) ?_
    simpa [show (f.ofLp 1 - f.ofLp 2) * (3 * 4) / (4 * 26) = 3 * (f.ofLp 1 - f.ofLp 2) / 26 by
      ring] using (by fun_prop (disch := norm_num) : ContinuousAt (fun t : ℝ ↦
        (f.ofLp 1 - f.ofLp 2) * (3 * (4 - 7 * t)) / (4 * (72 * t ^ 2 - 87 * t + 26)))
      0).tendsto.mono_left nhdsWithin_le_nhds

/-- **Lemma 5.1 (singular discontinuity at TFT, `main.tex:1671-1676`)**: for the donation game
$U = \begin{pmatrix} 1 & -1 \\ 2 & 0 \end{pmatrix}$ (`IsPrisonersDilemma U` and
`HasEqualGains U`), the Press–Dyson denominator vanishes at `(TFT, TFT)` and
`antisymmAdaptiveField 1 (payoffVec 1 U)` has no limit along $C_1$ at `tftStrategy 1` (and in
particular is not continuous at `tftStrategy 1`). -/
theorem counterexample_lemma5_1_singular_tft :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
      IsPrisonersDilemma U ∧ HasEqualGains U ∧
        pressDysonDet 1 (onesVec 1) (tftStrategy 1) (tftStrategy 1) = 0 ∧
        (∀ L : StrategySpace 1,
          ¬ Filter.Tendsto (antisymmAdaptiveField 1 (payoffVec 1 U))
            (nhdsWithin (tftStrategy 1) (openStrategyCube 1)) (nhds L)) ∧
        ¬ ContinuousAt (antisymmAdaptiveField 1 (payoffVec 1 U)) (tftStrategy 1) := by
  let U := donationStageMatrix 2 1
  let f := payoffVec 1 U
  obtain ⟨hmem, htend1, htend2⟩ := mem1_antisymmAdaptiveField_tft_directional_limits f
  have hr1 : roundPair 1 1 0 = 1 := by ext; simp [val_roundPair]
  have hr2 : roundPair 1 2 0 = 2 := by ext; simp [val_roundPair]
  have hf12 : f.ofLp 1 - f.ofLp 2 = -3 := by
    have h1 : f.ofLp 1 = -1 := by
      simp [f, U, payoffVec_apply, hr1]
    have h2 : f.ofLp 2 = 2 := by
      simp [f, U, payoffVec_apply, hr2]
    linarith
  have hnolim : ∀ L : StrategySpace 1,
      ¬ Filter.Tendsto (antisymmAdaptiveField 1 f)
        (nhdsWithin (tftStrategy 1) (openStrategyCube 1)) (nhds L) := by
    intro L hL
    let r₁ : ℝ → StrategySpace 1 :=
      fun t ↦ tftStrategy 1 + t • toStrategy (![-1, 1, -1, 1] : Fin 4 → ℝ)
    let r₂ : ℝ → StrategySpace 1 :=
      fun t ↦ tftStrategy 1 + t • toStrategy (![-1, 2, -1, 3] : Fin 4 → ℝ)
    have hr₁ : Filter.Tendsto r₁ (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (tftStrategy 1) (openStrategyCube 1)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num))
        fun t ht ↦ (hmem t ht).1⟩
      have hc : Continuous r₁ := continuous_const.add (continuous_id.smul continuous_const)
      simpa [r₁] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hr₂ : Filter.Tendsto r₂ (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (tftStrategy 1) (openStrategyCube 1)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num))
        fun t ht ↦ (hmem t ht).2.1⟩
      have hc : Continuous r₂ := continuous_const.add (continuous_id.smul continuous_const)
      simpa [r₂] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hproj :
        Filter.Tendsto (fun x : StrategySpace 1 ↦ x.ofLp 0) (nhds L) (nhds (L.ofLp 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto L
    have heq1 := tendsto_nhds_unique ((hproj.comp hL).comp hr₁) htend1
    have heq2 := tendsto_nhds_unique ((hproj.comp hL).comp hr₂) htend2
    rw [hf12] at heq1 heq2
    linarith
  refine ⟨U, isPrisonersDilemma_donationStageMatrix (by norm_num) (by norm_num),
    hasEqualGains_donationStageMatrix 2 1, pressDysonDet_onesVec_tft_self_eq_zero (by decide),
    hnolim, ?_⟩
  intro hcont
  exact hnolim (antisymmAdaptiveField 1 f (tftStrategy 1))
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-! ### Lemma 5.4 & Eq. (5.3): Reparameterization to the Desingularized Field -/

/-- **Lemma 5.4 (`main.tex:1697-1725`)**: wherever the Press–Dyson denominator is nonzero,
`antisymmAdaptiveField N f p` equals `(1 / (2 * D₂(p, p))) • desingAntisymmField N f p`. -/
theorem antisymmAdaptiveField_eq_smul_desingAntisymmField (N : ℕ) (f p : StrategySpace N)
    (hdet : pressDysonDet N (onesVec N) p p ≠ 0) :
    antisymmAdaptiveField N f p =
      (1 / (2 * pressDysonDet N (onesVec N) p p)) • desingAntisymmField N f p := by
  let φ : StrategySpace N := f - matVec (playerSwapMatrix N) f
  let D₁ : StrategySpace N → ℝ := fun x ↦ pressDysonDet N φ x p
  let D₂ : StrategySpace N → ℝ := fun x ↦ pressDysonDet N (onesVec N) x p
  have hD₁p : D₁ p = 0 := by
    have hs := antisymmPayoffDet_self N f p; rw [antisymmPayoffDet_eq_det_div] at hs
    rcases mul_eq_zero.mp hs with h0 | hd
    · norm_num at h0
    · exact (div_eq_zero_iff.mp hd).resolve_right hdet
  have hd1 := hasGradientAt_iff_hasFDerivAt.mp
    (differentiableAt_pressDysonDet_left N φ p p).hasGradientAt
  have hd2 : HasFDerivAt D₂ (fderiv ℝ D₂ p) p :=
    (differentiableAt_pressDysonDet_left N (onesVec N) p p).hasFDerivAt
  have hinv := (hasDerivAt_inv (show D₂ p ≠ 0 from hdet)).comp_hasFDerivAt p hd2
  have hdiv : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * (D₁ x * (D₂ x)⁻¹))
      ((1 / 2 : ℝ) • ((D₂ p)⁻¹ • InnerProductSpace.toDual ℝ (StrategySpace N)
        (desingAntisymmField N f p))) p := by
    simpa [hD₁p, desingAntisymmField_def, D₁, φ] using (hd1.mul hinv).const_mul (1 / 2 : ℝ)
  have heq : (fun x ↦ antisymmPayoffDet N f x p) = fun x ↦ (1 / 2 : ℝ) * (D₁ x * (D₂ x)⁻¹) := by
    ext x; dsimp only [D₁, D₂, φ]; rw [antisymmPayoffDet_eq_det_div, div_eq_mul_inv, div_eq_mul_inv]
  rw [antisymmAdaptiveField_def, heq]
  have hgrad : HasGradientAt (fun x ↦ (1 / 2 : ℝ) * (D₁ x * (D₂ x)⁻¹))
      ((1 / (2 * D₂ p)) • desingAntisymmField N f p) p := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul,
      show (1 / (2 * D₂ p) : ℝ) = (1 / 2) * (D₂ p)⁻¹ by ring, ← smul_smul]
    exact hdiv
  exact hgrad.gradient

/-- **Eq. (5.3) (`main.tex:1722`)**: rescaling `antisymmAdaptiveField` by $2 D_2(\mathbf{p},
\mathbf{p})$ recovers `desingAntisymmField`. -/
theorem desingAntisymmField_eq_two_mul_pressDysonDet_smul (N : ℕ) (f p : StrategySpace N)
    (hdet : pressDysonDet N (onesVec N) p p ≠ 0) :
    desingAntisymmField N f p =
      (2 * pressDysonDet N (onesVec N) p p) • antisymmAdaptiveField N f p := by
  rw [antisymmAdaptiveField_eq_smul_desingAntisymmField N f p hdet, smul_smul,
    mul_one_div_cancel (mul_ne_zero two_ne_zero hdet), one_smul]

/-- **Lemma 5.4 on $C_N = (0, 1)^{2^{2N}}$**: specialization of
`antisymmAdaptiveField_eq_smul_desingAntisymmField` to interior strategies ($N \ge 1$). -/
theorem antisymmAdaptiveField_eq_desing_of_mem {N : ℕ} (hN : 1 ≤ N) (f : StrategySpace N)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    antisymmAdaptiveField N f p =
      (1 / (2 * pressDysonDet N (onesVec N) p p)) • desingAntisymmField N f p :=
  antisymmAdaptiveField_eq_smul_desingAntisymmField N f p (pressDysonDet_onesVec_ne_zero hN hp hp)

/-! ### Proposition 5.5: Gradient Orthogonality and Trajectory Invariance -/

/-- **Proposition 5.5 (orthogonality for `antisymmAdaptiveField`, `main.tex:1732-1745`)**. -/
theorem inner_gradient_invDiff_antisymmAdaptiveField {N : ℕ} (hN : 1 ≤ N)
    (f : StrategySpace N) {I : Fin (2 ^ (2 * (N - 1)))} (hI : IsSameDecisionHistory (N - 1) I)
    {p : StrategySpace N} (hdet : pressDysonDet N (onesVec N) p p ≠ 0) :
    inner ℝ (gradient (invDiff N hN I) p) (antisymmAdaptiveField N f p) = 0 := by
  rw [antisymmAdaptiveField_eq_smul_desingAntisymmField N f p hdet, inner_smul_right,
    inner_gradient_invDiff_desingAntisymmField hN f hI p, mul_zero]

/-- **Proposition 5.5 on $C_N = (0, 1)^{2^{2N}}$**: gradient orthogonality for every interior
strategy `p ∈ openStrategyCube N`. -/
theorem inner_gradient_invDiff_antisymmAdaptiveField_of_mem {N : ℕ} (hN : 1 ≤ N)
    (f : StrategySpace N) {I : Fin (2 ^ (2 * (N - 1)))} (hI : IsSameDecisionHistory (N - 1) I)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    inner ℝ (gradient (invDiff N hN I) p) (antisymmAdaptiveField N f p) = 0 :=
  inner_gradient_invDiff_antisymmAdaptiveField hN f hI (pressDysonDet_onesVec_ne_zero hN hp hp)

/-- **Proposition 5.5 (trajectory invariance, `main.tex:1736-1741`)**: for any $N \ge 1$, any
payoff vector $\mathbf{f} \in \mathbb{R}^{2^{2N}}$, and any same-decision suffix $I$, the
difference $p_{CD\, I} - p_{DC\, I}$ is constant along any trajectory of `antisymmAdaptiveField`
on a convex interval where the Press–Dyson denominator is nonzero. -/
theorem invDiff_const_along_antisymm_trajectory {N : ℕ} (hN : 1 ≤ N) (f : StrategySpace N)
    {I : Fin (2 ^ (2 * (N - 1)))} (hI : IsSameDecisionHistory (N - 1) I)
    {S : Set ℝ} (hS : Convex ℝ S) {γ : ℝ → StrategySpace N}
    (hγ : IsTrajectoryOn (antisymmAdaptiveField N f) S γ)
    (hdet : ∀ t ∈ S, pressDysonDet N (onesVec N) (γ t) (γ t) ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    invDiff N hN I (γ t₁) = invDiff N hN I (γ t₂) := by
  let g : StrategySpace N := EuclideanSpace.single (prependOldestRound hN 1 I) (1 : ℝ) -
    EuclideanSpace.single (prependOldestRound hN 2 I) 1
  have hinv_eq : invDiff N hN I = fun x : StrategySpace N ↦ inner ℝ g x := by
    ext x; rw [invDiff_def, inner_sub_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]; simp
  have hderiv : ∀ t ∈ S, HasDerivAt (fun s ↦ invDiff N hN I (γ s)) 0 t := fun t ht ↦ by
    have hgrad : HasGradientAt (invDiff N hN I) g (γ t) := by
      rw [hinv_eq, hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ g).hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ invDiff N hN I (γ s))
        (inner ℝ g (antisymmAdaptiveField N f (γ t))) t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hasGradientAt_iff_hasFDerivAt.mp hgrad).comp_hasDerivAt t (isTrajectoryOn_iff.mp hγ t ht)
    have h0 := inner_gradient_invDiff_antisymmAdaptiveField hN f hI (hdet t ht)
    rw [hgrad.gradient] at h0; exact h0 ▸ hcomp
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge h12)).symm
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · rfl
  · have hsub : Set.Icc t₁ t₂ ⊆ S := hS.ordConnected.out ht₁ ht₂
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ invDiff N hN I (γ s))
      (fun _ ↦ 0) hlt (fun t ht ↦ (hderiv t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (hsub ⟨ht.1.le, ht.2.le⟩))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_pos.mpr hlt).ne')).symm

/-- **Proposition 5.5 on $C_N = (0, 1)^{2^{2N}}$**: invariance along interior trajectories. -/
theorem invDiff_const_along_antisymm_trajectory_of_mem {N : ℕ} (hN : 1 ≤ N)
    (f : StrategySpace N) {I : Fin (2 ^ (2 * (N - 1)))} (hI : IsSameDecisionHistory (N - 1) I)
    {S : Set ℝ} (hS : Convex ℝ S) {γ : ℝ → StrategySpace N}
    (hγ : IsTrajectoryOn (antisymmAdaptiveField N f) S γ)
    (hγ_mem : ∀ t ∈ S, γ t ∈ openStrategyCube N) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    invDiff N hN I (γ t₁) = invDiff N hN I (γ t₂) :=
  invDiff_const_along_antisymm_trajectory hN f hI hS hγ
    (fun t ht ↦ pressDysonDet_onesVec_ne_zero hN (hγ_mem t ht) (hγ_mem t ht)) ht₁ ht₂

/-- **Proposition 5.5 (special case $p_{CDCC\ldots CC} - p_{DCCC\ldots CC}$, `main.tex:1739`)**. -/
theorem invDiff_zero_const_along_antisymm_trajectory {N : ℕ} (hN : 1 ≤ N) (f : StrategySpace N)
    {S : Set ℝ} (hS : Convex ℝ S) {γ : ℝ → StrategySpace N}
    (hγ : IsTrajectoryOn (antisymmAdaptiveField N f) S γ)
    (hγ_mem : ∀ t ∈ S, γ t ∈ openStrategyCube N) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    invDiff N hN ⟨0, by positivity⟩ (γ t₁) = invDiff N hN ⟨0, by positivity⟩ (γ t₂) :=
  invDiff_const_along_antisymm_trajectory_of_mem hN f
    ((dualState_eq_self_iff_isSameDecisionHistory (N - 1) 0).mp (dualState_zero_state (N - 1)))
    hS hγ hγ_mem ht₁ ht₂

/-- **Proposition 5.5 (special case $p_{CDDD\ldots DD} - p_{DCDD\ldots DD}$, `main.tex:1740`)**. -/
theorem invDiff_lastState_const_along_antisymm_trajectory {N : ℕ} (hN : 1 ≤ N)
    (f : StrategySpace N) {S : Set ℝ} (hS : Convex ℝ S) {γ : ℝ → StrategySpace N}
    (hγ : IsTrajectoryOn (antisymmAdaptiveField N f) S γ)
    (hγ_mem : ∀ t ∈ S, γ t ∈ openStrategyCube N) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    invDiff N hN (lastState (N - 1)) (γ t₁) = invDiff N hN (lastState (N - 1)) (γ t₂) :=
  invDiff_const_along_antisymm_trajectory_of_mem hN f
    ((dualState_eq_self_iff_isSameDecisionHistory (N - 1) (lastState (N - 1))).mp
      (dualState_lastState (N - 1))) hS hγ hγ_mem ht₁ ht₂

/-! ### Remark 5.2: Non-Equidistance from Tit-for-Tat for $N = 2$ (`main.tex:1678-1680`) -/

/-- `desingAntisymmField N f` is $C^1$ everywhere on `StrategySpace N`. -/
theorem contDiff_desingAntisymmField (N : ℕ) (f : StrategySpace N) :
    ContDiff ℝ 1 (desingAntisymmField N f) := by
  let φ := f - matVec (playerSwapMatrix N) f
  let F : StrategySpace N × StrategySpace N → ℝ := fun z ↦ pressDysonDet N φ z.1 z.2
  have hF2 : ContDiff ℝ 2 F := (contDiff_pressDysonDet N φ).of_le (by simp)
  have hDf : ContDiff ℝ 1 (fderiv ℝ F) := hF2.fderiv_right (by norm_num)
  rw [contDiff_euclidean]; intro i
  have hcomp_eq : (fun p : StrategySpace N ↦ (desingAntisymmField N f p).ofLp i) =
      fun p ↦ (fderiv ℝ F (p, p)) (EuclideanSpace.single i (1 : ℝ), (0 : StrategySpace N)) := by
    ext p
    have hFp := (contDiff_pressDysonDet N φ).differentiable (by simp) (p, p)
    let g : StrategySpace N → StrategySpace N × StrategySpace N := fun x ↦ (x, p)
    have hg : HasFDerivAt g (ContinuousLinearMap.inl ℝ (StrategySpace N) (StrategySpace N)) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const p p)
    have hcomp : HasFDerivAt (F ∘ g)
        ((fderiv ℝ F (p, p)).comp (ContinuousLinearMap.inl ℝ (StrategySpace N) (StrategySpace N)))
        p := hFp.hasFDerivAt.comp (f := g) p hg
    have hgrad := hasGradientAt_iff_hasFDerivAt.mp
      (differentiableAt_pressDysonDet_left N φ p p).hasGradientAt
    have huniq := congrArg (fun L : StrategySpace N →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      (hgrad.unique hcomp)
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, starRingEnd_apply,
      star_trivial] at huniq
    simpa [desingAntisymmField_def, F, φ] using huniq
  rw [hcomp_eq]; exact (hDf.comp (contDiff_id.prodMk contDiff_id)).clm_apply contDiff_const

/-- Wherever the Press–Dyson denominator is nonzero, `antisymmAdaptiveField N f` is $C^1$ at
`p`. -/
theorem contDiffAt_antisymmAdaptiveField (N : ℕ) (f : StrategySpace N) {p : StrategySpace N}
    (hdet : pressDysonDet N (onesVec N) p p ≠ 0) :
    ContDiffAt ℝ 1 (antisymmAdaptiveField N f) p := by
  let D₂ : StrategySpace N → ℝ := fun x ↦ pressDysonDet N (onesVec N) x x
  have hD₂ : ContDiff ℝ 1 D₂ :=
    ((contDiff_pressDysonDet N (onesVec N)).of_le (by simp)).comp (contDiff_id.prodMk contDiff_id)
  have hev : antisymmAdaptiveField N f =ᶠ[nhds p]
      fun x ↦ (2 * D₂ x)⁻¹ • desingAntisymmField N f x := by
    filter_upwards [hD₂.continuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hdet)]
      with x hx
    rw [antisymmAdaptiveField_eq_smul_desingAntisymmField N f x hx, one_div]
  exact ((contDiffAt_const.mul hD₂.contDiffAt).inv (mul_ne_zero two_ne_zero hdet)).smul
    (contDiff_desingAntisymmField N f).contDiffAt |>.congr_of_eventuallyEq hev

private theorem hasDerivAt_det_add_smul_of_left_right_null {n : ℕ}
    (M₀ dM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (u w : Fin (n + 1) → ℝ)
    (hu : u ᵥ* M₀ = 0) (hw : M₀ *ᵥ w = 0)
    (hu_last : u (Fin.last n) ≠ 0) (hw_last : w (Fin.last n) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (M₀ + t • dM).det)
      (((u ⬝ᵥ (dM *ᵥ w)) / (u (Fin.last n) * w (Fin.last n))) *
        (M₀.submatrix Fin.castSucc Fin.castSucc).det) 0 := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = Fin.last n then u j else if i = j then 1 else 0
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if j = Fin.last n then w i else if i = j then 1 else 0
  have hL_det : L.det = u (Fin.last n) := by
    have hlt : L.IsLowerTriangular := fun i j (h : i < j) ↦ by
      simp [L, show i ≠ Fin.last n from fun hx ↦ by subst hx; exact not_lt_of_ge (Fin.le_last j) h,
        h.ne]
    rw [Matrix.det_of_isLowerTriangular L hlt,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n)),
      Finset.prod_eq_one fun i hi ↦ by simp [L, Finset.ne_of_mem_erase hi]]; simp [L]
  have hR_det : R.det = w (Fin.last n) := by
    have hut : R.IsUpperTriangular := fun i j (h : j < i) ↦ by
      simp [R, show j ≠ Fin.last n from fun hx ↦ by subst hx; exact not_lt_of_ge (Fin.le_last i) h,
        h.ne']
    rw [Matrix.det_of_isUpperTriangular hut,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n)),
      Finset.prod_eq_one fun i hi ↦ by simp [R, Finset.ne_of_mem_erase hi]]; simp [R]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := L * M₀ * R
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := L * dM * R
  have hA_last_row : ∀ j, A (Fin.last n) j = 0 := fun j ↦ by
    have hLM : ∀ k, (L * M₀) (Fin.last n) k = 0 := fun k ↦ by
      simpa [Matrix.mul_apply, L, Matrix.vecMul, dotProduct] using congr_fun hu k
    dsimp only [A]; rw [Matrix.mul_apply]; simp [hLM]
  have hA_last_col : ∀ i, A i (Fin.last n) = 0 := fun i ↦ by
    have hMR : ∀ a, (M₀ * R) a (Fin.last n) = 0 := fun a ↦ by
      simpa [Matrix.mul_apply, R, Matrix.mulVec, dotProduct] using congr_fun hw a
    dsimp only [A]; rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [hMR]
  have hA_sub : A.submatrix Fin.castSucc Fin.castSucc = M₀.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    have hrow : ∀ k, (L * M₀) i.castSucc k = M₀ i.castSucc k := fun k ↦ by
      simp [Matrix.mul_apply, L, (Fin.castSucc_lt_last i).ne]
    simp [A, Matrix.mul_apply, hrow, R, (Fin.castSucc_lt_last j).ne]
  have hB_last : B (Fin.last n) (Fin.last n) = u ⬝ᵥ (dM *ᵥ w) := by
    have hrow : ∀ k, (L * dM) (Fin.last n) k = (u ᵥ* dM) k := fun k ↦ by
      simp [Matrix.mul_apply, L, Matrix.vecMul, dotProduct]
    have hdot : B (Fin.last n) (Fin.last n) = (u ᵥ* dM) ⬝ᵥ w := by
      dsimp only [B]; rw [Matrix.mul_apply]; simp [hrow, R, dotProduct]
    rw [hdot, ← Matrix.dotProduct_mulVec]
  have hdet_diff : ∀ {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ),
      Differentiable ℝ (fun t : ℝ ↦ (M₁ + t • M₂).det) := fun M₁ M₂ ↦
    (by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
        (contDiff_prod fun i _ ↦ contDiff_const.add (contDiff_id.mul contDiff_const)) :
      ContDiff ℝ 1 (fun t : ℝ ↦ (M₁ + t • M₂).det)).differentiable one_ne_zero
  have hAB : HasDerivAt (fun t : ℝ ↦ (A + t • B).det)
      ((u ⬝ᵥ (dM *ᵥ w)) * (M₀.submatrix Fin.castSucc Fin.castSucc).det) 0 := by
    have hsum_eq : (fun t : ℝ ↦ (A + t • B).det) = fun t ↦ ∑ j : Fin (n + 1),
        ((-1 : ℝ) ^ ((Fin.last n).val + j.val) * (t * B (Fin.last n) j)) *
          (A.submatrix (Fin.last n).succAbove j.succAbove +
            t • B.submatrix (Fin.last n).succAbove j.succAbove).det := by
      ext t; rw [Matrix.det_succ_row (A + t • B) (Fin.last n)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA_last_row j, zero_add]; rfl
    rw [hsum_eq]
    have hterm : ∀ j : Fin (n + 1), HasDerivAt (fun t : ℝ ↦
          ((-1 : ℝ) ^ ((Fin.last n).val + j.val) * (t * B (Fin.last n) j)) *
            (A.submatrix (Fin.last n).succAbove j.succAbove +
              t • B.submatrix (Fin.last n).succAbove j.succAbove).det)
          (if j = Fin.last n then (u ⬝ᵥ (dM *ᵥ w)) * (M₀.submatrix Fin.castSucc Fin.castSucc).det
            else 0) 0 := fun j ↦ by
      have hf : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ ((Fin.last n).val + j.val) *
            (t * B (Fin.last n) j))
          ((-1 : ℝ) ^ ((Fin.last n).val + j.val) * B (Fin.last n) j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B (Fin.last n) j)).const_mul _
      have hprod := hf.fun_mul (hdet_diff (A.submatrix (Fin.last n).succAbove j.succAbove)
        (B.submatrix (Fin.last n).succAbove j.succAbove) 0).hasDerivAt
      by_cases hj : j = Fin.last n
      · subst hj
        have hsign : (-1 : ℝ) ^ ((Fin.last n).val + (Fin.last n).val) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        simpa [hsign, hB_last, Fin.succAbove_last, hA_sub] using hprod
      · cases n with
        | zero => exact (hj (Fin.eq_zero j)).elim
        | succ m =>
          have hj_le : j ≤ (Fin.last m).castSucc := by
            rw [Fin.le_def, Fin.val_castSucc, Fin.val_last]
            have := j.isLt; have : j.val ≠ m + 1 := fun h ↦ hj (Fin.ext (by simpa using h)); omega
          have hjk : j.succAbove (Fin.last m) = Fin.last (m + 1) := by
            rw [Fin.succAbove_of_le_castSucc j (Fin.last m) hj_le]; rfl
          have hm0 : (A.submatrix Fin.castSucc j.succAbove).det = 0 := by
            rw [← Matrix.exists_mulVec_eq_zero_iff]
            refine ⟨Pi.single (Fin.last m) 1, fun h ↦ by simpa using congr_fun h (Fin.last m), ?_⟩
            ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Pi.zero_apply, hjk, hA_last_col]
          simpa [hj, hm0] using hprod
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hscale : (fun t : ℝ ↦ (M₀ + t • dM).det) =
      fun t ↦ (u (Fin.last n) * w (Fin.last n))⁻¹ * (A + t • B).det := funext fun t ↦ by
    have hLMR : A + t • B = L * (M₀ + t • dM) * R := by simp [A, B, Matrix.mul_add, Matrix.add_mul]
    rw [hLMR, Matrix.det_mul, Matrix.det_mul, hL_det, hR_det]; field_simp [hu_last, hw_last]
  rw [hscale]; convert hAB.const_mul (u (Fin.last n) * w (Fin.last n))⁻¹ using 1; ring

private def phi2 : Fin 16 → ℤ := ![0, -3, 3, 0, -3, -6, 0, -3, 3, 0, 6, 3, 0, -3, 3, 0]
private def a2 (i : Fin 16) : ℤ := if i.val = 1 then 2 else 3
private def v6 (i : Fin 16) : ℤ := a2 i - if i.val % 2 = 0 then 6 else 0
private def dual2 : Fin 16 → Fin 16 := ![0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15]
private def qp36 (y z : ℤ) (d : Fin 4) : ℤ :=
  if d.val = 0 then y * z else if d.val = 1 then y * (6 - z)
  else if d.val = 2 then (6 - y) * z else (6 - y) * (6 - z)
private def dqp6 (z : ℤ) (d : Fin 4) : ℤ :=
  if d.val = 0 then z else if d.val = 1 then 6 - z else if d.val = 2 then -z else -(6 - z)
private def M0_int : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j ↦
  if j.val = 15 then 18 * phi2 i
  else (if j.val / 4 = i.val % 4 then
    qp36 (a2 i) (a2 (dual2 i)) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ else 0) -
    (if i = j then 36 else 0)
private def dM_int : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j ↦
  if j.val = 15 then 0 else if j.val / 4 = i.val % 4 then
    v6 i * dqp6 (a2 (dual2 i)) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ else 0
private def u_int : Fin 16 → ℤ :=
  ![24, 24, 24, 24, 23, 23, 27, 27, 23, 27, 23, 27, 26, 26, 26, 26]
private def w_int : Fin 16 → ℤ := ![0, -5, 5, 0, -3, -9, 3, -3, 3, -3, 9, 3, 0, -6, 6, 2]
private def B15_int : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
  ![-1488, -864, -864, -864, -672, -672, -816, -816, -672, -816, -672, -816, -624, -624, -624],
  ![-696, -1320, -696, -696, -771, -771, -991, -991, -693, -809, -693, -809, -624, -624, -624],
  ![-696, -696, -1320, -696, -693, -693, -809, -809, -771, -991, -771, -991, -624, -624, -624],
  ![-576, -576, -576, -1200, -552, -552, -648, -648, -552, -648, -552, -648, -624, -624, -624],
  ![-864, -864, -864, -864, -1296, -672, -816, -816, -672, -816, -672, -816, -624, -624, -624],
  ![-720, -720, -720, -720, -846, -1470, -966, -966, -690, -810, -690, -810, -624, -624, -624],
  ![-720, -720, -720, -720, -690, -690, -1434, -810, -846, -966, -846, -966, -624, -624, -624],
  ![-576, -576, -576, -576, -552, -552, -648, -1272, -552, -648, -552, -648, -624, -624, -624],
  ![-864, -864, -864, -864, -672, -672, -816, -816, -1296, -816, -672, -816, -624, -624, -624],
  ![-720, -720, -720, -720, -846, -846, -966, -966, -690, -1434, -690, -810, -624, -624, -624],
  ![-720, -720, -720, -720, -690, -690, -810, -810, -846, -966, -1470, -966, -624, -624, -624],
  ![-576, -576, -576, -576, -552, -552, -648, -648, -552, -648, -552, -1272, -624, -624, -624],
  ![-864, -864, -864, -864, -672, -672, -816, -816, -672, -816, -672, -816, -1248, -624, -624],
  ![-720, -720, -720, -720, -846, -846, -966, -966, -690, -810, -690, -810, -624, -1248, -624],
  ![-720, -720, -720, -720, -690, -690, -810, -810, -846, -966, -846, -966, -624, -624, -1248]]

private theorem u_int_vecMul : u_int ᵥ* M0_int = 0 := by decide
private theorem M0_int_mulVec_w : M0_int *ᵥ w_int = 0 := by decide
private theorem u_dot_dM_w : u_int ⬝ᵥ (dM_int *ᵥ w_int) = -1728 := by decide
private theorem M15_mul_B15 :
    M0_int.submatrix Fin.castSucc Fin.castSucc * B15_int = (22464 : ℤ) • 1 := by decide
private theorem dualState_two_eq_dual2 (i : Fin 16) :
    dualState 2 i = dual2 i := dualState_two_apply i
private theorem roundPair_two_eq (i : Fin 16) (k : Fin 2) :
    roundPair 2 i k = ⟨(i.val / 4 ^ (1 - k.val)) % 4, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (val_roundPair 2 i k)

/-- **Remark 5.2 (nonzero radial inner product at $N = 2$, `main.tex:1678-1680`)**: at the
interior donation-game strategy $p_0$ (`p₀.ofLp i = 1/3` for $i = 1$, `1/2` otherwise),
$\langle \mathbf{p}_0 - \mathrm{TFT}, \dot{\mathbf{p}}_a(\mathbf{p}_0) \rangle \ne 0$. -/
theorem remark5_2_inner_ne_zero :
    let U := donationStageMatrix 2 1
    let p₀ : StrategySpace 2 :=
      toStrategy (fun i : Fin 16 ↦ if i.val = 1 then (1 / 3 : ℝ) else 1 / 2)
    p₀ ∈ openStrategyCube 2 ∧
      inner ℝ (p₀ - tftStrategy 2) (antisymmAdaptiveField 2 (payoffVec 2 U) p₀) ≠ 0 := by
  dsimp only
  let U := donationStageMatrix 2 1
  let p₀ : StrategySpace 2 :=
    toStrategy (fun i : Fin 16 ↦ if i.val = 1 then (1 / 3 : ℝ) else 1 / 2)
  have hp₀ : p₀ ∈ openStrategyCube 2 := by
    rw [mem_openStrategyCube_iff]; intro i; simp only [p₀, toStrategy_apply]; split_ifs <;> norm_num
  have hdet : pressDysonDet 2 (onesVec 2) p₀ p₀ ≠ 0 :=
    pressDysonDet_onesVec_ne_zero (by decide) hp₀ hp₀
  refine ⟨hp₀, ?_⟩
  rw [antisymmAdaptiveField_eq_smul_desingAntisymmField 2 (payoffVec 2 U) p₀ hdet, inner_smul_right]
  refine mul_ne_zero (one_div_ne_zero (mul_ne_zero two_ne_zero hdet)) ?_
  let φ₂ := payoffVec 2 U - matVec (playerSwapMatrix 2) (payoffVec 2 U)
  let v := p₀ - tftStrategy 2
  have hp0_eq : ∀ i : Fin 16, p₀.ofLp i = (a2 i : ℝ) / 6 := fun i ↦ by
    simp only [p₀, toStrategy_apply, a2]; split_ifs <;> norm_num
  have hv_eq : ∀ i : Fin 16, v.ofLp i = (v6 i : ℝ) / 6 := fun i ↦ by
    simp only [v, v6, PiLp.sub_apply, hp0_eq, tftStrategy_apply]
    split_ifs <;> push_cast <;> ring
  have hphi_eq : ∀ i : Fin 16, φ₂.ofLp i = (phi2 i : ℝ) / 2 := fun i ↦ by
    simp only [φ₂, PiLp.sub_apply, matVec_apply, playerSwapMatrix_mulVec_apply, payoffVec_apply,
      dualState_two_eq_dual2, Fin.sum_univ_two, roundPair_two_eq]
    fin_cases i <;>
      simp [U, dual2, phi2, stageRoundPayoff_zero, stageRoundPayoff_one, stageRoundPayoff_two,
        stageRoundPayoff_three, donationStageMatrix_00, donationStageMatrix_01,
        donationStageMatrix_10, donationStageMatrix_11] <;> norm_num
  have hqp : ∀ (i : Fin 16) (d : Fin 4) (t : ℝ),
      36 * quadrupleProb ((p₀ + t • v).ofLp i) (p₀.ofLp (dualState 2 i)) d =
        (qp36 (a2 i) (a2 (dual2 i)) d : ℝ) +
          t * ((v6 i * dqp6 (a2 (dual2 i)) d : ℤ) : ℝ) := fun i d t ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0_eq, hv_eq, dualState_two_eq_dual2]
    rcases d with ⟨k, hk⟩; interval_cases k <;> simp [qp36, dqp6] <;> ring
  let M0R : Matrix (Fin 16) (Fin 16) ℝ := M0_int.map Int.cast
  let dMR : Matrix (Fin 16) (Fin 16) ℝ := dM_int.map Int.cast
  let uR : Fin 16 → ℝ := fun i ↦ (u_int i : ℝ)
  let wR : Fin 16 → ℝ := fun i ↦ (w_int i : ℝ)
  have hmat : ∀ t : ℝ,
      (36 : ℝ) • pressDysonMatrix 2 (p₀ + t • v) p₀ φ₂ = M0R + t • dMR := fun t ↦ by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, M0R, dMR, Matrix.map_apply,
      M0_int, dM_int, Matrix.of_apply, pressDysonMatrix_apply, lastState_def]
    by_cases hj : j.val = 15
    · have hjL : j = ⟨2 ^ (2 * 2) - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ :=
        Fin.ext (by simpa using hj)
      simp only [hjL, ↓reduceIte, hphi_eq]; push_cast; ring
    · have hjL : j ≠ ⟨2 ^ (2 * 2) - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ :=
        fun h ↦ hj (by simpa using congrArg Fin.val h)
      simp only [hjL, ↓reduceIte, hj, Matrix.sub_apply, Matrix.one_apply, transitionMatrix_apply,
        show 2 ^ (2 * (2 - 1)) = 4 by norm_num]
      by_cases hij : i = j <;> by_cases hdiv : j.val / 4 = i.val % 4
      · subst hij; simp only [hdiv, ↓reduceIte, mul_sub, mul_one, hqp]; push_cast; ring
      · subst hij; simp [hdiv]
      · simp only [hij, hdiv, ↓reduceIte, sub_zero, hqp]
      · simp [hij, hdiv]
  have huM0 : uR ᵥ* M0R = 0 := by
    ext j; simpa [uR, M0R, Matrix.vecMul, dotProduct] using
      congrArg (Int.cast (R := ℝ)) (congr_fun u_int_vecMul j)
  have hM0w : M0R *ᵥ wR = 0 := by
    ext i; simpa [wR, M0R, Matrix.mulVec, dotProduct] using
      congrArg (Int.cast (R := ℝ)) (congr_fun M0_int_mulVec_w i)
  have hM15_ne : (M0R.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    have hdetZ : (M0_int.submatrix Fin.castSucc Fin.castSucc).det * B15_int.det =
        (22464 : ℤ) ^ 15 := by
      rw [← Matrix.det_mul, M15_mul_B15, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one]
    have hz_ne : (M0_int.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at hdetZ; norm_num at hdetZ
    have hmap : M0R.submatrix Fin.castSucc Fin.castSucc =
        (Int.castRingHom ℝ).mapMatrix (M0_int.submatrix Fin.castSucc Fin.castSucc) := rfl
    rw [hmap, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hz_ne
  have hdot_ne : uR ⬝ᵥ (dMR *ᵥ wR) ≠ 0 := by
    have hcast : uR ⬝ᵥ (dMR *ᵥ wR) = (-1728 : ℝ) := by
      simpa [uR, dMR, wR, Matrix.mulVec, dotProduct] using
        congrArg (Int.cast (R := ℝ)) u_dot_dM_w
    rw [hcast]; norm_num
  have hderivM := hasDerivAt_det_add_smul_of_left_right_null M0R dMR uR wR huM0 hM0w
    (by simp [uR, u_int]) (by simp [wR, w_int])
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ pressDysonDet 2 φ₂ (p₀ + t • v) p₀)
      ((36 : ℝ)⁻¹ ^ 16 * (((uR ⬝ᵥ (dMR *ᵥ wR)) / (uR (Fin.last 15) * wR (Fin.last 15))) *
        (M0R.submatrix Fin.castSucc Fin.castSucc).det)) 0 := by
    rw [show (fun t : ℝ ↦ pressDysonDet 2 φ₂ (p₀ + t • v) p₀) =
        fun t ↦ (36 : ℝ)⁻¹ ^ 16 * (M0R + t • dMR).det from funext fun t ↦ by
      have hd := congrArg Matrix.det (hmat t)
      rw [Matrix.det_smul, Fintype.card_fin, ← pressDysonDet_def] at hd; rw [← hd]; ring]
    exact hderivM.const_mul _
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ pressDysonDet 2 φ₂ (p₀ + t • v) p₀)
      (inner ℝ (desingAntisymmField 2 (payoffVec 2 U) p₀) v) 0 := by
    have hfg := hasGradientAt_iff_hasFDerivAt.mp
      (differentiableAt_pressDysonDet_left 2 φ₂ p₀ p₀).hasGradientAt
    have hline := (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add p₀; rw [one_smul] at hline
    simpa [desingAntisymmField_def, φ₂, Function.comp_def,
      InnerProductSpace.toDual_apply_apply] using hfg.comp_hasDerivAt_of_eq 0 hline (by simp)
  change inner ℝ v (desingAntisymmField 2 (payoffVec 2 U) p₀) ≠ 0
  rw [real_inner_comm, hderiv2.unique hderiv1]
  refine mul_ne_zero (pow_ne_zero 16 (inv_ne_zero (by norm_num))) (mul_ne_zero
    (div_ne_zero hdot_ne (mul_ne_zero (by simp [uR, u_int]) (by simp [wR, w_int]))) hM15_ne)

/-- **Remark 5.2 (non-equidistance from TFT at $N = 2$, `main.tex:1678-1680`)**: unlike the
memory-1 dynamics ($N = 1$), for $N = 2$ there exists a genuine interior donation-game strategy
`p₀ ∈ C₂` and a local trajectory `γ` starting at `p₀` that does not preserve Euclidean distance to
`tftStrategy 2`. -/
theorem remark5_2_not_equidistant_from_tft :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (p₀ : StrategySpace 2) (δ : ℝ)
      (γ : ℝ → StrategySpace 2),
      IsPrisonersDilemma U ∧ HasEqualGains U ∧ p₀ ∈ openStrategyCube 2 ∧ 0 < δ ∧ γ 0 = p₀ ∧
        (∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ openStrategyCube 2) ∧
        IsTrajectoryOn (antisymmAdaptiveField 2 (payoffVec 2 U)) (Set.Ioo (-δ) δ) γ ∧
        ∃ t ∈ Set.Ioo (-δ) δ, ‖γ t - tftStrategy 2‖ ≠ ‖γ 0 - tftStrategy 2‖ := by
  let U := donationStageMatrix 2 1
  let p₀ : StrategySpace 2 :=
    toStrategy (fun i : Fin 16 ↦ if i.val = 1 then (1 / 3 : ℝ) else 1 / 2)
  obtain ⟨hp₀, hinner⟩ := remark5_2_inner_ne_zero
  have hdet := pressDysonDet_onesVec_ne_zero (by decide) hp₀ hp₀
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (contDiffAt_antisymmAdaptiveField 2 (payoffVec 2 U) hdet)
  obtain ⟨γ, hγ0, hγd⟩ := (hpl 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hγd; have hγ0' : γ 0 = p₀ := hγ0
  have hcont0 : ContinuousAt γ 0 :=
    ((hγd 0 ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) hε)).continuousAt
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.mp
    (hcont0.preimage_mem_nhds ((isOpen_openStrategyCube 2).mem_nhds (hγ0' ▸ hp₀)))
  let δ := min (ε / 2) δ₁; have hδ : 0 < δ := lt_min (half_pos hε) hδ₁
  have hmem : ∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ openStrategyCube 2 := fun t ht ↦ hsub <| by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have htraj : IsTrajectoryOn (antisymmAdaptiveField 2 (payoffVec 2 U)) (Set.Ioo (-δ) δ) γ :=
    (isTrajectoryOn_iff).mpr fun t ht ↦ (hγd t ⟨by linarith [ht.1, min_le_left (ε / 2) δ₁],
      by linarith [ht.2, min_le_left (ε / 2) δ₁]⟩).hasDerivAt (Icc_mem_nhds
        (by linarith [ht.1, min_le_left (ε / 2) δ₁]) (by linarith [ht.2, min_le_left (ε / 2) δ₁]))
  refine ⟨U, p₀, δ, γ, isPrisonersDilemma_donationStageMatrix (by norm_num) (by norm_num),
    hasEqualGains_donationStageMatrix 2 1, hp₀, hδ, hγ0', hmem, htraj, ?_⟩
  by_contra hconst; push Not at hconst
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hderiv0 := hγ0' ▸ isTrajectoryOn_iff.mp htraj 0 h0
  have hsq := (hderiv0.sub_const (tftStrategy 2)).inner ℝ (hderiv0.sub_const (tftStrategy 2))
  have hsq0 : HasDerivAt (fun t : ℝ ↦ inner ℝ (γ t - tftStrategy 2) (γ t - tftStrategy 2)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (‖γ 0 - tftStrategy 2‖ ^ 2)).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
      rw [real_inner_self_eq_norm_sq, hconst t ht]
  have heq := hsq.unique hsq0
  have hcomm : inner ℝ (antisymmAdaptiveField 2 (payoffVec 2 U) p₀) (p₀ - tftStrategy 2) =
      inner ℝ (p₀ - tftStrategy 2) (antisymmAdaptiveField 2 (payoffVec 2 U) p₀) :=
    real_inner_comm _ _
  rw [hγ0', hcomm] at heq; dsimp only [p₀, U] at heq; exact hinner (by linarith)

/-! ### Joint Non-Vacuity of the Standing Model Hypotheses -/

/-- For every memory length $N \ge 1$, the standing model hypotheses (`IsPrisonersDilemma`,
`HasEqualGains`, interior strategy cube `openStrategyCube N`, strict negativity and non-vanishing
of the Press–Dyson denominator) hold jointly on an explicit game and interior strategy. -/
theorem standing_hypotheses_jointly_nonvacuous (N : ℕ) (hN : 1 ≤ N) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (p : StrategySpace N),
      IsPrisonersDilemma U ∧ HasEqualGains U ∧ p ∈ openStrategyCube N ∧
        pressDysonDet N (onesVec N) p p < 0 ∧ pressDysonDet N (onesVec N) p p ≠ 0 := by
  let U := donationStageMatrix 2 1
  let p : StrategySpace N := (1 / 2 : ℝ) • onesVec N
  have hp : p ∈ openStrategyCube N := by
    rw [mem_openStrategyCube_iff]; intro i; simp [p]; norm_num
  have hlt := pressDysonDet_onesVec_lt_zero hN hp hp
  exact ⟨U, p, isPrisonersDilemma_donationStageMatrix (by norm_num) (by norm_num),
    hasEqualGains_donationStageMatrix 2 1, hp, hlt, hlt.ne⟩

end Papers.arxiv_2411_09535

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20203.Defs
import all Papers.arxiv_2412_20203.Defs
public import Papers.arxiv_2412_20203.MirrorMaps
public import Papers.arxiv_2412_20203.HarmonicGames
public import Papers.arxiv_2412_20203.DiscreteFTRL
public import PaperLib.Optimization.GameTheory.CoarseCorrelatedEquilibrium

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete `FTRL+` Regret and Coarse Correlated Equilibrium Bounds (`arXiv:2412.20203v1`)

Formalizes `thm:regret` (`Body/Algorithms.tex:199-221`, `Appendix/App-Discrete.tex:308-371`)
and the associated `O(1 / T)` leading-iterate and `O(1 / √T)` base-iterate coarse correlated
equilibrium convergence guarantees.

## Main declarations

- `regRange`, `playerRegretAgainst`, `playerRegret`: discrete external regret and regularizer range.
- `playerRegretAgainst_ftrlPlusXLead_le_general`, `regretLeading_le_template`: per-player template
  regret bound (`eq:reg-bound1`, `Appendix/App-Discrete.tex:364`).
- `regretLeading_le_uniform`, `regretLeading_le_energy`, `regretLeading_le`: constant `O(1)`
  leading-iterate regret (`thm:regret`, `eq:reg-bound`).
- `isEpsCoarseCorrelatedEquilibrium_average_leading`: `O(1 / T)` CCE convergence for leading
  iterates (`Body/Algorithms.tex:256`).
- `regretBase_le_sublinear`, `hasNoRegret_ftrlPlusXBase`,
  `isEpsCoarseCorrelatedEquilibrium_average_base`: `O(√T)` regret and `O(1 / √T)` CCE convergence
  for base iterates.
-/

public section

noncomputable section

open Finset Function Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2412_20203

section RegretAndCCE

section RegretDefs

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma inner_lip_le_regret {np : DualNormProfile A} {i : ι} {G d : ℝ}
    (hG : 0 ≤ G) (_hd : 0 ≤ d) {w u : EuclideanSpace ℝ (A i)} (hLip : np.dualNorm i w ≤ G * d) :
    ⟪w, u⟫_ℝ ≤ (G / 2) * d ^ 2 + (G / 2) * np.primalNorm i u ^ 2 := by
  have hinner : ⟪w, u⟫_ℝ ≤ np.primalNorm i u * np.dualNorm i w := by
    rw [real_inner_comm]; exact (np.isDualPair i).inner_le u w
  rcases eq_or_lt_of_le hG with rfl | hGpos
  · have h0 := le_antisymm (by simpa using hLip) ((np.isDualPair i).nonneg_right w)
    rw [h0, mul_zero] at hinner; simpa using hinner
  · have hprod := mul_le_mul_of_nonneg_left hLip ((np.isDualPair i).nonneg_left u)
    nlinarith [hinner, hprod, mul_nonneg (half_pos hGpos).le (sq_nonneg (d - np.primalNorm i u))]

/-- Regularizer range `H_i = max h_i - min h_i` over `X` (`Body/Algorithms.tex:217`). -/
@[expose] def regRange {α : Type*} (h : EuclideanSpace ℝ α → ℝ)
    (X : Set (EuclideanSpace ℝ α)) : ℝ := sSup (h '' X) - sInf (h '' X)
theorem regRange_def {α : Type*} (h : EuclideanSpace ℝ α → ℝ)
    (X : Set (EuclideanSpace ℝ α)) : regRange h X = sSup (h '' X) - sInf (h '' X) := rfl
theorem regRange_nonneg {np : DualNormProfile A} {K : ι → ℝ} {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    [∀ i, Nonempty (A i)] (i : ι) : 0 ≤ regRange (h i) (simplexSet (A i)) := by
  have him := (simplexSet_isCompact (A i)).image_of_continuousOn (isReg i).continuousOn
  obtain ⟨p, hp⟩ := simplexSet_nonempty (A i); rw [regRange_def]
  linarith [csInf_le him.bddBelow ⟨p, hp, rfl⟩, le_csSup him.bddAbove ⟨p, hp, rfl⟩]
theorem fenchCoupling_zero_le_regRange {np : DualNormProfile A} {K : ι → ℝ}
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (i : ι) {p : EuclideanSpace ℝ (A i)} (hp : p ∈ simplexSet (A i)) :
    fenchCoupling (h i) (simplexSet (A i)) p 0 ≤ regRange (h i) (simplexSet (A i)) := by
  have him := (simplexSet_isCompact (A i)).image_of_continuousOn (isReg i).continuousOn
  have hq0 := mirrorMap_mem (np.isDualPair i) (isReg i) (0 : EuclideanSpace ℝ (A i))
  rw [fenchCoupling_def, conjReg_eq_sub_mirrorMap (np.isDualPair i) (isReg i) 0,
    inner_zero_left, inner_zero_left, zero_sub, sub_zero, regRange_def]
  linarith [le_csSup him.bddAbove ⟨p, hp, rfl⟩, csInf_le him.bddBelow ⟨_, hq0, rfl⟩]
theorem ftrlEnergy_zero_le_sum_regRange {np : DualNormProfile A} {K : ι → ℝ}
    (μ : GameMeasure A) {η : ι → ℝ} (η_pos : ∀ i, 0 < η i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    [∀ i, Nonempty (A i)] :
    ftrlEnergy μ η h (normalizedMeasureVec μ) 0 ≤
      ∑ j : ι, (measureMass μ j / η j) * regRange (h j) (simplexSet (A j)) :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (fenchCoupling_zero_le_regRange isReg j
    (strategySpaceInt_subset_strategySpace A (normalizedMeasureVec_mem_strategySpaceInt μ) j))
    (div_nonneg (measureMass_nonneg μ j) (η_pos j).le)
private lemma lip_le_of_stepSize [Nonempty ι] [∀ i, Nonempty (A i)] {μ : GameMeasure A}
    {G K η : ι → ℝ} (hG : ∀ j, 0 ≤ G j)
    (hstep : ∀ j, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ j * K j / (2 * η j)) (i : ι) : G i ≤ K i / (2 * η i) := by
  have hi := (mul_le_maxMassLips μ G i).trans ((le_mul_of_one_le_left (maxMassLips_nonneg μ hG)
    (by linarith [show (0 : ℝ) ≤ Fintype.card ι from Nat.cast_nonneg _])).trans (hstep i))
  rw [mul_div_assoc] at hi; exact le_of_mul_le_mul_left hi (measureMass_pos μ i)
private lemma uniform_regret_const_nonneg [Nonempty ι] [∀ i, Nonempty (A i)] {μ : GameMeasure A}
    {np : DualNormProfile A} {G K : ι → ℝ} {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    {η : ι → ℝ} (hG : ∀ i, 0 ≤ G i)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (i : ι) :
    0 ≤ regRange (h i) (simplexSet (A i)) / η i +
      2 * G i * ftrlEnergy μ η h (normalizedMeasureVec μ) 0 / minEnergyModulus μ K η :=
  add_nonneg (div_nonneg (regRange_nonneg isReg i) (η_pos i).le)
    (div_nonneg (mul_nonneg (mul_nonneg two_pos.le (hG i)) (ftrlEnergy_nonneg μ η_pos isReg
      (strategySpaceInt_subset_strategySpace A (normalizedMeasureVec_mem_strategySpaceInt μ)) 0))
      (minEnergyModulus_pos μ (fun j ↦ (isReg j).pos) η_pos).le)

/-- Cumulative regret of player `i` against benchmark `p` over `T` rounds. -/
@[expose] def playerRegretAgainst [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : ℕ → StrategyAmbient A) (i : ι) (p : EuclideanSpace ℝ (A i)) (T : ℕ) : ℝ :=
  ∑ n ∈ Finset.range T,
    (mixedPayoffVec u i (WithLp.toLp 2 (Function.update (x n).ofLp i p)) - mixedPayoffVec u i (x n))
theorem playerRegretAgainst_def [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : ℕ → StrategyAmbient A) (i : ι) (p : EuclideanSpace ℝ (A i)) (T : ℕ) :
    playerRegretAgainst u x i p T = ∑ n ∈ Finset.range T,
      (mixedPayoffVec u i (WithLp.toLp 2 (Function.update (x n).ofLp i p)) -
        mixedPayoffVec u i (x n)) := rfl

/-- Individual external regret `Reg_i(T)` (`Body/Algorithms.tex:207-210`). -/
@[expose] def playerRegret [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : ℕ → StrategyAmbient A) (i : ι) (T : ℕ) : ℝ :=
  sSup (Set.range fun p : simplexSet (A i) ↦ playerRegretAgainst u x i p.1 T)
theorem playerRegret_def [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) (x : ℕ → StrategyAmbient A)
    (i : ι) (T : ℕ) :
    playerRegret u x i T =
      sSup (Set.range fun p : simplexSet (A i) ↦ playerRegretAgainst u x i p.1 T) := rfl
theorem playerRegret_le_of_forall [DecidableEq ι] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : ℕ → StrategyAmbient A) (i : ι) (T : ℕ) {B : ℝ}
    (hB : ∀ p ∈ simplexSet (A i), playerRegretAgainst u x i p T ≤ B) :
    playerRegret u x i T ≤ B := by
  obtain ⟨p₀, hp₀⟩ := simplexSet_nonempty (A i)
  exact csSup_le ⟨_, ⟨⟨p₀, hp₀⟩, rfl⟩⟩ fun _ ⟨p, hp⟩ ↦ hp ▸ hB p.1 p.2
theorem playerRegretAgainst_eq_sum_inner [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : ℕ → StrategyAmbient A) (i : ι)
    (p : EuclideanSpace ℝ (A i)) (T : ℕ) :
    playerRegretAgainst u x i p T =
      ∑ n ∈ Finset.range T, ⟪playerPayoffField u i (x n), p - x n i⟫_ℝ :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [mixedPayoffVec_update_eq_inner, mixedPayoffVec_eq_inner_payoffField, inner_sub_right]
theorem playerRegretAgainst_le_playerRegret [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : ℕ → StrategyAmbient A) (i : ι) {p : EuclideanSpace ℝ (A i)} (hp : p ∈ simplexSet (A i))
    (T : ℕ) : playerRegretAgainst u x i p T ≤ playerRegret u x i T := by
  classical
  have hcont : Continuous (fun q : EuclideanSpace ℝ (A i) ↦ playerRegretAgainst u x i q T) := by
    rw [show (fun q ↦ playerRegretAgainst u x i q T) =
        fun q ↦ ∑ n ∈ Finset.range T, ⟪playerPayoffField u i (x n), q - x n i⟫_ℝ from
      funext fun q ↦ playerRegretAgainst_eq_sum_inner u x i q T]
    exact continuous_finsetSum _ fun _ _ ↦
      continuous_const.inner (continuous_id.sub continuous_const)
  have hbdd : BddAbove (Set.range fun q : simplexSet (A i) ↦ playerRegretAgainst u x i q.1 T) := by
    convert ((simplexSet_isCompact (A i)).image hcont).bddAbove using 1
    ext r; simp [Set.mem_image, Set.mem_range]
  exact le_csSup hbdd ⟨⟨p, hp⟩, rfl⟩
private lemma mixedPayoff_update_single_eq [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {x : StrategyAmbient A} (hx : x ∈ strategySpace A) (u : ι → (∀ j, A j) → ℝ)
    (i : ι) (b : A i) :
    GameTheory.mixedPayoff u i (Function.update (stdSimplexProfile hx) i (.single b)) -
        GameTheory.mixedPayoff u i (stdSimplexProfile hx) =
      mixedPayoffVec u i (WithLp.toLp 2 (Function.update x.ofLp i (pureVec b))) -
        mixedPayoffVec u i x := by
  rw [mixedPayoff_stdSimplexProfile, GameTheory.mixedPayoff_eq_multilinearPayoff,
    mixedPayoffVec_def]
  congr 2; ext j c; by_cases hji : j = i
  · subst hji; simp only [Function.update_self, Convexity.StdSimplex.weights_single,
      Finsupp.single_apply, pureVec_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | exact (h1 h2.symm).elim | exact (h2 h1.symm).elim
  · simp [hji]
private lemma exists_simplex_dual_bounds [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (np : DualNormProfile A) (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    (∃ Dp : ℝ, 0 ≤ Dp ∧ ∀ x p : EuclideanSpace ℝ (A i),
      x ∈ simplexSet (A i) → p ∈ simplexSet (A i) → np.primalNorm i (p - x) ≤ Dp) ∧
    (∃ V : ℝ, 0 ≤ V ∧ ∀ y ∈ strategySpace A, np.dualNorm i (playerPayoffField u i y) ≤ V) := by
  have hd := np.isDualPair i
  have hsym : TauCeti.IsDualNormPair (np.dualNorm i) (np.primalNorm i) :=
    TauCeti.isDualNormPair_iff.mpr ⟨hd.nonneg_right, hd.nonneg_left, hd.smul_right, hd.smul_left,
      fun v x ↦ by rw [real_inner_comm, mul_comm]; exact hd.inner_le x v,
      fun x ε hε ↦ (hd.exists_dual_right x hε).imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, by rwa [real_inner_comm]⟩,
      fun v ε hε ↦ (hd.exists_dual_left v hε).imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, by rwa [real_inner_comm]⟩⟩
  obtain ⟨Dp0, hDp0, hDp⟩ := exists_dualNorm_bound_finiteDim hsym
  obtain ⟨Dd0, hDd0, hDd⟩ := exists_dualNorm_bound_finiteDim hd
  refine ⟨⟨Dp0 * (2 * √(Fintype.card (A i) : ℝ)), by positivity, fun x p hx hp ↦ ?_⟩,
    ⟨Dd0 * ((Fintype.card (A i) : ℝ) * ∑ a : (∀ j, A j), |u i a|), by positivity, fun y hy ↦ ?_⟩⟩
  · have hnorm : ∀ z ∈ simplexSet (A i), ‖z‖ ≤ √(Fintype.card (A i) : ℝ) := fun z hz ↦
      (EuclideanSpace.norm_eq z).symm ▸ Real.sqrt_le_sqrt ((Finset.sum_le_sum
        (f := fun a ↦ ‖z a‖ ^ 2) (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 a)]
          nlinarith [hz.1 a, coord_le_one_of_mem_simplexSet hz a]).trans_eq (by simp))
    exact (hDp _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le p x).trans (by linarith [hnorm p hp, hnorm x hx])) hDp0.le)
  · have hcoord : ∀ b : A i, ‖playerPayoffField u i y b‖ ≤ ∑ a : (∀ j, A j), |u i a| := fun b ↦ by
      rw [Real.norm_eq_abs, playerPayoffField_apply_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _))
      have hprod : |∏ j ∈ Finset.univ.erase i, y j (a j)| ≤ 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
          rw [abs_of_nonneg ((hy j).1 (a j))]; exact coord_le_one_of_mem_simplexSet (hy j) (a j)
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)).trans_eq (one_mul _)
    have h1 : ‖playerPayoffField u i y‖ ≤ ∑ b : A i, ‖playerPayoffField u i y b‖ :=
      (EuclideanSpace.norm_eq (playerPayoffField u i y)).symm ▸ Real.sqrt_le_iff.mpr
        ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
    exact (hDd _).trans (mul_le_mul_of_nonneg_left
      (h1.trans ((Finset.sum_le_sum fun b _ ↦ hcoord b).trans_eq (by simp))) hDd0.le)

/-- General-initialization leading-iterate regret bound (`App-Discrete.tex:315-368`). -/
theorem playerRegretAgainst_ftrlPlusXLead_le_general [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {np : DualNormProfile A} {G K : ι → ℝ}
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}
    (hLip : HasPayoffLipschitz u np G) (hj0 : np.jointNorm 0 = 0)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    {i : ι} (hstep_i : G i ≤ K i / (2 * η i)) (yInit : StrategyAmbient A)
    {p : EuclideanSpace ℝ (A i)} (hp : p ∈ simplexSet (A i)) (T : ℕ) :
    let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
    playerRegretAgainst u xL i p T ≤
      fenchCoupling (h i) (simplexSet (A i)) p (yInit i) / η i +
        (G i / 2) * (∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ^ 2 +
          ∑ n ∈ Finset.range (T - 1), np.jointNorm (xB (n + 1) - xL n) ^ 2) := by
  dsimp only; rw [playerRegretAgainst_eq_sum_inner]
  let yB := ftrlPlusYBase u h η γ yInit; let xB := ftrlPlusXBase u h η γ yInit
  let xL := ftrlPlusXLead u h η γ yInit; let xLP := ftrlPlusXLeadPrev u h η γ yInit
  have hstep' : η i * G i ≤ K i / 2 := by
    have hs := hstep_i; rw [le_div_iff₀ (mul_pos two_pos (η_pos i))] at hs; linarith
  have hsingle : ∀ n : ℕ, ⟪playerPayoffField u i (xL n), p - xL n i⟫_ℝ ≤
      (fenchCoupling (h i) (simplexSet (A i)) p (yB n i) -
          fenchCoupling (h i) (simplexSet (A i)) p (yB (n + 1) i)) / η i +
        (G i / 2) * np.jointNorm (xL n - xB n) ^ 2 + (G i / 2) * np.jointNorm (xB n - xLP n) ^ 2 :=
    fun n ↦ by
      have h2 := ftrlPlus_player_twostep_eq u isReg η γ yInit i p n; dsimp only at h2
      rw [show ⟪playerPayoffField u i (xL n), xL n i - p⟫_ℝ =
          -⟪playerPayoffField u i (xL n), p - xL n i⟫_ℝ by rw [← neg_sub p, inner_neg_right]] at h2
      have hfb1 := fenchCoupling_ge_sq (np.isDualPair i) (isReg i)
        (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit (n + 1) i)
        (ftrlPlusYLead u h η γ yInit n i)
      change (K i / 2) * np.primalNorm i (xL n i - xB (n + 1) i) ^ 2 ≤ _ at hfb1
      rw [← neg_sub (xB (n + 1) i), (np.isDualPair i).neg_left] at hfb1
      have hfb0 := fenchCoupling_nonneg (np.isDualPair i) (isReg i)
        (ftrlPlusXLead_mem_strategySpace u isReg η γ yInit n i) (yB n i)
      have hlip1 := mul_le_mul_of_nonneg_left (inner_lip_le_regret (hLip.1 i)
        (np.jointNorm_nonneg _)
        (hLip.2 i _ (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit n) _
          (ftrlPlusXLead_mem_strategySpace u isReg η γ yInit n)) (u := xB (n + 1) i - xL n i))
        (η_pos i).le
      have hlip2 := mul_le_mul_of_nonneg_left (inner_lip_le_regret (hLip.1 i)
        (np.jointNorm_nonneg _)
        (hLip.2 i _ (ftrlPlusXLeadPrev_mem_strategySpace u isReg η γ yInit n) _
          (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit n)) (u := xB (n + 1) i - xL n i))
        (mul_nonneg (η_pos i).le (sub_nonneg.mpr (γ_mem i).2))
      rw [mul_add] at hlip1 hlip2
      have hB_le : η i * (1 - γ i) * (G i / 2 * np.jointNorm (xB n - xLP n) ^ 2) ≤
          η i * (G i / 2 * np.jointNorm (xB n - xLP n) ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [(γ_mem i).1, (η_pos i).le])
          (mul_nonneg (div_nonneg (hLip.1 i) zero_le_two) (sq_nonneg _))
      have hG_cancel := mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [(γ_mem i).1, mul_nonneg (η_pos i).le (hLip.1 i), hstep'] :
          η i * (G i / 2) + η i * (1 - γ i) * (G i / 2) - K i / 2 ≤ 0)
        (sq_nonneg (np.primalNorm i (xB (n + 1) i - xL n i)))
      rw [sub_mul, add_mul, mul_assoc, mul_assoc] at hG_cancel
      refine (mul_le_mul_iff_right₀ (η_pos i)).mp ?_
      rw [mul_add, mul_add, mul_div_cancel₀ _ (η_pos i).ne']
      linarith [h2, hfb1, hfb0, hlip1, hlip2, hB_le, hG_cancel]
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range T) ↦ hsingle n
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  have htel : (∑ n ∈ Finset.range T, (fenchCoupling (h i) (simplexSet (A i)) p (yB n i) -
      fenchCoupling (h i) (simplexSet (A i)) p (yB (n + 1) i))) / η i ≤
      fenchCoupling (h i) (simplexSet (A i)) p (yInit i) / η i := by
    rw [Finset.sum_range_sub' (fun k ↦ fenchCoupling (h i) (simplexSet (A i)) p (yB k i)) T]
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (fenchCoupling_nonneg (np.isDualPair i) (isReg i) hp (yB T i))) (η_pos i).le
  have hprev : ∑ n ∈ Finset.range T, np.jointNorm (xB n - xLP n) ^ 2 =
      ∑ n ∈ Finset.range (T - 1), np.jointNorm (xB (n + 1) - xL n) ^ 2 := by
    rcases T with _ | m
    · simp
    · rw [Nat.succ_sub_one, Finset.sum_range_succ', show xLP 0 = xB 0 from rfl, sub_self, hj0,
        zero_pow two_ne_zero, add_zero]; rfl
  rw [hprev, add_assoc, ← mul_add] at hsum; dsimp only [xB, xL] at hsum; linarith [hsum, htel]

/-- **Leading-iterate template regret bound (`eq:reg-bound1`, `Appendix/App-Discrete.tex:364`)**. -/
theorem regretLeading_le_template [DecidableEq ι] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {np : DualNormProfile A} {G K : ι → ℝ}
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}
    (hLip : HasPayoffLipschitz u np G) (hj0 : np.jointNorm 0 = 0)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    {i : ι} (hstep_i : G i ≤ K i / (2 * η i)) (T : ℕ) :
    let xB := ftrlPlusXBase u h η γ 0; let xL := ftrlPlusXLead u h η γ 0
    playerRegret u xL i T ≤ regRange (h i) (simplexSet (A i)) / η i +
      (G i / 2) * (∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ^ 2 +
        ∑ n ∈ Finset.range (T - 1), np.jointNorm (xB (n + 1) - xL n) ^ 2) :=
  playerRegret_le_of_forall u _ i T fun _ hp ↦
    (playerRegretAgainst_ftrlPlusXLead_le_general hLip hj0 isReg η_pos γ_mem hstep_i 0 hp T).trans
      (add_le_add
        (div_le_div_of_nonneg_right (fenchCoupling_zero_le_regRange isReg i hp) (η_pos i).le)
        le_rfl)

/-- **O(1 / T) coarse correlated equilibrium convergence for leading iterates**
(`Body/Algorithms.tex:256`). -/
theorem isEpsCoarseCorrelatedEquilibrium_average_leading [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {np : DualNormProfile A} {K : ι → ℝ}
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η γ : ι → ℝ) {T : ℕ} (hT : 0 < T) {R : ℝ}
    (hreg : ∀ i, playerRegret u (ftrlPlusXLead u h η γ 0) i T ≤ R) :
    GameTheory.IsEpsCoarseCorrelatedEquilibrium u (R / (T : ℝ))
      (GameTheory.averageStdSimplex (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
        (fun n ↦ GameTheory.productStdSimplex
          (stdSimplexProfile (ftrlPlusXLead_mem_strategySpace u isReg η γ 0 n)))) := by
  have hcce := GameTheory.isEpsCoarseCorrelatedEquilibrium_averageStdSimplex_productStdSimplex u
    (Finset.nonempty_range_iff.mpr hT.ne')
    (fun n ↦ stdSimplexProfile (ftrlPlusXLead_mem_strategySpace u isReg η γ 0 n)) (R := R)
    fun i b ↦ by
      simp_rw [mixedPayoff_update_single_eq (ftrlPlusXLead_mem_strategySpace u isReg η γ 0 _) u i b]
      exact (playerRegretAgainst_le_playerRegret u _ i (pureVec_mem_simplexSet b) T).trans (hreg i)
  simpa [Finset.card_range] using hcce

end RegretDefs

section RegretBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {np : DualNormProfile A} {G K : ι → ℝ}
  {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}

/-- **Uniform $O(1)$ leading-iterate regret bound** (valid for all `G ≥ 0`, including `M = 0`):
`Reg_i(T) ≤ H_i / η_i + (2 G_i E₀) / min_j (m_j K_j / η_j)`. -/
theorem regretLeading_le_uniform (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ j * K j / (2 * η j)) (i : ι) (T : ℕ) :
    playerRegret u (ftrlPlusXLead u h η γ 0) i T ≤
      regRange (h i) (simplexSet (A i)) / η i +
        2 * G i * ftrlEnergy μ η h (normalizedMeasureVec μ) 0 / minEnergyModulus μ K η := by
  have hreg := regretLeading_le_template hLip (DualNormProfile.jointNorm_zero_of_sq hl2)
    isReg η_pos γ_mem (lip_le_of_stepSize hLip.1 hstep i) T
  have hmul := mul_le_mul_of_nonneg_left
    (sum_sq_step_diffs_le_min hμ hLip hl2 isReg η_pos γ_mem hstep 0 T)
    (div_nonneg (hLip.1 i) zero_le_two)
  dsimp only at hreg hmul
  exact hreg.trans
    ((add_le_add_right hmul (regRange (h i) (simplexSet (A i)) / η i)).trans_eq (by ring))

/-- **Energy-form leading-iterate regret bound (`App-Discrete.tex:370`)**:
when `η_j ≤ m_j K_j / (2 (N + 2) maxMassLips μ G)`. -/
theorem regretLeading_le_energy (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j, η j ≤ measureMass μ j * K j /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G)) (i : ι) (T : ℕ) :
    playerRegret u (ftrlPlusXLead u h η γ 0) i T ≤
      regRange (h i) (simplexSet (A i)) / η i +
        G i * ftrlEnergy μ η h (normalizedMeasureVec μ) 0 /
          (((Fintype.card ι : ℝ) + 2) * maxMassLips μ G) := by
  have hreg := regretLeading_le_template hLip (DualNormProfile.jointNorm_zero_of_sq hl2)
    isReg η_pos γ_mem (lip_le_of_stepSize hLip.1 (stepSize_inv_of_le hLip.1 η_pos hstep) i) T
  have hmul := mul_le_mul_of_nonneg_left
    (sum_sq_step_diffs_le hμ hLip hl2 isReg η_pos γ_mem hstep 0 T)
    (div_nonneg (hLip.1 i) zero_le_two)
  dsimp only at hreg hmul
  exact hreg.trans
    ((add_le_add_right hmul (regRange (h i) (simplexSet (A i)) / η i)).trans_eq (by ring))

/-- **Theorem `thm:regret` (`eq:reg-bound`, `Body/Algorithms.tex:199-221`)**: under `FTRL+` with
`0 < G j` and `η_j ≤ m_j K_j / (2 (N + 2) max_k (m_k G_k))`, player `i`'s leading-iterate regret
is bounded by `H_i / η_i + (2 * G_i / (N + 2)) * ∑ j, H_j / (η_j * G_j)`. -/
theorem regretLeading_le (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hG_pos : ∀ j, 0 < G j) (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j, η j ≤ measureMass μ j * K j /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G)) (i : ι) (T : ℕ) :
    playerRegret u (ftrlPlusXLead u h η γ 0) i T ≤
      regRange (h i) (simplexSet (A i)) / η i +
        (2 * G i / ((Fintype.card ι : ℝ) + 2)) *
          ∑ j : ι, regRange (h j) (simplexSet (A j)) / (η j * G j) := by
  have hM_pos := maxMassLips_pos_of_stepSize hLip.1 η_pos hstep
  have hre := regretLeading_le_energy hμ hLip hl2 isReg η_pos γ_mem hstep i T
  have hdiv : ftrlEnergy μ η h (normalizedMeasureVec μ) 0 / maxMassLips μ G ≤
      ∑ j : ι, regRange (h j) (simplexSet (A j)) / (η j * G j) := by
    refine (div_le_div_of_nonneg_right (ftrlEnergy_zero_le_sum_regRange μ η_pos isReg)
      hM_pos.le).trans ?_
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (measureMass μ j / η j * regRange (h j) (simplexSet (A j))) / maxMassLips μ G =
          (measureMass μ j * regRange (h j) (simplexSet (A j))) / (η j * maxMassLips μ G) by ring,
      show regRange (h j) (simplexSet (A j)) / (η j * G j) = (measureMass μ j *
          regRange (h j) (simplexSet (A j))) / (η j * (measureMass μ j * G j)) by
        field_simp [(measureMass_pos μ j).ne']]
    exact div_le_div_of_nonneg_left (mul_nonneg (measureMass_nonneg μ j) (regRange_nonneg isReg j))
      (mul_pos (η_pos j) (mul_pos (measureMass_pos μ j) (hG_pos j)))
      (mul_le_mul_of_nonneg_left (mul_le_maxMassLips μ G j) (η_pos j).le)
  have hsum0 : 0 ≤ ∑ j : ι, regRange (h j) (simplexSet (A j)) / (η j * G j) :=
    Finset.sum_nonneg fun j _ ↦
      div_nonneg (regRange_nonneg isReg j) (mul_pos (η_pos j) (hG_pos j)).le
  have hN2 : (0 : ℝ) < (Fintype.card ι : ℝ) + 2 := by positivity
  rw [← div_mul_div_comm (G i) ((Fintype.card ι : ℝ) + 2)
    (ftrlEnergy μ η h (normalizedMeasureVec μ) 0) (maxMassLips μ G)] at hre
  exact hre.trans (add_le_add_right ((mul_le_mul_of_nonneg_left hdiv
    (div_nonneg (hG_pos i).le hN2.le)).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (show G i ≤ 2 * G i by linarith [hG_pos i]) hN2.le)
      hsum0)) _)

/-- **O(√T) regret bound for base iterates `ftrlPlusXBase`** (`Body/Algorithms.tex:209-214`). -/
theorem regretBase_le_sublinear (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ j * K j / (2 * η j)) (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ,
      playerRegret u (ftrlPlusXBase u h η γ 0) i T ≤
        playerRegret u (ftrlPlusXLead u h η γ 0) i T + C * Real.sqrt T := by
  obtain ⟨⟨Dp, hDp0, hDp⟩, ⟨V, hV0, hV⟩⟩ := exists_simplex_dual_bounds np u i
  let B : ℝ := 4 * ftrlEnergy μ η h (normalizedMeasureVec μ) 0 / minEnergyModulus μ K η
  let xB := ftrlPlusXBase u h η γ 0; let xL := ftrlPlusXLead u h η γ 0
  refine ⟨(G i * Dp + V) * Real.sqrt B,
    mul_nonneg (add_nonneg (mul_nonneg (hLip.1 i) hDp0) hV0) (Real.sqrt_nonneg B),
    fun T ↦ playerRegret_le_of_forall u _ i T fun p hp ↦ ?_⟩
  have hdiff : playerRegretAgainst u xB i p T - playerRegretAgainst u xL i p T ≤
      (G i * Dp + V) * ∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) := by
    rw [playerRegretAgainst_eq_sum_inner, playerRegretAgainst_eq_sum_inner,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hxB := ftrlPlusXBase_mem_strategySpace u isReg η γ 0 n
    have hxL := ftrlPlusXLead_mem_strategySpace u isReg η γ 0 n
    have hsplit : ⟪playerPayoffField u i (xB n), p - xB n i⟫_ℝ -
          ⟪playerPayoffField u i (xL n), p - xL n i⟫_ℝ =
        ⟪playerPayoffField u i (xB n) - playerPayoffField u i (xL n), p - xB n i⟫_ℝ +
          ⟪playerPayoffField u i (xL n), xL n i - xB n i⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have hdn : np.dualNorm i (playerPayoffField u i (xB n) - playerPayoffField u i (xL n)) ≤
        G i * np.jointNorm (xL n - xB n) := by
      rw [← neg_sub (playerPayoffField u i (xL n)), (np.isDualPair i).neg_right]
      exact hLip.2 i _ hxB _ hxL
    have h1 := ((np.isDualPair i).inner_le (p - xB n i)
      (playerPayoffField u i (xB n) - playerPayoffField u i (xL n))).trans (mul_le_mul
      (hDp _ p (hxB i) hp) hdn ((np.isDualPair i).nonneg_right _) hDp0 |>.trans_eq (mul_comm _ _))
    have h2 := ((np.isDualPair i).inner_le (xL n i - xB n i) (playerPayoffField u i (xL n))).trans
      (mul_le_mul (np.primalNorm_le_jointNorm (xL n - xB n) i) (hV _ hxL)
        ((np.isDualPair i).nonneg_right _) (np.jointNorm_nonneg _) |>.trans_eq (mul_comm _ _))
    rw [real_inner_comm] at h1 h2; linarith
  have hcs : (∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n)) ^ 2 ≤
      (T : ℝ) * ∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ)) _
  have hsum_B : ∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ^ 2 ≤ B := by
    have hb := sum_sq_step_diffs_le_min hμ hLip hl2 isReg η_pos γ_mem hstep 0 T; dsimp only at hb
    linarith [Finset.sum_nonneg (s := Finset.range (T - 1))
      fun n _ ↦ sq_nonneg (np.jointNorm (xB (n + 1) - xL n))]
  have hsqrt : ∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ≤ Real.sqrt B * Real.sqrt T := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ np.jointNorm_nonneg _)]
    exact (Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hsum_B
      (Nat.cast_nonneg T)))).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg T), mul_comm])
  have hmul := mul_le_mul_of_nonneg_left hsqrt (add_nonneg (mul_nonneg (hLip.1 i) hDp0) hV0)
  linarith [hdiff, hmul, playerRegretAgainst_le_playerRegret u xL i hp T]

/-- Base iterates of `FTRL+` enjoy sublinear (`O(√T)`) external regret:
`max (Reg_i(T)) 0 / T → 0`. -/
theorem hasNoRegret_ftrlPlusXBase (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ j * K j / (2 * η j)) (i : ι) :
    Tendsto (fun T : ℕ ↦ max (playerRegret u (ftrlPlusXBase u h η γ 0) i T) 0 / (T : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := regretBase_le_sublinear hμ hLip hl2 isReg η_pos γ_mem hstep i
  let R₀ : ℝ := regRange (h i) (simplexSet (A i)) / η i +
    2 * G i * ftrlEnergy μ η h (normalizedMeasureVec μ) 0 / minEnergyModulus μ K η
  have hR₀ := uniform_regret_const_nonneg (μ := μ) hLip.1 isReg η_pos i
  have hbound : ∀ T : ℕ, max (playerRegret u (ftrlPlusXBase u h η γ 0) i T) 0 / (T : ℝ) ≤
      (R₀ + C * Real.sqrt T) / (T : ℝ) := fun T ↦ div_le_div_of_nonneg_right (max_le
    (by linarith [regretLeading_le_uniform hμ hLip hl2 isReg η_pos γ_mem hstep i T, hC T])
    (by positivity)) (Nat.cast_nonneg T)
  have hlim_sqrt : Tendsto (fun T : ℕ ↦ C * Real.sqrt T / (T : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℕ ↦ (Real.sqrt T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ T : ℕ in atTop, C * Real.sqrt T / (T : ℝ) = C * (Real.sqrt T)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      calc C * Real.sqrt T / (T : ℝ) = C * Real.sqrt T / (Real.sqrt T * Real.sqrt T) := by
            rw [Real.mul_self_sqrt hTp.le]
        _ = C * (Real.sqrt T)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hTp).ne']
    simpa [mul_zero] using (hinv.const_mul C).congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_const : Tendsto (fun T : ℕ ↦ R₀ / (T : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul R₀
  exact squeeze_zero (fun T ↦ div_nonneg (le_max_right _ _) (Nat.cast_nonneg T)) hbound
    (by simpa only [add_div, add_zero] using hlim_const.add hlim_sqrt)

/-- **O(1 / √T) coarse correlated equilibrium convergence for base iterates**. -/
theorem isEpsCoarseCorrelatedEquilibrium_average_base (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ j * K j / (2 * η j)) :
    ∃ R₀ C : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ ∀ {T : ℕ} (hT : 0 < T),
      GameTheory.IsEpsCoarseCorrelatedEquilibrium u ((R₀ + C * Real.sqrt T) / (T : ℝ))
        (GameTheory.averageStdSimplex (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
          (fun n ↦ GameTheory.productStdSimplex
            (stdSimplexProfile (ftrlPlusXBase_mem_strategySpace u isReg η γ 0 n)))) := by
  choose C_i hC0_i hC_i using fun i ↦ regretBase_le_sublinear hμ hLip hl2 isReg η_pos γ_mem hstep i
  let R_i : ι → ℝ := fun i ↦ regRange (h i) (simplexSet (A i)) / η i +
    2 * G i * ftrlEnergy μ η h (normalizedMeasureVec μ) 0 / minEnergyModulus μ K η
  let R₀ := Finset.univ.sup' Finset.univ_nonempty R_i
  let C := Finset.univ.sup' Finset.univ_nonempty C_i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨R₀, C, (uniform_regret_const_nonneg (μ := μ) hLip.1 isReg η_pos i₀).trans
      (Finset.le_sup' R_i (Finset.mem_univ i₀)),
    (hC0_i i₀).trans (Finset.le_sup' C_i (Finset.mem_univ i₀)), fun {T} hT ↦ ?_⟩
  have hcce := GameTheory.isEpsCoarseCorrelatedEquilibrium_averageStdSimplex_productStdSimplex u
    (Finset.nonempty_range_iff.mpr hT.ne')
    (fun n ↦ stdSimplexProfile (ftrlPlusXBase_mem_strategySpace u isReg η γ 0 n))
    (R := R₀ + C * Real.sqrt T) fun i b ↦ by
      simp_rw [mixedPayoff_update_single_eq (ftrlPlusXBase_mem_strategySpace u isReg η γ 0 _) u i b]
      have hlead := regretLeading_le_uniform hμ hLip hl2 isReg η_pos γ_mem hstep i T
      have hbase := hC_i i T; have hRi := Finset.le_sup' R_i (Finset.mem_univ i)
      have hmulC := mul_le_mul_of_nonneg_right (Finset.le_sup' C_i (Finset.mem_univ i))
        (Real.sqrt_nonneg T)
      exact (playerRegretAgainst_le_playerRegret u _ i (pureVec_mem_simplexSet b) T).trans
        (by linarith)
  simpa [Finset.card_range] using hcce

end RegretBounds

end RegretAndCCE

end Papers.arxiv_2412_20203

end

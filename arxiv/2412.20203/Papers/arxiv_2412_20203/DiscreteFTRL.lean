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

import Papers.arxiv_2412_20203.MatchingPennies
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Learning (`FTRL` and `FTRL+`): Energy, Template, and Summability (`arXiv:2412.20203v1`)

Formalizes `Body/Algorithms.tex` and `Appendix/App-Discrete.tex` (through `prop:summable`) of
Legacci, Mertikopoulos, Papadimitriou, Piliouras, and Pradelski (2024) (`arXiv:2412.20203v1`).
Step `n : ℕ` maps to round `t = n + 1`: `ftrlPlusYBase ... 0` is `y₁`, `ftrlPlusXBase ... n` is
`X_{n+1}`, `ftrlPlusXLeadPrev ... 0 = ftrlPlusXBase ... 0` (`X_{1/2} = X₁`), and
`ftrlPlusXLead ... n` is `X_{n+3/2}`.

## Main declarations

- **Mirror & $L^2$ aggregate**: `prodMirrorMap`, `DualNormProfile.l2Aggregate`,
  `l2Aggregate_jointNorm_sq`, `dualNormProfileEuclidean_jointNorm_sq`, `dualNormProfileL1LInfL2`.
- **`FTRL` / `FTRL+`**: `ftrlVanilla{Y,X}`, `ftrlVanillaX_succ_isMaxOn_sum`,
  `ftrlPlusGenPair`, `ftrlPlus{YBase,XBase,XLeadPrev,Signal,YLead,XLead}`,
  `ftrlPlusGen_zero_eq_ftrlVanilla`, `ftrlPlusSignal_{extraFTRL,optFTRL}`.
- **Energy & template**: `ftrlEnergy`, `ftrlPlus_player_twostep_eq`, `ftrlEnergy_update_{eq,le}`,
  `ftrlEnergy_template_norm_le`, `energy_template_literal_false`,
  `exists_ftrlPlus_harmonic_witness`.
- **Summability (`prop:summable`)**: `maxMassLips`, `minEnergyModulus`,
  `ftrlEnergy_step_le_harmonic`, `sum_sq_step_diffs_le{_min,}`, `ftrlEnergy_step_le_quasiFejer`,
  `summable_jointNorm_sq_{lead_sub_base,base_succ_sub_lead}`, `tendsto_*`.

## Formalization Notes

- `Body/Algorithms.tex:328-329` (`eq:template-main`): omits the factor `1 / 2` in
  `- ∑_i (m_i K_i / η_i) (...)` (counterexample in `energy_template_literal_false`;
  repaired in `ftrlEnergy_template_norm_le`).
-/

public section

noncomputable section

open Finset Function Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2412_20203

section MirrorAndAggregate

variable {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Product regularized choice map `Q(y) = (Q_1(y_1), ..., Q_N(y_N))` on `StrategyAmbient A`. -/
@[expose] def prodMirrorMap (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (y : StrategyAmbient A) :
    StrategyAmbient A := WithLp.toLp 2 fun i ↦ mirrorMap (h i) (simplexSet (A i)) (y i)

@[simp] theorem prodMirrorMap_apply (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (y : StrategyAmbient A) (i : ι) :
    prodMirrorMap h y i = mirrorMap (h i) (simplexSet (A i)) (y i) := rfl

variable [Fintype ι]

theorem prodMirrorMap_mem_strategySpace {np : DualNormProfile A} {K : ι → ℝ}
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (y : StrategyAmbient A) : prodMirrorMap h y ∈ strategySpace A :=
  fun i ↦ mirrorMap_mem (np.isDualPair i) (isReg i) (y i)

theorem continuous_prodMirrorMap {np : DualNormProfile A} {K : ι → ℝ}
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i)) :
    Continuous (prodMirrorMap h) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (continuous_mirrorMap (np.isDualPair i) (isReg i)).comp (PiLp.continuous_apply 2 _ i))

/-- Canonical $L^2$ aggregate `DualNormProfile` (`jointNorm w = √(∑ i, ‖w i‖_i^2)`). -/
@[expose] def DualNormProfile.l2Aggregate (primalNorm dualNorm : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (hdual : ∀ i, TauCeti.IsDualNormPair (primalNorm i) (dualNorm i)) : DualNormProfile A where
  primalNorm := primalNorm; dualNorm := dualNorm; isDualPair := hdual
  jointNorm w := √(∑ i : ι, primalNorm i (w i) ^ 2)
  jointNorm_nonneg _ := Real.sqrt_nonneg _
  primalNorm_le_jointNorm w i := by
    rw [← Real.sqrt_sq ((hdual i).nonneg_left (w i))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ primalNorm j (w j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  norm_le_jointNorm := by
    by_cases hι : Nonempty ι
    · classical
      choose c hc_pos hc using fun i ↦ exists_primalNorm_coercive (hdual i)
      let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
      have hcMin_pos : 0 < cMin := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
        dsimp [cMin]; rw [hi₀]; exact hc_pos i₀
      refine ⟨1 / cMin, div_pos one_pos hcMin_pos, fun x ↦ ?_⟩
      have hsq : cMin ^ 2 * ‖x‖ ^ 2 ≤ ∑ i : ι, primalNorm i (x i) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := (mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ i))
          (norm_nonneg (x i))).trans (hc i (x i))
        nlinarith [sq_le_sq' (by
          linarith [mul_nonneg hcMin_pos.le (norm_nonneg (x i)), (hdual i).nonneg_left (x i)]) h1]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hcMin_pos, mul_comm ‖x‖,
        ← Real.sqrt_sq (mul_nonneg hcMin_pos.le (norm_nonneg x)), mul_pow]
      exact Real.sqrt_le_sqrt hsq
    · refine ⟨1, one_pos, fun x ↦ ?_⟩
      have hem := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hι)
      rw [show ‖x‖ = 0 by rw [PiLp.norm_eq_of_L2, hem, Finset.sum_empty, Real.sqrt_zero], one_mul]
      exact Real.sqrt_nonneg _

theorem DualNormProfile.l2Aggregate_jointNorm_def (p d : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (hd : ∀ i, TauCeti.IsDualNormPair (p i) (d i)) (w : StrategyAmbient A) :
    (DualNormProfile.l2Aggregate p d hd).jointNorm w = √(∑ i : ι, p i (w i) ^ 2) := rfl
@[simp] theorem DualNormProfile.l2Aggregate_primalNorm (p d : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (hd : ∀ i, TauCeti.IsDualNormPair (p i) (d i)) :
    (DualNormProfile.l2Aggregate p d hd).primalNorm = p := rfl
@[simp] theorem DualNormProfile.l2Aggregate_dualNorm (p d : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (hd : ∀ i, TauCeti.IsDualNormPair (p i) (d i)) :
    (DualNormProfile.l2Aggregate p d hd).dualNorm = d := rfl
theorem l2Aggregate_jointNorm_sq (p d : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (hd : ∀ i, TauCeti.IsDualNormPair (p i) (d i)) (w : StrategyAmbient A) :
    (DualNormProfile.l2Aggregate p d hd).jointNorm w ^ 2 = ∑ i : ι, p i (w i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem dualNormProfileEuclidean_jointNorm_sq (w : StrategyAmbient A) :
    (dualNormProfileEuclidean A).jointNorm w ^ 2 =
      ∑ i : ι, (dualNormProfileEuclidean A).primalNorm i (w i) ^ 2 := by
  change ‖w‖ ^ 2 = ∑ i : ι, ‖w i‖ ^ 2; rw [PiLp.norm_sq_eq_of_L2]
theorem DualNormProfile.jointNorm_zero_of_sq {np : DualNormProfile A}
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2) :
    np.jointNorm 0 = 0 :=
  sq_eq_zero_iff.mp <| by
    rw [hl2 0]; exact Finset.sum_eq_zero fun i _ ↦ by simp [(np.isDualPair i).map_zero_left]

/-- $L^2$-aggregated $L^1$/$L^\infty$ dual-norm profile over players (`Body/Prelims.tex:68`). -/
@[expose] def dualNormProfileL1LInfL2 (A : ι → Type*) [∀ i, Fintype (A i)] : DualNormProfile A :=
  DualNormProfile.l2Aggregate (fun _ ↦ l1Norm) (fun _ ↦ lInfNorm)
    (fun i ↦ isDualNormPair_l1_lInf (A i))
theorem dualNormProfileL1LInfL2_jointNorm_sq (w : StrategyAmbient A) :
    (dualNormProfileL1LInfL2 A).jointNorm w ^ 2 =
      ∑ i : ι, (dualNormProfileL1LInfL2 A).primalNorm i (w i) ^ 2 :=
  l2Aggregate_jointNorm_sq _ _ _ w

end MirrorAndAggregate

section DiscreteAlgorithms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Dual score iterates `y_{n+1} = y_n + η • v(Q(y_n))` of vanilla `FTRL` (`eq:FTRL`). -/
@[expose] def ftrlVanillaY (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) : ℕ → StrategyAmbient A
  | 0 => yInit
  | n + 1 => ftrlVanillaY u h η yInit n + WithLp.toLp 2
      fun i ↦ η i • playerPayoffField u i (prodMirrorMap h (ftrlVanillaY u h η yInit n))

@[simp] theorem ftrlVanillaY_zero (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) : ftrlVanillaY u h η yInit 0 = yInit := rfl
@[simp] theorem ftrlVanillaY_succ (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlVanillaY u h η yInit (n + 1) = ftrlVanillaY u h η yInit n + WithLp.toLp 2
      fun i ↦ η i • playerPayoffField u i (prodMirrorMap h (ftrlVanillaY u h η yInit n)) := rfl

/-- Primal iterates `X_n = Q(y_n)` of vanilla `FTRL` (`eq:FTRL`). -/
@[expose] def ftrlVanillaX (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  prodMirrorMap h (ftrlVanillaY u h η yInit n)
theorem ftrlVanillaX_def (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlVanillaX u h η yInit n = prodMirrorMap h (ftrlVanillaY u h η yInit n) := rfl
theorem ftrlVanillaX_mem_strategySpace {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlVanillaX u h η yInit n ∈ strategySpace A := prodMirrorMap_mem_strategySpace isReg _
theorem ftrlVanillaY_zero_eq_sum (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (n : ℕ) (i : ι) :
    ftrlVanillaY u h η 0 n i =
      η i • ∑ k ∈ Finset.range n, playerPayoffField u i (ftrlVanillaX u h η 0 k) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ftrlVanillaY_succ, PiLp.add_apply, ih, Finset.sum_range_succ, smul_add, ftrlVanillaX_def]

/-- Cumulative `argmax` characterization of `ftrlVanillaX` (`Body/Algorithms.tex:18-26`). -/
theorem ftrlVanillaX_succ_isMaxOn_sum {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    {η : ι → ℝ} (η_pos : ∀ i, 0 < η i) (n : ℕ) (i : ι) :
    IsMaxOn (fun p ↦ (∑ k ∈ Finset.range (n + 1),
        mixedPayoffVec u i (WithLp.toLp 2 (Function.update (ftrlVanillaX u h η 0 k).ofLp i p))) -
        (1 / η i) * h i p) (simplexSet (A i)) (ftrlVanillaX u h η 0 (n + 1) i) := by
  intro p hp
  have hmax := mirrorMap_isMaxOn (np.isDualPair i) (isReg i) (ftrlVanillaY u h η 0 (n + 1) i) hp
  rw [← prodMirrorMap_apply, ← ftrlVanillaX_def, ftrlVanillaY_zero_eq_sum] at hmax
  have hrew : ∀ z : EuclideanSpace ℝ (A i),
      ⟪η i • ∑ k ∈ Finset.range (n + 1), playerPayoffField u i (ftrlVanillaX u h η 0 k), z⟫_ℝ -
        h i z = η i * ((∑ k ∈ Finset.range (n + 1), mixedPayoffVec u i
          (WithLp.toLp 2 (Function.update (ftrlVanillaX u h η 0 k).ofLp i z))) -
          (1 / η i) * h i z) := fun z ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    simp_rw [mixedPayoffVec_update_eq_inner]; field_simp [(η_pos i).ne']
  simp only [Set.mem_ofPred_eq] at hmax ⊢
  rw [hrew p, hrew (ftrlVanillaX u h η 0 (n + 1) i)] at hmax
  exact (mul_le_mul_iff_right₀ (η_pos i)).mp hmax

/-- Paired state `(yBase n, xLeadPrev n)` of general linear `FTRL+` (`eq:FTRL+`,
`eq:signal-curr-gen`, `Body/Algorithms.tex:75-127`). -/
@[expose] def ftrlPlusGenPair (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) : ℕ → StrategyAmbient A × StrategyAmbient A
  | 0 => (yInit, prodMirrorMap h yInit)
  | n + 1 =>
    let st := ftrlPlusGenPair u h η a b yInit n
    let g : StrategyAmbient A := WithLp.toLp 2 fun i ↦
      a i • playerPayoffField u i (prodMirrorMap h st.1) + b i • playerPayoffField u i st.2
    let xLd := prodMirrorMap h (st.1 + WithLp.toLp 2 fun i ↦ η i • g i)
    (st.1 + WithLp.toLp 2 fun i ↦ η i • playerPayoffField u i xLd, xLd)

/-- Base dual state `y_n` of general linear-model `FTRL+` (`eq:signal-curr-gen`). -/
@[expose] def ftrlPlusGenYBase (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  (ftrlPlusGenPair u h η a b yInit n).1

/-- Previous leading state `X_{n-1/2}` (with `X_{-1/2} = X_0`) of general `FTRL+`. -/
@[expose] def ftrlPlusGenXLeadPrev (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  (ftrlPlusGenPair u h η a b yInit n).2

/-- Base primal state `X_n = Q(y_n)` of general `FTRL+`. -/
@[expose] def ftrlPlusGenXBase (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  prodMirrorMap h (ftrlPlusGenYBase u h η a b yInit n)

/-- Extrapolation signal `V_n = a_i v_i(X_n) + b_i v_i(X_{n-1/2})` of general `FTRL+`. -/
@[expose] def ftrlPlusGenSignal (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  WithLp.toLp 2 fun i ↦ a i • playerPayoffField u i (ftrlPlusGenXBase u h η a b yInit n) +
    b i • playerPayoffField u i (ftrlPlusGenXLeadPrev u h η a b yInit n)

/-- Leading dual state `y_{n+1/2} = y_n + η V_n` of general `FTRL+`. -/
@[expose] def ftrlPlusGenYLead (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenYBase u h η a b yInit n +
    WithLp.toLp 2 fun i ↦ η i • ftrlPlusGenSignal u h η a b yInit n i

/-- Leading primal state `X_{n+1/2} = Q(y_{n+1/2})` of general `FTRL+`. -/
@[expose] def ftrlPlusGenXLead (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η a b : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  prodMirrorMap h (ftrlPlusGenYLead u h η a b yInit n)

/-- Base dual state `y_n` of normalized `FTRL+` (`eq:signal-curr`, weights `γ`, `1 - γ`). -/
@[expose] def ftrlPlusYBase (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenYBase u h η γ (fun i ↦ 1 - γ i) yInit n
/-- Base primal state `X_n = Q(y_n)` of normalized `FTRL+`. -/
@[expose] def ftrlPlusXBase (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenXBase u h η γ (fun i ↦ 1 - γ i) yInit n
/-- Previous leading state `X_{n-1/2}` (with `X_{-1/2} = X_0`) of normalized `FTRL+`. -/
@[expose] def ftrlPlusXLeadPrev (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenXLeadPrev u h η γ (fun i ↦ 1 - γ i) yInit n
/-- Extrapolation signal `g_n` of normalized `FTRL+` (`eq:signal-curr`). -/
@[expose] def ftrlPlusSignal (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenSignal u h η γ (fun i ↦ 1 - γ i) yInit n
/-- Leading dual state `y_{n+1/2}` of normalized `FTRL+`. -/
@[expose] def ftrlPlusYLead (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenYLead u h η γ (fun i ↦ 1 - γ i) yInit n
/-- Leading primal state `X_{n+1/2}` of normalized `FTRL+`. -/
@[expose] def ftrlPlusXLead (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) : StrategyAmbient A :=
  ftrlPlusGenXLead u h η γ (fun i ↦ 1 - γ i) yInit n

@[simp] theorem ftrlPlusYBase_zero (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) : ftrlPlusYBase u h η γ yInit 0 = yInit := rfl
@[simp] theorem ftrlPlusYBase_succ (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusYBase u h η γ yInit (n + 1) = ftrlPlusYBase u h η γ yInit n +
      WithLp.toLp 2 fun i ↦ η i • playerPayoffField u i (ftrlPlusXLead u h η γ yInit n) := rfl
theorem ftrlPlusXBase_def (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusXBase u h η γ yInit n = prodMirrorMap h (ftrlPlusYBase u h η γ yInit n) := rfl
@[simp] theorem ftrlPlusXLeadPrev_zero (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ) (yInit : StrategyAmbient A) :
    ftrlPlusXLeadPrev u h η γ yInit 0 = ftrlPlusXBase u h η γ yInit 0 := rfl
@[simp] theorem ftrlPlusXLeadPrev_succ (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusXLeadPrev u h η γ yInit (n + 1) = ftrlPlusXLead u h η γ yInit n := rfl
@[simp] theorem ftrlPlusSignal_apply (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) (i : ι) :
    ftrlPlusSignal u h η γ yInit n i =
      γ i • playerPayoffField u i (ftrlPlusXBase u h η γ yInit n) +
        (1 - γ i) • playerPayoffField u i (ftrlPlusXLeadPrev u h η γ yInit n) := rfl
theorem ftrlPlusYLead_def (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusYLead u h η γ yInit n = ftrlPlusYBase u h η γ yInit n +
      WithLp.toLp 2 fun i ↦ η i • ftrlPlusSignal u h η γ yInit n i := rfl
theorem ftrlPlusXLead_def (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusXLead u h η γ yInit n = prodMirrorMap h (ftrlPlusYLead u h η γ yInit n) := rfl
theorem ftrlPlusYBase_add_apply (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n m : ℕ) (i : ι) :
    ftrlPlusYBase u h η γ yInit (n + m) i = ftrlPlusYBase u h η γ yInit n i +
      η i • ∑ j ∈ Finset.range m,
        playerPayoffField u i (ftrlPlusXLead u h η γ yInit (n + j)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ftrlPlusYBase_succ, PiLp.add_apply, ih, Finset.sum_range_succ,
      smul_add, add_assoc]

theorem ftrlPlusXBase_mem_strategySpace {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusXBase u h η γ yInit n ∈ strategySpace A := prodMirrorMap_mem_strategySpace isReg _
theorem ftrlPlusXLead_mem_strategySpace {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusXLead u h η γ yInit n ∈ strategySpace A := prodMirrorMap_mem_strategySpace isReg _
theorem ftrlPlusXLeadPrev_mem_strategySpace {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusXLeadPrev u h η γ yInit n ∈ strategySpace A := by
  cases n with
  | zero => exact ftrlPlusXBase_mem_strategySpace u isReg η γ yInit 0
  | succ k => exact ftrlPlusXLead_mem_strategySpace u isReg η γ yInit k

/-- Specialization (a): `a = b = 0` reduces `FTRL+` to vanilla `FTRL`
(`Body/Algorithms.tex:134-143`). -/
theorem ftrlPlusGen_zero_eq_ftrlVanilla (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusGenSignal u h η 0 0 yInit n = 0 ∧
      ftrlPlusGenXLead u h η 0 0 yInit n = ftrlVanillaX u h η yInit n ∧
      ftrlPlusGenXBase u h η 0 0 yInit n = ftrlVanillaX u h η yInit n ∧
      ftrlPlusGenYBase u h η 0 0 yInit n = ftrlVanillaY u h η yInit n := by
  have hsig : ∀ k, ftrlPlusGenSignal u h η 0 0 yInit k = 0 :=
    fun k ↦ by ext i a; simp [ftrlPlusGenSignal]
  have hlead : ∀ k, ftrlPlusGenYLead u h η 0 0 yInit k = ftrlPlusGenYBase u h η 0 0 yInit k :=
    fun k ↦ by ext i a; simp [ftrlPlusGenYLead, hsig k]
  have hy : ∀ k, ftrlPlusGenYBase u h η 0 0 yInit k = ftrlVanillaY u h η yInit k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      change ftrlPlusGenYBase u h η 0 0 yInit m + WithLp.toLp 2
          (fun i ↦ η i • playerPayoffField u i (ftrlPlusGenXLead u h η 0 0 yInit m)) = _
      rw [ftrlPlusGenXLead, hlead m, ih]; rfl
  exact ⟨hsig n, by simp [ftrlPlusGenXLead, hlead n, hy n, ftrlVanillaX],
    by simp [ftrlPlusGenXBase, hy n, ftrlVanillaX], hy n⟩

/-- Specialization (b): `ExtraFTRL` (`γ = 1`) sets `g_n = v(X_n)`. -/
theorem ftrlPlusSignal_extraFTRL (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusSignal u h η 1 yInit n = payoffField u (ftrlPlusXBase u h η 1 yInit n) := by
  ext i a; simp

/-- Specialization (c): `OptFTRL` (`γ = 0`) sets `g_n = v(X_{n-1/2})`. -/
theorem ftrlPlusSignal_optFTRL (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (η : ι → ℝ) (yInit : StrategyAmbient A) (n : ℕ) :
    ftrlPlusSignal u h η 0 yInit n = payoffField u (ftrlPlusXLeadPrev u h η 0 yInit n) := by
  ext i a; simp

end DiscreteAlgorithms

section EnergyAndTemplate

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Weighted Fenchel-coupling energy `E(p, y) = ∑ i, (m_i / η_i) * F_i(p_i, y_i)` (`eq:energy`). -/
@[expose] def ftrlEnergy (μ : GameMeasure A) (η : ι → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (p y : StrategyAmbient A) : ℝ :=
  ∑ i : ι, (measureMass μ i / η i) * fenchCoupling (h i) (simplexSet (A i)) (p i) (y i)

theorem ftrlEnergy_def (μ : GameMeasure A) (η : ι → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (p y : StrategyAmbient A) :
    ftrlEnergy μ η h p y =
      ∑ i : ι, (measureMass μ i / η i) * fenchCoupling (h i) (simplexSet (A i)) (p i) (y i) := rfl

theorem ftrlEnergy_nonneg {np : DualNormProfile A} {K : ι → ℝ} (μ : GameMeasure A)
    {η : ι → ℝ} (η_pos : ∀ i, 0 < η i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    {p : StrategyAmbient A} (hp : p ∈ strategySpace A) (y : StrategyAmbient A) :
    0 ≤ ftrlEnergy μ η h p y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (measureMass_nonneg μ i) (η_pos i).le)
    (fenchCoupling_nonneg (np.isDualPair i) (isReg i) (hp i) (y i))

section TemplateStep

variable [DecidableEq ι] [∀ i, DecidableEq (A i)]

private lemma scale_twostep {m η A B C g D E F : ℝ} (hη : η ≠ 0) :
    (m / η) * (A + η * B + η * C + η * g * D - E - F) =
      (m / η) * A + m * B + m * C + m * g * D - (m / η) * E - (m / η) * F := by field_simp [hη]

/-- Per-player two-step Fenchel-coupling identity along `FTRL+` (`App-Discrete.tex:66-124`). -/
theorem ftrlPlus_player_twostep_eq {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η γ : ι → ℝ) (yInit : StrategyAmbient A) (i : ι) (p : EuclideanSpace ℝ (A i)) (n : ℕ) :
    let yB := ftrlPlusYBase u h η γ yInit; let xB := ftrlPlusXBase u h η γ yInit
    let yL := ftrlPlusYLead u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
    let xLP := ftrlPlusXLeadPrev u h η γ yInit
    fenchCoupling (h i) (simplexSet (A i)) p (yB (n + 1) i) =
      fenchCoupling (h i) (simplexSet (A i)) p (yB n i) +
      η i * ⟪playerPayoffField u i (xL n), xL n i - p⟫_ℝ +
      η i * ⟪playerPayoffField u i (xL n) - playerPayoffField u i (xB n),
        xB (n + 1) i - xL n i⟫_ℝ +
      η i * (1 - γ i) * ⟪playerPayoffField u i (xB n) - playerPayoffField u i (xLP n),
        xB (n + 1) i - xL n i⟫_ℝ -
      fenchCoupling (h i) (simplexSet (A i)) (xB (n + 1) i) (yL n i) -
      fenchCoupling (h i) (simplexSet (A i)) (xL n i) (yB n i) := by
  dsimp only; let y := ftrlPlusYBase u h η γ yInit n i
  let w₁ := η i • ftrlPlusSignal u h η γ yInit n i
  let w₂ := η i • playerPayoffField u i (ftrlPlusXLead u h η γ yInit n)
  let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
  have h2 := fenchCoupling_twostep_eq_two (np.isDualPair i) (isReg i) p y w₁ w₂
  have hw12 : w₂ - w₁ = η i • ((playerPayoffField u i (xL n) - playerPayoffField u i (xB n)) +
      (1 - γ i) • (playerPayoffField u i (xB n) -
        playerPayoffField u i (ftrlPlusXLeadPrev u h η γ yInit n))) := by
    dsimp [w₁, w₂, xB, xL]; module
  have hw2i : ⟪w₂, xL n i - p⟫_ℝ = η i * ⟪playerPayoffField u i (xL n), xL n i - p⟫_ℝ := by
    dsimp [w₂, xL]; rw [inner_smul_left, RCLike.conj_to_real]
  change fenchCoupling (h i) (simplexSet (A i)) p (ftrlPlusYBase u h η γ yInit (n + 1) i) =
    fenchCoupling (h i) (simplexSet (A i)) p (ftrlPlusYBase u h η γ yInit n i) +
      ⟪w₂, xL n i - p⟫_ℝ + ⟪w₂ - w₁, xB (n + 1) i - xL n i⟫_ℝ -
      fenchCoupling (h i) (simplexSet (A i)) (xB (n + 1) i) (ftrlPlusYLead u h η γ yInit n i) -
      fenchCoupling (h i) (simplexSet (A i)) (xL n i) (ftrlPlusYBase u h η γ yInit n i) at h2
  dsimp only [y, xB, xL] at h2 hw12 hw2i ⊢
  rw [hw2i, hw12, inner_smul_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real] at h2
  rw [h2]; ring

/-- Exact one-step identity for `ftrlEnergy` along `FTRL+` (`App-Discrete.tex:66-124`). -/
theorem ftrlEnergy_update_eq (np : DualNormProfile A) (K : ι → ℝ)
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) {η : ι → ℝ} (η_pos : ∀ i, 0 < η i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (γ : ι → ℝ) (yInit p : StrategyAmbient A) (n : ℕ) :
    ftrlEnergy μ η h p (ftrlPlusYBase u h η γ yInit (n + 1)) =
      ftrlEnergy μ η h p (ftrlPlusYBase u h η γ yInit n) +
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (ftrlPlusXLead u h η γ yInit n),
        ftrlPlusXLead u h η γ yInit n i - p i⟫_ℝ +
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (ftrlPlusXLead u h η γ yInit n) -
        playerPayoffField u i (ftrlPlusXBase u h η γ yInit n),
        ftrlPlusXBase u h η γ yInit (n + 1) i - ftrlPlusXLead u h η γ yInit n i⟫_ℝ +
      ∑ i : ι, measureMass μ i * (1 - γ i) *
        ⟪playerPayoffField u i (ftrlPlusXBase u h η γ yInit n) -
          playerPayoffField u i (ftrlPlusXLeadPrev u h η γ yInit n),
          ftrlPlusXBase u h η γ yInit (n + 1) i - ftrlPlusXLead u h η γ yInit n i⟫_ℝ -
      ∑ i : ι, (measureMass μ i / η i) * fenchCoupling (h i) (simplexSet (A i))
        (ftrlPlusXBase u h η γ yInit (n + 1) i) (ftrlPlusYLead u h η γ yInit n i) -
      ∑ i : ι, (measureMass μ i / η i) * fenchCoupling (h i) (simplexSet (A i))
        (ftrlPlusXLead u h η γ yInit n i) (ftrlPlusYBase u h η γ yInit n i) := by
  simp only [ftrlEnergy_def]; conv_lhs =>
    arg 2; ext i; rw [ftrlPlus_player_twostep_eq u isReg η γ yInit i (p i) n,
      scale_twostep (η_pos i).ne']
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- **Template inequality for Fenchel-coupling energy** (`prop:template`, `eq:template`,
`Appendix/App-Discrete.tex:42-64`). -/
theorem ftrlEnergy_update_le {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) {η : ι → ℝ} (η_pos : ∀ i, 0 < η i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (γ : ι → ℝ) (yInit p : StrategyAmbient A) (n : ℕ) :
    let yB := ftrlPlusYBase u h η γ yInit; let xB := ftrlPlusXBase u h η γ yInit
    let yL := ftrlPlusYLead u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
    let xLP := ftrlPlusXLeadPrev u h η γ yInit
    ftrlEnergy μ η h p (yB (n + 1)) ≤ ftrlEnergy μ η h p (yB n) +
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n), xL n i - p i⟫_ℝ +
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n) -
        playerPayoffField u i (xB n), xB (n + 1) i - xL n i⟫_ℝ +
      ∑ i : ι, measureMass μ i * (1 - γ i) * ⟪playerPayoffField u i (xB n) -
        playerPayoffField u i (xLP n), xB (n + 1) i - xL n i⟫_ℝ -
      ∑ i : ι, (measureMass μ i / η i) *
        fenchCoupling (h i) (simplexSet (A i)) (xB (n + 1) i) (yL n i) -
      ∑ i : ι, (measureMass μ i / η i) *
        fenchCoupling (h i) (simplexSet (A i)) (xL n i) (yB n i) :=
  (ftrlEnergy_update_eq np K u μ η_pos isReg γ yInit p n).le

/-- **Repaired template inequality with squared primal norms** (repaired `eq:template-main`,
`Body/Algorithms.tex:316-331`): replaces printed `- m_i K_i / η_i` with `- m_i K_i / (2 η_i)`. -/
theorem ftrlEnergy_template_norm_le {np : DualNormProfile A} {K : ι → ℝ}
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) {η : ι → ℝ} (η_pos : ∀ i, 0 < η i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (γ : ι → ℝ) (yInit p : StrategyAmbient A) (n : ℕ) :
    let yB := ftrlPlusYBase u h η γ yInit; let xB := ftrlPlusXBase u h η γ yInit
    let xL := ftrlPlusXLead u h η γ yInit; let xLP := ftrlPlusXLeadPrev u h η γ yInit
    ftrlEnergy μ η h p (yB (n + 1)) ≤ ftrlEnergy μ η h p (yB n) +
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n), xL n i - p i⟫_ℝ +
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n) - playerPayoffField u i (xB n),
        xB (n + 1) i - xL n i⟫_ℝ +
      ∑ i : ι, measureMass μ i * (1 - γ i) * ⟪playerPayoffField u i (xB n) -
        playerPayoffField u i (xLP n), xB (n + 1) i - xL n i⟫_ℝ -
      ∑ i : ι, (measureMass μ i * K i / (2 * η i)) *
        (np.primalNorm i (xB (n + 1) i - xL n i) ^ 2 +
          np.primalNorm i (xL n i - xB n i) ^ 2) := by
  dsimp only; let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
  have hle := ftrlEnergy_update_le u μ η_pos isReg γ yInit p n; dsimp only at hle
  have hneg : ∑ i : ι, (measureMass μ i * K i / (2 * η i)) *
        (np.primalNorm i (xB (n + 1) i - xL n i) ^ 2 + np.primalNorm i (xL n i - xB n i) ^ 2) ≤
      ∑ i : ι, (measureMass μ i / η i) * fenchCoupling (h i) (simplexSet (A i))
          (xB (n + 1) i) (ftrlPlusYLead u h η γ yInit n i) +
        ∑ i : ι, (measureMass μ i / η i) * fenchCoupling (h i) (simplexSet (A i))
          (xL n i) (ftrlPlusYBase u h η γ yInit n i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := fenchCoupling_ge_sq (np.isDualPair i) (isReg i)
      (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit (n + 1) i)
      (ftrlPlusYLead u h η γ yInit n i)
    have h2 := fenchCoupling_ge_sq (np.isDualPair i) (isReg i)
      (ftrlPlusXLead_mem_strategySpace u isReg η γ yInit n i) (ftrlPlusYBase u h η γ yInit n i)
    change (K i / 2) * np.primalNorm i (xL n i - xB (n + 1) i) ^ 2 ≤ _ at h1
    change (K i / 2) * np.primalNorm i (xB n i - xL n i) ^ 2 ≤ _ at h2
    rw [← neg_sub (xB (n + 1) i), (np.isDualPair i).neg_left] at h1
    rw [← neg_sub (xL n i), (np.isDualPair i).neg_left] at h2
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (div_nonneg (measureMass_nonneg μ i) (η_pos i).le)
    rw [mul_add, mul_add] at hmul; refine le_trans (le_of_eq ?_) hmul; ring
  linarith

end TemplateStep

section CounterexampleTemplate

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  obtain ⟨k, _⟩ := a; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

private lemma mem_simplex_fin2 {z : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 ≤ z 0) (h1 : 0 ≤ z 1) (hs : z 0 + z 1 = 1) : z ∈ simplexSet (Fin 2) :=
  ⟨fun a ↦ by rcases fin2_eq_zero_or_one a with rfl | rfl <;> assumption,
    by rw [Fin.sum_univ_two]; exact hs⟩

private def shiftedQuadCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
private def shiftedHalfSq (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ‖z - shiftedQuadCenter‖ ^ 2
private def mpH : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ shiftedHalfSq
private def mpCounterNP : DualNormProfile (fun _ : Fin 2 ↦ Fin 2) :=
  DualNormProfile.l2Aggregate (fun _ ↦ norm) (fun _ ↦ norm) (fun _ ↦ TauCeti.isDualNormPair_norm)

private lemma shiftedQuadCenter_mem_simplexSet : shiftedQuadCenter ∈ simplexSet (Fin 2) :=
  mem_simplex_fin2 (by norm_num [shiftedQuadCenter]) (by norm_num [shiftedQuadCenter])
    (by norm_num [shiftedQuadCenter])

private lemma isRegularizer_shiftedHalfSq :
    IsRegularizer (simplexSet (Fin 2)) norm 1 shiftedHalfSq := by
  refine ⟨simplexSet_nonempty (Fin 2), simplexSet_isClosed (Fin 2), simplexSet_convex (Fin 2),
    by fun_prop [shiftedHalfSq], one_pos, ?_⟩
  rw [TauCeti.isStronglyConvexWrt_norm_iff, strongConvexOn_iff_convex, show
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ shiftedHalfSq z - 1 / 2 * ‖z‖ ^ 2) =
      fun z ↦ -⟪shiftedQuadCenter, z⟫_ℝ + (1 / 2 : ℝ) * ‖shiftedQuadCenter‖ ^ 2 by
    ext z; simp only [shiftedHalfSq, norm_sub_sq_real, real_inner_comm z shiftedQuadCenter]; ring]
  exact ⟨simplexSet_convex (Fin 2), fun x _ y _ a b _ _ _ ↦ by
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]; nlinarith⟩

private lemma mirrorMap_shiftedHalfSq_of_mem {y : EuclideanSpace ℝ (Fin 2)}
    (hmem : shiftedQuadCenter + y ∈ simplexSet (Fin 2)) :
    mirrorMap shiftedHalfSq (simplexSet (Fin 2)) y = shiftedQuadCenter + y := by
  refine ((eq_mirrorMap_iff TauCeti.isDualNormPair_norm isRegularizer_shiftedHalfSq
    (shiftedQuadCenter + y) y).2 ⟨hmem, fun z _ ↦ ?_⟩).symm
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - (shiftedQuadCenter + y)‖ ^ 2 := by positivity
  rw [show z - (shiftedQuadCenter + y) = (z - shiftedQuadCenter) - y by abel,
    norm_sub_sq_real, inner_sub_left] at hsq
  simp only [shiftedHalfSq, add_sub_cancel_left, inner_add_right]
  linarith [hsq, real_inner_comm y z, real_inner_comm y shiftedQuadCenter,
    real_inner_self_eq_norm_sq y]

private lemma fenchCoupling_shiftedHalfSq_of_mem {p y : EuclideanSpace ℝ (Fin 2)}
    (hmem : shiftedQuadCenter + y ∈ simplexSet (Fin 2)) :
    fenchCoupling shiftedHalfSq (simplexSet (Fin 2)) p y =
      (1 / 2 : ℝ) * ‖p - (shiftedQuadCenter + y)‖ ^ 2 := by
  rw [fenchCoupling_def,
    conjReg_eq_sub_mirrorMap TauCeti.isDualNormPair_norm isRegularizer_shiftedHalfSq y,
    mirrorMap_shiftedHalfSq_of_mem hmem]
  simp only [shiftedHalfSq, add_sub_cancel_left]
  rw [show p - (shiftedQuadCenter + y) = (p - shiftedQuadCenter) - y by abel, norm_sub_sq_real,
    norm_sub_sq_real, norm_sub_sq_real, inner_add_right, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm y p, real_inner_comm y shiftedQuadCenter]; ring

private lemma mp_norm_sub_sq_coord {x y : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hx : x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2))
    (hy : y ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2)) (j : Fin 2) :
    2 * (y j 0 - x j 0) ^ 2 ≤ ‖y - x‖ ^ 2 := by
  have hj : ‖y j - x j‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    simpa [PiLp.sub_apply] using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (y - x) j) 2
  have hj1 : y j 0 + y j 1 = 1 := by simpa [Fin.sum_univ_two] using (hy j).2
  have hx1 : x j 0 + x j 1 = 1 := by simpa [Fin.sum_univ_two] using (hx j).2
  have hjsq : ‖y j - x j‖ ^ 2 = (y j 0 - x j 0) ^ 2 + (y j 1 - x j 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hjsq, show y j 1 - x j 1 = -(y j 0 - x j 0) by linarith] at hj; linarith

private lemma hasPayoffLipschitz_matchingPennies :
    HasPayoffLipschitz GameTheory.matchingPenniesPayoff mpCounterNP (fun _ ↦ 2) := by
  refine ⟨fun _ ↦ by norm_num, fun i x hx y hy ↦ ?_⟩
  change ‖playerPayoffField GameTheory.matchingPenniesPayoff i y -
      playerPayoffField GameTheory.matchingPenniesPayoff i x‖ ≤ 2 * √(∑ j : Fin 2, ‖(y - x) j‖ ^ 2)
  rw [← PiLp.norm_eq_of_L2 (y - x)]; refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  conv_lhs =>
    rw [eq_mpMixedProfile_of_mem_strategySpace hx, eq_mpMixedProfile_of_mem_strategySpace hy]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      playerPayoffField_matchingPennies_zero_zero, playerPayoffField_matchingPennies_zero_one,
      playerPayoffField_matchingPennies_one_zero, playerPayoffField_matchingPennies_one_one]
  · linarith [mp_norm_sub_sq_coord hx hy 1]
  · linarith [mp_norm_sub_sq_coord hx hy 0]

private lemma measureMass_uniform_fin2 (i : Fin 2) :
    measureMass (uniformMeasure (fun _ : Fin 2 ↦ Fin 2)) i = 2 := by
  rw [measureMass_def, Fin.sum_univ_two]
  have h := isUniformMeasure_iff.mp
    (isUniformMeasure_uniformMeasure (ι := Fin 2) (A := fun _ : Fin 2 ↦ Fin 2))
  rw [h i 0, h i 1]; norm_num

private lemma sup_massLips_matchingPennies :
    Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ measureMass (uniformMeasure (fun _ : Fin 2 ↦ Fin 2)) j * (2 : ℝ)) = 4 :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [measureMass_uniform_fin2 j]; norm_num)
    (by have h0 := Finset.le_sup' (fun j : Fin 2 ↦
            measureMass (uniformMeasure (fun _ : Fin 2 ↦ Fin 2)) j * (2 : ℝ))
            (Finset.mem_univ (0 : Fin 2))
        rw [measureMass_uniform_fin2 0] at h0; linarith)

/-- **Counterexample to the literal printed `eq:template-main`** (`Body/Algorithms.tex:328-329`):
under all standing and local hypotheses, the inequality printed with
`- ∑_i (m_i K_i / η_i) * ...` (omitting `1 / 2`) fails at step `n = 0` on 2-player Matching
Pennies with shifted Euclidean regularization. -/
theorem energy_template_literal_false :
    ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
      (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A)
      (np : DualNormProfile A) (G K : ι → ℝ)
      (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ) (p : StrategyAmbient A) (n : ℕ),
      IsHarmonicWith u μ → HasPayoffLipschitz u np G →
      (∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2) →
      (∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i)) →
      (∀ i, 0 < G i) → (∀ i, 0 < η i) → (∀ i, γ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, η i ≤ measureMass μ i * K i /
        (2 * ((Fintype.card ι : ℝ) + 2) *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ measureMass μ j * G j))) →
      p ∈ strategySpace A →
      let yB := ftrlPlusYBase u h η γ 0; let xB := ftrlPlusXBase u h η γ 0
      let xL := ftrlPlusXLead u h η γ 0; let xLP := ftrlPlusXLeadPrev u h η γ 0
      ftrlEnergy μ η h p (yB (n + 1)) ≤ ftrlEnergy μ η h p (yB n) +
        ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n), xL n i - p i⟫_ℝ +
        ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n) - playerPayoffField u i (xB n),
          xB (n + 1) i - xL n i⟫_ℝ +
        ∑ i : ι, measureMass μ i * (1 - γ i) * ⟪playerPayoffField u i (xB n) -
          playerPayoffField u i (xLP n), xB (n + 1) i - xL n i⟫_ℝ -
        ∑ i : ι, (measureMass μ i * K i / η i) *
          (np.primalNorm i (xB (n + 1) i - xL n i) ^ 2 +
            np.primalNorm i (xL n i - xB n i) ^ 2)) := by
  intro hfor
  let u := GameTheory.matchingPenniesPayoff; let μ := uniformMeasure (fun _ : Fin 2 ↦ Fin 2)
  let G : Fin 2 → ℝ := fun _ ↦ 2; let K : Fin 2 → ℝ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 32; let γ : Fin 2 → ℝ := fun _ ↦ 0
  have hineq := hfor u μ mpCounterNP G K mpH η γ mpCenter 0 isUniformHarmonic_matchingPennies
    hasPayoffLipschitz_matchingPennies (l2Aggregate_jointNorm_sq _ _ _)
    (fun _ ↦ isRegularizer_shiftedHalfSq) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun i ↦ by
      rw [measureMass_uniform_fin2 i, show G = fun _ ↦ 2 from rfl, sup_massLips_matchingPennies]
      norm_num [η, K]) mpCenter_mem_strategySpace
  dsimp only at hineq
  have hx0 : ∀ i : Fin 2, ftrlPlusXBase u mpH η γ 0 0 i = shiftedQuadCenter := fun i ↦ by
    rw [ftrlPlusXBase_def, prodMirrorMap_apply, ftrlPlusYBase_zero, PiLp.zero_apply]
    exact (mirrorMap_shiftedHalfSq_of_mem
      (by rw [add_zero]; exact shiftedQuadCenter_mem_simplexSet)).trans (add_zero _)
  have hx0_mp : ftrlPlusXBase u mpH η γ 0 0 = mpMixedProfile (fun _ ↦ 3 / 4) := by
    ext i a; rw [hx0 i]
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> norm_num [shiftedQuadCenter]
  have hyL0 : ftrlPlusYLead u mpH η γ 0 0 0 = WithLp.toLp 2 ![1 / 64, -1 / 64] ∧
      ftrlPlusYLead u mpH η γ 0 0 1 = WithLp.toLp 2 ![-1 / 64, 1 / 64] := by
    constructor <;> ext a <;>
    · rw [ftrlPlusYLead_def, ftrlPlusYBase_zero, PiLp.add_apply, PiLp.zero_apply, zero_add,
        PiLp.toLp_apply, PiLp.smul_apply, ftrlPlusSignal_apply, ftrlPlusXLeadPrev_zero, hx0_mp]
      rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        simp only [γ, η, u, PiLp.smul_apply, smul_eq_mul, one_mul, zero_smul, zero_add, sub_zero,
          playerPayoffField_matchingPennies_zero_zero, playerPayoffField_matchingPennies_zero_one,
          playerPayoffField_matchingPennies_one_zero,
          playerPayoffField_matchingPennies_one_one] <;> norm_num
  have hmemL0 : ∀ i : Fin 2,
      shiftedQuadCenter + ftrlPlusYLead u mpH η γ 0 0 i ∈ simplexSet (Fin 2) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> [rw [hyL0.1]; rw [hyL0.2]] <;>
      exact mem_simplex_fin2 (by norm_num [shiftedQuadCenter])
        (by norm_num [shiftedQuadCenter]) (by norm_num [shiftedQuadCenter])
  have hxL0 : ∀ i : Fin 2, ftrlPlusXLead u mpH η γ 0 0 i =
      shiftedQuadCenter + ftrlPlusYLead u mpH η γ 0 0 i :=
    fun i ↦ mirrorMap_shiftedHalfSq_of_mem (hmemL0 i)
  have heq := ftrlEnergy_update_eq mpCounterNP K u μ (η := η) (fun _ ↦ by norm_num [η])
    (h := mpH) (fun _ ↦ isRegularizer_shiftedHalfSq) γ 0 mpCenter 0
  let xB := ftrlPlusXBase u mpH η γ 0; let xL := ftrlPlusXLead u mpH η γ 0
  let t := fun i : Fin 2 ↦ (measureMass μ i * K i / (2 * η i)) *
    (mpCounterNP.primalNorm i (xB 1 i - xL 0 i) ^ 2 +
      mpCounterNP.primalNorm i (xL 0 i - xB 0 i) ^ 2)
  have hrew : ∑ i : Fin 2, (measureMass μ i / η i) * fenchCoupling (mpH i) (simplexSet (Fin 2))
        (xB 1 i) (ftrlPlusYLead u mpH η γ 0 0 i) +
      ∑ i : Fin 2, (measureMass μ i / η i) * fenchCoupling (mpH i) (simplexSet (Fin 2))
        (xL 0 i) (ftrlPlusYBase u mpH η γ 0 0 i) = ∑ i : Fin 2, t i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfc1 := fenchCoupling_shiftedHalfSq_of_mem (hmemL0 i) (p := xB 1 i)
    have hfc2 := fenchCoupling_shiftedHalfSq_of_mem
      (by rw [add_zero]; exact shiftedQuadCenter_mem_simplexSet) (p := xL 0 i)
    rw [← hxL0 i] at hfc1; rw [add_zero, ← hx0 i] at hfc2
    change (measureMass μ i / η i) * fenchCoupling shiftedHalfSq (simplexSet (Fin 2)) (xB 1 i) _ +
      (measureMass μ i / η i) * fenchCoupling shiftedHalfSq (simplexSet (Fin 2)) (xL 0 i) _ = t i
    rw [ftrlPlusYBase_zero, PiLp.zero_apply, hfc1, hfc2]
    dsimp only [t, mpCounterNP, DualNormProfile.l2Aggregate_primalNorm, K]; ring
  have hdbl : ∑ i : Fin 2, (measureMass μ i * K i / η i) *
        (mpCounterNP.primalNorm i (xB 1 i - xL 0 i) ^ 2 +
          mpCounterNP.primalNorm i (xL 0 i - xB 0 i) ^ 2) = 2 * ∑ i : Fin 2, t i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [t]; ring
  rw [show (0 + 1 : ℕ) = 1 from rfl] at heq hineq; rw [heq, sub_sub, hrew, hdbl] at hineq
  have hx_ne : 0 < mpCounterNP.primalNorm 0 (xL 0 0 - xB 0 0) ^ 2 := by
    change 0 < ‖xL 0 0 - xB 0 0‖ ^ 2
    rw [hxL0 0, hyL0.1, hx0 0, add_sub_cancel_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hpos_i0 : 0 < t 0 := mul_pos (by rw [measureMass_uniform_fin2 0]; norm_num [K, η])
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hx_ne)
  have hge := Finset.single_le_sum (f := t) (fun i _ ↦ mul_nonneg (div_nonneg
    (mul_nonneg (measureMass_nonneg μ i) (by norm_num [K])) (by norm_num [η])) (by positivity))
    (Finset.mem_univ (0 : Fin 2))
  linarith

/-- Standing-hypothesis non-vacuity witness for `FTRL+` in harmonic games. -/
theorem exists_ftrlPlus_harmonic_witness :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (A : ι → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, Nonempty (A i))
      (_ : ∀ i, DecidableEq (A i))
      (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) (np : DualNormProfile A) (G K : ι → ℝ)
      (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ),
      IsHarmonicWith u μ ∧ HasPayoffLipschitz u np G ∧
      (∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2) ∧
      (∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i)) ∧
      (∀ i, 0 < G i) ∧ (∀ i, 0 < η i) ∧ (∀ i, γ i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, η i ≤ measureMass μ i * K i /
        (2 * ((Fintype.card ι : ℝ) + 2) *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ measureMass μ j * G j))) :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, fun _ ↦ Fin 2, inferInstance, inferInstance,
    inferInstance, GameTheory.matchingPenniesPayoff, uniformMeasure (fun _ : Fin 2 ↦ Fin 2),
    mpCounterNP, fun _ ↦ 2, fun _ ↦ 1, mpH, fun _ ↦ 1 / 32, fun _ ↦ 0,
    isUniformHarmonic_matchingPennies, hasPayoffLipschitz_matchingPennies,
    l2Aggregate_jointNorm_sq _ _ _, fun _ ↦ isRegularizer_shiftedHalfSq, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    fun i ↦ by rw [measureMass_uniform_fin2 i, sup_massLips_matchingPennies]; norm_num⟩

end CounterexampleTemplate

end EnergyAndTemplate

section SummabilityProp

section SummabilityPrimitives

variable {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Maximum mass-weighted payoff Lipschitz constant `M = max_j (m_j G_j)` (`prop:summable`). -/
@[expose] def maxMassLips (μ : GameMeasure A) (G : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ measureMass μ j * G j)
theorem maxMassLips_def (μ : GameMeasure A) (G : ι → ℝ) :
    maxMassLips μ G = Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ measureMass μ j * G j) :=
  rfl
theorem mul_le_maxMassLips (μ : GameMeasure A) (G : ι → ℝ) (j : ι) :
    measureMass μ j * G j ≤ maxMassLips μ G :=
  Finset.le_sup' (fun k : ι ↦ measureMass μ k * G k) (Finset.mem_univ j)
theorem maxMassLips_nonneg (μ : GameMeasure A) {G : ι → ℝ} (hG : ∀ j, 0 ≤ G j) :
    0 ≤ maxMassLips μ G := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact (mul_nonneg (measureMass_nonneg μ j₀) (hG j₀)).trans (mul_le_maxMassLips μ G j₀)

/-- Minimum weighted strong-convexity modulus `min_i (m_i K_i / η_i)` (`App-Discrete.tex:226`). -/
@[expose] def minEnergyModulus (μ : GameMeasure A) (K η : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ measureMass μ i * K i / η i)
theorem minEnergyModulus_def (μ : GameMeasure A) (K η : ι → ℝ) :
    minEnergyModulus μ K η =
      Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ measureMass μ i * K i / η i) := rfl
theorem minEnergyModulus_le (μ : GameMeasure A) (K η : ι → ℝ) (i : ι) :
    minEnergyModulus μ K η ≤ measureMass μ i * K i / η i :=
  Finset.inf'_le (fun j : ι ↦ measureMass μ j * K j / η j) (Finset.mem_univ i)
theorem minEnergyModulus_pos [∀ i, Nonempty (A i)] (μ : GameMeasure A) {K η : ι → ℝ}
    (hK : ∀ i, 0 < K i) (hη : ∀ i, 0 < η i) : 0 < minEnergyModulus μ K η := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : ι ↦ measureMass μ i * K i / η i)
  rw [minEnergyModulus_def, hi₀]; exact div_pos (mul_pos (measureMass_pos μ i₀) (hK i₀)) (hη i₀)
theorem maxMassLips_pos_of_stepSize {μ : GameMeasure A} {G K η : ι → ℝ} (hG : ∀ j, 0 ≤ G j)
    (η_pos : ∀ i, 0 < η i)
    (hstep : ∀ i, η i ≤ measureMass μ i * K i /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G)) : 0 < maxMassLips μ G := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases eq_or_lt_of_le (maxMassLips_nonneg μ hG) with h0 | hpos
  · have hi := hstep i₀; rw [← h0, mul_zero, div_zero] at hi; linarith [η_pos i₀]
  · exact hpos
theorem stepSize_inv_of_le {μ : GameMeasure A} {G K η : ι → ℝ} (hG : ∀ j, 0 ≤ G j)
    (η_pos : ∀ i, 0 < η i)
    (hstep : ∀ i, η i ≤ measureMass μ i * K i /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G)) :
    ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤ measureMass μ i * K i / (2 * η i) := by
  have hM_pos := maxMassLips_pos_of_stepSize hG η_pos hstep; intro i; have hi := hstep i
  rw [le_div_iff₀ (by positivity)] at hi; rw [le_div_iff₀ (mul_pos two_pos (η_pos i))]; linarith
private lemma minEnergyModulus_ge_of_stepSize {μ : GameMeasure A} {G K η : ι → ℝ}
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) :
    2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤ minEnergyModulus μ K η := by
  rw [minEnergyModulus_def, Finset.le_inf'_iff]; intro i _; have hi := hstep i
  rw [show measureMass μ i * K i / η i = 2 * (measureMass μ i * K i / (2 * η i)) by ring]; linarith

end SummabilityPrimitives

section SummabilityHelpers

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma inner_lip_le {np : DualNormProfile A} {i : ι} {G d : ℝ}
    (hG : 0 ≤ G) (_hd : 0 ≤ d) {w u : EuclideanSpace ℝ (A i)} (hLip : np.dualNorm i w ≤ G * d) :
    ⟪w, u⟫_ℝ ≤ (G / 2) * d ^ 2 + (G / 2) * np.primalNorm i u ^ 2 := by
  have hinner : ⟪w, u⟫_ℝ ≤ np.primalNorm i u * np.dualNorm i w := by
    rw [real_inner_comm]; exact (np.isDualPair i).inner_le u w
  rcases eq_or_lt_of_le hG with rfl | hGpos
  · have h0 := le_antisymm (by simpa using hLip) ((np.isDualPair i).nonneg_right w)
    rw [h0, mul_zero] at hinner; simpa using hinner
  · have hprod := mul_le_mul_of_nonneg_left hLip ((np.isDualPair i).nonneg_left u)
    nlinarith [hinner, hprod, mul_nonneg (half_pos hGpos).le (sq_nonneg (d - np.primalNorm i u))]

private lemma tendsto_zero_of_summable_jointNorm_sq {np : DualNormProfile A}
    {w : ℕ → StrategyAmbient A} (hs : Summable fun n ↦ np.jointNorm (w n) ^ 2) :
    Tendsto w atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := np.norm_le_jointNorm; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hC (w n)) ?_
  have hjn : Tendsto (fun n ↦ np.jointNorm (w n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (np.jointNorm_nonneg (w _))] using hs.tendsto_atTop_zero.sqrt
  simpa [mul_zero] using hjn.const_mul C

private lemma sum_weighted_lip_le [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {np : DualNormProfile A} {G : ι → ℝ} (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) {M : ℝ} (hwG : ∀ i, w i * G i ≤ M)
    {x y : StrategyAmbient A} (hx : x ∈ strategySpace A) (hy : y ∈ strategySpace A)
    (z : StrategyAmbient A) :
    ∑ i : ι, w i * ⟪playerPayoffField u i x - playerPayoffField u i y, z i⟫_ℝ ≤
      (1 / 2) * (Fintype.card ι : ℝ) * M * np.jointNorm (x - y) ^ 2 +
        (1 / 2) * M * np.jointNorm z ^ 2 := by
  have hcoord : ∀ i : ι, w i * ⟪playerPayoffField u i x - playerPayoffField u i y, z i⟫_ℝ ≤
      (1 / 2) * M * np.jointNorm (x - y) ^ 2 + (1 / 2) * M * np.primalNorm i (z i) ^ 2 := fun i ↦ by
    have hi := inner_lip_le (hLip.1 i) (np.jointNorm_nonneg _) (hLip.2 i y hy x hx) (u := z i)
    have hm := mul_le_mul_of_nonneg_left hi (hw0 i)
    nlinarith [hwG i, sq_nonneg (np.jointNorm (x - y)), sq_nonneg (np.primalNorm i (z i))]
  refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← hl2 z]; exact le_of_eq (by ring)

private lemma sum_prev_eq_shifted [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {np : DualNormProfile A}
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ) (yInit : StrategyAmbient A) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1),
        np.jointNorm (ftrlPlusXBase u h η γ yInit n - ftrlPlusXLeadPrev u h η γ yInit n) ^ 2 =
      ∑ n ∈ Finset.range m,
        np.jointNorm (ftrlPlusXBase u h η γ yInit (n + 1) - ftrlPlusXLead u h η γ yInit n) ^ 2 := by
  rw [Finset.sum_range_succ', ftrlPlusXLeadPrev_zero, sub_self,
    DualNormProfile.jointNorm_zero_of_sq hl2, zero_pow two_ne_zero, add_zero]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [ftrlPlusXLeadPrev_succ]

end SummabilityHelpers

section SummabilityMain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {np : DualNormProfile A} {G K : ι → ℝ}
  {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}

omit [∀ i, Nonempty (A i)] in
private lemma sum_step_energy_terms_le (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (yInit p : StrategyAmbient A) (n : ℕ) :
    let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
    let xLP := ftrlPlusXLeadPrev u h η γ yInit
    ftrlEnergy μ η h p (ftrlPlusYBase u h η γ yInit (n + 1)) -
        ftrlEnergy μ η h p (ftrlPlusYBase u h η γ yInit n) ≤
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i (xL n), xL n i - p i⟫_ℝ +
        (1 / 2) * ((Fintype.card ι : ℝ) * maxMassLips μ G - minEnergyModulus μ K η) *
          np.jointNorm (xL n - xB n) ^ 2 +
        (1 / 2) * (2 * maxMassLips μ G - minEnergyModulus μ K η) *
          np.jointNorm (xB (n + 1) - xL n) ^ 2 +
        (1 / 2) * (Fintype.card ι : ℝ) * maxMassLips μ G * np.jointNorm (xB n - xLP n) ^ 2 := by
  dsimp only; let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
  have htmp := ftrlEnergy_template_norm_le u μ η_pos isReg γ yInit p n; dsimp only at htmp
  have hterm2 := sum_weighted_lip_le hLip hl2 (fun i ↦ measureMass_nonneg μ i)
    (fun i ↦ mul_le_maxMassLips μ G i) (ftrlPlusXLead_mem_strategySpace u isReg η γ yInit n)
    (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit n) (xB (n + 1) - xL n)
  have hterm3 := sum_weighted_lip_le hLip hl2
    (fun i ↦ mul_nonneg (measureMass_nonneg μ i) (sub_nonneg.mpr (γ_mem i).2))
    (fun i ↦ (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (measureMass_nonneg μ i)
      (by linarith [(γ_mem i).1])) (hLip.1 i)).trans (mul_le_maxMassLips μ G i))
    (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit n)
    (ftrlPlusXLeadPrev_mem_strategySpace u isReg η γ yInit n) (xB (n + 1) - xL n)
  have hterm4 : (1 / 2) * minEnergyModulus μ K η *
        (np.jointNorm (xB (n + 1) - xL n) ^ 2 + np.jointNorm (xL n - xB n) ^ 2) ≤
      ∑ i : ι, (measureMass μ i * K i / (2 * η i)) *
        (np.primalNorm i (xB (n + 1) i - xL n i) ^ 2 + np.primalNorm i (xL n i - xB n i) ^ 2) := by
    rw [hl2, hl2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show measureMass μ i * K i / (2 * η i) = (measureMass μ i * K i / η i) / 2 by ring]
    linarith [minEnergyModulus_le μ K η i]
  simp only [PiLp.sub_apply] at hterm2 hterm3; linarith

/-- One-step energy bound for `FTRL+` at a harmonic measure's strategic center (`eq:terms+`). -/
theorem ftrlEnergy_step_le_harmonic (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (yInit : StrategyAmbient A) (n : ℕ) :
    let q := normalizedMeasureVec μ; let xB := ftrlPlusXBase u h η γ yInit
    let xL := ftrlPlusXLead u h η γ yInit; let xLP := ftrlPlusXLeadPrev u h η γ yInit
    ftrlEnergy μ η h q (ftrlPlusYBase u h η γ yInit (n + 1)) -
        ftrlEnergy μ η h q (ftrlPlusYBase u h η γ yInit n) ≤
      (1 / 2) * ((Fintype.card ι : ℝ) * maxMassLips μ G - minEnergyModulus μ K η) *
          np.jointNorm (xL n - xB n) ^ 2 +
        (1 / 2) * (2 * maxMassLips μ G - minEnergyModulus μ K η) *
          np.jointNorm (xB (n + 1) - xL n) ^ 2 +
        (1 / 2) * (Fintype.card ι : ℝ) * maxMassLips μ G * np.jointNorm (xB n - xLP n) ^ 2 := by
  have hb := sum_step_energy_terms_le (μ := μ) hLip hl2 isReg η_pos γ_mem yInit
    (normalizedMeasureVec μ) n; dsimp only at hb ⊢
  rw [(harmonic_mixed_iff u μ).mp hμ _ (ftrlPlusXLead_mem_strategySpace u isReg η γ yInit n),
    zero_add] at hb; exact hb

/-- **Core summability bound (`eq:presum2`, `App-Discrete.tex:285-299`)**: holds for all `G ≥ 0`
(including `maxMassLips μ G = 0`) under `(N + 2) M ≤ m_i K_i / (2 η_i)`. -/
theorem sum_sq_step_diffs_le_min (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) (yInit : StrategyAmbient A) (T : ℕ) :
    let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
    ∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ^ 2 +
      ∑ n ∈ Finset.range (T - 1), np.jointNorm (xB (n + 1) - xL n) ^ 2 ≤
      4 * ftrlEnergy μ η h (normalizedMeasureVec μ) yInit / minEnergyModulus μ K η := by
  dsimp only; let q := normalizedMeasureVec μ; let N : ℝ := Fintype.card ι
  let M : ℝ := maxMassLips μ G; let mMin : ℝ := minEnergyModulus μ K η
  let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
  have hmMin_pos := minEnergyModulus_pos μ (fun i ↦ (isReg i).pos) η_pos
  have hmMin_ge := minEnergyModulus_ge_of_stepSize hstep
  have hM0 := maxMassLips_nonneg μ hLip.1; have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hq := strategySpaceInt_subset_strategySpace A (normalizedMeasureVec_mem_strategySpaceInt μ)
  have hE0 := ftrlEnergy_nonneg μ η_pos isReg hq yInit
  rcases T with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, add_zero]; positivity
  · have hs := Finset.sum_le_sum fun n (_ : n ∈ Finset.range (m + 1)) ↦
      ftrlEnergy_step_le_harmonic hμ hLip hl2 isReg η_pos γ_mem yInit n
    rw [Finset.sum_range_sub (fun k ↦ ftrlEnergy μ η h q (ftrlPlusYBase u h η γ yInit k)),
      ftrlPlusYBase_zero, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    simp only [← Finset.mul_sum] at hs
    rw [Finset.sum_range_succ (fun n ↦ np.jointNorm (xB (n + 1) - xL n) ^ 2) m,
      sum_prev_eq_shifted hl2] at hs
    have hET := ftrlEnergy_nonneg μ η_pos isReg hq (ftrlPlusYBase u h η γ yInit (m + 1))
    have hA0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), np.jointNorm (xL n - xB n) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB0 : 0 ≤ ∑ n ∈ Finset.range m, np.jointNorm (xB (n + 1) - xL n) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hBlast : 0 ≤ np.jointNorm (xB (m + 1) - xL m) ^ 2 := sq_nonneg _
    rw [Nat.succ_sub_one, le_div_iff₀ hmMin_pos]
    nlinarith [show (1 / 2) * (N * M - mMin) ≤ -(mMin / 4) by nlinarith,
      show (1 / 2) * (2 * M - mMin) + (1 / 2) * N * M ≤ -(mMin / 4) by nlinarith,
      show (1 / 2) * (2 * M - mMin) ≤ 0 by nlinarith]

/-- **Summability proposition (`prop:summable`, `eq:summable`, `App-Discrete.tex:129-141`)**:
`∑_{n < T} ‖X_{n+1/2} - X_n‖^2 + ∑_{n < T-1} ‖X_{n+1} - X_{n+1/2}‖^2 ≤ 2 E₀ / ((N+2) M)`. -/
theorem sum_sq_step_diffs_le (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, η i ≤ measureMass μ i * K i /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G)) (yInit : StrategyAmbient A) (T : ℕ) :
    let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
    ∑ n ∈ Finset.range T, np.jointNorm (xL n - xB n) ^ 2 +
      ∑ n ∈ Finset.range (T - 1), np.jointNorm (xB (n + 1) - xL n) ^ 2 ≤
      2 * ftrlEnergy μ η h (normalizedMeasureVec μ) yInit /
        (((Fintype.card ι : ℝ) + 2) * maxMassLips μ G) := by
  have hM_pos := maxMassLips_pos_of_stepSize hLip.1 η_pos hstep
  have hstep' := stepSize_inv_of_le hLip.1 η_pos hstep
  have hmin := sum_sq_step_diffs_le_min hμ hLip hl2 isReg η_pos γ_mem hstep' yInit T
  have hm_ge := minEnergyModulus_ge_of_stepSize hstep'
  have hm_pos := minEnergyModulus_pos μ (fun i ↦ (isReg i).pos) η_pos
  have hE0 := ftrlEnergy_nonneg μ η_pos isReg
    (strategySpaceInt_subset_strategySpace A (normalizedMeasureVec_mem_strategySpaceInt μ)) yInit
  refine hmin.trans ?_; rw [div_le_div_iff₀ hm_pos (by positivity)]; nlinarith

/-- One-step Quasi-Fejer energy inequality for `FTRL+` (`eq:energy-Fejer`). -/
theorem ftrlEnergy_step_le_quasiFejer (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) (yInit : StrategyAmbient A) :
    ∃ err : ℕ → ℝ, (∀ n, 0 ≤ err n) ∧ Summable err ∧
      ∀ n, ftrlEnergy μ η h (normalizedMeasureVec μ) (ftrlPlusYBase u h η γ yInit (n + 1)) ≤
        ftrlEnergy μ η h (normalizedMeasureVec μ) (ftrlPlusYBase u h η γ yInit n) + err n := by
  let xB := ftrlPlusXBase u h η γ yInit; let xL := ftrlPlusXLead u h η γ yInit
  let err : ℕ → ℝ := fun n ↦ (1 / 2) * (Fintype.card ι : ℝ) * maxMassLips μ G *
    np.jointNorm (xB n - ftrlPlusXLeadPrev u h η γ yInit n) ^ 2
  let bound : ℝ := (1 / 2) * (Fintype.card ι : ℝ) * maxMassLips μ G *
    (4 * ftrlEnergy μ η h (normalizedMeasureVec μ) yInit / minEnergyModulus μ K η)
  have hM0 := maxMassLips_nonneg μ hLip.1; have hm_ge := minEnergyModulus_ge_of_stepSize hstep
  refine ⟨err, fun n ↦ by dsimp only [err]; positivity, ?_, fun n ↦ ?_⟩
  · refine summable_of_sum_range_le (c := bound) (fun _ ↦ by dsimp only [err]; positivity)
      fun T ↦ ?_
    rcases T with _ | m
    · have hE0 := ftrlEnergy_nonneg μ η_pos isReg (strategySpaceInt_subset_strategySpace A
        (normalizedMeasureVec_mem_strategySpaceInt μ)) yInit
      have hm_pos := minEnergyModulus_pos μ (fun i ↦ (isReg i).pos) η_pos
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hE0) hm_pos.le)
    · have hb := sum_sq_step_diffs_le_min hμ hLip hl2 isReg η_pos γ_mem hstep yInit (m + 1)
      dsimp only at hb; rw [Nat.succ_sub_one] at hb
      have hA0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), np.jointNorm (xL n - xB n) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      dsimp only [err, bound]; rw [← Finset.mul_sum, sum_prev_eq_shifted hl2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hs := ftrlEnergy_step_le_harmonic hμ hLip hl2 isReg η_pos γ_mem yInit n; dsimp only at hs
    have h1 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith : (1 / 2 : ℝ) *
      ((Fintype.card ι : ℝ) * maxMassLips μ G - minEnergyModulus μ K η) ≤ 0)
      (sq_nonneg (np.jointNorm (xL n - xB n)))
    have h2 := mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith : (1 / 2 : ℝ) * (2 * maxMassLips μ G - minEnergyModulus μ K η) ≤ 0)
      (sq_nonneg (np.jointNorm (xB (n + 1) - xL n)))
    dsimp only [err]; linarith

/-- Summability of `‖X_{n+1/2} - X_n‖^2` under `FTRL+` (`prop:summable`). -/
theorem summable_jointNorm_sq_lead_sub_base (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) (yInit : StrategyAmbient A) :
    Summable fun n : ℕ ↦
      np.jointNorm (ftrlPlusXLead u h η γ yInit n - ftrlPlusXBase u h η γ yInit n) ^ 2 :=
  summable_of_sum_range_le
    (c := 4 * ftrlEnergy μ η h (normalizedMeasureVec μ) yInit / minEnergyModulus μ K η)
    (fun _ ↦ sq_nonneg _) fun T ↦ by
      have hb := sum_sq_step_diffs_le_min hμ hLip hl2 isReg η_pos γ_mem hstep yInit T
      dsimp only at hb
      linarith [Finset.sum_nonneg (s := Finset.range (T - 1)) fun n _ ↦ sq_nonneg
        (np.jointNorm (ftrlPlusXBase u h η γ yInit (n + 1) - ftrlPlusXLead u h η γ yInit n))]

/-- Summability of `‖X_{n+1} - X_{n+1/2}‖^2` under `FTRL+` (`prop:summable`). -/
theorem summable_jointNorm_sq_base_succ_sub_lead (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) (yInit : StrategyAmbient A) :
    Summable fun n : ℕ ↦
      np.jointNorm (ftrlPlusXBase u h η γ yInit (n + 1) - ftrlPlusXLead u h η γ yInit n) ^ 2 :=
  summable_of_sum_range_le
    (c := 4 * ftrlEnergy μ η h (normalizedMeasureVec μ) yInit / minEnergyModulus μ K η)
    (fun _ ↦ sq_nonneg _) fun T ↦ by
      have hb := sum_sq_step_diffs_le_min hμ hLip hl2 isReg η_pos γ_mem hstep yInit (T + 1)
      dsimp only at hb; rw [Nat.succ_sub_one] at hb
      linarith [Finset.sum_nonneg (s := Finset.range (T + 1)) fun n _ ↦
        sq_nonneg (np.jointNorm (ftrlPlusXLead u h η γ yInit n - ftrlPlusXBase u h η γ yInit n))]

/-- `X_{n+1/2} - X_n → 0` as `n → ∞` under `prop:summable`. -/
theorem tendsto_lead_sub_base (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) (yInit : StrategyAmbient A) :
    Tendsto (fun n ↦ ftrlPlusXLead u h η γ yInit n - ftrlPlusXBase u h η γ yInit n)
      atTop (𝓝 0) :=
  tendsto_zero_of_summable_jointNorm_sq
    (summable_jointNorm_sq_lead_sub_base hμ hLip hl2 isReg η_pos γ_mem hstep yInit)

/-- `X_{n+1} - X_{n+1/2} → 0` as `n → ∞` under `prop:summable`. -/
theorem tendsto_base_succ_sub_lead (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i)) (yInit : StrategyAmbient A) :
    Tendsto (fun n ↦ ftrlPlusXBase u h η γ yInit (n + 1) - ftrlPlusXLead u h η γ yInit n)
      atTop (𝓝 0) :=
  tendsto_zero_of_summable_jointNorm_sq
    (summable_jointNorm_sq_base_succ_sub_lead hμ hLip hl2 isReg η_pos γ_mem hstep yInit)

end SummabilityMain

end SummabilityProp

end Papers.arxiv_2412_20203

end

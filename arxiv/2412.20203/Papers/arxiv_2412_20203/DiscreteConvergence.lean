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
public import Papers.arxiv_2412_20203.ContinuousFTRL
public import Papers.arxiv_2412_20203.DiscreteFTRL
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Papers.arxiv_2412_20203.MatchingPennies
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of `FTRL+` to Nash Equilibrium in Harmonic Games (`arXiv:2412.20203v1`)

This module formalizes the equilibrium convergence analysis (`thm:convergence`,
`Body/Algorithms.tex:261-278`, `Appendix/App-Discrete.tex:377-487`) of Legacci, Mertikopoulos,
Papadimitriou, Piliouras, and Pradelski (2024), *"No-regret learning in harmonic games:
Extrapolation in the face of conflicting interests"* (`arXiv:2412.20203v1`), proved under standard
Lean axioms for arbitrary heterogeneous positive learning rates `η : ι → ℝ` and arbitrary dual
initializations `yInit : StrategyAmbient A`.

## Main declarations

- **Step 1 (Quasi-Fejér energy convergence)**: `tendsto_of_quasiFejer`,
  `exists_tendsto_ftrlEnergy_ftrlPlus`.
- **Step 2 (Bounded normalized score differences)**: `bounded_piDiffProd_ftrlPlusYBase`.
- **Step 3 (Shifted subsequence limits)**: `ftrlPlusYBase_add_eq_sum`, `tendsto_ftrlPlus_shift`.
- **Step 4 (Variational characterization of limit points)**: `HasContinuousSubdiffSelection`,
  `hasContinuousSubdiffSelection_def`, `hasContinuousSubdiffSelection_iff`,
  `isStrategyMixedNE_of_subseq_ftrlPlus`.
- **Step 5 (Main convergence theorem `thm:convergence` and regularizers)**:
  `strategySpace_isCompact`, `isClosed_isStrategyMixedNE`,
  `nonempty_isStrategyMixedNE_of_isHarmonicWith`,
  `ftrlPlusXBase_eventually_mem_of_isOpen_nash`, `ftrlPlusXLead_eventually_mem_of_isOpen_nash`,
  `tendsto_infDist_ftrlPlusXBase_nash`, `tendsto_infDist_ftrlPlusXLead_nash`,
  `tendsto_infDist_ftrlPlusXBase_nash_of_stepSize`,
  `tendsto_infDist_ftrlPlusXLead_nash_of_stepSize`,
  `isRegularizer_halfNormSq`, `hasContinuousSubdiffSelection_halfNormSq`,
  `regSubdiffDom_negEntropy_eq_simplexInt`, `hasContinuousSubdiffSelection_negEntropy`,
  `exists_ftrlPlus_convergence_witness`.

## Source correspondence

- `Appendix/App-Discrete.tex:387-408` (Step 1, Combettes Lemma 3.1): `tendsto_of_quasiFejer`,
  `exists_tendsto_ftrlEnergy_ftrlPlus`.
- `Appendix/App-Discrete.tex:410-415` (Step 2): `bounded_piDiffProd_ftrlPlusYBase`.
- `Appendix/App-Discrete.tex:417-447` (Step 3): `ftrlPlusYBase_add_eq_sum`,
  `tendsto_ftrlPlus_shift`.
- `Appendix/App-Discrete.tex:449-486` (Step 4): `HasContinuousSubdiffSelection`,
  `isStrategyMixedNE_of_subseq_ftrlPlus`.
- `Body/Algorithms.tex:261-278` (`thm:convergence` and Euclidean/entropic regularizers):
  `ftrlPlusXBase_eventually_mem_of_isOpen_nash`, `tendsto_infDist_ftrlPlusXBase_nash`,
  `tendsto_infDist_ftrlPlusXLead_nash`, `tendsto_infDist_ftrlPlusXBase_nash_of_stepSize`,
  `hasContinuousSubdiffSelection_halfNormSq`, `hasContinuousSubdiffSelection_negEntropy`,
  `exists_ftrlPlus_convergence_witness`.
-/

public section

noncomputable section

open Finset Function Set Filter Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_20203

section QuasiFejer

/-- Quasi-Fejér convergence lemma (`App-Discrete.tex:387-408`, Combettes Lemma 3.1):
if `E n ≥ 0`, `err n ≥ 0`, `Summable err`, and `E (n + 1) ≤ E n + err n` for all `n`, then
`E` converges to a nonnegative real limit `EInf`. -/
theorem tendsto_of_quasiFejer {E err : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (herr0 : ∀ n, 0 ≤ err n)
    (hs : Summable err) (hstep : ∀ n, E (n + 1) ≤ E n + err n) :
    ∃ EInf : ℝ, 0 ≤ EInf ∧ Tendsto E atTop (𝓝 EInf) := by
  let tail : ℕ → ℝ := fun n ↦ ∑' k, err (k + n)
  let Etilde : ℕ → ℝ := fun n ↦ E n + tail n
  have htail_eq : ∀ n, tail n = err n + tail (n + 1) := fun n ↦ by
    have hsn : Summable fun k ↦ err (k + n) := (summable_nat_add_iff n).mpr hs
    have h0 := hsn.tsum_eq_zero_add
    simpa [tail, Nat.add_assoc, Nat.add_comm 1 n] using h0
  have hanti : Antitone Etilde := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [Etilde]
    linarith [hstep n, htail_eq n]
  have hbdd : BddBelow (Set.range Etilde) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_nonneg (hE0 n) (tsum_nonneg fun k ↦ herr0 (k + n))
  have hlim_tilde : Tendsto Etilde atTop (𝓝 (⨅ n, Etilde n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hsum := hs.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n ↦ (∑' k, err k) - ∑ k ∈ Finset.range n, err k) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, err k)).sub hsum
    refine hsub.congr fun n ↦ ?_
    have hsplit := hs.sum_add_tsum_nat_add n
    dsimp only [tail]
    linarith
  have hlim_E : Tendsto E atTop (𝓝 (⨅ n, Etilde n)) := by
    have h := hlim_tilde.sub htail_zero
    rw [sub_zero] at h
    exact h.congr fun n ↦ by dsimp only [Etilde]; ring
  exact ⟨⨅ n, Etilde n, ge_of_tendsto hlim_E (Eventually.of_forall hE0), hlim_E⟩

end QuasiFejer

section ConvergenceSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {np : DualNormProfile A} {G K : ι → ℝ}
  {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}

/-- Step 1 (`App-Discrete.tex:387-408`): along `FTRL+` in a harmonic game, the Fenchel-coupling
energy relative to the strategic center `normalizedMeasureVec μ` converges to a finite
nonnegative limit. -/
theorem exists_tendsto_ftrlEnergy_ftrlPlus (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit : StrategyAmbient A) :
    ∃ EInf : ℝ, 0 ≤ EInf ∧
      Tendsto (fun n ↦ ftrlEnergy μ η h (normalizedMeasureVec μ)
        (ftrlPlusYBase u h η γ yInit n)) atTop (𝓝 EInf) := by
  obtain ⟨err, herr0, hserr, hqf⟩ :=
    ftrlEnergy_step_le_quasiFejer hμ hLip hl2 isReg η_pos γ_mem hstep yInit
  have hq : normalizedMeasureVec μ ∈ strategySpace A :=
    strategySpaceInt_subset_strategySpace A (normalizedMeasureVec_mem_strategySpaceInt μ)
  exact tendsto_of_quasiFejer
    (fun n ↦ ftrlEnergy_nonneg μ η_pos isReg hq _) herr0 hserr hqf

/-- Step 2 (`App-Discrete.tex:410-415`): the normalized score differences `Π(y_n)` remain bounded
in `DiffSpace A a₀` along `FTRL+`. -/
theorem bounded_piDiffProd_ftrlPlusYBase (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit : StrategyAmbient A) (a₀ : ∀ i, A i) :
    ∃ R : ℝ, ∀ n : ℕ, ‖piDiffProd a₀ (ftrlPlusYBase u h η γ yInit n)‖ ≤ R := by
  let q := normalizedMeasureVec μ
  have hqInt : q ∈ strategySpaceInt A := normalizedMeasureVec_mem_strategySpaceInt μ
  have hq : q ∈ strategySpace A := strategySpaceInt_subset_strategySpace A hqInt
  obtain ⟨EInf, _, hElim⟩ :=
    exists_tendsto_ftrlEnergy_ftrlPlus hμ hLip hl2 isReg η_pos γ_mem hstep yInit
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hElim)
  have hE_le : ∀ n, ftrlEnergy μ η h q (ftrlPlusYBase u h η γ yInit n) ≤ C := fun n ↦ by
    have hn := hC _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn
  let M : ι → ℝ := fun i ↦
    (2 / Finset.univ.inf' ⟨a₀ i, Finset.mem_univ (a₀ i)⟩ (fun c ↦ q i c)) *
      ((C / (measureMass μ i / η i) - h i (q i)) + sSup (h i '' simplexSet (A i)))
  refine ⟨√(∑ p : Σ i, {b : A i // b ≠ a₀ i}, M p.1 ^ 2), fun n ↦ ?_⟩
  have hcoord (p : Σ i, {b : A i // b ≠ a₀ i}) :
      |piDiffProd a₀ (ftrlPlusYBase u h η γ yInit n) p| ≤ M p.1 := by
    rcases p with ⟨i, ⟨b, hb⟩⟩
    have hw_pos : 0 < measureMass μ i / η i := div_pos (measureMass_pos μ i) (η_pos i)
    have hsingle : (measureMass μ i / η i) *
        fenchCoupling (h i) (simplexSet (A i)) (q i) (ftrlPlusYBase u h η γ yInit n i) ≤
        ftrlEnergy μ η h q (ftrlPlusYBase u h η γ yInit n) := by
      rw [ftrlEnergy_def]
      exact Finset.single_le_sum (f := fun j ↦ (measureMass μ j / η j) *
        fenchCoupling (h j) (simplexSet (A j)) (q j) (ftrlPlusYBase u h η γ yInit n j))
        (fun j _ ↦ mul_nonneg (div_nonneg (measureMass_nonneg μ j) (η_pos j).le)
          (fenchCoupling_nonneg (np.isDualPair j) (isReg j) (hq j) _)) (Finset.mem_univ i)
    have hfc : fenchCoupling (h i) (simplexSet (A i)) (q i) (ftrlPlusYBase u h η γ yInit n i) ≤
        C / (measureMass μ i / η i) :=
      (le_div_iff₀ hw_pos).mpr (by linarith [hsingle, hE_le n])
    rw [fenchCoupling_def] at hfc
    rw [piDiffProd_apply]
    exact abs_sub_le_of_conjReg_sub_inner_le (np.isDualPair i) (isReg i) (hqInt i)
      (by linarith) b (a₀ i)
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ ↦ by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2)

omit [Nonempty ι] [∀ i, Nonempty (A i)] in
/-- Step 3 telescoping identity (`App-Discrete.tex:460-463`): `m` steps of `FTRL+` shift
player `i`'s base dual score by `η i • ∑ j < m, v_i(X_{k + j + 1/2})`. -/
theorem ftrlPlusYBase_add_eq_sum (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ)
    (yInit : StrategyAmbient A) (k m : ℕ) (i : ι) :
    ftrlPlusYBase u h η γ yInit (k + m) i =
      ftrlPlusYBase u h η γ yInit k i +
        η i • ∑ j ∈ Finset.range m,
          playerPayoffField u i (ftrlPlusXLead u h η γ yInit (k + j)) :=
  ftrlPlusYBase_add_apply u h η γ yInit k m i

/-- Step 3 (`App-Discrete.tex:417-447`): along any subsequence `φ k → ∞` where base iterates
converge to `xInf`, every fixed shift `φ k + j` of base iterates and leading iterates converges
to `xInf`, and the extrapolation signal converges to `payoffField u xInf`. -/
theorem tendsto_ftrlPlus_shift (hμ : IsHarmonicWith u μ) (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (η_pos : ∀ i, 0 < η i) (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit xInf : StrategyAmbient A) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hxInf : Tendsto (fun k ↦ ftrlPlusXBase u h η γ yInit (φ k)) atTop (𝓝 xInf)) (j : ℕ) :
    Tendsto (fun k ↦ ftrlPlusXBase u h η γ yInit (φ k + j)) atTop (𝓝 xInf) ∧
      Tendsto (fun k ↦ ftrlPlusXLead u h η γ yInit (φ k + j)) atTop (𝓝 xInf) ∧
      Tendsto (fun k ↦ ftrlPlusSignal u h η γ yInit (φ k + j)) atTop
        (𝓝 (payoffField u xInf)) := by
  let xB := ftrlPlusXBase u h η γ yInit
  let xL := ftrlPlusXLead u h η γ yInit
  let xLP := ftrlPlusXLeadPrev u h η γ yInit
  have hLB : Tendsto (fun n ↦ xL n - xB n) atTop (𝓝 0) :=
    tendsto_lead_sub_base hμ hLip hl2 isReg η_pos γ_mem hstep yInit
  have hBL : Tendsto (fun n ↦ xB (n + 1) - xL n) atTop (𝓝 0) :=
    tendsto_base_succ_sub_lead hμ hLip hl2 isReg η_pos γ_mem hstep yInit
  have hshift_top (m : ℕ) : Tendsto (fun k ↦ φ k + m) atTop atTop :=
    (tendsto_add_atTop_nat m).comp hφ
  have hBaseLead : ∀ m : ℕ,
      Tendsto (fun k ↦ xB (φ k + m)) atTop (𝓝 xInf) ∧
        Tendsto (fun k ↦ xL (φ k + m)) atTop (𝓝 xInf) := by
    intro m
    induction m with
    | zero =>
      have hB0 : Tendsto (fun k ↦ xB (φ k + 0)) atTop (𝓝 xInf) := by simpa using hxInf
      have hL0 : Tendsto (fun k ↦ xL (φ k + 0)) atTop (𝓝 xInf) := by
        have h := hB0.add (hLB.comp (hshift_top 0))
        rw [add_zero] at h
        exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; abel
      exact ⟨hB0, hL0⟩
    | succ m ih =>
      have hB1 : Tendsto (fun k ↦ xB (φ k + (m + 1))) atTop (𝓝 xInf) := by
        have h := ih.2.add (hBL.comp (hshift_top m))
        rw [add_zero] at h
        exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [← Nat.add_assoc]; abel
      have hL1 : Tendsto (fun k ↦ xL (φ k + (m + 1))) atTop (𝓝 xInf) := by
        have h := hB1.add (hLB.comp (hshift_top (m + 1)))
        rw [add_zero] at h
        exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; abel
      exact ⟨hB1, hL1⟩
  have hPrev : Tendsto (fun k ↦ xLP (φ k + j)) atTop (𝓝 xInf) := by
    cases j with
    | zero =>
      have hsub_top : Tendsto (fun k ↦ φ k - 1) atTop atTop :=
        (tendsto_sub_atTop_nat 1).comp hφ
      have hsub : Tendsto (fun k ↦ xB (φ k) - (xB (φ k - 1 + 1) - xL (φ k - 1)))
          atTop (𝓝 xInf) := by
        simpa [sub_zero] using hxInf.sub (hBL.comp hsub_top)
      refine hsub.congr' ?_
      filter_upwards [hφ.eventually_ge_atTop 1] with k hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_zero, xLP, xL, xB, hm, Nat.add_sub_cancel, ftrlPlusXLeadPrev_succ]
      abel
    | succ m =>
      have hm := (hBaseLead m).2
      refine hm.congr fun k ↦ ?_
      simp [xLP, xL, ← Nat.add_assoc]
  have hSig : Tendsto (fun k ↦ ftrlPlusSignal u h η γ yInit (φ k + j))
      atTop (𝓝 (payoffField u xInf)) := by
    have hcoord : ∀ i : ι, Tendsto (fun k ↦ ftrlPlusSignal u h η γ yInit (φ k + j) i)
        atTop (𝓝 (playerPayoffField u i xInf)) := fun i ↦ by
      have hvB := ((continuous_playerPayoffField u i).tendsto xInf).comp (hBaseLead j).1
      have hvP := ((continuous_playerPayoffField u i).tendsto xInf).comp hPrev
      have hcomb := (hvB.const_smul (γ i)).add (hvP.const_smul (1 - γ i))
      have heq : γ i • playerPayoffField u i xInf + (1 - γ i) • playerPayoffField u i xInf =
          playerPayoffField u i xInf := by
        rw [← add_smul, add_sub_cancel, one_smul]
      rw [heq] at hcomb
      exact hcomb.congr fun k ↦ by simp [ftrlPlusSignal_apply, xB, xLP]
    have hpi : Tendsto (fun k ↦ WithLp.toLp 2 fun i ↦ ftrlPlusSignal u h η γ yInit (φ k + j) i)
        atTop (𝓝 (WithLp.toLp 2 fun i ↦ playerPayoffField u i xInf)) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
    exact hpi.congr fun k ↦ by ext i a; rfl
  exact ⟨(hBaseLead j).1, (hBaseLead j).2, hSig⟩

end ConvergenceSteps

section SubdiffSelectionAndLimitNE

/-- Profile-level continuous subdifferential selection hypothesis (`Body/Algorithms.tex:261-269`,
`App-Mirror.tex:166-175`): each player's regularizer `h i` admits a selection `gradH` of
`regSubdiff (h i) (simplexSet (A i))` that is continuous on
`regSubdiffDom (h i) (simplexSet (A i))`. -/
def HasContinuousSubdiffSelection {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) : Prop :=
  ∀ i, ∃ gradH : EuclideanSpace ℝ (A i) → EuclideanSpace ℝ (A i),
    (∀ z ∈ regSubdiffDom (h i) (simplexSet (A i)),
      gradH z ∈ regSubdiff (h i) (simplexSet (A i)) z) ∧
    ContinuousOn gradH (regSubdiffDom (h i) (simplexSet (A i)))

/-- Unfolding formula for `HasContinuousSubdiffSelection`. -/
theorem hasContinuousSubdiffSelection_def {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) :
    HasContinuousSubdiffSelection h =
      (∀ i, ∃ gradH : EuclideanSpace ℝ (A i) → EuclideanSpace ℝ (A i),
        (∀ z ∈ regSubdiffDom (h i) (simplexSet (A i)),
          gradH z ∈ regSubdiff (h i) (simplexSet (A i)) z) ∧
        ContinuousOn gradH (regSubdiffDom (h i) (simplexSet (A i)))) := by
  rfl

/-- Logical characterization of `HasContinuousSubdiffSelection`. -/
theorem hasContinuousSubdiffSelection_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} :
    HasContinuousSubdiffSelection h ↔
      ∀ i, ∃ gradH : EuclideanSpace ℝ (A i) → EuclideanSpace ℝ (A i),
        (∀ z ∈ regSubdiffDom (h i) (simplexSet (A i)),
          gradH z ∈ regSubdiff (h i) (simplexSet (A i)) z) ∧
        ContinuousOn gradH (regSubdiffDom (h i) (simplexSet (A i))) := by
  rfl

private lemma inner_coeDiff_piDiffProd_sub {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (y : StrategyAmbient A) (i : ι)
    {q₁ q₂ : EuclideanSpace ℝ (A i)} (hq₁ : q₁ ∈ simplexSet (A i)) (hq₂ : q₂ ∈ simplexSet (A i)) :
    ⟪coeDiff a₀ (piDiffProd a₀ y) i, q₁ - q₂⟫_ℝ = ⟪y i, q₁ - q₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    coeDiff_piDiffProd_eq_add_const]
  have hsub : ∑ a : A i, (q₁ a - q₂ a) * (y i a - y i (a₀ i)) =
      ∑ a : A i, (q₁ a - q₂ a) * y i a - (∑ a : A i, (q₁ a - q₂ a)) * y i (a₀ i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsub, Finset.sum_sub_distrib, hq₁.2, hq₂.2, sub_self, zero_mul, sub_zero]

section LimitPointNE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {np : DualNormProfile A} {G K : ι → ℝ}
  {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}

/-- Step 4 (`App-Discrete.tex:449-486`): every subsequential limit point `xInf` of `ftrlPlusXBase`
in a harmonic game is a mixed Nash equilibrium `IsStrategyMixedNE u xInf`, for arbitrary
heterogeneous positive learning rates `η` and arbitrary initialization `yInit`. -/
theorem isStrategyMixedNE_of_subseq_ftrlPlus (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit xInf : StrategyAmbient A) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hxInf : Tendsto (fun k ↦ ftrlPlusXBase u h η γ yInit (φ k)) atTop (𝓝 xInf)) :
    IsStrategyMixedNE u xInf := by
  let a₀ : ∀ i, A i := fun i ↦ Classical.arbitrary (A i)
  let hr : IsRegularizerProfile h := isRegularizerProfile_of_dualNormProfile np K isReg
  let yB := ftrlPlusYBase u h η γ yInit
  let xB := ftrlPlusXBase u h η γ yInit
  let xL := ftrlPlusXLead u h η γ yInit
  obtain ⟨R, hR⟩ :=
    bounded_piDiffProd_ftrlPlusYBase hμ hLip hl2 isReg η_pos γ_mem hstep yInit a₀
  have hmem_ball : ∀ k, piDiffProd a₀ (yB (φ k)) ∈ Metric.closedBall (0 : DiffSpace A a₀) R :=
    fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR (φ k)
  obtain ⟨zInf, _, r, hr_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : DiffSpace A a₀) R).tendsto_subseq hmem_ball
  let ψ : ℕ → ℕ := φ ∘ r
  have hψ_top : Tendsto ψ atTop atTop := hφ.comp hr_mono.tendsto_atTop
  have hxψ : Tendsto (fun k ↦ xB (ψ k)) atTop (𝓝 xInf) := hxInf.comp hr_mono.tendsto_atTop
  have hxB_eq : ∀ k, xB (ψ k) = effMirrorProd h a₀ (piDiffProd a₀ (yB (ψ k))) := fun k ↦ by
    rw [effMirrorProd_piDiffProd a₀ hr]; rfl
  have hx_eff : Tendsto (fun k ↦ xB (ψ k)) atTop (𝓝 (effMirrorProd h a₀ zInf)) :=
    (((continuous_effMirrorProd a₀ hr).tendsto zInf).comp hz_lim).congr fun k ↦ (hxB_eq k).symm
  have hxInf_eq : xInf = effMirrorProd h a₀ zInf := tendsto_nhds_unique hxψ hx_eff
  have hxInf_mem : xInf ∈ strategySpace A := by
    rw [hxInf_eq]; exact effMirrorProd_mem_strategySpace a₀ hr zInf
  rw [isStrategyMixedNE_iff_vi]
  refine ⟨hxInf_mem, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [PiLp.sub_apply, payoffField_apply]
  have hxInf_dom : xInf i ∈ regSubdiffDom (h i) (simplexSet (A i)) := by
    rw [← range_mirrorMap_eq_dom_regSubdiff (np.isDualPair i) (isReg i), hxInf_eq,
      effMirrorProd_apply]
    exact ⟨coeDiff a₀ zInf i, rfl⟩
  obtain ⟨gradH, hgrad_mem, hgrad_cont⟩ := (hasContinuousSubdiffSelection_iff.mp hsel) i
  have hbound : ∀ m : ℕ,
      η i * (m : ℝ) * ⟪playerPayoffField u i xInf, y i - xInf i⟫_ℝ ≤
        ⟪gradH (xInf i) - coeDiff a₀ zInf i, y i - xInf i⟫_ℝ := by
    intro m
    have hstep_k : ∀ k : ℕ,
        ⟪η i • ∑ j ∈ Finset.range m, playerPayoffField u i (xL (ψ k + j)),
          y i - xB (ψ k + m) i⟫_ℝ ≤
        ⟪gradH (xB (ψ k + m) i) - coeDiff a₀ (piDiffProd a₀ (yB (ψ k))) i,
          y i - xB (ψ k + m) i⟫_ℝ := fun k ↦ by
      have hvar := inner_sub_le_subsel_sub (np.isDualPair i) (isReg i) hgrad_mem hgrad_cont
        (yB (ψ k) i) (yB (ψ k + m) i) (hy i)
      have hxm : mirrorMap (h i) (simplexSet (A i)) (yB (ψ k + m) i) = xB (ψ k + m) i := rfl
      rw [hxm] at hvar
      have hdiff : yB (ψ k + m) i - yB (ψ k) i =
          η i • ∑ j ∈ Finset.range m, playerPayoffField u i (xL (ψ k + j)) := by
        have hadd := ftrlPlusYBase_add_eq_sum u h η γ yInit (ψ k) m i
        change yB (ψ k + m) i = yB (ψ k) i + _ at hadd
        rw [hadd, add_sub_cancel_left]
      rw [hdiff] at hvar
      have hinner_eq : ⟪gradH (xB (ψ k + m) i) - yB (ψ k) i, y i - xB (ψ k + m) i⟫_ℝ =
          ⟪gradH (xB (ψ k + m) i) - coeDiff a₀ (piDiffProd a₀ (yB (ψ k))) i,
            y i - xB (ψ k + m) i⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left,
          inner_coeDiff_piDiffProd_sub a₀ (yB (ψ k)) i (hy i)
            (ftrlPlusXBase_mem_strategySpace u isReg η γ yInit (ψ k + m) i)]
      rwa [hinner_eq] at hvar
    have hshift_m :=
      tendsto_ftrlPlus_shift hμ hLip hl2 isReg η_pos γ_mem hstep yInit xInf hψ_top hxψ m
    have hxBm : Tendsto (fun k ↦ xB (ψ k + m) i) atTop (𝓝 (xInf i)) :=
      ((PiLp.continuous_apply 2 _ i).tendsto xInf).comp hshift_m.1
    have hsum_lim : Tendsto (fun k ↦ η i • ∑ j ∈ Finset.range m,
          playerPayoffField u i (xL (ψ k + j)))
        atTop (𝓝 (η i • ((m : ℝ) • playerPayoffField u i xInf))) := by
      have hs : ∀ n : ℕ, Tendsto (fun k ↦ ∑ j ∈ Finset.range n,
            playerPayoffField u i (xL (ψ k + j)))
          atTop (𝓝 ((n : ℝ) • playerPayoffField u i xInf)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hterm : Tendsto (fun k ↦ playerPayoffField u i (xL (ψ k + n)))
              atTop (𝓝 (playerPayoffField u i xInf)) :=
            ((continuous_playerPayoffField u i).tendsto xInf).comp
              (tendsto_ftrlPlus_shift hμ hLip hl2 isReg η_pos γ_mem hstep yInit xInf
                hψ_top hxψ n).2.1
          have hadd := ih.add hterm
          rw [show (n : ℝ) • playerPayoffField u i xInf + playerPayoffField u i xInf =
              ((n + 1 : ℕ) : ℝ) • playerPayoffField u i xInf by push_cast; module] at hadd
          exact hadd.congr fun k ↦ (Finset.sum_range_succ _ n).symm
      exact (hs m).const_smul (η i)
    have hlhs_lim : Tendsto (fun k ↦
          ⟪η i • ∑ j ∈ Finset.range m, playerPayoffField u i (xL (ψ k + j)),
            y i - xB (ψ k + m) i⟫_ℝ)
        atTop (𝓝 (η i * (m : ℝ) * ⟪playerPayoffField u i xInf, y i - xInf i⟫_ℝ)) := by
      have h1 := hsum_lim.inner (𝕜 := ℝ) ((tendsto_const_nhds (x := y i)).sub hxBm)
      simpa [inner_smul_left, mul_assoc] using h1
    have hxBm_within : Tendsto (fun k ↦ xB (ψ k + m) i) atTop
        (𝓝[regSubdiffDom (h i) (simplexSet (A i))] (xInf i)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxBm
        (Eventually.of_forall fun k ↦ by
          rw [← range_mirrorMap_eq_dom_regSubdiff (np.isDualPair i) (isReg i)]
          exact ⟨yB (ψ k + m) i, rfl⟩)
    have hgrad_lim : Tendsto (fun k ↦ gradH (xB (ψ k + m) i)) atTop (𝓝 (gradH (xInf i))) :=
      (hgrad_cont (xInf i) hxInf_dom).tendsto.comp hxBm_within
    have hcoe_lim : Tendsto (fun k ↦ coeDiff a₀ (piDiffProd a₀ (yB (ψ k))) i)
        atTop (𝓝 (coeDiff a₀ zInf i)) :=
      (((PiLp.continuous_apply 2 _ i).comp (coeDiff a₀).continuous).tendsto zInf).comp hz_lim
    have hrhs_lim : Tendsto (fun k ↦
          ⟪gradH (xB (ψ k + m) i) - coeDiff a₀ (piDiffProd a₀ (yB (ψ k))) i,
            y i - xB (ψ k + m) i⟫_ℝ)
        atTop (𝓝 ⟪gradH (xInf i) - coeDiff a₀ zInf i, y i - xInf i⟫_ℝ) :=
      (hgrad_lim.sub hcoe_lim).inner (tendsto_const_nhds.sub hxBm)
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep_k)
  by_contra hnot
  push Not at hnot
  have hpos : 0 < η i * ⟪playerPayoffField u i xInf, y i - xInf i⟫_ℝ :=
    mul_pos (η_pos i) hnot
  obtain ⟨m, hm⟩ := exists_nat_gt
    (⟪gradH (xInf i) - coeDiff a₀ zInf i, y i - xInf i⟫_ℝ /
      (η i * ⟪playerPayoffField u i xInf, y i - xInf i⟫_ℝ))
  have hlt : ⟪gradH (xInf i) - coeDiff a₀ zInf i, y i - xInf i⟫_ℝ <
      η i * (m : ℝ) * ⟪playerPayoffField u i xInf, y i - xInf i⟫_ℝ := by
    have hmul := (div_lt_iff₀ hpos).mp hm
    linarith
  linarith [hbound m]

end LimitPointNE

end SubdiffSelectionAndLimitNE

section MainConvergenceTheorem

section TopologyOfNash

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

omit [Fintype ι] in
/-- The joint mixed strategy space `strategySpace A` is compact. -/
theorem strategySpace_isCompact : IsCompact (strategySpace A) := by
  have heq : strategySpace A =
      (WithLp.toLp 2) '' Set.univ.pi (fun i : ι ↦ simplexSet (A i)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ simplexSet_isCompact (A i)).image (PiLp.continuous_toLp 2 _)

/-- The set of mixed Nash equilibria `{x | IsStrategyMixedNE u x}` is closed in
`StrategyAmbient A`. -/
theorem isClosed_isStrategyMixedNE [DecidableEq ι]
    (u : ι → (∀ j, A j) → ℝ) :
    IsClosed {x : StrategyAmbient A | IsStrategyMixedNE u x} := by
  classical
  have heq : {x : StrategyAmbient A | IsStrategyMixedNE u x} =
      strategySpace A ∩ ⋂ y ∈ strategySpace A,
        {x : StrategyAmbient A | ⟪payoffField u x, y - x⟫_ℝ ≤ 0} := by
    ext x
    simp [isStrategyMixedNE_iff_vi]
  rw [heq]
  refine (strategySpace_isCompact (A := A)).isClosed.inter
    (isClosed_biInter fun y _ ↦ isClosed_le ?_ continuous_const)
  exact (continuous_payoffField u).inner (continuous_const.sub continuous_id)

/-- Every `μ`-harmonic game with nonempty finite action sets has a nonempty mixed Nash equilibrium
set (witnessed by `normalizedMeasureVec μ`). -/
theorem nonempty_isStrategyMixedNE_of_isHarmonicWith [DecidableEq ι] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} (hμ : IsHarmonicWith u μ) :
    ({x : StrategyAmbient A | IsStrategyMixedNE u x}).Nonempty :=
  ⟨normalizedMeasureVec μ, hμ.normalizedMeasureVec_isStrategyMixedNE⟩

end TopologyOfNash

section ConvergenceMain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {np : DualNormProfile A} {G K : ι → ℝ}
  {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {η γ : ι → ℝ}

/-- **Theorem `thm:convergence` (open-neighborhood form for base iterates,
`Body/Algorithms.tex:272-278`)**: every open neighborhood `U` of the mixed Nash equilibrium set
eventually contains `ftrlPlusXBase u h η γ yInit n`. -/
theorem ftrlPlusXBase_eventually_mem_of_isOpen_nash (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit : StrategyAmbient A) {U : Set (StrategyAmbient A)} (hU_open : IsOpen U)
    (hU_sub : {x : StrategyAmbient A | IsStrategyMixedNE u x} ⊆ U) :
    ∀ᶠ n in atTop, ftrlPlusXBase u h η γ yInit n ∈ U := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ftrlPlusXBase u h η γ yInit n ∉ U := by
    rwa [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_notMem⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hmem : ∀ k, ftrlPlusXBase u h η γ yInit (φ k) ∈ strategySpace A := fun k ↦
    ftrlPlusXBase_mem_strategySpace u isReg η γ yInit (φ k)
  obtain ⟨xInf, _, r, hr_mono, hx_lim⟩ :=
    (strategySpace_isCompact (A := A)).tendsto_subseq hmem
  have hne : IsStrategyMixedNE u xInf :=
    isStrategyMixedNE_of_subseq_ftrlPlus hμ hLip hl2 isReg hsel η_pos γ_mem hstep yInit xInf
      (hφ_mono.comp hr_mono).tendsto_atTop hx_lim
  have hev : ∀ᶠ k in atTop, ftrlPlusXBase u h η γ yInit (φ (r k)) ∈ U :=
    hx_lim.eventually (hU_open.mem_nhds (hU_sub hne))
  obtain ⟨k, hk⟩ := hev.exists
  exact hφ_notMem (r k) hk

/-- **Theorem `thm:convergence` (open-neighborhood form for leading iterates,
`Body/Algorithms.tex:272-278`)**: every open neighborhood `U` of the mixed Nash equilibrium set
eventually contains `ftrlPlusXLead u h η γ yInit n`. -/
theorem ftrlPlusXLead_eventually_mem_of_isOpen_nash (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit : StrategyAmbient A) {U : Set (StrategyAmbient A)} (hU_open : IsOpen U)
    (hU_sub : {x : StrategyAmbient A | IsStrategyMixedNE u x} ⊆ U) :
    ∀ᶠ n in atTop, ftrlPlusXLead u h η γ yInit n ∈ U := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ftrlPlusXLead u h η γ yInit n ∉ U := by
    rwa [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_notMem⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hmem : ∀ k, ftrlPlusXBase u h η γ yInit (φ k) ∈ strategySpace A := fun k ↦
    ftrlPlusXBase_mem_strategySpace u isReg η γ yInit (φ k)
  obtain ⟨xInf, _, r, hr_mono, hx_lim⟩ :=
    (strategySpace_isCompact (A := A)).tendsto_subseq hmem
  have hψ_top : Tendsto (φ ∘ r) atTop atTop := (hφ_mono.comp hr_mono).tendsto_atTop
  have hne : IsStrategyMixedNE u xInf :=
    isStrategyMixedNE_of_subseq_ftrlPlus hμ hLip hl2 isReg hsel η_pos γ_mem hstep yInit xInf
      hψ_top hx_lim
  have hlead_lim : Tendsto (fun k ↦ ftrlPlusXLead u h η γ yInit (φ (r k))) atTop (𝓝 xInf) := by
    simpa using (tendsto_ftrlPlus_shift hμ hLip hl2 isReg η_pos γ_mem hstep yInit xInf hψ_top
      hx_lim 0).2.1
  have hev : ∀ᶠ k in atTop, ftrlPlusXLead u h η γ yInit (φ (r k)) ∈ U :=
    hlead_lim.eventually (hU_open.mem_nhds (hU_sub hne))
  obtain ⟨k, hk⟩ := hev.exists
  exact hφ_notMem (r k) hk

/-- **Theorem `thm:convergence` (metric distance form for base iterates,
`Body/Algorithms.tex:272-278`)**: `Metric.infDist (ftrlPlusXBase ... n)` to the set of mixed
Nash equilibria `{x | IsStrategyMixedNE u x}` converges to `0` as `n → ∞`. -/
theorem tendsto_infDist_ftrlPlusXBase_nash (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit : StrategyAmbient A) :
    Tendsto (fun n ↦ Metric.infDist (ftrlPlusXBase u h η γ yInit n)
      {x : StrategyAmbient A | IsStrategyMixedNE u x}) atTop (𝓝 0) := by
  let S : Set (StrategyAmbient A) := {x | IsStrategyMixedNE u x}
  rw [Metric.tendsto_atTop]
  intro ε hε
  let U : Set (StrategyAmbient A) := {y | Metric.infDist y S < ε}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt S) continuous_const
  have hU_sub : S ⊆ U := fun x hx ↦ by
    change Metric.infDist x S < ε
    rwa [Metric.infDist_zero_of_mem hx]
  have hev := ftrlPlusXBase_eventually_mem_of_isOpen_nash hμ hLip hl2 isReg hsel η_pos γ_mem
    hstep yInit hU_open hU_sub
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hN n hn

/-- **Theorem `thm:convergence` (metric distance form for leading iterates,
`Body/Algorithms.tex:272-278`)**: `Metric.infDist (ftrlPlusXLead ... n)` to the set of mixed
Nash equilibria `{x | IsStrategyMixedNE u x}` converges to `0` as `n → ∞`. -/
theorem tendsto_infDist_ftrlPlusXLead_nash (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G ≤
      measureMass μ i * K i / (2 * η i))
    (yInit : StrategyAmbient A) :
    Tendsto (fun n ↦ Metric.infDist (ftrlPlusXLead u h η γ yInit n)
      {x : StrategyAmbient A | IsStrategyMixedNE u x}) atTop (𝓝 0) := by
  let S : Set (StrategyAmbient A) := {x | IsStrategyMixedNE u x}
  have hB := tendsto_infDist_ftrlPlusXBase_nash hμ hLip hl2 isReg hsel η_pos γ_mem hstep yInit
  have hdiff : Tendsto (fun n ↦
      ‖ftrlPlusXLead u h η γ yInit n - ftrlPlusXBase u h η γ yInit n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_lead_sub_base hμ hLip hl2 isReg η_pos γ_mem hstep yInit)
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_)
    (by simpa [add_zero] using hB.add hdiff)
  have hle := Metric.infDist_le_infDist_add_dist (x := ftrlPlusXLead u h η γ yInit n)
    (y := ftrlPlusXBase u h η γ yInit n) (s := S)
  rwa [dist_eq_norm] at hle

/-- **Theorem `thm:convergence` (paper step-size signature for base iterates,
`Body/Algorithms.tex:272-278`)**: under
`η i ≤ measureMass μ i * K i / (2 * (N + 2) * maxMassLips μ G)`, `ftrlPlusXBase` converges to the
mixed Nash equilibrium set. -/
theorem tendsto_infDist_ftrlPlusXBase_nash_of_stepSize (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, η i ≤ measureMass μ i * K i /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G))
    (yInit : StrategyAmbient A) :
    Tendsto (fun n ↦ Metric.infDist (ftrlPlusXBase u h η γ yInit n)
      {x : StrategyAmbient A | IsStrategyMixedNE u x}) atTop (𝓝 0) :=
  tendsto_infDist_ftrlPlusXBase_nash hμ hLip hl2 isReg hsel η_pos γ_mem
    (stepSize_inv_of_le hLip.1 η_pos hstep) yInit

/-- **Theorem `thm:convergence` (paper step-size signature for leading iterates,
`Body/Algorithms.tex:272-278`)**: under
`η i ≤ measureMass μ i * K i / (2 * (N + 2) * maxMassLips μ G)`, `ftrlPlusXLead` converges to the
mixed Nash equilibrium set. -/
theorem tendsto_infDist_ftrlPlusXLead_nash_of_stepSize (hμ : IsHarmonicWith u μ)
    (hLip : HasPayoffLipschitz u np G)
    (hl2 : ∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2)
    (isReg : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i))
    (hsel : HasContinuousSubdiffSelection h) (η_pos : ∀ i, 0 < η i)
    (γ_mem : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ i, η i ≤ measureMass μ i * K i /
      (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G))
    (yInit : StrategyAmbient A) :
    Tendsto (fun n ↦ Metric.infDist (ftrlPlusXLead u h η γ yInit n)
      {x : StrategyAmbient A | IsStrategyMixedNE u x}) atTop (𝓝 0) :=
  tendsto_infDist_ftrlPlusXLead_nash hμ hLip hl2 isReg hsel η_pos γ_mem
    (stepSize_inv_of_le hLip.1 η_pos hstep) yInit

end ConvergenceMain

end MainConvergenceTheorem

section PrototypicalRegularizersAndWitness

/-- The Euclidean regularizer `x ↦ (1 / 2) * ‖x‖ ^ 2` is a `1`-strongly convex regularizer on
`simplexSet α` with respect to the Euclidean norm (`Body/Algorithms.tex:269`). -/
theorem isRegularizer_halfNormSq (α : Type*) [Fintype α] [Nonempty α] :
    IsRegularizer (simplexSet α) norm 1 (fun x : EuclideanSpace ℝ α ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨simplexSet_nonempty α, simplexSet_isClosed α, simplexSet_convex α,
    by fun_prop, one_pos, ?_⟩
  rw [TauCeti.isStronglyConvexWrt_norm_iff, strongConvexOn_iff_convex]
  have hzero : (fun x : EuclideanSpace ℝ α ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) =
      fun _ ↦ 0 := by ext x; ring
  rw [hzero]
  exact convexOn_const 0 (simplexSet_convex α)

/-- The Euclidean regularizer `h i x = (1 / 2) * ‖x‖ ^ 2` satisfies
`HasContinuousSubdiffSelection` via the identity selection `gradH x = x`
(`Body/Algorithms.tex:269`). -/
theorem hasContinuousSubdiffSelection_halfNormSq {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] :
    HasContinuousSubdiffSelection
      (fun i (x : EuclideanSpace ℝ (A i)) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [hasContinuousSubdiffSelection_iff]
  intro i
  refine ⟨fun x ↦ x, fun z hz ↦ ?_, continuous_id.continuousOn⟩
  rw [mem_regSubdiff_iff _ (regSubdiffDom_subset _ _ hz)]
  intro x' _
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x' - z‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at hsq
  dsimp only
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x' z]
  linarith

/-- The subdifferentiability domain of negative Shannon entropy on `simplexSet α` equals the
relative interior `simplexInt α` (`Body/Algorithms.tex:269`, `App-Mirror.tex:135`). -/
theorem regSubdiffDom_negEntropy_eq_simplexInt (α : Type*) [Fintype α] [Nonempty α] :
    regSubdiffDom (negEntropyVec (α := α)) (simplexSet α) = simplexInt α := by
  rw [← range_mirrorMap_eq_dom_regSubdiff (isDualNormPair_l1_lInf α)
    (isRegularizer_negEntropy α)]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [mirrorMap_negEntropy_eq_logitMap]
    have hsm := (Finset.isSimplexWeightOn_iff).mp
      (Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty (α := α)) y.ofLp)
    exact ⟨⟨fun a ↦ hsm.1 a (Finset.mem_univ a), hsm.2⟩,
      fun a ↦ Finset.softmax_pos (Finset.univ_nonempty (α := α)) y.ofLp a⟩
  · intro hx
    refine ⟨WithLp.toLp 2 (fun a ↦ Real.log (x a)), ?_⟩
    rw [mirrorMap_negEntropy_eq_logitMap]
    ext a
    rw [logitMap_apply, Finset.softmax_apply]
    have hexp : ∀ b : α, Real.exp (Real.log (x b)) = x b := fun b ↦ Real.exp_log (hx.2 b)
    change Real.exp (Real.log (x a)) / ∑ b : α, Real.exp (Real.log (x b)) = x a
    simp_rw [hexp]
    rw [hx.1.2, div_one]

/-- The entropic regularizer `h i x = negEntropyVec x` satisfies `HasContinuousSubdiffSelection`
via `gradH x = (log (x a) + 1)_a` on `regSubdiffDom negEntropyVec (simplexSet (A i)) =
simplexInt (A i)` (`Body/Algorithms.tex:269`). -/
theorem hasContinuousSubdiffSelection_negEntropy {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    HasContinuousSubdiffSelection (fun i ↦ negEntropyVec (α := A i)) := by
  rw [hasContinuousSubdiffSelection_iff]
  intro i
  refine ⟨fun x ↦ WithLp.toLp 2 fun a ↦ Real.log (x a) + 1, fun z hz ↦ ?_, ?_⟩
  · rw [regSubdiffDom_negEntropy_eq_simplexInt] at hz
    rw [← mirrorMap_eq_iff_mem_regSubdiff (isDualNormPair_l1_lInf (A i))
      (isRegularizer_negEntropy (A i)), mirrorMap_negEntropy_eq_logitMap]
    ext a
    rw [logitMap_apply, Finset.softmax_apply]
    have hexp : ∀ b : A i, Real.exp (Real.log (z b) + 1) = z b * Real.exp 1 := fun b ↦ by
      rw [Real.exp_add, Real.exp_log (hz.2 b)]
    change z a = Real.exp (Real.log (z a) + 1) / ∑ b : A i, Real.exp (Real.log (z b) + 1)
    simp_rw [hexp]
    rw [← Finset.sum_mul, hz.1.2, one_mul, mul_div_cancel_right₀ _ (Real.exp_pos 1).ne']
  · rw [regSubdiffDom_negEntropy_eq_simplexInt]
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr fun a ↦ ?_)
      (fun _ _ ↦ Set.mem_univ _)
    intro z hz
    have hlog : ContinuousAt Real.log (z a) := Real.continuousAt_log (hz.2 a).ne'
    have hcoord : ContinuousAt (fun x : EuclideanSpace ℝ (A i) ↦ Real.log (x a) + 1) z :=
      (ContinuousAt.comp (g := Real.log) (f := fun x : EuclideanSpace ℝ (A i) ↦ x a) hlog
        (PiLp.continuous_apply 2 _ a).continuousAt).add continuousAt_const
    exact hcoord.continuousWithinAt

private lemma mp_norm_sub_sq_coord_witness {x y : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)}
    (hx : x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2))
    (hy : y ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2)) (j : Fin 2) :
    2 * (y j 0 - x j 0) ^ 2 ≤ ‖y - x‖ ^ 2 := by
  have hj : ‖y j - x j‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    simpa [PiLp.sub_apply] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (y - x) j) 2
  have hj1 : y j 0 + y j 1 = 1 := by simpa [Fin.sum_univ_two] using (hy j).2
  have hx1 : x j 0 + x j 1 = 1 := by simpa [Fin.sum_univ_two] using (hx j).2
  have hjsq : ‖y j - x j‖ ^ 2 = (y j 0 - x j 0) ^ 2 + (y j 1 - x j 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hjsq, show y j 1 - x j 1 = -(y j 0 - x j 0) by linarith] at hj
  linarith

private lemma hasPayoffLipschitz_matchingPennies_euclid :
    HasPayoffLipschitz GameTheory.matchingPenniesPayoff
      (dualNormProfileEuclidean (fun _ : Fin 2 ↦ Fin 2)) (fun _ ↦ 2) := by
  refine ⟨fun _ ↦ by norm_num, fun i x hx y hy ↦ ?_⟩
  change ‖playerPayoffField GameTheory.matchingPenniesPayoff i y -
      playerPayoffField GameTheory.matchingPenniesPayoff i x‖ ≤ 2 * ‖y - x‖
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  conv_lhs =>
    rw [eq_mpMixedProfile_of_mem_strategySpace hx, eq_mpMixedProfile_of_mem_strategySpace hy]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      playerPayoffField_matchingPennies_zero_zero, playerPayoffField_matchingPennies_zero_one,
      playerPayoffField_matchingPennies_one_zero, playerPayoffField_matchingPennies_one_one]
  · linarith [mp_norm_sub_sq_coord_witness hx hy 1]
  · linarith [mp_norm_sub_sq_coord_witness hx hy 0]

/-- Non-vacuity witness for `thm:convergence`: all hypotheses of `thm:convergence` hold jointly on
2-player Matching Pennies with Euclidean regularization and optimistic extrapolation, yielding
convergence of `ftrlPlusXBase` to the Nash equilibrium set (in fact to `mpCenter`). -/
theorem exists_ftrlPlus_convergence_witness :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (A : ι → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, Nonempty (A i))
      (_ : ∀ i, DecidableEq (A i))
      (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) (np : DualNormProfile A) (G K : ι → ℝ)
      (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (η γ : ι → ℝ) (yInit : StrategyAmbient A),
      IsHarmonicWith u μ ∧ HasPayoffLipschitz u np G ∧
      (∀ w : StrategyAmbient A, np.jointNorm w ^ 2 = ∑ i : ι, np.primalNorm i (w i) ^ 2) ∧
      (∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i)) ∧
      HasContinuousSubdiffSelection h ∧
      (∀ i, 0 < η i) ∧ (∀ i, γ i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, η i ≤ measureMass μ i * K i /
        (2 * ((Fintype.card ι : ℝ) + 2) * maxMassLips μ G)) ∧
      Tendsto (fun n ↦ Metric.infDist (ftrlPlusXBase u h η γ yInit n)
        {x : StrategyAmbient A | IsStrategyMixedNE u x}) atTop (𝓝 0) := by
  let u := GameTheory.matchingPenniesPayoff
  let μ := uniformMeasure (fun _ : Fin 2 ↦ Fin 2)
  let np := dualNormProfileEuclidean (fun _ : Fin 2 ↦ Fin 2)
  let G : Fin 2 → ℝ := fun _ ↦ 2
  let K : Fin 2 → ℝ := fun _ ↦ 1
  let h : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 32
  let γ : Fin 2 → ℝ := fun _ ↦ 0
  have hmass : ∀ i : Fin 2, measureMass μ i = 2 := fun i ↦ by
    rw [measureMass_def, Fin.sum_univ_two]
    change (1 : ℝ) + 1 = 2
    norm_num
  have hM : maxMassLips μ G = 4 := by
    refine le_antisymm ?_ ?_
    · rw [maxMassLips_def, Finset.sup'_le_iff]
      intro j _
      rw [hmass j]
      norm_num [G]
    · have h0 := mul_le_maxMassLips μ G (0 : Fin 2)
      rw [hmass 0] at h0
      linarith
  have hstep : ∀ i : Fin 2, η i ≤ measureMass μ i * K i /
      (2 * ((Fintype.card (Fin 2) : ℝ) + 2) * maxMassLips μ G) := fun i ↦ by
    rw [hmass i, hM]
    norm_num [η, K]
  have hreg : ∀ i : Fin 2, IsRegularizer (simplexSet (Fin 2)) (np.primalNorm i) (K i) (h i) :=
    fun _ ↦ isRegularizer_halfNormSq (Fin 2)
  have hsel : HasContinuousSubdiffSelection h := hasContinuousSubdiffSelection_halfNormSq
  have hconv := tendsto_infDist_ftrlPlusXBase_nash_of_stepSize
    isUniformHarmonic_matchingPennies hasPayoffLipschitz_matchingPennies_euclid
    dualNormProfileEuclidean_jointNorm_sq hreg hsel (fun _ ↦ by norm_num [η])
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hstep 0
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, fun _ ↦ Fin 2, inferInstance,
    inferInstance, inferInstance, u, μ, np, G, K, h, η, γ, 0,
    isUniformHarmonic_matchingPennies, hasPayoffLipschitz_matchingPennies_euclid,
    dualNormProfileEuclidean_jointNorm_sq, hreg, hsel, fun _ ↦ by norm_num [η],
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, hstep, hconv⟩

end PrototypicalRegularizersAndWitness

end Papers.arxiv_2412_20203

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmei Xu, Shengheng Liu, Yongming Huang,
   Bjorn Ottersten, Dusit Niyato, "Random Aggregate Beamforming for Over-the-Air Federated
   Learning in Large-Scale Networks", arXiv:2403.18946 (v1), https://arxiv.org/abs/2403.18946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2403_18946.ChannelDistribution
public import Papers.arxiv_2403_18946.SystemModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Refined Multi-Randomization Aggregate Beamforming Algorithms and Convergence Analysis

Formalization of Section V (*Refined Method*) of Chunmei Xu, Shengheng Liu, Yongming Huang,
Björn Ottersten, and Dusit Niyato, *"Random Aggregate Beamforming for Over-the-Air Federated
Learning in Large-Scale Networks"* (`arXiv:2403.18946v1`), proved under standard Lean axioms.

## Source correspondence

- **Section V (Algorithms 1 & 2, `alg:Random`, `alg:DeviceNumber`)**: `refinedMseAlg`,
  `refinedMseGain`, `refinedMseObjENNReal`, `refinedMseObjReal`, `refinedDeviceAlg`,
  `refinedSelectedCount`, and optimality/duality theorems.
- **Section V.A (Theorem 3, `thm:random_ana`)**: `optMseGain`, `optMseENNReal`, `optMseReal`,
  openness and strict positivity of `mseSuboptProb` $H(\Delta; x^*)$, formula
  $1 - (1 - H(\Delta; x^*))^{N_m}$, limit $N_m \to \infty$, and logarithmic sample bound.
- **Section V.B (Theorem 4, `thm:random_ana-1`, Repaired)**: `optSelectedCount`,
  `deviceSuboptProb` $J_{>}(\Xi; \gamma^*)$, `deviceExactProb`, survival formula for
  `barLambdaMax`, positivity under $\Xi > \gamma^*$ or strict interior feasibility
  (`selectedDeviceCountStrict`), limit $N_m \to \infty$, and logarithmic sample bound.
- **Section V.C (Observations)**: monotonicity of $H$ and $J_{>}$, antitonicity of
  $1 - \delta^{1/N_m}$ (`monotone_rpow_inv_nat`), generalized inverses `mseInverseThreshold` and
  `deviceInverseThreshold`, and joint non-vacuity witness (`joint_nonvacuity_witness`).

## Formalization notes

Theorem 4 (`thm:random_ana-1`) in `arXiv:2403.18946v1` (`Random_TCOM.tex`) as printed is false
for three independent reasons, each demonstrated by a formal counterexample:
1. It uses $\bar{\Lambda} = \min_i \Lambda_i$ instead of $\max_i \Lambda_i$
   (`counterexample_min_of_thm_random_ana_1`, probability $p^{N_m} \to 0$).
2. It allows $\Xi = 0 \in \mathbb{N}$, where $\bar{\Lambda} > \gamma^*$ is impossible
   (`counterexample_xi_zero_of_thm_random_ana_1`, probability identically $0$).
3. Even with $\max$ and $\Xi = 1$, if $\{\mathbf{m} \in \mathcal{M} : \Lambda(\mathbf{m}) =
   \gamma^*\}$ has measure zero (`exChannelBoundary`), then $J_{>}(1; \gamma^*) = 0$
   (`counterexample_boundary_xi_one_of_thm_random_ana_1`, probability identically $0$).
Section V.B also conflates the PMF $J(\Xi; \gamma^*)$ with $J_{>}(\Xi; \gamma^*)$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Finset

noncomputable section

namespace Papers.arxiv_2403_18946

/-! ### 1. Refined Multi-Randomization Algorithms (Algorithms 1 and 2) -/

section Algorithms
variable {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))

/-- Single iteration step of the refined multi-randomization MSE minimization algorithm. -/
def refinedMseStep (Ptx : ℝ) (S : ℕ) (state : ℝ × EuclideanSpace ℂ (Fin N) × Finset (Fin K))
    (mVec : EuclideanSpace ℂ (Fin N)) : ℝ × EuclideanSpace ℂ (Fin N) × Finset (Fin K) :=
  let g := beamformingMaxMinGain h Ptx mVec S
  if state.1 < g then (g, mVec, topGainSubset h Ptx mVec S) else state

theorem refinedMseStep_def (Ptx : ℝ) (S : ℕ)
    (state : ℝ × EuclideanSpace ℂ (Fin N) × Finset (Fin K)) (mVec : EuclideanSpace ℂ (Fin N)) :
    refinedMseStep h Ptx S state mVec = if state.1 < beamformingMaxMinGain h Ptx mVec S then
      (beamformingMaxMinGain h Ptx mVec S, mVec, topGainSubset h Ptx mVec S) else state := by rfl

/-- `N_m`-iteration refined multi-randomization MSE minimization algorithm. -/
def refinedMseAlg (Ptx : ℝ) (S : ℕ) :
    ℕ → (ℕ → EuclideanSpace ℂ (Fin N)) → ℝ × EuclideanSpace ℂ (Fin N) × Finset (Fin K)
  | 0, m => (0, m 0, topGainSubset h Ptx (m 0) S)
  | n + 1, m => refinedMseStep h Ptx S (refinedMseAlg Ptx S n m) (m n)

@[simp] theorem refinedMseAlg_zero (Ptx : ℝ) (S : ℕ) (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    refinedMseAlg h Ptx S 0 m = (0, m 0, topGainSubset h Ptx (m 0) S) := by rfl

@[simp] theorem refinedMseAlg_succ (Ptx : ℝ) (S n : ℕ) (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    refinedMseAlg h Ptx S (n + 1) m =
      refinedMseStep h Ptx S (refinedMseAlg h Ptx S n m) (m n) := by rfl

/-- Maximum over the first `N_m` draws of `beamformingMaxMinGain`. -/
def refinedMseGain (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : ℝ :=
  (Finset.range N_m).sup' (Finset.nonempty_range_iff.mpr hNm.ne')
    (fun i ↦ beamformingMaxMinGain h Ptx (m i) S)
theorem refinedMseGain_def (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : refinedMseGain h Ptx S N_m hNm m =
      (Finset.range N_m).sup' (Finset.nonempty_range_iff.mpr hNm.ne')
        (fun i ↦ beamformingMaxMinGain h Ptx (m i) S) := by rfl

/-- Minimum over the first `N_m` draws of `beamformingMseENNReal`. -/
def refinedMseObjENNReal (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : ℝ≥0∞ :=
  (Finset.range N_m).inf' (Finset.nonempty_range_iff.mpr hNm.ne')
    (fun i ↦ beamformingMseENNReal h Ptx (m i) S)
theorem refinedMseObjENNReal_def (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : refinedMseObjENNReal h Ptx S N_m hNm m =
      (Finset.range N_m).inf' (Finset.nonempty_range_iff.mpr hNm.ne')
        (fun i ↦ beamformingMseENNReal h Ptx (m i) S) := by rfl

/-- Minimum over the first `N_m` draws of `beamformingMseReal`. -/
def refinedMseObjReal (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : ℝ :=
  (Finset.range N_m).inf' (Finset.nonempty_range_iff.mpr hNm.ne')
    (fun i ↦ beamformingMseReal h Ptx (m i) S)
theorem refinedMseObjReal_def (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : refinedMseObjReal h Ptx S N_m hNm m =
      (Finset.range N_m).inf' (Finset.nonempty_range_iff.mpr hNm.ne')
        (fun i ↦ beamformingMseReal h Ptx (m i) S) := by rfl

/-- Nonnegativity of `beamformingMaxMinGain` when `0 ≤ Ptx`. -/
theorem beamformingMaxMinGain_nonneg {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (m : EuclideanSpace ℂ (Fin N)) (S : ℕ) : 0 ≤ beamformingMaxMinGain h Ptx m S := by
  by_cases hS : 1 ≤ S ∧ S ≤ K
  · rw [← topGainSubset_inf_eq h Ptx m hS.1 hS.2]
    exact Finset.le_inf' _ _ fun k _ ↦ mul_nonneg hPtx (channelPower_nonneg m (h k))
  · exact (dite_eq_right hS : beamformingMaxMinGain h Ptx m S = 0).ge

/-- For `0 ≤ Ptx` and `1 ≤ N_m`, `refinedMseAlg` returns a candidate vector `m i`, its top-`S`
subset, and the maximum gain over `i < N_m`. -/
theorem refinedMseAlg_spec {Ptx : ℝ} (hPtx : 0 ≤ Ptx) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    let res := refinedMseAlg h Ptx S N_m m
    res.1 = beamformingMaxMinGain h Ptx res.2.1 S ∧
    res.2.2 = topGainSubset h Ptx res.2.1 S ∧ (∃ i < N_m, res.2.1 = m i) ∧
    ∀ i < N_m, beamformingMaxMinGain h Ptx (m i) S ≤ res.1 := by
  induction N_m with
  | zero => exact False.elim (Nat.not_lt_zero 0 hNm)
  | succ n ih =>
    rw [refinedMseAlg_succ, refinedMseStep_def]; dsimp only
    rcases n with _ | n
    · rw [refinedMseAlg_zero]; dsimp only
      have hg := beamformingMaxMinGain_nonneg h hPtx (m 0) S
      split_ifs with hlt
      · exact ⟨rfl, rfl, ⟨0, Nat.zero_lt_one, rfl⟩,
          fun i hi ↦ by rcases i with _ | _ <;> [exact le_rfl; omega]⟩
      · have hg0 : beamformingMaxMinGain h Ptx (m 0) S = 0 := le_antisymm (not_lt.mp hlt) hg
        exact ⟨hg0.symm, rfl, ⟨0, Nat.zero_lt_one, rfl⟩,
          fun i hi ↦ by rcases i with _ | _ <;> [exact hg0.le; omega]⟩
    · obtain ⟨h1, h2, ⟨i₀, hi₀, hm₀⟩, hmax⟩ := ih (Nat.succ_pos n)
      split_ifs with hlt
      · exact ⟨rfl, rfl, ⟨n + 1, Nat.lt_succ_self _, rfl⟩, fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl <;>
            [exact (hmax i h').trans hlt.le; exact le_rfl]⟩
      · exact ⟨h1, h2, ⟨i₀, Nat.lt_succ_of_lt hi₀, hm₀⟩, fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl <;>
            [exact hmax i h'; exact not_lt.mp hlt]⟩

/-- The gain returned by `refinedMseAlg` equals `refinedMseGain`, and for `S ≤ K` its subset
has cardinality `S`. -/
theorem refinedMseAlg_gain_eq {Ptx : ℝ} (hPtx : 0 ≤ Ptx) {S N_m : ℕ} (hSK : S ≤ K)
    (hNm : 0 < N_m) (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    let res := refinedMseAlg h Ptx S N_m m
    res.1 = refinedMseGain h Ptx S N_m hNm m ∧ res.2.2.card = S := by
  obtain ⟨h1, h2, ⟨i₀, hi₀, hm₀⟩, hmax⟩ := refinedMseAlg_spec h hPtx S N_m hNm m
  rw [refinedMseGain_def]
  exact ⟨le_antisymm (h1 ▸ hm₀ ▸ Finset.le_sup' (fun i ↦ beamformingMaxMinGain h Ptx (m i) S)
      (Finset.mem_range.mpr hi₀)) (Finset.sup'_le _ _ fun i hi ↦ hmax i (Finset.mem_range.mp hi)),
    by rw [h2, topGainSubset_card h Ptx _ hSK]⟩

private lemma finset_inf'_comp_antitoneOn {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset ι} (hs : s.Nonempty) (t : Set α) (φ : α → β) (hφ : AntitoneOn φ t)
    {f : ι → α} (hf : ∀ i ∈ s, f i ∈ t) : s.inf' hs (fun i ↦ φ (f i)) = φ (s.sup' hs f) := by
  obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hs f
  exact le_antisymm (hsup ▸ Finset.inf'_le (fun i ↦ φ (f i)) hj₀)
    (Finset.le_inf' hs _ fun i hi ↦ hφ (hf i hi) (hsup ▸ hf j₀ hj₀) (hsup ▸ Finset.le_sup' f hi))

/-- Extended-nonnegative duality: `refinedMseObjENNReal` equals `(ENNReal.ofReal
refinedMseGain)⁻¹` and is attained by `refinedMseAlg`. -/
theorem refinedMseObjENNReal_eq_inv_gain {Ptx : ℝ} (hPtx : 0 ≤ Ptx) {S N_m : ℕ}
    (hS1 : 1 ≤ S) (hSK : S ≤ K) (hNm : 0 < N_m) (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    refinedMseObjENNReal h Ptx S N_m hNm m =
      (ENNReal.ofReal (refinedMseGain h Ptx S N_m hNm m))⁻¹ ∧
    refinedMseObjENNReal h Ptx S N_m hNm m =
      beamformingMseENNReal h Ptx (refinedMseAlg h Ptx S N_m m).2.1 S := by
  have hne : (Finset.range N_m).Nonempty := Finset.nonempty_range_iff.mpr hNm.ne'
  have heq : refinedMseObjENNReal h Ptx S N_m hNm m =
      (ENNReal.ofReal (refinedMseGain h Ptx S N_m hNm m))⁻¹ := by
    rw [refinedMseObjENNReal_def, Finset.inf'_congr hne rfl
        fun i _ ↦ beamformingMseENNReal_eq_inv_gain h hPtx (m i) hS1 hSK, refinedMseGain_def]
    exact finset_inf'_comp_antitoneOn hne (Set.Ici 0) (fun t : ℝ ↦ (ENNReal.ofReal t)⁻¹)
      (fun _ _ _ _ hxy ↦ ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy))
      fun i _ ↦ beamformingMaxMinGain_nonneg h hPtx (m i) S
  exact ⟨heq, by rw [heq, beamformingMseENNReal_eq_inv_gain h hPtx _ hS1 hSK,
    ← (refinedMseAlg_spec h hPtx S N_m hNm m).1, (refinedMseAlg_gain_eq h hPtx hSK hNm m).1]⟩

/-- Real-valued duality for `refinedMseObjReal` when `0 < Ptx` and inner products are nonzero. -/
theorem refinedMseObjReal_eq_inv_gain {Ptx : ℝ} (hPtx : 0 < Ptx) {S N_m : ℕ}
    (hS1 : 1 ≤ S) (hSK : S ≤ K) (hNm : 0 < N_m) (m : ℕ → EuclideanSpace ℂ (Fin N))
    (hm : ∀ i < N_m, ∀ k : Fin K, inner ℂ (m i) (h k) ≠ 0) :
    refinedMseObjReal h Ptx S N_m hNm m = (refinedMseGain h Ptx S N_m hNm m)⁻¹ ∧
    refinedMseObjENNReal h Ptx S N_m hNm m =
      ENNReal.ofReal (refinedMseObjReal h Ptx S N_m hNm m) ∧
    refinedMseObjReal h Ptx S N_m hNm m =
      beamformingMseReal h Ptx (refinedMseAlg h Ptx S N_m m).2.1 S := by
  have hne : (Finset.range N_m).Nonempty := Finset.nonempty_range_iff.mpr hNm.ne'
  have hgp (i : ℕ) (hi : i ∈ Finset.range N_m) :
      beamformingMaxMinGain h Ptx (m i) S ∈ Set.Ioi 0 := by
    rw [Set.mem_Ioi, ← topGainSubset_inf_eq h Ptx (m i) hS1 hSK, Finset.lt_inf'_iff]
    exact fun k _ ↦ mul_pos hPtx ((channelPower_pos_iff (m i) (h k)).mpr
      (hm i (Finset.mem_range.mp hi) k))
  have hreal_eq : refinedMseObjReal h Ptx S N_m hNm m = (refinedMseGain h Ptx S N_m hNm m)⁻¹ := by
    rw [refinedMseObjReal_def, Finset.inf'_congr hne rfl fun i hi ↦
        beamformingMseReal_eq_inv_gain h hPtx (m i) hS1 hSK (hm i (Finset.mem_range.mp hi)),
      refinedMseGain_def]
    exact finset_inf'_comp_antitoneOn hne (Set.Ioi 0) Inv.inv (fun _ hx _ _ ↦ inv_anti₀ hx) hgp
  obtain ⟨h1, _, ⟨i₀, hi₀, hm₀⟩, _⟩ := refinedMseAlg_spec h hPtx.le S N_m hNm m
  have hg_pos : 0 < refinedMseGain h Ptx S N_m hNm m := lt_of_lt_of_le
    (hgp 0 (Finset.mem_range.mpr hNm))
    (Finset.le_sup' (fun i ↦ beamformingMaxMinGain h Ptx (m i) S) (Finset.mem_range.mpr hNm))
  exact ⟨hreal_eq,
    by rw [(refinedMseObjENNReal_eq_inv_gain h hPtx.le hS1 hSK hNm m).1, hreal_eq,
      ENNReal.ofReal_inv_of_pos hg_pos],
    by rw [hreal_eq, beamformingMseReal_eq_inv_gain h hPtx _ hS1 hSK (hm₀ ▸ hm i₀ hi₀), ← h1,
      (refinedMseAlg_gain_eq h hPtx.le hSK hNm m).1]⟩

/-- Strict upper-bound characterization of `refinedMseObjENNReal` over the first `N_m` draws. -/
theorem refinedMseObjENNReal_lt_iff (Ptx : ℝ) (S N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) (t : ℝ≥0∞) :
    refinedMseObjENNReal h Ptx S N_m hNm m < t ↔
      ∃ i : Fin N_m, beamformingMseENNReal h Ptx (m i.1) S < t := by
  rw [refinedMseObjENNReal_def, Finset.inf'_lt_iff]
  exact ⟨fun ⟨i, hi, hlt⟩ ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, hlt⟩,
    fun ⟨i, hlt⟩ ↦ ⟨i.1, Finset.mem_range.mpr i.2, hlt⟩⟩

/-- Single iteration step of the refined multi-randomization device-count algorithm. -/
def refinedDeviceStep (Ptx σSq mseBar : ℝ)
    (state : ℕ × EuclideanSpace ℂ (Fin N) × Finset (Fin K))
    (mVec : EuclideanSpace ℂ (Fin N)) : ℕ × EuclideanSpace ℂ (Fin N) × Finset (Fin K) :=
  let sel := selectedDeviceFinset h Ptx σSq mseBar mVec
  if state.1 < sel.card then (sel.card, mVec, sel) else state
theorem refinedDeviceStep_def (Ptx σSq mseBar : ℝ)
    (state : ℕ × EuclideanSpace ℂ (Fin N) × Finset (Fin K))
    (mVec : EuclideanSpace ℂ (Fin N)) : refinedDeviceStep h Ptx σSq mseBar state mVec =
      let sel := selectedDeviceFinset h Ptx σSq mseBar mVec
      if state.1 < sel.card then (sel.card, mVec, sel) else state := by rfl

/-- `N_m`-iteration refined multi-randomization algorithm maximizing selected devices. -/
def refinedDeviceAlg (Ptx σSq mseBar : ℝ) :
    ℕ → (ℕ → EuclideanSpace ℂ (Fin N)) → ℕ × EuclideanSpace ℂ (Fin N) × Finset (Fin K)
  | 0, m => (0, m 0, ∅)
  | n + 1, m =>
    refinedDeviceStep h Ptx σSq mseBar (refinedDeviceAlg Ptx σSq mseBar n m) (m n)
@[simp] theorem refinedDeviceAlg_zero (Ptx σSq mseBar : ℝ) (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    refinedDeviceAlg h Ptx σSq mseBar 0 m = (0, m 0, ∅) := by rfl
@[simp] theorem refinedDeviceAlg_succ (Ptx σSq mseBar : ℝ) (n : ℕ)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : refinedDeviceAlg h Ptx σSq mseBar (n + 1) m =
      refinedDeviceStep h Ptx σSq mseBar (refinedDeviceAlg h Ptx σSq mseBar n m) (m n) := by rfl

/-- Maximum number of selected devices achieved over the first `N_m` candidate vectors. -/
def refinedSelectedCount (Ptx σSq mseBar : ℝ) (N_m : ℕ)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : ℕ :=
  (Finset.range N_m).sup (fun i ↦ selectedDeviceCount h Ptx σSq mseBar (m i))
theorem refinedSelectedCount_def (Ptx σSq mseBar : ℝ) (N_m : ℕ)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) : refinedSelectedCount h Ptx σSq mseBar N_m m =
      (Finset.range N_m).sup (fun i ↦ selectedDeviceCount h Ptx σSq mseBar (m i)) := by rfl

/-- For `1 ≤ N_m`, `refinedDeviceAlg` returns a candidate vector `m i`, its selected finset,
and the maximum selected device count over `i < N_m`. -/
theorem refinedDeviceAlg_spec (Ptx σSq mseBar : ℝ) (N_m : ℕ) (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    let res := refinedDeviceAlg h Ptx σSq mseBar N_m m
    res.1 = selectedDeviceCount h Ptx σSq mseBar res.2.1 ∧
    res.2.2 = selectedDeviceFinset h Ptx σSq mseBar res.2.1 ∧
    (∃ i < N_m, res.2.1 = m i) ∧
    ∀ i < N_m, selectedDeviceCount h Ptx σSq mseBar (m i) ≤ res.1 := by
  induction N_m with
  | zero => exact False.elim (Nat.not_lt_zero 0 hNm)
  | succ n ih =>
    rw [refinedDeviceAlg_succ, refinedDeviceStep_def]; dsimp only
    rcases n with _ | n
    · rw [refinedDeviceAlg_zero]; dsimp only
      split_ifs with hlt
      · exact ⟨rfl, rfl, ⟨0, Nat.zero_lt_one, rfl⟩,
          fun i hi ↦ by rcases i with _ | _ <;> [exact le_rfl; omega]⟩
      · have hc0 : (selectedDeviceFinset h Ptx σSq mseBar (m 0)).card = 0 := by omega
        exact ⟨hc0.symm, (Finset.card_eq_zero.mp hc0).symm, ⟨0, Nat.zero_lt_one, rfl⟩,
          fun i hi ↦ by rcases i with _ | _ <;> [exact hc0.le; omega]⟩
    · obtain ⟨h1, h2, ⟨i₀, hi₀, hm₀⟩, hmax⟩ := ih (Nat.succ_pos n)
      split_ifs with hlt
      · exact ⟨rfl, rfl, ⟨n + 1, Nat.lt_succ_self _, rfl⟩, fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl <;>
            [exact (hmax i h').trans hlt.le; exact le_rfl]⟩
      · exact ⟨h1, h2, ⟨i₀, Nat.lt_succ_of_lt hi₀, hm₀⟩, fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl <;>
            [exact hmax i h'; exact not_lt.mp hlt]⟩

/-- Exact equality between `refinedDeviceAlg`'s cardinality and `refinedSelectedCount` for
`1 ≤ N_m`, together with `IsDeviceMaxFeasible` on the unit sphere. -/
theorem refinedDeviceAlg_count_eq (Ptx σSq mseBar : ℝ) {N_m : ℕ} (hNm : 0 < N_m)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    let res := refinedDeviceAlg h Ptx σSq mseBar N_m m
    res.1 = refinedSelectedCount h Ptx σSq mseBar N_m m ∧
    ((∀ i < N_m, ‖m i‖ = 1) → IsDeviceMaxFeasible h Ptx σSq mseBar res.2.1 res.2.2) := by
  obtain ⟨h1, h2, ⟨i₀, hi₀, hm₀⟩, hmax⟩ := refinedDeviceAlg_spec h Ptx σSq mseBar N_m hNm m
  rw [refinedSelectedCount_def]
  exact ⟨le_antisymm (h1 ▸ hm₀ ▸ Finset.le_sup (f := fun i ↦ selectedDeviceCount h Ptx σSq
      mseBar (m i)) (Finset.mem_range.mpr hi₀))
      (Finset.sup_le fun i hi ↦ hmax i (Finset.mem_range.mp hi)),
    fun hn ↦ h2 ▸ selectedDeviceFinset_isDeviceMaxFeasible h Ptx σSq mseBar (hm₀ ▸ hn i₀ hi₀)⟩

private lemma finset_range_sup_eq_fin_sup (n : ℕ) (f : ℕ → ℕ) :
    (Finset.range n).sup f = Finset.univ.sup (fun i : Fin n ↦ f i.1) :=
  le_antisymm (Finset.sup_le fun i hi ↦ Finset.le_sup (f := fun j : Fin n ↦ f j.1)
      (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩))
    (Finset.sup_le fun i _ ↦ Finset.le_sup (f := f) (Finset.mem_range.mpr i.2))

/-- Equivalent `Fin N_m` supremum formula for `refinedSelectedCount`. -/
theorem refinedSelectedCount_eq_fin_sup (Ptx σSq mseBar : ℝ) (N_m : ℕ)
    (m : ℕ → EuclideanSpace ℂ (Fin N)) :
    refinedSelectedCount h Ptx σSq mseBar N_m m =
      Finset.univ.sup (fun i : Fin N_m ↦ selectedDeviceCount h Ptx σSq mseBar (m i.1)) :=
  finset_range_sup_eq_fin_sup N_m (fun i ↦ selectedDeviceCount h Ptx σSq mseBar (m i))

end Algorithms

/-! ### 2. Sphere Optima and Sub-Optimality Tail Probabilities -/

section OptimaAndProbs
variable {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))

/-- Optimal unit-sphere max-min weighted channel gain. -/
def optMseGain (Ptx : ℝ) (S : ℕ) : ℝ :=
  sSup ((fun m ↦ beamformingMaxMinGain h Ptx m S) ''
    Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
theorem optMseGain_def (Ptx : ℝ) (S : ℕ) : optMseGain h Ptx S = sSup
    ((fun m ↦ beamformingMaxMinGain h Ptx m S) '' Metric.sphere 0 1) := by rfl

/-- Optimal unit-sphere extended-nonnegative inverse channel gain. -/
def optMseENNReal (Ptx : ℝ) (S : ℕ) : ℝ≥0∞ :=
  sInf ((fun m ↦ beamformingMseENNReal h Ptx m S) ''
    Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
theorem optMseENNReal_def (Ptx : ℝ) (S : ℕ) : optMseENNReal h Ptx S = sInf
    ((fun m ↦ beamformingMseENNReal h Ptx m S) '' Metric.sphere 0 1) := by rfl

/-- Optimal unit-sphere real-valued normalized MSE objective via `ENNReal.toReal`. -/
def optMseReal (Ptx : ℝ) (S : ℕ) : ℝ := (optMseENNReal h Ptx S).toReal
theorem optMseReal_def (Ptx : ℝ) (S : ℕ) :
    optMseReal h Ptx S = (optMseENNReal h Ptx S).toReal := by rfl

/-- Optimal unit-sphere number of selected devices. -/
def optSelectedCount (Ptx σSq mseBar : ℝ) : ℕ :=
  sSup ((fun m ↦ selectedDeviceCount h Ptx σSq mseBar m) ''
    Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
theorem optSelectedCount_def (Ptx σSq mseBar : ℝ) : optSelectedCount h Ptx σSq mseBar = sSup
    ((fun m ↦ selectedDeviceCount h Ptx σSq mseBar m) '' Metric.sphere 0 1) := by rfl

/-- Strictly feasible device subset $\{k \mid \mathrm{MSE}_k(\mathbf{m}) <
\overline{\mathrm{MSE}}\}$. -/
def selectedDeviceFinsetStrict (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) :
    Finset (Fin K) :=
  Finset.univ.filter (fun k ↦ deviceMseENNReal Ptx σSq m (h k) < ENNReal.ofReal mseBar)
theorem selectedDeviceFinsetStrict_def (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) :
    selectedDeviceFinsetStrict h Ptx σSq mseBar m = Finset.univ.filter
      (fun k ↦ deviceMseENNReal Ptx σSq m (h k) < ENNReal.ofReal mseBar) := by rfl

/-- Number of strictly feasible devices $\Lambda_{<}(\mathbf{m})$. -/
def selectedDeviceCountStrict (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) : ℕ :=
  (selectedDeviceFinsetStrict h Ptx σSq mseBar m).card
theorem selectedDeviceCountStrict_def (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) :
    selectedDeviceCountStrict h Ptx σSq mseBar m =
      (selectedDeviceFinsetStrict h Ptx σSq mseBar m).card := by rfl

/-- Upper bound `selectedDeviceCountStrict ≤ selectedDeviceCount`. -/
theorem selectedDeviceCountStrict_le (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) :
    selectedDeviceCountStrict h Ptx σSq mseBar m ≤ selectedDeviceCount h Ptx σSq mseBar m := by
  rw [selectedDeviceCountStrict_def]
  change _ ≤ (selectedDeviceFinset h Ptx σSq mseBar m).card
  exact Finset.card_le_card fun k hk ↦ by
    rw [selectedDeviceFinsetStrict_def, Finset.mem_filter] at hk
    exact Finset.mem_filter.mpr ⟨hk.1, hk.2.le⟩

/-- Implicit sub-optimality CDF $H(\Delta; x^*) = \mathbb{P}_{\mathbf{m} \sim \mathcal{M}}
(X(\mathbf{m}) < x^* + \Delta)$. -/
def mseSuboptProb (Ptx : ℝ) (S : ℕ) (xStar Δ : ℝ) : ℝ :=
  (uniformComplexSphereMeasure N).real
    {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      beamformingMseENNReal h Ptx m.1 S < ENNReal.ofReal (xStar + Δ)}
theorem mseSuboptProb_def (Ptx : ℝ) (S : ℕ) (xStar Δ : ℝ) :
    mseSuboptProb h Ptx S xStar Δ = (uniformComplexSphereMeasure N).real
      {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        beamformingMseENNReal h Ptx m.1 S < ENNReal.ofReal (xStar + Δ)} := by rfl

/-- Implicit upper-tail probability $J_{>}(\Xi; \gamma^*) = \mathbb{P}_{\mathbf{m} \sim
\mathcal{M}}(\Lambda(\mathbf{m}) > \gamma^* - \Xi)$. -/
def deviceSuboptProb (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) : ℝ :=
  (uniformComplexSphereMeasure N).real
    {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      (γStar : ℤ) - (Ξ : ℤ) < (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ)}
theorem deviceSuboptProb_def (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) :
    deviceSuboptProb h Ptx σSq mseBar γStar Ξ = (uniformComplexSphereMeasure N).real
      {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (γStar : ℤ) - (Ξ : ℤ) < (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ)} := by rfl

/-- Implicit PMF $J(\Xi; \gamma^*) = \mathbb{P}_{\mathbf{m} \sim \mathcal{M}}
(\Lambda(\mathbf{m}) = \gamma^* - \Xi)$. -/
def deviceExactProb (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) : ℝ :=
  (uniformComplexSphereMeasure N).real
    {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ) = (γStar : ℤ) - (Ξ : ℤ)}
theorem deviceExactProb_def (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) :
    deviceExactProb h Ptx σSq mseBar γStar Ξ = (uniformComplexSphereMeasure N).real
      {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ) = (γStar : ℤ) - (Ξ : ℤ)} := by rfl

/-- Natural-number expression for `deviceSuboptProb` when `Ξ ≤ γStar`. -/
theorem deviceSuboptProb_eq_nat (Ptx σSq mseBar : ℝ) {γStar Ξ : ℕ} (hΞ : Ξ ≤ γStar) :
    deviceSuboptProb h Ptx σSq mseBar γStar Ξ = (uniformComplexSphereMeasure N).real
      {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        γStar - Ξ < selectedDeviceCount h Ptx σSq mseBar m.1} := by
  rw [deviceSuboptProb_def]; congr 1; ext m; simp only [Set.mem_ofPred_eq]; omega

/-- Natural-number expression for `deviceExactProb` when `Ξ ≤ γStar`. -/
theorem deviceExactProb_eq_nat (Ptx σSq mseBar : ℝ) {γStar Ξ : ℕ} (hΞ : Ξ ≤ γStar) :
    deviceExactProb h Ptx σSq mseBar γStar Ξ = (uniformComplexSphereMeasure N).real
      {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        selectedDeviceCount h Ptx σSq mseBar m.1 = γStar - Ξ} := by
  rw [deviceExactProb_def]; congr 1; ext m; simp only [Set.mem_ofPred_eq]; omega

private lemma nonempty_sphere_complex {N : ℕ} [NeZero N] :
    (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1).Nonempty := by
  let e : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i : Fin N ↦ if i = 0 then 1 else 0
  refine ⟨e, mem_sphere_zero_iff_norm.mpr ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm (i : Fin N) : ‖e.ofLp i‖ ^ 2 = if i = 0 then 1 else 0 := by
    dsimp [e]; split_ifs <;> simp
  simp [hterm]

/-- On a nontrivial complex antenna space (`NeZero N`), the unit sphere attains `optMseGain`. -/
theorem exists_attains_optMseGain [NeZero N] (Ptx : ℝ) (S : ℕ) :
    ∃ mStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      beamformingMaxMinGain h Ptx mStar S = optMseGain h Ptx S ∧
      ∀ m ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
        beamformingMaxMinGain h Ptx m S ≤ optMseGain h Ptx S := by
  obtain ⟨mStar, hmStar, hmax⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).exists_isMaxOn
      nonempty_sphere_complex (continuous_beamformingMaxMinGain h Ptx S).continuousOn
  have hsup : optMseGain h Ptx S = beamformingMaxMinGain h Ptx mStar S := by
    rw [optMseGain_def]
    exact le_antisymm
      (csSup_le (nonempty_sphere_complex.image _) (by rintro _ ⟨m, hm, rfl⟩; exact hmax hm))
      (le_csSup ⟨_, by rintro _ ⟨m, hm, rfl⟩; exact hmax hm⟩ ⟨mStar, hmStar, rfl⟩)
  exact ⟨mStar, hmStar, hsup.symm, fun m hm ↦ hsup.symm ▸ hmax hm⟩

/-- Attainment and duality `optMseENNReal = (ENNReal.ofReal optMseGain)⁻¹` for `1 ≤ S ≤ K`. -/
theorem optMseENNReal_eq_inv_optMseGain [NeZero N] {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    optMseENNReal h Ptx S = (ENNReal.ofReal (optMseGain h Ptx S))⁻¹ ∧
    ∃ mStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      beamformingMseENNReal h Ptx mStar S = optMseENNReal h Ptx S := by
  obtain ⟨mStar, hmStar, hg_eq, hg_max⟩ := exists_attains_optMseGain h Ptx S
  have hinf : optMseENNReal h Ptx S = (ENNReal.ofReal (optMseGain h Ptx S))⁻¹ := by
    rw [optMseENNReal_def]
    refine le_antisymm (sInf_le ⟨mStar, hmStar, by
      dsimp only
      rw [beamformingMseENNReal_eq_inv_gain h hPtx mStar hS1 hSK, hg_eq]⟩) (le_sInf ?_)
    rintro _ ⟨m, hm, rfl⟩; dsimp only; rw [beamformingMseENNReal_eq_inv_gain h hPtx m hS1 hSK]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hg_max m hm))
  exact ⟨hinf, mStar, hmStar,
    by rw [beamformingMseENNReal_eq_inv_gain h hPtx mStar hS1 hSK, hg_eq, hinf]⟩

/-- For any finite collection of nonzero channels on a nontrivial space (`NeZero N`), there exists
a unit-norm vector not orthogonal to any channel in the collection. -/
theorem exists_unit_inner_ne_zero [NeZero N] (T : Finset (Fin K)) (hT : ∀ k ∈ T, h k ≠ 0) :
    ∃ m ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1, ∀ k ∈ T, inner ℂ m (h k) ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm⟩ := nonempty_sphere_complex (N := N)
    exact ⟨m, hm, fun k hk ↦ False.elim (Finset.notMem_empty k hk)⟩
  | insert k₀ T' hk₀ ih =>
    obtain ⟨m, _, hm⟩ := ih fun k hk ↦ hT k (Finset.mem_insert_of_mem hk)
    have hk₀_ne : h k₀ ≠ 0 := hT k₀ (Finset.mem_insert_self k₀ T')
    have hbad (k : Fin K) (hk : k ∈ insert k₀ T') :
        {t : ℝ | inner ℂ (m + (t : ℂ) • h k₀) (h k) = 0}.Finite :=
      Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ by
        have hl (t : ℝ) : inner ℂ (m + (t : ℂ) • h k₀) (h k) =
            inner ℂ m (h k) + (t : ℂ) * inner ℂ (h k₀) (h k) := by
          rw [inner_add_left, inner_smul_left, Complex.conj_ofReal]
        have he1 := (hl t₁).symm.trans ht₁
        have hd : ((t₁ - t₂ : ℝ) : ℂ) * inner ℂ (h k₀) (h k) = 0 := by
          push_cast; linear_combination he1 - ((hl t₂).symm.trans ht₂)
        rcases mul_eq_zero.mp hd with hdt | hc
        · linarith [Complex.ofReal_eq_zero.mp hdt]
        · rcases Finset.mem_insert.mp hk with rfl | hkT
          · exact False.elim (hk₀_ne (inner_self_eq_zero.mp hc))
          · exact False.elim (hm k hkT (by simpa [hc] using he1))
    obtain ⟨t, ht⟩ :=
      (Set.infinite_univ.sdiff ((insert k₀ T').finite_toSet.biUnion hbad)).nonempty
    let w := m + (t : ℂ) • h k₀
    have ht_not (k : Fin K) (hk : k ∈ insert k₀ T') : inner ℂ w (h k) ≠ 0 :=
      fun hz ↦ ht.2 (Set.mem_biUnion hk hz)
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun hw0 ↦
      ht_not k₀ (Finset.mem_insert_self _ _) (by simp [hw0])
    exact ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm]),
      fun k hk ↦ by rw [inner_smul_left, Complex.conj_ofReal]
                    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm))
                      (ht_not k hk)⟩

/-- Positivity of `optMseGain` when `1 ≤ N`, `1 ≤ S ≤ K`, `0 < Ptx`, and at least `S` channels
are nonzero. -/
theorem optMseGain_pos_of_card_ne_zero [NeZero N] {Ptx : ℝ} (hPtx : 0 < Ptx)
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K)
    (hcard : S ≤ (Finset.univ.filter (fun k : Fin K ↦ h k ≠ 0)).card) :
    0 < optMseGain h Ptx S := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨m, hms, hmi⟩ :=
    exists_unit_inner_ne_zero h T fun k hk ↦ (Finset.mem_filter.mp (hTsub hk)).2
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  exact lt_of_lt_of_le (lt_of_lt_of_le ((Finset.lt_inf'_iff hT_ne).mpr fun k hk ↦
      mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hmi k hk)))
    (inf_le_beamformingMaxMinGain h Ptx m hS1 hSK T hT_ne hTcard))
    ((exists_attains_optMseGain h Ptx S).choose_spec.2.2 m hms)

/-- Real-extended-nonnegative consistency for `optMseReal` when `0 < optMseGain`. -/
theorem optMseENNReal_eq_ofReal_optMseReal [NeZero N] {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) (hg : 0 < optMseGain h Ptx S) :
    optMseReal h Ptx S = (optMseGain h Ptx S)⁻¹ ∧ 0 < optMseReal h Ptx S ∧
    optMseENNReal h Ptx S = ENNReal.ofReal (optMseReal h Ptx S) := by
  have hi : optMseENNReal h Ptx S = ENNReal.ofReal ((optMseGain h Ptx S)⁻¹) := by
    rw [(optMseENNReal_eq_inv_optMseGain h hPtx hS1 hSK).1, ENNReal.ofReal_inv_of_pos hg]
  have hp : 0 < (optMseGain h Ptx S)⁻¹ := inv_pos.mpr hg
  have hr : optMseReal h Ptx S = (optMseGain h Ptx S)⁻¹ := by
    rw [optMseReal_def, hi, ENNReal.toReal_ofReal hp.le]
  exact ⟨hr, hr ▸ hp, hr ▸ hi⟩

/-- Trivial upper bound `selectedDeviceCount ≤ K`. -/
theorem selectedDeviceCount_le_card (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) :
    selectedDeviceCount h Ptx σSq mseBar m ≤ K :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

/-- Upper bound `optSelectedCount ≤ K`. -/
theorem optSelectedCount_le_card (Ptx σSq mseBar : ℝ) :
    optSelectedCount h Ptx σSq mseBar ≤ K := by
  rw [optSelectedCount_def]
  by_cases hne : ((fun m ↦ selectedDeviceCount h Ptx σSq mseBar m) ''
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1).Nonempty
  · exact csSup_le hne fun _ ⟨m, _, hm⟩ ↦ hm ▸ selectedDeviceCount_le_card h Ptx σSq mseBar m
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le K

/-- Every unit-sphere vector has `selectedDeviceCount ≤ optSelectedCount`. -/
theorem selectedDeviceCount_le_optSelectedCount (Ptx σSq mseBar : ℝ)
    {m : EuclideanSpace ℂ (Fin N)} (hm : m ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    selectedDeviceCount h Ptx σSq mseBar m ≤ optSelectedCount h Ptx σSq mseBar :=
  le_csSup ⟨K, fun _ ⟨m', _, hm'⟩ ↦ hm' ▸ selectedDeviceCount_le_card h Ptx σSq mseBar m'⟩
    ⟨m, hm, rfl⟩

/-- On a nontrivial space (`NeZero N`), some unit-sphere vector attains `optSelectedCount`. -/
theorem exists_attains_optSelectedCount [NeZero N] (Ptx σSq mseBar : ℝ) :
    ∃ mStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      selectedDeviceCount h Ptx σSq mseBar mStar = optSelectedCount h Ptx σSq mseBar :=
  Nat.sSup_mem (nonempty_sphere_complex.image _)
    ⟨K, fun _ ⟨m, _, hm⟩ ↦ hm ▸ selectedDeviceCount_le_card h Ptx σSq mseBar m⟩

private lemma beamformingMseENNReal_lt_ofReal_iff {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) (m : EuclideanSpace ℂ (Fin N))
    {x : ℝ} (hx : 0 < x) :
    beamformingMseENNReal h Ptx m S < ENNReal.ofReal x ↔
      x⁻¹ < beamformingMaxMinGain h Ptx m S := by
  rw [beamformingMseENNReal_eq_inv_gain h hPtx m hS1 hSK]
  rcases eq_or_lt_of_le (beamformingMaxMinGain_nonneg h hPtx m S) with hg0 | hg_pos
  · rw [← hg0, ENNReal.ofReal_zero, ENNReal.inv_zero]
    simp only [not_top_lt, false_iff, not_lt]; exact (inv_pos.mpr hx).le
  · rw [← ENNReal.ofReal_inv_of_pos hg_pos, ENNReal.ofReal_lt_ofReal_iff hx]
    exact inv_lt_comm₀ hg_pos hx

/-- Openness of the sub-optimality sphere set `{m | beamformingMseENNReal < ENNReal.ofReal
(xStar + Δ)}`. -/
theorem isOpen_mseSuboptSet {Ptx : ℝ} (hPtx : 0 ≤ Ptx) (S : ℕ) (xStar Δ : ℝ) :
    IsOpen {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      beamformingMseENNReal h Ptx m.1 S < ENNReal.ofReal (xStar + Δ)} := by
  by_cases hx : 0 < xStar + Δ
  · by_cases hS : 1 ≤ S ∧ S ≤ K
    · rw [show {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
          beamformingMseENNReal h Ptx m.1 S < ENNReal.ofReal (xStar + Δ)} =
          {m | (xStar + Δ)⁻¹ < beamformingMaxMinGain h Ptx m.1 S} from
          Set.ext fun m ↦ beamformingMseENNReal_lt_ofReal_iff h hPtx hS.1 hS.2 m.1 hx]
      exact isOpen_Ioi.preimage
        ((continuous_beamformingMaxMinGain h Ptx S).comp continuous_subtype_val)
    · convert isOpen_univ using 1; ext m
      have hz : beamformingMseENNReal h Ptx m.1 S = 0 := dite_eq_right hS
      simp [hz, ENNReal.ofReal_pos.mpr hx]
  · convert isOpen_empty using 1; ext m; simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx)]

/-- Measurability of the sub-optimality sphere set. -/
theorem measurableSet_mseSuboptSet {Ptx : ℝ} (hPtx : 0 ≤ Ptx) (S : ℕ) (xStar Δ : ℝ) :
    MeasurableSet {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      beamformingMseENNReal h Ptx m.1 S < ENNReal.ofReal (xStar + Δ)} :=
  (isOpen_mseSuboptSet h hPtx S xStar Δ).measurableSet

private lemma continuous_channelPower_sphere {N : ℕ} (hk : EuclideanSpace ℂ (Fin N)) :
    Continuous (fun m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦ channelPower m.1 hk) :=
  (continuous_subtype_val.inner continuous_const).norm.pow 2

private lemma measurableSet_deviceMseENNReal_le {N : ℕ} (Ptx σSq mseBar : ℝ)
    (hk : EuclideanSpace ℂ (Fin N)) :
    MeasurableSet {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      deviceMseENNReal Ptx σSq m.1 hk ≤ ENNReal.ofReal mseBar} := by
  let num : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ≥0∞ :=
    fun m ↦ ENNReal.ofReal (‖m.1‖ ^ 2 * σSq)
  let den : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ≥0∞ :=
    fun m ↦ ENNReal.ofReal (Ptx * channelPower m.1 hk)
  have hnc : Continuous num :=
    ENNReal.continuous_ofReal.comp ((continuous_subtype_val.norm.pow 2).mul continuous_const)
  have hdc : Continuous den :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_channelPower_sphere hk))
  rw [show {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      deviceMseENNReal Ptx σSq m.1 hk ≤ ENNReal.ofReal mseBar} =
      ({m | num m = 0} ∩ {m | den m = 0}) ∪
      ({m | den m ≠ 0} ∩ {m | num m ≤ ENNReal.ofReal mseBar * den m}) from by
    ext m; change num m / den m ≤ ENNReal.ofReal mseBar ↔ _
    by_cases hd0 : den m = 0
    · by_cases hn0 : num m = 0 <;> simp [hd0, hn0, ENNReal.div_zero]
    · rw [ENNReal.div_le_iff hd0 ENNReal.ofReal_ne_top]; simp [hd0]]
  have hm2 : MeasurableSet {m | den m = 0} := (isClosed_eq hdc continuous_const).measurableSet
  exact ((isClosed_eq hnc continuous_const).measurableSet.inter hm2).union (hm2.compl.inter
    (measurableSet_le hnc.measurable (measurable_const.mul hdc.measurable)))

private lemma measurable_selectedDeviceCount_sphere (Ptx σSq mseBar : ℝ) :
    Measurable (fun m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      selectedDeviceCount h Ptx σSq mseBar m.1) := by
  rw [show (fun m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      selectedDeviceCount h Ptx σSq mseBar m.1) = fun m ↦ ∑ k : Fin K,
        if deviceMseENNReal Ptx σSq m.1 (h k) ≤ ENNReal.ofReal mseBar then 1 else 0 from by
    ext m; exact Finset.card_filter _ _]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
    (measurableSet_deviceMseENNReal_le Ptx σSq mseBar (h k)) measurable_const measurable_const

/-- Measurability of the upper-tail sphere set for `selectedDeviceCount`. -/
theorem measurableSet_deviceSuboptSet (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) :
    MeasurableSet {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      (γStar : ℤ) - (Ξ : ℤ) < (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ)} :=
  measurableSet_lt measurable_const ((measurable_of_countable (Int.ofNat : ℕ → ℤ)).comp
    (measurable_selectedDeviceCount_sphere h Ptx σSq mseBar))

/-- Measurability of the exact-count level set for `selectedDeviceCount`. -/
theorem measurableSet_deviceExactSet (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) :
    MeasurableSet {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ) = (γStar : ℤ) - (Ξ : ℤ)} :=
  measurableSet_eq_fun ((measurable_of_countable (Int.ofNat : ℕ → ℤ)).comp
    (measurable_selectedDeviceCount_sphere h Ptx σSq mseBar)) measurable_const

/-- Openness of the strictly interior device-count superlevel set `{m | c <
selectedDeviceCountStrict}`. -/
theorem isOpen_selectedDeviceCountStrict_gt {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar) (c : ℤ) :
    IsOpen {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      c < (selectedDeviceCountStrict h Ptx σSq mseBar m.1 : ℤ)} := by
  let U (k : Fin K) : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    {m | σSq / (Ptx * mseBar) < channelPower m.1 (h k)}
  rw [show {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      c < (selectedDeviceCountStrict h Ptx σSq mseBar m.1 : ℤ)} =
      ⋃ (T : Finset (Fin K)) (_ : c < (T.card : ℤ)), ⋂ k ∈ T, U k from by
    ext m; have hm_norm : ‖m.1‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, U]
    refine ⟨fun hlt ↦ ⟨selectedDeviceFinsetStrict h Ptx σSq mseBar m.1, hlt, fun k hk ↦ ?_⟩,
      fun ⟨T, hTc, hTmem⟩ ↦ lt_of_lt_of_le hTc (Int.ofNat_le.mpr (Finset.card_le_card fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (deviceMseENNReal_lt_iff_channelPower hm_norm hPtx hσ hmse (h k)).mpr (hTmem k hk)⟩))⟩
    rw [selectedDeviceFinsetStrict_def, Finset.mem_filter] at hk
    exact (deviceMseENNReal_lt_iff_channelPower hm_norm hPtx hσ hmse (h k)).mp hk.2]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_biInter_finset fun k _ ↦ isOpen_Ioi.preimage (continuous_channelPower_sphere (h k))

/-- Probability-range bounds `0 ≤ mseSuboptProb ≤ 1`. -/
theorem mseSuboptProb_range [NeZero N] (Ptx : ℝ) (S : ℕ) (xStar Δ : ℝ) :
    0 ≤ mseSuboptProb h Ptx S xStar Δ ∧ mseSuboptProb h Ptx S xStar Δ ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Probability-range bounds `0 ≤ deviceSuboptProb ≤ 1`. -/
theorem deviceSuboptProb_range [NeZero N] (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) :
    0 ≤ deviceSuboptProb h Ptx σSq mseBar γStar Ξ ∧
      deviceSuboptProb h Ptx σSq mseBar γStar Ξ ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

end OptimaAndProbs

/-! ### 3. General Multi-Randomization Lemmas and Theorem 3 (`thm:random_ana`) -/

private lemma iid_forall_measureReal {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {N_m : ℕ} {X : Fin N_m → Ω → α} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin N_m, HasLaw (X i) μ P) {A : Set α} (hA : MeasurableSet A) :
    P.real {ω | ∀ i : Fin N_m, X i ω ∈ A} = (μ.real A) ^ N_m := by
  rw [show {ω | ∀ i : Fin N_m, X i ω ∈ A} = ⋂ i : Fin N_m, (X i) ⁻¹' A from by ext ω; simp,
    measureReal_def, hindep.meas_iInter fun i ↦ ⟨A, hA, rfl⟩, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, show ∀ i : Fin N_m, P.real ((X i) ⁻¹' A) = μ.real A from
    fun i ↦ (hlaw i).measureReal_eq hA, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma iid_exists_measureReal {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    {N_m : ℕ} {X : Fin N_m → Ω → α} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin N_m, HasLaw (X i) μ P) {A : Set α} (hA : MeasurableSet A) :
    P.real {ω | ∃ i : Fin N_m, X i ω ∈ A} = 1 - (1 - μ.real A) ^ N_m := by
  let g : Fin N_m → Ω → α := fun i ↦ (hlaw i).aemeasurable.mk (X i)
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin N_m, X i ω = g i ω :=
    ae_all_iff.mpr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hset_ae : {ω | ∃ i : Fin N_m, X i ω ∈ A} =ᵐ[P] ⋃ i : Fin N_m, (g i) ⁻¹' A := by
    filter_upwards [hae] with ω hω; simp [hω]
  have hcompl_ae : (⋃ i : Fin N_m, (g i) ⁻¹' A)ᶜ =ᵐ[P] {ω | ∀ i : Fin N_m, X i ω ∈ Aᶜ} := by
    filter_upwards [hae] with ω hω; simp [hω]
  have hμ := measureReal_add_measureReal_compl (μ := μ) hA; rw [probReal_univ] at hμ
  have hμ' : μ.real Aᶜ = 1 - μ.real A := by linarith
  have hsub := measureReal_add_measureReal_compl (μ := P)
    (MeasurableSet.iUnion fun i ↦ hA.preimage (hlaw i).aemeasurable.measurable_mk)
  rw [probReal_univ, measureReal_congr hcompl_ae,
    iid_forall_measureReal hindep hlaw hA.compl, hμ'] at hsub
  rw [measureReal_congr hset_ae]; linarith

private lemma tendsto_one_sub_one_sub_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (fun N_m : ℕ ↦ 1 - (1 - p) ^ N_m) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1))

private lemma abs_one_sub_one_sub_pow_sub_one_lt {p δ : ℝ} (hp0 : 0 < p) (hp_lt : p < 1)
    (hδ : 0 < δ) {N_m : ℕ} (hN : Nat.floor (Real.log δ / Real.log (1 - p)) < N_m) :
    |(1 - (1 - p) ^ N_m) - 1| < δ := by
  have hq0 : 0 < 1 - p := by linarith
  have hdiv_lt : Real.log δ / Real.log (1 - p) < (N_m : ℝ) :=
    (lt_or_ge _ 0).elim (fun hlt ↦ hlt.trans (Nat.cast_pos.mpr (by omega)))
      fun _ ↦ Nat.lt_of_floor_lt hN
  rw [show (1 - (1 - p) ^ N_m) - 1 = -((1 - p) ^ N_m) from by ring, abs_neg,
    abs_of_pos (pow_pos hq0 N_m), ← Real.exp_log hδ, ← Real.rpow_natCast,
    Real.rpow_def_of_pos hq0, mul_comm]
  exact Real.exp_lt_exp.mpr ((div_lt_iff_of_neg (Real.log_neg hq0 (by linarith))).mp hdiv_lt)

private lemma uniformComplexSphereMeasure_isOpen_pos {N : ℕ}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)} (hU : IsOpen U) {x} (hx : x ∈ U) :
    0 < uniformComplexSphereMeasure N U := by
  have hs : x ∈ (uniformComplexSphereMeasure N).support :=
    support_uniformComplexSphereMeasure N ▸ Set.mem_univ x
  rw [Measure.support_eq_forall_isOpen] at hs; exact hs U hx hU

/-- Strict positivity `0 < H(Δ; x*) ≤ 1` when some unit-sphere vector achieves MSE ≤ `xStar`. -/
theorem mseSuboptProb_pos_of_exists {K N : ℕ} [NeZero N]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (S : ℕ) {xStar Δ : ℝ} (hx : 0 ≤ xStar) (hΔ : 0 < Δ)
    (hwit : ∃ mStar : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      beamformingMseENNReal h Ptx mStar.1 S ≤ ENNReal.ofReal xStar) :
    0 < mseSuboptProb h Ptx S xStar Δ ∧ mseSuboptProb h Ptx S xStar Δ ≤ 1 := by
  obtain ⟨mStar, hmStar⟩ := hwit
  have hpos := uniformComplexSphereMeasure_isOpen_pos (isOpen_mseSuboptSet h hPtx S xStar Δ)
    (lt_of_le_of_lt hmStar ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
  rw [mseSuboptProb_def, measureReal_def]
  exact ⟨ENNReal.toReal_pos hpos.ne' (measure_lt_top _ _).ne,
    by rw [← measureReal_def]; exact measureReal_le_one⟩

/-- Strict positivity `0 < H(Δ; x*) ≤ 1` for `xStar = optMseReal` when at least `S` channels are
nonzero (`1 ≤ N`, `0 < Ptx`, `1 ≤ S ≤ K`, `0 < Δ`). -/
theorem mseSuboptProb_pos {K N : ℕ} [NeZero N]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K)
    (hcard : S ≤ (Finset.univ.filter (fun k : Fin K ↦ h k ≠ 0)).card)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < mseSuboptProb h Ptx S (optMseReal h Ptx S) Δ ∧
      mseSuboptProb h Ptx S (optMseReal h Ptx S) Δ ≤ 1 := by
  have hg := optMseGain_pos_of_card_ne_zero h hPtx hS1 hSK hcard
  obtain ⟨_, hx_pos, henn_eq⟩ := optMseENNReal_eq_ofReal_optMseReal h hPtx.le hS1 hSK hg
  obtain ⟨_, mStar, hmStar, hm_eq⟩ := optMseENNReal_eq_inv_optMseGain h hPtx.le hS1 hSK
  exact mseSuboptProb_pos_of_exists h hPtx.le S hx_pos.le hΔ
    ⟨⟨mStar, hmStar⟩, by rw [hm_eq, henn_eq]⟩

/-- Exact multi-randomization sub-optimality probability for `N_m` i.i.d. uniform sphere draws. -/
theorem mse_multiRandom_prob_eq {K N N_m : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (S : ℕ) (xStar Δ : ℝ)
    {m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    (hindep : iIndepFun m P)
    (hlaw : ∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    P.real {ω | ∃ i : Fin N_m,
        beamformingMseENNReal h Ptx (m i ω).1 S < ENNReal.ofReal (xStar + Δ)} =
      1 - (1 - mseSuboptProb h Ptx S xStar Δ) ^ N_m := by
  rw [mseSuboptProb_def]
  exact iid_exists_measureReal hindep hlaw (measurableSet_mseSuboptSet h hPtx S xStar Δ)

/-- Exact multi-randomization sub-optimality probability for normalized i.i.d. complex Gaussian
draws `normalizeToSphere N e (m₁ i ω)`. -/
theorem mse_multiRandom_normalizedGaussian_prob_eq {K N N_m : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (S : ℕ) (xStar Δ : ℝ) (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    {m₁ : Fin N_m → Ω → EuclideanSpace ℂ (Fin N)} (hindep : iIndepFun m₁ P)
    (hlaw : ∀ i : Fin N_m, HasLaw (m₁ i) (complexGaussianEuclideanMeasure N 1) P) :
    P.real {ω | ∃ i : Fin N_m, beamformingMseENNReal h Ptx
        (normalizeToSphere N e (m₁ i ω)).1 S < ENNReal.ofReal (xStar + Δ)} =
      1 - (1 - mseSuboptProb h Ptx S xStar Δ) ^ N_m :=
  mse_multiRandom_prob_eq h hPtx S xStar Δ
    (hindep.comp (fun _ ↦ normalizeToSphere N e) (fun _ ↦ measurable_normalizeToSphere N e))
    (fun i ↦ hasLaw_normalizeToSphere_complexGaussian (hlaw i) e)

/-- Exact multi-randomization sub-optimality probability expressed via `refinedMseObjENNReal`. -/
theorem mse_multiRandom_refinedObj_prob_eq {K N N_m : ℕ} [NeZero N] (hNm : 0 < N_m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (S : ℕ) (xStar Δ : ℝ) {m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1}
    (hindep : iIndepFun m P)
    (hlaw : ∀ i : ℕ, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    P.real {ω | refinedMseObjENNReal h Ptx S N_m hNm (fun i ↦ (m i ω).1) <
        ENNReal.ofReal (xStar + Δ)} =
      1 - (1 - mseSuboptProb h Ptx S xStar Δ) ^ N_m := by
  rw [show {ω | refinedMseObjENNReal h Ptx S N_m hNm (fun i ↦ (m i ω).1) <
      ENNReal.ofReal (xStar + Δ)} = {ω | ∃ i : Fin N_m,
        beamformingMseENNReal h Ptx (m i.1 ω).1 S < ENNReal.ofReal (xStar + Δ)} from
      Set.ext fun ω ↦ refinedMseObjENNReal_lt_iff h Ptx S N_m hNm (fun i ↦ (m i ω).1) _]
  exact mse_multiRandom_prob_eq h hPtx S xStar Δ (hindep.precomp Fin.val_injective) (hlaw ·.1)

/-- Asymptotic convergence: whenever `0 < mseSuboptProb h Ptx S xStar Δ`, the probability that
`refinedMseObjENNReal` lies below `xStar + Δ` converges to `1` as `N_m → ∞`. -/
theorem tendsto_mse_multiRandom {K N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (S : ℕ) (xStar Δ : ℝ) (hpos : 0 < mseSuboptProb h Ptx S xStar Δ)
    {m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : ℕ, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    Tendsto (fun N_m : ℕ ↦ P.real {ω | refinedMseObjENNReal h Ptx S (N_m + 1)
        (Nat.succ_pos N_m) (fun i ↦ (m i ω).1) < ENNReal.ofReal (xStar + Δ)}) atTop (𝓝 1) := by
  simp_rw [fun N_m ↦ mse_multiRandom_refinedObj_prob_eq (Nat.succ_pos N_m) h hPtx S xStar Δ
    hindep hlaw]
  exact (tendsto_one_sub_one_sub_pow hpos (mseSuboptProb_range h Ptx S xStar Δ).2).comp
    (tendsto_add_atTop_nat 1)

/-- Explicit logarithmic bound for `H = mseSuboptProb h Ptx S xStar Δ`. -/
theorem mse_multiRandom_log_bound {K N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (S : ℕ) (xStar Δ : ℝ) (hpos : 0 < mseSuboptProb h Ptx S xStar Δ)
    {m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : ℕ, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    (mseSuboptProb h Ptx S xStar Δ = 1 → ∀ (N_m : ℕ) (hNm : 0 < N_m),
      P.real {ω | refinedMseObjENNReal h Ptx S N_m hNm (fun i ↦ (m i ω).1) <
        ENNReal.ofReal (xStar + Δ)} = 1) ∧
    (mseSuboptProb h Ptx S xStar Δ < 1 → ∀ {δ : ℝ}, 0 < δ → ∀ (N_m : ℕ) (hNm : 0 < N_m),
      Nat.floor (Real.log δ / Real.log (1 - mseSuboptProb h Ptx S xStar Δ)) < N_m →
      |P.real {ω | refinedMseObjENNReal h Ptx S N_m hNm (fun i ↦ (m i ω).1) <
        ENNReal.ofReal (xStar + Δ)} - 1| < δ) := by
  refine ⟨fun h1 N_m hNm ↦ ?_, fun hlt δ hδ N_m hNm hN ↦ ?_⟩ <;>
    rw [mse_multiRandom_refinedObj_prob_eq hNm h hPtx S xStar Δ hindep hlaw]
  · rw [h1, sub_self, zero_pow hNm.ne', sub_zero]
  · exact abs_one_sub_one_sub_pow_sub_one_lt hpos hlt hδ hN

/-! ### 4. Device-Count Multi-Randomization (Repaired Theorem 4) and Counterexamples -/

section DeviceMultiRandom
variable {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))

/-- Maximum number of selected devices across `N_m` unit-sphere candidate vectors. -/
def barLambdaMax {N_m : ℕ} (Ptx σSq mseBar : ℝ)
    (m : Fin N_m → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) : ℕ :=
  Finset.univ.sup (fun i : Fin N_m ↦ selectedDeviceCount h Ptx σSq mseBar (m i).1)
theorem barLambdaMax_def {N_m : ℕ} (Ptx σSq mseBar : ℝ)
    (m : Fin N_m → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    barLambdaMax h Ptx σSq mseBar m =
      Finset.univ.sup (fun i : Fin N_m ↦ selectedDeviceCount h Ptx σSq mseBar (m i).1) := by rfl

/-- Minimum number of selected devices across `N_m ≥ 1` unit-sphere candidate vectors. -/
def barLambdaMin {N_m : ℕ} (Ptx σSq mseBar : ℝ) (hNm : 0 < N_m)
    (m : Fin N_m → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hNm⟩, Finset.mem_univ _⟩
    (fun i : Fin N_m ↦ selectedDeviceCount h Ptx σSq mseBar (m i).1)
theorem barLambdaMin_def {N_m : ℕ} (Ptx σSq mseBar : ℝ) (hNm : 0 < N_m)
    (m : Fin N_m → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    barLambdaMin h Ptx σSq mseBar hNm m = Finset.univ.inf' ⟨⟨0, hNm⟩, Finset.mem_univ _⟩
      (fun i : Fin N_m ↦ selectedDeviceCount h Ptx σSq mseBar (m i).1) := by rfl

/-- Identification between `barLambdaMax` and `refinedSelectedCount`. -/
theorem barLambdaMax_eq_refinedSelectedCount (N_m : ℕ) (Ptx σSq mseBar : ℝ)
    (m : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    barLambdaMax h Ptx σSq mseBar (fun i : Fin N_m ↦ m i.1) =
      refinedSelectedCount h Ptx σSq mseBar N_m (fun i ↦ (m i).1) :=
  (refinedSelectedCount_eq_fin_sup h Ptx σSq mseBar N_m (fun i ↦ (m i).1)).symm

private lemma intCast_lt_barLambdaMax_iff {N_m : ℕ} (hNm : 0 < N_m) (Ptx σSq mseBar : ℝ)
    (m : Fin N_m → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (c : ℤ) :
    c < (barLambdaMax h Ptx σSq mseBar m : ℤ) ↔
      ∃ i : Fin N_m, c < (selectedDeviceCount h Ptx σSq mseBar (m i).1 : ℤ) := by
  have : Nonempty (Fin N_m) := ⟨⟨0, hNm⟩⟩
  let f : Fin N_m → ℕ := fun i ↦ selectedDeviceCount h Ptx σSq mseBar (m i).1
  rw [barLambdaMax_def]; change c < ((Finset.univ.sup f : ℕ) : ℤ) ↔ ∃ i : Fin N_m, c < (f i : ℤ)
  refine ⟨fun hlt ↦ ?_, fun ⟨i, hi⟩ ↦
    lt_of_lt_of_le hi (Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ i)))⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀] at hlt; exact ⟨i₀, hlt⟩

/-- Exact survival probability formula for `barLambdaMax` under `N_m ≥ 1` i.i.d. uniform sphere
draws. -/
theorem device_multiRandom_prob_eq {N_m : ℕ} [NeZero N] (hNm : 0 < N_m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ)
    {m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    P.real {ω | (γStar : ℤ) - (Ξ : ℤ) <
        (barLambdaMax h Ptx σSq mseBar (fun i ↦ m i ω) : ℤ)} =
      1 - (1 - deviceSuboptProb h Ptx σSq mseBar γStar Ξ) ^ N_m := by
  rw [show {ω | (γStar : ℤ) - (Ξ : ℤ) < (barLambdaMax h Ptx σSq mseBar (fun i ↦ m i ω) : ℤ)} =
      {ω | ∃ i : Fin N_m,
        (γStar : ℤ) - (Ξ : ℤ) < (selectedDeviceCount h Ptx σSq mseBar (m i ω).1 : ℤ)} from
      Set.ext fun ω ↦ intCast_lt_barLambdaMax_iff h hNm Ptx σSq mseBar (fun i ↦ m i ω) _,
    deviceSuboptProb_def]
  exact iid_exists_measureReal hindep hlaw
    (measurableSet_deviceSuboptSet h Ptx σSq mseBar γStar Ξ)

/-- Natural-number version of `device_multiRandom_prob_eq` when `Ξ ≤ γStar`. -/
theorem device_multiRandom_prob_nat_eq {N_m : ℕ} [NeZero N] (hNm : 0 < N_m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx σSq mseBar : ℝ) {γStar Ξ : ℕ} (hΞ : Ξ ≤ γStar)
    {m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    P.real {ω | γStar - Ξ < barLambdaMax h Ptx σSq mseBar (fun i ↦ m i ω)} =
      1 - (1 - deviceSuboptProb h Ptx σSq mseBar γStar Ξ) ^ N_m := by
  rw [show {ω | γStar - Ξ < barLambdaMax h Ptx σSq mseBar (fun i ↦ m i ω)} =
      {ω | (γStar : ℤ) - (Ξ : ℤ) < (barLambdaMax h Ptx σSq mseBar (fun i ↦ m i ω) : ℤ)} from
    by ext ω; simp only [Set.mem_ofPred_eq]; omega]
  exact device_multiRandom_prob_eq h hNm Ptx σSq mseBar γStar Ξ hindep hlaw

/-- Exact survival probability formula for `barLambdaMax` under `N_m ≥ 1` normalized i.i.d.
complex Gaussian draws. -/
theorem device_multiRandom_normalizedGaussian_prob_eq {N_m : ℕ} [NeZero N] (hNm : 0 < N_m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    {m₁ : Fin N_m → Ω → EuclideanSpace ℂ (Fin N)} (hindep : iIndepFun m₁ P)
    (hlaw : ∀ i : Fin N_m, HasLaw (m₁ i) (complexGaussianEuclideanMeasure N 1) P) :
    P.real {ω | (γStar : ℤ) - (Ξ : ℤ) <
        (barLambdaMax h Ptx σSq mseBar (fun i ↦ normalizeToSphere N e (m₁ i ω)) : ℤ)} =
      1 - (1 - deviceSuboptProb h Ptx σSq mseBar γStar Ξ) ^ N_m :=
  device_multiRandom_prob_eq h hNm Ptx σSq mseBar γStar Ξ
    (hindep.comp (fun _ ↦ normalizeToSphere N e) (fun _ ↦ measurable_normalizeToSphere N e))
    (fun i ↦ hasLaw_normalizeToSphere_complexGaussian (hlaw i) e)

/-- Unconditional unit probability when `Ξ ≥ γStar + 1`. -/
theorem deviceSuboptProb_eq_one_of_gt [NeZero N] (Ptx σSq mseBar : ℝ) {γStar Ξ : ℕ}
    (hgt : γStar < Ξ) : deviceSuboptProb h Ptx σSq mseBar γStar Ξ = 1 := by
  rw [deviceSuboptProb_def, show {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      (γStar : ℤ) - (Ξ : ℤ) < (selectedDeviceCount h Ptx σSq mseBar m.1 : ℤ)} = Set.univ from
    by ext m; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega, probReal_univ]

/-- Strict positivity `0 < J_{>}(Ξ; γStar) ≤ 1` under strict interior feasibility on the unit
sphere (`0 < Ptx`, `0 < σSq`, `0 < mseBar`). -/
theorem deviceSuboptProb_pos_of_strict [NeZero N] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar) (γStar Ξ : ℕ)
    (hwit : ∃ m₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      (γStar : ℤ) - (Ξ : ℤ) < (selectedDeviceCountStrict h Ptx σSq mseBar m₀.1 : ℤ)) :
    0 < deviceSuboptProb h Ptx σSq mseBar γStar Ξ ∧
      deviceSuboptProb h Ptx σSq mseBar γStar Ξ ≤ 1 := by
  obtain ⟨m₀, hm₀⟩ := hwit
  have hU_pos := uniformComplexSphereMeasure_isOpen_pos
    (isOpen_selectedDeviceCountStrict_gt h hPtx hσ hmse ((γStar : ℤ) - Ξ)) hm₀
  rw [deviceSuboptProb_def, measureReal_def]
  refine ⟨ENNReal.toReal_pos (lt_of_lt_of_le hU_pos (measure_mono fun m hm ↦
    lt_of_lt_of_le hm (Int.ofNat_le.mpr (selectedDeviceCountStrict_le h Ptx σSq mseBar m.1)))).ne'
    (measure_lt_top _ _).ne, by rw [← measureReal_def]; exact measureReal_le_one⟩

private lemma device_refinedSelectedCount_prob_eq {N_m : ℕ} [NeZero N] (hNm : 0 < N_m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ)
    {m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : ℕ, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    P.real {ω | (γStar : ℤ) - (Ξ : ℤ) <
        (refinedSelectedCount h Ptx σSq mseBar N_m (fun i ↦ (m i ω).1) : ℤ)} =
      1 - (1 - deviceSuboptProb h Ptx σSq mseBar γStar Ξ) ^ N_m := by
  simp_rw [← barLambdaMax_eq_refinedSelectedCount]
  exact device_multiRandom_prob_eq h hNm Ptx σSq mseBar γStar Ξ
    (hindep.precomp Fin.val_injective) (hlaw ·.1)

/-- Asymptotic convergence of the multi-randomization device-count maximum when `0 <
deviceSuboptProb h Ptx σSq mseBar γStar Ξ`. -/
theorem tendsto_device_multiRandom [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) (hpos : 0 < deviceSuboptProb h Ptx σSq mseBar γStar Ξ)
    {m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : ℕ, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    Tendsto (fun N_m : ℕ ↦ P.real {ω | (γStar : ℤ) - (Ξ : ℤ) <
        (refinedSelectedCount h Ptx σSq mseBar (N_m + 1) (fun i ↦ (m i ω).1) : ℤ)})
      atTop (𝓝 1) := by
  simp_rw [fun N_m ↦ device_refinedSelectedCount_prob_eq h (Nat.succ_pos N_m) Ptx σSq mseBar
    γStar Ξ hindep hlaw]
  exact (tendsto_one_sub_one_sub_pow hpos
    (deviceSuboptProb_range h Ptx σSq mseBar γStar Ξ).2).comp (tendsto_add_atTop_nat 1)

/-- Explicit logarithmic bound for `J = deviceSuboptProb` under multi-randomization. -/
theorem device_multiRandom_log_bound [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx σSq mseBar : ℝ) (γStar Ξ : ℕ) (hpos : 0 < deviceSuboptProb h Ptx σSq mseBar γStar Ξ)
    {m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1} (hindep : iIndepFun m P)
    (hlaw : ∀ i : ℕ, HasLaw (m i) (uniformComplexSphereMeasure N) P) :
    (deviceSuboptProb h Ptx σSq mseBar γStar Ξ = 1 → ∀ (N_m : ℕ), 0 < N_m →
      P.real {ω | (γStar : ℤ) - (Ξ : ℤ) <
        (refinedSelectedCount h Ptx σSq mseBar N_m (fun i ↦ (m i ω).1) : ℤ)} = 1) ∧
    (deviceSuboptProb h Ptx σSq mseBar γStar Ξ < 1 → ∀ {δ : ℝ}, 0 < δ → ∀ (N_m : ℕ), 0 < N_m →
      Nat.floor (Real.log δ /
        Real.log (1 - deviceSuboptProb h Ptx σSq mseBar γStar Ξ)) < N_m →
      |P.real {ω | (γStar : ℤ) - (Ξ : ℤ) <
        (refinedSelectedCount h Ptx σSq mseBar N_m (fun i ↦ (m i ω).1) : ℤ)} - 1| < δ) := by
  refine ⟨fun h1 N_m hNm ↦ ?_, fun hlt δ hδ N_m hNm hN ↦ ?_⟩ <;>
    rw [device_refinedSelectedCount_prob_eq h hNm Ptx σSq mseBar γStar Ξ hindep hlaw]
  · rw [h1, sub_self, zero_pow hNm.ne', sub_zero]
  · exact abs_one_sub_one_sub_pow_sub_one_lt hpos hlt hδ hN

end DeviceMultiRandom

/-! #### Three Counterexamples to the Verbatim Printed Theorem 4 (`thm:random_ana-1`) -/

/-- Orthogonal two-device channel realization `(2, 0)` and `(0, 2)` with strict interior
feasibility at the balanced unit vector. -/
def exChannelPos : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![(2 : ℂ), 0]
  | 1 => WithLp.toLp 2 ![0, (2 : ℂ)]
@[simp] theorem exChannelPos_zero : exChannelPos 0 = WithLp.toLp 2 ![(2 : ℂ), 0] := by rfl
@[simp] theorem exChannelPos_one : exChannelPos 1 = WithLp.toLp 2 ![0, (2 : ℂ)] := by rfl

/-- Orthogonal two-device channel realization `(√2, 0)` and `(0, √2)` whose optimal feasible set
has measure zero on the unit sphere. -/
def exChannelBoundary : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ), 0]
  | 1 => WithLp.toLp 2 ![0, (Real.sqrt 2 : ℂ)]
@[simp] theorem exChannelBoundary_zero :
    exChannelBoundary 0 = WithLp.toLp 2 ![(Real.sqrt 2 : ℂ), 0] := by rfl
@[simp] theorem exChannelBoundary_one :
    exChannelBoundary 1 = WithLp.toLp 2 ![0, (Real.sqrt 2 : ℂ)] := by rfl

private def exBalancedUnitVec : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.sq_sqrt zero_le_two]; norm_num⟩

private def exAxisUnitVec : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![(1 : ℂ), 0], mem_sphere_zero_iff_norm.mpr <| by rw [← sq_eq_sq₀
    (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp⟩

private lemma channelPower_vec2 (c : ℝ) (hc : 0 ≤ c) (k : Fin 2)
    (m : EuclideanSpace ℂ (Fin 2)) :
    channelPower m (WithLp.toLp 2 (if k = 0 then ![(c : ℂ), 0] else ![0, (c : ℂ)])) =
      c ^ 2 * ‖m k‖ ^ 2 := by
  have hin : inner ℂ m (WithLp.toLp 2 (if k = 0 then ![(c : ℂ), 0] else ![0, (c : ℂ)])) =
      (c : ℂ) * star (m k) := by
    fin_cases k <;>
    · rw [← channelInner_def, channelInner_eq_sum, Fin.sum_univ_two]; simp [mul_comm]
  rw [channelPower_def, hin, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg hc, mul_pow]

private lemma channelPower_exChannelPos (k : Fin 2) (m : EuclideanSpace ℂ (Fin 2)) :
    channelPower m (exChannelPos k) = 4 * ‖m k‖ ^ 2 := by
  have h := channelPower_vec2 2 zero_le_two k m; norm_num at h; fin_cases k <;> simpa using h

private lemma channelPower_exChannelBoundary (k : Fin 2) (m : EuclideanSpace ℂ (Fin 2)) :
    channelPower m (exChannelBoundary k) = 2 * ‖m k‖ ^ 2 := by
  have h := channelPower_vec2 (Real.sqrt 2) (Real.sqrt_nonneg 2) k m
  rw [Real.sq_sqrt zero_le_two] at h; fin_cases k <;> simpa using h

private lemma exBalancedUnitVec_coords :
    ‖exBalancedUnitVec.1 0‖ ^ 2 = 1 / 2 ∧ ‖exBalancedUnitVec.1 1‖ ^ 2 = 1 / 2 := by
  have hsq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt zero_le_two]
  dsimp only [exBalancedUnitVec]; exact ⟨hsq, hsq⟩

private lemma exChannelPos_optSelectedCount :
    optSelectedCount exChannelPos 1 1 1 = 2 ∧
    selectedDeviceCountStrict exChannelPos 1 1 1 exBalancedUnitVec.1 = 2 := by
  obtain ⟨h0, h1⟩ := exBalancedUnitVec_coords
  have hs : selectedDeviceCountStrict exChannelPos 1 1 1 exBalancedUnitVec.1 = 2 := by
    rw [selectedDeviceCountStrict_def, selectedDeviceFinsetStrict_def,
      Finset.filter_eq_self.mpr fun k _ ↦ by
        rw [deviceMseENNReal_lt_iff_channelPower
          (mem_sphere_zero_iff_norm.mp exBalancedUnitVec.2) one_pos one_pos one_pos,
          channelPower_exChannelPos]; fin_cases k <;> (dsimp; linarith),
      Finset.card_univ, Fintype.card_fin]
  exact ⟨le_antisymm (optSelectedCount_le_card exChannelPos 1 1 1)
    ((hs.symm.trans_le (selectedDeviceCountStrict_le _ _ _ _ _)).trans
      (selectedDeviceCount_le_optSelectedCount _ _ _ _ exBalancedUnitVec.2)), hs⟩

private lemma infinitePi_sphere2_law :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ uniformComplexSphereMeasure 2) ∧
    iIndepFun (fun i (ω : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ uniformComplexSphereMeasure 2) ∧
    ∀ i : ℕ, HasLaw (fun ω : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ ω i)
      (uniformComplexSphereMeasure 2)
      (Measure.infinitePi fun _ : ℕ ↦ uniformComplexSphereMeasure 2) :=
  ⟨inferInstance, iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id, fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩⟩

private lemma measurableSet_exChannelPos_gt_one :
    MeasurableSet {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      2 - 1 < selectedDeviceCount exChannelPos 1 1 1 m.1} := by
  convert measurableSet_deviceSuboptSet exChannelPos 1 1 1 2 1 using 1
  ext m; simp only [Set.mem_ofPred_eq]; omega

private lemma counterexample_min_prob (N_m : ℕ) (hNm : 0 < N_m) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hindep : iIndepFun m P)
    (hlaw : ∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure 2) P) :
    P.real {ω | 2 - 1 < barLambdaMin exChannelPos 1 1 1 hNm (fun i ↦ m i ω)} =
      (deviceSuboptProb exChannelPos 1 1 1 2 1) ^ N_m := by
  have : Nonempty (Fin N_m) := ⟨⟨0, hNm⟩⟩
  rw [show {ω | 2 - 1 < barLambdaMin exChannelPos 1 1 1 hNm (fun i ↦ m i ω)} =
      {ω | ∀ i : Fin N_m, m i ω ∈ {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        2 - 1 < selectedDeviceCount exChannelPos 1 1 1 u.1}} from by
      ext ω; simp only [Set.mem_ofPred_eq]; rw [barLambdaMin_def]
      exact (Finset.lt_inf'_iff _).trans (by simp),
    deviceSuboptProb_eq_nat exChannelPos 1 1 1 (by omega : 1 ≤ 2)]
  exact iid_forall_measureReal hindep hlaw measurableSet_exChannelPos_gt_one

/-- First counterexample (minimum instead of maximum across draws): on orthogonal channels
`(2, 0)` and `(0, 2)` with unit parameters, `optSelectedCount = 2` yet `J_{>}(1; 2) < 1`, so
the probability that `barLambdaMin` exceeds `2 - 1` equals `p ^ N_m` and converges to `0`. -/
theorem counterexample_min_of_thm_random_ana_1 :
    let h := exChannelPos
    optSelectedCount h 1 1 1 = 2 ∧ deviceSuboptProb h 1 1 1 2 1 < 1 ∧
    (∀ (N_m : ℕ) (hNm : 0 < N_m) {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P]
      (m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      iIndepFun m P →
      (∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure 2) P) →
      P.real {ω | 2 - 1 < barLambdaMin h 1 1 1 hNm (fun i ↦ m i ω)} =
        (deviceSuboptProb h 1 1 1 2 1) ^ N_m) ∧
    (let Ω := ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
     let P : Measure Ω := Measure.infinitePi fun _ ↦ uniformComplexSphereMeasure 2
     IsProbabilityMeasure P ∧
     Tendsto (fun N_m : ℕ ↦ P.real {ω | 2 - 1 <
       barLambdaMin h 1 1 1 (Nat.succ_pos N_m) (fun i : Fin (N_m + 1) ↦ ω i.1)})
       atTop (𝓝 0)) := by
  let V : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    {m | channelPower m.1 (exChannelPos 1) < 1}
  have hV_mem : exAxisUnitVec ∈ V := by
    change channelPower exAxisUnitVec.1 (exChannelPos 1) < 1
    rw [channelPower_exChannelPos]; dsimp only [exAxisUnitVec]; simp
  have hV_pos : 0 < (uniformComplexSphereMeasure 2).real V := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (uniformComplexSphereMeasure_isOpen_pos
      (isOpen_Iio.preimage (continuous_channelPower_sphere (exChannelPos 1))) hV_mem).ne'
      (measure_lt_top _ _).ne
  have hV_sub : V ⊆ {m | 2 - 1 < selectedDeviceCount exChannelPos 1 1 1 m.1}ᶜ :=
    fun m hmV hmA ↦ by
      have hnot1 : (1 : Fin 2) ∉ selectedDeviceFinset exChannelPos 1 1 1 m.1 := by
        rw [selectedDeviceFinset_eq_filter_channelPower exChannelPos
          (mem_sphere_zero_iff_norm.mp m.2) one_pos one_pos one_pos, Finset.mem_filter]
        intro hmem; change channelPower m.1 (exChannelPos 1) < 1 at hmV; linarith [hmem.2]
      have hcard : (selectedDeviceFinset exChannelPos 1 1 1 m.1).card ≤ 1 :=
        (Finset.card_le_card fun k hk ↦ by
          fin_cases k <;> [simp; exact (hnot1 hk).elim]).trans_eq (Finset.card_singleton 0)
      change 2 - 1 < (selectedDeviceFinset exChannelPos 1 1 1 m.1).card at hmA; omega
  have hp_lt : deviceSuboptProb exChannelPos 1 1 1 2 1 < 1 := by
    rw [deviceSuboptProb_eq_nat exChannelPos 1 1 1 (by omega : 1 ≤ 2)]
    have hc := measureReal_add_measureReal_compl (μ := uniformComplexSphereMeasure 2)
      measurableSet_exChannelPos_gt_one
    rw [probReal_univ] at hc
    linarith [measureReal_mono hV_sub (measure_ne_top (uniformComplexSphereMeasure 2) _)]
  refine ⟨exChannelPos_optSelectedCount.1, hp_lt, by
    intro N_m hNm Ω _ P _ m hind hlaw
    exact @counterexample_min_prob N_m hNm Ω _ P m hind hlaw, ?_⟩
  intro Ω P; obtain ⟨hP, hind, hlaw⟩ := infinitePi_sphere2_law; refine ⟨hP, ?_⟩
  simp_rw [fun N_m ↦ @counterexample_min_prob (N_m + 1) (Nat.succ_pos N_m) Ω _ P
    (fun i ω ↦ ω i.1) (hind.precomp Fin.val_injective) (hlaw ·.1)]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hp_lt).comp
    (tendsto_add_atTop_nat 1)

/-- Second counterexample (zero gap parameter): for every channel realization, parameter tuple,
and `N_m ≥ 1` unit-sphere draws, neither `barLambdaMax` nor `barLambdaMin` can strictly exceed
`optSelectedCount - 0`, so both probabilities are identically `0`. -/
theorem counterexample_xi_zero_of_thm_random_ana_1 {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    let γStar := optSelectedCount h Ptx σSq mseBar
    (∀ (N_m : ℕ) (hNm : 0 < N_m),
      P.real {ω | γStar - 0 < barLambdaMax h Ptx σSq mseBar (fun i : Fin N_m ↦ m i.1 ω)} = 0 ∧
      P.real {ω | γStar - 0 < barLambdaMin h Ptx σSq mseBar hNm
        (fun i : Fin N_m ↦ m i.1 ω)} = 0) ∧
    (¬ Tendsto (fun N_m : ℕ ↦ P.real {ω | γStar - 0 <
        barLambdaMax h Ptx σSq mseBar (fun i : Fin (N_m + 1) ↦ m i.1 ω)}) atTop (𝓝 1)) := by
  intro γStar
  have he1 (N_m : ℕ) :
      {ω | γStar - 0 < barLambdaMax h Ptx σSq mseBar (fun i : Fin N_m ↦ m i.1 ω)} = ∅ := by
    ext ω; simp only [Nat.sub_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_lt, barLambdaMax_def]
    exact Finset.sup_le fun i _ ↦ selectedDeviceCount_le_optSelectedCount _ _ _ _ (m i.1 ω).2
  refine ⟨fun N_m hNm ↦ ⟨by rw [he1, measureReal_empty], by
    rw [show {ω | γStar - 0 < barLambdaMin h Ptx σSq mseBar hNm (fun i : Fin N_m ↦ m i.1 ω)}
      = ∅ from by
        ext ω; simp only [Nat.sub_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt, barLambdaMin_def]
        exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, hNm⟩ : Fin N_m))).trans
          (selectedDeviceCount_le_optSelectedCount _ _ _ _ (m 0 ω).2),
      measureReal_empty]⟩, fun ht ↦ ?_⟩
  simp_rw [he1, measureReal_empty] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

private lemma measurableSet_sphere2_coord_sq_eq_half :
    MeasurableSet {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | ‖m.1 0‖ ^ 2 = 1 / 2} :=
  (isClosed_eq (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).comp
    continuous_subtype_val).norm.pow 2) continuous_const).measurableSet

private lemma uniformComplexSphereMeasure_two_coord_sq_eq_half :
    (uniformComplexSphereMeasure 2)
      {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | ‖m.1 0‖ ^ 2 = 1 / 2} = 0 := by
  let ν : Measure (Fin 2 → ℂ) := Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure)
  have hlaw_toLp : HasLaw (WithLp.toLp 2 : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2))
      (complexGaussianEuclideanMeasure 2 1) ν :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).measurable.aemeasurable, by
      rw [complexGaussianEuclideanMeasure_def,
        show ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 from by simp,
        properComplexGaussianMeasure_zero_one_eq_pi]⟩
  have hlaw_norm := hasLaw_normalizeToSphere_complexGaussian hlaw_toLp exAxisUnitVec
  have hpre : (fun z : Fin 2 → ℂ ↦ normalizeToSphere 2 exAxisUnitVec (WithLp.toLp 2 z)) ⁻¹'
      {m | ‖m.1 0‖ ^ 2 = 1 / 2} ⊆ {z : Fin 2 → ℂ | ‖z 0‖ ^ 2 = ‖z 1‖ ^ 2} := fun z hz ↦ by
    change ‖(normalizeToSphere 2 exAxisUnitVec (WithLp.toLp 2 z)).1 0‖ ^ 2 = 1 / 2 at hz
    by_cases hz0 : WithLp.toLp 2 z = 0
    · rw [normalizeToSphere_def] at hz; simp only [hz0, ↓reduceIte] at hz
      change ‖(1 : ℂ)‖ ^ 2 = 1 / 2 at hz; norm_num at hz
    · rw [normalizeToSphere_of_ne_zero 2 exAxisUnitVec hz0] at hz
      have hns : ‖WithLp.toLp 2 z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hpos : 0 < ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := hns ▸ sq_pos_of_pos (norm_pos_iff.mpr hz0)
      change ‖((‖WithLp.toLp 2 z‖⁻¹ : ℝ) : ℂ) * z 0‖ ^ 2 = 1 / 2 at hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        mul_pow, inv_pow, hns, ← div_eq_inv_mul, div_eq_iff hpos.ne'] at hz
      change ‖z 0‖ ^ 2 = ‖z 1‖ ^ 2; linarith
  have hind_01 : IndepFun (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2) (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2) ν :=
    ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ stdComplexGaussianMeasure) fun _ ↦
      aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      (by fun_prop : Measurable fun w : ℂ ↦ ‖w‖ ^ 2)
      (by fun_prop : Measurable fun w : ℂ ↦ ‖w‖ ^ 2)
  have hlaw_sq (i : Fin 2) : HasLaw (fun z : Fin 2 → ℂ ↦ ‖z i‖ ^ 2) (expMeasure 1) ν :=
    (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ ‖w‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).comp
      (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) i).hasLaw
  have hD_meas : MeasurableSet ({p : ℝ × ℝ | p.1 = p.2}) :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hprod_zero : ((expMeasure 1).prod (expMeasure 1)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have := isProbabilityMeasure_expMeasure one_pos; rw [Measure.prod_apply hD_meas]; simp
  have hν_zero : ν {z : Fin 2 → ℂ | ‖z 0‖ ^ 2 = ‖z 1‖ ^ 2} = 0 := by
    rw [show {z : Fin 2 → ℂ | ‖z 0‖ ^ 2 = ‖z 1‖ ^ 2} =
        (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from rfl,
      ← Measure.map_apply (by fun_prop) hD_meas, (indepFun_iff_map_prod_eq_prod_map_map
        (hlaw_sq 0).aemeasurable (hlaw_sq 1).aemeasurable).mp hind_01,
      (hlaw_sq 0).map_eq, (hlaw_sq 1).map_eq, hprod_zero]
  rw [← hlaw_norm.measure_eq measurableSet_sphere2_coord_sq_eq_half]
  exact measure_mono_null hpre hν_zero

private lemma exChannelBoundary_char (m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    2 - 1 < selectedDeviceCount exChannelBoundary 1 1 1 m.1 ↔ ‖m.1 0‖ ^ 2 = 1 / 2 := by
  have hm_norm : ‖m.1‖ = 1 := mem_sphere_zero_iff_norm.mp m.2
  have hnorm_sum : ‖m.1 0‖ ^ 2 + ‖m.1 1‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hm_norm] using
      (EuclideanSpace.norm_sq_eq m.1).symm
  have hle2 := selectedDeviceCount_le_card exChannelBoundary 1 1 1 m.1
  rw [show 2 - 1 = 1 from rfl, show (1 < selectedDeviceCount exChannelBoundary 1 1 1 m.1 ↔
      selectedDeviceCount exChannelBoundary 1 1 1 m.1 = 2) by omega]
  change (selectedDeviceFinset exChannelBoundary 1 1 1 m.1).card = 2 ↔ _
  rw [selectedDeviceFinset_eq_filter_channelPower exChannelBoundary
      hm_norm one_pos one_pos one_pos]
  refine ⟨fun hcard ↦ ?_, fun hsq ↦ ?_⟩
  · have huniv := Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin 2).symm)
    have hk (k : Fin 2) : 1 ≤ channelPower m.1 (exChannelBoundary k) := by
      have hmk : k ∈ Finset.univ.filter
          (fun k ↦ 1 / (1 * 1) ≤ channelPower m.1 (exChannelBoundary k)) := by
        rw [huniv]; exact Finset.mem_univ k
      linarith [(Finset.mem_filter.mp hmk).2]
    have h0 := hk 0; have h1 := hk 1; rw [channelPower_exChannelBoundary] at h0 h1; linarith
  · rw [Finset.filter_eq_self.mpr fun k _ ↦ by
        rw [channelPower_exChannelBoundary]; fin_cases k <;> (dsimp; linarith),
      Finset.card_univ, Fintype.card_fin]

private lemma counterexample_boundary_prob (N_m : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hlaw : ∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure 2) P) :
    P.real {ω | 2 - 1 < barLambdaMax exChannelBoundary 1 1 1 (fun i ↦ m i ω)} = 0 := by
  rcases Nat.eq_zero_or_pos N_m with rfl | hNm
  · rw [show {ω | 2 - 1 < barLambdaMax exChannelBoundary 1 1 1 (fun i : Fin 0 ↦ m i ω)} = ∅ from
        by ext ω; simp [barLambdaMax_def], measureReal_empty]
  · rw [measureReal_def, measure_mono_null (show _ ⊆ ⋃ i : Fin N_m, (m i) ⁻¹'
        {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | ‖u.1 0‖ ^ 2 = 1 / 2} from
      fun ω hω ↦ by
        obtain ⟨i, hi⟩ := (intCast_lt_barLambdaMax_iff exChannelBoundary hNm 1 1 1 _ 1).mp
          (by exact_mod_cast hω : (1 : ℤ) < _)
        exact Set.mem_iUnion.mpr ⟨i, (exChannelBoundary_char (m i ω)).mp (by exact_mod_cast hi)⟩)
      (measure_iUnion_null fun i ↦ by
        change P {ω | ‖(m i ω).1 0‖ ^ 2 = 1 / 2} = 0
        rw [(hlaw i).measure_eq measurableSet_sphere2_coord_sq_eq_half]
        exact uniformComplexSphereMeasure_two_coord_sq_eq_half), ENNReal.toReal_zero]

/-- Third counterexample (boundary gap with exact equality): on orthogonal channels `(√2, 0)` and
`(0, √2)` with unit parameters, `optSelectedCount = 2`, yet `Λ(m) = 2 ↔ ‖m₀‖^2 = 1/2` has
`uniformComplexSphereMeasure` measure `0`, so `J_{>}(1; 2) = 0` and `P(barLambdaMax > 1) = 0`. -/
theorem counterexample_boundary_xi_one_of_thm_random_ana_1 :
    let h := exChannelBoundary
    optSelectedCount h 1 1 1 = 2 ∧
    (∀ m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      2 - 1 < selectedDeviceCount h 1 1 1 m.1 ↔ ‖m.1 0‖ ^ 2 = 1 / 2) ∧
    deviceSuboptProb h 1 1 1 2 1 = 0 ∧
    (∀ (N_m : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (m : Fin N_m → Ω → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      (∀ i : Fin N_m, HasLaw (m i) (uniformComplexSphereMeasure 2) P) →
      P.real {ω | 2 - 1 < barLambdaMax h 1 1 1 (fun i ↦ m i ω)} = 0) ∧
    (let Ω := ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
     let P : Measure Ω := Measure.infinitePi fun _ ↦ uniformComplexSphereMeasure 2
     IsProbabilityMeasure P ∧
     Tendsto (fun N_m : ℕ ↦ P.real {ω | 2 - 1 <
       barLambdaMax h 1 1 1 (fun i : Fin N_m ↦ ω i.1)}) atTop (𝓝 0)) := by
  have hopt : optSelectedCount exChannelBoundary 1 1 1 = 2 := by
    have h2 := (exChannelBoundary_char exBalancedUnitVec).mpr exBalancedUnitVec_coords.1
    have hle := optSelectedCount_le_card exChannelBoundary 1 1 1
    have hge := selectedDeviceCount_le_optSelectedCount exChannelBoundary
      1 1 1 exBalancedUnitVec.2
    omega
  have hJ0 : deviceSuboptProb exChannelBoundary 1 1 1 2 1 = 0 := by
    rw [deviceSuboptProb_eq_nat exChannelBoundary 1 1 1 (by omega : 1 ≤ 2),
      show {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        2 - 1 < selectedDeviceCount exChannelBoundary 1 1 1 m.1} =
        {m : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | ‖m.1 0‖ ^ 2 = 1 / 2}
        from Set.ext exChannelBoundary_char,
      measureReal_def, uniformComplexSphereMeasure_two_coord_sq_eq_half, ENNReal.toReal_zero]
  refine ⟨hopt, exChannelBoundary_char, hJ0,
    by intro N_m Ω _ P _ m hlaw; exact @counterexample_boundary_prob N_m Ω _ P m hlaw, ?_⟩
  intro Ω P; obtain ⟨hP, _, hlaw⟩ := infinitePi_sphere2_law
  rw [show (fun N_m : ℕ ↦ P.real {ω : Ω | 2 - 1 <
      barLambdaMax exChannelBoundary 1 1 1 (fun i : Fin N_m ↦ ω i.1)}) = fun _ ↦ 0 from
    funext fun N_m ↦ @counterexample_boundary_prob N_m Ω _ P (fun i ω ↦ ω i.1) (hlaw ·.1)]
  exact ⟨hP, tendsto_const_nhds⟩

/-! ### 5. Section V.C Observations and Joint Non-Vacuity Witnesses -/

section Observations
variable {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))

/-- Monotonicity of $H(\Delta; x^*)$ with respect to $\Delta$. -/
theorem monotone_mseSuboptProb [NeZero N] (Ptx : ℝ) (S : ℕ) (xStar : ℝ) :
    Monotone (mseSuboptProb h Ptx S xStar) := fun _ _ hle ↦ by
  rw [mseSuboptProb_def, mseSuboptProb_def]
  exact measureReal_mono fun m hm ↦ lt_of_lt_of_le hm (ENNReal.ofReal_le_ofReal (by linarith))

/-- Monotonicity of $J_{>}(\Xi; \gamma^*)$ with respect to $\Xi$. -/
theorem monotone_deviceSuboptProb [NeZero N] (Ptx σSq mseBar : ℝ) (γStar : ℕ) :
    Monotone (deviceSuboptProb h Ptx σSq mseBar γStar) := fun Ξ₁ Ξ₂ hle ↦ by
  rw [deviceSuboptProb_def, deviceSuboptProb_def]
  refine measureReal_mono fun m hm ↦ ?_
  have : (Ξ₁ : ℤ) ≤ (Ξ₂ : ℤ) := Int.ofNat_le.mpr hle
  change (γStar : ℤ) - (Ξ₂ : ℤ) < _; change (γStar : ℤ) - (Ξ₁ : ℤ) < _ at hm; linarith

/-- Generalized inverse $H^{-1}(q; x^*) = \inf\{\Delta > 0 \mid q \le H(\Delta; x^*)\}$. -/
def mseInverseThreshold (Ptx : ℝ) (S : ℕ) (xStar q : ℝ) : ℝ :=
  sInf {Δ : ℝ | 0 < Δ ∧ q ≤ mseSuboptProb h Ptx S xStar Δ}
theorem mseInverseThreshold_def (Ptx : ℝ) (S : ℕ) (xStar q : ℝ) :
    mseInverseThreshold h Ptx S xStar q =
      sInf {Δ : ℝ | 0 < Δ ∧ q ≤ mseSuboptProb h Ptx S xStar Δ} := by rfl

/-- Generalized inverse $J_{>}^{-1}(q; \gamma^*) = \inf\{\Xi \in \mathbb{N} \mid q \le
J_{>}(\Xi; \gamma^*)\}$. -/
def deviceInverseThreshold (Ptx σSq mseBar : ℝ) (γStar : ℕ) (q : ℝ) : ℕ :=
  sInf {Ξ : ℕ | q ≤ deviceSuboptProb h Ptx σSq mseBar γStar Ξ}
theorem deviceInverseThreshold_def (Ptx σSq mseBar : ℝ) (γStar : ℕ) (q : ℝ) :
    deviceInverseThreshold h Ptx σSq mseBar γStar q =
      sInf {Ξ : ℕ | q ≤ deviceSuboptProb h Ptx σSq mseBar γStar Ξ} := by rfl

end Observations

/-- For `0 < δ ≤ 1`, $\delta^{1/N_m}$ is monotone nondecreasing in `N_m ≥ 1`. -/
theorem monotone_rpow_inv_nat {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {N₁ N₂ : ℕ} (hN1 : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    δ ^ (1 / (N₁ : ℝ)) ≤ δ ^ (1 / (N₂ : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
    (one_div_le_one_div_of_le (by exact_mod_cast hN1) (by exact_mod_cast hN))

/-- For `0 < δ ≤ 1`, $1 - \delta^{1/N_m}$ is antitone (monotone nonincreasing) in `N_m ≥ 1`. -/
theorem antitone_one_sub_rpow_inv_nat {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {N₁ N₂ : ℕ} (hN1 : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    1 - δ ^ (1 / (N₂ : ℝ)) ≤ 1 - δ ^ (1 / (N₁ : ℝ)) :=
  sub_le_sub_left (monotone_rpow_inv_nat hδ0 hδ1 hN1 hN) 1

/-- Exact inversion equivalence $(1 - p)^{N_m} < \delta \iff 1 - \delta^{1/N_m} < p$. -/
theorem rpow_inv_nat_threshold_iff {p δ : ℝ} (hp1 : p < 1) (hδ0 : 0 < δ)
    {N_m : ℕ} (hNm : 1 ≤ N_m) : (1 - p) ^ N_m < δ ↔ 1 - δ ^ (1 / (N_m : ℝ)) < p := by
  have hNpos : (0 : ℝ) < N_m := by exact_mod_cast hNm
  have hq0 : 0 < 1 - p := by linarith
  have hrpow : (1 - p) ^ N_m < δ ↔ 1 - p < δ ^ (1 / (N_m : ℝ)) := by
    rw [← Real.rpow_natCast (1 - p) N_m,
      ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hq0.le _) hδ0.le (one_div_pos.mpr hNpos),
      ← Real.rpow_mul hq0.le, mul_one_div_cancel hNpos.ne', Real.rpow_one]
  exact hrpow.trans sub_lt_comm

/-- Generalized inverse `mseInverseThreshold` is monotone in `q` and hence antitone in `N_m`
along `q = 1 - δ ^ (1 / N_m)`. -/
theorem mseInverseThreshold_mono_and_antitone {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (S : ℕ) (xStar : ℝ) :
    (∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ →
      {Δ : ℝ | 0 < Δ ∧ q₂ ≤ mseSuboptProb h Ptx S xStar Δ}.Nonempty →
      mseInverseThreshold h Ptx S xStar q₁ ≤ mseInverseThreshold h Ptx S xStar q₂) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {N₁ N₂ : ℕ}, 1 ≤ N₁ → N₁ ≤ N₂ →
      {Δ : ℝ | 0 < Δ ∧ 1 - δ ^ (1 / (N₁ : ℝ)) ≤ mseSuboptProb h Ptx S xStar Δ}.Nonempty →
      mseInverseThreshold h Ptx S xStar (1 - δ ^ (1 / (N₂ : ℝ))) ≤
        mseInverseThreshold h Ptx S xStar (1 - δ ^ (1 / (N₁ : ℝ)))) := by
  have hm {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
      (hne : {Δ : ℝ | 0 < Δ ∧ q₂ ≤ mseSuboptProb h Ptx S xStar Δ}.Nonempty) :
      mseInverseThreshold h Ptx S xStar q₁ ≤ mseInverseThreshold h Ptx S xStar q₂ := by
    rw [mseInverseThreshold_def, mseInverseThreshold_def]
    exact csInf_le_csInf ⟨0, fun _ hΔ ↦ hΔ.1.le⟩ hne fun _ ⟨hpos, hge⟩ ↦ ⟨hpos, hq.trans hge⟩
  exact ⟨hm, fun hδ0 hδ1 _ _ hN1 hN hne ↦ hm (antitone_one_sub_rpow_inv_nat hδ0 hδ1 hN1 hN) hne⟩

/-- Generalized inverse `deviceInverseThreshold` is monotone in `q` and hence antitone in `N_m`
along `q = 1 - δ ^ (1 / N_m)`. -/
theorem deviceInverseThreshold_mono_and_antitone {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar : ℝ) (γStar : ℕ) :
    (∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ →
      {Ξ : ℕ | q₂ ≤ deviceSuboptProb h Ptx σSq mseBar γStar Ξ}.Nonempty →
      deviceInverseThreshold h Ptx σSq mseBar γStar q₁ ≤
        deviceInverseThreshold h Ptx σSq mseBar γStar q₂) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {N₁ N₂ : ℕ}, 1 ≤ N₁ → N₁ ≤ N₂ →
      {Ξ : ℕ | 1 - δ ^ (1 / (N₁ : ℝ)) ≤
        deviceSuboptProb h Ptx σSq mseBar γStar Ξ}.Nonempty →
      deviceInverseThreshold h Ptx σSq mseBar γStar (1 - δ ^ (1 / (N₂ : ℝ))) ≤
        deviceInverseThreshold h Ptx σSq mseBar γStar (1 - δ ^ (1 / (N₁ : ℝ)))) := by
  have hm {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
      (hne : {Ξ : ℕ | q₂ ≤ deviceSuboptProb h Ptx σSq mseBar γStar Ξ}.Nonempty) :
      deviceInverseThreshold h Ptx σSq mseBar γStar q₁ ≤
        deviceInverseThreshold h Ptx σSq mseBar γStar q₂ := by
    rw [deviceInverseThreshold_def, deviceInverseThreshold_def]
    exact Nat.sInf_le (hq.trans (Nat.sInf_mem hne))
  exact ⟨hm, fun hδ0 hδ1 _ _ hN1 hN hne ↦ hm (antitone_one_sub_rpow_inv_nat hδ0 hδ1 hN1 hN) hne⟩

/-- Joint non-vacuity witness on `K = 2, N = 2, S = 1, Ptx = 1, σSq = 1, mseBar = 1` with
explicit channel vectors `(2, 0)` and `(0, 2)` and infinite product probability space over
`uniformComplexSphereMeasure 2`. -/
theorem joint_nonvacuity_witness :
    let h := exChannelPos
    let Ω := ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
    let P : Measure Ω := Measure.infinitePi fun _ ↦ uniformComplexSphereMeasure 2
    IsProbabilityMeasure P ∧
    iIndepFun (fun i (ω : Ω) ↦ ω i) P ∧
    (∀ i : ℕ, HasLaw (fun ω : Ω ↦ ω i) (uniformComplexSphereMeasure 2) P) ∧
    0 < optMseGain h 1 1 ∧ 0 < optMseReal h 1 1 ∧ optSelectedCount h 1 1 1 = 2 ∧
    (∀ Δ : ℝ, 0 < Δ → 0 < mseSuboptProb h 1 1 (optMseReal h 1 1) Δ ∧
      Tendsto (fun N_m : ℕ ↦ P.real {ω : Ω |
        refinedMseObjENNReal h 1 1 (N_m + 1) (Nat.succ_pos N_m) (fun i ↦ (ω i).1) <
          ENNReal.ofReal (optMseReal h 1 1 + Δ)}) atTop (𝓝 1)) ∧
    0 < deviceSuboptProb h 1 1 1 2 1 ∧
    Tendsto (fun N_m : ℕ ↦ P.real {ω : Ω | (2 : ℤ) - (1 : ℤ) <
      (refinedSelectedCount h 1 1 1 (N_m + 1) (fun i ↦ (ω i).1) : ℤ)}) atTop (𝓝 1) := by
  intro h Ω P; obtain ⟨hP, hind, hlaw⟩ := infinitePi_sphere2_law
  have hcard : 1 ≤ (Finset.univ.filter (fun k : Fin 2 ↦ h k ≠ 0)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun hz ↦ by
      have h00 := congrArg (fun v ↦ v 0) hz; dsimp only [h] at h00; simp at h00⟩⟩
  have hgain := optMseGain_pos_of_card_ne_zero h one_pos le_rfl (by omega : 1 ≤ 2) hcard
  have hdev : 0 < deviceSuboptProb h 1 1 1 2 1 :=
    (deviceSuboptProb_pos_of_strict h one_pos one_pos one_pos 2 1
      ⟨exBalancedUnitVec, by rw [exChannelPos_optSelectedCount.2]; norm_num⟩).1
  exact ⟨hP, hind, hlaw, hgain,
    (optMseENNReal_eq_ofReal_optMseReal h zero_le_one le_rfl (by omega : 1 ≤ 2) hgain).2.1,
    exChannelPos_optSelectedCount.1, fun Δ hΔ ↦
      let hpos := (mseSuboptProb_pos h one_pos le_rfl (by omega : 1 ≤ 2) hcard hΔ).1
      ⟨hpos, tendsto_mse_multiRandom h zero_le_one 1 (optMseReal h 1 1) Δ hpos hind hlaw⟩,
    hdev, tendsto_device_multiRandom h 1 1 1 2 1 hdev hind hlaw⟩

end Papers.arxiv_2403_18946

end

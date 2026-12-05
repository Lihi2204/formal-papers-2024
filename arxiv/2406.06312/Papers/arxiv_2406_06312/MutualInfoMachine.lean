module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.EntropyMachineRenewal
public import Papers.arxiv_2406_06312.MutualInfoBias

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Composite Mutual Information Estimation Machine (`alg:mut_est`)

Formalization of Algorithm 4, its explicit state-count bound
`miTotalStates_le` (`L119`, `L735`), and the definitions of its intra-epoch / exit / bias block
kernels in Section 5 of Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **State count and machine (`alg:mut_est`)**: `miTotalStates`, `miTotalStates_pos`,
  `miTotalStates_le`, `miCondCntStep`, `miCounterBiasTheta`, `miEpochFinishPMF`, `miStateEquiv`,
  `miStepTuplePMF`, `miEstMachine`, `miEstEstimator`.
- **Epoch block definitions**: `miProdEquiv`, `miInitEpochU`, `miNextCntPMF`, `miEpochStayKernel`,
  `miEpochExitKernel`, `miEpochBiasKernel`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. State Count and Composite Mutual Information Machine (`alg:mut_est`) -/

section CompositeMutualInfoMachine

/-- Total state count `S = (n * m) · M · (2M)^3 · S_bias` of Algorithm 4 (`alg:mut_est`, line 735).
-/
def miTotalStates (n m : ℕ) (c β δ : ℝ) : ℕ :=
  let M := clockStates (n * m) c
  (n * m) * (M * (2 * M * (2 * M * (2 * M * miBiasStates M β δ))))

lemma miTotalStates_def (n m : ℕ) (c β δ : ℝ) :
    miTotalStates n m c β δ =
      (n * m) * (clockStates (n * m) c *
        (2 * clockStates (n * m) c * (2 * clockStates (n * m) c *
          (2 * clockStates (n * m) c * miBiasStates (clockStates (n * m) c) β δ)))) := by
  rfl

lemma miTotalStates_pos {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (β δ : ℝ) : 0 < miTotalStates n m c β δ := by
  rw [miTotalStates_def]
  have hM : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have hSb : 1 ≤ miBiasStates (clockStates (n * m) c) β δ := miBiasStates_pos _ β δ
  have hnm : 0 < n * m := by nlinarith
  positivity

/-- Explicit state-count bound (`thm:mutual`, L119 & L735):
`S ≤ n * m * (288 * (c * log₂(n * m) + 2)^6 / (β^2 * δ) + 16 * (c * log₂(n * m) + 2)^4)`. -/
theorem miTotalStates_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    (miTotalStates n m c β δ : ℝ) ≤
      ((n * m : ℕ) : ℝ) * (288 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 6 / (β ^ 2 * δ) +
        16 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 4) := by
  set M := clockStates (n * m) c
  have hnm2 : 2 ≤ n * m := by nlinarith
  have hM_le : (M : ℝ) ≤ c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2 :=
    clockStates_le_logb_add_two hnm2 hc
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlog_nn : 0 ≤ Real.logb 2 ((n * m : ℕ) : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n * m))
  have hc_log_nn : 0 ≤ c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2 := by positivity
  have hSb_le : (miBiasStates M β δ : ℝ) ≤ 36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2 :=
    miBiasStates_le M hδ.le
  rw [miTotalStates_def]
  push_cast
  have hprod : (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) *
      (miBiasStates M β δ : ℝ)))) ≤
      288 * (M : ℝ) ^ 6 / (β ^ 2 * δ) + 16 * (M : ℝ) ^ 4 := by
    have h1 : (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) *
        (miBiasStates M β δ : ℝ)))) ≤
        (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) *
          (36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2)))) := by gcongr
    have hid : (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) *
        (36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2)))) =
        288 * (M : ℝ) ^ 6 / (β ^ 2 * δ) + 16 * (M : ℝ) ^ 4 := by ring
    linarith
  have hM6 : (M : ℝ) ^ 6 ≤ (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 6 := by gcongr
  have hM4 : (M : ℝ) ^ 4 ≤ (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 4 := by gcongr
  have hden_pos : 0 ≤ β ^ 2 * δ := by positivity
  have hinner : (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) * (2 * (M : ℝ) *
      (miBiasStates M β δ : ℝ)))) ≤
      288 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 6 / (β ^ 2 * δ) +
        16 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 4 :=
    hprod.trans (by gcongr)
  push_cast at hinner
  exact mul_le_mul_of_nonneg_left hinner (by positivity)

/-- One truncated 3-counter transition upon observing `z` given reference pair `xy`. -/
def miCondCntStep (M : ℕ) [NeZero M] {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (xy z : X × Y) (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    PMF (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :=
  (if z.1 = xy.1 then clampMorrisStep M k.1 else PMF.pure k.1).bind fun kx' ↦
    (if z.2 = xy.2 then clampMorrisStep M k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
      (if z = xy then clampMorrisStep M k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
        (kx', ky', kxy')

lemma miCondCntStep_def (M : ℕ) [NeZero M] {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (xy z : X × Y) (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    miCondCntStep M xy z k =
      (if z.1 = xy.1 then clampMorrisStep M k.1 else PMF.pure k.1).bind fun kx' ↦
        (if z.2 = xy.2 then clampMorrisStep M k.2.1 else PMF.pure k.2.1).bind fun ky' ↦
          (if z = xy then clampMorrisStep M k.2.2 else PMF.pure k.2.2).map fun kxy' ↦
            (kx', ky', kxy') := by
  rfl

/-- Per-epoch Bernoulli parameter `θ_{N_{xy}} = (4M - (k_x + k_y - k_{xy})) / (6M)` (`L708`). -/
def miCounterBiasTheta (M : ℕ) (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) : ℝ :=
  (4 * (M : ℝ) - ((k.1.val : ℝ) + (k.2.1.val : ℝ) - (k.2.2.val : ℝ))) / (6 * (M : ℝ))

lemma miCounterBiasTheta_def (M : ℕ) (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    miCounterBiasTheta M k =
      (4 * (M : ℝ) - ((k.1.val : ℝ) + (k.2.1.val : ℝ) - (k.2.2.val : ℝ))) / (6 * (M : ℝ)) := by
  rfl

lemma miCounterBiasTheta_mem_Icc {M : ℕ} (hM : 1 ≤ M)
    {k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)}
    (hsat : ¬ (k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0)) :
    miCounterBiasTheta M k ∈ Set.Icc (1 / (2 * (M : ℝ))) (1 - 1 / (2 * (M : ℝ))) := by
  push Not at hsat
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : (1 : ℝ) ≤ (k.1.val : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsat.1
  have h2 : (1 : ℝ) ≤ (k.2.1.val : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsat.2.1
  have h3 : (1 : ℝ) ≤ (k.2.2.val : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsat.2.2
  have hlt1 : (k.1.val : ℝ) ≤ 2 * (M : ℝ) - 1 := by
    have : k.1.val ≤ 2 * M - 1 := by have := k.1.isLt; omega
    have h' : (k.1.val : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
  have hlt2 : (k.2.1.val : ℝ) ≤ 2 * (M : ℝ) - 1 := by
    have : k.2.1.val ≤ 2 * M - 1 := by have := k.2.1.isLt; omega
    have h' : (k.2.1.val : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
  have hlt3 : (k.2.2.val : ℝ) ≤ 2 * (M : ℝ) - 1 := by
    have : k.2.2.val ≤ 2 * M - 1 := by have := k.2.2.isLt; omega
    have h' : (k.2.2.val : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
  rw [miCounterBiasTheta_def]
  constructor
  · have hnum : 3 ≤ 4 * (M : ℝ) - ((k.1.val : ℝ) + (k.2.1.val : ℝ) - (k.2.2.val : ℝ)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 6 * (M : ℝ))
    have heq : 3 / (6 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by field_simp [hM_pos.ne']; ring
    linarith
  · have hnum : 4 * (M : ℝ) - ((k.1.val : ℝ) + (k.2.1.val : ℝ) - (k.2.2.val : ℝ)) ≤
        6 * (M : ℝ) - 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 6 * (M : ℝ))
    have heq : (6 * (M : ℝ) - 3) / (6 * (M : ℝ)) = 1 - 1 / (2 * (M : ℝ)) := by
      field_simp [hM_pos.ne']; ring
    linarith

lemma miCounterBiasTheta_pos_and_lt_one {M : ℕ} (hM : 1 ≤ M)
    {k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)}
    (hsat : ¬ (k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0)) :
    0 < miCounterBiasTheta M k ∧ miCounterBiasTheta M k < 1 := by
  have ⟨h0, h1⟩ := miCounterBiasTheta_mem_Icc hM hsat
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  exact ⟨lt_of_lt_of_le (div_pos zero_lt_one h2M) h0,
    lt_of_le_of_lt h1 (sub_lt_self 1 (div_pos zero_lt_one h2M))⟩

/-- Epoch completion update: resets `(xy, clk, (cnt_x, cnt_y, cnt_xy))` to `((0,0), 0, (0,0,0))`,
leaving `sb` unchanged on saturation or updating `sb` with `Bern(miCounterBiasTheta M k)`. -/
def miEpochFinishPMF {n m M S_b : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hM : 2 ≤ M) (hSb : 2 ≤ S_b)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) (sb : Fin S_b) :
    PMF ((Fin n × Fin m) × Fin M × (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) × Fin S_b) :=
  let z0 : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let clk0 : Fin M := ⟨0, by omega⟩
  let cnt0 : Fin (2 * M) := ⟨0, by omega⟩
  if hsat : k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0 then
    PMF.pure (z0, clk0, (cnt0, cnt0, cnt0), sb)
  else
    have hθ := miCounterBiasTheta_pos_and_lt_one (by omega : 1 ≤ M) hsat
    ((bernoulliPMF (miCounterBiasTheta M k) hθ.1.le hθ.2.le).bind
      ((biasEstMachine S_b hSb).transition sb)).map fun sb' ↦
        (z0, clk0, (cnt0, cnt0, cnt0), sb')

lemma miEpochFinishPMF_def {n m M S_b : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hM : 2 ≤ M)
    (hSb : 2 ≤ S_b) (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) (sb : Fin S_b) :
    miEpochFinishPMF hn hm hM hSb k sb =
      let z0 : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let clk0 : Fin M := ⟨0, by omega⟩
      let cnt0 : Fin (2 * M) := ⟨0, by omega⟩
      if hsat : k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0 then
        PMF.pure (z0, clk0, (cnt0, cnt0, cnt0), sb)
      else
        have hθ := miCounterBiasTheta_pos_and_lt_one (by omega : 1 ≤ M) hsat
        ((bernoulliPMF (miCounterBiasTheta M k) hθ.1.le hθ.2.le).bind
          ((biasEstMachine S_b hSb).transition sb)).map fun sb' ↦
            (z0, clk0, (cnt0, cnt0, cnt0), sb') := by
  rfl

/-- Canonical equivalence between the composite memory state tuple and `Fin (miTotalStates ...)`.
-/
def miStateEquiv (n m : ℕ) (c β δ : ℝ) :
    (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)) ×
      Fin (miBiasStates (clockStates (n * m) c) β δ) ≃
      Fin (miTotalStates n m c β δ) :=
  let M := clockStates (n * m) c
  let S_b := miBiasStates M β δ
  let e_tri : (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) × Fin S_b ≃
      Fin (2 * M * (2 * M * (2 * M * S_b))) :=
    (Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
          ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)))
  (Equiv.prodCongr finProdFinEquiv
      ((Equiv.prodCongr (Equiv.refl _) e_tri).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- Composite transition law of Algorithm 4 (`alg:mut_est`) on memory state tuples. -/
def miStepTuplePMF {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (st : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)) ×
      Fin (miBiasStates (clockStates (n * m) c) β δ))
    (z_in : Fin n × Fin m) :
    PMF ((Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)) ×
      Fin (miBiasStates (clockStates (n * m) c) β δ)) :=
  let M := clockStates (n * m) c
  let S_b := miBiasStates M β δ
  have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
  have _hneM : NeZero M := ⟨by omega⟩
  have hSb2 : 2 ≤ S_b := miBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let clk1 : Fin M := ⟨1, by omega⟩
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  let p_adv1 : ℝ := (2 : ℝ) ^ (-(1 : ℤ))
  if st.2.1.val = 0 then
    (bernoulliPMF p_adv1 (by positivity) (by norm_num [p_adv1])).bind fun adv ↦
      if adv then
        if hM_gt2 : 2 < M then
          PMF.pure (z_in, ⟨2, hM_gt2⟩, (cnt1, cnt1, cnt1), st.2.2.2)
        else
          miEpochFinishPMF hn hm hM2 hSb2 (cnt1, cnt1, cnt1) st.2.2.2
      else
        PMF.pure (z_in, clk1, (cnt1, cnt1, cnt1), st.2.2.2)
  else
    let p_clk : ℝ := (2 : ℝ) ^ (-(st.2.1.val : ℤ))
    have hpc0 : 0 ≤ p_clk := by positivity
    have hpc1 : p_clk ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    (miCondCntStep M st.1 z_in st.2.2.1).bind fun cnt' ↦
      (bernoulliPMF p_clk hpc0 hpc1).bind fun adv ↦
        if adv then
          if hnext : st.2.1.val + 1 < M then
            PMF.pure (st.1, ⟨st.2.1.val + 1, hnext⟩, cnt', st.2.2.2)
          else
            miEpochFinishPMF hn hm hM2 hSb2 cnt' st.2.2.2
        else
          PMF.pure (st.1, st.2.1, cnt', st.2.2.2)

lemma miStepTuplePMF_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (st : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)) ×
      Fin (miBiasStates (clockStates (n * m) c) β δ))
    (z_in : Fin n × Fin m) :
    miStepTuplePMF hn hm hc hβ hδ st z_in =
      let M := clockStates (n * m) c
      let S_b := miBiasStates M β δ
      have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
      have _hneM : NeZero M := ⟨by omega⟩
      have hSb2 : 2 ≤ S_b := miBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
      let clk1 : Fin M := ⟨1, by omega⟩
      let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
      let p_adv1 : ℝ := (2 : ℝ) ^ (-(1 : ℤ))
      if st.2.1.val = 0 then
        (bernoulliPMF p_adv1 (by positivity) (by norm_num [p_adv1])).bind fun adv ↦
          if adv then
            if hM_gt2 : 2 < M then
              PMF.pure (z_in, ⟨2, hM_gt2⟩, (cnt1, cnt1, cnt1), st.2.2.2)
            else
              miEpochFinishPMF hn hm hM2 hSb2 (cnt1, cnt1, cnt1) st.2.2.2
          else
            PMF.pure (z_in, clk1, (cnt1, cnt1, cnt1), st.2.2.2)
      else
        let p_clk : ℝ := (2 : ℝ) ^ (-(st.2.1.val : ℤ))
        have hpc0 : 0 ≤ p_clk := by positivity
        have hpc1 : p_clk ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        (miCondCntStep M st.1 z_in st.2.2.1).bind fun cnt' ↦
          (bernoulliPMF p_clk hpc0 hpc1).bind fun adv ↦
            if adv then
              if hnext : st.2.1.val + 1 < M then
                PMF.pure (st.1, ⟨st.2.1.val + 1, hnext⟩, cnt', st.2.2.2)
              else
                miEpochFinishPMF hn hm hM2 hSb2 cnt' st.2.2.2
            else
              PMF.pure (st.1, st.2.1, cnt', st.2.2.2) := by
  rfl

/-- The finite-state mutual information estimation machine (`alg:mut_est`) with
`miTotalStates n m c β δ` states over paired alphabet `Fin n × Fin m`. -/
def miEstMachine {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    FiniteStateMachine (miTotalStates n m c β δ) (Fin n × Fin m) where
  init :=
    let M := clockStates (n * m) c
    have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
    miStateEquiv n m c β δ ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩,
      (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, miBiasStates_pos M β δ⟩)
  transition s z_in :=
    (miStepTuplePMF hn hm hc hβ hδ ((miStateEquiv n m c β δ).symm s) z_in).map
      (miStateEquiv n m c β δ)

lemma miEstMachine_transition {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (s : Fin (miTotalStates n m c β δ))
    (z_in : Fin n × Fin m) :
    (miEstMachine hn hm hc hβ hδ).transition s z_in =
      (miStepTuplePMF hn hm hc hβ hδ ((miStateEquiv n m c β δ).symm s) z_in).map
        (miStateEquiv n m c β δ) := by
  rfl

/-- The `miTotalStates n m c β δ`-state `MutualInfoEstimator` bundling `miEstMachine` and
`clampedMiEstimate`. -/
def miEstEstimator {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    MutualInfoEstimator (miTotalStates n m c β δ) n m where
  machine := miEstMachine hn hm hc hβ hδ
  estimate s :=
    clampedMiEstimate n m (clockStates (n * m) c)
      (miBiasStates (clockStates (n * m) c) β δ)
      ((miStateEquiv n m c β δ).symm s).2.2.2

lemma miEstEstimator_machine {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    (miEstEstimator hn hm hc hβ hδ).machine = miEstMachine hn hm hc hβ hδ := by
  rfl

lemma miEstEstimator_estimate_apply {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (s : Fin (miTotalStates n m c β δ)) :
    (miEstEstimator hn hm hc hβ hδ).estimate s =
      clampedMiEstimate n m (clockStates (n * m) c)
        (miBiasStates (clockStates (n * m) c) β δ)
        ((miStateEquiv n m c β δ).symm s).2.2.2 := by
  rfl

end CompositeMutualInfoMachine

/-! ### 2. Epoch Block Kernel Definitions -/

section EpochKernelDefs

/-- Product equivalence separating intra-epoch tuple `U_MI` and bias register `Fin S_b`. -/
def miProdEquiv (n m : ℕ) (c β δ : ℝ) :
    ((Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) ×
      Fin (miBiasStates (clockStates (n * m) c) β δ) ≃
      Fin (miTotalStates n m c β δ) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans (miStateEquiv n m c β δ))

lemma miProdEquiv_apply (n m : ℕ) (c β δ : ℝ)
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)))
    (sb : Fin (miBiasStates (clockStates (n * m) c) β δ)) :
    miProdEquiv n m c β δ (u, sb) = miStateEquiv n m c β δ (u.1, u.2.1, u.2.2, sb) := by
  rfl

/-- Canonical epoch-start state `u₀ = ((0, 0), 0, (0, 0, 0))`. -/
def miInitEpochU {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c) :
    (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)) :=
  let M := clockStates (n * m) c
  have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
  ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩,
    (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩))

lemma miInitEpochU_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c) :
    miInitEpochU hn hm hc =
      let M := clockStates (n * m) c
      have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
      ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩,
        (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)) := by
  rfl

lemma miEstMachine_init_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    (miEstMachine hn hm hc hβ hδ).init =
      miProdEquiv n m c β δ (miInitEpochU hn hm hc,
        ⟨0, miBiasStates_pos (clockStates (n * m) c) β δ⟩) := by
  rfl

/-- One-step Markov kernel on the truncated 3-counter triple `Fin (2*M)^3` under draws from `p`
given stored reference pair `xy`. -/
def miNextCntPMF {n m M : ℕ} (hM : 2 ≤ M) (p : PMF (Fin n × Fin m)) (xy : Fin n × Fin m)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    PMF (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :=
  have _ : NeZero M := ⟨by omega⟩
  p.bind fun z ↦ miCondCntStep M xy z k

lemma miNextCntPMF_def {n m M : ℕ} (hM : 2 ≤ M) (p : PMF (Fin n × Fin m)) (xy : Fin n × Fin m)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    miNextCntPMF hM p xy k =
      have _ : NeZero M := ⟨by omega⟩
      p.bind fun z ↦ miCondCntStep M xy z k := by
  rfl

/-- Intra-epoch substochastic kernel `Q_{MI}` on `U_{MI}` describing non-resetting steps. -/
def miEpochStayKernel {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) :
    Matrix ((Fin n × Fin m) × Fin (clockStates (n * m) c) ×
        (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
          Fin (2 * clockStates (n * m) c)))
      ((Fin n × Fin m) × Fin (clockStates (n * m) c) ×
        (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
          Fin (2 * clockStates (n * m) c))) ℝ :=
  let M := clockStates (n * m) c
  have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
  let clk1 : Fin M := ⟨1, by omega⟩
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  Matrix.of fun u u' ↦
    if u.2.1.val = 0 then
      if u'.2.2 = (cnt1, cnt1, cnt1) then
        (p u'.1).toReal * (1 / 2 : ℝ) *
          ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < M then if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0))
      else 0
    else
      (if u'.1 = u.1 then 1 else 0) *
        (miNextCntPMF hM2 p u.1 u.2.2 u'.2.2).toReal *
        clkStayKernel M u.2.1 u'.2.1

lemma miEpochStayKernel_apply {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u u' : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    miEpochStayKernel hn hm hc p u u' =
      let cnt1 : Fin (2 * clockStates (n * m) c) :=
        ⟨1, by have := clockStates_ge_two (n := n * m) (by nlinarith) hc; omega⟩
      if u.2.1.val = 0 then
        if u'.2.2 = (cnt1, cnt1, cnt1) then
          (p u'.1).toReal * (1 / 2 : ℝ) *
            ((if u'.2.1 = ⟨1, by
                have := clockStates_ge_two (n := n * m) (by nlinarith) hc; omega⟩
              then 1 else 0) +
              (if h : 2 < clockStates (n * m) c then
                if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0))
        else 0
      else
        (if u'.1 = u.1 then 1 else 0) *
          (miNextCntPMF (clockStates_ge_two (n := n * m) (by nlinarith) hc)
            p u.1 u.2.2 u'.2.2).toReal *
          clkStayKernel (clockStates (n * m) c) u.2.1 u'.2.1 := by
  rfl

/-- Epoch-completion exit kernel `R_{MI} k u` indexed by final triple `k : Fin (2 * M)^3`. -/
def miEpochExitKernel {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
      Fin (2 * clockStates (n * m) c))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) : ℝ :=
  let M := clockStates (n * m) c
  have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  if u.2.1.val = 0 then
    if 2 < M then 0 else (1 / 2 : ℝ) * (if k = (cnt1, cnt1, cnt1) then 1 else 0)
  else
    clkExitVec M u.2.1 * (miNextCntPMF hM2 p u.1 u.2.2 k).toReal

lemma miEpochExitKernel_apply {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
      Fin (2 * clockStates (n * m) c))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    miEpochExitKernel hn hm hc p k u =
      let cnt1 : Fin (2 * clockStates (n * m) c) :=
        ⟨1, by have := clockStates_ge_two (n := n * m) (by nlinarith) hc; omega⟩
      if u.2.1.val = 0 then
        if 2 < clockStates (n * m) c then 0
        else (1 / 2 : ℝ) * (if k = (cnt1, cnt1, cnt1) then 1 else 0)
      else
        clkExitVec (clockStates (n * m) c) u.2.1 *
          (miNextCntPMF (clockStates_ge_two (n := n * m) (by nlinarith) hc)
            p u.1 u.2.2 k).toReal := by
  rfl

/-- Bias-register kernel `B_{MI} k` applied at epoch completion: `1` if any counter saturated, else
`samaniegoMatrix S_b (miCounterBiasTheta M k)`. -/
def miEpochBiasKernel (M S_b : ℕ)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) : Matrix (Fin S_b) (Fin S_b) ℝ :=
  if k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0 then
    (1 : Matrix (Fin S_b) (Fin S_b) ℝ)
  else
    samaniegoMatrix S_b (miCounterBiasTheta M k)

lemma miEpochBiasKernel_def (M S_b : ℕ)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    miEpochBiasKernel M S_b k =
      if k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0 then
        (1 : Matrix (Fin S_b) (Fin S_b) ℝ)
      else
        samaniegoMatrix S_b (miCounterBiasTheta M k) := by
  rfl

end EpochKernelDefs

end Papers.arxiv_2406_06312

end

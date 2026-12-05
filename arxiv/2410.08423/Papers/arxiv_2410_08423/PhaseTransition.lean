module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08423.CriticalUpper
public import Papers.arxiv_2410_08423.FastMixing
public import Papers.arxiv_2410_08423.SlowAndCriticalLower

/-!
# Phase Transition in Sampling from Restricted Boltzmann Machines

This module assembles the main phase-transition theorem of `arXiv:2410.08423`, together with the
quantitative mixing-time equivalence between the full bipartite alternating Gibbs sampler
`rbmGibbsKernel (homogWeight c n) 0 0` on `{0, 1}^n × {0, 1}^n` and the auxiliary binomial Markov
chain `gibbsKernel c n` on `Ω_n`, and concrete intended-domain instantiations across all three
regimes (`c > cStar`, `c = cStar`, and `c < cStar`, including `-3 ∈ (cStar, -2)` outside the
classical `‖W‖_1 ‖W^T‖_1 < 4` contraction regime).

## Main declarations

- `Papers.arxiv_2410_08423.phase_transition`
- `Papers.arxiv_2410_08423.rbmGibbsKernel_homog_phase_transition`
- `Papers.arxiv_2410_08423.tau_rbmGibbsKernel_homog_sandwich`
- `Papers.arxiv_2410_08423.matrixL1Norm_homogWeight_mul_transpose`
- `Papers.arxiv_2410_08423.nonvacuity_repulsive_fast_mixing_beyond_dobrushin`
- `Papers.arxiv_2410_08423.nonvacuity_critical_regime_dim25`
- `Papers.arxiv_2410_08423.nonvacuity_isoperimetry_and_close_coupling_dim25`
- `Papers.arxiv_2410_08423.nonvacuity_critical_nhds_crossing`
- `Papers.arxiv_2410_08423.nonvacuity_slow_mixing_neg_eight`

## Source correspondence

- `RBMv0.tex` (`arXiv:2410.08423`):
  - `\label{subsec:setup}` (lines 160–209): `matrixL1Norm_homogWeight`,
    `matrixL1Norm_homogWeight_mul_transpose`, `mixingTime_rbmGibbsKernel_homog_le`,
    `coe_mixingTime_rbmGibbsKernel_homog`,
    `mixingTime_gibbsKernel_le_two_mul_rbmGibbsKernel_homog`, `tau_rbmGibbsKernel_homog_sandwich`.
  - `\label{thm:phase-transition}`, `\label{eq:thresholdmix2}` (lines 234–265):
    `phase_transition`, `rbmGibbsKernel_homog_phase_transition`.

## Formalization notes

All definitions and statements hold verbatim as printed in `RBMv0.tex`.
-/

public section

namespace Papers.arxiv_2410_08423

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Matrix `ℓ_1` norm of homogeneous weights -/

/-- The column-sum norm `matrixL1Norm` of `homogWeight c n` equals `|c|` for `n > 0`. -/
theorem matrixL1Norm_homogWeight {n : ℕ} [NeZero n] (c : ℝ) :
    matrixL1Norm (homogWeight c n) = |c| := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcol (j : Fin n) : (∑ i : Fin n, |homogWeight c n i j|) = |c| := by
    simp only [homogWeight_apply, abs_div, Nat.abs_cast, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ |c| hn
  rw [matrixL1Norm_def]
  exact le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ (hcol j).le)
    ((hcol ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).symm.trans_le
      (Finset.le_sup' (fun j : Fin n ↦ ∑ i : Fin n, |homogWeight c n i j|)
        (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)))

/-- The transpose of `homogWeight c n` is `homogWeight c n` itself. -/
@[simp] theorem transpose_homogWeight (c : ℝ) (n : ℕ) :
    (homogWeight c n).transpose = homogWeight c n := by
  ext i j; simp [Matrix.transpose_apply]

/-- For `homogWeight c n` (`n > 0`), `‖W‖_1 ‖W^T‖_1 = c^2`. -/
theorem matrixL1Norm_homogWeight_mul_transpose {n : ℕ} [NeZero n] (c : ℝ) :
    matrixL1Norm (homogWeight c n) * matrixL1Norm (homogWeight c n).transpose = c ^ 2 := by
  rw [transpose_homogWeight, matrixL1Norm_homogWeight, ← sq, sq_abs]

/-! ### 2. Mixing-time equivalence with the bipartite RBM Gibbs sampler -/

/-- `hiddenAvgState : RBMConfig n n → OmegaState n` is surjective for every `n : ℕ`. -/
theorem hiddenAvgState_surjective (n : ℕ) :
    Function.Surjective (hiddenAvgState (n := n)) := by
  intro x
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x
  let yh : Fin n → Fin 2 := fun i ↦ if (i : ℕ) < (j : ℕ) then 1 else 0
  refine ⟨(0, yh), Subtype.ext ?_⟩
  rw [coe_hiddenAvgState, coe_ofFinGrid, hiddenAvg_def, div_eq_inv_mul]
  congr 1
  have hsum : (∑ i : Fin n, bitReal (yh i)) =
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (j : ℕ)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [yh]
    split_ifs <;> simp [bitReal_def]
  rw [hsum]
  congr 1
  have hj_le : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
  let emb : Fin (j : ℕ) ↪ Fin n :=
    { toFun := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hj_le⟩
      inj' := fun a b h ↦ Fin.ext (Fin.mk.inj h) }
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (j : ℕ)) =
      Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
    rintro ⟨k, rfl⟩
    exact k.2
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma rbm_pow_apply_eq_comp_dirac {n : ℕ} (c : ℝ) (t : ℕ) (y : RBMConfig n n) :
    (rbmGibbsKernel (homogWeight c n) 0 0 ^ t) y =
      (rbmGibbsKernel (homogWeight c n) 0 0 ^ t) ∘ₘ Measure.dirac y :=
  Measure.ext fun s hs ↦ by
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs)]

private lemma gibbs_pow_apply_eq_comp_dirac_map {n : ℕ} (c : ℝ) (t : ℕ) (y : RBMConfig n n) :
    (gibbsKernel c n ^ t) (hiddenAvgState y) =
      (gibbsKernel c n ^ t) ∘ₘ ((Measure.dirac y).map hiddenAvgState) := by
  have hmap : (Measure.dirac y).map hiddenAvgState = Measure.dirac (hiddenAvgState y) :=
    Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_of_countable _) hs, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ (measurable_of_countable _ hs)]
      by_cases hy : hiddenAvgState y ∈ s <;> simp [hy]
  rw [hmap]
  exact Measure.ext fun s hs ↦ by
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs)]

/-- Upper bound on the mixing time of the homogeneous bipartite RBM Gibbs sampler in terms of the
auxiliary binomial chain (`n > 0`, `ε > 0`). -/
theorem mixingTime_rbmGibbsKernel_homog_le {n : ℕ} (hn : 0 < n) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mixingTime ε (rbmGibbsKernel (homogWeight c n) 0 0) (rbmMeasure (homogWeight c n) 0 0) ≤
      (mixingTime ε (gibbsKernel c n) (gibbsStationary c n) + 1) / 2 + 1 := by
  set T := mixingTime ε (gibbsKernel c n) (gibbsStationary c n)
  set t := (T + 1) / 2
  have hT_le : T ≤ 2 * t := by omega
  refine mixingTime_le_of_forall_lt fun y ↦ ?_
  have h1 := probTvDist_rbmGibbsKernel_succ_le_gibbsKernel_even hn c (Measure.dirac y) t
  rw [← rbm_pow_apply_eq_comp_dirac, ← gibbs_pow_apply_eq_comp_dirac_map] at h1
  have h2 := antitone_probTvDist_pow (gibbsKernel c n) (gibbsKernel_invariant c n)
    (hiddenAvgState y) hT_le
  exact (h1.trans h2).trans_lt (probTvDist_gibbsKernel_pow_mixingTime_lt c n hε _)

/-- Uniform eventual mixing of the homogeneous bipartite RBM Gibbs sampler (`n > 0`, `ε > 0`). -/
theorem rbmGibbsKernel_homog_eventually_mixes {n : ℕ} (hn : 0 < n) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t : ℕ, ∀ y : RBMConfig n n,
      probTvDist ((rbmGibbsKernel (homogWeight c n) 0 0 ^ t) y)
        (rbmMeasure (homogWeight c n) 0 0) < ε := by
  obtain ⟨T, hT⟩ := gibbsKernel_eventually_mixes c n hε
  refine ⟨T + 1, fun y ↦ ?_⟩
  have h1 := probTvDist_rbmGibbsKernel_succ_le_gibbsKernel_even hn c (Measure.dirac y) T
  rw [← rbm_pow_apply_eq_comp_dirac, ← gibbs_pow_apply_eq_comp_dirac_map] at h1
  have h2 := antitone_probTvDist_pow (gibbsKernel c n) (gibbsKernel_invariant c n)
    (hiddenAvgState y) (by omega : T ≤ 2 * T)
  exact (h1.trans h2).trans_lt (hT _)

/-- For `n > 0` and `ε > 0`, `mixingTime` of the homogeneous bipartite RBM Gibbs sampler coincides
in `ℕ∞` with `emixingTime`. -/
theorem coe_mixingTime_rbmGibbsKernel_homog {n : ℕ} (hn : 0 < n) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (mixingTime ε (rbmGibbsKernel (homogWeight c n) 0 0)
      (rbmMeasure (homogWeight c n) 0 0) : ℕ∞) =
      emixingTime ε (rbmGibbsKernel (homogWeight c n) 0 0)
        (rbmMeasure (homogWeight c n) 0 0) := by
  obtain ⟨T, hT⟩ := rbmGibbsKernel_homog_eventually_mixes hn c hε
  set K := rbmGibbsKernel (homogWeight c n) 0 0
  set P := rbmMeasure (homogWeight c n) 0 0
  let f : RBMConfig n n → ℕ := fun y ↦ sInf {t : ℕ | probTvDist ((K ^ t) y) P < ε}
  rw [mixingTime_def, emixingTime_def]
  have hsup : ((Finset.univ.sup' Finset.univ_nonempty f : ℕ) : ℕ∞) = ⨆ y, (f y : ℕ∞) := by
    refine le_antisymm ?_ (iSup_le fun y ↦ by exact_mod_cast Finset.le_sup' f (Finset.mem_univ y))
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact hy ▸ le_iSup (fun z ↦ (f z : ℕ∞)) y
  rw [hsup]; refine iSup_congr fun y ↦ ?_
  let A : Set ℕ := {t : ℕ | probTvDist ((K ^ t) y) P < ε}
  have hA_ne : A.Nonempty := ⟨T, hT y⟩
  rw [show {t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧ probTvDist ((K ^ m) y) P < ε} =
      Nat.cast '' A by
    ext t; exact ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2, hm1.symm⟩,
      fun ⟨m, hm1, hm2⟩ ↦ ⟨m, hm2.symm, hm1⟩⟩]
  exact le_antisymm
    (le_csInf (hA_ne.image _) fun _ ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ by exact_mod_cast Nat.sInf_le hm)
    (csInf_le (OrderBot.bddBelow _) ⟨sInf A, Nat.sInf_mem hA_ne, rfl⟩)

/-- Lower bound on the mixing time of the homogeneous bipartite RBM Gibbs sampler in terms of the
auxiliary binomial chain (`n > 0`, `ε > 0`). -/
theorem mixingTime_gibbsKernel_le_two_mul_rbmGibbsKernel_homog {n : ℕ} (hn : 0 < n) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    mixingTime ε (gibbsKernel c n) (gibbsStationary c n) ≤
      2 * mixingTime ε (rbmGibbsKernel (homogWeight c n) 0 0)
        (rbmMeasure (homogWeight c n) 0 0) := by
  set K_rbm := rbmGibbsKernel (homogWeight c n) 0 0
  set P_rbm := rbmMeasure (homogWeight c n) 0 0
  set S := mixingTime ε K_rbm P_rbm
  obtain ⟨T_ev, hT_ev⟩ := rbmGibbsKernel_homog_eventually_mixes hn c hε
  refine mixingTime_le_of_forall_lt fun x ↦ ?_
  obtain ⟨y, rfl⟩ := hiddenAvgState_surjective n x
  have h1 := probTvDist_gibbsKernel_even_le_rbm hn c (Measure.dirac y) S
  rw [← gibbs_pow_apply_eq_comp_dirac_map, ← rbm_pow_apply_eq_comp_dirac] at h1
  let A : Set ℕ := {t : ℕ | probTvDist ((K_rbm ^ t) y) P_rbm < ε}
  have hle : sInf A ≤ S := by
    dsimp [S]
    rw [mixingTime_def]
    exact Finset.le_sup' (fun z ↦ sInf {t : ℕ | probTvDist ((K_rbm ^ t) z) P_rbm < ε})
      (Finset.mem_univ y)
  have hlt : probTvDist ((K_rbm ^ S) y) P_rbm < ε :=
    (antitone_probTvDist_pow K_rbm (rbmGibbsKernel_invariant (homogWeight c n) 0 0) y hle).trans_lt
      (Nat.sInf_mem (s := A) ⟨T_ev, hT_ev y⟩)
  exact h1.trans_lt hlt

/-- Two-sided `1/4`-mixing-time sandwich between `gibbsKernel c n` and the full bipartite RBM
Gibbs sampler `rbmGibbsKernel (homogWeight c n) 0 0` (`n > 0`). -/
theorem tau_rbmGibbsKernel_homog_sandwich {n : ℕ} (hn : 0 < n) (c : ℝ) :
    tau (gibbsKernel c n) (gibbsStationary c n) ≤
      2 * tau (rbmGibbsKernel (homogWeight c n) 0 0) (rbmMeasure (homogWeight c n) 0 0) ∧
    tau (rbmGibbsKernel (homogWeight c n) 0 0) (rbmMeasure (homogWeight c n) 0 0) ≤
      (tau (gibbsKernel c n) (gibbsStationary c n) + 1) / 2 + 1 := by
  rw [tau_def, tau_def]
  exact ⟨mixingTime_gibbsKernel_le_two_mul_rbmGibbsKernel_homog hn c (by norm_num),
    mixingTime_rbmGibbsKernel_homog_le hn c (by norm_num)⟩

/-! ### 3. Main Phase Transition Theorem -/

/-- Phase transition in the `1/4`-mixing time `tau (gibbsKernel c n) (gibbsStationary c n)` of the
homogeneous Restricted Boltzmann Machine Gibbs sampler across the critical threshold
`cStar = -1 - xStar - exp xStar ≈ -5.87`, where `xStar ≈ 1.278` uniquely solves
`x e^x / (1 + e^x) = 1` (`Theorem 2`):
- for `c > cStar`, `τ(K_{c,n}) = O(log n)` as `n → ∞`;
- for `c < cStar`, there exists `ψ_c > 0` such that `exp(ψ_c n) / 8 ≤ τ(K_{c,n})` for all `n ≥ 1`;
- at `c = cStar`, for every `γ ∈ (0, 1/4)`, `2 n^γ ≤ τ(K_{c_⋆,n})` for all sufficiently large `n`;
- at `c = cStar`, `τ(K_{c_⋆,n}) = O(n^5)` as `n → ∞`. -/
theorem phase_transition :
    (0 < xStar ∧
      (∀ x : ℝ, x * Real.exp x / (1 + Real.exp x) = 1 ↔ x = xStar) ∧
      |xStar - 1278 / 1000| < 1 / 1000 ∧
      cStar = -1 - xStar - Real.exp xStar ∧
      |cStar - (-587 / 100)| < 1 / 1000) ∧
    (∀ c : ℝ, cStar < c →
      (fun n : ℕ ↦ (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ))) ∧
    (∀ c : ℝ, c < cStar →
      ∃ ψ_c > 0, ∀ n : ℕ, 1 ≤ n →
        Real.exp (ψ_c * (n : ℝ)) / 8 ≤
          (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ)) ∧
    (∀ γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) (1 / 4) →
      ∀ᶠ n : ℕ in atTop,
        2 * (n : ℝ) ^ γ ≤
          (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ)) ∧
    ((fun n : ℕ ↦ (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 5)) :=
  ⟨⟨xStar_pos,
    fun _ ↦ ⟨eq_xStar_of_spec, fun h ↦ h ▸ xStar_spec⟩,
    abs_lt.mpr ⟨by linarith [xStar_approx.1], by linarith [xStar_approx.2]⟩,
    cStar_def,
    abs_lt.mpr ⟨by linarith [cStar_approx.1], by linarith [cStar_approx.2]⟩⟩,
    fun _ hc ↦ tau_fast_mixing hc,
    fun _ hc ↦ tau_slow_mixing hc,
    fun _ hγ ↦ tau_critical_lower hγ,
    tau_critical_upper⟩

/-- Consequent phase transition for the full bipartite RBM alternating Gibbs sampler
`rbmGibbsKernel (homogWeight c n) 0 0` on `RBMConfig n n`:
- `O(log n)` mixing when `c > cStar`,
- `≥ exp(ψ_c n) / 16` exponential slow mixing for `n ≥ 1` when `c < cStar`,
- `≥ n^γ` polynomial lower bound eventually for `γ ∈ (0, 1/4)` at `c = cStar`, and
- `O(n^5)` polynomial upper bound at `c = cStar`. -/
theorem rbmGibbsKernel_homog_phase_transition :
    (∀ c : ℝ, cStar < c →
      (fun n : ℕ ↦
        (tau (rbmGibbsKernel (homogWeight c n) 0 0)
          (rbmMeasure (homogWeight c n) 0 0) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ))) ∧
    (∀ c : ℝ, c < cStar →
      ∃ ψ_c > 0, ∀ n : ℕ, 1 ≤ n →
        Real.exp (ψ_c * (n : ℝ)) / 16 ≤
          (tau (rbmGibbsKernel (homogWeight c n) 0 0)
            (rbmMeasure (homogWeight c n) 0 0) : ℝ)) ∧
    (∀ γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) (1 / 4) →
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ γ ≤
          (tau (rbmGibbsKernel (homogWeight cStar n) 0 0)
            (rbmMeasure (homogWeight cStar n) 0 0) : ℝ)) ∧
    ((fun n : ℕ ↦
      (tau (rbmGibbsKernel (homogWeight cStar n) 0 0)
        (rbmMeasure (homogWeight cStar n) 0 0) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨C, _, hC⟩ := (tau_fast_mixing hc).exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    refine Asymptotics.IsBigO.of_bound (C + 2) ?_
    filter_upwards [eventually_ge_atTop 3, hC] with n hn3 hCn
    have hn0 : 0 < n := by omega
    have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have hlt := Real.exp_one_lt_d9
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr he
    have hsand := (tau_rbmGibbsKernel_homog_sandwich hn0 c).2
    have hnat : tau (rbmGibbsKernel (homogWeight c n) 0 0) (rbmMeasure (homogWeight c n) 0 0) ≤
        tau (gibbsKernel c n) (gibbsStationary c n) + 2 := by omega
    have hcast : (tau (rbmGibbsKernel (homogWeight c n) 0 0)
        (rbmMeasure (homogWeight c n) 0 0) : ℝ) ≤
        (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ) + 2 := by exact_mod_cast hnat
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ))] at hCn ⊢
    nlinarith
  · intro c hc
    obtain ⟨ψ_c, hψ_pos, hψ⟩ := tau_slow_mixing hc
    refine ⟨ψ_c, hψ_pos, fun n hn1 ↦ ?_⟩
    have hsand : (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ) ≤
        2 * (tau (rbmGibbsKernel (homogWeight c n) 0 0)
          (rbmMeasure (homogWeight c n) 0 0) : ℝ) := by
      exact_mod_cast (tau_rbmGibbsKernel_homog_sandwich (Nat.pos_of_ne_zero (by omega)) c).1
    linarith [hψ n hn1]
  · intro γ hγ
    filter_upwards [eventually_ge_atTop 1, tau_critical_lower hγ] with n hn1 hlow
    have hsand : (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ) ≤
        2 * (tau (rbmGibbsKernel (homogWeight cStar n) 0 0)
          (rbmMeasure (homogWeight cStar n) 0 0) : ℝ) := by
      exact_mod_cast (tau_rbmGibbsKernel_homog_sandwich (Nat.pos_of_ne_zero (by omega)) cStar).1
    linarith
  · obtain ⟨C, _, hC⟩ := tau_critical_upper.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    refine Asymptotics.IsBigO.of_bound (C + 2) ?_
    filter_upwards [eventually_ge_atTop 1, hC] with n hn1 hCn
    have hn0 : 0 < n := by omega
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hn1)
    have hsand := (tau_rbmGibbsKernel_homog_sandwich hn0 cStar).2
    have hnat : tau (rbmGibbsKernel (homogWeight cStar n) 0 0)
        (rbmMeasure (homogWeight cStar n) 0 0) ≤
        tau (gibbsKernel cStar n) (gibbsStationary cStar n) + 2 := by omega
    have hcast : (tau (rbmGibbsKernel (homogWeight cStar n) 0 0)
        (rbmMeasure (homogWeight cStar n) 0 0) : ℝ) ≤
        (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ) + 2 := by exact_mod_cast hnat
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hCn ⊢
    nlinarith

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness in the repulsive fast-mixing regime `c = -3 ∈ (cStar, -2)`:
the classical one-step contraction condition `‖W‖_1 ‖W^T‖_1 < 4` fails (`‖W‖_1 ‖W^T‖_1 = 9 ≥ 4`),
the layer averages are strictly negatively associated (`rbmLayerCov (-3) 25 < 0`), yet the Gibbs
sampler still mixes in `O(log n)` steps. -/
theorem nonvacuity_repulsive_fast_mixing_beyond_dobrushin :
    cStar < (-3 : ℝ) ∧
      (4 : ℝ) ≤ matrixL1Norm (homogWeight (-3) 25) *
        matrixL1Norm (homogWeight (-3) 25).transpose ∧
      rbmLayerCov (-3) 25 < 0 ∧
      (fun n : ℕ ↦ (tau (gibbsKernel (-3) n) (gibbsStationary (-3) n) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine ⟨by linarith [cStar_bounds.2], ?_,
    rbmLayerCov_neg_of_neg (by decide) (by norm_num),
    tau_fast_mixing (by linarith [cStar_bounds.2])⟩
  rw [matrixL1Norm_homogWeight_mul_transpose]
  norm_num

/-- Concrete intended-domain witness at criticality `c = cStar` and dimension `n = 25 > 20`
(matching the numerical benchmark dimension in the source paper): near-log-concavity holds on
`[0, 1]`, spectral gap is strictly positive (`> 0`), polynomial lower bound holds for `γ = 1/8`,
and `O(n^5)` polynomial upper bound holds simultaneously. -/
theorem nonvacuity_critical_regime_dim25 :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv 2 (fun y ↦ Real.log (omegaCont cStar 25 y)) x < 800) ∧
    0 < spectralGapSq cStar 25 ∧
    (∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤
        (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ)) ∧
    ((fun n : ℕ ↦ (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 5)) := by
  have h25 : 20 < (25 : ℕ) := by decide
  refine ⟨fun _ hx ↦ iteratedDeriv_two_log_omegaCont_lt h25 hx, ?_,
    tau_critical_lower ⟨by norm_num, by norm_num⟩, tau_critical_upper⟩
  exact lt_of_lt_of_le (by positivity) (spectralGapSq_cStar_ge h25)

/-- Concrete joint-hypothesis witness for three-set isoperimetry
(`gibbsStationary_cStar_isoperimetry`) and two-step close coupling
(`probTvDist_gibbsKernel_cStar_sq_le`) at dimension `n = 25 > 20`. -/
theorem nonvacuity_isoperimetry_and_close_coupling_dim25 :
    let x₀ : OmegaState 25 := ofFinGrid 25 0
    let x₁ : OmegaState 25 := ofFinGrid 25 ⟨1, by decide⟩
    let x₂₅ : OmegaState 25 := ofFinGrid 25 ⟨25, by decide⟩
    let S₁ : Set (OmegaState 25) := {x₀}
    let S₂ : Set (OmegaState 25) := {x₂₅}
    let S₃ : Set (OmegaState 25) := (S₁ ∪ S₂)ᶜ
    IsThreePartition S₁ S₂ S₃ ∧
      (∀ x ∈ S₁, ∀ x' ∈ S₂, 3 / (2 * (25 : ℝ)) ≤ |(x : ℝ) - (x' : ℝ)|) ∧
      0 < (gibbsStationary cStar 25).real S₁ ∧
      0 < (gibbsStationary cStar 25).real S₂ ∧
      1 / (Real.exp 100 * (25 : ℝ) ^ 2) *
          (gibbsStationary cStar 25).real S₁ * (gibbsStationary cStar 25).real S₂ ≤
        (gibbsStationary cStar 25).real S₃ ∧
      x₀ ≠ x₁ ∧
      |(x₀ : ℝ) - (x₁ : ℝ)| < 3 / (2 * (25 : ℝ)) ∧
      probTvDist ((gibbsKernel cStar 25 ^ 2) x₀) ((gibbsKernel cStar 25 ^ 2) x₁) ≤
        1 - Real.exp cStar := by
  dsimp only
  let x₀ : OmegaState 25 := ofFinGrid 25 0
  let x₁ : OmegaState 25 := ofFinGrid 25 ⟨1, by decide⟩
  let x₂₅ : OmegaState 25 := ofFinGrid 25 ⟨25, by decide⟩
  have h25_pos : 0 < (25 : ℕ) := by decide
  have h25_gt : 20 < (25 : ℕ) := by decide
  have hne025 : x₀ ≠ x₂₅ := fun h ↦ by
    have := Fin.ext_iff.mp (ofFinGrid_injective h25_pos h); simp at this
  have hne01 : x₀ ≠ x₁ := fun h ↦ by
    have := Fin.ext_iff.mp (ofFinGrid_injective h25_pos h); simp at this
  have hpart : IsThreePartition ({x₀} : Set (OmegaState 25)) {x₂₅} (({x₀} ∪ {x₂₅})ᶜ) :=
    (isThreePartition_iff _ _ _).mpr
      ⟨Set.disjoint_singleton.mpr hne025,
        disjoint_compl_right.mono_left Set.subset_union_left,
        disjoint_compl_right.mono_left Set.subset_union_right,
        Set.union_compl_self _⟩
  have hsep : ∀ x ∈ ({x₀} : Set (OmegaState 25)), ∀ x' ∈ ({x₂₅} : Set (OmegaState 25)),
      3 / (2 * (25 : ℝ)) ≤ |(x : ℝ) - (x' : ℝ)| := by
    intro x hx x' hx'
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hx']
    simp only [x₀, x₂₅, coe_ofFinGrid]
    norm_num
  have hclose_dist : |(x₀ : ℝ) - (x₁ : ℝ)| < 3 / (2 * (25 : ℝ)) := by
    simp only [x₀, x₁, coe_ofFinGrid]
    norm_num
  exact ⟨hpart, hsep, gibbsStationary_real_singleton_pos h25_pos cStar x₀,
    gibbsStationary_real_singleton_pos h25_pos cStar x₂₅,
    gibbsStationary_cStar_isoperimetry h25_gt hpart hsep,
    hne01, hclose_dist, probTvDist_gibbsKernel_cStar_sq_le h25_pos hclose_dist⟩

/-- Concrete joint-hypothesis witness for critical extremal crossing bounds
(`gibbsKernel_cStar_even_min_max_tail_le`) at `t = 1` and `γ = 1 / 8`. -/
theorem nonvacuity_critical_nhds_crossing :
    ∃ n : ℕ, 0 < n ∧ ∃ hne : (omegaCriticalNhds n).Nonempty,
      let x_minus := (omegaCriticalNhds n).min' hne
      let x_plus := (omegaCriticalNhds n).max' hne
      (x_minus : ℝ) < fixedPoint cStar ∧
        fixedPoint cStar < (x_plus : ℝ) ∧
        ((gibbsKernel cStar n ^ 2) x_minus).real
            {x' : OmegaState n | fixedPoint cStar ≤ (x' : ℝ)} ≤
          4 * (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp
            (-(8 * (n : ℝ) ^ (1 - 4 * (1 / 8 : ℝ)) * |(x_minus : ℝ) - fixedPoint cStar| ^ 2) /
              (|cStar| + 4) ^ 2) ∧
        ((gibbsKernel cStar n ^ 2) x_plus).real
            {x' : OmegaState n | (x' : ℝ) ≤ fixedPoint cStar} ≤
          4 * (n : ℝ) ^ (1 / 8 : ℝ) * Real.exp
            (-(8 * (n : ℝ) ^ (1 - 4 * (1 / 8 : ℝ)) * |(x_plus : ℝ) - fixedPoint cStar| ^ 2) /
              (|cStar| + 4) ^ 2) := by
  obtain ⟨n, hn1, hne, hmin, hmax, _, _⟩ :=
    (eventually_ge_atTop 1 |>.and eventually_omegaCriticalNhds_min_max).exists
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have ht2 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    simpa using Real.one_le_rpow (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) (by norm_num)
  have htail := gibbsKernel_cStar_even_min_max_tail_le hn_pos hne hmin hmax (le_refl 1) ht2
  exact ⟨n, hn_pos, hne, hmin, hmax, by simpa using htail.1, by simpa using htail.2⟩

/-- Concrete intended-domain witness in the slow-mixing regime `c = -8 < cStar`: exponential
lower bound on `tau (gibbsKernel (-8) n) (gibbsStationary (-8) n)` holds for all `n ≥ 1`. -/
theorem nonvacuity_slow_mixing_neg_eight :
    (-8 : ℝ) < cStar ∧
      ∃ ψ > 0, ∀ n : ℕ, 1 ≤ n →
        Real.exp (ψ * (n : ℝ)) / 8 ≤
          (tau (gibbsKernel (-8) n) (gibbsStationary (-8) n) : ℝ) :=
  ⟨by linarith [cStar_bounds.1], tau_slow_mixing (by linarith [cStar_bounds.1])⟩

end Papers.arxiv_2410_08423

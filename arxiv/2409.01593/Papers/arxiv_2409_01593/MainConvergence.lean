module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Papers.arxiv_2409_01593.AuxiliaryLemmas
public import Papers.arxiv_2409_01593.ClusterConsensus
public import Papers.arxiv_2409_01593.Defs
public import Papers.arxiv_2409_01593.SlowConvergence
public import Papers.arxiv_2409_01593.TopologySwitching

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Almost-Sure Convergence and Slow Rate

Formalization of the main convergence analysis (Section III.B, equations `(\ref{Conr_4})`–
`(\ref{Conr_8})`) and Theorems `Main_result` and `result2`
(`\label{result2}`, Section II and Section III.C) in `main.tex`:
1. Event $\Omega_1$: finite topology switching count yields a stabilization time $\tilde{\tau}$
   after which $\mathcal{E}_{X(s)}$ is time-invariant (`(\ref{Conr_4})`), supplied
   unconditionally by `robust2`.
2. Event $\Omega_2$: infinitely many consecutive pair-selection blocks enforce symmetry of
   $\mathcal{E}_{X(s)}$ for all $s \ge \tilde{\tau}$ (`(\ref{Conr_6})`).
3. Event $\Omega_3$: infinitely many cyclic triple-selection blocks together with the $3 \times 3$
   primitive stochastic matrix $Q$ (`(\ref{Conr_7})`) and Lemma `app2` enforce transitivity,
   partitioning agents into isolated complete equivalence classes.
4. Event $\Omega_4$: infinitely many star-communication blocks yield asymptotic consensus on each
   equivalence class via Lemma `vc` part (ii), Cauchy convergence of each agent's trajectory to
   a limit random vector $x_i^*$, and separation $\|x_i^* - x_j^*\| \ge \max\{r_i, r_j\}$ across
   distinct clusters (`main_result_ae`, `main_result`).
5. Unboundedness of $(r_j / 2)$-convergence time (`Theorem \ref{result2}`, `result2`,
   `result2_iSup`).

## Main declarations

* `Papers.arxiv_2409_01593.main_result_of_ae_switchCount_lt_top`,
  `Papers.arxiv_2409_01593.main_result_ae`,
  `Papers.arxiv_2409_01593.main_result`: almost-sure convergence of the heterogeneous DW model
  to separated random limit vectors (`Theorem \ref{Main_result}`).
* `Papers.arxiv_2409_01593.result2_of_ae_switchCount_lt_top`,
  `Papers.arxiv_2409_01593.result2_iSup_of_ae_switchCount_lt_top`,
  `Papers.arxiv_2409_01593.result2`,
  `Papers.arxiv_2409_01593.result2_iSup`: almost-sure unboundedness of the $(r_j / 2)$-
  convergence time (`Theorem \ref{result2}`).

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Section II `\label{Main_result}`, Section III.B
`(\ref{Conr_4})`–`(\ref{Conr_8})`, and Section III.C):
* Equations `(\ref{Conr_4})`–`(\ref{Conr_8})` and Theorem `\label{Main_result}`:
  `main_result_of_ae_switchCount_lt_top`, `main_result_ae`, `main_result`.
* Theorem `\label{result2}`: `result2_of_ae_switchCount_lt_top`,
  `result2_iSup_of_ae_switchCount_lt_top`, `result2`, `result2_iSup`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01593

/-! ### 1. Event Ω₁: stabilization of the directed communication graph -/

/-- From `switchCount r traj 0 < ⊤`, extract a stabilization time `τ` after which
`commEdges r (traj s)` is constant (`(\ref{Conr_4})`). -/
private lemma exists_stabilization_time {n d : ℕ} {r : Fin n → ℝ}
    {traj : ℕ → OpinionState n d} (hfin : switchCount r traj 0 < ⊤) :
    ∃ τ : ℕ, ∀ s ≥ τ, commEdges r (traj s) = commEdges r (traj τ) := by
  by_contra hno
  push Not at hno
  let f : ℕ → ℝ≥0∞ := fun s ↦
    if commEdges r (traj (s + 1)) ≠ commEdges r (traj s) then 1 else 0
  have hinf : ∀ N : ℕ, ∃ s ≥ N, commEdges r (traj (s + 1)) ≠ commEdges r (traj s) := by
    intro N
    obtain ⟨s, hsN, hne⟩ := hno N
    by_contra hall
    push Not at hall
    have hconst : ∀ m : ℕ, commEdges r (traj (N + m)) = commEdges r (traj N) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, hall (N + m) (by omega), ih]
    have hs_eq : s = N + (s - N) := (Nat.add_sub_of_le hsN).symm
    exact hne (hs_eq ▸ hconst (s - N))
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hinf 0))
    (fun _ prev ↦ Classical.choose (hinf (prev + 1)))
  have hidx_step : ∀ m : ℕ, idx m + 1 ≤ idx (m + 1) :=
    fun m ↦ (Classical.choose_spec (hinf (idx m + 1))).1
  have hidx_mono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hidx_step m)
  have hidx_one : ∀ m : ℕ, f (idx m) = 1 := by
    intro m
    cases m with
    | zero =>
      have hspec := (Classical.choose_spec (hinf 0)).2
      change f (Classical.choose (hinf 0)) = 1
      simp only [f, hspec, ne_eq, not_false_eq_true, ↓reduceIte]
    | succ m =>
      have hspec := (Classical.choose_spec (hinf (idx m + 1))).2
      change f (Classical.choose (hinf (idx m + 1))) = 1
      simp only [f, hspec, ne_eq, not_false_eq_true, ↓reduceIte]
  have hsum_ge : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' s : ℕ, f s := by
    intro M
    let S : Finset ℕ := (Finset.range M).image idx
    have hcard : S.card = M := by
      rw [Finset.card_image_of_injective _ hidx_mono.injective, Finset.card_range]
    calc (M : ℝ≥0∞) = ∑ _s ∈ S, (1 : ℝ≥0∞) := by simp [hcard]
      _ = ∑ s ∈ S, f s := Finset.sum_congr rfl fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨m, _, rfl⟩
          exact (hidx_one m).symm
      _ ≤ ∑' s : ℕ, f s := sum_le_tsum S
  have htsum_eq : ∑' s : ℕ, f s = switchCount r traj 0 := by
    simp [f, switchCount_def]
  rw [← htsum_eq] at hfin
  cases hval : ∑' s : ℕ, f s with
  | top => simp [hval] at hfin
  | coe a =>
    have hcontra := hsum_ge (Nat.floor a + 1)
    rw [hval, ← ENNReal.coe_natCast, ENNReal.coe_le_coe] at hcontra
    have hcontra' : (Nat.floor a : ℝ≥0) + 1 ≤ a := by exact_mod_cast hcontra
    exact (Nat.lt_floor_add_one a).not_ge hcontra'

/-! ### 2. Block Borel-Cantelli lemma on `SampleSpace n` -/

/-- Block event at index `k : ℕ` for block length `L` and allowed pair sets `A : Fin L → ...`. -/
private def BlockGood {n L : ℕ} (A : Fin L → Finset (AgentPair n))
    (ω : SampleSpace n) (k : ℕ) : Prop :=
  ∀ j : Fin L, ω (k * L + j.1) ∈ A j

/-- Equivalence `ℕ × Fin L ≃ ℕ` partitioning time into contiguous blocks of length `L > 0`. -/
private def blockEquiv (L : ℕ) (hL : 0 < L) : ℕ × Fin L ≃ ℕ where
  toFun p := p.1 * L + p.2.1
  invFun t := (t / L, ⟨t % L, Nat.mod_lt t hL⟩)
  left_inv p := by
    rcases p with ⟨k, ⟨j, hj⟩⟩
    ext
    · dsimp only
      rw [mul_comm k L, Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.add_zero]
    · dsimp only
      rw [mul_comm k L, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  right_inv t := by
    dsimp only
    rw [mul_comm (t / L) L, Nat.div_add_mod]

/-- Under `dwMeasure n hn`, any nonempty block cylinder event occurs for infinitely many block
indices `k : ℕ` almost surely. -/
private theorem ae_infinite_block_event {n L : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    (A : Fin L → Finset (AgentPair n)) (hA : ∀ j : Fin L, (A j).Nonempty) :
    ∀ᵐ ω ∂dwMeasure n hn, Set.Infinite {k : ℕ | BlockGood A ω k} := by
  have hiff : ∀ ω : SampleSpace n,
      Set.Infinite {k : ℕ | BlockGood A ω k} ↔ ∀ N : ℕ, ∃ k ≥ N, BlockGood A ω k := by
    intro ω
    constructor
    · intro h N
      obtain ⟨k, hk_mem, hk_gt⟩ := h.exists_gt N
      exact ⟨k, hk_gt.le, hk_mem⟩
    · intro h
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨k, hk_ge, hk_good⟩ := h (N + 1)
      exact ⟨k, hk_good, by omega⟩
  simp_rw [hiff, ae_all_iff]
  intro N
  rw [ae_iff]
  push Not
  let φ : ℕ × Fin L ≃ ℕ := blockEquiv L hL
  let e1 : SampleSpace n ≃ᵐ (ℕ × Fin L → AgentPair n) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin L ↦ AgentPair n) φ.symm
  let e2 : (ℕ × Fin L → AgentPair n) ≃ᵐ (ℕ → Fin L → AgentPair n) :=
    MeasurableEquiv.curry ℕ (Fin L) (AgentPair n)
  let pack : SampleSpace n → (ℕ → (Fin L → AgentPair n)) := fun ω k j ↦ ω (k * L + j.1)
  have hpack_eq : pack = (e2 : _ → _) ∘ (e1 : _ → _) := by
    funext ω k j
    simp only [Function.comp_apply, e2, MeasurableEquiv.coe_curry, Function.curry_apply,
      pack, e1]
    have h1 : (Equiv.piCongrLeft (fun _ : ℕ × Fin L ↦ AgentPair n) φ.symm) ω
        (φ.symm (k * L + j.1)) = ω (k * L + j.1) :=
      Equiv.piCongrLeft_apply_apply (fun _ : ℕ × Fin L ↦ AgentPair n) φ.symm ω (k * L + j.1)
    have h2 : φ.symm (k * L + j.1) = (k, j) := φ.symm_apply_apply (k, j)
    rw [h2] at h1
    exact h1.symm
  have hpack_meas : Measurable pack := by
    rw [hpack_eq]
    exact e2.measurable.comp e1.measurable
  let μBlock : Measure (Fin L → AgentPair n) :=
    Measure.infinitePi (fun _ : Fin L ↦ uniformPairMeasure n hn)
  have hmap : (dwMeasure n hn).map pack = Measure.infinitePi (fun _ : ℕ ↦ μBlock) := by
    rw [hpack_eq, ← Measure.map_map e2.measurable e1.measurable]
    have h1 : (dwMeasure n hn).map e1 =
        Measure.infinitePi (fun _ : ℕ × Fin L ↦ uniformPairMeasure n hn) := by
      rw [dwMeasure_def]
      exact Measure.infinitePi_map_piCongrLeft
        (fun _ : ℕ × Fin L ↦ uniformPairMeasure n hn) φ.symm
    rw [h1]
    exact Measure.infinitePi_map_curry (fun _ _ ↦ uniformPairMeasure n hn)
  let S : Set (Fin L → AgentPair n) :=
    Set.pi Set.univ (fun j : Fin L ↦ (A j : Set (AgentPair n)))
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun j ↦ (A j).measurableSet
  have hS_pos : 0 < μBlock S := by
    rw [Measure.infinitePi_pi_univ _ fun j ↦ (A j).measurableSet, tprod_fintype,
      pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    rw [uniformPairMeasure_apply_finset, ← pos_iff_ne_zero]
    exact ENNReal.div_pos (Nat.cast_ne_zero.mpr (hA j).card_pos.ne') (ENNReal.natCast_ne_top _)
  let q : ℝ≥0∞ := μBlock Sᶜ
  have hq_lt_one : q < 1 := by
    have hcompl : μBlock Sᶜ = 1 - μBlock S := prob_compl_eq_one_sub hS_meas
    rw [show q = μBlock Sᶜ from rfl, hcompl]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) hS_pos.ne'
  have hbound : ∀ M : ℕ, dwMeasure n hn {ω : SampleSpace n | ∀ k ≥ N, ¬ BlockGood A ω k} ≤
      q ^ M := by
    intro M
    let cyl : Set (ℕ → (Fin L → AgentPair n)) :=
      Set.pi (Finset.Ico N (N + M) : Set ℕ) (fun _ ↦ Sᶜ)
    have hcyl_meas : MeasurableSet cyl :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hS_meas.compl
    have hsub : {ω : SampleSpace n | ∀ k ≥ N, ¬ BlockGood A ω k} ⊆ pack ⁻¹' cyl := by
      intro ω hω k hk
      simp only [Finset.coe_Ico, Set.mem_Ico] at hk
      simp only [S, pack, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Finset.mem_coe,
        forall_const]
      exact hω k hk.1
    calc dwMeasure n hn {ω : SampleSpace n | ∀ k ≥ N, ¬ BlockGood A ω k}
        ≤ dwMeasure n hn (pack ⁻¹' cyl) := measure_mono hsub
      _ = ((dwMeasure n hn).map pack) cyl := (Measure.map_apply hpack_meas hcyl_meas).symm
      _ = (Measure.infinitePi (fun _ : ℕ ↦ μBlock)) cyl := by rw [hmap]
      _ = ∏ _k ∈ Finset.Ico N (N + M), q :=
          Measure.infinitePi_pi _ fun _ _ ↦ hS_meas.compl
      _ = q ^ M := by simp [Finset.prod_const, Nat.card_Ico]
  have htend : Tendsto (fun M : ℕ ↦ q ^ M) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one
  exact le_antisymm (ge_of_tendsto' htend hbound) zero_le

/-! ### 3. Event Ω₂: symmetry of the eventual communication graph (`(\ref{Conr_6})`) -/

/-- Block length $B_{i, j} = 1 + \lceil \log_{1 - \mu_i}(r_j / r_i) \rceil \ge 1$. -/
private noncomputable def symBlockLen {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) : ℕ :=
  1 + Int.toNat ⌈Real.log (r j / r i) / Real.log (1 - μ i)⌉

private lemma symBlockLen_pos {n : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) :
    0 < symBlockLen r μ i j := by
  simp [symBlockLen]

private lemma symBlockLen_pow_bound {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) {i j : Fin n} :
    (1 - μ i) ^ symBlockLen r μ i j * r i ≤ r j := by
  have hri : 0 < r i := hr i
  have hrj : 0 < r j := hr j
  have hbase_pos : 0 < 1 - μ i := sub_pos.mpr (hμ i).2
  have hbase_lt : 1 - μ i < 1 := sub_lt_self 1 (hμ i).1
  have hlog_base : Real.log (1 - μ i) < 0 := Real.log_neg hbase_pos hbase_lt
  have hratio_pos : 0 < r j / r i := div_pos hrj hri
  set B : ℕ := symBlockLen r μ i j
  have hB_ge : Real.log (r j / r i) / Real.log (1 - μ i) ≤ (B : ℝ) := by
    have hceil : Real.log (r j / r i) / Real.log (1 - μ i) ≤
        (⌈Real.log (r j / r i) / Real.log (1 - μ i)⌉ : ℝ) := Int.le_ceil _
    have htoNat : (⌈Real.log (r j / r i) / Real.log (1 - μ i)⌉ : ℝ) ≤
        (Int.toNat ⌈Real.log (r j / r i) / Real.log (1 - μ i)⌉ : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    have hB_cast : (B : ℝ) =
        1 + (Int.toNat ⌈Real.log (r j / r i) / Real.log (1 - μ i)⌉ : ℝ) := by
      simp [B, symBlockLen]
    linarith
  have hmul_le : (B : ℝ) * Real.log (1 - μ i) ≤ Real.log (r j / r i) := by
    have h1 := mul_le_mul_of_nonpos_right hB_ge hlog_base.le
    rwa [div_mul_cancel₀ _ hlog_base.ne] at h1
  have hexp_le : (1 - μ i) ^ B ≤ r j / r i := by
    calc (1 - μ i) ^ B = Real.exp ((B : ℝ) * Real.log (1 - μ i)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      _ ≤ Real.exp (Real.log (r j / r i)) := Real.exp_le_exp.mpr hmul_le
      _ = r j / r i := Real.exp_log hratio_pos
  exact (mul_le_mul_of_nonneg_right hexp_le hri.le).trans_eq (div_mul_cancel₀ _ hri.ne')

/-- Running `B = symBlockLen r μ i j` consecutive `{i, j}` updates from `s₀ ≥ τ` when
`(j, i) ∈ commEdges r (X τ)` pulls `i` within `r j` of `j`. -/
private lemma eventual_sym_edge_of_block {n d : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) {traj : ℕ → OpinionState n d} {u : ℕ → AgentPair n}
    (htraj : ∀ t, traj (t + 1) = dwStep r μ (u t) (traj t))
    {τ s₀ : ℕ} (hs₀ : τ ≤ s₀)
    (hstab : ∀ s ≥ τ, commEdges r (traj s) = commEdges r (traj τ))
    {i j : Fin n} (hij : i ≠ j)
    (hji : (j, i) ∈ commEdges r (traj τ))
    (hblock : ∀ t < symBlockLen r μ i j, u (s₀ + t) = unorderedPair i j hij) :
    (i, j) ∈ commEdges r (traj τ) := by
  set B : ℕ := symBlockLen r μ i j
  have hbase_pos : 0 < 1 - μ i := sub_pos.mpr (hμ i).2
  have hbase_le : 1 - μ i ≤ 1 := (sub_lt_self 1 (hμ i).1).le
  have hind : ∀ t ≤ B,
      ‖traj (s₀ + t) i - traj (s₀ + t) j‖ ≤ r j ∨
        ‖traj (s₀ + t) j - traj (s₀ + t) i‖ ≤ (1 - μ i) ^ t * r i := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      rw [Nat.add_zero, pow_zero, one_mul]
      have hmem : (j, i) ∈ commEdges r (traj s₀) := (hstab s₀ hs₀).symm ▸ hji
      exact (mem_commEdges_iff r (traj s₀) j i).mp hmem
    | succ t ih =>
      intro htB
      rcases ih (by omega) with hdone | hdecay
      · left
        have hmem_t : (i, j) ∈ commEdges r (traj (s₀ + t)) :=
          (mem_commEdges_iff r (traj (s₀ + t)) i j).mpr hdone
        have hmem_succ : (i, j) ∈ commEdges r (traj (s₀ + (t + 1))) := by
          rw [hstab (s₀ + (t + 1)) (by omega), ← hstab (s₀ + t) (by omega)]
          exact hmem_t
        exact (mem_commEdges_iff r (traj (s₀ + (t + 1))) i j).mp hmem_succ
      · by_cases hclose : ‖traj (s₀ + t) i - traj (s₀ + t) j‖ ≤ r j
        · left
          have hmem_t : (i, j) ∈ commEdges r (traj (s₀ + t)) :=
            (mem_commEdges_iff r (traj (s₀ + t)) i j).mpr hclose
          have hmem_succ : (i, j) ∈ commEdges r (traj (s₀ + (t + 1))) := by
            rw [hstab (s₀ + (t + 1)) (by omega), ← hstab (s₀ + t) (by omega)]
            exact hmem_t
          exact (mem_commEdges_iff r (traj (s₀ + (t + 1))) i j).mp hmem_succ
        · right
          have hpow_le_one : (1 - μ i) ^ t ≤ 1 := pow_le_one₀ hbase_pos.le hbase_le
          have hdist_ri : ‖traj (s₀ + t) j - traj (s₀ + t) i‖ ≤ r i :=
            hdecay.trans (mul_le_of_le_one_left (hr i).le hpow_le_one)
          have hstep_eq : s₀ + (t + 1) = (s₀ + t) + 1 := by omega
          rw [hstep_eq, htraj (s₀ + t), hblock t (by omega)]
          have hxi : dwStep r μ (unorderedPair i j hij) (traj (s₀ + t)) i =
              traj (s₀ + t) i + μ i • (traj (s₀ + t) j - traj (s₀ + t) i) := by
            rw [dwStep_unorderedPair_left, ite_eq_left_iff.mpr (fun hnot ↦ absurd hdist_ri hnot)]
          have hxj : dwStep r μ (unorderedPair i j hij) (traj (s₀ + t)) j = traj (s₀ + t) j := by
            rw [dwStep_unorderedPair_right, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hclose)]
          have hdiff : dwStep r μ (unorderedPair i j hij) (traj (s₀ + t)) j -
              dwStep r μ (unorderedPair i j hij) (traj (s₀ + t)) i =
              (1 - μ i) • (traj (s₀ + t) j - traj (s₀ + t) i) := by
            rw [hxi, hxj]
            module
          rw [hdiff, norm_smul, Real.norm_of_nonneg hbase_pos.le, pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left hdecay hbase_pos.le
  have hfinal : ‖traj (s₀ + B) i - traj (s₀ + B) j‖ ≤ r j := by
    rcases hind B le_rfl with hdone | hdecay
    · exact hdone
    · rw [norm_sub_rev]
      exact hdecay.trans (symBlockLen_pow_bound hr hμ)
  rw [← hstab (s₀ + B) (by omega), mem_commEdges_iff]
  exact hfinal

/-! ### 4. Event Ω₃: $3 \times 3$ cyclic matrix $Q$ (`(\ref{Conr_7})`) and transitivity -/

private noncomputable def matQ1 {n : ℕ} (μ : Fin n → ℝ) (l' m' : Fin n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - μ l', μ l', 0;
     μ m', 1 - μ m', 0;
     0, 0, 1]

private noncomputable def matQ2 {n : ℕ} (μ : Fin n → ℝ) (m' h' : Fin n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 1 - μ m', μ m';
     0, μ h', 1 - μ h']

private noncomputable def matQ {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  matQ2 μ m' h' * matQ1 μ l' m'

private lemma matQ1_isStochastic {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ) (l' m' : Fin n) :
    ProbabilityTheory.IsStochasticMatrix (matQ1 μ l' m') := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [matQ1] <;>
      linarith [(hμ l').1, (hμ l').2, (hμ m').1, (hμ m').2]
  · fin_cases i <;> simp [matQ1, Fin.sum_univ_three]

private lemma matQ2_isStochastic {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ) (m' h' : Fin n) :
    ProbabilityTheory.IsStochasticMatrix (matQ2 μ m' h') := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [matQ2] <;>
      linarith [(hμ m').1, (hμ m').2, (hμ h').1, (hμ h').2]
  · fin_cases i <;> simp [matQ2, Fin.sum_univ_three]

private lemma matQ_isStochastic {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (l' m' h' : Fin n) :
    ProbabilityTheory.IsStochasticMatrix (matQ μ l' m' h') :=
  (matQ2_isStochastic hμ m' h').mul (matQ1_isStochastic hμ l' m')

private lemma matQ_entry_00 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 0 0 = 1 - μ l' := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_01 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 0 1 = μ l' := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_02 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 0 2 = 0 := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_10 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 1 0 = (1 - μ m') * μ m' := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_11 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 1 1 = (1 - μ m') * (1 - μ m') := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_12 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 1 2 = μ m' := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_20 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 2 0 = μ h' * μ m' := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_21 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 2 1 = μ h' * (1 - μ m') := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_entry_22 {n : ℕ} (μ : Fin n → ℝ) (l' m' h' : Fin n) :
    matQ μ l' m' h' 2 2 = 1 - μ h' := by
  simp [matQ, matQ1, matQ2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matQ_isPrimitive {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (l' m' h' : Fin n) :
    (matQ μ l' m' h').IsPrimitive := by
  refine ⟨(matQ_isStochastic hμ l' m' h').nonneg, 2, by omega, fun i j ↦ ?_⟩
  have hl1 : 0 < μ l' := (hμ l').1
  have hl2 : 0 < 1 - μ l' := sub_pos.mpr (hμ l').2
  have hm1 : 0 < μ m' := (hμ m').1
  have hm2 : 0 < 1 - μ m' := sub_pos.mpr (hμ m').2
  have hh1 : 0 < μ h' := (hμ h').1
  have hh2 : 0 < 1 - μ h' := sub_pos.mpr (hμ h').2
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      matQ_entry_00, matQ_entry_01, matQ_entry_02,
      matQ_entry_10, matQ_entry_11, matQ_entry_12,
      matQ_entry_20, matQ_entry_21, matQ_entry_22] <;>
    positivity

private lemma matQ_isIrreducible {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (l' m' h' : Fin n) :
    (matQ μ l' m' h').IsIrreducible :=
  (matQ_isPrimitive hμ l' m' h').isIrreducible

private lemma matQ_isAperiodic {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (l' m' h' : Fin n) :
    (matQ μ l' m' h').IsAperiodic := by
  have hIrr := matQ_isIrreducible hμ l' m' h'
  rw [Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr]
  refine Matrix.matrixPeriod_eq_one_of_pos_diag hIrr ⟨0, ?_⟩
  rw [matQ_entry_00]
  exact sub_pos.mpr (hμ l').2

/-- Cycle length $K_1(l', m', h') \ge 1$ chosen from `primitive_stochastic_pow_oscillation_le`
(`Lemma app2`) so that $K_1$ 3-step cycles contract oscillation below $\min\{r_{l'}, r_{h'}\}$. -/
private noncomputable def tripleCycles {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) (l' m' h' : Fin n) : ℕ :=
  let h := primitive_stochastic_pow_oscillation_le (by simp : 2 ≤ Fintype.card (Fin 3))
    (matQ_isStochastic hμ l' m' h') (matQ_isIrreducible hμ l' m' h')
    (matQ_isAperiodic hμ l' m' h')
  let c := Classical.choose h
  let hc := (Classical.choose_spec h).1
  let α := Classical.choose (Classical.choose_spec h).2
  let hα0 := (Classical.choose_spec (Classical.choose_spec h).2).1
  let hα1 := (Classical.choose_spec (Classical.choose_spec h).2).2.1
  let D₀ := min (r l') (r m') + min (r h') (r m')
  let htend : Tendsto (fun k : ℕ ↦ c * α ^ k * D₀) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1
    simpa using (hp.const_mul c).mul_const D₀
  let hpos : 0 < min (r l') (r h') := lt_min (hr l') (hr h')
  max 1 (Classical.choose (Metric.tendsto_atTop.mp htend (min (r l') (r h')) hpos))

private lemma tripleCycles_pos {n : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) (l' m' h' : Fin n) :
    0 < tripleCycles hr hμ l' m' h' := by
  have h1 : 1 ≤ tripleCycles hr hμ l' m' h' := le_max_left 1 _
  omega

private lemma tripleCycles_pow_oscillation_le {n d : ℕ} {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) (l' m' h' : Fin n)
    (Z : Fin 3 → EuclideanSpace ℝ (Fin d))
    (hZ : rowOscillation Z ≤ min (r l') (r m') + min (r h') (r m')) :
    rowOscillation (fun i ↦ ∑ j : Fin 3,
        (matQ μ l' m' h' ^ tripleCycles hr hμ l' m' h') i j • Z j) ≤
      min (r l') (r h') := by
  set h := primitive_stochastic_pow_oscillation_le (by simp : 2 ≤ Fintype.card (Fin 3))
    (matQ_isStochastic hμ l' m' h') (matQ_isIrreducible hμ l' m' h')
    (matQ_isAperiodic hμ l' m' h')
  set c := Classical.choose h
  have hc : 0 < c := (Classical.choose_spec h).1
  set α := Classical.choose (Classical.choose_spec h).2
  have hα0 : 0 < α := (Classical.choose_spec (Classical.choose_spec h).2).1
  have hα1 : α < 1 := (Classical.choose_spec (Classical.choose_spec h).2).2.1
  have hbound := (Classical.choose_spec (Classical.choose_spec h).2).2.2
  set D₀ : ℝ := min (r l') (r m') + min (r h') (r m')
  have htend : Tendsto (fun k : ℕ ↦ c * α ^ k * D₀) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1
    simpa using (hp.const_mul c).mul_const D₀
  have hpos : 0 < min (r l') (r h') := lt_min (hr l') (hr h')
  set K₀ := Classical.choose (Metric.tendsto_atTop.mp htend (min (r l') (r h')) hpos)
  have hK₀ := Classical.choose_spec (Metric.tendsto_atTop.mp htend (min (r l') (r h')) hpos)
  set K₁ := tripleCycles hr hμ l' m' h'
  have hK₁_ge : K₀ ≤ K₁ := le_max_right 1 K₀
  have hD₀_nonneg : 0 ≤ D₀ :=
    add_nonneg (le_min (hr l').le (hr m').le) (le_min (hr h').le (hr m').le)
  have hsmall : c * α ^ K₁ * D₀ ≤ min (r l') (r h') := by
    have h1 := hK₀ K₁ hK₁_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg hc.le (pow_nonneg hα0.le _)) hD₀_nonneg)] at h1
    exact h1.le
  calc rowOscillation (fun i ↦ ∑ j : Fin 3, (matQ μ l' m' h' ^ K₁) i j • Z j)
      ≤ c * α ^ K₁ * rowOscillation Z := hbound K₁ d Z
    _ ≤ c * α ^ K₁ * D₀ :=
        mul_le_mul_of_nonneg_left hZ (mul_nonneg hc.le (pow_nonneg hα0.le _))
    _ ≤ min (r l') (r h') := hsmall

/-- Allowed pair at index `q : Fin (3 * K)` cycling `{l', m'}, {m', h'}, {h', l'}`. -/
private def cyclePair {n : ℕ} {l' m' h' : Fin n}
    (hlm : l' ≠ m') (hmh : m' ≠ h') (hlh : l' ≠ h') (q : ℕ) : AgentPair n :=
  if q % 3 = 0 then unorderedPair l' m' hlm
  else if q % 3 = 1 then unorderedPair m' h' hmh
  else unorderedPair h' l' hlh.symm

/-- Single 3-step cycle `({l', m'}, {m', h'}, {h', l'})` multiplies `![X l', X m', X h']` by
`matQ μ l' m' h'` when `{l', m'}` and `{m', h'}` are bidirectional edges and `{l', h'}` has no
directed edge in either direction (`(\ref{Conr_7})`). -/
private lemma three_step_cycle_eq_matQ {n d : ℕ} {r μ : Fin n → ℝ}
    {traj : ℕ → OpinionState n d} {u : ℕ → AgentPair n}
    (htraj : ∀ t, traj (t + 1) = dwStep r μ (u t) (traj t))
    {s : ℕ}
    {l' m' h' : Fin n} (hlm : l' ≠ m') (hmh : m' ≠ h') (hlh : l' ≠ h')
    (hu0 : u s = unorderedPair l' m' hlm)
    (hu1 : u (s + 1) = unorderedPair m' h' hmh)
    (hu2 : u (s + 2) = unorderedPair h' l' hlh.symm)
    (he0_lm : (l', m') ∈ commEdges r (traj s))
    (he0_ml : (m', l') ∈ commEdges r (traj s))
    (he1_mh : (m', h') ∈ commEdges r (traj (s + 1)))
    (he1_hm : (h', m') ∈ commEdges r (traj (s + 1)))
    (he2_lh : (l', h') ∉ commEdges r (traj (s + 2)))
    (he2_hl : (h', l') ∉ commEdges r (traj (s + 2))) :
    (![traj (s + 3) l', traj (s + 3) m', traj (s + 3) h'] :
      Fin 3 → EuclideanSpace ℝ (Fin d)) =
      fun a ↦ ∑ b : Fin 3, matQ μ l' m' h' a b •
        (![traj s l', traj s m', traj s h'] : Fin 3 → EuclideanSpace ℝ (Fin d)) b := by
  have h1_l : traj (s + 1) l' =
      (1 - μ l') • traj s l' + μ l' • traj s m' := by
    rw [htraj s, hu0, dwStep_unorderedPair_left,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd ((mem_commEdges_iff r (traj s) m' l').mp he0_ml) hnot)]
    module
  have h1_m : traj (s + 1) m' =
      μ m' • traj s l' + (1 - μ m') • traj s m' := by
    rw [htraj s, hu0, dwStep_unorderedPair_right,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd ((mem_commEdges_iff r (traj s) l' m').mp he0_lm) hnot)]
    module
  have h1_h : traj (s + 1) h' = traj s h' := by
    have hnot : ¬ memPair h' (unorderedPair l' m' hlm) :=
      (memPair_unorderedPair h' l' m' hlm).not.mpr (by push Not; exact ⟨hlh.symm, hmh.symm⟩)
    rw [htraj s, hu0, dwStep_apply_other r μ _ _ hnot]
  have h2_l : traj (s + 2) l' = traj (s + 1) l' := by
    have hnot : ¬ memPair l' (unorderedPair m' h' hmh) :=
      (memPair_unorderedPair l' m' h' hmh).not.mpr (by push Not; exact ⟨hlm, hlh⟩)
    rw [htraj (s + 1), hu1, dwStep_apply_other r μ _ _ hnot]
  have h2_m : traj (s + 2) m' =
      (1 - μ m') • traj (s + 1) m' + μ m' • traj (s + 1) h' := by
    rw [htraj (s + 1), hu1, dwStep_unorderedPair_left,
      ite_eq_left_iff.mpr
        (fun hnot ↦ absurd ((mem_commEdges_iff r (traj (s + 1)) h' m').mp he1_hm) hnot)]
    module
  have h2_h : traj (s + 2) h' =
      μ h' • traj (s + 1) m' + (1 - μ h') • traj (s + 1) h' := by
    rw [htraj (s + 1), hu1, dwStep_unorderedPair_right,
      ite_eq_left_iff.mpr
        (fun hnot ↦ absurd ((mem_commEdges_iff r (traj (s + 1)) m' h').mp he1_mh) hnot)]
    module
  have h3_eq : traj (s + 3) = traj (s + 2) := by
    funext x
    rw [htraj (s + 2), hu2]
    by_cases hx1 : x = h'
    · subst hx1
      rw [dwStep_unorderedPair_left,
        ite_eq_right_iff.mpr
          (fun hle ↦ absurd ((mem_commEdges_iff r (traj (s + 2)) l' x).mpr hle) he2_lh)]
    · by_cases hx2 : x = l'
      · subst hx2
        rw [dwStep_unorderedPair_right,
          ite_eq_right_iff.mpr
            (fun hle ↦ absurd ((mem_commEdges_iff r (traj (s + 2)) h' x).mpr hle) he2_hl)]
      · have hnot : ¬ memPair x (unorderedPair h' l' hlh.symm) :=
          (memPair_unorderedPair x h' l' hlh.symm).not.mpr (by push Not; exact ⟨hx1, hx2⟩)
        rw [dwStep_apply_other r μ _ _ hnot]
  funext a
  rw [Fin.sum_univ_three]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      matQ_entry_00, matQ_entry_01, matQ_entry_02,
      matQ_entry_10, matQ_entry_11, matQ_entry_12,
      matQ_entry_20, matQ_entry_21, matQ_entry_22,
      h3_eq, h2_l, h2_m, h2_h, h1_l, h1_m, h1_h] <;>
    module

/-- Transitivity contradiction (`(\ref{Conr_7})`–`(\ref{Conr_8})`): if `(l', m')` and
`(m', h')` are bidirectional edges in `commEdges r (X τ)` for pairwise distinct `l', m', h'`, and
a block of `K₁ = tripleCycles hr hμ l' m' h'` cycles occurs at `s₀ ≥ τ`, then
`(l', h') ∈ commEdges r (X τ)`. -/
private lemma eventual_trans_edge_of_block {n d : ℕ} {r μ : Fin n → ℝ} (hr : ValidConfidence r)
    (hμ : ValidWeights μ) {traj : ℕ → OpinionState n d} {u : ℕ → AgentPair n}
    (htraj : ∀ t, traj (t + 1) = dwStep r μ (u t) (traj t))
    {τ s₀ : ℕ} (hs₀ : τ ≤ s₀)
    (hstab : ∀ s ≥ τ, commEdges r (traj s) = commEdges r (traj τ))
    (hsym : ∀ a b, (a, b) ∈ commEdges r (traj τ) ↔ (b, a) ∈ commEdges r (traj τ))
    {l' m' h' : Fin n} (hlm : l' ≠ m') (hmh : m' ≠ h') (hlh : l' ≠ h')
    (helm : (l', m') ∈ commEdges r (traj τ))
    (hemh : (m', h') ∈ commEdges r (traj τ))
    (hblock : ∀ q < 3 * tripleCycles hr hμ l' m' h', u (s₀ + q) = cyclePair hlm hmh hlh q) :
    (l', h') ∈ commEdges r (traj τ) := by
  by_contra hnot_lh
  have hnot_hl : (h', l') ∉ commEdges r (traj τ) := fun h ↦ hnot_lh ((hsym h' l').mp h)
  set K₁ : ℕ := tripleCycles hr hμ l' m' h'
  set Z : ℕ → Fin 3 → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ ![traj (s₀ + 3 * t) l', traj (s₀ + 3 * t) m', traj (s₀ + 3 * t) h']
  have hstep : ∀ t < K₁,
      Z (t + 1) = fun a ↦ ∑ b : Fin 3, matQ μ l' m' h' a b • Z t b := by
    intro t ht
    have hq0 : u (s₀ + 3 * t) = unorderedPair l' m' hlm := by
      simpa [cyclePair] using hblock (3 * t) (by omega)
    have hq1 : u ((s₀ + 3 * t) + 1) = unorderedPair m' h' hmh := by
      have hmod : (3 * t + 1) % 3 = 1 := by omega
      have h := hblock (3 * t + 1) (by omega)
      simp only [cyclePair, hmod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h
      simpa [Nat.add_assoc] using h
    have hq2 : u ((s₀ + 3 * t) + 2) = unorderedPair h' l' hlh.symm := by
      have hmod0 : (3 * t + 2) % 3 ≠ 0 := by omega
      have hmod1 : (3 * t + 2) % 3 ≠ 1 := by omega
      have h := hblock (3 * t + 2) (by omega)
      simp only [cyclePair, hmod0, hmod1, ↓reduceIte] at h
      simpa [Nat.add_assoc] using h
    have hst0 : commEdges r (traj (s₀ + 3 * t)) = commEdges r (traj τ) := hstab _ (by omega)
    have hst1 : commEdges r (traj ((s₀ + 3 * t) + 1)) = commEdges r (traj τ) :=
      hstab _ (by omega)
    have hst2 : commEdges r (traj ((s₀ + 3 * t) + 2)) = commEdges r (traj τ) :=
      hstab _ (by omega)
    have h3eq : s₀ + 3 * (t + 1) = (s₀ + 3 * t) + 3 := by omega
    simp only [Z, h3eq]
    exact three_step_cycle_eq_matQ htraj hlm hmh hlh hq0 hq1 hq2
      (hst0 ▸ helm) (hst0 ▸ (hsym l' m').mp helm)
      (hst1 ▸ hemh) (hst1 ▸ (hsym m' h').mp hemh)
      (hst2 ▸ hnot_lh) (hst2 ▸ hnot_hl)
  have hpow : ∀ t ≤ K₁,
      Z t = fun a ↦ ∑ b : Fin 3, (matQ μ l' m' h' ^ t) a b • Z 0 b := by
    intro t
    induction t with
    | zero =>
      intro _
      funext a
      simp [pow_zero, Matrix.one_apply]
    | succ t ih =>
      intro ht
      rw [hstep t (by omega)]
      funext a
      simp_rw [ih (by omega), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_smul, pow_succ', Matrix.mul_apply]
  have hZ0_osc : rowOscillation (Z 0) ≤ min (r l') (r m') + min (r h') (r m') := by
    have hnonneg : 0 ≤ min (r l') (r m') + min (r h') (r m') :=
      add_nonneg (le_min (hr l').le (hr m').le) (le_min (hr h').le (hr m').le)
    rw [rowOscillation_le_iff _ hnonneg]
    have hst0 : commEdges r (traj s₀) = commEdges r (traj τ) := hstab s₀ hs₀
    have d_lm1 : ‖traj s₀ l' - traj s₀ m'‖ ≤ r m' :=
      (mem_commEdges_iff r (traj s₀) l' m').mp (hst0 ▸ helm)
    have d_lm2 : ‖traj s₀ l' - traj s₀ m'‖ ≤ r l' := by
      rw [norm_sub_rev]
      exact (mem_commEdges_iff r (traj s₀) m' l').mp (hst0 ▸ (hsym l' m').mp helm)
    have d_lm : ‖traj s₀ l' - traj s₀ m'‖ ≤ min (r l') (r m') := le_min d_lm2 d_lm1
    have d_mh1 : ‖traj s₀ m' - traj s₀ h'‖ ≤ r h' :=
      (mem_commEdges_iff r (traj s₀) m' h').mp (hst0 ▸ hemh)
    have d_mh2 : ‖traj s₀ m' - traj s₀ h'‖ ≤ r m' := by
      rw [norm_sub_rev]
      exact (mem_commEdges_iff r (traj s₀) h' m').mp (hst0 ▸ (hsym m' h').mp hemh)
    have d_mh : ‖traj s₀ m' - traj s₀ h'‖ ≤ min (r h') (r m') := le_min d_mh1 d_mh2
    have d_lh : ‖traj s₀ l' - traj s₀ h'‖ ≤ min (r l') (r m') + min (r h') (r m') := by
      calc ‖traj s₀ l' - traj s₀ h'‖
          = ‖(traj s₀ l' - traj s₀ m') + (traj s₀ m' - traj s₀ h')‖ := by congr 1; abel
        _ ≤ ‖traj s₀ l' - traj s₀ m'‖ + ‖traj s₀ m' - traj s₀ h'‖ := norm_add_le _ _
        _ ≤ min (r l') (r m') + min (r h') (r m') := add_le_add d_lm d_mh
    have hrm : 0 ≤ min (r h') (r m') := le_min (hr h').le (hr m').le
    have hlm0 : 0 ≤ min (r l') (r m') := le_min (hr l').le (hr m').le
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp only [Z] <;> simp only [Nat.mul_zero, Nat.add_zero]
    · simp only [sub_self, norm_zero]; exact hnonneg
    · exact d_lm.trans (le_add_of_nonneg_right hrm)
    · exact d_lh
    · rw [norm_sub_rev]; exact d_lm.trans (le_add_of_nonneg_right hrm)
    · simp only [sub_self, norm_zero]; exact hnonneg
    · exact d_mh.trans (le_add_of_nonneg_left hlm0)
    · rw [norm_sub_rev]; exact d_lh
    · rw [norm_sub_rev]; exact d_mh.trans (le_add_of_nonneg_left hlm0)
    · simp only [sub_self, norm_zero]; exact hnonneg
  have hZK1_osc : rowOscillation (Z K₁) ≤ min (r l') (r h') := by
    rw [hpow K₁ le_rfl]
    exact tripleCycles_pow_oscillation_le hr hμ l' m' h' (Z 0) hZ0_osc
  have hclose : ‖traj (s₀ + 3 * K₁) l' - traj (s₀ + 3 * K₁) h'‖ ≤ r h' := by
    have h1 : ‖Z K₁ 0 - Z K₁ 2‖ ≤ rowOscillation (Z K₁) := norm_sub_le_rowOscillation (Z K₁) 0 2
    exact h1.trans (hZK1_osc.trans (min_le_right _ _))
  apply hnot_lh
  rw [← hstab (s₀ + 3 * K₁) (by omega), mem_commEdges_iff]
  exact hclose

/-! ### 5. Convex-hull displacement bound on isolated subsets -/

/-- If `N₁` has no edges to `Finset.univ \ N₁` during `[s₁, s₂)`, then for every `a, b ∈ N₁`,
`‖X(s₂) a - X(s₁) b‖ ≤ clusterDiam (X(s₁)) N₁`. -/
private lemma dist_to_initial_le_clusterDiam_of_isolated {n d : ℕ} {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) (u : ℕ → AgentPair n) (X₀ : OpinionState n d)
    {N₁ : Finset (Fin n)} {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂)
    (hiso : ∀ s, s₁ ≤ s → s < s₂ →
      ¬ HasEdgeBetween r (dwControlTraj r μ u X₀ s) N₁ (Finset.univ \ N₁))
    {a b : Fin n} (ha : a ∈ N₁) (hb : b ∈ N₁) :
    ‖dwControlTraj r μ u X₀ s₂ a - dwControlTraj r μ u X₀ s₁ b‖ ≤
      clusterDiam (dwControlTraj r μ u X₀ s₁) N₁ := by
  induction hs₁₂ generalizing a with
  | refl =>
    exact dist_le_clusterDiam _ ha hb
  | @step m hm ih =>
    set X := dwControlTraj r μ u X₀ m
    have hiso_m : ¬ HasEdgeBetween r X N₁ (Finset.univ \ N₁) := hiso m hm (Nat.lt_succ_self m)
    have hstep_mem : ∃ a' ∈ N₁, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
        dwStep r μ (u m) X a = (1 - lam) • X a + lam • X a' := by
      by_cases ha1 : a = (u m).1.1
      · subst ha1
        rw [dwStep_apply_fst]
        split_ifs with hcond
        · have he2 : (u m).1.2 ∈ N₁ := by
            by_contra hnot
            apply hiso_m
            refine ⟨(u m).1.1, ha, (u m).1.2,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, Or.inr ?_⟩
            exact (mem_commEdges_iff r X (u m).1.2 (u m).1.1).mpr hcond
          refine ⟨(u m).1.2, he2, μ (u m).1.1, (hμ (u m).1.1).1.le, (hμ (u m).1.1).2.le, ?_⟩
          module
        · refine ⟨(u m).1.1, ha, 0, le_rfl, zero_le_one, ?_⟩
          module
      · by_cases ha2 : a = (u m).1.2
        · subst ha2
          rw [dwStep_apply_snd]
          split_ifs with hcond
          · have he1 : (u m).1.1 ∈ N₁ := by
              by_contra hnot
              apply hiso_m
              refine ⟨(u m).1.2, ha, (u m).1.1,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, Or.inr ?_⟩
              exact (mem_commEdges_iff r X (u m).1.1 (u m).1.2).mpr hcond
            refine ⟨(u m).1.1, he1, μ (u m).1.2, (hμ (u m).1.2).1.le, (hμ (u m).1.2).2.le, ?_⟩
            module
          · refine ⟨(u m).1.2, ha, 0, le_rfl, zero_le_one, ?_⟩
            module
        · have hnotmem : ¬ memPair a (u m) := by simp [memPair_iff, ha1, ha2]
          rw [dwStep_apply_other r μ (u m) X hnotmem]
          refine ⟨a, ha, 0, le_rfl, zero_le_one, ?_⟩
          module
    obtain ⟨a', ha', lam, hlam0, hlam1, hxa⟩ := hstep_mem
    set Y := dwControlTraj r μ u X₀ s₁ b
    have hvec : dwControlTraj r μ u X₀ (m + 1) a - Y =
        (1 - lam) • (X a - Y) + lam • (X a' - Y) := by
      rw [dwControlTraj_succ, hxa]
      module
    rw [hvec]
    set D : ℝ := clusterDiam (dwControlTraj r μ u X₀ s₁) N₁
    calc ‖(1 - lam) • (X a - Y) + lam • (X a' - Y)‖
        ≤ ‖(1 - lam) • (X a - Y)‖ + ‖lam • (X a' - Y)‖ := norm_add_le _ _
      _ = (1 - lam) * ‖X a - Y‖ + lam * ‖X a' - Y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1),
            Real.norm_of_nonneg hlam0]
      _ ≤ (1 - lam) * D + lam * D := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (ih (fun s hs hsm ↦ hiso s hs (Nat.lt_succ_of_lt hsm)) ha)
              (sub_nonneg.mpr hlam1))
            (mul_le_mul_of_nonneg_left (ih (fun s hs hsm ↦ hiso s hs (Nat.lt_succ_of_lt hsm)) ha')
              hlam0)
      _ = D := by ring

/-! ### 6. Main theorems: `Theorem \ref{Main_result}` and `Theorem \ref{result2}` -/

/-- **Theorem `Main_result`** (`\label{Main_result}`, Section II and Section III.B): if the
directed communication graph switches only finitely many times almost surely, then for every
initial state $X(0) \in \mathbb{R}^{n \times d}$, almost surely every agent's opinion converges to a
fixed limit vector $x_i^*$, and for all $i \neq j$, either $x_i^* = x_j^*$ or
$\|x_i^* - x_j^*\| \ge \max\{r_i, r_j\}$. -/
theorem main_result_of_ae_switchCount_lt_top {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    (X₀ : OpinionState n d)
    (hae_switch : ∀ᵐ ω ∂dwMeasure n hn, switchCount r (dwTraj r μ X₀ ω) 0 < ⊤) :
    ∀ᵐ ω ∂dwMeasure n hn,
      ∃ xStar : OpinionState n d,
        (∀ i : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar i))) ∧
        (∀ i j : Fin n, i ≠ j → xStar i = xStar j ∨ max (r i) (r j) ≤ ‖xStar i - xStar j‖) := by
  classical
  have hNe : NeZero n := ⟨by omega⟩
  have hae_sym : ∀ᵐ ω ∂dwMeasure n hn,
      ∀ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        Set.Infinite {k : ℕ |
          BlockGood (L := symBlockLen r μ p.1.1 p.1.2)
            (fun _ ↦ {unorderedPair p.1.1 p.1.2 p.2}) ω k} := by
    rw [ae_all_iff]
    intro p
    exact ae_infinite_block_event hn (symBlockLen_pos r μ p.1.1 p.1.2) _ fun _ ↦
      Finset.singleton_nonempty _
  have hae_trans : ∀ᵐ ω ∂dwMeasure n hn,
      ∀ q : { q : Fin n × Fin n × Fin n //
        q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 },
        Set.Infinite {k : ℕ |
          BlockGood (L := 3 * tripleCycles hr hμ q.1.1 q.1.2.1 q.1.2.2)
            (fun idx ↦ {cyclePair q.2.1 q.2.2.1 q.2.2.2 idx.1}) ω k} := by
    rw [ae_all_iff]
    intro q
    exact ae_infinite_block_event hn
      (Nat.mul_pos (by omega) (tripleCycles_pos hr hμ q.1.1 q.1.2.1 q.1.2.2)) _ fun _ ↦
      Finset.singleton_nonempty _
  let K₃ : ℕ := max 1 (n - 1)
  have hK₃_pos : 0 < K₃ := by omega
  let starAgents : Fin n → Fin (n - 1) → Fin n := fun m idx ↦
    ⟨if idx.1 < m.1 then idx.1 else idx.1 + 1, by
      have hm := m.2
      have hidx := idx.2
      split_ifs <;> omega⟩
  have hstar_ne : ∀ (m : Fin n) (idx : Fin (n - 1)), starAgents m idx ≠ m := by
    intro m idx heq
    have hv := congrArg Fin.val heq
    dsimp only [starAgents] at hv
    split_ifs at hv <;> omega
  have hstar_surj : ∀ (m l : Fin n) (hlm : l ≠ m), ∃ idx : Fin (n - 1), starAgents m idx = l := by
    intro m l hlm
    have hval : l.1 ≠ m.1 := fun h ↦ hlm (Fin.ext h)
    by_cases hlt : l.1 < m.1
    · refine ⟨⟨l.1, by omega⟩, Fin.ext ?_⟩
      simp [starAgents, hlt]
    · refine ⟨⟨l.1 - 1, by omega⟩, Fin.ext ?_⟩
      have hnot : ¬ (l.1 - 1 < m.1) := by omega
      simp [starAgents, hnot]
      omega
  have hae_star : ∀ᵐ ω ∂dwMeasure n hn,
      ∀ m : Fin n, Set.Infinite {k : ℕ |
        ∀ idx : Fin (n - 1), ω (k * K₃ + idx.1) = unorderedPair (starAgents m idx) m
          (hstar_ne m idx)} := by
    rw [ae_all_iff]
    intro m
    let A : Fin K₃ → Finset (AgentPair n) := fun j ↦
      if hj : j.1 < n - 1 then
        {unorderedPair (starAgents m ⟨j.1, hj⟩) m (hstar_ne m ⟨j.1, hj⟩)}
      else Finset.univ
    have hA : ∀ j : Fin K₃, (A j).Nonempty := by
      intro j
      dsimp only [A]
      split_ifs
      · exact Finset.singleton_nonempty _
      · exact Finset.univ_nonempty_iff.mpr (nonempty_agentPair hn)
    filter_upwards [ae_infinite_block_event hn hK₃_pos A hA] with ω hinf
    refine hinf.mono fun k hk idx ↦ ?_
    have hj : idx.1 < K₃ := by omega
    have hmem := hk ⟨idx.1, hj⟩
    simp only [A, idx.2, ↓reduceDIte, Finset.mem_singleton] at hmem
    exact hmem
  filter_upwards [hae_switch, hae_sym, hae_trans, hae_star] with ω hΩ1 hΩ2 hΩ3 hΩ4
  obtain ⟨τ, hstab⟩ := exists_stabilization_time hΩ1
  let E : Set (Fin n × Fin n) := commEdges r (dwTraj r μ X₀ ω τ)
  have hrefl : ∀ i : Fin n, (i, i) ∈ E := fun i ↦ by
    simp [E, mem_commEdges_iff, (hr i).le]
  have hsym : ∀ i j : Fin n, (i, j) ∈ E ↔ (j, i) ∈ E := by
    suffices hdir : ∀ i j : Fin n, (j, i) ∈ E → (i, j) ∈ E from
      fun i j ↦ ⟨fun h ↦ hdir j i h, fun h ↦ hdir i j h⟩
    intro i j hji
    by_cases hij : i = j
    · subst hij; exact hji
    · by_cases hij_r : r j < r i
      · set B := symBlockLen r μ i j
        have hB_pos : 0 < B := symBlockLen_pos r μ i j
        obtain ⟨k, hk_good, hk_gt⟩ :=
          (hΩ2 ⟨(i, j), hij⟩).exists_gt (τ + 1)
        have hs₀_ge : τ ≤ k * B := by
          calc τ ≤ k := by omega
            _ = k * 1 := (mul_one k).symm
            _ ≤ k * B := Nat.mul_le_mul_left k hB_pos
        exact eventual_sym_edge_of_block hr hμ (dwTraj_succ r μ X₀ ω) hs₀_ge hstab hij hji
          fun t ht ↦ by simpa [BlockGood] using hk_good ⟨t, ht⟩
      · push Not at hij_r
        have h1 : ‖dwTraj r μ X₀ ω τ j - dwTraj r μ X₀ ω τ i‖ ≤ r i :=
          (mem_commEdges_iff r _ j i).mp hji
        rw [mem_commEdges_iff, norm_sub_rev]
        exact h1.trans hij_r
  have htrans : ∀ a b c : Fin n, (a, b) ∈ E → (b, c) ∈ E → (a, c) ∈ E := by
    intro a b c hab hbc
    by_cases hac : a = c
    · subst hac; exact hrefl a
    · by_cases hab_eq : a = b
      · subst hab_eq; exact hbc
      · by_cases hbc_eq : b = c
        · subst hbc_eq; exact hab
        · set L := 3 * tripleCycles hr hμ a b c
          have hL_pos : 0 < L :=
            Nat.mul_pos (by omega) (tripleCycles_pos hr hμ a b c)
          obtain ⟨k, hk_good, hk_gt⟩ :=
            (hΩ3 ⟨(a, b, c), ⟨hab_eq, hbc_eq, hac⟩⟩).exists_gt (τ + 1)
          have hs₀_ge : τ ≤ k * L := by
            calc τ ≤ k := by omega
              _ = k * 1 := (mul_one k).symm
              _ ≤ k * L := Nat.mul_le_mul_left k hL_pos
          exact eventual_trans_edge_of_block hr hμ (dwTraj_succ r μ X₀ ω) hs₀_ge hstab hsym
            hab_eq hbc_eq hac hab hbc fun q hq ↦ by simpa [BlockGood] using hk_good ⟨q, hq⟩
  let C : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ (i, j) ∈ E
  have hi_mem_C : ∀ i : Fin n, i ∈ C i := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrefl i⟩
  have hC_comp : ∀ (i : Fin n) (s : ℕ), τ ≤ s →
      IsCompleteSubset r (dwTraj r μ X₀ ω s) (C i) := by
    intro i s hs
    refine ⟨⟨i, hi_mem_C i⟩, fun a ha b hb _ ↦ ?_⟩
    have hia : (i, a) ∈ E := (Finset.mem_filter.mp ha).2
    have hib : (i, b) ∈ E := (Finset.mem_filter.mp hb).2
    have hab : (a, b) ∈ E := htrans a i b ((hsym i a).mp hia) hib
    have hba : (b, a) ∈ E := (hsym a b).mp hab
    rw [hstab s hs]
    exact ⟨hab, hba⟩
  have hC_iso : ∀ (i : Fin n) (s : ℕ), τ ≤ s →
      ¬ HasEdgeBetween r (dwTraj r μ X₀ ω s) (C i) (Finset.univ \ C i) := by
    intro i s hs ⟨a, ha, b, hb, hedge⟩
    have hia : (i, a) ∈ E := (Finset.mem_filter.mp ha).2
    have hb_not : (i, b) ∉ E := fun h ↦ (Finset.mem_sdiff.mp hb).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    rw [hstab s hs] at hedge
    rcases hedge with hab | hba
    · exact hb_not (htrans i a b hia hab)
    · exact hb_not (htrans i a b hia ((hsym b a).mp hba))
  have hC_cons : ∀ i : Fin n,
      Tendsto (fun s ↦ clusterDiam (dwTraj r μ X₀ ω s) (C i)) atTop (𝓝 0) := by
    intro i
    rw [← asymptoticConsensus_iff, dwTraj_def]
    refine control_asymptotic_consensus hμ ω X₀ (Nat.le_max_left 1 (n - 1))
      (fun s hs ↦ by rw [← dwTraj_def]; exact hC_comp i s hs)
      (fun s hs ↦ by rw [← dwTraj_def]; exact hC_iso i s hs) fun K ↦ ?_
    obtain ⟨k, hk_mem, hk_gt⟩ := (hΩ4 i).exists_gt K
    refine ⟨k + 1, by omega, by omega, i, hi_mem_C i, fun l _ hli ↦ ?_⟩
    obtain ⟨idx, rfl⟩ := hstar_surj i l hli
    have hs_mem : k * K₃ + idx.1 ∈ Finset.Ico ((k + 1 - 1) * K₃) ((k + 1) * K₃) := by
      simp only [Nat.add_sub_cancel, Finset.mem_Ico]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      have hidx_lt : idx.1 < K₃ := by omega
      linarith
    exact ⟨k * K₃ + idx.1, hs_mem, hk_mem idx⟩
  have hcauchy : ∀ i : Fin n, CauchySeq (fun s ↦ dwTraj r μ X₀ ω s i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hC_cons i) ε hε
    refine ⟨max τ N₁, fun s hs t ht ↦ ?_⟩
    set m := min s t
    have hm_tau : τ ≤ m := le_trans (le_max_left τ N₁) (le_min hs ht)
    have hm_N₁ : N₁ ≤ m := le_trans (le_max_right τ N₁) (le_min hs ht)
    have hdiam_lt : clusterDiam (dwTraj r μ X₀ ω m) (C i) < ε := by
      have h := hN₁ m hm_N₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (clusterDiam_nonneg _ _)] at h
      exact h
    have hs_le : ‖dwTraj r μ X₀ ω s i - dwTraj r μ X₀ ω m i‖ ≤
        clusterDiam (dwTraj r μ X₀ ω m) (C i) :=
      dist_to_initial_le_clusterDiam_of_isolated hμ ω X₀ (min_le_left s t)
        (fun u hu _ ↦ hC_iso i u (hm_tau.trans hu)) (hi_mem_C i) (hi_mem_C i)
    have ht_le : ‖dwTraj r μ X₀ ω t i - dwTraj r μ X₀ ω m i‖ ≤
        clusterDiam (dwTraj r μ X₀ ω m) (C i) :=
      dist_to_initial_le_clusterDiam_of_isolated hμ ω X₀ (min_le_right s t)
        (fun u hu _ ↦ hC_iso i u (hm_tau.trans hu)) (hi_mem_C i) (hi_mem_C i)
    have hms_lt : dist (dwTraj r μ X₀ ω s i) (dwTraj r μ X₀ ω m i) < ε := by
      rw [dist_eq_norm]
      exact hs_le.trans_lt hdiam_lt
    have hmt_lt : dist (dwTraj r μ X₀ ω m i) (dwTraj r μ X₀ ω t i) < ε := by
      rw [dist_comm, dist_eq_norm]
      exact ht_le.trans_lt hdiam_lt
    rcases le_total s t with hst | hts
    · have hm_eq : m = s := min_eq_left hst
      rw [hm_eq] at hmt_lt
      exact hmt_lt
    · have hm_eq : m = t := min_eq_right hts
      rw [hm_eq] at hms_lt
      exact hms_lt
  have hlim_ex : ∀ i : Fin n, ∃ v : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 v) :=
    fun i ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  let xStar : OpinionState n d := fun i ↦ Classical.choose (hlim_ex i)
  have htend : ∀ i : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar i)) :=
    fun i ↦ Classical.choose_spec (hlim_ex i)
  refine ⟨xStar, htend, fun i j hij ↦ ?_⟩
  by_cases hij_E : (i, j) ∈ E
  · left
    have hj_mem : j ∈ C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij_E⟩
    have hnorm_tend : Tendsto (fun t ↦ ‖dwTraj r μ X₀ ω t i - dwTraj r μ X₀ ω t j‖)
        atTop (𝓝 ‖xStar i - xStar j‖) :=
      ((htend i).sub (htend j)).norm
    have hle_diam : ∀ t : ℕ, ‖dwTraj r μ X₀ ω t i - dwTraj r μ X₀ ω t j‖ ≤
        clusterDiam (dwTraj r μ X₀ ω t) (C i) :=
      fun t ↦ dist_le_clusterDiam _ (hi_mem_C i) hj_mem
    have hnorm_le_zero : ‖xStar i - xStar j‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_tend (hC_cons i) (Eventually.of_forall hle_diam)
    exact norm_sub_eq_zero_iff.mp (le_antisymm hnorm_le_zero (norm_nonneg _))
  · right
    have hji_E : (j, i) ∉ E := fun h ↦ hij_E ((hsym j i).mp h)
    have hnorm_tend : Tendsto (fun t ↦ ‖dwTraj r μ X₀ ω t i - dwTraj r μ X₀ ω t j‖)
        atTop (𝓝 ‖xStar i - xStar j‖) :=
      ((htend i).sub (htend j)).norm
    have hev : ∀ᶠ t : ℕ in atTop, max (r i) (r j) ≤
        ‖dwTraj r μ X₀ ω t i - dwTraj r μ X₀ ω t j‖ := by
      rw [eventually_atTop]
      refine ⟨τ, fun t ht ↦ ?_⟩
      have h1 : (i, j) ∉ commEdges r (dwTraj r μ X₀ ω t) := (hstab t ht).symm ▸ hij_E
      have h2 : (j, i) ∉ commEdges r (dwTraj r μ X₀ ω t) := (hstab t ht).symm ▸ hji_E
      rw [mem_commEdges_iff, not_le] at h1 h2
      rw [norm_sub_rev] at h2
      exact max_le h2.le h1.le
    exact ge_of_tendsto hnorm_tend hev

/-- **Theorem `result2`** (`\label{result2}`, Section II and Section III.C): under almost-sure
finite topology switching, if there exist three distinct agents $i, j, k$ with
$r_k \le r_i < r_j$ and $\mu_i + \mu_j < 1$ ($\mu_i, \mu_j \le 1/2$, at least one strict), then
almost surely for every $K \in \mathbb{N}$ there exists an initial state $X(0)$ whose
$(r_j / 2)$-convergence time is at least $K$. -/
theorem result2_of_ae_switchCount_lt_top {n d : ℕ} [NeZero d] (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    (hae_switch : ∀ X₀ : OpinionState n d,
      ∀ᵐ ω ∂dwMeasure n hn, switchCount r (dwTraj r μ X₀ ω) 0 < ⊤) :
    ∀ᵐ ω ∂dwMeasure n hn,
      ∀ K : ℕ, ∃ (X₀ xStar : OpinionState n d),
        (∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t l) atTop (𝓝 (xStar l))) ∧
        (K : ℕ∞) ≤ convTime (dwTraj r μ X₀ ω) xStar (r j / 2) :=
  slow_convergence_of_ae_tendsto hn hr hμ hij hik hjk hr_ord hμ_ord
    fun X₀ ↦ main_result_of_ae_switchCount_lt_top hn hr hμ X₀ (hae_switch X₀)

/-- Supremum formulation of **Theorem `result2`**: under the hypotheses of
`result2_of_ae_switchCount_lt_top`, almost surely
$\sup_{X(0) \in \mathbb{R}^{n \times d}} \tau_{X(0)}(r_j / 2) = \infty$. -/
theorem result2_iSup_of_ae_switchCount_lt_top {n d : ℕ} [NeZero d] (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2))
    (hae_switch : ∀ X₀ : OpinionState n d,
      ∀ᵐ ω ∂dwMeasure n hn, switchCount r (dwTraj r μ X₀ ω) 0 < ⊤) :
    ∀ᵐ ω ∂dwMeasure n hn,
      (⨆ p : { p : OpinionState n d × OpinionState n d //
          ∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ p.1 ω t l) atTop (𝓝 (p.2 l)) },
        convTime (dwTraj r μ p.1.1 ω) p.1.2 (r j / 2)) = ⊤ :=
  slow_convergence_iSup_of_ae_tendsto hn hr hμ hij hik hjk hr_ord hμ_ord
    fun X₀ ↦ main_result_of_ae_switchCount_lt_top hn hr hμ X₀ (hae_switch X₀)

/-- Measurability of the time-`t` state `ω ↦ dwTraj r μ X₀ ω t` on `SampleSpace n`, proved by
factoring through the finite-prefix projection `Fin t → AgentPair n`. -/
private lemma measurable_dwTraj {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d)
    (t : ℕ) : Measurable (fun ω : SampleSpace n ↦ dwTraj r μ X₀ ω t) := by
  have hex : ∃ f : (Fin t → AgentPair n) → OpinionState n d,
      ∀ ω : SampleSpace n, dwTraj r μ X₀ ω t = f (fun i : Fin t ↦ ω i.1) := by
    induction t with
    | zero =>
      exact ⟨fun _ ↦ X₀, fun _ ↦ rfl⟩
    | succ t ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨fun u ↦ dwStep r μ (u ⟨t, Nat.lt_succ_self t⟩)
        (f (fun i : Fin t ↦ u i.castSucc)), fun ω ↦ ?_⟩
      rw [dwTraj_succ, hf ω]
      rfl
  obtain ⟨f, hf⟩ := hex
  have hfun : (fun ω : SampleSpace n ↦ dwTraj r μ X₀ ω t) =
      f ∘ (fun (ω : SampleSpace n) (i : Fin t) ↦ ω i.1) := funext hf
  rw [hfun]
  exact (measurable_of_finite f).comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)

/-- Almost-sure trajectorywise formulation of **Theorem `Main_result`**:
for every initial state $X(0) \in \mathbb{R}^{n \times d}$, almost surely every agent's opinion
converges to a separated limit vector. -/
theorem main_result_ae {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    (X₀ : OpinionState n d) :
    ∀ᵐ ω ∂dwMeasure n hn,
      ∃ xStar : OpinionState n d,
        (∀ i : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar i))) ∧
        (∀ i j : Fin n, i ≠ j → xStar i = xStar j ∨ max (r i) (r j) ≤ ‖xStar i - xStar j‖) :=
  main_result_of_ae_switchCount_lt_top hn hr hμ X₀ (robust2 hn hr hμ X₀)

/-- **Theorem `Main_result`** (`\label{Main_result}`, Section II): for any initial state
$X(0) \in \mathbb{R}^{n \times d}$, there exist measurable limit random vectors
$\mathbf{x}_i^* : \Omega \to \mathbb{R}^d$ ($i \in \mathrm{Fin}\,n$) such that
$\mathbb{P}(\lim_{t \to \infty} \mathbf{x}_i(t) = \mathbf{x}_i^*) = 1$ for every $i$, and for all
$i \neq j$, either $\mathbf{x}_i^* = \mathbf{x}_j^*$ or
$\|\mathbf{x}_i^* - \mathbf{x}_j^*\| \ge \max\{r_i, r_j\}$. -/
theorem main_result {n d : ℕ} (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    (X₀ : OpinionState n d) :
    ∃ xStar : SampleSpace n → OpinionState n d,
      Measurable xStar ∧
      (∀ i : Fin n,
        dwMeasure n hn
          {ω : SampleSpace n |
            Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar ω i))} = 1) ∧
      (∀ ω : SampleSpace n, ∀ i j : Fin n, i ≠ j →
        xStar ω i = xStar ω j ∨ max (r i) (r j) ≤ ‖xStar ω i - xStar ω j‖) := by
  classical
  have htraj_meas : ∀ t : ℕ, ∀ i : Fin n,
      Measurable (fun ω : SampleSpace n ↦ dwTraj r μ X₀ ω t i) := fun t i ↦
    (measurable_pi_apply i).comp (measurable_dwTraj r μ X₀ t)
  let Conv : Set (SampleSpace n) :=
    {ω : SampleSpace n | ∀ i : Fin n, CauchySeq (fun t ↦ dwTraj r μ X₀ ω t i)}
  have hConv_eq : Conv =
      ⋂ i : Fin n, ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ l ≥ N,
        {ω : SampleSpace n |
          ‖dwTraj r μ X₀ ω m i - dwTraj r μ X₀ ω l i‖ ≤ (1 : ℝ) / ((k : ℝ) + 1)} := by
    ext ω
    simp only [Conv, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff]
    refine forall_congr' fun i ↦ ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm l hl ↦ (dist_eq_norm _ _).symm.le.trans (hN m hm l hl).le⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm l hl ↦ (dist_eq_norm _ _).trans_lt ((hN m hm l hl).trans_lt hk)⟩
  have hConv_meas : MeasurableSet Conv := by
    rw [hConv_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (((htraj_meas m i).sub (htraj_meas l i)).norm) measurableSet_Iic
  let limApprox : ℕ → SampleSpace n → OpinionState n d := fun t ω i ↦
    if ω ∈ Conv then dwTraj r μ X₀ ω t i else 0
  have hlimApprox_meas : ∀ t : ℕ, ∀ i : Fin n,
      Measurable (fun ω : SampleSpace n ↦ limApprox t ω i) := fun t i ↦
    Measurable.ite hConv_meas (htraj_meas t i) measurable_const
  let trajLim : SampleSpace n → OpinionState n d := fun ω i ↦
    if h : ω ∈ Conv then Classical.choose (cauchySeq_tendsto_of_complete (h i)) else 0
  have htrajLim_tend : ∀ (ω : SampleSpace n) (i : Fin n),
      Tendsto (fun t ↦ limApprox t ω i) atTop (𝓝 (trajLim ω i)) := by
    intro ω i
    by_cases hω : ω ∈ Conv
    · simp only [limApprox, trajLim, hω, ↓reduceIte, ↓reduceDIte]
      exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hω i))
    · simp only [limApprox, trajLim, hω, ↓reduceIte, ↓reduceDIte]
      exact tendsto_const_nhds
  have htrajLim_meas : Measurable trajLim := by
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_of_tendsto_metrizable (fun t ↦ hlimApprox_meas t i)
      (tendsto_pi_nhds.mpr fun ω ↦ htrajLim_tend ω i)
  let Sep : Set (SampleSpace n) :=
    {ω : SampleSpace n | ∀ i j : Fin n, i ≠ j →
      trajLim ω i = trajLim ω j ∨ max (r i) (r j) ≤ ‖trajLim ω i - trajLim ω j‖}
  have hSep_eq : Sep =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _hij : i ≠ j,
        {ω : SampleSpace n | ‖trajLim ω i - trajLim ω j‖ = 0} ∪
          {ω : SampleSpace n | max (r i) (r j) ≤ ‖trajLim ω i - trajLim ω j‖} := by
    ext ω
    simp only [Sep, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, norm_sub_eq_zero_iff]
  have hSep_meas : MeasurableSet Sep := by
    rw [hSep_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_
    have hnorm : Measurable (fun ω : SampleSpace n ↦ ‖trajLim ω i - trajLim ω j‖) :=
      (((measurable_pi_apply i).comp htrajLim_meas).sub
        ((measurable_pi_apply j).comp htrajLim_meas)).norm
    exact (hnorm (measurableSet_singleton 0)).union (hnorm measurableSet_Ici)
  let xStar : SampleSpace n → OpinionState n d := fun ω ↦
    if ω ∈ Conv ∩ Sep then trajLim ω else 0
  have hxStar_meas : Measurable xStar :=
    Measurable.ite (hConv_meas.inter hSep_meas) htrajLim_meas measurable_const
  have hae_good : ∀ᵐ ω ∂dwMeasure n hn, ω ∈ Conv ∩ Sep := by
    filter_upwards [main_result_ae hn hr hμ X₀] with ω ⟨y, hy_tend, hy_sep⟩
    have hConv_mem : ω ∈ Conv := fun i ↦ (hy_tend i).cauchySeq
    have hlim_eq : ∀ i : Fin n, trajLim ω i = y i := fun i ↦ by
      have h1 : Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (trajLim ω i)) := by
        simpa [limApprox, hConv_mem] using htrajLim_tend ω i
      exact tendsto_nhds_unique h1 (hy_tend i)
    refine ⟨hConv_mem, fun i j hij ↦ ?_⟩
    simpa [hlim_eq i, hlim_eq j] using hy_sep i j hij
  refine ⟨xStar, hxStar_meas, fun i ↦ ?_, fun ω i j hij ↦ ?_⟩
  · have hae_i : ∀ᵐ ω ∂dwMeasure n hn,
        Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar ω i)) := by
      filter_upwards [hae_good] with ω hω
      have hx : xStar ω i = trajLim ω i := by simp only [xStar, hω, ↓reduceIte]
      simpa [hx, limApprox, hω.1] using htrajLim_tend ω i
    let S : Set (SampleSpace n) :=
      {ω : SampleSpace n | Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar ω i))}
    have hS_meas : MeasurableSet S := by
      have hdist_tend : ∀ ω : SampleSpace n,
          Tendsto (fun t ↦ dwTraj r μ X₀ ω t i) atTop (𝓝 (xStar ω i)) ↔
            Tendsto (fun t ↦ ‖dwTraj r μ X₀ ω t i - xStar ω i‖) atTop (𝓝 0) :=
        fun ω ↦ tendsto_iff_norm_sub_tendsto_zero
      have hS_eq : S = {ω : SampleSpace n |
          Tendsto (fun t ↦ ‖dwTraj r μ X₀ ω t i - xStar ω i‖) atTop (𝓝 0)} := by
        ext ω
        exact hdist_tend ω
      rw [hS_eq]
      exact measurableSet_tendsto (𝓝 (0 : ℝ)) fun t ↦
        ((htraj_meas t i).sub ((measurable_pi_apply i).comp hxStar_meas)).norm
    have hcompl_zero : dwMeasure n hn Sᶜ = 0 := ae_iff.mp hae_i
    have h1 : (1 : ℝ≥0∞) = dwMeasure n hn S + dwMeasure n hn Sᶜ := by
      rw [← measure_union disjoint_compl_right hS_meas.compl, Set.union_compl_self, measure_univ]
    rw [hcompl_zero, add_zero] at h1
    exact h1.symm
  · by_cases hω : ω ∈ Conv ∩ Sep
    · simp only [xStar, hω, ↓reduceIte]
      exact hω.2 i j hij
    · simp only [xStar, hω, ↓reduceIte]
      exact Or.inl rfl

/-- **Theorem `result2`** (`\label{result2}`, Section II and Section III.C): if there exist three
distinct agents $i, j, k$ with $r_k \le r_i < r_j$ and $\mu_i + \mu_j < 1$ ($\mu_i, \mu_j \le 1/2$,
at least one strict), then almost surely for every $K \in \mathbb{N}$ there exists an initial state
$X(0)$ whose trajectory converges to a limit `xStar` with $(r_j / 2)$-convergence time at least
$K$. -/
theorem result2 {n d : ℕ} [NeZero d] (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) :
    ∀ᵐ ω ∂dwMeasure n hn,
      ∀ K : ℕ, ∃ (X₀ xStar : OpinionState n d),
        (∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ X₀ ω t l) atTop (𝓝 (xStar l))) ∧
        (K : ℕ∞) ≤ convTime (dwTraj r μ X₀ ω) xStar (r j / 2) :=
  result2_of_ae_switchCount_lt_top hn hr hμ hij hik hjk hr_ord hμ_ord
    (fun X₀ ↦ robust2 hn hr hμ X₀)

/-- Supremum formulation of **Theorem `result2`**: under the hypotheses of
`result2`, almost surely
$\sup_{X(0) \in \mathbb{R}^{n \times d}} \tau_{X(0)}(r_j / 2) = \infty$. -/
theorem result2_iSup {n d : ℕ} [NeZero d] (hn : 2 ≤ n)
    {r μ : Fin n → ℝ} (hr : ValidConfidence r) (hμ : ValidWeights μ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr_ord : r k ≤ r i ∧ r i < r j)
    (hμ_ord : (μ i < 1 / 2 ∧ μ j ≤ 1 / 2) ∨ (μ i ≤ 1 / 2 ∧ μ j < 1 / 2)) :
    ∀ᵐ ω ∂dwMeasure n hn,
      (⨆ p : { p : OpinionState n d × OpinionState n d //
          ∀ l : Fin n, Tendsto (fun t ↦ dwTraj r μ p.1 ω t l) atTop (𝓝 (p.2 l)) },
        convTime (dwTraj r μ p.1.1 ω) p.1.2 (r j / 2)) = ⊤ :=
  result2_iSup_of_ae_switchCount_lt_top hn hr hμ hij hik hjk hr_ord hμ_ord
    (fun X₀ ↦ robust2 hn hr hμ X₀)

end Papers.arxiv_2409_01593

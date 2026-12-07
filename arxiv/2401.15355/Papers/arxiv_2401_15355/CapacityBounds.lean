module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mudit Aggarwal, Manuj Mukherjee, "Improved
   bounds on the interactive capacity via error pattern analysis", arXiv:2401.15355 (v2),
   https://arxiv.org/abs/2401.15355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15355.ErrorPatternAnalysis
public import Papers.arxiv_2401_15355.RepetitionReduction

/-!
# Interactive Capacity Lower Bounds for the Binary Erasure Channel (arXiv:2401.15355)

Formalization of the worst-case failure probability limit for Algorithm 1
(`Theorem \ref{th:choice}`), the strong interactive capacity lower bound
$$C_{\mathrm{int}}(\varepsilon) \ge \frac{(1 - \varepsilon)^2}{2(2 - (1 - \varepsilon)^2)}$$
(`Theorem \ref{th:strong}`), and the main interactive capacity lower bound
$$C_{\mathrm{int}}(\varepsilon) \ge 0.104\, C_{\mathrm{Sh}}(\varepsilon) = 0.104(1 - \varepsilon)$$
(`Theorem \ref{th:main}`) from Mudit Aggarwal and Manuj Mukherjee (`arXiv:2401.15355v2`,
Sections 1, 2, 4.2, and 5).

## Main declarations

- `Papers.«arxiv-2401.15355».simFailureProb_algSimSimulationOfRounds_eq`: exact identity linking
  `simFailureProb` of `algSimSimulationOfRounds` to round-level Algorithm 1 estimates.
- `Papers.«arxiv-2401.15355».tendsto_simFailureProb_algSimSimulation_zero`: worst-case failure
  probability limit $P_e(\tilde{\pi}_{n_0}) \to 0$ for integer
  $k > \frac{2}{(1 - \varepsilon)^2} - 1$ (`Theorem \ref{th:choice}`).
- `Papers.«arxiv-2401.15355».tendsto_simFailureProb_algSimSimulationOfRounds_ceil_zero`:
  real-parameter ceiling version of `Theorem \ref{th:choice}`.
- `Papers.«arxiv-2401.15355».interactiveCapacity_gt_of_achievable_repeat_of_nonneg`:
  `Lemma \ref{lem:repeat}` for every monotone-achievable rate $r \ge 0$ (including $r = 0$).
- `Papers.«arxiv-2401.15355».interactiveCapacity_ge_inv_two_mul`: integer-$k$ capacity lower
  bound $C_{\mathrm{int}}(\varepsilon) \ge 1 / (2k)$.
- `Papers.«arxiv-2401.15355».interactiveCapacity_ge_strong`: strong interactive capacity lower
  bound (`Theorem \ref{th:strong}`).
- `Papers.«arxiv-2401.15355».interactiveCapacity_ge_main`: main interactive capacity lower
  bound $C_{\mathrm{int}}(\varepsilon) \ge 0.104\, C_{\mathrm{Sh}}(\varepsilon)$
  (`Theorem \ref{th:main}`).
- `Papers.«arxiv-2401.15355».strong_bound_half`,
  `Papers.«arxiv-2401.15355».main_bound_eight_tenths`: concrete non-vacuity evaluations at
  $\varepsilon = 1/2$ and $\varepsilon = 8/10$.

## Source correspondence

Corresponds to Sections `\label{sec:intro}`, `\label{sec:results}`, `\label{sec:prelim}`,
`\label{sec:errorpattern}`, and `\label{sec:repeat}` of Mudit Aggarwal and Manuj Mukherjee,
*Improved bounds on the interactive capacity via error pattern analysis* (`arXiv:2401.15355v2`):

- Sections `\label{sec:intro}` and `\label{sec:results}`: `interactiveCapacity_ge_main`
  (`Theorem \ref{th:main}`), `interactiveCapacity_ge_strong` (`Theorem \ref{th:strong}`).
- Section `\label{sec:errorpattern}`: `tendsto_simFailureProb_algSimSimulation_zero`
  (`Theorem \ref{th:choice}`).
- Section `\label{sec:repeat}`: `interactiveCapacity_gt_of_achievable_repeat_of_nonneg`
  (`Lemma \ref{lem:repeat}` for all $r \ge 0$).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_15355

section MainCapacityTheorems

variable {X_A X_B : Type*} {n₀ m : ℕ}

/-- Exact identity expressing the worst-case failure probability `simFailureProb` of
`algSimSimulationOfRounds π N` in terms of the round-level simulation estimates
`simEstimateA` and `simEstimateB`. -/
theorem simFailureProb_algSimSimulationOfRounds_eq (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (N : ℕ) :
    simFailureProb ε hε0 hε1 π (algSimSimulationOfRounds π N) =
      sSup (Set.range fun q : X_A × X_B ↦
        (becNoisePMF (2 * N) ε hε0 hε1).toMeasure.real
          {u : Fin (2 * N) → Bool |
            simEstimateA n₀
              (roundState π q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1)) ≠ π.transcript q.1 q.2 ∨
            simEstimateB n₀
              (roundState π q.1 q.2 (extendRoundMask N (roundErased N u))
                (N + 1)) ≠ π.transcript q.1 q.2}) := by
  rw [simFailureProb_def]
  congr 1; ext y; simp only [Set.mem_range]
  have hset : ∀ q : X_A × X_B,
      {u : Fin (2 * N) → Bool |
        (algSimSimulationOfRounds π N).outputA q.1 q.2 u ≠ π.transcript q.1 q.2 ∨
        (algSimSimulationOfRounds π N).outputB q.1 q.2 u ≠ π.transcript q.1 q.2} =
      {u : Fin (2 * N) → Bool |
        simEstimateA n₀
          (roundState π q.1 q.2 (extendRoundMask N (roundErased N u))
            (N + 1)) ≠ π.transcript q.1 q.2 ∨
        simEstimateB n₀
          (roundState π q.1 q.2 (extendRoundMask N (roundErased N u))
            (N + 1)) ≠ π.transcript q.1 q.2} := by
    intro q
    ext u
    obtain ⟨hA, hB⟩ := algSimSimulationOfRounds_output_eq π N q.1 q.2 u
    simp only [Set.mem_ofPred_eq, hA, hB, extendRoundMask_roundErased_eq]
  simp_rw [hset]

/-- **Choice of $k$**: for every erasure probability $\varepsilon \in (0, 1)$, every integer
$k > \frac{2}{(1 - \varepsilon)^2} - 1$, and every sequence of $n_0$-round alternating protocols
$\pi_{n_0}$, the worst-case failure probability of the $(2 k n_0)$-use non-adaptive simulation
`algSimSimulation (π n₀) k` tends to $0$ as $n_0 \to \infty$. -/
theorem tendsto_simFailureProb_algSimSimulation_zero
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k)
    {X_A X_B : ℕ → Type*}
    (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀) :
    Tendsto (fun n₀ : ℕ ↦
      simFailureProb ε hε0.le hε1.le (π n₀) (algSimSimulation (π n₀) k)) atTop (nhds 0) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε_pos
  have hsq_le1 : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε_pos.le (by linarith)
  have h2div : 2 ≤ 2 / (1 - ε) ^ 2 := (le_div_iff₀ hsq_pos).mpr (by linarith)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  have hlim := tendsto_sSup_becNoisePMF_real_error_zero hε0 hε1 hk1 hk π
  have heq : (fun n₀ : ℕ ↦
      simFailureProb ε hε0.le hε1.le (π n₀) (algSimSimulation (π n₀) k)) =
      (fun n₀ : ℕ ↦
        sSup (Set.range fun q : X_A n₀ × X_B n₀ ↦
          (becNoisePMF (2 * (k * n₀)) ε hε0.le hε1.le).toMeasure.real
            {u : Fin (2 * (k * n₀)) → Bool |
              simEstimateA n₀
                (roundState (π n₀) q.1 q.2 (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
                  (k * n₀ + 1)) ≠ (π n₀).transcript q.1 q.2 ∨
              simEstimateB n₀
                (roundState (π n₀) q.1 q.2 (extendRoundMask (k * n₀) (roundErased (k * n₀) u))
                  (k * n₀ + 1)) ≠ (π n₀).transcript q.1 q.2})) := by
    funext n₀
    rw [algSimSimulation_def]
    exact simFailureProb_algSimSimulationOfRounds_eq ε hε0.le hε1.le (π n₀) (k * n₀)
  rwa [heq]

/-- Real-parameter ceiling simulation error limit: for $\varepsilon \in (0, 1)$ and
$\kappa > \frac{2}{(1 - \varepsilon)^2} - 1$, `algSimSimulationOfRounds (π n₀) ⌈κ n₀⌉` has
worst-case failure probability tending to $0$ as $n_0 \to \infty$. -/
theorem tendsto_simFailureProb_algSimSimulationOfRounds_ceil_zero
    {ε κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ : (2 / (1 - ε) ^ 2 - 1 : ℝ) < κ)
    {X_A X_B : ℕ → Type*}
    (π : ∀ n₀ : ℕ, AlternatingProtocol (X_A n₀) (X_B n₀) n₀) :
    Tendsto (fun n₀ : ℕ ↦
      simFailureProb ε hε0.le hε1.le (π n₀)
        (algSimSimulationOfRounds (π n₀) (Nat.ceil (κ * (n₀ : ℝ))))) atTop (nhds 0) := by
  have hlim := tendsto_sSup_becNoisePMF_real_error_ceil_zero hε0 hε1 hκ π
  have heq : (fun n₀ : ℕ ↦
      simFailureProb ε hε0.le hε1.le (π n₀)
        (algSimSimulationOfRounds (π n₀) (Nat.ceil (κ * (n₀ : ℝ))))) =
      (fun n₀ : ℕ ↦
        let N := Nat.ceil (κ * (n₀ : ℝ))
        sSup (Set.range fun q : X_A n₀ × X_B n₀ ↦
          (becNoisePMF (2 * N) ε hε0.le hε1.le).toMeasure.real
            {u : Fin (2 * N) → Bool |
              simEstimateA n₀
                (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                  (N + 1)) ≠ (π n₀).transcript q.1 q.2 ∨
              simEstimateB n₀
                (roundState (π n₀) q.1 q.2 (extendRoundMask N (roundErased N u))
                  (N + 1)) ≠ (π n₀).transcript q.1 q.2})) := by
    funext n₀
    exact simFailureProb_algSimSimulationOfRounds_eq ε hε0.le hε1.le (π n₀)
      (Nat.ceil (κ * (n₀ : ℝ)))
  rwa [heq]

private def padOneSim (sim : NonAdaptiveSimulation X_A X_B n₀ m) :
    NonAdaptiveSimulation X_A X_B n₀ (m + 1) where
  aliceSpeaks idx := if h : idx.1 < m then sim.aliceSpeaks ⟨idx.1, h⟩ else true
  aliceSend idx xA obsA :=
    if h : idx.1 < m then sim.aliceSend ⟨idx.1, h⟩ xA (fun j ↦ obsA j) else false
  bobSend idx xB obsB :=
    if h : idx.1 < m then sim.bobSend ⟨idx.1, h⟩ xB (fun j ↦ obsB j) else false
  estA xA obsA := sim.estA xA (fun j ↦ obsA ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
  estB xB obsB := sim.estB xB (fun j ↦ obsB ⟨j.1, Nat.lt_succ_of_lt j.2⟩)

private lemma padOneSim_prefix_obs (sim : NonAdaptiveSimulation X_A X_B n₀ m)
    (xA : X_A) (xB : X_B) (u : Fin (m + 1) → Bool) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : Fin k),
      (padOneSim sim).aliceObs xA xB u ⟨j.1, by omega⟩ =
        sim.aliceObs xA xB (fun i ↦ u ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, by omega⟩ ∧
      (padOneSim sim).bobObs xA xB u ⟨j.1, by omega⟩ =
        sim.bobObs xA xB (fun i ↦ u ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, by omega⟩
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    by_cases hjk : j.1 < k
    · exact padOneSim_prefix_obs sim xA xB u k (by omega) ⟨j.1, hjk⟩
    · have heq : j.1 = k := by omega
      have hlt : k < m := by omega
      have hhistA : (fun r : Fin k ↦ (padOneSim sim).aliceObs xA xB u ⟨r.1, by omega⟩) =
          (fun r : Fin k ↦ sim.aliceObs xA xB (fun i ↦ u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            ⟨r.1, by omega⟩) :=
        funext fun r ↦ (padOneSim_prefix_obs sim xA xB u k (by omega) r).1
      have hhistB : (fun r : Fin k ↦ (padOneSim sim).bobObs xA xB u ⟨r.1, by omega⟩) =
          (fun r : Fin k ↦ sim.bobObs xA xB (fun i ↦ u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            ⟨r.1, by omega⟩) :=
        funext fun r ↦ (padOneSim_prefix_obs sim xA xB u k (by omega) r).2
      have hfin1 : (⟨j.1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := by ext; exact heq
      have hfin2 : (⟨j.1, by omega⟩ : Fin m) = ⟨k, hlt⟩ := by ext; exact heq
      rw [hfin1, hfin2, (padOneSim sim).aliceObs_apply, sim.aliceObs_apply,
        (padOneSim sim).bobObs_apply, sim.bobObs_apply, hhistA, hhistB]
      simp only [padOneSim, hlt, ↓reduceDIte]
      exact ⟨trivial, trivial⟩

private lemma padOneSim_output_eq (sim : NonAdaptiveSimulation X_A X_B n₀ m)
    (xA : X_A) (xB : X_B) (u : Fin (m + 1) → Bool) :
    (padOneSim sim).outputA xA xB u =
      sim.outputA xA xB (fun j ↦ u ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ∧
    (padOneSim sim).outputB xA xB u =
      sim.outputB xA xB (fun j ↦ u ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
  refine ⟨?_, ?_⟩
  · rw [NonAdaptiveSimulation.outputA_def, NonAdaptiveSimulation.outputA_def]
    change sim.estA xA
      (fun j ↦ (padOneSim sim).aliceObs xA xB u ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = _
    congr 1; funext j; exact (padOneSim_prefix_obs sim xA xB u m le_rfl j).1
  · rw [NonAdaptiveSimulation.outputB_def, NonAdaptiveSimulation.outputB_def]
    change sim.estB xB
      (fun j ↦ (padOneSim sim).bobObs xA xB u ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = _
    congr 1; funext j; exact (padOneSim_prefix_obs sim xA xB u m le_rfl j).2

private lemma simFailureProb_padOneSim (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : AlternatingProtocol X_A X_B n₀) (sim : NonAdaptiveSimulation X_A X_B n₀ m) :
    simFailureProb ε hε0 hε1 π (padOneSim sim) = simFailureProb ε hε0 hε1 π sim := by
  let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) :=
    fun u j ↦ u ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  have hmap : (becNoisePMF (m + 1) ε hε0 hε1).map proj = becNoisePMF m ε hε0 hε1 := by
    ext e
    rw [PMF.map_apply, tsum_fintype, becNoisePMF_apply]
    let eqv : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun bw ↦ Fin.snoc (α := fun _ ↦ Bool) bw.2 bw.1
        invFun := fun u ↦ (u (Fin.last m), proj u)
        left_inv := fun ⟨b, w⟩ ↦ by
          refine Prod.ext ?_ ?_
          · exact Fin.snoc_last (α := fun _ ↦ Bool) b w
          · funext j; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b w j
        right_inv := fun u ↦ by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · exact Fin.snoc_last (α := fun _ ↦ Bool) _ _
          · exact Fin.snoc_castSucc (α := fun _ ↦ Bool) _ _ j }
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ b : Bool,
        (∑ w : Fin m → Bool,
          if e = proj (eqv (b, w)) then
            ∏ i : Fin (m + 1), ENNReal.ofReal (if eqv (b, w) i then ε else 1 - ε)
          else 0) =
        ENNReal.ofReal (if b then ε else 1 - ε) *
          ∏ j : Fin m, ENNReal.ofReal (if e j then ε else 1 - ε) := fun b ↦ by
      have hproj_eq : ∀ w : Fin m → Bool, proj (eqv (b, w)) = w := fun w ↦ by
        funext j; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b w j
      simp_rw [hproj_eq]
      rw [Finset.sum_eq_single e]
      · simp only [↓reduceIte, Fin.prod_univ_castSucc]
        have hlast : eqv (b, e) (Fin.last m) = b :=
          Fin.snoc_last (α := fun _ ↦ Bool) b e
        have hcast : ∀ j : Fin m, eqv (b, e) j.castSucc = e j :=
          fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) b e j
        rw [hlast, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by rw [hcast j]
      · intro w _ hw; exact ite_eq_right (Ne.symm hw)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [becNoisePMF_apply]
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
    rw [← Finset.sum_mul, Fintype.sum_bool]
    have hsum1 : ENNReal.ofReal (if true then ε else 1 - ε) +
        ENNReal.ofReal (if false then ε else 1 - ε) = 1 := by
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1), add_sub_cancel, ENNReal.ofReal_one]
    rw [hsum1, one_mul]
  simp only [simFailureProb_def]
  congr 1; ext y; simp only [Set.mem_range]
  have hpoint : ∀ p : X_A × X_B,
      (becNoisePMF (m + 1) ε hε0 hε1).toMeasure.real
        {u | (padOneSim sim).outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
          (padOneSim sim).outputB p.1 p.2 u ≠ π.transcript p.1 p.2} =
      (becNoisePMF m ε hε0 hε1).toMeasure.real
        {e | sim.outputA p.1 p.2 e ≠ π.transcript p.1 p.2 ∨
          sim.outputB p.1 p.2 e ≠ π.transcript p.1 p.2} := fun p ↦ by
    let E : Set (Fin m → Bool) :=
      {e | sim.outputA p.1 p.2 e ≠ π.transcript p.1 p.2 ∨
        sim.outputB p.1 p.2 e ≠ π.transcript p.1 p.2}
    have hpre :
        {u | (padOneSim sim).outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
          (padOneSim sim).outputB p.1 p.2 u ≠ π.transcript p.1 p.2} =
        proj ⁻¹' E := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E,
        (padOneSim_output_eq sim p.1 p.2 u).1, (padOneSim_output_eq sim p.1 p.2 u).2, proj]
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply (measurable_of_countable _) (Set.to_countable E).measurableSet,
      PMF.toMeasure_map proj (becNoisePMF (m + 1) ε hε0 hε1)
        (measurable_of_countable _), hmap]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [← hpoint p, hp]⟩, fun ⟨p, hp⟩ ↦ ⟨p, by rw [hpoint p, hp]⟩⟩

/-- Integer-parameter capacity bound: for $\varepsilon \in (0, 1)$ and integer
$k > \frac{2}{(1 - \varepsilon)^2} - 1$, $1 / (2k)$ is an achievable interactive coding rate
and $C_{\mathrm{int}}(\varepsilon) \ge 1 / (2k)$. -/
theorem interactiveCapacity_ge_inv_two_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : (2 / (1 - ε) ^ 2 - 1 : ℝ) < k) :
    (1 / (2 * (k : ℝ))) ≤ interactiveCapacity ε hε0.le hε1.le := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε_pos
  have hsq_le1 : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε_pos.le (by linarith)
  have h2div : 2 ≤ 2 / (1 - ε) ^ 2 := (le_div_iff₀ hsq_pos).mpr (by linarith)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by linarith
  have hach : IsAchievableInteractiveRate ε hε0.le hε1.le (1 / (2 * (k : ℝ))) := by
    rw [isAchievableInteractiveRate_iff]
    refine ⟨by positivity, fun X_A X_B _ _ π ↦ ?_⟩
    refine ⟨fun n₀ ↦ 2 * (k * n₀) + 1,
      fun n₀ ↦ padOneSim (algSimSimulation (π n₀) k), fun _ ↦ Nat.le_add_left 1 _, ?_, ?_⟩
    · have hinv : Tendsto (fun n₀ : ℕ ↦
          ((2 * (k * n₀) + 1 : ℕ) : ℝ) / (n₀ : ℝ)) atTop (nhds (2 * (k : ℝ))) := by
        have h1 : Tendsto (fun n₀ : ℕ ↦ (2 * (k : ℝ) + (n₀ : ℝ)⁻¹)) atTop
            (nhds (2 * (k : ℝ) + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1
        refine (tendsto_congr' ?_).mpr h1
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n₀ hn₀
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
        push_cast
        field_simp [hn₀_pos.ne']
      simpa [one_div] using hinv.inv₀ (by positivity)
    · simp_rw [simFailureProb_padOneSim]
      exact tendsto_simFailureProb_algSimSimulation_zero hε0 hε1 hk π
  exact le_interactiveCapacity hε0.le hε1.le hach

/-- **Strong interactive capacity lower bound**: for every erasure probability
$\varepsilon \in (0, 1)$, the interactive capacity of $\mathrm{BEC}(\varepsilon)$ satisfies
$$C_{\mathrm{int}}(\varepsilon) \ge \frac{(1 - \varepsilon)^2}{2(2 - (1 - \varepsilon)^2)}.$$ -/
theorem interactiveCapacity_ge_strong {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) ^ 2 / (2 * (2 - (1 - ε) ^ 2)) ≤ interactiveCapacity ε hε0.le hε1.le := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε_pos
  have hsq_lt1 : (1 - ε) ^ 2 < 1 := pow_lt_one₀ h1ε_pos.le (by linarith) (by decide)
  have hden_pos : 0 < 2 * (2 - (1 - ε) ^ 2) := by linarith
  let B : ℝ := (1 - ε) ^ 2 / (2 * (2 - (1 - ε) ^ 2))
  have hB_pos : 0 < B := div_pos hsq_pos hden_pos
  refine le_of_forall_lt fun R hR ↦ ?_
  let R' : ℝ := (max R 0 + B) / 2
  have hR'_pos : 0 < R' := by have := le_max_right R 0; dsimp [R']; linarith
  have hR'_lt : R' < B := by have := max_lt hR hB_pos; dsimp [R']; linarith
  have hR_lt_R' : R < R' := by have := le_max_left R 0; dsimp [R']; linarith
  let κ : ℝ := 1 / (2 * R')
  have hκ_gt : (2 / (1 - ε) ^ 2 - 1 : ℝ) < κ := by
    have hB_inv : 1 / (2 * B) = 2 / (1 - ε) ^ 2 - 1 := by
      dsimp [B]; field_simp [hsq_pos.ne', hden_pos.ne']
    rw [← hB_inv]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hκ_pos : 0 < κ := by positivity
  have hR'_eq : R' = 1 / (2 * κ) := by dsimp [κ]; field_simp [hR'_pos.ne']
  have hach : IsAchievableInteractiveRate ε hε0.le hε1.le (1 / (2 * κ)) := by
    rw [isAchievableInteractiveRate_iff]
    refine ⟨by positivity, fun X_A X_B _ _ π ↦ ?_⟩
    refine ⟨fun n₀ ↦ 2 * Nat.ceil (κ * (n₀ : ℝ)) + 1,
      fun n₀ ↦ padOneSim (algSimSimulationOfRounds (π n₀) (Nat.ceil (κ * (n₀ : ℝ)))),
      fun _ ↦ Nat.le_add_left 1 _, ?_, ?_⟩
    · have hlim_ceil : Tendsto (fun n₀ : ℕ ↦ (Nat.ceil (κ * (n₀ : ℝ)) : ℝ) / (n₀ : ℝ))
          atTop (nhds κ) := by
        have hhi : Tendsto (fun n₀ : ℕ ↦ κ + (n₀ : ℝ)⁻¹) atTop (nhds κ) := by
          simpa using (tendsto_const_nhds (x := κ)).add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n₀ hn₀
          have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
          rw [le_div_iff₀ hn₀_pos]
          exact Nat.le_ceil _
        · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n₀ hn₀
          have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
          rw [div_le_iff₀ hn₀_pos, add_mul, inv_mul_cancel₀ hn₀_pos.ne']
          exact (Nat.ceil_lt_add_one (mul_nonneg hκ_pos.le hn₀_pos.le)).le
      have hlim_dbl : Tendsto (fun n₀ : ℕ ↦
          ((2 * Nat.ceil (κ * (n₀ : ℝ)) + 1 : ℕ) : ℝ) / (n₀ : ℝ)) atTop (nhds (2 * κ)) := by
        have h2 : Tendsto (fun n₀ : ℕ ↦
            2 * ((Nat.ceil (κ * (n₀ : ℝ)) : ℝ) / (n₀ : ℝ)) + (n₀ : ℝ)⁻¹) atTop
            (nhds (2 * κ + 0)) :=
          (hlim_ceil.const_mul 2).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h2
        refine (tendsto_congr' ?_).mpr h2
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n₀ hn₀
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
        push_cast
        field_simp [hn₀_pos.ne']
      simpa [one_div] using hlim_dbl.inv₀ (by positivity)
    · simp_rw [simFailureProb_padOneSim]
      exact tendsto_simFailureProb_algSimSimulationOfRounds_ceil_zero hε0 hε1 hκ_gt π
  have hle_cap : R' ≤ interactiveCapacity ε hε0.le hε1.le := by
    rw [hR'_eq]; exact le_interactiveCapacity hε0.le hε1.le hach
  exact lt_of_lt_of_le hR_lt_R' hle_cap

/-- Full `r ≥ 0` repetition-reduction capacity bound for monotone-achievable rates up to
$\varepsilon' \in (0, 1)$: handles `r > 0` via repetition reduction and `r = 0` via
`interactiveCapacity_ge_strong`. -/
theorem interactiveCapacity_gt_of_achievable_repeat_of_nonneg {ε' ε r : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (hε'ε : ε' < ε) (hε1 : ε < 1)
    (hr : IsMonotoneAchievableInteractiveRate ε' hε'0.le hε'1.le r) :
    interactiveCapacity ε (lt_trans hε'0 hε'ε).le hε1.le >
      (r / (1 - Real.log ε')) * shannonCapacityBEC ε (lt_trans hε'0 hε'ε).le hε1.le := by
  have hr0 : 0 ≤ r :=
    ((isAchievableInteractiveRate_iff _ _ _ _).mp
      (hr.isAchievableInteractiveRate_of_le hε'0.le le_rfl)).1
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · have hε0 : 0 < ε := lt_trans hε'0 hε'ε
    have hs := interactiveCapacity_ge_strong hε0 hε1
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hsq_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε_pos
    have hsq_lt1 : (1 - ε) ^ 2 < 1 := pow_lt_one₀ h1ε_pos.le (by linarith) (by decide)
    have hden_pos : 0 < 2 * (2 - (1 - ε) ^ 2) := by linarith
    have hpos_bound : 0 < (1 - ε) ^ 2 / (2 * (2 - (1 - ε) ^ 2)) := div_pos hsq_pos hden_pos
    simpa using lt_of_lt_of_le hpos_bound hs
  · exact interactiveCapacity_gt_of_achievable_repeat hε'0 hε'1 hε'ε hε1 hpos hr

private lemma log_thousand_div_seventyThree_le :
    Real.log (1000 / 73 : ℝ) ≤ (2618 / 1000 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2618 / 1000) 10
  have hnum : (1000 / 73 : ℝ) ≤
      ∑ i ∈ Finset.range 10, (2618 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (1000 / 73 : ℝ) ≤ Real.exp (2618 / 1000 : ℝ) := le_trans hnum hsum
  calc Real.log (1000 / 73 : ℝ)
      ≤ Real.log (Real.exp (2618 / 1000 : ℝ)) := Real.log_le_log (by norm_num) hexp
    _ = 2618 / 1000 := Real.log_exp _

/-- **Main interactive capacity lower bound**: for every erasure probability
$\varepsilon \in (0, 1)$, the interactive capacity of $\mathrm{BEC}(\varepsilon)$ satisfies
$$C_{\mathrm{int}}(\varepsilon) \ge 0.104\, C_{\mathrm{Sh}}(\varepsilon)
  = 0.104(1 - \varepsilon).$$ -/
theorem interactiveCapacity_ge_main {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    interactiveCapacity ε hε0.le hε1.le ≥
      (104 / 1000 : ℝ) * shannonCapacityBEC ε hε0.le hε1.le := by
  rw [ge_iff_le, shannonCapacityBEC_eq]
  by_cases hcase : ε ≤ 61484 / 100000
  · have hs := interactiveCapacity_ge_strong hε0 hε1
    set t : ℝ := 1 - ε
    have ht_ge : (38516 / 100000 : ℝ) ≤ t := by dsimp [t]; linarith
    have ht_lt1 : t < 1 := by dsimp [t]; linarith
    have ht_pos : 0 < t := by linarith
    have hden_pos : 0 < 2 * (2 - t ^ 2) := by nlinarith
    have hpoly : (104 / 1000 : ℝ) * t * (2 * (2 - t ^ 2)) ≤ t ^ 2 := by
      have hquad : 0 ≤ 208 * t ^ 2 + 1000 * t - 416 := by nlinarith
      nlinarith
    have hrat : (104 / 1000 : ℝ) * t ≤ t ^ 2 / (2 * (2 - t ^ 2)) :=
      (le_div_iff₀ hden_pos).mpr hpoly
    dsimp [t] at hrat
    linarith
  · push Not at hcase
    let ε' : ℝ := 73 / 1000
    let r : ℝ := 3765 / 10000
    have hε'0 : 0 < ε' := by dsimp [ε']; norm_num
    have hε'1 : ε' < 1 := by dsimp [ε']; norm_num
    have hε'ε : ε' < ε := by dsimp [ε']; linarith
    set ρ := Nat.ceil (Real.log ε' / Real.log ε)
    have hpow0 : 0 < ε ^ ρ := pow_pos hε0 ρ
    have hpow_le : ε ^ ρ ≤ ε' := (ceil_log_div_props hε'0 hε'ε hε1).2
    have hpow1 : ε ^ ρ < 1 := lt_of_le_of_lt hpow_le hε'1
    have hs_pow := interactiveCapacity_ge_strong hpow0 hpow1
    have h1pow_ge : 1 - ε' ≤ 1 - ε ^ ρ := by linarith
    have h1pow_pos : 0 < 1 - ε' := sub_pos.mpr hε'1
    have hsq_ge : (1 - ε') ^ 2 ≤ (1 - ε ^ ρ) ^ 2 :=
      pow_le_pow_left₀ h1pow_pos.le h1pow_ge 2
    have hden_pow_pos : 0 < 2 * (2 - (1 - ε ^ ρ) ^ 2) := by nlinarith
    have hden_le : 2 * (2 - (1 - ε ^ ρ) ^ 2) ≤ 2 * (2 - (1 - ε') ^ 2) := by linarith
    have hfrac_ge : (1 - ε') ^ 2 / (2 * (2 - (1 - ε') ^ 2)) ≤
        (1 - ε ^ ρ) ^ 2 / (2 * (2 - (1 - ε ^ ρ) ^ 2)) :=
      div_le_div₀ (sq_nonneg _) hsq_ge hden_pow_pos hden_le
    have hnum_strict : r < (1 - ε') ^ 2 / (2 * (2 - (1 - ε') ^ 2)) := by
      dsimp [r, ε']; norm_num
    have hr_lt_cap : r < interactiveCapacity (ε ^ ρ) hpow0.le hpow1.le :=
      lt_of_lt_of_le (lt_of_lt_of_le hnum_strict hfrac_ge) hs_pow
    have hr_pos : 0 < r := by dsimp [r]; norm_num
    have hne_set :
        {R : ℝ | IsAchievableInteractiveRate (ε ^ ρ) hpow0.le hpow1.le R}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [interactiveCapacity_def, hemp, Real.sSup_empty] at hr_lt_cap
      linarith
    rw [interactiveCapacity_def] at hr_lt_cap
    obtain ⟨r', hr'_ach, hr_lt_r'⟩ := exists_lt_of_lt_csSup hne_set hr_lt_cap
    have hr'_pos : 0 < r' := lt_trans hr_pos hr_lt_r'
    have hgt_cap :=
      interactiveCapacity_gt_of_achievable_repeat_pow hε'0 hε'1 hε'ε hε1 hr'_pos hr'_ach
    rw [shannonCapacityBEC_eq] at hgt_cap
    have hlog_inv : -Real.log ε' = Real.log (1000 / 73 : ℝ) := by
      rw [← Real.log_inv]; congr 1; dsimp [ε']; norm_num
    have hden_log_le : 1 - Real.log ε' ≤ 3618 / 1000 := by
      have hlog_le := log_thousand_div_seventyThree_le; linarith
    have hden_log_pos : 0 < 1 - Real.log ε' := by
      have : Real.log ε' < 0 := Real.log_neg hε'0 hε'1; linarith
    have hratio_ge : (104 / 1000 : ℝ) ≤ r' / (1 - Real.log ε') := by
      rw [le_div_iff₀ hden_log_pos]
      have h1 : (104 / 1000 : ℝ) * (1 - Real.log ε') ≤ (104 / 1000 : ℝ) * (3618 / 1000) :=
        mul_le_mul_of_nonneg_left hden_log_le (by norm_num)
      have h2 : (104 / 1000 : ℝ) * (3618 / 1000) ≤ r := by dsimp [r]; norm_num
      exact le_trans (le_trans h1 h2) hr_lt_r'.le
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hprod_ge : (104 / 1000 : ℝ) * (1 - ε) ≤ (r' / (1 - Real.log ε')) * (1 - ε) :=
      mul_le_mul_of_nonneg_right hratio_ge h1ε_pos.le
    exact le_trans hprod_ge hgt_cap.le

/-! ### Non-Vacuity Sanity Checks at $\varepsilon = 1/2$ and $\varepsilon = 8/10$ -/

section NonVacuityChecks

/-- Concrete non-vacuity verification of the strong capacity lower bound at $\varepsilon = 1 / 2$:
$\frac{(1 - 1/2)^2}{2(2 - (1 - 1/2)^2)} = \frac{1}{14}$ and
$0.104 \, C_{\mathrm{Sh}}(1/2) \le \frac{1}{14} \le C_{\mathrm{int}}(1/2)$. -/
theorem strong_bound_half :
    (1 - (1 / 2 : ℝ)) ^ 2 / (2 * (2 - (1 - (1 / 2 : ℝ)) ^ 2)) = 1 / 14 ∧
    (104 / 1000 : ℝ) * shannonCapacityBEC (1 / 2) (by norm_num) (by norm_num) ≤ 1 / 14 ∧
    (1 / 14 : ℝ) ≤ interactiveCapacity (1 / 2) (by norm_num) (by norm_num) := by
  have hs := interactiveCapacity_ge_strong (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [shannonCapacityBEC_eq]
  refine ⟨by norm_num, by norm_num, ?_⟩
  linarith [show (1 - (1 / 2 : ℝ)) ^ 2 / (2 * (2 - (1 - (1 / 2 : ℝ)) ^ 2)) = 1 / 14 by norm_num]

/-- Concrete non-vacuity verification of the main capacity lower bound at $\varepsilon = 8 / 10$
(strictly in the repetition-reduction regime $\varepsilon > 0.61484$):
$C_{\mathrm{int}}(8/10) \ge 0.104 \cdot (1 - 8/10) = 13 / 625$. -/
theorem main_bound_eight_tenths :
    (13 / 625 : ℝ) ≤ interactiveCapacity (8 / 10) (by norm_num) (by norm_num) := by
  have h := interactiveCapacity_ge_main (ε := 8 / 10) (by norm_num) (by norm_num)
  rw [ge_iff_le, shannonCapacityBEC_eq] at h
  linarith

end NonVacuityChecks

end MainCapacityTheorems

end Papers.arxiv_2401_15355

end

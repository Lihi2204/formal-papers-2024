module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mudit Aggarwal, Manuj Mukherjee, "Improved
   bounds on the interactive capacity via error pattern analysis", arXiv:2401.15355 (v1),
   https://arxiv.org/abs/2401.15355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15355.InteractiveCapacity

/-!
# Repetition Channel Reduction over the Binary Erasure Channel (arXiv:2401.15355)

Formalization of the $\rho$-fold repetition coding reduction (`Lemma \ref{lem:repeat}`) from
Mudit Aggarwal and Manuj Mukherjee (`arXiv:2401.15355v1`, Section 5): repeating each channel use
of an $m$-use non-adaptive simulation $\rho = \lceil \ln \varepsilon' / \ln \varepsilon \rceil$
times over $\mathrm{BEC}(\varepsilon)$ induces an effective memoryless channel
$\mathrm{BEC}(\varepsilon^\rho)$ with $\varepsilon^\rho \le \varepsilon'$, dividing the
achievable interactive coding rate by $\rho$ and yielding
$$C_{\mathrm{int}}(\varepsilon) > \frac{r}{1 - \ln \varepsilon'} C_{\mathrm{Sh}}(\varepsilon).$$

## Main declarations

- `Papers.«arxiv-2401.15355».blockErase`: $\rho$-block erasure indicator on `Fin (m * ρ) → Bool`.
- `Papers.«arxiv-2401.15355».repeatSim`: $\rho$-repetition non-adaptive simulation on `m * ρ` uses.
- `Papers.«arxiv-2401.15355».repeatSim_output_eq`: exact output coupling between `repeatSim sim' ρ`
  and `sim'` under `blockErase ρ`.
- `Papers.«arxiv-2401.15355».map_blockErase_becNoisePMF`: pushforward of `becNoisePMF (m * ρ) ε`
  along `blockErase ρ` equals `becNoisePMF m (ε ^ ρ)`.
- `Papers.«arxiv-2401.15355».simFailureProb_repeatSim`: exact worst-case failure probability
  identity $P_e(\mathrm{repeatSim}(\tilde{\pi}', \rho); \varepsilon) =
  P_e(\tilde{\pi}'; \varepsilon^\rho)$.
- `Papers.«arxiv-2401.15355».isAchievableInteractiveRate_div_of_repeat_pow`,
  `Papers.«arxiv-2401.15355».isAchievableInteractiveRate_div_of_repeat`: achievable rate division
  by $\rho = \lceil \ln \varepsilon' / \ln \varepsilon \rceil$ (`Lemma \ref{lem:repeat}`).
- `Papers.«arxiv-2401.15355».interactiveCapacity_gt_of_achievable_repeat_pow`,
  `Papers.«arxiv-2401.15355».interactiveCapacity_gt_of_achievable_repeat`: interactive capacity
  lower bound from `Lemma \ref{lem:repeat}` ($r > 0$; see `CapacityBounds.lean` for $r \ge 0$).
- `Papers.«arxiv-2401.15355».repeatSim_deterministic_gap_counterexample`: counterexample showing
  deterministic $\rho$-repetition induces $\mathrm{BEC}(\varepsilon^\rho)$ rather than
  $\mathrm{BEC}(\varepsilon')$ when $\varepsilon^\rho < \varepsilon'$.

## Source correspondence

Corresponds to Section `\label{sec:repeat}` (`Lemma \ref{lem:repeat}`) of Mudit Aggarwal and
Manuj Mukherjee, *Improved bounds on the interactive capacity via error pattern analysis*
(`arXiv:2401.15355v1`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_15355

section RepetitionReduction

variable {X_A X_B : Type*} {n₀ m : ℕ}

/-- Block erasure indicator induced by repeating each outer channel use `ρ` times: block `j` is
erased iff all `ρ` channel uses `j * ρ + t` (`t : Fin ρ`) are erased. -/
def blockErase {m : ℕ} (ρ : ℕ) (u : Fin (m * ρ) → Bool) (j : Fin m) : Bool :=
  decide (∀ t : Fin ρ, u ⟨j.1 * ρ + t.1, by nlinarith [j.2, t.2]⟩ = true)

private def extractBlockObs (ρ : ℕ) {L : ℕ} (obs : Fin L → Option Bool)
    (s : ℕ) (hs : (s + 1) * ρ ≤ L) : Option Bool :=
  (List.finRange ρ).findSome? (fun t : Fin ρ ↦ obs ⟨s * ρ + t.1, by nlinarith [t.2]⟩)

private lemma extractBlockObs_all_some {ρ L s : ℕ} (hρ : 1 ≤ ρ)
    (obs : Fin L → Option Bool) (hs : (s + 1) * ρ ≤ L) (b : Bool)
    (hall : ∀ t : Fin ρ, obs ⟨s * ρ + t.1, by nlinarith [t.2]⟩ = some b) :
    extractBlockObs ρ obs s hs = some b := by
  obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
  simp [extractBlockObs, List.finRange_succ, hall]

private lemma list_findSome_of_erased_mask {ρ : ℕ} (f : Fin ρ → Option Bool) (b : Bool)
    (eBlock : Fin ρ → Bool) (hf : ∀ t : Fin ρ, f t = if eBlock t then none else some b) :
    ∀ l : List (Fin ρ),
      l.findSome? f = if decide (∀ t ∈ l, eBlock t = true) then none else some b
  | [] => by simp
  | t :: ts => by
    rw [List.findSome?_cons, hf t]
    cases hte : eBlock t
    · simp [hte]
    · simp [hte, list_findSome_of_erased_mask f b eBlock hf ts]

private lemma extractBlockObs_of_erased_mask {ρ L s : ℕ}
    (obs : Fin L → Option Bool) (hs : (s + 1) * ρ ≤ L) (b : Bool)
    (eBlock : Fin ρ → Bool)
    (hobs : ∀ t : Fin ρ,
      obs ⟨s * ρ + t.1, by nlinarith [t.2]⟩ = if eBlock t then none else some b) :
    extractBlockObs ρ obs s hs =
      if decide (∀ t : Fin ρ, eBlock t = true) then none else some b := by
  have hlist := list_findSome_of_erased_mask
    (fun t : Fin ρ ↦ obs ⟨s * ρ + t.1, by nlinarith [t.2]⟩) b eBlock hobs (List.finRange ρ)
  have hall_iff : (∀ t ∈ List.finRange ρ, eBlock t = true) ↔ (∀ t : Fin ρ, eBlock t = true) :=
    ⟨fun h t ↦ h t (List.mem_finRange t), fun h t _ ↦ h t⟩
  simpa only [extractBlockObs, hall_iff] using hlist

/-- Repeats each channel use of an `m`-use non-adaptive simulation `sim'` `ρ` times (`m * ρ` total
uses), decoding each `ρ`-block to `some b` if any of its `ρ` copies arrives unerased and to `none`
if all `ρ` copies are erased. -/
def repeatSim (sim' : NonAdaptiveSimulation X_A X_B n₀ m) (ρ : ℕ) :
    NonAdaptiveSimulation X_A X_B n₀ (m * ρ) where
  aliceSpeaks idx :=
    sim'.aliceSpeaks ⟨idx.1 / ρ, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
  aliceSend idx xA obsA :=
    let j : Fin m := ⟨idx.1 / ρ, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
    sim'.aliceSend j xA fun s : Fin (idx.1 / ρ) ↦
      extractBlockObs ρ obsA s.1 (by nlinarith [s.2, Nat.div_mul_le_self idx.1 ρ])
  bobSend idx xB obsB :=
    let j : Fin m := ⟨idx.1 / ρ, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
    sim'.bobSend j xB fun s : Fin (idx.1 / ρ) ↦
      extractBlockObs ρ obsB s.1 (by nlinarith [s.2, Nat.div_mul_le_self idx.1 ρ])
  estA xA obsA :=
    sim'.estA xA fun j : Fin m ↦ extractBlockObs ρ obsA j.1 (by nlinarith [j.2])
  estB xB obsB :=
    sim'.estB xB fun j : Fin m ↦ extractBlockObs ρ obsB j.1 (by nlinarith [j.2])

private lemma aliceSend_congr (sim' : NonAdaptiveSimulation X_A X_B n₀ m)
    {r₁ r₂ : Fin m} (hr : r₁ = r₂) (xA : X_A)
    (h₁ : Fin r₁.1 → Option Bool) (h₂ : Fin r₂.1 → Option Bool)
    (hh : ∀ (i : ℕ) (hi₁ : i < r₁.1) (hi₂ : i < r₂.1), h₁ ⟨i, hi₁⟩ = h₂ ⟨i, hi₂⟩) :
    sim'.aliceSend r₁ xA h₁ = sim'.aliceSend r₂ xA h₂ := by
  subst hr
  congr 1
  funext j
  exact hh j.1 j.2 j.2

private lemma bobSend_congr (sim' : NonAdaptiveSimulation X_A X_B n₀ m)
    {r₁ r₂ : Fin m} (hr : r₁ = r₂) (xB : X_B)
    (h₁ : Fin r₁.1 → Option Bool) (h₂ : Fin r₂.1 → Option Bool)
    (hh : ∀ (i : ℕ) (hi₁ : i < r₁.1) (hi₂ : i < r₂.1), h₁ ⟨i, hi₁⟩ = h₂ ⟨i, hi₂⟩) :
    sim'.bobSend r₁ xB h₁ = sim'.bobSend r₂ xB h₂ := by
  subst hr
  congr 1
  funext j
  exact hh j.1 j.2 j.2

private lemma repeatSim_block_coupling (sim' : NonAdaptiveSimulation X_A X_B n₀ m)
    {ρ : ℕ} (hρ : 1 ≤ ρ) (xA : X_A) (xB : X_B) (u : Fin (m * ρ) → Bool) :
    ∀ (j : ℕ) (hj : j ≤ m) (s : Fin j),
      extractBlockObs ρ ((repeatSim sim' ρ).aliceObs xA xB u) s.1 (by nlinarith [s.2]) =
        sim'.aliceObs xA xB (blockErase ρ u) ⟨s.1, lt_of_lt_of_le s.2 hj⟩ ∧
      extractBlockObs ρ ((repeatSim sim' ρ).bobObs xA xB u) s.1 (by nlinarith [s.2]) =
        sim'.bobObs xA xB (blockErase ρ u) ⟨s.1, lt_of_lt_of_le s.2 hj⟩
  | 0, _, s => Fin.elim0 s
  | j + 1, hj, s => by
    by_cases hlt : s.1 < j
    · exact repeatSim_block_coupling sim' hρ xA xB u j (Nat.le_of_succ_le hj) ⟨s.1, hlt⟩
    · have heq : s.1 = j := by omega
      have hs_fin : (⟨s.1, lt_of_lt_of_le s.2 hj⟩ : Fin m) = ⟨j, hj⟩ := by ext; exact heq
      rw [hs_fin]
      have hdiv_t : ∀ t : Fin ρ, (j * ρ + t.1) / ρ = j := fun t ↦ by
        rw [Nat.mul_comm j ρ, Nat.mul_add_div (Nat.lt_of_lt_of_le Nat.zero_lt_one hρ),
          Nat.div_eq_of_lt t.2, add_zero]
      have hj_eq : ∀ t : Fin ρ, (⟨(j * ρ + t.1) / ρ,
          Nat.div_lt_of_lt_mul (by linarith [show j * ρ + t.1 < m * ρ by nlinarith [t.2]])⟩ :
          Fin m) = ⟨j, hj⟩ := fun t ↦ by ext; exact hdiv_t t
      by_cases hsp : sim'.aliceSpeaks ⟨j, hj⟩ = true
      · set b := sim'.aliceSend ⟨j, hj⟩ xA
          (fun r : Fin j ↦ sim'.aliceObs xA xB (blockErase ρ u) ⟨r.1, lt_trans r.2 hj⟩)
        have hsp_t : ∀ t : Fin ρ,
            (repeatSim sim' ρ).aliceSpeaks ⟨j * ρ + t.1, by nlinarith [t.2]⟩ = true := fun t ↦ by
          change sim'.aliceSpeaks _ = true
          rw [hj_eq t]; exact hsp
        have hA_each : ∀ t : Fin ρ,
            (repeatSim sim' ρ).aliceObs xA xB u ⟨j * ρ + t.1, by nlinarith [t.2]⟩ = some b := by
          intro t
          rw [(repeatSim sim' ρ).aliceObs_apply]
          simp only [hsp_t t, ↓reduceIte, Option.some.injEq]
          exact aliceSend_congr sim' (hj_eq t) xA _ _ fun i hi₁ hi₂ ↦
            (repeatSim_block_coupling sim' hρ xA xB u j (Nat.le_of_succ_le hj) ⟨i, hi₂⟩).1
        have hB_each : ∀ t : Fin ρ,
            (repeatSim sim' ρ).bobObs xA xB u ⟨j * ρ + t.1, by nlinarith [t.2]⟩ =
              if u ⟨j * ρ + t.1, by nlinarith [t.2]⟩ then none else some b := by
          intro t
          rw [(repeatSim sim' ρ).bobObs_apply]
          simp only [hsp_t t, ↓reduceIte]
          split_ifs with hur
          · rfl
          · congr 1
            have hA_t := hA_each t
            rw [(repeatSim sim' ρ).aliceObs_apply] at hA_t
            simp only [hsp_t t, ↓reduceIte, Option.some.injEq] at hA_t
            exact hA_t
        have hA_obs' : sim'.aliceObs xA xB (blockErase ρ u) ⟨j, hj⟩ = some b := by
          rw [sim'.aliceObs_apply]; simp only [hsp, ↓reduceIte]; rfl
        have hB_obs' : sim'.bobObs xA xB (blockErase ρ u) ⟨j, hj⟩ =
            if blockErase ρ u ⟨j, hj⟩ then none else some b := by
          rw [sim'.bobObs_apply]; simp only [hsp, ↓reduceIte]; rfl
        refine ⟨?_, ?_⟩
        · have h1 := extractBlockObs_all_some hρ ((repeatSim sim' ρ).aliceObs xA xB u)
            (by nlinarith [s.2]) b hA_each
          simpa only [heq, hA_obs'] using h1
        · have h2 := extractBlockObs_of_erased_mask ((repeatSim sim' ρ).bobObs xA xB u)
            (by nlinarith [s.2]) b (fun t ↦ u ⟨j * ρ + t.1, by nlinarith [t.2]⟩) hB_each
          rw [hB_obs', blockErase]
          convert h2 using 2
      · set b := sim'.bobSend ⟨j, hj⟩ xB
          (fun r : Fin j ↦ sim'.bobObs xA xB (blockErase ρ u) ⟨r.1, lt_trans r.2 hj⟩)
        have hsp_t : ∀ t : Fin ρ,
            (repeatSim sim' ρ).aliceSpeaks ⟨j * ρ + t.1, by nlinarith [t.2]⟩ = false := fun t ↦ by
          change sim'.aliceSpeaks _ = false
          rw [hj_eq t]; exact Bool.eq_false_of_ne_true hsp
        have hB_each : ∀ t : Fin ρ,
            (repeatSim sim' ρ).bobObs xA xB u ⟨j * ρ + t.1, by nlinarith [t.2]⟩ = some b := by
          intro t
          rw [(repeatSim sim' ρ).bobObs_apply]
          simp only [hsp_t t, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
          exact bobSend_congr sim' (hj_eq t) xB _ _ fun i hi₁ hi₂ ↦
            (repeatSim_block_coupling sim' hρ xA xB u j (Nat.le_of_succ_le hj) ⟨i, hi₂⟩).2
        have hA_each : ∀ t : Fin ρ,
            (repeatSim sim' ρ).aliceObs xA xB u ⟨j * ρ + t.1, by nlinarith [t.2]⟩ =
              if u ⟨j * ρ + t.1, by nlinarith [t.2]⟩ then none else some b := by
          intro t
          rw [(repeatSim sim' ρ).aliceObs_apply]
          simp only [hsp_t t, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hur
          · rfl
          · congr 1
            have hB_t := hB_each t
            rw [(repeatSim sim' ρ).bobObs_apply] at hB_t
            simp only [hsp_t t, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hB_t
            exact hB_t
        have hB_obs' : sim'.bobObs xA xB (blockErase ρ u) ⟨j, hj⟩ = some b := by
          rw [sim'.bobObs_apply]; simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rfl
        have hA_obs' : sim'.aliceObs xA xB (blockErase ρ u) ⟨j, hj⟩ =
            if blockErase ρ u ⟨j, hj⟩ then none else some b := by
          rw [sim'.aliceObs_apply]; simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rfl
        refine ⟨?_, ?_⟩
        · have h1 := extractBlockObs_of_erased_mask ((repeatSim sim' ρ).aliceObs xA xB u)
            (by nlinarith [s.2]) b (fun t ↦ u ⟨j * ρ + t.1, by nlinarith [t.2]⟩) hA_each
          rw [hA_obs', blockErase]
          convert h1 using 2
        · have h2 := extractBlockObs_all_some hρ ((repeatSim sim' ρ).bobObs xA xB u)
            (by nlinarith [s.2]) b hB_each
          simpa only [heq, hB_obs'] using h2

/-- Under `ρ ≥ 1` repetitions and erasure vector `u : Fin (m * ρ) → Bool`, `repeatSim sim' ρ`
produces the exact same outputs as `sim'` under the induced block-erasure vector
`blockErase ρ u : Fin m → Bool`. -/
theorem repeatSim_output_eq (sim' : NonAdaptiveSimulation X_A X_B n₀ m)
    {ρ : ℕ} (hρ : 1 ≤ ρ) (xA : X_A) (xB : X_B) (u : Fin (m * ρ) → Bool) :
    (repeatSim sim' ρ).outputA xA xB u = sim'.outputA xA xB (blockErase ρ u) ∧
    (repeatSim sim' ρ).outputB xA xB u = sim'.outputB xA xB (blockErase ρ u) := by
  refine ⟨?_, ?_⟩
  · simp only [NonAdaptiveSimulation.outputA_def, repeatSim]
    congr 1; funext j
    exact (repeatSim_block_coupling sim' hρ xA xB u m le_rfl j).1
  · simp only [NonAdaptiveSimulation.outputB_def, repeatSim]
    congr 1; funext j
    exact (repeatSim_block_coupling sim' hρ xA xB u m le_rfl j).2

/-- Pushing forward `becNoisePMF (m * ρ) ε` along `blockErase ρ` yields `becNoisePMF m (ε ^ ρ)`:
repeating each transmission `ρ` times over $\mathrm{BEC}(\varepsilon)$ induces an effective
memoryless channel $\mathrm{BEC}(\varepsilon^\rho)$. -/
theorem map_blockErase_becNoisePMF (m ρ : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (becNoisePMF (m * ρ) ε hε0 hε1).map (blockErase ρ) =
      becNoisePMF m (ε ^ ρ) (pow_nonneg hε0 ρ) (pow_le_one₀ hε0 hε1) := by
  classical
  ext e
  rw [PMF.map_apply, tsum_fintype, becNoisePMF_apply]
  have hsingle : ∀ j : Fin m,
      (∑ w : Fin ρ → Bool,
        if e j = decide (∀ t : Fin ρ, w t = true) then
          ∏ t : Fin ρ, ENNReal.ofReal (if w t then ε else 1 - ε)
        else 0) =
      ENNReal.ofReal (if e j then ε ^ ρ else 1 - ε ^ ρ) := by
    intro j
    cases hej : e j
    · have hsum1 : (∑ w : Fin ρ → Bool,
          ∏ t : Fin ρ, ENNReal.ofReal (if w t then ε else 1 - ε)) = 1 := by
        simpa [becNoisePMF_apply, tsum_fintype] using (becNoisePMF ρ ε hε0 hε1).tsum_coe
      have hsplit : (∑ w : Fin ρ → Bool,
          ∏ t : Fin ρ, ENNReal.ofReal (if w t then ε else 1 - ε)) =
          (∑ w : Fin ρ → Bool,
            if false = decide (∀ t : Fin ρ, w t = true) then
              ∏ t : Fin ρ, ENNReal.ofReal (if w t then ε else 1 - ε)
            else 0) +
          (∑ w : Fin ρ → Bool,
            if true = decide (∀ t : Fin ρ, w t = true) then
              ∏ t : Fin ρ, ENNReal.ofReal (if w t then ε else 1 - ε)
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        cases decide (∀ t : Fin ρ, w t = true) <;> simp
      have htrue_sum : (∑ w : Fin ρ → Bool,
          if true = decide (∀ t : Fin ρ, w t = true) then
            ∏ t : Fin ρ, ENNReal.ofReal (if w t then ε else 1 - ε)
          else 0) = ENNReal.ofReal (ε ^ ρ) := by
        rw [Finset.sum_eq_single (fun _ : Fin ρ ↦ true)]
        · simp [ENNReal.ofReal_pow hε0]
        · intro w _ hw
          have hnot : ¬ ∀ t : Fin ρ, w t = true := fun hall ↦ hw (funext hall)
          simp [hnot]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum1, htrue_sum] at hsplit
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit.symm
      rw [hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg hε0 ρ)]
    · rw [Finset.sum_eq_single (fun _ : Fin ρ ↦ true)]
      · simp [ENNReal.ofReal_pow hε0]
      · intro w _ hw
        have hnot : ¬ ∀ t : Fin ρ, w t = true := fun hall ↦ hw (funext hall)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [← hsingle]
  rw [Fintype.prod_sum]
  let fpf : Fin m × Fin ρ ≃ Fin (m * ρ) := finProdFinEquiv
  let eqv : (Fin m → Fin ρ → Bool) ≃ (Fin (m * ρ) → Bool) :=
    (Equiv.curry (Fin m) (Fin ρ) Bool).symm.trans (Equiv.piCongrLeft' (fun _ ↦ Bool) fpf)
  have heqv_apply : ∀ (w : Fin m → Fin ρ → Bool) (j : Fin m) (t : Fin ρ),
      eqv w ⟨j.1 * ρ + t.1, by nlinarith [j.2, t.2]⟩ = w j t := fun w j t ↦ by
    have hidx : fpf (j, t) = ⟨j.1 * ρ + t.1, by nlinarith [j.2, t.2]⟩ := by
      ext; simp [fpf, finProdFinEquiv]; ring
    rw [← hidx]
    simp [eqv, Equiv.piCongrLeft', Equiv.curry]
  rw [← eqv.sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have heq_cond : (∀ j : Fin m, e j = decide (∀ t : Fin ρ, w j t = true)) ↔
      e = blockErase ρ (eqv w) := by
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ ?_⟩
    · rw [h j, blockErase]; congr 1
      exact propext (forall_congr' fun t ↦ by rw [heqv_apply w j t])
    · rw [congr_fun h j, blockErase]; congr 1
      exact propext (forall_congr' fun t ↦ by rw [heqv_apply w j t])
  by_cases hcond : e = blockErase ρ (eqv w)
  · have hcond' := heq_cond.mpr hcond
    have hlhs : (∏ j : Fin m, if e j = decide (∀ t : Fin ρ, w j t = true) then
        ∏ t : Fin ρ, ENNReal.ofReal (if w j t then ε else 1 - ε) else 0) =
        ∏ j : Fin m, ∏ t : Fin ρ, ENNReal.ofReal (if w j t then ε else 1 - ε) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [hcond' j]
    rw [hlhs, ite_eq_left hcond, becNoisePMF_apply, ← fpf.prod_comp,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
    have hidx : fpf (j, t) = ⟨j.1 * ρ + t.1, by nlinarith [j.2, t.2]⟩ := by
      ext; simp [fpf, finProdFinEquiv]; ring
    rw [hidx, heqv_apply]
  · have hnot : ¬ ∀ j : Fin m, e j = decide (∀ t : Fin ρ, w j t = true) :=
      fun hall ↦ hcond (heq_cond.mp hall)
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    rw [ite_eq_right hcond]
    exact (Finset.prod_eq_zero
      (f := fun j ↦ if e j = decide (∀ t : Fin ρ, w j t = true) then
        ∏ t : Fin ρ, ENNReal.ofReal (if w j t then ε else 1 - ε) else 0)
      (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm

/-- Exact worst-case failure probability identity for `repeatSim sim' ρ` (`1 ≤ ρ`) over
$\mathrm{BEC}(\varepsilon)$: it equals the failure probability of `sim'` over
$\mathrm{BEC}(\varepsilon^\rho)$. -/
theorem simFailureProb_repeatSim (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {ρ : ℕ} (hρ : 1 ≤ ρ) (π : AlternatingProtocol X_A X_B n₀)
    (sim' : NonAdaptiveSimulation X_A X_B n₀ m) :
    simFailureProb ε hε0 hε1 π (repeatSim sim' ρ) =
      simFailureProb (ε ^ ρ) (pow_nonneg hε0 ρ) (pow_le_one₀ hε0 hε1) π sim' := by
  simp only [simFailureProb_def]
  congr 1; ext y; simp only [Set.mem_range]
  have hpoint : ∀ p : X_A × X_B,
      (becNoisePMF (m * ρ) ε hε0 hε1).toMeasure.real
        {u | (repeatSim sim' ρ).outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
          (repeatSim sim' ρ).outputB p.1 p.2 u ≠ π.transcript p.1 p.2} =
      (becNoisePMF m (ε ^ ρ) (pow_nonneg hε0 ρ) (pow_le_one₀ hε0 hε1)).toMeasure.real
        {e | sim'.outputA p.1 p.2 e ≠ π.transcript p.1 p.2 ∨
          sim'.outputB p.1 p.2 e ≠ π.transcript p.1 p.2} := fun p ↦ by
    let E : Set (Fin m → Bool) :=
      {e | sim'.outputA p.1 p.2 e ≠ π.transcript p.1 p.2 ∨
        sim'.outputB p.1 p.2 e ≠ π.transcript p.1 p.2}
    have hpre :
        {u | (repeatSim sim' ρ).outputA p.1 p.2 u ≠ π.transcript p.1 p.2 ∨
          (repeatSim sim' ρ).outputB p.1 p.2 u ≠ π.transcript p.1 p.2} =
        blockErase ρ ⁻¹' E := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E,
        (repeatSim_output_eq sim' hρ p.1 p.2 u).1, (repeatSim_output_eq sim' hρ p.1 p.2 u).2]
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply (measurable_of_countable _) (Set.to_countable E).measurableSet,
      PMF.toMeasure_map (blockErase ρ) (becNoisePMF (m * ρ) ε hε0 hε1)
        (measurable_of_countable _),
      map_blockErase_becNoisePMF]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [← hpoint p, hp]⟩, fun ⟨p, hp⟩ ↦ ⟨p, by rw [hpoint p, hp]⟩⟩

/-- Helper properties of the block repetition factor
$\rho = \lceil \ln \varepsilon' / \ln \varepsilon \rceil$ for $0 < \varepsilon' < \varepsilon < 1$:
$2 \le \rho$ and $\varepsilon^\rho \le \varepsilon'$. -/
lemma ceil_log_div_props {ε' ε : ℝ} (hε'0 : 0 < ε') (hε'ε : ε' < ε) (hε1 : ε < 1) :
    let ρ := Nat.ceil (Real.log ε' / Real.log ε)
    2 ≤ ρ ∧ ε ^ ρ ≤ ε' := by
  have hε0 : 0 < ε := lt_trans hε'0 hε'ε
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlog_lt : Real.log ε' < Real.log ε := Real.log_lt_log hε'0 hε'ε
  have hone_lt_div : (1 : ℝ) < Real.log ε' / Real.log ε := by
    rw [one_lt_div_of_neg hlogε_neg]; exact hlog_lt
  set ρ := Nat.ceil (Real.log ε' / Real.log ε)
  have hle_ceil : Real.log ε' / Real.log ε ≤ (ρ : ℝ) := Nat.le_ceil _
  have h2_le : 2 ≤ ρ := by
    have h1_lt : (1 : ℝ) < (ρ : ℝ) := lt_of_lt_of_le hone_lt_div hle_ceil
    exact_mod_cast h1_lt
  have hmul : (ρ : ℝ) * Real.log ε ≤ Real.log ε' := by
    have h1 := mul_le_mul_of_nonpos_right hle_ceil hlogε_neg.le
    rwa [div_mul_cancel₀ _ hlogε_neg.ne] at h1
  have hpow_le : ε ^ ρ ≤ ε' := by
    rw [← Real.exp_log (pow_pos hε0 ρ), ← Real.exp_log hε'0, Real.exp_le_exp, Real.log_pow]
    exact hmul
  exact ⟨h2_le, hpow_le⟩

/-- Repetition channel reduction at effective erasure probability $\varepsilon^\rho$: for
$0 < \varepsilon' < \varepsilon < 1$ and $\rho = \lceil \ln \varepsilon' / \ln \varepsilon \rceil$,
we have $2 \le \rho$, $\varepsilon^\rho \le \varepsilon'$, and any rate $r$ achievable over
$\mathrm{BEC}(\varepsilon^\rho)$ yields achievable rate $r / \rho$ over
$\mathrm{BEC}(\varepsilon)$. -/
theorem isAchievableInteractiveRate_div_of_repeat_pow {ε' ε r : ℝ}
    (hε'0 : 0 < ε') (hε'ε : ε' < ε) (hε1 : ε < 1)
    (hr : IsAchievableInteractiveRate (ε ^ Nat.ceil (Real.log ε' / Real.log ε))
      (pow_nonneg (lt_trans hε'0 hε'ε).le _)
      (pow_le_one₀ (lt_trans hε'0 hε'ε).le hε1.le) r) :
    let ρ := Nat.ceil (Real.log ε' / Real.log ε)
    2 ≤ ρ ∧ ε ^ ρ ≤ ε' ∧
      IsAchievableInteractiveRate ε (lt_trans hε'0 hε'ε).le hε1.le (r / (ρ : ℝ)) := by
  dsimp only
  set ρ := Nat.ceil (Real.log ε' / Real.log ε)
  obtain ⟨h2_le, hpow_le⟩ := ceil_log_div_props hε'0 hε'ε hε1
  have hρ1 : 1 ≤ ρ := by omega
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hρ1
  rw [isAchievableInteractiveRate_iff] at hr ⊢
  refine ⟨h2_le, hpow_le, div_nonneg hr.1 hρ_pos.le, fun X_A X_B _ _ π ↦ ?_⟩
  obtain ⟨m, sim', hm1, hrate, herr⟩ := hr.2 X_A X_B π
  refine ⟨fun n₀ ↦ m n₀ * ρ, fun n₀ ↦ repeatSim (sim' n₀) ρ, ?_, ?_, ?_⟩
  · intro n₀; exact Nat.mul_pos (hm1 n₀) hρ1
  · have hrew : (fun n₀ : ℕ ↦ (n₀ : ℝ) / ((m n₀ * ρ : ℕ) : ℝ)) =
        (fun n₀ : ℕ ↦ ((n₀ : ℝ) / (m n₀ : ℝ)) / (ρ : ℝ)) := by
      funext n₀; push_cast; rw [div_div]
    rw [hrew]; exact hrate.div_const (ρ : ℝ)
  · have hrew : (fun n₀ : ℕ ↦
        simFailureProb ε (lt_trans hε'0 hε'ε).le hε1.le (π n₀) (repeatSim (sim' n₀) ρ)) =
        (fun n₀ : ℕ ↦ simFailureProb (ε ^ ρ) (pow_nonneg (lt_trans hε'0 hε'ε).le ρ)
          (pow_le_one₀ (lt_trans hε'0 hε'ε).le hε1.le) (π n₀) (sim' n₀)) := by
      funext n₀
      exact simFailureProb_repeatSim ε (lt_trans hε'0 hε'ε).le hε1.le hρ1 (π n₀) (sim' n₀)
    rw [hrew]; exact herr

/-- Repetition channel reduction: for $0 < \varepsilon' < \varepsilon < 1$ and
$\rho = \lceil \ln \varepsilon' / \ln \varepsilon \rceil$, any monotone achievable rate $r$ up
to $\varepsilon'$ gives achievable rate $r / \rho$ over $\mathrm{BEC}(\varepsilon)$. -/
theorem isAchievableInteractiveRate_div_of_repeat {ε' ε r : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (hε'ε : ε' < ε) (hε1 : ε < 1)
    (hr : IsMonotoneAchievableInteractiveRate ε' hε'0.le hε'1.le r) :
    let ρ := Nat.ceil (Real.log ε' / Real.log ε)
    2 ≤ ρ ∧ ε ^ ρ ≤ ε' ∧
      IsAchievableInteractiveRate ε (lt_trans hε'0 hε'ε).le hε1.le (r / (ρ : ℝ)) := by
  dsimp only
  set ρ := Nat.ceil (Real.log ε' / Real.log ε)
  obtain ⟨h2_le, hpow_le⟩ := ceil_log_div_props hε'0 hε'ε hε1
  have hr_pow := hr.isAchievableInteractiveRate_of_le
    (pow_nonneg (lt_trans hε'0 hε'ε).le ρ) hpow_le
  exact isAchievableInteractiveRate_div_of_repeat_pow hε'0 hε'ε hε1 hr_pow

private lemma repeat_rate_gt_shannon_ratio {ε' ε r : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (hε'ε : ε' < ε) (hε1 : ε < 1) (hr0 : 0 < r) :
    let ρ := Nat.ceil (Real.log ε' / Real.log ε)
    (r / (1 - Real.log ε')) * (1 - ε) < r / (ρ : ℝ) := by
  dsimp only
  have hε0 : 0 < ε := lt_trans hε'0 hε'ε
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlogε'_neg : Real.log ε' < 0 := Real.log_neg hε'0 hε'1
  have hlog_lt : Real.log ε' < Real.log ε := Real.log_lt_log hε'0 hε'ε
  have hone_lt_div : (1 : ℝ) < Real.log ε' / Real.log ε := by
    rw [one_lt_div_of_neg hlogε_neg]; exact hlog_lt
  set ρ := Nat.ceil (Real.log ε' / Real.log ε)
  have hceil_lt : (ρ : ℝ) < Real.log ε' / Real.log ε + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1 : (ρ : ℝ) * (1 - ε) < (1 - ε) + (1 - ε) * (Real.log ε' / Real.log ε) := by nlinarith
  have hlog_bound : 1 - ε ≤ -Real.log ε := by
    have h := Real.log_le_sub_one_of_pos hε0; linarith
  have h2 : (1 - ε) * (Real.log ε' / Real.log ε) ≤ (-Real.log ε) * (Real.log ε' / Real.log ε) :=
    mul_le_mul_of_nonneg_right hlog_bound (by linarith)
  have h3 : (-Real.log ε) * (Real.log ε' / Real.log ε) = -Real.log ε' := by
    rw [neg_mul, mul_div_cancel₀ _ hlogε_neg.ne]
  have hden_lt : (ρ : ℝ) * (1 - ε) < 1 - Real.log ε' := by linarith
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le hone_lt_div (Nat.le_ceil _))
  have hden_pos : 0 < (ρ : ℝ) * (1 - ε) := mul_pos hρ_pos h1ε_pos
  have hdiv_lt : r / (1 - Real.log ε') < r / ((ρ : ℝ) * (1 - ε)) :=
    div_lt_div_of_pos_left hr0 hden_pos hden_lt
  have hmul_lt := mul_lt_mul_of_pos_right hdiv_lt h1ε_pos
  have hsimp : r / ((ρ : ℝ) * (1 - ε)) * (1 - ε) = r / (ρ : ℝ) := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h1ε_pos.ne']
  rwa [hsimp] at hmul_lt

/-- Capacity lower bound from repetition channel reduction at $\varepsilon^\rho$: if $0 < r$ is
achievable over $\mathrm{BEC}(\varepsilon^\rho)$ where
$\rho = \lceil \ln \varepsilon' / \ln \varepsilon \rceil$, then
$C_{\mathrm{int}}(\varepsilon) > \frac{r}{1 - \ln \varepsilon'} C_{\mathrm{Sh}}(\varepsilon)$. -/
theorem interactiveCapacity_gt_of_achievable_repeat_pow {ε' ε r : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (hε'ε : ε' < ε) (hε1 : ε < 1) (hr0 : 0 < r)
    (hr : IsAchievableInteractiveRate (ε ^ Nat.ceil (Real.log ε' / Real.log ε))
      (pow_nonneg (lt_trans hε'0 hε'ε).le _)
      (pow_le_one₀ (lt_trans hε'0 hε'ε).le hε1.le) r) :
    interactiveCapacity ε (lt_trans hε'0 hε'ε).le hε1.le >
      (r / (1 - Real.log ε')) * shannonCapacityBEC ε (lt_trans hε'0 hε'ε).le hε1.le := by
  obtain ⟨_, _, hach⟩ := isAchievableInteractiveRate_div_of_repeat_pow hε'0 hε'ε hε1 hr
  have hle := le_interactiveCapacity (lt_trans hε'0 hε'ε).le hε1.le hach
  have hgt := repeat_rate_gt_shannon_ratio hε'0 hε'1 hε'ε hε1 hr0
  rw [shannonCapacityBEC_eq]
  linarith

/-- Capacity lower bound from monotone repetition channel reduction: if $0 < r$ is
monotone-achievable up to $\varepsilon' \in (0, 1)$, then for every
$\varepsilon \in (\varepsilon', 1)$,
$C_{\mathrm{int}}(\varepsilon) > \frac{r}{1 - \ln \varepsilon'} C_{\mathrm{Sh}}(\varepsilon)$. -/
theorem interactiveCapacity_gt_of_achievable_repeat {ε' ε r : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (hε'ε : ε' < ε) (hε1 : ε < 1) (hr0 : 0 < r)
    (hr : IsMonotoneAchievableInteractiveRate ε' hε'0.le hε'1.le r) :
    interactiveCapacity ε (lt_trans hε'0 hε'ε).le hε1.le >
      (r / (1 - Real.log ε')) * shannonCapacityBEC ε (lt_trans hε'0 hε'ε).le hε1.le := by
  obtain ⟨_, _, hach⟩ := isAchievableInteractiveRate_div_of_repeat hε'0 hε'1 hε'ε hε1 hr
  have hle := le_interactiveCapacity (lt_trans hε'0 hε'ε).le hε1.le hach
  have hgt := repeat_rate_gt_shannon_ratio hε'0 hε'1 hε'ε hε1 hr0
  rw [shannonCapacityBEC_eq]
  linarith

/-- Explicit counterexample showing why deterministic $\rho$-repetition requires monotonicity in
$\varepsilon$ (or receiver-side artificial erasure injection) when
$\varepsilon^\rho < \varepsilon'$: at $\varepsilon' = 1/2$, $\varepsilon = 3/5$, and $\rho = 2$
($\varepsilon^2 = 9/25 < 1/2$), the $1$-use non-adaptive simulation `sim'` of a $1$-round protocol
that succeeds on `xA, xB` iff
its single channel use is **not** erased has failure probability `ε' = 1/2` over `BEC(ε')`, whereas
its $\rho$-repetition `repeatSim sim' ρ` has strictly smaller failure probability `9/25` over
`BEC(ε)`, showing `repeatSim` shifts the effective channel to `BEC(ε^ρ)` rather than `BEC(ε')`
whenever `ε^ρ < ε'`. -/
theorem repeatSim_deterministic_gap_counterexample :
    let ε' : ℝ := 1 / 2
    let ε : ℝ := 3 / 5
    let π : AlternatingProtocol PUnit PUnit 1 :=
      { aliceNext := fun _ _ _ ↦ true, bobNext := fun _ _ _ ↦ false }
    let sim' : NonAdaptiveSimulation PUnit PUnit 1 1 :=
      { aliceSpeaks := fun _ ↦ true
        aliceSend := fun _ _ _ ↦ true
        bobSend := fun _ _ _ ↦ false
        estA := fun _ _ _ ↦ true
        estB := fun _ obsB _ ↦ match obsB 0 with | some b => b | none => false }
    let ρ := Nat.ceil (Real.log ε' / Real.log ε)
    ρ = 2 ∧ ε ^ ρ = 9 / 25 ∧ ε ^ ρ < ε' ∧
      simFailureProb ε (by norm_num) (by norm_num) π (repeatSim sim' ρ) = 9 / 25 ∧
      simFailureProb ε' (by norm_num) (by norm_num) π sim' = 1 / 2 := by
  intro ε' ε π sim' ρ
  have hlog : Real.log (1 / 2 : ℝ) / Real.log (3 / 5 : ℝ) ≤ 2 := by
    have hlog35_neg : Real.log (3 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [div_le_iff_of_neg hlog35_neg, ← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 5)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog_gt1 : (1 : ℝ) < Real.log (1 / 2 : ℝ) / Real.log (3 / 5 : ℝ) := by
    have hlog35_neg : Real.log (3 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [one_lt_div_of_neg hlog35_neg]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hρ_eq : ρ = 2 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by simpa [ρ, ε', ε] using hlog)
    · have : (1 : ℝ) < (ρ : ℝ) := lt_of_lt_of_le hlog_gt1 (Nat.le_ceil _)
      exact_mod_cast this
  have htr : π.transcript PUnit.unit PUnit.unit = fun _ ↦ true := by
    funext r
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    rw [π.transcript_apply_even PUnit.unit PUnit.unit 0 (by decide)]
  have hfail : ∀ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1),
      simFailureProb δ hδ0 hδ1 π sim' = δ := fun δ hδ0 hδ1 ↦ by
    rw [simFailureProb_def]
    have hpt : (becNoisePMF 1 δ hδ0 hδ1).toMeasure.real
        {e | sim'.outputA PUnit.unit PUnit.unit e ≠ π.transcript PUnit.unit PUnit.unit ∨
          sim'.outputB PUnit.unit PUnit.unit e ≠ π.transcript PUnit.unit PUnit.unit} = δ := by
      have hset :
          {e : Fin 1 → Bool | sim'.outputA PUnit.unit PUnit.unit e ≠
              π.transcript PUnit.unit PUnit.unit ∨
            sim'.outputB PUnit.unit PUnit.unit e ≠ π.transcript PUnit.unit PUnit.unit} =
          {fun _ ↦ true} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, NonAdaptiveSimulation.outputA_def,
          NonAdaptiveSimulation.outputB_def, htr]
        have heqA : sim'.estA PUnit.unit (sim'.aliceObs PUnit.unit PUnit.unit e) =
            fun _ ↦ true := by funext i; rfl
        have hobsB : sim'.bobObs PUnit.unit PUnit.unit e 0 =
            if e 0 then none else some true := by
          rw [sim'.bobObs_apply]; rfl
        constructor
        · intro h
          rcases h with hA | hB
          · exact False.elim (hA heqA)
          · funext i
            have hi : i = 0 := Fin.ext (by omega)
            subst hi
            by_contra he0
            have he0' : e 0 = false := Bool.eq_false_of_ne_true he0
            apply hB
            funext j
            simp [sim', hobsB, he0']
        · intro he
          subst he
          right
          intro hB
          have h0 := congr_fun hB 0
          simp [sim', hobsB] at h0
      rw [hset, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        becNoisePMF_apply]
      simp [ENNReal.toReal_ofReal hδ0]
    have hrange : (Set.range fun q : PUnit × PUnit ↦
        (becNoisePMF 1 δ hδ0 hδ1).toMeasure.real
          {e | sim'.outputA q.1 q.2 e ≠ π.transcript q.1 q.2 ∨
            sim'.outputB q.1 q.2 e ≠ π.transcript q.1 q.2}) = {δ} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨q, hy⟩ ↦ ?_, fun hy ↦ ⟨(PUnit.unit, PUnit.unit), by rw [hpt, hy]⟩⟩
      obtain rfl : q = (PUnit.unit, PUnit.unit) := Subsingleton.elim _ _
      exact hy.symm.trans hpt
    rw [hrange, csSup_singleton]
  refine ⟨hρ_eq, by rw [hρ_eq]; norm_num [ε], by rw [hρ_eq]; norm_num [ε, ε'], ?_, ?_⟩
  · rw [simFailureProb_repeatSim ε (by norm_num) (by norm_num) (by omega) π sim',
      hfail (ε ^ ρ) (pow_nonneg (by norm_num) ρ) (pow_le_one₀ (by norm_num) (by norm_num)), hρ_eq]
    norm_num [ε]
  · exact hfail ε' (by norm_num) (by norm_num)

end RepetitionReduction

end Papers.arxiv_2401_15355

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.RandomizedBFS
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularly-Optimal Randomized Leader Election in `KT1` LOCAL (`sec:singularlyOptimalBFS`)

This module formalizes **Section 3 Corollary (`main.tex:416-418`)** of Dufoulon–Pandurangan–
Robinson–Scquizzato:

- Each vertex independently becomes a candidate with probability `min 1 (a * log n / n)`, yielding
  `Θ(log n)` candidates with high probability.
- A single `(Nat.clog 2 n, 2)`-sparse neighborhood cover is constructed once in
  `O(log^3 n)` rounds and `O(n log^3 n)` messages.
- All candidates run `bfsOnCoverProtocol (4 * κ)` in parallel via `KT1Protocol.multiplexWithTags`
  (reusing the same cover); every vertex learns all candidate IDs and outputs `true` iff it is the
  minimum-ID candidate, establishing `Cslib.Distributed.LocalGraph.ElectsUniqueLeader` in
  `O(D * log n + log^3 n)` rounds and `O(n * log^4 n)` messages with probability `≥ 1 - n ^ (-c)`.

## Main definitions

- `Papers.arxiv_2411_07011.prodPMF`
- `Papers.arxiv_2411_07011.leaderCandPMF`
- `Papers.arxiv_2411_07011.leaderCoinsPMF`
- `Papers.arxiv_2411_07011.randomizedLeaderProtocol`

## Main results

- `Papers.arxiv_2411_07011.cor_randomizedLeader`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Product PMF and Candidate Sampling Distribution -/

section LeaderProb

/-- Independent product of two `PMF`s. -/
noncomputable def prodPMF {α β : Type*} (p₁ : PMF α) (p₂ : PMF β) : PMF (α × β) :=
  p₁.bind fun a ↦ p₂.map fun b ↦ (a, b)

lemma prodPMF_apply {α β : Type*} (p₁ : PMF α) (p₂ : PMF β) (a : α) (b : β) :
    prodPMF p₁ p₂ (a, b) = p₁ a * p₂ b := by
  rw [prodPMF, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [hb'.symm]
  · intro a' ha'
    have h0 : (p₂.map fun b' ↦ (a', b')) (a, b) = 0 := by
      rw [PMF.map_apply]
      simp [ha'.symm]
    simp [h0]

lemma prodPMF_toOuterMeasure_fst {α β : Type*} [Finite α] [Finite β]
    (p₁ : PMF α) (p₂ : PMF β) (A : Set α) :
    (prodPMF p₁ p₂).toOuterMeasure { ab : α × β | ab.1 ∈ A } = p₁.toOuterMeasure A := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have h1 : (prodPMF p₁ p₂).toOuterMeasure { ab : α × β | ab.1 ∈ A } =
      ∑ a : α, ∑ b : β, if a ∈ A then p₁ a * p₂ b else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ha : a ∈ A <;> simp [ha, prodPMF_apply]
  have h2 : (∑ a : α, ∑ b : β, if a ∈ A then p₁ a * p₂ b else 0) =
      ∑ a : α, if a ∈ A then p₁ a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte, ← Finset.mul_sum]
      have hsum : ∑ b : β, p₂ b = 1 :=
        (tsum_fintype (f := fun b ↦ p₂ b)).symm.trans p₂.tsum_coe
      rw [hsum, mul_one]
    · simp [ha]
  rw [h1, h2, PMF.toOuterMeasure_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> simp [ha]

lemma prodPMF_toOuterMeasure_snd {α β : Type*} [Finite α] [Finite β]
    (p₁ : PMF α) (p₂ : PMF β) (B : Set β) :
    (prodPMF p₁ p₂).toOuterMeasure { ab : α × β | ab.2 ∈ B } = p₂.toOuterMeasure B := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have h1 : (prodPMF p₁ p₂).toOuterMeasure { ab : α × β | ab.2 ∈ B } =
      ∑ b : β, ∑ a : α, if b ∈ B then p₁ a * p₂ b else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hb : b ∈ B <;> simp [hb, prodPMF_apply]
  have h2 : (∑ b : β, ∑ a : α, if b ∈ B then p₁ a * p₂ b else 0) =
      ∑ b : β, if b ∈ B then p₂ b else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ B
    · simp only [hb, ↓reduceIte, ← Finset.sum_mul]
      have hsum : ∑ a : α, p₁ a = 1 :=
        (tsum_fintype (f := fun a ↦ p₁ a)).symm.trans p₁.tsum_coe
      rw [hsum, one_mul]
    · simp [hb]
  rw [h1, h2, PMF.toOuterMeasure_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ B <;> simp [hb]

/-- Real-valued candidate sampling probability `min 1 (max 0 (coverAlpha (c + 2) * log n / n))`. -/
noncomputable def leaderCandProbReal (n c : ℕ) : ℝ :=
  min 1 (max 0 (coverAlpha (c + 2) * Real.log n / (n : ℝ)))

lemma leaderCandProbReal_nonneg (n c : ℕ) : 0 ≤ leaderCandProbReal n c := by
  unfold leaderCandProbReal; exact le_min zero_le_one (le_max_left _ _)

lemma leaderCandProbReal_le_one (n c : ℕ) : leaderCandProbReal n c ≤ 1 := by
  unfold leaderCandProbReal; exact min_le_left _ _

/-- `NNReal`-valued candidate sampling probability `≤ 1`. -/
noncomputable def leaderCandProbNN (n c : ℕ) : NNReal :=
  ⟨leaderCandProbReal n c, leaderCandProbReal_nonneg n c⟩

lemma leaderCandProbNN_le_one (n c : ℕ) : leaderCandProbNN n c ≤ 1 := by
  exact_mod_cast leaderCandProbReal_le_one n c

/-- Independent Bernoulli candidate sampling distribution over vertices `V`. -/
noncomputable def leaderCandPMF (V : Type*) [Fintype V] (c : ℕ) : PMF (V → Bool) :=
  Cslib.Probability.PMF.pi fun _ : V ↦
    bernoulliPMF (leaderCandProbNN (Fintype.card V) c) (leaderCandProbNN_le_one (Fintype.card V) c)

/-- Joint independent coin distribution for cover construction (`c + 2`) and leader candidate
sampling (`c`). -/
noncomputable def leaderCoinsPMF (V : Type*) [Fintype V] (κ c : ℕ) :
    PMF ((Fin κ → V → Bool) × (V → Bool)) :=
  prodPMF (coverCoinsPMF V κ (c + 2)) (leaderCandPMF V c)

/-- Good candidate event: at least one candidate and at most `2 * coverAlpha (c + 2) * log n`
candidates are sampled. -/
def leaderCandGoodEvent (V : Type*) [Fintype V] (c : ℕ) : Set (V → Bool) :=
  { cand : V → Bool |
    (∃ v : V, cand v = true) ∧
    (((Finset.univ.filter fun v ↦ cand v = true).card : ℝ) ≤
      2 * coverAlpha (c + 2) * Real.log (Fintype.card V)) }

/-- Candidate sampling succeeds (`1 ≤ |K| ≤ 2 * coverAlpha (c + 2) * log n`) with failure
probability at most `2 * n ^ (-(c + 2))`. -/
theorem leaderCand_whp_goodEvent {V : Type*} [Fintype V] {c : ℕ} (hn : 2 ≤ Fintype.card V) :
    ((leaderCandPMF V c).toOuterMeasure (leaderCandGoodEvent V c)ᶜ).toReal ≤
      2 * (Fintype.card V : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log n := by linarith
  have ha_pos : 0 < coverAlpha (c + 2) := coverAlpha_pos (c + 2)
  let μ : ℝ := coverAlpha (c + 2) * Real.log n
  have hμ_pos : 0 < μ := mul_pos ha_pos hlog_pos
  have hraw_nn : 0 ≤ μ / (n : ℝ) := div_nonneg hμ_pos.le hn_pos.le
  by_cases hcap : 1 ≤ μ / (n : ℝ)
  · -- Saturated regime: `q = 1`, so all vertices are candidates with probability `1`, and
    -- `n ≤ μ ≤ 2 * μ` deterministically.
    have hq1 : (leaderCandProbNN n c : ℝ) = 1 := by
      change leaderCandProbReal n c = 1
      unfold leaderCandProbReal
      rw [max_eq_right hraw_nn, min_eq_left hcap]
    have hn_le_2μ : (n : ℝ) ≤ 2 * μ := by
      have : (n : ℝ) ≤ μ := (one_le_div hn_pos).mp hcap
      linarith
    have hsub : (leaderCandGoodEvent V c)ᶜ ⊆ { cand : V → Bool | ∀ v ∈ (Finset.univ : Finset V),
        cand v = false } := by
      intro cand hbad
      simp only [Set.mem_compl_iff, leaderCandGoodEvent, Set.mem_ofPred_eq, not_and_or,
        not_exists, Bool.not_eq_true, not_le] at hbad
      rcases hbad with hempty | hbig
      · intro v _; exact hempty v
      · exfalso
        have hle : ((Finset.univ.filter fun v ↦ cand v = true).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ
        linarith
    have h0 : ((leaderCandPMF V c).toOuterMeasure
        { cand : V → Bool | ∀ v ∈ (Finset.univ : Finset V), cand v = false }).toReal = 0 := by
      unfold leaderCandPMF
      rw [pi_bernoulli_all_false_eq, hq1, sub_self, Finset.card_univ]
      exact zero_pow (by omega : Fintype.card V ≠ 0)
    have hle0 : ((leaderCandPMF V c).toOuterMeasure (leaderCandGoodEvent V c)ᶜ).toReal ≤ 0 := by
      have hm := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((leaderCandPMF V c).toOuterMeasure.mono hsub)
      exact hm.trans h0.le
    have hrhs_nn : 0 ≤ 2 * (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by positivity
    linarith
  · -- Unsaturated regime: `q = μ / n < 1`. Union bound of miss (`|K| = 0`) and Chernoff upper tail.
    push Not at hcap
    have hq_eq : (leaderCandProbNN n c : ℝ) = μ / (n : ℝ) := by
      change leaderCandProbReal n c = μ / (n : ℝ)
      unfold leaderCandProbReal
      rw [max_eq_right hraw_nn, min_eq_right hcap.le]
    let B₁ : Set (V → Bool) := { cand : V → Bool | ∀ v ∈ (Finset.univ : Finset V), cand v = false }
    let B₂ : Set (V → Bool) :=
      { cand : V → Bool | (1 + 1 : ℝ) * μ ≤ ∑ v : V, if cand v = true then (1 : ℝ) else 0 }
    have hsub : (leaderCandGoodEvent V c)ᶜ ⊆ B₁ ∪ B₂ := by
      intro cand hbad
      simp only [Set.mem_compl_iff, leaderCandGoodEvent, Set.mem_ofPred_eq, not_and_or,
        not_exists, Bool.not_eq_true, not_le] at hbad
      rcases hbad with hempty | hbig
      · exact Or.inl fun v _ ↦ hempty v
      · refine Or.inr ?_
        simp only [B₂, Set.mem_ofPred_eq]
        have hsum_eq : (∑ v : V, if cand v = true then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun v ↦ cand v = true).card : ℝ) := by
          simp
        rw [hsum_eq]
        linarith
    have hmiss : ((leaderCandPMF V c).toOuterMeasure B₁).toReal ≤
        (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
      have h1 := pi_bernoulli_all_false_le (leaderCandProbNN n c) (leaderCandProbNN_le_one n c)
        (Finset.univ : Finset V)
      have harg : -((leaderCandProbNN n c : ℝ)) * ((Finset.univ : Finset V).card : ℝ) = -μ := by
        rw [hq_eq, Finset.card_univ]
        dsimp only [n]
        field_simp [hn_pos.ne']
      have hle_exp : Real.exp (-μ) ≤ (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        apply Real.exp_le_exp.mpr
        have hca : (c + 2 : ℕ) ≤ coverAlpha (c + 2) := by
          rw [coverAlpha_eq]; push_cast; linarith
        nlinarith
      exact h1.trans (harg ▸ hle_exp)
    have hupper : ((leaderCandPMF V c).toOuterMeasure B₂).toReal ≤
        (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
      have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
        (p := fun _ : V ↦ bernoulliPMF (leaderCandProbNN n c) (leaderCandProbNN_le_one n c))
        (score := fun _ b ↦ if b = true then (1 : ℝ) else 0)
        (hscore := fun _ b _ ↦ by cases b <;> simp)
        (μ := μ) (δ := 1)
        (hμ := by
          have hterm : (∑ b : Bool,
              (bernoulliPMF (leaderCandProbNN n c) (leaderCandProbNN_le_one n c) b).toReal *
                (if b = true then (1 : ℝ) else 0)) = μ / (n : ℝ) := by
            rw [Fintype.sum_bool]
            simp [bernoulliPMF_apply, hq_eq]
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact le_of_eq (mul_div_cancel₀ μ hn_pos.ne'))
        (hδ := by norm_num) (hδ₁ := le_rfl)
      have hle_exp : Real.exp (-((1 : ℝ) ^ 2 * μ / 3)) ≤ (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        apply Real.exp_le_exp.mpr
        have hμ3 : (1 : ℝ) ^ 2 * μ / 3 = (((c + 2 : ℕ) : ℝ) + 4) * Real.log n := by
          dsimp only [μ]; rw [coverAlpha_eq]; ring
        rw [hμ3]
        nlinarith
      exact hch.trans hle_exp
    have hunion : ((leaderCandPMF V c).toOuterMeasure (leaderCandGoodEvent V c)ᶜ).toReal ≤
        ((leaderCandPMF V c).toOuterMeasure B₁).toReal +
        ((leaderCandPMF V c).toOuterMeasure B₂).toReal := by
      have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((leaderCandPMF V c).toOuterMeasure.mono hsub)
      have hsubadd := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
        (MeasureTheory.measure_union_le (μ := (leaderCandPMF V c).toOuterMeasure) B₁ B₂)
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hsubadd
      exact hmono.trans hsubadd
    linarith

end LeaderProb

/-! ### Randomized Leader Election Protocol and Section 3 Corollary (`main.tex:416-418`) -/

section LeaderProtocol

/-- Stage 2 of randomized leader election: runs `bfsOnCoverProtocol (4 * κ)` in parallel from all
candidate vertices using `KT1Protocol.multiplexWithTags`, then elects the unique minimum-ID
candidate (`isCand = true ∧ ∀ k ∈ knownTags, myId ≤ k`). -/
noncomputable def leaderMultiplexStage (κ : ℕ) :=
  ((((bfsOnCoverProtocol (4 * κ)).multiplexWithTags.carry Bool).preMap
      fun myId _ (x : CoverOutput × Bool) ↦
        ((if x.2 = true then {myId} else ∅, fun _ ↦ (x.1, true), (x.1, false)), x.2)).postMap
    fun myId _ (out : (Finset ℕ × (ℕ → Option ℕ)) × Bool) ↦
      decide (out.2 = true ∧ ∀ k ∈ out.1.1, myId ≤ k))

/-- Full randomized leader election protocol in `KT1` LOCAL (`main.tex:414-427`):
1. Constructs a `(κ, 2)`-sparse neighborhood cover of depth `≤ 4 * κ` while carrying each vertex's
   candidate coin `isCand : Bool`.
2. Multiplexes `bfsOnCoverProtocol (4 * κ)` from all candidates and elects the minimum-ID
   candidate. -/
noncomputable def randomizedLeaderProtocol (κ : ℕ) :=
  ((coverConstructionProtocol κ 2).carry Bool).seq (coverConstructionRounds κ 2)
    (leaderMultiplexStage κ)

/-- **Section 3 Corollary (`main.tex:416-418`)**:
For every polynomial high-probability exponent `c : ℕ`, there exist universal constants
`C_time, C_msg > 0` such that `randomizedLeaderProtocol` is a distributed randomized Monte Carlo
algorithm in `KT1` LOCAL that, on every finite connected graph `G` (`n ≥ 2`, diameter `≤ D`) with
injective IDs, terminates in at most `C_time * (D * log n + (log n)^3)` rounds and with probability
at least `1 - n ^ (-c)` elects a unique leader (`Cslib.Distributed.LocalGraph.ElectsUniqueLeader`)
using at most `C_msg * n * (log n)^4` messages. -/
theorem cor_randomizedLeader (c : ℕ) :
    ∃ C_time C_msg : ℝ, 0 < C_time ∧ 0 < C_msg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V) (_hconn : G.Connected)
        {id : V → ℕ} (_hid : Function.Injective id)
        (D : ℕ) (_hD : ∀ u v : V, G.dist u v ≤ D),
        let n := Fintype.card V
        let κ := Nat.clog 2 n
        let T := coverConstructionRounds κ 2 + D * bfsPhaseLen (4 * κ)
        (T : ℝ) ≤ C_time * ((D : ℝ) * Real.log n + (Real.log n) ^ 3) ∧
        ((leaderCoinsPMF V κ c).toOuterMeasure
          { coins : (Fin κ → V → Bool) × (V → Bool) |
            let inp : V → (Fin κ → Bool) × Bool := fun v ↦ (fun i ↦ coins.1 i v, coins.2 v)
            let out := (randomizedLeaderProtocol κ).run G id inp T
            Cslib.Distributed.LocalGraph.ElectsUniqueLeader out ∧
            (((randomizedLeaderProtocol κ).totalMessages G id inp T : ℝ) ≤
              C_msg * (n : ℝ) * (Real.log n) ^ 4) }).toReal ≥
          1 - (n : ℝ) ^ (-(c : ℝ)) := by
  have ha_pos : 0 < coverAlpha (c + 2) := coverAlpha_pos (c + 2)
  let C_msg : ℝ := 13000 * (coverAlpha (c + 2)) ^ 2
  refine ⟨2048, C_msg, by norm_num, by positivity, ?_⟩
  intro V _ _ G _ hn hconn id hid D hD n κ T
  have hκ_pos : 1 ≤ κ := by
    have h1 : 1 = Nat.clog 2 2 := by decide
    rw [h1]; exact Nat.clog_mono_right 2 hn
  have hκ_phases : coverPhases κ n = κ := by
    rw [coverPhases_eq]; exact min_self _
  have hκ_le_n : κ ≤ n := hκ_phases ▸ coverPhases_le_n κ n
  have hκ_log : (κ : ℝ) ≤ 4 * Real.log n := clog_two_le_four_mul_log hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log n := by linarith
  have hκ_ge1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ_pos
  have hrpow2 : (n : ℝ) ^ (1 / (κ : ℝ)) ≤ 2 := rpow_inv_clog_two_le_two hn
  refine ⟨?_, ?_⟩
  · have hcov_r : coverConstructionRounds κ 2 ≤ 32 * κ ^ 3 := by
      have := coverConstructionRounds_le κ 2; linarith
    have hT_nat : T ≤ 32 * κ ^ 3 + D * (17 * κ) := by
      dsimp only [T]
      rw [bfsPhaseLen_eq]
      have hmul : D * (4 * (4 * κ) + 1) ≤ D * (17 * κ) := Nat.mul_le_mul_left D (by omega)
      omega
    have hT_real : (T : ℝ) ≤ 32 * (κ : ℝ) ^ 3 + (D : ℝ) * (17 * (κ : ℝ)) := by
      exact_mod_cast hT_nat
    have hκ3 : (κ : ℝ) ^ 3 ≤ 64 * (Real.log n) ^ 3 := by
      have h1 : (κ : ℝ) ^ 3 ≤ (4 * Real.log n) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hκ_log 3
      linarith [show (4 * Real.log n) ^ 3 = 64 * (Real.log n) ^ 3 by ring]
    have hD_term : (D : ℝ) * (17 * (κ : ℝ)) ≤ 68 * ((D : ℝ) * Real.log n) := by
      have : 17 * (κ : ℝ) ≤ 68 * Real.log n := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    nlinarith [pow_nonneg hlog_pos.le 3]
  · let E : Set ((Fin κ → V → Bool) × (V → Bool)) :=
      { coins |
        let inp : V → (Fin κ → Bool) × Bool := fun v ↦ (fun i ↦ coins.1 i v, coins.2 v)
        let out := (randomizedLeaderProtocol κ).run G id inp T
        Cslib.Distributed.LocalGraph.ElectsUniqueLeader out ∧
        (((randomizedLeaderProtocol κ).totalMessages G id inp T : ℝ) ≤
          C_msg * (n : ℝ) * (Real.log n) ^ 4) }
    let G₁ : Set ((Fin κ → V → Bool) × (V → Bool)) :=
      { coins | coins.1 ∈ coverGoodEvent G id κ 2 (c + 2) }
    let G₂ : Set ((Fin κ → V → Bool) × (V → Bool)) :=
      { coins | coins.2 ∈ leaderCandGoodEvent V c }
    have hsub : G₁ ∩ G₂ ⊆ E := by
      rintro ⟨covCoins, cand⟩ ⟨hgood, hcand⟩
      have hspec_cov := coverConstructionProtocol_spec (G := G) hid (by norm_num : 1 ≤ 2) covCoins
      let pairs := coverActivePairs G κ 2 covCoins
      let e : pairs ≃ Fin pairs.card := pairs.equivFin
      let overlapNat := Nat.floor (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n)
      have hdeg_le : ∀ v : V, (coverVertexDegree G id κ 2 covCoins v : ℝ) ≤
          8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n := by
        intro v
        have h1 : (coverVertexDegree G id κ 2 covCoins v : ℝ) ≤
            4 * coverAlpha (c + 2) * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n :=
          coverVertexDegree_le_of_goodEvent_of_eq G id hκ_pos hn hκ_phases hgood v
        have hmul : 4 * coverAlpha (c + 2) * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n ≤
            4 * coverAlpha (c + 2) * (κ : ℝ) * 2 * Real.log n := by
          have : 0 ≤ 4 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n := by positivity
          nlinarith
        linarith
      let cov : SparseNeighborhoodCover G κ 2 (4 * κ) overlapNat :=
        { numClusters := pairs.card
          cluster := fun idx ↦
            coverClusterTree G id κ 2 covCoins (e.symm idx).1.1 (e.symm idx).1.2
          depth_le := fun idx ↦ by
            rw [coverClusterTree_depth]
            have := coverRadius_le κ 2 (e.symm idx).1.1.val
            omega
          overlap_le := fun v ↦ by
            have hcard_eq : (Finset.univ.filter fun idx : Fin pairs.card ↦
                v ∈ (coverClusterTree G id κ 2 covCoins (e.symm idx).1.1
                  (e.symm idx).1.2).verts).card = coverVertexDegree G id κ 2 covCoins v := by
              let S_v := pairs.filter fun q ↦
                v ∈ (coverClusterTree G id κ 2 covCoins q.1 q.2).verts
              have h1 : (Finset.univ.filter fun idx : Fin pairs.card ↦
                  v ∈ (coverClusterTree G id κ 2 covCoins (e.symm idx).1.1
                    (e.symm idx).1.2).verts).card = S_v.card := by
                refine Finset.card_bij (fun idx _ ↦ (e.symm idx).1)
                  (fun idx hidx ↦
                    Finset.mem_filter.mpr ⟨(e.symm idx).2, (Finset.mem_filter.mp hidx).2⟩)
                  (fun a _ b _ h ↦ e.symm.injective (Subtype.ext h))
                  (fun q hq ↦ ⟨e ⟨q, (Finset.mem_filter.mp hq).1⟩,
                    Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩,
                    by simp⟩)
              rw [h1]
              have hS : S_v = Finset.univ.biUnion fun i : Fin κ ↦
                  ((coverPhaseSources G κ 2 covCoins i).filter fun s ↦
                    v ∈ (coverClusterTree G id κ 2 covCoins i s).verts).image fun s ↦ (i, s) := by
                ext ⟨i, s⟩
                simp only [S_v, pairs, coverActivePairs_eq, Finset.mem_filter, Finset.mem_biUnion,
                  Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨j, s', hs', rfl, rfl⟩, hv⟩
                  exact ⟨j, s', ⟨hs', hv⟩, rfl, rfl⟩
                · rintro ⟨j, s', ⟨hs', hv⟩, rfl, rfl⟩
                  exact ⟨⟨j, s', hs', rfl, rfl⟩, hv⟩
              rw [hS, Finset.card_biUnion]
              · rw [coverVertexDegree_eq]
                exact Finset.sum_congr rfl fun i _ ↦
                  Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2
              · intro i _ j _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro q hqi hqj
                rcases Finset.mem_image.mp hqi with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hqj with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm
            rw [hcard_eq]
            exact Nat.le_floor (hdeg_le v)
          covers_ball := fun v ↦ by
            have hlt : κ - 1 < κ := by omega
            have hlast : ∀ u : V, covCoins ⟨κ - 1, hlt⟩ u = true :=
              coverGoodEvent_last hgood ⟨κ - 1, hlt⟩ (by dsimp only; omega)
            obtain ⟨i, s, hsS, hball⟩ := cover_covers_ball G id hκ_pos hlast v
            have hmem : (i, s) ∈ pairs := by
              rw [show pairs = _ from coverActivePairs_eq G κ 2 covCoins]
              exact Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
            exact ⟨e ⟨(i, s), hmem⟩, by simpa using hball⟩ }
      let tagOf : Fin cov.numClusters → ℕ :=
        fun j ↦ Nat.pair (e.symm j).1.1.val (id (e.symm j).1.2)
      have htagInj : Function.Injective tagOf := fun a b hab ↦ by
        have hp := Nat.pair_eq_pair.mp hab
        exact e.symm.injective (Subtype.ext (Prod.ext (Fin.ext hp.1) (hid hp.2)))
      let covOut : V → CoverOutput :=
        (coverConstructionProtocol κ 2).run G id (fun v i ↦ covCoins i v)
          (coverConstructionRounds κ 2)
      have hcov1 : ∀ u : V,
          (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf := by
        intro u
        rw [(hspec_cov.1 u).1]
        ext tag
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨i, s, ⟨hsS, huC⟩, rfl⟩
          have hmem : (i, s) ∈ pairs := by
            rw [show pairs = _ from coverActivePairs_eq G κ 2 covCoins]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s, hsS, rfl⟩⟩
          exact ⟨e ⟨(i, s), hmem⟩, by simpa [cov, e] using huC, by simp [tagOf, e]⟩
        · rintro ⟨j, huj, rfl⟩
          have hjmem : (e.symm j).1 ∈ Finset.univ.biUnion fun i : Fin κ ↦
              (coverPhaseSources G κ 2 covCoins i).image fun s ↦ (i, s) :=
            coverActivePairs_eq G κ 2 covCoins ▸ (e.symm j).2
          rcases Finset.mem_biUnion.mp hjmem with ⟨i, _, himg⟩
          rcases Finset.mem_image.mp himg with ⟨s, hsS, heq⟩
          have h1 : (e.symm j).1.1 = i := (congrArg Prod.fst heq).symm
          have h2 : (e.symm j).1.2 = s := (congrArg Prod.snd heq).symm
          exact ⟨i, s, ⟨hsS, by simpa [cov, h1, h2] using huj⟩,
            by dsimp only [tagOf]; rw [h1, h2]⟩
      have hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
          (covOut u).2 (tagOf j) = (cov.cluster j).localView id u := by
        intro u j
        have hjmem : (e.symm j).1 ∈ Finset.univ.biUnion fun i : Fin κ ↦
            (coverPhaseSources G κ 2 covCoins i).image fun s ↦ (i, s) :=
          coverActivePairs_eq G κ 2 covCoins ▸ (e.symm j).2
        rcases Finset.mem_biUnion.mp hjmem with ⟨i, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨s, hsS, heq⟩
        have h1 : (e.symm j).1.1 = i := (congrArg Prod.fst heq).symm
        have h2 : (e.symm j).1.2 = s := (congrArg Prod.snd heq).symm
        dsimp only [tagOf, cov]
        rw [h1, h2]
        exact (hspec_cov.1 u).2 i s hsS
      let inp : V → (Fin κ → Bool) × Bool := fun v ↦ (fun i ↦ covCoins i v, cand v)
      let T₂ := D * bfsPhaseLen (4 * κ)
      let xMux : V → Finset ℕ × (ℕ → CoverOutput × Bool) × (CoverOutput × Bool) :=
        fun v ↦ (if cand v = true then {id v} else ∅, fun _ ↦ (covOut v, true), (covOut v, false))
      have hstage1_run : ((coverConstructionProtocol κ 2).carry Bool).run G id inp
          (coverConstructionRounds κ 2) = fun v ↦ (covOut v, cand v) := by
        funext v; rw [KT1Protocol.carry_run]
      have hpass : ∀ v : V, (bfsOnCoverProtocol (4 * κ)).IsPassive (xMux v).2.2 :=
        fun v ↦ (bfsOnCoverProtocol_isPassive (4 * κ) (covOut v)).1
      let K : Finset V := Finset.univ.filter fun v : V ↦ cand v = true
      have hK_ne : K.Nonempty := by
        rcases hcand.1 with ⟨v, hv⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      have hx_sub : ∀ v : V, (xMux v).1 ⊆ K.image id := by
        intro v k hk
        dsimp only [xMux] at hk
        split_ifs at hk with hcv
        · rw [Finset.mem_singleton] at hk; subst hk
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩, rfl⟩
        · simp at hk
      have htag_inp : ∀ s ∈ K,
          (fun v : V ↦ if id s ∈ (xMux v).1 then (xMux v).2.1 (id s) else (xMux v).2.2) =
            fun v : V ↦ (covOut v, decide (v = s)) := by
        intro s hs
        have hcs : cand s = true := (Finset.mem_filter.mp hs).2
        funext v
        dsimp only [xMux]
        by_cases hvs : v = s
        · subst hvs; simp [hcs]
        · have hne : id s ≠ id v := fun h ↦ hvs (hid h).symm
          by_cases hcv : cand v = true <;> simp [hcv, hvs, hne]
      -- Every vertex `u` discovers the exact candidate ID set `K.image id`:
      have hknown_eq : ∀ u : V,
          ((bfsOnCoverProtocol (4 * κ)).multiplexWithTags.run G id xMux T₂ u).1 = K.image id := by
        intro u
        apply Finset.Subset.antisymm
        · exact (bfsOnCoverProtocol (4 * κ)).multiplexWithTags_knownTags_subset
            G id xMux (K.image id) hx_sub T₂ u
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
          by_cases hus : u = s
          · subst hus
            have hcs : cand u = true := (Finset.mem_filter.mp hs).2
            exact (bfsOnCoverProtocol (4 * κ)).multiplexWithTags_initTags_subset G id xMux T₂ u
              (by simp [xMux, hcs])
          · have hbfs := bfsOnCoverProtocol_spec cov tagOf htagInj covOut hcov1 hcov2 hid hconn s
              (hD s)
            apply (bfsOnCoverProtocol (4 * κ)).multiplexWithTags_mem_knownTags_of_output_ne
              G id xMux hpass T₂ u (id s)
            rw [htag_inp s hs, (bfsOnCoverProtocol_isPassive (4 * κ) (covOut u)).2]
            intro hnone
            have hsome := hbfs.2.1 u hus
            rw [hnone] at hsome
            cases hsome
      have hout_eq : ∀ u : V,
          (randomizedLeaderProtocol κ).run G id inp T u =
            decide (cand u = true ∧ ∀ k ∈ K.image id, id u ≤ k) := by
        intro u
        dsimp only [randomizedLeaderProtocol, leaderMultiplexStage, T]
        rw [KT1Protocol.seq_run, hstage1_run, KT1Protocol.postMap_run, KT1Protocol.preMap_run,
          KT1Protocol.carry_run]
        dsimp only
        rw [show ((bfsOnCoverProtocol (4 * κ)).multiplexWithTags.run G id
            (fun v ↦ (if cand v = true then {id v} else ∅,
              fun _ ↦ (covOut v, true), (covOut v, false))) T₂ u).1 = K.image id from hknown_eq u]
      -- Unique leader: the minimum-ID element of `K`!
      have helect : Cslib.Distributed.LocalGraph.ElectsUniqueLeader
          ((randomizedLeaderProtocol κ).run G id inp T) := by
        obtain ⟨u₀, hu₀K, hu₀_min⟩ := Finset.exists_min_image K id hK_ne
        refine ⟨u₀, ?_, ?_⟩
        · dsimp only
          rw [hout_eq u₀, decide_eq_true_eq]
          refine ⟨(Finset.mem_filter.mp hu₀K).2, fun k hk ↦ ?_⟩
          rcases Finset.mem_image.mp hk with ⟨w, hwK, rfl⟩
          exact hu₀_min w hwK
        · intro u hu
          rw [hout_eq u, decide_eq_true_eq] at hu
          have huK : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩
          have h1 : id u ≤ id u₀ := hu.2 (id u₀) (Finset.mem_image.mpr ⟨u₀, hu₀K, rfl⟩)
          have h2 : id u₀ ≤ id u := hu₀_min u huK
          exact hid (le_antisymm h1 h2)
      refine ⟨helect, ?_⟩
      -- Total message complexity ≤ C_msg * n * (log n)^4:
      have hmsg_split : (randomizedLeaderProtocol κ).totalMessages G id inp T =
          (coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ covCoins i v)
            (coverConstructionRounds κ 2) +
          (bfsOnCoverProtocol (4 * κ)).multiplexWithTags.totalMessages G id xMux T₂ := by
        dsimp only [randomizedLeaderProtocol, leaderMultiplexStage, T]
        rw [KT1Protocol.seq_totalMessages, KT1Protocol.carry_totalMessages, hstage1_run,
          KT1Protocol.postMap_totalMessages, KT1Protocol.preMap_totalMessages,
          KT1Protocol.carry_totalMessages]
      rw [hmsg_split]
      have hcov_msg_nat :
          (coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ covCoins i v)
            (coverConstructionRounds κ 2) ≤
            12 * κ * ∑ v : V, coverVertexDegree G id κ 2 covCoins v := by
        refine hspec_cov.2.trans ?_
        rw [← sum_coverClusterTree_card_eq_sum_vertexDegree G id κ 2 covCoins, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hr : coverRadius κ 2 i.val ≤ 4 * κ := by
          have := coverRadius_le κ 2 i.val; omega
        have h2r : 2 * (coverRadius κ 2 i.val + 1) ≤ 12 * κ := by omega
        have : 2 * (coverClusterTree G id κ 2 covCoins i s).verts.card *
            (coverRadius κ 2 i.val + 1) =
            2 * (coverRadius κ 2 i.val + 1) *
              (coverClusterTree G id κ 2 covCoins i s).verts.card := by
          ring
        rw [this]
        exact Nat.mul_le_mul_right _ h2r
      have hcov_msg_real :
          ((coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ covCoins i v)
            (coverConstructionRounds κ 2) : ℝ) ≤
            96 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by
        have h1 : ((coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ covCoins i v)
            (coverConstructionRounds κ 2) : ℝ) ≤
            12 * (κ : ℝ) * ∑ v : V, (coverVertexDegree G id κ 2 covCoins v : ℝ) := by
          exact_mod_cast hcov_msg_nat
        have hsum : (∑ v : V, (coverVertexDegree G id κ 2 covCoins v : ℝ)) ≤
            (n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n) := by
          calc
            ∑ v : V, (coverVertexDegree G id κ 2 covCoins v : ℝ)
                ≤ ∑ _v : V, (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n) :=
                  Finset.sum_le_sum fun v _ ↦ hdeg_le v
            _ = (n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          ((coverConstructionProtocol κ 2).totalMessages G id (fun v i ↦ covCoins i v)
              (coverConstructionRounds κ 2) : ℝ)
              ≤ 12 * (κ : ℝ) * ((n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n)) :=
                h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
          _ = 96 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by ring
      have hmux_nat :
          (bfsOnCoverProtocol (4 * κ)).multiplexWithTags.totalMessages G id xMux T₂ ≤
            K.card * (n + 4 * (2 * (4 * κ) + 1) * n * overlapNat) := by
        refine ((bfsOnCoverProtocol (4 * κ)).multiplexWithTags_totalMessages_le
          G id xMux hpass (K.image id) hx_sub T₂).trans ?_
        calc
          ∑ k ∈ K.image id, (bfsOnCoverProtocol (4 * κ)).totalMessages G id
              (fun v ↦ if k ∈ (xMux v).1 then (xMux v).2.1 k else (xMux v).2.2) T₂
              ≤ ∑ _k ∈ K.image id, (n + 4 * (2 * (4 * κ) + 1) * n * overlapNat) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
                rw [htag_inp s hs]
                exact (bfsOnCoverProtocol_spec cov tagOf htagInj covOut hcov1 hcov2 hid hconn s
                  (hD s)).2.2
          _ = (K.image id).card * (n + 4 * (2 * (4 * κ) + 1) * n * overlapNat) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = K.card * (n + 4 * (2 * (4 * κ) + 1) * n * overlapNat) := by
                rw [Finset.card_image_of_injective _ hid]
      have hκ2 : (κ : ℝ) ^ 2 ≤ 16 * (Real.log n) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hκ_log 2
        linarith [show (4 * Real.log n) ^ 2 = 16 * (Real.log n) ^ 2 by ring]
      have hca_ge1 : (1 : ℝ) ≤ coverAlpha (c + 2) := by
        linarith [coverAlpha_ge_twelve (c + 2)]
      have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log n := by linarith
      have h1_le_log3 : (1 : ℝ) ≤ 8 * (Real.log n) ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ (Real.log n) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
        linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      have hper_bfs : ((n + 4 * (2 * (4 * κ) + 1) * n * overlapNat : ℕ) : ℝ) ≤
          4620 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3 := by
        push_cast
        have hov : (overlapNat : ℝ) ≤ 8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n :=
          Nat.floor_le (by positivity)
        have h9 : 2 * (4 * (κ : ℝ)) + 1 ≤ 9 * (κ : ℝ) := by linarith
        have hterm1 : 4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) * (overlapNat : ℝ) ≤
            288 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n := by
          have h1 : 4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) * (overlapNat : ℝ) ≤
              4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) *
                (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n) :=
            mul_le_mul_of_nonneg_left hov (by positivity)
          have h2 : 4 * (2 * (4 * (κ : ℝ)) + 1) *
              ((n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n)) ≤
              4 * (9 * (κ : ℝ)) *
                ((n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [show 4 * (2 * (4 * (κ : ℝ)) + 1) * (n : ℝ) *
              (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n) =
              4 * (2 * (4 * (κ : ℝ)) + 1) *
                ((n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n)) by ring,
            show 4 * (9 * (κ : ℝ)) *
              ((n : ℝ) * (8 * coverAlpha (c + 2) * (κ : ℝ) * Real.log n)) =
              288 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n by ring]
        have hterm2 : 288 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n ≤
            4608 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3 := by
          have hmul := mul_le_mul_of_nonneg_left hκ2
            (show 0 ≤ 288 * coverAlpha (c + 2) * (n : ℝ) * Real.log n by positivity)
          linarith
        have hterm_n : (n : ℝ) ≤ 8 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3 := by
          have h1 : (n : ℝ) * 1 ≤ (n : ℝ) * (8 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left h1_le_log3 (Nat.cast_nonneg n)
          have h2 : 8 * (n : ℝ) * (Real.log n) ^ 3 * 1 ≤
              8 * (n : ℝ) * (Real.log n) ^ 3 * coverAlpha (c + 2) :=
            mul_le_mul_of_nonneg_left hca_ge1 (by positivity)
          linarith
        linarith
      have hmux_real :
          ((bfsOnCoverProtocol (4 * κ)).multiplexWithTags.totalMessages G id xMux T₂ : ℝ) ≤
            9240 * (coverAlpha (c + 2)) ^ 2 * (n : ℝ) * (Real.log n) ^ 4 := by
        have h1 : ((bfsOnCoverProtocol (4 * κ)).multiplexWithTags.totalMessages G id xMux T₂ : ℝ) ≤
            (K.card : ℝ) * ((n + 4 * (2 * (4 * κ) + 1) * n * overlapNat : ℕ) : ℝ) := by
          exact_mod_cast hmux_nat
        have h2 : (K.card : ℝ) * ((n + 4 * (2 * (4 * κ) + 1) * n * overlapNat : ℕ) : ℝ) ≤
            (2 * coverAlpha (c + 2) * Real.log n) *
              (4620 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3) :=
          mul_le_mul hcand.2 hper_bfs (by positivity) (by positivity)
        have h3 : (2 * coverAlpha (c + 2) * Real.log n) *
            (4620 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3) =
            9240 * (coverAlpha (c + 2)) ^ 2 * (n : ℝ) * (Real.log n) ^ 4 := by ring
        linarith
      have hcov_log4 :
          96 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n ≤
            3072 * (coverAlpha (c + 2)) ^ 2 * (n : ℝ) * (Real.log n) ^ 4 := by
        have h1 : 96 * coverAlpha (c + 2) * (n : ℝ) * (κ : ℝ) ^ 2 * Real.log n ≤
            1536 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3 := by
          have hmul := mul_le_mul_of_nonneg_left hκ2
            (show 0 ≤ 96 * coverAlpha (c + 2) * (n : ℝ) * Real.log n by positivity)
          linarith
        have h2 : 1536 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3 * 1 ≤
            1536 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 3 * (2 * Real.log n) :=
          mul_le_mul_of_nonneg_left h1_le_2log (by positivity)
        have h3 : 3072 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 4 * 1 ≤
            3072 * coverAlpha (c + 2) * (n : ℝ) * (Real.log n) ^ 4 * coverAlpha (c + 2) :=
          mul_le_mul_of_nonneg_left hca_ge1 (by positivity)
        linarith
      push_cast
      dsimp only [C_msg]
      linarith
    -- Union bound: `Pr[Eᶜ] ≤ Pr[G₁ᶜ] + Pr[G₂ᶜ] ≤ 3 * n^(-(c + 2)) ≤ n^(-c)`:
    have hcompl_sub : Eᶜ ⊆ G₁ᶜ ∪ G₂ᶜ := by
      rw [← Set.compl_inter]
      exact Set.compl_subset_compl.mpr hsub
    have hf1 : ((leaderCoinsPMF V κ c).toOuterMeasure G₁ᶜ).toReal ≤
        (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
      unfold leaderCoinsPMF
      have heq : G₁ᶜ = { ab : (Fin κ → V → Bool) × (V → Bool) |
          ab.1 ∈ (coverGoodEvent G id κ 2 (c + 2))ᶜ } := rfl
      rw [heq, prodPMF_toOuterMeasure_fst]
      exact cover_whp_goodEvent G id hn hκ_le_n
    have hf2 : ((leaderCoinsPMF V κ c).toOuterMeasure G₂ᶜ).toReal ≤
        2 * (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) := by
      unfold leaderCoinsPMF
      have heq : G₂ᶜ = { ab : (Fin κ → V → Bool) × (V → Bool) |
          ab.2 ∈ (leaderCandGoodEvent V c)ᶜ } := rfl
      rw [heq, prodPMF_toOuterMeasure_snd]
      exact leaderCand_whp_goodEvent hn
    have hfail : ((leaderCoinsPMF V κ c).toOuterMeasure Eᶜ).toReal ≤ (n : ℝ) ^ (-(c : ℝ)) := by
      have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((leaderCoinsPMF V κ c).toOuterMeasure.mono hcompl_sub)
      have hsubadd := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
        (MeasureTheory.measure_union_le (μ := (leaderCoinsPMF V κ c).toOuterMeasure) G₁ᶜ G₂ᶜ)
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hsubadd
      have h3le : 3 * (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (-(c : ℝ)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hsplit : (n : ℝ) ^ (-((c + 2 : ℕ) : ℝ)) =
            (n : ℝ) ^ (-(c : ℝ)) * (n : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; push_cast; ring
        have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have : (2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 2
          linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
        have hinv : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
          rw [Real.rpow_neg hn_pos.le, one_div]
          exact inv_anti₀ (by norm_num) hn2
        rw [hsplit]
        have hnc_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(c : ℝ)) := Real.rpow_nonneg hn_pos.le _
        nlinarith
      exact hmono.trans (hsubadd.trans (by linarith))
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (leaderCoinsPMF V κ c) E
    linarith

end LeaderProtocol

end Papers.arxiv_2411_07011

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2404_06293.Defs
public import Papers.arxiv_2404_06293.ProphetHardness
public import Papers.arxiv_2404_06293.SecretaryCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secretary Model: 2e-Approximation Algorithm and Single-Crossing Corollary

Algorithm 3 (`algo:secretary_farsighted_algo`), the finite-`n` guarantee of Theorem 4
(`thm:secretary_farsighted_algo`), and Corollary 2 (`cor:secretary_SC`) with counterexamples to its
literal `i > t` and weak-`≥` payment formulas and its repaired EPIC proof from Sections 4.1–4.2 of
Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser, *Optimal Stopping with Interdependent
Values* (`arXiv:2404.06293`). The dummy-agent limit yielding an exact non-asymptotic
`2e`-approximation for every `n ≥ 1` lives in `SecretaryDummy.lean`.

## Main definitions

- `secretaryBest`, `secretaryAlgoStoppingTime`, `secretaryAlgoWelfare`,
  `secretaryAlgoExpectedWelfare`, `secretaryAlgoCutoff`: Algorithm 3
  (`algo:secretary_farsighted_algo`, `main.tex:526-534`).
- `alphaSeq`: expected partial value `α_m = E[f(A_m) | a⋆ ∈ A_m]` (`main.tex:572`).
- `secretaryAlgoStrictRule`: deterministic online allocation rule of Algorithm 3
  (`main.tex:527-531`) for fixed arrival ordering.

## Main results

- `secretaryAlgo_alpha_sum_bound`: exact lower bound
  `(k / n) * ∑_{m=k+1}^n α_m / (m - 1) ≤ E[ALG]` (`main.tex:575`), shared with Appendix A.
- `secretaryAlgo_finite_bound`: finite-`n` guarantee of Theorem 4 (`main.tex:538-606`),
  `(1 / (2e) - 9 / n) * OPT ≤ E[ALG_myopic]`.
- `cor_secretary_SC_literal_gt_counterexample` and `cor_secretary_SC_weak_ge_counterexample`:
  disproofs of the literal `i > t` and weak-`≥` payment formulas of Corollary 2
  (`main.tex:615-624`).
- `secretaryAlgo_epic_of_singleCrossing`: repaired Corollary 2 showing Algorithm 3 with its
  critical payment (`i < t`, strict `>`) is EPIC, IR, and (in myopic mode) prompt under single
  crossing.
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-! ### Algorithm 3 and the `α_m` sequence -/

/-- The `best(S) = argmax_{a ∈ S} v_a(s_S)` selector of Algorithm 3 (`main.tex:555`), breaking
ties consistently by agent identity. -/
public noncomputable def secretaryBest {n : ℕ} (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  bestBy (fun a ↦ v a (restrictSignal s S)) S hS

/-- Stopping time of Algorithm 3 (`algo:secretary_farsighted_algo`, `main.tex:526-534`) with
sampling-phase cutoff `k`. -/
public noncomputable def secretaryAlgoStoppingTime {n : ℕ} (k : ℕ) (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (σ : Equiv.Perm (Fin n)) : Option (Fin n) :=
  bestStoppingTime k (secretaryBest v s) σ

/-- Realized welfare (myopic or farsighted) of Algorithm 3 with cutoff `k` under arrival order
`σ` (`main.tex:564`). -/
public noncomputable def secretaryAlgoWelfare {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ≥0 :=
  match secretaryAlgoStoppingTime k v s σ with
  | none => 0
  | some t =>
    match mode with
    | .myopic => v (σ t) (restrictSignal s (arrivedSet σ t))
    | .farsighted => v (σ t) s

/-- Expected welfare of Algorithm 3 with cutoff `k` over uniformly random arrival orderings. -/
public noncomputable def secretaryAlgoExpectedWelfare {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) : ℝ :=
  uniformPermExpect fun σ ↦ (secretaryAlgoWelfare mode k v s σ : ℝ)

/-- Standard cutoff `⌊n / e⌋` of Algorithm 3 (`main.tex:529,553`). -/
public noncomputable def secretaryAlgoCutoff (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / Real.exp 1⌋₊

/-- Explicit definition lemma for `secretaryBest`. -/
public theorem secretaryBest_eq {n : ℕ} (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    secretaryBest v s S hS = bestBy (fun a ↦ v a (restrictSignal s S)) S hS := by
  rfl

/-- Explicit definition lemma for `secretaryAlgoStoppingTime`. -/
public theorem secretaryAlgoStoppingTime_eq {n : ℕ} (k : ℕ) (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (σ : Equiv.Perm (Fin n)) :
    secretaryAlgoStoppingTime k v s σ = bestStoppingTime k (secretaryBest v s) σ := by
  rfl

/-- Explicit definition lemma for `secretaryAlgoWelfare`. -/
public theorem secretaryAlgoWelfare_eq {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (σ : Equiv.Perm (Fin n)) :
    secretaryAlgoWelfare mode k v s σ =
      match secretaryAlgoStoppingTime k v s σ with
      | none => 0
      | some t =>
        match mode with
        | .myopic => v (σ t) (restrictSignal s (arrivedSet σ t))
        | .farsighted => v (σ t) s := by
  rfl

/-- Explicit definition lemma for `secretaryAlgoExpectedWelfare`. -/
public theorem secretaryAlgoExpectedWelfare_eq {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    secretaryAlgoExpectedWelfare mode k v s =
      uniformPermExpect fun σ ↦ (secretaryAlgoWelfare mode k v s σ : ℝ) := by
  rfl

/-- Explicit definition lemma for `secretaryAlgoCutoff`. -/
public theorem secretaryAlgoCutoff_eq (n : ℕ) :
    secretaryAlgoCutoff n = ⌊(n : ℝ) / Real.exp 1⌋₊ := by
  rfl

/-- Expected welfare of Algorithm 3 is always nonnegative. -/
public theorem secretaryAlgoExpectedWelfare_nonneg {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    0 ≤ secretaryAlgoExpectedWelfare mode k v s := by
  exact uniformEquivExpect_nonneg fun _ ↦ NNReal.coe_nonneg _

/-- For monotone valuations, farsighted expected welfare dominates myopic expected welfare
(`main.tex:470`). -/
public theorem secretaryAlgoExpectedWelfare_myopic_le_farsighted {n : ℕ} (k : ℕ)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a)) (s : SignalProfile (Fin n)) :
    secretaryAlgoExpectedWelfare .myopic k v s ≤
      secretaryAlgoExpectedWelfare .farsighted k v s := by
  refine uniformEquivExpect_mono fun σ ↦ ?_
  unfold secretaryAlgoWelfare
  cases secretaryAlgoStoppingTime k v s σ with
  | none => exact le_rfl
  | some t => exact NNReal.coe_le_coe.mpr (hmono (σ t) (restrictSignal_le s _))

/-- Expected partial value `α_m = E[v_{a⋆}(s_{A_m}) | a⋆ ∈ A_m]` over uniform `(m - 1)`-subsets
`X ⊆ [n] \ {a⋆}` (`main.tex:572,577`). -/
public noncomputable def alphaSeq {n : ℕ} (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (aStar : Fin n) (m : ℕ) : ℝ :=
  uniformSubsetExpect (Finset.univ.erase aStar) (m - 1)
    fun X ↦ (v aStar (restrictSignal s (insert aStar X)) : ℝ)

/-- Explicit definition lemma for `alphaSeq`. -/
public theorem alphaSeq_eq {n : ℕ} (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (aStar : Fin n) (m : ℕ) :
    alphaSeq v s aStar m =
      uniformSubsetExpect (Finset.univ.erase aStar) (m - 1)
        fun X ↦ (v aStar (restrictSignal s (insert aStar X)) : ℝ) := by
  rfl

/-- `alphaSeq` is always nonnegative. -/
public theorem alphaSeq_nonneg {n : ℕ} (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) (aStar : Fin n) (m : ℕ) :
    0 ≤ alphaSeq v s aStar m :=
  uniformSubsetExpect_nonneg _ _ fun _ _ ↦ NNReal.coe_nonneg _

/-- Core lower bound shared by Theorems 4 and 6 (`main.tex:575,797`): for `1 ≤ k ≤ n` and any
target agent `aStar : Fin n`,
`(k / n) * ∑_{m = k + 1}^n α_m / (m - 1) ≤ E[ALG_myopic(k)]`. -/
public theorem secretaryAlgo_alpha_sum_bound {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (aStar : Fin n) :
    ((k : ℝ) / (n : ℝ)) *
        ∑ m ∈ Finset.Icc (k + 1) n, alphaSeq v s aStar m / ((m - 1 : ℕ) : ℝ) ≤
      secretaryAlgoExpectedWelfare .myopic k v s := by
  classical
  have hbest_mem : ∀ S hS, secretaryBest v s S hS ∈ S := fun S hS ↦ bestBy_mem _ S hS
  -- Expand realized myopic welfare as a sum over `t : Fin n` with `k ≤ t.val` and `aStar ∈ A_t`.
  have hpoint : ∀ σ : Equiv.Perm (Fin n),
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ k ≤ t.val),
        (if secretaryAlgoStoppingTime k v s σ = some t then
          if aStar ∈ arrivedSet σ t then (v aStar (restrictSignal s (arrivedSet σ t)) : ℝ) else 0
        else 0) ≤
      (secretaryAlgoWelfare .myopic k v s σ : ℝ) := by
    intro σ
    unfold secretaryAlgoWelfare
    cases hT : secretaryAlgoStoppingTime k v s σ with
    | none => simp
    | some t₀ =>
      by_cases hkt₀ : k ≤ t₀.val
      · rw [Finset.sum_eq_single t₀]
        · simp only [↓reduceIte]
          split_ifs with ha
          · have hbest_eq :
                σ t₀ = secretaryBest v s (arrivedSet σ t₀) (arrivedSet_nonempty σ t₀) :=
              ((bestStoppingTime_eq_some_iff k (secretaryBest v s) σ t₀).mp hT).1.2
            unfold secretaryBest at hbest_eq
            have hle := le_score_bestBy (fun a ↦ v a (restrictSignal s (arrivedSet σ t₀)))
              (arrivedSet_nonempty σ t₀) ha
            rw [← hbest_eq] at hle
            exact NNReal.coe_le_coe.mpr hle
          · exact NNReal.coe_nonneg _
        · intro b _ hb; simp [hb.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hkt₀⟩) hnot
      · exfalso
        exact hkt₀ ((bestStoppingTime_eq_some_iff k (secretaryBest v s) σ t₀).mp hT).1.1
  have hstep1 :
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ k ≤ t.val),
        uniformPermExpect (fun σ ↦
          if secretaryAlgoStoppingTime k v s σ = some t then
            if aStar ∈ arrivedSet σ t then (v aStar (restrictSignal s (arrivedSet σ t)) : ℝ) else 0
          else 0) ≤
      secretaryAlgoExpectedWelfare .myopic k v s := by
    rw [← uniformEquivExpect_sum]
    exact uniformEquivExpect_mono hpoint
  -- Evaluate each summand using Lemma 3, `uniformEquivExpect_arrivedSet`, and `aStar` conditioning.
  have heval : ∀ t : Fin n, t ∈ Finset.univ.filter (fun t : Fin n ↦ k ≤ t.val) →
      uniformPermExpect (fun σ ↦
        if secretaryAlgoStoppingTime k v s σ = some t then
          if aStar ∈ arrivedSet σ t then (v aStar (restrictSignal s (arrivedSet σ t)) : ℝ) else 0
        else 0) =
      ((k : ℝ) / (n : ℝ)) * (alphaSeq v s aStar (t.val + 1) / (t.val : ℝ)) := by
    intro t ht
    have hkt : k ≤ t.val := (Finset.mem_filter.mp ht).2
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    let g : Finset (Fin n) → ℝ :=
      fun S ↦ if aStar ∈ S then (v aStar (restrictSignal s S) : ℝ) else 0
    have h1 := secretaryStopping_expect_mul hcard hk (secretaryBest v s) hbest_mem hkt g
    have h2 := uniformEquivExpect_arrivedSet hcard t g
    have h3 := uniformSubsetExpect_filter_mem (U := (Finset.univ : Finset (Fin n)))
      (Finset.mem_univ aStar) (show 1 ≤ t.val + 1 by omega)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      (fun S ↦ (v aStar (restrictSignal s S) : ℝ))
    change uniformEquivExpect (fun σ : Fin n ≃ Fin n ↦
        if bestStoppingTime k (secretaryBest v s) σ = some t then g (arrivedSet σ t) else 0) = _
    rw [h1, h2, h3]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have halpha : uniformSubsetExpect (Finset.univ.erase aStar) t.val
        (fun X ↦ (v aStar (restrictSignal s (insert aStar X)) : ℝ)) =
        alphaSeq v s aStar (t.val + 1) := by
      simp [alphaSeq]
    rw [halpha]
    have ht1 : (0 : ℝ) < ((t.val + 1 : ℕ) : ℝ) := by positivity
    have ht0 : (0 : ℝ) < (t.val : ℝ) := by exact_mod_cast (hk.trans hkt)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    field_simp
  -- Reindex `t ∈ Fin n` with `k ≤ t.val` to `m = t.val + 1 ∈ Icc (k + 1) n`.
  have hsum_eq :
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ k ≤ t.val),
        ((k : ℝ) / (n : ℝ)) * (alphaSeq v s aStar (t.val + 1) / (t.val : ℝ)) =
      ((k : ℝ) / (n : ℝ)) *
        ∑ m ∈ Finset.Icc (k + 1) n, alphaSeq v s aStar m / ((m - 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ t.val + 1) ?_ ?_ ?_ ?_
    · intro t ht
      have hkt : k ≤ t.val := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t₁ _ t₂ _ h
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      dsimp; omega
    · intro t _
      simp
  rw [← hsum_eq, ← Finset.sum_congr rfl heval]
  exact hstep1

/-- Monotonicity of `alphaSeq` (`main.tex:577`): if `v aStar` is monotone and `1 ≤ m₁ ≤ m₂ ≤ n`,
then `α_{m₁} ≤ α_{m₂}`. -/
public theorem alphaSeq_mono {n : ℕ} {v : Fin n → Valuation (Fin n)} (aStar : Fin n)
    (hmono : Monotone (v aStar)) (s : SignalProfile (Fin n)) {m₁ m₂ : ℕ}
    (h1 : 1 ≤ m₁) (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ n) :
    alphaSeq v s aStar m₁ ≤ alphaSeq v s aStar m₂ := by
  classical
  -- Step-by-step `α_m ≤ α_{m+1}` via double counting pairs `(X, Y)` with `X ⊆ Y`, `|Y| = |X| + 1`.
  suffices hstep : ∀ m : ℕ, 1 ≤ m → m < n → alphaSeq v s aStar m ≤ alphaSeq v s aStar (m + 1) by
    induction m₂, h12 using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      exact (ih (by omega)).trans (hstep m (h1.trans hm) (by omega))
  intro m hm1 hmn
  unfold alphaSeq
  rw [uniformSubsetExpect_eq, uniformSubsetExpect_eq]
  set U := (Finset.univ : Finset (Fin n)).erase aStar
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin]
  set r := m - 1
  have hr : r + 1 ≤ U.card := by omega
  have hm_eq : m + 1 - 1 = r + 1 := by omega
  rw [hm_eq]
  let f : Finset (Fin n) → ℝ := fun X ↦ (v aStar (restrictSignal s (insert aStar X)) : ℝ)
  -- Double count pairs `(X, a)` with `X ∈ U.powersetCard r` and `a ∈ U \ X`.
  have hlhs :
      ((U.card - r : ℕ) : ℝ) * ∑ X ∈ U.powersetCard r, f X =
      ∑ X ∈ U.powersetCard r, ∑ _a ∈ U \ X, f X := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [Finset.mem_powersetCard] at hX
    rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hX.1, hX.2, nsmul_eq_mul]
  have hrhs :
      ((r + 1 : ℕ) : ℝ) * ∑ Y ∈ U.powersetCard (r + 1), f Y =
      ∑ X ∈ U.powersetCard r, ∑ a ∈ U \ X, f (insert a X) := by
    have h1 : ((r + 1 : ℕ) : ℝ) * ∑ Y ∈ U.powersetCard (r + 1), f Y =
        ∑ Y ∈ U.powersetCard (r + 1), ∑ _a ∈ Y, f Y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hY).2, nsmul_eq_mul]
    rw [h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨Y, a⟩ hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      refine ⟨⟨(Finset.erase_subset a Y).trans hp.1.1, by
        rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega⟩, hp.1.1 hp.2, Finset.notMem_erase a Y⟩
    · intro ⟨Y₁, a₁⟩ hp₁ ⟨Y₂, a₂⟩ hp₂ heq
      rw [Finset.mem_sigma] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      have ha : a₁ = a₂ := by simpa using congrArg Sigma.snd heq
      have hX : Y₁.erase a₁ = Y₂.erase a₂ := by simpa using congrArg Sigma.fst heq
      subst ha
      have hY : Y₁ = Y₂ := by rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hX]
      subst hY
      rfl
    · intro ⟨X, a⟩ hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
      refine ⟨⟨insert a X, a⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset hp.2.1 hp.1.1, ?_⟩, Finset.mem_insert_self a X⟩
        rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]
      · simp [Finset.erase_insert hp.2.2]
    · intro ⟨Y, a⟩ hp
      rw [Finset.mem_sigma] at hp
      simp [Finset.insert_erase hp.2]
  have hineq :
      ((U.card - r : ℕ) : ℝ) * ∑ X ∈ U.powersetCard r, f X ≤
      ((r + 1 : ℕ) : ℝ) * ∑ Y ∈ U.powersetCard (r + 1), f Y := by
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
    exact NNReal.coe_le_coe.mpr (hmono (restrictSignal_mono_set s (by
      intro x hx
      simp only [Finset.mem_insert] at hx ⊢
      tauto)))
  have hchoose : (r + 1) * Nat.choose U.card (r + 1) = (U.card - r) * Nat.choose U.card r := by
    have h := Nat.choose_succ_right_eq U.card r
    linarith
  have hchooseR : ((r + 1 : ℕ) : ℝ) * (Nat.choose U.card (r + 1) : ℝ) =
      ((U.card - r : ℕ) : ℝ) * (Nat.choose U.card r : ℝ) := by exact_mod_cast hchoose
  have hc1 : (0 : ℝ) < (Nat.choose U.card r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < (Nat.choose U.card (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hUr : (0 : ℝ) < ((U.card - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < U.card - r by omega)
  rw [div_le_div_iff₀ hc1 hc2]
  change (∑ X ∈ U.powersetCard r, f X) * (Nat.choose U.card (r + 1) : ℝ) ≤
    (∑ Y ∈ U.powersetCard (r + 1), f Y) * (Nat.choose U.card r : ℝ)
  have hmul : ((U.card - r : ℕ) : ℝ) *
      ((∑ X ∈ U.powersetCard r, f X) * (Nat.choose U.card (r + 1) : ℝ)) ≤
      ((U.card - r : ℕ) : ℝ) *
      ((∑ Y ∈ U.powersetCard (r + 1), f Y) * (Nat.choose U.card r : ℝ)) := by
    calc ((U.card - r : ℕ) : ℝ) *
          ((∑ X ∈ U.powersetCard r, f X) * (Nat.choose U.card (r + 1) : ℝ))
        = (((U.card - r : ℕ) : ℝ) * ∑ X ∈ U.powersetCard r, f X) *
            (Nat.choose U.card (r + 1) : ℝ) := by ring
      _ ≤ (((r + 1 : ℕ) : ℝ) * ∑ Y ∈ U.powersetCard (r + 1), f Y) *
            (Nat.choose U.card (r + 1) : ℝ) := mul_le_mul_of_nonneg_right hineq hc2.le
      _ = (∑ Y ∈ U.powersetCard (r + 1), f Y) *
            (((r + 1 : ℕ) : ℝ) * (Nat.choose U.card (r + 1) : ℝ)) := by ring
      _ = (∑ Y ∈ U.powersetCard (r + 1), f Y) *
            (((U.card - r : ℕ) : ℝ) * (Nat.choose U.card r : ℝ)) := by rw [hchooseR]
      _ = ((U.card - r : ℕ) : ℝ) *
            ((∑ Y ∈ U.powersetCard (r + 1), f Y) * (Nat.choose U.card r : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hUr

/-- Symmetry and subadditivity inequality (`main.tex:578-586`): for `1 ≤ m ≤ n`,
`v_{a⋆}(s) ≤ α_m + α_{n + 1 - m}`. -/
public theorem alphaSeq_symm_add {n : ℕ} {v : Fin n → Valuation (Fin n)} (aStar : Fin n)
    (hmono : Monotone (v aStar)) (hsub : IsSubadditive (v aStar)) (s : SignalProfile (Fin n))
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (v aStar s : ℝ) ≤ alphaSeq v s aStar m + alphaSeq v s aStar (n + 1 - m) := by
  classical
  set U := (Finset.univ : Finset (Fin n)).erase aStar
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin]
  have hm_le : m - 1 ≤ U.card := by omega
  have hpoint : ∀ X ∈ U.powersetCard (m - 1),
      (v aStar s : ℝ) ≤
        (v aStar (restrictSignal s (insert aStar X)) : ℝ) +
          (v aStar (restrictSignal s (insert aStar (U \ X))) : ℝ) := by
    intro X hX
    have hsplit := hsub s (insert aStar X)
    have hcompl_sub : (insert aStar X)ᶜ ⊆ insert aStar (U \ X) := by
      intro i hi
      simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hi
      simp only [Finset.mem_insert, Finset.mem_sdiff, U, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact Or.inr ⟨hi.1, hi.2⟩
    have hmono_c := hmono (restrictSignal_mono_set s hcompl_sub)
    have hle : v aStar s ≤
        v aStar (restrictSignal s (insert aStar X)) +
          v aStar (restrictSignal s (insert aStar (U \ X))) :=
      hsplit.trans (add_le_add le_rfl hmono_c)
    exact_mod_cast hle
  calc (v aStar s : ℝ)
      = uniformSubsetExpect U (m - 1) (fun _ ↦ (v aStar s : ℝ)) :=
        (uniformSubsetExpect_const hm_le _).symm
    _ ≤ uniformSubsetExpect U (m - 1)
          (fun X ↦ (v aStar (restrictSignal s (insert aStar X)) : ℝ) +
            (v aStar (restrictSignal s (insert aStar (U \ X))) : ℝ)) :=
        uniformSubsetExpect_mono U (m - 1) hpoint
    _ = alphaSeq v s aStar m +
          uniformSubsetExpect U (m - 1)
            (fun X ↦ (v aStar (restrictSignal s (insert aStar (U \ X))) : ℝ)) :=
        uniformSubsetExpect_add U (m - 1) _ _
    _ = alphaSeq v s aStar m + alphaSeq v s aStar (n + 1 - m) := by
        congr 1
        rw [uniformSubsetExpect_sdiff U hm_le
          (fun Y ↦ (v aStar (restrictSignal s (insert aStar Y)) : ℝ))]
        unfold alphaSeq
        have hidx : U.card - (m - 1) = n + 1 - m - 1 := by omega
        rw [hidx]

/-! ### Theorem 4: Finite-`n` `2e`-approximation bound -/

/-- **Theorem 4 (`thm:secretary_farsighted_algo`, finite-`n` form, `main.tex:538-606`)**:
for every `n ≥ 1` and monotone subadditive valuations `v`, Algorithm 3 with cutoff `⌊n / e⌋`
achieves expected myopic welfare at least `(1 / (2e) - 9 / n) * max_i v_i(s)`. -/
public theorem secretaryAlgo_finite_bound {n : ℕ} (hn : 1 ≤ n) {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ a, Monotone (v a)) (hsub : ∀ a, IsSubadditive (v a)) (s : SignalProfile (Fin n)) :
    (1 / (2 * Real.exp 1) - 9 / (n : ℝ)) * (maxFarsightedVal v s : ℝ) ≤
      secretaryAlgoExpectedWelfare .myopic (secretaryAlgoCutoff n) v s := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := by linarith
  have he1_pos : (0 : ℝ) < Real.exp 1 - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Small `n < 45`: the LHS factor `1 / (2e) - 9 / n` is negative while RHS ≥ 0.
  by_cases hn45 : n < 45
  · have hcoef_neg : 1 / (2 * Real.exp 1) - 9 / (n : ℝ) ≤ 0 := by
      have hn45R : (n : ℝ) ≤ 45 := by exact_mod_cast hn45.le
      have h1 : (9 : ℝ) / 45 ≤ 9 / (n : ℝ) := div_le_div_of_nonneg_left (by norm_num) hn_pos hn45R
      have h2 : 1 / (2 * Real.exp 1) ≤ (9 : ℝ) / 45 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hopt_nn : (0 : ℝ) ≤ (maxFarsightedVal v s : ℝ) := NNReal.coe_nonneg _
    exact (mul_nonpos_of_nonpos_of_nonneg hcoef_neg hopt_nn).trans
      (secretaryAlgoExpectedWelfare_nonneg .myopic _ v s)
  push Not at hn45
  -- Large `n ≥ 45`: follow the three-interval harmonic split (`main.tex:588-606`).
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨aStar, -, haStar_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun a ↦ v a s)
  have hopt_eq : (maxFarsightedVal v s : ℝ) = (v aStar s : ℝ) := by exact_mod_cast haStar_eq
  set k := secretaryAlgoCutoff n
  have hk_le : (k : ℝ) ≤ (n : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
  have hk_gt : (n : ℝ) / Real.exp 1 - 1 < (k : ℝ) := by
    have hlt : (n : ℝ) / Real.exp 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) / Real.exp 1)
    linarith only [hlt]
  have hk1 : 1 ≤ k := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
      rw [Nat.cast_one, one_le_div he_pos]
      have : (45 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn45
      linarith only [this, he_lt]
    exact Nat.le_floor h1
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := hk_le.trans (div_le_self (by positivity) (by linarith only [he_gt]))
    exact_mod_cast this
  set t0 := k + 1
  set t1 := ⌈(n : ℝ) / (Real.exp 1 - 1)⌉₊
  set t2 := n - k
  have ht1_ge : (n : ℝ) / (Real.exp 1 - 1) ≤ (t1 : ℝ) := Nat.le_ceil _
  have ht1_lt : (t1 : ℝ) < (n : ℝ) / (Real.exp 1 - 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnR : (45 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn45
  have ht0_le_t1 : t0 ≤ t1 := by
    have hreal : (t0 : ℝ) ≤ (t1 : ℝ) := by
      have hdiff : (n : ℝ) / Real.exp 1 + 1 ≤ (n : ℝ) / (Real.exp 1 - 1) := by
        rw [div_add_one he_pos.ne', div_le_div_iff₀ he_pos he1_pos]
        nlinarith only [he_gt, he_lt, hnR]
      have : (t0 : ℝ) = (k : ℝ) + 1 := by push_cast [t0]; ring
      linarith only [this, hk_le, ht1_ge, hdiff]
    exact_mod_cast hreal
  have ht1_le_t2sub1 : t1 ≤ t2 - 1 := by
    have hreal : (t1 : ℝ) ≤ (n : ℝ) - (k : ℝ) - 1 := by
      have hdiff : (n : ℝ) / (Real.exp 1 - 1) + 2 ≤ (n : ℝ) - (n : ℝ) / Real.exp 1 := by
        have hpos : (0 : ℝ) < (Real.exp 1 - 1) * Real.exp 1 := by positivity
        have hmul : ((n : ℝ) / (Real.exp 1 - 1) + 2) * ((Real.exp 1 - 1) * Real.exp 1) ≤
            ((n : ℝ) - (n : ℝ) / Real.exp 1) * ((Real.exp 1 - 1) * Real.exp 1) := by
          have h1 : (n : ℝ) / (Real.exp 1 - 1) * ((Real.exp 1 - 1) * Real.exp 1) =
              (n : ℝ) * Real.exp 1 := by field_simp
          have h2 : (n : ℝ) / Real.exp 1 * ((Real.exp 1 - 1) * Real.exp 1) =
              (n : ℝ) * (Real.exp 1 - 1) := by field_simp
          have h3 : ((n : ℝ) / (Real.exp 1 - 1) + 2) * ((Real.exp 1 - 1) * Real.exp 1) =
              (n : ℝ) * Real.exp 1 + 2 * ((Real.exp 1 - 1) * Real.exp 1) := by
            rw [add_mul, h1]
          have h4 : ((n : ℝ) - (n : ℝ) / Real.exp 1) * ((Real.exp 1 - 1) * Real.exp 1) =
              (n : ℝ) * ((Real.exp 1 - 1) * Real.exp 1) - (n : ℝ) * (Real.exp 1 - 1) := by
            rw [sub_mul, h2]
          rw [h3, h4]
          have he_sq : (0.23 : ℝ) ≤
              (Real.exp 1 - 1) * Real.exp 1 - (Real.exp 1 - 1) - Real.exp 1 := by
            nlinarith only [he_gt, he_lt]
          have h2e : 2 * ((Real.exp 1 - 1) * Real.exp 1) ≤ 10 := by
            nlinarith only [he_gt, he_lt]
          nlinarith only [he_sq, h2e, hnR]
        exact le_of_mul_le_mul_right hmul hpos
      linarith only [ht1_lt, hk_le, hdiff]
    have hle_nat : (t1 : ℝ) ≤ ((t2 - 1 : ℕ) : ℝ) := by
      have h1 : k + 1 ≤ n := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by
          have : (n : ℝ) / Real.exp 1 + 1 ≤ (n : ℝ) := by
            rw [div_add_one he_pos.ne', div_le_iff₀ he_pos]
            nlinarith only [he_gt, hnR]
          linarith only [hk_le, this]
        exact_mod_cast this
      have : ((t2 - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
        have : t2 - 1 + (k + 1) = n := by omega
        have hcast : ((t2 - 1 : ℕ) : ℝ) + ((k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
        linarith only [hcast]
      linarith only [hreal, this]
    exact_mod_cast hle_nat
  have ht2_le_n : t2 ≤ n := by omega
  have h2t1_ge : n + 1 ≤ 2 * t1 := by
    have hreal : (n : ℝ) < 2 * (t1 : ℝ) := by
      have : (n : ℝ) < 2 * ((n : ℝ) / (Real.exp 1 - 1)) := by
        rw [← mul_div_assoc, lt_div_iff₀ he1_pos]
        nlinarith
      linarith
    have hnat : n < 2 * t1 := by exact_mod_cast hreal
    omega
  -- Split `∑_{m=t0}^n α_m / (m - 1)` into `[t0, t1]`, `[t1 + 1, t2 - 1]`, and `[t2, n]`.
  let α := alphaSeq v s aStar
  have hα_mono : ∀ {a b}, 1 ≤ a → a ≤ b → b ≤ n → α a ≤ α b :=
    fun ha hab hb ↦ alphaSeq_mono aStar (hmono aStar) s ha hab hb
  have hα_symm1 : (v aStar s : ℝ) ≤ α t0 + α t2 := by
    have h := alphaSeq_symm_add aStar (hmono aStar) (hsub aStar) s (show 1 ≤ t0 by omega)
      (by omega)
    have hidx : n + 1 - t0 = t2 := by omega
    rwa [hidx] at h
  have hα_symm2 : (v aStar s : ℝ) ≤ 2 * α t1 := by
    have h := alphaSeq_symm_add aStar (hmono aStar) (hsub aStar) s (show 1 ≤ t1 by omega)
      (by omega)
    have hle : α (n + 1 - t1) ≤ α t1 := hα_mono (by omega) (by omega) (by omega)
    linarith
  have hsplit_sum :
      ∑ m ∈ Finset.Icc t0 n, α m / ((m - 1 : ℕ) : ℝ) =
        (∑ m ∈ Finset.Icc t0 t1, α m / ((m - 1 : ℕ) : ℝ)) +
        (∑ m ∈ Finset.Icc (t1 + 1) (t2 - 1), α m / ((m - 1 : ℕ) : ℝ)) +
        (∑ m ∈ Finset.Icc t2 n, α m / ((m - 1 : ℕ) : ℝ)) := by
    have hu1 : Finset.Icc t0 (t2 - 1) = Finset.Icc t0 t1 ∪ Finset.Icc (t1 + 1) (t2 - 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc t0 t1) (Finset.Icc (t1 + 1) (t2 - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Icc t0 n = Finset.Icc t0 (t2 - 1) ∪ Finset.Icc t2 n := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd2 : Disjoint (Finset.Icc t0 (t2 - 1)) (Finset.Icc t2 n) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [hu2, Finset.sum_union hd2, hu1, Finset.sum_union hd1]
  -- Helper reindexing `∑_{m=a}^b 1/(m-1) = ∑_{j=a-1}^{b-1} 1/j = ∑_{j ∈ Ico (a-1) b} 1/j`.
  have hharm_reindex : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b + 1 →
      ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Ico (a - 1) b, (1 : ℝ) / (j : ℝ) := by
    intro a b ha hab
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _; rfl
  -- Lower bound each of the three pieces by `α * ln(...)`.
  have hpiece1 : α t0 * Real.log ((t1 : ℝ) / (k : ℝ)) ≤
      ∑ m ∈ Finset.Icc t0 t1, α m / ((m - 1 : ℕ) : ℝ) := by
    calc α t0 * Real.log ((t1 : ℝ) / (k : ℝ))
        ≤ α t0 * ∑ j ∈ Finset.Ico k t1, (1 : ℝ) / (j : ℝ) :=
          mul_le_mul_of_nonneg_left (log_div_le_sum_Ico_inv hk1 (by omega))
            (alphaSeq_nonneg v s aStar t0)
      _ = α t0 * ∑ m ∈ Finset.Icc t0 t1, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
          rw [hharm_reindex (by omega) (by omega)]; rfl
      _ = ∑ m ∈ Finset.Icc t0 t1, α t0 / ((m - 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ m ∈ Finset.Icc t0 t1, α m / ((m - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun m hm ↦ div_le_div_of_nonneg_right
            (hα_mono (by omega) (Finset.mem_Icc.mp hm).1
              ((Finset.mem_Icc.mp hm).2.trans (by omega)))
            (Nat.cast_nonneg _)
  have hpiece2 : α t1 * Real.log (((t2 - 1 : ℕ) : ℝ) / (t1 : ℝ)) ≤
      ∑ m ∈ Finset.Icc (t1 + 1) (t2 - 1), α m / ((m - 1 : ℕ) : ℝ) := by
    calc α t1 * Real.log (((t2 - 1 : ℕ) : ℝ) / (t1 : ℝ))
        ≤ α t1 * ∑ j ∈ Finset.Ico t1 (t2 - 1), (1 : ℝ) / (j : ℝ) :=
          mul_le_mul_of_nonneg_left (log_div_le_sum_Ico_inv (by omega) ht1_le_t2sub1)
            (alphaSeq_nonneg v s aStar t1)
      _ = α t1 * ∑ m ∈ Finset.Icc (t1 + 1) (t2 - 1), (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
          rw [hharm_reindex (by omega) (by omega)]; simp
      _ = ∑ m ∈ Finset.Icc (t1 + 1) (t2 - 1), α t1 / ((m - 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ m ∈ Finset.Icc (t1 + 1) (t2 - 1), α m / ((m - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun m hm ↦ div_le_div_of_nonneg_right
            (hα_mono (by omega) (by have := (Finset.mem_Icc.mp hm).1; omega)
              ((Finset.mem_Icc.mp hm).2.trans (by omega)))
            (Nat.cast_nonneg _)
  have hpiece3 : α t2 * Real.log ((n : ℝ) / ((t2 - 1 : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Icc t2 n, α m / ((m - 1 : ℕ) : ℝ) := by
    calc α t2 * Real.log ((n : ℝ) / ((t2 - 1 : ℕ) : ℝ))
        ≤ α t2 * ∑ j ∈ Finset.Ico (t2 - 1) n, (1 : ℝ) / (j : ℝ) :=
          mul_le_mul_of_nonneg_left (log_div_le_sum_Ico_inv (by omega) (by omega))
            (alphaSeq_nonneg v s aStar t2)
      _ = α t2 * ∑ m ∈ Finset.Icc t2 n, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
          rw [hharm_reindex (by omega) (by omega)]
      _ = ∑ m ∈ Finset.Icc t2 n, α t2 / ((m - 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ m ∈ Finset.Icc t2 n, α m / ((m - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun m hm ↦ div_le_div_of_nonneg_right
            (hα_mono (by omega) (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2)
            (Nat.cast_nonneg _)
  -- Compare the three logarithms with `ln(e / (e - 1))` and `ln((e - 1)^2 / e)`.
  have hlog1 : Real.log (Real.exp 1 / (Real.exp 1 - 1)) ≤ Real.log ((t1 : ℝ) / (k : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [div_le_div_iff₀ he1_pos hk_pos]
    have h1 : Real.exp 1 * (k : ℝ) ≤ (n : ℝ) := (le_div_iff₀ he_pos).mp hk_le |> fun h ↦ by linarith
    have h2 : (n : ℝ) ≤ (t1 : ℝ) * (Real.exp 1 - 1) := (div_le_iff₀ he1_pos).mp ht1_ge
    linarith
  have ht2m1_eq : ((t2 - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    have h1 : t2 - 1 + (k + 1) = n := by omega
    have h2 : ((t2 - 1 : ℕ) : ℝ) + ((k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h1
    linarith
  have ht2m1_pos : (0 : ℝ) < ((t2 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t2 - 1 by omega)
  have hlog3 :
      Real.log (Real.exp 1 / (Real.exp 1 - 1)) ≤ Real.log ((n : ℝ) / ((t2 - 1 : ℕ) : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ he1_pos ht2m1_pos]
    have h1 : (n : ℝ) - (k : ℝ) - 1 < (n : ℝ) - (n : ℝ) / Real.exp 1 := by linarith only [hk_gt]
    have h2 : Real.exp 1 * ((n : ℝ) - (n : ℝ) / Real.exp 1) = (n : ℝ) * (Real.exp 1 - 1) := by
      field_simp
    rw [ht2m1_eq]
    nlinarith only [h1, h2, he_pos]
  have hlog2 : Real.log ((Real.exp 1 - 1) ^ 2 / Real.exp 1) - 6 / (n : ℝ) ≤
      Real.log (((t2 - 1 : ℕ) : ℝ) / (t1 : ℝ)) := by
    set A : ℝ := (Real.exp 1 - 1) ^ 2 / Real.exp 1
    set B : ℝ := ((t2 - 1 : ℕ) : ℝ) / (t1 : ℝ)
    have hA_pos : 0 < A := by positivity
    have ht1_pos : (0 : ℝ) < (t1 : ℝ) := by exact_mod_cast (show 0 < t1 by omega)
    have hB_ge1 : 1 ≤ B := by
      rw [one_le_div ht1_pos]
      exact_mod_cast ht1_le_t2sub1
    have hB_pos : 0 < B := by linarith only [hB_ge1]
    by_cases hAB : A ≤ B
    · have hle : Real.log A ≤ Real.log B := Real.log_le_log hA_pos hAB
      have h6 : (0 : ℝ) ≤ 6 / (n : ℝ) := by positivity
      linarith only [hle, h6]
    · push Not at hAB
      have hlog_step : Real.log A - Real.log B ≤ A - B := by
        rw [← Real.log_div hA_pos.ne' hB_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hA_pos hB_pos)
        have h2 : A / B - 1 = (A - B) / B := by field_simp
        rw [h2] at h1
        exact h1.trans (div_le_self (sub_nonneg.mpr hAB.le) hB_ge1)
      have hAB_bound : A - B ≤ 6 / (n : ℝ) := by
        have hnum : A * (t1 : ℝ) - ((t2 - 1 : ℕ) : ℝ) ≤ 3 := by
          have hA_mul : A * ((n : ℝ) / (Real.exp 1 - 1) + 1) =
              (n : ℝ) * ((Real.exp 1 - 1) / Real.exp 1) + A := by
            dsimp only [A]; field_simp
          have hA_le2 : A ≤ 2 := by
            dsimp only [A]
            rw [div_le_iff₀ he_pos]
            nlinarith only [he_gt, he_lt]
          have ht2_ge : (n : ℝ) * ((Real.exp 1 - 1) / Real.exp 1) - 1 ≤ ((t2 - 1 : ℕ) : ℝ) := by
            rw [ht2m1_eq]
            have h3 : (n : ℝ) * ((Real.exp 1 - 1) / Real.exp 1) =
                (n : ℝ) - (n : ℝ) / Real.exp 1 := by field_simp
            linarith only [h3, hk_le]
          nlinarith only [hA_mul, hA_le2, ht2_ge, ht1_lt, hA_pos]
        have ht1_half : (n : ℝ) / 2 ≤ (t1 : ℝ) := by
          have h3 : (n : ℝ) / 2 ≤ (n : ℝ) / (Real.exp 1 - 1) :=
            div_le_div_of_nonneg_left hn_pos.le he1_pos (by linarith only [he_lt])
          linarith only [h3, ht1_ge]
        have hAB_eq : A - B = (A * (t1 : ℝ) - ((t2 - 1 : ℕ) : ℝ)) / (t1 : ℝ) := by
          dsimp only [B]; field_simp
        rw [hAB_eq]
        calc (A * (t1 : ℝ) - ((t2 - 1 : ℕ) : ℝ)) / (t1 : ℝ)
            ≤ 3 / (t1 : ℝ) := div_le_div_of_nonneg_right hnum ht1_pos.le
          _ ≤ 3 / ((n : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) ht1_half
          _ = 6 / (n : ℝ) := by ring
      linarith only [hlog_step, hAB_bound]
  -- Combine the three logarithm bounds: `ln(e/(e-1)) + (1/2) ln((e-1)^2/e) = 1/2`.
  have hlog_id :
      Real.log (Real.exp 1 / (Real.exp 1 - 1)) +
        (1 / 2 : ℝ) * Real.log ((Real.exp 1 - 1) ^ 2 / Real.exp 1) = 1 / 2 := by
    rw [Real.log_div he_pos.ne' he1_pos.ne', Real.log_div (by positivity) he_pos.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hlog_mid_nonneg : 0 ≤ Real.log ((Real.exp 1 - 1) ^ 2 / Real.exp 1) := by
    refine Real.log_nonneg ?_
    rw [one_le_div he_pos]
    nlinarith only [he_gt, he_lt]
  have hα_t1_le : α t1 ≤ (v aStar s : ℝ) := by
    unfold α alphaSeq
    calc uniformSubsetExpect (Finset.univ.erase aStar) (t1 - 1)
          (fun X ↦ (v aStar (restrictSignal s (insert aStar X)) : ℝ))
        ≤ uniformSubsetExpect (Finset.univ.erase aStar) (t1 - 1) (fun _ ↦ (v aStar s : ℝ)) :=
          uniformSubsetExpect_mono _ _ fun X _ ↦
            NNReal.coe_le_coe.mpr (hmono aStar (restrictSignal_le s _))
      _ = (v aStar s : ℝ) := uniformSubsetExpect_const (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin]
          omega) _
  have hsum_lb : (1 / 2 - 6 / (n : ℝ)) * (v aStar s : ℝ) ≤
      ∑ m ∈ Finset.Icc t0 n, α m / ((m - 1 : ℕ) : ℝ) := by
    rw [hsplit_sum]
    have h1 := (mul_le_mul_of_nonneg_left hlog1 (alphaSeq_nonneg v s aStar t0)).trans hpiece1
    have h2 := (mul_le_mul_of_nonneg_left hlog2 (alphaSeq_nonneg v s aStar t1)).trans hpiece2
    have h3 := (mul_le_mul_of_nonneg_left hlog3 (alphaSeq_nonneg v s aStar t2)).trans hpiece3
    have hlog1_nn : 0 ≤ Real.log (Real.exp 1 / (Real.exp 1 - 1)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div he1_pos]
      linarith only [he_gt]
    have hcomb1 : (v aStar s : ℝ) * Real.log (Real.exp 1 / (Real.exp 1 - 1)) ≤
        (α t0 + α t2) * Real.log (Real.exp 1 / (Real.exp 1 - 1)) :=
      mul_le_mul_of_nonneg_right hα_symm1 hlog1_nn
    have hcomb2 : (1 / 2 : ℝ) * (v aStar s : ℝ) * Real.log ((Real.exp 1 - 1) ^ 2 / Real.exp 1) ≤
        α t1 * Real.log ((Real.exp 1 - 1) ^ 2 / Real.exp 1) := by
      have : (1 / 2 : ℝ) * (v aStar s : ℝ) ≤ α t1 := by linarith only [hα_symm2]
      exact mul_le_mul_of_nonneg_right this hlog_mid_nonneg
    have herr : α t1 * (6 / (n : ℝ)) ≤ (v aStar s : ℝ) * (6 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hα_t1_le (by positivity)
    have hcombine :
        (v aStar s : ℝ) * (Real.log (Real.exp 1 / (Real.exp 1 - 1)) +
            (1 / 2 : ℝ) * Real.log ((Real.exp 1 - 1) ^ 2 / Real.exp 1)) =
          (v aStar s : ℝ) * (1 / 2 : ℝ) := congrArg ((v aStar s : ℝ) * ·) hlog_id
    linarith only [h1, h2, h3, hcomb1, hcomb2, herr, hcombine]
  -- Multiply by `k / n ≥ 1 / e - 1 / n` and apply `secretaryAlgo_alpha_sum_bound`.
  have hmain := secretaryAlgo_alpha_sum_bound hk1 hkn v s aStar
  have hkn_lb : 1 / Real.exp 1 - 1 / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div]
    rw [div_le_div_iff₀ he_pos hn_pos]
    have hlt : (n : ℝ) / Real.exp 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) / Real.exp 1)
    have hmul : (n : ℝ) < ((k : ℝ) + 1) * Real.exp 1 := (div_lt_iff₀ he_pos).mp hlt
    linarith only [hmul]
  have hfactor_nn : 0 ≤ 1 / 2 - 6 / (n : ℝ) := by
    have : 6 / (n : ℝ) ≤ 6 / 45 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    linarith only [this]
  have hkn_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hprod_lb : (1 / (2 * Real.exp 1) - 9 / (n : ℝ)) ≤
      ((k : ℝ) / (n : ℝ)) * (1 / 2 - 6 / (n : ℝ)) := by
    have hstep : (1 / Real.exp 1 - 1 / (n : ℝ)) * (1 / 2 - 6 / (n : ℝ)) ≤
        ((k : ℝ) / (n : ℝ)) * (1 / 2 - 6 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hkn_lb hfactor_nn
    have haux : 1 / (2 * Real.exp 1) - 9 / (n : ℝ) ≤
        (1 / Real.exp 1 - 1 / (n : ℝ)) * (1 / 2 - 6 / (n : ℝ)) := by
      have h6 : 6 / (Real.exp 1 * (n : ℝ)) ≤ 6 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn_pos (by nlinarith only [he_gt, hn_pos])
      have hsq : 0 ≤ 6 / ((n : ℝ) * (n : ℝ)) := by positivity
      have hexp : (1 / Real.exp 1 - 1 / (n : ℝ)) * (1 / 2 - 6 / (n : ℝ)) =
          1 / (2 * Real.exp 1) - 1 / (2 * (n : ℝ)) - 6 / (Real.exp 1 * (n : ℝ)) +
            6 / ((n : ℝ) * (n : ℝ)) := by ring
      have hhalf : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn_pos (by linarith only [hn_pos])
      have h9 : (9 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 6 / (n : ℝ) + 2 / (n : ℝ) := by ring
      have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
      linarith only [hexp, h6, hsq, hhalf, h9, h2n]
    exact haux.trans hstep
  rw [hopt_eq]
  calc (1 / (2 * Real.exp 1) - 9 / (n : ℝ)) * (v aStar s : ℝ)
      ≤ ((k : ℝ) / (n : ℝ)) * (1 / 2 - 6 / (n : ℝ)) * (v aStar s : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_lb (NNReal.coe_nonneg _)
    _ = ((k : ℝ) / (n : ℝ)) * ((1 / 2 - 6 / (n : ℝ)) * (v aStar s : ℝ)) := by ring
    _ ≤ ((k : ℝ) / (n : ℝ)) * ∑ m ∈ Finset.Icc t0 n, α m / ((m - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_lb hkn_nn
    _ ≤ secretaryAlgoExpectedWelfare .myopic k v s := hmain

/-! ### Corollary 2: Single-crossing EPIC implementation and counterexamples -/

/-- Deterministic online stopping rule of Algorithm 3 (`algo:secretary_farsighted_algo`,
`main.tex:527-531`) on a fixed arrival ordering with cutoff `k`: stop at the first `t` with
`k ≤ t.val` and `v_t(s_{[t]}) > v_i(s_{[t]})` for all `i < t`. -/
public noncomputable def secretaryAlgoStrictRule {n : ℕ} (k : ℕ)
    (v : Fin n → Valuation (Fin n)) : OnlineStoppingRule n where
  stop t s :=
    @decide (k ≤ t.val ∧ ∀ i : Fin n, i < t → v i (restrictPrefix s t) < v t (restrictPrefix s t))
      (Classical.propDecidable _)
  dependsOnPrefix t s s' h := by
    have hpre : restrictPrefix s t = restrictPrefix s' t := restrictPrefix_congr h
    simp [hpre]

/-- Under single crossing, Algorithm 3's deterministic online allocation rule is monotone in each
agent's own signal (`main.tex:613-615`). -/
public theorem secretaryAlgoStrict_isMonotoneAlloc_of_singleCrossing {n : ℕ} (k : ℕ)
    {v : Fin n → Valuation (Fin n)} (hsc : IsSingleCrossing v) :
    IsMonotoneAlloc (secretaryAlgoStrictRule k v).toOnlineAllocation := by
  intro t s z hsz hwin
  have hst : (secretaryAlgoStrictRule k v).stoppingTime s = some t :=
    ((secretaryAlgoStrictRule k v).toOnlineAllocation_alloc_eq_true_iff s t).mp hwin
  have hspec := (secretaryAlgoStrictRule k v).stoppingTime_eq_some_iff.mp hst
  have hcond : k ≤ t.val ∧
      ∀ i : Fin n, i < t → v i (restrictPrefix s t) < v t (restrictPrefix s t) := by
    simpa [secretaryAlgoStrictRule] using hspec.1
  rw [(secretaryAlgoStrictRule k v).toOnlineAllocation_alloc_eq_true_iff,
    (secretaryAlgoStrictRule k v).stoppingTime_eq_some_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [secretaryAlgoStrictRule, decide_eq_true_eq]
    refine ⟨hcond.1, fun i hi ↦ ?_⟩
    have hsc_step := hsc t i (restrictPrefix s t) z (by simp [hsz])
    rw [← restrictPrefix_update_self] at hsc_step
    have hlt : (v i (restrictPrefix s t) : ℝ) < (v t (restrictPrefix s t) : ℝ) :=
      NNReal.coe_lt_coe.mpr (hcond.2 i hi)
    exact NNReal.coe_lt_coe.mp (by linarith)
  · have hagree : ∀ l ≤ j, Function.update s t z l = s l := fun l hl ↦ by
      simp [ne_of_lt (hl.trans_lt hj)]
    rw [(secretaryAlgoStrictRule k v).dependsOnPrefix j _ s hagree]
    exact hspec.2 j hj

/-- **Corollary 2 (`cor:secretary_SC`, repaired, `main.tex:615-624`)**: under monotonicity and
single crossing, Algorithm 3 paired with its critical payment (using `i < t` and strict `>`) is
EPIC and IR in both farsighted and myopic modes, and prompt in myopic mode. -/
public theorem secretaryAlgo_epic_of_singleCrossing {n : ℕ} (mode : AgentMode) (k : ℕ)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ i, Monotone (v i)) (hsc : IsSingleCrossing v) :
    let x := (secretaryAlgoStrictRule k v).toOnlineAllocation
    let p := criticalPayment mode v x
    IsEPIC mode v x p ∧ IsIR mode v x p ∧ IsNonnegPayment p ∧ IsLoserPaysZero x p ∧
      (mode = .myopic → IsPromptPayment p) := by
  intro x p
  have hmonox : IsMonotoneAlloc x := secretaryAlgoStrict_isMonotoneAlloc_of_singleCrossing k hsc
  refine ⟨criticalPayment_isEPIC mode hmono hmonox, criticalPayment_isIR mode v x,
    criticalPayment_nonneg mode v x, criticalPayment_loserPaysZero mode v x, ?_⟩
  rintro rfl
  exact criticalPayment_isPrompt_of_myopic v x

/-- Literal payment formula written in `cor:secretary_SC` (`main.tex:618,622`), which mistakenly
quantifies over `i > t` (instead of `i < t`) and uses weak `≥` (instead of strict `>`). -/
public noncomputable def corSecretarySCLiteralPayment {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) : PaymentRule n :=
  fun s t ↦
    if (secretaryAlgoStrictRule k v).toOnlineAllocation.alloc s t then
      sInf {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, t < i →
          v i (restrictPrefix (Function.update s t z) t) ≤
            v t (restrictPrefix (Function.update s t z) t)) ∧
        r = (effectiveVal mode v t (Function.update s t z) : ℝ)}
    else
      0

/-- **Counterexample to literal Corollary 2 (`cor:secretary_SC`, `main.tex:618,622`)**:
on 3 agents with private valuations `v_i(s) = s_i` (monotone, subadditive, submodular, and
single-crossing) and `k = ⌊3 / e⌋ = 1`, the literal payment formula quantifying over `i > t`
fails EPIC in both farsighted and myopic modes. -/
public theorem cor_secretary_SC_literal_gt_counterexample (mode : AgentMode) :
    ∃ v : Fin 3 → Valuation (Fin 3),
      (∀ i, Monotone (v i)) ∧ (∀ i, IsSubadditive (v i)) ∧ (∀ i, IsSubmodular (v i)) ∧
      IsSingleCrossing v ∧
      ¬ IsEPIC mode v (secretaryAlgoStrictRule 1 v).toOnlineAllocation
          (corSecretarySCLiteralPayment mode 1 v) := by
  let v : Fin 3 → Valuation (Fin 3) := fun i s ↦ s i
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s₁ s₂ hle; exact hle i
  · intro i s X
    by_cases hi : i ∈ X <;> simp [v, hi]
  · intro i j s s' _
    by_cases hji : j = i
    · subst hji; simp [v]
    · simp [v, Ne.symm hji]
  · intro i j s z hsz
    by_cases hji : j = i
    · subst hji; simp [v]
    · simp only [v, Function.update_of_ne hji, Function.update_self]
      have hszR : (s i : ℝ) ≤ (z : ℝ) := NNReal.coe_le_coe.mpr hsz
      linarith
  · intro hepic
    -- True signals `(10, 5, 0)`: agent 1 loses truthfully (`5 ≯ 10`), but misreporting `20` wins
    -- and pays `0` under the literal `i > t` formula (since `v_2(10, z, 0) = 0 ≤ z` for `z = 0`).
    let s : SignalProfile (Fin 3) := ![10, 5, 0]
    let s' := Function.update s 1 20
    have hdev : agentUtility mode v (secretaryAlgoStrictRule 1 v).toOnlineAllocation
        (corSecretarySCLiteralPayment mode 1 v) 1 s s' ≤
        agentUtility mode v (secretaryAlgoStrictRule 1 v).toOnlineAllocation
        (corSecretarySCLiteralPayment mode 1 v) 1 s s := hepic 1 s 20
    have htrue_lose : (secretaryAlgoStrictRule 1 v).toOnlineAllocation.alloc s 1 = false := by
      rw [Bool.eq_false_iff]
      intro hwin
      rw [(secretaryAlgoStrictRule 1 v).toOnlineAllocation_alloc_eq_true_iff,
        (secretaryAlgoStrictRule 1 v).stoppingTime_eq_some_iff] at hwin
      have h1' : (1 : ℕ) ≤ 1 ∧ ∀ i : Fin 3, i < 1 →
          v i (restrictPrefix s 1) < v 1 (restrictPrefix s 1) := by
        simpa [secretaryAlgoStrictRule] using hwin.1
      have h0 := h1'.2 0 (by decide)
      simp [v, s] at h0
      norm_num at h0
    have hdev_win : (secretaryAlgoStrictRule 1 v).toOnlineAllocation.alloc s' 1 = true := by
      rw [(secretaryAlgoStrictRule 1 v).toOnlineAllocation_alloc_eq_true_iff,
        (secretaryAlgoStrictRule 1 v).stoppingTime_eq_some_iff]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · simp only [secretaryAlgoStrictRule, decide_eq_true_eq]
        refine ⟨le_rfl, fun i hi ↦ ?_⟩
        fin_cases i
        · simp [v, s', s]; norm_num
        · exact absurd hi (lt_irrefl _)
        · exact absurd hi (by decide)
      · have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0
        simp [secretaryAlgoStrictRule]
    have hpay_zero : corSecretarySCLiteralPayment mode 1 v s' 1 = 0 := by
      unfold corSecretarySCLiteralPayment
      rw [hdev_win]
      simp only [↓reduceIte]
      refine le_antisymm ?_ (Real.sInf_nonneg fun r hr ↦ by
        rcases hr with ⟨z, -, rfl⟩; exact NNReal.coe_nonneg _)
      refine csInf_le ⟨0, fun r hr ↦ by rcases hr with ⟨z, -, rfl⟩; exact NNReal.coe_nonneg _⟩ ?_
      refine ⟨0, fun i hi ↦ ?_, ?_⟩
      · have hi2 : i = 2 := by fin_cases i <;> simp_all
        subst hi2
        simp [v]
      · cases mode <;> simp [v]
    have hpay_lose : corSecretarySCLiteralPayment mode 1 v s 1 = 0 := by
      simp [corSecretarySCLiteralPayment, htrue_lose]
    have hval1 : (effectiveVal mode v 1 s : ℝ) = 5 := by
      cases mode <;> simp [v, s]
    rw [agentUtility_eq, agentUtility_eq] at hdev
    rw [htrue_lose, hdev_win, hpay_zero, hpay_lose, hval1] at hdev
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hdev
    norm_num at hdev

/-- Payment formula obtained from `cor:secretary_SC` by fixing `i > t` to `i < t` while keeping
the weak inequality `v_i ≤ v_t` in the infimum (`main.tex:618,622`). -/
public noncomputable def corSecretarySCWeakGePayment {n : ℕ} (mode : AgentMode) (k : ℕ)
    (v : Fin n → Valuation (Fin n)) : PaymentRule n :=
  fun s t ↦
    if (secretaryAlgoStrictRule k v).toOnlineAllocation.alloc s t then
      sInf {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, i < t →
          v i (restrictPrefix (Function.update s t z) t) ≤
            v t (restrictPrefix (Function.update s t z) t)) ∧
        r = (effectiveVal mode v t (Function.update s t z) : ℝ)}
    else
      0

/-- **Counterexample to weak-`≥` payment in Corollary 2**: even after fixing `i > t` to `i < t`,
using weak `≥` in the payment infimum while Algorithm 3 uses strict `>` fails EPIC on a 3-agent
monotone, subadditive, submodular, single-crossing instance (in both myopic and farsighted modes).
-/
public theorem cor_secretary_SC_weak_ge_counterexample (mode : AgentMode) :
    ∃ v : Fin 3 → Valuation (Fin 3),
      (∀ i, Monotone (v i)) ∧ (∀ i, IsSubadditive (v i)) ∧ (∀ i, IsSubmodular (v i)) ∧
      IsSingleCrossing v ∧
      ¬ IsEPIC mode v (secretaryAlgoStrictRule 1 v).toOnlineAllocation
          (corSecretarySCWeakGePayment mode 1 v) := by
  let v0 : Valuation (Fin 3) := fun s ↦ 5 + if (1 : ℝ≥0) ≤ s 1 then 5 else 0
  let v1 : Valuation (Fin 3) := fun s ↦
    5 + (if (1 : ℝ≥0) ≤ s 1 then 5 else 0) + (if (2 : ℝ≥0) ≤ s 1 then 10 else 0)
  let v2 : Valuation (Fin 3) := fun _ ↦ 0
  let v : Fin 3 → Valuation (Fin 3) := ![v0, v1, v2]
  have hv_dep : ∀ (i : Fin 3) (s₁ s₂ : SignalProfile (Fin 3)), s₁ 1 = s₂ 1 → v i s₁ = v i s₂ := by
    intro i s₁ s₂ h
    fin_cases i <;> simp [v, v0, v1, v2, h]
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s₁ s₂ hle
    have h1R : (s₁ 1 : ℝ) ≤ (s₂ 1 : ℝ) := NNReal.coe_le_coe.mpr (hle 1)
    fin_cases i
    · rw [← NNReal.coe_le_coe]
      change (v0 s₁ : ℝ) ≤ (v0 s₂ : ℝ)
      simp only [v0, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one,
        apply_ite NNReal.toReal, NNReal.coe_zero]
      split_ifs <;> linarith
    · rw [← NNReal.coe_le_coe]
      change (v1 s₁ : ℝ) ≤ (v1 s₂ : ℝ)
      simp only [v1, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one,
        apply_ite NNReal.toReal, NNReal.coe_zero]
      split_ifs <;> linarith
    · exact le_rfl
  · intro i s X
    by_cases h1 : (1 : Fin 3) ∈ X
    · have heq : v i (restrictSignal s X) = v i s := hv_dep i _ _ (by simp [h1])
      rw [heq]; exact le_self_add
    · have heq : v i (restrictSignal s Xᶜ) = v i s :=
        hv_dep i _ _ (by simp [h1])
      rw [heq]; exact le_add_self
  · intro i j s s' _
    by_cases hj1 : j = 1
    · subst hj1
      have h1 : v i (Function.update s 1 (s' 1)) = v i s' := hv_dep i _ _ (by simp)
      have h2 : v i (Function.update s' 1 (s 1)) = v i s := hv_dep i _ _ (by simp)
      rw [h1, h2]
    · have h1 : v i (Function.update s j (s' j)) = v i s :=
        hv_dep i _ _ (Function.update_of_ne (Ne.symm hj1) _ _)
      have h2 : v i (Function.update s' j (s j)) = v i s' :=
        hv_dep i _ _ (Function.update_of_ne (Ne.symm hj1) _ _)
      rw [h1, h2]
      linarith
  · intro i j s z hsz
    by_cases hi1 : i = 1
    · subst hi1
      have hszR : (s 1 : ℝ) ≤ (z : ℝ) := NNReal.coe_le_coe.mpr hsz
      fin_cases j
      · change ((v0 (Function.update s 1 z) : ℝ) - (v0 s : ℝ)) ≤
            ((v1 (Function.update s 1 z) : ℝ) - (v1 s : ℝ))
        simp only [v0, v1, Function.update_self, ← NNReal.coe_le_coe, NNReal.coe_add,
          NNReal.coe_ofNat, NNReal.coe_one, apply_ite NNReal.toReal, NNReal.coe_zero]
        split_ifs <;> linarith
      · exact le_rfl
      · change ((v2 (Function.update s 1 z) : ℝ) - (v2 s : ℝ)) ≤
            ((v1 (Function.update s 1 z) : ℝ) - (v1 s : ℝ))
        simp only [v1, v2, Function.update_self, ← NNReal.coe_le_coe, NNReal.coe_add,
          NNReal.coe_ofNat, NNReal.coe_one, apply_ite NNReal.toReal, NNReal.coe_zero]
        split_ifs <;> linarith
    · have h1 : v j (Function.update s i z) = v j s :=
        hv_dep j _ _ (Function.update_of_ne (Ne.symm hi1) _ _)
      have h2 : v i (Function.update s i z) = v i s :=
        hv_dep i _ _ (Function.update_of_ne (Ne.symm hi1) _ _)
      rw [h1, h2]
      linarith
  · intro hepic
    -- True signal profile `(0, 1, 0)`: `v_1 = 10 = v_0`, so agent 1 loses truthfully (utility `0`),
    -- but misreporting `2` wins (`v_1 = 20 > 10 = v_0`) and pays `≤ 5` (achieved at `z = 0` where
    -- `v_0 = 5 ≤ 5 = v_1`), giving utility `≥ 10 - 5 = 5 > 0`.
    let s : SignalProfile (Fin 3) := ![0, 1, 0]
    let s' := Function.update s 1 2
    have hdev : agentUtility mode v (secretaryAlgoStrictRule 1 v).toOnlineAllocation
        (corSecretarySCWeakGePayment mode 1 v) 1 s s' ≤
        agentUtility mode v (secretaryAlgoStrictRule 1 v).toOnlineAllocation
        (corSecretarySCWeakGePayment mode 1 v) 1 s s := hepic 1 s 2
    have htrue_lose : (secretaryAlgoStrictRule 1 v).toOnlineAllocation.alloc s 1 = false := by
      rw [Bool.eq_false_iff]
      intro hwin
      rw [(secretaryAlgoStrictRule 1 v).toOnlineAllocation_alloc_eq_true_iff,
        (secretaryAlgoStrictRule 1 v).stoppingTime_eq_some_iff] at hwin
      have h1' : (1 : ℕ) ≤ 1 ∧ ∀ i : Fin 3, i < 1 →
          v i (restrictPrefix s 1) < v 1 (restrictPrefix s 1) := by
        simpa [secretaryAlgoStrictRule] using hwin.1
      have h0 := h1'.2 0 (by decide)
      have hv0 : v 0 (restrictPrefix s 1) = 10 := by
        simp [v, v0, s]; norm_num
      have hv1 : v 1 (restrictPrefix s 1) = 10 := by
        simp [v, v1, s]; norm_num
      rw [hv0, hv1] at h0
      exact lt_irrefl _ h0
    have hdev_win : (secretaryAlgoStrictRule 1 v).toOnlineAllocation.alloc s' 1 = true := by
      rw [(secretaryAlgoStrictRule 1 v).toOnlineAllocation_alloc_eq_true_iff,
        (secretaryAlgoStrictRule 1 v).stoppingTime_eq_some_iff]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · simp only [secretaryAlgoStrictRule, decide_eq_true_eq]
        refine ⟨le_rfl, fun i hi ↦ ?_⟩
        fin_cases i
        · change v 0 (restrictPrefix s' 1) < v 1 (restrictPrefix s' 1)
          have hv0 : v 0 (restrictPrefix s' 1) = 10 := by
            simp [v, v0, s']; norm_num
          have hv1 : v 1 (restrictPrefix s' 1) = 20 := by
            simp [v, v1, s']; norm_num
          rw [hv0, hv1]; norm_num
        · exact absurd hi (lt_irrefl _)
        · exact absurd hi (by decide)
      · have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0
        simp [secretaryAlgoStrictRule]
    have hpay_le : corSecretarySCWeakGePayment mode 1 v s' 1 ≤ 5 := by
      unfold corSecretarySCWeakGePayment
      rw [hdev_win]
      simp only [↓reduceIte]
      refine csInf_le ⟨0, fun r hr ↦ by rcases hr with ⟨z, -, rfl⟩; exact NNReal.coe_nonneg _⟩ ?_
      refine ⟨0, fun i hi ↦ ?_, ?_⟩
      · have hi0 : i = 0 := by fin_cases i <;> simp_all
        subst hi0
        simp [v, v0, v1]
      · cases mode <;> simp [v, v1]
    have hpay_lose : corSecretarySCWeakGePayment mode 1 v s 1 = 0 := by
      simp [corSecretarySCWeakGePayment, htrue_lose]
    have hval1 : (effectiveVal mode v 1 s : ℝ) = 10 := by
      cases mode <;> simp [v, v1, s] <;> norm_num
    rw [agentUtility_eq, agentUtility_eq] at hdev
    rw [htrue_lose, hdev_win, hpay_lose, hval1] at hdev
    simp only [Bool.false_eq_true, ↓reduceIte] at hdev
    linarith

end Papers.arxiv_2404_06293

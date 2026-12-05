module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.MessageAdversaries
public import Papers.arxiv_2411_07106.SeparationAndLimits
public import Papers.arxiv_2411_07106.Broadcastability

/-!
# Section 7.2.5 One-Message Lossy-Link Model

Formalization of the one-message lossy-link model (`oneMessageLLModel`, `§7.2.5`,
`sec:onemessage`), including the silent pattern `etaPat`, single-message patterns `alphaPat` and
`betaPat`, exact $l$-view and $r$-view distances, limit-point convergence showing the impossibility
of non-uniform and uniform terminating consensus via `cor:consensusseparation`, exact
characterization of the global decision of `oneMsgAlg`, and vanishing non-uniform diameter of the
decision sets on the `(false, true)` initial-value fiber (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Set
open scoped Topology

section OneMessagePatterns

/-- The all-silent communication pattern `η = {—}^ω` (`§7.2.5`). -/
def etaPat : CommPattern TwoProc := fun _ ↦ LLStep.silent.toGraph

/-- Definitional unfolding of `etaPat`. -/
theorem etaPat_def : etaPat = fun _ ↦ LLStep.silent.toGraph := by rfl

/-- Pointwise evaluation of `etaPat`. -/
@[simp] theorem etaPat_apply (t : ℕ) : etaPat t = LLStep.silent.toGraph := by rfl

/-- Single left-to-right communication pattern `α_i = {—}^i → {—}^ω` (`§7.2.5`). -/
def alphaPat (i : ℕ) : CommPattern TwoProc :=
  fun t ↦ if t = i then LLStep.toRight.toGraph else LLStep.silent.toGraph

/-- Definitional unfolding of `alphaPat`. -/
theorem alphaPat_def (i : ℕ) :
    alphaPat i = fun t ↦ if t = i then LLStep.toRight.toGraph else LLStep.silent.toGraph := by
  rfl

/-- Pointwise evaluation of `alphaPat`. -/
@[simp] theorem alphaPat_apply (i t : ℕ) :
    alphaPat i t = if t = i then LLStep.toRight.toGraph else LLStep.silent.toGraph := by rfl

/-- Single right-to-left communication pattern `β_i = {—}^i ← {—}^ω` (`§7.2.5`). -/
def betaPat (i : ℕ) : CommPattern TwoProc :=
  fun t ↦ if t = i then LLStep.toLeft.toGraph else LLStep.silent.toGraph

/-- Definitional unfolding of `betaPat`. -/
theorem betaPat_def (i : ℕ) :
    betaPat i = fun t ↦ if t = i then LLStep.toLeft.toGraph else LLStep.silent.toGraph := by
  rfl

/-- Pointwise evaluation of `betaPat`. -/
@[simp] theorem betaPat_apply (i t : ℕ) :
    betaPat i t = if t = i then LLStep.toLeft.toGraph else LLStep.silent.toGraph := by rfl

/-- Every `alphaPat i` belongs to `oneMessageLLPatterns`. -/
theorem alphaPat_mem_oneMessageLLPatterns (i : ℕ) : alphaPat i ∈ oneMessageLLPatterns :=
  mem_oneMessageLLPatterns_iff.mpr
    ⟨i, Or.inl (by simp), fun t ht ↦ (isSilentGraph_iff _).mpr (by simp [ht])⟩

/-- Every `betaPat i` belongs to `oneMessageLLPatterns`. -/
theorem betaPat_mem_oneMessageLLPatterns (i : ℕ) : betaPat i ∈ oneMessageLLPatterns :=
  mem_oneMessageLLPatterns_iff.mpr
    ⟨i, Or.inr (by simp), fun t ht ↦ (isSilentGraph_iff _).mpr (by simp [ht])⟩

private lemma toRight_ne_toLeft : LLStep.toRight.toGraph ≠ LLStep.toLeft.toGraph := by
  intro h
  have h1 := congrFun (congrFun h .left) .right
  simp at h1

private lemma toRight_ne_silent : LLStep.toRight.toGraph ≠ LLStep.silent.toGraph := by
  intro h
  have h1 := congrFun (congrFun h .left) .right
  simp at h1

private lemma toLeft_ne_silent : LLStep.toLeft.toGraph ≠ LLStep.silent.toGraph := by
  intro h
  have h1 := congrFun (congrFun h .right) .left
  simp at h1

/-- Characterization of `oneMessageLLPatterns`: every pattern is `alphaPat i` or `betaPat i`. -/
theorem mem_oneMessageLLPatterns_iff_exists_alphaPat_or_betaPat (G : CommPattern TwoProc) :
    G ∈ oneMessageLLPatterns ↔ ∃ i : ℕ, G = alphaPat i ∨ G = betaPat i := by
  rw [mem_oneMessageLLPatterns_iff]
  constructor
  · rintro ⟨t₀, hmsg, hrest⟩
    rcases hmsg with hR | hL
    · refine ⟨t₀, Or.inl ?_⟩
      funext t
      by_cases ht : t = t₀
      · subst ht; simp [hR]
      · simp [ht, (isSilentGraph_iff (G t)).mp (hrest t ht)]
    · refine ⟨t₀, Or.inr ?_⟩
      funext t
      by_cases ht : t = t₀
      · subst ht; simp [hL]
      · simp [ht, (isSilentGraph_iff (G t)).mp (hrest t ht)]
  · rintro ⟨i, rfl | rfl⟩
    · exact mem_oneMessageLLPatterns_iff.mp (alphaPat_mem_oneMessageLLPatterns i)
    · exact mem_oneMessageLLPatterns_iff.mp (betaPat_mem_oneMessageLLPatterns i)

theorem alphaPat_ne_betaPat (i k : ℕ) : alphaPat i ≠ betaPat k := by
  intro h
  have hi := congrFun h i
  by_cases hik : i = k
  · subst hik
    simp only [alphaPat_apply, betaPat_apply, ↓reduceIte] at hi
    exact toRight_ne_toLeft hi
  · simp only [alphaPat_apply, betaPat_apply, ↓reduceIte, hik] at hi
    exact toRight_ne_silent hi

theorem alphaPat_injective : Function.Injective alphaPat := by
  intro i j h
  by_contra hne
  have hi := congrFun h i
  simp only [alphaPat_apply, ↓reduceIte, hne] at hi
  exact toRight_ne_silent hi

theorem betaPat_injective : Function.Injective betaPat := by
  intro i j h
  by_contra hne
  have hi := congrFun h i
  simp only [betaPat_apply, ↓reduceIte, hne] at hi
  exact toLeft_ne_silent hi

end OneMessagePatterns

section ViewDistances

private lemma syncLocalView_eq_of_no_incoming_le {V : Type*} (I : TwoProc → V)
    {G₁ G₂ : CommPattern TwoProc} {p : TwoProc} {m : ℕ}
    (hno : ∀ r < m, ¬ G₁ r p.other p ∧ ¬ G₂ r p.other p) :
    ∀ t ≤ m, syncLocalView I G₁ t p = syncLocalView I G₂ t p := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
      have htm : t < m := ht
      have h12 := hno t htm
      simp only [syncLocalView_succ, SyncLocalView.step.injEq]
      funext q
      rcases TwoProc.eq_or_eq_other p q with rfl | rfl
      · simp [ih (Nat.le_of_lt htm)]
      · simp [TwoProc.other_ne p, h12.1, h12.2]

private lemma syncLocalView_ne_succ_of_xor {V : Type*} (I : TwoProc → V)
    {G₁ G₂ : CommPattern TwoProc} {p : TwoProc} {m : ℕ}
    (hxor : ¬ (G₁ m p.other p ↔ G₂ m p.other p)) :
    syncLocalView I G₁ (m + 1) p ≠ syncLocalView I G₂ (m + 1) p := by
  intro h
  rw [syncLocalView_succ, syncLocalView_succ] at h
  have hq := congrFun (SyncLocalView.step.inj h) p.other
  by_cases h1 : G₁ m p.other p <;> by_cases h2 : G₂ m p.other p
  · exact hxor ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · simp [TwoProc.other_ne p, h1, h2] at hq
  · simp [TwoProc.other_ne p, h1, h2] at hq
  · exact hxor ⟨fun h' ↦ False.elim (h1 h'), fun h' ↦ False.elim (h2 h')⟩

private lemma viewDist_eq_zero_of_no_incoming {V : Type*} (I : TwoProc → V)
    {G₁ G₂ : CommPattern TwoProc} {p : TwoProc}
    (hno : ∀ r : ℕ, ¬ G₁ r p.other p ∧ ¬ G₂ r p.other p) :
    (oneMessageLLModel V).toSystemModel.viewDist p (syncExec I G₁) (syncExec I G₂) = 0 := by
  rw [oneMessageLLModel_toSystemModel, SystemModel.viewDist_eq_zero_iff]
  intro t
  refine ⟨?_, by simp, by simp⟩
  rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
  exact syncLocalView_eq_of_no_incoming_le I (fun r _ ↦ hno r) t le_rfl

private lemma viewDist_eq_inv_two_pow_of_first_diff {V : Type*} (I : TwoProc → V)
    {G₁ G₂ : CommPattern TwoProc} {p : TwoProc} {m : ℕ}
    (hno : ∀ r < m, ¬ G₁ r p.other p ∧ ¬ G₂ r p.other p)
    (hxor : ¬ (G₁ m p.other p ↔ G₂ m p.other p)) :
    (oneMessageLLModel V).toSystemModel.viewDist p (syncExec I G₁) (syncExec I G₂) =
      (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
  classical
  let M := (oneMessageLLModel V).toSystemModel
  have hm_pos : 0 < M.configViewDist p (syncExec I G₁ (m + 1)) (syncExec I G₂ (m + 1)) := by
    rw [M.configViewDist_pos_iff]
    rintro ⟨hind, _⟩
    dsimp only [M] at hind
    rw [oneMessageLLModel_toSystemModel, maSystemModel_indist_iff, localView_syncExec,
      localView_syncExec] at hind
    exact syncLocalView_ne_succ_of_xor I hxor hind
  have hex : ∃ t : ℕ, 0 < M.configViewDist p (syncExec I G₁ t) (syncExec I G₂ t) :=
    ⟨m + 1, hm_pos⟩
  have hfind : Nat.find hex = m + 1 := by
    refine (Nat.find_eq_iff hex).mpr ⟨hm_pos, fun t ht ↦ ?_⟩
    rw [M.configViewDist_pos_iff, not_not]
    refine ⟨?_, by simp [M, oneMessageLLModel_toSystemModel],
      by simp [M, oneMessageLLModel_toSystemModel]⟩
    dsimp only [M]
    rw [oneMessageLLModel_toSystemModel, maSystemModel_indist_iff, localView_syncExec,
      localView_syncExec]
    exact syncLocalView_eq_of_no_incoming_le I hno t (Nat.lt_succ_iff.mp ht)
  change M.viewDist p (syncExec I G₁) (syncExec I G₂) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
  rw [M.viewDist_apply, Metric.sequenceMinDist_apply, dite_eq_left hex, hfind]

private lemma not_alphaPat_right_left (i r : ℕ) : ¬ alphaPat i r TwoProc.left.other .left := by
  by_cases h : r = i <;> simp [h]

private lemma not_betaPat_left_right (i r : ℕ) : ¬ betaPat i r TwoProc.right.other .right := by
  by_cases h : r = i <;> simp [h]

private lemma not_etaPat_other (p : TwoProc) (r : ℕ) : ¬ etaPat r p.other p := by
  cases p <;> simp

private lemma alphaPat_left_right_iff (i r : ℕ) :
    alphaPat i r TwoProc.right.other .right ↔ r = i := by
  by_cases h : r = i <;> simp [h]

private lemma betaPat_right_left_iff (i r : ℕ) :
    betaPat i r TwoProc.left.other .left ↔ r = i := by
  by_cases h : r = i <;> simp [h]

/-- `d_l(α_i, η) = 0`: process `.left` receives no messages in `alphaPat i` or `etaPat`. -/
theorem viewDist_left_alpha_eta {V : Type*} (I : TwoProc → V) (i : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .left
      (syncExec I (alphaPat i)) (syncExec I etaPat) = 0 :=
  viewDist_eq_zero_of_no_incoming I fun r ↦ ⟨not_alphaPat_right_left i r, not_etaPat_other .left r⟩

/-- `d_r(β_i, η) = 0`: process `.right` receives no messages in `betaPat i` or `etaPat`. -/
theorem viewDist_right_beta_eta {V : Type*} (I : TwoProc → V) (i : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .right
      (syncExec I (betaPat i)) (syncExec I etaPat) = 0 :=
  viewDist_eq_zero_of_no_incoming I fun r ↦ ⟨not_betaPat_left_right i r, not_etaPat_other .right r⟩

/-- `d_l(α_i, α_j) = 0`: process `.left` receives no messages in any `alphaPat`. -/
theorem viewDist_left_alpha_alpha {V : Type*} (I : TwoProc → V) (i j : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .left
      (syncExec I (alphaPat i)) (syncExec I (alphaPat j)) = 0 :=
  viewDist_eq_zero_of_no_incoming I fun r ↦
    ⟨not_alphaPat_right_left i r, not_alphaPat_right_left j r⟩

/-- `d_r(β_i, β_j) = 0`: process `.right` receives no messages in any `betaPat`. -/
theorem viewDist_right_beta_beta {V : Type*} (I : TwoProc → V) (i j : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .right
      (syncExec I (betaPat i)) (syncExec I (betaPat j)) = 0 :=
  viewDist_eq_zero_of_no_incoming I fun r ↦
    ⟨not_betaPat_left_right i r, not_betaPat_left_right j r⟩

/-- `d_r(α_i, η) = 2^{-(i+1)}`. -/
theorem viewDist_right_alpha_eta {V : Type*} (I : TwoProc → V) (i : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .right
      (syncExec I (alphaPat i)) (syncExec I etaPat) = (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
  viewDist_eq_inv_two_pow_of_first_diff I
    (fun r hr ↦ ⟨fun h ↦ hr.ne ((alphaPat_left_right_iff i r).mp h), not_etaPat_other .right r⟩)
    (fun heq ↦ not_etaPat_other .right i (heq.mp ((alphaPat_left_right_iff i i).mpr rfl)))

/-- `d_l(β_i, η) = 2^{-(i+1)}`. -/
theorem viewDist_left_beta_eta {V : Type*} (I : TwoProc → V) (i : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .left
      (syncExec I (betaPat i)) (syncExec I etaPat) = (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
  viewDist_eq_inv_two_pow_of_first_diff I
    (fun r hr ↦ ⟨fun h ↦ hr.ne ((betaPat_right_left_iff i r).mp h), not_etaPat_other .left r⟩)
    (fun heq ↦ not_etaPat_other .left i (heq.mp ((betaPat_right_left_iff i i).mpr rfl)))

/-- `d_r(α_i, α_{i+k+1}) = 2^{-(i+1)}`. -/
theorem viewDist_right_alpha_alpha {V : Type*} (I : TwoProc → V) (i k : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .right
      (syncExec I (alphaPat i)) (syncExec I (alphaPat (i + k + 1))) =
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
  viewDist_eq_inv_two_pow_of_first_diff I
    (fun r hr ↦ ⟨fun h ↦ hr.ne ((alphaPat_left_right_iff i r).mp h),
      fun h ↦ (by omega : r ≠ i + k + 1) ((alphaPat_left_right_iff (i + k + 1) r).mp h)⟩)
    (fun heq ↦ (by omega : i ≠ i + k + 1)
      ((alphaPat_left_right_iff (i + k + 1) i).mp (heq.mp ((alphaPat_left_right_iff i i).mpr rfl))))

/-- `d_l(β_i, β_{i+k+1}) = 2^{-(i+1)}` (note paper's index typo `d_r(β_i, β_k)`). -/
theorem viewDist_left_beta_beta {V : Type*} (I : TwoProc → V) (i k : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .left
      (syncExec I (betaPat i)) (syncExec I (betaPat (i + k + 1))) =
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
  viewDist_eq_inv_two_pow_of_first_diff I
    (fun r hr ↦ ⟨fun h ↦ hr.ne ((betaPat_right_left_iff i r).mp h),
      fun h ↦ (by omega : r ≠ i + k + 1) ((betaPat_right_left_iff (i + k + 1) r).mp h)⟩)
    (fun heq ↦ (by omega : i ≠ i + k + 1)
      ((betaPat_right_left_iff (i + k + 1) i).mp (heq.mp ((betaPat_right_left_iff i i).mpr rfl))))

/-- `d_l(α_i, β_k) = 2^{-(k+1)}`. -/
theorem viewDist_left_alpha_beta {V : Type*} (I : TwoProc → V) (i k : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .left
      (syncExec I (alphaPat i)) (syncExec I (betaPat k)) =
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
  viewDist_eq_inv_two_pow_of_first_diff I
    (fun r hr ↦ ⟨not_alphaPat_right_left i r,
      fun h ↦ hr.ne ((betaPat_right_left_iff k r).mp h)⟩)
    (fun heq ↦ not_alphaPat_right_left i k (heq.mpr ((betaPat_right_left_iff k k).mpr rfl)))

/-- `d_r(α_k, β_i) = 2^{-(k+1)}` (note paper's index typo `d_r(α_i, β_k)`). -/
theorem viewDist_right_alpha_beta {V : Type*} (I : TwoProc → V) (k i : ℕ) :
    (oneMessageLLModel V).toSystemModel.viewDist .right
      (syncExec I (alphaPat k)) (syncExec I (betaPat i)) =
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
  viewDist_eq_inv_two_pow_of_first_diff I
    (fun r hr ↦ ⟨fun h ↦ hr.ne ((alphaPat_left_right_iff k r).mp h),
      not_betaPat_left_right i r⟩)
    (fun heq ↦ not_betaPat_left_right i k (heq.mp ((alphaPat_left_right_iff k k).mpr rfl)))

end ViewDistances

section ConvergenceAndDecision

/-- `k ↦ syncExec I (betaPat k)` converges to `syncExec I (alphaPat i)` in the `.left`-view
topology (`§7.2.5`). -/
theorem tendsto_beta_alpha_viewDist_left {V : Type*} (I : TwoProc → V) (i : ℕ) :
    Filter.Tendsto (fun k ↦ syncExec I (betaPat k)) Filter.atTop
      (@nhds (ℕ → SyncConfig TwoProc V)
        (Metric.weakMetricTopology ((oneMessageLLModel V).toSystemModel.viewDist .left))
        (syncExec I (alphaPat i))) := by
  refine tendsto_weakMetricTopology_of_lt_inv_two_pow fun k ↦ ?_
  rw [viewDist_left_alpha_beta I i k]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

/-- `k ↦ syncExec I (alphaPat k)` converges to `syncExec I (betaPat i)` in the `.right`-view
topology (`§7.2.5`). -/
theorem tendsto_alpha_beta_viewDist_right {V : Type*} (I : TwoProc → V) (i : ℕ) :
    Filter.Tendsto (fun k ↦ syncExec I (alphaPat k)) Filter.atTop
      (@nhds (ℕ → SyncConfig TwoProc V)
        (Metric.weakMetricTopology ((oneMessageLLModel V).toSystemModel.viewDist .right))
        (syncExec I (betaPat i))) := by
  refine tendsto_weakMetricTopology_of_lt_inv_two_pow fun k ↦ ?_
  rw [SystemModel.viewDist_symm, viewDist_right_alpha_beta I k i]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

private lemma syncHeard_eq_singleton_of_never_twoProc {G : CommPattern TwoProc} {p : TwoProc}
    (hnever : ∀ t : ℕ, ¬ G t p.other p) (t : ℕ) : syncHeard G t p = {p} := by
  induction t with
  | zero => simp
  | succ t ih =>
      ext x
      simp only [mem_syncHeard_succ_iff, mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨p, Or.inl rfl, by rw [ih, hx]; exact Set.mem_singleton p⟩⟩
      rintro ⟨q, hq, hxq⟩
      rcases TwoProc.eq_or_eq_other p q with rfl | rfl
      · rwa [ih, mem_singleton_iff] at hxq
      · exact False.elim (hq.elim (TwoProc.other_ne p) (hnever t))

/-- Any stabilizing consensus algorithm on `oneMessageLLModel V` stabilizes to `I sender` on a
single-message pattern sent by `sender`. -/
theorem stabGlobalDecision_oneMessageLL_eq_init_sender {V : Type*}
    (Δ : TwoProc → SyncConfig TwoProc V → V)
    (hΔ : (oneMessageLLModel V).toSystemModel.SolvesStabilizing Δ)
    {I : TwoProc → V} (sender : TwoProc) (i : ℕ)
    (hadm : syncExec I (if sender = .left then alphaPat i else betaPat i) ∈
      (oneMessageLLModel V).toSystemModel.admissible) :
    (oneMessageLLModel V).toSystemModel.stabGlobalDecision Δ hΔ
      ⟨syncExec I (if sender = .left then alphaPat i else betaPat i), hadm⟩ =
      I sender := by
  let M := (oneMessageLLModel V).toSystemModel
  let G : CommPattern TwoProc := if sender = .left then alphaPat i else betaPat i
  have hG : G ∈ oneMessageLLPatterns := by
    cases sender
    · simpa [G] using alphaPat_mem_oneMessageLLPatterns i
    · simpa [G] using betaPat_mem_oneMessageLLPatterns i
  have hadm_const : syncExec (fun _ ↦ I sender) G ∈ M.admissible := by
    dsimp only [M]
    rw [oneMessageLLModel_toSystemModel, maSystemModel_admissible_iff]
    exact ⟨fun _ ↦ I sender, G, hG, rfl⟩
  let γ_const : M.admissible := ⟨syncExec (fun _ ↦ I sender) G, hadm_const⟩
  have hnever : ∀ r : ℕ, ¬ G r sender.other sender := fun r ↦ by
    cases sender
    · simpa [G] using not_alphaPat_right_left i r
    · simpa [G] using not_betaPat_left_right i r
  have hind : ∀ t : ℕ, M.indist sender (syncExec I G t) (γ_const.1 t) := fun t ↦ by
    dsimp only [M, γ_const]
    rw [oneMessageLLModel_toSystemModel, maSystemModel_indist_iff, localView_syncExec,
      localView_syncExec]
    refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
    rw [syncHeard_eq_singleton_of_never_twoProc hnever t, mem_singleton_iff] at hq
    subst hq
    rfl
  have hdec := M.stabGlobalDecision_eq_of_forall_indist hΔ
    (γ := ⟨syncExec I G, hadm⟩) (δ := γ_const)
    (by simp [M, oneMessageLLModel_toSystemModel])
    (by simp [M, oneMessageLLModel_toSystemModel]) hind
  have hval : M.IsValent (I sender) γ_const.1 :=
    (M.isValent_iff).mpr ⟨hadm_const, fun p ↦ by
      simp [M, γ_const, oneMessageLLModel_toSystemModel]⟩
  exact hdec.trans (M.stabGlobalDecision_eq_of_isValent hΔ hval)

/-- Exact global decision characterization for `oneMsgAlg` on `oneMessageLLModel V`: every
admissible execution stabilizes to `I sender` (`§7.2.5`). -/
theorem stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff {V : Type*}
    (γ : (oneMessageLLModel V).toSystemModel.admissible) (v : V) :
    (oneMessageLLModel V).toSystemModel.stabGlobalDecision oneMsgAlg
        (oneMsgAlg_solvesStabilizing_oneMessageLL V) γ = v ↔
      ∃ I : TwoProc → V, ∃ sender : TwoProc, ∃ i : ℕ,
        γ.1 = syncExec I (if sender = .left then alphaPat i else betaPat i) ∧
        I sender = v := by
  constructor
  · intro hv
    obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp
      (by simpa [oneMessageLLModel_toSystemModel] using γ.2)
    obtain ⟨i, rfl | rfl⟩ := (mem_oneMessageLLPatterns_iff_exists_alphaPat_or_betaPat G).mp hG
    · refine ⟨I, .left, i, hγeq, ?_⟩
      have hadm : syncExec I (if TwoProc.left = .left then alphaPat i else betaPat i) ∈
          (oneMessageLLModel V).toSystemModel.admissible := by
        simpa [hγeq] using γ.2
      have hγ' : γ = ⟨syncExec I (if TwoProc.left = .left then alphaPat i else betaPat i),
          hadm⟩ := Subtype.ext (by simpa using hγeq)
      rw [← hv, hγ']
      exact (stabGlobalDecision_oneMessageLL_eq_init_sender oneMsgAlg
        (oneMsgAlg_solvesStabilizing_oneMessageLL V) .left i hadm).symm
    · refine ⟨I, .right, i, hγeq, ?_⟩
      have hadm : syncExec I (if TwoProc.right = .left then alphaPat i else betaPat i) ∈
          (oneMessageLLModel V).toSystemModel.admissible := by
        simpa [hγeq] using γ.2
      have hγ' : γ = ⟨syncExec I (if TwoProc.right = .left then alphaPat i else betaPat i),
          hadm⟩ := Subtype.ext (by simpa using hγeq)
      rw [← hv, hγ']
      exact (stabGlobalDecision_oneMessageLL_eq_init_sender oneMsgAlg
        (oneMsgAlg_solvesStabilizing_oneMessageLL V) .right i hadm).symm
  · rintro ⟨I, sender, i, hγeq, hIv⟩
    have hadm : syncExec I (if sender = .left then alphaPat i else betaPat i) ∈
        (oneMessageLLModel V).toSystemModel.admissible := hγeq ▸ γ.2
    have hγ' : γ = ⟨syncExec I (if sender = .left then alphaPat i else betaPat i), hadm⟩ :=
      Subtype.ext hγeq
    rw [hγ']
    exact (stabGlobalDecision_oneMessageLL_eq_init_sender oneMsgAlg
      (oneMsgAlg_solvesStabilizing_oneMessageLL V) sender i hadm).trans hIv

end ConvergenceAndDecision

section ImpossibilityAndDiameter

private lemma oneMsg_admissible_alphaPat {V : Type*} (I : TwoProc → V) (i : ℕ) :
    syncExec I (alphaPat i) ∈ (oneMessageLLModel V).toSystemModel.admissible := by
  rw [oneMessageLLModel_toSystemModel, maSystemModel_admissible_iff]
  exact ⟨I, alphaPat i, alphaPat_mem_oneMessageLLPatterns i, rfl⟩

private lemma oneMsg_admissible_betaPat {V : Type*} (I : TwoProc → V) (i : ℕ) :
    syncExec I (betaPat i) ∈ (oneMessageLLModel V).toSystemModel.admissible := by
  rw [oneMessageLLModel_toSystemModel, maSystemModel_admissible_iff]
  exact ⟨I, betaPat i, betaPat_mem_oneMessageLLPatterns i, rfl⟩

private lemma oneMsg_obExec_mem {V : Type*} (γ : ℕ → SyncConfig TwoProc V) (p : TwoProc) :
    p ∈ (oneMessageLLModel V).toSystemModel.obExec γ := by
  rw [oneMessageLLModel_toSystemModel, maSystemModel_obExec]
  exact Set.mem_univ p

/-- Any two `alphaPat` executions with the same input assignment have zero `nonunifDist`. -/
theorem nonunifDist_alpha_alpha {V : Type*} (I : TwoProc → V) (i j : ℕ) :
    (oneMessageLLModel V).toSystemModel.nonunifDist
      (syncExec I (alphaPat i)) (syncExec I (alphaPat j)) = 0 :=
  le_antisymm
    (((oneMessageLLModel V).toSystemModel.nonunifDist_le_viewDist
      ⟨oneMsg_obExec_mem _ .left, oneMsg_obExec_mem _ .left⟩).trans_eq
      (viewDist_left_alpha_alpha I i j))
    ((oneMessageLLModel V).toSystemModel.nonunifDist_nonneg _ _)

/-- Any two `betaPat` executions with the same input assignment have zero `nonunifDist`. -/
theorem nonunifDist_beta_beta {V : Type*} (I : TwoProc → V) (i j : ℕ) :
    (oneMessageLLModel V).toSystemModel.nonunifDist
      (syncExec I (betaPat i)) (syncExec I (betaPat j)) = 0 :=
  le_antisymm
    (((oneMessageLLModel V).toSystemModel.nonunifDist_le_viewDist
      ⟨oneMsg_obExec_mem _ .right, oneMsg_obExec_mem _ .right⟩).trans_eq
      (viewDist_right_beta_beta I i j))
    ((oneMessageLLModel V).toSystemModel.nonunifDist_nonneg _ _)

private lemma nonunifDist_const_alpha_eq_zero {V : Type*} (I : TwoProc → V) (i : ℕ) :
    (oneMessageLLModel V).toSystemModel.nonunifDist
      (syncExec (fun _ ↦ I .left) (alphaPat i)) (syncExec I (alphaPat i)) = 0 := by
  refine le_antisymm ?_ ((oneMessageLLModel V).toSystemModel.nonunifDist_nonneg _ _)
  refine ((oneMessageLLModel V).toSystemModel.nonunifDist_le_viewDist
    ⟨oneMsg_obExec_mem _ .left, oneMsg_obExec_mem _ .left⟩).trans_eq ?_
  rw [oneMessageLLModel_toSystemModel, SystemModel.viewDist_eq_zero_iff]
  intro t
  refine ⟨?_, by simp, by simp⟩
  rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
  refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
  rw [syncHeard_eq_singleton_of_never_twoProc (not_alphaPat_right_left i) t, mem_singleton_iff]
    at hq
  subst hq
  rfl

private lemma nonunifDist_const_beta_eq_zero {V : Type*} (I : TwoProc → V) (k : ℕ) :
    (oneMessageLLModel V).toSystemModel.nonunifDist
      (syncExec (fun _ ↦ I .right) (betaPat k)) (syncExec I (betaPat k)) = 0 := by
  refine le_antisymm ?_ ((oneMessageLLModel V).toSystemModel.nonunifDist_nonneg _ _)
  refine ((oneMessageLLModel V).toSystemModel.nonunifDist_le_viewDist
    ⟨oneMsg_obExec_mem _ .right, oneMsg_obExec_mem _ .right⟩).trans_eq ?_
  rw [oneMessageLLModel_toSystemModel, SystemModel.viewDist_eq_zero_iff]
  intro t
  refine ⟨?_, by simp, by simp⟩
  rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
  refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
  rw [syncHeard_eq_singleton_of_never_twoProc (not_betaPat_left_right k) t, mem_singleton_iff]
    at hq
  subst hq
  rfl

/-- Non-uniform terminating consensus is unsolvable in the one-message lossy-link model for any
finite nontrivial value set `V` (`§7.2.5`, via `cor:consensusseparation`). -/
theorem oneMessageLLModel_not_solvesNonUnifTerminating (V : Type*) [Finite V] [Nontrivial V] :
    ¬ ∃ Δ : TwoProc → SyncConfig TwoProc V → Option V,
      (oneMessageLLModel V).toSystemModel.SolvesNonUnifTerminating Δ := by
  rintro ⟨Δ, hΔ⟩
  let M := (oneMessageLLModel V).toSystemModel
  obtain ⟨part, hlim, hdisj, hcov, hval⟩ :=
    (M.solvesNonUnifTerminating_iff_no_limit_point).mp ⟨Δ, hΔ⟩
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  have hcl : ∀ v, @IsClopen M.admissible M.nonunifTopology (part v) :=
    (@no_limit_point_iff_isClopen_partition M.admissible V M.nonunifTopology _ part hdisj hcov).mp
      hlim
  have hnofair : ¬ ∃ ρ : M.admissible, IsFairLimit M.nonunifTopology part ρ :=
    ((M.nonunif_no_limit_point_iff_no_fair_no_unfair hdisj hcov).mp hlim).1
  obtain ⟨v₀, v₁, hvne⟩ := exists_pair_ne V
  let I₀₁ : TwoProc → V := fun p ↦ match p with | .left => v₀ | .right => v₁
  have hmem_of_zero : ∀ {v : V} {x y : M.admissible},
      x ∈ part v → M.nonunifDist x.1 y.1 = 0 → y ∈ part v := by
    intro v x y hx h0
    have hopen : @IsOpen M.admissible M.nonunifTopology (part v) := (hcl v).2
    rw [M.nonunifTopology_def] at hopen
    obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hopen) x hx
    exact hball (by rw [QuasiUniformity.mem_forwardOpenBall, h0]; exact hr)
  let γ₀ : M.admissible := ⟨syncExec (fun _ ↦ v₀) (alphaPat 0), oneMsg_admissible_alphaPat _ 0⟩
  let α₀ : M.admissible := ⟨syncExec I₀₁ (alphaPat 0), oneMsg_admissible_alphaPat I₀₁ 0⟩
  have hγ₀_val : M.IsValent v₀ γ₀.1 :=
    (M.isValent_iff).mpr ⟨γ₀.2, fun p ↦ by simp [M, γ₀, oneMessageLLModel_toSystemModel]⟩
  have hα₀_mem : α₀ ∈ part v₀ :=
    hmem_of_zero (hval v₀ γ₀ hγ₀_val) (nonunifDist_const_alpha_eq_zero I₀₁ 0)
  let β : ℕ → M.admissible := fun k ↦
    ⟨syncExec I₀₁ (betaPat k), oneMsg_admissible_betaPat I₀₁ k⟩
  have hβ_mem : ∀ k : ℕ, β k ∈ part v₁ := fun k ↦ by
    let δk : M.admissible :=
      ⟨syncExec (fun _ ↦ v₁) (betaPat k), oneMsg_admissible_betaPat _ k⟩
    have hδk_val : M.IsValent v₁ δk.1 :=
      (M.isValent_iff).mpr ⟨δk.2, fun p ↦ by simp [M, δk, oneMessageLLModel_toSystemModel]⟩
    exact hmem_of_zero (hval v₁ δk hδk_val) (nonunifDist_const_beta_eq_zero I₀₁ k)
  have hβ_tendsto : Filter.Tendsto β Filter.atTop (@nhds M.admissible M.nonunifTopology α₀) :=
    M.tendsto_nonunifTopology_of_viewDist_eq_zero (p := .left) (ρ := α₀)
      (ρ' := syncExec I₀₁ (alphaPat 0))
      (M.viewDist_self_eq_zero (oneMsg_obExec_mem _ .left))
      (fun k ↦ oneMsg_obExec_mem _ .left)
      (tendsto_beta_alpha_viewDist_left I₀₁ 0)
  exact hnofair ⟨α₀, (isFairLimit_iff M.nonunifTopology part α₀).mpr
    ⟨v₀, v₁, hvne, fun _ ↦ α₀, β, fun _ ↦ hα₀_mem, hβ_mem, tendsto_const_nhds, hβ_tendsto⟩⟩

/-- Uniform terminating consensus is unsolvable in the one-message lossy-link model for any
finite nontrivial value set `V` (`§7.2.5`). -/
theorem oneMessageLLModel_not_solvesUnifTerminating (V : Type*) [Finite V] [Nontrivial V] :
    ¬ ∃ Δ : TwoProc → SyncConfig TwoProc V → Option V,
      (oneMessageLLModel V).toSystemModel.SolvesUnifTerminating Δ :=
  fun ⟨Δ, hΔ⟩ ↦ oneMessageLLModel_not_solvesNonUnifTerminating V ⟨Δ, hΔ.solvesNonUnifTerminating⟩

/-- On the `(false, true)` initial-value fiber in `oneMessageLLModel Bool`, each decision set
`fiber ∩ Σ_v` (`v = false` and `v = true`) has `nonunifDist`-diameter `0` (`§7.2.5`). -/
theorem execDiameter_nonunifDist_oneMessageLL_fiber_eq_zero (v : Bool) :
    execDiameter
      (fun γ δ : (oneMessageLLModel Bool).toSystemModel.admissible ↦
        (oneMessageLLModel Bool).toSystemModel.nonunifDist γ.1 δ.1)
      ({ γ : (oneMessageLLModel Bool).toSystemModel.admissible |
          (oneMessageLLModel Bool).toSystemModel.execInitVal γ.1 =
            (fun p : TwoProc ↦ match p with | .left => false | .right => true) } ∩
        (((oneMessageLLModel Bool).toSystemModel.stabGlobalDecision oneMsgAlg
            (oneMsgAlg_solvesStabilizing_oneMessageLL Bool)) ⁻¹' {v})) = 0 := by
  let I₀₁ : TwoProc → Bool := fun p ↦ match p with | .left => false | .right => true
  refine le_antisymm (execDiameter_le_of_bdd le_rfl fun γ hγ δ hδ ↦ ?_)
    (execDiameter_nonneg (fun γ δ : (oneMessageLLModel Bool).toSystemModel.admissible ↦
      (oneMessageLLModel Bool).toSystemModel.nonunifDist_nonneg γ.1 δ.1) _)
  obtain ⟨I₁, s₁, i₁, hγeq, hIv₁⟩ :=
    (stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff γ v).mp hγ.2
  obtain ⟨I₂, s₂, i₂, hδeq, hIv₂⟩ :=
    (stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff δ v).mp hδ.2
  have hI₁ : I₁ = I₀₁ := by
    have hi : (oneMessageLLModel Bool).toSystemModel.execInitVal γ.1 = I₀₁ := hγ.1
    rw [hγeq, oneMessageLLModel_toSystemModel, maSystemModel_execInitVal] at hi
    exact hi
  have hI₂ : I₂ = I₀₁ := by
    have hi : (oneMessageLLModel Bool).toSystemModel.execInitVal δ.1 = I₀₁ := hδ.1
    rw [hδeq, oneMessageLLModel_toSystemModel, maSystemModel_execInitVal] at hi
    exact hi
  rw [hI₁] at hγeq hIv₁
  rw [hI₂] at hδeq hIv₂
  cases v
  · have hs₁ : s₁ = .left := by cases s₁ <;> simp_all [I₀₁]
    have hs₂ : s₂ = .left := by cases s₂ <;> simp_all [I₀₁]
    subst hs₁ hs₂
    rw [hγeq, hδeq]
    simp only [↓reduceIte]
    exact (nonunifDist_alpha_alpha I₀₁ i₁ i₂).le
  · have hs₁ : s₁ = .right := by cases s₁ <;> simp_all [I₀₁]
    have hs₂ : s₂ = .right := by cases s₂ <;> simp_all [I₀₁]
    subst hs₁ hs₂
    rw [hγeq, hδeq]
    simp only [show TwoProc.right ≠ TwoProc.left by decide, ↓reduceIte]
    exact (nonunifDist_beta_beta I₀₁ i₁ i₂).le

/-- Both decision sets `fiber ∩ Σ_false` and `fiber ∩ Σ_true` on the `(false, true)` fiber of
`oneMessageLLModel Bool` are nonempty and dense in the fiber with respect to `nonunifTopology`
(`§7.2.5`). -/
theorem oneMessageLL_fiber_nonempty_and_dense (v : Bool) :
    let M := (oneMessageLLModel Bool).toSystemModel
    let I₀₁ : TwoProc → Bool := fun p ↦ match p with | .left => false | .right => true
    let fiber : Set M.admissible := { γ | M.execInitVal γ.1 = I₀₁ }
    let decSet := fiber ∩ ((M.stabGlobalDecision oneMsgAlg
      (oneMsgAlg_solvesStabilizing_oneMessageLL Bool)) ⁻¹' {v})
    decSet.Nonempty ∧
      fiber ⊆ @closure M.admissible M.nonunifTopology decSet := by
  intro M I₀₁ fiber decSet
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let α : ℕ → M.admissible := fun i ↦ ⟨syncExec I₀₁ (alphaPat i), oneMsg_admissible_alphaPat I₀₁ i⟩
  let β : ℕ → M.admissible := fun k ↦ ⟨syncExec I₀₁ (betaPat k), oneMsg_admissible_betaPat I₀₁ k⟩
  have hα_fiber : ∀ i, α i ∈ fiber := fun i ↦ by
    simp [fiber, M, α, oneMessageLLModel_toSystemModel]
  have hβ_fiber : ∀ k, β k ∈ fiber := fun k ↦ by
    simp [fiber, M, β, oneMessageLLModel_toSystemModel]
  have hα_dec : ∀ i, α i ∈ decSet ↔ v = false := fun i ↦ by
    refine ⟨fun h ↦ ?_, fun hv ↦ ⟨hα_fiber i, ?_⟩⟩
    · have hst := h.2
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hst
      have h0 := (stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff (α i) v).mp hst
      rcases h0 with ⟨I, s, j, heq, rfl⟩
      have hI : I = I₀₁ := (syncExec_injective heq).1.symm
      have hpat := (syncExec_injective heq).2
      have hs : s = .left := by
        cases s
        · rfl
        · exact False.elim (alphaPat_ne_betaPat i j (by simpa using hpat))
      subst hs
      rw [hI]
    · subst hv
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact (stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff (α i) false).mpr
        ⟨I₀₁, .left, i, rfl, rfl⟩
  have hβ_dec : ∀ k, β k ∈ decSet ↔ v = true := fun k ↦ by
    refine ⟨fun h ↦ ?_, fun hv ↦ ⟨hβ_fiber k, ?_⟩⟩
    · have hst := h.2
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hst
      have h0 := (stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff (β k) v).mp hst
      rcases h0 with ⟨I, s, j, heq, rfl⟩
      have hI : I = I₀₁ := (syncExec_injective heq).1.symm
      have hpat := (syncExec_injective heq).2
      have hs : s = .right := by
        cases s
        · exact False.elim (alphaPat_ne_betaPat j k (by simpa using hpat.symm))
        · rfl
      subst hs
      rw [hI]
    · subst hv
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact (stabGlobalDecision_oneMsgAlg_oneMessageLL_eq_iff (β k) true).mpr
        ⟨I₀₁, .right, k, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · cases v
    · exact ⟨α 0, (hα_dec 0).mpr rfl⟩
    · exact ⟨β 0, (hβ_dec 0).mpr rfl⟩
  · intro γ hγ
    obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp
      (by simpa [M, oneMessageLLModel_toSystemModel] using γ.2)
    have hI : I = I₀₁ := by
      have hi : M.execInitVal γ.1 = I₀₁ := hγ
      rw [hγeq] at hi
      simpa [M, oneMessageLLModel_toSystemModel] using hi
    subst hI
    obtain ⟨i, rfl | rfl⟩ := (mem_oneMessageLLPatterns_iff_exists_alphaPat_or_betaPat G).mp hG
    · have hγα : γ = α i := Subtype.ext hγeq
      rw [hγα]
      cases v
      · exact subset_closure ((hα_dec i).mpr rfl)
      · have hlim : Filter.Tendsto β Filter.atTop
            (@nhds M.admissible M.nonunifTopology (α i)) :=
          M.tendsto_nonunifTopology_of_viewDist_eq_zero (p := .left) (ρ := α i)
            (ρ' := syncExec I₀₁ (alphaPat i))
            (M.viewDist_self_eq_zero (oneMsg_obExec_mem _ .left))
            (fun k ↦ oneMsg_obExec_mem _ .left)
            (tendsto_beta_alpha_viewDist_left I₀₁ i)
        exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ (hβ_dec k).mpr rfl)
    · have hγβ : γ = β i := Subtype.ext hγeq
      rw [hγβ]
      cases v
      · have hlim : Filter.Tendsto α Filter.atTop
            (@nhds M.admissible M.nonunifTopology (β i)) :=
          M.tendsto_nonunifTopology_of_viewDist_eq_zero (p := .right) (ρ := β i)
            (ρ' := syncExec I₀₁ (betaPat i))
            (M.viewDist_self_eq_zero (oneMsg_obExec_mem _ .right))
            (fun k ↦ oneMsg_obExec_mem _ .right)
            (tendsto_alpha_beta_viewDist_right I₀₁ i)
        exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ (hα_dec k).mpr rfl)
      · exact subset_closure ((hβ_dec i).mpr rfl)

end ImpossibilityAndDiameter

end Papers.arxiv_2411_07106

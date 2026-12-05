module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2407_05564.ResolvePolicy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Multi-Epoch Stochastic Execution of Algorithm 3

Constructs the canonical Ionescu–Tulcea trajectory probability space executing the re-solving
policy of Algorithm 3 (`\label{alg:resolve}` in `arXiv:2407.05564`) over `τ₀` epochs and `T`
selling periods, and proves full policy admissibility (`IsAdmissiblePolicy`) including the
conditional MNL purchase law.

## Main declarations

- `Papers.arxiv_2407_05564.EpochOutcome`: discrete outcome `(S, L)` of a single epoch.
- `Papers.arxiv_2407_05564.resolveKernel`, `resolveMeasure`: Markov transition kernel and
  canonical Ionescu–Tulcea probability measure for Algorithm 3.
- `Papers.arxiv_2407_05564.resolveAssortment`, `resolveChoice`,
  `resolvePolicy_isAdmissible`: period-level execution over `Fin T` and proof of
  `IsAdmissiblePolicy`.

## Source correspondence

- Algorithm 3: `arxiv.tex`.
- Admissible policy execution: `arxiv.tex`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section TrajectoryAndKernel

/-- Outcome `(S, L)` of a single re-solving epoch: offered assortment `S` and realized purchase
sequence `L` prior to the terminating no-purchase event. -/
structure EpochOutcome (N : ℕ) where
  /-- Offered assortment `S` during the epoch. -/
  assortment : Finset (Fin N)
  /-- Ordered list `L` of purchased items prior to the first no-purchase period. -/
  purchases : List (Fin N)
  deriving DecidableEq

lemma EpochOutcome.ext_iff {N : ℕ} (a b : EpochOutcome N) :
    a = b ↔ a.assortment = b.assortment ∧ a.purchases = b.purchases := by
  cases a; cases b; simp

instance instCountableEpochOutcome (N : ℕ) : Countable (EpochOutcome N) :=
  Function.Injective.countable
    (f := fun e : EpochOutcome N ↦ (e.assortment, e.purchases))
    fun _ _ h ↦ (EpochOutcome.ext_iff _ _).mpr ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩

instance instMeasurableSpaceEpochOutcome (N : ℕ) : MeasurableSpace (EpochOutcome N) := ⊤

instance instDiscreteMeasurableSpaceEpochOutcome (N : ℕ) :
    DiscreteMeasurableSpace (EpochOutcome N) :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical trajectory space `ℕ → EpochOutcome N`, where coordinate `k + 1` records epoch `k`
(`0 ≤ k < τ₀`) and coordinate `0` is a deterministic anchor. -/
abbrev EpochTraj (N : ℕ) : Type := ℕ → EpochOutcome N

/-- Number of epochs `τ₀ = ⌊T / (1 + ∑_i v_i x_i^F)⌋₊` in Algorithm 3. -/
noncomputable def resolveNumEpochs {N M : ℕ} (model : MNLAssortmentModel N M)
    (T : ℕ) (xF : Fin N → ℝ) : ℕ :=
  Nat.floor ((T : ℝ) / mnlDenom model xF)

lemma resolveNumEpochs_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (T : ℕ) (xF : Fin N → ℝ) :
    resolveNumEpochs model T xF = Nat.floor ((T : ℝ) / mnlDenom model xF) := by rfl

/-- Remaining integer time horizon `t_k` at the start of epoch step `k` (`0 ≤ k`) from a finite
trajectory prefix `h : Π i : Iic k, EpochOutcome N`. -/
def tRemHist {N : ℕ} (T : ℕ) : (k : ℕ) → (Π _ : Iic k, EpochOutcome N) → ℤ
  | 0, _ => (T : ℤ)
  | k + 1, h =>
      tRemHist T k (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h) -
        (epochLength (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases : ℤ)

/-- Remaining resource inventory `C_{k, j}` at epoch step `k` from trajectory prefix `h`. -/
def cRemHist {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ) :
    (k : ℕ) → (Π _ : Iic k, EpochOutcome N) → Fin M → ℝ
  | 0, _, j => C₀ j
  | k + 1, h, j =>
      cRemHist model C₀ k (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h) j -
        ∑ i : Fin N, model.A i j *
          (epochItemCount (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases i : ℝ)

lemma tRemHist_zero {N : ℕ} (T : ℕ) (h : Π _ : Iic 0, EpochOutcome N) :
    tRemHist T 0 h = (T : ℤ) := by rfl

lemma tRemHist_succ {N : ℕ} (T k : ℕ) (h : Π _ : Iic (k + 1), EpochOutcome N) :
    tRemHist T (k + 1) h =
      tRemHist T k (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h) -
        (epochLength (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases : ℤ) := by rfl

lemma cRemHist_zero {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ)
    (h : Π _ : Iic 0, EpochOutcome N) (j : Fin M) :
    cRemHist model C₀ 0 h j = C₀ j := by rfl

lemma cRemHist_succ {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ) (k : ℕ)
    (h : Π _ : Iic (k + 1), EpochOutcome N) (j : Fin M) :
    cRemHist model C₀ (k + 1) h j =
      cRemHist model C₀ k (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h) j -
        ∑ i : Fin N, model.A i j *
          (epochItemCount (h ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases i : ℝ) := by rfl

section HistoryState

variable {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ)

/-- Normalized remaining inventory `γ^{τ₀ - k}` at the start of step `k` from prefix `h`. -/
noncomputable def epochGammaHist (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) (j : Fin M) : ℝ :=
  if 0 < tRemHist T k h then cRemHist model C₀ k h j / (tRemHist T k h : ℝ) else 0

/-- Normalized remaining epoch budget `s^{τ₀ - k} = t_k / (τ₀ - k)` at the start of step `k`. -/
noncomputable def epochSHist (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) : ℝ :=
  if k < τ₀ then (tRemHist T k h : ℝ) / ((τ₀ - k : ℕ) : ℝ) else 0

/-- Re-solved fractional LP solution `x^{τ₀ - k}` at the start of step `k` from prefix `h`. -/
noncomputable def epochXHist (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) : Fin N → ℝ :=
  solvePsiLP model K (epochGammaHist model T C₀ k h) (epochSHist T τ₀ k h)

lemma epochGammaHist_def (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) (j : Fin M) :
    epochGammaHist model T C₀ k h j =
      if 0 < tRemHist T k h then cRemHist model C₀ k h j / (tRemHist T k h : ℝ) else 0 := by rfl

lemma epochSHist_def (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) :
    epochSHist T τ₀ k h =
      if k < τ₀ then (tRemHist T k h : ℝ) / ((τ₀ - k : ℕ) : ℝ) else 0 := by rfl

lemma epochXHist_def (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) :
    epochXHist model K T C₀ τ₀ k h =
      solvePsiLP model K (epochGammaHist model T C₀ k h) (epochSHist T τ₀ k h) := by rfl

lemma epochXHist_bounds (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) (i : Fin N) :
    0 ≤ epochXHist model K T C₀ τ₀ k h i ∧ epochXHist model K T C₀ τ₀ k h i ≤ 1 := by
  rw [epochXHist_def]; exact solvePsiLP_bounds model K _ _ i

lemma epochXHist_sum_le (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) :
    ∑ i : Fin N, epochXHist model K T C₀ τ₀ k h i ≤ (K : ℝ) := by
  rw [epochXHist_def]; exact solvePsiLP_sum_le model K _ _

/-- Single-epoch PMF over `EpochOutcome N` conditioned on trajectory prefix `h` up to step `k`. -/
noncomputable def resolveStepPMF (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) :
    PMF (EpochOutcome N) :=
  if k < τ₀ then
    (sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
      (epochXHist_bounds model K T C₀ τ₀ k h)
      (epochXHist_sum_le model K T C₀ τ₀ k h)).map fun SL ↦ ⟨SL.1, SL.2⟩
  else
    PMF.pure ⟨∅, []⟩

lemma resolveStepPMF_lt {k : ℕ} (hk : k < τ₀) (h : Π _ : Iic k, EpochOutcome N) :
    resolveStepPMF model K T C₀ τ₀ k h =
      (sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
        (epochXHist_bounds model K T C₀ τ₀ k h)
        (epochXHist_sum_le model K T C₀ τ₀ k h)).map fun SL ↦ ⟨SL.1, SL.2⟩ := by
  simp [resolveStepPMF, hk]

lemma resolveStepPMF_toReal_lt {k : ℕ} (hk : k < τ₀)
    (h : Π _ : Iic k, EpochOutcome N) (e : EpochOutcome N) :
    (resolveStepPMF model K T C₀ τ₀ k h e).toReal =
      ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
        (epochXHist_bounds model K T C₀ τ₀ k h)
        (epochXHist_sum_le model K T C₀ τ₀ k h))
        (e.assortment, e.purchases)).toReal := by
  rw [resolveStepPMF_lt model K T C₀ τ₀ hk h, PMF.map_apply]
  rw [tsum_eq_single (e.assortment, e.purchases)]
  · cases e; simp
  · intro SL hne
    simp [show e ≠ ⟨SL.1, SL.2⟩ from fun he ↦ hne (by cases e; cases he; rfl)]

/-- One-step Markov kernel for Algorithm 3 on `EpochTraj N`. -/
noncomputable def resolveKernel (k : ℕ) :
    Kernel (Π _ : Iic k, EpochOutcome N) (EpochOutcome N) :=
  Kernel.ofFunOfCountable (α := Π _ : Iic k, EpochOutcome N) (β := EpochOutcome N)
    fun h ↦ (resolveStepPMF model K T C₀ τ₀ k h).toMeasure

lemma resolveKernel_apply (k : ℕ) (h : Π _ : Iic k, EpochOutcome N) :
    resolveKernel model K T C₀ τ₀ k h = (resolveStepPMF model K T C₀ τ₀ k h).toMeasure := by rfl

instance instIsMarkovKernelResolveKernel (k : ℕ) :
    IsMarkovKernel (resolveKernel model K T C₀ τ₀ k) where
  isProbabilityMeasure h := by
    rw [resolveKernel_apply]; infer_instance

/-- Canonical Ionescu–Tulcea probability measure for `τ₀`-epoch Algorithm 3 execution. -/
noncomputable def resolveMeasure : Measure (EpochTraj N) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ EpochOutcome N)
    (Measure.dirac (⟨∅, []⟩ : EpochOutcome N))
    (resolveKernel model K T C₀ τ₀)

lemma resolveMeasure_def :
    resolveMeasure model K T C₀ τ₀ =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ EpochOutcome N)
        (Measure.dirac (⟨∅, []⟩ : EpochOutcome N))
        (resolveKernel model K T C₀ τ₀) := by rfl

instance instIsProbabilityMeasureResolveMeasure :
    IsProbabilityMeasure (resolveMeasure model K T C₀ τ₀) := by
  rw [resolveMeasure_def]; infer_instance

end HistoryState

end TrajectoryAndKernel

section PolicyExecution

variable {N M : ℕ} (model : MNLAssortmentModel N M) (K : ℕ) (C₀ : Fin M → ℝ)

/-- Period-by-period execution of a single epoch `(S, L)` starting from remaining inventory `c`.
Returns `(halted, c_after, outputs)`, halting immediately if assortment size exceeds `K` or
remaining inventory is insufficient for any offered product in `S`, or after an off-support
purchase `a ∉ S`. -/
noncomputable def execEpochPurchases (S : Finset (Fin N)) :
    List (Fin N) → (Fin M → ℝ) → Bool × (Fin M → ℝ) × List (Finset (Fin N) × Option (Fin N))
  | [], c => by
      classical
      exact if S.card ≤ K ∧ ∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j then
        (false, c, [(S, none)])
      else
        (true, c, [])
  | a :: L', c => by
      classical
      exact if S.card ≤ K ∧ ∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j then
        if a ∈ S then
          let c' : Fin M → ℝ := fun j ↦ c j - model.A a j
          let res := execEpochPurchases S L' c'
          (res.1, res.2.1, (S, some a) :: res.2.2)
        else
          (true, c, [(S, none)])
      else
        (true, c, [])

/-- Sequential execution of epochs `0, 1, …, k - 1` along trajectory `ω : EpochTraj N`. -/
noncomputable def execEpochs (ω : EpochTraj N) :
    ℕ → Bool × (Fin M → ℝ) × List (Finset (Fin N) × Option (Fin N))
  | 0 => (false, C₀, [])
  | k + 1 =>
      let prev := execEpochs ω k
      if prev.1 then prev
      else
        let out := ω (k + 1)
        let res := execEpochPurchases model K out.assortment out.purchases prev.2.1
        (res.1, res.2.1, prev.2.2 ++ res.2.2)

/-- Sequential execution of epochs `0, 1, …, k - 1` directly from finite history prefix `h`. -/
noncomputable def execEpochsHist :
    (k : ℕ) → (Π _ : Iic k, EpochOutcome N) →
      Bool × (Fin M → ℝ) × List (Finset (Fin N) × Option (Fin N))
  | 0, _ => (false, C₀, [])
  | k + 1, h =>
      let prev := execEpochsHist k
        (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h)
      if prev.1 then prev
      else
        let out := h ⟨k + 1, mem_Iic.mpr le_rfl⟩
        let res := execEpochPurchases model K out.assortment out.purchases prev.2.1
        (res.1, res.2.1, prev.2.2 ++ res.2.2)

/-- Period-`t` offered assortment `S_t(ω)` executed by Algorithm 3 over `Fin T`. -/
noncomputable def resolveAssortment (T τ₀ : ℕ) (t : Fin T) (ω : EpochTraj N) :
    Finset (Fin N) :=
  ((execEpochs model K C₀ ω τ₀).2.2.getD t.1 (∅, none)).1

/-- Period-`t` realized customer choice `i_t(ω)` executed by Algorithm 3 over `Fin T`. -/
noncomputable def resolveChoice (T τ₀ : ℕ) (t : Fin T) (ω : EpochTraj N) :
    Option (Fin N) :=
  ((execEpochs model K C₀ ω τ₀).2.2.getD t.1 (∅, none)).2

lemma execEpochs_zero (ω : EpochTraj N) :
    execEpochs model K C₀ ω 0 = (false, C₀, []) := by rfl

lemma execEpochs_succ (ω : EpochTraj N) (k : ℕ) :
    execEpochs model K C₀ ω (k + 1) =
      let prev := execEpochs model K C₀ ω k
      if prev.1 then prev
      else
        let out := ω (k + 1)
        let res := execEpochPurchases model K out.assortment out.purchases prev.2.1
        (res.1, res.2.1, prev.2.2 ++ res.2.2) := by rfl

lemma execEpochs_eq_execEpochsHist (k : ℕ) (ω : EpochTraj N) :
    execEpochs model K C₀ ω k = execEpochsHist model K C₀ k (frestrictLe k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [execEpochs_succ]
      change (if (execEpochs model K C₀ ω k).1 then execEpochs model K C₀ ω k else _) =
        (if (execEpochsHist model K C₀ k
          (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ
            (frestrictLe (k + 1) ω))).1
          then _ else _)
      have hsub : frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ
          (frestrictLe (k + 1) ω) = frestrictLe k ω := by
        ext i; rfl
      rw [hsub, ih]; rfl

/-- Total resource `j` consumption along a period output list `out`. -/
def outResourceUse (out : List (Finset (Fin N) × Option (Fin N))) (j : Fin M) : ℝ :=
  (out.map fun p ↦ choiceResourceUse model p.2 j).sum

@[simp]
lemma outResourceUse_nil (j : Fin M) : outResourceUse model [] j = 0 := by
  simp [outResourceUse]

@[simp]
lemma outResourceUse_cons (p : Finset (Fin N) × Option (Fin N))
    (out : List (Finset (Fin N) × Option (Fin N))) (j : Fin M) :
    outResourceUse model (p :: out) j =
      choiceResourceUse model p.2 j + outResourceUse model out j := by
  simp [outResourceUse]

lemma outResourceUse_append (out₁ out₂ : List (Finset (Fin N) × Option (Fin N))) (j : Fin M) :
    outResourceUse model (out₁ ++ out₂) j =
      outResourceUse model out₁ j + outResourceUse model out₂ j := by
  simp [outResourceUse, List.map_append, List.sum_append]

/-- Period-wise admissibility invariant for an output list starting from inventory `c`. -/
def ValidPeriodOut (c : Fin M → ℝ) (out : List (Finset (Fin N) × Option (Fin N))) : Prop :=
  (∀ p ∈ out, p.1.card ≤ K ∧ ∀ i, p.2 = some i → i ∈ p.1) ∧
  (∀ r : ℕ, (hr : r < out.length) → ∀ i ∈ out[r].1, ∀ j : Fin M,
    model.A i j ≤ c j - outResourceUse model (out.take r) j)

private lemma validPeriodOut_append {c₁ c₂ : Fin M → ℝ}
    {out₁ out₂ : List (Finset (Fin N) × Option (Fin N))}
    (h1 : ValidPeriodOut model K c₁ out₁) (h2 : ValidPeriodOut model K c₂ out₂)
    (hc : ∀ j, c₂ j = c₁ j - outResourceUse model out₁ j) :
    ValidPeriodOut model K c₁ (out₁ ++ out₂) := by
  refine ⟨fun p hp ↦ ?_, fun r hr i hi j ↦ ?_⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact h1.1 p hp1
    · exact h2.1 p hp2
  · by_cases hr1 : r < out₁.length
    · rw [List.getElem_append_left hr1] at hi
      rw [List.take_append_of_le_length hr1.le]
      exact h1.2 r hr1 i hi j
    · have hle : out₁.length ≤ r := le_of_not_gt hr1
      have hr2 : r - out₁.length < out₂.length := by rw [List.length_append] at hr; omega
      rw [List.getElem_append_right hle] at hi
      rw [List.take_append, List.take_of_length_le hle, outResourceUse_append]
      have h2' := h2.2 (r - out₁.length) hr2 i hi j
      rw [hc j] at h2'
      linarith

private lemma execEpochPurchases_spec (S : Finset (Fin N)) (L : List (Fin N)) (c : Fin M → ℝ) :
    let res := execEpochPurchases model K S L c
    ValidPeriodOut model K c res.2.2 ∧
      (∀ j, res.2.1 j = c j - outResourceUse model res.2.2 j) ∧
      res.2.2.length ≤ epochLength L := by
  induction L generalizing c with
  | nil =>
      classical
      dsimp only [execEpochPurchases]
      split_ifs with h
      · refine ⟨⟨fun p hp ↦ ?_, fun r hr i hi j ↦ ?_⟩, fun j ↦ ?_, by simp [epochLength_def]⟩
        · simp only [List.mem_singleton] at hp; subst hp
          exact ⟨h.1, fun i hc ↦ by simp at hc⟩
        · simp only [List.length_singleton, Nat.lt_one_iff] at hr; subst hr
          simpa using h.2 i hi j
        · simp
      · exact ⟨⟨fun p hp ↦ by simp at hp, fun r hr ↦ by simp at hr⟩,
          fun j ↦ by simp, by simp [epochLength_def]⟩
  | cons a L' ih =>
      classical
      dsimp only [execEpochPurchases]
      split_ifs with h ha
      · obtain ⟨hval, hinv, hlen⟩ := ih (fun j ↦ c j - model.A a j)
        refine ⟨⟨fun p hp ↦ ?_, fun r hr i hi j ↦ ?_⟩, fun j ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨h.1, fun i hi ↦ by simp only [Option.some.injEq] at hi; exact hi ▸ ha⟩
          · exact hval.1 p hp'
        · cases r with
          | zero =>
              simp only [List.getElem_cons_zero] at hi
              simpa using h.2 i hi j
          | succ r' =>
              have hr' : r' <
                  (execEpochPurchases model K S L' (fun j ↦ c j - model.A a j)).2.2.length := by
                simpa using hr
              have hi' : i ∈
                  (execEpochPurchases model K S L' (fun j ↦ c j - model.A a j)).2.2[r'].1 := by
                simpa using hi
              have hsub := hval.2 r' hr' i hi' j
              simp only [List.take_succ_cons, outResourceUse_cons, choiceResourceUse_some] at hsub ⊢
              linarith
        · simp only [outResourceUse_cons, choiceResourceUse_some, hinv j]; ring
        · simp only [List.length_cons, epochLength_cons]; omega
      · refine ⟨⟨fun p hp ↦ ?_, fun r hr i hi j ↦ ?_⟩, fun j ↦ ?_,
            by simp [epochLength_cons]⟩
        · simp only [List.mem_singleton] at hp; subst hp
          exact ⟨h.1, fun i hc ↦ by simp at hc⟩
        · simp only [List.length_singleton, Nat.lt_one_iff] at hr; subst hr
          simpa using h.2 i hi j
        · simp
      · exact ⟨⟨fun p hp ↦ by simp at hp, fun r hr ↦ by simp at hr⟩,
          fun j ↦ by simp, by simp [epochLength_cons]⟩

lemma execEpochs_spec (ω : EpochTraj N) (k : ℕ) :
    let st := execEpochs model K C₀ ω k
    ValidPeriodOut model K C₀ st.2.2 ∧
      (∀ j, st.2.1 j = C₀ j - outResourceUse model st.2.2 j) := by
  induction k with
  | zero =>
      refine ⟨⟨fun p hp ↦ by simp [execEpochs_zero] at hp,
        fun r hr ↦ by simp [execEpochs_zero] at hr⟩, fun j ↦ by simp [execEpochs_zero]⟩
  | succ k ih =>
      rw [execEpochs_succ]
      dsimp only
      split_ifs with h
      · exact ih
      · obtain ⟨hval1, hinv1⟩ := ih
        obtain ⟨hval2, hinv2, _⟩ :=
          execEpochPurchases_spec model K (ω (k + 1)).assortment (ω (k + 1)).purchases
            (execEpochs model K C₀ ω k).2.1
        exact ⟨validPeriodOut_append model K hval1 hval2 hinv1, fun j ↦ by
          rw [hinv2 j, hinv1 j, outResourceUse_append]; ring⟩

private lemma outResourceUse_take_eq_sum_remainingInv (T τ₀ : ℕ) (t : Fin T) (ω : EpochTraj N)
    (ht : t.1 < (execEpochs model K C₀ ω τ₀).2.2.length) (j : Fin M) :
    outResourceUse model ((execEpochs model K C₀ ω τ₀).2.2.take t.1) j =
      ∑ s : Fin T, if s.1 < t.1 then
        choiceResourceUse model (resolveChoice model K C₀ T τ₀ s ω) j else 0 := by
  set out := (execEpochs model K C₀ ω τ₀).2.2
  have htake : outResourceUse model (out.take t.1) j =
      ∑ s ∈ Finset.range t.1, choiceResourceUse model (out.getD s (∅, none)).2 j := by
    have htake_gen : ∀ m ≤ out.length,
        outResourceUse model (out.take m) j =
          ∑ s ∈ Finset.range m, choiceResourceUse model (out.getD s (∅, none)).2 j := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega),
            outResourceUse_append, ih (by omega), outResourceUse_cons, outResourceUse_nil,
            add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]
    exact htake_gen t.1 ht.le
  rw [htake]
  have hrange : (∑ s : Fin T, if s.1 < t.1 then
      choiceResourceUse model (resolveChoice model K C₀ T τ₀ s ω) j else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1),
        choiceResourceUse model (out.getD s.1 (∅, none)).2 j := by
    rw [Finset.sum_filter]; rfl
  rw [hrange]
  refine Finset.sum_bij (fun s _ ↦ ⟨s, lt_trans (Finset.mem_range.mp ‹_›) t.2⟩)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩)
    (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
    (fun s hs ↦ ⟨s.1, Finset.mem_range.mpr (Finset.mem_filter.mp hs).2, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma map_A_sum_nonneg (L : List (Fin N)) (j : Fin M) :
    0 ≤ (L.map fun x ↦ model.A x j).sum :=
  List.sum_nonneg fun _ hr ↦ by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr; exact model.A_nonneg x j

private lemma execEpochPurchases_head_inv {S : Finset (Fin N)} {a : Fin N} {L' : List (Fin N)}
    {c : Fin M → ℝ}
    (hinv : ∀ i ∈ S, ∀ j : Fin M,
      model.A i j ≤ c j - ((a :: L').map fun x ↦ model.A x j).sum) :
    (∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j) ∧
      (∀ i ∈ S, ∀ j : Fin M,
        model.A i j ≤ (c j - model.A a j) - (L'.map fun x ↦ model.A x j).sum) := by
  refine ⟨fun i hi j ↦ ?_, fun i hi j ↦ ?_⟩
  · have h0 := hinv i hi j
    have hsum := map_A_sum_nonneg model L' j
    simp only [List.map_cons, List.sum_cons] at h0
    linarith [model.A_nonneg a j]
  · have h0 := hinv i hi j
    simp only [List.map_cons, List.sum_cons] at h0
    linarith

private lemma execEpochPurchases_cons_of_pos {S : Finset (Fin N)} {a : Fin N} {L' : List (Fin N)}
    {c : Fin M → ℝ} (hcard : S.card ≤ K) (hinv : ∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j)
    (ha : a ∈ S) :
    execEpochPurchases model K S (a :: L') c =
      let res := execEpochPurchases model K S L' fun j ↦ c j - model.A a j
      (res.1, res.2.1, (S, some a) :: res.2.2) := by
  dsimp only [execEpochPurchases]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcard, hinv⟩), ite_eq_left_of_eq_true _ _ (eq_true ha)]

lemma execEpochPurchases_full (S : Finset (Fin N)) (L : List (Fin N)) (c : Fin M → ℝ)
    (hcard : S.card ≤ K) (hmem : ∀ a ∈ L, a ∈ S)
    (hinv : ∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j - (L.map fun x ↦ model.A x j).sum) :
    execEpochPurchases model K S L c =
      (false, fun j ↦ c j - (L.map fun x ↦ model.A x j).sum,
        L.map (fun a ↦ (S, some a)) ++ [(S, none)]) := by
  induction L generalizing c with
  | nil =>
      classical
      dsimp only [execEpochPurchases]
      split_ifs with hcond
      · ext <;> simp
      · exact absurd ⟨hcard, fun i hi j ↦ by simpa using hinv i hi j⟩ hcond
  | cons a L' ih =>
      have haS : a ∈ S := hmem a List.mem_cons_self
      obtain ⟨hc0, hinv'⟩ := execEpochPurchases_head_inv model hinv
      rw [execEpochPurchases_cons_of_pos model K hcard hc0 haS]
      dsimp only
      rw [ih (fun j ↦ c j - model.A a j) (fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb)) hinv']
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext j; simp only [List.map_cons, List.sum_cons]; ring
      · simp

private lemma execEpochPurchases_fst_eq {S : Finset (Fin N)} {L : List (Fin N)} {c : Fin M → ℝ}
    {u : ℕ} {p : Finset (Fin N) × Option (Fin N)}
    (hp : (execEpochPurchases model K S L c).2.2[u]? = some p) : p.1 = S := by
  induction L generalizing c u with
  | nil =>
      classical
      dsimp only [execEpochPurchases] at hp
      split_ifs at hp
      · rcases u with _ | _
        · obtain rfl : (S, none) = p := by simpa using hp
          rfl
        · simp at hp
      · simp at hp
  | cons a L' ih =>
      classical
      dsimp only [execEpochPurchases] at hp
      split_ifs at hp
      · rcases u with _ | u'
        · obtain rfl : (S, some a) = p := by simpa using hp
          rfl
        · exact ih (by simpa using hp)
      · rcases u with _ | _
        · obtain rfl : (S, none) = p := by simpa using hp
          rfl
        · simp at hp
      · simp at hp

private lemma execEpochPurchases_getElem?_isSome_iff (S : Finset (Fin N)) (L : List (Fin N))
    (c : Fin M → ℝ) (u : ℕ) :
    ((execEpochPurchases model K S L c).2.2[u]?).isSome ↔
      ∃ pref : List (Fin N), pref.length = u ∧ pref <+: L ∧ S.card ≤ K ∧
        (∀ a ∈ pref, a ∈ S) ∧
        (∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j - (pref.map fun x ↦ model.A x j).sum) := by
  induction u generalizing L c with
  | zero =>
      classical
      constructor
      · intro h
        refine ⟨[], rfl, List.nil_prefix, ?_, fun _ hm ↦ by simp at hm, ?_⟩
        · cases L with
          | nil =>
              dsimp only [execEpochPurchases] at h
              split_ifs at h with hc <;> [exact hc.1; simp at h]
          | cons a L' =>
              dsimp only [execEpochPurchases] at h
              split_ifs at h with hc <;> [exact hc.1; exact hc.1; simp at h]
        · intro i hi j
          cases L with
          | nil =>
              dsimp only [execEpochPurchases] at h
              split_ifs at h with hc <;> [simpa using hc.2 i hi j; simp at h]
          | cons a L' =>
              dsimp only [execEpochPurchases] at h
              split_ifs at h with hc <;> [simpa using hc.2 i hi j; simpa using hc.2 i hi j;
                simp at h]
      · rintro ⟨pref, hlen, -, hcard, -, hinv⟩
        obtain rfl : pref = [] := List.length_eq_zero_iff.mp hlen
        have hinv0 : ∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j := fun i hi j ↦ by
          simpa using hinv i hi j
        cases L with
        | nil =>
            dsimp only [execEpochPurchases]
            split_ifs with hcond
            · simp
            · exact absurd ⟨hcard, hinv0⟩ hcond
        | cons a L' =>
            dsimp only [execEpochPurchases]
            split_ifs with hcond _
            · simp
            · simp
            · exact absurd ⟨hcard, hinv0⟩ hcond
  | succ u ih =>
      classical
      constructor
      · intro h
        cases L with
        | nil =>
            dsimp only [execEpochPurchases] at h
            split_ifs at h <;> simp at h
        | cons a L' =>
            dsimp only [execEpochPurchases] at h
            split_ifs at h with hc ha
            · obtain ⟨pref', hlen', hpre', hcard', hmem', hinv'⟩ :=
                (ih L' (fun j ↦ c j - model.A a j)).mp (by simpa using h)
              refine ⟨a :: pref', by simp [hlen'], List.cons_prefix_cons.mpr ⟨rfl, hpre'⟩,
                hcard', fun x hx ↦ ?_, fun i hi j ↦ ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hx'; exacts [ha, hmem' x hx']
              · simp only [List.map_cons, List.sum_cons]; linarith [hinv' i hi j]
            · simp at h
            · simp at h
      · rintro ⟨pref, hlen, hpre, hcard, hmem, hinv⟩
        cases pref with
        | nil => simp at hlen
        | cons a pref' =>
            obtain ⟨tail, hL⟩ := hpre
            obtain ⟨L', rfl, hpre'⟩ : ∃ L', L = a :: L' ∧ pref' <+: L' :=
              ⟨pref' ++ tail, by simpa using hL.symm, List.prefix_append pref' tail⟩
            have haS : a ∈ S := hmem a List.mem_cons_self
            obtain ⟨hc0, hinv'⟩ := execEpochPurchases_head_inv model hinv
            rw [execEpochPurchases_cons_of_pos model K hcard hc0 haS]
            dsimp only
            have hsub := (ih L' (fun j ↦ c j - model.A a j)).mpr
              ⟨pref', by simpa using hlen, hpre', hcard,
                fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx), hinv'⟩
            simpa using hsub

private lemma execEpochPurchases_getElem?_some_iff (S : Finset (Fin N)) (L : List (Fin N))
    (c : Fin M → ℝ) (pref : List (Fin N)) (hpre : pref <+: L) (hcard : S.card ≤ K)
    (hmem : ∀ a ∈ pref, a ∈ S)
    (hinv : ∀ i ∈ S, ∀ j : Fin M, model.A i j ≤ c j - (pref.map fun x ↦ model.A x j).sum)
    {i : Fin N} (hiS : i ∈ S) :
    (execEpochPurchases model K S L c).2.2[pref.length]? = some (S, some i) ↔
      (pref ++ [i]) <+: L := by
  induction pref generalizing L c with
  | nil =>
      classical
      have hc0 : ∀ a ∈ S, ∀ j : Fin M, model.A a j ≤ c j := fun a ha j ↦ by
        simpa using hinv a ha j
      cases L with
      | nil =>
          dsimp only [execEpochPurchases]
          split_ifs with hcond
          · simp
          · exact absurd ⟨hcard, hc0⟩ hcond
      | cons a L' =>
          dsimp only [execEpochPurchases]
          split_ifs with hcond haS
          · simp [Option.some.injEq, Prod.ext_iff, eq_comm]
          · have hne : i ≠ a := fun h ↦ haS (h ▸ hiS)
            simp [hne, Option.some.injEq, Prod.ext_iff]
          · exact absurd ⟨hcard, hc0⟩ hcond
  | cons a pref' ih =>
      obtain ⟨tail, hL⟩ := hpre
      obtain ⟨L', rfl, hpre'⟩ : ∃ L', L = a :: L' ∧ pref' <+: L' :=
        ⟨pref' ++ tail, by simpa using hL.symm, List.prefix_append pref' tail⟩
      have haS : a ∈ S := hmem a List.mem_cons_self
      obtain ⟨hc0, hinv'⟩ := execEpochPurchases_head_inv model hinv
      rw [execEpochPurchases_cons_of_pos model K hcard hc0 haS]
      dsimp only
      simpa using ih L' (fun j ↦ c j - model.A a j) hpre'
        (fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb)) hinv'

/-- Predicate characterizing an active epoch-prefix cylinder contributing period `t` with
nonempty assortment `s`. -/
def IsActiveCylinder (T τ₀ : ℕ) (t : Fin T) (s : Finset (Fin N))
    (k : Fin τ₀) (h : Π _ : Iic k.1, EpochOutcome N) (pref : List (Fin N)) : Prop :=
  let st := execEpochsHist model K C₀ k.1 h
  st.1 = false ∧ st.2.2.length + pref.length = t.1 ∧
    s.card ≤ K ∧ (∀ p ∈ pref, p ∈ s) ∧
    (∀ a ∈ s, ∀ j : Fin M, model.A a j ≤ st.2.1 j - (pref.map fun x ↦ model.A x j).sum)

lemma execEpochs_prefix_le (ω : EpochTraj N) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (execEpochs model K C₀ ω m₁).2.2 <+: (execEpochs model K C₀ ω m₂).2.2 := by
  induction m₂ with
  | zero => cases Nat.le_zero.mp hm; exact List.prefix_rfl
  | succ m₂ ih =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact List.prefix_rfl
      · have hp := ih (Nat.lt_succ_iff.mp hlt)
        rw [execEpochs_succ]; dsimp only
        split_ifs <;> [exact hp; exact hp.trans (List.prefix_append _ _)]

private lemma execEpochs_getElem?_fst_iff (m : ℕ) (ω : EpochTraj N) (t : ℕ)
    (s : Finset (Fin N)) :
    ((execEpochs model K C₀ ω m).2.2[t]?.map Prod.fst = some s) ↔
      ∃ (k : Fin m) (pref : List (Fin N)),
        let st := execEpochsHist model K C₀ k.1 (frestrictLe k.1 ω)
        st.1 = false ∧ st.2.2.length + pref.length = t ∧
          (ω (k.1 + 1)).assortment = s ∧ pref <+: (ω (k.1 + 1)).purchases ∧
          s.card ≤ K ∧ (∀ p ∈ pref, p ∈ s) ∧
          (∀ a ∈ s, ∀ j : Fin M,
            model.A a j ≤ st.2.1 j - (pref.map fun x ↦ model.A x j).sum) := by
  induction m with
  | zero => simp [execEpochs_zero]
  | succ m ih =>
      rw [execEpochs_succ]
      dsimp only
      split_ifs with hhalt
      · rw [ih]
        constructor
        · rintro ⟨k, pref, hcond⟩
          exact ⟨k.castSucc, pref, hcond⟩
        · rintro ⟨k, pref, hcond⟩
          by_cases hlast : k = Fin.last m
          · subst hlast
            exfalso
            have hst : (execEpochsHist model K C₀ m (frestrictLe m ω)).1 = false := by
              simpa using hcond.1
            rw [← execEpochs_eq_execEpochsHist] at hst
            exact absurd hst (by simp [hhalt])
          · have hk' : k.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
              fun h ↦ hlast (Fin.ext h)
            exact ⟨⟨k.1, hk'⟩, pref, hcond⟩
      · set prev := execEpochs model K C₀ ω m
        set out := ω (m + 1)
        set res := execEpochPurchases model K out.assortment out.purchases prev.2.1
        by_cases hlt : t < prev.2.2.length
        · rw [List.getElem?_append_left hlt, ih]
          constructor
          · rintro ⟨k, pref, hcond⟩; exact ⟨k.castSucc, pref, hcond⟩
          · rintro ⟨k, pref, hcond⟩
            by_cases hlast : k = Fin.last m
            · subst hlast
              exfalso
              have hlen : prev.2.2.length + pref.length = t := by
                have h21 : (execEpochsHist model K C₀ (Fin.last m).1
                    (frestrictLe (Fin.last m).1 ω)).2.2.length + pref.length = t := hcond.2.1
                simpa [prev, ← execEpochs_eq_execEpochsHist] using h21
              omega
            · have hk' : k.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
                fun h ↦ hlast (Fin.ext h)
              exact ⟨⟨k.1, hk'⟩, pref, hcond⟩
        · have hge : prev.2.2.length ≤ t := le_of_not_gt hlt
          rw [List.getElem?_append_right hge]
          constructor
          · intro hget
            cases hres : res.2.2[t - prev.2.2.length]? with
            | none => simp [hres] at hget
            | some p =>
                simp only [hres, Option.map_some, Option.some.injEq] at hget
                have hp1 : p.1 = out.assortment :=
                  execEpochPurchases_fst_eq model K hres
                have hS : out.assortment = s := hp1.symm.trans hget
                have his : (res.2.2[t - prev.2.2.length]?).isSome := by simp [hres]
                rw [execEpochPurchases_getElem?_isSome_iff, hS] at his
                obtain ⟨pref, hlen, hpre, hcard, hmem, hinv⟩ := his
                refine ⟨Fin.last m, pref, ?_⟩
                simp only [Fin.val_last, ← execEpochs_eq_execEpochsHist]
                refine ⟨by simpa [prev] using hhalt, ?_, hS, hpre, hcard, hmem, hinv⟩
                change prev.2.2.length + pref.length = t
                omega
          · rintro ⟨k, pref, hst⟩
            by_cases hlast : k = Fin.last m
            · subst hlast
              simp only [Fin.val_last, ← execEpochs_eq_execEpochsHist] at hst
              have hlen : prev.2.2.length + pref.length = t := hst.2.1
              have hS : out.assortment = s := hst.2.2.1
              have hpre : pref <+: out.purchases := hst.2.2.2.1
              have hcard : s.card ≤ K := hst.2.2.2.2.1
              have hmem : ∀ p ∈ pref, p ∈ s := hst.2.2.2.2.2.1
              have hinv : ∀ a ∈ s, ∀ j,
                  model.A a j ≤ prev.2.1 j - (pref.map fun x ↦ model.A x j).sum :=
                hst.2.2.2.2.2.2
              have his : (res.2.2[pref.length]?).isSome :=
                (execEpochPurchases_getElem?_isSome_iff model K out.assortment out.purchases
                  prev.2.1 pref.length).mpr ⟨pref, rfl, hpre, hS.symm ▸ hcard,
                    fun p hp ↦ hS.symm ▸ hmem p hp, fun a ha j ↦ hinv a (hS ▸ ha) j⟩
              obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp his
              have htu : t - prev.2.2.length = pref.length := by omega
              rw [htu, hp]
              have hp1 := execEpochPurchases_fst_eq model K hp
              simp [hp1, hS]
            · exfalso
              have hk' : k.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
                fun h ↦ hlast (Fin.ext h)
              have hm_eq := ih.mpr ⟨⟨k.1, hk'⟩, pref, hst⟩
              have hnone : prev.2.2[t]? = none := List.getElem?_eq_none hge
              simp [prev, hnone] at hm_eq

private lemma activeCylinder_disjoint_pair {T τ₀ : ℕ} {t : Fin T} {s : Finset (Fin N)}
    {ω : EpochTraj N}
    {k₁ k₂ : Fin τ₀} {h₁ : Π _ : Iic k₁.1, EpochOutcome N}
    {h₂ : Π _ : Iic k₂.1, EpochOutcome N} {pref₁ pref₂ : List (Fin N)}
    (hc₁ : IsActiveCylinder model K C₀ T τ₀ t s k₁ h₁ pref₁)
    (hc₂ : IsActiveCylinder model K C₀ T τ₀ t s k₂ h₂ pref₂)
    (hω₁ : frestrictLe k₁.1 ω = h₁ ∧ (ω (k₁.1 + 1)).assortment = s ∧
      pref₁ <+: (ω (k₁.1 + 1)).purchases)
    (hω₂ : frestrictLe k₂.1 ω = h₂ ∧ (ω (k₂.1 + 1)).assortment = s ∧
      pref₂ <+: (ω (k₂.1 + 1)).purchases) :
    (⟨k₁, h₁, pref₁⟩ : (k : Fin τ₀) × (Π _ : Iic k.1, EpochOutcome N) × List (Fin N)) =
      ⟨k₂, h₂, pref₂⟩ := by
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    have hstrict : ∀ (a b : Fin τ₀) (ha : Π _ : Iic a.1, EpochOutcome N)
        (hb : Π _ : Iic b.1, EpochOutcome N) (pa pb : List (Fin N)),
        a.1 < b.1 → IsActiveCylinder model K C₀ T τ₀ t s a ha pa →
        IsActiveCylinder model K C₀ T τ₀ t s b hb pb →
        frestrictLe a.1 ω = ha → (ω (a.1 + 1)).assortment = s → pa <+: (ω (a.1 + 1)).purchases →
        frestrictLe b.1 ω = hb → False := by
      intro a b ha hb pa pb hab hca hcb hfa hsa hpa hfb
      have ha_halt : (execEpochs model K C₀ ω a.1).1 = false := by
        simpa [execEpochs_eq_execEpochsHist, hfa] using hca.1
      have his : ((execEpochPurchases model K s (ω (a.1 + 1)).purchases
          (execEpochs model K C₀ ω a.1).2.1).2.2[pa.length]?).isSome :=
        (execEpochPurchases_getElem?_isSome_iff model K s (ω (a.1 + 1)).purchases
          (execEpochs model K C₀ ω a.1).2.1 pa.length).mpr ⟨pa, rfl, hpa, hca.2.2.1,
            hca.2.2.2.1, by simpa [execEpochs_eq_execEpochsHist, hfa] using hca.2.2.2.2⟩
      have hlen_a : pa.length < (execEpochPurchases model K (ω (a.1 + 1)).assortment
          (ω (a.1 + 1)).purchases (execEpochs model K C₀ ω a.1).2.1).2.2.length := by
        rw [hsa]
        obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp his
        exact (List.getElem?_eq_some_iff.mp hx).1
      have hlt_succ : t.1 < (execEpochs model K C₀ ω (a.1 + 1)).2.2.length := by
        rw [execEpochs_succ]; dsimp only
        split_ifs with htr
        · exact absurd ha_halt (by simp [htr])
        · rw [List.length_append]
          have hlen_eq : (execEpochs model K C₀ ω a.1).2.2.length + pa.length = t.1 := by
            simpa [execEpochs_eq_execEpochsHist, hfa] using hca.2.1
          omega
      have hle_b : (execEpochs model K C₀ ω (a.1 + 1)).2.2.length ≤
          (execEpochs model K C₀ ω b.1).2.2.length :=
        (execEpochs_prefix_le model K C₀ ω hab).length_le
      have hlen_b : (execEpochs model K C₀ ω b.1).2.2.length + pb.length = t.1 := by
        simpa [execEpochs_eq_execEpochsHist, hfb] using hcb.2.1
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hstrict k₁ k₂ h₁ h₂ pref₁ pref₂ hlt hc₁ hc₂ hω₁.1 hω₁.2.1 hω₁.2.2 hω₂.1
    · exact hstrict k₂ k₁ h₂ h₁ pref₂ pref₁ hgt hc₂ hc₁ hω₂.1 hω₂.2.1 hω₂.2.2 hω₁.1
  subst hk_eq
  have hh_eq : h₁ = h₂ := hω₁.1.symm.trans hω₂.1
  subst hh_eq
  have hlen : pref₁.length = pref₂.length := by
    have h1 := hc₁.2.1; have h2 := hc₂.2.1; omega
  obtain ⟨t₁, ht₁⟩ := hω₁.2.2
  obtain ⟨t₂, ht₂⟩ := hω₂.2.2
  have hp_eq : pref₁ = pref₂ := by
    have htake₁ : pref₁ = (ω (k₁.1 + 1)).purchases.take pref₁.length := by
      rw [← ht₁, List.take_left]
    have htake₂ : pref₂ = (ω (k₁.1 + 1)).purchases.take pref₂.length := by
      rw [← ht₂, List.take_left]
    rw [htake₁, htake₂, hlen]
  subst hp_eq
  rfl

private lemma prefix_tsum_epochListWeight (s : Finset (Fin N)) (pref : List (Fin N)) :
    (∑' L : List (Fin N), if pref <+: L then epochListWeight model s L else 0) =
      (pref.map (mnlChoiceProb model s)).prod := by
  let e : List (Fin N) ≃ {L : List (Fin N) // pref <+: L} :=
    { toFun := fun L' ↦ ⟨pref ++ L', List.prefix_append pref L'⟩
      invFun := fun L ↦ L.1.drop pref.length
      left_inv := fun L' ↦ by simp
      right_inv := fun L ↦ Subtype.ext (by
        obtain ⟨t, ht⟩ := L.2; dsimp only; rw [← ht, List.drop_left]) }
  have hind : (fun L : List (Fin N) ↦ if pref <+: L then epochListWeight model s L else 0) =
      Set.indicator {L | pref <+: L} (epochListWeight model s) := by
    ext L; by_cases h : pref <+: L <;> simp [Set.indicator, h]
  rw [hind, ← tsum_subtype {L | pref <+: L} (epochListWeight model s)]
  change (∑' L : {L : List (Fin N) // pref <+: L}, epochListWeight model s L.1) = _
  rw [← e.tsum_eq]
  simp_rw [e, Equiv.coe_fn_mk, epochListWeight_append, tsum_mul_left, tsum_epochListWeight, mul_one]

private lemma measureReal_activeCylinder (T τ₀ : ℕ) (k : Fin τ₀)
    (h : Π _ : Iic k.1, EpochOutcome N) (s : Finset (Fin N)) (pref : List (Fin N)) :
    (resolveMeasure model K T C₀ τ₀).real
        {ω : EpochTraj N | frestrictLe k.1 ω = h ∧ (ω (k.1 + 1)).assortment = s ∧
          pref <+: (ω (k.1 + 1)).purchases} =
      ((resolveMeasure model K T C₀ τ₀).map (frestrictLe k.1)).real {h} *
        ((sampleAssortmentPMF K (epochXHist model K T C₀ τ₀ k.1 h)
          (epochXHist_bounds model K T C₀ τ₀ k.1 h)
          (epochXHist_sum_le model K T C₀ τ₀ k.1 h)) s).toReal *
        (pref.map (mnlChoiceProb model s)).prod := by
  classical
  set P := resolveMeasure model K T C₀ τ₀
  set κ := resolveKernel model K T C₀ τ₀ k.1
  let B : Set (EpochOutcome N) := {e | e.assortment = s ∧ pref <+: e.purchases}
  have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
  have hh_meas : MeasurableSet ({h} : Set (Π _ : Iic k.1, EpochOutcome N)) :=
    MeasurableSingletonClass.measurableSet_singleton h
  have hpre_eq :
      {ω : EpochTraj N | frestrictLe k.1 ω = h ∧ (ω (k.1 + 1)).assortment = s ∧
        pref <+: (ω (k.1 + 1)).purchases} =
      (fun ω : EpochTraj N ↦ (frestrictLe k.1 ω, ω (k.1 + 1))) ⁻¹' ({h} ×ˢ B) := by
    ext ω; simp [B]
  rw [hpre_eq, Measure.real_def, ← Measure.map_apply (by fun_prop) (hh_meas.prod hB_meas)]
  have hmap : P.map (fun ω : EpochTraj N ↦ (frestrictLe k.1 ω, ω (k.1 + 1))) =
      P.map (frestrictLe k.1) ⊗ₘ κ := by
    dsimp only [P, κ]
    rw [resolveMeasure_def]
    exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm
  rw [hmap, Measure.compProd_apply (hh_meas.prod hB_meas)]
  have hlin : (∫⁻ a, κ a (Prod.mk a ⁻¹' ({h} ×ˢ B)) ∂P.map (frestrictLe k.1)) =
      P.map (frestrictLe k.1) {h} * κ h B := by
    have hfun : (fun a ↦ κ a (Prod.mk a ⁻¹' ({h} ×ˢ B))) =
        ({h} : Set (Π _ : Iic k.1, EpochOutcome N)).indicator (fun _ ↦ κ h B) := by
      ext a; by_cases ha : a = h <;> simp [ha]
    rw [hfun, lintegral_indicator hh_meas, setLIntegral_const, mul_comm]
  rw [hlin, ENNReal.toReal_mul, ← Measure.real_def]
  have hκ : (κ h B).toReal =
      ((sampleAssortmentPMF K (epochXHist model K T C₀ τ₀ k.1 h)
        (epochXHist_bounds model K T C₀ τ₀ k.1 h)
        (epochXHist_sum_le model K T C₀ τ₀ k.1 h)) s).toReal *
      (pref.map (mnlChoiceProb model s)).prod := by
    rw [resolveKernel_apply, PMF.toMeasure_apply _ hB_meas]
    have hne_top : ∀ e : EpochOutcome N, B.indicator (resolveStepPMF model K T C₀ τ₀ k.1 h) e ≠ ⊤ :=
      fun e ↦ by
        by_cases he : e ∈ B
        · simp [he, PMF.apply_ne_top]
        · simp [he]
    rw [ENNReal.tsum_toReal_eq hne_top]
    have hind : (fun e : EpochOutcome N ↦
        (B.indicator (resolveStepPMF model K T C₀ τ₀ k.1 h) e).toReal) =
        fun e : EpochOutcome N ↦
          if e.assortment = s ∧ pref <+: e.purchases then
            ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k.1 h)
              (epochXHist_bounds model K T C₀ τ₀ k.1 h)
              (epochXHist_sum_le model K T C₀ τ₀ k.1 h)) (e.assortment, e.purchases)).toReal
          else 0 := by
      ext e
      by_cases he : e ∈ B
      · have he' : e.assortment = s ∧ pref <+: e.purchases := he
        rw [Set.indicator_of_mem he, resolveStepPMF_toReal_lt model K T C₀ τ₀ k.2 h e,
          ite_eq_left_of_eq_true _ _ (eq_true he')]
      · have he' : ¬(e.assortment = s ∧ pref <+: e.purchases) := he
        rw [Set.indicator_of_notMem he, ENNReal.toReal_zero,
          ite_eq_right_of_eq_false _ _ (eq_false he')]
    rw [hind]
    let eqv : EpochOutcome N ≃ Finset (Fin N) × List (Fin N) :=
      { toFun := fun e ↦ (e.assortment, e.purchases)
        invFun := fun SL ↦ ⟨SL.1, SL.2⟩
        left_inv := fun e ↦ by cases e; rfl
        right_inv := fun SL ↦ by cases SL; rfl }
    rw [← eqv.symm.tsum_eq]
    simp only [eqv, Equiv.coe_fn_symm_mk]
    have hprod_sum : Summable (fun SL : Finset (Fin N) × List (Fin N) ↦
        if SL.1 = s ∧ pref <+: SL.2 then
          ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k.1 h)
            (epochXHist_bounds model K T C₀ τ₀ k.1 h)
            (epochXHist_sum_le model K T C₀ τ₀ k.1 h)) SL).toReal
        else 0) := by
      refine Summable.of_nonneg_of_le
        (fun SL ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (fun SL ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) ?_
      exact ENNReal.summable_toReal (by rw [(sampleEpochPMF _ _ _ _ _).tsum_coe]; simp)
    rw [hprod_sum.tsum_prod, tsum_eq_single s]
    · simp_rw [true_and, sampleEpochPMF_toReal]
      have hts_w : (∑' L : List (Fin N),
          if pref <+: L then
            ((sampleAssortmentPMF K (epochXHist model K T C₀ τ₀ k.1 h)
              (epochXHist_bounds model K T C₀ τ₀ k.1 h)
              (epochXHist_sum_le model K T C₀ τ₀ k.1 h)) s).toReal *
              epochListWeight model s L
          else 0) =
          ((sampleAssortmentPMF K (epochXHist model K T C₀ τ₀ k.1 h)
            (epochXHist_bounds model K T C₀ τ₀ k.1 h)
            (epochXHist_sum_le model K T C₀ τ₀ k.1 h)) s).toReal *
            ∑' L : List (Fin N), if pref <+: L then epochListWeight model s L else 0 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun L ↦ by split_ifs <;> ring
      rw [hts_w, prefix_tsum_epochListWeight]
    · intro S' hne
      simp [hne]
  rw [hκ, mul_assoc]

private lemma resolveChoice_mem_assortment (T τ₀ : ℕ) (t : Fin T) (ω : EpochTraj N) (i : Fin N)
    (hc : resolveChoice model K C₀ T τ₀ t ω = some i) :
    i ∈ resolveAssortment model K C₀ T τ₀ t ω := by
  rw [resolveChoice] at hc
  rw [resolveAssortment]
  set out := (execEpochs model K C₀ ω τ₀).2.2
  by_cases ht : t.1 < out.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at hc ⊢
    exact ((execEpochs_spec model K C₀ ω τ₀).1.1 _ (List.getElem_mem ht)).2 i hc
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt ht), Option.getD_none] at hc
    simp at hc

/-- Algorithm 3 executed via `resolveMeasure`, `resolveAssortment`, and `resolveChoice` is an
admissible policy over `T` periods with capacity `K` and initial inventory `C₀`. -/
theorem resolvePolicy_isAdmissible (T τ₀ : ℕ) :
    IsAdmissiblePolicy model K C₀ (resolveMeasure model K T C₀ τ₀)
      (resolveAssortment model K C₀ T τ₀) (resolveChoice model K C₀ T τ₀) where
  measurableSet_assortment t s := by
    have heq : {ω : EpochTraj N | resolveAssortment model K C₀ T τ₀ t ω = s} =
        frestrictLe τ₀ ⁻¹'
          {h : Π _ : Iic τ₀, EpochOutcome N |
            ((execEpochsHist model K C₀ τ₀ h).2.2.getD t.1 (∅, none)).1 = s} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, resolveAssortment,
        execEpochs_eq_execEpochsHist]
    rw [heq]
    exact (Set.to_countable _).measurableSet.preimage (measurable_frestrictLe τ₀)
  measurableSet_choice t c := by
    have heq : {ω : EpochTraj N | resolveChoice model K C₀ T τ₀ t ω = c} =
        frestrictLe τ₀ ⁻¹'
          {h : Π _ : Iic τ₀, EpochOutcome N |
            ((execEpochsHist model K C₀ τ₀ h).2.2.getD t.1 (∅, none)).2 = c} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, resolveChoice, execEpochs_eq_execEpochsHist]
    rw [heq]
    exact (Set.to_countable _).measurableSet.preimage (measurable_frestrictLe τ₀)
  card_le t ω := by
    rw [resolveAssortment]
    set out := (execEpochs model K C₀ ω τ₀).2.2
    by_cases ht : t.1 < out.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact ((execEpochs_spec model K C₀ ω τ₀).1.1 _ (List.getElem_mem ht)).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt ht), Option.getD_none]
      simp
  inv_sufficient t ω i j hi := by
    rw [resolveAssortment] at hi
    set out := (execEpochs model K C₀ ω τ₀).2.2
    by_cases ht : t.1 < out.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at hi
      have hle := (execEpochs_spec model K C₀ ω τ₀).1.2 t.1 ht i hi j
      rw [outResourceUse_take_eq_sum_remainingInv model K C₀ T τ₀ t ω ht j] at hle
      simpa [remainingInv_def] using hle
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt ht),
        Option.getD_none] at hi
      simp at hi
  choice_mem t ω i hc := resolveChoice_mem_assortment model K C₀ T τ₀ t ω i hc
  mnl_law t s i := by
    classical
    set P := resolveMeasure model K T C₀ τ₀
    by_cases hs0 : s = ∅
    · subst hs0
      have hemp : {ω : EpochTraj N |
          resolveAssortment model K C₀ T τ₀ t ω = ∅ ∧
            resolveChoice model K C₀ T τ₀ t ω = some i} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hS hC
        have hmem := resolveChoice_mem_assortment model K C₀ T τ₀ t ω i hC
        rw [hS] at hmem; simp at hmem
      simp [hemp, mnlChoiceProb_apply]
    · by_cases hiS : i ∈ s
      · let Cfg := {c : (k : Fin τ₀) × (Π _ : Iic k.1, EpochOutcome N) × List (Fin N) //
          IsActiveCylinder model K C₀ T τ₀ t s c.1 c.2.1 c.2.2}
        let Cyl : Cfg → Set (EpochTraj N) := fun c ↦
          {ω | frestrictLe c.1.1.1 ω = c.1.2.1 ∧ (ω (c.1.1.1 + 1)).assortment = s ∧
            c.1.2.2 <+: (ω (c.1.1.1 + 1)).purchases}
        let CylBuy : Cfg → Set (EpochTraj N) := fun c ↦
          {ω | frestrictLe c.1.1.1 ω = c.1.2.1 ∧ (ω (c.1.1.1 + 1)).assortment = s ∧
            (c.1.2.2 ++ [i]) <+: (ω (c.1.1.1 + 1)).purchases}
        have hCyl_meas : ∀ c : Cfg, MeasurableSet (Cyl c) := fun c ↦ by
          have heq : Cyl c = frestrictLe (c.1.1.1 + 1) ⁻¹'
              {h' : Π _ : Iic (c.1.1.1 + 1), EpochOutcome N |
                frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) c.1.1.1.le_succ h' = c.1.2.1 ∧
                  (h' ⟨c.1.1.1 + 1, mem_Iic.mpr le_rfl⟩).assortment = s ∧
                  c.1.2.2 <+: (h' ⟨c.1.1.1 + 1, mem_Iic.mpr le_rfl⟩).purchases} := by
            ext ω; rfl
          rw [heq]
          exact (Set.to_countable _).measurableSet.preimage
            (measurable_frestrictLe (c.1.1.1 + 1))
        have hCylBuy_meas : ∀ c : Cfg, MeasurableSet (CylBuy c) := fun c ↦ by
          have heq : CylBuy c = frestrictLe (c.1.1.1 + 1) ⁻¹'
              {h' : Π _ : Iic (c.1.1.1 + 1), EpochOutcome N |
                frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) c.1.1.1.le_succ h' = c.1.2.1 ∧
                  (h' ⟨c.1.1.1 + 1, mem_Iic.mpr le_rfl⟩).assortment = s ∧
                  (c.1.2.2 ++ [i]) <+: (h' ⟨c.1.1.1 + 1, mem_Iic.mpr le_rfl⟩).purchases} := by
            ext ω; rfl
          rw [heq]
          exact (Set.to_countable _).measurableSet.preimage
            (measurable_frestrictLe (c.1.1.1 + 1))
        have hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (Cyl c₁) (Cyl c₂) := fun c₁ c₂ hne ↦ by
          dsimp only; rw [Set.disjoint_left]
          intro ω hω₁ hω₂
          exact hne (Subtype.ext (activeCylinder_disjoint_pair model K C₀ c₁.2 c₂.2 hω₁ hω₂))
        have hdisjBuy : Pairwise fun c₁ c₂ ↦ Disjoint (CylBuy c₁) (CylBuy c₂) :=
          fun c₁ c₂ hne ↦ by
            dsimp only; rw [Set.disjoint_left]
            intro ω hω₁ hω₂
            exact hne (Subtype.ext (activeCylinder_disjoint_pair model K C₀ c₁.2 c₂.2
              ⟨hω₁.1, hω₁.2.1, List.IsPrefix.trans (List.prefix_append c₁.1.2.2 [i]) hω₁.2.2⟩
              ⟨hω₂.1, hω₂.2.1, List.IsPrefix.trans (List.prefix_append c₂.1.2.2 [i]) hω₂.2.2⟩))
        have hUnionS : {ω : EpochTraj N | resolveAssortment model K C₀ T τ₀ t ω = s} =
            ⋃ c : Cfg, Cyl c := by
          ext ω
          have hget_iff : resolveAssortment model K C₀ T τ₀ t ω = s ↔
              (execEpochs model K C₀ ω τ₀).2.2[t.1]?.map Prod.fst = some s := by
            rw [resolveAssortment, List.getD_eq_getElem?_getD]
            cases hget : (execEpochs model K C₀ ω τ₀).2.2[t.1]? with
            | none => simp [Ne.symm hs0]
            | some p => simp
          rw [Set.mem_ofPred_eq, hget_iff, execEpochs_getElem?_fst_iff model K C₀ τ₀ ω t.1 s,
            Set.mem_iUnion]
          constructor
          · rintro ⟨k, pref, hcond⟩
            exact ⟨⟨⟨k, frestrictLe k.1 ω, pref⟩, hcond.1, hcond.2.1, hcond.2.2.2.2⟩,
              rfl, hcond.2.2.1, hcond.2.2.2.1⟩
          · rintro ⟨⟨⟨k, h, pref⟩, hc⟩, hfl, hS, hpre⟩
            rw [← hfl] at hc
            exact ⟨k, pref, hc.1, hc.2.1, hS, hpre, hc.2.2⟩
        have hUnionBuy : {ω : EpochTraj N |
            resolveAssortment model K C₀ T τ₀ t ω = s ∧
              resolveChoice model K C₀ T τ₀ t ω = some i} =
            ⋃ c : Cfg, CylBuy c := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨hS, hC⟩
            have hω : ω ∈ {ω' | resolveAssortment model K C₀ T τ₀ t ω' = s} := hS
            rw [hUnionS, Set.mem_iUnion] at hω
            obtain ⟨c, hc⟩ := hω
            refine ⟨c, hc.1, hc.2.1, ?_⟩
            set prev := execEpochs model K C₀ ω c.1.1.1
            have hpre_full : (execEpochs model K C₀ ω τ₀).2.2[t.1]? = some (s, some i) := by
              rw [resolveChoice, List.getD_eq_getElem?_getD] at hC
              rw [resolveAssortment, List.getD_eq_getElem?_getD] at hS
              cases hget : (execEpochs model K C₀ ω τ₀).2.2[t.1]? with
              | none => simp [hget, Ne.symm hs0] at hS
              | some p =>
                  simp only [hget, Option.getD_some] at hS hC
                  exact congrArg some (Prod.ext hS hC)
            have hstep : (execEpochPurchases model K s (ω (c.1.1.1 + 1)).purchases prev.2.1).2.2[
                c.1.2.2.length]? = some (s, some i) := by
              have hlen : (execEpochs model K C₀ ω c.1.1.1).2.2.length + c.1.2.2.length = t.1 := by
                simpa [execEpochs_eq_execEpochsHist, hc.1] using c.2.2.1
              have hpre_eq : (execEpochs model K C₀ ω τ₀).2.2[t.1]? =
                  (execEpochs model K C₀ ω (c.1.1.1 + 1)).2.2[t.1]? := by
                have hlt_succ : t.1 < (execEpochs model K C₀ ω (c.1.1.1 + 1)).2.2.length := by
                  rw [execEpochs_succ]; dsimp only
                  have hhal : prev.1 = false := by
                    simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.1
                  split_ifs with htr
                  · exact absurd (hhal.symm.trans htr) (by decide)
                  · rw [List.length_append]
                    have his : ((execEpochPurchases model K s (ω (c.1.1.1 + 1)).purchases
                        prev.2.1).2.2[c.1.2.2.length]?).isSome :=
                      (execEpochPurchases_getElem?_isSome_iff model K s
                        (ω (c.1.1.1 + 1)).purchases prev.2.1 c.1.2.2.length).mpr
                        ⟨c.1.2.2, rfl, hc.2.2, c.2.2.2.1, c.2.2.2.2.1,
                          by simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.2.2.2.2⟩
                    obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp his
                    have hlt := (List.getElem?_eq_some_iff.mp hx).1
                    dsimp only [prev] at hlt
                    rw [hc.2.1]; omega
                obtain ⟨tail, htail⟩ := execEpochs_prefix_le model K C₀ ω c.1.1.2
                rw [← htail, List.getElem?_append_left hlt_succ]
              rw [hpre_eq, execEpochs_succ] at hpre_full; dsimp only at hpre_full
              have hhal : prev.1 = false := by
                simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.1
              split_ifs at hpre_full with htr
              · exact absurd (hhal.symm.trans htr) (by decide)
              · have hge : (execEpochs model K C₀ ω c.1.1.1).2.2.length ≤ t.1 := by omega
                have hsub : t.1 - (execEpochs model K C₀ ω c.1.1.1).2.2.length =
                    c.1.2.2.length := by omega
                rw [List.getElem?_append_right hge, hsub, hc.2.1] at hpre_full
                exact hpre_full
            exact (execEpochPurchases_getElem?_some_iff model K s (ω (c.1.1.1 + 1)).purchases
              prev.2.1 c.1.2.2 hc.2.2 c.2.2.2.1 c.2.2.2.2.1
              (by simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.2.2.2.2)
              hiS).mp hstep
          · rintro ⟨c, hc⟩
            have hS : resolveAssortment model K C₀ T τ₀ t ω = s := by
              change ω ∈ {ω' : EpochTraj N | resolveAssortment model K C₀ T τ₀ t ω' = s}
              rw [hUnionS, Set.mem_iUnion]
              exact ⟨c, hc.1, hc.2.1, List.IsPrefix.trans (List.prefix_append _ _) hc.2.2⟩
            refine ⟨hS, ?_⟩
            set prev := execEpochs model K C₀ ω c.1.1.1
            have hstep : (execEpochPurchases model K s (ω (c.1.1.1 + 1)).purchases prev.2.1).2.2[
                c.1.2.2.length]? = some (s, some i) :=
              (execEpochPurchases_getElem?_some_iff model K s (ω (c.1.1.1 + 1)).purchases
                prev.2.1 c.1.2.2 (List.IsPrefix.trans (List.prefix_append _ _) hc.2.2) c.2.2.2.1
                c.2.2.2.2.1
                (by simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.2.2.2.2)
                hiS).mpr hc.2.2
            have hlen : prev.2.2.length + c.1.2.2.length = t.1 := by
              simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.2.1
            have hsucc_get : (execEpochs model K C₀ ω (c.1.1.1 + 1)).2.2[t.1]? =
                some (s, some i) := by
              rw [execEpochs_succ]; dsimp only
              have hhal : prev.1 = false := by
                simpa [prev, execEpochs_eq_execEpochsHist, hc.1] using c.2.1
              split_ifs with htr
              · exact absurd (hhal.symm.trans htr) (by decide)
              · have hge : (execEpochs model K C₀ ω c.1.1.1).2.2.length ≤ t.1 := by
                  change prev.2.2.length ≤ t.1; omega
                have hsub : t.1 - (execEpochs model K C₀ ω c.1.1.1).2.2.length =
                    c.1.2.2.length := by
                  change t.1 - prev.2.2.length = c.1.2.2.length; omega
                rw [List.getElem?_append_right hge, hsub, hc.2.1]
                exact hstep
            have hlt_succ : t.1 < (execEpochs model K C₀ ω (c.1.1.1 + 1)).2.2.length :=
              (List.getElem?_eq_some_iff.mp hsucc_get).1
            have hfull : (execEpochs model K C₀ ω τ₀).2.2[t.1]? = some (s, some i) := by
              obtain ⟨tail, htail⟩ := execEpochs_prefix_le model K C₀ ω c.1.1.2
              rw [← htail, List.getElem?_append_left hlt_succ]
              exact hsucc_get
            simp [resolveChoice, List.getD_eq_getElem?_getD, hfull]
        have hsum_Cyl : P.real {ω | resolveAssortment model K C₀ T τ₀ t ω = s} =
            ∑' c : Cfg, P.real (Cyl c) := by
          simp_rw [Measure.real_def]
          rw [hUnionS, measure_iUnion hdisj hCyl_meas,
            ENNReal.tsum_toReal_eq fun c ↦ measure_ne_top P (Cyl c)]
        have hsum_Buy : P.real {ω | resolveAssortment model K C₀ T τ₀ t ω = s ∧
              resolveChoice model K C₀ T τ₀ t ω = some i} =
            ∑' c : Cfg, P.real (CylBuy c) := by
          simp_rw [Measure.real_def]
          rw [hUnionBuy, measure_iUnion hdisjBuy hCylBuy_meas,
            ENNReal.tsum_toReal_eq fun c ↦ measure_ne_top P (CylBuy c)]
        have hratio : ∀ c : Cfg, P.real (CylBuy c) = P.real (Cyl c) * mnlChoiceProb model s i :=
          fun c ↦ by
            change P.real {ω | frestrictLe c.1.1.1 ω = c.1.2.1 ∧ (ω (c.1.1.1 + 1)).assortment = s ∧
                (c.1.2.2 ++ [i]) <+: (ω (c.1.1.1 + 1)).purchases} = _
            rw [measureReal_activeCylinder, measureReal_activeCylinder, List.map_append,
              List.prod_append, List.map_singleton, List.prod_singleton]
            ring
        rw [hsum_Buy, hsum_Cyl]
        simp_rw [hratio, tsum_mul_right]
      · have hemp : {ω : EpochTraj N |
            resolveAssortment model K C₀ T τ₀ t ω = s ∧
              resolveChoice model K C₀ T τ₀ t ω = some i} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hS hC
          have hmem := resolveChoice_mem_assortment model K C₀ T τ₀ t ω i hC
          exact hiS (hS ▸ hmem)
        simp [hemp, mnlChoiceProb_apply, hiS]

end PolicyExecution

end

end Papers.arxiv_2407_05564

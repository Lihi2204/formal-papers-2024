module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435, https://arxiv.org/abs/2411.08435, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08435.WeakCompatibility

/-!
# Finite-Horizon General-Policy Reduction and Markovian Optimal Policies (Remark 3)

Formalization of Remark 3 (`rmk:finite horizon`) of Julien Grand-Clément, Nian Si, and
Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes*
(`arXiv:2411.08435`, `moor_arxiv.tex`), extending `Papers.arxiv_2411_08435.WeakCompatibility`
from Markovian policies to arbitrary history-dependent finite-horizon policies and proving the
existence of a `μ`-independent Markovian optimal policy against Markovian uncertainty sequences
under weak `s`-DP-compatibility, compactness, and convexity.

## Main declarations (in `Papers.arxiv_2411_08435`)

- `augHistPolicy`, `augHistPolicy_def`, `augHistPolicy_apply`, `isHistPolicy_augHistPolicy`
- `restrictAugPolicy`, `restrictAugPolicy_def`, `restrictAugPolicy_apply`
- `finiteHorizonValue_hist_eq_rmdpHistValue_augmented`
- `rmdpHistValue_augmented_stationary_eq_finiteHorizonValue`
- `exists_markovian_optimal_finiteHorizon_of_isWeaklySDPCompatible`
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

section FiniteHorizonGeneralReduction

variable {S A : Type*}

/-- Lift an arbitrary history-dependent policy `π` on `S` to a history-dependent policy on the
time-augmented state space `Option (Fin (H + 1) × S)`, defaulting `none` to `s₀`. -/
def augHistPolicy (H : ℕ) (s₀ : S) (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) :
    ∀ t : ℕ, (Fin t → Option (Fin (H + 1) × S) × A) × Option (Fin (H + 1) × S) → A → ℝ :=
  fun t h ↦ π t (fun i ↦ ((h.1 i).1.elim s₀ Prod.snd, (h.1 i).2), h.2.elim s₀ Prod.snd)

/-- Unfolding formula for `augHistPolicy`. -/
lemma augHistPolicy_def (H : ℕ) (s₀ : S) (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) :
    augHistPolicy H s₀ π =
      fun t h ↦ π t (fun i ↦ ((h.1 i).1.elim s₀ Prod.snd, (h.1 i).2), h.2.elim s₀ Prod.snd) := by
  rfl

/-- Evaluation formula for `augHistPolicy`. -/
@[simp, grind =] lemma augHistPolicy_apply (H : ℕ) (s₀ : S)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) (t : ℕ)
    (h : (Fin t → Option (Fin (H + 1) × S) × A) × Option (Fin (H + 1) × S)) (a : A) :
    augHistPolicy H s₀ π t h a =
      π t (fun i ↦ ((h.1 i).1.elim s₀ Prod.snd, (h.1 i).2), h.2.elim s₀ Prod.snd) a := by
  rfl

/-- Every history-dependent policy on `S` lifts via `augHistPolicy` to a history-dependent policy
on the time-augmented state space. -/
lemma isHistPolicy_augHistPolicy [Fintype A] (H : ℕ) (s₀ : S)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π) :
    IsHistPolicy (augHistPolicy H s₀ π) := fun t _ ↦ hπ t _

/-- Restrict a stationary policy `σ` on `Option (Fin (H + 1) × S)` to a finite-horizon Markovian
policy `Fin (H + 1) → S → A → ℝ`. -/
def restrictAugPolicy (H : ℕ) (σ : Option (Fin (H + 1) × S) → A → ℝ) :
    Fin (H + 1) → S → A → ℝ := fun t s ↦ σ (some (t, s))

/-- Unfolding formula for `restrictAugPolicy`. -/
lemma restrictAugPolicy_def (H : ℕ) (σ : Option (Fin (H + 1) × S) → A → ℝ) :
    restrictAugPolicy H σ = fun t s ↦ σ (some (t, s)) := by rfl

/-- Evaluation formula for `restrictAugPolicy`. -/
@[simp, grind =] lemma restrictAugPolicy_apply (H : ℕ) (σ : Option (Fin (H + 1) × S) → A → ℝ)
    (t : Fin (H + 1)) (s : S) (a : A) :
    restrictAugPolicy H σ t s a = σ (some (t, s)) a := by rfl

private def embedAugHist (H : ℕ) (t : ℕ) (ht : t ≤ H) (h : (Fin t → S × A) × S) :
    (Fin t → Option (Fin (H + 1) × S) × A) × Option (Fin (H + 1) × S) :=
  (fun i ↦ (some (⟨i.1, by omega⟩, (h.1 i).1), (h.1 i).2), some (⟨t, by omega⟩, h.2))

private lemma embedAugHist_inj (H t : ℕ) (ht : t ≤ H) :
    Function.Injective (embedAugHist (S := S) (A := A) H t ht) := by
  rintro ⟨hbar₁, s₁⟩ ⟨hbar₂, s₂⟩ heq
  rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext_iff.mp (Option.some.inj h2)).2
  have hi := Prod.ext_iff.mp (congrFun h1 i)
  exact Prod.ext (Prod.ext_iff.mp (Option.some.inj hi.1)).2 hi.2

private lemma rmdpTrajLaw_aug_le (H : ℕ)
    (π_aug : ∀ t : ℕ, (Fin t → Option (Fin (H + 1) × S) × A) × Option (Fin (H + 1) × S) → A → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (hπ_eq : ∀ t (ht : t ≤ H) h, π_aug t (embedAugHist H t ht h) = π t h)
    (P : Fin (H + 1) → S → A → S → ℝ) (s : S) :
    ∀ t : ℕ, ∀ (ht : t ≤ H) h_aug,
      (∀ h, h_aug = embedAugHist H t ht h →
        rmdpTrajLaw π_aug (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) t h_aug =
          rmdpTrajLaw π (markovHistAdversary H P) s t h) ∧
      ((∀ h, h_aug ≠ embedAugHist H t ht h) →
        rmdpTrajLaw π_aug (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) t h_aug =
          0)
  | 0, ht, ⟨hbar, x⟩ => by
      classical
      constructor
      · intro h heq; cases (Prod.ext_iff.mp heq).2
        simp [rmdpTrajLaw_zero]
      · intro hne
        have hx : x ≠ some (0, s) := fun hx ↦
          hne (Fin.elim0, s) (Prod.ext (Subsingleton.elim _ _) (hx.trans rfl))
        simp [rmdpTrajLaw_zero, hx]
  | t + 1, ht, h_aug => by
      have ht_le : t ≤ H := Nat.le_of_succ_le ht
      have ih := rmdpTrajLaw_aug_le H π_aug π hπ_eq P s t ht_le
      let h_prev := (Fin.init h_aug.1, (h_aug.1 (Fin.last t)).1)
      let a := (h_aug.1 (Fin.last t)).2
      constructor
      · intro h heq
        have hprev_eq :
            h_prev = embedAugHist H t ht_le (Fin.init h.1, (h.1 (Fin.last t)).1) := by
          subst heq
          refine Prod.ext (funext fun i ↦ ?_) ?_ <;>
            simp [h_prev, embedAugHist, Fin.init_def]
        have ha_eq : (h_aug.1 (Fin.last t)).2 = (h.1 (Fin.last t)).2 := by subst heq; rfl
        have hx_eq : h_aug.2 = some (⟨t + 1, by omega⟩, h.2) := by
          subst heq; rfl
        have hrec := (ih h_prev).1 (Fin.init h.1, (h.1 (Fin.last t)).1) hprev_eq
        dsimp only [h_prev] at hrec
        rw [rmdpTrajLaw_succ, rmdpTrajLaw_succ, hrec,
          show (Fin.init h_aug.1, (h_aug.1 (Fin.last t)).1) =
            embedAugHist H t ht_le (Fin.init h.1, (h.1 (Fin.last t)).1) from hprev_eq,
          hπ_eq t ht_le]
        change _ * _ * augMarkovKernel H P h_prev.2 (h_aug.1 (Fin.last t)).2 h_aug.2 =
          _ * _ * markovHistAdversary H P t (Fin.init h.1) (h.1 (Fin.last t)).1
            (h.1 (Fin.last t)).2 h.2
        rw [hprev_eq, ha_eq, hx_eq]
        simp [embedAugHist, show t < H by omega, show t < H + 1 by omega]
      · intro hne
        rw [rmdpTrajLaw_succ]
        by_cases hex : ∃ hp, h_prev = embedAugHist H t ht_le hp
        · obtain ⟨hp, hpeq⟩ := hex
          have hker0 : augMarkovKernel H P h_prev.2 a h_aug.2 = 0 := by
            rw [hpeq]
            cases h2 : h_aug.2 with
            | none => simp [embedAugHist, show t < H by omega]
            | some ts' =>
                rcases ts' with ⟨t', s'⟩
                dsimp [embedAugHist]
                rw [augMarkovKernel_some_some]
                split_ifs with ht' ht''
                · exfalso
                  refine hne (Fin.snoc hp.1 (hp.2, a), s') (Prod.ext (funext fun i ↦ ?_) ?_)
                  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
                    · simp only [Fin.snoc_last, embedAugHist]
                      exact Prod.ext (Prod.ext_iff.mp hpeq).2 rfl
                    · have hj := congrFun (Prod.ext_iff.mp hpeq).1 j
                      simp only [h_prev, embedAugHist, Fin.init_def] at hj
                      simp only [Fin.snoc_castSucc, embedAugHist]
                      exact hj
                  · exact Option.some.inj (by rw [h2]; simp [embedAugHist, Fin.ext_iff, ht''])
                · rfl
                · rfl
          have hker0' :
              stationaryHistAdversary (augMarkovKernel H P) t (Fin.init h_aug.1)
                (h_aug.1 (Fin.last t)).1 (h_aug.1 (Fin.last t)).2 h_aug.2 = 0 := by
            simpa [stationaryHistAdversary_apply] using hker0
          rw [hker0', mul_zero]
        · have hne' : ∀ hp, h_prev ≠ embedAugHist H t ht_le hp := fun hp hq ↦ hex ⟨hp, hq⟩
          have h0 := (ih h_prev).2 hne'
          dsimp only [h_prev] at h0
          rw [h0, zero_mul, zero_mul]

private lemma rmdpTrajLaw_aug_gt (H : ℕ)
    (π_aug : ∀ t : ℕ, (Fin t → Option (Fin (H + 1) × S) × A) × Option (Fin (H + 1) × S) → A → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (hπ_eq : ∀ t (ht : t ≤ H) h, π_aug t (embedAugHist H t ht h) = π t h)
    (P : Fin (H + 1) → S → A → S → ℝ) (s : S) :
    ∀ t : ℕ, H < t → ∀ h_aug, h_aug.2 ≠ none →
      rmdpTrajLaw π_aug (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) t h_aug = 0
  | 0, ht, _, _ => by omega
  | t + 1, ht, h_aug, hne => by
      rw [rmdpTrajLaw_succ]
      let h_prev := (Fin.init h_aug.1, (h_aug.1 (Fin.last t)).1)
      obtain ⟨ts, hts⟩ := Option.ne_none_iff_exists'.mp hne
      by_cases htH : t = H
      · have ht_le : t ≤ H := le_of_eq htH
        by_cases hex : ∃ hp, h_prev = embedAugHist H t ht_le hp
        · obtain ⟨hp, hpeq⟩ := hex
          have hker0 :
              stationaryHistAdversary (augMarkovKernel H P) t (Fin.init h_aug.1)
                (h_aug.1 (Fin.last t)).1 (h_aug.1 (Fin.last t)).2 h_aug.2 = 0 := by
            rw [stationaryHistAdversary_apply]
            change augMarkovKernel H P h_prev.2 _ h_aug.2 = 0
            rw [hpeq, hts]
            dsimp [embedAugHist]
            rw [augMarkovKernel_some_some]
            simp [htH]
          rw [hker0, mul_zero]
        · have h0 := (rmdpTrajLaw_aug_le H π_aug π hπ_eq P s t ht_le h_prev).2
            (fun hp hq ↦ hex ⟨hp, hq⟩)
          dsimp only [h_prev] at h0
          rw [h0, zero_mul, zero_mul]
      · have ht' : H < t := by omega
        by_cases hprev_none : h_prev.2 = none
        · have hker0 :
              stationaryHistAdversary (augMarkovKernel H P) t (Fin.init h_aug.1)
                (h_aug.1 (Fin.last t)).1 (h_aug.1 (Fin.last t)).2 h_aug.2 = 0 := by
            rw [stationaryHistAdversary_apply]
            change augMarkovKernel H P h_prev.2 _ h_aug.2 = 0
            rw [hprev_none, hts, augMarkovKernel_none_some]
          rw [hker0, mul_zero]
        · have h0 := rmdpTrajLaw_aug_gt H π_aug π hπ_eq P s t ht' h_prev hprev_none
          dsimp only [h_prev] at h0
          rw [h0, zero_mul, zero_mul]

private lemma rmdpHistValue_aug_eq_finiteHorizonValue [Fintype S] [Fintype A] (H : ℕ)
    (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π_aug : ∀ t : ℕ, (Fin t → Option (Fin (H + 1) × S) × A) × Option (Fin (H + 1) × S) → A → ℝ}
    (hπ_aug : IsHistPolicy π_aug)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (_hπ : IsHistPolicy π)
    (hπ_eq : ∀ t (ht : t ≤ H) h, π_aug t (embedAugHist H t ht h) = π t h)
    {P : Fin (H + 1) → S → A → S → ℝ} (hP : ∀ t, IsMDPTransitionKernel (P t)) (s : S) :
    rmdpHistValue (augStateActionReward H r₀) γ π_aug
        (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) =
      finiteHorizonValue H (stateActionReward r₀) γ π (markovHistAdversary H P) s := by
  classical
  have hP_aug : ∀ t hbar, IsMDPTransitionKernel
      (stationaryHistAdversary (augMarkovKernel H P) t hbar) := fun _ _ ↦
    isMDPTransitionKernel_augMarkovKernel H hP
  rw [rmdpHistValue_eq_tsum _ hγ₀ hγ₁ hπ_aug hP_aug, finiteHorizonValue_apply]
  have hzero : ∀ t ∉ Finset.range (H + 1),
      γ ^ t * rmdpStageExp (fun h a x' ↦ augStateActionReward H r₀ h.2 a x') π_aug
        (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) t = 0 := fun t ht ↦ by
    have hgt : H < t := by have h' := Finset.mem_range.not.mp ht; omega
    rw [rmdpStageExp_apply, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun h_aug _ ↦ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun x' _ ↦ ?_
    by_cases hx : h_aug.2 = none
    · simp [hx, augStateActionReward_apply]
    · simp [rmdpTrajStepLaw_apply, rmdpTrajLaw_aug_gt H π_aug π hπ_eq P s t hgt h_aug hx]
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun t ht_mem ↦ ?_
  have ht : t ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
  congr 1
  rw [rmdpStageExp_apply, rmdpStageExp_apply, ← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image (embedAugHist H t ht)))]
  · rw [Finset.sum_image (fun x _ y _ hxy ↦ embedAugHist_inj H t ht hxy)]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hL := (rmdpTrajLaw_aug_le H π_aug π hπ_eq P s t ht _).1 h rfl
    have h2 : (embedAugHist (S := S) (A := A) H t ht h).2 = some (⟨t, by omega⟩, h.2) := rfl
    have hS1 : (∑ x', augMarkovKernel H P (some (⟨t, by omega⟩, h.2)) a x' * r₀ h.2 a) =
        r₀ h.2 a := by
      rw [← Finset.sum_mul, (isMDPTransitionKernel_augMarkovKernel H hP).sum_eq_one _ a, one_mul]
    have hS2 : (∑ s', markovHistAdversary H P t h.1 h.2 a s' * r₀ h.2 a) = r₀ h.2 a := by
      rw [← Finset.sum_mul]
      have hsum : (∑ s', markovHistAdversary H P t h.1 h.2 a s') = 1 := by
        simp [markovHistAdversary_apply, show t < H + 1 by omega,
          (hP ⟨t, by omega⟩).sum_eq_one h.2 a]
      rw [hsum, one_mul]
    simp only [rmdpTrajStepLaw_apply, stationaryHistAdversary_apply, h2,
      augStateActionReward_apply, stateActionReward_apply]
    rw [hL, hπ_eq t ht h]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [hS1, hS2]
  · intro h_aug _ hnot
    have hne : ∀ h, h_aug ≠ embedAugHist H t ht h := fun h heq ↦
      hnot (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, heq.symm⟩)
    have h0 := (rmdpTrajLaw_aug_le H π_aug π hπ_eq P s t ht h_aug).2 hne
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun x' _ ↦ ?_
    simp [rmdpTrajStepLaw_apply, h0]

/-- General history-dependent finite-horizon value equals the infinite-horizon value of
`augHistPolicy H s₀ π` in the time-augmented RMDP starting from `(0, s)`. -/
theorem finiteHorizonValue_hist_eq_rmdpHistValue_augmented [Fintype S] [Fintype A]
    (H : ℕ) (s₀ : S) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : Fin (H + 1) → S → A → S → ℝ} (hP : ∀ t, IsMDPTransitionKernel (P t)) (s : S) :
    finiteHorizonValue H (stateActionReward r₀) γ π (markovHistAdversary H P) s =
      rmdpHistValue (augStateActionReward H r₀) γ (augHistPolicy H s₀ π)
        (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) :=
  (rmdpHistValue_aug_eq_finiteHorizonValue H r₀ hγ₀ hγ₁ (isHistPolicy_augHistPolicy H s₀ hπ) hπ
    (fun t ht h ↦ by ext a; simp [embedAugHist]) hP s).symm

/-- Any stationary policy `σ` on the time-augmented state space yields the same value from `(0, s)`
as the Markovian policy `restrictAugPolicy H σ` in the finite-horizon RMDP. -/
theorem rmdpHistValue_augmented_stationary_eq_finiteHorizonValue [Fintype S] [Fintype A]
    (H : ℕ) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {σ : Option (Fin (H + 1) × S) → A → ℝ} (hσ : IsStationaryPolicy σ)
    {P : Fin (H + 1) → S → A → S → ℝ} (hP : ∀ t, IsMDPTransitionKernel (P t)) (s : S) :
    rmdpHistValue (augStateActionReward H r₀) γ (stationaryHistPolicy σ)
        (stationaryHistAdversary (augMarkovKernel H P)) (some (0, s)) =
      finiteHorizonValue H (stateActionReward r₀) γ
        (markovHistPolicy H (restrictAugPolicy H σ)) (markovHistAdversary H P) s :=
  rmdpHistValue_aug_eq_finiteHorizonValue H r₀ hγ₀ hγ₁ (isHistPolicy_stationaryHistPolicy hσ)
    (isHistPolicy_markovHistPolicy H fun t s' ↦ hσ (some (t, s')))
    (fun t ht h ↦ by
      ext a
      simp [stationaryHistPolicy, embedAugHist, show t < H + 1 by omega]) hP s

/-- Remark 3 (`rmk:finite horizon`): for a nonempty compact convex weakly `s`-DP-compatible
uncertainty set, there exists a `μ`-independent finite-horizon Markovian policy `πstar` that is
optimal over all history-dependent policies against Markovian uncertainty sequences. -/
theorem exists_markovian_optimal_finiteHorizon_of_isWeaklySDPCompatible [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (H : ℕ) {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsWeaklySDPCompatible Ps) (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ πstar : Fin (H + 1) → S → A → ℝ, (∀ t, IsStationaryPolicy (πstar t)) ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        IsMaxOn (fun π ↦ sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ
            μ π (markovHistAdversary H P)) '' Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)))
          (histPolicySet S A) (markovHistPolicy H πstar) ∧
        sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ μ
            (markovHistPolicy H πstar) (markovHistAdversary H P)) ''
            Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)) =
          sSup ((fun π ↦ sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ
            μ π (markovHistAdversary H P)) '' Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps))) ''
            histPolicySet S A) := by
  classical
  obtain ⟨hne_a, hc_a, hconv_a, hker_a, hCompat_a⟩ :=
    isWeaklySDPCompatible_augMarkovKernelSet H hPs_ne hc hconv hPs hCompat
  let r_aug : Option (Fin (H + 1) × S) → A → ℝ :=
    fun x a ↦ match x with | some (_, s) => r₀ s a | none => 0
  have hr_aug : augStateActionReward H r₀ = stateActionReward r_aug := by
    ext x a x'; cases x <;> simp [augStateActionReward_apply, r_aug]
  obtain ⟨_, σstar, hσstar_mem, _, hσstar_opt⟩ :=
    exists_stationary_optimal_of_isWeaklySDPCompatible hne_a hc_a hconv_a hker_a hCompat_a
      r_aug hγ₀ hγ₁
  have hσstar : IsStationaryPolicy σstar := mem_stationaryPolicySet_iff.mp hσstar_mem
  refine ⟨restrictAugPolicy H σstar, fun t s ↦ hσstar (some (t, s)), fun μ hμ ↦ ?_⟩
  let μ_aug : Option (Fin (H + 1) × S) → ℝ := fun x ↦ match x with
    | some (t, s) => if t = 0 then μ s else 0
    | none => 0
  have hμ_aug : IsProbDist μ_aug := by
    refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · cases x with
      | none => exact le_rfl
      | some ts =>
          rcases ts with ⟨t, s⟩
          dsimp only [μ_aug]
          split_ifs
          · exact hμ.nonneg s
          · exact le_rfl
    · rw [Fintype.sum_option, Fintype.sum_prod_type]
      dsimp only [μ_aug]
      rw [zero_add, Finset.sum_eq_single 0]
      · simp [hμ.sum_eq_one]
      · intro t _ ht; exact Finset.sum_eq_zero fun s _ ↦ by simp [ht]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have hsum_eq : ∀ f : Option (Fin (H + 1) × S) → ℝ,
      (∑ x, μ_aug x * f x) = ∑ s, μ s * f (some (0, s)) := fun f ↦ by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    dsimp only [μ_aug]
    rw [zero_mul, zero_add, Finset.sum_eq_single 0]
    · simp
    · intro t _ ht; exact Finset.sum_eq_zero fun s _ ↦ by simp [ht]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have himg_eq : ∀ π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ, IsHistPolicy π →
      (fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ μ π
        (markovHistAdversary H P)) '' Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps) =
      (fun P_aug ↦ ∑ x, μ_aug x * rmdpHistValue (augStateActionReward H r₀) γ
        (augHistPolicy H (Classical.arbitrary S) π) (stationaryHistAdversary P_aug) x) ''
        augMarkovKernelSet H Ps := fun π hπ ↦ by
    ext v; constructor
    · rintro ⟨P, hP, rfl⟩
      refine ⟨augMarkovKernel H P, mem_augMarkovKernelSet_iff.mpr ⟨P, hP, rfl⟩, ?_⟩
      dsimp only
      rw [hsum_eq, finiteHorizonExpectedReturn_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congr_arg (μ s * ·) ?_
      exact (finiteHorizonValue_hist_eq_rmdpHistValue_augmented H (Classical.arbitrary S) r₀
        hγ₀ hγ₁ hπ (fun t ↦ hPs (P t) (hP t trivial)) s).symm
    · rintro ⟨_, hK, rfl⟩
      rcases mem_augMarkovKernelSet_iff.mp hK with ⟨P, hP, rfl⟩
      refine ⟨P, hP, ?_⟩
      dsimp only
      rw [hsum_eq, finiteHorizonExpectedReturn_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congr_arg (μ s * ·) ?_
      exact finiteHorizonValue_hist_eq_rmdpHistValue_augmented H (Classical.arbitrary S) r₀
        hγ₀ hγ₁ hπ (fun t ↦ hPs (P t) (hP t trivial)) s
  have hstar_val :
      sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ μ
          (markovHistPolicy H (restrictAugPolicy H σstar)) (markovHistAdversary H P)) ''
          Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)) =
        sInf ((fun P_aug ↦ ∑ x, μ_aug x * rmdpHistValue (augStateActionReward H r₀) γ
          (stationaryHistPolicy σstar) (stationaryHistAdversary P_aug) x) ''
          augMarkovKernelSet H Ps) := by
    congr 1; ext v; constructor
    · rintro ⟨P, hP, rfl⟩
      refine ⟨augMarkovKernel H P, mem_augMarkovKernelSet_iff.mpr ⟨P, hP, rfl⟩, ?_⟩
      dsimp only
      rw [hsum_eq, finiteHorizonExpectedReturn_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congr_arg (μ s * ·) ?_
      exact rmdpHistValue_augmented_stationary_eq_finiteHorizonValue H r₀ hγ₀ hγ₁ hσstar
        (fun t ↦ hPs (P t) (hP t trivial)) s
    · rintro ⟨_, hK, rfl⟩
      rcases mem_augMarkovKernelSet_iff.mp hK with ⟨P, hP, rfl⟩
      refine ⟨P, hP, ?_⟩
      dsimp only
      rw [hsum_eq, finiteHorizonExpectedReturn_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congr_arg (μ s * ·) ?_
      exact (rmdpHistValue_augmented_stationary_eq_finiteHorizonValue H r₀ hγ₀ hγ₁ hσstar
        (fun t ↦ hPs (P t) (hP t trivial)) s).symm
  obtain ⟨hmax_aug, _⟩ := hσstar_opt μ_aug hμ_aug
  have hle : ∀ π ∈ histPolicySet S A,
      sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ μ
          (markovHistPolicy H (restrictAugPolicy H σstar)) (markovHistAdversary H P)) ''
          Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)) ≥
        sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ μ π
          (markovHistAdversary H P)) '' Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)) := by
    intro π hπ
    rw [hstar_val, himg_eq π (mem_histPolicySet_iff.mp hπ)]
    have hmax' := hmax_aug (mem_histPolicySet_iff.mpr
      (isHistPolicy_augHistPolicy H (Classical.arbitrary S) (mem_histPolicySet_iff.mp hπ)))
    rw [Set.mem_ofPred_eq] at hmax'
    dsimp only at hmax'
    simpa only [← hr_aug] using hmax'
  refine ⟨fun π hπ ↦ hle π hπ, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨sInf ((fun P ↦ finiteHorizonExpectedReturn H (stateActionReward r₀) γ μ
        (markovHistPolicy H (restrictAugPolicy H σstar)) (markovHistAdversary H P)) ''
        Set.univ.pi (fun _ : Fin (H + 1) ↦ Ps)), fun y ⟨π, hπ, hy⟩ ↦ ?_⟩ ?_
    · rw [← hy]; exact hle π hπ
    · exact ⟨markovHistPolicy H (restrictAugPolicy H σstar),
        mem_histPolicySet_iff.mpr (isHistPolicy_markovHistPolicy H fun t s ↦ hσstar (some (t, s))),
        rfl⟩
  · refine csSup_le (Set.Nonempty.image _ (nonempty_histPolicySet S A)) fun y ⟨π, hπ, hy⟩ ↦ ?_
    rw [← hy]; exact hle π hπ

end FiniteHorizonGeneralReduction

end Papers.arxiv_2411_08435

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09476.HittingEquations

/-!
# Stage-Drift Comparison Principles, Phase Chaining, and Section 1 Time Identities

This module establishes the real-valued superharmonic/subharmonic stage-drift comparison principles,
upward-closed multi-phase chaining inequalities, and the two preliminary theorems of Section 1
(*Preliminaries*) of Lenka Kopfová and Josef Tkadlec, *"Colonization times in Moran process on
graphs"* (`arXiv:2410.09476v1`):

1. `classicColonizationTime_le_colonizationTime`:
   for any graph `D` and vertex `v`, `T_L(D, v) ≤ T(D, v)`.
2. `colonizationTime_eq_card_mul_realTime`: for any graph `D` and starting vertex `v`,
   `T(D, v) = n · R(D, v)`.

## Main declarations

* `Papers.arxiv_2410_09476.hittingTimeFrom_le_of_step`, `le_hittingTimeFrom_of_step`,
  `hittingTimeFrom_eq_of_step` (and classic-Moran analogues): real-valued stage-drift comparison
  principles on invariant state families.
* `Papers.arxiv_2410_09476.hittingTimeFrom_le_hittingTimeFrom_add`,
  `classicHittingTimeFrom_le_classicHittingTimeFrom_add`: upward-closed phase decomposition.
* `Papers.arxiv_2410_09476.classicColonizationTime_le_colonizationTime`,
  `maxClassicColonizationTime_le_maxColonizationTime`: `T_L(D, v) ≤ T(D, v)` and `T_L(D) ≤ T(D)`.
* `Papers.arxiv_2410_09476.colonizationTime_eq_card_mul_realTime`: `T(D, v) = n · R(D, v)`.

## Source correspondence

* Theorem `\label{thm:normal is slower than limit}` (`T(G, v) ≥ T_L(G, v)`) —
  `arxiv.tex`, lines 608–619.
* Theorem `T(G, v) = n · R(G, v)` — `arxiv.tex`, lines 630–637.

## Formalization Notes

* Proof of `\label{thm:normal is slower than limit}` (`arxiv.tex`,
  line 617): writes $\E[t_k^L] \ge \E[t_k]$ after showing $P_k \le P_k^L$, reversing the
  reciprocal inequality $\E[t_k^L] \le \E[t_k]$ needed for the theorem's true conclusion
  $\T(G, v) \ge \TL(G, v)$ (witnessed on $K_2$ in `errata_completeTwo_stageTime_reversed`).
-/

public section

namespace Papers.arxiv_2410_09476

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

section DriftComparisonAndChaining

variable {V : Type*} [Fintype V]

private lemma hitting_le_of_jump_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {H Φ : Set V → ℝ} {expP : Set V → V → ℝ} {gainP : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hexp_nn : ∀ X w, 0 ≤ expP X w)
    (hexp_mem : ∀ {X w}, w ∈ X → expP X w = 0)
    (hgain_pos : ∀ {X}, IsStartingState D X → X ≠ Set.univ → 0 < gainP X)
    (hH_mem : ∀ {X}, X ∈ B → H X = 0)
    (hjump : ∀ {X}, IsStartingState D X → X ∉ B →
      gainP X * H X = 1 + ∑ w : V, expP X w * H (insert w X))
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < expP X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → 0 ≤ Φ X)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      1 + ∑ w : V, expP X w * Φ (insert w X) ≤ gainP X * Φ X) :
    H M₀ ≤ Φ M₀ := by
  suffices hall : ∀ (k : ℕ) ⦃X : Set V⦄, (Xᶜ).ncard = k → X ∈ I → M₀ ⊆ X → H X ≤ Φ X from
    hall _ rfl hM₀I Set.Subset.rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X hk hXI hsub
    by_cases hXB : X ∈ B
    · rw [hH_mem hXB]
      exact hB hXI hsub hXB
    · have hX_start : IsStartingState D X := hstart.mono hsub
      have hX_ne : X ≠ Set.univ := fun heq ↦ hXB (heq ▸ huniv)
      have hP : 0 < gainP X := hgain_pos hX_start hX_ne
      have hsum_le : ∑ w : V, expP X w * H (insert w X) ≤
          ∑ w : V, expP X w * Φ (insert w X) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hpos : 0 < expP X w
        · have hw : w ∉ X := fun hwX ↦ by simp [hexp_mem hwX] at hpos
          have hlt : ((insert w X)ᶜ).ncard < k := by
            have := ncard_compl_insert_add_one hw
            omega
          exact mul_le_mul_of_nonneg_left
            (ih _ hlt rfl (hclosed hXI hsub hXB hw hpos) (hsub.trans (Set.subset_insert w X)))
            hpos.le
        · have h0 : expP X w = 0 := le_antisymm (not_lt.mp hpos) (hexp_nn X w)
          simp [h0]
      have hjeq := hjump hX_start hXB
      have hmul_le : gainP X * H X ≤ gainP X * Φ X := by linarith [hstep hXI hsub hXB]
      exact le_of_mul_le_mul_left hmul_le hP

private lemma le_hitting_of_jump_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {H Ψ : Set V → ℝ} {expP : Set V → V → ℝ} {gainP : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hexp_nn : ∀ X w, 0 ≤ expP X w)
    (hexp_mem : ∀ {X w}, w ∈ X → expP X w = 0)
    (hgain_pos : ∀ {X}, IsStartingState D X → X ≠ Set.univ → 0 < gainP X)
    (hH_mem : ∀ {X}, X ∈ B → H X = 0)
    (hjump : ∀ {X}, IsStartingState D X → X ∉ B →
      gainP X * H X = 1 + ∑ w : V, expP X w * H (insert w X))
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < expP X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → Ψ X ≤ 0)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      gainP X * Ψ X ≤ 1 + ∑ w : V, expP X w * Ψ (insert w X)) :
    Ψ M₀ ≤ H M₀ := by
  suffices hall : ∀ (k : ℕ) ⦃X : Set V⦄, (Xᶜ).ncard = k → X ∈ I → M₀ ⊆ X → Ψ X ≤ H X from
    hall _ rfl hM₀I Set.Subset.rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X hk hXI hsub
    by_cases hXB : X ∈ B
    · rw [hH_mem hXB]
      exact hB hXI hsub hXB
    · have hX_start : IsStartingState D X := hstart.mono hsub
      have hX_ne : X ≠ Set.univ := fun heq ↦ hXB (heq ▸ huniv)
      have hP : 0 < gainP X := hgain_pos hX_start hX_ne
      have hsum_ge : ∑ w : V, expP X w * Ψ (insert w X) ≤
          ∑ w : V, expP X w * H (insert w X) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hpos : 0 < expP X w
        · have hw : w ∉ X := fun hwX ↦ by simp [hexp_mem hwX] at hpos
          have hlt : ((insert w X)ᶜ).ncard < k := by
            have := ncard_compl_insert_add_one hw
            omega
          exact mul_le_mul_of_nonneg_left
            (ih _ hlt rfl (hclosed hXI hsub hXB hw hpos) (hsub.trans (Set.subset_insert w X)))
            hpos.le
        · have h0 : expP X w = 0 := le_antisymm (not_lt.mp hpos) (hexp_nn X w)
          simp [h0]
      have hjeq := hjump hX_start hXB
      have hmul_le : gainP X * Ψ X ≤ gainP X * H X := by linarith [hstep hXI hsub hXB]
      exact le_of_mul_le_mul_left hmul_le hP

/-- **Real-valued superharmonic upper bound for `hittingTimeFrom` on an invariant state family.** -/
theorem hittingTimeFrom_le_of_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {Φ : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < continuousExpandProb D X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → 0 ≤ Φ X)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      1 + ∑ w : V, continuousExpandProb D X w * Φ (insert w X) ≤
        continuousGainProb D X * Φ X) :
    hittingTimeFrom D B M₀ ≤ Φ M₀ :=
  hitting_le_of_jump_step huniv hstart hM₀I
    (continuousExpandProb_nonneg D) (fun hw ↦ continuousExpandProb_of_mem hw)
    (fun hX hne ↦ hX.continuousGainProb_pos hne)
    (fun hXB ↦ hittingTimeFrom_eq_zero_of_mem hXB)
    (fun hX hXB ↦ hittingTimeFrom_jump_eq huniv hX hXB)
    hclosed hB hstep

/-- **Real-valued subharmonic lower bound for `hittingTimeFrom` on an invariant state family.** -/
theorem le_hittingTimeFrom_of_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {Ψ : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < continuousExpandProb D X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → Ψ X ≤ 0)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      continuousGainProb D X * Ψ X ≤
        1 + ∑ w : V, continuousExpandProb D X w * Ψ (insert w X)) :
    Ψ M₀ ≤ hittingTimeFrom D B M₀ :=
  le_hitting_of_jump_step huniv hstart hM₀I
    (continuousExpandProb_nonneg D) (fun hw ↦ continuousExpandProb_of_mem hw)
    (fun hX hne ↦ hX.continuousGainProb_pos hne)
    (fun hXB ↦ hittingTimeFrom_eq_zero_of_mem hXB)
    (fun hX hXB ↦ hittingTimeFrom_jump_eq huniv hX hXB)
    hclosed hB hstep

/-- **Exact value characterization for `hittingTimeFrom` on an invariant state family.** -/
theorem hittingTimeFrom_eq_of_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {Φ : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < continuousExpandProb D X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → Φ X = 0)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      continuousGainProb D X * Φ X =
        1 + ∑ w : V, continuousExpandProb D X w * Φ (insert w X)) :
    hittingTimeFrom D B M₀ = Φ M₀ :=
  le_antisymm
    (hittingTimeFrom_le_of_step huniv hstart hM₀I hclosed
      (fun _ hXI hsub hXB ↦ (hB hXI hsub hXB).symm.le)
      (fun _ hXI hsub hXB ↦ (hstep hXI hsub hXB).symm.le))
    (le_hittingTimeFrom_of_step huniv hstart hM₀I hclosed
      (fun _ hXI hsub hXB ↦ (hB hXI hsub hXB).le)
      (fun _ hXI hsub hXB ↦ (hstep hXI hsub hXB).le))

/-- **Real-valued superharmonic upper bound for `classicHittingTimeFrom`.** -/
theorem classicHittingTimeFrom_le_of_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {Φ : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < classicExpandProb D X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → 0 ≤ Φ X)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      1 + ∑ w : V, classicExpandProb D X w * Φ (insert w X) ≤
        classicGainProb D X * Φ X) :
    classicHittingTimeFrom D B M₀ ≤ Φ M₀ :=
  hitting_le_of_jump_step huniv hstart hM₀I
    (classicExpandProb_nonneg D) (fun hw ↦ classicExpandProb_of_mem hw)
    (fun hX hne ↦ hX.classicGainProb_pos hne)
    (fun hXB ↦ classicHittingTimeFrom_eq_zero_of_mem hXB)
    (fun hX hXB ↦ classicHittingTimeFrom_jump_eq huniv hX hXB)
    hclosed hB hstep

/-- **Real-valued subharmonic lower bound for `classicHittingTimeFrom`.** -/
theorem le_classicHittingTimeFrom_of_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {Ψ : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < classicExpandProb D X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → Ψ X ≤ 0)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      classicGainProb D X * Ψ X ≤
        1 + ∑ w : V, classicExpandProb D X w * Ψ (insert w X)) :
    Ψ M₀ ≤ classicHittingTimeFrom D B M₀ :=
  le_hitting_of_jump_step huniv hstart hM₀I
    (classicExpandProb_nonneg D) (fun hw ↦ classicExpandProb_of_mem hw)
    (fun hX hne ↦ hX.classicGainProb_pos hne)
    (fun hXB ↦ classicHittingTimeFrom_eq_zero_of_mem hXB)
    (fun hX hXB ↦ classicHittingTimeFrom_jump_eq huniv hX hXB)
    hclosed hB hstep

/-- **Exact value characterization for `classicHittingTimeFrom`.** -/
theorem classicHittingTimeFrom_eq_of_step {D : Digraph V} {B I : Set (Set V)} {M₀ : Set V}
    {Φ : Set V → ℝ}
    (huniv : Set.univ ∈ B) (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      ∀ ⦃w : V⦄, w ∉ X → 0 < classicExpandProb D X w → insert w X ∈ I)
    (hB : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∈ B → Φ X = 0)
    (hstep : ∀ ⦃X : Set V⦄, X ∈ I → M₀ ⊆ X → X ∉ B →
      classicGainProb D X * Φ X =
        1 + ∑ w : V, classicExpandProb D X w * Φ (insert w X)) :
    classicHittingTimeFrom D B M₀ = Φ M₀ :=
  le_antisymm
    (classicHittingTimeFrom_le_of_step huniv hstart hM₀I hclosed
      (fun _ hXI hsub hXB ↦ (hB hXI hsub hXB).symm.le)
      (fun _ hXI hsub hXB ↦ (hstep hXI hsub hXB).symm.le))
    (le_classicHittingTimeFrom_of_step huniv hstart hM₀I hclosed
      (fun _ hXI hsub hXB ↦ (hB hXI hsub hXB).le)
      (fun _ hXI hsub hXB ↦ (hstep hXI hsub hXB).le))

private lemma phase_chaining_of_jump {D : Digraph V} {B₁ B₂ : Set (Set V)} {M₀ : Set V} {C : ℝ}
    {H : Set (Set V) → Set V → ℝ} {expP : Set V → V → ℝ} {gainP : Set V → ℝ}
    (huniv₁ : Set.univ ∈ B₁) (huniv₂ : Set.univ ∈ B₂)
    (hup₁ : ∀ ⦃X Y : Set V⦄, X ∈ B₁ → X ⊆ Y → Y ∈ B₁)
    (hstart : IsStartingState D M₀) (hC : 0 ≤ C)
    (hexp_nn : ∀ X w, 0 ≤ expP X w)
    (hexp_mem : ∀ {X w}, w ∈ X → expP X w = 0)
    (hgain_def : ∀ X, gainP X = ∑ w : V, expP X w)
    (hgain_pos : ∀ {X}, IsStartingState D X → X ≠ Set.univ → 0 < gainP X)
    (hH_nn : ∀ B X, 0 ≤ H B X)
    (hH_mem : ∀ {B X}, X ∈ B → H B X = 0)
    (hjump : ∀ {B X}, Set.univ ∈ B → IsStartingState D X → X ∉ B →
      gainP X * H B X = 1 + ∑ w : V, expP X w * H B (insert w X))
    (hrem : ∀ ⦃Z : Set V⦄, Z ∈ B₁ → M₀ ⊆ Z → H B₂ Z ≤ C) :
    H B₂ M₀ ≤ H B₁ M₀ + C := by
  classical
  let Φ : Set V → ℝ := fun X ↦ if X ∈ B₁ then H B₂ X else H B₁ X + C
  have hle := hitting_le_of_jump_step (I := Set.univ) (H := H B₂) (Φ := Φ)
    huniv₂ hstart trivial hexp_nn hexp_mem hgain_pos hH_mem (hjump huniv₂)
    (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun X _ _ hXB₂ ↦ by
      dsimp only [Φ]
      split_ifs with hXB₁
      · simp [hH_mem hXB₂]
      · exact add_nonneg (hH_nn B₁ X) hC)
    (fun X _ hsub hXB₂ ↦ by
      have hX_start : IsStartingState D X := hstart.mono hsub
      dsimp only [Φ]
      split_ifs with hXB₁
      · have hins_eq : ∑ w : V, expP X w *
              (if insert w X ∈ B₁ then H B₂ (insert w X) else H B₁ (insert w X) + C) =
            ∑ w : V, expP X w * H B₂ (insert w X) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hins : insert w X ∈ B₁ := hup₁ hXB₁ (Set.subset_insert w X)
          simp [hins]
        rw [hins_eq, ← hjump huniv₂ hX_start hXB₂]
      · have hterm : ∑ w : V, expP X w *
              (if insert w X ∈ B₁ then H B₂ (insert w X) else H B₁ (insert w X) + C) ≤
            ∑ w : V, expP X w * (H B₁ (insert w X) + C) := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hexp_nn X w)
          split_ifs with hinsB₁
          · rw [hH_mem hinsB₁, zero_add]
            exact hrem hinsB₁ (hsub.trans (Set.subset_insert w X))
          · exact le_rfl
        have hsplit : ∑ w : V, expP X w * (H B₁ (insert w X) + C) =
            (∑ w : V, expP X w * H B₁ (insert w X)) + gainP X * C := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hgain_def X]
        have hjump₁ := hjump huniv₁ hX_start hXB₁
        linarith)
  dsimp only [Φ] at hle
  split_ifs at hle with hM₀B₁
  · rw [hH_mem hM₀B₁, zero_add]
    exact hrem hM₀B₁ Set.Subset.rfl
  · exact hle

/-- **Upward-closed phase decomposition for `hittingTimeFrom`.** If `B₁` is upward-closed under
`⊆` and every state `Z ∈ B₁` containing `M₀` hits `B₂` in expected time at most `C ≥ 0`, then
`hittingTimeFrom D B₂ M₀ ≤ hittingTimeFrom D B₁ M₀ + C`. -/
theorem hittingTimeFrom_le_hittingTimeFrom_add {D : Digraph V} {B₁ B₂ : Set (Set V)} {M₀ : Set V}
    {C : ℝ} (huniv₁ : Set.univ ∈ B₁) (huniv₂ : Set.univ ∈ B₂)
    (hup₁ : ∀ ⦃X Y : Set V⦄, X ∈ B₁ → X ⊆ Y → Y ∈ B₁)
    (hstart : IsStartingState D M₀) (hC : 0 ≤ C)
    (hrem : ∀ ⦃Z : Set V⦄, Z ∈ B₁ → M₀ ⊆ Z → hittingTimeFrom D B₂ Z ≤ C) :
    hittingTimeFrom D B₂ M₀ ≤ hittingTimeFrom D B₁ M₀ + C :=
  phase_chaining_of_jump huniv₁ huniv₂ hup₁ hstart hC
    (continuousExpandProb_nonneg D) (fun hw ↦ continuousExpandProb_of_mem hw)
    (continuousGainProb_def D) (fun hX hne ↦ hX.continuousGainProb_pos hne)
    (hittingTimeFrom_nonneg D) (fun hXB ↦ hittingTimeFrom_eq_zero_of_mem hXB)
    (fun huniv hX hXB ↦ hittingTimeFrom_jump_eq huniv hX hXB) hrem

/-- **Upward-closed phase decomposition for `classicHittingTimeFrom`.** -/
theorem classicHittingTimeFrom_le_classicHittingTimeFrom_add {D : Digraph V}
    {B₁ B₂ : Set (Set V)} {M₀ : Set V} {C : ℝ}
    (huniv₁ : Set.univ ∈ B₁) (huniv₂ : Set.univ ∈ B₂)
    (hup₁ : ∀ ⦃X Y : Set V⦄, X ∈ B₁ → X ⊆ Y → Y ∈ B₁)
    (hstart : IsStartingState D M₀) (hC : 0 ≤ C)
    (hrem : ∀ ⦃Z : Set V⦄, Z ∈ B₁ → M₀ ⊆ Z → classicHittingTimeFrom D B₂ Z ≤ C) :
    classicHittingTimeFrom D B₂ M₀ ≤ classicHittingTimeFrom D B₁ M₀ + C :=
  phase_chaining_of_jump huniv₁ huniv₂ hup₁ hstart hC
    (classicExpandProb_nonneg D) (fun hw ↦ classicExpandProb_of_mem hw)
    (classicGainProb_def D) (fun hX hne ↦ hX.classicGainProb_pos hne)
    (classicHittingTimeFrom_nonneg D) (fun hXB ↦ classicHittingTimeFrom_eq_zero_of_mem hXB)
    (fun huniv hX hXB ↦ classicHittingTimeFrom_jump_eq huniv hX hXB) hrem

/-- Monotonicity of continuous hitting time under enlargement of the target set. -/
theorem hittingTimeFrom_mono_target {D : Digraph V} {B₁ B₂ : Set (Set V)} {M : Set V}
    (hsub : B₁ ⊆ B₂) (hM : IsStartingState D M) (huniv₁ : Set.univ ∈ B₁) :
    hittingTimeFrom D B₂ M ≤ hittingTimeFrom D B₁ M := by
  have hanti : hittingTimeENNReal D B₂ M ≤ hittingTimeENNReal D B₁ M := by
    rw [hittingTimeENNReal_def, hittingTimeENNReal_def]
    exact (continuousKernel D).meanSetHittingTime_anti M hsub
  rw [hittingTimeFrom_def, hittingTimeFrom_def]
  exact ENNReal.toReal_mono (hM.hittingTimeENNReal_lt_top huniv₁).ne hanti

/-- Monotonicity of classic Moran hitting time under enlargement of the target set. -/
theorem classicHittingTimeFrom_mono_target {D : Digraph V} {B₁ B₂ : Set (Set V)} {M : Set V}
    (hsub : B₁ ⊆ B₂) (hM : IsStartingState D M) (huniv₁ : Set.univ ∈ B₁) :
    classicHittingTimeFrom D B₂ M ≤ classicHittingTimeFrom D B₁ M := by
  have hanti : classicHittingTimeENNReal D B₂ M ≤ classicHittingTimeENNReal D B₁ M := by
    rw [classicHittingTimeENNReal_def, classicHittingTimeENNReal_def]
    exact (classicMoranKernel D).meanSetHittingTime_anti M hsub
  rw [classicHittingTimeFrom_def, classicHittingTimeFrom_def]
  exact ENNReal.toReal_mono (hM.classicHittingTimeENNReal_lt_top huniv₁).ne hanti

/-- Counterexample on the two-vertex bidirected graph `D` (`Fin 2`) to the reversed intermediate
stage-time inequality `E[t_k^L] ≥ E[t_k]` in the proof of `\label{thm:normal is slower than limit}`
(`arxiv.tex:L617`): at stage `k = 1` (`M = {0}`), `P_1 = 1 / 2 < 1 = P_1^L` gives Markov stage
hitting times `E[t_1^L] = 1 < 2 = E[t_1]` (so `¬ (E[t_1] ≤ E[t_1^L])`) and colonization times
`T_L(D, 0) = 1 < 2 = T(D, 0)`. -/
theorem errata_completeTwo_stageTime_reversed :
    let D : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
    let M : Set (Fin 2) := {(0 : Fin 2)}
    let B : Set (Set (Fin 2)) := {Y | M.ncard < Y.ncard}
    continuousGainProb D M = 1 / 2 ∧ classicGainProb D M = 1 ∧
      classicHittingTimeFrom D B M = 1 ∧ hittingTimeFrom D B M = 2 ∧
      classicColonizationTime D (0 : Fin 2) = 1 ∧
      colonizationTime D (0 : Fin 2) = 2 ∧
      ¬ (hittingTimeFrom D B M ≤ classicHittingTimeFrom D B M) := by
  classical
  intro D M B
  have hstart : IsStartingState D M := by
    rw [isStartingState_singleton_iff]
    intro u
    fin_cases u
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [D])
  have hne : M ≠ Set.univ := fun h ↦ by
    have h1 : (1 : Fin 2) ∈ M := h ▸ Set.mem_univ _
    simp [M] at h1
  have hact : activeOutDegree D M (0 : Fin 2) = 1 := by
    rw [activeOutDegree_def]
    have hset : activeOutNeighborSet D M (0 : Fin 2) = {(1 : Fin 2)} := by
      ext w
      fin_cases w <;> simp [D, M]
    rw [hset, Set.ncard_singleton]
  have hdeg : D.outDegree (0 : Fin 2) = 1 := by
    rw [Digraph.outDegree_eq_ncard]
    have hset : D.outNeighborSet (0 : Fin 2) = {(1 : Fin 2)} := by
      ext w
      fin_cases w <;> simp [D]
    rw [hset, Set.ncard_singleton]
  have hcont : continuousGainProb D M = 1 / 2 := by
    rw [continuousGainProb_eq_sum_activeOutDegree, Fintype.card_fin]
    have hsum : ∑ u : Fin 2, M.indicator
        (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u = 1 := by
      rw [Fin.sum_univ_two]
      simp [M, hact, hdeg]
    rw [hsum]
    norm_num
  have hclas : classicGainProb D M = 1 := by
    have hratio := continuousGainProb_eq_ratio_mul_classic D M ⟨0, rfl⟩
    rw [hcont, show M.ncard = 1 by simp [M], Fintype.card_fin] at hratio
    linarith
  have huniv : (Set.univ : Set (Fin 2)).ncard = 2 := by simp
  have hstage_eq : B = {Set.univ} := by
    ext Y
    simp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff, show M.ncard = 1 by simp [M]]
    constructor
    · intro hlt
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ Y)
        (by rw [huniv]; omega) (Set.toFinite _)
    · rintro rfl
      rw [huniv]
      omega
  have hstage_clas : classicHittingTimeFrom D B M = 1 := by
    rw [classicHittingTimeFrom_stage_eq_inv_classicGainProb hstart hne, hclas, inv_one]
  have hstage_cont : hittingTimeFrom D B M = 2 := by
    rw [hittingTimeFrom_stage_eq_inv_continuousGainProb hstart hne, hcont]
    norm_num
  have hclas_col : classicColonizationTime D (0 : Fin 2) = 1 := by
    rw [classicColonizationTime_def, classicColonizationTimeFrom_eq_classicHittingTimeFrom,
      ← hstage_eq]
    exact hstage_clas
  have hcont_col : colonizationTime D (0 : Fin 2) = 2 := by
    rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom, ← hstage_eq]
    exact hstage_cont
  refine ⟨hcont, hclas, hstage_clas, hstage_cont, hclas_col, hcont_col, ?_⟩
  rw [hstage_clas, hstage_cont]
  norm_num

end DriftComparisonAndChaining

section FiniteStepCost

variable {V : Type*} [Finite V]

private lemma realStepCost_le_one_of_nonempty {M : Set V} (hM : M.Nonempty) :
    realStepCost M ≤ 1 := by
  by_cases huniv : M = Set.univ
  · simp [huniv]
  · rw [realStepCost_of_ne_univ huniv]
    have h1 : (1 : ℝ≥0∞) ≤ (M.ncard : ℝ≥0∞) := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite M)).mpr hM
    exact ENNReal.inv_le_one.mpr h1

end FiniteStepCost

section SectionOneTheorems

variable {V : Type*} [Fintype V]

/-- **Classic vs. continuous colonization time on general mutant sets**: `T_L(G, M) ≤ T(G, M)`. -/
theorem classicColonizationTimeFrom_le_colonizationTimeFrom (D : Digraph V) (M : Set V) :
    classicColonizationTimeFrom D M ≤ colonizationTimeFrom D M := by
  by_cases hM : IsStartingState D M
  · rw [classicColonizationTimeFrom_eq_classicHittingTimeFrom,
      colonizationTimeFrom_eq_hittingTimeFrom]
    refine classicHittingTimeFrom_le_of_step (I := Set.univ)
      (Φ := hittingTimeFrom D {Set.univ}) rfl hM trivial
      (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun X _ _ _ ↦ hittingTimeFrom_nonneg D {Set.univ} X)
      (fun X _ hsub hX ↦ ?_)
    have hX_ne : X ≠ Set.univ := Set.mem_singleton_iff.not.mp hX
    have hX_start : IsStartingState D X := hM.mono hsub
    obtain ⟨u₀, _, he₀⟩ := hX_start.exists_isActiveEdge hX_ne
    have hX_nonempty : X.Nonempty := ⟨u₀, (isActiveEdge_iff.mp he₀).1⟩
    have : Nonempty V := ⟨u₀⟩
    have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hcardX : (0 : ℝ) < X.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite X)).mpr hX_nonempty
    have hle_nat : X.ncard ≤ Fintype.card V :=
      (Set.ncard_le_ncard (Set.subset_univ X) (Set.toFinite _)).trans_eq
        ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)
    have hratio_le : (X.ncard : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
      (div_le_one hV).mpr (by exact_mod_cast hle_nat)
    have hratio_pos : 0 < (X.ncard : ℝ) / (Fintype.card V : ℝ) := by positivity
    have hjump := hittingTimeFrom_jump_eq (B := {Set.univ}) rfl hX_start hX
    have hgain := continuousGainProb_eq_ratio_mul_classic D X hX_nonempty
    have hsum : ∑ w : V, continuousExpandProb D X w * hittingTimeFrom D {Set.univ} (insert w X) =
        ((X.ncard : ℝ) / (Fintype.card V : ℝ)) *
          ∑ w : V, classicExpandProb D X w * hittingTimeFrom D {Set.univ} (insert w X) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [continuousExpandProb_eq_ratio_mul_classic D X hX_nonempty w, mul_assoc]
    rw [hgain, hsum] at hjump
    have hmul_le : ((X.ncard : ℝ) / (Fintype.card V : ℝ)) *
          (1 + ∑ w : V, classicExpandProb D X w * hittingTimeFrom D {Set.univ} (insert w X)) ≤
        ((X.ncard : ℝ) / (Fintype.card V : ℝ)) *
          (classicGainProb D X * hittingTimeFrom D {Set.univ} X) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul_le hratio_pos
  · have htop₁ : colonizationTimeENNReal D M = ⊤ := by
      by_contra hlt
      exact hM (colonizationTimeENNReal_lt_top_iff.mp (lt_top_iff_ne_top.mpr hlt))
    have htop₂ : classicColonizationTimeENNReal D M = ⊤ := by
      by_contra hlt
      exact hM (classicColonizationTimeENNReal_lt_top_iff.mp (lt_top_iff_ne_top.mpr hlt))
    simp [colonizationTimeFrom_def, classicColonizationTimeFrom_def, htop₁, htop₂]

/-- **Classic vs. continuous colonization time** (`\label{thm:normal is slower than limit}`,
`arxiv.tex:L608-610`): for any graph `D` and vertex `v`, `T_L(D, v) ≤ T(D, v)`. -/
theorem classicColonizationTime_le_colonizationTime (D : Digraph V) (v : V) :
    classicColonizationTime D v ≤ colonizationTime D v := by
  rw [classicColonizationTime_def, colonizationTime_def]
  exact classicColonizationTimeFrom_le_colonizationTimeFrom D {v}

/-- **Extended-real comparison `T_L(D, M) ≤ T(D, M)` in `ℝ≥0∞`**
(`\label{thm:normal is slower than limit}`, `arxiv.tex:L608-610`) without finiteness
assumptions. -/
theorem classicColonizationTimeENNReal_le_colonizationTimeENNReal (D : Digraph V) (M : Set V) :
    classicColonizationTimeENNReal D M ≤ colonizationTimeENNReal D M := by
  by_cases hM : IsStartingState D M
  · have hfin₁ := (colonizationTimeENNReal_lt_top_iff.mpr hM).ne
    have hfin₂ := (classicColonizationTimeENNReal_lt_top_iff.mpr hM).ne
    have hle := classicColonizationTimeFrom_le_colonizationTimeFrom D M
    rw [classicColonizationTimeFrom_def, colonizationTimeFrom_def] at hle
    rw [← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₂]
    exact ENNReal.ofReal_le_ofReal hle
  · have htop : colonizationTimeENNReal D M = ⊤ := by
      by_contra hlt
      exact hM (colonizationTimeENNReal_lt_top_iff.mp (lt_top_iff_ne_top.mpr hlt))
    rw [htop]; exact le_top

/-- Worst-case classic colonization time never exceeds worst-case continuous colonization time
(`\label{thm:normal is slower than limit}`, `arxiv.tex:L608-618`): `T_L(D) ≤ T(D)`. -/
theorem maxClassicColonizationTime_le_maxColonizationTime (D : Digraph V)
    (hstart : ∃ v : V, IsStartingState D {v}) :
    maxClassicColonizationTime D ≤ maxColonizationTime D := by
  rw [maxClassicColonizationTime_def, maxColonizationTime_def]
  obtain ⟨v₀, hv₀⟩ := hstart
  have hbdd : BddAbove (colonizationTime D '' {v : V | IsStartingState D {v}}) :=
    (Set.toFinite _).bddAbove
  refine csSup_le ⟨classicColonizationTime D v₀, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (classicColonizationTime_le_colonizationTime D v).trans
    (le_csSup hbdd ⟨v, hv, rfl⟩)

end SectionOneTheorems

section RealTimeIdentities

private noncomputable def realPartSum {V : Type*} (N : ℕ) (ω : ℕ → Set V) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range N, realStepCost (ω t)

private lemma realPartSum_mono {V : Type*} : Monotone (realPartSum (V := V)) :=
  fun _ _ hij _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private lemma realPartSum_measurable {V : Type*} [Finite V] (N : ℕ) :
    Measurable (realPartSum (V := V) N) :=
  Finset.measurable_sum _ fun t _ ↦ (measurable_of_countable _).comp (measurable_pi_apply t)

variable {V : Type*} [Fintype V]

private lemma classicMoranKernel_univ_eq_dirac (D : Digraph V) :
    classicMoranKernel D Set.univ = Measure.dirac Set.univ := by
  ext S hS
  rw [← lintegral_indicator_one hS, lintegral_classicMoranKernel, Measure.dirac_apply' _ hS]
  simp [classicExpandProb_of_mem]

private lemma realTimeENNReal_eq_iSup_realPartSum (D : Digraph V) (M : Set V) :
    realTimeENNReal D M =
      ⨆ N : ℕ, ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac M) (classicMoranKernel D) := by
  have hsup : (fun ω : ℕ → Set V ↦ ∑' t : ℕ, realStepCost (ω t)) =
      fun ω ↦ ⨆ N : ℕ, realPartSum N ω :=
    funext fun _ ↦ ENNReal.tsum_eq_iSup_nat
  rw [realTimeENNReal_def, lintegral_congr (congrFun hsup),
    lintegral_iSup realPartSum_measurable realPartSum_mono]

private lemma lintegral_realPartSum_succ (D : Digraph V) (M : Set V) (N : ℕ) :
    (∫⁻ ω, realPartSum (N + 1) ω ∂markovChainLaw (Measure.dirac M) (classicMoranKernel D)) =
      realStepCost M +
        ∫⁻ Y, (∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac Y) (classicMoranKernel D))
          ∂(classicMoranKernel D M) := by
  have hmeas_cost : Measurable (realStepCost (V := V)) := measurable_of_countable _
  have hmeas0 : Measurable (fun ω : ℕ → Set V ↦ realStepCost (ω 0)) :=
    hmeas_cost.comp (measurable_pi_apply 0)
  have hsplit : ∀ ω : ℕ → Set V,
      realPartSum (N + 1) ω = realStepCost (ω 0) + realPartSum N ((shift (Set V))^[1] ω) := by
    intro ω
    simp only [realPartSum, Finset.sum_range_succ', add_comm, Function.iterate_one, shift_apply]
  simp_rw [hsplit]
  rw [lintegral_add_left hmeas0,
    ← MeasureTheory.lintegral_map hmeas_cost (measurable_pi_apply 0),
    markovChainLaw_map_eval_zero, lintegral_dirac' M hmeas_cost,
    ← MeasureTheory.lintegral_map (realPartSum_measurable N) (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one,
    Measure.dirac_bind (classicMoranKernel D).measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (classicMoranKernel D).markovChainKernel.measurable.aemeasurable
      (realPartSum_measurable N).aemeasurable]
  refine congrArg (realStepCost M + ·) (lintegral_congr fun Y ↦ ?_)
  rw [Kernel.markovChainKernel_apply]

/-- Extended-real expected real time vanishes once fixation `Set.univ` is reached. -/
@[simp]
theorem realTimeENNReal_univ (D : Digraph V) :
    realTimeENNReal D Set.univ = 0 := by
  rw [realTimeENNReal_eq_iSup_realPartSum]
  suffices h0 : ∀ N : ℕ,
      ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac Set.univ) (classicMoranKernel D) = 0 by
    simp [h0]
  intro N
  induction N with
  | zero => simp [realPartSum]
  | succ N ih =>
    rw [lintegral_realPartSum_succ, realStepCost_univ, zero_add,
      classicMoranKernel_univ_eq_dirac,
      lintegral_dirac' _ (measurable_of_countable _), ih]

/-- Real-valued expected real time vanishes at `Set.univ`. -/
@[simp]
theorem realTimeFrom_univ (D : Digraph V) : realTimeFrom D Set.univ = 0 := by
  simp [realTimeFrom_def]

/-- One-step Poisson equation for the extended-real expected real time `realTimeENNReal`. -/
theorem realTimeENNReal_poisson_eq (D : Digraph V) (M : Set V) :
    realTimeENNReal D M =
      realStepCost M + ∫⁻ Y, realTimeENNReal D Y ∂(classicMoranKernel D M) := by
  let f : ℕ → Set V → ℝ≥0∞ := fun N Y ↦
    ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac Y) (classicMoranKernel D)
  have hf_meas : ∀ N, Measurable (f N) := fun N ↦ measurable_of_countable _
  have hf_mono : Monotone f := fun i j hij Y ↦ lintegral_mono fun ω ↦ realPartSum_mono hij ω
  have hshift_sup : realTimeENNReal D M = ⨆ N : ℕ, f (N + 1) M := by
    rw [realTimeENNReal_eq_iSup_realPartSum]
    refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ le_iSup (fun K ↦ f K M) (N + 1))
    cases N with
    | zero => simp [f, realPartSum]
    | succ K => exact le_iSup (fun K ↦ f (K + 1) M) K
  rw [hshift_sup]
  have hstep : (fun N : ℕ ↦ f (N + 1) M) =
      fun N : ℕ ↦ realStepCost M + ∫⁻ Y, f N Y ∂(classicMoranKernel D M) :=
    funext fun N ↦ lintegral_realPartSum_succ D M N
  rw [hstep, ← ENNReal.add_iSup, ← lintegral_iSup hf_meas hf_mono]
  refine congrArg (realStepCost M + ·) (lintegral_congr fun Y ↦ ?_)
  exact (realTimeENNReal_eq_iSup_realPartSum D Y).symm

/-- Extended-real expected real time until fixation is finite from any starting state. -/
theorem IsStartingState.realTimeENNReal_lt_top [Nonempty V] {D : Digraph V} {M : Set V}
    (hM : IsStartingState D M) :
    realTimeENNReal D M < ⊤ := by
  have hpart_le : ∀ (N : ℕ) {X : Set V}, IsStartingState D X →
      ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac X) (classicMoranKernel D) ≤
        classicColonizationTimeENNReal D X := by
    intro N
    induction N with
    | zero => intros; simp [realPartSum]
    | succ N ih =>
      intro X hX
      by_cases hX_univ : X = Set.univ
      · subst hX_univ
        have hle_full : ∫⁻ ω, realPartSum (N + 1) ω
              ∂markovChainLaw (Measure.dirac Set.univ) (classicMoranKernel D) ≤
            realTimeENNReal D Set.univ := by
          rw [realTimeENNReal_eq_iSup_realPartSum]
          exact le_iSup
            (fun K ↦ ∫⁻ ω, realPartSum K ω
              ∂markovChainLaw (Measure.dirac Set.univ) (classicMoranKernel D)) (N + 1)
        simpa [realTimeENNReal_univ] using hle_full
      · rw [lintegral_realPartSum_succ]
        have hcost : realStepCost X ≤ 1 := realStepCost_le_one_of_nonempty hX.nonempty
        have hint : ∫⁻ Y, (∫⁻ ω, realPartSum N ω
              ∂markovChainLaw (Measure.dirac Y) (classicMoranKernel D))
                ∂(classicMoranKernel D X) ≤
            ∫⁻ Y, classicColonizationTimeENNReal D Y ∂(classicMoranKernel D X) := by
          rw [lintegral_classicMoranKernel, lintegral_classicMoranKernel]
          refine add_le_add (mul_le_mul_of_nonneg_left (ih hX) zero_le)
            (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ih (hX.insert w)) zero_le)
        have hpois := (classicMoranKernel D).meanSetHittingTime_eq_one_add_lintegral
          (measurableSet_singleton Set.univ) (Set.mem_singleton_iff.not.mpr hX_univ)
        simp_rw [← classicColonizationTimeENNReal_def] at hpois
        rw [hpois]
        exact add_le_add hcost hint
  rw [realTimeENNReal_eq_iSup_realPartSum]
  exact lt_of_le_of_lt (iSup_le fun N ↦ hpart_le N hM)
    (classicColonizationTimeENNReal_lt_top_iff.mpr hM)

/-- **Colonization time vs. real time on starting sets** (`arxiv.tex:L630-632`):
`T(G, M) = n · R(G, M)`. -/
theorem colonizationTimeFrom_eq_card_mul_realTimeFrom {D : Digraph V} {M : Set V}
    (hM : IsStartingState D M) :
    colonizationTimeFrom D M = (Fintype.card V : ℝ) * realTimeFrom D M := by
  by_cases hV_empty : IsEmpty V
  · have hM_univ : M = Set.univ := Set.eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim
    subst hM_univ
    simp [Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hV_empty
    rw [colonizationTimeFrom_eq_hittingTimeFrom]
    refine hittingTimeFrom_eq_of_step (I := Set.univ)
      (Φ := fun X ↦ (Fintype.card V : ℝ) * realTimeFrom D X) rfl hM trivial
      (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun X _ _ hX ↦ by
        rw [Set.mem_singleton_iff] at hX
        subst hX
        simp)
      (fun X _ hsub hX ↦ ?_)
    have hX_ne : X ≠ Set.univ := Set.mem_singleton_iff.not.mp hX
    have hX_start : IsStartingState D X := hM.mono hsub
    have hX_nonempty : X.Nonempty := hX_start.nonempty
    have hcardX_pos : (0 : ℝ) < X.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite X)).mpr hX_nonempty
    have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hfin : realTimeENNReal D X ≠ ⊤ := hX_start.realTimeENNReal_lt_top.ne
    have hfin_ins : ∀ w : V, realTimeENNReal D (insert w X) ≠ ⊤ :=
      fun w ↦ (hX_start.insert w).realTimeENNReal_lt_top.ne
    have hpois := realTimeENNReal_poisson_eq D X
    rw [realStepCost_of_ne_univ hX_ne, lintegral_classicMoranKernel] at hpois
    have hcost_ne_top : (X.ncard : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr
        ((Set.ncard_pos (Set.toFinite X)).mpr hX_nonempty).ne')
    have hself_ne_top : ENNReal.ofReal (1 - classicGainProb D X) * realTimeENNReal D X ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have hsum_ne_top : ∑ w : V, ENNReal.ofReal (classicExpandProb D X w) *
        realTimeENNReal D (insert w X) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_ins w)
    have hreal := congrArg ENNReal.toReal hpois
    rw [ENNReal.toReal_add hcost_ne_top (ENNReal.add_ne_top.mpr ⟨hself_ne_top, hsum_ne_top⟩),
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_add hself_ne_top hsum_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (classicGainProb_le_one D X)),
      ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_ins w))]
      at hreal
    have hsum_eq : ∑ w : V, (ENNReal.ofReal (classicExpandProb D X w) *
          realTimeENNReal D (insert w X)).toReal =
        ∑ w : V, classicExpandProb D X w * realTimeFrom D (insert w X) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (classicExpandProb_nonneg D X w),
        ← realTimeFrom_def]
    rw [hsum_eq, ← realTimeFrom_def] at hreal
    have hclassic_eq : classicGainProb D X * realTimeFrom D X =
        (X.ncard : ℝ)⁻¹ + ∑ w : V, classicExpandProb D X w * realTimeFrom D (insert w X) := by
      linarith
    rw [continuousGainProb_eq_ratio_mul_classic D X hX_nonempty]
    have hlhs : (X.ncard : ℝ) / (Fintype.card V : ℝ) * classicGainProb D X *
          ((Fintype.card V : ℝ) * realTimeFrom D X) =
        (X.ncard : ℝ) * (classicGainProb D X * realTimeFrom D X) := by
      field_simp [hV_pos.ne']
    have hrhs : ∑ w : V, continuousExpandProb D X w *
          ((Fintype.card V : ℝ) * realTimeFrom D (insert w X)) =
        (X.ncard : ℝ) * ∑ w : V, classicExpandProb D X w * realTimeFrom D (insert w X) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [continuousExpandProb_eq_ratio_mul_classic D X hX_nonempty w]
      field_simp [hV_pos.ne']
    rw [hlhs, hclassic_eq, hrhs, mul_add, mul_inv_cancel₀ hcardX_pos.ne']

/-- **Colonization time equals `n` times real time** (`arxiv.tex:L630-632`): for any starting
vertex `v` of `D`, `T(D, v) = n · R(D, v)`. -/
theorem colonizationTime_eq_card_mul_realTime {D : Digraph V} {v : V}
    (hv : IsStartingState D {v}) :
    colonizationTime D v = (Fintype.card V : ℝ) * realTime D v := by
  rw [colonizationTime_def, realTime_def]
  exact colonizationTimeFrom_eq_card_mul_realTimeFrom hv

private lemma realTimeENNReal_eq_top_of_not_isStartingState [Nonempty V] {D : Digraph V}
    {M : Set V} (hnot : ¬ IsStartingState D M) :
    realTimeENNReal D M = ⊤ := by
  let R : Set V := {z : V | z ∈ M ∨ ∃ v ∈ M, Relation.ReflTransGen D.Adj v z}
  have hMR : M ⊆ R := fun z hz ↦ Or.inl hz
  have hR_ne : R ≠ Set.univ := by
    intro hR
    apply hnot
    rw [isStartingState_iff]
    intro u hu
    rcases (hR ▸ Set.mem_univ u : u ∈ R) with huM | ⟨v, hv, hvu⟩
    · exact False.elim (hu huM)
    · exact ⟨v, hv, hvu⟩
  have hclosed : ∀ {X : Set V}, X ⊆ R → ∀ {w : V}, w ∉ X →
      0 < classicExpandProb D X w → insert w X ⊆ R := by
    intro X hXR w hw hpos
    rw [classicExpandProb_of_notMem hw, inMutantWeight_def] at hpos
    have hsum_pos := pos_of_mul_pos_right hpos (inv_nonneg.mpr (Nat.cast_nonneg _))
    obtain ⟨u, _, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hu_adj : u ∈ X ∧ D.Adj u w := by
      by_contra hnad
      exact hu_pos (Set.indicator_of_notMem hnad _)
    have hwR : w ∈ R := by
      rcases hXR hu_adj.1 with huM | ⟨v, hv, hvu⟩
      · exact Or.inr ⟨u, huM, Relation.ReflTransGen.single hu_adj.2⟩
      · exact Or.inr ⟨v, hv, hvu.tail hu_adj.2⟩
    exact Set.insert_subset hwR hXR
  have hall : ∀ (N : ℕ) {X : Set V}, X ⊆ R →
      (N : ℝ≥0∞) ≤ (Fintype.card V : ℝ≥0∞) *
        ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac X) (classicMoranKernel D) := by
    intro N
    induction N with
    | zero => intros; simp [realPartSum]
    | succ N ih =>
      intro X hXR
      have hX_ne : X ≠ Set.univ := fun heq ↦ hR_ne (Set.eq_univ_of_subset hXR heq)
      rw [lintegral_realPartSum_succ, mul_add, realStepCost_of_ne_univ hX_ne,
        lintegral_classicMoranKernel, mul_add, Finset.mul_sum]
      have hcost : 1 ≤ (Fintype.card V : ℝ≥0∞) * (X.ncard : ℝ≥0∞)⁻¹ := by
        have hle_nat : X.ncard ≤ Fintype.card V :=
          (Set.ncard_le_ncard (Set.subset_univ X) (Set.toFinite _)).trans_eq
            ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)
        have hV_ne : (Fintype.card V : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc (1 : ℝ≥0∞)
            = (Fintype.card V : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
              (ENNReal.mul_inv_cancel hV_ne (ENNReal.natCast_ne_top _)).symm
          _ ≤ (Fintype.card V : ℝ≥0∞) * (X.ncard : ℝ≥0∞)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (ENNReal.inv_le_inv.mpr (by exact_mod_cast hle_nat)) zero_le
      have hself : ENNReal.ofReal (1 - classicGainProb D X) * (N : ℝ≥0∞) ≤
          (Fintype.card V : ℝ≥0∞) * (ENNReal.ofReal (1 - classicGainProb D X) *
            ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac X) (classicMoranKernel D)) := by
        rw [← mul_assoc, mul_comm (Fintype.card V : ℝ≥0∞), mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih hXR) zero_le
      have hsum_ge : ∑ w : V, ENNReal.ofReal (classicExpandProb D X w) * (N : ℝ≥0∞) ≤
          ∑ w : V, (Fintype.card V : ℝ≥0∞) * (ENNReal.ofReal (classicExpandProb D X w) *
            ∫⁻ ω, realPartSum N ω
              ∂markovChainLaw (Measure.dirac (insert w X)) (classicMoranKernel D)) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [← mul_assoc, mul_comm (Fintype.card V : ℝ≥0∞), mul_assoc]
        by_cases hpos : 0 < classicExpandProb D X w
        · by_cases hw : w ∈ X
          · rw [Set.insert_eq_of_mem hw]
            exact mul_le_mul_of_nonneg_left (ih hXR) zero_le
          · exact mul_le_mul_of_nonneg_left (ih (hclosed hXR hw hpos)) zero_le
        · have h0 : classicExpandProb D X w = 0 :=
            le_antisymm (not_lt.mp hpos) (classicExpandProb_nonneg D X w)
          simp [h0]
      have h1 : ENNReal.ofReal (1 - classicGainProb D X) +
          ∑ w : V, ENNReal.ofReal (classicExpandProb D X w) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ classicExpandProb_nonneg D X w),
          ← classicGainProb_def D X,
          ← ENNReal.ofReal_add (sub_nonneg.mpr (classicGainProb_le_one D X))
            (by rw [classicGainProb_def]; exact Finset.sum_nonneg fun w _ ↦
              classicExpandProb_nonneg D X w),
          sub_add_cancel, ENNReal.ofReal_one]
      calc ((N + 1 : ℕ) : ℝ≥0∞)
          = 1 + (ENNReal.ofReal (1 - classicGainProb D X) +
              ∑ w : V, ENNReal.ofReal (classicExpandProb D X w)) * (N : ℝ≥0∞) := by
            rw [h1, one_mul, Nat.cast_add, Nat.cast_one, add_comm]
        _ = 1 + (ENNReal.ofReal (1 - classicGainProb D X) * (N : ℝ≥0∞) +
              ∑ w : V, ENNReal.ofReal (classicExpandProb D X w) * (N : ℝ≥0∞)) := by
            rw [add_mul, Finset.sum_mul]
        _ ≤ _ := add_le_add hcost (add_le_add hself hsum_ge)
  by_contra hlt_top
  have hprod_ne : (Fintype.card V : ℝ≥0∞) * realTimeENNReal D M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hlt_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hprod_ne
  have hle_sup : ∫⁻ ω, realPartSum N ω ∂markovChainLaw (Measure.dirac M) (classicMoranKernel D) ≤
      realTimeENNReal D M := by
    rw [realTimeENNReal_eq_iSup_realPartSum]
    exact le_iSup
      (fun K ↦ ∫⁻ ω, realPartSum K ω ∂markovChainLaw (Measure.dirac M) (classicMoranKernel D)) N
  exact (not_le_of_gt hN)
    ((hall N hMR).trans (mul_le_mul_of_nonneg_left hle_sup zero_le))

/-- Extended-real expected real time is finite if and only if `(D, M)` is a starting state
(Definition 7, `arxiv.tex:L623-626`). -/
theorem realTimeENNReal_lt_top_iff [Nonempty V] {D : Digraph V} {M : Set V} :
    realTimeENNReal D M < ⊤ ↔ IsStartingState D M :=
  ⟨fun hlt ↦ by_contra fun hnot ↦ hlt.ne (realTimeENNReal_eq_top_of_not_isStartingState hnot),
    fun hM ↦ hM.realTimeENNReal_lt_top⟩

/-- **Unconditional extended-real identity `T(D, v) = n · R(D, v)` in `ℝ≥0∞`**
(`arxiv.tex:L630-632`), holding for every finite digraph `D` and vertex `v`. -/
theorem colonizationTimeENNReal_eq_card_mul_realTimeENNReal (D : Digraph V) (v : V) :
    colonizationTimeENNReal D {v} = (Fintype.card V : ℝ≥0∞) * realTimeENNReal D {v} := by
  have : Nonempty V := ⟨v⟩
  by_cases hv : IsStartingState D {v}
  · have hfin₁ : colonizationTimeENNReal D {v} ≠ ⊤ :=
      (colonizationTimeENNReal_lt_top_iff.mpr hv).ne
    have hfin₂ : realTimeENNReal D {v} ≠ ⊤ := hv.realTimeENNReal_lt_top.ne
    have hreal := colonizationTime_eq_card_mul_realTime hv
    rw [colonizationTime_def, colonizationTimeFrom_def, realTime_def, realTimeFrom_def] at hreal
    rw [← ENNReal.ofReal_toReal hfin₁, hreal, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hfin₂]
  · have htop₁ : colonizationTimeENNReal D {v} = ⊤ := by
      by_contra hlt
      exact hv (colonizationTimeENNReal_lt_top_iff.mp (lt_top_iff_ne_top.mpr hlt))
    have htop₂ : realTimeENNReal D {v} = ⊤ := realTimeENNReal_eq_top_of_not_isStartingState hv
    have hV_ne : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [htop₁, htop₂, ENNReal.mul_top hV_ne]

end RealTimeIdentities

end Papers.arxiv_2410_09476

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Option
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stratified Permutations and Bolthausen–Schneller Quadruple Perturbation

Formalizes Section 2, Remark 2.2(3), and Appendix A (Step 1) of Purevdorj Tuvaandorj's paper
on the combinatorial central limit theorem for stratified randomization:
* `StratifiedPerm`, `uniformStratifiedPermMeasure`, `card_stratifiedPerm`, and Remark 2.2(3) bounds;
* `IsCenteredStratifiedArray`, `stratifiedArrayVar`, `stratifiedPermStat`, `stratifiedLindebergSum`;
* `bolthausenTau`, `bolthausenDagger`, `bolthausenStar`, `couplingWeight`,
  `sum_couplingWeight_bolthausenDagger`, and
  `sum_couplingWeight_bolthausenStar` (Appendix A Step 1).
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Nat

/-! ### Section 1: Stratified Permutations and Size Bounds -/

/-- A stratified permutation consists of an independent permutation within each stratum `s`. -/
abbrev StratifiedPerm {S : ℕ} (n : Fin S → ℕ) := (s : Fin S) → Equiv.Perm (Fin (n s))

/-- Discrete measurable space structure on `StratifiedPerm n`. -/
scoped instance instMeasurableSpaceStratifiedPerm {S : ℕ} (n : Fin S → ℕ) :
    MeasurableSpace (StratifiedPerm n) := ⊤

/-- Singleton measurability on `StratifiedPerm n`. -/
scoped instance instMeasurableSingletonClassStratifiedPerm {S : ℕ} (n : Fin S → ℕ) :
    MeasurableSingletonClass (StratifiedPerm n) := ⟨fun _ ↦ trivial⟩

/-- The uniform probability measure on the finite group `StratifiedPerm n`. -/
noncomputable def uniformStratifiedPermMeasure {S : ℕ} (n : Fin S → ℕ) :
    Measure (StratifiedPerm n) := ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `uniformStratifiedPermMeasure`. -/
theorem uniformStratifiedPermMeasure_def {S : ℕ} (n : Fin S → ℕ) :
    uniformStratifiedPermMeasure n = ProbabilityTheory.uniformOn Set.univ := rfl

/-- `uniformStratifiedPermMeasure n` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformStratifiedPermMeasure {S : ℕ} (n : Fin S → ℕ) :
    IsProbabilityMeasure (uniformStratifiedPermMeasure n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Integration against `uniformStratifiedPermMeasure n` is the average over `StratifiedPerm n`. -/
theorem integral_uniformStratifiedPermMeasure {S : ℕ} (n : Fin S → ℕ)
    (f : StratifiedPerm n → ℝ) :
    ∫ π, f π ∂(uniformStratifiedPermMeasure n) =
      (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ * ∑ π : StratifiedPerm n, f π := by
  simpa [uniformStratifiedPermMeasure, smul_eq_mul] using
    TauCeti.Probability.integral_uniformOn_univ f

/-- The cardinality of `StratifiedPerm n` is `∏ s, (n s)!`. -/
theorem card_stratifiedPerm {S : ℕ} (n : Fin S → ℕ) :
    Fintype.card (StratifiedPerm n) = ∏ s : Fin S, (n s)! := by
  simp [Fintype.card_pi, Fintype.card_perm]

/-- When every stratum has at least `2` units, the total sample size is at least `2 * S`. -/
theorem two_mul_le_sum_of_two_le {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 2 ≤ n s) :
    2 * S ≤ ∑ s : Fin S, n s :=
  calc 2 * S = ∑ _s : Fin S, 2 := by simp [mul_comm]
    _ ≤ ∑ s : Fin S, n s := Finset.sum_le_sum fun s _ ↦ hn s

/-- When every stratum has at least `2` units, `∑ s, n s ≤ 2 * (∑ s, n s - S)`. -/
theorem sum_le_two_mul_sum_sub {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 2 ≤ n s) :
    (∑ s : Fin S, n s) ≤ 2 * (∑ s : Fin S, n s - S) := by
  have h2S : 2 * S ≤ ∑ s : Fin S, n s := two_mul_le_sum_of_two_le hn; omega

/-- Lower bounds on the product of stratum sizes and on `Fintype.card (StratifiedPerm n)`
when every stratum has size at least `2` (Remark 2.2(3)). -/
theorem sum_sub_le_card_stratifiedPerm {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 2 ≤ n s) :
    ((∑ s : Fin S, n s) - S ≤ ∏ s : Fin S, n s) ∧
      (∏ s : Fin S, n s ≤ Fintype.card (StratifiedPerm n)) := by
  refine ⟨?_, ?_⟩
  · have hsum : (∑ s : Fin S, n s) - S = ∑ s : Fin S, (n s - 1) := by
      have h1 : (∑ s : Fin S, (n s - 1)) + S = ∑ s : Fin S, n s :=
        calc (∑ s : Fin S, (n s - 1)) + S = ∑ s : Fin S, ((n s - 1) + 1) := by
              simp [Finset.sum_add_distrib]
          _ = ∑ s : Fin S, n s := Finset.sum_congr rfl fun s _ ↦ by have := hn s; omega
      omega
    rw [hsum]
    suffices hgen : ∀ I : Finset (Fin S), (∑ s ∈ I, (n s - 1)) ≤ ∏ s ∈ I, n s from hgen univ
    intro I; induction I using Finset.induction_on with
    | empty => simp
    | @insert s I hs ih =>
      rw [Finset.sum_insert hs, Finset.prod_insert hs]
      have hns : 2 ≤ n s := hn s; have hsub : (n s - 1) + 1 = n s := by omega
      have hprod : 1 ≤ ∏ t ∈ I, n t := Finset.one_le_prod fun t _ ↦ Nat.one_le_of_lt (hn t)
      nlinarith
  · rw [card_stratifiedPerm]; gcongr; exact Nat.self_le_factorial _

/-! ### Section 2: Centered Double Arrays and Standardized Statistic -/

/-- A stratified double array `a s i j` is doubly centered if every row and column sum in
every stratum vanishes. -/
def IsCenteredStratifiedArray {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) : Prop :=
  (∀ s j, ∑ i : Fin (n s), a s i j = 0) ∧ (∀ s i, ∑ j : Fin (n s), a s i j = 0)

/-- The permutation variance `σ_n^2 = ∑_s (n_s - 1)⁻¹ ∑_{i,j} (a_{ij}^s)^2`. -/
noncomputable def stratifiedArrayVar {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) : ℝ :=
  ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), (a s i j) ^ 2

/-- Definitional unfolding of `stratifiedArrayVar`. -/
theorem stratifiedArrayVar_def {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) :
    stratifiedArrayVar a =
      ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), (a s i j) ^ 2 := rfl

/-- The standardized stratified permutation statistic `T^π`. -/
noncomputable def stratifiedPermStat {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (π : StratifiedPerm n) : ℝ :=
  (∑ s : Fin S, ∑ i : Fin (n s), a s i (π s i)) / Real.sqrt (stratifiedArrayVar a)

/-- Definitional unfolding of `stratifiedPermStat`. -/
theorem stratifiedPermStat_def {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    stratifiedPermStat a π =
      (∑ s : Fin S, ∑ i : Fin (n s), a s i (π s i)) / Real.sqrt (stratifiedArrayVar a) := rfl

/-- The stratified Lindeberg remainder sum at threshold `ε`. -/
noncomputable def stratifiedLindebergSum {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (ε : ℝ) : ℝ :=
  (stratifiedArrayVar a)⁻¹ * ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s),
    if ε < (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j| then (a s i j) ^ 2 else 0

/-- Definitional unfolding of `stratifiedLindebergSum`. -/
theorem stratifiedLindebergSum_def {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (ε : ℝ) :
    stratifiedLindebergSum a ε =
      (stratifiedArrayVar a)⁻¹ * ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s),
        if ε < (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j| then (a s i j) ^ 2 else 0 := rfl

/-! ### Section 3: Bolthausen–Schneller Quadruple Perturbation -/

/-- The Bolthausen–Schneller quadruple index permutation `τ_{(i₁, i₂, i₃, i₄)}` on `Fin m`
sending `i₁ ↦ i₄`, `i₂ ↦ i₃`, and fixing all indices outside `{i₁, i₂, i₃, i₄}` whenever
`i₁ = i₂ ↔ i₃ = i₄` (Appendix A Step 1, Eq. A.4). -/
def bolthausenTau {m : ℕ} (i₁ i₂ i₃ i₄ : Fin m) : Equiv.Perm (Fin m) :=
  if i₁ = i₂ then Equiv.swap i₁ i₄
  else if i₁ = i₃ ∧ i₂ = i₄ then Equiv.swap i₁ i₂
  else if i₁ = i₃ then Equiv.swap i₂ i₃ * Equiv.swap i₁ i₄
  else Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃

/-- Definitional unfolding of `bolthausenTau`. -/
theorem bolthausenTau_def {m : ℕ} (i₁ i₂ i₃ i₄ : Fin m) :
    bolthausenTau i₁ i₂ i₃ i₄ =
      if i₁ = i₂ then Equiv.swap i₁ i₄
      else if i₁ = i₃ ∧ i₂ = i₄ then Equiv.swap i₁ i₂
      else if i₁ = i₃ then Equiv.swap i₂ i₃ * Equiv.swap i₁ i₄
      else Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃ := rfl

/-- When `i₁ = i₂`, `bolthausenTau i₁ i₁ i₃ i₄` simplifies to `Equiv.swap i₁ i₄`. -/
theorem bolthausenTau_self {m : ℕ} (i₁ i₃ i₄ : Fin m) :
    bolthausenTau i₁ i₁ i₃ i₄ = Equiv.swap i₁ i₄ := by
  simp [bolthausenTau]

/-- `bolthausenTau i₁ i₂ i₃ i₄` sends `i₁` to `i₄` when `i₁ = i₂ ↔ i₃ = i₄`. -/
theorem bolthausenTau_apply_fst {m : ℕ} {i₁ i₂ i₃ i₄ : Fin m} (h : i₁ = i₂ ↔ i₃ = i₄) :
    bolthausenTau i₁ i₂ i₃ i₄ i₁ = i₄ := by
  simp only [bolthausenTau]; split_ifs with h12 h1324 h13
  · simp
  · rcases h1324 with ⟨rfl, rfl⟩; simp
  · subst h13; have h24 : i₂ ≠ i₄ := fun h' ↦ h1324 ⟨rfl, h'⟩
    have h14 : i₁ ≠ i₄ := fun h' ↦ h12 (h.mpr h')
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h24) (Ne.symm h14)
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left]

/-- `bolthausenTau i₁ i₂ i₃ i₄` sends `i₂` to `i₃` when `i₁ = i₂ ↔ i₃ = i₄`. -/
theorem bolthausenTau_apply_snd {m : ℕ} {i₁ i₂ i₃ i₄ : Fin m} (h : i₁ = i₂ ↔ i₃ = i₄) :
    bolthausenTau i₁ i₂ i₃ i₄ i₂ = i₃ := by
  simp only [bolthausenTau]; split_ifs with h12 h1324 h13
  · subst h12; rw [h.mp rfl]; simp
  · rcases h1324 with ⟨rfl, rfl⟩; simp
  · subst h13; have h24 : i₂ ≠ i₄ := fun h' ↦ h1324 ⟨rfl, h'⟩
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h12) h24]
  · have h34 : i₃ ≠ i₄ := fun h' ↦ h12 (h.mpr h')
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h13) h34

/-- `bolthausenTau i₁ i₂ i₃ i₄` fixes every index outside `{i₁, i₂, i₃, i₄}`. -/
theorem bolthausenTau_apply_of_ne {m : ℕ} {i₁ i₂ i₃ i₄ α : Fin m}
    (h1 : α ≠ i₁) (h2 : α ≠ i₂) (h3 : α ≠ i₃) (h4 : α ≠ i₄) :
    bolthausenTau i₁ i₂ i₃ i₄ α = α := by
  simp only [bolthausenTau]
  split_ifs <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]

/-- The intermediate perturbed stratified permutation `π†` (Eq. A.5). -/
def bolthausenDagger {S : ℕ} {n : Fin S → ℕ} (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) : StratifiedPerm n :=
  Function.update π s (π s * bolthausenTau i₁ i₂ ((π s).symm j₁) ((π s).symm j₂))

/-- Definitional unfolding of `bolthausenDagger`. -/
theorem bolthausenDagger_def {S : ℕ} {n : Fin S → ℕ} (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    bolthausenDagger s i₁ i₂ j₁ j₂ π =
      Function.update π s (π s * bolthausenTau i₁ i₂ ((π s).symm j₁) ((π s).symm j₂)) := rfl

/-- Evaluation of `bolthausenDagger` on the perturbed stratum `s`. -/
theorem bolthausenDagger_self {S : ℕ} {n : Fin S → ℕ} (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    bolthausenDagger s i₁ i₂ j₁ j₂ π s =
      π s * bolthausenTau i₁ i₂ ((π s).symm j₁) ((π s).symm j₂) := by
  simp [bolthausenDagger]

/-- `bolthausenDagger` leaves all strata `s' ≠ s` unchanged. -/
theorem bolthausenDagger_apply_of_ne {S : ℕ} {n : Fin S → ℕ} {s s' : Fin S}
    (hs : s' ≠ s) (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    bolthausenDagger s i₁ i₂ j₁ j₂ π s' = π s' := by
  simp [bolthausenDagger, hs]

/-- The coupled stratified permutation `π*` obtained by composing `π†` with `swap i₁ i₂`
on stratum `s` (Eq. A.6). -/
def bolthausenStar {S : ℕ} {n : Fin S → ℕ} (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) : StratifiedPerm n :=
  Function.update π s (bolthausenDagger s i₁ i₂ j₁ j₂ π s * Equiv.swap i₁ i₂)

/-- Definitional unfolding of `bolthausenStar`. -/
theorem bolthausenStar_def {S : ℕ} {n : Fin S → ℕ} (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    bolthausenStar s i₁ i₂ j₁ j₂ π =
      Function.update π s (bolthausenDagger s i₁ i₂ j₁ j₂ π s * Equiv.swap i₁ i₂) := rfl

/-- Evaluation of `bolthausenStar` on the perturbed stratum `s`. -/
theorem bolthausenStar_self {S : ℕ} {n : Fin S → ℕ} (s : Fin S)
    (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    bolthausenStar s i₁ i₂ j₁ j₂ π s =
      bolthausenDagger s i₁ i₂ j₁ j₂ π s * Equiv.swap i₁ i₂ := by
  simp [bolthausenStar]

/-- `bolthausenStar` leaves all strata `s' ≠ s` unchanged. -/
theorem bolthausenStar_apply_of_ne {S : ℕ} {n : Fin S → ℕ} {s s' : Fin S}
    (hs : s' ≠ s) (i₁ i₂ j₁ j₂ : Fin (n s)) (π : StratifiedPerm n) :
    bolthausenStar s i₁ i₂ j₁ j₂ π s' = π s' := by
  simp [bolthausenStar, hs]

/-- Property (i) for `π†` at `i₁`: `π†_s(i₁) = j₂`. -/
theorem bolthausenDagger_apply_fst {S : ℕ} {n : Fin S → ℕ} {s : Fin S}
    {i₁ i₂ j₁ j₂ : Fin (n s)} (h : i₁ = i₂ ↔ j₁ = j₂) (π : StratifiedPerm n) :
    bolthausenDagger s i₁ i₂ j₁ j₂ π s i₁ = j₂ := by
  have hiff : i₁ = i₂ ↔ (π s).symm j₁ = (π s).symm j₂ :=
    h.trans (π s).symm.injective.eq_iff.symm
  simp only [bolthausenDagger, Function.update_self, Equiv.Perm.mul_apply]
  rw [bolthausenTau_apply_fst hiff, Equiv.apply_symm_apply]

/-- Property (i) for `π†` at `i₂`: `π†_s(i₂) = j₁`. -/
theorem bolthausenDagger_apply_snd {S : ℕ} {n : Fin S → ℕ} {s : Fin S}
    {i₁ i₂ j₁ j₂ : Fin (n s)} (h : i₁ = i₂ ↔ j₁ = j₂) (π : StratifiedPerm n) :
    bolthausenDagger s i₁ i₂ j₁ j₂ π s i₂ = j₁ := by
  have hiff : i₁ = i₂ ↔ (π s).symm j₁ = (π s).symm j₂ :=
    h.trans (π s).symm.injective.eq_iff.symm
  simp only [bolthausenDagger, Function.update_self, Equiv.Perm.mul_apply]
  rw [bolthausenTau_apply_snd hiff, Equiv.apply_symm_apply]

/-- Property (i) for `π*` at `i₁`: `π*_s(i₁) = j₁`. -/
theorem bolthausenStar_apply_fst {S : ℕ} {n : Fin S → ℕ} {s : Fin S}
    {i₁ i₂ j₁ j₂ : Fin (n s)} (h : i₁ = i₂ ↔ j₁ = j₂) (π : StratifiedPerm n) :
    bolthausenStar s i₁ i₂ j₁ j₂ π s i₁ = j₁ := by
  simp only [bolthausenStar, Function.update_self, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact bolthausenDagger_apply_snd h π

/-- Property (i) for `π*` at `i₂`: `π*_s(i₂) = j₂`. -/
theorem bolthausenStar_apply_snd {S : ℕ} {n : Fin S → ℕ} {s : Fin S}
    {i₁ i₂ j₁ j₂ : Fin (n s)} (h : i₁ = i₂ ↔ j₁ = j₂) (π : StratifiedPerm n) :
    bolthausenStar s i₁ i₂ j₁ j₂ π s i₂ = j₂ := by
  simp only [bolthausenStar, Function.update_self, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  exact bolthausenDagger_apply_fst h π

/-- Finite-sample coupling probability weight `w_s(i₁, i₂, j₁, j₂)` on `(Fin m)^4`. -/
noncomputable def couplingWeight {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) : ℝ :=
  if i₁ = i₂ ∧ j₁ = j₂ then (m : ℝ)⁻¹ ^ 3
  else if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹
  else 0

/-- Definitional unfolding of `couplingWeight`. -/
theorem couplingWeight_def {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) :
    couplingWeight i₁ i₂ j₁ j₂ =
      if i₁ = i₂ ∧ j₁ = j₂ then (m : ℝ)⁻¹ ^ 3
      else if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹
      else 0 := rfl

/-- Diagonal value of `couplingWeight`. -/
theorem couplingWeight_diag {m : ℕ} (i j : Fin m) :
    couplingWeight i i j j = (m : ℝ)⁻¹ ^ 3 := by
  simp [couplingWeight]

/-- Off-diagonal value of `couplingWeight`. -/
theorem couplingWeight_offDiag {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    couplingWeight i₁ i₂ j₁ j₂ = (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ := by
  simp [couplingWeight, hi, hj]

/-- `couplingWeight` vanishes when `i₁ = i₂` and `j₁ ≠ j₂`. -/
theorem couplingWeight_eq_zero_of_eq_of_ne {m : ℕ} (i : Fin m) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    couplingWeight i i j₁ j₂ = 0 := by
  simp [couplingWeight, hj]

/-- `couplingWeight` vanishes when `i₁ ≠ i₂` and `j₁ = j₂`. -/
theorem couplingWeight_eq_zero_of_ne_of_eq {m : ℕ} {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂) (j : Fin m) :
    couplingWeight i₁ i₂ j j = 0 := by
  simp [couplingWeight, hi]

/-- Symmetry of `couplingWeight` under simultaneous swapping `(i₁, j₁) ↔ (i₂, j₂)`. -/
theorem couplingWeight_swap_pair {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) :
    couplingWeight i₂ i₁ j₂ j₁ = couplingWeight i₁ i₂ j₁ j₂ := by
  simp only [couplingWeight, eq_comm, ne_comm]

/-- Symmetry of `couplingWeight` under swapping `i₁ ↔ i₂`. -/
theorem couplingWeight_swap_fst {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) :
    couplingWeight i₂ i₁ j₁ j₂ = couplingWeight i₁ i₂ j₁ j₂ := by
  simp only [couplingWeight, eq_comm, ne_comm]

/-- Nonnegativity of `couplingWeight` for stratum size `m ≥ 2`. -/
theorem couplingWeight_nonneg {m : ℕ} (hm : 2 ≤ m) (i₁ i₂ j₁ j₂ : Fin m) :
    0 ≤ couplingWeight i₁ i₂ j₁ j₂ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  simp only [couplingWeight]; split_ifs <;> positivity

/-- `couplingWeight` vanishes when `(i₁ = i₂) ↔ (j₁ = j₂)` fails. -/
theorem couplingWeight_eq_zero_of_not_iff {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hiff : ¬(i₁ = i₂ ↔ j₁ = j₂)) : couplingWeight i₁ i₂ j₁ j₂ = 0 := by
  simp only [couplingWeight]; split_ifs with h1 h2
  · exact absurd ⟨fun _ ↦ h1.2, fun _ ↦ h1.1⟩ hiff
  · exact absurd ⟨fun h ↦ absurd h h2.1, fun h ↦ absurd h h2.2⟩ hiff
  · rfl

/-- Decomposition of `couplingWeight i₁ i₂ j₁ j₂ * x` into diagonal and off-diagonal branches. -/
theorem couplingWeight_split {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) (x : ℝ) :
    couplingWeight i₁ i₂ j₁ j₂ * x =
      (if i₁ = i₂ ∧ j₁ = j₂ then (m : ℝ)⁻¹ ^ 3 * x else 0) +
      (if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ * x else 0) := by
  simp only [couplingWeight]
  by_cases h1 : i₁ = i₂ ∧ j₁ = j₂
  · have h2 : ¬(i₁ ≠ i₂ ∧ j₁ ≠ j₂) := fun h ↦ h.1 h1.1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
  · by_cases h2 : i₁ ≠ i₂ ∧ j₁ ≠ j₂
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        zero_add]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        zero_mul, add_zero]

private def sum4 {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m, f i₁ i₂ j₁ j₂

private lemma sum4_congr {m : ℕ} {f g : Fin m → Fin m → Fin m → Fin m → ℝ}
    (h : ∀ i₁ i₂ j₁ j₂, f i₁ i₂ j₁ j₂ = g i₁ i₂ j₁ j₂) : sum4 f = sum4 g :=
  Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ h i₁ i₂ j₁ j₂

private lemma sum4_add {m : ℕ} (f g : Fin m → Fin m → Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ f i₁ i₂ j₁ j₂ + g i₁ i₂ j₁ j₂) = sum4 f + sum4 g := by
  simp only [sum4, Finset.sum_add_distrib]

private lemma sum4_mul_left {m : ℕ} (c : ℝ) (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ c * f i₁ i₂ j₁ j₂) = c * sum4 f := by
  simp only [sum4, Finset.mul_sum]

private lemma sum4_mul_right {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) (c : ℝ) :
    sum4 (fun i₁ i₂ j₁ j₂ ↦ f i₁ i₂ j₁ j₂ * c) = sum4 f * c := by
  simp only [sum4, Finset.sum_mul]

private lemma sum4_le_sum4 {m : ℕ} {f g : Fin m → Fin m → Fin m → Fin m → ℝ}
    (h : ∀ i₁ i₂ j₁ j₂, f i₁ i₂ j₁ j₂ ≤ g i₁ i₂ j₁ j₂) : sum4 f ≤ sum4 g :=
  Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
    Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ h i₁ i₂ j₁ j₂

private lemma abs_sum4_le {m : ℕ} (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    |sum4 f| ≤ sum4 (fun i₁ i₂ j₁ j₂ ↦ |f i₁ i₂ j₁ j₂|) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _

private lemma sum4_comm_outer {m : ℕ} {α : Type*} [Fintype α]
    (f : α → Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ x : α, sum4 (f x)) = sum4 (fun i₁ i₂ j₁ j₂ ↦ ∑ x : α, f x i₁ i₂ j₁ j₂) := by
  simp only [sum4]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private def permDaggerStep {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) := σ * bolthausenTau i₁ i₂ (σ.symm j₁) (σ.symm j₂)

private def diagFiberEquiv {m : ℕ} (i₁ j₁ : Fin m) (ρ : Equiv.Perm (Fin m)) (hρ : ρ i₁ = j₁) :
    Fin m ≃ {σ : Equiv.Perm (Fin m) // permDaggerStep i₁ i₁ j₁ j₁ σ = ρ} where
  toFun k := ⟨Equiv.swap j₁ k * ρ, by
    have hsymm : (Equiv.swap j₁ k * ρ).symm j₁ = ρ.symm k := by
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv,
        Equiv.swap_apply_left]
    ext x; simp only [permDaggerStep, bolthausenTau, ↓reduceIte, hsymm, Equiv.Perm.mul_apply]
    have hswap : Equiv.swap i₁ (ρ.symm k) x = ρ.symm (Equiv.swap (ρ i₁) k (ρ x)) := by
      apply ρ.injective; simp only [Equiv.apply_symm_apply]
      by_cases hx1 : x = i₁
      · subst hx1; simp
      · by_cases hx2 : x = ρ.symm k
        · subst hx2; simp
        · have hρ1 : ρ x ≠ ρ i₁ := fun h ↦ hx1 (ρ.injective h)
          have hρ2 : ρ x ≠ k := fun h ↦ hx2 (ρ.injective (by simp [h]))
          simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hρ1 hρ2]
    rw [hswap, Equiv.apply_symm_apply, hρ, Equiv.swap_apply_self]⟩
  invFun σ := σ.1 i₁
  left_inv k := by simp [Equiv.Perm.mul_apply, hρ]
  right_inv σ := by
    apply Subtype.ext; ext x; dsimp only [Equiv.Perm.mul_apply]
    have hσ : σ.1 * Equiv.swap i₁ (σ.1.symm j₁) = ρ := by
      simpa [permDaggerStep, bolthausenTau] using σ.2
    rw [DFunLike.congr_fun hσ.symm x]; congr 1; apply σ.1.symm.injective
    simp only [Equiv.symm_apply_apply]
    by_cases hx1 : x = i₁
    · subst hx1; simp
    · by_cases hx2 : x = σ.1.symm j₁
      · subst hx2; simp
      · have h1' : σ.1 x ≠ j₁ := fun h ↦
          hx2 ((Equiv.symm_apply_apply σ.1 x).symm.trans (congrArg σ.1.symm h))
        have h2' : σ.1 x ≠ σ.1 i₁ := fun h ↦ hx1 (σ.1.injective h)
        simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne h1' h2']

private def offDiagFiberEquiv {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (ρ : Equiv.Perm (Fin m))
    (hρ₁ : ρ i₁ = j₂) (hρ₂ : ρ i₂ = j₁) :
    {p : Fin m × Fin m // p.1 ≠ p.2} ≃
      {σ : Equiv.Perm (Fin m) // permDaggerStep i₁ i₂ j₁ j₂ σ = ρ} where
  toFun p := ⟨ρ * (bolthausenTau i₁ i₂ p.1.1 p.1.2)⁻¹, by
    have hiff : i₁ = i₂ ↔ p.1.1 = p.1.2 := ⟨fun h ↦ absurd h hi, fun h ↦ absurd h p.2⟩
    have hsymm1 : (ρ * (bolthausenTau i₁ i₂ p.1.1 p.1.2)⁻¹).symm j₁ = p.1.1 := by
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
      rw [show ρ⁻¹ j₁ = i₂ from ρ.injective (by simp [hρ₂])]; exact bolthausenTau_apply_snd hiff
    have hsymm2 : (ρ * (bolthausenTau i₁ i₂ p.1.1 p.1.2)⁻¹).symm j₂ = p.1.2 := by
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
      rw [show ρ⁻¹ j₂ = i₁ from ρ.injective (by simp [hρ₁])]; exact bolthausenTau_apply_fst hiff
    simp only [permDaggerStep, hsymm1, hsymm2]; rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  invFun σ := ⟨(σ.1.symm j₁, σ.1.symm j₂), fun h ↦ hj (σ.1.symm.injective h)⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · simp only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
      rw [show ρ⁻¹ j₁ = i₂ from ρ.injective (by simp [hρ₂])]
      exact bolthausenTau_apply_snd ⟨fun h ↦ absurd h hi, fun h ↦ absurd h p.2⟩
    · simp only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
      rw [show ρ⁻¹ j₂ = i₁ from ρ.injective (by simp [hρ₁])]
      exact bolthausenTau_apply_fst ⟨fun h ↦ absurd h hi, fun h ↦ absurd h p.2⟩
  right_inv σ := by
    obtain ⟨σ, hσ⟩ := σ; apply Subtype.ext; dsimp only [permDaggerStep] at hσ ⊢
    rw [← hσ, mul_assoc, mul_inv_cancel, mul_one]

private noncomputable def daggerFiberCard {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m)
    (ρ : Equiv.Perm (Fin m)) : ℝ :=
  ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ permDaggerStep i₁ i₂ j₁ j₂ σ = ρ).card : ℝ)

private lemma card_diag_fiber {m : ℕ} (i₁ j₁ : Fin m) (ρ : Equiv.Perm (Fin m)) :
    daggerFiberCard i₁ i₁ j₁ j₁ ρ = if ρ i₁ = j₁ then (m : ℝ) else 0 := by
  simp only [daggerFiberCard]; split_ifs with hρ
  · rw [← Fintype.card_subtype, ← Fintype.card_congr (diagFiberEquiv i₁ j₁ ρ hρ), Fintype.card_fin]
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ; apply hρ; rw [← hσ]; simp [permDaggerStep, bolthausenTau, Equiv.Perm.mul_apply]

private lemma card_offDiag_fiber {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (ρ : Equiv.Perm (Fin m)) :
    daggerFiberCard i₁ i₂ j₁ j₂ ρ =
      if ρ i₁ = j₂ ∧ ρ i₂ = j₁ then (m : ℝ) * ((m : ℝ) - 1) else 0 := by
  simp only [daggerFiberCard]; split_ifs with hρ
  · rw [← Fintype.card_subtype, ← Fintype.card_congr (offDiagFiberEquiv hi hj ρ hρ.1 hρ.2)]
    have hset : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin m)).offDiag := by ext p; simp
    rw [Fintype.card_subtype, hset, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self m), Nat.cast_mul]; ring
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ; apply hρ
    have hiff : i₁ = i₂ ↔ (σ.symm j₁) = (σ.symm j₂) :=
      ⟨fun h ↦ absurd h hi, fun h ↦ absurd (σ.symm.injective h) hj⟩
    refine ⟨?_, ?_⟩
    · rw [← hσ]; simp only [permDaggerStep, Equiv.Perm.mul_apply]
      rw [bolthausenTau_apply_fst hiff, Equiv.apply_symm_apply]
    · rw [← hσ]; simp only [permDaggerStep, Equiv.Perm.mul_apply]
      rw [bolthausenTau_apply_snd hiff, Equiv.apply_symm_apply]

private noncomputable def cwFiber {m : ℕ} (i₁ i₂ j₁ j₂ : Fin m) (ρ : Equiv.Perm (Fin m)) : ℝ :=
  couplingWeight i₁ i₂ j₁ j₂ * daggerFiberCard i₁ i₂ j₁ j₂ ρ

/-- Properties (ii) and (iii) on stratum `m ≥ 2`: under `couplingWeight`, `(I₁, J₁)` and `π†_s`
are independent and jointly uniform over `Fin m × Fin m × Equiv.Perm (Fin m)`. -/
theorem sum_couplingWeight_bolthausenDagger {m : ℕ} (hm : 2 ≤ m)
    (F : Fin m → Fin m → Equiv.Perm (Fin m) → ℝ) :
    ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
      couplingWeight i₁ i₂ j₁ j₂ *
        ∑ σ : Equiv.Perm (Fin m), F i₁ j₁ (σ * bolthausenTau i₁ i₂ (σ.symm j₁) (σ.symm j₂)) =
      (m : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin m, ∑ j₁ : Fin m, ∑ ρ : Equiv.Perm (Fin m), F i₁ j₁ ρ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hfiber : ∀ i₁ i₂ j₁ j₂ : Fin m,
      (∑ σ : Equiv.Perm (Fin m), F i₁ j₁ (permDaggerStep i₁ i₂ j₁ j₂ σ)) =
      ∑ ρ : Equiv.Perm (Fin m), daggerFiberCard i₁ i₂ j₁ j₂ ρ * F i₁ j₁ ρ := by
    intro i₁ i₂ j₁ j₂
    simp_rw [daggerFiberCard, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, couplingWeight i₁ i₂ j₁ j₂ *
    ∑ σ, F i₁ j₁ (permDaggerStep i₁ i₂ j₁ j₂ σ) = _
  simp_rw [hfiber]
  have hrearr : (∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
      couplingWeight i₁ i₂ j₁ j₂ *
        ∑ ρ : Equiv.Perm (Fin m), daggerFiberCard i₁ i₂ j₁ j₂ ρ * F i₁ j₁ ρ) =
      ∑ i₁ : Fin m, ∑ j₁ : Fin m, ∑ ρ : Equiv.Perm (Fin m),
        (∑ i₂ : Fin m, ∑ j₂ : Fin m, cwFiber i₁ i₂ j₁ j₂ ρ) * F i₁ j₁ ρ := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.mul_sum, ← mul_assoc]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [← Finset.sum_mul]; rfl
  rw [hrearr, Finset.mul_sum]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  have hdiag : (∑ j₂ : Fin m, cwFiber i₁ i₁ j₁ j₂ ρ) =
      if ρ i₁ = j₁ then (m : ℝ)⁻¹ ^ 2 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    have hrest : (∑ j₂ ∈ Finset.univ.erase j₁, cwFiber i₁ i₁ j₁ j₂ ρ) = 0 :=
      Finset.sum_eq_zero fun j₂ hj₂ ↦ by
        simp [cwFiber, couplingWeight, (Finset.ne_of_mem_erase hj₂).symm]
    rw [hrest, add_zero]; simp only [cwFiber, card_diag_fiber, couplingWeight, true_and, ↓reduceIte]
    split_ifs <;> [field_simp; simp]
  have hoff : (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : Fin m, cwFiber i₁ i₂ j₁ j₂ ρ) =
      if ρ i₁ = j₁ then 0 else (m : ℝ)⁻¹ ^ 2 := by
    have hterm : ∀ i₂ ∈ Finset.univ.erase i₁, (∑ j₂ : Fin m, cwFiber i₁ i₂ j₁ j₂ ρ) =
        if ρ i₂ = j₁ ∧ ρ i₁ ≠ j₁ then (m : ℝ)⁻¹ ^ 2 else 0 := by
      intro i₂ hi₂; have hi : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      have h0 : cwFiber i₁ i₂ j₁ j₁ ρ = 0 := by simp [cwFiber, couplingWeight, hi]
      have hinner : ∀ j₂ ∈ Finset.univ.erase j₁, cwFiber i₁ i₂ j₁ j₂ ρ =
          if j₂ = ρ i₁ ∧ ρ i₂ = j₁ then (m : ℝ)⁻¹ ^ 2 else 0 := by
        intro j₂ hj₂; have hj : j₁ ≠ j₂ := (Finset.ne_of_mem_erase hj₂).symm
        simp only [cwFiber, card_offDiag_fiber hi hj ρ]
        have hcw : couplingWeight i₁ i₂ j₁ j₂ = (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ := by
          simp [couplingWeight, hi, hj]
        rw [hcw]; by_cases hcond2 : ρ i₁ = j₂ ∧ ρ i₂ = j₁
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hcond2.1.symm, hcond2.2⟩ h)]; field_simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2),
            ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1.symm, h.2⟩ hcond2)]; simp
      rw [h0, zero_add, Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero,
        add_zero]
      by_cases hcond : ρ i₂ = j₁ ∧ ρ i₁ ≠ j₁
      · have hfilt : (Finset.univ.erase j₁).filter (fun j₂ ↦ j₂ = ρ i₁ ∧ ρ i₂ = j₁) = {ρ i₁} := by
          ext j₂; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨h ▸ hcond.2, h, hcond.1⟩⟩
        rw [hfilt, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]; simp
      · have hfilt : (Finset.univ.erase j₁).filter (fun j₂ ↦ j₂ = ρ i₁ ∧ ρ i₂ = j₁) = ∅ := by
          ext j₂; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false, not_and]
          exact fun hne h1 h2 ↦ hcond ⟨h2, h1 ▸ hne⟩
        rw [hfilt, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases hρ1 : ρ i₁ = j₁
    · have hfilt : (Finset.univ.erase i₁).filter (fun i₂ ↦ ρ i₂ = j₁ ∧ ρ i₁ ≠ j₁) = ∅ := by
        ext i₂; simp [hρ1]
      rw [hfilt]; simp [hρ1]
    · have hfilt : (Finset.univ.erase i₁).filter (fun i₂ ↦ ρ i₂ = j₁ ∧ ρ i₁ ≠ j₁) =
          {ρ.symm j₁} := by
        ext i₂; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h2, _⟩ ↦ ρ.injective (by simp [h2]),
          fun h ↦ ⟨fun h' ↦ hρ1 (by rw [← h', h, Equiv.apply_symm_apply]), by simp [h], hρ1⟩⟩
      rw [hfilt, ite_eq_right_iff.mpr (fun h ↦ absurd h hρ1)]; simp
  rw [hdiag, hoff]; split_ifs <;> ring

/-- Property (ii) for `π*_s` on stratum `m ≥ 2`: under `couplingWeight`, `π*_s` has uniform
distribution over `Equiv.Perm (Fin m)`. -/
theorem sum_couplingWeight_bolthausenStar {m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin m) → ℝ) :
    ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
      couplingWeight i₁ i₂ j₁ j₂ *
        ∑ σ : Equiv.Perm (Fin m),
          F (σ * bolthausenTau i₁ i₂ (σ.symm j₁) (σ.symm j₂) * Equiv.swap i₁ i₂) =
      ∑ ρ : Equiv.Perm (Fin m), F ρ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hfiber : ∀ i₁ i₂ j₁ j₂ : Fin m,
      (∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) =
      ∑ ρ : Equiv.Perm (Fin m), daggerFiberCard i₁ i₂ j₁ j₂ (ρ * Equiv.swap i₁ i₂) * F ρ := by
    intro i₁ i₂ j₁ j₂
    simp_rw [daggerFiberCard, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have heq : ∀ ρ : Equiv.Perm (Fin m),
        (permDaggerStep i₁ i₂ j₁ j₂ σ = ρ * Equiv.swap i₁ i₂) ↔
          (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂ = ρ) := fun ρ ↦
      ⟨fun h ↦ by rw [h, mul_assoc, Equiv.swap_mul_self, mul_one],
       fun h ↦ by rw [← h, mul_assoc, Equiv.swap_mul_self, mul_one]⟩
    simp_rw [heq]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change sum4 (fun i₁ i₂ j₁ j₂ ↦ couplingWeight i₁ i₂ j₁ j₂ *
    ∑ σ : Equiv.Perm (Fin m), F (permDaggerStep i₁ i₂ j₁ j₂ σ * Equiv.swap i₁ i₂)) = _
  simp_rw [hfiber, Finset.mul_sum, ← mul_assoc]; rw [← sum4_comm_outer]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_; rw [sum4_mul_right]
  suffices hweight : sum4 (fun i₁ i₂ j₁ j₂ ↦ cwFiber i₁ i₂ j₁ j₂ (ρ * Equiv.swap i₁ i₂)) = 1 by
    dsimp only [cwFiber] at hweight; rw [hweight, one_mul]
  have hinner_i₁ : ∀ i₁ : Fin m,
      (∑ i₂ : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        cwFiber i₁ i₂ j₁ j₂ (ρ * Equiv.swap i₁ i₂)) = (m : ℝ)⁻¹ := by
    intro i₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hdiag_i₁ : (∑ j₁ : Fin m, ∑ j₂ : Fin m,
        cwFiber i₁ i₁ j₁ j₂ (ρ * Equiv.swap i₁ i₁)) = (m : ℝ)⁻¹ ^ 2 := by
      have hj1 : ∀ j₁ : Fin m,
          (∑ j₂ : Fin m, cwFiber i₁ i₁ j₁ j₂ (ρ * Equiv.swap i₁ i₁)) =
          if ρ i₁ = j₁ then (m : ℝ)⁻¹ ^ 2 else 0 := by
        intro j₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have h0 : (∑ j₂ ∈ Finset.univ.erase j₁,
            cwFiber i₁ i₁ j₁ j₂ (ρ * Equiv.swap i₁ i₁)) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ ↦ by
            simp [cwFiber, couplingWeight, (Finset.ne_of_mem_erase hj₂).symm]
        rw [h0, add_zero]
        simp only [cwFiber, card_diag_fiber, Equiv.Perm.mul_apply, Equiv.swap_self,
          Equiv.refl_apply, couplingWeight, true_and, ↓reduceIte]
        split_ifs with hρ1
        · simp [hρ1]; field_simp
        · simp [hρ1]
      simp_rw [hj1, eq_comm (a := ρ i₁), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hoff_i₁ : (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        cwFiber i₁ i₂ j₁ j₂ (ρ * Equiv.swap i₁ i₂)) = ((m : ℝ) - 1) * (m : ℝ)⁻¹ ^ 2 := by
      have hterm : ∀ i₂ ∈ Finset.univ.erase i₁,
          (∑ j₁ : Fin m, ∑ j₂ : Fin m, cwFiber i₁ i₂ j₁ j₂ (ρ * Equiv.swap i₁ i₂)) =
          (m : ℝ)⁻¹ ^ 2 := by
        intro i₂ hi₂; have hi : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
        have hj_pair : ∀ j₁ j₂ : Fin m, cwFiber i₁ i₂ j₁ j₂ (ρ * Equiv.swap i₁ i₂) =
            if j₁ = ρ i₁ ∧ j₂ = ρ i₂ then (m : ℝ)⁻¹ ^ 2 else 0 := by
          intro j₁ j₂; by_cases hj : j₁ = j₂
          · subst hj
            have hnot : ¬(j₁ = ρ i₁ ∧ j₁ = ρ i₂) :=
              fun ⟨h1, h2⟩ ↦ hi (ρ.injective (h1.symm.trans h2))
            simp [cwFiber, couplingWeight, hi, hnot]
          · simp only [cwFiber, card_offDiag_fiber hi hj]
            have hcw : couplingWeight i₁ i₂ j₁ j₂ = (m : ℝ)⁻¹ ^ 3 * ((m : ℝ) - 1)⁻¹ := by
              simp [couplingWeight, hi, hj]
            rw [hcw]
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            by_cases hcond : j₁ = ρ i₁ ∧ j₂ = ρ i₂
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
                ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hcond.2.symm, hcond.1.symm⟩ h)]; field_simp
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
                ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.2.symm, h.1.symm⟩ hcond)]; simp
        simp [hj_pair, ite_and]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hm1_cast]
    rw [hdiag_i₁, hoff_i₁]; field_simp; ring
  simp only [sum4]
  simp_rw [hinner_i₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

attribute [simp] bolthausenTau_self bolthausenDagger_self bolthausenDagger_apply_of_ne
  bolthausenStar_self bolthausenStar_apply_of_ne couplingWeight_diag
  couplingWeight_eq_zero_of_eq_of_ne couplingWeight_eq_zero_of_ne_of_eq

/-- Non-degenerate doubly centered `2 × 2` Rademacher array block `(-1)^(i + j)` used to
verify joint satisfiability of the stratified array hypotheses on a growing number of strata. -/
def rademacherTwoByTwoBlock (i j : Fin 2) : ℝ :=
  if i = j then 1 else -1

/-- Joint intended-domain non-vacuity check: for `S r = r + 1` strata each of size `2`, the
stratified array of `2 × 2` Rademacher blocks is doubly centered, has strictly positive variance
`4 * (r + 1)`, and satisfies the Lindeberg condition `stratifiedLindebergSum (a r) ε = 0` for all
sufficiently large `r` for every `ε > 0`. -/
theorem exists_nondegenerate_rademacher_stratified_array :
    ∃ (S : ℕ → ℕ) (n : (r : ℕ) → Fin (S r) → ℕ)
      (a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ),
      (∀ r, 1 ≤ S r) ∧
      (∀ r s, 2 ≤ n r s) ∧
      (∀ r, IsCenteredStratifiedArray (a r)) ∧
      (∀ r, stratifiedArrayVar (a r) = 4 * ((r : ℝ) + 1) ∧ 0 < stratifiedArrayVar (a r)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ r in Filter.atTop, stratifiedLindebergSum (a r) ε = 0) := by
  let S : ℕ → ℕ := fun r ↦ r + 1
  let n : (r : ℕ) → Fin (S r) → ℕ := fun _ _ ↦ 2
  let a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ :=
    fun _ _ i j ↦ rademacherTwoByTwoBlock i j
  have hsum2 : ∀ f : Fin 2 → ℝ, ∑ i : Fin 2, f i = f 0 + f 1 := fun f ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]; rfl
  have hvar : ∀ r, stratifiedArrayVar (a r) = 4 * ((r : ℝ) + 1) := fun r ↦ by
    rw [stratifiedArrayVar_def]
    have hblock : ∀ s : Fin (S r),
        ((n r s : ℝ) - 1)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s), (a r s i j) ^ 2 = 4 := by
      intro _
      dsimp only [a, n]
      simp_rw [hsum2]
      simp only [Nat.cast_ofNat, rademacherTwoByTwoBlock]
      norm_num
    simp_rw [hblock]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, S, Nat.cast_add,
      Nat.cast_one, nsmul_eq_mul]
    ring
  refine ⟨S, n, a, fun r ↦ by dsimp [S]; omega, fun _ _ ↦ le_rfl, fun r ↦ ?_,
    fun r ↦ ⟨hvar r, by rw [hvar r]; positivity⟩, fun ε hε ↦ ?_⟩
  · refine ⟨fun _ j ↦ ?_, fun _ i ↦ ?_⟩
    · dsimp only [a] at j ⊢
      rw [hsum2]
      fin_cases j <;> simp [rademacherTwoByTwoBlock]
    · dsimp only [a] at i ⊢
      rw [hsum2]
      fin_cases i <;> simp [rademacherTwoByTwoBlock]
  · obtain ⟨R, hR⟩ := exists_nat_gt (ε⁻¹ ^ 2)
    refine Filter.eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩
    have hr_gt : ε⁻¹ ^ 2 < (r : ℝ) + 1 :=
      lt_of_lt_of_le hR (by exact_mod_cast (by omega : R ≤ r + 1))
    have hσ_pos : 0 < Real.sqrt (stratifiedArrayVar (a r)) := by
      rw [hvar r]; positivity
    have hσ_gt : ε⁻¹ < Real.sqrt (stratifiedArrayVar (a r)) := by
      rw [hvar r, ← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg ε⁻¹])
    have hinv_lt : (Real.sqrt (stratifiedArrayVar (a r)))⁻¹ ≤ ε := by
      rw [inv_le_comm₀ hσ_pos hε]
      exact hσ_gt.le
    rw [stratifiedLindebergSum_def]
    suffices hzero : ∀ (s : Fin (S r)) (i j : Fin (n r s)),
        (if ε < (Real.sqrt (stratifiedArrayVar (a r)))⁻¹ * |a r s i j| then (a r s i j) ^ 2
         else 0) = 0 by
      simp_rw [hzero]
      simp
    intro s i j
    have habs1 : |a r s i j| = 1 := by
      dsimp only [a] at i j ⊢
      fin_cases i <;> fin_cases j <;> simp [rademacherTwoByTwoBlock]
    rw [habs1, mul_one, ite_eq_right_iff]
    intro hgt
    linarith

end Papers.arxiv_2402_14764

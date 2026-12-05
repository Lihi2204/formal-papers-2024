module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Core Definitions: Algorithms, Stability, and Computationally Constrained Black-Box Tests

Foundational definitions for Yuetian Luo and Rina Foygel Barber, *Is Algorithmic Stability
Testable? A Unified Framework under Computational Constraints* (`arXiv:2405.15107v1`):
1. `unitUniform`: uniform probability measure on $[0, 1]$ (`Set.Icc (0 : ℝ) 1`).
2. `Algorithm`: measurable randomized maps from size-$m$ training sets, seeds $\xi \in [0, 1]$,
   and features $x \in \mathcal{X}$ to $\mathbb{R}$, with `IsDeterministic`, `IsSymmetric`, and
   `IsCouplingSymmetric`.
3. `IsAlgStable`: leave-one-out perturbation `predDiff`, product measure `stabMeasure`,
   instability probability `instabilityProb` ($\delta^*_\epsilon$), seed-conditional instability
   probability `condInstabilityProb` ($f(\xi)$), Fubini identity, and $(\epsilon, \delta)$-stability
   (`IsAlgStable`).
4. `BlackBoxTest`: adaptive tests under training budget $B_{\mathrm{train}}$, execution trace
   `stepTrace`, `roundCount`, `queryAt`, `output`, budget conservation, oracle-agreement
   congruence, `testMeasure`, `testPower`, `IsAssumpFreeValid`, and `IsAssumpFreeValidDeter`.
5. `cardRatio`, `ennrealDivOrTop`, and execution avoidance events `eventAvoidY`, `eventAvoidX`,
   and `eventAvoidSeed`.

## Main declarations

- `unitUniform`, `unitUniform_apply`, `unitUniform_real_apply`, `unitUniform_real_Iic_coe`.
- `Algorithm`, `Algorithm.IsDeterministic`, `Algorithm.IsSymmetric`,
  `Algorithm.IsCouplingSymmetric`, `Algorithm.IsSymmetric.isCouplingSymmetric`.
- `stabMeasure`, `trainPrefixN`, `trainPrefixPred`, `predDiff`, `instabilityProb`,
  `condInstabilityProb`, `integral_condInstabilityProb_eq_instabilityProb`, `IsAlgStable`.
- `LabeledDataset`, `UnlabeledDataset`, `TestSample`, `StepRule`, `DecideRule`, `QueryLog`,
  `stepTrace`, `BlackBoxTest`, `testMeasure`, `testPower`, `IsAssumpFreeValid`,
  `IsAssumpFreeValidDeter`.
- `cardRatio`, `ennrealDivOrTop`, `eventAvoidY`, `eventAvoidX`, `eventAvoidSeed`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 1–2 (`\eqref{def:deter-alg}`, `\eqref{eqn:define_alg}`, lines 152, 189, 195):
  `Algorithm`, `Algorithm.IsDeterministic`, `Algorithm.IsSymmetric`,
  `Algorithm.IsCouplingSymmetric`.
- Section 2.1 (`\label{def:stability}`, `\eqref{eqn:validity}`, `\eqref{eqn:validity-deter}`):
  `stabMeasure`, `predDiff`, `instabilityProb`, `IsAlgStable`, `testMeasure`, `testPower`,
  `IsAssumpFreeValid`, `IsAssumpFreeValidDeter`.
- Section 2.2 (`\label{def:black-box-test}`, Figure 1): `LabeledDataset`, `UnlabeledDataset`,
  `TestSample`, `QueryLog`, `stepTrace`, `BlackBoxTest`.
- Section 3 (`\eqref{def:delta_star}`, `\eqref{ineq:power-bound}`): `instabilityProb`,
  `cardRatio`, `ennrealDivOrTop`.
- Section 5: `condInstabilityProb`,
  `integral_condInstabilityProb_eq_instabilityProb`, `eventAvoidY`, `eventAvoidX`,
  `eventAvoidSeed`.

## Formalization Notes

In Section 2 (lines 195–196), symmetry of a randomized algorithm is introduced via existence of a
seed coupling (`Algorithm.IsCouplingSymmetric`), whereas Appendix D (`\label{lem:Btrain}`,
lines 750–766) constructs a seed-restricted perturbation that preserves seedwise permutation
invariance (`Algorithm.IsSymmetric`) rather than coupling symmetry; see
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2405_15107
private lemma probMeasure_measureReal_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
private theorem measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (h : ∀ x, f x = g x) : Measurable g :=
  (funext h : f = g) ▸ hf
private lemma sum_le_of_lt_bound {R : ℕ} {f : ℕ → ℝ} (g : Fin R → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hfg : ∀ j : Fin R, f j.1 = g j)
    {S : Finset ℕ} (hS : ∀ r ∈ S, r < R) : ∑ r ∈ S, f r ≤ ∑ j : Fin R, g j := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_range.mpr (hS r hr))
    fun r _ _ ↦ hf r).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]; exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ hfg j)

/-- Extracts the boolean payload from an execution trace state `α ⊕ Bool`, defaulting to `false`
for active trace states `Sum.inl _`. -/
def sumBool {α : Type*} : α ⊕ Bool → Bool
  | Sum.inr b => b
  | Sum.inl _ => false
@[simp] theorem sumBool_inl {α : Type*} (a : α) : sumBool (Sum.inl a : α ⊕ Bool) = false := rfl
@[simp] theorem sumBool_inr {α : Type*} (b : Bool) : sumBool (Sum.inr b : α ⊕ Bool) = b := rfl
private theorem trace_one_le_find {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h0 : ∃ x, tr 0 = Sum.inl x) (h : ∃ r, (tr r).isRight) : 1 ≤ Nat.find h := by
  by_contra hlt; have heq : Nat.find h = 0 := by omega
  rcases h0 with ⟨x, hx⟩; have hspec := Nat.find_spec h; rw [heq, hx] at hspec; cases hspec
private theorem trace_roundCount_add_one {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h0 : ∃ x, tr 0 = Sum.inl x) (h : ∃ r, (tr r).isRight) :
    (Nat.find h - 1) + 1 = Nat.find h := by have := trace_one_le_find h0 h; omega
private theorem trace_eq_inl_of_lt_find {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h : ∃ r, (tr r).isRight) {k : ℕ} (hk : k < Nat.find h) : ∃ x, tr k = Sum.inl x := by
  cases htr : tr k with
  | inl x => exact ⟨x, rfl⟩ | inr b => exact False.elim (Nat.find_min h hk (by rw [htr]; rfl))
private theorem trace_lt_roundCount_of_inl {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h : ∃ r, (tr r).isRight) {m : ℕ} (x : α (m + 1)) (hm : m < Nat.find h)
    (hsucc : tr (m + 1) = Sum.inl x) : m < Nat.find h - 1 := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hlt | heq
  · exact Nat.lt_sub_iff_add_lt.mpr hlt
  · have hspec := Nat.find_spec h; rw [← heq, hsucc] at hspec; cases hspec
private theorem trace_find_congr {α₁ α₂ : ℕ → Type*} {tr₁ : (r : ℕ) → α₁ r ⊕ Bool}
    {tr₂ : (r : ℕ) → α₂ r ⊕ Bool} (h₁ : ∃ r, (tr₁ r).isRight) (h₂ : ∃ r, (tr₂ r).isRight)
    (hisR : ∀ m ≤ Nat.find h₁, (tr₂ m).isRight = (tr₁ m).isRight) :
    Nat.find h₂ = Nat.find h₁ := by
  refine le_antisymm
    (Nat.find_le (by rw [hisR (Nat.find h₁) le_rfl]; exact Nat.find_spec h₁)) ?_
  by_contra hlt; have hlt' : Nat.find h₂ < Nat.find h₁ := not_le.mp hlt
  have hnot := Nat.find_min h₁ hlt'; rw [← hisR _ hlt'.le] at hnot; exact hnot (Nat.find_spec h₂)
private theorem trace_congr_summary {α : ℕ → Type*} {tr₁ tr₂ : (r : ℕ) → α r ⊕ Bool}
    (h₁ : ∃ r, (tr₁ r).isRight) (h₂ : ∃ r, (tr₂ r).isRight) (h0 : ∃ x, tr₁ 0 = Sum.inl x)
    (htrace : ∀ m ≤ Nat.find h₁, tr₂ m = tr₁ m) :
    (Nat.find h₂ - 1 = Nat.find h₁ - 1) ∧ (∀ r < Nat.find h₁ - 1, tr₂ (r + 1) = tr₁ (r + 1)) ∧
      (sumBool (tr₂ (Nat.find h₂)) = sumBool (tr₁ (Nat.find h₁))) := by
  have hfind := trace_find_congr h₁ h₂ fun m hm ↦ congrArg Sum.isRight (htrace m hm)
  have h1 := trace_roundCount_add_one h0 h₁
  exact ⟨by rw [hfind], fun r hr ↦ htrace (r + 1) (by omega), by rw [hfind, htrace _ le_rfl]⟩

/-! ### 1. Unit-Interval Seed Measure -/

section UnitUniform

/-- Uniform probability measure on $[0, 1]$, induced by restricting Lebesgue measure to
`Set.Icc (0 : ℝ) 1` and pulling back along `Subtype.val`. -/
noncomputable def unitUniform : Measure (Set.Icc (0 : ℝ) 1) :=
  (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val
theorem unitUniform_def :
    unitUniform = (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val := rfl

/-- Evaluation of `unitUniform` on any measurable subset of $[0, 1]$. -/
theorem unitUniform_apply {s : Set (Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    unitUniform s = MeasureTheory.volume (Subtype.val '' s) := by
  rw [unitUniform_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ↦ measurableSet_Icc.subtype_image) _ hs,
    Measure.restrict_apply (measurableSet_Icc.subtype_image hs),
    Set.inter_eq_left.mpr (Subtype.coe_image_subset (Set.Icc (0 : ℝ) 1) s)]
instance instIsProbabilityMeasureUnitUniform : MeasureTheory.IsProbabilityMeasure unitUniform where
  measure_univ := by
    rw [unitUniform_apply MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]

/-- Real-valued measure of a measurable subset of $[0, 1]$ under `unitUniform`. -/
theorem unitUniform_real_apply {s : Set (Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    unitUniform.real s = MeasureTheory.volume.real (Subtype.val '' s) := by
  rw [Measure.real_def, unitUniform_apply hs, Measure.real_def]

/-- Under `unitUniform`, $\{\xi \in [0, 1] \mid \xi \le \alpha\}$ has probability $\alpha$ for
every $\alpha \in [0, 1]$. -/
theorem unitUniform_real_Iic_coe {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    unitUniform.real {ξ : Set.Icc (0 : ℝ) 1 | (ξ : ℝ) ≤ α} = α := by
  have hs : MeasurableSet {ξ : Set.Icc (0 : ℝ) 1 | (ξ : ℝ) ≤ α} :=
    measurableSet_Iic.preimage measurable_subtype_coe
  have himg : Subtype.val '' {ξ : Set.Icc (0 : ℝ) 1 | (ξ : ℝ) ≤ α} = Set.Icc (0 : ℝ) α := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc]
    exact ⟨fun ⟨a, ha, haα, hax⟩ ↦ hax ▸ ⟨ha.1, haα⟩,
      fun ⟨hx0, hxα⟩ ↦ ⟨x, ⟨hx0, hxα.trans h1⟩, hxα, rfl⟩⟩
  rw [unitUniform_real_apply hs, himg, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h0]
end UnitUniform

/-! ### 2. Learning Algorithms and Symmetry -/

section Algorithms

/-- A randomized learning algorithm mapping any labeled training dataset of size $m \ge 0$ in
$\mathcal{X} \times \mathcal{Y}$ and a random seed $\xi \in [0, 1]$ to a real-valued prediction
function $\mathcal{X} \to \mathbb{R}$, jointly measurable in training data, seed, and test input. -/
@[ext] structure Algorithm (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- Fitted prediction function returned on a size-`m` training dataset and seed `ξ ∈ [0, 1]`. -/
  run : (m : ℕ) → (Fin m → X × Y) → Set.Icc (0 : ℝ) 1 → X → ℝ
  /-- Joint measurability of `run m` in the training dataset, random seed, and test input. -/
  measurable_run : ∀ m : ℕ,
    Measurable (fun p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X ↦ run m p.1 p.2.1 p.2.2)

namespace Algorithm

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For fixed training dataset `D` and seed `ξ`, `A.run m D ξ : X → ℝ` is measurable. -/
theorem measurable_run_apply (A : Algorithm X Y) (m : ℕ) (D : Fin m → X × Y)
    (ξ : Set.Icc (0 : ℝ) 1) : Measurable (A.run m D ξ) :=
  (A.measurable_run m).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- An algorithm is deterministic if its fitted model does not depend on $\xi \in [0, 1]$. -/
def IsDeterministic (A : Algorithm X Y) : Prop :=
  ∀ (m : ℕ) (D : Fin m → X × Y) (ξ₁ ξ₂ : Set.Icc (0 : ℝ) 1), A.run m D ξ₁ = A.run m D ξ₂
theorem isDeterministic_def (A : Algorithm X Y) : A.IsDeterministic =
    (∀ (m : ℕ) (D : Fin m → X × Y) (ξ₁ ξ₂ : Set.Icc (0 : ℝ) 1), A.run m D ξ₁ = A.run m D ξ₂) := rfl
@[simp, grind =] theorem isDeterministic_iff (A : Algorithm X Y) : A.IsDeterministic ↔
    ∀ (m : ℕ) (D : Fin m → X × Y) (ξ₁ ξ₂ : Set.Icc (0 : ℝ) 1), A.run m D ξ₁ = A.run m D ξ₂ :=
  Iff.rfl

/-- An algorithm is symmetric if permuting training examples leaves the fitted model unchanged. -/
def IsSymmetric (A : Algorithm X Y) : Prop :=
  ∀ (m : ℕ) (D : Fin m → X × Y) (σ : Equiv.Perm (Fin m)) (ξ : Set.Icc (0 : ℝ) 1),
    A.run m (D ∘ σ) ξ = A.run m D ξ
theorem isSymmetric_def (A : Algorithm X Y) : A.IsSymmetric =
    (∀ (m : ℕ) (D : Fin m → X × Y) (σ : Equiv.Perm (Fin m)) (ξ : Set.Icc (0 : ℝ) 1),
      A.run m (D ∘ σ) ξ = A.run m D ξ) := rfl
@[simp, grind =] theorem isSymmetric_iff (A : Algorithm X Y) : A.IsSymmetric ↔
    ∀ (m : ℕ) (D : Fin m → X × Y) (σ : Equiv.Perm (Fin m)) (ξ : Set.Icc (0 : ℝ) 1),
      A.run m (D ∘ σ) ξ = A.run m D ξ := Iff.rfl

/-- An algorithm is coupling-symmetric if for every dataset size $m$ and permutation $\sigma$,
there exists a self-coupling of `unitUniform` under which the permuted and unpermuted fitted
models agree almost surely for every dataset. -/
def IsCouplingSymmetric (A : Algorithm X Y) : Prop :=
  ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)),
    ∃ μ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
      μ.map Prod.fst = unitUniform ∧ μ.map Prod.snd = unitUniform ∧
      ∀ (D : Fin m → X × Y), ∀ᵐ p ∂μ, A.run m (D ∘ σ) p.1 = A.run m D p.2
theorem isCouplingSymmetric_def (A : Algorithm X Y) : A.IsCouplingSymmetric =
    (∀ (m : ℕ) (σ : Equiv.Perm (Fin m)),
      ∃ μ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
        μ.map Prod.fst = unitUniform ∧ μ.map Prod.snd = unitUniform ∧
        ∀ (D : Fin m → X × Y), ∀ᵐ p ∂μ, A.run m (D ∘ σ) p.1 = A.run m D p.2) := rfl
@[simp, grind =] theorem isCouplingSymmetric_iff (A : Algorithm X Y) : A.IsCouplingSymmetric ↔
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)),
      ∃ μ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
        μ.map Prod.fst = unitUniform ∧ μ.map Prod.snd = unitUniform ∧
        ∀ (D : Fin m → X × Y), ∀ᵐ p ∂μ, A.run m (D ∘ σ) p.1 = A.run m D p.2 := Iff.rfl

/-- Every seedwise symmetric algorithm is coupling-symmetric via the diagonal coupling. -/
theorem IsSymmetric.isCouplingSymmetric {A : Algorithm X Y} (hA : A.IsSymmetric) :
    A.IsCouplingSymmetric := by
  intro m σ
  let diag : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 := fun ξ ↦ (ξ, ξ)
  have hdiag :
      MeasurableSet {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) - (p.2 : ℝ) = 0} :=
    ((measurable_subtype_coe.comp measurable_fst).sub
      (measurable_subtype_coe.comp measurable_snd)) (measurableSet_singleton 0)
  have hemb : MeasurableEmbedding diag :=
    { injective := fun _ _ h ↦ (Prod.mk.inj h).1, measurable := measurable_id.prodMk measurable_id
      measurableSet_image' := fun s hs ↦ by
        rw [show diag '' s = (Prod.fst ⁻¹' s) ∩
            {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) - (p.2 : ℝ) = 0} by
          ext ⟨x, y⟩; simp only [diag, Set.mem_image, Prod.mk.injEq, Set.mem_inter_iff,
            Set.mem_preimage, Set.mem_ofPred_eq, sub_eq_zero, Subtype.coe_inj]
          exact ⟨fun ⟨ξ, hξ, h1, h2⟩ ↦ ⟨h1 ▸ hξ, h1.symm.trans h2⟩,
            fun ⟨hx, hxy⟩ ↦ ⟨x, hx, rfl, hxy⟩⟩]
        exact (measurable_fst hs).inter hdiag }
  refine ⟨unitUniform.map diag,
    by rw [Measure.map_map measurable_fst hemb.measurable]; exact Measure.map_id,
    by rw [Measure.map_map measurable_snd hemb.measurable]; exact Measure.map_id, fun D ↦ ?_⟩
  rw [ae_iff, hemb.map_apply, show diag ⁻¹' {p | ¬ A.run m (D ∘ σ) p.1 = A.run m D p.2} = ∅ by
    ext ξ; simp only [diag, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_not]; exact hA m D σ ξ, measure_empty]
end Algorithm
end Algorithms

/-! ### 3. Algorithmic Stability and Instability Probability -/

section StabilityPrefix

variable {X Y : Type*}

/-- First $n$ labeled examples $(X_1, Y_1), \dots, (X_n, Y_n)$ from a sample of size $n + 1$. -/
def trainPrefixN (n : ℕ) (D : Fin (n + 1) → X × Y) : Fin n → X × Y := fun i ↦ D i.castSucc
theorem trainPrefixN_def (n : ℕ) (D : Fin (n + 1) → X × Y) :
    trainPrefixN n D = fun i ↦ D i.castSucc := rfl

/-- First $n - 1$ labeled examples $(X_1, Y_1), \dots, (X_{n-1}, Y_{n-1})$ from a sample of size
$n + 1$ when $1 \le n$. -/
def trainPrefixPred {n : ℕ} (hn : 1 ≤ n) (D : Fin (n + 1) → X × Y) : Fin (n - 1) → X × Y :=
  fun i ↦ D ⟨i.1, by omega⟩
theorem trainPrefixPred_def {n : ℕ} (hn : 1 ≤ n) (D : Fin (n + 1) → X × Y) :
    trainPrefixPred hn D = fun i ↦ D ⟨i.1, by omega⟩ := rfl
end StabilityPrefix

section Stability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint product distribution over $n + 1$ i.i.d. points from $P$ and
$\xi \sim \mathrm{Unif}[0, 1]$. -/
noncomputable def stabMeasure (P : Measure (X × Y)) (n : ℕ) :
    Measure ((Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) :=
  (Measure.pi (fun _ : Fin (n + 1) ↦ P)).prod unitUniform
theorem stabMeasure_def (P : Measure (X × Y)) (n : ℕ) :
    stabMeasure P n = (Measure.pi (fun _ : Fin (n + 1) ↦ P)).prod unitUniform := rfl
instance instIsProbabilityMeasureStabMeasure (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (n : ℕ) : IsProbabilityMeasure (stabMeasure P n) :=
  inferInstanceAs (IsProbabilityMeasure ((Measure.pi (fun _ : Fin (n + 1) ↦ P)).prod unitUniform))

/-- Leave-one-out prediction perturbation $|\hat{f}_n(X_{n+1}) - \hat{f}_{n-1}(X_{n+1})|$ at test
feature $X_{n+1}$ with shared random seed $\xi$. -/
def predDiff (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n)
    (ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) : ℝ :=
  |A.run n (trainPrefixN n ω.1) ω.2 (ω.1 (Fin.last n)).1 -
    A.run (n - 1) (trainPrefixPred hn ω.1) ω.2 (ω.1 (Fin.last n)).1|
theorem predDiff_def (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n)
    (ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) :
    predDiff A hn ω = |A.run n (trainPrefixN n ω.1) ω.2 (ω.1 (Fin.last n)).1 -
        A.run (n - 1) (trainPrefixPred hn ω.1) ω.2 (ω.1 (Fin.last n)).1| := rfl

/-- Joint measurability of `predDiff A hn` in the $(n + 1)$-sample and random seed. -/
theorem measurable_predDiff (A : Algorithm X Y) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (predDiff A hn) := by
  have hx : Measurable (fun ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦
      (ω.1 (Fin.last n)).1) :=
    measurable_fst.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)
  have h1 := (Measurable.of_eval fun i : Fin n ↦
    (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk (measurable_snd.prodMk hx)
  have h2 := (Measurable.of_eval fun i : Fin (n - 1) ↦
    (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n + 1))).comp measurable_fst).prodMk
    (measurable_snd.prodMk hx)
  exact measurable_of_eq
    (((A.measurable_run n).comp h1).sub ((A.measurable_run (n - 1)).comp h2)).norm
    fun ω ↦ Real.norm_eq_abs _

/-- Instability probability
$\delta^*_\epsilon = \mathbb{P}\{|\hat{f}_n(X_{n+1}) - \hat{f}_{n-1}(X_{n+1})| > \epsilon\}$. -/
noncomputable def instabilityProb (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ}
    (hn : 1 ≤ n) (ε : ℝ) : ℝ := (stabMeasure P n).real {ω | ε < predDiff A hn ω}
theorem instabilityProb_def (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ}
    (hn : 1 ≤ n) (ε : ℝ) :
    instabilityProb A P hn ε = (stabMeasure P n).real {ω | ε < predDiff A hn ω} := rfl
theorem instabilityProb_nonneg (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ}
    (hn : 1 ≤ n) (ε : ℝ) : 0 ≤ instabilityProb A P hn ε := measureReal_nonneg
theorem instabilityProb_le_one (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) : instabilityProb A P hn ε ≤ 1 :=
  probMeasure_measureReal_le_one _

/-- Complement identity $1 - \delta^*_\epsilon = \mathbb{P}\{|\hat{f}_n(X_{n+1}) -
\hat{f}_{n-1}(X_{n+1})| \le \epsilon\}$. -/
theorem one_sub_instabilityProb_eq (A : Algorithm X Y) (P : Measure (X × Y))
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    1 - instabilityProb A P hn ε = (stabMeasure P n).real {ω | predDiff A hn ω ≤ ε} := by
  have hs : MeasurableSet {ω | ε < predDiff A hn ω} :=
    measurableSet_lt measurable_const (measurable_predDiff A hn)
  rw [instabilityProb_def, ← probReal_compl_eq_one_sub hs]
  congr 1; ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

/-- Seed-conditional instability probability
$f(\xi) = \mathbb{P}\{|\mathcal{A}(\mathcal{D}_n; \xi)(X_{n+1}) -
\mathcal{A}(\mathcal{D}_{n-1}; \xi)(X_{n+1})| > \epsilon \mid \xi\}$. -/
noncomputable def condInstabilityProb (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ}
    (hn : 1 ≤ n) (ε : ℝ) (ξ : Set.Icc (0 : ℝ) 1) : ℝ :=
  (Measure.pi (fun _ : Fin (n + 1) ↦ P)).real {D | ε < predDiff A hn (D, ξ)}
theorem condInstabilityProb_def (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ}
    (hn : 1 ≤ n) (ε : ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    condInstabilityProb A P hn ε ξ =
      (Measure.pi (fun _ : Fin (n + 1) ↦ P)).real {D | ε < predDiff A hn (D, ξ)} := rfl
theorem measurable_condInstabilityProb (A : Algorithm X Y) (P : Measure (X × Y)) [SigmaFinite P]
    {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) : Measurable (condInstabilityProb A P hn ε) :=
  (measurable_measure_prodMk_right
    (measurableSet_lt measurable_const (measurable_predDiff A hn))).ennreal_toReal
theorem condInstabilityProb_mem_Icc (A : Algorithm X Y) (P : Measure (X × Y))
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    condInstabilityProb A P hn ε ξ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, probMeasure_measureReal_le_one _⟩

/-- Fubini identity $\int_{[0, 1]} f(\xi)\,d\mathrm{Unif}(\xi) = \delta^*_\epsilon$. -/
theorem integral_condInstabilityProb_eq_instabilityProb (A : Algorithm X Y) (P : Measure (X × Y))
    [IsFiniteMeasure P] {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    ∫ ξ, condInstabilityProb A P hn ε ξ ∂unitUniform = instabilityProb A P hn ε := by
  let μD := Measure.pi (fun _ : Fin (n + 1) ↦ P)
  let s : Set ((Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) := {ω | ε < predDiff A hn ω}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_predDiff A hn)
  rw [integral_eq_lintegral_of_nonneg_ae (f := condInstabilityProb A P hn ε)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (measurable_condInstabilityProb A P hn ε).aestronglyMeasurable]
  have hcongr : (fun ξ ↦ ENNReal.ofReal (condInstabilityProb A P hn ε ξ)) =
      fun ξ ↦ μD ((fun D ↦ (D, ξ)) ⁻¹' s) := by
    ext ξ; rw [condInstabilityProb_def, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top μD _)]; rfl
  rw [hcongr, ← Measure.prod_apply_symm hs, instabilityProb_def, Measure.real_def, stabMeasure_def]

/-- $(\mathcal{A}, P, n)$ is $(\epsilon, \delta)$-algorithmically stable if $\mathcal{A}$ is
symmetric and $\delta^*_\epsilon \le \delta$. -/
def IsAlgStable (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ} (hn : 1 ≤ n) (ε δ : ℝ) : Prop :=
  A.IsSymmetric ∧ instabilityProb A P hn ε ≤ δ
theorem isAlgStable_def (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ} (hn : 1 ≤ n)
    (ε δ : ℝ) : IsAlgStable A P hn ε δ = (A.IsSymmetric ∧ instabilityProb A P hn ε ≤ δ) := rfl
@[simp, grind =] theorem isAlgStable_iff (A : Algorithm X Y) (P : Measure (X × Y)) {n : ℕ}
    (hn : 1 ≤ n) (ε δ : ℝ) :
    IsAlgStable A P hn ε δ ↔ A.IsSymmetric ∧ instabilityProb A P hn ε ≤ δ := Iff.rfl
end Stability

/-! ### 4. Computationally Constrained Black-Box Tests -/

section BlackBoxTests

/-- Space $\mathfrak{D}_\ell = \bigcup_{m \ge 0} (\mathcal{X} \times \mathcal{Y})^m$ of finite
labeled datasets. -/
abbrev LabeledDataset (X Y : Type*) := Σ m : ℕ, Fin m → X × Y

/-- Space $\mathfrak{D}_u = \bigcup_{m \ge 0} \mathcal{X}^m$ of finite unlabeled datasets. -/
abbrev UnlabeledDataset (X : Type*) := Σ m : ℕ, Fin m → X

/-- Sample space of inputs available to a randomized black-box test: labeled dataset
$\mathcal{D}_\ell$ of size $N_\ell$, unlabeled dataset $\mathcal{D}_u$ of size $N_u$, final
decision seed $\zeta \in [0, 1]$, and stage seeds $(\zeta^{(r)})_{r \ge 0}$. -/
abbrev TestSample (X Y : Type*) (N_ℓ N_u : ℕ) :=
  (Fin N_ℓ → X × Y) × (Fin N_u → X) × Set.Icc (0 : ℝ) 1 × (ℕ → Set.Icc (0 : ℝ) 1)

/-- Transcript of the first `r` completed training queries in a transparent-model black-box test. -/
@[ext] structure QueryLog (X Y : Type*) (r : ℕ) where
  /-- Labeled training datasets queried in the first `r` rounds. -/
  data : Fin r → LabeledDataset X Y
  /-- Transparent fitted models returned in the first `r` rounds. -/
  model : Fin r → (X → ℝ)
  /-- Algorithm random seeds supplied in the first `r` rounds. -/
  seed : Fin r → Set.Icc (0 : ℝ) 1

namespace QueryLog

variable {X Y : Type*}

/-- Empty query log prior to round `0`. -/
def empty : QueryLog X Y 0 where data := Fin.elim0; model := Fin.elim0; seed := Fin.elim0

/-- Append one completed training query `(D, f, ξ)` to a query log of length `r`. -/
def snoc {r : ℕ} (log : QueryLog X Y r) (D : LabeledDataset X Y) (f : X → ℝ)
    (ξ : Set.Icc (0 : ℝ) 1) : QueryLog X Y (r + 1) where
  data := Fin.snoc log.data D; model := Fin.snoc log.model f; seed := Fin.snoc log.seed ξ

/-- Total number of training data points queried across all `r` rounds in `log`. -/
def budgetUsed {r : ℕ} (log : QueryLog X Y r) : ℕ := ∑ s : Fin r, (log.data s).1

section Simp
variable {r : ℕ} (log : QueryLog X Y r) (D : LabeledDataset X Y) (f : X → ℝ)
  (ξ : Set.Icc (0 : ℝ) 1) (i : Fin r)
@[simp] theorem budgetUsed_empty : (empty (X := X) (Y := Y)).budgetUsed = 0 := by simp [budgetUsed]
@[simp] theorem budgetUsed_snoc : (log.snoc D f ξ).budgetUsed = log.budgetUsed + D.1 := by
  simp [budgetUsed, snoc, Fin.sum_univ_castSucc]
@[simp] theorem snoc_data_castSucc : (log.snoc D f ξ).data i.castSucc = log.data i := by simp [snoc]
@[simp] theorem snoc_data_last : (log.snoc D f ξ).data (Fin.last r) = D := by simp [snoc]
@[simp] theorem snoc_model_castSucc : (log.snoc D f ξ).model i.castSucc = log.model i := by
  simp [snoc]
@[simp] theorem snoc_model_last : (log.snoc D f ξ).model (Fin.last r) = f := by simp [snoc]
@[simp] theorem snoc_seed_castSucc : (log.snoc D f ξ).seed i.castSucc = log.seed i := by simp [snoc]
@[simp] theorem snoc_seed_last : (log.snoc D f ξ).seed (Fin.last r) = ξ := by simp [snoc]
end Simp
end QueryLog

/-- Stagewise query rule for a transparent-model black-box test. -/
abbrev StepRule (X Y : Type*) :=
  ∀ {N_ℓ N_u : ℕ} (r : ℕ), TestSample X Y N_ℓ N_u → QueryLog X Y r →
    Option (LabeledDataset X Y × Set.Icc (0 : ℝ) 1)

/-- Stopping decision rule for a transparent-model black-box test. -/
abbrev DecideRule (X Y : Type*) :=
  ∀ {N_ℓ N_u : ℕ} (r : ℕ), TestSample X Y N_ℓ N_u → QueryLog X Y r → Bool

/-- Primitive-recursive execution trace of an adaptive black-box test up to stage `r`. Round `r`
is accepted iff `step` proposes `some (D_r, ξ_r)` and `log.budgetUsed + D_r.1 ≤ B_train`. -/
noncomputable def stepTrace {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (B_train : ℝ)
    (step : StepRule X Y) (decide : DecideRule X Y) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : (r : ℕ) → QueryLog X Y r ⊕ Bool
  | 0 => Sum.inl QueryLog.empty
  | r + 1 => match stepTrace B_train step decide A ω r with
    | Sum.inr b => Sum.inr b
    | Sum.inl log => match step r ω log with
      | some (D, ξ) => if (log.budgetUsed + D.1 : ℝ) ≤ B_train then
          Sum.inl (log.snoc D (A.run D.1 D.2 ξ) ξ)
        else Sum.inr (decide r ω log)
      | none => Sum.inr (decide r ω log)
@[simp] theorem stepTrace_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (B_train : ℝ)
    (step : StepRule X Y) (decide : DecideRule X Y) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    stepTrace B_train step decide A ω 0 = Sum.inl QueryLog.empty := rfl
theorem stepTrace_succ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (B_train : ℝ)
    (step : StepRule X Y) (decide : DecideRule X Y) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (r : ℕ) :
    stepTrace B_train step decide A ω (r + 1) = match stepTrace B_train step decide A ω r with
      | Sum.inr b => Sum.inr b
      | Sum.inl log => match step r ω log with
        | some (D, ξ) => if (log.budgetUsed + D.1 : ℝ) ≤ B_train then
            Sum.inl (log.snoc D (A.run D.1 D.2 ξ) ξ) else Sum.inr (decide r ω log)
        | none => Sum.inr (decide r ω log) := rfl

/-- Any active query log produced along `stepTrace` respects the training budget `B_train`. -/
theorem stepTrace_budgetUsed_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) {step : StepRule X Y} {decide : DecideRule X Y}
    {A : Algorithm X Y} {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u} {r : ℕ}
    {log : QueryLog X Y r} (h : stepTrace B_train step decide A ω r = Sum.inl log) :
    (log.budgetUsed : ℝ) ≤ B_train := by
  induction r with
  | zero => rw [stepTrace_zero] at h; cases h; simpa using hB
  | succ r ih =>
    rw [stepTrace_succ] at h
    cases hprev : stepTrace B_train step decide A ω r with
    | inr _ => simp [hprev] at h
    | inl log' =>
      simp only [hprev] at h; cases hstep : step r ω log' with
      | none => simp [hstep] at h
      | some p => rcases p with ⟨D, ξ⟩; simp only [hstep] at h; split_ifs at h with hle
                  cases h; simpa [QueryLog.budgetUsed_snoc] using hle

/-- If two algorithms `A` and `A'` agree on every within-budget query proposed during the first
`r` stages of `stepTrace`, then their `r`-stage traces are identical. -/
theorem stepTrace_congr_of_agree {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} {step : StepRule X Y} {decide : DecideRule X Y}
    {A A' : Algorithm X Y} {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u} {r : ℕ}
    (hagree : ∀ k < r, ∀ (log : QueryLog X Y k) D ξ,
      stepTrace B_train step decide A ω k = Sum.inl log → step k ω log = some (D, ξ) →
      (log.budgetUsed + D.1 : ℝ) ≤ B_train → A'.run D.1 D.2 ξ = A.run D.1 D.2 ξ) :
    stepTrace B_train step decide A' ω r = stepTrace B_train step decide A ω r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [stepTrace_succ, stepTrace_succ, ih fun k hk ↦ hagree k (Nat.lt_succ_of_lt hk)]
    cases hprev : stepTrace B_train step decide A ω r with
    | inr b => rfl
    | inl log =>
      dsimp only; cases hstep : step r ω log with
      | none => rfl
      | some p => rcases p with ⟨D, ξ⟩; dsimp only; split_ifs with hle
                  · rw [hagree r (Nat.lt_succ_self r) log D ξ hprev hstep hle]
                  · rfl

/-- A transparent-model black-box test under computational training budget $B_{\mathrm{train}}$,
adapted to `TestSample` inputs via a stagewise query rule `step` and stopping decision rule
`decide` that terminate in finitely many rounds and induce measurable stopping times, queries,
and binary outputs. -/
structure BlackBoxTest (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (B_train : ℝ) where
  /-- Stagewise rule proposing the next labeled training dataset and seed, or stopping. -/
  step : StepRule X Y
  /-- Stopping decision rule returning the binary test output from the accumulated query log. -/
  decide : DecideRule X Y
  /-- Finite-round termination guarantee for every algorithm and test sample. -/
  terminates : ∀ {N_ℓ N_u : ℕ} (A : Algorithm X Y) (ω : TestSample X Y N_ℓ N_u),
    ∃ r : ℕ, (stepTrace B_train step decide A ω r).isRight
  /-- Measurability of the stopping round count `r̂` in the test sample. -/
  measurable_roundCount : ∀ {N_ℓ N_u : ℕ} (A : Algorithm X Y),
    Measurable fun ω : TestSample X Y N_ℓ N_u ↦ Nat.find (terminates A ω) - 1
  /-- Measurability of the stage-`r` training query in the test sample. -/
  measurable_queryAt : ∀ {N_ℓ N_u : ℕ} (A : Algorithm X Y) (r : ℕ),
    Measurable fun ω : TestSample X Y N_ℓ N_u ↦
      match stepTrace B_train step decide A ω (r + 1) with
      | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
      | Sum.inr _ => none
  /-- Measurability of the final binary decision output in the test sample. -/
  measurable_output : ∀ {N_ℓ N_u : ℕ} (A : Algorithm X Y),
    Measurable fun ω : TestSample X Y N_ℓ N_u ↦
      sumBool (stepTrace B_train step decide A ω (Nat.find (terminates A ω)))

namespace BlackBoxTest

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {B_train : ℝ}

/-- Total number of completed training rounds $\hat{r}$ executed before stopping. -/
noncomputable def roundCount (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : ℕ := Nat.find (T.terminates A ω) - 1
theorem roundCount_def (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.roundCount A ω = Nat.find (T.terminates A ω) - 1 := rfl

/-- Labeled dataset and seed queried in round `r` (0-indexed), or `none` if stopped. -/
noncomputable def queryAt (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    Option (LabeledDataset X Y × Set.Icc (0 : ℝ) 1) :=
  match stepTrace B_train T.step T.decide A ω (r + 1) with
  | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
  | Sum.inr _ => none
theorem queryAt_def (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.queryAt A r ω = match stepTrace B_train T.step T.decide A ω (r + 1) with
      | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
      | Sum.inr _ => none := rfl

/-- Final binary decision $\hat{T}(\mathcal{A}, \mathcal{D}_\ell, \mathcal{D}_u) \in \{0, 1\}$
returned upon termination. -/
noncomputable def output (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : Bool :=
  sumBool (stepTrace B_train T.step T.decide A ω (Nat.find (T.terminates A ω)))
theorem output_def (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.output A ω =
      sumBool (stepTrace B_train T.step T.decide A ω (Nat.find (T.terminates A ω))) := rfl
theorem measurable_roundCount' (T : BlackBoxTest X Y B_train) {N_ℓ N_u : ℕ} (A : Algorithm X Y) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.roundCount A ω) := T.measurable_roundCount A
theorem measurable_queryAt' (T : BlackBoxTest X Y B_train) {N_ℓ N_u : ℕ} (A : Algorithm X Y)
    (r : ℕ) : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.queryAt A r ω) :=
  T.measurable_queryAt A r
theorem measurable_output' (T : BlackBoxTest X Y B_train) {N_ℓ N_u : ℕ} (A : Algorithm X Y) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.output A ω) := T.measurable_output A
private theorem roundCount_add_one (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.roundCount A ω + 1 = Nat.find (T.terminates A ω) :=
  trace_roundCount_add_one ⟨QueryLog.empty, rfl⟩ (T.terminates A ω)
private theorem stepTrace_eq_inl_of_le_roundCount (T : BlackBoxTest X Y B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {k : ℕ} (hk : k ≤ T.roundCount A ω) :
    ∃ log : QueryLog X Y k, stepTrace B_train T.step T.decide A ω k = Sum.inl log :=
  trace_eq_inl_of_lt_find (T.terminates A ω) (by have := T.roundCount_add_one A ω; omega)

/-- Every round `r < T.roundCount A ω` executes an active training query `some (D, ξ)`. -/
theorem queryAt_eq_some_of_lt_roundCount (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) {r : ℕ} (hr : r < T.roundCount A ω) :
    ∃ D ξ, T.queryAt A r ω = some (D, ξ) := by
  obtain ⟨log, hlog⟩ := T.stepTrace_eq_inl_of_le_roundCount A ω (Nat.succ_le_of_lt hr)
  exact ⟨log.data (Fin.last r), log.seed (Fin.last r), by rw [queryAt_def, hlog]⟩
private theorem queryAt_eq_of_stepTrace_inl (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) {k : ℕ} (hk : k ≤ T.roundCount A ω)
    {log : QueryLog X Y k} (hlog : stepTrace B_train T.step T.decide A ω k = Sum.inl log)
    (j : Fin k) : T.queryAt A j.1 ω = some (log.data j, log.seed j) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [stepTrace_succ] at hlog
    cases hprev : stepTrace B_train T.step T.decide A ω k with
    | inr _ => simp [hprev] at hlog
    | inl log' =>
      simp only [hprev] at hlog; cases hstep : T.step k ω log' with
      | none => simp [hstep] at hlog
      | some p =>
        rcases p with ⟨D, ξ⟩; simp only [hstep] at hlog; split_ifs at hlog with hle; cases hlog
        refine Fin.lastCases ?_ (fun i ↦ by simpa using ih (Nat.le_of_succ_le hk) hprev i) j
        simp [queryAt_def, stepTrace_succ, hprev, hstep, ite_eq_left hle]

/-- The sum of training dataset sizes queried over any subset of active rounds is at most
`B_train`. -/
theorem sum_query_size_le_budget (T : BlackBoxTest X Y B_train) (hB : 0 ≤ B_train)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r < T.roundCount A ω) :
    ∑ r ∈ S, (match T.queryAt A r ω with | some (D, _) => (D.1 : ℝ) | none => 0) ≤ B_train := by
  obtain ⟨log, hlog⟩ := T.stepTrace_eq_inl_of_le_roundCount A ω le_rfl
  refine (sum_le_of_lt_bound (fun j ↦ ((log.data j).1 : ℝ)) (fun r ↦ ?_) (fun j ↦ ?_) hS).trans ?_
  · cases T.queryAt A r ω with | none => exact le_rfl | some p => exact Nat.cast_nonneg p.1.1
  · rw [T.queryAt_eq_of_stepTrace_inl A ω le_rfl hlog j]
  · rw [← Nat.cast_sum]; exact stepTrace_budgetUsed_le hB hlog

/-- If `A'` agrees with `A` on every within-budget query issued by `T` on sample `ω`, then `T`
executes the same number of rounds, issues the exact same queries, and produces the same binary
output on `A'` and `A`. -/
theorem output_congr_of_agree (T : BlackBoxTest X Y B_train) {A A' : Algorithm X Y}
    {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u}
    (hagree : ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → (D.1 : ℝ) ≤ B_train →
      A'.run D.1 D.2 ξ = A.run D.1 D.2 ξ) :
    T.roundCount A' ω = T.roundCount A ω ∧
      (∀ r < T.roundCount A ω, T.queryAt A' r ω = T.queryAt A r ω) ∧
      T.output A' ω = T.output A ω := by
  have htrace : ∀ m ≤ Nat.find (T.terminates A ω),
      stepTrace B_train T.step T.decide A' ω m = stepTrace B_train T.step T.decide A ω m := by
    intro m hm; refine stepTrace_congr_of_agree fun k hk log D ξ htr hstep hle ↦ ?_
    have hst : stepTrace B_train T.step T.decide A ω (k + 1) =
        Sum.inl (log.snoc D (A.run D.1 D.2 ξ) ξ) := by
      rw [stepTrace_succ, htr]; simp [hstep, ite_eq_left hle]
    have hD : (D.1 : ℝ) ≤ B_train := by
      have : (0 : ℝ) ≤ log.budgetUsed := Nat.cast_nonneg _; linarith
    exact hagree k (by
      rw [roundCount_def]
      exact trace_lt_roundCount_of_inl (T.terminates A ω) (log.snoc D (A.run D.1 D.2 ξ) ξ)
        (lt_of_lt_of_le hk hm) hst) D ξ (by rw [queryAt_def, hst]; simp) hD
  obtain ⟨hrc, hq, hout⟩ :=
    trace_congr_summary (T.terminates A ω) (T.terminates A' ω) ⟨QueryLog.empty, rfl⟩ htrace
  exact ⟨hrc, fun r hr ↦ by rw [queryAt_def, queryAt_def, hq r hr], hout⟩
end BlackBoxTest

/-- Joint product distribution over $\mathcal{D}_\ell \sim P^{N_\ell}$,
$\mathcal{D}_u \sim P_X^{N_u}$, $\zeta \sim \mathrm{Unif}[0, 1]$, and
$(\zeta^{(r)})_{r \ge 0} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}[0, 1]$. -/
noncomputable def testMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) : Measure (TestSample X Y N_ℓ N_u) :=
  (Measure.pi (fun _ : Fin N_ℓ ↦ P)).prod ((Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)).prod
      (unitUniform.prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniform))))
theorem testMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) :
    testMeasure P N_ℓ N_u = (Measure.pi (fun _ : Fin N_ℓ ↦ P)).prod
        ((Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)).prod
          (unitUniform.prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniform)))) := rfl
instance instIsProbabilityMeasureTestMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure (X × Y)) [IsProbabilityMeasure P] (N_ℓ N_u : ℕ) :
    IsProbabilityMeasure (testMeasure P N_ℓ N_u) :=
  inferInstanceAs (IsProbabilityMeasure ((Measure.pi (fun _ : Fin N_ℓ ↦ P)).prod
      ((Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)).prod
        (unitUniform.prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniform))))))

/-- Rejection probability
$\mathbb{P}_P\{\hat{T}(\mathcal{A}, \mathcal{D}_\ell, \mathcal{D}_u) = 1\}$. -/
noncomputable def testPower {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) : ℝ :=
  (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true}
theorem testPower_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u = (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true} := rfl
theorem testPower_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) : 0 ≤ testPower T A P N_ℓ N_u := measureReal_nonneg
theorem testPower_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤ 1 := probMeasure_measureReal_le_one _

/-- Assumption-free validity at level $\alpha$: for every probability measure $P$, every
symmetric algorithm $\mathcal{A}$ not $(\epsilon, \delta)$-stable on $(P, n)$, and all
$N_\ell, N_u \ge 0$, the rejection probability is at most $\alpha$. -/
def IsAssumpFreeValid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (n : ℕ) (hn : 1 ≤ n) (ε δ α : ℝ) : Prop :=
  ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y),
    A.IsSymmetric → ¬ IsAlgStable A P hn ε δ → ∀ N_ℓ N_u : ℕ, testPower T A P N_ℓ N_u ≤ α
theorem isAssumpFreeValid_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (n : ℕ) (hn : 1 ≤ n) (ε δ α : ℝ) :
    IsAssumpFreeValid T n hn ε δ α = (∀ (P : Measure (X × Y)) [IsProbabilityMeasure P]
      (A : Algorithm X Y), A.IsSymmetric → ¬ IsAlgStable A P hn ε δ →
      ∀ N_ℓ N_u : ℕ, testPower T A P N_ℓ N_u ≤ α) := rfl
@[simp, grind =] theorem isAssumpFreeValid_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train) (n : ℕ) (hn : 1 ≤ n)
    (ε δ α : ℝ) : IsAssumpFreeValid T n hn ε δ α ↔
      ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y), A.IsSymmetric →
        ¬ IsAlgStable A P hn ε δ → ∀ N_ℓ N_u : ℕ, testPower T A P N_ℓ N_u ≤ α := Iff.rfl

/-- Assumption-free validity restricted to symmetric deterministic algorithms at level $\alpha$. -/
def IsAssumpFreeValidDeter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (n : ℕ) (hn : 1 ≤ n) (ε δ α : ℝ) : Prop :=
  ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y),
    A.IsSymmetric → A.IsDeterministic → ¬ IsAlgStable A P hn ε δ →
      ∀ N_ℓ N_u : ℕ, testPower T A P N_ℓ N_u ≤ α
theorem isAssumpFreeValidDeter_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (n : ℕ) (hn : 1 ≤ n) (ε δ α : ℝ) :
    IsAssumpFreeValidDeter T n hn ε δ α = (∀ (P : Measure (X × Y)) [IsProbabilityMeasure P]
      (A : Algorithm X Y), A.IsSymmetric → A.IsDeterministic → ¬ IsAlgStable A P hn ε δ →
      ∀ N_ℓ N_u : ℕ, testPower T A P N_ℓ N_u ≤ α) := rfl
@[simp, grind =] theorem isAssumpFreeValidDeter_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train) (n : ℕ) (hn : 1 ≤ n)
    (ε δ α : ℝ) : IsAssumpFreeValidDeter T n hn ε δ α ↔
      ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y), A.IsSymmetric →
        A.IsDeterministic → ¬ IsAlgStable A P hn ε δ →
        ∀ N_ℓ N_u : ℕ, testPower T A P N_ℓ N_u ≤ α := Iff.rfl

/-- Assumption-free validity over symmetric algorithms implies deterministic validity. -/
theorem IsAssumpFreeValid.isAssumpFreeValidDeter {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} {T : BlackBoxTest X Y B_train} {n : ℕ} {hn : 1 ≤ n}
    {ε δ α : ℝ} (hT : IsAssumpFreeValid T n hn ε δ α) : IsAssumpFreeValidDeter T n hn ε δ α :=
  fun P _ A hsym _ huns N_ℓ N_u ↦ hT P A hsym huns N_ℓ N_u
end BlackBoxTests

/-! ### 5. Cardinality Ratio and Extended-Real Bound Helpers -/

section Helpers

/-- Ratio $B / |S|$ of a real budget $B$ to the cardinality of type $S$, defined to be $0$
when $S$ is infinite. -/
noncomputable def cardRatio (B : ℝ) (S : Type*) : ℝ :=
  @dite ℝ (Finite S) (Classical.propDecidable (Finite S))
    (fun _ ↦ B / (@Nat.card S : ℝ)) (fun _ ↦ 0)
theorem cardRatio_def (B : ℝ) (S : Type*) :
    cardRatio B S = @dite ℝ (Finite S) (Classical.propDecidable (Finite S))
      (fun _ ↦ B / (@Nat.card S : ℝ)) (fun _ ↦ 0) := rfl
theorem cardRatio_of_infinite (B : ℝ) (S : Type*) [Infinite S] : cardRatio B S = 0 :=
  dite_eq_right (@not_finite S _)
theorem cardRatio_of_finite (B : ℝ) (S : Type*) [Finite S] :
    cardRatio B S = B / (Nat.card S : ℝ) := dite_eq_left ‹Finite S›
theorem cardRatio_nonneg {B : ℝ} (hB : 0 ≤ B) (S : Type*) : 0 ≤ cardRatio B S := by
  rw [cardRatio_def]; split_ifs with h
  · exact div_nonneg hB (Nat.cast_nonneg _)
  · exact le_rfl

/-- Extended-real quotient `ENNReal.ofReal num / ENNReal.ofReal den`, evaluating to `⊤` when
`num > 0` and `den ≤ 0`. -/
noncomputable def ennrealDivOrTop (num den : ℝ) : ℝ≥0∞ := ENNReal.ofReal num / ENNReal.ofReal den
theorem ennrealDivOrTop_def (num den : ℝ) :
    ennrealDivOrTop num den = ENNReal.ofReal num / ENNReal.ofReal den := rfl
theorem ennrealDivOrTop_eq_ofReal_div {num den : ℝ} (hden : 0 < den) :
    ennrealDivOrTop num den = ENNReal.ofReal (num / den) :=
  (ENNReal.ofReal_div_of_pos hden).symm
theorem ennrealDivOrTop_eq_top {num den : ℝ} (hnum : 0 < num) (hden : den ≤ 0) :
    ennrealDivOrTop num den = ⊤ := by
  rw [ennrealDivOrTop_def, ENNReal.ofReal_of_nonpos hden,
    ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hnum)]
end Helpers

/-! ### 6. Execution Avoidance Events -/

section AvoidanceEvents

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {B_train : ℝ}

/-- Response-avoiding event $\mathcal{E}_y$: no training dataset queried during execution of $T$
contains label $y \in \mathcal{Y}$. -/
def eventAvoidY (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (y : Y) : Prop :=
  ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → ∀ i : Fin D.1, (D.2 i).2 ≠ y

theorem eventAvoidY_def (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (y : Y) :
    eventAvoidY T A ω y = (∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      ∀ i : Fin D.1, (D.2 i).2 ≠ y) := by rfl

@[simp, grind =] theorem eventAvoidY_iff (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (y : Y) :
    eventAvoidY T A ω y ↔ ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      ∀ i : Fin D.1, (D.2 i).2 ≠ y := by rfl

/-- Feature-avoiding event $\mathcal{E}_x$: no training dataset queried during execution of $T$
contains feature $x \in \mathcal{X}$. -/
def eventAvoidX (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (x : X) : Prop :=
  ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → ∀ i : Fin D.1, (D.2 i).1 ≠ x

theorem eventAvoidX_def (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (x : X) :
    eventAvoidX T A ω x = (∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      ∀ i : Fin D.1, (D.2 i).1 ≠ x) := by rfl

@[simp, grind =] theorem eventAvoidX_iff (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (x : X) :
    eventAvoidX T A ω x ↔ ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      ∀ i : Fin D.1, (D.2 i).1 ≠ x := by rfl

/-- Seed-region-avoiding event $\mathcal{E}_R$: every size-$n$ training query issued by $T$ uses a
seed $\xi^{(r)} \notin R$. -/
def eventAvoidSeed (T : BlackBoxTest X Y B_train) (A : Algorithm X Y) (n : ℕ)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (R : Set (Set.Icc (0 : ℝ) 1)) : Prop :=
  ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → D.1 = n → ξ ∉ R

theorem eventAvoidSeed_def (T : BlackBoxTest X Y B_train) (A : Algorithm X Y) (n : ℕ)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (R : Set (Set.Icc (0 : ℝ) 1)) :
    eventAvoidSeed T A n ω R = (∀ r < T.roundCount A ω, ∀ D ξ,
      T.queryAt A r ω = some (D, ξ) → D.1 = n → ξ ∉ R) := by rfl

@[simp, grind =] theorem eventAvoidSeed_iff (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (n : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (R : Set (Set.Icc (0 : ℝ) 1)) :
    eventAvoidSeed T A n ω R ↔ ∀ r < T.roundCount A ω, ∀ D ξ,
      T.queryAt A r ω = some (D, ξ) → D.1 = n → ξ ∉ R := by rfl

end AvoidanceEvents
end Papers.arxiv_2405_15107

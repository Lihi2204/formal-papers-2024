module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.ModularSpace

/-!
# Preliminaries on Modular Spaces and Symmetric Linearly Closed Domains

Formalization of Section 1 of Baza, Rossafi, and Mouniane (`arXiv:2410.09082`), recording the
properties of modular convergence (`Proposition 1` and `Remark 1`) on canonical `NormedSpace`
modular carriers and introducing the domain closure predicate `IsSymmetricLinearClosed` for
non-empty subsets `E ⊆ X` closed under negation, addition, subtraction, and `𝕜`-scalar action.

## Main declarations

* `Papers.arxiv_2410_09082.proposition_one_add_const`,
  `Papers.arxiv_2410_09082.proposition_one_convex_comb`: translation and sub-convex combination
  stability of modular convergence (Section 1, Proposition 1).
* `Papers.arxiv_2410_09082.remark_one_monotone_smul`,
  `Papers.arxiv_2410_09082.remark_one_convex_smul_le`,
  `Papers.arxiv_2410_09082.remark_one_convex_sum_le`,
  `Papers.arxiv_2410_09082.remark_one_tendsto_smul`,
  `Papers.arxiv_2410_09082.remark_one_delta_lower_bound`: radial monotonicity, convex
  sub-homogeneity, finite convex combination inequality, unit-scalar convergence stability, and
  the `Δ_s` lower bound `s ≤ τ` (Section 1, Remark 1).
* `Papers.arxiv_2410_09082.IsSymmetricLinearClosed`: predicate for non-empty subsets `E ⊆ X`
  symmetric with respect to `0` and closed under `x + y`, `x - y`, and `k • x` (`k ∈ 𝕜`),
  with zero, integer-multiple, finite-sum, and `Set.univ` API.

## Source correspondence

* `Paper_HyperStability_of_some_Eq_Mod_Spa.tex` (`arXiv:2410.09082`):
  - `\label{Definition1.1}` (lines 127–141): represented via `NormedSpace.IsModular`,
    `NormedSpace.IsConvexModular`, `NormedSpace.modularSubmodule`, and
    `NormedSpace.HasDeltaCondition`.
  - Definition 2 (lines 142–152): represented via `NormedSpace.ModularTendsto`,
    `NormedSpace.IsModularCauchy`, and `NormedSpace.IsModularComplete`.
  - Proposition 1 (lines 153–159): `proposition_one_add_const`, `proposition_one_convex_comb`.
  - Remark 1 (lines 161–175): `remark_one_monotone_smul`, `remark_one_convex_smul_le`,
    `remark_one_convex_sum_le`, `remark_one_tendsto_smul`, `remark_one_delta_lower_bound`.
  - Domain hypothesis on `E ⊆ X` (lines 180, 288, 418, 542): `IsSymmetricLinearClosed`.

## Formalization Notes

* In `\label{Definition1.1}` (lines 132 and 134), the source writes "if and only if
  `α + β = 1` and `α, β ≥ 0`" for the convexity inequalities; as standard in Nakano modular space
  theory (and as used in Remark 1, line 163), only the forward implication `α ≥ 0, β ≥ 0,
  α + β = 1 → ...` holds. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

/-! ### Section 1.1: Proposition 1 and Remark 1 on modular spaces -/

section ModularProperties

variable {𝕜' Y : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]

/-- Proposition 1 (first item): if `u n → l` in the `ρ`-sense and `a` is constant, then
`u n + a → l + a` in the `ρ`-sense. -/
theorem proposition_one_add_const {ρ : Y → ℝ} {u : ℕ → Y} {l : Y}
    (hu : ModularTendsto ρ u l) (a : Y) :
    ModularTendsto ρ (fun n ↦ u n + a) (l + a) :=
  hu.add_const a

/-- Proposition 1 (second item): if `u n → l₁` and `v n → l₂` in the `ρ`-sense, and `a, b ≥ 0`
satisfy `a + b ≤ 1`, then `(a : 𝕜') • u n + (b : 𝕜') • v n → (a : 𝕜') • l₁ + (b : 𝕜') • l₂`. -/
theorem proposition_one_convex_comb {ρ : Y → ℝ} (hρ : IsModular 𝕜' ρ) {u v : ℕ → Y} {l₁ l₂ : Y}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hu : ModularTendsto ρ u l₁) (hv : ModularTendsto ρ v l₂) :
    ModularTendsto ρ (fun n ↦ (a : 𝕜') • u n + (b : 𝕜') • v n)
      ((a : 𝕜') • l₁ + (b : 𝕜') • l₂) :=
  hu.convex_comb hρ ha hb hab hv

/-- Remark 1 (monotonicity): for `0 ≤ a ≤ b` and `u ∈ Y`, `ρ ((a : 𝕜') • u) ≤ ρ ((b : 𝕜') • u)`. -/
theorem remark_one_monotone_smul {ρ : Y → ℝ} (hρ : IsModular 𝕜' ρ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (u : Y) : ρ ((a : 𝕜') • u) ≤ ρ ((b : 𝕜') • u) :=
  hρ.monotone_smul ha hab u

/-- Remark 1 (convex sub-homogeneity): if `ρ` is a convex modular and `‖c‖ ≤ 1`, then
`ρ (c • u) ≤ ‖c‖ * ρ u`. -/
theorem remark_one_convex_smul_le {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {c : 𝕜'} (hc : ‖c‖ ≤ 1)
    (u : Y) : ρ (c • u) ≤ ‖c‖ * ρ u :=
  hρ.smul_le_of_norm_le_one hc u

/-- Remark 1 (finite convex combination): for nonnegative weights summing to `1`,
`ρ (∑ i ∈ s, (w i : 𝕜') • u i) ≤ ∑ i ∈ s, w i * ρ (u i)`. -/
theorem remark_one_convex_sum_le {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (u : ι → Y) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ρ (∑ i ∈ s, (w i : 𝕜') • u i) ≤ ∑ i ∈ s, w i * ρ (u i) :=
  hρ.sum_smul_le s w u hw hsum

/-- Remark 1 (scalar convergence): if `u n → l` in the `ρ`-sense and `‖c‖ ≤ 1`, then
`c • u n → c • l` in the `ρ`-sense. -/
theorem remark_one_tendsto_smul {ρ : Y → ℝ} (hρ : IsModular 𝕜' ρ) {u : ℕ → Y} {l : Y}
    {c : 𝕜'} (hc : ‖c‖ ≤ 1) (hu : ModularTendsto ρ u l) :
    ModularTendsto ρ (fun n ↦ c • u n) (c • l) :=
  hu.smul_of_norm_le_one hρ hc

/-- Remark 1 (`Δ_s` lower bound): on a nontrivial convex modular space, any `Δ_s`-constant
(`1 ≤ s`) satisfies `s ≤ τ`. -/
theorem remark_one_delta_lower_bound [Nontrivial Y] {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ)
    {s τ : ℝ} (hs : 1 ≤ s) (hΔ : HasDeltaCondition 𝕜' ρ s τ) : s ≤ τ :=
  hρ.le_tau_of_hasDeltaCondition hs hΔ

end ModularProperties

/-! ### Section 1.2: Symmetric linearly closed domain subsets -/

section Domain

variable (𝕜 : Type*) {X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Predicate asserting that `E ⊆ X` is non-empty, symmetric with respect to `0`, and closed
under addition, subtraction, and `𝕜`-scalar multiplication. -/
def IsSymmetricLinearClosed (E : Set X) : Prop :=
  E.Nonempty ∧
  (∀ x ∈ E, -x ∈ E) ∧
  (∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) ∧
  (∀ x ∈ E, ∀ y ∈ E, x - y ∈ E) ∧
  (∀ (k : 𝕜) {x : X}, x ∈ E → k • x ∈ E)

/-- Definitional unfolding of `IsSymmetricLinearClosed`. -/
theorem isSymmetricLinearClosed_def (E : Set X) :
    IsSymmetricLinearClosed 𝕜 E =
      (E.Nonempty ∧
       (∀ x ∈ E, -x ∈ E) ∧
       (∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) ∧
       (∀ x ∈ E, ∀ y ∈ E, x - y ∈ E) ∧
       (∀ (k : 𝕜) {x : X}, x ∈ E → k • x ∈ E)) :=
  rfl

@[simp, grind =] theorem isSymmetricLinearClosed_iff (E : Set X) :
    IsSymmetricLinearClosed 𝕜 E ↔
      E.Nonempty ∧
      (∀ x ∈ E, -x ∈ E) ∧
      (∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) ∧
      (∀ x ∈ E, ∀ y ∈ E, x - y ∈ E) ∧
      (∀ (k : 𝕜) {x : X}, x ∈ E → k • x ∈ E) :=
  Iff.rfl

variable {𝕜} {E : Set X}

theorem IsSymmetricLinearClosed.nonempty (hE : IsSymmetricLinearClosed 𝕜 E) : E.Nonempty := hE.1

theorem IsSymmetricLinearClosed.neg_mem (hE : IsSymmetricLinearClosed 𝕜 E) {x : X} (hx : x ∈ E) :
    -x ∈ E := hE.2.1 x hx

theorem IsSymmetricLinearClosed.add_mem (hE : IsSymmetricLinearClosed 𝕜 E) {x y : X}
    (hx : x ∈ E) (hy : y ∈ E) : x + y ∈ E := hE.2.2.1 x hx y hy

theorem IsSymmetricLinearClosed.sub_mem (hE : IsSymmetricLinearClosed 𝕜 E) {x y : X}
    (hx : x ∈ E) (hy : y ∈ E) : x - y ∈ E := hE.2.2.2.1 x hx y hy

theorem IsSymmetricLinearClosed.smul_mem (hE : IsSymmetricLinearClosed 𝕜 E) (k : 𝕜) {x : X}
    (hx : x ∈ E) : k • x ∈ E := hE.2.2.2.2 k hx

theorem IsSymmetricLinearClosed.zero_mem (hE : IsSymmetricLinearClosed 𝕜 E) : (0 : X) ∈ E := by
  obtain ⟨x, hx⟩ := hE.nonempty
  simpa using hE.sub_mem hx hx

theorem IsSymmetricLinearClosed.nsmul_mem (hE : IsSymmetricLinearClosed 𝕜 E) (n : ℕ) {x : X}
    (hx : x ∈ E) : n • x ∈ E := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜 n x]
  exact hE.smul_mem (n : 𝕜) hx

theorem IsSymmetricLinearClosed.zsmul_mem (hE : IsSymmetricLinearClosed 𝕜 E) (z : ℤ) {x : X}
    (hx : x ∈ E) : z • x ∈ E := by
  rw [← Int.cast_smul_eq_zsmul 𝕜 z x]
  exact hE.smul_mem (z : 𝕜) hx

theorem IsSymmetricLinearClosed.sum_mem (hE : IsSymmetricLinearClosed 𝕜 E) {ι : Type*}
    (s : Finset ι) {f : ι → X} (hf : ∀ i ∈ s, f i ∈ E) : (∑ i ∈ s, f i) ∈ E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hE.zero_mem]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hE.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Domain

/-- The entire space `Set.univ` is symmetric and linearly closed. -/
theorem isSymmetricLinearClosed_univ (𝕜 : Type*) {X : Type*} [Field 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : IsSymmetricLinearClosed 𝕜 (Set.univ : Set X) :=
  ⟨⟨0, Set.mem_univ 0⟩, fun _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _,
    fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩

end Papers.arxiv_2410_09082

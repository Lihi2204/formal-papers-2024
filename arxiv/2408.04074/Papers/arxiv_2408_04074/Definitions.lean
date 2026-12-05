module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Solovay reducibility implies
   S2a-reducibility", arXiv:2408.04074, https://arxiv.org/abs/2408.04074. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.SolovayReducibility

import PaperLib.Computability.Halting.Completeness
import TauCeti.Computability.RE

/-!
# Unit-Interval Computable Approximations, Solovay Reducibility, and $S_{2a}$-Reducibility

This module formalizes the $[0, 1)$-restricted definitions from Ivan Titov, *"Solovay reducibility
implies S2a-reducibility"* (`arXiv:2408.04074v1`), together with their equivalence bridges to the
unrestricted real-line `PaperLib` API in
`PaperLib.Computability.ComputableAnalysis.SolovayReducibility`:

- **Computable, left-c.e., and right-c.e. approximations on $[0, 1)$** (`IsUnitCompApprox`,
  `IsUnitComputablyApproximable`, `IsUnitLeftCompApprox`, `IsUnitLeftComputable`,
  `IsUnitRightCompApprox`, `IsUnitRightComputable`), bridges to
  `Computability.IsComputablyApproximableReal`, `Computability.IsLeftComputableReal`, and
  `Computability.IsRightComputableReal`, strict-monotonicity characterization for positive
  unit-interval left-c.e. reals, and complement duality $x \mapsto 1 - x$.
- **Unit-interval left cut and Solovay reducibility** (`unitLeftCut`,
  `UnitSolovayReducibleWith`, `UnitSolovayReducible`), positivity of constants for $\beta > 0$,
  constant monotonicity, left-cut mapping and left-limit approximation, reflexivity and
  transitivity, and bridges to `Computability.IsSolovayReducibleWith` and
  `Computability.IsSolovayReducible`.
- **Unit-interval $S_{2a}$-reducibility** (`UnitS2aReducibleWith`, `UnitS2aReducible`), constant
  nonnegativity and monotonicity, reflexivity on unit-interval c.a. reals, full equivalence with
  `Computability.IsS2aReducibleWith` and `Computability.IsS2aReducible` on $[0, 1)$, and
  non-vacuity / negative witnesses including Turing's halting ternary real.

## Main declarations

- `Papers.arxiv_2408_04074.IsUnitCompApprox`,
  `Papers.arxiv_2408_04074.IsUnitComputablyApproximable`,
  `Papers.arxiv_2408_04074.IsUnitLeftCompApprox`,
  `Papers.arxiv_2408_04074.IsUnitLeftComputable`,
  `Papers.arxiv_2408_04074.IsUnitRightCompApprox`,
  `Papers.arxiv_2408_04074.IsUnitRightComputable`,
  `Papers.arxiv_2408_04074.isUnitComputablyApproximable_iff_mem_Ico`,
  `Papers.arxiv_2408_04074.isUnitLeftComputable_iff_mem_Ico`,
  `Papers.arxiv_2408_04074.isUnitRightComputable_iff_mem_Ico`,
  `Papers.arxiv_2408_04074.isUnitLeftComputable_iff_strictMono`,
  `Papers.arxiv_2408_04074.isUnitRightComputable_one_sub_of_left`,
  `Papers.arxiv_2408_04074.isUnitLeftComputable_one_sub_iff`,
  `Papers.arxiv_2408_04074.isUnitRightComputable_one_sub_iff`.
- `Papers.arxiv_2408_04074.unitLeftCut`, `Papers.arxiv_2408_04074.UnitSolovayReducibleWith`,
  `Papers.arxiv_2408_04074.UnitSolovayReducible`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.pos_const`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.mono_const`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.mapsTo_unitLeftCut`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.tendsto_left`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.refl_of_one_lt`,
  `Papers.arxiv_2408_04074.UnitSolovayReducible.refl`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.trans`,
  `Papers.arxiv_2408_04074.UnitSolovayReducible.trans`,
  `Papers.arxiv_2408_04074.UnitSolovayReducibleWith.to_isSolovayReducibleWith`,
  `Papers.arxiv_2408_04074.unitSolovayReducibleWith_iff_isSolovayReducibleWith`.
- `Papers.arxiv_2408_04074.UnitS2aReducibleWith`,
  `Papers.arxiv_2408_04074.UnitS2aReducible`,
  `Papers.arxiv_2408_04074.UnitS2aReducibleWith.nonneg_const`,
  `Papers.arxiv_2408_04074.UnitS2aReducibleWith.mono_const`,
  `Papers.arxiv_2408_04074.UnitS2aReducibleWith.isUnitComputablyApproximable_left`,
  `Papers.arxiv_2408_04074.UnitS2aReducibleWith.isUnitComputablyApproximable_right`,
  `Papers.arxiv_2408_04074.UnitS2aReducibleWith.refl`,
  `Papers.arxiv_2408_04074.UnitS2aReducible.refl`,
  `Papers.arxiv_2408_04074.unitS2aReducibleWith_iff_isS2aReducibleWith`,
  `Papers.arxiv_2408_04074.unitS2aReducible_iff_isS2aReducible`.

## Source correspondence

- `main.tex` (`arXiv:2408.04074v1`):
  - Section 1 (`[0, 1)` standing convention, Definition 1.1, complement remark, Definition 1.2,
    Definition 1.3 `\label{Solovay-reducibility}`, `\label{eq:Solovay-reducibility}`,
    `\label{eq:translation-function}`, Definition 1.5 `\label{S2a-reducibility}`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2408_04074

private lemma computable_rat_max : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond Computability.computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma computablePred_rat_mem_Ico :
    ComputablePred fun q : ℚ ↦ q ∈ Set.Ico (0 : ℚ) 1 := by
  have h1 : ComputablePred fun q : ℚ ↦ (0 : ℚ) ≤ q :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ ((0 : ℚ), q), (Computable.const (0 : ℚ)).pair Computable.id, fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_le
  have h2 : ComputablePred fun q : ℚ ↦ q < (1 : ℚ) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ (q, (1 : ℚ)), Computable.id.pair (Computable.const (1 : ℚ)), fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_lt
  exact (h1.and h2).of_eq fun _ ↦ Set.mem_Ico.symm

private lemma computable_nat_add_const (N : ℕ) : Computable fun n : ℕ ↦ n + N :=
  Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)

/-! ### Unit-interval computable, left-c.e., and right-c.e. approximations -/

section UnitIntervalApproximations

/-- A rational sequence `a : ℕ → ℚ` is a unit-interval computable approximation of `α : ℝ` if
$\alpha \in [0, 1)$, `a` is computable, $a_n \in [0, 1)$ for all $n$, and $a_n \to \alpha$. -/
def IsUnitCompApprox (a : ℕ → ℚ) (α : ℝ) : Prop :=
  α ∈ Set.Ico (0 : ℝ) 1 ∧ Computable a ∧ (∀ n : ℕ, a n ∈ Set.Ico (0 : ℚ) 1) ∧
    Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α)

/-- Definitional equality for `IsUnitCompApprox`. -/
theorem isUnitCompApprox_def (a : ℕ → ℚ) (α : ℝ) :
    IsUnitCompApprox a α =
      (α ∈ Set.Ico (0 : ℝ) 1 ∧ Computable a ∧ (∀ n : ℕ, a n ∈ Set.Ico (0 : ℚ) 1) ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α)) := by
  rfl

/-- Unfolding equivalence for `IsUnitCompApprox`. -/
@[simp, grind =]
theorem isUnitCompApprox_iff {a : ℕ → ℚ} {α : ℝ} :
    IsUnitCompApprox a α ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ Computable a ∧ (∀ n : ℕ, a n ∈ Set.Ico (0 : ℚ) 1) ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) :=
  Iff.rfl

/-- The target of a unit-interval computable approximation lies in $[0, 1)$. -/
theorem IsUnitCompApprox.mem_Ico {a : ℕ → ℚ} {α : ℝ} (h : IsUnitCompApprox a α) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  h.1

/-- A unit-interval computable approximation is computable. -/
theorem IsUnitCompApprox.computable {a : ℕ → ℚ} {α : ℝ} (h : IsUnitCompApprox a α) :
    Computable a :=
  h.2.1

/-- Every term of a unit-interval computable approximation lies in $[0, 1) \cap \mathbb{Q}$. -/
theorem IsUnitCompApprox.term_mem_Ico {a : ℕ → ℚ} {α : ℝ} (h : IsUnitCompApprox a α) (n : ℕ) :
    a n ∈ Set.Ico (0 : ℚ) 1 :=
  h.2.2.1 n

/-- A unit-interval computable approximation converges to its target real number. -/
theorem IsUnitCompApprox.tendsto {a : ℕ → ℚ} {α : ℝ} (h : IsUnitCompApprox a α) :
    Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) :=
  h.2.2.2

/-- A real number admitting a unit-interval computable approximation is computably approximable on
$\mathbb{R}$. -/
theorem IsUnitCompApprox.isComputablyApproximableReal {a : ℕ → ℚ} {α : ℝ}
    (h : IsUnitCompApprox a α) : Computability.IsComputablyApproximableReal α :=
  Computability.isComputablyApproximableReal_iff.mpr ⟨a, h.computable, h.tendsto⟩

/-- A real number $\alpha$ is unit-interval computably approximable if it admits a unit-interval
computable approximation. -/
def IsUnitComputablyApproximable (α : ℝ) : Prop :=
  ∃ a : ℕ → ℚ, IsUnitCompApprox a α

/-- Definitional equality for `IsUnitComputablyApproximable`. -/
theorem isUnitComputablyApproximable_def (α : ℝ) :
    IsUnitComputablyApproximable α = ∃ a : ℕ → ℚ, IsUnitCompApprox a α := by
  rfl

/-- Unfolding equivalence for `IsUnitComputablyApproximable`. -/
@[simp, grind =]
theorem isUnitComputablyApproximable_iff {α : ℝ} :
    IsUnitComputablyApproximable α ↔ ∃ a : ℕ → ℚ, IsUnitCompApprox a α :=
  Iff.rfl

/-- Every unit-interval computably approximable real lies in $[0, 1)$. -/
theorem IsUnitComputablyApproximable.mem_Ico {α : ℝ} (h : IsUnitComputablyApproximable α) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  let ⟨_, ha⟩ := h; ha.mem_Ico

/-- Every unit-interval computably approximable real is computably approximable on $\mathbb{R}$. -/
theorem IsUnitComputablyApproximable.isComputablyApproximableReal {α : ℝ}
    (h : IsUnitComputablyApproximable α) : Computability.IsComputablyApproximableReal α :=
  let ⟨_, ha⟩ := h; ha.isComputablyApproximableReal

/-- A rational sequence `a : ℕ → ℚ` is a unit-interval left-c.e. approximation of `α : ℝ` if it
is a nondecreasing unit-interval computable approximation converging to `α`. -/
def IsUnitLeftCompApprox (a : ℕ → ℚ) (α : ℝ) : Prop :=
  IsUnitCompApprox a α ∧ Monotone a

/-- Definitional equality for `IsUnitLeftCompApprox`. -/
theorem isUnitLeftCompApprox_def (a : ℕ → ℚ) (α : ℝ) :
    IsUnitLeftCompApprox a α = (IsUnitCompApprox a α ∧ Monotone a) := by
  rfl

/-- Unfolding equivalence for `IsUnitLeftCompApprox`. -/
@[simp, grind =]
theorem isUnitLeftCompApprox_iff {a : ℕ → ℚ} {α : ℝ} :
    IsUnitLeftCompApprox a α ↔ IsUnitCompApprox a α ∧ Monotone a :=
  Iff.rfl

/-- Every unit-interval left-c.e. approximation is a unit-interval computable approximation. -/
theorem IsUnitLeftCompApprox.to_isUnitCompApprox {a : ℕ → ℚ} {α : ℝ}
    (h : IsUnitLeftCompApprox a α) : IsUnitCompApprox a α :=
  h.1

/-- Every unit-interval left-c.e. approximation is nondecreasing. -/
theorem IsUnitLeftCompApprox.monotone {a : ℕ → ℚ} {α : ℝ} (h : IsUnitLeftCompApprox a α) :
    Monotone a :=
  h.2

/-- A real number admitting a unit-interval left-c.e. approximation is left-computable on
$\mathbb{R}$. -/
theorem IsUnitLeftCompApprox.isLeftComputableReal {a : ℕ → ℚ} {α : ℝ}
    (h : IsUnitLeftCompApprox a α) : Computability.IsLeftComputableReal α :=
  Computability.isLeftComputableReal_iff.mpr ⟨a, h.1.computable, h.2, h.1.tendsto⟩

/-- A real number $\alpha$ is unit-interval left-computable (left-c.e.) if it admits a
unit-interval left-c.e. approximation. -/
def IsUnitLeftComputable (α : ℝ) : Prop :=
  ∃ a : ℕ → ℚ, IsUnitLeftCompApprox a α

/-- Definitional equality for `IsUnitLeftComputable`. -/
theorem isUnitLeftComputable_def (α : ℝ) :
    IsUnitLeftComputable α = ∃ a : ℕ → ℚ, IsUnitLeftCompApprox a α := by
  rfl

/-- Unfolding equivalence for `IsUnitLeftComputable`. -/
@[simp, grind =]
theorem isUnitLeftComputable_iff {α : ℝ} :
    IsUnitLeftComputable α ↔ ∃ a : ℕ → ℚ, IsUnitLeftCompApprox a α :=
  Iff.rfl

/-- Every unit-interval left-computable real lies in $[0, 1)$. -/
theorem IsUnitLeftComputable.mem_Ico {α : ℝ} (h : IsUnitLeftComputable α) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  let ⟨_, ha⟩ := h; ha.1.mem_Ico

/-- Every unit-interval left-computable real is left-computable on $\mathbb{R}$. -/
theorem IsUnitLeftComputable.isLeftComputableReal {α : ℝ} (h : IsUnitLeftComputable α) :
    Computability.IsLeftComputableReal α :=
  let ⟨_, ha⟩ := h; ha.isLeftComputableReal

/-- Every unit-interval left-computable real is unit-interval computably approximable. -/
theorem IsUnitLeftComputable.isUnitComputablyApproximable {α : ℝ}
    (h : IsUnitLeftComputable α) : IsUnitComputablyApproximable α :=
  let ⟨a, ha⟩ := h; ⟨a, ha.1⟩

/-- A rational sequence `b : ℕ → ℚ` is a unit-interval right-c.e. approximation of `α : ℝ` if it
is a nonincreasing unit-interval computable approximation converging to `α`. -/
def IsUnitRightCompApprox (b : ℕ → ℚ) (α : ℝ) : Prop :=
  IsUnitCompApprox b α ∧ Antitone b

/-- Definitional equality for `IsUnitRightCompApprox`. -/
theorem isUnitRightCompApprox_def (b : ℕ → ℚ) (α : ℝ) :
    IsUnitRightCompApprox b α = (IsUnitCompApprox b α ∧ Antitone b) := by
  rfl

/-- Unfolding equivalence for `IsUnitRightCompApprox`. -/
@[simp, grind =]
theorem isUnitRightCompApprox_iff {b : ℕ → ℚ} {α : ℝ} :
    IsUnitRightCompApprox b α ↔ IsUnitCompApprox b α ∧ Antitone b :=
  Iff.rfl

/-- Every unit-interval right-c.e. approximation is a unit-interval computable approximation. -/
theorem IsUnitRightCompApprox.to_isUnitCompApprox {b : ℕ → ℚ} {α : ℝ}
    (h : IsUnitRightCompApprox b α) : IsUnitCompApprox b α :=
  h.1

/-- Every unit-interval right-c.e. approximation is nonincreasing. -/
theorem IsUnitRightCompApprox.antitone {b : ℕ → ℚ} {α : ℝ} (h : IsUnitRightCompApprox b α) :
    Antitone b :=
  h.2

/-- A real number admitting a unit-interval right-c.e. approximation is right-computable on
$\mathbb{R}$. -/
theorem IsUnitRightCompApprox.isRightComputableReal {b : ℕ → ℚ} {α : ℝ}
    (h : IsUnitRightCompApprox b α) : Computability.IsRightComputableReal α :=
  Computability.isRightComputableReal_iff.mpr ⟨b, h.1.computable, h.2, h.1.tendsto⟩

/-- A real number $\alpha$ is unit-interval right-computable (right-c.e.) if it admits a
unit-interval right-c.e. approximation. -/
def IsUnitRightComputable (α : ℝ) : Prop :=
  ∃ b : ℕ → ℚ, IsUnitRightCompApprox b α

/-- Definitional equality for `IsUnitRightComputable`. -/
theorem isUnitRightComputable_def (α : ℝ) :
    IsUnitRightComputable α = ∃ b : ℕ → ℚ, IsUnitRightCompApprox b α := by
  rfl

/-- Unfolding equivalence for `IsUnitRightComputable`. -/
@[simp, grind =]
theorem isUnitRightComputable_iff {α : ℝ} :
    IsUnitRightComputable α ↔ ∃ b : ℕ → ℚ, IsUnitRightCompApprox b α :=
  Iff.rfl

/-- Every unit-interval right-computable real lies in $[0, 1)$. -/
theorem IsUnitRightComputable.mem_Ico {α : ℝ} (h : IsUnitRightComputable α) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  let ⟨_, hb⟩ := h; hb.1.mem_Ico

/-- Every unit-interval right-computable real is right-computable on $\mathbb{R}$. -/
theorem IsUnitRightComputable.isRightComputableReal {α : ℝ} (h : IsUnitRightComputable α) :
    Computability.IsRightComputableReal α :=
  let ⟨_, hb⟩ := h; hb.isRightComputableReal

/-- Every unit-interval right-computable real is unit-interval computably approximable. -/
theorem IsUnitRightComputable.isUnitComputablyApproximable {α : ℝ}
    (h : IsUnitRightComputable α) : IsUnitComputablyApproximable α :=
  let ⟨b, hb⟩ := h; ⟨b, hb.1⟩

/-- Bridge between unit-interval computable approximability and real-line computable
approximability: `α` is unit-interval computably approximable if and only if $\alpha \in [0, 1)$
and `Computability.IsComputablyApproximableReal α`. -/
theorem isUnitComputablyApproximable_iff_mem_Ico {α : ℝ} :
    IsUnitComputablyApproximable α ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ Computability.IsComputablyApproximableReal α := by
  classical
  refine ⟨fun h ↦ ⟨h.mem_Ico, h.isComputablyApproximableReal⟩, fun ⟨hα, hca⟩ ↦ ?_⟩
  obtain ⟨a, ha_comp, ha_tend⟩ := Computability.isComputablyApproximableReal_iff.mp hca
  let a' : ℕ → ℚ := fun n ↦ if a n ∈ Set.Ico (0 : ℚ) 1 then a n else 0
  have ha'_comp : Computable a' :=
    (Computable.cond (computablePred_rat_mem_Ico.decide.comp ha_comp) ha_comp
      (Computable.const 0)).of_eq fun n ↦ by
      dsimp only [a']; cases hdec : decide (a n ∈ Set.Ico (0 : ℚ) 1) <;> simp_all
  have ha'_mem : ∀ n : ℕ, a' n ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ by
    dsimp only [a']; split_ifs with h
    · exact h
    · exact ⟨le_rfl, zero_lt_one⟩
  have ha'_tend : Filter.Tendsto (fun n ↦ (a' n : ℝ)) Filter.atTop (𝓝 α) := by
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_tend ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdist : |(a n : ℝ)| < ε := by simpa [Real.dist_eq] using hN n hn
      rw [Real.dist_eq, sub_zero]
      dsimp only [a']; split_ifs
      · exact hdist
      · simpa using hε
    · have hev : ∀ᶠ n in Filter.atTop, a n ∈ Set.Ico (0 : ℚ) 1 := by
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 α := Ioo_mem_nhds hα_pos hα.2
        filter_upwards [ha_tend.eventually hIoo] with n hn
        exact ⟨Rat.cast_nonneg.mp hn.1.le, Rat.cast_lt.mp (by simpa using hn.2)⟩
      refine ha_tend.congr' (hev.mono fun n hn ↦ ?_)
      dsimp only [a']; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot]
  exact ⟨a', hα, ha'_comp, ha'_mem, ha'_tend⟩

/-- Bridge between unit-interval left-computability and real-line left-computability: `α` is
unit-interval left-computable if and only if $\alpha \in [0, 1)$ and
`Computability.IsLeftComputableReal α`. -/
theorem isUnitLeftComputable_iff_mem_Ico {α : ℝ} :
    IsUnitLeftComputable α ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ Computability.IsLeftComputableReal α := by
  refine ⟨fun h ↦ ⟨h.mem_Ico, h.isLeftComputableReal⟩, fun ⟨hα, hL⟩ ↦ ?_⟩
  obtain ⟨a, ha_comp, ha_mono, ha_tend⟩ := Computability.isLeftComputableReal_iff.mp hL
  let a' : ℕ → ℚ := fun n ↦ Max.max 0 (a n)
  have ha'_comp : Computable a' := computable_rat_max.comp (Computable.const 0) ha_comp
  have ha'_mono : Monotone a' := monotone_const.max ha_mono
  have ha'_mem : ∀ n : ℕ, a' n ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ by
    have hale : (a n : ℝ) ≤ α :=
      ge_of_tendsto ha_tend (Filter.eventually_ge_atTop n |>.mono fun _ hmn ↦
        Rat.cast_le.mpr (ha_mono hmn))
    have halt : a n < 1 := Rat.cast_lt.mp (by simpa using hale.trans_lt hα.2)
    exact ⟨le_max_left 0 _, max_lt zero_lt_one halt⟩
  have ha'_tend : Filter.Tendsto (fun n ↦ (a' n : ℝ)) Filter.atTop (𝓝 α) := by
    simpa only [a', Rat.cast_max, Rat.cast_zero, max_eq_right hα.1] using
      (tendsto_const_nhds (x := (0 : ℝ))).max ha_tend
  exact ⟨a', ⟨hα, ha'_comp, ha'_mem, ha'_tend⟩, ha'_mono⟩

/-- Bridge between unit-interval right-computability and real-line right-computability: `α` is
unit-interval right-computable if and only if $\alpha \in [0, 1)$ and
`Computability.IsRightComputableReal α`. -/
theorem isUnitRightComputable_iff_mem_Ico {α : ℝ} :
    IsUnitRightComputable α ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ Computability.IsRightComputableReal α := by
  refine ⟨fun h ↦ ⟨h.mem_Ico, h.isRightComputableReal⟩, fun ⟨hα, hR⟩ ↦ ?_⟩
  obtain ⟨b, hb_comp, hb_anti, hb_tend⟩ := Computability.isRightComputableReal_iff.mp hR
  obtain ⟨N, hN⟩ := (hb_tend.eventually (gt_mem_nhds hα.2)).exists
  let b' : ℕ → ℚ := fun n ↦ b (n + N)
  have hb'_comp : Computable b' := hb_comp.comp (computable_nat_add_const N)
  have hb'_anti : Antitone b' := fun m n hmn ↦ hb_anti (Nat.add_le_add_right hmn N)
  have hb'_mem : ∀ n : ℕ, b' n ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ by
    have hle : α ≤ (b' n : ℝ) :=
      le_of_tendsto hb_tend (Filter.eventually_ge_atTop (n + N) |>.mono fun _ hmk ↦
        Rat.cast_le.mpr (hb_anti hmk))
    have hlt : b' n < 1 :=
      (hb_anti (Nat.le_add_left N n)).trans_lt (Rat.cast_lt.mp (by simpa using hN))
    exact ⟨Rat.cast_nonneg.mp (hα.1.trans hle), hlt⟩
  have hb'_tend : Filter.Tendsto (fun n ↦ (b' n : ℝ)) Filter.atTop (𝓝 α) :=
    hb_tend.comp (Filter.tendsto_add_atTop_nat N)
  exact ⟨b', ⟨hα, hb'_comp, hb'_mem, hb'_tend⟩, hb'_anti⟩

/-- Every positive unit-interval left-computable real is the limit of a strictly increasing
unit-interval computable rational sequence. -/
theorem isUnitLeftComputable_iff_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsUnitLeftComputable α ↔ ∃ a : ℕ → ℚ, IsUnitLeftCompApprox a α ∧ StrictMono a := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, _⟩ ↦ ⟨a, ha⟩⟩
  obtain ⟨a, ha_comp, ha_strict, ha_tend⟩ :=
    Computability.isLeftComputableReal_iff_strictMono.mp h.isLeftComputableReal
  obtain ⟨N, hN⟩ := (ha_tend.eventually (lt_mem_nhds hα0)).exists
  let a' : ℕ → ℚ := fun n ↦ a (n + N)
  have ha'_comp : Computable a' := ha_comp.comp (computable_nat_add_const N)
  have ha'_strict : StrictMono a' := fun _ _ hmn ↦ ha_strict (Nat.add_lt_add_right hmn N)
  have ha'_tend : Filter.Tendsto (fun n ↦ (a' n : ℝ)) Filter.atTop (𝓝 α) :=
    ha_tend.comp (Filter.tendsto_add_atTop_nat N)
  have ha'_mem : ∀ n : ℕ, a' n ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ by
    have h0 : 0 < a' n :=
      (Rat.cast_pos.mp hN).trans_le (ha_strict.monotone (Nat.le_add_left N n))
    have hle : (a' n : ℝ) ≤ α :=
      ge_of_tendsto ha'_tend (Filter.eventually_ge_atTop n |>.mono fun _ hmn ↦
        Rat.cast_le.mpr (ha'_strict.monotone hmn))
    exact ⟨h0.le, Rat.cast_lt.mp (by simpa using hle.trans_lt hα1)⟩
  exact ⟨a', ⟨⟨⟨hα0.le, hα1⟩, ha'_comp, ha'_mem, ha'_tend⟩, ha'_strict.monotone⟩, ha'_strict⟩

/-- Every rational in $[0, 1)$ is unit-interval left-computable. -/
theorem isUnitLeftComputable_ratCast {q : ℚ} (hq : q ∈ Set.Ico (0 : ℚ) 1) :
    IsUnitLeftComputable (q : ℝ) :=
  ⟨fun _ ↦ q, ⟨⟨Rat.cast_nonneg.mpr hq.1, by simpa using Rat.cast_lt (K := ℝ).mpr hq.2⟩,
    Computable.const q, fun _ ↦ hq, tendsto_const_nhds⟩, monotone_const⟩

/-- Every rational in $[0, 1)$ is unit-interval right-computable. -/
theorem isUnitRightComputable_ratCast {q : ℚ} (hq : q ∈ Set.Ico (0 : ℚ) 1) :
    IsUnitRightComputable (q : ℝ) :=
  ⟨fun _ ↦ q, ⟨⟨Rat.cast_nonneg.mpr hq.1, by simpa using Rat.cast_lt (K := ℝ).mpr hq.2⟩,
    Computable.const q, fun _ ↦ hq, tendsto_const_nhds⟩, antitone_const⟩

/-- Every rational in $[0, 1)$ is unit-interval computably approximable. -/
theorem isUnitComputablyApproximable_ratCast {q : ℚ} (hq : q ∈ Set.Ico (0 : ℚ) 1) :
    IsUnitComputablyApproximable (q : ℝ) :=
  (isUnitLeftComputable_ratCast hq).isUnitComputablyApproximable

/-- If `a` is a unit-interval left-c.e. approximation of `α` with `0 < a N`, then
`n ↦ 1 - a (n + N)` is a unit-interval right-c.e. approximation of `1 - α`. -/
theorem isUnitRightCompApprox_one_sub_of_pos {a : ℕ → ℚ} {α : ℝ} {N : ℕ}
    (ha : IsUnitLeftCompApprox a α) (hN : 0 < a N) :
    IsUnitRightCompApprox (fun n ↦ 1 - a (n + N)) (1 - α) := by
  have h1α : 1 - α ∈ Set.Ico (0 : ℝ) 1 := by
    have hα_pos : 0 < α :=
      (Rat.cast_pos.mpr hN).trans_le (ge_of_tendsto ha.1.tendsto
        (Filter.eventually_ge_atTop N |>.mono fun _ hmn ↦ Rat.cast_le.mpr (ha.2 hmn)))
    exact ⟨sub_nonneg.mpr ha.1.mem_Ico.2.le, by linarith⟩
  have hcomp : Computable fun n : ℕ ↦ 1 - a (n + N) :=
    Computability.computable_rat_sub.comp (Computable.const 1)
      (ha.1.computable.comp (computable_nat_add_const N))
  have hmem : ∀ n : ℕ, 1 - a (n + N) ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ by
    have hpos : 0 < a (n + N) := hN.trans_le (ha.2 (Nat.le_add_left N n))
    have hlt1 : a (n + N) < 1 := (ha.1.term_mem_Ico (n + N)).2
    exact ⟨sub_nonneg.mpr hlt1.le, sub_lt_self 1 hpos⟩
  have htend : Filter.Tendsto (fun n ↦ ((1 - a (n + N) : ℚ) : ℝ)) Filter.atTop (𝓝 (1 - α)) := by
    simpa only [Rat.cast_sub, Rat.cast_one, Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (ha.1.tendsto.comp (Filter.tendsto_add_atTop_nat N))
  have hanti : Antitone fun n : ℕ ↦ 1 - a (n + N) :=
    fun _ _ hmn ↦ sub_le_sub_left (ha.2 (Nat.add_le_add_right hmn N)) 1
  exact ⟨⟨h1α, hcomp, hmem, htend⟩, hanti⟩

/-- Given a unit-interval left-c.e. approximation `a` of $\alpha \in (0, 1)$, some tail shift
`n ↦ 1 - a (n + N)` is a unit-interval right-c.e. approximation of $1 - \alpha$. -/
theorem isUnitRightCompApprox_one_sub_shift {a : ℕ → ℚ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ha : IsUnitLeftCompApprox a α) :
    ∃ N : ℕ, IsUnitRightCompApprox (fun n ↦ 1 - a (n + N)) (1 - α) := by
  obtain ⟨N, hN⟩ := (ha.1.tendsto.eventually (lt_mem_nhds hα.1)).exists
  exact ⟨N, isUnitRightCompApprox_one_sub_of_pos ha (Rat.cast_pos.mp hN)⟩

/-- Complement duality for left-c.e. reals in $(0, 1)$: if $\alpha \in (0, 1)$ is unit-interval
left-computable, then $1 - \alpha$ is unit-interval right-computable. -/
theorem isUnitRightComputable_one_sub_of_left {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : IsUnitLeftComputable α) : IsUnitRightComputable (1 - α) :=
  let ⟨a, ha⟩ := h
  let ⟨N, hN⟩ := isUnitRightCompApprox_one_sub_shift hα ha
  ⟨fun n ↦ 1 - a (n + N), hN⟩

/-- Complement duality on $(0, 1)$: $1 - \alpha$ is unit-interval left-computable if and only if
$\alpha$ is unit-interval right-computable. -/
theorem isUnitLeftComputable_one_sub_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnitLeftComputable (1 - α) ↔ IsUnitRightComputable α := by
  have h1α : 1 - α ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα.2.le, by linarith [hα.1]⟩
  have hαIco : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  rw [isUnitLeftComputable_iff_mem_Ico, isUnitRightComputable_iff_mem_Ico]
  refine ⟨fun ⟨_, hL⟩ ↦ ⟨hαIco, ?_⟩, fun ⟨_, hR⟩ ↦ ⟨h1α, ?_⟩⟩
  · have hneg : -α = (-1 : ℚ) + (1 - α) := by push_cast; ring
    have hLneg : Computability.IsLeftComputableReal (-α) :=
      hneg ▸ (Computability.isLeftComputableReal_ratCast (-1 : ℚ)).add hL
    exact Computability.isLeftComputableReal_neg_iff.mp hLneg
  · have hsub : 1 - α = (1 : ℚ) + (-α) := by push_cast; ring
    exact hsub ▸ (Computability.isLeftComputableReal_ratCast (1 : ℚ)).add
      (Computability.isLeftComputableReal_neg_iff.mpr hR)

/-- Complement duality on $(0, 1)$: $1 - \alpha$ is unit-interval right-computable if and only if
$\alpha$ is unit-interval left-computable. -/
theorem isUnitRightComputable_one_sub_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnitRightComputable (1 - α) ↔ IsUnitLeftComputable α := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have h := isUnitLeftComputable_one_sub_iff h1α
  simpa only [sub_sub_cancel] using h.symm

/-- Positive non-vacuity witness for `IsUnitComputablyApproximable`. -/
theorem exists_isUnitComputablyApproximable : ∃ α : ℝ, IsUnitComputablyApproximable α :=
  ⟨0, by
    simpa only [Rat.cast_zero] using
      isUnitComputablyApproximable_ratCast ⟨le_rfl, zero_lt_one⟩⟩

/-- Negative non-tautology witness for `IsUnitComputablyApproximable` inside $[0, 1)$. -/
theorem exists_not_isUnitComputablyApproximable :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ IsUnitComputablyApproximable α := by
  obtain ⟨α, h0, h1, hnot⟩ := Computability.exists_not_isComputablyApproximableReal_Ico
  exact ⟨α, ⟨h0, h1⟩, fun h ↦ hnot h.isComputablyApproximableReal⟩

/-- Turing's halting ternary real over the diagonal halting set provides a non-rational witness in
$(0, 1 / 2]$ that is unit-interval left-computable and not unit-interval right-computable. -/
theorem exists_isUnitLeftComputable_and_not_isUnitRightComputable :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ IsUnitLeftComputable τ ∧ ¬ IsUnitRightComputable τ := by
  let τ : ℝ := Computability.haltingTernaryReal (· ∈ Nat.Partrec.diagonalHaltingSet)
  obtain ⟨hτ0, hτ_half⟩ :=
    Computability.haltingTernaryReal_bounds (· ∈ Nat.Partrec.diagonalHaltingSet)
  have hτ_left : Computability.IsLeftComputableReal τ :=
    Computability.isLeftComputableReal_haltingTernaryReal
      Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  have hτ_not_right : ¬ Computability.IsRightComputableReal τ := fun hR ↦
    Computability.isComputablePoint_haltingTernaryReal_iff.not.mpr
      Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
      (Computability.isComputablePoint_cauchyRepReal_iff_left_and_right.mpr ⟨hτ_left, hR⟩)
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 fun h0 ↦ hτ_not_right <| by
    simpa only [← h0, Rat.cast_zero] using Computability.isRightComputableReal_ratCast 0
  have hτ_mem : τ ∈ Set.Ico (0 : ℝ) 1 := ⟨hτ0, hτ_half.trans_lt (by norm_num)⟩
  exact ⟨τ, hτ_pos, hτ_half, isUnitLeftComputable_iff_mem_Ico.mpr ⟨hτ_mem, hτ_left⟩,
    fun hR ↦ hτ_not_right hR.isRightComputableReal⟩

end UnitIntervalApproximations

/-! ### Unit-interval left cuts and Solovay reducibility -/

section UnitSolovayReducibility

private lemma partrec_none_rat : Partrec fun _ : ℚ ↦ (Part.none : Part ℚ) :=
  Partrec.const' Part.none

/-- The unit-interval left cut of $\alpha \in \mathbb{R}$: the set of rationals
$q \in \mathbb{Q} \cap [0, 1)$ strictly less than $\alpha$. -/
def unitLeftCut (α : ℝ) : Set ℚ :=
  {q : ℚ | q ∈ Set.Ico (0 : ℚ) 1 ∧ (q : ℝ) < α}

/-- Definitional equality for `unitLeftCut`. -/
theorem unitLeftCut_def (α : ℝ) :
    unitLeftCut α = {q : ℚ | q ∈ Set.Ico (0 : ℚ) 1 ∧ (q : ℝ) < α} := by
  rfl

/-- Membership characterization for `unitLeftCut`. -/
@[simp, grind =]
theorem mem_unitLeftCut_iff {α : ℝ} {q : ℚ} :
    q ∈ unitLeftCut α ↔ q ∈ Set.Ico (0 : ℚ) 1 ∧ (q : ℝ) < α :=
  Iff.rfl

/-- For $\alpha \le 0$, the unit-interval left cut is empty. -/
theorem unitLeftCut_eq_empty_of_nonpos {α : ℝ} (hα : α ≤ 0) : unitLeftCut α = ∅ := by
  ext q
  simp only [mem_unitLeftCut_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq hlt
  linarith [Rat.cast_nonneg (K := ℝ).mpr hq.1]

/-- For $\alpha > 0$, $0$ belongs to `unitLeftCut α`. -/
theorem zero_mem_unitLeftCut {α : ℝ} (hα : 0 < α) : (0 : ℚ) ∈ unitLeftCut α :=
  ⟨⟨le_rfl, zero_lt_one⟩, by simpa only [Rat.cast_zero] using hα⟩

/-- Unit-interval Solovay reducibility with constant $c \in \mathbb{R}$: $\alpha, \beta \in [0, 1)$
and there exists a partial recursive function $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ whose
graph lies in $(\mathbb{Q} \cap [0, 1))^2$ such that for all $q \in \mathrm{unitLeftCut}(\beta)$,
$g(q)$ converges and satisfies $0 < \alpha - g(q) < c(\beta - q)$. -/
def UnitSolovayReducibleWith (c α β : ℝ) : Prop :=
  α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
    ∃ g : ℚ →. ℚ, Partrec g ∧
      (∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1) ∧
      ∀ q ∈ unitLeftCut β, ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q)

/-- Definitional equality for `UnitSolovayReducibleWith`. -/
theorem unitSolovayReducibleWith_def (c α β : ℝ) :
    UnitSolovayReducibleWith c α β =
      (α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ g : ℚ →. ℚ, Partrec g ∧
          (∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1) ∧
          ∀ q ∈ unitLeftCut β, ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q)) := by
  rfl

/-- Unfolding equivalence for `UnitSolovayReducibleWith`. -/
@[simp, grind =]
theorem unitSolovayReducibleWith_iff {c α β : ℝ} :
    UnitSolovayReducibleWith c α β ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ g : ℚ →. ℚ, Partrec g ∧
          (∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1) ∧
          ∀ q ∈ unitLeftCut β, ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q) :=
  Iff.rfl

/-- The left real in `UnitSolovayReducibleWith c α β` lies in $[0, 1)$. -/
theorem UnitSolovayReducibleWith.mem_Ico_left {c α β : ℝ} (h : UnitSolovayReducibleWith c α β) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  h.1

/-- The right real in `UnitSolovayReducibleWith c α β` lies in $[0, 1)$. -/
theorem UnitSolovayReducibleWith.mem_Ico_right {c α β : ℝ} (h : UnitSolovayReducibleWith c α β) :
    β ∈ Set.Ico (0 : ℝ) 1 :=
  h.2.1

/-- Unit-interval Solovay reducibility: $\alpha \le_{\mathrm{S}} \beta$ on $[0, 1)$ holds if
`UnitSolovayReducibleWith c α β` holds for some constant $c \in \mathbb{R}$. -/
def UnitSolovayReducible (α β : ℝ) : Prop :=
  ∃ c : ℝ, UnitSolovayReducibleWith c α β

/-- Definitional equality for `UnitSolovayReducible`. -/
theorem unitSolovayReducible_def (α β : ℝ) :
    UnitSolovayReducible α β = ∃ c : ℝ, UnitSolovayReducibleWith c α β := by
  rfl

/-- Unfolding equivalence for `UnitSolovayReducible`. -/
@[simp, grind =]
theorem unitSolovayReducible_iff {α β : ℝ} :
    UnitSolovayReducible α β ↔ ∃ c : ℝ, UnitSolovayReducibleWith c α β :=
  Iff.rfl

/-- The left real in `UnitSolovayReducible α β` lies in $[0, 1)$. -/
theorem UnitSolovayReducible.mem_Ico_left {α β : ℝ} (h : UnitSolovayReducible α β) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  let ⟨_, hc⟩ := h; hc.mem_Ico_left

/-- The right real in `UnitSolovayReducible α β` lies in $[0, 1)$. -/
theorem UnitSolovayReducible.mem_Ico_right {α β : ℝ} (h : UnitSolovayReducible α β) :
    β ∈ Set.Ico (0 : ℝ) 1 :=
  let ⟨_, hc⟩ := h; hc.mem_Ico_right

/-- For $\beta > 0$, every witnessing constant $c$ of `UnitSolovayReducibleWith c α β` is strictly
positive. -/
theorem UnitSolovayReducibleWith.pos_const {c α β : ℝ} (hβ : 0 < β)
    (h : UnitSolovayReducibleWith c α β) : 0 < c := by
  obtain ⟨_, _, _, _, _, hg⟩ := h
  obtain ⟨y, _, hpos, hlt⟩ := hg 0 (zero_mem_unitLeftCut hβ)
  exact pos_of_mul_pos_left (hpos.trans hlt) (by simpa using hβ.le)

/-- For $\beta > 0$, `UnitSolovayReducibleWith c α β` forces $\alpha > 0$. -/
theorem UnitSolovayReducibleWith.pos_left {c α β : ℝ} (hβ : 0 < β)
    (h : UnitSolovayReducibleWith c α β) : 0 < α := by
  obtain ⟨_, _, _, _, hdom, hg⟩ := h
  obtain ⟨y, hy, hpos, _⟩ := hg 0 (zero_mem_unitLeftCut hβ)
  have hy0 : 0 ≤ (y : ℝ) := Rat.cast_nonneg.mpr (hdom 0 y hy).2.1
  linarith

/-- `UnitSolovayReducibleWith` is monotone in the constant $c$ (including at $\beta = 0$). -/
theorem UnitSolovayReducibleWith.mono_const {c c' α β : ℝ} (hcc' : c ≤ c')
    (h : UnitSolovayReducibleWith c α β) : UnitSolovayReducibleWith c' α β :=
  let ⟨hα, hβ, g, hg, hdom, hspec⟩ := h
  ⟨hα, hβ, g, hg, hdom, fun q hq ↦
    let ⟨y, hy, hpos, hlt⟩ := hspec q hq
    ⟨y, hy, hpos, hlt.trans_le (mul_le_mul_of_nonneg_right hcc' (sub_nonneg.mpr hq.2.le))⟩⟩

/-- Any Solovay translation witness $g$ sends `unitLeftCut β` into `unitLeftCut α`. -/
theorem UnitSolovayReducibleWith.mapsTo_unitLeftCut {c α β : ℝ}
    (h : UnitSolovayReducibleWith c α β) :
    ∃ g : ℚ →. ℚ, Partrec g ∧
      (∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1) ∧
      ∀ q ∈ unitLeftCut β, ∃ y ∈ g q, y ∈ unitLeftCut α ∧
        0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q) :=
  let ⟨_, _, g, hg, hdom, hspec⟩ := h
  ⟨g, hg, hdom, fun q hq ↦
    let ⟨y, hy, hpos, hlt⟩ := hspec q hq
    ⟨y, hy, ⟨(hdom q y hy).2, sub_pos.mp hpos⟩, hpos, hlt⟩⟩

/-- For $\beta > 0$, a witness $g$ of `UnitSolovayReducibleWith c α β` approaches $\alpha$ as
$q \nearrow \beta$ inside $\mathbb{Q} \cap [0, 1)$. -/
theorem UnitSolovayReducibleWith.tendsto_left {c α β : ℝ} (hβ : 0 < β)
    (h : UnitSolovayReducibleWith c α β) :
    ∃ g : ℚ →. ℚ, Partrec g ∧
      (∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Set.Ico (0 : ℚ) 1, β - δ < (q : ℝ) → (q : ℝ) < β →
        ∃ y ∈ g q, |α - (y : ℝ)| < ε := by
  have hc : 0 < c := h.pos_const hβ
  obtain ⟨_, _, g, hg, hdom, hspec⟩ := h
  refine ⟨g, hg, hdom, fun ε hε ↦ ⟨ε / c, div_pos hε hc, fun q hqIco hq1 hq2 ↦ ?_⟩⟩
  obtain ⟨y, hy, hpos, hlt⟩ := hspec q ⟨hqIco, hq2⟩
  refine ⟨y, hy, ?_⟩
  rw [abs_of_pos hpos]
  exact hlt.trans
    (((mul_lt_mul_iff_right₀ hc).mpr (by linarith)).trans_eq (mul_div_cancel₀ ε hc.ne'))

/-- For every $c > 1$ and $\alpha \in [0, 1)$, $\alpha$ is unit-interval Solovay reducible to
itself with constant $c$. -/
theorem UnitSolovayReducibleWith.refl_of_one_lt {α c : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hc : 1 < c) : UnitSolovayReducibleWith c α α := by
  classical
  let g : ℚ →. ℚ := fun q ↦ cond (decide (q ∈ Set.Ico (0 : ℚ) 1)) (Part.some q) Part.none
  have hg : Partrec g :=
    Partrec.cond (computablePred_rat_mem_Ico.decide.comp Computable.id)
      Computable.id.partrec partrec_none_rat
  have hdom : ∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1 := by
    intro q y hy
    by_cases hq : q ∈ Set.Ico (0 : ℚ) 1
    · simp only [g, hq, decide_true, Bool.cond_true, Part.mem_some_iff] at hy
      subst hy; exact ⟨hq, hq⟩
    · simp only [g, hq, decide_false, Bool.cond_false, Part.notMem_none] at hy
  refine ⟨hα, hα, g, hg, hdom, fun q hq ↦ ⟨q, ?_, sub_pos.mpr hq.2, by nlinarith [hq.2]⟩⟩
  dsimp only [g]
  rw [decide_eq_true hq.1, Bool.cond_true]
  exact Part.mem_some q

/-- Unit-interval Solovay reducibility is reflexive on $[0, 1)$. -/
theorem UnitSolovayReducible.refl {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    UnitSolovayReducible α α :=
  ⟨2, UnitSolovayReducibleWith.refl_of_one_lt hα (by norm_num)⟩

/-- Unit-interval Solovay reducibility composes multiplicatively in the constant $c$ (including
at boundary points $\beta = 0$ or $\gamma = 0$). -/
theorem UnitSolovayReducibleWith.trans {c₁ c₂ α β γ : ℝ}
    (h₁ : UnitSolovayReducibleWith c₁ α β) (h₂ : UnitSolovayReducibleWith c₂ β γ) :
    UnitSolovayReducibleWith (c₁ * c₂) α γ := by
  obtain ⟨hα, _, g₁, hg₁, hdom₁, hspec₁⟩ := h₁
  obtain ⟨hβ, hγ, g₂, hg₂, hdom₂, hspec₂⟩ := h₂
  let g : ℚ →. ℚ := fun q ↦ (g₂ q).bind g₁
  have hg : Partrec g := Partrec.bind hg₂ (hg₁.comp Computable.snd).to₂
  have hdom : ∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1 := by
    intro q y hy
    obtain ⟨z, hz, hyz⟩ := Part.mem_bind_iff.mp hy
    exact ⟨(hdom₂ q z hz).1, (hdom₁ z y hyz).2⟩
  refine ⟨hα, hγ, g, hg, hdom, fun q hq ↦ ?_⟩
  obtain ⟨z, hz, hz_pos, hz_lt⟩ := hspec₂ q hq
  have hz_mem : z ∈ unitLeftCut β := ⟨(hdom₂ q z hz).2, sub_pos.mp hz_pos⟩
  have hβ_pos : 0 < β := (Rat.cast_nonneg.mpr hz_mem.1.1).trans_lt hz_mem.2
  have hc₁ : 0 < c₁ := ⟨hα, hβ, g₁, hg₁, hdom₁, hspec₁⟩ |>
    UnitSolovayReducibleWith.pos_const hβ_pos
  obtain ⟨y, hy, hy_pos, hy_lt⟩ := hspec₁ z hz_mem
  refine ⟨y, Part.mem_bind_iff.mpr ⟨z, hz, hy⟩, hy_pos, ?_⟩
  calc α - (y : ℝ) < c₁ * (β - z) := hy_lt
    _ < c₁ * (c₂ * (γ - q)) := mul_lt_mul_of_pos_left hz_lt hc₁
    _ = c₁ * c₂ * (γ - q) := by ring

/-- Unit-interval Solovay reducibility is transitive. -/
theorem UnitSolovayReducible.trans {α β γ : ℝ}
    (h₁ : UnitSolovayReducible α β) (h₂ : UnitSolovayReducible β γ) :
    UnitSolovayReducible α γ :=
  let ⟨_, hc₁⟩ := h₁; let ⟨_, hc₂⟩ := h₂; ⟨_, hc₁.trans hc₂⟩

/-- For $\beta > 0$, unit-interval Solovay reducibility implies unrestricted real-line Solovay
reducibility with the same constant $c$. -/
theorem UnitSolovayReducibleWith.to_isSolovayReducibleWith {c α β : ℝ} (hβ : 0 < β)
    (h : UnitSolovayReducibleWith c α β) : Computability.IsSolovayReducibleWith c α β := by
  classical
  have hc : 0 < c := h.pos_const hβ
  obtain ⟨_, hβIco, g, hg, _, hspec⟩ := h
  obtain ⟨y₀, hy₀_mem, hy₀_pos, hy₀_lt⟩ := hspec 0 (zero_mem_unitLeftCut hβ)
  let g' : ℚ →. ℚ := fun q ↦ cond (decide (q < (0 : ℚ))) (Part.some y₀) (g q)
  have hlt0 : ComputablePred fun q : ℚ ↦ q < (0 : ℚ) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ (q, (0 : ℚ)), Computable.id.pair (Computable.const 0), fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_lt
  have hg' : Partrec g' :=
    Partrec.cond (hlt0.decide.comp Computable.id) (Partrec.const' (Part.some y₀)) hg
  refine Computability.isSolovayReducibleWith_iff.mpr ⟨g', hg', fun q hq ↦ ?_⟩
  by_cases hq0 : q < 0
  · refine ⟨y₀, ?_, hy₀_pos, ?_⟩
    · dsimp only [g']; rw [decide_eq_true hq0, Bool.cond_true]; exact Part.mem_some y₀
    · have hq0R : (q : ℝ) < 0 := by simpa using Rat.cast_lt (K := ℝ).mpr hq0
      have hlt : β - 0 < β - q := by linarith
      calc α - (y₀ : ℝ) < c * (β - (0 : ℚ)) := by simpa using hy₀_lt
        _ = c * (β - 0) := by simp
        _ < c * (β - q) := mul_lt_mul_of_pos_left hlt hc
  · have hq_ge : 0 ≤ q := not_lt.mp hq0
    have hq_lt1 : q < 1 := Rat.cast_lt.mp (by simpa using hq.trans hβIco.2)
    obtain ⟨y, hy, hy_pos, hy_lt⟩ := hspec q ⟨⟨hq_ge, hq_lt1⟩, hq⟩
    refine ⟨y, ?_, hy_pos, hy_lt⟩
    dsimp only [g']; rw [decide_eq_false hq0, Bool.cond_false]; exact hy

/-- On the open unit interval $(0, 1)$, unit-interval Solovay reducibility with constant $c$ is
equivalent to real-line Solovay reducibility (`Computability.IsSolovayReducibleWith`) with
constant $c$. -/
theorem unitSolovayReducibleWith_iff_isSolovayReducibleWith {c α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    UnitSolovayReducibleWith c α β ↔ Computability.IsSolovayReducibleWith c α β := by
  classical
  refine ⟨fun h ↦ h.to_isSolovayReducibleWith hβ.1, fun h ↦ ?_⟩
  obtain ⟨g, hg, hspec⟩ := Computability.isSolovayReducibleWith_iff.mp h
  have hlt1 : ComputablePred fun q : ℚ ↦ q < (1 : ℚ) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ (q, (1 : ℚ)), Computable.id.pair (Computable.const 1), fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_lt
  let g_clamp : ℚ →. ℚ := fun y ↦
    cond (decide (y < (1 : ℚ))) (Part.some (Max.max 0 y)) Part.none
  have hg_clamp : Partrec g_clamp :=
    Partrec.cond (hlt1.decide.comp Computable.id)
      (computable_rat_max.comp (Computable.const 0) Computable.id).partrec partrec_none_rat
  let g' : ℚ →. ℚ := fun q ↦
    cond (decide (q ∈ Set.Ico (0 : ℚ) 1)) ((g q).bind g_clamp) Part.none
  have hg' : Partrec g' :=
    Partrec.cond (computablePred_rat_mem_Ico.decide.comp Computable.id)
      (Partrec.bind hg (hg_clamp.comp Computable.snd).to₂) partrec_none_rat
  have hdom' : ∀ q y' : ℚ, y' ∈ g' q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y' ∈ Set.Ico (0 : ℚ) 1 := by
    intro q y' hy'
    by_cases hq : q ∈ Set.Ico (0 : ℚ) 1
    · simp only [g', hq, decide_true, Bool.cond_true] at hy'
      obtain ⟨y, _, hyc⟩ := Part.mem_bind_iff.mp hy'
      by_cases hy1 : y < (1 : ℚ)
      · simp only [g_clamp, hy1, decide_true, Bool.cond_true, Part.mem_some_iff] at hyc
        refine ⟨hq, hyc ▸ ⟨le_max_left 0 y, max_lt zero_lt_one hy1⟩⟩
      · simp only [g_clamp, hy1, decide_false, Bool.cond_false, Part.notMem_none] at hyc
    · simp only [g', hq, decide_false, Bool.cond_false, Part.notMem_none] at hy'
  refine ⟨⟨hα.1.le, hα.2⟩, ⟨hβ.1.le, hβ.2⟩, g', hg', hdom', fun q hq ↦ ?_⟩
  obtain ⟨y, hy, hy_pos, hy_lt⟩ := hspec q hq.2
  have hy1 : y < 1 := Rat.cast_lt.mp (by simpa using (sub_pos.mp hy_pos).trans hα.2)
  refine ⟨Max.max 0 y, ?_, ?_, ?_⟩
  · dsimp only [g']
    rw [decide_eq_true hq.1, Bool.cond_true]
    refine Part.mem_bind_iff.mpr ⟨y, hy, ?_⟩
    dsimp only [g_clamp]
    rw [decide_eq_true hy1, Bool.cond_true]
    exact Part.mem_some _
  · rcases le_total (0 : ℚ) y with hy0 | hy0
    · simpa [max_eq_right hy0] using hy_pos
    · simpa [max_eq_left hy0] using hα.1
  · have hy_le : (y : ℝ) ≤ (Max.max 0 y : ℚ) := Rat.cast_le.mpr (le_max_right 0 y)
    linarith

/-- On $(0, 1)$, unit-interval Solovay reducibility is equivalent to real-line Solovay
reducibility (`Computability.IsSolovayReducible`). -/
theorem unitSolovayReducible_iff_isSolovayReducible {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    UnitSolovayReducible α β ↔ Computability.IsSolovayReducible α β :=
  (exists_congr fun _ ↦ unitSolovayReducibleWith_iff_isSolovayReducibleWith hα hβ).trans
    Computability.isSolovayReducible_iff.symm

/-- Positive non-vacuity witness for `UnitSolovayReducible`. -/
theorem exists_unitSolovayReducible : ∃ α β : ℝ, UnitSolovayReducible α β :=
  ⟨0, 0, UnitSolovayReducible.refl ⟨le_rfl, zero_lt_one⟩⟩

/-- Negative non-tautology witness for `UnitSolovayReducible` in $[0, 1)$. -/
theorem exists_not_unitSolovayReducible :
    ∃ α β : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ UnitSolovayReducible α β := by
  refine ⟨0, 1 / 2, ⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hpos : (0 : ℝ) < 0 := hc.pos_left (by norm_num)
  exact lt_irrefl 0 hpos

end UnitSolovayReducibility

/-! ### Unit-interval $S_{2a}$-reducibility -/

section UnitS2aReducibility

private lemma computable_rat_abs : Computable (abs : ℚ → ℚ) :=
  Computability.computable_rat_abs

/-- Unit-interval $S_{2a}$-reducibility with constant $c \in \mathbb{R}$: there exist unit-interval
computable approximations $a, b$ of $\alpha, \beta \in [0, 1)$ satisfying
$|\alpha - a_n| \le c (|\beta - b_n| + 2^{-n})$ for all $n \in \mathbb{N}$. -/
def UnitS2aReducibleWith (c α β : ℝ) : Prop :=
  ∃ a b : ℕ → ℚ, IsUnitCompApprox a α ∧ IsUnitCompApprox b β ∧
    ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ)))

/-- Definitional equality for `UnitS2aReducibleWith`. -/
theorem unitS2aReducibleWith_def (c α β : ℝ) :
    UnitS2aReducibleWith c α β =
      ∃ a b : ℕ → ℚ, IsUnitCompApprox a α ∧ IsUnitCompApprox b β ∧
        ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) := by
  rfl

/-- Unfolding equivalence for `UnitS2aReducibleWith`. -/
@[simp, grind =]
theorem unitS2aReducibleWith_iff {c α β : ℝ} :
    UnitS2aReducibleWith c α β ↔
      ∃ a b : ℕ → ℚ, IsUnitCompApprox a α ∧ IsUnitCompApprox b β ∧
        ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) :=
  Iff.rfl

/-- Unit-interval $S_{2a}$-reducibility: $\alpha \le_{S_{2a}} \beta$ on $[0, 1)$ holds if
`UnitS2aReducibleWith c α β` holds for some constant $c \in \mathbb{R}$. -/
def UnitS2aReducible (α β : ℝ) : Prop :=
  ∃ c : ℝ, UnitS2aReducibleWith c α β

/-- Definitional equality for `UnitS2aReducible`. -/
theorem unitS2aReducible_def (α β : ℝ) :
    UnitS2aReducible α β = ∃ c : ℝ, UnitS2aReducibleWith c α β := by
  rfl

/-- Unfolding equivalence for `UnitS2aReducible`. -/
@[simp, grind =]
theorem unitS2aReducible_iff {α β : ℝ} :
    UnitS2aReducible α β ↔ ∃ c : ℝ, UnitS2aReducibleWith c α β :=
  Iff.rfl

/-- Every witnessing constant $c$ of `UnitS2aReducibleWith c α β` is nonnegative. -/
theorem UnitS2aReducibleWith.nonneg_const {c α β : ℝ} (h : UnitS2aReducibleWith c α β) :
    0 ≤ c := by
  obtain ⟨a, b, -, -, hle⟩ := h
  have h0 := (abs_nonneg (α - (a 0 : ℝ))).trans (hle 0)
  have hpos : 0 < |β - (b 0 : ℝ)| + (2 : ℝ) ^ (-(0 : ℤ)) := by
    have : (2 : ℝ) ^ (-(0 : ℤ)) = 1 := by norm_num
    linarith [abs_nonneg (β - (b 0 : ℝ))]
  exact nonneg_of_mul_nonneg_left h0 hpos

/-- `UnitS2aReducibleWith` is monotone in the constant $c$. -/
theorem UnitS2aReducibleWith.mono_const {c c' α β : ℝ} (hcc' : c ≤ c')
    (h : UnitS2aReducibleWith c α β) : UnitS2aReducibleWith c' α β :=
  let ⟨a, b, ha, hb, hle⟩ := h
  ⟨a, b, ha, hb, fun n ↦
    (hle n).trans (mul_le_mul_of_nonneg_right hcc'
      (add_nonneg (abs_nonneg _) (zpow_nonneg (by positivity) _)))⟩

/-- If $\alpha$ is unit-interval $S_{2a}$-reducible to $\beta$, then $\alpha$ is unit-interval
computably approximable. -/
theorem UnitS2aReducibleWith.isUnitComputablyApproximable_left {c α β : ℝ}
    (h : UnitS2aReducibleWith c α β) : IsUnitComputablyApproximable α :=
  let ⟨a, _, ha, _, _⟩ := h; ⟨a, ha⟩

/-- If $\alpha$ is unit-interval $S_{2a}$-reducible to $\beta$, then $\beta$ is unit-interval
computably approximable. -/
theorem UnitS2aReducibleWith.isUnitComputablyApproximable_right {c α β : ℝ}
    (h : UnitS2aReducibleWith c α β) : IsUnitComputablyApproximable β :=
  let ⟨_, b, _, hb, _⟩ := h; ⟨b, hb⟩

/-- The left real in `UnitS2aReducibleWith c α β` lies in $[0, 1)$. -/
theorem UnitS2aReducibleWith.mem_Ico_left {c α β : ℝ} (h : UnitS2aReducibleWith c α β) :
    α ∈ Set.Ico (0 : ℝ) 1 :=
  h.isUnitComputablyApproximable_left.mem_Ico

/-- The right real in `UnitS2aReducibleWith c α β` lies in $[0, 1)$. -/
theorem UnitS2aReducibleWith.mem_Ico_right {c α β : ℝ} (h : UnitS2aReducibleWith c α β) :
    β ∈ Set.Ico (0 : ℝ) 1 :=
  h.isUnitComputablyApproximable_right.mem_Ico

/-- Every unit-interval computably approximable real is $S_{2a}$-reducible to itself with
constant $1$. -/
theorem UnitS2aReducibleWith.refl {α : ℝ} (hα : IsUnitComputablyApproximable α) :
    UnitS2aReducibleWith 1 α α :=
  let ⟨a, ha⟩ := hα
  ⟨a, a, ha, ha, fun n ↦ by
    rw [one_mul]; exact le_add_of_nonneg_right (zpow_nonneg (by positivity) _)⟩

/-- Every unit-interval computably approximable real is $S_{2a}$-reducible to itself with any
constant $c \ge 1$. -/
theorem UnitS2aReducibleWith.refl_of_one_le {α c : ℝ} (hα : IsUnitComputablyApproximable α)
    (hc : 1 ≤ c) : UnitS2aReducibleWith c α α :=
  (UnitS2aReducibleWith.refl hα).mono_const hc

/-- Unit-interval $S_{2a}$-reducibility is reflexive on unit-interval computably approximable
reals. -/
theorem UnitS2aReducible.refl {α : ℝ} (hα : IsUnitComputablyApproximable α) :
    UnitS2aReducible α α :=
  ⟨1, UnitS2aReducibleWith.refl hα⟩

private lemma exists_unit_shift_of_tendsto {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    {s : ℕ → ℚ} (hs_comp : Computable s)
    (hs_tend : Filter.Tendsto (fun n ↦ (s n : ℝ)) Filter.atTop (𝓝 x)) :
    ∃ (N : ℕ) (f : ℕ → ℕ → ℚ),
      (∀ k, Computable (f k)) ∧
      (∀ k ≥ N, ∀ n, f k n ∈ Set.Ico (0 : ℚ) 1) ∧
      (∀ k ≥ N, Filter.Tendsto (fun n ↦ (f k n : ℝ)) Filter.atTop (𝓝 x)) ∧
      (∀ k ≥ N, ∀ n, |x - (f k n : ℝ)| = |x - (s (n + k) : ℝ)|) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tend 1 zero_lt_one
    refine ⟨N, fun k n ↦ |s (n + k)|,
      fun k ↦ computable_rat_abs.comp (hs_comp.comp (computable_nat_add_const k)),
      fun k hk n ↦ ?_, fun k _ ↦ ?_, fun k _ n ↦ ?_⟩
    · have hdist : |(s (n + k) : ℝ)| < 1 := by
        simpa [Real.dist_eq] using hN (n + k) (hk.trans (Nat.le_add_left k n))
      refine ⟨abs_nonneg _, Rat.cast_lt (K := ℝ).mp ?_⟩
      rw [Rat.cast_abs]; simpa using hdist
    · simpa using (hs_tend.comp (Filter.tendsto_add_atTop_nat k)).abs
    · simp [Rat.cast_abs, abs_neg]
  · obtain ⟨N, hN⟩ := (hs_tend.eventually (Ioo_mem_nhds hx_pos hx.2)).exists_forall_of_atTop
    refine ⟨N, fun k n ↦ s (n + k),
      fun k ↦ hs_comp.comp (computable_nat_add_const k),
      fun k hk n ↦ ?_, fun k _ ↦ hs_tend.comp (Filter.tendsto_add_atTop_nat k),
      fun _ _ _ ↦ rfl⟩
    have hm := hN (n + k) (hk.trans (Nat.le_add_left k n))
    exact ⟨Rat.cast_nonneg.mp hm.1.le, Rat.cast_lt.mp (by simpa using hm.2)⟩

/-- For $\alpha, \beta \in [0, 1)$, unit-interval $S_{2a}$-reducibility with constant $c$ is
equivalent to real-line $S_{2a}$-reducibility (`Computability.IsS2aReducibleWith`) with
constant $c$. -/
theorem unitS2aReducibleWith_iff_isS2aReducibleWith {c α β : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    UnitS2aReducibleWith c α β ↔ Computability.IsS2aReducibleWith c α β := by
  refine ⟨fun ⟨a, b, ha, hb, hle⟩ ↦
      Computability.isS2aReducibleWith_iff.mpr
        ⟨a, b, ha.computable, hb.computable, ha.tendsto, hb.tendsto, hle⟩,
    fun h ↦ ?_⟩
  have hc : 0 ≤ c := h.nonneg_const
  obtain ⟨a, b, ha_comp, hb_comp, ha_tend, hb_tend, hle⟩ :=
    Computability.isS2aReducibleWith_iff.mp h
  obtain ⟨Na, fa, hfa_comp, hfa_mem, hfa_tend, hfa_eq⟩ :=
    exists_unit_shift_of_tendsto hα ha_comp ha_tend
  obtain ⟨Nb, fb, hfb_comp, hfb_mem, hfb_tend, hfb_eq⟩ :=
    exists_unit_shift_of_tendsto hβ hb_comp hb_tend
  let N := Max.max Na Nb
  refine ⟨fa N, fb N,
    ⟨hα, hfa_comp N, hfa_mem N (le_max_left _ _), hfa_tend N (le_max_left _ _)⟩,
    ⟨hβ, hfb_comp N, hfb_mem N (le_max_right _ _), hfb_tend N (le_max_right _ _)⟩,
    fun n ↦ ?_⟩
  rw [hfa_eq N (le_max_left _ _) n, hfb_eq N (le_max_right _ _) n]
  have hzpow : (2 : ℝ) ^ (-((n + N : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    gcongr
    · exact one_le_two
    · omega
  exact (hle (n + N)).trans (mul_le_mul_of_nonneg_left (by linarith) hc)

/-- For $\alpha, \beta \in [0, 1)$, unit-interval $S_{2a}$-reducibility is equivalent to real-line
$S_{2a}$-reducibility (`Computability.IsS2aReducible`). -/
theorem unitS2aReducible_iff_isS2aReducible {α β : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    UnitS2aReducible α β ↔ Computability.IsS2aReducible α β :=
  (exists_congr fun _ ↦ unitS2aReducibleWith_iff_isS2aReducibleWith hα hβ).trans
    Computability.isS2aReducible_iff.symm

/-- Positive non-vacuity witness for `UnitS2aReducible`. -/
theorem exists_unitS2aReducible : ∃ α β : ℝ, UnitS2aReducible α β :=
  ⟨0, 0, UnitS2aReducible.refl
    (by
      simpa only [Rat.cast_zero] using
        isUnitComputablyApproximable_ratCast ⟨le_rfl, zero_lt_one⟩)⟩

/-- Negative non-tautology witness for `UnitS2aReducible` in $[0, 1)$. -/
theorem exists_not_unitS2aReducible :
    ∃ α β : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ UnitS2aReducible α β :=
  let ⟨α, hα, hnot⟩ := exists_not_isUnitComputablyApproximable
  ⟨α, α, hα, hα, fun ⟨_, hc⟩ ↦ hnot hc.isUnitComputablyApproximable_left⟩

/-- Intended non-rational witness in $(0, 1 / 2]$ simultaneously satisfying unit-interval
computable approximability, Solovay self-reducibility, and $S_{2a}$ self-reducibility while
failing right-computability. -/
theorem exists_nonrational_unit_witness :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ IsUnitLeftComputable τ ∧ ¬ IsUnitRightComputable τ ∧
      IsUnitComputablyApproximable τ ∧ UnitSolovayReducible τ τ ∧ UnitS2aReducible τ τ := by
  obtain ⟨τ, h0, hhalf, hL, hnotR⟩ := exists_isUnitLeftComputable_and_not_isUnitRightComputable
  have hCA := hL.isUnitComputablyApproximable
  exact ⟨τ, h0, hhalf, hL, hnotR, hCA, UnitSolovayReducible.refl hL.mem_Ico,
    UnitS2aReducible.refl hCA⟩

end UnitS2aReducibility

end Papers.arxiv_2408_04074

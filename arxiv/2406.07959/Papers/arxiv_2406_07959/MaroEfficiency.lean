module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ExternalStability
public import Papers.arxiv_2406_07959.MroEfficiency

/-!
# Multicriteria Adjustable Robust Optimization Efficiency Concepts (Section 3)

Formalization of the `MARO` efficiency concepts and structural results in Section 3 of
*Multicriteria Adjustable Robustness* (`arXiv:2406.07959v1`, Halser et al.):

- **Inner wait-and-see Pareto front**: `maroInnerFront` (`f(x, u, Y(x, u)_E)`),
  `maroInnerImage` (`f(x, u, Y(x, u))`), and compact external stability
  `exists_mem_maroInnerFront_le_of_isCompact`.
- **MARO efficiency predicates (Definition 7)**:
  `IsStrictlyFlimsyMaroEfficient`, `IsWeaklyFlimsyMaroEfficient`,
  `IsStrictlyHighlyMaroEfficient`, `IsWeaklyHighlyMaroEfficient`, and
  `IsStrictlyMultiScenarioMaroEfficient`.
- **Implication hierarchy and joint-MCO characterization (Remark 8)**: strict-to-weak and
  highly-to-flimsy / multi-scenario implications, plus joint multi-criteria optimization
  sufficiency for weak flimsy `MARO`-efficiency under `<^l`.
- **Singleton uncertainty coherence and image invariance (Remark 9)**: coincidence of flimsy,
  highly, and multi-scenario `MARO`-efficiency on singleton uncertainty sets `{u₀}`, and
  external-stability invariance replacing `maroInnerFront` by `maroInnerImage` for `.lower` and
  `.scalarMin w` (`∀ i, 0 ≤ w i`), noting failure in both directions for `.upper`.
- **Singleton wait-and-see reductions to MRO (Lemma 10)**: exact equivalences between `MARO`- and
  `MRO`-efficiency for `SetOrderSpec.upper` and `SetOrderSpec.lower`, and forward `MARO ⇒ MRO`
  implications for `SetOrderSpec.scalarMin w` (`w ∈ semiPosCone ι`).

## Main declarations

- `maroInnerFront`, `maroInnerImage`, `exists_mem_maroInnerFront_le_of_isCompact`.
- `IsStrictlyFlimsyMaroEfficient`, `IsWeaklyFlimsyMaroEfficient`,
  `IsStrictlyHighlyMaroEfficient`, `IsWeaklyHighlyMaroEfficient`,
  `IsStrictlyMultiScenarioMaroEfficient`.
- `IsStrictlyFlimsyMaroEfficient.isWeaklyFlimsyMaroEfficient`,
  `IsStrictlyHighlyMaroEfficient.isWeaklyHighlyMaroEfficient`,
  `IsStrictlyHighlyMaroEfficient.isStrictlyFlimsyMaroEfficient`,
  `IsWeaklyHighlyMaroEfficient.isWeaklyFlimsyMaroEfficient`,
  `IsStrictlyHighlyMaroEfficient.isStrictlyMultiScenarioMaroEfficient`,
  `isWeaklyFlimsyMaroEfficient_lower_of_joint_isWeaklyEfficient`,
  `isWeaklyFlimsyMaroEfficient_lower_of_joint_isEfficient`.
- `isStrictlyFlimsyMaroEfficient_singleton_iff_highly`,
  `isStrictlyFlimsyMaroEfficient_singleton_iff_multiScenario`,
  `isWeaklyFlimsyMaroEfficient_singleton_iff_highly`,
  `isStrictlyFlimsyMaroEfficient_lower_singleton_iff_image`,
  `isWeaklyFlimsyMaroEfficient_lower_singleton_iff_image`,
  `isStrictlyFlimsyMaroEfficient_scalarMin_singleton_iff_image`,
  `isWeaklyFlimsyMaroEfficient_scalarMin_singleton_iff_image`.
- `isStrictlyFlimsyRobustEfficient_iff_maro_upper`,
  `isStrictlyFlimsyRobustEfficient_iff_maro_lower`,
  `isWeaklyFlimsyRobustEfficient_iff_maro_upper`,
  `isWeaklyFlimsyRobustEfficient_iff_maro_lower`,
  `isStrictlyHighlyRobustEfficient_iff_maro_upper`,
  `isStrictlyHighlyRobustEfficient_iff_maro_lower`,
  `isWeaklyHighlyRobustEfficient_iff_maro_upper`,
  `isWeaklyHighlyRobustEfficient_iff_maro_lower`,
  `isStrictlyMultiScenarioEfficient_iff_maro_upper`,
  `isStrictlyMultiScenarioEfficient_iff_maro_lower`,
  `IsStrictlyFlimsyMaroEfficient.isStrictlyFlimsyRobustEfficient`,
  `IsWeaklyFlimsyMaroEfficient.isWeaklyFlimsyRobustEfficient`,
  `IsStrictlyHighlyMaroEfficient.isStrictlyHighlyRobustEfficient`,
  `IsWeaklyHighlyMaroEfficient.isWeaklyHighlyRobustEfficient`,
  `IsStrictlyMultiScenarioMaroEfficient.isStrictlyMultiScenarioEfficient`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2406.07959v1`, Section 3):
- Eq. (MARO) and inner front (`lines 357–397`): `maroInnerFront`, `maroInnerImage`,
  `exists_mem_maroInnerFront_le_of_isCompact`.
- Definition 7 (`lines 399–416`): `IsStrictlyFlimsyMaroEfficient`,
  `IsWeaklyFlimsyMaroEfficient`, `IsStrictlyHighlyMaroEfficient`, `IsWeaklyHighlyMaroEfficient`,
  `IsStrictlyMultiScenarioMaroEfficient`.
- Remark 8 (`lines 420–430`), Remark 9 (`lines 434–444`), Lemma 10 (`lines 446–462`).

## Formalization Notes

- **Remark 9 (`lines 434–444`)**: the displayed singleton-uncertainty comparison reverses `x` and
  `x'` relative to Definition 7, and replacing `maroInnerFront` by `maroInnerImage` holds for
  `.lower` and `.scalarMin w` (`∀ i, 0 ≤ w i`) under restored `(x', x)` order but fails in both
  directions for `.upper` (counterexamples `remark9_arg_order_counterexample` and
  `remark9_upper_image_counterexample` in `SmaroAndFigures.lean`).
- **Lemma 10 (`line 457`)**: specifies the forward `MARO ⇒ MRO` direction for `.scalarMin w`
  (`lemma10_scalarMin_forward_counterexample` in `SmaroAndFigures.lean`).
-/

public section

namespace Papers.arxiv_2406_07959

open Multiobjective

/-! ### Standing MARO inner front and MARO efficiency -/

section MaroFront

/-- Wait-and-see Pareto front `paretoFront (Y x u) (f x u)` at `(x, u)`. -/
@[expose]
def maroInnerFront {X Ω W ι : Type*} (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (x : X) (u : Ω) : Set (ι → ℝ) := paretoFront (Y x u) (f x u)

theorem maroInnerFront_def {X Ω W ι : Type*} (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroInnerFront Y f = fun x u ↦ paretoFront (Y x u) (f x u) := rfl

@[grind =]
theorem maroInnerFront_apply {X Ω W ι : Type*} (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (x : X) (u : Ω) : maroInnerFront Y f x u = paretoFront (Y x u) (f x u) := rfl

/-- Unreduced wait-and-see objective image `f x u '' Y x u`. -/
@[expose]
def maroInnerImage {X Ω W ι : Type*} (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (x : X) (u : Ω) : Set (ι → ℝ) := f x u '' Y x u

theorem maroInnerImage_def {X Ω W ι : Type*} (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroInnerImage Y f = fun x u ↦ f x u '' Y x u := rfl

@[simp, grind =]
theorem maroInnerImage_apply {X Ω W ι : Type*} (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (x : X) (u : Ω) : maroInnerImage Y f x u = f x u '' Y x u := rfl

/-- `maroInnerFront Y f x u` is contained in `maroInnerImage Y f x u`. -/
theorem maroInnerFront_subset_maroInnerImage {X Ω W ι : Type*} (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) :
    maroInnerFront Y f x u ⊆ maroInnerImage Y f x u :=
  paretoFront_subset_image (Y x u) (f x u)

/-- Singleton reduction for `maroInnerFront` from an equality `Y x u = {y₀}`. -/
theorem maroInnerFront_eq_singleton {X Ω W ι : Type*} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω} {y₀ : W} (hY : Y x u = {y₀}) :
    maroInnerFront Y f x u = {f x u y₀} := by
  ext z; simp only [maroInnerFront_apply, mem_paretoFront_iff, hY, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨y, hy, rfl⟩; rw [hy.mem],
    fun hz ↦ ⟨y₀, isEfficient_singleton (f x u) y₀, hz.symm⟩⟩

@[simp]
theorem maroInnerFront_singleton {X Ω W ι : Type*} (y_fn : X → Ω → W)
    (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) :
    maroInnerFront (fun x' u' ↦ {y_fn x' u'}) f x u = {f x u (y_fn x u)} :=
  maroInnerFront_eq_singleton rfl

/-- External stability of `maroInnerFront Y f x u` inside `maroInnerImage Y f x u` when `Y x u`
is compact, `ι` is finite, and `y ↦ f x u y i` is continuous on `Y x u`. -/
theorem exists_mem_maroInnerFront_le_of_isCompact {X Ω W ι : Type*} [TopologicalSpace W]
    [Finite ι] {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    {z : ι → ℝ} (hz : z ∈ maroInnerImage Y f x u) :
    ∃ e ∈ maroInnerFront Y f x u, e ≤ z := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨yStar, hyStar, hle⟩ := exists_isEfficient_le_of_isCompact hY hf hy
  exact ⟨f x u yStar, ⟨yStar, hyStar, rfl⟩, hle⟩

end MaroFront

section MaroDefs

variable {X Ω W ι : Type*} [Fintype ι]

/-- `x` is strictly flimsy MARO-efficient for `s : SetOrderSpec ι` on `(S, U, Y, f)`. -/
@[expose]
def IsStrictlyFlimsyMaroEfficient (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ s.le (maroInnerFront Y f x' u) (maroInnerFront Y f x u)

theorem isStrictlyFlimsyMaroEfficient_def (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyFlimsyMaroEfficient s S U Y f x =
      (x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.le (maroInnerFront Y f x' u) (maroInnerFront Y f x u)) := rfl

@[simp, grind =]
theorem isStrictlyFlimsyMaroEfficient_iff {s : SetOrderSpec ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyFlimsyMaroEfficient s S U Y f x ↔
      x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.le (maroInnerFront Y f x' u) (maroInnerFront Y f x u) := Iff.rfl

/-- `x` is weakly flimsy MARO-efficient for `s : SetOrderSpec ι` on `(S, U, Y, f)`. -/
@[expose]
def IsWeaklyFlimsyMaroEfficient (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ s.lt (maroInnerFront Y f x' u) (maroInnerFront Y f x u)

theorem isWeaklyFlimsyMaroEfficient_def (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyFlimsyMaroEfficient s S U Y f x =
      (x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.lt (maroInnerFront Y f x' u) (maroInnerFront Y f x u)) := rfl

@[simp, grind =]
theorem isWeaklyFlimsyMaroEfficient_iff {s : SetOrderSpec ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyFlimsyMaroEfficient s S U Y f x ↔
      x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.lt (maroInnerFront Y f x' u) (maroInnerFront Y f x u) := Iff.rfl

/-- `x` is strictly highly MARO-efficient for `s : SetOrderSpec ι` on `(S, U, Y, f)`. -/
@[expose]
def IsStrictlyHighlyMaroEfficient (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ s.le (maroInnerFront Y f x' u) (maroInnerFront Y f x u)

theorem isStrictlyHighlyMaroEfficient_def (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyHighlyMaroEfficient s S U Y f x =
      (x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.le (maroInnerFront Y f x' u) (maroInnerFront Y f x u)) := rfl

@[simp, grind =]
theorem isStrictlyHighlyMaroEfficient_iff {s : SetOrderSpec ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyHighlyMaroEfficient s S U Y f x ↔
      x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.le (maroInnerFront Y f x' u) (maroInnerFront Y f x u) := Iff.rfl

/-- `x` is weakly highly MARO-efficient for `s : SetOrderSpec ι` on `(S, U, Y, f)`. -/
@[expose]
def IsWeaklyHighlyMaroEfficient (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ s.lt (maroInnerFront Y f x' u) (maroInnerFront Y f x u)

theorem isWeaklyHighlyMaroEfficient_def (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyHighlyMaroEfficient s S U Y f x =
      (x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.lt (maroInnerFront Y f x' u) (maroInnerFront Y f x u)) := rfl

@[simp, grind =]
theorem isWeaklyHighlyMaroEfficient_iff {s : SetOrderSpec ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyHighlyMaroEfficient s S U Y f x ↔
      x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x →
        ¬ s.lt (maroInnerFront Y f x' u) (maroInnerFront Y f x u) := Iff.rfl

/-- `x` is strictly multi-scenario MARO-efficient for `s : SetOrderSpec ι` on `(S, U, Y, f)`. -/
@[expose]
def IsStrictlyMultiScenarioMaroEfficient (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ SetMapLe s U (maroInnerFront Y f x') (maroInnerFront Y f x)

theorem isStrictlyMultiScenarioMaroEfficient_def (s : SetOrderSpec ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyMultiScenarioMaroEfficient s S U Y f x =
      (x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ SetMapLe s U (maroInnerFront Y f x') (maroInnerFront Y f x)) := rfl

@[simp, grind =]
theorem isStrictlyMultiScenarioMaroEfficient_iff {s : SetOrderSpec ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyMultiScenarioMaroEfficient s S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ SetMapLe s U (maroInnerFront Y f x') (maroInnerFront Y f x) := Iff.rfl

end MaroDefs

/-! ### Remark 8: MARO efficiency hierarchy and joint-MCO best-case characterization -/

section Remark8

variable {X Ω W ι : Type*} [Fintype ι]

/-- Remark 8: strict flimsy MARO-efficiency implies weak flimsy MARO-efficiency unconditionally. -/
theorem IsStrictlyFlimsyMaroEfficient.isWeaklyFlimsyMaroEfficient {s : SetOrderSpec ι}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyFlimsyMaroEfficient s S U Y f x) :
    IsWeaklyFlimsyMaroEfficient s S U Y f x :=
  let ⟨hx, u, hu, hnot⟩ := h
  ⟨hx, u, hu, fun x' hx' hne hlt ↦ hnot x' hx' hne (SetOrderSpec.le_of_lt hlt)⟩

/-- Remark 8: strict highly MARO-efficiency implies weak highly MARO-efficiency unconditionally. -/
theorem IsStrictlyHighlyMaroEfficient.isWeaklyHighlyMaroEfficient {s : SetOrderSpec ι}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyHighlyMaroEfficient s S U Y f x) :
    IsWeaklyHighlyMaroEfficient s S U Y f x :=
  ⟨h.1, fun u hu x' hx' hne hlt ↦ h.2 u hu x' hx' hne (SetOrderSpec.le_of_lt hlt)⟩

/-- Remark 8: when `U` is nonempty, strict highly MARO-efficiency implies strict flimsy
MARO-efficiency. -/
theorem IsStrictlyHighlyMaroEfficient.isStrictlyFlimsyMaroEfficient {s : SetOrderSpec ι}
    {S : Set X} {U : Set Ω} (hU : U.Nonempty) {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {x : X} (h : IsStrictlyHighlyMaroEfficient s S U Y f x) :
    IsStrictlyFlimsyMaroEfficient s S U Y f x :=
  let ⟨u₀, hu₀⟩ := hU; ⟨h.1, u₀, hu₀, h.2 u₀ hu₀⟩

/-- Remark 8: when `U` is nonempty, weak highly MARO-efficiency implies weak flimsy
MARO-efficiency. -/
theorem IsWeaklyHighlyMaroEfficient.isWeaklyFlimsyMaroEfficient {s : SetOrderSpec ι}
    {S : Set X} {U : Set Ω} (hU : U.Nonempty) {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {x : X} (h : IsWeaklyHighlyMaroEfficient s S U Y f x) :
    IsWeaklyFlimsyMaroEfficient s S U Y f x :=
  let ⟨u₀, hu₀⟩ := hU; ⟨h.1, u₀, hu₀, h.2 u₀ hu₀⟩

/-- Remark 8: when `U` is nonempty, strict highly MARO-efficiency implies strict multi-scenario
MARO-efficiency. -/
theorem IsStrictlyHighlyMaroEfficient.isStrictlyMultiScenarioMaroEfficient {s : SetOrderSpec ι}
    {S : Set X} {U : Set Ω} (hU : U.Nonempty) {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {x : X} (h : IsStrictlyHighlyMaroEfficient s S U Y f x) :
    IsStrictlyMultiScenarioMaroEfficient s S U Y f x :=
  let ⟨u₀, hu₀⟩ := hU
  ⟨h.1, fun x' hx' hne hmap ↦ h.2 u₀ hu₀ x' hx' hne (setMapLe_iff.mp hmap u₀ hu₀)⟩

/-- If `(x, u₀, y₀)` is weakly Pareto efficient on the joint feasible set
`{(x', u', y') | x' ∈ S ∧ u' ∈ U ∧ y' ∈ Y x' u'}` with `Y x u₀` compact and `f x u₀ ·` continuous,
then `x` is weakly flimsy MARO-efficient for `.lower`. -/
theorem isWeaklyFlimsyMaroEfficient_lower_of_joint_isWeaklyEfficient [TopologicalSpace W]
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u₀ : Ω}
    {y₀ : W} (hY : IsCompact (Y x u₀))
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u₀ y i) (Y x u₀))
    (hjoint :
      IsWeaklyEfficient {p : X × Ω × W | p.1 ∈ S ∧ p.2.1 ∈ U ∧ p.2.2 ∈ Y p.1 p.2.1}
        (fun p ↦ f p.1 p.2.1 p.2.2) (x, u₀, y₀)) :
    IsWeaklyFlimsyMaroEfficient .lower S U Y f x := by
  obtain ⟨hxS, hu₀U, hy₀Y⟩ := hjoint.mem
  obtain ⟨y₁, hy₁, hle⟩ := exists_isEfficient_le_of_isCompact hY hf hy₀Y
  refine ⟨hxS, u₀, hu₀U, fun x' hx' _ hlt ↦ ?_⟩
  rw [SetOrderSpec.lt_lower, setLowerLt_iff] at hlt
  obtain ⟨b, hb, hdom⟩ := hlt (f x u₀ y₁) ⟨y₁, hy₁, rfl⟩
  obtain ⟨y', hy', rfl⟩ := hb
  refine hjoint.not_stronglyDominates (u := (x', u₀, y'))
    ⟨hx', hu₀U, paretoSet_subset (Y x' u₀) (f x' u₀) hy'⟩ fun i ↦
    lt_of_lt_of_le (stronglyDominates_iff.mp hdom i) (hle i)

/-- On `[Nonempty ι]`, joint Pareto efficiency of `(x, u₀, y₀)` implies weak flimsy
MARO-efficiency of `x` for `.lower` without compactness on `W`. -/
theorem isWeaklyFlimsyMaroEfficient_lower_of_joint_isEfficient [Nonempty ι] {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u₀ : Ω} {y₀ : W}
    (hjoint :
      IsEfficient {p : X × Ω × W | p.1 ∈ S ∧ p.2.1 ∈ U ∧ p.2.2 ∈ Y p.1 p.2.1}
        (fun p ↦ f p.1 p.2.1 p.2.2) (x, u₀, y₀)) :
    IsWeaklyFlimsyMaroEfficient .lower S U Y f x := by
  obtain ⟨hxS, hu₀U, hy₀Y⟩ := hjoint.mem
  have hy₀E : y₀ ∈ paretoSet (Y x u₀) (f x u₀) :=
    ⟨hy₀Y, fun y' hy' hlt ↦ hjoint.not_lt (u := (x, u₀, y')) ⟨hxS, hu₀U, hy'⟩ hlt⟩
  refine ⟨hxS, u₀, hu₀U, fun x' hx' _ hlt ↦ ?_⟩
  rw [SetOrderSpec.lt_lower, setLowerLt_iff] at hlt
  obtain ⟨b, hb, hdom⟩ := hlt (f x u₀ y₀) ⟨y₀, hy₀E, rfl⟩
  obtain ⟨y', hy', rfl⟩ := hb
  exact hjoint.not_lt (u := (x', u₀, y'))
    ⟨hx', hu₀U, paretoSet_subset (Y x' u₀) (f x' u₀) hy'⟩ hdom.lt

end Remark8

/-! ### Remark 9: Singleton uncertainty coherence and external-stability invariance -/

section Remark9

variable {X Ω W ι : Type*} [Fintype ι]

/-- On `{u₀}`, strict flimsy MARO-efficiency reduces to non-dominance at `u₀`. -/
theorem isStrictlyFlimsyMaroEfficient_singleton_iff {s : SetOrderSpec ι} {S : Set X} {u₀ : Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyFlimsyMaroEfficient s S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ s.le (maroInnerFront Y f x' u₀) (maroInnerFront Y f x u₀) := by
  simp only [isStrictlyFlimsyMaroEfficient_iff, Set.mem_singleton_iff, exists_eq_left]

/-- On `{u₀}`, strict highly MARO-efficiency reduces to non-dominance at `u₀`. -/
theorem isStrictlyHighlyMaroEfficient_singleton_iff {s : SetOrderSpec ι} {S : Set X} {u₀ : Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyHighlyMaroEfficient s S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ s.le (maroInnerFront Y f x' u₀) (maroInnerFront Y f x u₀) := by
  simp only [isStrictlyHighlyMaroEfficient_iff, Set.mem_singleton_iff, forall_eq]

/-- On `{u₀}`, strict multi-scenario MARO-efficiency reduces to non-dominance at `u₀`. -/
theorem isStrictlyMultiScenarioMaroEfficient_singleton_iff {s : SetOrderSpec ι} {S : Set X}
    {u₀ : Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyMultiScenarioMaroEfficient s S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ s.le (maroInnerFront Y f x' u₀) (maroInnerFront Y f x u₀) := by
  simp only [isStrictlyMultiScenarioMaroEfficient_iff, setMapLe_iff, Set.mem_singleton_iff,
    forall_eq]

/-- Remark 9 coherence: on `{u₀}`, strict flimsy and strict highly MARO-efficiency coincide. -/
theorem isStrictlyFlimsyMaroEfficient_singleton_iff_highly {s : SetOrderSpec ι} {S : Set X}
    {u₀ : Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyFlimsyMaroEfficient s S {u₀} Y f x ↔
      IsStrictlyHighlyMaroEfficient s S {u₀} Y f x :=
  isStrictlyFlimsyMaroEfficient_singleton_iff.trans isStrictlyHighlyMaroEfficient_singleton_iff.symm

/-- Remark 9 coherence: on `{u₀}`, strict flimsy and strict multi-scenario MARO-efficiency
coincide. -/
theorem isStrictlyFlimsyMaroEfficient_singleton_iff_multiScenario {s : SetOrderSpec ι} {S : Set X}
    {u₀ : Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyFlimsyMaroEfficient s S {u₀} Y f x ↔
      IsStrictlyMultiScenarioMaroEfficient s S {u₀} Y f x :=
  isStrictlyFlimsyMaroEfficient_singleton_iff.trans
    isStrictlyMultiScenarioMaroEfficient_singleton_iff.symm

/-- Remark 9 coherence: on `{u₀}`, weak flimsy and weak highly MARO-efficiency coincide. -/
theorem isWeaklyFlimsyMaroEfficient_singleton_iff_highly {s : SetOrderSpec ι} {S : Set X}
    {u₀ : Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyFlimsyMaroEfficient s S {u₀} Y f x ↔
      IsWeaklyHighlyMaroEfficient s S {u₀} Y f x := by
  simp only [isWeaklyFlimsyMaroEfficient_iff, isWeaklyHighlyMaroEfficient_iff,
    Set.mem_singleton_iff, exists_eq_left, forall_eq]

omit [Fintype ι] in
private lemma maro_ext_stab [TopologicalSpace W] [Finite ι]
    {S : Set X} {u₀ : Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} (hY : ∀ x' ∈ S, IsCompact (Y x' u₀))
    (hf : ∀ x' ∈ S, ∀ i, ContinuousOn (fun y ↦ f x' u₀ y i) (Y x' u₀)) {x' : X} (hx' : x' ∈ S) :
    ∀ z ∈ maroInnerImage Y f x' u₀, ∃ e ∈ maroInnerFront Y f x' u₀, e ≤ z :=
  fun _ hz ↦ exists_mem_maroInnerFront_le_of_isCompact (hY x' hx') (hf x' hx') hz

/-- Remark 9 (`.lower` strict image invariance): on `{u₀}` with compact `Y · u₀` and continuous
`f · u₀`, strict `.lower` MARO-efficiency is unchanged when `maroInnerFront` is replaced by
`maroInnerImage` with `x'` on the left and `x` on the right. -/
theorem isStrictlyFlimsyMaroEfficient_lower_singleton_iff_image [TopologicalSpace W] {S : Set X}
    {u₀ : Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    (hY : ∀ x' ∈ S, IsCompact (Y x' u₀))
    (hf : ∀ x' ∈ S, ∀ i, ContinuousOn (fun y ↦ f x' u₀ y i) (Y x' u₀)) {x : X} :
    IsStrictlyFlimsyMaroEfficient .lower S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ SetLowerLe (maroInnerImage Y f x' u₀) (maroInnerImage Y f x u₀) := by
  rw [isStrictlyFlimsyMaroEfficient_singleton_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [SetOrderSpec.le_lower, setLowerLe_congr_of_externalStability
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx')
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx)]

/-- Remark 9 (`.lower` weak image invariance): on `{u₀}` with compact `Y · u₀` and continuous
`f · u₀`, weak `.lower` MARO-efficiency is unchanged when `maroInnerFront` is replaced by
`maroInnerImage` with `x'` on the left and `x` on the right. -/
theorem isWeaklyFlimsyMaroEfficient_lower_singleton_iff_image [TopologicalSpace W] {S : Set X}
    {u₀ : Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    (hY : ∀ x' ∈ S, IsCompact (Y x' u₀))
    (hf : ∀ x' ∈ S, ∀ i, ContinuousOn (fun y ↦ f x' u₀ y i) (Y x' u₀)) {x : X} :
    IsWeaklyFlimsyMaroEfficient .lower S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ SetLowerLt (maroInnerImage Y f x' u₀) (maroInnerImage Y f x u₀) := by
  simp only [isWeaklyFlimsyMaroEfficient_iff, Set.mem_singleton_iff, exists_eq_left]
  refine and_congr_right fun hx ↦ forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [SetOrderSpec.lt_lower, setLowerLt_congr_of_externalStability
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx')
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx)]

/-- Remark 9 (`scalarMin` strict image invariance): on `{u₀}` with compact `Y · u₀`, continuous
`f · u₀`, and `∀ i, 0 ≤ w i`, strict `.scalarMin w` MARO-efficiency is unchanged when
`maroInnerFront` is replaced by `maroInnerImage` with `x'` on the left and `x` on the right. -/
theorem isStrictlyFlimsyMaroEfficient_scalarMin_singleton_iff_image [TopologicalSpace W]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Set X} {u₀ : Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} (hY : ∀ x' ∈ S, IsCompact (Y x' u₀))
    (hf : ∀ x' ∈ S, ∀ i, ContinuousOn (fun y ↦ f x' u₀ y i) (Y x' u₀)) {x : X} :
    IsStrictlyFlimsyMaroEfficient (.scalarMin w) S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ SetScalarMinLe w (maroInnerImage Y f x' u₀) (maroInnerImage Y f x u₀) := by
  rw [isStrictlyFlimsyMaroEfficient_singleton_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [SetOrderSpec.le_scalarMin, setScalarMinLe_congr_of_externalStability hw
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx')
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx)]

/-- Remark 9 (`scalarMin` weak image invariance): on `{u₀}` with compact `Y · u₀`, continuous
`f · u₀`, and `∀ i, 0 ≤ w i`, weak `.scalarMin w` MARO-efficiency is unchanged when
`maroInnerFront` is replaced by `maroInnerImage` with `x'` on the left and `x` on the right. -/
theorem isWeaklyFlimsyMaroEfficient_scalarMin_singleton_iff_image [TopologicalSpace W]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Set X} {u₀ : Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} (hY : ∀ x' ∈ S, IsCompact (Y x' u₀))
    (hf : ∀ x' ∈ S, ∀ i, ContinuousOn (fun y ↦ f x' u₀ y i) (Y x' u₀)) {x : X} :
    IsWeaklyFlimsyMaroEfficient (.scalarMin w) S {u₀} Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ SetScalarMinLt w (maroInnerImage Y f x' u₀) (maroInnerImage Y f x u₀) := by
  simp only [isWeaklyFlimsyMaroEfficient_iff, Set.mem_singleton_iff, exists_eq_left]
  refine and_congr_right fun hx ↦ forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [SetOrderSpec.lt_scalarMin, setScalarMinLt_congr_of_externalStability hw
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx')
    (maroInnerFront_subset_maroInnerImage _ _ _ _) (maro_ext_stab hY hf hx)]

end Remark9

/-! ### Lemma 10: Singleton wait-and-see reduction and scalar-minimum direction -/

section Lemma10

private lemma maroInnerFront_mem_eq {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    (f : X → Ω → W → ι → ℝ) {x' : X} (hx' : x' ∈ S) {u : Ω} (hu : u ∈ U) :
    maroInnerFront Y f x' u = {f x' u (y_fn x' u)} :=
  maroInnerFront_eq_singleton (hY x' hx' u hu)

variable {X Ω W ι : Type*} [Fintype ι]

/-- Lemma 10 (strict flimsy, `.upper`): singleton wait-and-see equivalence for `.upper`. -/
theorem isStrictlyFlimsyRobustEfficient_iff_maro_upper {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyFlimsyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsStrictlyFlimsyMaroEfficient .upper S U Y f x := by
  rw [isStrictlyFlimsyRobustEfficient_iff, isStrictlyFlimsyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ exists_congr fun u ↦ and_congr_right fun hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.le_upper_singleton_iff]

/-- Lemma 10 (strict flimsy, `.lower`): singleton wait-and-see equivalence for `.lower`. -/
theorem isStrictlyFlimsyRobustEfficient_iff_maro_lower {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyFlimsyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsStrictlyFlimsyMaroEfficient .lower S U Y f x := by
  rw [isStrictlyFlimsyRobustEfficient_iff, isStrictlyFlimsyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ exists_congr fun u ↦ and_congr_right fun hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.le_lower_singleton_iff]

/-- Lemma 10 (weak flimsy, `.upper`): singleton wait-and-see equivalence for `.upper`. -/
theorem isWeaklyFlimsyRobustEfficient_iff_maro_upper [Nonempty ι] {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyFlimsyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsWeaklyFlimsyMaroEfficient .upper S U Y f x := by
  rw [isWeaklyFlimsyRobustEfficient_iff_ne, isWeaklyFlimsyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ exists_congr fun u ↦ and_congr_right fun hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.lt_upper_singleton_iff]

/-- Lemma 10 (weak flimsy, `.lower`): singleton wait-and-see equivalence for `.lower`. -/
theorem isWeaklyFlimsyRobustEfficient_iff_maro_lower [Nonempty ι] {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyFlimsyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsWeaklyFlimsyMaroEfficient .lower S U Y f x := by
  rw [isWeaklyFlimsyRobustEfficient_iff_ne, isWeaklyFlimsyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ exists_congr fun u ↦ and_congr_right fun hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.lt_lower_singleton_iff]

/-- Lemma 10 (strict highly, `.upper`): singleton wait-and-see equivalence for `.upper`. -/
theorem isStrictlyHighlyRobustEfficient_iff_maro_upper {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyHighlyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsStrictlyHighlyMaroEfficient .upper S U Y f x := by
  rw [isStrictlyHighlyRobustEfficient_iff, isStrictlyHighlyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun u hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.le_upper_singleton_iff]

/-- Lemma 10 (strict highly, `.lower`): singleton wait-and-see equivalence for `.lower`. -/
theorem isStrictlyHighlyRobustEfficient_iff_maro_lower {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyHighlyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsStrictlyHighlyMaroEfficient .lower S U Y f x := by
  rw [isStrictlyHighlyRobustEfficient_iff, isStrictlyHighlyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun u hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.le_lower_singleton_iff]

/-- Lemma 10 (weak highly, `.upper`): singleton wait-and-see equivalence for `.upper`. -/
theorem isWeaklyHighlyRobustEfficient_iff_maro_upper [Nonempty ι] {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyHighlyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsWeaklyHighlyMaroEfficient .upper S U Y f x := by
  rw [isWeaklyHighlyRobustEfficient_iff_ne, isWeaklyHighlyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun u hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.lt_upper_singleton_iff]

/-- Lemma 10 (weak highly, `.lower`): singleton wait-and-see equivalence for `.lower`. -/
theorem isWeaklyHighlyRobustEfficient_iff_maro_lower [Nonempty ι] {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyHighlyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsWeaklyHighlyMaroEfficient .lower S U Y f x := by
  rw [isWeaklyHighlyRobustEfficient_iff_ne, isWeaklyHighlyMaroEfficient_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun u hu ↦
    forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦ ?_
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    SetOrderSpec.lt_lower_singleton_iff]

/-- Lemma 10 (strict multi-scenario, `.upper`): singleton wait-and-see equivalence for `.upper`. -/
theorem isStrictlyMultiScenarioEfficient_iff_maro_upper {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyMultiScenarioEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsStrictlyMultiScenarioMaroEfficient .upper S U Y f x := by
  simp only [isStrictlyMultiScenarioEfficient_iff, isStrictlyMultiScenarioMaroEfficient_iff,
    fnWeaklyDominatesOn_iff, setMapLe_iff, SetOrderSpec.le_upper]
  refine and_congr_right fun hx ↦ forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦
    not_congr (forall₂_congr fun u hu ↦ ?_)
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    setUpperLe_singleton_iff]

/-- Lemma 10 (strict multi-scenario, `.lower`): singleton wait-and-see equivalence for `.lower`. -/
theorem isStrictlyMultiScenarioEfficient_iff_maro_lower {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {y_fn : X → Ω → W} (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u})
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyMultiScenarioEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x ↔
      IsStrictlyMultiScenarioMaroEfficient .lower S U Y f x := by
  simp only [isStrictlyMultiScenarioEfficient_iff, isStrictlyMultiScenarioMaroEfficient_iff,
    fnWeaklyDominatesOn_iff, setMapLe_iff, SetOrderSpec.le_lower]
  refine and_congr_right fun hx ↦ forall₂_congr fun x' hx' ↦ imp_congr_right fun _ ↦
    not_congr (forall₂_congr fun u hu ↦ ?_)
  rw [maroInnerFront_mem_eq hY f hx' hu, maroInnerFront_mem_eq hY f hx hu,
    setLowerLe_singleton_iff]

/-- Lemma 10 (`scalarMin w`, strict flimsy): for `w ∈ semiPosCone ι` and singleton-valued `Y`,
strict flimsy MARO-efficiency implies strict flimsy robust efficiency. -/
theorem IsStrictlyFlimsyMaroEfficient.isStrictlyFlimsyRobustEfficient {w : ι → ℝ}
    (hw : w ∈ semiPosCone ι) {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {y_fn : X → Ω → W}
    (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u}) {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyFlimsyMaroEfficient (.scalarMin w) S U Y f x) :
    IsStrictlyFlimsyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x := by
  obtain ⟨hx, u, hu, hnot⟩ := h
  refine isStrictlyFlimsyRobustEfficient_iff.mpr
    ⟨hx, u, hu, fun x' hx' hne hle ↦ hnot x' hx' hne ?_⟩
  rw [SetOrderSpec.le_scalarMin, maroInnerFront_mem_eq hY f hx' hu,
    maroInnerFront_mem_eq hY f hx hu]
  exact setScalarMinLe_singleton_of_mem_semiPosCone hw hle

/-- Lemma 10 (`scalarMin w`, weak flimsy): for `w ∈ semiPosCone ι` and singleton-valued `Y`,
weak flimsy MARO-efficiency implies weak flimsy robust efficiency. -/
theorem IsWeaklyFlimsyMaroEfficient.isWeaklyFlimsyRobustEfficient {w : ι → ℝ}
    (hw : w ∈ semiPosCone ι) {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {y_fn : X → Ω → W}
    (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u}) {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsWeaklyFlimsyMaroEfficient (.scalarMin w) S U Y f x) :
    IsWeaklyFlimsyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x := by
  obtain ⟨_, i₀, _⟩ := Pi.lt_def.mp (mem_semiPosCone_iff.mp hw)
  have hne_idx : Nonempty ι := ⟨i₀⟩
  obtain ⟨hx, u, hu, hnot⟩ := h
  refine isWeaklyFlimsyRobustEfficient_iff_ne.mpr
    ⟨hx, u, hu, fun x' hx' hne hdom ↦ hnot x' hx' hne ?_⟩
  rw [SetOrderSpec.lt_scalarMin, maroInnerFront_mem_eq hY f hx' hu,
    maroInnerFront_mem_eq hY f hx hu]
  exact setScalarMinLt_singleton_of_mem_semiPosCone hw hdom

/-- Lemma 10 (`scalarMin w`, strict highly): for `w ∈ semiPosCone ι` and singleton-valued `Y`,
strict highly MARO-efficiency implies strict highly robust efficiency. -/
theorem IsStrictlyHighlyMaroEfficient.isStrictlyHighlyRobustEfficient {w : ι → ℝ}
    (hw : w ∈ semiPosCone ι) {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {y_fn : X → Ω → W}
    (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u}) {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyHighlyMaroEfficient (.scalarMin w) S U Y f x) :
    IsStrictlyHighlyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x := by
  refine isStrictlyHighlyRobustEfficient_iff.mpr
    ⟨h.1, fun u hu x' hx' hne hle ↦ h.2 u hu x' hx' hne ?_⟩
  rw [SetOrderSpec.le_scalarMin, maroInnerFront_mem_eq hY f hx' hu,
    maroInnerFront_mem_eq hY f h.1 hu]
  exact setScalarMinLe_singleton_of_mem_semiPosCone hw hle

/-- Lemma 10 (`scalarMin w`, weak highly): for `w ∈ semiPosCone ι` and singleton-valued `Y`,
weak highly MARO-efficiency implies weak highly robust efficiency. -/
theorem IsWeaklyHighlyMaroEfficient.isWeaklyHighlyRobustEfficient {w : ι → ℝ}
    (hw : w ∈ semiPosCone ι) {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {y_fn : X → Ω → W}
    (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u}) {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsWeaklyHighlyMaroEfficient (.scalarMin w) S U Y f x) :
    IsWeaklyHighlyRobustEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x := by
  obtain ⟨_, i₀, _⟩ := Pi.lt_def.mp (mem_semiPosCone_iff.mp hw)
  have hne_idx : Nonempty ι := ⟨i₀⟩
  refine isWeaklyHighlyRobustEfficient_iff_ne.mpr
    ⟨h.1, fun u hu x' hx' hne hdom ↦ h.2 u hu x' hx' hne ?_⟩
  rw [SetOrderSpec.lt_scalarMin, maroInnerFront_mem_eq hY f hx' hu,
    maroInnerFront_mem_eq hY f h.1 hu]
  exact setScalarMinLt_singleton_of_mem_semiPosCone hw hdom

/-- Lemma 10 (`scalarMin w`, strict multi-scenario): for `w ∈ semiPosCone ι` and
singleton-valued `Y`, strict multi-scenario MARO-efficiency implies strict multi-scenario
efficiency. -/
theorem IsStrictlyMultiScenarioMaroEfficient.isStrictlyMultiScenarioEfficient {w : ι → ℝ}
    (hw : w ∈ semiPosCone ι) {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {y_fn : X → Ω → W}
    (hY : ∀ x' ∈ S, ∀ u ∈ U, Y x' u = {y_fn x' u}) {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyMultiScenarioMaroEfficient (.scalarMin w) S U Y f x) :
    IsStrictlyMultiScenarioEfficient S U (fun x' u ↦ f x' u (y_fn x' u)) x := by
  refine ⟨h.1, fun x' hx' hne hdom ↦ h.2 x' hx' hne (setMapLe_iff.mpr fun u hu ↦ ?_)⟩
  rw [SetOrderSpec.le_scalarMin, maroInnerFront_mem_eq hY f hx' hu,
    maroInnerFront_mem_eq hY f h.1 hu]
  exact setScalarMinLe_singleton_of_mem_semiPosCone hw (hdom u hu)

end Lemma10

end Papers.arxiv_2406_07959

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Fiaschi, Marco Cococcioni,
   "Informed deep hierarchical classification: a non-standard analysis inspired approach",
   arXiv:2409.16956 (v2), https://arxiv.org/abs/2409.16956v2. Original paper copyright (c) 2024
   Lorenzo Fiaschi, Marco Cococcioni ("IEEE is credited as copyright holder of the present
   version of the manuscript"), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import PaperLib.Optimization.Multiobjective.Lexicographic
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Standard Analysis Background and Lexicographic Scalarization

This module formalizes Section 2 of Fiaschi and Cococcioni, *"Informed deep hierarchical
classification: a non-standard analysis inspired approach"* (`arXiv:2409.16956v2`,
`main.tex`, lines 115–218) under standard Lean axioms, using the
hyperreal ordered field `ℝ*` (`Hyperreal`) as the non-Archimedean real closed extension of `ℝ`:

1. **Field extension and canonical nonstandard constants** (`main.tex:115-119`): injectivity and
   strict monotonicity of `Hyperreal.coeRingHom : ℝ →+*o ℝ*`, non-Archimedean order, and `ω`, `ε`
   outside `Set.range Hyperreal.coeRingHom`.
2. **Magnitude classification** (`main.tex:123-133`): formal definitions `IsInfinite`, `IsFinite`,
   `IsArchimedeanFinite`, and `IsInfinitesimal`, together with exact equivalences to
   `ArchimedeanClass.mk` (`< 0`, `= 0`, `≥ 0`, `> 0`), standard-part decomposition, and trichotomy.
3. **Function Extension Theorem and Alpha-Characterization** (`main.tex:137-159`): canonical star
   extension `starExt f := Filter.Germ.map f`, uniqueness among sequence-coherent extensions,
   surjective representation of all hyperreals as values `starExt f Hyperreal.omega`, and all
   displayed algebraic, magnitude, and order examples (`example_alpha_values`, `example_poly_omega`,
   `example_order_omega_epsilon`, `example_rational_source_ne`, `example_rational_repaired`).
4. **Monosemia, real powers of `ω`, series counterexample, and repairs** (`main.tex:161-170`):
   `omegaRpow k` (`ω ^ k`), `IsMonosemium`, order-topology collapse showing every order-convergent
   countable series in `ℝ*` has eventually zero terms and reduces to a finite sum, explicit
   refutation of the monosemium-series claim via `starExt Real.exp (-Hyperreal.omega)`, and
   the repaired leading-term dominance theorem for finite monosemium sums.
5. **Transfer Principle** (`main.tex:176-182`): elementary-embedding transfer between `ℝ` and `ℝ*`
   in the ordered-ring language (`Language.ring.sum Language.order`) and full arbitrary-language
   ultrapower transfer for `FirstOrder.Language.Ultrapower (hyperfilter ℕ) ℝ`.
6. **LMOP and NSA Equivalence** (`main.tex:191-218`): equivalences connecting lexicographic
   multiobjective optimality (`Multiobjective.IsLexMinOn`, `Multiobjective.IsSequentialLexMinOn`,
   `Multiobjective.lexLevelSet`) and hyperreal weighted scalarization
   (`Multiobjective.hyperrealWeightedObj`, `Multiobjective.epsilonWeightedObj`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2409_16956

open Filter PaperLib.Optimization Topology

/-! ### Field extension and canonical nonstandard constants -/

section FieldExtension

/-- The canonical real embedding `Hyperreal.coeRingHom : ℝ →+*o ℝ*` is injective. -/
theorem coeRingHom_injective : Function.Injective (Hyperreal.coeRingHom : ℝ → ℝ*) :=
  fun _ _ h ↦ Hyperreal.coe_eq_coe.mp h

/-- The canonical real embedding `Hyperreal.coeRingHom : ℝ →+*o ℝ*` is strictly monotone. -/
theorem coeRingHom_strictMono : StrictMono (Hyperreal.coeRingHom : ℝ → ℝ*) :=
  fun _ _ h ↦ Hyperreal.coe_lt_coe.mpr h

/-- The infinite element `Hyperreal.omega` does not lie in the image of `ℝ` inside `ℝ*`. -/
theorem omega_notMem_range_coe :
    Hyperreal.omega ∉ Set.range (Hyperreal.coeRingHom : ℝ → ℝ*) := by
  rintro ⟨r, hr⟩
  exact (Hyperreal.coe_lt_omega r).ne hr

/-- The infinitesimal element `Hyperreal.epsilon` does not lie in the image of `ℝ` inside `ℝ*`. -/
theorem epsilon_notMem_range_coe :
    Hyperreal.epsilon ∉ Set.range (Hyperreal.coeRingHom : ℝ → ℝ*) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · have h1 : (r : ℝ*) ≤ 0 := Hyperreal.coe_le_coe.mpr hr0
    have h2 : (r : ℝ*) = Hyperreal.epsilon := hr
    linarith [Hyperreal.epsilon_pos]
  · exact (Hyperreal.epsilon_lt_of_pos hr0).ne' hr

/-- The hyperreal ordered field `ℝ*` is a non-Archimedean ordered field extension of `ℝ`
containing the infinite element `ω = Hyperreal.omega` and its positive reciprocal infinitesimal
`ε = Hyperreal.epsilon = ω⁻¹`, both strictly outside `ℝ`. -/
theorem hyperreal_field_extension :
    Function.Injective (Hyperreal.coeRingHom : ℝ → ℝ*) ∧
      StrictMono (Hyperreal.coeRingHom : ℝ → ℝ*) ∧
      ¬ Archimedean ℝ* ∧
      (∀ r : ℝ, (r : ℝ*) < Hyperreal.omega) ∧
      0 < Hyperreal.epsilon ∧
      Hyperreal.epsilon = Hyperreal.omega⁻¹ ∧
      Hyperreal.epsilon * Hyperreal.omega = 1 ∧
      Hyperreal.omega ∉ Set.range (Hyperreal.coeRingHom : ℝ → ℝ*) ∧
      Hyperreal.epsilon ∉ Set.range (Hyperreal.coeRingHom : ℝ → ℝ*) :=
  ⟨coeRingHom_injective, coeRingHom_strictMono, Hyperreal.not_archimedean,
    Hyperreal.coe_lt_omega, Hyperreal.epsilon_pos, Hyperreal.inv_omega.symm,
    Hyperreal.epsilon_mul_omega, omega_notMem_range_coe, epsilon_notMem_range_coe⟩

end FieldExtension

/-! ### Magnitude definitions and Archimedean-class characterizations -/

section MagnitudeClassification

/-- A hyperreal `x : ℝ*` is infinite if `|x|` strictly exceeds every natural number `(k : ℝ*)`. -/
def IsInfinite (x : ℝ*) : Prop :=
  ∀ k : ℕ, (k : ℝ*) < |x|

/-- Definitional equality for `IsInfinite`. -/
theorem isInfinite_def (x : ℝ*) : IsInfinite x = (∀ k : ℕ, (k : ℝ*) < |x|) := rfl

/-- Logical characterization of `IsInfinite`. -/
@[simp, grind =]
theorem isInfinite_iff {x : ℝ*} : IsInfinite x ↔ ∀ k : ℕ, (k : ℝ*) < |x| := Iff.rfl

/-- Equivalent non-existence characterization `¬ ∃ k : ℕ, |x| < k` for `IsInfinite`. -/
theorem isInfinite_iff_not_exists_lt {x : ℝ*} :
    IsInfinite x ↔ ¬ ∃ k : ℕ, |x| < (k : ℝ*) := by
  refine ⟨fun hx ⟨k, hk⟩ ↦ (hx k).not_gt hk, fun hnot k ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact hnot ⟨k + 1, hle.trans_lt (by norm_cast; omega)⟩

/-- Equivalent non-existence characterization `¬ ∃ k : ℕ, |x| ≤ k` for `IsInfinite`. -/
theorem isInfinite_iff_not_exists_le {x : ℝ*} :
    IsInfinite x ↔ ¬ ∃ k : ℕ, |x| ≤ (k : ℝ*) := by
  refine ⟨fun hx ⟨k, hk⟩ ↦ (hx k).not_ge hk, fun hnot k ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact hnot ⟨k, hle⟩

/-- `x : ℝ*` is infinite if and only if `ArchimedeanClass.mk x < 0`. -/
theorem isInfinite_iff_archimedeanClassMk_lt_zero {x : ℝ*} :
    IsInfinite x ↔ ArchimedeanClass.mk x < 0 := by
  rw [isInfinite_iff, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_lt_mk]
  simp only [abs_one, nsmul_eq_mul, mul_one]

/-- `Hyperreal.omega` is infinite. -/
theorem isInfinite_omega : IsInfinite Hyperreal.omega :=
  isInfinite_iff_archimedeanClassMk_lt_zero.mpr Hyperreal.archimedeanClassMk_omega_neg

/-- No standard real number `(r : ℝ*)` is infinite. -/
theorem not_isInfinite_coe (r : ℝ) : ¬ IsInfinite (r : ℝ*) :=
  isInfinite_iff_archimedeanClassMk_lt_zero.not.mpr
    (not_lt_of_ge (Hyperreal.archimedeanClassMk_coe_nonneg r))

/-- A hyperreal `x : ℝ*` is finite (bounded above and bounded away from zero by positive
naturals) if there exists `k : ℕ+` with `1 / (k : ℝ*) < |x| < (k : ℝ*)`. -/
def IsFinite (x : ℝ*) : Prop :=
  ∃ k : ℕ+, 1 / (k : ℝ*) < |x| ∧ |x| < (k : ℝ*)

/-- Definitional equality for `IsFinite`. -/
theorem isFinite_def (x : ℝ*) :
    IsFinite x = ∃ k : ℕ+, 1 / (k : ℝ*) < |x| ∧ |x| < (k : ℝ*) := rfl

/-- Logical characterization of `IsFinite`. -/
@[simp, grind =]
theorem isFinite_iff {x : ℝ*} :
    IsFinite x ↔ ∃ k : ℕ+, 1 / (k : ℝ*) < |x| ∧ |x| < (k : ℝ*) := Iff.rfl

/-- `IsFinite x` expressed with a positive natural witness `k : ℕ`. -/
theorem isFinite_iff_exists_nat_pos {x : ℝ*} :
    IsFinite x ↔ ∃ k : ℕ, 0 < k ∧ 1 / (k : ℝ*) < |x| ∧ |x| < (k : ℝ*) :=
  ⟨fun ⟨k, h1, h2⟩ ↦ ⟨k.1, k.pos, h1, h2⟩, fun ⟨k, hk, h1, h2⟩ ↦ ⟨⟨k, hk⟩, h1, h2⟩⟩

/-- `IsFinite x` is equivalent to the unguarded `ℕ` condition `∃ k : ℕ, 1 / k < |x| ∧ |x| < k`,
because `k = 0` cannot satisfy `|x| < 0`. -/
theorem isFinite_iff_exists_nat {x : ℝ*} :
    IsFinite x ↔ ∃ k : ℕ, 1 / (k : ℝ*) < |x| ∧ |x| < (k : ℝ*) := by
  refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨k.1, h1, h2⟩, fun ⟨k, h1, h2⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    have h0 : |x| < 0 := by simpa using h2
    exact (abs_nonneg x).not_gt h0
  · exact ⟨⟨k, hk⟩, h1, h2⟩

/-- Every `IsFinite` hyperreal is nonzero. -/
theorem IsFinite.ne_zero {x : ℝ*} (hx : IsFinite x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk, _⟩ := hx
  have hpos : (0 : ℝ*) < 1 / (k : ℝ*) := by positivity
  simp only [abs_zero] at hk
  exact hpos.not_gt hk

/-- `0` does not satisfy `IsFinite`. -/
theorem not_isFinite_zero : ¬ IsFinite 0 := fun h ↦ h.ne_zero rfl

/-- `x : ℝ*` satisfies `IsFinite` if and only if `ArchimedeanClass.mk x = 0`. -/
theorem isFinite_iff_archimedeanClassMk_eq_zero {x : ℝ*} :
    IsFinite x ↔ ArchimedeanClass.mk x = 0 := by
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk_pos : (0 : ℝ*) < (k : ℝ*) := by exact_mod_cast k.pos
    have hmul : (1 : ℝ*) < (k : ℝ*) * |x| := by
      have := mul_lt_mul_of_pos_left h1 hk_pos
      rwa [mul_one_div_cancel hk_pos.ne'] at this
    rw [← ArchimedeanClass.mk_one, ArchimedeanClass.mk_eq_mk]
    refine ⟨⟨k.1, ?_⟩, ⟨k.1, ?_⟩⟩
    · simp only [abs_one, nsmul_eq_mul]; exact hmul.le
    · simp only [abs_one, nsmul_eq_mul, mul_one]; exact h2.le
  · intro hmk
    rw [← ArchimedeanClass.mk_one, ArchimedeanClass.mk_eq_mk] at hmk
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hmk
    simp only [abs_one, nsmul_eq_mul, mul_one] at hm hn
    have habs_pos : 0 < |x| := by
      by_contra hle
      push Not at hle
      have hx0 : |x| = 0 := le_antisymm hle (abs_nonneg x)
      rw [hx0, mul_zero] at hm
      linarith
    let k : ℕ+ := ⟨m + n + 1, Nat.succ_pos _⟩
    have hk_pos : (0 : ℝ*) < (k : ℝ*) := by exact_mod_cast k.pos
    refine ⟨k, ?_, ?_⟩
    · rw [one_div, inv_lt_iff_one_lt_mul₀ hk_pos]
      have hm1 : ((m + 1 : ℕ) : ℝ*) * |x| ≤ (k : ℝ*) * |x| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
        exact_mod_cast (by omega : m + 1 ≤ m + n + 1)
      have hgt1 : 1 < ((m + 1 : ℕ) : ℝ*) * |x| := by
        push_cast
        linarith
      rw [mul_comm]
      exact hgt1.trans_le hm1
    · have hn1 : (n : ℝ*) < (k : ℝ*) := by exact_mod_cast (by omega : n < m + n + 1)
      exact hn.trans_lt hn1

/-- Every nonzero real `(r : ℝ*)` satisfies `IsFinite`. -/
theorem isFinite_coe (r : ℝ) (hr : r ≠ 0) : IsFinite (r : ℝ*) :=
  isFinite_iff_archimedeanClassMk_eq_zero.mpr (Hyperreal.archimedeanClassMk_coe hr)

/-- `(3 : ℝ*)` is finite. -/
theorem isFinite_three : IsFinite (3 : ℝ*) := by
  simpa using isFinite_coe 3 three_ne_zero

/-- `Hyperreal.omega` is not finite. -/
theorem not_isFinite_omega : ¬ IsFinite Hyperreal.omega :=
  isFinite_iff_archimedeanClassMk_eq_zero.not.mpr Hyperreal.archimedeanClassMk_omega_neg.ne

/-- A hyperreal `x : ℝ*` is Archimedean-finite (`∃ k : ℕ, |x| < (k : ℝ*)`). Unlike `IsFinite`,
this predicate includes `0`. -/
def IsArchimedeanFinite (x : ℝ*) : Prop :=
  ∃ k : ℕ, |x| < (k : ℝ*)

/-- Definitional equality for `IsArchimedeanFinite`. -/
theorem isArchimedeanFinite_def (x : ℝ*) :
    IsArchimedeanFinite x = ∃ k : ℕ, |x| < (k : ℝ*) := rfl

/-- Logical characterization of `IsArchimedeanFinite`. -/
@[simp, grind =]
theorem isArchimedeanFinite_iff {x : ℝ*} :
    IsArchimedeanFinite x ↔ ∃ k : ℕ, |x| < (k : ℝ*) := Iff.rfl

/-- `IsArchimedeanFinite x` is equivalent to `0 ≤ ArchimedeanClass.mk x`. -/
theorem isArchimedeanFinite_iff_archimedeanClassMk_nonneg {x : ℝ*} :
    IsArchimedeanFinite x ↔ 0 ≤ ArchimedeanClass.mk x := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← ArchimedeanClass.mk_one, ArchimedeanClass.mk_le_mk]
    refine ⟨k, ?_⟩
    simp only [abs_one, nsmul_eq_mul, mul_one]
    exact hk.le
  · intro hmk
    have hmk_abs : 0 ≤ ArchimedeanClass.mk |x| := by rwa [ArchimedeanClass.mk_abs]
    exact ArchimedeanClass.exists_nat_gt_of_mk_nonneg hmk_abs

/-- `IsArchimedeanFinite x` holds if and only if `x` is not infinite. -/
theorem isArchimedeanFinite_iff_not_isInfinite {x : ℝ*} :
    IsArchimedeanFinite x ↔ ¬ IsInfinite x := by
  rw [isArchimedeanFinite_iff_archimedeanClassMk_nonneg,
    isInfinite_iff_archimedeanClassMk_lt_zero, not_lt]

/-- `0` is Archimedean-finite. -/
theorem isArchimedeanFinite_zero : IsArchimedeanFinite 0 := ⟨1, by norm_num⟩

/-- Every real number `(r : ℝ*)` is Archimedean-finite. -/
theorem isArchimedeanFinite_coe (r : ℝ) : IsArchimedeanFinite (r : ℝ*) :=
  isArchimedeanFinite_iff_archimedeanClassMk_nonneg.mpr
    (Hyperreal.archimedeanClassMk_coe_nonneg r)

/-- A hyperreal `x : ℝ*` is infinitesimal if `|x| ≤ 1 / (k : ℝ*)` for every `k : ℕ+`. -/
def IsInfinitesimal (x : ℝ*) : Prop :=
  ∀ k : ℕ+, |x| ≤ 1 / (k : ℝ*)

/-- Definitional equality for `IsInfinitesimal`. -/
theorem isInfinitesimal_def (x : ℝ*) :
    IsInfinitesimal x = (∀ k : ℕ+, |x| ≤ 1 / (k : ℝ*)) := rfl

/-- Logical characterization of `IsInfinitesimal`. -/
@[simp, grind =]
theorem isInfinitesimal_iff {x : ℝ*} :
    IsInfinitesimal x ↔ ∀ k : ℕ+, |x| ≤ 1 / (k : ℝ*) := Iff.rfl

/-- Strict-inequality characterization `∀ k : ℕ+, |x| < 1 / (k : ℝ*)` of `IsInfinitesimal`. -/
theorem isInfinitesimal_iff_lt {x : ℝ*} :
    IsInfinitesimal x ↔ ∀ k : ℕ+, |x| < 1 / (k : ℝ*) := by
  refine ⟨fun hx k ↦ ?_, fun hx k ↦ (hx k).le⟩
  have hk_pos : (0 : ℝ*) < (k : ℝ*) := by exact_mod_cast k.pos
  have hlt : (k : ℝ*) < ((k + 1 : ℕ+) : ℝ*) := by exact_mod_cast Nat.lt_succ_self k.1
  exact (hx (k + 1)).trans_lt (one_div_lt_one_div_of_lt hk_pos hlt)

/-- Non-existence characterization `¬ ∃ k : ℕ+, 1 / (k : ℝ*) < |x|` of `IsInfinitesimal`. -/
theorem isInfinitesimal_iff_not_exists_gt {x : ℝ*} :
    IsInfinitesimal x ↔ ¬ ∃ k : ℕ+, 1 / (k : ℝ*) < |x| := by
  simp only [isInfinitesimal_iff, not_exists, not_lt]

/-- `x : ℝ*` is infinitesimal if and only if `0 < ArchimedeanClass.mk x`. -/
theorem isInfinitesimal_iff_archimedeanClassMk_pos {x : ℝ*} :
    IsInfinitesimal x ↔ 0 < ArchimedeanClass.mk x := by
  rw [isInfinitesimal_iff_lt, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_lt_mk]
  constructor
  · intro hx n
    simp only [abs_one, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let k : ℕ+ := ⟨n, hn⟩
      have hk_pos : (0 : ℝ*) < (k : ℝ*) := by exact_mod_cast hn
      exact (lt_div_iff₀' hk_pos).mp (hx k)
  · intro hx k
    have hk_pos : (0 : ℝ*) < (k : ℝ*) := by exact_mod_cast k.pos
    have h := hx k.1
    simp only [abs_one, nsmul_eq_mul] at h
    exact (lt_div_iff₀' hk_pos).mpr h

/-- `0` is infinitesimal. -/
theorem isInfinitesimal_zero : IsInfinitesimal 0 :=
  isInfinitesimal_iff_archimedeanClassMk_pos.mpr (by simp)

/-- `Hyperreal.epsilon` is infinitesimal. -/
theorem isInfinitesimal_epsilon : IsInfinitesimal Hyperreal.epsilon :=
  isInfinitesimal_iff_archimedeanClassMk_pos.mpr Hyperreal.archimedeanClassMk_epsilon_pos

/-- `Hyperreal.epsilon` is not finite. -/
theorem not_isFinite_epsilon : ¬ IsFinite Hyperreal.epsilon :=
  isFinite_iff_archimedeanClassMk_eq_zero.not.mpr Hyperreal.archimedeanClassMk_epsilon_pos.ne'

/-- Sum of two infinitesimals is infinitesimal. -/
theorem isInfinitesimal_add {x y : ℝ*} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x + y) := by
  rw [isInfinitesimal_iff_archimedeanClassMk_pos] at hx hy ⊢
  exact (lt_min hx hy).trans_le (ArchimedeanClass.min_le_mk_add x y)

/-- Product of an Archimedean-finite hyperreal and an infinitesimal is infinitesimal. -/
theorem isInfinitesimal_mul_of_archimedeanFinite {x y : ℝ*}
    (hx : IsArchimedeanFinite x) (hy : IsInfinitesimal y) : IsInfinitesimal (x * y) := by
  rw [isArchimedeanFinite_iff_archimedeanClassMk_nonneg] at hx
  rw [isInfinitesimal_iff_archimedeanClassMk_pos] at hy ⊢
  rw [ArchimedeanClass.mk_mul]
  exact lt_of_lt_of_le hy (le_add_of_nonneg_left hx)

/-- Multiplying an infinitesimal by a real `(r : ℝ*)` yields an infinitesimal. -/
theorem isInfinitesimal_mul_coe (r : ℝ) {y : ℝ*} (hy : IsInfinitesimal y) :
    IsInfinitesimal ((r : ℝ*) * y) :=
  isInfinitesimal_mul_of_archimedeanFinite (isArchimedeanFinite_coe r) hy

/-- Positive natural powers of an infinitesimal are infinitesimal. -/
theorem isInfinitesimal_pow {x : ℝ*} (hx : IsInfinitesimal x) {m : ℕ} (hm : 0 < m) :
    IsInfinitesimal (x ^ m) := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  rw [isInfinitesimal_iff_archimedeanClassMk_pos] at hx ⊢
  rw [ArchimedeanClass.mk_pow, Nat.succ_eq_add_one]
  have hle : (1 : ℕ) • ArchimedeanClass.mk x ≤ (k + 1) • ArchimedeanClass.mk x :=
    nsmul_le_nsmul_left hx.le (Nat.succ_pos k)
  exact hx.trans_le (by simpa only [one_nsmul] using hle)

/-- For nonzero `r : ℝ`, `(r : ℝ*)` is not infinitesimal. -/
theorem not_isInfinitesimal_coe {r : ℝ} (hr : r ≠ 0) : ¬ IsInfinitesimal (r : ℝ*) := by
  rw [isInfinitesimal_iff_archimedeanClassMk_pos, Hyperreal.archimedeanClassMk_coe hr]
  exact lt_irrefl 0

/-- For nonzero `x : ℝ*`, `x⁻¹` is infinite if and only if `x` is infinitesimal. -/
theorem isInfinite_inv_iff {x : ℝ*} (hx : x ≠ 0) :
    IsInfinite x⁻¹ ↔ IsInfinitesimal x := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  rw [isInfinite_iff, isInfinitesimal_iff_lt]
  constructor
  · intro hinf k
    have hk_pos : (0 : ℝ*) < (k : ℝ*) := by exact_mod_cast k.pos
    have hk := hinf k
    rw [abs_inv, lt_inv_comm₀ hk_pos hx_pos] at hk
    simpa only [one_div] using hk
  · intro hinf k
    let k1 : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hk1_pos : (0 : ℝ*) < (k1 : ℝ*) := by exact_mod_cast k1.pos
    have hk := hinf k1
    rw [one_div, lt_inv_comm₀ hx_pos hk1_pos] at hk
    have hlt : (k : ℝ*) < (k1 : ℝ*) := by exact_mod_cast Nat.lt_succ_self k
    rw [abs_inv]
    exact hlt.trans hk

/-- `x⁻¹` is infinitesimal if and only if `x` is infinite or `x = 0`. -/
theorem isInfinitesimal_inv_iff {x : ℝ*} :
    IsInfinitesimal x⁻¹ ↔ IsInfinite x ∨ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := (isInfinite_inv_iff (inv_ne_zero hx)).symm
    rw [inv_inv] at h
    exact h.trans ⟨Or.inl, fun ho ↦ ho.resolve_right hx⟩

/-- Every Archimedean-finite hyperreal is either finite (nonzero) or infinitesimal. -/
theorem isArchimedeanFinite_iff_isFinite_or_isInfinitesimal {x : ℝ*} :
    IsArchimedeanFinite x ↔ IsFinite x ∨ IsInfinitesimal x := by
  rw [isArchimedeanFinite_iff_archimedeanClassMk_nonneg, isFinite_iff_archimedeanClassMk_eq_zero,
    isInfinitesimal_iff_archimedeanClassMk_pos, le_iff_eq_or_lt, eq_comm]

/-- Standard-part decomposition: `x : ℝ*` is Archimedean-finite if and only if it lies within an
infinitesimal of some real number `r : ℝ` (namely `r = ArchimedeanClass.stdPart x`). -/
theorem isArchimedeanFinite_iff_exists_stdPart {x : ℝ*} :
    IsArchimedeanFinite x ↔ ∃ r : ℝ, IsInfinitesimal (x - (r : ℝ*)) := by
  constructor
  · intro hx
    rw [isArchimedeanFinite_iff_archimedeanClassMk_nonneg] at hx
    refine ⟨ArchimedeanClass.stdPart x, isInfinitesimal_iff_archimedeanClassMk_pos.mpr ?_⟩
    exact ArchimedeanClass.mk_sub_stdPart_pos Hyperreal.coeRingHom hx
  · rintro ⟨r, hr⟩
    have hsplit : x = (r : ℝ*) + (x - (r : ℝ*)) := by abel
    have hmk : 0 ≤ ArchimedeanClass.mk x := by
      rw [hsplit]
      have hr0 : 0 ≤ ArchimedeanClass.mk (r : ℝ*) := Hyperreal.archimedeanClassMk_coe_nonneg r
      have hd0 : 0 < ArchimedeanClass.mk (x - (r : ℝ*)) :=
        isInfinitesimal_iff_archimedeanClassMk_pos.mp hr
      exact (le_min hr0 hd0.le).trans (ArchimedeanClass.min_le_mk_add _ _)
    exact isArchimedeanFinite_iff_archimedeanClassMk_nonneg.mpr hmk

/-- Every hyperreal `x : ℝ*` is infinite, finite, or infinitesimal. -/
theorem magnitude_trichotomy (x : ℝ*) :
    IsInfinite x ∨ IsFinite x ∨ IsInfinitesimal x := by
  rw [isInfinite_iff_archimedeanClassMk_lt_zero, isFinite_iff_archimedeanClassMk_eq_zero,
    isInfinitesimal_iff_archimedeanClassMk_pos]
  exact lt_trichotomy (ArchimedeanClass.mk x) 0

/-- The three magnitude classes (`IsInfinite`, `IsFinite`, `IsInfinitesimal`) are pairwise
disjoint. -/
theorem magnitude_disjoint (x : ℝ*) :
    ¬ (IsInfinite x ∧ IsFinite x) ∧
      ¬ (IsInfinite x ∧ IsInfinitesimal x) ∧
      ¬ (IsFinite x ∧ IsInfinitesimal x) := by
  rw [isInfinite_iff_archimedeanClassMk_lt_zero, isFinite_iff_archimedeanClassMk_eq_zero,
    isInfinitesimal_iff_archimedeanClassMk_pos]
  refine ⟨fun ⟨h1, h2⟩ ↦ h1.ne h2, fun ⟨h1, h2⟩ ↦ h1.not_gt h2, fun ⟨h1, h2⟩ ↦ h2.ne' h1⟩

end MagnitudeClassification

/-! ### Function extension theorem, Alpha-characterization, and examples -/

section FunctionExtension

/-- Canonical star extension `*f : ℝ* → ℝ*` of any function `f : ℝ → ℝ`, defined via
`Filter.Germ.map f`. -/
def starExt (f : ℝ → ℝ) : ℝ* → ℝ* :=
  Filter.Germ.map f

/-- Definitional equality for `starExt`. -/
theorem starExt_def (f : ℝ → ℝ) : starExt f = Filter.Germ.map f := rfl

/-- `starExt f` extends `f` on embedded real numbers `(r : ℝ*)`. -/
@[simp, grind =]
theorem starExt_coe (f : ℝ → ℝ) (r : ℝ) : starExt f (r : ℝ*) = (f r : ℝ*) := rfl

/-- `starExt f` acts entrywise on sequence representatives `Hyperreal.ofSeq g`. -/
@[simp, grind =]
theorem starExt_ofSeq (f : ℝ → ℝ) (g : ℕ → ℝ) :
    starExt f (Hyperreal.ofSeq g) = Hyperreal.ofSeq (f ∘ g) := rfl

/-- `starExt` sends the identity map on `ℝ` to the identity map on `ℝ*`. -/
@[simp]
theorem starExt_id : starExt id = id := Filter.Germ.map_id

/-- `starExt` is functorial with respect to function composition. -/
theorem starExt_comp (g f : ℝ → ℝ) : starExt (g ∘ f) = starExt g ∘ starExt f := by
  ext x
  exact (Filter.Germ.map_map g f x).symm

/-- `starExt` sends constant functions to constant hyperreal functions. -/
theorem starExt_const (c : ℝ) (x : ℝ*) : starExt (fun _ ↦ c) x = (c : ℝ*) := by
  rcases Hyperreal.ofSeq_surjective x with ⟨g, rfl⟩; rfl

/-- `starExt` commutes with pointwise addition. -/
theorem starExt_add (f g : ℝ → ℝ) (x : ℝ*) :
    starExt (fun t ↦ f t + g t) x = starExt f x + starExt g x := by
  rcases Hyperreal.ofSeq_surjective x with ⟨u, rfl⟩; rfl

/-- `starExt` commutes with pointwise multiplication. -/
theorem starExt_mul (f g : ℝ → ℝ) (x : ℝ*) :
    starExt (fun t ↦ f t * g t) x = starExt f x * starExt g x := by
  rcases Hyperreal.ofSeq_surjective x with ⟨u, rfl⟩; rfl

/-- Pointwise non-strict inequality `f ≤ g` transfers to `starExt f x ≤ starExt g x`. -/
theorem starExt_mono {f g : ℝ → ℝ} (h : ∀ r, f r ≤ g r) (x : ℝ*) :
    starExt f x ≤ starExt g x := by
  rcases Hyperreal.ofSeq_surjective x with ⟨u, rfl⟩
  exact Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n ↦ h (u n))

/-- Pointwise strict inequality `f < g` transfers to `starExt f x < starExt g x`. -/
theorem starExt_strictMono {f g : ℝ → ℝ} (h : ∀ r, f r < g r) (x : ℝ*) :
    starExt f x < starExt g x := by
  rcases Hyperreal.ofSeq_surjective x with ⟨u, rfl⟩
  exact Hyperreal.ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun n ↦ h (u n))

/-- Uniqueness of sequence-coherent extensions: any `F : ℝ* → ℝ*` satisfying
`F (Hyperreal.ofSeq g) = Hyperreal.ofSeq (f ∘ g)` for all `g : ℕ → ℝ` equals `starExt f`. -/
theorem starExt_unique_of_ofSeq {f : ℝ → ℝ} {F : ℝ* → ℝ*}
    (hF : ∀ g : ℕ → ℝ, F (Hyperreal.ofSeq g) = Hyperreal.ofSeq (f ∘ g)) :
    F = starExt f := by
  ext x
  rcases Hyperreal.ofSeq_surjective x with ⟨g, rfl⟩
  rw [hF g, starExt_ofSeq]

/-- Function Extension Theorem: every `f : ℝ → ℝ` admits a unique extension `F : ℝ* → ℝ*`
agreeing with `f` on `ℝ` and acting coherently on sequence representations `Hyperreal.ofSeq`. -/
theorem exists_unique_starExt (f : ℝ → ℝ) :
    ∃! F : ℝ* → ℝ*, (∀ r : ℝ, F (r : ℝ*) = (f r : ℝ*)) ∧
      (∀ g : ℕ → ℝ, F (Hyperreal.ofSeq g) = Hyperreal.ofSeq (f ∘ g)) :=
  ⟨starExt f, ⟨starExt_coe f, starExt_ofSeq f⟩, fun _ hF ↦ starExt_unique_of_ofSeq hF.2⟩

/-- Alpha-Characterization Theorem: every hyperreal `x : ℝ*` is the value `starExt f ω` of the
canonical extension of some real function `f : ℝ → ℝ` at `ω = Hyperreal.omega`. -/
theorem alpha_characterization (x : ℝ*) : ∃ f : ℝ → ℝ, starExt f Hyperreal.omega = x := by
  rcases Hyperreal.ofSeq_surjective x with ⟨g, rfl⟩
  refine ⟨Function.extend Nat.cast g (fun _ ↦ 0), ?_⟩
  change starExt _ (Hyperreal.ofSeq Nat.cast) = Hyperreal.ofSeq g
  rw [starExt_ofSeq]
  congr 1
  ext n
  exact Nat.cast_injective.extend_apply g (fun _ ↦ 0) n

/-- Set-level Alpha-characterization: `starExt f ω` exhausts `ℝ*` as `f` ranges over `ℝ → ℝ`. -/
theorem range_starExt_omega :
    Set.range (fun f : ℝ → ℝ ↦ starExt f Hyperreal.omega) = Set.univ :=
  Set.eq_univ_iff_forall.mpr alpha_characterization

/-- Algebraic example `ω * (2 * ω - 3) = 2 * ω ^ 2 - 3 * ω`. -/
theorem example_poly_omega :
    Hyperreal.omega * (2 * Hyperreal.omega - 3) =
      2 * Hyperreal.omega ^ 2 - 3 * Hyperreal.omega := by ring

/-- Order chain `0 < ε < ω ^ 0 = 1 < ω < ω + 1`. -/
theorem example_order_omega_epsilon :
    0 < Hyperreal.epsilon ∧
      Hyperreal.epsilon < Hyperreal.omega ^ (0 : ℕ) ∧
      Hyperreal.omega ^ (0 : ℕ) = 1 ∧
      1 < Hyperreal.omega ∧
      Hyperreal.omega < Hyperreal.omega + 1 := by
  refine ⟨Hyperreal.epsilon_pos, ?_, pow_zero _, ?_, lt_add_one _⟩
  · rw [pow_zero]; exact Hyperreal.epsilon_lt_of_pos one_pos
  · simpa only [Hyperreal.coe_one] using Hyperreal.coe_lt_omega 1

/-- Refutation of the misprinted rational display in the source text:
`(8.06 * ω ^ 2 + 4.28 - 2.08 * ε ^ 3) / (6.2 * ω ^ 3 - 5.2)` is strictly less than `1`, hence
strictly less than `1.3 + 0.4 * ε ^ 3`. -/
theorem example_rational_source_ne :
    ((8.06 : ℝ*) * Hyperreal.omega ^ 2 + 4.28 - 2.08 * Hyperreal.epsilon ^ 3) /
        (6.2 * Hyperreal.omega ^ 3 - 5.2) ≠
      1.3 + 0.4 * Hyperreal.epsilon ^ 3 := by
  have h4 : (4 : ℝ*) < Hyperreal.omega := by simpa using Hyperreal.coe_lt_omega 4
  have h16 : (16 : ℝ*) < Hyperreal.omega ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ*) < 6.2 * Hyperreal.omega ^ 3 - 5.2 := by
    have : (64 : ℝ*) < Hyperreal.omega ^ 3 := by nlinarith
    linarith
  have hnum_lt_den :
      (8.06 : ℝ*) * Hyperreal.omega ^ 2 + 4.28 - 2.08 * Hyperreal.epsilon ^ 3 <
        6.2 * Hyperreal.omega ^ 3 - 5.2 := by
    have heps3 : (0 : ℝ*) < Hyperreal.epsilon ^ 3 := pow_pos Hyperreal.epsilon_pos 3
    have hmul : (9.48 : ℝ*) < Hyperreal.omega ^ 2 * (6.2 * Hyperreal.omega - 8.06) := by
      have h1 : (16.74 : ℝ*) < 6.2 * Hyperreal.omega - 8.06 := by linarith
      nlinarith
    linarith
  have hlt1 :
      ((8.06 : ℝ*) * Hyperreal.omega ^ 2 + 4.28 - 2.08 * Hyperreal.epsilon ^ 3) /
          (6.2 * Hyperreal.omega ^ 3 - 5.2) < 1 :=
    (div_lt_one hden_pos).mpr hnum_lt_den
  have hrhs : (1 : ℝ*) < 1.3 + 0.4 * Hyperreal.epsilon ^ 3 := by
    have heps3 : (0 : ℝ*) < Hyperreal.epsilon ^ 3 := pow_pos Hyperreal.epsilon_pos 3
    linarith
  exact (hlt1.trans hrhs).ne

/-- Corrected rational evaluation identity with leading numerator term `8.06 * ω ^ 3 - 4.28`:
`(8.06 * ω ^ 3 - 4.28 - 2.08 * ε ^ 3) / (6.2 * ω ^ 3 - 5.2) = 1.3 + 0.4 * ε ^ 3`. -/
theorem example_rational_repaired :
    ((8.06 : ℝ*) * Hyperreal.omega ^ 3 - 4.28 - 2.08 * Hyperreal.epsilon ^ 3) /
        (6.2 * Hyperreal.omega ^ 3 - 5.2) =
      1.3 + 0.4 * Hyperreal.epsilon ^ 3 := by
  have h1 : (1 : ℝ*) < Hyperreal.omega := by
    simpa only [Hyperreal.coe_one] using Hyperreal.coe_lt_omega 1
  have h2 : (1 : ℝ*) < Hyperreal.omega ^ 2 := by nlinarith
  have h3 : (1 : ℝ*) < Hyperreal.omega ^ 3 := by nlinarith
  have hden_ne : (6.2 : ℝ*) * Hyperreal.omega ^ 3 - 5.2 ≠ 0 := by linarith
  rw [div_eq_iff hden_ne]
  have heps_omega : Hyperreal.epsilon ^ 3 * Hyperreal.omega ^ 3 = 1 := by
    rw [← mul_pow, Hyperreal.epsilon_mul_omega, one_pow]
  calc
    (8.06 : ℝ*) * Hyperreal.omega ^ 3 - 4.28 - 2.08 * Hyperreal.epsilon ^ 3
        = 8.06 * Hyperreal.omega ^ 3 - 6.76 + 2.48 * 1 - 2.08 * Hyperreal.epsilon ^ 3 := by ring
    _ = 8.06 * Hyperreal.omega ^ 3 - 6.76 +
          2.48 * (Hyperreal.epsilon ^ 3 * Hyperreal.omega ^ 3) -
          2.08 * Hyperreal.epsilon ^ 3 := by rw [heps_omega]
    _ = (1.3 + 0.4 * Hyperreal.epsilon ^ 3) * (6.2 * Hyperreal.omega ^ 3 - 5.2) := by ring

end FunctionExtension

/-! ### Monosemia, real powers of ω, series erratum, and repaired theory -/

section MonosemiaAndSeries

/-- Real-exponent power `ω ^ k` of `Hyperreal.omega` for `k : ℝ`, given by
`Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ k) = starExt (fun t ↦ t ^ k) Hyperreal.omega`. -/
def omegaRpow (k : ℝ) : ℝ* :=
  Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ k)

/-- Definitional equality for `omegaRpow`. -/
theorem omegaRpow_def (k : ℝ) :
    omegaRpow k = Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ k) := rfl

/-- `omegaRpow k` agrees with the star extension of `t ↦ t ^ k` evaluated at `Hyperreal.omega`. -/
theorem omegaRpow_eq_starExt (k : ℝ) :
    omegaRpow k = starExt (fun t : ℝ ↦ t ^ k) Hyperreal.omega := rfl

/-- `omegaRpow 0 = 1`. -/
@[simp]
theorem omegaRpow_zero : omegaRpow 0 = 1 := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) = Hyperreal.ofSeq (fun _ ↦ 1)
  simp [Real.rpow_zero]

/-- `omegaRpow 1 = Hyperreal.omega`. -/
@[simp]
theorem omegaRpow_one : omegaRpow 1 = Hyperreal.omega := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) = Hyperreal.ofSeq Nat.cast
  simp [Real.rpow_one]

/-- `omegaRpow (-1) = Hyperreal.epsilon`. -/
@[simp]
theorem omegaRpow_neg_one : omegaRpow (-1) = Hyperreal.epsilon := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) = Hyperreal.ofSeq fun n : ℕ ↦ (n : ℝ)⁻¹
  simp [Real.rpow_neg_one]

/-- On natural exponents `m : ℕ`, `omegaRpow (m : ℝ) = Hyperreal.omega ^ m`. -/
@[simp]
theorem omegaRpow_nat (m : ℕ) : omegaRpow (m : ℝ) = Hyperreal.omega ^ m := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ (m : ℝ)) = Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ m)
  simp [Real.rpow_natCast]

/-- On negative natural exponents `-(m : ℝ)`, `omegaRpow (-(m : ℝ)) = Hyperreal.epsilon ^ m`. -/
@[simp]
theorem omegaRpow_neg_nat (m : ℕ) : omegaRpow (-(m : ℝ)) = Hyperreal.epsilon ^ m := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ (-(m : ℝ))) =
    Hyperreal.ofSeq (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ m)
  refine Filter.Germ.coe_eq.mpr (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩))
  dsimp only
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, inv_pow]

/-- `omegaRpow k` is strictly positive for every `k : ℝ`. -/
theorem omegaRpow_pos (k : ℝ) : 0 < omegaRpow k := by
  change (Hyperreal.ofSeq fun _ ↦ (0 : ℝ)) < Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ k)
  refine Hyperreal.ofSeq_lt_ofSeq.mpr (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨1, ?_⟩))
  intro n hn
  exact Real.rpow_pos_of_pos (by exact_mod_cast hn) k

/-- `omegaRpow k` is nonzero for every `k : ℝ`. -/
theorem omegaRpow_ne_zero (k : ℝ) : omegaRpow k ≠ 0 := (omegaRpow_pos k).ne'

/-- Multiplicative law `omegaRpow (a + b) = omegaRpow a * omegaRpow b`. -/
theorem omegaRpow_add (a b : ℝ) : omegaRpow (a + b) = omegaRpow a * omegaRpow b := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ (a + b)) =
    Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ a * (n : ℝ) ^ b)
  refine Filter.Germ.coe_eq.mpr (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  exact Real.rpow_add (by exact_mod_cast hn) a b

/-- Negated exponents invert `omegaRpow`: `omegaRpow (-k) = (omegaRpow k)⁻¹`. -/
theorem omegaRpow_neg (k : ℝ) : omegaRpow (-k) = (omegaRpow k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← omegaRpow_add, neg_add_cancel, omegaRpow_zero]

/-- Quotient law `omegaRpow (a - b) = omegaRpow a / omegaRpow b`. -/
theorem omegaRpow_sub (a b : ℝ) : omegaRpow (a - b) = omegaRpow a / omegaRpow b := by
  rw [sub_eq_add_neg, omegaRpow_add, omegaRpow_neg, div_eq_mul_inv]

/-- On integer exponents `z : ℤ`, `omegaRpow (z : ℝ) = Hyperreal.omega ^ z`. -/
theorem omegaRpow_int (z : ℤ) : omegaRpow (z : ℝ) = Hyperreal.omega ^ z := by
  cases z with
  | ofNat n => simp [omegaRpow_nat]
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, omegaRpow_neg, omegaRpow_nat, zpow_negSucc]

/-- `omegaRpow` is strictly monotone in the real exponent `k : ℝ`. -/
theorem omegaRpow_strictMono : StrictMono omegaRpow := by
  intro a b hab
  change Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ a) < Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ b)
  refine Hyperreal.ofSeq_lt_ofSeq.mpr (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨2, ?_⟩))
  intro n hn
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) hab

/-- Strict monotonicity iff for `omegaRpow`. -/
@[simp]
theorem omegaRpow_lt_iff {a b : ℝ} : omegaRpow a < omegaRpow b ↔ a < b :=
  omegaRpow_strictMono.lt_iff_lt

/-- Monotonicity iff for `omegaRpow`. -/
@[simp]
theorem omegaRpow_le_iff {a b : ℝ} : omegaRpow a ≤ omegaRpow b ↔ a ≤ b :=
  omegaRpow_strictMono.le_iff_le

/-- Injectivity iff for `omegaRpow`. -/
@[simp]
theorem omegaRpow_inj {a b : ℝ} : omegaRpow a = omegaRpow b ↔ a = b :=
  omegaRpow_strictMono.injective.eq_iff

/-- `omegaRpow k` is infinite if and only if `0 < k`. -/
theorem isInfinite_omegaRpow_iff {k : ℝ} : IsInfinite (omegaRpow k) ↔ 0 < k := by
  constructor
  · intro hk
    by_contra hle
    push Not at hle
    have h1 : omegaRpow k ≤ 1 := by simpa only [omegaRpow_zero] using omegaRpow_le_iff.mpr hle
    have hk2 := hk 2
    rw [abs_of_pos (omegaRpow_pos k)] at hk2
    norm_num at hk2
    linarith
  · intro hk m
    rw [abs_of_pos (omegaRpow_pos k)]
    change (Hyperreal.ofSeq fun _ ↦ (m : ℝ)) < Hyperreal.ofSeq (fun n : ℕ ↦ (n : ℝ) ^ k)
    refine Hyperreal.ofSeq_lt_ofSeq.mpr (Nat.hyperfilter_le_atTop ?_)
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k) atTop atTop :=
      (tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_gt_atTop (m : ℝ)

/-- `omegaRpow k` is infinitesimal if and only if `k < 0`. -/
theorem isInfinitesimal_omegaRpow_iff {k : ℝ} : IsInfinitesimal (omegaRpow k) ↔ k < 0 := by
  rw [← isInfinite_inv_iff (omegaRpow_ne_zero k), ← omegaRpow_neg, isInfinite_omegaRpow_iff]
  exact neg_pos

/-- `omegaRpow k` is finite if and only if `k = 0`. -/
theorem isFinite_omegaRpow_iff {k : ℝ} : IsFinite (omegaRpow k) ↔ k = 0 := by
  constructor
  · intro hk
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · exact False.elim ((magnitude_disjoint (omegaRpow k)).2.2
        ⟨hk, isInfinitesimal_omegaRpow_iff.mpr hneg⟩)
    · rfl
    · exact False.elim ((magnitude_disjoint (omegaRpow k)).1
        ⟨isInfinite_omegaRpow_iff.mpr hpos, hk⟩)
  · rintro rfl
    rw [omegaRpow_zero]
    exact isFinite_coe 1 one_ne_zero

/-- Alpha-Characterization and magnitude classification of the three illustrative hyperreal
expressions `-ω / 3 + ε ^ 2`, `3 + 2 * ε`, and `(ω ^ 7 - ω ^ π + η ^ ω) / (-3 + 5 * exp(ε))`
displayed in `main.tex:150-152`, including strict positivity of the denominator
`-3 + 5 * starExt Real.exp ε`. -/
theorem example_alpha_values :
    let ξ₁ : ℝ* := -Hyperreal.omega / 3 + Hyperreal.epsilon ^ 2
    let ξ₂ : ℝ* := 3 + 2 * Hyperreal.epsilon
    let η_pow_α : ℝ* := starExt (fun t : ℝ ↦ (t⁻¹) ^ t) Hyperreal.omega
    let den₃ : ℝ* := -3 + 5 * starExt Real.exp Hyperreal.epsilon
    let ξ₃ : ℝ* := (Hyperreal.omega ^ 7 - omegaRpow Real.pi + η_pow_α) / den₃
    starExt (fun t : ℝ ↦ -t / 3 + (t⁻¹) ^ 2) Hyperreal.omega = ξ₁ ∧
      IsInfinite ξ₁ ∧
      starExt (fun t : ℝ ↦ 3 + 2 * t⁻¹) Hyperreal.omega = ξ₂ ∧
      IsFinite ξ₂ ∧
      0 < den₃ ∧
      starExt (fun t : ℝ ↦ (t ^ 7 - t ^ Real.pi + (t⁻¹) ^ t) / (-3 + 5 * Real.exp (t⁻¹)))
        Hyperreal.omega = ξ₃ ∧
      IsInfinite ξ₃ := by
  intro ξ₁ ξ₂ η_pow_α den₃ ξ₃
  have hom_pos : (0 : ℝ*) < Hyperreal.omega := omegaRpow_one ▸ omegaRpow_pos 1
  have hom_nat : ∀ m : ℕ, (m : ℝ*) < Hyperreal.omega := fun m ↦ by
    have h := isInfinite_omega m
    rwa [abs_of_pos hom_pos] at h
  have heps_pos : (0 : ℝ*) < Hyperreal.epsilon := Hyperreal.epsilon_pos
  have heps_half : Hyperreal.epsilon < (1 / 2 : ℝ*) :=
    by simpa using Hyperreal.epsilon_lt_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hinf₁ : IsInfinite ξ₁ := by
    intro k
    have hk_om : ((3 * k + 3 : ℕ) : ℝ*) < Hyperreal.omega := hom_nat (3 * k + 3)
    push_cast at hk_om
    have heps_sq : Hyperreal.epsilon ^ 2 < 1 := by nlinarith
    have hneg : ξ₁ < -(k : ℝ*) := by dsimp [ξ₁]; linarith
    have hk_nonneg : (0 : ℝ*) ≤ (k : ℝ*) := Nat.cast_nonneg k
    rw [abs_of_neg (by linarith)]
    linarith
  have hfin₂ : IsFinite ξ₂ := by
    have hpos₂ : (0 : ℝ*) < ξ₂ := by dsimp [ξ₂]; linarith
    rw [isFinite_iff_exists_nat]
    exact ⟨4, by rw [abs_of_pos hpos₂]; dsimp [ξ₂]; linarith,
      by rw [abs_of_pos hpos₂]; dsimp [ξ₂]; linarith⟩
  have hexp_ge : (1 : ℝ*) ≤ starExt Real.exp Hyperreal.epsilon :=
    Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n ↦
      Real.one_le_exp (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hexp_lt : starExt Real.exp Hyperreal.epsilon < (2 : ℝ*) := by
    change Hyperreal.ofSeq (fun n : ℕ ↦ Real.exp ((n : ℝ)⁻¹)) < Hyperreal.ofSeq (fun _ ↦ (2 : ℝ))
    refine Hyperreal.ofSeq_lt_ofSeq.mpr (Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨2, ?_⟩))
    intro n hn
    have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      (inv_le_inv₀ (by exact_mod_cast (by omega : 0 < n)) zero_lt_two).mpr (by exact_mod_cast hn)
    have hexp_le : Real.exp ((n : ℝ)⁻¹) ≤ Real.exp ((2 : ℝ)⁻¹) := Real.exp_le_exp.mpr hinv
    have ha : 0 < Real.exp ((2 : ℝ)⁻¹) := Real.exp_pos _
    have hb : -(2 : ℝ)⁻¹ + 1 < Real.exp (-(2 : ℝ)⁻¹) := Real.add_one_lt_exp (by norm_num)
    have hab : Real.exp ((2 : ℝ)⁻¹) * Real.exp (-(2 : ℝ)⁻¹) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hden_pos : 0 < den₃ := by dsimp [den₃]; linarith
  have hden_lt : den₃ < 7 := by dsimp [den₃]; linarith
  have hinf₃ : IsInfinite ξ₃ := by
    have hpi_lt : omegaRpow Real.pi < Hyperreal.omega ^ 5 := by
      rw [← show omegaRpow 5 = Hyperreal.omega ^ 5 by exact_mod_cast omegaRpow_nat 5,
        omegaRpow_lt_iff]
      linarith [Real.pi_le_four]
    have hη_nonneg : 0 ≤ η_pow_α :=
      Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n ↦
        Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) _)
    intro k
    have hom_gt : ((7 * (k + 1) + 2 : ℕ) : ℝ*) < Hyperreal.omega := hom_nat (7 * (k + 1) + 2)
    push_cast at hom_gt
    have hk_nonneg : (0 : ℝ*) ≤ (k : ℝ*) := Nat.cast_nonneg k
    have hom1 : (1 : ℝ*) ≤ Hyperreal.omega := by linarith
    have hom5 : (1 : ℝ*) ≤ Hyperreal.omega ^ 5 := one_le_pow₀ hom1
    have hsq : Hyperreal.omega - 1 ≤ Hyperreal.omega ^ 2 - 1 := by nlinarith
    have h75 : Hyperreal.omega - 1 ≤ Hyperreal.omega ^ 7 - Hyperreal.omega ^ 5 := by
      calc Hyperreal.omega - 1 = 1 * (Hyperreal.omega - 1) := (one_mul _).symm
        _ ≤ Hyperreal.omega ^ 5 * (Hyperreal.omega ^ 2 - 1) :=
            mul_le_mul hom5 hsq (by linarith) (by linarith)
        _ = Hyperreal.omega ^ 7 - Hyperreal.omega ^ 5 := by ring
    have hden_k : den₃ * (k : ℝ*) ≤ 7 * (k : ℝ*) :=
      mul_le_mul_of_nonneg_right hden_lt.le hk_nonneg
    have hξ₃_gt : (k : ℝ*) < ξ₃ := by
      dsimp [ξ₃]
      rw [lt_div_iff₀ hden_pos]
      linarith
    rw [abs_of_pos (hk_nonneg.trans_lt hξ₃_gt)]
    exact hξ₃_gt
  exact ⟨rfl, hinf₁, rfl, hfin₂, hden_pos, rfl, hinf₃⟩

/-- A hyperreal `ξ : ℝ*` is a monosemium if `ξ = (r : ℝ*) * ω ^ k` for some `r, k : ℝ`. -/
def IsMonosemium (ξ : ℝ*) : Prop :=
  ∃ r k : ℝ, ξ = (r : ℝ*) * omegaRpow k

/-- Definitional equality for `IsMonosemium`. -/
theorem isMonosemium_def (ξ : ℝ*) :
    IsMonosemium ξ = ∃ r k : ℝ, ξ = (r : ℝ*) * omegaRpow k := rfl

/-- Logical characterization of `IsMonosemium`. -/
@[simp, grind =]
theorem isMonosemium_iff {ξ : ℝ*} :
    IsMonosemium ξ ↔ ∃ r k : ℝ, ξ = (r : ℝ*) * omegaRpow k := Iff.rfl

/-- `0` is a monosemium. -/
theorem isMonosemium_zero : IsMonosemium 0 := ⟨0, 0, by simp⟩

/-- Every real number `(r : ℝ*)` is a monosemium. -/
theorem isMonosemium_coe (r : ℝ) : IsMonosemium (r : ℝ*) := ⟨r, 0, by simp⟩

/-- Every real power `omegaRpow k` is a monosemium. -/
theorem isMonosemium_omegaRpow (k : ℝ) : IsMonosemium (omegaRpow k) := ⟨1, k, by simp⟩

/-- The product of two monosemia is a monosemium. -/
theorem isMonosemium_mul {ξ₁ ξ₂ : ℝ*} (h₁ : IsMonosemium ξ₁) (h₂ : IsMonosemium ξ₂) :
    IsMonosemium (ξ₁ * ξ₂) := by
  rcases h₁ with ⟨r₁, k₁, rfl⟩
  rcases h₂ with ⟨r₂, k₂, rfl⟩
  refine ⟨r₁ * r₂, k₁ + k₂, ?_⟩
  rw [Hyperreal.coe_mul, omegaRpow_add]
  ring

/-- Order-topology convergence collapse: in the canonical order topology `Preorder.topology ℝ*`,
any sequence `a : ℕ → ℝ*` whose partial sums converge to a limit `L : ℝ*` must be eventually zero
(`∀ᶠ i in Filter.atTop, a i = 0`). -/
theorem tendsto_eq_zero_of_order_convergent (a : ℕ → ℝ*) (L : ℝ*)
    (hlim : let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i) atTop (nhds L)) :
    ∀ᶠ i in atTop, a i = 0 := by
  let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
  have _ : OrderTopology ℝ* := ⟨rfl⟩
  have hsmall : ∀ δ : ℝ*, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀, |a n| < δ := by
    intro δ hδ
    have hlo : ∀ᶠ N in atTop, L - δ / 2 < ∑ i ∈ Finset.range N, a i :=
      (tendsto_order.mp hlim).1 (L - δ / 2) (sub_lt_self L (half_pos hδ))
    have hhi : ∀ᶠ N in atTop, ∑ i ∈ Finset.range N, a i < L + δ / 2 :=
      (tendsto_order.mp hlim).2 (L + δ / 2) (lt_add_of_pos_right L (half_pos hδ))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlo.and hhi)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn0 := hN₀ n hn
    have hn1 := hN₀ (n + 1) (Nat.le_succ_of_le hn)
    have hstep : a n = (∑ i ∈ Finset.range (n + 1), a i) - ∑ i ∈ Finset.range n, a i := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hstep, abs_lt]
    constructor <;> linarith [hn0.1, hn0.2, hn1.1, hn1.2]
  by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, a n ≠ 0 := by
    intro N
    by_contra hno
    push Not at hno
    exact hnot (eventually_atTop.mpr ⟨N, hno⟩)
  classical
  let m : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
    fun _ prev ↦ Classical.choose (hfreq (prev + 1))
  have hm_ge : ∀ j, j ≤ m j := fun j ↦ by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact (Nat.succ_le_succ ih).trans (Classical.choose_spec (hfreq (m j + 1))).1
  have hm_ne : ∀ j, a (m j) ≠ 0 := fun j ↦ by
    cases j with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ j => exact (Classical.choose_spec (hfreq (m j + 1))).2
  let g : ℕ → ℕ → ℝ := fun n ↦ Classical.choose (Hyperreal.ofSeq_surjective (a n))
  have hg : ∀ n, Hyperreal.ofSeq (g n) = a n :=
    fun n ↦ Classical.choose_spec (Hyperreal.ofSeq_surjective (a n))
  let S : ℕ → Finset ℕ := fun k ↦ (Finset.range (k + 1)).filter fun j ↦ g (m j) k ≠ 0
  let h : ℕ → ℝ := fun k ↦
    if hS : (S k).Nonempty then (1 / 2 : ℝ) * (S k).inf' hS (fun j ↦ |g (m j) k|) else 1
  have hh_pos : ∀ k, 0 < h k := fun k ↦ by
    by_cases hS : (S k).Nonempty
    · simp only [h, dite_eq_left hS]
      exact mul_pos (by norm_num) ((Finset.lt_inf'_iff hS).mpr fun j hj ↦
        abs_pos.mpr (Finset.mem_filter.mp hj).2)
    · simp only [h, dite_eq_right hS]; exact zero_lt_one
  let δ : ℝ* := Hyperreal.ofSeq h
  have hδ_pos : 0 < δ := by
    change Hyperreal.ofSeq (fun _ ↦ (0 : ℝ)) < Hyperreal.ofSeq h
    exact Hyperreal.ofSeq_lt_ofSeq.mpr (Eventually.of_forall hh_pos)
  have hδ_lt : ∀ j, δ < |a (m j)| := fun j ↦ by
    have hgnz : ∀ᶠ k in hyperfilter ℕ, g (m j) k ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun hz ↦ hm_ne j ?_
      rw [← hg (m j)]
      exact Filter.Germ.coe_eq.mpr hz
    have hjk : ∀ᶠ k in hyperfilter ℕ, j ≤ k :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
    rw [← hg (m j)]
    change Hyperreal.ofSeq h < |Hyperreal.ofSeq (g (m j))|
    have habs_eq : |Hyperreal.ofSeq (g (m j))| = Hyperreal.ofSeq (fun k ↦ |g (m j) k|) := rfl
    rw [habs_eq, Hyperreal.ofSeq_lt_ofSeq]
    filter_upwards [hjk, hgnz] with k hle hne
    have hjS : j ∈ S k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hne⟩
    have hS : (S k).Nonempty := ⟨j, hjS⟩
    simp only [h, dite_eq_left hS]
    have hle_min : (S k).inf' hS (fun i ↦ |g (m i) k|) ≤ |g (m j) k| := Finset.inf'_le _ hjS
    have habs_pos : 0 < |g (m j) k| := abs_pos.mpr hne
    linarith
  obtain ⟨N₀, hN₀⟩ := hsmall δ hδ_pos
  exact (hδ_lt N₀).not_gt (hN₀ (m N₀) (hm_ge N₀))

/-- Unconditional `HasSum` collapse in `Preorder.topology ℝ*`: if `HasSum a L`, then `a` is
eventually zero. -/
theorem eq_zero_eventually_of_hasSum (a : ℕ → ℝ*) (L : ℝ*)
    (hsum : let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*; HasSum a L) :
    ∀ᶠ i in atTop, a i = 0 := by
  let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
  exact tendsto_eq_zero_of_order_convergent a L hsum.tendsto_sum_nat

/-- Repaired series theorem: in `Preorder.topology ℝ*`, any order-convergent countable series
reduces to a finite partial sum `L = ∑ i ∈ Finset.range N₀, a i` with `a i = 0` for `i ≥ N₀`. -/
theorem finite_sum_of_order_convergent (a : ℕ → ℝ*) (L : ℝ*)
    (hlim : let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i) atTop (nhds L)) :
    ∃ N₀ : ℕ, (∀ i ≥ N₀, a i = 0) ∧ L = ∑ i ∈ Finset.range N₀, a i := by
  let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
  have _ : OrderTopology ℝ* := ⟨rfl⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_eq_zero_of_order_convergent a L hlim)
  have hconst : ∀ N ≥ N₀, ∑ i ∈ Finset.range N, a i = ∑ i ∈ Finset.range N₀, a i := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [Finset.sum_range_succ, ih, hN₀ m hm, add_zero]
  have htend : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i) atTop
      (nhds (∑ i ∈ Finset.range N₀, a i)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hconst N hN).symm⟩)
  exact ⟨N₀, hN₀, tendsto_nhds_unique hlim htend⟩

private def expNegHyperreal : ℝ* :=
  Hyperreal.ofSeq fun n : ℕ ↦ Real.exp (-(n : ℝ))

private theorem expNegHyperreal_pos : 0 < expNegHyperreal := by
  change Hyperreal.ofSeq (fun _ ↦ (0 : ℝ)) < Hyperreal.ofSeq fun n : ℕ ↦ Real.exp (-(n : ℝ))
  exact Hyperreal.ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun n ↦ Real.exp_pos _)

private theorem expNegHyperreal_lt_epsilon_pow (m : ℕ) :
    expNegHyperreal < Hyperreal.epsilon ^ m := by
  change Hyperreal.ofSeq (fun n : ℕ ↦ Real.exp (-(n : ℝ))) <
    Hyperreal.ofSeq fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ m
  refine Hyperreal.ofSeq_lt_ofSeq.mpr (Nat.hyperfilter_le_atTop ?_)
  have ht : Tendsto (fun n : ℕ ↦ Real.exp (n : ℝ) / (n : ℝ) ^ m) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop m).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 1, eventually_ge_atTop 1] with n hgt hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (by exact_mod_cast hn1) m
  have h1 : (n : ℝ) ^ m < Real.exp (n : ℝ) := (one_lt_div hpow_pos).mp hgt
  rw [Real.exp_neg, inv_pow, inv_lt_inv₀ (Real.exp_pos _) hpow_pos]
  exact h1

private theorem finite_distinct_monosemium_sum_lb (E : Finset ℝ) (hE : E.Nonempty) (c : ℝ → ℝ)
    (hc : ∀ e ∈ E, c e ≠ 0) :
    let eMax := E.max' hE
    let S := ∑ e ∈ E, (c e : ℝ*) * omegaRpow e
    IsInfinitesimal (S / ((c eMax : ℝ*) * omegaRpow eMax) - 1) ∧
      ((|c eMax| / 2 : ℝ) : ℝ*) * omegaRpow eMax < |S| := by
  intro eMax S
  have heMax_mem : eMax ∈ E := E.max'_mem hE
  have hceMax : c eMax ≠ 0 := hc eMax heMax_mem
  have hlead_ne : (c eMax : ℝ*) * omegaRpow eMax ≠ 0 :=
    mul_ne_zero (Hyperreal.coe_ne_zero.mpr hceMax) (omegaRpow_ne_zero eMax)
  have hsplit : S = (c eMax : ℝ*) * omegaRpow eMax +
      ∑ e ∈ E.erase eMax, (c e : ℝ*) * omegaRpow e := by
    dsimp [S]
    rw [← Finset.add_sum_erase E _ heMax_mem]
  have hquot : S / ((c eMax : ℝ*) * omegaRpow eMax) - 1 =
      ∑ e ∈ E.erase eMax, ((c e / c eMax : ℝ) : ℝ*) * omegaRpow (e - eMax) := by
    rw [hsplit, add_div, div_self hlead_ne, add_sub_cancel_left, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← div_eq_mul_inv, omegaRpow_sub, Hyperreal.coe_div]
    field_simp [Hyperreal.coe_ne_zero.mpr hceMax, omegaRpow_ne_zero eMax]
  have hinf : IsInfinitesimal (S / ((c eMax : ℝ*) * omegaRpow eMax) - 1) := by
    rw [hquot]
    refine Finset.sum_induction _ (fun x ↦ IsInfinitesimal x)
      (fun _ _ hx hy ↦ isInfinitesimal_add hx hy) isInfinitesimal_zero fun e he ↦ ?_
    obtain ⟨hne, he_mem⟩ := Finset.mem_erase.mp he
    exact isInfinitesimal_mul_coe _
      (isInfinitesimal_omegaRpow_iff.mpr (sub_neg.mpr (lt_of_le_of_ne (E.le_max' e he_mem) hne)))
  refine ⟨hinf, ?_⟩
  have hk_inf : |S / ((c eMax : ℝ*) * omegaRpow eMax) - 1| < (1 / 2 : ℝ*) := by
    simpa using (isInfinitesimal_iff_lt.mp hinf) 2
  have hsub_ge : (1 / 2 : ℝ*) < |S / ((c eMax : ℝ*) * omegaRpow eMax)| := by
    have htri := abs_sub_abs_le_abs_sub (1 : ℝ*) (S / ((c eMax : ℝ*) * omegaRpow eMax))
    rw [abs_one, abs_sub_comm] at htri
    linarith
  have hmul := mul_lt_mul_of_pos_right hsub_ge (abs_pos.mpr hlead_ne)
  have hrhs_eq : |S / ((c eMax : ℝ*) * omegaRpow eMax)| * |(c eMax : ℝ*) * omegaRpow eMax| =
      |S| := by
    rw [← abs_mul, div_mul_cancel₀ _ hlead_ne]
  have hlhs_eq : (1 / 2 : ℝ*) * |(c eMax : ℝ*) * omegaRpow eMax| =
      ((|c eMax| / 2 : ℝ) : ℝ*) * omegaRpow eMax := by
    rw [abs_mul, abs_of_pos (omegaRpow_pos eMax), ← Hyperreal.coe_abs, Hyperreal.coe_div]
    norm_num
    ring
  rw [hrhs_eq, hlhs_eq] at hmul
  exact hmul

/-- Repaired structural theorem for finite sums of distinct-exponent monosemia: every nonempty
finite sum `S = ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i)` with `Set.InjOn k s` and `∀ i ∈ s, r i ≠ 0`
has a unique highest-exponent leading term `iMax ∈ s` that dominates `S` up to an infinitesimal
relative error, preserves `ArchimedeanClass.mk S = ArchimedeanClass.mk (ω ^ k iMax)`, and has
normalized standard part `ArchimedeanClass.stdPart (S / ω ^ k iMax) = r iMax`. -/
theorem order_monosemium_leading_term {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (r k : ι → ℝ) (hinj : Set.InjOn k s) (hr : ∀ i ∈ s, r i ≠ 0) :
    ∃ iMax ∈ s, (∀ i ∈ s, k i ≤ k iMax) ∧
      (let S := ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i)
       let lead := (r iMax : ℝ*) * omegaRpow (k iMax)
       S ≠ 0 ∧
         IsInfinitesimal (S / lead - 1) ∧
         ArchimedeanClass.mk S = ArchimedeanClass.mk (omegaRpow (k iMax)) ∧
         ArchimedeanClass.stdPart (S / omegaRpow (k iMax)) = r iMax) := by
  classical
  obtain ⟨iMax, hiMax, hmax⟩ := Finset.exists_max_image s k hs
  refine ⟨iMax, hiMax, hmax, ?_⟩
  let E : Finset ℝ := s.image k
  have hE : E.Nonempty := hs.image k
  let c : ℝ → ℝ := fun e ↦ if h : ∃ i ∈ s, k i = e then r h.choose else 0
  have hc_eq : ∀ i ∈ s, c (k i) = r i := fun i hi ↦ by
    have hex : ∃ j ∈ s, k j = k i := ⟨i, hi, rfl⟩
    simp only [c, dite_eq_left hex]
    exact congrArg r (hinj hex.choose_spec.1 hi hex.choose_spec.2)
  have hc_ne : ∀ e ∈ E, c e ≠ 0 := fun e he ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    rw [hc_eq i hi]
    exact hr i hi
  have heMax_eq : E.max' hE = k iMax := by
    refine le_antisymm (Finset.max'_le _ _ _ fun e he ↦ ?_) (Finset.le_max' _ _ ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he; exact hmax i hi
    · exact Finset.mem_image_of_mem k hiMax
  have hsum_eq : ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i) =
      ∑ e ∈ E, (c e : ℝ*) * omegaRpow e := by
    rw [Finset.sum_image (f := fun e ↦ (c e : ℝ*) * omegaRpow e)
      (fun i hi j hj hij ↦ hinj hi hj hij)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hc_eq i hi]
  obtain ⟨hinf, hlb⟩ := finite_distinct_monosemium_sum_lb E hE c hc_ne
  rw [heMax_eq, hc_eq iMax hiMax, ← hsum_eq] at hinf hlb
  set S := ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i)
  set lead := (r iMax : ℝ*) * omegaRpow (k iMax)
  have hS_ne : S ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlb
    have hpos : (0 : ℝ*) < ((|r iMax| / 2 : ℝ) : ℝ*) * omegaRpow (k iMax) :=
      mul_pos (Hyperreal.coe_pos.mpr (div_pos (abs_pos.mpr (hr iMax hiMax)) two_pos))
        (omegaRpow_pos (k iMax))
    exact hpos.not_gt hlb
  have hmk_inf : 0 < ArchimedeanClass.mk (S / lead - 1) :=
    isInfinitesimal_iff_archimedeanClassMk_pos.mp hinf
  have hmk_div : ArchimedeanClass.mk (S / lead) = 0 := by
    have hadd : S / lead = 1 + (S / lead - 1) := by ring
    have hmk1 : ArchimedeanClass.mk (1 : ℝ*) < ArchimedeanClass.mk (S / lead - 1) := by
      rw [ArchimedeanClass.mk_one]
      exact hmk_inf
    rw [hadd, ArchimedeanClass.mk_add_eq_mk_left hmk1, ArchimedeanClass.mk_one]
  have hmk_S : ArchimedeanClass.mk S = ArchimedeanClass.mk (omegaRpow (k iMax)) := by
    have hlead_ne : lead ≠ 0 :=
      mul_ne_zero (Hyperreal.coe_ne_zero.mpr (hr iMax hiMax)) (omegaRpow_ne_zero (k iMax))
    have hmul : S = (S / lead) * lead := (div_mul_cancel₀ S hlead_ne).symm
    rw [hmul, ArchimedeanClass.mk_mul, hmk_div, zero_add]
    dsimp [lead]
    rw [Hyperreal.archimedeanClassMk_coe (hr iMax hiMax), zero_add]
  have hstd : ArchimedeanClass.stdPart (S / omegaRpow (k iMax)) = r iMax := by
    have hsub_inf : IsInfinitesimal (S / omegaRpow (k iMax) - (r iMax : ℝ*)) := by
      have hmul : S / omegaRpow (k iMax) - (r iMax : ℝ*) = (r iMax : ℝ*) * (S / lead - 1) := by
        have h1 : (r iMax : ℝ*) ≠ 0 := Hyperreal.coe_ne_zero.mpr (hr iMax hiMax)
        have h2 : omegaRpow (k iMax) ≠ 0 := omegaRpow_ne_zero (k iMax)
        dsimp [lead]
        field_simp [h1, h2]
      rw [hmul]
      exact isInfinitesimal_mul_coe (r iMax) hinf
    have hmk_sub : 0 < ArchimedeanClass.mk (S / omegaRpow (k iMax) - (r iMax : ℝ*)) :=
      isInfinitesimal_iff_archimedeanClassMk_pos.mp hsub_inf
    have hmk_norm : 0 ≤ ArchimedeanClass.mk (S / omegaRpow (k iMax)) := by
      have hadd : S / omegaRpow (k iMax) =
          (r iMax : ℝ*) + (S / omegaRpow (k iMax) - (r iMax : ℝ*)) := by ring
      rw [hadd]
      exact (le_min (Hyperreal.archimedeanClassMk_coe_nonneg _) hmk_sub.le).trans
        (ArchimedeanClass.min_le_mk_add _ _)
    exact (ArchimedeanClass.mk_sub_pos_iff Hyperreal.coeRingHom hmk_norm).mp hmk_sub
  exact ⟨hS_ne, hinf, hmk_S, hstd⟩

private theorem not_exists_finite_monosemium_sum_exp (s : Finset ℕ) (r k : ℕ → ℝ) :
    expNegHyperreal ≠ ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i) := by
  classical
  intro heq
  let c : ℝ → ℝ := fun e ↦ ∑ i ∈ s with k i = e, r i
  let E : Finset ℝ := (s.image k).filter fun e ↦ c e ≠ 0
  have hsum_eq : ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i) =
      ∑ e ∈ E, (c e : ℝ*) * omegaRpow e := by
    have h1 : ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i) =
        ∑ e ∈ s.image k, ∑ i ∈ s with k i = e, (r i : ℝ*) * omegaRpow (k i) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hi ↦ Finset.mem_image_of_mem k hi)
        (fun i ↦ (r i : ℝ*) * omegaRpow (k i))).symm
    have h2 : ∀ e ∈ s.image k,
        (∑ i ∈ s with k i = e, (r i : ℝ*) * omegaRpow (k i)) = (c e : ℝ*) * omegaRpow e := by
      intro e _
      have hcongr : ∑ i ∈ s with k i = e, (r i : ℝ*) * omegaRpow (k i) =
          ∑ i ∈ s with k i = e, (r i : ℝ*) * omegaRpow e :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, ← Finset.sum_mul]
      dsimp only [c]
      congr 1
      exact (map_sum Hyperreal.coeRingHom r _).symm
    rw [h1, Finset.sum_congr rfl h2]
    refine (Finset.sum_filter_of_ne fun e _ hne ↦ ?_).symm
    intro hc0
    exact hne (by simp [hc0])
  by_cases hE : E.Nonempty
  · obtain ⟨_, hlb⟩ :=
      finite_distinct_monosemium_sum_lb E hE c fun e he ↦ (Finset.mem_filter.mp he).2
    set eMax := E.max' hE
    rw [← hsum_eq, ← heq, abs_of_pos expNegHyperreal_pos] at hlb
    have hceMax : c eMax ≠ 0 := (Finset.mem_filter.mp (E.max'_mem hE)).2
    have hhalf_pos : 0 < |c eMax| / 2 := div_pos (abs_pos.mpr hceMax) two_pos
    obtain ⟨m, hm⟩ := exists_nat_gt (-eMax)
    have hinf_prod : IsInfinite (omegaRpow (eMax + (m : ℝ))) :=
      isInfinite_omegaRpow_iff.mpr (by linarith)
    have hgt_inv : (((|c eMax| / 2)⁻¹ : ℝ) : ℝ*) < omegaRpow (eMax + (m : ℝ)) := by
      obtain ⟨N, hN⟩ := exists_nat_gt ((|c eMax| / 2)⁻¹)
      have hN' : (((|c eMax| / 2)⁻¹ : ℝ) : ℝ*) < ((N : ℝ) : ℝ*) := Hyperreal.coe_lt_coe.mpr hN
      have hN'' : ((N : ℝ) : ℝ*) = (N : ℝ*) := map_natCast Hyperreal.coeRingHom N
      have hinfN := hinf_prod N
      rw [abs_of_pos (omegaRpow_pos _)] at hinfN
      exact (hN'.trans_eq hN'').trans hinfN
    have hmul : (1 : ℝ*) < ((|c eMax| / 2 : ℝ) : ℝ*) * omegaRpow (eMax + (m : ℝ)) := by
      have hcpos : (0 : ℝ*) < ((|c eMax| / 2 : ℝ) : ℝ*) := Hyperreal.coe_pos.mpr hhalf_pos
      have h1 := mul_lt_mul_of_pos_left hgt_inv hcpos
      rwa [← Hyperreal.coe_mul, mul_inv_cancel₀ hhalf_pos.ne', Hyperreal.coe_one] at h1
    have heps_lt : Hyperreal.epsilon ^ m < ((|c eMax| / 2 : ℝ) : ℝ*) * omegaRpow eMax := by
      have h2 := mul_lt_mul_of_pos_right hmul (omegaRpow_pos (-(m : ℝ)))
      have hprod : omegaRpow (eMax + (m : ℝ)) * omegaRpow (-(m : ℝ)) = omegaRpow eMax := by
        rw [← omegaRpow_add, add_neg_cancel_right]
      rw [one_mul, mul_assoc, hprod, omegaRpow_neg_nat] at h2
      exact h2
    exact (expNegHyperreal_lt_epsilon_pow m).not_gt (heps_lt.trans hlb)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hsum_eq
    rw [hsum_eq] at heq
    exact expNegHyperreal_pos.ne' heq

/-- Existence of a positive hyperreal smaller than every `Hyperreal.epsilon ^ m` and not
expressible as any finite linear combination of monosemia `omegaRpow (k i)`. -/
theorem exists_hyperreal_not_finite_monosemium_sum :
    ∃ ξ : ℝ*, 0 < ξ ∧ (∀ m : ℕ, ξ < Hyperreal.epsilon ^ m) ∧
      ∀ (s : Finset ℕ) (r k : ℕ → ℝ), ξ ≠ ∑ i ∈ s, (r i : ℝ*) * omegaRpow (k i) :=
  ⟨expNegHyperreal, expNegHyperreal_pos, expNegHyperreal_lt_epsilon_pow,
    not_exists_finite_monosemium_sum_exp⟩

/-- `${}^*\exp(-\omega)` is strictly positive in `ℝ*`. -/
theorem starExt_exp_neg_omega_pos : 0 < starExt Real.exp (-Hyperreal.omega) :=
  expNegHyperreal_pos

/-- For every real exponent `k : ℝ`, `${}^*\exp(-\omega) / \omega^k` is infinitesimal, showing that
`${}^*\exp(-\omega) > 0` admits no leading monosemium `(r : ℝ*) * omegaRpow k` (`r ≠ 0`) even up to
infinitesimal relative error. -/
theorem isInfinitesimal_starExt_exp_neg_omega_div_omegaRpow (k : ℝ) :
    IsInfinitesimal (starExt Real.exp (-Hyperreal.omega) / omegaRpow k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 - k)
  have hexp_lt : starExt Real.exp (-Hyperreal.omega) < omegaRpow (k - 1) := by
    calc starExt Real.exp (-Hyperreal.omega)
          < Hyperreal.epsilon ^ m := expNegHyperreal_lt_epsilon_pow m
      _ = omegaRpow (-(m : ℝ)) := (omegaRpow_neg_nat m).symm
      _ < omegaRpow (k - 1) := omegaRpow_lt_iff.mpr (by linarith)
  have hdiv_pos : 0 < starExt Real.exp (-Hyperreal.omega) / omegaRpow k :=
    div_pos starExt_exp_neg_omega_pos (omegaRpow_pos k)
  have hdiv_lt : starExt Real.exp (-Hyperreal.omega) / omegaRpow k < Hyperreal.epsilon := by
    calc starExt Real.exp (-Hyperreal.omega) / omegaRpow k
          < omegaRpow (k - 1) / omegaRpow k :=
            div_lt_div_of_pos_right hexp_lt (omegaRpow_pos k)
      _ = omegaRpow (-1) := by rw [← omegaRpow_sub]; ring_nf
      _ = Hyperreal.epsilon := omegaRpow_neg_one
  rw [isInfinitesimal_iff_lt]
  intro n
  rw [abs_of_pos hdiv_pos]
  exact hdiv_lt.trans ((abs_of_pos Hyperreal.epsilon_pos) ▸
    (isInfinitesimal_iff_lt.mp isInfinitesimal_epsilon n))

/-- Every real power `omegaRpow k` (`k : ℝ`) has strictly smaller Archimedean valuation than
`${}^*\exp(-\omega)`. -/
theorem archimedeanClassMk_omegaRpow_lt_starExt_exp_neg_omega (k : ℝ) :
    ArchimedeanClass.mk (omegaRpow k) <
      ArchimedeanClass.mk (starExt Real.exp (-Hyperreal.omega)) := by
  rw [ArchimedeanClass.mk_lt_mk]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [abs_pos.mpr (omegaRpow_ne_zero k)]
  · let n1 : ℕ+ := ⟨n, hn⟩
    have hn_pos : (0 : ℝ*) < (n1 : ℝ*) := by exact_mod_cast hn
    have hinf := (isInfinitesimal_iff_lt.mp
      (isInfinitesimal_starExt_exp_neg_omega_div_omegaRpow k)) n1
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr (omegaRpow_ne_zero k))] at hinf
    have hmul := mul_lt_mul_of_pos_left hinf hn_pos
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    change (n : ℝ*) * |starExt Real.exp (-Hyperreal.omega)| < |omegaRpow k| at hmul
    simpa only [nsmul_eq_mul] using hmul

/-- Refutation of `corollary*` (`main.tex:165–170`): in the canonical order topology
`Preorder.topology ℝ*`, it is false that every `ξ : ℝ*` can be represented as an
order-convergent countable series of monosemia `∑_{i=0}^∞ (r i : ℝ*) * omegaRpow (k i)` —
whether `k` is required to be strictly increasing (as literally stated), strictly decreasing, or
completely unrestricted (and likewise for unconditional `HasSum`). -/
theorem corollary_monosemium_series_counterexample :
    (¬ ∀ ξ : ℝ*, ∃ (r k : ℕ → ℝ), StrictMono k ∧
        let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (r i : ℝ*) * omegaRpow (k i)) atTop (nhds ξ)) ∧
      (¬ ∀ ξ : ℝ*, ∃ (r k : ℕ → ℝ), StrictAnti k ∧
        let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (r i : ℝ*) * omegaRpow (k i)) atTop (nhds ξ)) ∧
      (¬ ∀ ξ : ℝ*, ∃ (r k : ℕ → ℝ),
        let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (r i : ℝ*) * omegaRpow (k i)) atTop (nhds ξ)) ∧
      (¬ ∀ ξ : ℝ*, ∃ (r k : ℕ → ℝ),
        let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
        HasSum (fun i ↦ (r i : ℝ*) * omegaRpow (k i)) ξ) := by
  have hbase : ¬ ∀ ξ : ℝ*, ∃ (r k : ℕ → ℝ),
      let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (r i : ℝ*) * omegaRpow (k i)) atTop (nhds ξ) := by
    intro hall
    obtain ⟨r, k, hlim⟩ := hall expNegHyperreal
    obtain ⟨N₀, -, heq⟩ := finite_sum_of_order_convergent
      (fun i ↦ (r i : ℝ*) * omegaRpow (k i)) expNegHyperreal hlim
    exact not_exists_finite_monosemium_sum_exp (Finset.range N₀) r k heq
  refine ⟨fun h ↦ hbase fun ξ ↦ let ⟨r, k, _, hlim⟩ := h ξ; ⟨r, k, hlim⟩,
    fun h ↦ hbase fun ξ ↦ let ⟨r, k, _, hlim⟩ := h ξ; ⟨r, k, hlim⟩,
    hbase,
    fun h ↦ hbase fun ξ ↦ let ⟨r, k, hsum⟩ := h ξ; ⟨r, k, by
      let _ : TopologicalSpace ℝ* := Preorder.topology ℝ*
      exact hsum.tendsto_sum_nat⟩⟩

end MonosemiaAndSeries

/-! ### Transfer principle -/

section TransferPrinciple

open FirstOrder FirstOrder.Language

/-- Canonical elementary embedding of `ℝ` into `ℝ*` in the ordered-ring language
`Language.ring.sum Language.order`, obtained via `IsRealClosed.toOrderRingElementaryEmbedding`. -/
def hyperrealOrderRingElementaryEmbedding :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let _ := Ring.compatibleRingOfRing ℝ*
    let _ := Language.orderStructure ℝ*
    ℝ ↪ₑ[Language.ring.sum Language.order] ℝ* := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let _ := Ring.compatibleRingOfRing ℝ*
  let _ := Language.orderStructure ℝ*
  exact IsRealClosed.toOrderRingElementaryEmbedding Hyperreal.coeRingHom.toRingHom

/-- Applying `hyperrealOrderRingElementaryEmbedding` evaluates to the real coercion `(r : ℝ*)`. -/
theorem hyperrealOrderRingElementaryEmbedding_apply (r : ℝ) :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let _ := Ring.compatibleRingOfRing ℝ*
    let _ := Language.orderStructure ℝ*
    hyperrealOrderRingElementaryEmbedding r = (r : ℝ*) := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let _ := Ring.compatibleRingOfRing ℝ*
  let _ := Language.orderStructure ℝ*
  rfl

/-- Transfer Principle in the ordered-ring language for bounded formulas. -/
theorem transfer_orderRing_boundedFormula {α : Type*} {n : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula α n)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let _ := Ring.compatibleRingOfRing ℝ*
    let _ := Language.orderStructure ℝ*
    φ.Realize (Hyperreal.coeRingHom ∘ v) (Hyperreal.coeRingHom ∘ xs) ↔ φ.Realize v xs := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let _ := Ring.compatibleRingOfRing ℝ*
  let _ := Language.orderStructure ℝ*
  exact hyperrealOrderRingElementaryEmbedding.map_boundedFormula φ v xs

/-- Transfer Principle in the ordered-ring language for first-order formulas. -/
theorem transfer_orderRing_formula {α : Type*}
    (φ : (Language.ring.sum Language.order).Formula α) (v : α → ℝ) :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let _ := Ring.compatibleRingOfRing ℝ*
    let _ := Language.orderStructure ℝ*
    φ.Realize (Hyperreal.coeRingHom ∘ v) ↔ φ.Realize v := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let _ := Ring.compatibleRingOfRing ℝ*
  let _ := Language.orderStructure ℝ*
  exact hyperrealOrderRingElementaryEmbedding.map_formula φ v

/-- Transfer Principle in the ordered-ring language for first-order sentences. -/
theorem transfer_orderRing_sentence
    (σ : (Language.ring.sum Language.order).Sentence) :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    let _ := Ring.compatibleRingOfRing ℝ*
    let _ := Language.orderStructure ℝ*
    ℝ* ⊨ σ ↔ ℝ ⊨ σ := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let _ := Ring.compatibleRingOfRing ℝ*
  let _ := Language.orderStructure ℝ*
  exact (hyperrealOrderRingElementaryEmbedding.map_sentence σ).symm

/-- Canonical identification between `FirstOrder.Language.Ultrapower (hyperfilter ℕ) ℝ` and `ℝ*`,
wrapping `FirstOrder.Language.Ultrapower.germEquiv ℝ (hyperfilter ℕ)`. -/
def hyperrealUltrapowerEquiv : Ultrapower (hyperfilter ℕ) ℝ ≃ ℝ* :=
  Ultrapower.germEquiv ℝ (hyperfilter ℕ)

/-- `hyperrealUltrapowerEquiv` sends constant ultrapower elements to real coercions `(r : ℝ*)`. -/
@[simp, grind =]
theorem hyperrealUltrapowerEquiv_const (r : ℝ) :
    hyperrealUltrapowerEquiv (Ultrapower.const (hyperfilter ℕ) r) = (r : ℝ*) :=
  Ultrapower.germEquiv_const (hyperfilter ℕ) r

/-- `hyperrealUltrapowerEquiv.symm` sends `(r : ℝ*)` to `Ultrapower.const (hyperfilter ℕ) r`. -/
@[simp, grind =]
theorem hyperrealUltrapowerEquiv_symm_coe (r : ℝ) :
    hyperrealUltrapowerEquiv.symm (r : ℝ*) = Ultrapower.const (hyperfilter ℕ) r :=
  Ultrapower.germEquiv_symm_const (hyperfilter ℕ) r

/-- `hyperrealUltrapowerEquiv` sends sequence classes to `Hyperreal.ofSeq`. -/
@[simp, grind =]
theorem hyperrealUltrapowerEquiv_coe (g : ℕ → ℝ) :
    hyperrealUltrapowerEquiv (g : Ultrapower (hyperfilter ℕ) ℝ) = Hyperreal.ofSeq g := rfl

/-- Canonical diagonal elementary embedding `ℝ ↪ₑ[L] Ultrapower (hyperfilter ℕ) ℝ` for an
arbitrary first-order language `L` equipped with `[L.Structure ℝ]`. -/
def ultrapowerElementaryEmbedding (L : Language) [L.Structure ℝ] :
    ℝ ↪ₑ[L] Ultrapower (hyperfilter ℕ) ℝ :=
  Ultrapower.elementaryEmbedding L ℝ (hyperfilter ℕ)

/-- Arbitrary-language Transfer Principle (bounded formulas) via Łoś's theorem on
`FirstOrder.Language.Ultrapower (hyperfilter ℕ) ℝ`. -/
theorem transfer_ultrapower_boundedFormula {L : Language} [L.Structure ℝ]
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → ℝ) (xs : Fin n → ℝ) :
    φ.Realize (Ultrapower.const (hyperfilter ℕ) ∘ v)
        (Ultrapower.const (hyperfilter ℕ) ∘ xs) ↔
      φ.Realize v xs :=
  Ultrapower.boundedFormula_realize_const (hyperfilter ℕ) φ v xs

/-- Arbitrary-language Transfer Principle (formulas) on
`FirstOrder.Language.Ultrapower (hyperfilter ℕ) ℝ`. -/
theorem transfer_ultrapower_formula {L : Language} [L.Structure ℝ] {α : Type*}
    (φ : L.Formula α) (v : α → ℝ) :
    φ.Realize (Ultrapower.const (hyperfilter ℕ) ∘ v) ↔ φ.Realize v :=
  Ultrapower.formula_realize_const (hyperfilter ℕ) φ v

/-- Arbitrary-language Transfer Principle (sentences) on
`FirstOrder.Language.Ultrapower (hyperfilter ℕ) ℝ`. -/
theorem transfer_ultrapower_sentence {L : Language} [L.Structure ℝ] (σ : L.Sentence) :
    Ultrapower (hyperfilter ℕ) ℝ ⊨ σ ↔ ℝ ⊨ σ :=
  Ultrapower.sentence_realize_iff (hyperfilter ℕ) σ

end TransferPrinciple

/-! ### Lexicographic multiobjective optimization and NSA equivalence -/

section LMOPAndNSAEquivalence

/-- An LMOP (sequential prefix minimization) is equivalent to lexicographic minimization
`Multiobjective.IsLexMinOn`. -/
theorem lmop_iff_isSequentialLexMinOn {U : Type*} {n : ℕ} (Ω : Set U) (f : U → Fin n → ℝ)
    (xStar : U) :
    Multiobjective.IsLexMinOn Ω f xStar ↔ Multiobjective.IsSequentialLexMinOn Ω f xStar :=
  Multiobjective.isLexMinOn_iff_isSequentialLexMinOn

/-- Sequential recursive level-set characterization of LMOP optimality at horizon `n`. -/
theorem lmop_iff_mem_lexLevelSet {U : Type*} {n : ℕ} (Ω : Set U) (f : U → Fin n → ℝ)
    (xStar : U) :
    Multiobjective.IsLexMinOn Ω f xStar ↔ xStar ∈ Multiobjective.lexLevelSet Ω f n :=
  Multiobjective.mem_lexLevelSet_iff_isLexMinOn.symm

/-- NSA Scalarization Equivalence: for positive hyperreal weights `β : Fin n → ℝ*` with
infinitesimal adjacent ratios `IsInfinitesimal (β ⟨i.1 + 1, hi⟩ / β i)`, minimizing the hyperreal
scalar objective `∑ i, β i * (f x i : ℝ*)` over `Ω` at `xStar ∈ Ω` is equivalent to
lexicographic optimality `Multiobjective.IsLexMinOn Ω f xStar`. -/
theorem lmop_iff_isMinOn_hyperrealWeighted {U : Type*} {n : ℕ} {Ω : Set U}
    {β : Fin n → ℝ*} (hβ_pos : ∀ i, 0 < β i)
    (hβ_inf : ∀ (i : Fin n) (hi : i.1 + 1 < n), IsInfinitesimal (β ⟨i.1 + 1, hi⟩ / β i))
    {f : U → Fin n → ℝ} {xStar : U} (hxStar : xStar ∈ Ω) :
    IsMinOn (Multiobjective.hyperrealWeightedObj β f) Ω xStar ↔
      Multiobjective.IsLexMinOn Ω f xStar :=
  Multiobjective.isMinOn_hyperrealWeightedObj_iff_isLexMinOn hβ_pos
    (fun i hi ↦ isInfinitesimal_iff_archimedeanClassMk_pos.mp (hβ_inf i hi)) hxStar

/-- Sequential-program form of the NSA Scalarization Equivalence. -/
theorem lmop_sequential_iff_isMinOn_hyperrealWeighted {U : Type*} {n : ℕ} {Ω : Set U}
    {β : Fin n → ℝ*} (hβ_pos : ∀ i, 0 < β i)
    (hβ_inf : ∀ (i : Fin n) (hi : i.1 + 1 < n), IsInfinitesimal (β ⟨i.1 + 1, hi⟩ / β i))
    {f : U → Fin n → ℝ} {xStar : U} (hxStar : xStar ∈ Ω) :
    IsMinOn (Multiobjective.hyperrealWeightedObj β f) Ω xStar ↔
      Multiobjective.IsSequentialLexMinOn Ω f xStar :=
  (lmop_iff_isMinOn_hyperrealWeighted hβ_pos hβ_inf hxStar).trans
    (lmop_iff_isSequentialLexMinOn Ω f xStar)

/-- Recursive level-set form of the NSA Scalarization Equivalence. -/
theorem lmop_levelSet_iff_isMinOn_hyperrealWeighted {U : Type*} {n : ℕ} {Ω : Set U}
    {β : Fin n → ℝ*} (hβ_pos : ∀ i, 0 < β i)
    (hβ_inf : ∀ (i : Fin n) (hi : i.1 + 1 < n), IsInfinitesimal (β ⟨i.1 + 1, hi⟩ / β i))
    {f : U → Fin n → ℝ} {xStar : U} (hxStar : xStar ∈ Ω) :
    IsMinOn (Multiobjective.hyperrealWeightedObj β f) Ω xStar ↔
      xStar ∈ Multiobjective.lexLevelSet Ω f n :=
  (lmop_iff_isMinOn_hyperrealWeighted hβ_pos hβ_inf hxStar).trans
    (lmop_iff_mem_lexLevelSet Ω f xStar)

/-- Canonical `ε`-power specialization of the NSA Scalarization Equivalence using
`Multiobjective.epsilonWeightedObj f x = ∑ i, ε ^ i * (f x i : ℝ*)`. -/
theorem lmop_iff_isMinOn_epsilonWeighted {U : Type*} {n : ℕ} {Ω : Set U}
    {f : U → Fin n → ℝ} {xStar : U} (hxStar : xStar ∈ Ω) :
    IsMinOn (Multiobjective.epsilonWeightedObj f) Ω xStar ↔
      Multiobjective.IsLexMinOn Ω f xStar :=
  Multiobjective.isMinOn_epsilonWeightedObj_iff_isLexMinOn hxStar

/-- Existential LMOP–NSA equivalence theorem: for any feasible domain `Ω : Set U` and real
objective map `f : U → Fin n → ℝ`, there exist positive hyperreal weights `β : Fin n → ℝ*` with
infinitesimal consecutive ratios such that minimizing `∑ i, β i * (f x i : ℝ*)` over `Ω` is
equivalent to lexicographic optimality on `Ω`. -/
theorem theo_nsa_equivalence {U : Type*} {n : ℕ} (Ω : Set U) (f : U → Fin n → ℝ) :
    ∃ β : Fin n → ℝ*, (∀ i, 0 < β i) ∧
      (∀ (i : Fin n) (hi : i.1 + 1 < n), IsInfinitesimal (β ⟨i.1 + 1, hi⟩ / β i)) ∧
      ∀ xStar ∈ Ω,
        IsMinOn (Multiobjective.hyperrealWeightedObj β f) Ω xStar ↔
          Multiobjective.IsLexMinOn Ω f xStar := by
  refine ⟨fun i ↦ Hyperreal.epsilon ^ (i : ℕ), fun i ↦ pow_pos Hyperreal.epsilon_pos i.1,
    fun i _ ↦ ?_, fun xStar hxStar ↦ ?_⟩
  · have hdiv : Hyperreal.epsilon ^ (i.1 + 1) / Hyperreal.epsilon ^ i.1 = Hyperreal.epsilon := by
      rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ Hyperreal.epsilon_ne_zero)]
    simpa only [Fin.val_mk, hdiv] using isInfinitesimal_epsilon
  · exact lmop_iff_isMinOn_epsilonWeighted hxStar

end LMOPAndNSAEquivalence

end Papers.arxiv_2409_16956

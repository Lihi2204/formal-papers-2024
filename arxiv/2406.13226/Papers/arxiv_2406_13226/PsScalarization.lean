module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Optimizing
   Inventory Management through Multiobjective Reverse Logistics with Environmental Impact",
   arXiv:2406.13226, https://arxiv.org/abs/2406.13226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.WeightedConstraint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pascoletti-Serafini Goal-Attainment Scalarization

This module formalizes in Lean under standard Lean axioms the Pascoletti–Serafini
(goal-attainment) multiobjective scalarization `(PS)` from `arXiv:2406.13226`:

- **Epigraph and collapsed objective formulations**: `psEpigraphSet`, `IsPsEpigraphOpt`, and
  `psObj`, together with the exact epigraph-to-maximum equivalence
  `isPsEpigraphOpt_iff_isMinOn_psObj` and agreement `psObj_eq_chebyshevObj` with
  `Multiobjective.chebyshevObj` above the reference vector.
- **Pareto efficiency**: unconditional weak Pareto efficiency (`IsPsEpigraphOpt.isWeaklyEfficient`,
  `isWeaklyEfficient_of_isMinOn_psObj`) for arbitrary reference vectors `u : ι → ℝ` and strictly
  positive weights, and strict Pareto efficiency under objective uniqueness or additive
  tie-breaking.
- **Non-convex completeness and sharpness**: complete characterization of weak and strict Pareto
  efficiency over `Multiobjective.posSimplexSet ι` for strict utopia vectors, together with the
  non-utopia counterexample `exists_isEfficient_not_isMinOn_psObj_of_not_utopia` and the
  tied-minimizer benchmark `exists_isPsEpigraphOpt_not_isEfficient`.

## Main declarations

- `psEpigraphSet`, `IsPsEpigraphOpt`, `psObj`, `psObj_fin_two`.
- `isPsEpigraphOpt_iff_isMinOn_psObj`, `psObj_eq_chebyshevObj`,
  `isMinOn_psObj_iff_isMinOn_chebyshevObj`.
- `IsPsEpigraphOpt.isWeaklyEfficient`, `isWeaklyEfficient_of_isMinOn_psObj`,
  `isEfficient_of_isPsEpigraphOpt_unique_obj`, `isEfficient_of_isMinOn_psObj_and_sum_le`.
- `isWeaklyEfficient_iff_exists_posSimplexSet_isPsEpigraphOpt`,
  `exists_posSimplexSet_unique_obj_isPsEpigraphOpt_of_isEfficient`,
  `isEfficient_iff_exists_posSimplexSet_unique_obj_isPsEpigraphOpt`.
- `exists_isEfficient_not_isMinOn_psObj_of_not_utopia`,
  `exists_isPsEpigraphOpt_not_isEfficient`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.13226`):

- Section 4.2, `\label{P-S}` ($PS$, Eq. (8)): `psEpigraphSet`, `IsPsEpigraphOpt`,
  `psObj`, `psObj_fin_two`, `isPsEpigraphOpt_iff_isMinOn_psObj`, `psObj_eq_chebyshevObj`,
  `isMinOn_psObj_iff_isMinOn_chebyshevObj`, `IsPsEpigraphOpt.isWeaklyEfficient`,
  `isWeaklyEfficient_of_isMinOn_psObj`, `isEfficient_of_isPsEpigraphOpt_unique_obj`,
  `isEfficient_of_isMinOn_psObj_and_sum_le`,
  `isWeaklyEfficient_iff_exists_posSimplexSet_isPsEpigraphOpt`,
  `exists_posSimplexSet_unique_obj_isPsEpigraphOpt_of_isEfficient`,
  `isEfficient_iff_exists_posSimplexSet_unique_obj_isPsEpigraphOpt`,
  `exists_isEfficient_not_isMinOn_psObj_of_not_utopia`.
- Section 7.2, Algorithm 2: `exists_isPsEpigraphOpt_not_isEfficient`.

## Formalization Notes

In `arXiv:2406.13226` Section 7.2, Algorithm 2 Step 4(b)–Step 5 states that all
recorded solutions are Pareto points, while Step 4(b) determines weakly efficient solutions. When
epigraph minimizers of $(PS)$ in Algorithm 2 Step 4(a)–(b) are non-unique
(`exists_isPsEpigraphOpt_not_isEfficient`), arbitrary optimal solutions guarantee weak Pareto
efficiency (`Multiobjective.IsWeaklyEfficient`) rather than strict Pareto efficiency
(`Multiobjective.IsEfficient`). Strict Pareto efficiency holds under objective uniqueness
(`isEfficient_of_isPsEpigraphOpt_unique_obj`) or additive tie-breaking
(`isEfficient_of_isMinOn_psObj_and_sum_le`).
-/

@[expose] public section

namespace Papers.arxiv_2406_13226

/-! ### Pascoletti–Serafini / goal-attainment scalarization -/

section PascolettiSerafini

/-- Epigraph feasible set `{p : ℝ × U | p.2 ∈ S ∧ ∀ i, w i * (J p.2 i - u i) ≤ p.1}` of the
Pascoletti–Serafini scalarization relative to weights `w` and reference `u`. -/
def psEpigraphSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w u : ι → ℝ) : Set (ℝ × U) :=
  {p | p.2 ∈ S ∧ ∀ i, w i * (J p.2 i - u i) ≤ p.1}

/-- Optimality predicate for the Pascoletti–Serafini epigraph scalarization. -/
def IsPsEpigraphOpt {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w u : ι → ℝ)
    (pStar : ℝ × U) : Prop :=
  pStar ∈ psEpigraphSet S J w u ∧ IsMinOn Prod.fst (psEpigraphSet S J w u) pStar

/-- Collapsed Pascoletti–Serafini (goal-attainment) objective
`max_{i ∈ ι} w i * (J x i - u i)` over `[Fintype ι] [Nonempty ι]`. -/
noncomputable def psObj {U ι : Type*} [Fintype ι] [Nonempty ι] (w u : ι → ℝ) (J : U → ι → ℝ)
    (x : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * (J x i - u i))

section EpigraphAPI

variable {U ι : Type*}

theorem psEpigraphSet_def (S : Set U) (J : U → ι → ℝ) (w u : ι → ℝ) :
    psEpigraphSet S J w u = {p | p.2 ∈ S ∧ ∀ i, w i * (J p.2 i - u i) ≤ p.1} := rfl

@[simp, grind =]
theorem mem_psEpigraphSet_iff {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {p : ℝ × U} :
    p ∈ psEpigraphSet S J w u ↔ p.2 ∈ S ∧ ∀ i, w i * (J p.2 i - u i) ≤ p.1 := Iff.rfl

theorem isPsEpigraphOpt_def (S : Set U) (J : U → ι → ℝ) (w u : ι → ℝ) (pStar : ℝ × U) :
    IsPsEpigraphOpt S J w u pStar =
      (pStar ∈ psEpigraphSet S J w u ∧ IsMinOn Prod.fst (psEpigraphSet S J w u) pStar) := rfl

@[simp, grind =]
theorem isPsEpigraphOpt_iff {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {pStar : ℝ × U} :
    IsPsEpigraphOpt S J w u pStar ↔
      pStar ∈ psEpigraphSet S J w u ∧ IsMinOn Prod.fst (psEpigraphSet S J w u) pStar := Iff.rfl

theorem IsPsEpigraphOpt.mem_psEpigraphSet {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ}
    {pStar : ℝ × U} (h : IsPsEpigraphOpt S J w u pStar) : pStar ∈ psEpigraphSet S J w u := h.1

theorem IsPsEpigraphOpt.snd_mem {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {pStar : ℝ × U}
    (h : IsPsEpigraphOpt S J w u pStar) : pStar.2 ∈ S := h.1.1

theorem IsPsEpigraphOpt.isMinOn {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {pStar : ℝ × U}
    (h : IsPsEpigraphOpt S J w u pStar) : IsMinOn Prod.fst (psEpigraphSet S J w u) pStar := h.2

end EpigraphAPI

section PsObjTheory

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

theorem psObj_def (w u : ι → ℝ) (J : U → ι → ℝ) (x : U) :
    psObj w u J x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * (J x i - u i)) := rfl

@[simp, grind =]
theorem psObj_apply (w u : ι → ℝ) (J : U → ι → ℝ) (x : U) :
    psObj w u J x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * (J x i - u i)) := rfl

/-- Upper-bound property `w i * (J x i - u i) ≤ psObj w u J x`. -/
theorem le_psObj (w u : ι → ℝ) (J : U → ι → ℝ) (x : U) (i : ι) :
    w i * (J x i - u i) ≤ psObj w u J x :=
  Finset.le_sup' (fun j ↦ w j * (J x j - u j)) (Finset.mem_univ i)

theorem psObj_le_iff {w u : ι → ℝ} {J : U → ι → ℝ} {x : U} {c : ℝ} :
    psObj w u J x ≤ c ↔ ∀ i, w i * (J x i - u i) ≤ c := by
  simp only [psObj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem psObj_lt_iff {w u : ι → ℝ} {J : U → ι → ℝ} {x : U} {c : ℝ} :
    psObj w u J x < c ↔ ∀ i, w i * (J x i - u i) < c := by
  simp only [psObj_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- Two-criterion reduction of `psObj` on `Fin 2` to `max`. -/
theorem psObj_fin_two (w u : Fin 2 → ℝ) (J : U → Fin 2 → ℝ) (x : U) :
    psObj w u J x = max (w 0 * (J x 0 - u 0)) (w 1 * (J x 1 - u 1)) := by
  refine le_antisymm (psObj_le_iff.mpr fun i ↦ ?_)
    (max_le (le_psObj w u J x 0) (le_psObj w u J x 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Monotonicity of `psObj` under `J x ≤ J y` for nonnegative weights and any `u : ι → ℝ`. -/
theorem psObj_mono {w u : ι → ℝ} {J : U → ι → ℝ} {x y : U} (hw : ∀ i, 0 ≤ w i) (hxy : J x ≤ J y) :
    psObj w u J x ≤ psObj w u J y :=
  psObj_le_iff.mpr fun i ↦
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hxy i) _) (hw i)).trans (le_psObj w u J y i)

/-- Strict monotonicity of `psObj` under `Multiobjective.StronglyDominates` when `∀ i, 0 < w i`. -/
theorem psObj_lt_of_stronglyDominates {w u : ι → ℝ} {J : U → ι → ℝ} {x y : U} (hw : ∀ i, 0 < w i)
    (hxy : Multiobjective.StronglyDominates (J x) (J y)) :
    psObj w u J x < psObj w u J y := by
  have hlt := Multiobjective.stronglyDominates_iff.mp hxy
  exact psObj_lt_iff.mpr fun i ↦
    (mul_lt_mul_of_pos_left (sub_lt_sub_right (hlt i) _) (hw i)).trans_le (le_psObj w u J y i)

theorem mem_psEpigraphSet_iff_psObj_le {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {α : ℝ}
    {x : U} : (α, x) ∈ psEpigraphSet S J w u ↔ x ∈ S ∧ psObj w u J x ≤ α := by
  rw [mem_psEpigraphSet_iff, psObj_le_iff]

theorem psObj_mem_psEpigraphSet {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {x : U} (hx : x ∈ S) :
    (psObj w u J x, x) ∈ psEpigraphSet S J w u :=
  mem_psEpigraphSet_iff_psObj_le.mpr ⟨hx, le_rfl⟩

/-- **Exact epigraph-to-maximum equivalence**: `(α, x)` solves `IsPsEpigraphOpt S J w u (α, x)`
iff `x ∈ S`, `α = psObj w u J x`, and `x` minimizes `psObj w u J` over `S`. -/
theorem isPsEpigraphOpt_iff_isMinOn_psObj {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {α : ℝ}
    {x : U} :
    IsPsEpigraphOpt S J w u (α, x) ↔ x ∈ S ∧ α = psObj w u J x ∧ IsMinOn (psObj w u J) S x := by
  constructor
  · rintro ⟨hmem, hmin⟩
    obtain ⟨hx, hle⟩ := mem_psEpigraphSet_iff_psObj_le.mp hmem
    have hα : α = psObj w u J x := le_antisymm (hmin (psObj_mem_psEpigraphSet hx)) hle
    exact ⟨hx, hα, isMinOn_iff.mpr fun _ hy ↦ hα ▸ hmin (psObj_mem_psEpigraphSet hy)⟩
  · rintro ⟨hx, rfl, hmin⟩
    refine ⟨psObj_mem_psEpigraphSet hx, isMinOn_iff.mpr fun p hp ↦ ?_⟩
    have hp' : p.2 ∈ S ∧ psObj w u J p.2 ≤ p.1 :=
      mem_psEpigraphSet_iff_psObj_le.mp (by simpa using hp)
    exact (hmin hp'.1).trans hp'.2

/-- **Bridge to `Multiobjective.chebyshevObj`** whenever `∀ i, u i ≤ J x i`. -/
theorem psObj_eq_chebyshevObj (w : ι → ℝ) {u : ι → ℝ} {J : U → ι → ℝ} {x : U}
    (hu : ∀ i, u i ≤ J x i) :
    psObj w u J x = Multiobjective.chebyshevObj w u J x :=
  (Multiobjective.chebyshevObj_eq_sup'_sub hu).symm

/-- Equivalence of `IsMinOn (psObj w u J) S` and `IsMinOn (Multiobjective.chebyshevObj w u J) S`
when `∀ x ∈ S, ∀ i, u i ≤ J x i`. -/
theorem isMinOn_psObj_iff_isMinOn_chebyshevObj {S : Set U} {w u : ι → ℝ} {J : U → ι → ℝ}
    {xStar : U} (hxStar : xStar ∈ S) (hu : ∀ x ∈ S, ∀ i, u i ≤ J x i) :
    IsMinOn (psObj w u J) S xStar ↔ IsMinOn (Multiobjective.chebyshevObj w u J) S xStar := by
  simp only [isMinOn_iff]
  exact forall₂_congr fun x hx ↦ by
    rw [psObj_eq_chebyshevObj w (hu xStar hxStar), psObj_eq_chebyshevObj w (hu x hx)]

/-- **Unconditional weak Pareto efficiency for `psObj`**: for any reference vector `u : ι → ℝ`
and `∀ i, 0 < w i`, every feasible minimizer of `psObj w u J` on `S` is weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_psObj {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ} {xStar : U}
    (hxStar : xStar ∈ S) (hw : ∀ i, 0 < w i) (hmin : IsMinOn (psObj w u J) S xStar) :
    Multiobjective.IsWeaklyEfficient S J xStar :=
  Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxStar, fun _ hx hdom ↦
    not_lt_of_ge (hmin hx) (psObj_lt_of_stronglyDominates hw hdom)⟩

end PsObjTheory

/-- **Unconditional weak Pareto efficiency for `IsPsEpigraphOpt`** for any `u : ι → ℝ` and
`∀ i, 0 < w i` on `[Finite ι] [Nonempty ι]`. -/
theorem IsPsEpigraphOpt.isWeaklyEfficient {U ι : Type*} [Finite ι] [Nonempty ι] {S : Set U}
    {J : U → ι → ℝ} {w u : ι → ℝ} {α : ℝ} {xStar : U}
    (hOpt : IsPsEpigraphOpt S J w u (α, xStar)) (hw : ∀ i, 0 < w i) :
    Multiobjective.IsWeaklyEfficient S J xStar := by
  let _ := Fintype.ofFinite ι
  obtain ⟨hxStar, -, hmin⟩ := isPsEpigraphOpt_iff_isMinOn_psObj.mp hOpt
  exact isWeaklyEfficient_of_isMinOn_psObj hxStar hw hmin

section PsCompletenessAndTieBreaking

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Strict Pareto efficiency under objective uniqueness** for `IsPsEpigraphOpt`. -/
theorem isEfficient_of_isPsEpigraphOpt_unique_obj {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ}
    {α : ℝ} {xStar : U} (hw : ∀ i, 0 ≤ w i) (hOpt : IsPsEpigraphOpt S J w u (α, xStar))
    (hUniq : ∀ x ∈ S, psObj w u J x ≤ α → J x = J xStar) :
    Multiobjective.IsEfficient S J xStar := by
  obtain ⟨hxStar, rfl, -⟩ := isPsEpigraphOpt_iff_isMinOn_psObj.mp hOpt
  exact Multiobjective.isEfficient_iff.mpr ⟨hxStar, fun x hx hlt ↦
    lt_irrefl (J xStar) (hUniq x hx (psObj_mono hw hlt.le) ▸ hlt)⟩

/-- **Strict Pareto efficiency under additive tie-breaking** for `psObj`. -/
theorem isEfficient_of_isMinOn_psObj_and_sum_le {S : Set U} {J : U → ι → ℝ} {w u : ι → ℝ}
    {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hmin : IsMinOn (psObj w u J) S xStar)
    (hsum : ∀ x ∈ S, psObj w u J x = psObj w u J xStar → ∑ i, J xStar i ≤ ∑ i, J x i) :
    Multiobjective.IsEfficient S J xStar := by
  refine Multiobjective.isEfficient_iff.mpr ⟨hxStar, fun x hx hlt ↦ ?_⟩
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  have heq : psObj w u J x = psObj w u J xStar := le_antisymm (psObj_mono hw hle) (hmin hx)
  exact not_lt_of_ge (hsum x hx heq)
    (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)

private lemma psObj_reciprocalSimplexWeight_shiftedObj {u : ι → ℝ} {J : U → ι → ℝ} {xStar : U}
    (hu : ∀ i, u i < J xStar i) :
    psObj (Multiobjective.reciprocalSimplexWeight (Multiobjective.shiftedObj u J xStar)) u J
      xStar = (∑ j, (Multiobjective.shiftedObj u J xStar j)⁻¹)⁻¹ := by
  have hz : ∀ j, 0 < Multiobjective.shiftedObj u J xStar j := fun j ↦
    by rw [Multiobjective.shiftedObj_apply]; exact sub_pos.mpr (hu j)
  refine le_antisymm (psObj_le_iff.mpr fun i ↦ ?_) ?_
  · have hmul := Multiobjective.reciprocalSimplexWeight_mul_eq hz i
    rw [Multiobjective.shiftedObj_apply] at hmul; exact hmul.le
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmul := Multiobjective.reciprocalSimplexWeight_mul_eq hz i₀
    rw [Multiobjective.shiftedObj_apply] at hmul
    exact hmul.symm.trans_le (le_psObj _ u J xStar i₀)

private lemma isMinOn_psObj_reciprocalSimplexWeight_shiftedObj {S : Set U} {u : ι → ℝ}
    {J : U → ι → ℝ} {xStar : U} (hW : Multiobjective.IsWeaklyEfficient S J xStar)
    (hu : ∀ i, u i < J xStar i) :
    IsMinOn
      (psObj (Multiobjective.reciprocalSimplexWeight (Multiobjective.shiftedObj u J xStar)) u J)
      S xStar := by
  let z : ι → ℝ := Multiobjective.shiftedObj u J xStar
  have hz : ∀ i, 0 < z i := fun i ↦ by
    dsimp only [z]; rw [Multiobjective.shiftedObj_apply]; exact sub_pos.mpr (hu i)
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  rw [psObj_reciprocalSimplexWeight_shiftedObj hu]
  obtain ⟨i₀, hi₀⟩ := (Multiobjective.isWeaklyEfficient_iff_exists_le.mp hW).2 x hx
  have hmul : Multiobjective.reciprocalSimplexWeight z i₀ * (J xStar i₀ - u i₀) =
      (∑ j, (z j)⁻¹)⁻¹ := by
    simpa only [z, Multiobjective.shiftedObj_apply] using
      Multiobjective.reciprocalSimplexWeight_mul_eq hz i₀
  calc (∑ j, (z j)⁻¹)⁻¹ = Multiobjective.reciprocalSimplexWeight z i₀ * (J xStar i₀ - u i₀) :=
        hmul.symm
    _ ≤ Multiobjective.reciprocalSimplexWeight z i₀ * (J x i₀ - u i₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hi₀ _)
          (Multiobjective.reciprocalSimplexWeight_pos hz i₀).le
    _ ≤ psObj (Multiobjective.reciprocalSimplexWeight z) u J x := le_psObj _ u J x i₀

/-- **Non-convex characterization of weak Pareto efficiency via Pascoletti–Serafini** under strict
utopia vector `∀ x ∈ S, ∀ i, u i < J x i`. -/
theorem isWeaklyEfficient_iff_exists_posSimplexSet_isPsEpigraphOpt {S : Set U} {J : U → ι → ℝ}
    {u : ι → ℝ} {xStar : U} (hu : ∀ x ∈ S, ∀ i, u i < J x i) :
    Multiobjective.IsWeaklyEfficient S J xStar ↔
      xStar ∈ S ∧ ∃ w ∈ Multiobjective.posSimplexSet ι, ∃ α : ℝ,
        IsPsEpigraphOpt S J w u (α, xStar) := by
  refine ⟨fun hW ↦ ?_, fun ⟨_, w, hw, α, hOpt⟩ ↦
    hOpt.isWeaklyEfficient (Multiobjective.mem_posSimplexSet_iff.mp hw).1⟩
  let z : ι → ℝ := Multiobjective.shiftedObj u J xStar
  have hz : ∀ i, 0 < z i := fun i ↦ by
    dsimp only [z]; rw [Multiobjective.shiftedObj_apply]; exact sub_pos.mpr (hu xStar hW.mem i)
  exact ⟨hW.mem, Multiobjective.reciprocalSimplexWeight z,
    Multiobjective.reciprocalSimplexWeight_mem_posSimplexSet hz,
    psObj (Multiobjective.reciprocalSimplexWeight z) u J xStar,
    isPsEpigraphOpt_iff_isMinOn_psObj.mpr
      ⟨hW.mem, rfl, isMinOn_psObj_reciprocalSimplexWeight_shiftedObj hW (hu xStar hW.mem)⟩⟩

/-- **Non-convex completeness of Pascoletti–Serafini for strict Pareto efficiency** under
`∀ x ∈ S, ∀ i, u i < J x i` with objective uniqueness at the optimal level `α`. -/
theorem exists_posSimplexSet_unique_obj_isPsEpigraphOpt_of_isEfficient {S : Set U}
    {J : U → ι → ℝ} {u : ι → ℝ} {xStar : U} (hEff : Multiobjective.IsEfficient S J xStar)
    (hu : ∀ x ∈ S, ∀ i, u i < J x i) :
    ∃ w ∈ Multiobjective.posSimplexSet ι, ∃ α : ℝ,
      IsPsEpigraphOpt S J w u (α, xStar) ∧ ∀ x ∈ S, psObj w u J x ≤ α → J x = J xStar := by
  let z : ι → ℝ := Multiobjective.shiftedObj u J xStar
  have hz : ∀ i, 0 < z i := fun i ↦ by
    dsimp only [z]; rw [Multiobjective.shiftedObj_apply]; exact sub_pos.mpr (hu xStar hEff.mem i)
  let w : ι → ℝ := Multiobjective.reciprocalSimplexWeight z
  have hval : psObj w u J xStar = (∑ j, (z j)⁻¹)⁻¹ :=
    psObj_reciprocalSimplexWeight_shiftedObj (hu xStar hEff.mem)
  refine ⟨w, Multiobjective.reciprocalSimplexWeight_mem_posSimplexSet hz, psObj w u J xStar,
    isPsEpigraphOpt_iff_isMinOn_psObj.mpr ⟨hEff.mem, rfl,
      isMinOn_psObj_reciprocalSimplexWeight_shiftedObj hEff.isWeaklyEfficient
        (hu xStar hEff.mem)⟩, fun x hx hle_α ↦ ?_⟩
  refine (Multiobjective.isEfficient_iff_eq_of_le.mp hEff).2 x hx fun i ↦ ?_
  have hbound : w i * (J x i - u i) ≤ w i * (J xStar i - u i) := by
    have hi := (psObj_le_iff.mp hle_α) i
    have hmul : w i * (J xStar i - u i) = (∑ j, (z j)⁻¹)⁻¹ := by
      simpa only [w, z, Multiobjective.shiftedObj_apply] using
        Multiobjective.reciprocalSimplexWeight_mul_eq hz i
    rwa [hval, ← hmul] at hi
  linarith [le_of_mul_le_mul_left hbound (Multiobjective.reciprocalSimplexWeight_pos hz i)]

/-- **Non-convex characterization of strict Pareto efficiency via Pascoletti–Serafini** under
`∀ x ∈ S, ∀ i, u i < J x i`. -/
theorem isEfficient_iff_exists_posSimplexSet_unique_obj_isPsEpigraphOpt {S : Set U}
    {J : U → ι → ℝ} {u : ι → ℝ} {xStar : U} (hu : ∀ x ∈ S, ∀ i, u i < J x i) :
    Multiobjective.IsEfficient S J xStar ↔
      xStar ∈ S ∧ ∃ w ∈ Multiobjective.posSimplexSet ι, ∃ α : ℝ,
        IsPsEpigraphOpt S J w u (α, xStar) ∧ ∀ x ∈ S, psObj w u J x ≤ α → J x = J xStar :=
  ⟨fun hEff ↦ ⟨hEff.mem, exists_posSimplexSet_unique_obj_isPsEpigraphOpt_of_isEfficient hEff hu⟩,
   fun ⟨_, _, hw, _, hOpt, hUniq⟩ ↦ isEfficient_of_isPsEpigraphOpt_unique_obj
     (fun i ↦ ((Multiobjective.mem_posSimplexSet_iff.mp hw).1 i).le) hOpt hUniq⟩

/-- **Sharpness of the utopia hypothesis for Pascoletti–Serafini completeness**: on the 2-point
set `S = {![1, 3], ![2, 1]} ⊆ Fin 2 → ℝ` with reference `u = ![3, 2]`, `![1, 3]` is strictly
Pareto efficient on `S`, yet no `w ∈ Multiobjective.posSimplexSet (Fin 2)` recovers `![1, 3]`. -/
theorem exists_isEfficient_not_isMinOn_psObj_of_not_utopia :
    let S : Set (Fin 2 → ℝ) := {![1, 3], ![2, 1]}
    Multiobjective.IsEfficient S id ![1, 3] ∧
      ∀ w ∈ Multiobjective.posSimplexSet (Fin 2),
        ¬ IsMinOn (psObj w ![3, 2] id) S ![1, 3] ∧
        ∀ α : ℝ, ¬ IsPsEpigraphOpt S id w ![3, 2] (α, ![1, 3]) := by
  dsimp only
  refine ⟨Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨by simp, ?_⟩, fun w hw ↦ ?_⟩
  · rintro x (rfl | rfl) hle
    · rfl
    · have h0 := hle 0; norm_num at h0
  · obtain ⟨hw_pos, _⟩ := Multiobjective.mem_posSimplexSet_iff.mp hw
    have hb_neg : psObj w ![3, 2] id ![2, 1] < 0 := by
      rw [psObj_fin_two]
      exact max_lt (by norm_num; linarith [hw_pos 0]) (by norm_num; linarith [hw_pos 1])
    have ha_pos : 0 < psObj w ![3, 2] id ![1, 3] := by
      rw [psObj_fin_two]; exact lt_max_of_lt_right (by norm_num; linarith [hw_pos 1])
    have hnot_min : ¬ IsMinOn (psObj w ![3, 2] id) ({![1, 3], ![2, 1]} : Set (Fin 2 → ℝ))
        ![1, 3] := fun hmin ↦ by
      have hle : psObj w ![3, 2] id ![1, 3] ≤ psObj w ![3, 2] id ![2, 1] := hmin (by simp)
      linarith
    exact ⟨hnot_min, fun _ hOpt ↦ hnot_min (isPsEpigraphOpt_iff_isMinOn_psObj.mp hOpt).2.2⟩

/-- **Tied-minimizer benchmark for Pascoletti–Serafini**: on `S = {![1, 2], ![1, 1]} ⊆ Fin 2 → ℝ`
with strict utopia `u = ![0, 0]` and `w = ![2 / 3, 1 / 3] ∈ Multiobjective.posSimplexSet (Fin 2)`,
`(2 / 3, ![1, 2])` solves `IsPsEpigraphOpt S id w u`, yet `![1, 2]` is strictly dominated. -/
theorem exists_isPsEpigraphOpt_not_isEfficient :
    let S : Set (Fin 2 → ℝ) := {![1, 2], ![1, 1]}
    let w : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    (∀ x ∈ S, ∀ i, (![0, 0] : Fin 2 → ℝ) i < x i) ∧
      w ∈ Multiobjective.posSimplexSet (Fin 2) ∧
      IsPsEpigraphOpt S id w ![0, 0] (2 / 3, ![1, 2]) ∧
      Multiobjective.IsWeaklyEfficient S id ![1, 2] ∧
      ¬ Multiobjective.IsEfficient S id ![1, 2] := by
  dsimp only
  have hu : ∀ x ∈ ({![1, 2], ![1, 1]} : Set (Fin 2 → ℝ)), ∀ i, (![0, 0] : Fin 2 → ℝ) i < x i := by
    rintro x (rfl | rfl) i <;> fin_cases i <;> norm_num
  have hw : (![2 / 3, 1 / 3] : Fin 2 → ℝ) ∈ Multiobjective.posSimplexSet (Fin 2) := by
    rw [Multiobjective.posSimplexSet_fin_two]; norm_num
  have hval₁ : psObj ![2 / 3, 1 / 3] ![0, 0] id (![1, 2] : Fin 2 → ℝ) = 2 / 3 := by
    rw [psObj_fin_two]; norm_num
  have hval₂ : psObj ![2 / 3, 1 / 3] ![0, 0] id (![1, 1] : Fin 2 → ℝ) = 2 / 3 := by
    rw [psObj_fin_two]; norm_num
  have hOpt : IsPsEpigraphOpt ({![1, 2], ![1, 1]} : Set (Fin 2 → ℝ)) id ![2 / 3, 1 / 3] ![0, 0]
      (2 / 3, ![1, 2]) := by
    refine isPsEpigraphOpt_iff_isMinOn_psObj.mpr ⟨by simp, hval₁.symm, isMinOn_iff.mpr ?_⟩
    rintro x (rfl | rfl)
    · exact le_rfl
    · rw [hval₁, hval₂]
  refine ⟨hu, hw, hOpt, hOpt.isWeaklyEfficient (Multiobjective.mem_posSimplexSet_iff.mp hw).1,
    fun hEff ↦ ?_⟩
  refine hEff.not_lt (u := ![1, 1]) (by simp) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, by norm_num⟩)
  fin_cases i <;> norm_num

end PsCompletenessAndTieBreaking

end PascolettiSerafini

end Papers.arxiv_2406_13226

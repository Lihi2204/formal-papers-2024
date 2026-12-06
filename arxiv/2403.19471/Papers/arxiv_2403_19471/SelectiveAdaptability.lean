module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2403_19471.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimax Reformulations and Monolithic MILP under Selective Adaptability

This module formalizes Section 3.3 (Section 3.3) and Appendix A
(Appendix A, lines 20–33) of Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu,
*Network Flow Models for Robust Binary Optimization with Selective Adaptability*,
`arXiv:2403.19471v1`, under standard Lean axioms:

1. **Infinite-dimensional MILP (Model (3)) and static continuous-recourse reformulation
   (Proposition 1, Model (4))**: `Mono1Feasible`, `mono1ObjSet`, `mono1OptVal`,
   `MonoSimpFeasible`, `monoSimpObjSet`, `monoSimpOptVal`, equivalence between `arboOptVal` and
   `mono1OptVal`, exact epigraph and optimal-value equivalence between Model (3) and Model (4) over
   arbitrary nonempty convex uncertainty sets `Ξ` and mixed-integer first-stage sets with binary
   linked coordinates (Remarks 1 & 2) via Sion's minimax theorem, and primal/dual optimal-value
   bounds from inner/outer approximations of `convexHull ℝ Y`.
2. **Monolithic MILP under integral relaxation (Proposition 2 / Model (5))**:
   `CompactMIPFeasible`, `compactMIPObjSet`, `compactMIPOptVal`, robust LP duality equivalence when
   `continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h)`, and a concrete
   non-degenerate `Fin 2` witness satisfying all hypotheses simultaneously.

## Main declarations

- **Model (3) and Model (4) minimax reformulations**:
  `Papers.«arxiv-2403.19471».Mono1Feasible`,
  `Papers.«arxiv-2403.19471».mono1ObjSet`,
  `Papers.«arxiv-2403.19471».mono1OptVal`,
  `Papers.«arxiv-2403.19471».ContinuousRecourseFeasible`,
  `Papers.«arxiv-2403.19471».continuousRecourseObjSet`,
  `Papers.«arxiv-2403.19471».continuousRecourseOptVal`,
  `Papers.«arxiv-2403.19471».continuousRecourseOptVal_anti`,
  `Papers.«arxiv-2403.19471».MonoSimpFeasible`,
  `Papers.«arxiv-2403.19471».monoSimpObjSet`,
  `Papers.«arxiv-2403.19471».monoSimpOptVal`,
  `Papers.«arxiv-2403.19471».arboRecourseVal_convexHull_eq`,
  `Papers.«arxiv-2403.19471».arboOptVal_eq_mono1OptVal`,
  `Papers.«arxiv-2403.19471».exists_mono1Feasible_iff_exists_monoSimpFeasible_of_linked_binary`,
  `Papers.«arxiv-2403.19471».exists_mono1Feasible_iff_exists_monoSimpFeasible`,
  `Papers.«arxiv-2403.19471».mono1ObjSet_eq_monoSimpObjSet_of_linked_binary`,
  `Papers.«arxiv-2403.19471».mono1ObjSet_eq_monoSimpObjSet`,
  `Papers.«arxiv-2403.19471».mono1OptVal_eq_monoSimpOptVal_of_linked_binary`,
  `Papers.«arxiv-2403.19471».mono1OptVal_eq_monoSimpOptVal`.
- **Compact monolithic MILP & intended-domain witness**:
  `Papers.«arxiv-2403.19471».CompactMIPFeasible`,
  `Papers.«arxiv-2403.19471».compactMIPObjSet`,
  `Papers.«arxiv-2403.19471».compactMIPOptVal`,
  `Papers.«arxiv-2403.19471».exists_monoSimpFeasible_iff_exists_compactMIPFeasible`,
  `Papers.«arxiv-2403.19471».monoSimpObjSet_eq_ici_compactMIPObjSet`,
  `Papers.«arxiv-2403.19471».mono1OptVal_eq_compactMIPOptVal`,
  `Papers.«arxiv-2403.19471».selectiveAdaptability_fin_two_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 3.3, lines 235–315) and
`Appendicies/App_Proofs.tex` (lines 20–33) of `arXiv:2403.19471v1`:
- Problem (1), Model (3), Proposition 1 & Remarks 1–2 (`main.tex` lines 235–281, 307–313,
  `App_Proofs.tex` lines 20–33): `arboOptVal_eq_mono1OptVal`,
  `exists_mono1Feasible_iff_exists_monoSimpFeasible_of_linked_binary`,
  `mono1ObjSet_eq_monoSimpObjSet`, `mono1OptVal_eq_monoSimpOptVal`,
  `continuousRecourseOptVal_anti`.
- Proposition 2 (Model (5), `main.tex` lines 286–301): `CompactMIPFeasible`,
  `exists_monoSimpFeasible_iff_exists_compactMIPFeasible`, `mono1OptVal_eq_compactMIPOptVal`,
  `selectiveAdaptability_fin_two_witness`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_19471

open Optimization

/-! ### 1. Infinite-dimensional MILP and static continuous-recourse reformulations -/

section MinimaxReformulation

/-- Epigraph feasibility for the infinite-dimensional MILP (Model (3)): `x ∈ X` and
for every uncertainty realization `ξ ∈ Ξ`, `yFam ξ ∈ Y ∩ S x` with `ξᵀ yFam ξ ≤ v`. -/
def Mono1Feasible {m n : Type*} [Fintype n] (X : Set (m → ℝ)) (Ξ : Set (n → ℝ))
    (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) (v : ℝ) (x : m → ℝ)
    (yFam : (n → ℝ) → (n → ℝ)) : Prop :=
  x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ yFam ξ ≤ v) ∧ (∀ ξ ∈ Ξ, yFam ξ ∈ Y) ∧ (∀ ξ ∈ Ξ, yFam ξ ∈ S x)

lemma mono1Feasible_def {m n : Type*} [Fintype n] (X : Set (m → ℝ)) (Ξ : Set (n → ℝ))
    (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) (v : ℝ) (x : m → ℝ)
    (yFam : (n → ℝ) → (n → ℝ)) :
    Mono1Feasible X Ξ Y S v x yFam =
      (x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ yFam ξ ≤ v) ∧ (∀ ξ ∈ Ξ, yFam ξ ∈ Y) ∧
        (∀ ξ ∈ Ξ, yFam ξ ∈ S x)) := (rfl)

@[simp, grind =] lemma mono1Feasible_iff {m n : Type*} [Fintype n] {X : Set (m → ℝ)}
    {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {S : (m → ℝ) → Set (n → ℝ)} {v : ℝ} {x : m → ℝ}
    {yFam : (n → ℝ) → (n → ℝ)} :
    Mono1Feasible X Ξ Y S v x yFam ↔
      x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ yFam ξ ≤ v) ∧ (∀ ξ ∈ Ξ, yFam ξ ∈ Y) ∧ (∀ ξ ∈ Ξ, yFam ξ ∈ S x) :=
  Iff.rfl

/-- Set of objective values `cᵀ x + v` attained by feasible solutions `(v, x, yFam)` of
`Mono1Feasible`. -/
def mono1ObjSet {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) : Set ℝ :=
  {z | ∃ (v : ℝ) (x : m → ℝ) (yFam : (n → ℝ) → (n → ℝ)),
    Mono1Feasible X Ξ Y S v x yFam ∧ c ⬝ᵥ x + v = z}

lemma mono1ObjSet_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) :
    mono1ObjSet c X Ξ Y S = {z | ∃ (v : ℝ) (x : m → ℝ) (yFam : (n → ℝ) → (n → ℝ)),
      Mono1Feasible X Ξ Y S v x yFam ∧ c ⬝ᵥ x + v = z} := (rfl)

@[simp, grind =] lemma mem_mono1ObjSet_iff {m n : Type*} [Fintype m] [Fintype n] {c : m → ℝ}
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {S : (m → ℝ) → Set (n → ℝ)} {z : ℝ} :
    z ∈ mono1ObjSet c X Ξ Y S ↔ ∃ (v : ℝ) (x : m → ℝ) (yFam : (n → ℝ) → (n → ℝ)),
      Mono1Feasible X Ξ Y S v x yFam ∧ c ⬝ᵥ x + v = z := Iff.rfl

/-- Optimal value `sInf (mono1ObjSet c X Ξ Y S)` (Model (3)). -/
noncomputable def mono1OptVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) : ℝ :=
  sInf (mono1ObjSet c X Ξ Y S)

lemma mono1OptVal_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) :
    mono1OptVal c X Ξ Y S = sInf (mono1ObjSet c X Ξ Y S) := (rfl)

@[simp, grind =] lemma mono1OptVal_apply {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (m → ℝ) → Set (n → ℝ)) :
    mono1OptVal c X Ξ Y S = sInf (mono1ObjSet c X Ξ Y S) := (rfl)

/-- Epigraph feasibility for a static continuous-recourse approximation replacing `convexHull ℝ Y`
by an arbitrary recourse set `C ⊆ ℝ^n`. -/
def ContinuousRecourseFeasible {m n : Type*} [Fintype n] (X : Set (m → ℝ)) (Ξ : Set (n → ℝ))
    (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) (v : ℝ) (x : m → ℝ) (y : n → ℝ) : Prop :=
  x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ y ≤ v) ∧ y ∈ C ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x

lemma continuousRecourseFeasible_def {m n : Type*} [Fintype n] (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) (v : ℝ) (x : m → ℝ)
    (y : n → ℝ) :
    ContinuousRecourseFeasible X Ξ C U₁ U₂ U₃ v x y =
      (x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ y ≤ v) ∧ y ∈ C ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)

@[simp, grind =] lemma continuousRecourseFeasible_iff {m n : Type*} [Fintype n] {X : Set (m → ℝ)}
    {Ξ : Set (n → ℝ)} {C : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)} {v : ℝ} {x : m → ℝ} {y : n → ℝ} :
    ContinuousRecourseFeasible X Ξ C U₁ U₂ U₃ v x y ↔
      x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ y ≤ v) ∧ y ∈ C ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl

/-- Objective value set `cᵀ x + v` of the continuous-recourse approximation over `C ⊆ ℝ^n`. -/
def continuousRecourseObjSet {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) : Set ℝ :=
  {z | ∃ (v : ℝ) (x : m → ℝ) (y : n → ℝ),
    ContinuousRecourseFeasible X Ξ C U₁ U₂ U₃ v x y ∧ c ⬝ᵥ x + v = z}

lemma continuousRecourseObjSet_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) :
    continuousRecourseObjSet c X Ξ C U₁ U₂ U₃ = {z | ∃ (v : ℝ) (x : m → ℝ) (y : n → ℝ),
      ContinuousRecourseFeasible X Ξ C U₁ U₂ U₃ v x y ∧ c ⬝ᵥ x + v = z} := (rfl)

@[simp, grind =] lemma mem_continuousRecourseObjSet_iff {m n : Type*} [Fintype m] [Fintype n]
    {c : m → ℝ} {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {C : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)}
    {z : ℝ} :
    z ∈ continuousRecourseObjSet c X Ξ C U₁ U₂ U₃ ↔
      ∃ (v : ℝ) (x : m → ℝ) (y : n → ℝ),
        ContinuousRecourseFeasible X Ξ C U₁ U₂ U₃ v x y ∧ c ⬝ᵥ x + v = z := Iff.rfl

/-- Optimal value `sInf (continuousRecourseObjSet c X Ξ C U₁ U₂ U₃)` over `C ⊆ ℝ^n`. -/
noncomputable def continuousRecourseOptVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) : ℝ :=
  sInf (continuousRecourseObjSet c X Ξ C U₁ U₂ U₃)

lemma continuousRecourseOptVal_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) :
    continuousRecourseOptVal c X Ξ C U₁ U₂ U₃ =
      sInf (continuousRecourseObjSet c X Ξ C U₁ U₂ U₃) := (rfl)

@[simp, grind =] lemma continuousRecourseOptVal_apply {m n : Type*} [Fintype m] [Fintype n]
    (c : m → ℝ) (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (C : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) :
    continuousRecourseOptVal c X Ξ C U₁ U₂ U₃ =
      sInf (continuousRecourseObjSet c X Ξ C U₁ U₂ U₃) := (rfl)

/-- Epigraph feasibility for the static continuous-recourse reformulation
(Model (4)): `x ∈ X`, `∀ ξ ∈ Ξ, ξᵀ y ≤ v`, `y ∈ convexHull ℝ Y`, and
`y ∈ selectiveLinkingSet U₁ U₂ U₃ x`. -/
def MonoSimpFeasible {m n : Type*} [Fintype n] (X : Set (m → ℝ)) (Ξ : Set (n → ℝ))
    (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) (v : ℝ) (x : m → ℝ) (y : n → ℝ) : Prop :=
  x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ y ≤ v) ∧ y ∈ convexHull ℝ Y ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x

lemma monoSimpFeasible_def {m n : Type*} [Fintype n] (X : Set (m → ℝ)) (Ξ : Set (n → ℝ))
    (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) (v : ℝ) (x : m → ℝ) (y : n → ℝ) :
    MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y =
      (x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ y ≤ v) ∧ y ∈ convexHull ℝ Y ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)

@[simp, grind =] lemma monoSimpFeasible_iff {m n : Type*} [Fintype n] {X : Set (m → ℝ)}
    {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)} {v : ℝ} {x : m → ℝ} {y : n → ℝ} :
    MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y ↔
      x ∈ X ∧ (∀ ξ ∈ Ξ, ξ ⬝ᵥ y ≤ v) ∧ y ∈ convexHull ℝ Y ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x :=
  Iff.rfl

/-- Set of objective values `cᵀ x + v` attained by feasible triples `(v, x, y)` of
`MonoSimpFeasible`. -/
def monoSimpObjSet {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) : Set ℝ :=
  {z | ∃ (v : ℝ) (x : m → ℝ) (y : n → ℝ),
    MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y ∧ c ⬝ᵥ x + v = z}

lemma monoSimpObjSet_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (X : Set (m → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) :
    monoSimpObjSet c X Ξ Y U₁ U₂ U₃ = {z | ∃ (v : ℝ) (x : m → ℝ) (y : n → ℝ),
      MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y ∧ c ⬝ᵥ x + v = z} := (rfl)

@[simp, grind =] lemma mem_monoSimpObjSet_iff {m n : Type*} [Fintype m] [Fintype n] {c : m → ℝ}
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)} {z : ℝ} :
    z ∈ monoSimpObjSet c X Ξ Y U₁ U₂ U₃ ↔ ∃ (v : ℝ) (x : m → ℝ) (y : n → ℝ),
      MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y ∧ c ⬝ᵥ x + v = z := Iff.rfl

/-- Optimal value `sInf (monoSimpObjSet c X Ξ Y U₁ U₂ U₃)` (Model (4)). -/
noncomputable def monoSimpOptVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) : ℝ :=
  sInf (monoSimpObjSet c X Ξ Y U₁ U₂ U₃)

lemma monoSimpOptVal_def {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) :
    monoSimpOptVal c X Ξ Y U₁ U₂ U₃ = sInf (monoSimpObjSet c X Ξ Y U₁ U₂ U₃) := (rfl)

@[simp, grind =] lemma monoSimpOptVal_apply {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    (X : Set (m → ℝ)) (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (U₁ U₂ U₃ : Set (n × m)) :
    monoSimpOptVal c X Ξ Y U₁ U₂ U₃ = sInf (monoSimpObjSet c X Ξ Y U₁ U₂ U₃) := (rfl)

/-- Inner and outer recourse approximation bound: if `C₁ ⊆ C₂`, `C₁`'s objective set is nonempty,
and `C₂`'s objective set is bounded below, then `continuousRecourseOptVal` on `C₂` is at most
`continuousRecourseOptVal` on `C₁`. -/
theorem continuousRecourseOptVal_anti {m n : Type*} [Fintype m] [Fintype n] {c : m → ℝ}
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {C₁ C₂ : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)}
    (hsub : C₁ ⊆ C₂) (hne : (continuousRecourseObjSet c X Ξ C₁ U₁ U₂ U₃).Nonempty)
    (hbdd : BddBelow (continuousRecourseObjSet c X Ξ C₂ U₁ U₂ U₃)) :
    continuousRecourseOptVal c X Ξ C₂ U₁ U₂ U₃ ≤ continuousRecourseOptVal c X Ξ C₁ U₁ U₂ U₃ := by
  rw [continuousRecourseOptVal_def, continuousRecourseOptVal_def]
  refine csInf_le_csInf hbdd hne fun z hz ↦ ?_
  rcases mem_continuousRecourseObjSet_iff.mp hz with ⟨v, x, y, hfeas, hobj⟩
  rcases continuousRecourseFeasible_iff.mp hfeas with ⟨hx, hξ, hyC, hyS⟩
  exact mem_continuousRecourseObjSet_iff.mpr
    ⟨v, x, y, continuousRecourseFeasible_iff.mpr ⟨hx, hξ, hsub hyC, hyS⟩, hobj⟩

private lemma continuous_dotProduct_left {n : Type*} [Fintype n] (y : n → ℝ) :
    Continuous (fun ξ : n → ℝ ↦ ξ ⬝ᵥ y) := by
  change Continuous fun ξ : n → ℝ ↦ ∑ i : n, ξ i * y i; fun_prop

private lemma continuous_dotProduct_right {n : Type*} [Fintype n] (ξ : n → ℝ) :
    Continuous (fun y : n → ℝ ↦ ξ ⬝ᵥ y) := by
  change Continuous fun y : n → ℝ ↦ ∑ i : n, ξ i * y i; fun_prop

/-- Linear objective invariance under convexification: for any finite nonempty recourse set
`F ⊆ ℝ^n` and any `ξ : n → ℝ`, minimizing `ξᵀ y` over `convexHull ℝ F` equals minimizing `ξᵀ y`
over `F`. -/
theorem arboRecourseVal_convexHull_eq {n : Type*} [Fintype n] (ξ : n → ℝ) {F : Set (n → ℝ)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    arboRecourseVal ξ (convexHull ℝ F) = arboRecourseVal ξ F := by
  rw [arboRecourseVal_def, arboRecourseVal_def]
  have hcont := continuous_dotProduct_right ξ
  have hbdd_F : BddBelow ((fun y ↦ ξ ⬝ᵥ y) '' F) := (hF_fin.isCompact.image hcont).bddBelow
  have hbdd_conv : BddBelow ((fun y ↦ ξ ⬝ᵥ y) '' convexHull ℝ F) :=
    ((hF_fin.isCompact_convexHull ℝ).image hcont).bddBelow
  refine le_antisymm (csInf_le_csInf hbdd_conv (hF_ne.image _)
    (Set.image_mono (subset_convexHull ℝ F))) (le_csInf (hF_ne.convexHull.image _) ?_)
  rintro _ ⟨y, hy_conv, rfl⟩
  rw [convexHull_eq] at hy_conv
  rcases hy_conv with ⟨ι, t, w, z, hw₀, hw₁, hzF, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁]
  dsimp only
  have hdot : ξ ⬝ᵥ ∑ r ∈ t, w r • z r = ∑ r ∈ t, w r * (ξ ⬝ᵥ z r) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, ← arboRecourseVal_def]
  calc
    arboRecourseVal ξ F = (∑ r ∈ t, w r) * arboRecourseVal ξ F := by rw [hw₁, one_mul]
    _ = ∑ r ∈ t, w r * arboRecourseVal ξ F := Finset.sum_mul _ _ _
    _ ≤ ∑ r ∈ t, w r * (ξ ⬝ᵥ z r) := Finset.sum_le_sum fun r hr ↦ by
      have hle : arboRecourseVal ξ F ≤ ξ ⬝ᵥ z r := by
        rw [arboRecourseVal_def]
        exact csInf_le hbdd_F ⟨z r, hzF r hr, rfl⟩
      exact mul_le_mul_of_nonneg_left hle (hw₀ r hr)

/-- Equivalence between the three-stage min-max-min ARBO objective (Problem (1)) and the
infinite-dimensional MILP formulation (Model (3)): when `X ⊆ {0, 1}^m`, `Y ⊆ {0, 1}^n`,
`Ξ` is nonempty and compact, and at least one `x ∈ X` has nonempty recourse `Y ∩ S x`, the optimal
values `arboOptVal` and `mono1OptVal` coincide. -/
theorem arboOptVal_eq_mono1OptVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {S : (m → ℝ) → Set (n → ℝ)}
    (hX : X ⊆ {x | IsBinaryVec x}) (hY : Y ⊆ {y | IsBinaryVec y})
    (hΞ_ne : Ξ.Nonempty) (hΞ_comp : IsCompact Ξ)
    (hfeas : ∃ x ∈ X, (Y ∩ S x).Nonempty) :
    arboOptVal c X Ξ Y S = mono1OptVal c X Ξ Y S := by
  have hX_fin : X.Finite := (finite_setOf_isBinaryVec m).subset hX
  have hY_fin : Y.Finite := (finite_setOf_isBinaryVec n).subset hY
  have hX_feas_fin : {x ∈ X | (Y ∩ S x).Nonempty}.Finite := hX_fin.subset fun _ hx ↦ hx.1
  have hX_feas_ne : {x ∈ X | (Y ∩ S x).Nonempty}.Nonempty := by
    rcases hfeas with ⟨x₀, hx₀, hne₀⟩; exact ⟨x₀, hx₀, hne₀⟩
  have hrec_attainment : ∀ (F : Set (n → ℝ)), F ⊆ Y → F.Nonempty →
      (∀ ξ : n → ℝ, ∃ y ∈ F, ξ ⬝ᵥ y = arboRecourseVal ξ F) ∧
        Continuous (fun ξ : n → ℝ ↦ arboRecourseVal ξ F) := by
    intro F hFY hF_ne
    have hF_fin : F.Finite := hY_fin.subset hFY
    have hatt : ∀ ξ : n → ℝ, ∃ y ∈ F, ξ ⬝ᵥ y = arboRecourseVal ξ F := by
      intro ξ
      rcases hF_fin.isCompact.exists_isMinOn hF_ne (continuous_dotProduct_right ξ).continuousOn
        with ⟨y₀, hy₀, hmin⟩
      rw [arboRecourseVal_def]
      refine ⟨y₀, hy₀, le_antisymm ?_ (csInf_le (hF_fin.image _).bddBelow ⟨y₀, hy₀, rfl⟩)⟩
      refine le_csInf (hF_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩; exact isMinOn_iff.mp hmin y hy
    refine ⟨hatt, ?_⟩
    classical
    let sF : Finset (n → ℝ) := hF_fin.toFinset
    have hsF_ne : sF.Nonempty := by
      rcases hF_ne with ⟨y₀, hy₀⟩; exact ⟨y₀, hF_fin.mem_toFinset.mpr hy₀⟩
    have heq_inf : (fun ξ : n → ℝ ↦ arboRecourseVal ξ F) =
        fun ξ ↦ sF.inf' hsF_ne (fun y ↦ ξ ⬝ᵥ y) := by
      ext ξ; rcases hatt ξ with ⟨y₀, hy₀, hy₀_eq⟩
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro y hy
        rw [arboRecourseVal_def]
        exact csInf_le (hF_fin.image _).bddBelow ⟨y, hF_fin.mem_toFinset.mp hy, rfl⟩
      · exact hy₀_eq ▸ Finset.inf'_le _ (hF_fin.mem_toFinset.mpr hy₀)
    rw [heq_inf]
    exact Continuous.finset_inf'_apply hsF_ne (f := fun y ξ ↦ ξ ⬝ᵥ y) fun y _ ↦
      continuous_dotProduct_left y
  have hmono1_iff : ∀ (x : m → ℝ) (v : ℝ),
      (∃ yFam : (n → ℝ) → (n → ℝ), Mono1Feasible X Ξ Y S v x yFam) ↔
        x ∈ X ∧ (Y ∩ S x).Nonempty ∧ arboWorstCaseVal c x Ξ (Y ∩ S x) ≤ c ⬝ᵥ x + v := by
    intro x v; constructor
    · rintro ⟨yFam, hx, hle_v, hyY, hyS⟩
      rcases hΞ_ne with ⟨ξ₀, hξ₀⟩
      rw [arboWorstCaseVal_def]
      refine ⟨hx, ⟨yFam ξ₀, hyY ξ₀ hξ₀, hyS ξ₀ hξ₀⟩, csSup_le (Set.Nonempty.image _ ⟨ξ₀, hξ₀⟩) ?_⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      have hrec_le : arboRecourseVal ξ (Y ∩ S x) ≤ ξ ⬝ᵥ yFam ξ := by
        rw [arboRecourseVal_def]
        exact csInf_le ((hY_fin.subset Set.inter_subset_left).image _).bddBelow
          ⟨yFam ξ, ⟨hyY ξ hξ, hyS ξ hξ⟩, rfl⟩
      linarith [hle_v ξ hξ]
    · rintro ⟨hx, hne_x, hwc_le⟩
      have ⟨hatt, hcont_rec⟩ := hrec_attainment (Y ∩ S x) Set.inter_subset_left hne_x
      choose yOpt hyOpt_mem hyOpt_eq using hatt
      refine ⟨yOpt, hx, fun ξ hξ ↦ ?_, fun ξ _ ↦ (hyOpt_mem ξ).1, fun ξ _ ↦ (hyOpt_mem ξ).2⟩
      have hbdd_wc : BddAbove ((fun ξ' ↦ c ⬝ᵥ x + arboRecourseVal ξ' (Y ∩ S x)) '' Ξ) :=
        (hΞ_comp.image (continuous_const.add hcont_rec)).bddAbove
      have hξ_le : c ⬝ᵥ x + arboRecourseVal ξ (Y ∩ S x) ≤ arboWorstCaseVal c x Ξ (Y ∩ S x) := by
        rw [arboWorstCaseVal_def]
        exact le_csSup hbdd_wc ⟨ξ, hξ, rfl⟩
      linarith [hyOpt_eq ξ]
  have harbo_bdd : BddBelow
      ((fun x ↦ arboWorstCaseVal c x Ξ (Y ∩ S x)) '' {x ∈ X | (Y ∩ S x).Nonempty}) :=
    (hX_feas_fin.image _).bddBelow
  have hmono1_ne : (mono1ObjSet c X Ξ Y S).Nonempty := by
    rcases hfeas with ⟨x₀, hx₀, hne₀⟩
    let v₀ : ℝ := arboWorstCaseVal c x₀ Ξ (Y ∩ S x₀) - c ⬝ᵥ x₀
    rcases (hmono1_iff x₀ v₀).mpr ⟨hx₀, hne₀, by dsimp [v₀]; linarith⟩ with ⟨yFam₀, hfeas₀⟩
    exact ⟨c ⬝ᵥ x₀ + v₀, v₀, x₀, yFam₀, hfeas₀, rfl⟩
  have hmono1_bdd : BddBelow (mono1ObjSet c X Ξ Y S) := ⟨arboOptVal c X Ξ Y S, fun _ ⟨v, x, yFam,
    hfeas_m, hobj⟩ ↦ by
      rw [arboOptVal_def]
      exact hobj ▸ (csInf_le harbo_bdd ⟨x, ⟨((hmono1_iff x v).mp ⟨yFam, hfeas_m⟩).1,
        ((hmono1_iff x v).mp ⟨yFam, hfeas_m⟩).2.1⟩, rfl⟩).trans
          ((hmono1_iff x v).mp ⟨yFam, hfeas_m⟩).2.2⟩
  rw [arboOptVal_def, mono1OptVal_def]
  refine le_antisymm (le_csInf hmono1_ne fun _ ⟨v, x, yFam, hfeas_m, hobj⟩ ↦ ?_)
    (le_csInf (hX_feas_ne.image _) ?_)
  · have ⟨hx, hne_x, hwc_le⟩ := (hmono1_iff x v).mp ⟨yFam, hfeas_m⟩
    exact hobj ▸ (csInf_le harbo_bdd ⟨x, ⟨hx, hne_x⟩, rfl⟩).trans hwc_le
  · rintro _ ⟨x, ⟨hx, hne_x⟩, rfl⟩
    let v : ℝ := arboWorstCaseVal c x Ξ (Y ∩ S x) - c ⬝ᵥ x
    rcases (hmono1_iff x v).mpr ⟨hx, hne_x, by dsimp [v]; linarith⟩ with ⟨yFam, hfeas_m⟩
    exact csInf_le hmono1_bdd ⟨v, x, yFam, hfeas_m, by dsimp [v]; ring⟩

/-- Epigraph equivalence between the infinite-dimensional MILP and static continuous-recourse
formulations (Proposition 1, Model (4)): for any nonempty convex uncertainty set
`Ξ ⊆ ℝ^n`, any binary recourse set `Y ⊆ {0, 1}^n`, and any `x` whose coordinates linked by
`U₁ ∪ U₂ ∪ U₃` are binary when `x ∈ X`, `Mono1Feasible` holds at `(v, x)` if and only if
`MonoSimpFeasible` holds at `(v, x)`. -/
theorem exists_mono1Feasible_iff_exists_monoSimpFeasible_of_linked_binary {m n : Type*}
    [Fintype n] {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)}
    {U₁ U₂ U₃ : Set (n × m)} (hΞ_ne : Ξ.Nonempty) (hΞ_conv : Convex ℝ Ξ)
    (hY : Y ⊆ {y | IsBinaryVec y})
    (hX_link : ∀ x ∈ X, ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2)) (v : ℝ) (x : m → ℝ) :
    (∃ yFam : (n → ℝ) → (n → ℝ),
        Mono1Feasible X Ξ Y (selectiveLinkingSet U₁ U₂ U₃) v x yFam) ↔
      ∃ y : n → ℝ, MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y := by
  constructor
  · rintro ⟨yFam, hx, hle_v, hyY, hyS⟩
    let C : Set (n → ℝ) := convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x)
    rcases hΞ_ne with ⟨ξ₀, hξ₀⟩
    have hC_ne : C.Nonempty := ⟨yFam ξ₀, subset_convexHull ℝ _ ⟨hyY ξ₀ hξ₀, hyS ξ₀ hξ₀⟩⟩
    have hC_conv : Convex ℝ C := convex_convexHull ℝ _
    have hC_comp : IsCompact C :=
      isCompact_convexHull_of_subset_isBinaryVec (Set.inter_subset_left.trans hY)
    have hcont_ξ : ∀ y ∈ C, ContinuousOn (fun ξ : n → ℝ ↦ -(ξ ⬝ᵥ y)) Ξ :=
      fun y _ ↦ (continuous_dotProduct_left y).neg.continuousOn
    have hconv_ξ : ∀ y ∈ C, ConvexOn ℝ Ξ (fun ξ : n → ℝ ↦ -(ξ ⬝ᵥ y)) := by
      intro y _; refine ⟨hΞ_conv, fun ξ₁ _ ξ₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
      simp only [smul_eq_mul, dotProduct, Pi.add_apply, Pi.smul_apply]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcont_y : ∀ ξ ∈ Ξ, ContinuousOn (fun y : n → ℝ ↦ -(ξ ⬝ᵥ y)) C :=
      fun ξ _ ↦ (continuous_dotProduct_right ξ).neg.continuousOn
    have hconc_y : ∀ ξ ∈ Ξ, ConcaveOn ℝ C (fun y : n → ℝ ↦ -(ξ ⬝ᵥ y)) := by
      intro ξ _; refine ⟨hC_conv, fun y₁ _ y₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
      simp only [smul_eq_mul, dotProduct, Pi.add_apply, Pi.smul_apply]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hforall_ex : ∀ ξ ∈ Ξ, ∃ y ∈ C, -v ≤ -(ξ ⬝ᵥ y) :=
      fun ξ hξ ↦ ⟨yFam ξ, subset_convexHull ℝ _ ⟨hyY ξ hξ, hyS ξ hξ⟩, neg_le_neg (hle_v ξ hξ)⟩
    have ⟨yStar, hyStar_C, hyStar_le⟩ :=
      (forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
        hC_ne hC_conv hC_comp hcont_ξ hconv_ξ hcont_y hconc_y).mp hforall_ex
    have hsep : C = convexHull ℝ Y ∩ selectiveLinkingSet U₁ U₂ U₃ x :=
      convexHull_inter_selectiveLinkingSet_of_linked_binary U₁ U₂ U₃ hY (hX_link x hx)
    rw [hsep] at hyStar_C
    exact ⟨yStar, hx, fun ξ hξ ↦ neg_le_neg_iff.mp (hyStar_le ξ hξ), hyStar_C.1, hyStar_C.2⟩
  · rintro ⟨y, hx, hle_v, hy_conv, hy_link⟩
    have hy_mem : y ∈ convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) := by
      rw [convexHull_inter_selectiveLinkingSet_of_linked_binary U₁ U₂ U₃ hY (hX_link x hx)]
      exact ⟨hy_conv, hy_link⟩
    have hYS_fin : (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x).Finite :=
      ((finite_setOf_isBinaryVec n).subset hY).subset Set.inter_subset_left
    have hYS_ne : (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty :=
      (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨y, hy_mem⟩
    have hex_y : ∀ ξ ∈ Ξ, ∃ z ∈ Y ∩ selectiveLinkingSet U₁ U₂ U₃ x, ξ ⬝ᵥ z ≤ v := by
      intro ξ hξ
      rcases hYS_fin.isCompact.exists_isMinOn hYS_ne
        (continuous_dotProduct_right ξ).continuousOn with ⟨z₀, hz₀, hmin⟩
      have hz₀_val : ξ ⬝ᵥ z₀ = arboRecourseVal ξ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) := by
        rw [arboRecourseVal_def]
        exact le_antisymm (le_csInf (hYS_ne.image _) fun _ ⟨z, hz, hzv⟩ ↦
          hzv ▸ isMinOn_iff.mp hmin z hz) (csInf_le (hYS_fin.image _).bddBelow ⟨z₀, hz₀, rfl⟩)
      have hconv_eq := arboRecourseVal_convexHull_eq ξ hYS_fin hYS_ne
      have hle_y : arboRecourseVal ξ (convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x)) ≤
          ξ ⬝ᵥ y := by
        rw [arboRecourseVal_def]
        exact csInf_le ((hYS_fin.isCompact_convexHull ℝ).image
          (continuous_dotProduct_right ξ)).bddBelow ⟨y, hy_mem, rfl⟩
      exact ⟨z₀, hz₀, by linarith [hle_v ξ hξ]⟩
    rcases hYS_ne with ⟨zDef, _⟩
    classical
    let yFam : (n → ℝ) → (n → ℝ) := fun ξ ↦ if hξ : ξ ∈ Ξ then (hex_y ξ hξ).choose else zDef
    have hyFam_eq : ∀ ξ (hξ : ξ ∈ Ξ), yFam ξ = (hex_y ξ hξ).choose := fun ξ hξ ↦ by
      dsimp only [yFam]; split_ifs; rfl
    exact ⟨yFam, hx, fun ξ hξ ↦ hyFam_eq ξ hξ ▸ (hex_y ξ hξ).choose_spec.2,
      fun ξ hξ ↦ hyFam_eq ξ hξ ▸ (hex_y ξ hξ).choose_spec.1.1,
      fun ξ hξ ↦ hyFam_eq ξ hξ ▸ (hex_y ξ hξ).choose_spec.1.2⟩

/-- Pure-binary specialization of
`exists_mono1Feasible_iff_exists_monoSimpFeasible_of_linked_binary` (Proposition 1). -/
theorem exists_mono1Feasible_iff_exists_monoSimpFeasible {m n : Type*} [Fintype n]
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_conv : Convex ℝ Ξ) (hX : ∀ x ∈ X, IsBinaryVec x)
    (hY : Y ⊆ {y | IsBinaryVec y}) (v : ℝ) (x : m → ℝ) :
    (∃ yFam : (n → ℝ) → (n → ℝ),
        Mono1Feasible X Ξ Y (selectiveLinkingSet U₁ U₂ U₃) v x yFam) ↔
      ∃ y : n → ℝ, MonoSimpFeasible X Ξ Y U₁ U₂ U₃ v x y :=
  exists_mono1Feasible_iff_exists_monoSimpFeasible_of_linked_binary hΞ_ne hΞ_conv hY
    (fun x hx p _ ↦ hX x hx p.2) v x

/-- Equality of objective sets `mono1ObjSet` and `monoSimpObjSet` under mixed-integer first-stage
decisions with binary linked coordinates (Proposition 1). -/
theorem mono1ObjSet_eq_monoSimpObjSet_of_linked_binary {m n : Type*} [Fintype m] [Fintype n]
    (c : m → ℝ) {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)}
    {U₁ U₂ U₃ : Set (n × m)} (hΞ_ne : Ξ.Nonempty) (hΞ_conv : Convex ℝ Ξ)
    (hY : Y ⊆ {y | IsBinaryVec y})
    (hX_link : ∀ x ∈ X, ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2)) :
    mono1ObjSet c X Ξ Y (selectiveLinkingSet U₁ U₂ U₃) =
      monoSimpObjSet c X Ξ Y U₁ U₂ U₃ := by
  ext z; simp only [mem_mono1ObjSet_iff, mem_monoSimpObjSet_iff]
  have hiff := fun v x ↦
    exists_mono1Feasible_iff_exists_monoSimpFeasible_of_linked_binary hΞ_ne hΞ_conv hY hX_link v x
  exact ⟨fun ⟨v, x, yFam, hfeas, hobj⟩ ↦
      let ⟨y, hy⟩ := (hiff v x).mp ⟨yFam, hfeas⟩; ⟨v, x, y, hy, hobj⟩,
    fun ⟨v, x, y, hy, hobj⟩ ↦
      let ⟨yFam, hfeas⟩ := (hiff v x).mpr ⟨y, hy⟩; ⟨v, x, yFam, hfeas, hobj⟩⟩

/-- Equality of objective sets `mono1ObjSet` and `monoSimpObjSet` under binary first-stage
decisions (Proposition 1). -/
theorem mono1ObjSet_eq_monoSimpObjSet {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_conv : Convex ℝ Ξ) (hX : ∀ x ∈ X, IsBinaryVec x)
    (hY : Y ⊆ {y | IsBinaryVec y}) :
    mono1ObjSet c X Ξ Y (selectiveLinkingSet U₁ U₂ U₃) =
      monoSimpObjSet c X Ξ Y U₁ U₂ U₃ :=
  mono1ObjSet_eq_monoSimpObjSet_of_linked_binary c hΞ_ne hΞ_conv hY fun x hx p _ ↦ hX x hx p.2

/-- Equality of optimal values `mono1OptVal` and `monoSimpOptVal` under mixed-integer first-stage
decisions with binary linked coordinates and any nonempty convex uncertainty set `Ξ`
(Proposition 1). -/
theorem mono1OptVal_eq_monoSimpOptVal_of_linked_binary {m n : Type*} [Fintype m] [Fintype n]
    (c : m → ℝ) {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)}
    {U₁ U₂ U₃ : Set (n × m)} (hΞ_ne : Ξ.Nonempty) (hΞ_conv : Convex ℝ Ξ)
    (hY : Y ⊆ {y | IsBinaryVec y})
    (hX_link : ∀ x ∈ X, ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2)) :
    mono1OptVal c X Ξ Y (selectiveLinkingSet U₁ U₂ U₃) =
      monoSimpOptVal c X Ξ Y U₁ U₂ U₃ := by
  rw [mono1OptVal_def, monoSimpOptVal_def,
    mono1ObjSet_eq_monoSimpObjSet_of_linked_binary c hΞ_ne hΞ_conv hY hX_link]

/-- Optimal-value equality between `mono1OptVal` and `monoSimpOptVal` for any nonempty convex
uncertainty set `Ξ ⊆ ℝ^n`, binary first-stage set `X ⊆ {0, 1}^m`, and binary recourse set
`Y ⊆ {0, 1}^n` (Proposition 1, Model (4)). -/
theorem mono1OptVal_eq_monoSimpOptVal {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ)
    {X : Set (m → ℝ)} {Ξ : Set (n → ℝ)} {Y : Set (n → ℝ)} {U₁ U₂ U₃ : Set (n × m)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_conv : Convex ℝ Ξ) (hX : ∀ x ∈ X, IsBinaryVec x)
    (hY : Y ⊆ {y | IsBinaryVec y}) :
    mono1OptVal c X Ξ Y (selectiveLinkingSet U₁ U₂ U₃) =
      monoSimpOptVal c X Ξ Y U₁ U₂ U₃ :=
  mono1OptVal_eq_monoSimpOptVal_of_linked_binary c hΞ_ne hΞ_conv hY fun x hx p _ ↦ hX x hx p.2

end MinimaxReformulation

/-! ### 2. Monolithic MILP under integral relaxation (Proposition 2 / Model (5)) -/

section CompactMIP

/-- Feasibility predicate for the monolithic MILP formulation (Proposition 2 / Model (5)):
`x ∈ X`, `y ∈ [0, 1]^n`, `lam ≥ 0`, `Tᵀ *ᵥ lam = y`, `G *ᵥ y ≥ h`, and
`y ∈ selectiveLinkingSet U₁ U₂ U₃ x`. -/
def CompactMIPFeasible {m n s J : Type*} [Fintype n] [Fintype s] (X : Set (m → ℝ))
    (T : Matrix s n ℝ) (G : Matrix J n ℝ) (h : J → ℝ) (U₁ U₂ U₃ : Set (n × m))
    (x : m → ℝ) (y : n → ℝ) (lam : s → ℝ) : Prop :=
  x ∈ X ∧ IsUnitIntervalVec y ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ h ≤ G *ᵥ y ∧
    y ∈ selectiveLinkingSet U₁ U₂ U₃ x

lemma compactMIPFeasible_def {m n s J : Type*} [Fintype n] [Fintype s] (X : Set (m → ℝ))
    (T : Matrix s n ℝ) (G : Matrix J n ℝ) (h : J → ℝ) (U₁ U₂ U₃ : Set (n × m))
    (x : m → ℝ) (y : n → ℝ) (lam : s → ℝ) :
    CompactMIPFeasible X T G h U₁ U₂ U₃ x y lam =
      (x ∈ X ∧ IsUnitIntervalVec y ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ h ≤ G *ᵥ y ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)

@[simp, grind =] lemma compactMIPFeasible_iff {m n s J : Type*} [Fintype n] [Fintype s]
    {X : Set (m → ℝ)} {T : Matrix s n ℝ} {G : Matrix J n ℝ} {h : J → ℝ} {U₁ U₂ U₃ : Set (n × m)}
    {x : m → ℝ} {y : n → ℝ} {lam : s → ℝ} :
    CompactMIPFeasible X T G h U₁ U₂ U₃ x y lam ↔
      x ∈ X ∧ IsUnitIntervalVec y ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ h ≤ G *ᵥ y ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl

/-- Set of objective values `cᵀ x + dᵀ lam` attained by feasible triples `(x, y, lam)` of
`CompactMIPFeasible` (Proposition 2 / Model (5)). -/
def compactMIPObjSet {m n s J : Type*} [Fintype m] [Fintype n] [Fintype s] (c : m → ℝ)
    (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s n ℝ) (G : Matrix J n ℝ) (h : J → ℝ)
    (U₁ U₂ U₃ : Set (n × m)) : Set ℝ :=
  {z | ∃ (x : m → ℝ) (y : n → ℝ) (lam : s → ℝ),
    CompactMIPFeasible X T G h U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z}

lemma compactMIPObjSet_def {m n s J : Type*} [Fintype m] [Fintype n] [Fintype s] (c : m → ℝ)
    (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s n ℝ) (G : Matrix J n ℝ) (h : J → ℝ)
    (U₁ U₂ U₃ : Set (n × m)) :
    compactMIPObjSet c d X T G h U₁ U₂ U₃ = {z | ∃ (x : m → ℝ) (y : n → ℝ) (lam : s → ℝ),
      CompactMIPFeasible X T G h U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z} := (rfl)

@[simp, grind =] lemma mem_compactMIPObjSet_iff {m n s J : Type*} [Fintype m] [Fintype n]
    [Fintype s] {c : m → ℝ} {d : s → ℝ} {X : Set (m → ℝ)} {T : Matrix s n ℝ} {G : Matrix J n ℝ}
    {h : J → ℝ} {U₁ U₂ U₃ : Set (n × m)} {z : ℝ} :
    z ∈ compactMIPObjSet c d X T G h U₁ U₂ U₃ ↔ ∃ (x : m → ℝ) (y : n → ℝ) (lam : s → ℝ),
      CompactMIPFeasible X T G h U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z := Iff.rfl

/-- Optimal value `sInf (compactMIPObjSet c d X T G h U₁ U₂ U₃)` (Proposition 2 / Model (5)). -/
noncomputable def compactMIPOptVal {m n s J : Type*} [Fintype m] [Fintype n] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s n ℝ) (G : Matrix J n ℝ)
    (h : J → ℝ) (U₁ U₂ U₃ : Set (n × m)) : ℝ :=
  sInf (compactMIPObjSet c d X T G h U₁ U₂ U₃)

lemma compactMIPOptVal_def {m n s J : Type*} [Fintype m] [Fintype n] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s n ℝ) (G : Matrix J n ℝ)
    (h : J → ℝ) (U₁ U₂ U₃ : Set (n × m)) :
    compactMIPOptVal c d X T G h U₁ U₂ U₃ = sInf (compactMIPObjSet c d X T G h U₁ U₂ U₃) := (rfl)

@[simp, grind =] lemma compactMIPOptVal_apply {m n s J : Type*} [Fintype m] [Fintype n] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) (X : Set (m → ℝ)) (T : Matrix s n ℝ) (G : Matrix J n ℝ)
    (h : J → ℝ) (U₁ U₂ U₃ : Set (n × m)) :
    compactMIPOptVal c d X T G h U₁ U₂ U₃ = sInf (compactMIPObjSet c d X T G h U₁ U₂ U₃) := (rfl)

/-- Epigraph equivalence under integral relaxation (Proposition 2 / Model (5)): when the
polyhedral uncertainty set `Matrix.matrixPolyhedron T d` is nonempty and
`continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h)`, `MonoSimpFeasible` holds at
`(v, x)` if and only if `CompactMIPFeasible` admits `(y, lam)` with `d ⬝ᵥ lam ≤ v`. -/
theorem exists_monoSimpFeasible_iff_exists_compactMIPFeasible {m n s J : Type*} [Fintype n]
    [Fintype s] {X : Set (m → ℝ)} {T : Matrix s n ℝ} {d : s → ℝ} {G : Matrix J n ℝ}
    {h : J → ℝ} {U₁ U₂ U₃ : Set (n × m)}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hint : continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h))
    (v : ℝ) (x : m → ℝ) :
    (∃ y : n → ℝ,
        MonoSimpFeasible X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h) U₁ U₂ U₃
          v x y) ↔
      ∃ (y : n → ℝ) (lam : s → ℝ),
        CompactMIPFeasible X T G h U₁ U₂ U₃ x y lam ∧ d ⬝ᵥ lam ≤ v := by
  constructor
  · rintro ⟨y, hfeas_s⟩
    rcases monoSimpFeasible_iff.mp hfeas_s with ⟨hx, hrob, hy_conv, hy_link⟩
    rw [← hint, mem_continuousRelaxation_iff] at hy_conv
    have hrob_symm : ∀ ξ ∈ Matrix.matrixPolyhedron T d, y ⬝ᵥ ξ ≤ v :=
      fun ξ hξ ↦ dotProduct_comm y ξ ▸ hrob ξ hξ
    rcases (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hΞ_ne y v).mp hrob_symm with
      ⟨lam, hlam_nn, hlam_eq, hlam_le⟩
    exact ⟨y, lam, compactMIPFeasible_iff.mpr
      ⟨hx, hy_conv.1, hlam_nn, hlam_eq, hy_conv.2, hy_link⟩, dotProduct_comm d lam ▸ hlam_le⟩
  · rintro ⟨y, lam, hfeas_c, hlam_le⟩
    rcases compactMIPFeasible_iff.mp hfeas_c with ⟨hx, hy_box, hlam_nn, hlam_eq, hy_G, hy_link⟩
    have hy_conv : y ∈ convexHull ℝ (binaryConstraintSet G h) :=
      hint ▸ mem_continuousRelaxation_iff.mpr ⟨hy_box, hy_G⟩
    have hrob_symm : ∀ ξ ∈ Matrix.matrixPolyhedron T d, y ⬝ᵥ ξ ≤ v :=
      Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg
        ⟨lam, hlam_nn, hlam_eq, dotProduct_comm lam d ▸ hlam_le⟩
    exact ⟨y, monoSimpFeasible_iff.mpr
      ⟨hx, fun ξ hξ ↦ dotProduct_comm ξ y ▸ hrob_symm ξ hξ, hy_conv, hy_link⟩⟩

/-- Upward-closure relationship between `monoSimpObjSet` and `compactMIPObjSet` under
`continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h)`. -/
theorem monoSimpObjSet_eq_ici_compactMIPObjSet {m n s J : Type*} [Fintype m] [Fintype n]
    [Fintype s] (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s n ℝ}
    {G : Matrix J n ℝ} {h : J → ℝ} {U₁ U₂ U₃ : Set (n × m)}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hint : continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h)) :
    monoSimpObjSet c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h) U₁ U₂ U₃ =
      {z | ∃ w ∈ compactMIPObjSet c d X T G h U₁ U₂ U₃, w ≤ z} := by
  ext z; simp only [mem_monoSimpObjSet_iff, Set.mem_ofPred_eq, mem_compactMIPObjSet_iff]
  constructor
  · rintro ⟨v, x, y, hfeas, rfl⟩
    rcases (exists_monoSimpFeasible_iff_exists_compactMIPFeasible hΞ_ne hint v x).mp ⟨y, hfeas⟩
      with ⟨y', lam, hfeas_c, hle_v⟩
    exact ⟨c ⬝ᵥ x + d ⬝ᵥ lam, ⟨x, y', lam, hfeas_c, rfl⟩, by linarith⟩
  · rintro ⟨w, ⟨x, y, lam, hfeas_c, rfl⟩, hwz⟩
    let v : ℝ := z - c ⬝ᵥ x
    rcases (exists_monoSimpFeasible_iff_exists_compactMIPFeasible hΞ_ne hint v x).mpr
      ⟨y, lam, hfeas_c, by dsimp [v]; linarith⟩ with ⟨y', hy'⟩
    exact ⟨v, x, y', hy', by dsimp [v]; ring⟩

/-- Optimal-value equality under integral relaxation (Proposition 2 / Model (5)): when
`X ⊆ {0, 1}^m`, `Matrix.matrixPolyhedron T d` is nonempty, and
`continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h)`, `mono1OptVal` equals
`compactMIPOptVal`. -/
theorem mono1OptVal_eq_compactMIPOptVal {m n s J : Type*} [Fintype m] [Fintype n] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s n ℝ} {G : Matrix J n ℝ}
    {h : J → ℝ} {U₁ U₂ U₃ : Set (n × m)}
    (hX : ∀ x ∈ X, IsBinaryVec x)
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hint : continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h)) :
    mono1OptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
        (selectiveLinkingSet U₁ U₂ U₃) =
      compactMIPOptVal c d X T G h U₁ U₂ U₃ := by
  have hY_bin : binaryConstraintSet G h ⊆ {y | IsBinaryVec y} :=
    fun _ hy ↦ (mem_binaryConstraintSet_iff.mp hy).1
  rw [mono1OptVal_eq_monoSimpOptVal c hΞ_ne (Matrix.convex_matrixPolyhedron T d) hX hY_bin,
    monoSimpOptVal_def, compactMIPOptVal_def]
  have hrel := monoSimpObjSet_eq_ici_compactMIPObjSet (X := X) (U₁ := U₁) (U₂ := U₂) (U₃ := U₃)
    c d hΞ_ne hint
  set S_simp := monoSimpObjSet c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h) U₁ U₂ U₃
  set S_comp := compactMIPObjSet c d X T G h U₁ U₂ U₃
  have hsub : S_comp ⊆ S_simp := by
    intro w hw; rw [hrel]; exact ⟨w, hw, le_rfl⟩
  have hdom : ∀ z ∈ S_simp, ∃ w ∈ S_comp, w ≤ z := by
    intro z hz; rwa [hrel] at hz
  rcases hΞ_ne with ⟨ξ₀, hξ₀⟩
  have hbound_comp : ∀ w ∈ S_comp, (-∑ i : m, |c i| - ∑ j : n, |ξ₀ j|) ≤ w := by
    rintro _ ⟨x, y, lam, ⟨hx, hy, hlam_nn, hlam_eq, _, _⟩, rfl⟩
    have hx_sum : -∑ i : m, |c i| ≤ c ⬝ᵥ x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx_unit := (hX x hx).isUnitIntervalVec i
      have habs : -(c i * x i) ≤ |c i * x i| := neg_le_abs _
      rw [abs_mul, abs_of_nonneg hx_unit.1] at habs
      have hmul : |c i| * x i ≤ |c i| := mul_le_of_le_one_right (abs_nonneg _) hx_unit.2
      linarith
    have hy_sum : -∑ j : n, |ξ₀ j| ≤ ξ₀ ⬝ᵥ y := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs : -(ξ₀ j * y j) ≤ |ξ₀ j * y j| := neg_le_abs _
      rw [abs_mul, abs_of_nonneg (hy j).1] at habs
      have hmul : |ξ₀ j| * y j ≤ |ξ₀ j| := mul_le_of_le_one_right (abs_nonneg _) (hy j).2
      linarith
    have hweak : ξ₀ ⬝ᵥ y ≤ d ⬝ᵥ lam := by
      have hpair : ξ₀ ⬝ᵥ y = lam ⬝ᵥ (T *ᵥ ξ₀) := by
        rw [dotProduct_comm ξ₀ y, ← hlam_eq, ← Matrix.vecMul_transpose,
          Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
      rw [hpair, dotProduct_comm d lam]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hξ₀ r) (hlam_nn r)
    linarith
  have hbdd_s : BddBelow S_simp :=
    ⟨-∑ i : m, |c i| - ∑ j : n, |ξ₀ j|, fun z hz ↦
      let ⟨w, hw, hwz⟩ := hdom z hz
      (hbound_comp w hw).trans hwz⟩
  by_cases hne_c : S_comp.Nonempty
  · refine le_antisymm (csInf_le_csInf hbdd_s hne_c hsub)
      (le_csInf (hne_c.mono hsub) fun z hz ↦ ?_)
    rcases hdom z hz with ⟨w, hw, hwz⟩
    exact (csInf_le (hbdd_s.mono hsub) hw).trans hwz
  · have hne_s : ¬ S_simp.Nonempty := fun ⟨z, hz⟩ ↦ let ⟨w, hw, _⟩ := hdom z hz; hne_c ⟨w, hw⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne_s, Set.not_nonempty_iff_eq_empty.mp hne_c]

/-! ### 3. Non-degenerate intended-domain witness on `Fin 2` -/

/-- Concrete 2-dimensional adaptive selection instance verifying joint non-vacuity and consistency
of all hypotheses of `arboOptVal_eq_mono1OptVal`, `mono1OptVal_eq_monoSimpOptVal`, and
`mono1OptVal_eq_compactMIPOptVal` on `Fin 2 → ℝ`:
- First-stage set `X = {![1, 1]}` with cost `c = ![0, 0]`.
- Recourse set `Y = binaryConstraintSet G h = {y ∈ {0, 1}^2 | y 0 + y 1 ≥ 1}`, whose continuous
  relaxation `{y ∈ [0, 1]^2 | y 0 + y 1 ≥ 1}` is integral (`continuousRelaxation G h =
  convexHull ℝ (binaryConstraintSet G h)`).
- Selective linking `y ≤ x` (`U₁ = {(0, 0), (1, 1)}`, `U₂ = U₃ = ∅`).
- Nonempty compact polyhedral uncertainty set `Ξ = [0, 2] × [0, 2]` (`Matrix.matrixPolyhedron T d`).
All four formulations (`arboOptVal`, `mono1OptVal`, `monoSimpOptVal`, `compactMIPOptVal`) have
identical optimal value. -/
theorem selectiveAdaptability_fin_two_witness :
    let c : Fin 2 → ℝ := ![0, 0]
    let X : Set (Fin 2 → ℝ) := {![1, 1]}
    let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let h : Fin 1 → ℝ := fun _ ↦ 1
    let T : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun r j ↦
        if r = 0 ∧ j = 0 then 1
        else if r = 1 ∧ j = 0 then -1
        else if r = 2 ∧ j = 1 then 1
        else if r = 3 ∧ j = 1 then -1
        else 0
    let d : Fin 4 → ℝ := fun r ↦ if r = 0 ∨ r = 2 then 2 else 0
    let U₁ : Set (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    AreDisjointLinking U₁ ∅ ∅ ∧
      (∀ x ∈ X, IsBinaryVec x) ∧
      (Matrix.matrixPolyhedron T d).Nonempty ∧
      IsCompact (Matrix.matrixPolyhedron T d) ∧
      (∃ x ∈ X, (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ ∅ ∅ x).Nonempty) ∧
      continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h) ∧
      arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
          (selectiveLinkingSet U₁ ∅ ∅) =
        compactMIPOptVal c d X T G h U₁ ∅ ∅ := by
  intro c X G h T d U₁
  have hdisj : AreDisjointLinking U₁ ∅ ∅ :=
    areDisjointLinking_iff.mpr ⟨Set.disjoint_empty _, Set.disjoint_empty _, Set.disjoint_empty _⟩
  have hX_bin : ∀ x ∈ X, IsBinaryVec x := fun x hx i ↦ by
    rw [Set.mem_singleton_iff.mp hx]; fin_cases i <;> exact isBinary_one
  have hΞ_eq : Matrix.matrixPolyhedron T d =
      {ξ : Fin 2 → ℝ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 2 ∧ 0 ≤ ξ 1 ∧ ξ 1 ≤ 2} := by
    ext ξ
    simp only [Matrix.mem_matrixPolyhedron_iff, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_succ,
      Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, T, d]
    norm_num
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h1, h0, h3, h2⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h1, h0, h3, h2⟩⟩
  have hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty := hΞ_eq ▸ ⟨0, by norm_num⟩
  have hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d) := by
    have hpi : Matrix.matrixPolyhedron T d =
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) := by
      ext ξ; rw [hΞ_eq]
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_two]; tauto
    rw [hpi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have he1_Y : (![1, 0] : Fin 2 → ℝ) ∈ binaryConstraintSet G h :=
    mem_binaryConstraintSet_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [isBinary_iff], fun j ↦ by
        fin_cases j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G, h]⟩
  have he2_Y : (![0, 1] : Fin 2 → ℝ) ∈ binaryConstraintSet G h :=
    mem_binaryConstraintSet_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [isBinary_iff], fun j ↦ by
        fin_cases j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G, h]⟩
  have h11_Y : (![1, 1] : Fin 2 → ℝ) ∈ binaryConstraintSet G h :=
    mem_binaryConstraintSet_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [isBinary_iff], fun j ↦ by
        fin_cases j; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G, h]⟩
  have hfeas : ∃ x ∈ X, (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ ∅ ∅ x).Nonempty := by
    refine ⟨![1, 1], Set.mem_singleton _, ![1, 0], he1_Y, mem_selectiveLinkingSet_iff.mpr
      ⟨?_, fun _ hp ↦ False.elim hp, fun _ hp ↦ False.elim hp⟩⟩
    rintro p (rfl | rfl) <;> norm_num
  have hint : continuousRelaxation G h = convexHull ℝ (binaryConstraintSet G h) := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_)
      (convexHull_binaryConstraintSet_subset_continuousRelaxation G h)
    rcases mem_continuousRelaxation_iff.mp hy with ⟨hy_box, hy_G⟩
    have hsum_ge : 1 ≤ y 0 + y 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G, h] using hy_G 0
    have hy0 := hy_box 0; have hy1 := hy_box 1
    let w : Fin 3 → ℝ := fun r ↦
      if r = 0 then 1 - y 1 else if r = 1 then 1 - y 0 else y 0 + y 1 - 1
    let pts : Fin 3 → (Fin 2 → ℝ) := fun r ↦
      if r = 0 then ![1, 0] else if r = 1 then ![0, 1] else ![1, 1]
    refine mem_convexHull_of_exists_fintype w pts
      (fun r ↦ by fin_cases r <;> dsimp [w] <;> norm_num <;> linarith)
      (by simp only [Fin.sum_univ_three, w, Fin.isValue]; norm_num; ring) ?_ ?_
    · intro r
      fin_cases r
      · dsimp [pts]; exact he1_Y
      · dsimp [pts]; exact he2_Y
      · dsimp [pts]; exact h11_Y
    · ext i
      fin_cases i <;>
        · simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, pts,
            Fin.isValue]
          norm_num
  have hY_bin : binaryConstraintSet G h ⊆ {y | IsBinaryVec y} :=
    fun _ hy ↦ (mem_binaryConstraintSet_iff.mp hy).1
  have hopt_eq :
      arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
          (selectiveLinkingSet U₁ ∅ ∅) =
        compactMIPOptVal c d X T G h U₁ ∅ ∅ := by
    rw [arboOptVal_eq_mono1OptVal c hX_bin hY_bin hΞ_ne hΞ_comp hfeas,
      mono1OptVal_eq_compactMIPOptVal c d hX_bin hΞ_ne hint]
  exact ⟨hdisj, hX_bin, hΞ_ne, hΞ_comp, hfeas, hint, hopt_eq⟩

end CompactMIP

end Papers.arxiv_2403_19471

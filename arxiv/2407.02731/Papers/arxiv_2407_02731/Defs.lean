module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for the TxGraffiti Conjecturing Pipeline

This module collects the abstract data structures and core definitions for Section 3 of Randy
Davila, *Artificial intelligence and machine learning generated conjectures with TxGraffiti*
(`arXiv:2407.02731v1`). Concrete graph-theoretic instantiations
(graph invariants, structural hypotheses, feature tables, and candidate conjectures) live in
`Papers.arxiv_2407_02731.GraphDefs`.

## Main declarations

- **Feature tables and hypothesis slicing (`\label{subsec:feature}`, Figure 1 `\label{fig:1}`)**:
  - `Papers.arxiv_2407_02731.FeatureTable`,
    `Papers.arxiv_2407_02731.hypothesisSlice`,
    `Papers.arxiv_2407_02731.FeatureTable.hypothesisSlice`,
    `Papers.arxiv_2407_02731.FeatureTable.hypothesisSliceAnd`,
    `Papers.arxiv_2407_02731.FeatureTable.lpUpperFeasibleSet`,
    `Papers.arxiv_2407_02731.FeatureTable.lpLowerFeasibleSet`.
- **Inequality generation, touch numbers, and LP feasible regions**:
  - `Papers.arxiv_2407_02731.IneqDir`,
    `Papers.arxiv_2407_02731.IsBoundingOn`,
    `Papers.arxiv_2407_02731.touchSet`,
    `Papers.arxiv_2407_02731.touchNumber`,
    `Papers.arxiv_2407_02731.IsSharpBoundingOn`,
    `Papers.arxiv_2407_02731.affineFun`,
    `Papers.arxiv_2407_02731.lpUpperFeasibleSet`,
    `Papers.arxiv_2407_02731.lpLowerFeasibleSet`.
- **Candidate conjectures, sorting, Theo, and Dalmatian-Static**:
  - `Papers.arxiv_2407_02731.AffineConjecture`,
    `Papers.arxiv_2407_02731.sortByTouchNumber`,
    `Papers.arxiv_2407_02731.IsTheoSubsumed`,
    `Papers.arxiv_2407_02731.theoFilter`,
    `Papers.arxiv_2407_02731.dalmatianStaticAux`,
    `Papers.arxiv_2407_02731.dalmatianStaticFilter`,
    `Papers.arxiv_2407_02731.unionTouchObjects`,
    `Papers.arxiv_2407_02731.txGraffitiFilter`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`), Sections 1 and 3.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2407_02731

/-! ### 1. Feature Tables and Hypothesis Slicing -/

section FeatureTableDefs

variable {α ι κ : Type*}

/-- A **feature table** (`\label{subsec:feature}`, Figure 1 `\label{fig:1}`) mapping a finite
database `objects : Finset α` of mathematical objects $\mathcal{O}_1, \dots, \mathcal{O}_N$ to
precomputed numerical properties `numProp : ι → α → ℝ` ($P_i$) and Boolean properties
`boolProp : κ → α → Bool` ($H_k$). -/
@[ext]
structure FeatureTable (α ι κ : Type*) where
  /-- The finite database of mathematical objects $\mathcal{O}_1, \dots, \mathcal{O}_N$. -/
  objects : Finset α
  /-- Precomputed numerical properties $P_i(\mathcal{O}) \in \mathbb{R}$. -/
  numProp : ι → α → ℝ
  /-- Precomputed Boolean properties $H_k(\mathcal{O}) \in \mathrm{Bool}$. -/
  boolProp : κ → α → Bool

/-- The subset of objects in `db` satisfying a Boolean hypothesis `h : α → Bool` (representing the
orange data points $\mathcal{O} \in H_1$ in Figure 3 `\label{fig:main2}`). -/
def hypothesisSlice (db : Finset α) (h : α → Bool) : Finset α :=
  db.filter fun x ↦ h x = true

/-- Definitional equality for `hypothesisSlice`. -/
lemma hypothesisSlice_def (db : Finset α) (h : α → Bool) :
    hypothesisSlice db h = db.filter fun x ↦ h x = true := by rfl

/-- Membership in `hypothesisSlice db h`. -/
@[simp, grind =]
lemma mem_hypothesisSlice {db : Finset α} {h : α → Bool} {x : α} :
    x ∈ hypothesisSlice db h ↔ x ∈ db ∧ h x = true := by
  exact Finset.mem_filter

namespace FeatureTable

/-- The subset of objects in a feature table `T` satisfying Boolean property `k`. -/
def hypothesisSlice (T : FeatureTable α ι κ) (k : κ) : Finset α :=
  Papers.arxiv_2407_02731.hypothesisSlice T.objects (T.boolProp k)

/-- Definitional equality for `FeatureTable.hypothesisSlice`. -/
lemma hypothesisSlice_def (T : FeatureTable α ι κ) (k : κ) :
    T.hypothesisSlice k =
      Papers.arxiv_2407_02731.hypothesisSlice T.objects (T.boolProp k) := by rfl

/-- Membership in `T.hypothesisSlice k`. -/
@[simp, grind =]
lemma mem_hypothesisSlice {T : FeatureTable α ι κ} {k : κ} {x : α} :
    x ∈ T.hypothesisSlice k ↔ x ∈ T.objects ∧ T.boolProp k x = true := by
  exact Papers.arxiv_2407_02731.mem_hypothesisSlice

/-- The subset of objects in `T` satisfying the conjunction of two Boolean properties `k₁` and `k₂`
(Section 3.2, line 371: "a particular Boolean property (or combination of Boolean properties)"). -/
def hypothesisSliceAnd (T : FeatureTable α ι κ) (k₁ k₂ : κ) : Finset α :=
  Papers.arxiv_2407_02731.hypothesisSlice T.objects fun x ↦ T.boolProp k₁ x && T.boolProp k₂ x

/-- Definitional equality for `FeatureTable.hypothesisSliceAnd`. -/
lemma hypothesisSliceAnd_def (T : FeatureTable α ι κ) (k₁ k₂ : κ) :
    T.hypothesisSliceAnd k₁ k₂ =
      Papers.arxiv_2407_02731.hypothesisSlice T.objects
        fun x ↦ T.boolProp k₁ x && T.boolProp k₂ x := by rfl

/-- Membership in `T.hypothesisSliceAnd k₁ k₂`. -/
@[simp, grind =]
lemma mem_hypothesisSliceAnd {T : FeatureTable α ι κ} {k₁ k₂ : κ} {x : α} :
    x ∈ T.hypothesisSliceAnd k₁ k₂ ↔
      x ∈ T.objects ∧ T.boolProp k₁ x = true ∧ T.boolProp k₂ x = true := by
  simp [hypothesisSliceAnd_def, Bool.and_eq_true]

end FeatureTable

end FeatureTableDefs

/-! ### 2. Inequality Generation, Touch Numbers, and LP Feasibility -/

section InequalityDefs

variable {α ι κ : Type*}

/-- Inequality direction in Step 2 of Section 3.2:
`upper` bounds $P_i(\mathcal{O}) \le f(P_j(\mathcal{O}))$ and `lower` bounds
$f(P_j(\mathcal{O})) \le P_i(\mathcal{O})$. -/
inductive IneqDir : Type
  /-- Upper bound $P_i(\mathcal{O}) \le f(P_j(\mathcal{O}))$. -/
  | upper
  /-- Lower bound $f(P_j(\mathcal{O})) \le P_i(\mathcal{O})$. -/
  | lower
  deriving DecidableEq, Repr

/-- **Step 3 of Section 3.2**: a function `f : ℝ → ℝ` is a valid
bounding function on `(db, h)` in direction `dir` relating target property `P_i` to predictor
property `P_j` if the corresponding inequality holds for every object $\mathcal{O}$ in
`hypothesisSlice db h`. -/
def IsBoundingOn (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (dir : IneqDir)
    (f : ℝ → ℝ) : Prop :=
  match dir with
  | .upper => ∀ x ∈ hypothesisSlice db h, P_i x ≤ f (P_j x)
  | .lower => ∀ x ∈ hypothesisSlice db h, f (P_j x) ≤ P_i x

/-- Unfolding `IsBoundingOn` for an upper bound (`dir = .upper`). -/
@[simp, grind =]
lemma isBoundingOn_upper_iff (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (f : ℝ → ℝ) :
    IsBoundingOn db h P_i P_j .upper f ↔ ∀ x ∈ hypothesisSlice db h, P_i x ≤ f (P_j x) := by
  exact Iff.rfl

/-- Unfolding `IsBoundingOn` for a lower bound (`dir = .lower`). -/
@[simp, grind =]
lemma isBoundingOn_lower_iff (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (f : ℝ → ℝ) :
    IsBoundingOn db h P_i P_j .lower f ↔ ∀ x ∈ hypothesisSlice db h, f (P_j x) ≤ P_i x := by
  exact Iff.rfl

/-- **Step 4 of Section 3.2**: the **touch set** of a bounding
function `f` on `(db, h)` is the set of objects
$\mathcal{O} \in \mathrm{hypothesisSlice}\ \mathrm{db}\ h$ where equality
$P_i(\mathcal{O}) = f(P_j(\mathcal{O}))$ holds. -/
noncomputable def touchSet (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (f : ℝ → ℝ) :
    Finset α := by
  classical
  exact (hypothesisSlice db h).filter fun x ↦ P_i x = f (P_j x)

/-- Membership in `touchSet db h P_i P_j f`. -/
@[simp, grind =]
lemma mem_touchSet {db : Finset α} {h : α → Bool} {P_i P_j : α → ℝ} {f : ℝ → ℝ} {x : α} :
    x ∈ touchSet db h P_i P_j f ↔ x ∈ hypothesisSlice db h ∧ P_i x = f (P_j x) := by
  classical
  simp [touchSet]

/-- **Step 4 of Section 3.2**: the **touch number** of a proposed
bound on `(db, h)` is the cardinality of its equality-attaining touch set. -/
noncomputable def touchNumber (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (f : ℝ → ℝ) : ℕ :=
  (touchSet db h P_i P_j f).card

/-- Definitional equality for `touchNumber`. -/
lemma touchNumber_def (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (f : ℝ → ℝ) :
    touchNumber db h P_i P_j f = (touchSet db h P_i P_j f).card := by rfl

/-- **Step 4 of Section 3.2**: `f` is a **sharp bounding function**
on `(db, h)` if it is a valid bounding function and its touch number is strictly positive (so `f`
is not disregarded in Step 4). -/
def IsSharpBoundingOn (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (dir : IneqDir)
    (f : ℝ → ℝ) : Prop :=
  IsBoundingOn db h P_i P_j dir f ∧ 0 < touchNumber db h P_i P_j f

/-- Definitional equality for `IsSharpBoundingOn`. -/
lemma isSharpBoundingOn_def (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (dir : IneqDir)
    (f : ℝ → ℝ) :
    IsSharpBoundingOn db h P_i P_j dir f =
      (IsBoundingOn db h P_i P_j dir f ∧ 0 < touchNumber db h P_i P_j f) := by rfl

/-- Characterization of `IsSharpBoundingOn`. -/
lemma isSharpBoundingOn_iff (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) (dir : IneqDir)
    (f : ℝ → ℝ) :
    IsSharpBoundingOn db h P_i P_j dir f ↔
      IsBoundingOn db h P_i P_j dir f ∧ 0 < touchNumber db h P_i P_j f := by exact Iff.rfl

/-- The affine bounding function $x \mapsto m x + b$ parameterized by slope `m : ℝ` and intercept
`b : ℝ` (Figures 2 & 3 `\label{fig:main1}`). -/
def affineFun (m b x : ℝ) : ℝ := m * x + b

/-- Evaluation of `affineFun`. -/
@[simp, grind =]
lemma affineFun_apply (m b x : ℝ) : affineFun m b x = m * x + b := by rfl

/-- The linear programming feasible region for affine upper bounds on `(db, h)`
(Section 3.2, lines 322–329): the set of pairs $(m, b) \in \mathbb{R}^2$ such that
$P_i(\mathcal{O}) \le m P_j(\mathcal{O}) + b$ for all
$\mathcal{O} \in \mathrm{hypothesisSlice}\ \mathrm{db}\ h$. -/
def lpUpperFeasibleSet (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | IsBoundingOn db h P_i P_j .upper (affineFun p.1 p.2)}

/-- Membership in `lpUpperFeasibleSet db h P_i P_j`. -/
@[simp, grind =]
lemma mem_lpUpperFeasibleSet {db : Finset α} {h : α → Bool} {P_i P_j : α → ℝ} {p : ℝ × ℝ} :
    p ∈ lpUpperFeasibleSet db h P_i P_j ↔
      ∀ x ∈ hypothesisSlice db h, P_i x ≤ p.1 * P_j x + p.2 := by
  exact Iff.rfl

/-- The linear programming feasible region for affine lower bounds on `(db, h)`: the set of pairs
$(m, b) \in \mathbb{R}^2$ such that $m P_j(\mathcal{O}) + b \le P_i(\mathcal{O})$ for all
$\mathcal{O} \in \mathrm{hypothesisSlice}\ \mathrm{db}\ h$. -/
def lpLowerFeasibleSet (db : Finset α) (h : α → Bool) (P_i P_j : α → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | IsBoundingOn db h P_i P_j .lower (affineFun p.1 p.2)}

/-- Membership in `lpLowerFeasibleSet db h P_i P_j`. -/
@[simp, grind =]
lemma mem_lpLowerFeasibleSet {db : Finset α} {h : α → Bool} {P_i P_j : α → ℝ} {p : ℝ × ℝ} :
    p ∈ lpLowerFeasibleSet db h P_i P_j ↔
      ∀ x ∈ hypothesisSlice db h, p.1 * P_j x + p.2 ≤ P_i x := by
  exact Iff.rfl

namespace FeatureTable

/-- The LP upper-bound feasible region for numerical columns `i`, `j` on Boolean slice `k` of a
feature table `T`. -/
def lpUpperFeasibleSet (T : FeatureTable α ι κ) (k : κ) (i j : ι) : Set (ℝ × ℝ) :=
  Papers.arxiv_2407_02731.lpUpperFeasibleSet T.objects (T.boolProp k) (T.numProp i) (T.numProp j)

/-- Membership in `T.lpUpperFeasibleSet k i j`. -/
@[simp, grind =]
lemma mem_lpUpperFeasibleSet {T : FeatureTable α ι κ} {k : κ} {i j : ι} {p : ℝ × ℝ} :
    p ∈ T.lpUpperFeasibleSet k i j ↔
      ∀ x ∈ T.hypothesisSlice k, T.numProp i x ≤ p.1 * T.numProp j x + p.2 := by
  exact Iff.rfl

/-- The LP lower-bound feasible region for numerical columns `i`, `j` on Boolean slice `k` of a
feature table `T`. -/
def lpLowerFeasibleSet (T : FeatureTable α ι κ) (k : κ) (i j : ι) : Set (ℝ × ℝ) :=
  Papers.arxiv_2407_02731.lpLowerFeasibleSet T.objects (T.boolProp k) (T.numProp i) (T.numProp j)

/-- Membership in `T.lpLowerFeasibleSet k i j`. -/
@[simp, grind =]
lemma mem_lpLowerFeasibleSet {T : FeatureTable α ι κ} {k : κ} {i j : ι} {p : ℝ × ℝ} :
    p ∈ T.lpLowerFeasibleSet k i j ↔
      ∀ x ∈ T.hypothesisSlice k, p.1 * T.numProp j x + p.2 ≤ T.numProp i x := by
  exact Iff.rfl

end FeatureTable

end InequalityDefs

/-! ### 3. Candidate Conjectures, Sorting, Theo, and Dalmatian-Static -/

section FilteringDefs

variable {α ι : Type*}

/-- A candidate **affine conjecture** in TxGraffiti (`Conjecture 1` in Section 1 and Section 3.3
`\label{subsec:filter}`): under Boolean condition `hypothesis`, target property `target` is bounded
in direction `dir` by `slope * P predictor + intercept`. -/
@[ext]
structure AffineConjecture (α ι : Type*) where
  /-- Boolean hypothesis condition required of an object $\mathcal{O}$. -/
  hypothesis : α → Bool
  /-- Target numerical invariant index $i$. -/
  target : ι
  /-- Predictor numerical invariant index $j$. -/
  predictor : ι
  /-- Inequality direction (`upper` for $\le$, `lower` for $\ge$). -/
  dir : IneqDir
  /-- Slope $m \in \mathbb{R}$. -/
  slope : ℝ
  /-- Intercept $b \in \mathbb{R}$. -/
  intercept : ℝ

namespace AffineConjecture

/-- The **inequality relation** `(target, predictor, dir, slope, intercept)` of an affine
conjecture, independent of its hypothesis statement (used by the *Theo* heuristic to detect when
the same inequality appears under multiple hypotheses). -/
def ineqRelation (c : AffineConjecture α ι) : ι × ι × IneqDir × ℝ × ℝ :=
  (c.target, c.predictor, c.dir, c.slope, c.intercept)

/-- Unfolding `AffineConjecture.ineqRelation`. -/
@[simp, grind =]
lemma ineqRelation_def (c : AffineConjecture α ι) :
    c.ineqRelation = (c.target, c.predictor, c.dir, c.slope, c.intercept) := by rfl

/-- The set of objects in `db` satisfying `c`'s hypothesis. -/
def hypothesisObjects (c : AffineConjecture α ι) (db : Finset α) : Finset α :=
  hypothesisSlice db c.hypothesis

/-- Unfolding `AffineConjecture.hypothesisObjects`. -/
@[simp, grind =]
lemma hypothesisObjects_def (c : AffineConjecture α ι) (db : Finset α) :
    c.hypothesisObjects db = hypothesisSlice db c.hypothesis := by rfl

/-- The set $\mathcal{G}_c$ of objects in `db` satisfying `c`'s hypothesis that attain equality
$P_{\mathrm{target}}(\mathcal{O}) = m P_{\mathrm{predictor}}(\mathcal{O}) + b$. -/
noncomputable def touchObjects (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) :
    Finset α :=
  touchSet db c.hypothesis (P c.target) (P c.predictor) (affineFun c.slope c.intercept)

/-- Unfolding `AffineConjecture.touchObjects`. -/
lemma touchObjects_def (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) :
    c.touchObjects db P =
      touchSet db c.hypothesis (P c.target) (P c.predictor)
        (affineFun c.slope c.intercept) := by rfl

/-- Membership in `c.touchObjects db P`. -/
@[simp, grind =]
lemma mem_touchObjects {c : AffineConjecture α ι} {db : Finset α} {P : ι → α → ℝ} {x : α} :
    x ∈ c.touchObjects db P ↔
      x ∈ c.hypothesisObjects db ∧ P c.target x = c.slope * P c.predictor x + c.intercept := by
  simp [touchObjects_def]

/-- The **touch number** of `c` on `(db, P)`: the number of hypothesis-satisfying database objects
attaining equality in `c`. -/
noncomputable def touchCount (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) : ℕ :=
  (c.touchObjects db P).card

/-- Unfolding `AffineConjecture.touchCount`. -/
lemma touchCount_def (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) :
    c.touchCount db P = (c.touchObjects db P).card := by rfl

/-- The inequality of conjecture `c` holds for all objects in `db` satisfying `c.hypothesis`. -/
def HoldsOn (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) : Prop :=
  IsBoundingOn db c.hypothesis (P c.target) (P c.predictor) c.dir (affineFun c.slope c.intercept)

/-- Characterization of `AffineConjecture.HoldsOn`. -/
lemma holdsOn_iff (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) :
    c.HoldsOn db P ↔
      IsBoundingOn db c.hypothesis (P c.target) (P c.predictor) c.dir
        (affineFun c.slope c.intercept) := by exact Iff.rfl

/-- Conjecture `c` is a valid and sharp bound on `(db, P)` (holds on all hypothesis objects in
`db` and attains equality on at least one). -/
def IsSharpOn (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) : Prop :=
  IsSharpBoundingOn db c.hypothesis (P c.target) (P c.predictor) c.dir
    (affineFun c.slope c.intercept)

/-- Characterization of `AffineConjecture.IsSharpOn`. -/
lemma isSharpOn_iff (c : AffineConjecture α ι) (db : Finset α) (P : ι → α → ℝ) :
    c.IsSharpOn db P ↔
      IsSharpBoundingOn db c.hypothesis (P c.target) (P c.predictor) c.dir
        (affineFun c.slope c.intercept) := by exact Iff.rfl

end AffineConjecture

/-- **Touch-number sorting (`\label{subsec:filter}`, lines 377–378)**: sorts a list of candidate
conjectures in nonincreasing order of their touch numbers on `(db, P)`. -/
noncomputable def sortByTouchNumber (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) : List (AffineConjecture α ι) :=
  cs.mergeSort fun c₁ c₂ ↦ decide (c₂.touchCount db P ≤ c₁.touchCount db P)

/-- Definitional equality for `sortByTouchNumber`. -/
lemma sortByTouchNumber_def (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) :
    sortByTouchNumber db P cs =
      cs.mergeSort fun c₁ c₂ ↦ decide (c₂.touchCount db P ≤ c₁.touchCount db P) := by rfl

/-- **Theo subsumption (`\label{subsec:filter}`, lines 379–395)**: a conjecture `c` is subsumed in
a candidate list `cs` on database `db` if `cs` contains another conjecture `c'` with the exact same
inequality relation (`c'.ineqRelation = c.ineqRelation`) whose hypothesis set on `db` strictly
contains that of `c` (`c.hypothesisObjects db ⊂ c'.hypothesisObjects db`). -/
def IsTheoSubsumed (db : Finset α)
    (cs : List (AffineConjecture α ι)) (c : AffineConjecture α ι) : Prop :=
  ∃ c' ∈ cs, c'.ineqRelation = c.ineqRelation ∧ c.hypothesisObjects db ⊂ c'.hypothesisObjects db

/-- Unfolding `IsTheoSubsumed`. -/
lemma isTheoSubsumed_iff (db : Finset α)
    (cs : List (AffineConjecture α ι)) (c : AffineConjecture α ι) :
    IsTheoSubsumed db cs c ↔
      ∃ c' ∈ cs, c'.ineqRelation = c.ineqRelation ∧
        c.hypothesisObjects db ⊂ c'.hypothesisObjects db := by
  exact Iff.rfl

/-- **The Theo Heuristic (`\label{subsec:filter}`, lines 379–395)**: removes any conjecture from
`cs` whose inequality relation also appears in `cs` under a strictly more general hypothesis on
`db`. -/
noncomputable def theoFilter (db : Finset α)
    (cs : List (AffineConjecture α ι)) : List (AffineConjecture α ι) :=
  cs.filter fun c ↦ @decide (¬ IsTheoSubsumed db cs c) (Classical.propDecidable _)

/-- Definitional equality for `theoFilter`. -/
lemma theoFilter_def (db : Finset α) (cs : List (AffineConjecture α ι)) :
    theoFilter db cs =
      cs.filter fun c ↦ @decide (¬ IsTheoSubsumed db cs c) (Classical.propDecidable _) := by rfl

/-- Auxiliary step for the **Dalmatian-Static Heuristic (`\label{subsec:filter}`, lines 401–405)**:
given an accumulated set `seen` ($\mathcal{G}$) of objects already attaining equality in earlier
retained conjectures, retains conjecture `c` if and only if its equality set $\mathcal{G}_c$ is not
contained in `seen` (i.e. contains at least one new equality-attaining object), updating
`seen` to `seen ∪ c.touchObjects db P`. -/
noncomputable def dalmatianStaticAux (db : Finset α) (P : ι → α → ℝ)
    (seen : Finset α) : List (AffineConjecture α ι) → List (AffineConjecture α ι)
  | [] => []
  | c :: cs =>
      let _ := Classical.decEq α
      if c.touchObjects db P ⊆ seen then
        dalmatianStaticAux db P seen cs
      else
        c :: dalmatianStaticAux db P (seen ∪ c.touchObjects db P) cs

/-- `dalmatianStaticAux` on the empty list is `[]`. -/
@[simp]
lemma dalmatianStaticAux_nil (db : Finset α) (P : ι → α → ℝ) (seen : Finset α) :
    dalmatianStaticAux db P seen ([] : List (AffineConjecture α ι)) = [] := by rfl

/-- Recursive step equation for `dalmatianStaticAux`. -/
@[simp]
lemma dalmatianStaticAux_cons [DecidableEq α] (db : Finset α) (P : ι → α → ℝ) (seen : Finset α)
    (c : AffineConjecture α ι) (cs : List (AffineConjecture α ι)) :
    dalmatianStaticAux db P seen (c :: cs) =
      if c.touchObjects db P ⊆ seen then
        dalmatianStaticAux db P seen cs
      else
        c :: dalmatianStaticAux db P (seen ∪ c.touchObjects db P) cs := by
  by_cases h : c.touchObjects db P ⊆ seen
  · simp [dalmatianStaticAux, h]
  · simp only [dalmatianStaticAux, h, ↓reduceIte]
    congr 2
    ext x
    simp

/-- **The Dalmatian-Static Heuristic (`\label{subsec:filter}`, lines 401–405)**:
1. Let $\mathcal{G}$ be the set of objects attaining equality in Conjecture 1 in the list.
2. For $i = 2, \dots, N$, if the set $\mathcal{G}_i$ of objects attaining equality in Conjecture $i$
   contains an object not in $\mathcal{G}$, retain Conjecture $i$ and set
   $\mathcal{G} = \mathcal{G} \cup \mathcal{G}_i$; otherwise remove Conjecture $i$. -/
noncomputable def dalmatianStaticFilter (db : Finset α) (P : ι → α → ℝ) :
    List (AffineConjecture α ι) → List (AffineConjecture α ι)
  | [] => []
  | c₁ :: cs => c₁ :: dalmatianStaticAux db P (c₁.touchObjects db P) cs

/-- `dalmatianStaticFilter` on the empty list is `[]`. -/
@[simp]
lemma dalmatianStaticFilter_nil (db : Finset α) (P : ι → α → ℝ) :
    dalmatianStaticFilter db P ([] : List (AffineConjecture α ι)) = [] := by rfl

/-- Unfolding `dalmatianStaticFilter` on a nonempty list `c₁ :: cs`. -/
@[simp]
lemma dalmatianStaticFilter_cons (db : Finset α) (P : ι → α → ℝ)
    (c₁ : AffineConjecture α ι) (cs : List (AffineConjecture α ι)) :
    dalmatianStaticFilter db P (c₁ :: cs) =
      c₁ :: dalmatianStaticAux db P (c₁.touchObjects db P) cs := by rfl

/-- `dalmatianStaticFilter` on a singleton list `[c₁]` retains `[c₁]`. -/
theorem dalmatianStaticFilter_singleton (db : Finset α) (P : ι → α → ℝ)
    (c₁ : AffineConjecture α ι) :
    dalmatianStaticFilter db P [c₁] = [c₁] := by rfl

/-- The union of the equality sets of a list of conjectures. -/
noncomputable def unionTouchObjects (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) : Finset α :=
  let _ := Classical.decEq α
  cs.foldr (fun c acc ↦ c.touchObjects db P ∪ acc) ∅

/-- `unionTouchObjects` on the empty list is `∅`. -/
@[simp]
lemma unionTouchObjects_nil (db : Finset α) (P : ι → α → ℝ) :
    unionTouchObjects db P ([] : List (AffineConjecture α ι)) = ∅ := by rfl

/-- `unionTouchObjects` on `c :: cs`. -/
@[simp]
lemma unionTouchObjects_cons [DecidableEq α] (db : Finset α) (P : ι → α → ℝ)
    (c : AffineConjecture α ι) (cs : List (AffineConjecture α ι)) :
    unionTouchObjects db P (c :: cs) = c.touchObjects db P ∪ unionTouchObjects db P cs := by
  ext x
  simp [unionTouchObjects]

/-- **Full TxGraffiti Filtering Pipeline (`\label{subsec:filter}`, lines 377–410)**:
1. Sort candidate conjectures in nonincreasing order of touch number (`sortByTouchNumber`),
2. Apply the *Theo* heuristic to retain only maximal-generality hypotheses for each inequality
   relation (`theoFilter`),
3. Apply the *Dalmatian-Static* heuristic to retain only conjectures contributing novel equality
   witnesses (`dalmatianStaticFilter`). -/
noncomputable def txGraffitiFilter (db : Finset α)
    (P : ι → α → ℝ) (cs : List (AffineConjecture α ι)) : List (AffineConjecture α ι) :=
  dalmatianStaticFilter db P (theoFilter db (sortByTouchNumber db P cs))

/-- Definitional equality for `txGraffitiFilter`. -/
lemma txGraffitiFilter_def (db : Finset α) (P : ι → α → ℝ)
    (cs : List (AffineConjecture α ι)) :
    txGraffitiFilter db P cs =
      dalmatianStaticFilter db P (theoFilter db (sortByTouchNumber db P cs)) := by rfl

end FilteringDefs

end Papers.arxiv_2407_02731

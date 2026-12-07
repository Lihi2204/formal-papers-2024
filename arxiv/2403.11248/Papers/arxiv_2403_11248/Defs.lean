module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. D. Fajardo, J. Vidal-Nunez, "Lagrange
   duality on DC evenly convex optimization problems via a generalized conjugation scheme",
   arXiv:2403.11248, https://arxiv.org/abs/2403.11248. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.EvenlyConvex.Sets
public import PaperLib.Analysis.Convex.EvenlyConvex.Conjugate
public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# DC Evenly Convex Optimization Problems and Lagrange Duals

Core definitions, Section 3 duality relations, and concrete counterexamples for difference-of-convex
(DC) optimization problems with infinitely many inequality constraints on a real topological vector
space `X`:

* Primal problem `(P)`: minimize `f(x) - g(x)` (with the domain-guarded convention `f(x) - g(x) = ⊤`
  whenever `f(x) = ⊤`) over the feasible set `{x : X | ∀ t : T, h t x ≤ 0}`.
* Standard Lagrange dual `(D_L)`: maximize over finitely supported nonnegative multipliers
  `lam : T →₀ NNReal` the infimum `⨅ x : X, (primalObj f g x + lagrangeTerm h lam x)`.
* Generalized `c`-conjugate Lagrange dual `(D̄_L)`: maximize over `lam : T →₀ NNReal` the infimum
  `⨅ w, erealDomSub (cConj g w) (cConj (f + lagrangeTerm h lam) w)`.

When `g` is proper and evenly convex and `dom f ⊆ dom g`, the two Lagrange duals coincide termwise
for every multiplier `lam` and share the same optimal value, so `(D̄_L)` inherits weak duality from
`(D_L)`. Concrete real-line examples show that the evenly convex hull of an epigraph need not be an
epigraph, and that weak duality for `(D̄_L)` can fail when `g` is convex and proper yet not evenly
convex.

## Main declarations

* `feasibleSet`, `lagrangeTerm`, `primalObj`, `primalVal`, `lagrangeDualInner`,
  `lagrangeDualVal`, `cConjLagrangeInner`, `cConjLagrangeDualVal`: primal and dual problem
  formulations with defining equations and algebraic/domain lemmas.
* `IsPrimalSolvable`, `HasPrimalSolution`, `HasLagrangeWeakDuality`,
  `HasLagrangeZeroDualityGap`, `IsLagrangeDualSolvable`, `HasLagrangeStrongDuality`,
  `HasCConjLagrangeWeakDuality`, `HasCConjLagrangeZeroDualityGap`,
  `IsCConjLagrangeDualSolvable`, `HasCConjLagrangeStrongDuality`: solvability and duality
  predicates.
* `lagrangeDualVal_le_primalVal`: weak duality between `(P)` and `(D_L)`.
* `lagrangeDualInner_eq_cConjLagrangeInner`, `lagrangeDualVal_eq_cConjLagrangeDualVal`, and
  `cConjLagrangeDualVal_le_primalVal_of_isEvenlyConvexFun`: equivalence of `(D_L)` and `(D̄_L)`
  and weak duality for `(D̄_L)` under even convexity of `g`.
* `example22Fun`, `evenlyConvexHull_epigraph_example22Fun`,
  `not_exists_epigraph_eq_evenlyConvexHull_example22Fun`: proper convex real function whose
  evenly convex epigraph hull is not the epigraph of any extended-real function.
* `example31F`, `example31G`, `example31H`, `primalVal_example31`, `lagrangeDualVal_example31`,
  `cConjLagrangeDualVal_example31`, `not_hasCConjLagrangeWeakDuality_example31`: concrete witness
  with `v(D_L) = v(P) = -1 < 0 = v(D̄_L)` showing failure of weak duality without even convexity.
-/

public section

noncomputable section

open Set
open PaperLib
open scoped NNReal

namespace Papers.arxiv_2403_11248

/-! ### Private `EReal` helpers -/

section PrivateERealHelpers

private lemma le_coe_sub_comm {r : ℝ} {a b : EReal} :
    a ≤ (r : EReal) - b ↔ b ≤ (r : EReal) - a := by
  induction a <;> induction b <;>
    simp [← EReal.coe_sub, le_sub_iff_add_le, add_comm]

private lemma coe_sub_iSup {ι : Sort*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) - ⨆ i, f i = ⨅ i, ((r : EReal) - f i) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.sub_le_sub le_rfl (le_iSup f i)) ?_
  rw [le_coe_sub_comm]
  exact iSup_le fun i ↦ le_coe_sub_comm.1 (iInf_le (fun j ↦ (r : EReal) - f j) i)

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma eq_top_of_forall_coe_le {a : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ a) : a = ⊤ := by
  induction a with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe s => exact absurd (EReal.coe_le_coe_iff.1 (h (s + 1))) (by linarith)
  | top => rfl

end PrivateERealHelpers

/-! ### 1. Core primal and Lagrange dual definitions -/

section PrimalAndLagrangeDefs

variable {X T : Type*}

/-- The feasible set `{x : X | ∀ t : T, h t x ≤ 0}` determined by inequality constraints `h`. -/
@[expose]
def feasibleSet (h : T → X → EReal) : Set X :=
  {x | ∀ t, h t x ≤ 0}

/-- Defining set-comprehension formula for `feasibleSet`. -/
theorem feasibleSet_def (h : T → X → EReal) : feasibleSet h = {x | ∀ t, h t x ≤ 0} :=
  rfl

/-- Membership characterization of `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {h : T → X → EReal} {x : X} :
    x ∈ feasibleSet h ↔ ∀ t, h t x ≤ 0 :=
  Iff.rfl

/-- The finite-support Lagrange multiplier term `∑ t ∈ lam.support, (lam t : EReal) * h t x`. -/
@[expose]
def lagrangeTerm (h : T → X → EReal) (lam : T →₀ NNReal) (x : X) : EReal :=
  lam.sum fun t c ↦ ((c : ℝ) : EReal) * h t x

/-- Defining formula of `lagrangeTerm`. -/
theorem lagrangeTerm_def (h : T → X → EReal) (lam : T →₀ NNReal) (x : X) :
    lagrangeTerm h lam x = lam.sum fun t c ↦ ((c : ℝ) : EReal) * h t x :=
  rfl

/-- With the zero multiplier, the Lagrange penalty term vanishes everywhere. -/
@[simp]
theorem lagrangeTerm_zero (h : T → X → EReal) (x : X) :
    lagrangeTerm h 0 x = 0 := by
  simp [lagrangeTerm_def]

/-- Evaluation of `lagrangeTerm` on a single-point multiplier `Finsupp.single t c`. -/
theorem lagrangeTerm_single (h : T → X → EReal) (t : T) (c : NNReal) (x : X) :
    lagrangeTerm h (Finsupp.single t c) x = ((c : ℝ) : EReal) * h t x := by
  rw [lagrangeTerm_def, Finsupp.sum_single_index (by simp)]

/-- When no constraint takes the value `⊥`, `lagrangeTerm h lam x` never takes the value `⊥`. -/
theorem lagrangeTerm_ne_bot {h : T → X → EReal} (hh_bot : ∀ t x, h t x ≠ ⊥)
    (lam : T →₀ NNReal) (x : X) : lagrangeTerm h lam x ≠ ⊥ := by
  rw [lagrangeTerm_def, Finsupp.sum]
  refine Finset.sum_induction (fun t ↦ ((lam t : ℝ) : EReal) * h t x) (· ≠ ⊥)
    (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) fun t _ ↦ ?_
  exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hh_bot t x),
    .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))⟩

/-- At every feasible point `x ∈ feasibleSet h`, `lagrangeTerm h lam x ≤ 0`. -/
theorem lagrangeTerm_nonpos_of_mem_feasibleSet {h : T → X → EReal} {x : X}
    (hx : x ∈ feasibleSet h) (lam : T →₀ NNReal) : lagrangeTerm h lam x ≤ 0 := by
  rw [lagrangeTerm_def, Finsupp.sum]
  refine Finset.sum_nonpos fun t _ ↦ ?_
  calc ((lam t : ℝ) : EReal) * h t x
      ≤ ((lam t : ℝ) : EReal) * 0 :=
        mul_le_mul_of_nonneg_left (mem_feasibleSet_iff.1 hx t)
          (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
    _ = 0 := mul_zero _

/-- Assuming constraints avoid `⊥`, `lagrangeTerm h lam x ≠ ⊤` iff every active constraint in
`lam.support` is finite (`≠ ⊤`) at `x`. -/
theorem lagrangeTerm_ne_top_iff {h : T → X → EReal} (hh_bot : ∀ t x, h t x ≠ ⊥)
    (lam : T →₀ NNReal) (x : X) :
    lagrangeTerm h lam x ≠ ⊤ ↔ ∀ t ∈ lam.support, h t x ≠ ⊤ := by
  classical
  rw [lagrangeTerm_def, Finsupp.sum]
  constructor
  · intro hnt t ht htop
    apply hnt
    have hpos : (0 : ℝ) < (lam t : ℝ) :=
      NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ht))
    have hterm_top : ((lam t : ℝ) : EReal) * h t x = ⊤ := by
      rw [htop, EReal.coe_mul_top_of_pos hpos]
    have hrest_bot : (∑ s ∈ lam.support.erase t, ((lam s : ℝ) : EReal) * h s x) ≠ ⊥ := by
      refine Finset.sum_induction (fun s ↦ ((lam s : ℝ) : EReal) * h s x) (· ≠ ⊥)
        (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) fun s _ ↦ ?_
      exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hh_bot s x),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))⟩
    rw [← Finset.add_sum_erase lam.support _ ht, hterm_top, EReal.top_add_of_ne_bot hrest_bot]
  · intro hnt
    refine Finset.sum_induction (fun t ↦ ((lam t : ℝ) : EReal) * h t x) (· ≠ ⊤)
      (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp) fun t ht ↦ ?_
    exact (EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hh_bot t x),
      .inl (EReal.coe_ne_top _), .inr (hnt t ht)⟩

/-- Domain-guarded DC objective `(f - g)(x)` evaluating to `⊤` whenever `f x = ⊤` and to
`f x - g x` otherwise. -/
@[expose]
def primalObj (f g : X → EReal) (x : X) : EReal :=
  VariationalAnalysis.erealDomSub (f x) (g x)

/-- Defining formula of `primalObj`. -/
theorem primalObj_def (f g : X → EReal) (x : X) :
    primalObj f g x = VariationalAnalysis.erealDomSub (f x) (g x) :=
  rfl

/-- When `f x ≠ ⊤`, `primalObj f g x` reduces to `f x - g x`. -/
theorem primalObj_of_ne_top {f g : X → EReal} {x : X} (hx : f x ≠ ⊤) :
    primalObj f g x = f x - g x :=
  VariationalAnalysis.erealDomSub_of_ne_top hx (g x)

/-- Outside the effective domain of `f`, `primalObj f g x = ⊤`. -/
theorem primalObj_eq_top_of_eq_top {f g : X → EReal} {x : X} (hx : f x = ⊤) :
    primalObj f g x = ⊤ := by
  simp [primalObj_def, hx]

/-- If `f x ≠ ⊥` and `f x ≠ ⊤ → g x ≠ ⊤`, then `primalObj f g x ≠ ⊥`. -/
theorem primalObj_ne_bot {f g : X → EReal} {x : X} (hf : f x ≠ ⊥)
    (hdom : f x ≠ ⊤ → g x ≠ ⊤) : primalObj f g x ≠ ⊥ := by
  rcases eq_or_ne (f x) ⊤ with htop | hntop
  · rw [primalObj_eq_top_of_eq_top htop]
    exact top_ne_bot
  · rw [primalObj_of_ne_top hntop, sub_eq_add_neg, ne_eq, EReal.add_eq_bot_iff]
    rintro (h | h)
    · exact hf h
    · exact hdom hntop (EReal.neg_eq_bot_iff.1 h)

/-- Optimal value `v(P) = ⨅ x, (primalObj f g x + erealIndicator (feasibleSet h) x)` of the
primal DC optimization problem. -/
@[expose]
def primalVal (f g : X → EReal) (h : T → X → EReal) : EReal :=
  ⨅ x, (primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)

/-- Defining formula of `primalVal`. -/
theorem primalVal_def (f g : X → EReal) (h : T → X → EReal) :
    primalVal f g h = ⨅ x, (primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) :=
  rfl

/-- Any feasible point `x ∈ feasibleSet h` provides an upper bound `primalVal f g h ≤
primalObj f g x`. -/
theorem primalVal_le (f g : X → EReal) (h : T → X → EReal) {x : X}
    (hx : x ∈ feasibleSet h) : primalVal f g h ≤ primalObj f g x := by
  rw [primalVal_def]
  exact (iInf_le (fun z ↦ primalObj f g z + TauCeti.erealIndicator (feasibleSet h) z) x).trans_eq
    (by simp [hx])

/-- Under `∀ x, f x ≠ ⊥` and `∀ x, f x ≠ ⊤ → g x ≠ ⊤`, `primalVal f g h` coincides with the
constrained infimum over `feasibleSet h`. -/
theorem primalVal_eq_iInf_feasibleSet {f g : X → EReal} (h : T → X → EReal)
    (hf_bot : ∀ x, f x ≠ ⊥) (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) :
    primalVal f g h = ⨅ x ∈ feasibleSet h, primalObj f g x := by
  rw [primalVal_def]
  refine iInf_congr fun x ↦ ?_
  by_cases hx : x ∈ feasibleSet h
  · simp [hx]
  · simp [hx, EReal.add_top_of_ne_bot (primalObj_ne_bot (hf_bot x) (hdom x))]

/-- Inner infimum `⨅ x, (primalObj f g x + lagrangeTerm h lam x)` of the standard Lagrange dual at
multiplier `lam : T →₀ NNReal`. -/
@[expose]
def lagrangeDualInner (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal) : EReal :=
  ⨅ x, (primalObj f g x + lagrangeTerm h lam x)

/-- Defining formula of `lagrangeDualInner`. -/
theorem lagrangeDualInner_def (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal) :
    lagrangeDualInner f g h lam = ⨅ x, (primalObj f g x + lagrangeTerm h lam x) :=
  rfl

/-- Every primal point `x : X` bounds `lagrangeDualInner f g h lam` from above. -/
theorem lagrangeDualInner_le (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal) (x : X) :
    lagrangeDualInner f g h lam ≤ primalObj f g x + lagrangeTerm h lam x :=
  iInf_le (fun z ↦ primalObj f g z + lagrangeTerm h lam z) x

/-- Optimal value `v(D_L) = ⨆ lam : T →₀ NNReal, lagrangeDualInner f g h lam` of the standard
Lagrange dual problem. -/
@[expose]
def lagrangeDualVal (f g : X → EReal) (h : T → X → EReal) : EReal :=
  ⨆ lam : T →₀ NNReal, lagrangeDualInner f g h lam

/-- Defining formula of `lagrangeDualVal`. -/
theorem lagrangeDualVal_def (f g : X → EReal) (h : T → X → EReal) :
    lagrangeDualVal f g h = ⨆ lam : T →₀ NNReal, lagrangeDualInner f g h lam :=
  rfl

/-- Every multiplier `lam : T →₀ NNReal` bounds `lagrangeDualVal f g h` from below. -/
theorem le_lagrangeDualVal (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal) :
    lagrangeDualInner f g h lam ≤ lagrangeDualVal f g h :=
  le_iSup (lagrangeDualInner f g h) lam

/-- Upper-bound characterization of `lagrangeDualVal`. -/
theorem lagrangeDualVal_le_iff {f g : X → EReal} {h : T → X → EReal} {a : EReal} :
    lagrangeDualVal f g h ≤ a ↔ ∀ lam : T →₀ NNReal, lagrangeDualInner f g h lam ≤ a :=
  iSup_le_iff

/-- `x₀ : X` solves the primal DC problem `(P)` when `x₀ ∈ feasibleSet h` and
`primalObj f g x₀ = primalVal f g h`. -/
@[expose]
def IsPrimalSolvable (f g : X → EReal) (h : T → X → EReal) (x₀ : X) : Prop :=
  x₀ ∈ feasibleSet h ∧ primalObj f g x₀ = primalVal f g h

/-- Defining characterization of `IsPrimalSolvable`. -/
theorem isPrimalSolvable_def (f g : X → EReal) (h : T → X → EReal) (x₀ : X) :
    IsPrimalSolvable f g h x₀ ↔ x₀ ∈ feasibleSet h ∧ primalObj f g x₀ = primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `IsPrimalSolvable`. -/
@[simp, grind =]
theorem isPrimalSolvable_iff {f g : X → EReal} {h : T → X → EReal} {x₀ : X} :
    IsPrimalSolvable f g h x₀ ↔ x₀ ∈ feasibleSet h ∧ primalObj f g x₀ = primalVal f g h :=
  Iff.rfl

/-- The primal DC problem `(P)` is solvable when some `x₀ : X` satisfies `IsPrimalSolvable`. -/
@[expose]
def HasPrimalSolution (f g : X → EReal) (h : T → X → EReal) : Prop :=
  ∃ x₀, IsPrimalSolvable f g h x₀

/-- Defining characterization of `HasPrimalSolution`. -/
theorem hasPrimalSolution_def (f g : X → EReal) (h : T → X → EReal) :
    HasPrimalSolution f g h ↔ ∃ x₀, IsPrimalSolvable f g h x₀ :=
  Iff.rfl

/-- Simp characterization of `HasPrimalSolution`. -/
@[simp, grind =]
theorem hasPrimalSolution_iff {f g : X → EReal} {h : T → X → EReal} :
    HasPrimalSolution f g h ↔ ∃ x₀, IsPrimalSolvable f g h x₀ :=
  Iff.rfl

/-- Weak duality holds for `(P)–(D_L)` when `lagrangeDualVal f g h ≤ primalVal f g h`. -/
@[expose]
def HasLagrangeWeakDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  lagrangeDualVal f g h ≤ primalVal f g h

/-- Defining characterization of `HasLagrangeWeakDuality`. -/
theorem hasLagrangeWeakDuality_def (f g : X → EReal) (h : T → X → EReal) :
    HasLagrangeWeakDuality f g h ↔ lagrangeDualVal f g h ≤ primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `HasLagrangeWeakDuality`. -/
@[simp, grind =]
theorem hasLagrangeWeakDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasLagrangeWeakDuality f g h ↔ lagrangeDualVal f g h ≤ primalVal f g h :=
  Iff.rfl

/-- Zero duality gap holds for `(P)–(D_L)` when `lagrangeDualVal f g h = primalVal f g h`. -/
@[expose]
def HasLagrangeZeroDualityGap (f g : X → EReal) (h : T → X → EReal) : Prop :=
  lagrangeDualVal f g h = primalVal f g h

/-- Defining characterization of `HasLagrangeZeroDualityGap`. -/
theorem hasLagrangeZeroDualityGap_def (f g : X → EReal) (h : T → X → EReal) :
    HasLagrangeZeroDualityGap f g h ↔ lagrangeDualVal f g h = primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `HasLagrangeZeroDualityGap`. -/
@[simp, grind =]
theorem hasLagrangeZeroDualityGap_iff {f g : X → EReal} {h : T → X → EReal} :
    HasLagrangeZeroDualityGap f g h ↔ lagrangeDualVal f g h = primalVal f g h :=
  Iff.rfl

/-- The standard Lagrange dual `(D_L)` is solvable when some multiplier attains
`lagrangeDualVal f g h`. -/
@[expose]
def IsLagrangeDualSolvable (f g : X → EReal) (h : T → X → EReal) : Prop :=
  ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = lagrangeDualVal f g h

/-- Defining characterization of `IsLagrangeDualSolvable`. -/
theorem isLagrangeDualSolvable_def (f g : X → EReal) (h : T → X → EReal) :
    IsLagrangeDualSolvable f g h ↔
      ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = lagrangeDualVal f g h :=
  Iff.rfl

/-- Simp characterization of `IsLagrangeDualSolvable`. -/
@[simp, grind =]
theorem isLagrangeDualSolvable_iff {f g : X → EReal} {h : T → X → EReal} :
    IsLagrangeDualSolvable f g h ↔
      ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = lagrangeDualVal f g h :=
  Iff.rfl

/-- Strong duality holds for `(P)–(D_L)` when there is zero duality gap and `(D_L)` is
solvable. -/
@[expose]
def HasLagrangeStrongDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  lagrangeDualVal f g h = primalVal f g h ∧
    ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = primalVal f g h

/-- Defining characterization of `HasLagrangeStrongDuality`. -/
theorem hasLagrangeStrongDuality_def (f g : X → EReal) (h : T → X → EReal) :
    HasLagrangeStrongDuality f g h ↔
      lagrangeDualVal f g h = primalVal f g h ∧
        ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `HasLagrangeStrongDuality`. -/
@[simp, grind =]
theorem hasLagrangeStrongDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasLagrangeStrongDuality f g h ↔
      lagrangeDualVal f g h = primalVal f g h ∧
        ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = primalVal f g h :=
  Iff.rfl

/-- Strong duality for `(P)–(D_L)` implies zero duality gap. -/
theorem HasLagrangeStrongDuality.hasZeroDualityGap {f g : X → EReal} {h : T → X → EReal}
    (hsd : HasLagrangeStrongDuality f g h) : HasLagrangeZeroDualityGap f g h :=
  hsd.1

/-- Zero duality gap for `(P)–(D_L)` implies weak duality. -/
theorem HasLagrangeZeroDualityGap.hasWeakDuality {f g : X → EReal} {h : T → X → EReal}
    (hzg : HasLagrangeZeroDualityGap f g h) : HasLagrangeWeakDuality f g h :=
  le_of_eq hzg

/-- Strong duality for `(P)–(D_L)` implies weak duality. -/
theorem HasLagrangeStrongDuality.hasWeakDuality {f g : X → EReal} {h : T → X → EReal}
    (hsd : HasLagrangeStrongDuality f g h) : HasLagrangeWeakDuality f g h :=
  hsd.hasZeroDualityGap.hasWeakDuality

/-- Strong duality for `(P)–(D_L)` implies dual solvability. -/
theorem HasLagrangeStrongDuality.isDualSolvable {f g : X → EReal} {h : T → X → EReal}
    (hsd : HasLagrangeStrongDuality f g h) : IsLagrangeDualSolvable f g h :=
  let ⟨lam, hlam⟩ := hsd.2; ⟨lam, hlam.trans hsd.1.symm⟩

/-- Strong duality for `(P)–(D_L)` holds iff zero duality gap and dual solvability both hold. -/
theorem hasLagrangeStrongDuality_iff_zeroDualityGap_and_dualSolvable
    {f g : X → EReal} {h : T → X → EReal} :
    HasLagrangeStrongDuality f g h ↔
      HasLagrangeZeroDualityGap f g h ∧ IsLagrangeDualSolvable f g h :=
  ⟨fun hsd ↦ ⟨hsd.hasZeroDualityGap, hsd.isDualSolvable⟩,
   fun ⟨hzg, lam, hlam⟩ ↦ ⟨hzg, lam, hlam.trans hzg⟩⟩

/-- Under weak duality for `(P)–(D_L)`, attainment of `primalVal f g h` by a multiplier implies
strong duality. -/
theorem HasLagrangeStrongDuality.of_exists_eq_of_weakDuality {f g : X → EReal} {h : T → X → EReal}
    (hwd : HasLagrangeWeakDuality f g h)
    (hex : ∃ lam : T →₀ NNReal, lagrangeDualInner f g h lam = primalVal f g h) :
    HasLagrangeStrongDuality f g h := by
  obtain ⟨lam, hlam⟩ := hex
  exact ⟨le_antisymm hwd (hlam ▸ le_lagrangeDualVal f g h lam), lam, hlam⟩

end PrimalAndLagrangeDefs

section CConjLagrangeDefs

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- Inner infimum of the `c`-conjugate Lagrange dual at multiplier `lam : T →₀ NNReal`:
`⨅ w, erealDomSub (cConj g w) (cConj (f + lagrangeTerm h lam) w)`. -/
@[expose]
def cConjLagrangeInner (f g : X → EReal) (h : T → X → EReal)
    (lam : T →₀ NNReal) : EReal :=
  ⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ,
    VariationalAnalysis.erealDomSub (EvenlyConvex.cConj g w)
      (EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x) w)

/-- Defining formula of `cConjLagrangeInner`. -/
theorem cConjLagrangeInner_def (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal) :
    cConjLagrangeInner f g h lam =
      ⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ,
        VariationalAnalysis.erealDomSub (EvenlyConvex.cConj g w)
          (EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x) w) :=
  rfl

/-- Every dual parameter `w` bounds `cConjLagrangeInner f g h lam` from above. -/
theorem cConjLagrangeInner_le (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) :
    cConjLagrangeInner f g h lam ≤
      VariationalAnalysis.erealDomSub (EvenlyConvex.cConj g w)
        (EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x) w) :=
  iInf_le _ w

/-- Restricted to `dom (cConj g) = {w | EvenlyConvex.cConj g w ≠ ⊤}`, `cConjLagrangeInner`
reduces to the infimum of ordinary `EReal` differences
`cConj g w - cConj (f + lagrangeTerm h lam) w`. -/
theorem cConjLagrangeInner_eq_iInf_dom (f g : X → EReal) (h : T → X → EReal)
    (lam : T →₀ NNReal) :
    cConjLagrangeInner f g h lam =
      ⨅ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
        (EvenlyConvex.cConj g w - EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x) w) := by
  rw [cConjLagrangeInner_def]
  refine iInf_congr fun w ↦ ?_
  by_cases hw : EvenlyConvex.cConj g w = ⊤
  · simp [hw]
  · simp [hw, VariationalAnalysis.erealDomSub_of_ne_top hw]

/-- Optimal value `v(D̄_L) = ⨆ lam : T →₀ NNReal, cConjLagrangeInner f g h lam` of the
`c`-conjugate Lagrange dual problem. -/
@[expose]
def cConjLagrangeDualVal (f g : X → EReal) (h : T → X → EReal) : EReal :=
  ⨆ lam : T →₀ NNReal, cConjLagrangeInner f g h lam

/-- Defining formula of `cConjLagrangeDualVal`. -/
theorem cConjLagrangeDualVal_def (f g : X → EReal) (h : T → X → EReal) :
    cConjLagrangeDualVal f g h = ⨆ lam : T →₀ NNReal, cConjLagrangeInner f g h lam :=
  rfl

/-- Every multiplier `lam : T →₀ NNReal` bounds `cConjLagrangeDualVal f g h` from below. -/
theorem le_cConjLagrangeDualVal (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal) :
    cConjLagrangeInner f g h lam ≤ cConjLagrangeDualVal f g h :=
  le_iSup (cConjLagrangeInner f g h) lam

/-- Upper-bound characterization of `cConjLagrangeDualVal`. -/
theorem cConjLagrangeDualVal_le_iff {f g : X → EReal} {h : T → X → EReal} {a : EReal} :
    cConjLagrangeDualVal f g h ≤ a ↔ ∀ lam : T →₀ NNReal, cConjLagrangeInner f g h lam ≤ a :=
  iSup_le_iff

/-- Weak duality holds for `(P)–(D̄_L)` when `cConjLagrangeDualVal f g h ≤ primalVal f g h`. -/
@[expose]
def HasCConjLagrangeWeakDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  cConjLagrangeDualVal f g h ≤ primalVal f g h

/-- Defining characterization of `HasCConjLagrangeWeakDuality`. -/
theorem hasCConjLagrangeWeakDuality_def (f g : X → EReal) (h : T → X → EReal) :
    HasCConjLagrangeWeakDuality f g h ↔ cConjLagrangeDualVal f g h ≤ primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `HasCConjLagrangeWeakDuality`. -/
@[simp, grind =]
theorem hasCConjLagrangeWeakDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasCConjLagrangeWeakDuality f g h ↔ cConjLagrangeDualVal f g h ≤ primalVal f g h :=
  Iff.rfl

/-- Zero duality gap holds for `(P)–(D̄_L)` when `cConjLagrangeDualVal f g h = primalVal f g h`. -/
@[expose]
def HasCConjLagrangeZeroDualityGap (f g : X → EReal) (h : T → X → EReal) : Prop :=
  cConjLagrangeDualVal f g h = primalVal f g h

/-- Defining characterization of `HasCConjLagrangeZeroDualityGap`. -/
theorem hasCConjLagrangeZeroDualityGap_def (f g : X → EReal) (h : T → X → EReal) :
    HasCConjLagrangeZeroDualityGap f g h ↔ cConjLagrangeDualVal f g h = primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `HasCConjLagrangeZeroDualityGap`. -/
@[simp, grind =]
theorem hasCConjLagrangeZeroDualityGap_iff {f g : X → EReal} {h : T → X → EReal} :
    HasCConjLagrangeZeroDualityGap f g h ↔ cConjLagrangeDualVal f g h = primalVal f g h :=
  Iff.rfl

/-- The `c`-conjugate Lagrange dual `(D̄_L)` is solvable when some multiplier attains
`cConjLagrangeDualVal f g h`. -/
@[expose]
def IsCConjLagrangeDualSolvable (f g : X → EReal) (h : T → X → EReal) : Prop :=
  ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = cConjLagrangeDualVal f g h

/-- Defining characterization of `IsCConjLagrangeDualSolvable`. -/
theorem isCConjLagrangeDualSolvable_def (f g : X → EReal) (h : T → X → EReal) :
    IsCConjLagrangeDualSolvable f g h ↔
      ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = cConjLagrangeDualVal f g h :=
  Iff.rfl

/-- Simp characterization of `IsCConjLagrangeDualSolvable`. -/
@[simp, grind =]
theorem isCConjLagrangeDualSolvable_iff {f g : X → EReal} {h : T → X → EReal} :
    IsCConjLagrangeDualSolvable f g h ↔
      ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = cConjLagrangeDualVal f g h :=
  Iff.rfl

/-- Strong duality holds for `(P)–(D̄_L)` when there is zero duality gap and `(D̄_L)` is
solvable. -/
@[expose]
def HasCConjLagrangeStrongDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  cConjLagrangeDualVal f g h = primalVal f g h ∧
    ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = primalVal f g h

/-- Defining characterization of `HasCConjLagrangeStrongDuality`. -/
theorem hasCConjLagrangeStrongDuality_def (f g : X → EReal) (h : T → X → EReal) :
    HasCConjLagrangeStrongDuality f g h ↔
      cConjLagrangeDualVal f g h = primalVal f g h ∧
        ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = primalVal f g h :=
  Iff.rfl

/-- Simp characterization of `HasCConjLagrangeStrongDuality`. -/
@[simp, grind =]
theorem hasCConjLagrangeStrongDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasCConjLagrangeStrongDuality f g h ↔
      cConjLagrangeDualVal f g h = primalVal f g h ∧
        ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = primalVal f g h :=
  Iff.rfl

/-- Strong duality for `(P)–(D̄_L)` implies zero duality gap. -/
theorem HasCConjLagrangeStrongDuality.hasZeroDualityGap {f g : X → EReal} {h : T → X → EReal}
    (hsd : HasCConjLagrangeStrongDuality f g h) : HasCConjLagrangeZeroDualityGap f g h :=
  hsd.1

/-- Zero duality gap for `(P)–(D̄_L)` implies weak duality. -/
theorem HasCConjLagrangeZeroDualityGap.hasWeakDuality {f g : X → EReal} {h : T → X → EReal}
    (hzg : HasCConjLagrangeZeroDualityGap f g h) : HasCConjLagrangeWeakDuality f g h :=
  le_of_eq hzg

/-- Strong duality for `(P)–(D̄_L)` implies weak duality. -/
theorem HasCConjLagrangeStrongDuality.hasWeakDuality {f g : X → EReal} {h : T → X → EReal}
    (hsd : HasCConjLagrangeStrongDuality f g h) : HasCConjLagrangeWeakDuality f g h :=
  hsd.hasZeroDualityGap.hasWeakDuality

/-- Strong duality for `(P)–(D̄_L)` implies dual solvability. -/
theorem HasCConjLagrangeStrongDuality.isDualSolvable {f g : X → EReal} {h : T → X → EReal}
    (hsd : HasCConjLagrangeStrongDuality f g h) : IsCConjLagrangeDualSolvable f g h :=
  let ⟨lam, hlam⟩ := hsd.2; ⟨lam, hlam.trans hsd.1.symm⟩

/-- Strong duality for `(P)–(D̄_L)` holds iff zero duality gap and dual solvability both hold. -/
theorem hasCConjLagrangeStrongDuality_iff_zeroDualityGap_and_dualSolvable
    {f g : X → EReal} {h : T → X → EReal} :
    HasCConjLagrangeStrongDuality f g h ↔
      HasCConjLagrangeZeroDualityGap f g h ∧ IsCConjLagrangeDualSolvable f g h :=
  ⟨fun hsd ↦ ⟨hsd.hasZeroDualityGap, hsd.isDualSolvable⟩,
   fun ⟨hzg, lam, hlam⟩ ↦ ⟨hzg, lam, hlam.trans hzg⟩⟩

/-- Under weak duality for `(P)–(D̄_L)`, attainment of `primalVal f g h` by a multiplier implies
strong duality. -/
theorem HasCConjLagrangeStrongDuality.of_exists_eq_of_weakDuality {f g : X → EReal}
    {h : T → X → EReal} (hwd : HasCConjLagrangeWeakDuality f g h)
    (hex : ∃ lam : T →₀ NNReal, cConjLagrangeInner f g h lam = primalVal f g h) :
    HasCConjLagrangeStrongDuality f g h := by
  obtain ⟨lam, hlam⟩ := hex
  exact ⟨le_antisymm hwd (hlam ▸ le_cConjLagrangeDualVal f g h lam), lam, hlam⟩

end CConjLagrangeDefs

/-! ### 2. Weak duality and dual equivalence under even convexity -/

section Section3Theorems

variable {X T : Type*}

/-- **Weak duality for the standard Lagrange dual `(D_L)`**: unconditionally,
`lagrangeDualVal f g h ≤ primalVal f g h`. -/
theorem lagrangeDualVal_le_primalVal (f g : X → EReal) (h : T → X → EReal) :
    lagrangeDualVal f g h ≤ primalVal f g h := by
  refine lagrangeDualVal_le_iff.2 fun lam ↦ le_iInf fun x ↦ ?_
  refine (lagrangeDualInner_le f g h lam x).trans ?_
  by_cases hx : x ∈ feasibleSet h
  · rw [TauCeti.erealIndicator_of_mem hx]
    exact add_le_add le_rfl (lagrangeTerm_nonpos_of_mem_feasibleSet hx lam)
  · rw [TauCeti.erealIndicator_of_notMem hx]
    rcases eq_or_ne (primalObj f g x) ⊥ with hbot | hnbot
    · rw [hbot, EReal.bot_add, EReal.bot_add]
    · rw [EReal.add_top_of_ne_bot hnbot]
      exact le_top

private lemma primalObj_add_lagrangeTerm_eq_erealDomSub {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (lam : T →₀ NNReal) (x : X) :
    primalObj f g x + lagrangeTerm h lam x =
      VariationalAnalysis.erealDomSub (f x + lagrangeTerm h lam x) (g x) := by
  have hL_bot : lagrangeTerm h lam x ≠ ⊥ := lagrangeTerm_ne_bot hh_bot lam x
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [primalObj_eq_top_of_eq_top hfx, hfx, EReal.top_add_of_ne_bot hL_bot,
      VariationalAnalysis.erealDomSub_top_left]
  · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
    obtain ⟨s, hs⟩ := eq_coe_of_ne_top_ne_bot (hdom x hfx) (hg_bot x)
    rcases eq_or_ne (lagrangeTerm h lam x) ⊤ with hL | hL
    · rw [primalObj_of_ne_top hfx, hr, hs, ← EReal.coe_sub, hL,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), VariationalAnalysis.erealDomSub_top_left]
    · obtain ⟨l, hl⟩ := eq_coe_of_ne_top_ne_bot hL hL_bot
      rw [primalObj_of_ne_top hfx, hr, hs, hl, ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_add, VariationalAnalysis.erealDomSub_coe_coe]
      congr 1
      ring

variable [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

private lemma erealDomSub_coupling_comm {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (lam : T →₀ NNReal) (x : X)
    {w : StrongDual ℝ X × StrongDual ℝ X × ℝ} (hw : EvenlyConvex.cConj g w ≠ ⊤) :
    EvenlyConvex.cConj g w - (EvenlyConvex.cCoupling x w - (f x + lagrangeTerm h lam x)) =
      VariationalAnalysis.erealDomSub (f x + lagrangeTerm h lam x)
        (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w) := by
  let F : EReal := f x + lagrangeTerm h lam x
  have hF_bot : F ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hf_bot x, lagrangeTerm_ne_bot hh_bot lam x⟩
  obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
    (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top w)
  rcases eq_or_ne F ⊤ with hF | hF
  · change EvenlyConvex.cConj g w - (EvenlyConvex.cCoupling x w - F) =
      VariationalAnalysis.erealDomSub F (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w)
    rw [hF, EReal.sub_top, VariationalAnalysis.erealDomSub_top_left, ha,
      EReal.sub_bot (EReal.coe_ne_bot a)]
  · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hF hF_bot
    have hfx : f x ≠ ⊤ := fun htop ↦
      hF (by dsimp only [F]; rw [htop, EReal.top_add_of_ne_bot (lagrangeTerm_ne_bot hh_bot lam x)])
    have hgx : g x ≠ ⊤ := hdom x hfx
    have hsub : {z : X | g z ≠ ⊤} ⊆ {z : X | w.2.1 z < w.2.2} := by
      by_contra hnot
      exact hw (EvenlyConvex.cConj_eq_top_of_not_subset hnot)
    have hcw : EvenlyConvex.cCoupling x w = (w.1 x : EReal) :=
      EvenlyConvex.cCoupling_of_lt (hsub hgx)
    change EvenlyConvex.cConj g w - (EvenlyConvex.cCoupling x w - F) =
      VariationalAnalysis.erealDomSub F (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w)
    rw [ha, hcw, hr, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
      VariationalAnalysis.erealDomSub_coe_coe, EReal.coe_eq_coe_iff]
    ring

/-- **Inner-infimum equivalence between `(D_L)` and `(D̄_L)`**: whenever `f` and `h` avoid `⊥`,
`g` is proper and evenly convex, and `dom f ⊆ dom g`, `lagrangeDualInner f g h lam =
cConjLagrangeInner f g h lam` for every `lam : T →₀ NNReal`. -/
theorem lagrangeDualInner_eq_cConjLagrangeInner {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g)
    (lam : T →₀ NNReal) :
    lagrangeDualInner f g h lam = cConjLagrangeInner f g h lam := by
  let F : X → EReal := fun x ↦ f x + lagrangeTerm h lam x
  have hF_bot : ∀ x, F x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨hf_bot x, lagrangeTerm_ne_bot hh_bot lam x⟩
  have hrhs_iInf : cConjLagrangeInner f g h lam =
      ⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ,
        ⨅ (_ : EvenlyConvex.cConj g w ≠ ⊤), ⨅ x : X,
          VariationalAnalysis.erealDomSub (F x)
            (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w) := by
    rw [cConjLagrangeInner_eq_iInf_dom]
    refine iInf_congr fun w ↦ iInf_congr fun hw ↦ ?_
    obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
      (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top w)
    calc EvenlyConvex.cConj g w - EvenlyConvex.cConj F w
        = (a : EReal) - ⨆ x : X, (EvenlyConvex.cCoupling x w - F x) := by
          rw [ha, EvenlyConvex.cConj_apply]
      _ = ⨅ x : X, ((a : EReal) - (EvenlyConvex.cCoupling x w - F x)) := coe_sub_iSup a _
      _ = ⨅ x : X, VariationalAnalysis.erealDomSub (F x)
            (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w) := by
          refine iInf_congr fun x ↦ ?_
          rw [← ha]
          exact erealDomSub_coupling_comm hf_bot hg_prop hh_bot hdom lam x hw
  have hlhs_iInf : lagrangeDualInner f g h lam =
      ⨅ x : X, ⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ,
        ⨅ (_ : EvenlyConvex.cConj g w ≠ ⊤),
          VariationalAnalysis.erealDomSub (F x)
            (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w) := by
    rw [lagrangeDualInner_def]
    refine iInf_congr fun x ↦ ?_
    rw [primalObj_add_lagrangeTerm_eq_erealDomSub hf_bot hg_prop.ne_bot hh_bot hdom lam x]
    change VariationalAnalysis.erealDomSub (F x) (g x) = _
    rcases eq_or_ne (F x) ⊤ with hFx | hFx
    · simp [hFx]
    · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hFx (hF_bot x)
      rw [hr, VariationalAnalysis.erealDomSub_coe_left]
      have hsub_iInf : (⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ,
          ⨅ (_ : EvenlyConvex.cConj g w ≠ ⊤),
            VariationalAnalysis.erealDomSub (r : EReal)
              (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w)) =
          ⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ,
            ⨅ (_ : EvenlyConvex.cConj g w ≠ ⊤),
              ((r : EReal) - (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w)) := by
        simp only [VariationalAnalysis.erealDomSub_coe_left]
      rw [hsub_iInf]
      have hswap : (⨅ w : StrongDual ℝ X × StrongDual ℝ X × ℝ, ⨅ (_ : EvenlyConvex.cConj g w ≠ ⊤),
          ((r : EReal) - (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w))) =
          (r : EReal) - ⨆ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
            (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w) := by
        rw [coe_sub_iSup]
        refine iInf_congr fun w ↦ ?_
        rw [coe_sub_iSup]
        rfl
      rw [hswap, ← EvenlyConvex.cPrimeConj_cConj_eq_iSup_dom hg_prop.exists_ne_top x,
        hg_ec.cPrimeConj_cConj_eq hg_prop.ne_bot]
  rw [hlhs_iInf, hrhs_iInf, iInf_comm]
  refine iInf_congr fun w ↦ ?_
  rw [iInf_comm]

/-- **Dual value equivalence between `(D_L)` and `(D̄_L)`**: whenever `f` and `h` avoid `⊥`,
`g` is proper and evenly convex, and `dom f ⊆ dom g`,
`lagrangeDualVal f g h = cConjLagrangeDualVal f g h`. -/
theorem lagrangeDualVal_eq_cConjLagrangeDualVal {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    lagrangeDualVal f g h = cConjLagrangeDualVal f g h :=
  iSup_congr fun lam ↦
    lagrangeDualInner_eq_cConjLagrangeInner hf_bot hg_prop hh_bot hdom hg_ec lam

/-- **Weak duality for `(P)–(D̄_L)` under even convexity of `g`**: whenever `f` and `h` avoid `⊥`,
`g` is proper and evenly convex, and `dom f ⊆ dom g`,
`cConjLagrangeDualVal f g h ≤ primalVal f g h`. -/
theorem cConjLagrangeDualVal_le_primalVal_of_isEvenlyConvexFun {f g : X → EReal}
    {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hh_bot : ∀ t x, h t x ≠ ⊥) (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    cConjLagrangeDualVal f g h ≤ primalVal f g h := by
  rw [← lagrangeDualVal_eq_cConjLagrangeDualVal hf_bot hg_prop hh_bot hdom hg_ec]
  exact lagrangeDualVal_le_primalVal f g h

/-- Under even convexity of `g` and `dom f ⊆ dom g`, weak duality for `(P)–(D_L)` is equivalent
to weak duality for `(P)–(D̄_L)`. -/
theorem hasLagrangeWeakDuality_iff_hasCConjLagrangeWeakDuality_of_isEvenlyConvexFun
    {f g : X → EReal} {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_prop : TauCeti.IsProper g) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    HasLagrangeWeakDuality f g h ↔ HasCConjLagrangeWeakDuality f g h := by
  rw [hasLagrangeWeakDuality_iff, hasCConjLagrangeWeakDuality_iff,
    lagrangeDualVal_eq_cConjLagrangeDualVal hf_bot hg_prop hh_bot hdom hg_ec]

/-- Under even convexity of `g` and `dom f ⊆ dom g`, zero duality gap for `(P)–(D_L)` is
equivalent to zero duality gap for `(P)–(D̄_L)`. -/
theorem hasLagrangeZeroDualityGap_iff_hasCConjLagrangeZeroDualityGap_of_isEvenlyConvexFun
    {f g : X → EReal} {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_prop : TauCeti.IsProper g) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    HasLagrangeZeroDualityGap f g h ↔ HasCConjLagrangeZeroDualityGap f g h := by
  rw [hasLagrangeZeroDualityGap_iff, hasCConjLagrangeZeroDualityGap_iff,
    lagrangeDualVal_eq_cConjLagrangeDualVal hf_bot hg_prop hh_bot hdom hg_ec]

/-- Under even convexity of `g` and `dom f ⊆ dom g`, strong duality for `(P)–(D_L)` is
equivalent to strong duality for `(P)–(D̄_L)`. -/
theorem hasLagrangeStrongDuality_iff_hasCConjLagrangeStrongDuality_of_isEvenlyConvexFun
    {f g : X → EReal} {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_prop : TauCeti.IsProper g) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    HasLagrangeStrongDuality f g h ↔ HasCConjLagrangeStrongDuality f g h := by
  simp only [hasLagrangeStrongDuality_iff, hasCConjLagrangeStrongDuality_iff,
    lagrangeDualVal_eq_cConjLagrangeDualVal hf_bot hg_prop hh_bot hdom hg_ec]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ ?_
  rw [lagrangeDualInner_eq_cConjLagrangeInner hf_bot hg_prop hh_bot hdom hg_ec lam]

end Section3Theorems

/-! ### 3. Concrete examples and counterexamples -/

section ConcreteExamples

/-- Proper convex functional on `ℝ` equal to `x` for `x > 0`, `1` at `x = 0`, and `⊤` for `x < 0`,
whose evenly convex epigraph hull is not the epigraph of any function. -/
@[expose]
def example22Fun (x : ℝ) : EReal := by
  classical exact if 0 < x then (x : EReal) else if x = 0 then (1 : EReal) else ⊤

/-- Defining `if`-expression of `example22Fun`. -/
theorem example22Fun_def (x : ℝ) :
    example22Fun x =
      @ite EReal (0 < x) (Classical.propDecidable _) (x : EReal)
        (@ite EReal (x = 0) (Classical.propDecidable _) (1 : EReal) ⊤) :=
  rfl

/-- On `(0, ∞)`, `example22Fun x = x`. -/
@[simp]
theorem example22Fun_of_pos {x : ℝ} (hx : 0 < x) : example22Fun x = (x : EReal) := by
  rw [example22Fun_def, ite_eq_left hx]

/-- At `0`, `example22Fun 0 = 1`. -/
@[simp]
theorem example22Fun_zero : example22Fun 0 = (1 : EReal) := by
  rw [example22Fun_def, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl]

/-- On `(-∞, 0)`, `example22Fun x = ⊤`. -/
@[simp]
theorem example22Fun_of_neg {x : ℝ} (hx : x < 0) : example22Fun x = ⊤ := by
  rw [example22Fun_def, ite_eq_right (not_lt.2 hx.le), ite_eq_right hx.ne]

/-- `example22Fun` never takes the value `⊥`. -/
@[simp]
theorem example22Fun_ne_bot (x : ℝ) : example22Fun x ≠ ⊥ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx]
  · rw [example22Fun_zero, ← EReal.coe_one]
    exact EReal.coe_ne_bot 1
  · simp [hx]

/-- `example22Fun` is proper on `ℝ`. -/
theorem isProper_example22Fun : TauCeti.IsProper example22Fun :=
  TauCeti.isProper_iff.2 ⟨example22Fun_ne_bot, 0, by
    rw [example22Fun_zero, ← EReal.coe_one]
    exact EReal.coe_ne_top 1⟩

/-- Membership characterization of the real epigraph of `example22Fun`. -/
private lemma mem_epigraph_example22Fun_iff {p : ℝ × ℝ} :
    example22Fun p.1 ≤ (p.2 : EReal) ↔
      (0 < p.1 ∧ p.1 ≤ p.2) ∨ (p.1 = 0 ∧ 1 ≤ p.2) := by
  rcases lt_trichotomy p.1 0 with hx | hx | hx
  · simp [hx, hx.not_gt, hx.ne, EReal.coe_ne_top]
  · simp [hx, ← EReal.coe_one]
  · simp [hx, hx.ne']

/-- The real epigraph of `example22Fun` is convex in `ℝ × ℝ`. -/
theorem convex_epigraph_example22Fun :
    Convex ℝ {p : ℝ × ℝ | example22Fun p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  rw [mem_ofPred_eq, mem_epigraph_example22Fun_iff] at hp hq ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hp
  have hp_le : p.1 ≤ p.2 := by
    rcases hp with ⟨_, h⟩ | ⟨h0, h1⟩ <;> linarith
  have hq_le : q.1 ≤ q.2 := by
    rcases hq with ⟨_, h⟩ | ⟨h0, h1⟩ <;> linarith
  rcases hp with ⟨hp_pos, _⟩ | ⟨hp0, hp1⟩ <;> rcases hq with ⟨hq_pos, _⟩ | ⟨hq0, hq1⟩
  · left
    exact ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith,
      by simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
         nlinarith⟩
  · left
    exact ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hq0]; nlinarith,
      by simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
         nlinarith⟩
  · left
    exact ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp0]; nlinarith,
      by simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
         nlinarith⟩
  · right
    exact ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp0, hq0]; ring,
      by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith⟩

/-- Exact formula for the evenly convex hull of the epigraph of `example22Fun`:
`evenlyConvexHull (epi example22Fun) = {(x, y) : ℝ × ℝ | 0 ≤ x ∧ x ≤ y} \ {(0, 0)}`. -/
theorem evenlyConvexHull_epigraph_example22Fun :
    EvenlyConvex.evenlyConvexHull {p : ℝ × ℝ | example22Fun p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} \ {(0, 0)} := by
  have hS_eq : ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} \ {(0, 0)} : Set (ℝ × ℝ)) =
      {p : ℝ × ℝ | (0 : ℝ) ≤ ContinuousLinearMap.fst ℝ ℝ ℝ p} ∩
        ({p : ℝ × ℝ | (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p ≤ 0} ∩
          {p : ℝ × ℝ | (0 : ℝ) < ContinuousLinearMap.snd ℝ ℝ ℝ p}) := by
    ext p
    simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_inter_iff,
      ContinuousLinearMap.coe_fst', sub_apply, ContinuousLinearMap.coe_snd', sub_nonpos]
    constructor
    · rintro ⟨⟨h1, h12⟩, hne⟩
      refine ⟨h1, h12, lt_of_le_of_ne (h1.trans h12) ?_⟩
      intro hp2
      have hp1 : p.1 = 0 := by linarith
      exact hne (Prod.ext hp1 hp2.symm)
    · rintro ⟨h1, h12, h2⟩
      exact ⟨⟨h1, h12⟩, fun h0 ↦ by rw [h0] at h2; exact lt_irrefl 0 h2⟩
  have hS_ec : EvenlyConvex.IsEvenlyConvex ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} \ {(0, 0)}) := by
    rw [hS_eq]
    exact (EvenlyConvex.isEvenlyConvex_setOf_ge _ 0).inter
      ((EvenlyConvex.isEvenlyConvex_setOf_le _ 0).inter (EvenlyConvex.isEvenlyConvex_setOf_gt _ 0))
  refine Subset.antisymm (EvenlyConvex.evenlyConvexHull_min (fun p hp ↦ ?_) hS_ec) fun p hp ↦ ?_
  · rw [mem_ofPred_eq, mem_epigraph_example22Fun_iff] at hp
    rcases hp with ⟨hx, hxy⟩ | ⟨hp0, hy⟩
    · exact ⟨⟨hx.le, hxy⟩, fun h0 ↦ by rw [h0] at hx; exact lt_irrefl 0 hx⟩
    · refine ⟨⟨hp0 ▸ le_rfl, hp0 ▸ le_trans zero_le_one hy⟩, fun h0 ↦ ?_⟩
      rw [mem_singleton_iff.1 h0] at hy
      linarith
  · rcases hp with ⟨⟨hx, hxy⟩, hne⟩
    rcases eq_or_lt_of_le hx with hx0 | hx_pos
    · have hy_pos : 0 < p.2 := by
        refine lt_of_le_of_ne (hx0 ▸ hxy) fun hy0 ↦ hne (Prod.ext hx0.symm hy0.symm)
      rw [EvenlyConvex.mem_evenlyConvexHull_iff_forall_strongDual]
      intro φ
      set a : ℝ := φ (1, 0)
      set b : ℝ := φ (0, 1)
      have hφ (u v : ℝ) : φ (u, v) = a * u + b * v := by
        have hlin : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        conv_lhs => rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hp_eq : p = (0, p.2) := Prod.ext hx0.symm rfl
      rw [hp_eq, hφ 0 p.2, mul_zero, zero_add]
      rcases le_or_gt 0 b with hb | hb
      · refine ⟨(0, max 1 p.2), ?_, ?_⟩
        · rw [mem_ofPred_eq, mem_epigraph_example22Fun_iff]
          exact Or.inr ⟨rfl, le_max_left 1 p.2⟩
        · rw [hφ, mul_zero, zero_add]
          exact mul_le_mul_of_nonneg_left (le_max_right 1 p.2) hb
      · rcases le_or_gt 0 (a + b) with hab | hab
        · refine ⟨(1, 1), ?_, ?_⟩
          · rw [mem_ofPred_eq, mem_epigraph_example22Fun_iff]
            exact Or.inl ⟨zero_lt_one, le_rfl⟩
          · rw [hφ]
            nlinarith [mul_neg_of_neg_of_pos hb hy_pos]
        · set t : ℝ := (b * p.2) / (a + b)
          have ht_pos : 0 < t := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hb hy_pos) hab
          refine ⟨(t, t), ?_, ?_⟩
          · rw [mem_ofPred_eq, mem_epigraph_example22Fun_iff]
            exact Or.inl ⟨ht_pos, le_rfl⟩
          · rw [hφ, show a * t + b * t = (a + b) * t by ring,
              mul_div_cancel₀ _ hab.ne]
    · exact EvenlyConvex.subset_evenlyConvexHull _
        (mem_epigraph_example22Fun_iff.2 (Or.inl ⟨hx_pos, hxy⟩))

/-- The evenly convex hull of the epigraph of `example22Fun` is not the epigraph of any function
`k : ℝ → EReal`. -/
theorem not_exists_epigraph_eq_evenlyConvexHull_example22Fun :
    ¬ ∃ k : ℝ → EReal,
      {p : ℝ × ℝ | k p.1 ≤ (p.2 : EReal)} =
        EvenlyConvex.evenlyConvexHull {p : ℝ × ℝ | example22Fun p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨k, hk⟩
  rw [evenlyConvexHull_epigraph_example22Fun] at hk
  have hmem (y : ℝ) : k 0 ≤ (y : EReal) ↔ 0 < y := by
    have heq := congrArg (fun S : Set (ℝ × ℝ) ↦ ((0 : ℝ), y) ∈ S) hk
    simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff, Prod.mk.injEq, le_refl, true_and]
      at heq
    exact (iff_of_eq heq).trans ⟨fun ⟨h0y, hne⟩ ↦ lt_of_le_of_ne h0y (Ne.symm hne),
      fun hy ↦ ⟨hy.le, hy.ne'⟩⟩
  induction hk0 : k 0 with
  | bot =>
    have h0 := (hmem 0).1 (by rw [hk0]; exact bot_le)
    exact lt_irrefl 0 h0
  | top =>
    have h1 := (hmem 1).2 zero_lt_one
    rw [hk0, top_le_iff] at h1
    exact EReal.coe_ne_top 1 h1
  | coe r =>
    rcases le_or_gt r 0 with hr | hr
    · have h0 := (hmem 0).1 (by rw [hk0, EReal.coe_le_coe_iff]; exact hr)
      exact lt_irrefl 0 h0
    · have hhalf := (hmem (r / 2)).2 (half_pos hr)
      rw [hk0, EReal.coe_le_coe_iff] at hhalf
      linarith

private lemma strongDual_real_apply (φ : StrongDual ℝ ℝ) (x : ℝ) : φ x = x * φ 1 := by
  have hx : x = x • (1 : ℝ) := by simp
  conv_lhs => rw [hx, map_smul, smul_eq_mul]

private lemma Ici_subset_halfSpace_iff (b α : ℝ) :
    (Set.Ici (0 : ℝ) ⊆ {x : ℝ | b * x < α}) ↔ b ≤ 0 ∧ 0 < α := by
  constructor
  · intro hsub
    have hα : 0 < α := by simpa using hsub (le_refl (0 : ℝ))
    refine ⟨?_, hα⟩
    by_contra hb
    rw [not_le] at hb
    have hlt := hsub ((div_pos hα hb).le : α / b ∈ Set.Ici 0)
    rw [mem_ofPred_eq, mul_div_cancel₀ α hb.ne'] at hlt
    linarith
  · rintro ⟨hb, hα⟩ x hx
    rw [mem_ofPred_eq]
    exact (mul_nonpos_of_nonpos_of_nonneg hb hx).trans_lt hα

/-- Objective component `f` in the weak-duality failure example: `f x = x` for `x ≥ 0` and `⊤`
for `x < 0`. -/
@[expose]
def example31F (x : ℝ) : EReal := by
  classical exact if 0 ≤ x then (x : EReal) else ⊤

/-- Defining `if`-expression of `example31F`. -/
theorem example31F_def (x : ℝ) :
    example31F x = @ite EReal (0 ≤ x) (Classical.propDecidable _) (x : EReal) ⊤ :=
  rfl

/-- For `0 ≤ x`, `example31F x = x`. -/
@[simp]
theorem example31F_of_nonneg {x : ℝ} (hx : 0 ≤ x) : example31F x = (x : EReal) := by
  rw [example31F_def, ite_eq_left hx]

/-- For `x < 0`, `example31F x = ⊤`. -/
@[simp]
theorem example31F_of_neg {x : ℝ} (hx : x < 0) : example31F x = ⊤ := by
  rw [example31F_def, ite_eq_right (not_le.2 hx)]

/-- `example31F` never takes the value `⊥`. -/
@[simp]
theorem example31F_ne_bot (x : ℝ) : example31F x ≠ ⊥ := by
  rcases le_or_gt 0 x with hx | hx
  · simp [hx]
  · simp [hx]

/-- `example31F` is proper on `ℝ`. -/
theorem isProper_example31F : TauCeti.IsProper example31F :=
  TauCeti.isProper_iff.2 ⟨example31F_ne_bot, 0, by simp⟩

/-- The real epigraph of `example31F` is convex in `ℝ × ℝ`. -/
theorem convex_epigraph_example31F :
    Convex ℝ {p : ℝ × ℝ | example31F p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | example31F p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (if p.1 ∈ Ici (0 : ℝ) then ((id p.1 : ℝ) : EReal) else ⊤) ≤ (p.2 : EReal)} := by
    ext p
    by_cases hx : 0 ≤ p.1
    · simp [hx]
    · simp [hx, not_le.1 hx]
  rw [heq]
  exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Ici (0 : ℝ)) (u := id)).1
    (convexOn_id (convex_Ici 0))

/-- Objective component `g` in the weak-duality failure example (coinciding with `example22Fun`). -/
@[expose]
def example31G (x : ℝ) : EReal :=
  example22Fun x

/-- Defining equation of `example31G`. -/
theorem example31G_def (x : ℝ) : example31G x = example22Fun x :=
  rfl

/-- `example31G` is proper on `ℝ`. -/
theorem isProper_example31G : TauCeti.IsProper example31G :=
  isProper_example22Fun

/-- The real epigraph of `example31G` is convex in `ℝ × ℝ`. -/
theorem convex_epigraph_example31G :
    Convex ℝ {p : ℝ × ℝ | example31G p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_example22Fun

/-- Constraint family `h : Unit → ℝ → EReal` in the weak-duality failure example: `h () x = -x`
for `x ≥ 0` and `⊤` for `x < 0`. -/
@[expose]
def example31H (_ : Unit) (x : ℝ) : EReal := by
  classical exact if 0 ≤ x then ((-x : ℝ) : EReal) else ⊤

/-- Defining `if`-expression of `example31H`. -/
theorem example31H_def (t : Unit) (x : ℝ) :
    example31H t x = @ite EReal (0 ≤ x) (Classical.propDecidable _) ((-x : ℝ) : EReal) ⊤ :=
  rfl

/-- For `0 ≤ x`, `example31H t x = -x`. -/
@[simp]
theorem example31H_of_nonneg (t : Unit) {x : ℝ} (hx : 0 ≤ x) :
    example31H t x = ((-x : ℝ) : EReal) := by
  rw [example31H_def, ite_eq_left hx]

/-- For `x < 0`, `example31H t x = ⊤`. -/
@[simp]
theorem example31H_of_neg (t : Unit) {x : ℝ} (hx : x < 0) : example31H t x = ⊤ := by
  rw [example31H_def, ite_eq_right (not_le.2 hx)]

/-- `example31H t` never takes the value `⊥`. -/
@[simp]
theorem example31H_ne_bot (t : Unit) (x : ℝ) : example31H t x ≠ ⊥ := by
  rcases le_or_gt 0 x with hx | hx
  · simp [hx]
  · simp [hx]

/-- Each constraint `example31H t` is proper on `ℝ`. -/
theorem isProper_example31H (t : Unit) : TauCeti.IsProper (example31H t) :=
  TauCeti.isProper_iff.2 ⟨example31H_ne_bot t, 0, by simp⟩

/-- Each constraint `example31H t` has a convex real epigraph in `ℝ × ℝ`. -/
theorem convex_epigraph_example31H (t : Unit) :
    Convex ℝ {p : ℝ × ℝ | example31H t p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | example31H t p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (if p.1 ∈ Ici (0 : ℝ) then ((-p.1 : ℝ) : EReal) else ⊤) ≤ (p.2 : EReal)} := by
    ext p
    by_cases hx : 0 ≤ p.1
    · simp [hx]
    · simp [hx, not_le.1 hx]
  rw [heq]
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ -x) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by
      simp only [smul_eq_mul]
      linarith⟩
  exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Ici (0 : ℝ)) (u := fun x ↦ -x)).1 hconv

/-- The feasible set `feasibleSet example31H` equals `[0, ∞)`. -/
theorem feasibleSet_example31H : feasibleSet example31H = Ici (0 : ℝ) := by
  ext x
  rw [mem_feasibleSet_iff, mem_Ici]
  constructor
  · intro hx
    by_contra hlt
    rw [not_le] at hlt
    have h0 := hx ()
    rw [example31H_of_neg () hlt, top_le_iff] at h0
    exact EReal.zero_ne_top h0
  · intro hx ()
    rw [example31H_of_nonneg () hx, EReal.coe_nonpos]
    linarith

private lemma primalObj_example31_zero :
    primalObj example31F example31G 0 = ((-1 : ℝ) : EReal) := by
  rw [primalObj_of_ne_top (by simp), example31F_of_nonneg le_rfl, example31G_def,
    example22Fun_zero, ← EReal.coe_one, ← EReal.coe_sub]
  norm_num

private lemma primalObj_example31_pos {x : ℝ} (hx : 0 < x) :
    primalObj example31F example31G x = 0 := by
  rw [primalObj_of_ne_top (by simp [hx.le]), example31F_of_nonneg hx.le, example31G_def,
    example22Fun_of_pos hx, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- The primal optimal value `primalVal example31F example31G example31H` equals `-1`. -/
theorem primalVal_example31 : primalVal example31F example31G example31H = (-1 : ℝ) := by
  refine le_antisymm ?_ ?_
  · have hle := primalVal_le example31F example31G example31H
      (by rw [feasibleSet_example31H]; exact mem_Ici.2 le_rfl)
    rwa [primalObj_example31_zero] at hle
  · rw [primalVal_def]
    refine le_iInf fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnot : x ∉ feasibleSet example31H := by
        rw [feasibleSet_example31H, mem_Ici]; exact not_le.2 hx
      rw [primalObj_eq_top_of_eq_top (example31F_of_neg hx),
        TauCeti.erealIndicator_of_notMem hnot, EReal.top_add_of_ne_bot top_ne_bot]
      exact le_top
    · rw [primalObj_example31_zero,
        TauCeti.erealIndicator_of_mem (by rw [feasibleSet_example31H]; exact le_rfl), add_zero]
    · rw [primalObj_example31_pos hx,
        TauCeti.erealIndicator_of_mem (by rw [feasibleSet_example31H]; exact hx.le),
        add_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      norm_num

/-- The standard Lagrange dual optimal value `lagrangeDualVal example31F example31G example31H`
equals `-1`. -/
theorem lagrangeDualVal_example31 :
    lagrangeDualVal example31F example31G example31H = (-1 : ℝ) := by
  refine le_antisymm (lagrangeDualVal_le_iff.2 fun lam ↦ ?_) ?_
  · have h0 := lagrangeDualInner_le example31F example31G example31H lam 0
    have hlag0 : lagrangeTerm example31H lam 0 = 0 := by
      rw [lagrangeTerm_def, Finsupp.sum]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [example31H_of_nonneg t le_rfl, neg_zero, EReal.coe_zero, mul_zero]
    rwa [primalObj_example31_zero, hlag0, add_zero] at h0
  · refine le_trans ?_ (le_lagrangeDualVal example31F example31G example31H 0)
    rw [lagrangeDualInner_def]
    refine le_iInf fun x ↦ ?_
    rw [lagrangeTerm_zero, add_zero]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [primalObj_eq_top_of_eq_top (example31F_of_neg hx)]; exact le_top
    · rw [primalObj_example31_zero]
    · rw [primalObj_example31_pos hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num

private lemma cConj_example31G (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    EvenlyConvex.cConj example31G w =
      @ite EReal (w.1 1 ≤ 1 ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2) (Classical.propDecidable _) 0 ⊤ := by
  rcases w with ⟨uStar, vStar, α⟩
  have hdom : {x : ℝ | example31G x ≠ ⊤} = Set.Ici (0 : ℝ) := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [example31G_def, hx, hx.not_ge]
    · rw [mem_ofPred_eq, example31G_def, example22Fun_zero, ← EReal.coe_one, mem_Ici]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ EReal.coe_ne_top 1⟩
    · simp [example31G_def, hx, hx.le]
  have hhalf : {x : ℝ | vStar x < α} = {x : ℝ | vStar 1 * x < α} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, strongDual_real_apply, mul_comm]
  rw [EvenlyConvex.cConj_eq_ite_fenchelConjugate, hdom, hhalf, Ici_subset_halfSpace_iff]
  by_cases hdom' : vStar 1 ≤ 0 ∧ 0 < α
  · rw [ite_eq_left hdom']
    by_cases hu : uStar 1 ≤ 1
    · rw [ite_eq_left ⟨hu, hdom'⟩]
      refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun x ↦ ?_) ?_
      · rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [example31G_def, hx]
        · rw [TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, example31G_def,
            example22Fun_zero, ← EReal.coe_one, zero_sub, ← EReal.coe_neg, EReal.coe_nonpos]
          norm_num
        · rw [TauCeti.strongDualPairing_apply, strongDual_real_apply, example31G_def,
            example22Fun_of_pos hx, ← EReal.coe_sub, EReal.coe_nonpos]
          nlinarith
      · by_contra hlt
        rw [not_le] at hlt
        obtain ⟨ε, hε_gt, hε_lt⟩ := EReal.exists_between_coe_real hlt
        rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hε_lt
        have hpos_val : 0 < (-ε) / (1 - uStar 1 + 1) :=
          div_pos (neg_pos.2 hε_lt) (by linarith)
        set x : ℝ := (-ε) / (1 - uStar 1 + 1)
        have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing example31G x uStar
        rw [TauCeti.strongDualPairing_apply, strongDual_real_apply, example31G_def,
          example22Fun_of_pos hpos_val, ← EReal.coe_sub] at hsub
        have hcontr := EReal.coe_le_coe_iff.1 (hsub.trans hε_gt.le)
        have hmul : x * (uStar 1 - 1) > ε := by
          have h1 : x * (1 - uStar 1 + 1) = -ε := div_mul_cancel₀ (-ε) (by linarith)
          nlinarith
        linarith
    · rw [ite_eq_right (fun h ↦ hu h.1)]
      rw [not_le] at hu
      refine eq_top_of_forall_coe_le fun M ↦ ?_
      set x : ℝ := (max M 0 + 1) / (uStar 1 - 1)
      have hx : 0 < x := div_pos (by positivity) (sub_pos.2 hu)
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing example31G x uStar
      rw [TauCeti.strongDualPairing_apply, strongDual_real_apply, example31G_def,
        example22Fun_of_pos hx, ← EReal.coe_sub] at hsub
      have hxmul : x * uStar 1 - x = max M 0 + 1 := by
        have hmul : x * (uStar 1 - 1) = max M 0 + 1 := div_mul_cancel₀ _ (sub_pos.2 hu).ne'
        linarith
      rw [hxmul] at hsub
      exact (EReal.coe_le_coe_iff.2 (by linarith [le_max_left M 0])).trans hsub
  · rw [ite_eq_right hdom', ite_eq_right (fun h ↦ hdom' h.2)]

private lemma cConj_example31F_add_lagrangeTerm (lam : Unit →₀ NNReal)
    {w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ} (hw : w.2.1 1 ≤ 0 ∧ 0 < w.2.2) :
    EvenlyConvex.cConj (fun x ↦ example31F x + lagrangeTerm example31H lam x) w =
      @ite EReal (w.1 1 ≤ 1 - (lam () : ℝ)) (Classical.propDecidable _) 0 ⊤ := by
  rcases w with ⟨uStar, vStar, α⟩
  dsimp only at hw ⊢
  set c : ℝ := (lam () : ℝ)
  have hc_nn : 0 ≤ c := NNReal.coe_nonneg _
  have hlam_eq : lam = Finsupp.single () (lam ()) :=
    Finsupp.ext fun () ↦ by simp
  have hlag (x : ℝ) : lagrangeTerm example31H lam x = ((c : ℝ) : EReal) * example31H () x := by
    conv_lhs => rw [hlam_eq, lagrangeTerm_single]
  have hfun (x : ℝ) :
      example31F x + lagrangeTerm example31H lam x =
        @ite EReal (0 ≤ x) (Classical.propDecidable _) (((1 - c) * x : ℝ) : EReal) ⊤ := by
    rw [hlag x]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, example31F_of_nonneg hx, example31H_of_nonneg () hx, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
    · rw [ite_eq_right hx, example31F_of_neg (not_le.1 hx),
        EReal.top_add_of_ne_bot ((EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
          .inr (example31H_ne_bot () x), .inl (EReal.coe_ne_top _),
          .inl (EReal.coe_nonneg.2 hc_nn)⟩)]
  have hdom : {x : ℝ | example31F x + lagrangeTerm example31H lam x ≠ ⊤} = Set.Ici (0 : ℝ) := by
    ext x
    rw [mem_ofPred_eq, hfun x, mem_Ici]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx]
      exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
    · rw [ite_eq_right hx]
      simp [hx]
  have hhalf : {x : ℝ | vStar x < α} = {x : ℝ | vStar 1 * x < α} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, strongDual_real_apply, mul_comm]
  rw [EvenlyConvex.cConj_eq_ite_fenchelConjugate, hdom, hhalf, Ici_subset_halfSpace_iff,
    ite_eq_left hw]
  by_cases hu : uStar 1 ≤ 1 - c
  · rw [ite_eq_left hu]
    refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun x ↦ ?_) ?_
    · rw [hfun x]
      by_cases hx : 0 ≤ x
      · rw [ite_eq_left hx, TauCeti.strongDualPairing_apply, strongDual_real_apply,
          ← EReal.coe_sub, EReal.coe_nonpos]
        nlinarith
      · rw [ite_eq_right hx, EReal.sub_top]
        exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (fun x ↦ example31F x + lagrangeTerm example31H lam x) 0 uStar
      rw [hfun 0, ite_eq_left le_rfl, mul_zero, EReal.coe_zero, sub_zero,
        TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero] at h0
      exact h0
  · rw [ite_eq_right hu]
    rw [not_le] at hu
    refine eq_top_of_forall_coe_le fun M ↦ ?_
    set x : ℝ := (max M 0 + 1) / (uStar 1 - (1 - c))
    have hx : 0 ≤ x := (div_pos (by positivity) (sub_pos.2 hu)).le
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (fun x ↦ example31F x + lagrangeTerm example31H lam x) x uStar
    rw [TauCeti.strongDualPairing_apply, strongDual_real_apply, hfun x, ite_eq_left hx,
      ← EReal.coe_sub] at hsub
    have hxmul : x * uStar 1 - (1 - c) * x = max M 0 + 1 := by
      have hmul : x * (uStar 1 - (1 - c)) = max M 0 + 1 := div_mul_cancel₀ _ (sub_pos.2 hu).ne'
      linarith
    rw [hxmul] at hsub
    exact (EReal.coe_le_coe_iff.2 (by linarith [le_max_left M 0])).trans hsub

/-- The `c`-conjugate Lagrange dual optimal value
`cConjLagrangeDualVal example31F example31G example31H` equals `0`. -/
theorem cConjLagrangeDualVal_example31 :
    cConjLagrangeDualVal example31F example31G example31H = 0 := by
  refine le_antisymm (cConjLagrangeDualVal_le_iff.2 fun lam ↦ ?_) ?_
  · by_cases hlam : lam = 0
    · subst hlam
      set w₀ : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ := (0, 0, 1)
      have hw₀ : w₀.1 1 ≤ 1 ∧ w₀.2.1 1 ≤ 0 ∧ 0 < w₀.2.2 := by
        simp [w₀]
      have hle := cConjLagrangeInner_le example31F example31G example31H 0 w₀
      rwa [cConj_example31G w₀, ite_eq_left hw₀,
        cConj_example31F_add_lagrangeTerm 0 ⟨hw₀.2.1, hw₀.2.2⟩, Finsupp.zero_apply,
        NNReal.coe_zero, sub_zero, ite_eq_left hw₀.1, VariationalAnalysis.erealDomSub_of_ne_top
          EReal.zero_ne_top, sub_zero] at hle
    · set w₀ : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ, 0, 1)
      have hw₀ : w₀.1 1 ≤ 1 ∧ w₀.2.1 1 ≤ 0 ∧ 0 < w₀.2.2 := by
        simp [w₀]
      have hpos : (0 : ℝ) < (lam () : ℝ) := by
        refine NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h0 ↦ hlam ?_)
        exact Finsupp.ext fun () ↦ h0
      have hle := cConjLagrangeInner_le example31F example31G example31H lam w₀
      rw [cConj_example31G w₀, ite_eq_left hw₀,
        cConj_example31F_add_lagrangeTerm lam ⟨hw₀.2.1, hw₀.2.2⟩,
        ite_eq_right (by simp only [w₀, ContinuousLinearMap.id_apply]; linarith),
        VariationalAnalysis.erealDomSub_of_ne_top EReal.zero_ne_top, EReal.sub_top] at hle
      exact hle.trans bot_le
  · refine le_trans ?_ (le_cConjLagrangeDualVal example31F example31G example31H 0)
    rw [cConjLagrangeInner_eq_iInf_dom]
    refine le_iInf fun w ↦ le_iInf fun hw ↦ ?_
    have hgw : w.1 1 ≤ 1 ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2 := by
      by_contra hnot
      exact hw (by rw [cConj_example31G, ite_eq_right hnot])
    rw [cConj_example31G, ite_eq_left hgw,
      cConj_example31F_add_lagrangeTerm 0 ⟨hgw.2.1, hgw.2.2⟩,
      Finsupp.zero_apply, NNReal.coe_zero, sub_zero, ite_eq_left hgw.1, sub_zero]

/-- Weak duality fails for the `c`-conjugate Lagrange dual in the concrete counterexample:
`v(D̄_L) = 0 > -1 = v(P)`. -/
theorem not_hasCConjLagrangeWeakDuality_example31 :
    ¬ HasCConjLagrangeWeakDuality example31F example31G example31H := by
  rw [hasCConjLagrangeWeakDuality_iff, cConjLagrangeDualVal_example31, primalVal_example31,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  norm_num

end ConcreteExamples

end Papers.arxiv_2403_11248

end

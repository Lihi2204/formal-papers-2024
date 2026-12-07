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

public import Papers.arxiv_2403_11248.Defs

/-!
# Fenchel–Lagrange Duality for DC Evenly Convex Optimization Problems

Section 6 of Fajardo and Vidal-Núñez (`arXiv:2403.11248`), combining Fenchel conjugation and
Lagrange dualization for difference-of-convex (DC) optimization problems with infinitely many
inequality constraints on a real topological vector space `X`:

* Standard `c`-conjugate Fenchel–Lagrange dual `(D_{FL})`: maximize over finitely supported
  nonnegative multipliers `lam : T →₀ NNReal` and `w = (xStar, yStar, α)` with `0 < α` the
  expression `-cConj (primalObj f g) (-xStar, -yStar, α) - cConj (lagrangeTerm h lam) w`.
* Alternative `c`-conjugate Fenchel–Lagrange dual `(D̄_{FL})`: maximize over `lam : T →₀ NNReal`
  and `w = (xStar, yStar, α)` with `0 < α` the expression
  `(⨅ u ∈ {u | cConj g u ≠ ⊤}, (cConj g u - cConj f (u.1 - xStar, -yStar, α))) -
    cConj (lagrangeTerm h lam) w`.

## Main declarations

* `fenchelLagrangeInner`, `fenchelLagrangeDualVal`, `cConjFenchelLagrangeInner`,
  `cConjFenchelLagrangeDualVal`: standard and `c`-conjugate Fenchel–Lagrange dual formulations.
* `HasFenchelLagrangeWeakDuality`, `HasCConjFenchelLagrangeWeakDuality`,
  `HasCConjFenchelLagrangeZeroDualityGap`, `IsCConjFenchelLagrangeDualSolvable`,
  `HasCConjFenchelLagrangeStrongDuality`: duality and solvability predicates with `_def`,
  `@[simp, grind =] *_iff`, and implication lemmas.
* `fenchelLagrangeDualVal_le_primalVal`: weak duality for `(P)–(D_{FL})`.
* `cConj_primalObj_eq_iSup_cConj_sub`, `fenchelLagrangeInner_eq_cConjFenchelLagrangeInner`,
  `fenchelLagrangeDualVal_eq_cConjFenchelLagrangeDualVal`, and
  `cConjFenchelLagrangeDualVal_le_primalVal_of_isEvenlyConvexFun`: equivalence of `(D_{FL})` and
  `(D̄_{FL})` and weak duality for `(D̄_{FL})` under even convexity of `g`.
* `cConjFenchelLagrangeDualVal_example31`, `not_hasCConjFenchelLagrangeWeakDuality_example31`:
  concrete real-line witness showing `v(D̄_{FL}) = 0 > -1 = v(P)` when `g` is convex but not
  evenly convex.
* `fenchelLagrangeConjSet`, `mem_fenchelLagrangeConjSet_zero_zero_pos_iff`,
  `hasCConjFenchelLagrangeWeakDuality_iff_subset`,
  `ePrimeConvexSetHull_fenchelLagrangeConjSet_inter_eq_of_zeroDualityGap`,
  `hasCConjFenchelLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_inter_eq`,
  `hasCConjFenchelLagrangeStrongDuality_iff_inter_eq`: dual-epigraph set `K''` and
  characterizations of weak duality, zero duality gap, and strong duality for `(P)–(D̄_{FL})`.
* `exists_ePrimeConvexSetHull_inter_eq_not_zeroDualityGap`: concrete counterexample showing
  that the literal converse of Theorem 6.2 (ii) fails even for proper evenly convex functions
  with `g = 0`.
-/

public section

noncomputable section

open Set
open PaperLib
open scoped NNReal

namespace Papers.arxiv_2403_11248

/-! ### Private `EReal` arithmetic helpers -/

section PrivateERealHelpers

private lemma le_coe_sub_comm {r : ℝ} {a b : EReal} :
    a ≤ (r : EReal) - b ↔ b ≤ (r : EReal) - a := by
  induction a <;> induction b <;> simp [← EReal.coe_sub, le_sub_iff_add_le, add_comm]

private lemma neg_le_coe_iff {a : EReal} {r : ℝ} : -a ≤ (r : EReal) ↔ ((-r : ℝ) : EReal) ≤ a := by
  induction a <;> simp [← EReal.coe_neg, neg_le]

private lemma coe_le_neg_iff {a : EReal} {r : ℝ} : (r : EReal) ≤ -a ↔ a ≤ ((-r : ℝ) : EReal) := by
  induction a <;> simp [← EReal.coe_neg, le_neg]

private lemma coe_sub_iSup {ι : Sort*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) - ⨆ i, f i = ⨅ i, ((r : EReal) - f i) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.sub_le_sub le_rfl (le_iSup f i)) ?_
  rw [le_coe_sub_comm]
  exact iSup_le fun i ↦ le_coe_sub_comm.1 (iInf_le (fun j ↦ (r : EReal) - f j) i)

private lemma coe_add_iSup {ι : Sort*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) + ⨆ i, f i = ⨆ i, ((r : EReal) + f i) := by
  have h1 (u : EReal) : (r : EReal) + u = u - ((-r : ℝ) : EReal) := by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]
  rw [h1, ← EReal.iSup_sub_coe]
  exact iSup_congr fun i ↦ (h1 (f i)).symm

private lemma sub_coe_le_iff {z a : EReal} {r : ℝ} : z - (r : EReal) ≤ a ↔ z ≤ a + (r : EReal) := by
  induction z <;> induction a <;> simp [← EReal.coe_sub, ← EReal.coe_add]

private lemma le_sub_coe_iff {a z : EReal} {r : ℝ} : a ≤ z - (r : EReal) ↔ a + (r : EReal) ≤ z := by
  induction z <;> induction a <;> simp [← EReal.coe_sub, ← EReal.coe_add, le_sub_iff_add_le]

private lemma iInf_sub_coe {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨅ i, f i) - (r : EReal) = ⨅ i, (f i - (r : EReal)) := by
  refine le_antisymm
    (le_iInf fun i ↦ EReal.sub_le_sub (iInf_le (fun j ↦ f j) i) (le_refl (r : EReal))) ?_
  rw [le_sub_coe_iff]
  exact le_iInf fun i ↦ le_sub_coe_iff.1 (iInf_le (fun j ↦ f j - (r : EReal)) i)

private lemma neg_sub_coe (a : EReal) (r : ℝ) : -(a - (r : EReal)) = (r : EReal) - a := by
  induction a <;> simp [← EReal.coe_sub, ← EReal.coe_neg]

private lemma neg_iSup {ι : Sort*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, (-f i) := by
  simpa only [EReal.coe_zero, zero_sub] using coe_sub_iSup 0 f

private lemma neg_iInf {ι : Sort*} (f : ι → EReal) : -(⨅ i, f i) = ⨆ i, (-f i) := by
  simpa only [neg_neg] using (congrArg Neg.neg (neg_iSup fun i ↦ -f i)).symm

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) : ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma eq_top_of_forall_coe_le {a : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ a) : a = ⊤ := by
  induction a with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe s => exact absurd (EReal.coe_le_coe_iff.1 (h (s + 1))) (by linarith)
  | top => rfl

end PrivateERealHelpers

/-! ### 1. Standard and `c`-conjugate Fenchel–Lagrange dual definitions -/

section FenchelLagrangeDefs

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- Inner objective `-cConj (primalObj f g) (-w.1, -w.2.1, w.2.2) - cConj (lagrangeTerm h lam) w`
of the standard `c`-conjugate Fenchel–Lagrange dual `(D_{FL})`. -/
@[expose]
def fenchelLagrangeInner (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) : EReal :=
  -EvenlyConvex.cConj (primalObj f g) (-w.1, -w.2.1, w.2.2) -
    EvenlyConvex.cConj (lagrangeTerm h lam) w

/-- Defining formula of `fenchelLagrangeInner`. -/
theorem fenchelLagrangeInner_def (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) :
    fenchelLagrangeInner f g h lam w =
      -EvenlyConvex.cConj (primalObj f g) (-w.1, -w.2.1, w.2.2) -
        EvenlyConvex.cConj (lagrangeTerm h lam) w :=
  rfl

/-- Optimal value `v(D_{FL})` of the standard `c`-conjugate Fenchel–Lagrange dual problem. -/
@[expose]
def fenchelLagrangeDualVal (f g : X → EReal) (h : T → X → EReal) : EReal :=
  ⨆ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) (_ : 0 < w.2.2),
    fenchelLagrangeInner f g h lam w

/-- Defining formula of `fenchelLagrangeDualVal`. -/
theorem fenchelLagrangeDualVal_def (f g : X → EReal) (h : T → X → EReal) :
    fenchelLagrangeDualVal f g h =
      ⨆ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) (_ : 0 < w.2.2),
        fenchelLagrangeInner f g h lam w :=
  rfl

/-- Every feasible dual pair `(lam, w)` with `0 < w.2.2` bounds `fenchelLagrangeDualVal` from
below. -/
theorem le_fenchelLagrangeDualVal (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    {w : StrongDual ℝ X × StrongDual ℝ X × ℝ} (hw : 0 < w.2.2) :
    fenchelLagrangeInner f g h lam w ≤ fenchelLagrangeDualVal f g h :=
  le_iSup_of_le lam (le_iSup_of_le w (le_iSup_of_le hw le_rfl))

/-- Upper-bound characterization of `fenchelLagrangeDualVal`. -/
theorem fenchelLagrangeDualVal_le_iff {f g : X → EReal} {h : T → X → EReal} {a : EReal} :
    fenchelLagrangeDualVal f g h ≤ a ↔
      ∀ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
        0 < w.2.2 → fenchelLagrangeInner f g h lam w ≤ a := by
  simp only [fenchelLagrangeDualVal_def, iSup_le_iff]

/-- Inner objective of the alternative `c`-conjugate Fenchel–Lagrange dual `(D̄_{FL})`. -/
@[expose]
def cConjFenchelLagrangeInner (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) : EReal :=
  (⨅ u ∈ {u | EvenlyConvex.cConj g u ≠ ⊤},
    (EvenlyConvex.cConj g u - EvenlyConvex.cConj f (u.1 - w.1, -w.2.1, w.2.2))) -
    EvenlyConvex.cConj (lagrangeTerm h lam) w

/-- Defining formula of `cConjFenchelLagrangeInner`. -/
theorem cConjFenchelLagrangeInner_def (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) :
    cConjFenchelLagrangeInner f g h lam w =
      (⨅ u ∈ {u | EvenlyConvex.cConj g u ≠ ⊤},
        (EvenlyConvex.cConj g u - EvenlyConvex.cConj f (u.1 - w.1, -w.2.1, w.2.2))) -
        EvenlyConvex.cConj (lagrangeTerm h lam) w :=
  rfl

/-- Optimal value `v(D̄_{FL})` of the alternative `c`-conjugate Fenchel–Lagrange dual problem. -/
@[expose]
def cConjFenchelLagrangeDualVal (f g : X → EReal) (h : T → X → EReal) : EReal :=
  ⨆ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) (_ : 0 < w.2.2),
    cConjFenchelLagrangeInner f g h lam w

/-- Defining formula of `cConjFenchelLagrangeDualVal`. -/
theorem cConjFenchelLagrangeDualVal_def (f g : X → EReal) (h : T → X → EReal) :
    cConjFenchelLagrangeDualVal f g h =
      ⨆ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) (_ : 0 < w.2.2),
        cConjFenchelLagrangeInner f g h lam w :=
  rfl

/-- Every feasible dual pair `(lam, w)` with `0 < w.2.2` bounds `cConjFenchelLagrangeDualVal`
from below. -/
theorem le_cConjFenchelLagrangeDualVal (f g : X → EReal) (h : T → X → EReal) (lam : T →₀ NNReal)
    {w : StrongDual ℝ X × StrongDual ℝ X × ℝ} (hw : 0 < w.2.2) :
    cConjFenchelLagrangeInner f g h lam w ≤ cConjFenchelLagrangeDualVal f g h :=
  le_iSup_of_le lam (le_iSup_of_le w (le_iSup_of_le hw le_rfl))

/-- Upper-bound characterization of `cConjFenchelLagrangeDualVal`. -/
theorem cConjFenchelLagrangeDualVal_le_iff {f g : X → EReal} {h : T → X → EReal} {a : EReal} :
    cConjFenchelLagrangeDualVal f g h ≤ a ↔
      ∀ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
        0 < w.2.2 → cConjFenchelLagrangeInner f g h lam w ≤ a := by
  simp only [cConjFenchelLagrangeDualVal_def, iSup_le_iff]

/-- Weak duality holds for `(P)–(D_{FL})` when `fenchelLagrangeDualVal f g h ≤ primalVal f g h`. -/
def HasFenchelLagrangeWeakDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  fenchelLagrangeDualVal f g h ≤ primalVal f g h

/-- Simp characterization of `HasFenchelLagrangeWeakDuality`. -/
@[simp, grind =]
theorem hasFenchelLagrangeWeakDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasFenchelLagrangeWeakDuality f g h ↔ fenchelLagrangeDualVal f g h ≤ primalVal f g h :=
  Iff.rfl

/-- Weak duality holds for `(P)–(D̄_{FL})` when
`cConjFenchelLagrangeDualVal f g h ≤ primalVal f g h`. -/
def HasCConjFenchelLagrangeWeakDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  cConjFenchelLagrangeDualVal f g h ≤ primalVal f g h

/-- Simp characterization of `HasCConjFenchelLagrangeWeakDuality`. -/
@[simp, grind =]
theorem hasCConjFenchelLagrangeWeakDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasCConjFenchelLagrangeWeakDuality f g h ↔
      cConjFenchelLagrangeDualVal f g h ≤ primalVal f g h :=
  Iff.rfl

/-- Zero duality gap holds for `(P)–(D̄_{FL})` when
`cConjFenchelLagrangeDualVal f g h = primalVal f g h`. -/
def HasCConjFenchelLagrangeZeroDualityGap (f g : X → EReal) (h : T → X → EReal) : Prop :=
  cConjFenchelLagrangeDualVal f g h = primalVal f g h

/-- Simp characterization of `HasCConjFenchelLagrangeZeroDualityGap`. -/
@[simp, grind =]
theorem hasCConjFenchelLagrangeZeroDualityGap_iff {f g : X → EReal} {h : T → X → EReal} :
    HasCConjFenchelLagrangeZeroDualityGap f g h ↔
      cConjFenchelLagrangeDualVal f g h = primalVal f g h :=
  Iff.rfl

/-- The `c`-conjugate Fenchel–Lagrange dual `(D̄_{FL})` is solvable when some multiplier `lam` and
dual triple `w` with `0 < w.2.2` attain `cConjFenchelLagrangeDualVal f g h`. -/
def IsCConjFenchelLagrangeDualSolvable (f g : X → EReal) (h : T → X → EReal) : Prop :=
  ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
    0 < w.2.2 ∧ cConjFenchelLagrangeInner f g h lam w = cConjFenchelLagrangeDualVal f g h

/-- Simp characterization of `IsCConjFenchelLagrangeDualSolvable`. -/
@[simp, grind =]
theorem isCConjFenchelLagrangeDualSolvable_iff {f g : X → EReal} {h : T → X → EReal} :
    IsCConjFenchelLagrangeDualSolvable f g h ↔
      ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
        0 < w.2.2 ∧ cConjFenchelLagrangeInner f g h lam w = cConjFenchelLagrangeDualVal f g h :=
  Iff.rfl

/-- Strong duality holds for `(P)–(D̄_{FL})` when there is zero duality gap and `(D̄_{FL})` is
solvable. -/
def HasCConjFenchelLagrangeStrongDuality (f g : X → EReal) (h : T → X → EReal) : Prop :=
  cConjFenchelLagrangeDualVal f g h = primalVal f g h ∧
    ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
      0 < w.2.2 ∧ cConjFenchelLagrangeInner f g h lam w = primalVal f g h

/-- Simp characterization of `HasCConjFenchelLagrangeStrongDuality`. -/
@[simp, grind =]
theorem hasCConjFenchelLagrangeStrongDuality_iff {f g : X → EReal} {h : T → X → EReal} :
    HasCConjFenchelLagrangeStrongDuality f g h ↔
      cConjFenchelLagrangeDualVal f g h = primalVal f g h ∧
        ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
          0 < w.2.2 ∧ cConjFenchelLagrangeInner f g h lam w = primalVal f g h :=
  Iff.rfl

/-- Strong duality for `(P)–(D̄_{FL})` implies zero duality gap. -/
theorem HasCConjFenchelLagrangeStrongDuality.hasZeroDualityGap {f g : X → EReal}
    {h : T → X → EReal} (hsd : HasCConjFenchelLagrangeStrongDuality f g h) :
    HasCConjFenchelLagrangeZeroDualityGap f g h :=
  hsd.1

/-- Zero duality gap for `(P)–(D̄_{FL})` implies weak duality. -/
theorem HasCConjFenchelLagrangeZeroDualityGap.hasWeakDuality {f g : X → EReal}
    {h : T → X → EReal} (hzg : HasCConjFenchelLagrangeZeroDualityGap f g h) :
    HasCConjFenchelLagrangeWeakDuality f g h :=
  le_of_eq hzg

/-- Strong duality for `(P)–(D̄_{FL})` implies weak duality. -/
theorem HasCConjFenchelLagrangeStrongDuality.hasWeakDuality {f g : X → EReal}
    {h : T → X → EReal} (hsd : HasCConjFenchelLagrangeStrongDuality f g h) :
    HasCConjFenchelLagrangeWeakDuality f g h :=
  hsd.hasZeroDualityGap.hasWeakDuality

/-- Strong duality for `(P)–(D̄_{FL})` implies dual solvability. -/
theorem HasCConjFenchelLagrangeStrongDuality.isDualSolvable {f g : X → EReal}
    {h : T → X → EReal} (hsd : HasCConjFenchelLagrangeStrongDuality f g h) :
    IsCConjFenchelLagrangeDualSolvable f g h :=
  let ⟨lam, w, hw, hval⟩ := hsd.2
  ⟨lam, w, hw, hval.trans hsd.1.symm⟩

/-- Strong duality for `(P)–(D̄_{FL})` holds iff zero duality gap and dual solvability both
hold. -/
theorem hasCConjFenchelLagrangeStrongDuality_iff_zeroDualityGap_and_dualSolvable
    {f g : X → EReal} {h : T → X → EReal} :
    HasCConjFenchelLagrangeStrongDuality f g h ↔
      HasCConjFenchelLagrangeZeroDualityGap f g h ∧ IsCConjFenchelLagrangeDualSolvable f g h :=
  ⟨fun hsd ↦ ⟨hsd.hasZeroDualityGap, hsd.isDualSolvable⟩,
   fun ⟨hzg, lam, w, hw, hval⟩ ↦ ⟨hzg, lam, w, hw, hval.trans hzg⟩⟩

/-- Under weak duality for `(P)–(D̄_{FL})`, attainment of `primalVal f g h` implies strong
duality. -/
theorem HasCConjFenchelLagrangeStrongDuality.of_exists_eq_of_weakDuality {f g : X → EReal}
    {h : T → X → EReal} (hwd : HasCConjFenchelLagrangeWeakDuality f g h)
    (hex : ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
      0 < w.2.2 ∧ cConjFenchelLagrangeInner f g h lam w = primalVal f g h) :
    HasCConjFenchelLagrangeStrongDuality f g h := by
  obtain ⟨lam, w, hw, hval⟩ := hex
  exact ⟨le_antisymm hwd (hval ▸ le_cConjFenchelLagrangeDualVal f g h lam hw), lam, w, hw, hval⟩

end FenchelLagrangeDefs

/-! ### 2. Weak duality and dual equivalence under even convexity -/

section WeakDualityAndEquivalence

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- **Weak duality for the standard Fenchel–Lagrange dual `(D_{FL})`**: when `f` and `h` avoid `⊥`
and `dom f ⊆ dom g`, `fenchelLagrangeDualVal f g h ≤ primalVal f g h`. -/
theorem fenchelLagrangeDualVal_le_primalVal {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) :
    fenchelLagrangeDualVal f g h ≤ primalVal f g h := by
  refine fenchelLagrangeDualVal_le_iff.2 fun lam w _ ↦ le_iInf fun x ↦ ?_
  by_cases hx : x ∈ feasibleSet h
  · rw [TauCeti.erealIndicator_of_mem hx, add_zero]
    rcases eq_or_ne (primalObj f g x) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hntop (primalObj_ne_bot (hf_bot x) (hdom x))
      have hL_le := lagrangeTerm_nonpos_of_mem_feasibleSet hx lam
      obtain ⟨l, hl⟩ := eq_coe_of_ne_top_ne_bot
        (fun htopL ↦ EReal.zero_ne_top (top_le_iff.1 (htopL ▸ hL_le)))
        (lagrangeTerm_ne_bot hh_bot lam x)
      have hl_nonpos : l ≤ 0 := by rwa [hl, EReal.coe_nonpos] at hL_le
      rw [fenchelLagrangeInner_def, hr]
      by_cases h1 : (-w.2.1) x < w.2.2
      · by_cases h2 : w.2.1 x < w.2.2
        · have hn1 : -EvenlyConvex.cConj (primalObj f g) (-w.1, -w.2.1, w.2.2) ≤
              ((-((-w.1) x - r) : ℝ) : EReal) := by
            have hsub := EvenlyConvex.sub_le_cConj (primalObj f g) x (-w.1, -w.2.1, w.2.2)
            rw [EvenlyConvex.cCoupling_of_lt h1, hr, ← EReal.coe_sub] at hsub
            rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hsub
          have hn2 : -EvenlyConvex.cConj (lagrangeTerm h lam) w ≤
              ((-(w.1 x - l) : ℝ) : EReal) := by
            have hsub := EvenlyConvex.sub_le_cConj (lagrangeTerm h lam) x w
            rw [EvenlyConvex.cCoupling_of_lt h2, hl, ← EReal.coe_sub] at hsub
            rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hsub
          rw [sub_eq_add_neg]; refine (add_le_add hn1 hn2).trans ?_
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, neg_apply]; linarith
        · have hsub := EvenlyConvex.sub_le_cConj (lagrangeTerm h lam) x w
          rw [EvenlyConvex.cCoupling_of_le (not_lt.1 h2), hl, EReal.top_sub_coe, top_le_iff] at hsub
          rw [hsub, EReal.sub_top]; exact bot_le
      · have hsub := EvenlyConvex.sub_le_cConj (primalObj f g) x (-w.1, -w.2.1, w.2.2)
        rw [EvenlyConvex.cCoupling_of_le (not_lt.1 h1), hr, EReal.top_sub_coe, top_le_iff] at hsub
        rw [hsub, EReal.neg_top, EReal.bot_sub]; exact bot_le
  · rw [TauCeti.erealIndicator_of_notMem hx,
      EReal.add_top_of_ne_bot (primalObj_ne_bot (hf_bot x) (hdom x))]; exact le_top

/-- **Formula for `(f - g)^c` when `g` is proper and evenly convex**:
`cConj (primalObj f g) (-xStar, -yStar, α) =
  ⨆ u ∈ {u | cConj g u ≠ ⊤}, (cConj f (u.1 - xStar, -yStar, α) - cConj g u)`. -/
theorem cConj_primalObj_eq_iSup_cConj_sub {f g : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g)
    (xStar yStar : StrongDual ℝ X) (α : ℝ) :
    EvenlyConvex.cConj (primalObj f g) (-xStar, -yStar, α) =
      ⨆ u ∈ {u | EvenlyConvex.cConj g u ≠ ⊤},
        (EvenlyConvex.cConj f (u.1 - xStar, -yStar, α) - EvenlyConvex.cConj g u) := by
  have hpoint (x : X) :
      EvenlyConvex.cCoupling x (-xStar, -yStar, α) - primalObj f g x =
        ⨆ u ∈ {u | EvenlyConvex.cConj g u ≠ ⊤},
          ((EvenlyConvex.cCoupling x (u.1 - xStar, -yStar, α) - f x) - EvenlyConvex.cConj g u) := by
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [primalObj_eq_top_of_eq_top hfx, hfx, EReal.sub_top]
      refine le_antisymm bot_le (iSup₂_le fun u hu ↦ ?_)
      obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
        (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top u)
      rw [EReal.sub_top, ha, EReal.bot_sub]
    · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
      obtain ⟨s, hs⟩ := eq_coe_of_ne_top_ne_bot (hdom x hfx) (hg_prop.ne_bot x)
      have hpo : primalObj f g x = ((r - s : ℝ) : EReal) := by
        rw [primalObj_of_ne_top hfx, hr, hs, ← EReal.coe_sub]
      by_cases hlt : (-yStar) x < α
      · have hlhs : EvenlyConvex.cCoupling x (-xStar, -yStar, α) - primalObj f g x =
            ((-xStar x - r : ℝ) : EReal) + g x := by
          rw [EvenlyConvex.cCoupling_of_lt hlt, hpo, hs, ← EReal.coe_sub, ← EReal.coe_add,
            neg_apply, EReal.coe_eq_coe_iff]
          ring
        conv_lhs =>
          rw [hlhs, ← hg_ec.cPrimeConj_cConj_eq hg_prop.ne_bot,
            EvenlyConvex.cPrimeConj_cConj_eq_iSup_dom hg_prop.exists_ne_top x, coe_add_iSup]
        refine iSup_congr fun u ↦ ?_; rw [coe_add_iSup]; refine iSup_congr fun hu ↦ ?_
        obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
          (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top u)
        have hult : u.2.1 x < u.2.2 := by
          by_contra hnot
          have hsub := EvenlyConvex.sub_le_cConj g x u
          rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hnot), hs, EReal.top_sub_coe,
            top_le_iff] at hsub
          exact hu hsub
        rw [EvenlyConvex.cCoupling_of_lt hult, EvenlyConvex.cCoupling_of_lt hlt, hr, ha,
          ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
          sub_apply, EReal.coe_eq_coe_iff]
        ring
      · rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hlt), hpo, EReal.top_sub_coe]
        obtain ⟨u₀, β₀, hminor, _⟩ :=
          EvenlyConvex.exists_cElementary_le_of_lt hg_ec hg_prop.ne_bot
            (by rw [hs, EReal.coe_lt_coe_iff]; exact sub_one_lt s)
        have hu₀_dom : EvenlyConvex.cConj g u₀ ≠ ⊤ := by
          have hle : EvenlyConvex.cConj g u₀ ≤ (β₀ : EReal) := EvenlyConvex.cConj_le fun z ↦ by
            by_cases hcz : u₀.2.1 z < u₀.2.2
            · have hz := hminor z
              rw [EvenlyConvex.cCoupling_of_lt hcz] at hz ⊢
              rcases eq_or_ne (g z) ⊤ with hgz | hgz
              · rw [hgz, EReal.sub_top]; exact bot_le
              · obtain ⟨sz, hsz⟩ := eq_coe_of_ne_top_ne_bot hgz (hg_prop.ne_bot z)
                rw [hsz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz ⊢; linarith
            · have hz := hminor z
              rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hcz), EReal.top_sub_coe] at hz
              rw [top_le_iff.1 hz, EReal.sub_top]; exact bot_le
          exact fun htop_u₀ ↦ EReal.coe_ne_top β₀ (top_le_iff.1 (htop_u₀ ▸ hle))
        obtain ⟨a₀, ha₀⟩ := eq_coe_of_ne_top_ne_bot hu₀_dom
          (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top u₀)
        have hterm : ((EvenlyConvex.cCoupling x (u₀.1 - xStar, -yStar, α) - f x) -
            EvenlyConvex.cConj g u₀) = ⊤ := by
          rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hlt), hr, ha₀, EReal.top_sub_coe,
            EReal.top_sub_coe]
        refine Eq.symm (top_le_iff.1 (le_trans ?_
          (le_iSup_of_le u₀ (le_iSup_of_le (hu₀_dom : u₀ ∈ {u | EvenlyConvex.cConj g u ≠ ⊤})
            le_rfl))))
        rw [hterm]
  rw [EvenlyConvex.cConj_apply]
  conv_lhs => enter [1, x]; rw [hpoint x]
  rw [iSup_comm]; refine iSup_congr fun u ↦ ?_; rw [iSup_comm]; refine iSup_congr fun hu ↦ ?_
  obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
    (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top u)
  rw [ha, EReal.iSup_sub_coe, ← EvenlyConvex.cConj_apply]

/-- **Inner-objective equivalence between `(D_{FL})` and `(D̄_{FL})`**: when `f` avoids `⊥`, `g` is
proper and evenly convex, and `dom f ⊆ dom g`,
`fenchelLagrangeInner f g h lam w = cConjFenchelLagrangeInner f g h lam w`. -/
theorem fenchelLagrangeInner_eq_cConjFenchelLagrangeInner {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g)
    (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) :
    fenchelLagrangeInner f g h lam w = cConjFenchelLagrangeInner f g h lam w := by
  rw [fenchelLagrangeInner_def,
    cConj_primalObj_eq_iSup_cConj_sub hf_bot hg_prop hdom hg_ec w.1 w.2.1 w.2.2, neg_iSup]
  congr 1; refine iInf_congr fun u ↦ ?_; rw [neg_iSup]; refine iInf_congr fun hu ↦ ?_
  obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
    (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_prop.exists_ne_top u)
  rw [ha, neg_sub_coe]

/-- **Dual value equivalence between `(D_{FL})` and `(D̄_{FL})`**: when `f` avoids `⊥`, `g` is
proper and evenly convex, and `dom f ⊆ dom g`,
`fenchelLagrangeDualVal f g h = cConjFenchelLagrangeDualVal f g h`. -/
theorem fenchelLagrangeDualVal_eq_cConjFenchelLagrangeDualVal {f g : X → EReal}
    {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    fenchelLagrangeDualVal f g h = cConjFenchelLagrangeDualVal f g h :=
  iSup_congr fun lam ↦ iSup_congr fun w ↦ iSup_congr fun _ ↦
    fenchelLagrangeInner_eq_cConjFenchelLagrangeInner hf_bot hg_prop hdom hg_ec lam w

/-- **Weak duality for `(P)–(D̄_{FL})` under even convexity of `g`**: when `f` and `h` avoid `⊥`,
`g` is proper and evenly convex, and `dom f ⊆ dom g`,
`cConjFenchelLagrangeDualVal f g h ≤ primalVal f g h`. -/
theorem cConjFenchelLagrangeDualVal_le_primalVal_of_isEvenlyConvexFun {f g : X → EReal}
    {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : TauCeti.IsProper g)
    (hh_bot : ∀ t x, h t x ≠ ⊥) (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    cConjFenchelLagrangeDualVal f g h ≤ primalVal f g h := by
  rw [← fenchelLagrangeDualVal_eq_cConjFenchelLagrangeDualVal hf_bot hg_prop hdom hg_ec]
  exact fenchelLagrangeDualVal_le_primalVal hf_bot hh_bot hdom

/-- Under even convexity of `g` and `dom f ⊆ dom g`, weak duality for `(P)–(D_{FL})` is
equivalent to weak duality for `(P)–(D̄_{FL})`. -/
theorem hasFenchelLagrangeWeakDuality_iff_hasCConjFenchelLagrangeWeakDuality_of_isEvenlyConvexFun
    {f g : X → EReal} {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_prop : TauCeti.IsProper g) (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hg_ec : EvenlyConvex.IsEvenlyConvexFun g) :
    HasFenchelLagrangeWeakDuality f g h ↔ HasCConjFenchelLagrangeWeakDuality f g h := by
  rw [hasFenchelLagrangeWeakDuality_iff, hasCConjFenchelLagrangeWeakDuality_iff,
    fenchelLagrangeDualVal_eq_cConjFenchelLagrangeDualVal hf_bot hg_prop hdom hg_ec]

end WeakDualityAndEquivalence

/-! ### 3. Concrete counterexample to weak duality for `(D̄_{FL})` without even convexity -/

section ConcreteExample61

private lemma strongDual_real_apply (φ : StrongDual ℝ ℝ) (x : ℝ) : φ x = x * φ 1 := by
  have hx : x = x • (1 : ℝ) := by simp
  conv_lhs => rw [hx, map_smul, smul_eq_mul]

private lemma Ici_subset_halfSpace_iff (b α : ℝ) :
    (Set.Ici (0 : ℝ) ⊆ {x : ℝ | b * x < α}) ↔ b ≤ 0 ∧ 0 < α := by
  constructor
  · intro hsub
    have hα : 0 < α := by simpa using hsub (le_refl (0 : ℝ))
    refine ⟨?_, hα⟩
    by_contra hb; rw [not_le] at hb
    have hlt := hsub ((div_pos hα hb).le : α / b ∈ Set.Ici 0)
    rw [mem_ofPred_eq, mul_div_cancel₀ α hb.ne'] at hlt; linarith
  · rintro ⟨hb, hα⟩ x hx
    exact (mul_nonpos_of_nonpos_of_nonneg hb hx).trans_lt hα

private lemma cConj_eq_zero_ite_Ici (φ : ℝ → EReal) (c : ℝ)
    (hdom : {x : ℝ | φ x ≠ ⊤} = Set.Ici (0 : ℝ))
    (hle0 : ∀ (uStar : StrongDual ℝ ℝ) (x : ℝ), uStar 1 ≤ c →
      ((x * uStar 1 : ℝ) : EReal) - φ x ≤ 0)
    (hge0 : ∀ uStar : StrongDual ℝ ℝ, uStar 1 ≤ c →
      (0 : EReal) ≤ TauCeti.fenchelConjugate TauCeti.strongDualPairing φ uStar)
    (hdiv : ∀ (uStar : StrongDual ℝ ℝ) (M : ℝ), c < uStar 1 → ∃ x : ℝ,
      ((M : ℝ) : EReal) ≤ ((x * uStar 1 : ℝ) : EReal) - φ x)
    (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    EvenlyConvex.cConj φ w =
      @ite EReal (w.1 1 ≤ c ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2) (Classical.propDecidable _) 0 ⊤ := by
  rcases w with ⟨uStar, vStar, α⟩
  have hhalf : {x : ℝ | vStar x < α} = {x : ℝ | vStar 1 * x < α} := by
    ext x; rw [mem_ofPred_eq, mem_ofPred_eq, strongDual_real_apply, mul_comm]
  rw [EvenlyConvex.cConj_eq_ite_fenchelConjugate, hdom, hhalf, Ici_subset_halfSpace_iff]
  by_cases hdom' : vStar 1 ≤ 0 ∧ 0 < α
  · rw [ite_eq_left hdom']
    by_cases hu : uStar 1 ≤ c
    · rw [ite_eq_left ⟨hu, hdom'⟩]
      refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun x ↦ ?_)
        (hge0 uStar hu)
      rw [TauCeti.strongDualPairing_apply, strongDual_real_apply]; exact hle0 uStar x hu
    · rw [ite_eq_right (fun h ↦ hu h.1)]
      refine eq_top_of_forall_coe_le fun M ↦ ?_
      obtain ⟨x, hxM⟩ := hdiv uStar M (not_le.1 hu)
      refine hxM.trans ?_
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing φ x uStar
      rwa [TauCeti.strongDualPairing_apply, strongDual_real_apply] at hsub
  · rw [ite_eq_right hdom', ite_eq_right (fun h ↦ hdom' h.2)]

private lemma cConj_example31G_fl (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    EvenlyConvex.cConj example31G w =
      @ite EReal (w.1 1 ≤ 1 ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2) (Classical.propDecidable _) 0 ⊤ := by
  refine cConj_eq_zero_ite_Ici example31G 1 ?_ ?_ ?_ ?_ w
  · ext x; rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [example31G_def, hx, hx.not_ge]
    · rw [mem_ofPred_eq, example31G_def, example22Fun_zero, ← EReal.coe_one, mem_Ici]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ EReal.coe_ne_top 1⟩
    · simp [example31G_def, hx, hx.le]
  · intro uStar x hu; rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [example31G_def, hx]
    · simp [example31G_def, example22Fun_zero, ← EReal.coe_one, ← EReal.coe_neg]
    · rw [example31G_def, example22Fun_of_pos hx, ← EReal.coe_sub, EReal.coe_nonpos]; nlinarith
  · intro uStar hu
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨ε, hε_gt, hε_lt⟩ := EReal.exists_between_coe_real hlt
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hε_lt
    set x : ℝ := (-ε) / (1 - uStar 1 + 1)
    have hx : 0 < x := div_pos (neg_pos.2 hε_lt) (by linarith)
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing example31G x uStar
    rw [TauCeti.strongDualPairing_apply, strongDual_real_apply, example31G_def,
      example22Fun_of_pos hx, ← EReal.coe_sub] at hsub
    have hcontr := EReal.coe_le_coe_iff.1 (hsub.trans hε_gt.le)
    have h1 : x * (1 - uStar 1 + 1) = -ε := div_mul_cancel₀ (-ε) (by linarith)
    nlinarith
  · intro uStar M hu
    set x : ℝ := (max M 0 + 1) / (uStar 1 - 1)
    refine ⟨x, ?_⟩
    rw [example31G_def, example22Fun_of_pos (div_pos (by positivity) (sub_pos.2 hu)),
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmul : x * (uStar 1 - 1) = max M 0 + 1 := div_mul_cancel₀ _ (sub_pos.2 hu).ne'
    linarith [le_max_left M 0]

private lemma cConj_example31F_fl (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    EvenlyConvex.cConj example31F w =
      @ite EReal (w.1 1 ≤ 1 ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2) (Classical.propDecidable _) 0 ⊤ := by
  refine cConj_eq_zero_ite_Ici example31F 1 ?_ ?_ ?_ ?_ w
  · ext x; by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, not_le.1 hx]
  · intro uStar x hu; by_cases hx : 0 ≤ x
    · rw [example31F_of_nonneg hx, ← EReal.coe_sub, EReal.coe_nonpos]; nlinarith
    · rw [example31F_of_neg (not_le.1 hx), EReal.sub_top]; exact bot_le
  · intro uStar _
    have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing example31F 0 uStar
    rwa [TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, example31F_of_nonneg le_rfl,
      EReal.coe_zero, sub_zero] at h0
  · intro uStar M hu
    set x : ℝ := (max M 0 + 1) / (uStar 1 - 1)
    refine ⟨x, ?_⟩
    rw [example31F_of_nonneg (div_pos (by positivity) (sub_pos.2 hu)).le,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmul : x * (uStar 1 - 1) = max M 0 + 1 := div_mul_cancel₀ _ (sub_pos.2 hu).ne'
    linarith [le_max_left M 0]

private lemma cConj_lagrangeTerm_example31H_of_pos {lam : Unit →₀ NNReal}
    (hpos : 0 < (lam () : ℝ)) (w : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ) :
    EvenlyConvex.cConj (lagrangeTerm example31H lam) w =
      @ite EReal (w.1 1 ≤ -(lam () : ℝ) ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2)
        (Classical.propDecidable _) 0 ⊤ := by
  set c : ℝ := (lam () : ℝ)
  have hlag (x : ℝ) : lagrangeTerm example31H lam x = ((c : ℝ) : EReal) * example31H () x := by
    have hlam_eq : lam = Finsupp.single () (lam ()) := Finsupp.ext fun () ↦ by simp
    conv_lhs => rw [hlam_eq, lagrangeTerm_single]
  refine cConj_eq_zero_ite_Ici (lagrangeTerm example31H lam) (-c) ?_ ?_ ?_ ?_ w
  · ext x; rw [mem_ofPred_eq, hlag x, mem_Ici]
    by_cases hx : 0 ≤ x
    · rw [example31H_of_nonneg () hx, ← EReal.coe_mul]
      exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
    · rw [example31H_of_neg () (not_le.1 hx), EReal.coe_mul_top_of_pos hpos]; simp [hx]
  · intro uStar x hu; rw [hlag x]
    by_cases hx : 0 ≤ x
    · rw [example31H_of_nonneg () hx, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_nonpos]; nlinarith
    · rw [example31H_of_neg () (not_le.1 hx), EReal.coe_mul_top_of_pos hpos, EReal.sub_top]
      exact bot_le
  · intro uStar _
    have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (lagrangeTerm example31H lam) 0 uStar
    rwa [TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, hlag 0,
      example31H_of_nonneg () le_rfl, neg_zero, EReal.coe_zero, mul_zero, sub_zero] at h0
  · intro uStar M hu
    set x : ℝ := (max M 0 + 1) / (uStar 1 + c)
    refine ⟨x, ?_⟩
    rw [hlag x, example31H_of_nonneg () (div_pos (by positivity) (by linarith)).le,
      ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmul : x * (uStar 1 + c) = max M 0 + 1 := div_mul_cancel₀ _ (by linarith)
    linarith [le_max_left M 0]

/-- **Example 6.1 (optimal value of `(D̄_{FL})`)**: in the real-line counterexample
`(example31F, example31G, example31H)`, `cConjFenchelLagrangeDualVal` equals `0`. -/
theorem cConjFenchelLagrangeDualVal_example31 :
    cConjFenchelLagrangeDualVal example31F example31G example31H = 0 := by
  refine le_antisymm (cConjFenchelLagrangeDualVal_le_iff.2 fun lam w hw ↦ ?_) ?_
  · rw [cConjFenchelLagrangeInner_def]
    set u₀ : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ := (0, 0, 1)
    have hu₀ : EvenlyConvex.cConj example31G u₀ ≠ ⊤ := by
      rw [cConj_example31G_fl, ite_eq_left (by simp [u₀])]; exact EReal.zero_ne_top
    have hinf_le : (⨅ u ∈ {u | EvenlyConvex.cConj example31G u ≠ ⊤},
        (EvenlyConvex.cConj example31G u -
          EvenlyConvex.cConj example31F (u.1 - w.1, -w.2.1, w.2.2))) ≤
        0 - EvenlyConvex.cConj example31F (-w.1, -w.2.1, w.2.2) := by
      refine (iInf₂_le u₀ hu₀).trans_eq ?_
      rw [cConj_example31G_fl, ite_eq_left (by simp [u₀])]; simp [u₀]
    refine (EReal.sub_le_sub hinf_le le_rfl).trans ?_
    by_cases hlam : lam = 0
    · subst hlam
      rw [show lagrangeTerm example31H (0 : Unit →₀ NNReal) = fun _ ↦ (0 : EReal) from
        funext (lagrangeTerm_zero example31H), ← EReal.coe_zero, EvenlyConvex.cConj_const 0 w]
      by_cases hw0 : w.1 = 0 ∧ w.2.1 = 0 ∧ 0 < w.2.2
      · simp [hw0, cConj_example31F_fl]
      · rw [ite_eq_right hw0, EReal.sub_top]; exact bot_le
    · have hpos : 0 < (lam () : ℝ) :=
        NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h0 ↦ hlam (Finsupp.ext fun () ↦ h0))
      rw [cConj_lagrangeTerm_example31H_of_pos hpos w]
      by_cases hwL : w.1 1 ≤ -(lam () : ℝ) ∧ w.2.1 1 ≤ 0 ∧ 0 < w.2.2
      · rw [ite_eq_left hwL, sub_zero, cConj_example31F_fl]
        by_cases hwF : (-w.1) 1 ≤ 1 ∧ (-w.2.1) 1 ≤ 0 ∧ 0 < w.2.2
        · rw [ite_eq_left hwF]; simp
        · rw [ite_eq_right hwF, EReal.sub_top]; exact bot_le
      · rw [ite_eq_right hwL, EReal.sub_top]; exact bot_le
  · set w₀ : StrongDual ℝ ℝ × StrongDual ℝ ℝ × ℝ := (0, 0, 1)
    refine le_trans ?_ (le_cConjFenchelLagrangeDualVal example31F example31G example31H 0
      (w := w₀) (by simp [w₀]))
    rw [cConjFenchelLagrangeInner_def,
      show lagrangeTerm example31H (0 : Unit →₀ NNReal) = fun _ ↦ (0 : EReal) from
        funext (lagrangeTerm_zero example31H), ← EReal.coe_zero, EvenlyConvex.cConj_const 0 w₀]
    simp only [w₀, zero_lt_one, and_self, ↓reduceIte, neg_zero, EReal.coe_zero, sub_zero]
    refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    have hgu : u.1 1 ≤ 1 ∧ u.2.1 1 ≤ 0 ∧ 0 < u.2.2 := by
      by_contra hnot; exact hu (by rw [cConj_example31G_fl, ite_eq_right hnot])
    rw [cConj_example31G_fl, ite_eq_left hgu, cConj_example31F_fl, ite_eq_left (by simp [hgu.1])]
    simp

/-- **Example 6.1 (failure of weak duality for `(D̄_{FL})`)**: in the real-line counterexample
`(example31F, example31G, example31H)`, `v(D̄_{FL}) = 0 > -1 = v(P)`, so weak duality fails. -/
theorem not_hasCConjFenchelLagrangeWeakDuality_example31 :
    ¬ HasCConjFenchelLagrangeWeakDuality example31F example31G example31H := by
  rw [hasCConjFenchelLagrangeWeakDuality_iff, cConjFenchelLagrangeDualVal_example31,
    primalVal_example31, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num

end ConcreteExample61

/-! ### 4. Auxiliary dual-epigraph set `K''` and Theorem 6.2 -/

section Theorem62

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- Auxiliary dual-epigraph set `K''` (Eq. (19)) governing weak duality, zero
duality gap, and strong duality for `(P)–(D̄_{FL})`. -/
@[expose]
def fenchelLagrangeConjSet (f g : X → EReal) (h : T → X → EReal) :
    Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
  {p | ∃ (lam : T →₀ NNReal) (yStar vStar : StrongDual ℝ X) (α : ℝ),
    0 < α ∧ EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α) ≠ ⊤ ∧
    ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
      EvenlyConvex.cConj (fun x ↦ VariationalAnalysis.erealDomSub (f x)
          (EvenlyConvex.cCoupling x (yStar, vStar, α))) (p.1.1 + w.1, p.1.2.1, p.1.2.2) ≤
        (p.2 : EReal) + (EvenlyConvex.cConj g w -
          EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α))}

/-- Defining set-comprehension formula of `fenchelLagrangeConjSet`. -/
theorem fenchelLagrangeConjSet_def (f g : X → EReal) (h : T → X → EReal) :
    fenchelLagrangeConjSet f g h =
      {p | ∃ (lam : T →₀ NNReal) (yStar vStar : StrongDual ℝ X) (α : ℝ),
        0 < α ∧ EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α) ≠ ⊤ ∧
        ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
          EvenlyConvex.cConj (fun x ↦ VariationalAnalysis.erealDomSub (f x)
              (EvenlyConvex.cCoupling x (yStar, vStar, α))) (p.1.1 + w.1, p.1.2.1, p.1.2.2) ≤
            (p.2 : EReal) + (EvenlyConvex.cConj g w -
              EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α))} :=
  rfl

/-- Membership characterization of `fenchelLagrangeConjSet`. -/
@[simp, grind =]
theorem mem_fenchelLagrangeConjSet_iff {f g : X → EReal} {h : T → X → EReal}
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ fenchelLagrangeConjSet f g h ↔
      ∃ (lam : T →₀ NNReal) (yStar vStar : StrongDual ℝ X) (α : ℝ),
        0 < α ∧ EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α) ≠ ⊤ ∧
        ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
          EvenlyConvex.cConj (fun x ↦ VariationalAnalysis.erealDomSub (f x)
              (EvenlyConvex.cCoupling x (yStar, vStar, α))) (p.1.1 + w.1, p.1.2.1, p.1.2.2) ≤
            (p.2 : EReal) + (EvenlyConvex.cConj g w -
              EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α)) :=
  Iff.rfl

/-- Key `c`-conjugate shift identity on `(uStar, 0, δ)` for `0 < δ`:
`cConj (fun x ↦ erealDomSub (f x) (cCoupling x (yStar, vStar, α))) (uStar, 0, δ) =
  cConj f (uStar + yStar, vStar, α)`. -/
theorem cConj_erealDomSub_cCoupling_zero_zero_pos (f : X → EReal)
    (yStar vStar : StrongDual ℝ X) (α : ℝ) (uStar : StrongDual ℝ X) {δ : ℝ} (hδ : 0 < δ) :
    EvenlyConvex.cConj
        (fun x ↦
          VariationalAnalysis.erealDomSub (f x) (EvenlyConvex.cCoupling x (yStar, vStar, α)))
        (uStar, 0, δ) =
      EvenlyConvex.cConj f (uStar + yStar, vStar, α) := by
  rw [EvenlyConvex.cConj_apply, EvenlyConvex.cConj_apply]; refine iSup_congr fun x ↦ ?_
  rw [EvenlyConvex.cCoupling_of_lt (by simpa using hδ)]
  by_cases hv : vStar x < α
  · rw [EvenlyConvex.cCoupling_of_lt hv, EvenlyConvex.cCoupling_of_lt hv]
    induction f x with
    | bot => rw [VariationalAnalysis.erealDomSub_of_ne_top bot_ne_top]; simp
    | coe r =>
      simp only [VariationalAnalysis.erealDomSub_coe_coe, ← EReal.coe_sub, add_apply,
        EReal.coe_eq_coe_iff]; ring
    | top => simp
  · rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hv), EvenlyConvex.cCoupling_of_le (not_lt.1 hv)]
    induction f x <;> simp [VariationalAnalysis.erealDomSub_of_ne_top]

private lemma cConj_lagrangeTerm_ne_bot {h : T → X → EReal} (hA : (feasibleSet h).Nonempty)
    (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ) :
    EvenlyConvex.cConj (lagrangeTerm h lam) w ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hA
  refine EvenlyConvex.cConj_ne_bot_of_exists_ne_top ⟨x₀, fun htop ↦ ?_⟩ w
  exact EReal.zero_ne_top (top_le_iff.1 (htop ▸ lagrangeTerm_nonpos_of_mem_feasibleSet hx₀ lam))

/-- **Ray characterization of `K''`**: when `feasibleSet h` is nonempty, `δ > 0`, and `β : ℝ`,
`((0, 0, δ), β) ∈ K''` iff there exist `lam : T →₀ NNReal` and `w` with `0 < w.2.2` such that
`-(β : EReal) ≤ cConjFenchelLagrangeInner f g h lam w`. -/
theorem mem_fenchelLagrangeConjSet_zero_zero_pos_iff {f g : X → EReal} {h : T → X → EReal}
    (hf_ex : ∃ x, f x ≠ ⊤) (hg_ex : ∃ x, g x ≠ ⊤) (hA : (feasibleSet h).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (β : ℝ) :
    (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), δ), β) ∈ fenchelLagrangeConjSet f g h ↔
      ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
        0 < w.2.2 ∧ -(β : EReal) ≤ cConjFenchelLagrangeInner f g h lam w := by
  rw [mem_fenchelLagrangeConjSet_iff]
  constructor
  · rintro ⟨lam, yStar, vStar, α, hα, hL_top, hall⟩
    refine ⟨lam, (-yStar, -vStar, α), hα, ?_⟩
    rw [cConjFenchelLagrangeInner_def]
    induction hL : EvenlyConvex.cConj (lagrangeTerm h lam) (-yStar, -vStar, α) with
    | bot => exact absurd hL (cConj_lagrangeTerm_ne_bot hA lam _)
    | top => exact absurd hL hL_top
    | coe l =>
      rw [← EReal.coe_neg, le_sub_coe_iff, ← EReal.coe_add]
      refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
      have hsub := hall u hu; dsimp only at hsub
      rw [zero_add, cConj_erealDomSub_cCoupling_zero_zero_pos f yStar vStar α u.1 hδ, hL] at hsub
      obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
        (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex u)
      have hfu_bot := EvenlyConvex.cConj_ne_bot_of_exists_ne_top hf_ex (u.1 + yStar, vStar, α)
      rw [ha] at hsub ⊢; simp only [sub_neg_eq_add, neg_neg]
      induction hfu : EvenlyConvex.cConj f (u.1 + yStar, vStar, α) with
      | bot => exact absurd hfu hfu_bot
      | top =>
        rw [hfu, ← EReal.coe_sub, ← EReal.coe_add, top_le_iff] at hsub
        exact absurd hsub (EReal.coe_ne_top _)
      | coe r =>
        rw [hfu, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  · rintro ⟨lam, ⟨xStar, yStar, α⟩, hα, hle⟩
    refine ⟨lam, -xStar, -yStar, α, hα, ?_, ?_⟩
    · simp only [neg_neg]; intro htop
      rw [cConjFenchelLagrangeInner_def, htop, EReal.sub_top, ← EReal.coe_neg, le_bot_iff] at hle
      exact EReal.coe_ne_bot (-β) hle
    · simp only [neg_neg]; intro u hu
      rw [zero_add, cConj_erealDomSub_cCoupling_zero_zero_pos f (-xStar) (-yStar) α u.1 hδ,
        ← sub_eq_add_neg, cConjFenchelLagrangeInner_def] at *
      induction hL : EvenlyConvex.cConj (lagrangeTerm h lam) (xStar, yStar, α) with
      | bot => exact absurd hL (cConj_lagrangeTerm_ne_bot hA lam _)
      | top =>
        rw [hL, EReal.sub_top, ← EReal.coe_neg, le_bot_iff] at hle
        exact absurd hle (EReal.coe_ne_bot (-β))
      | coe l =>
        rw [hL, ← EReal.coe_neg, le_sub_coe_iff, ← EReal.coe_add, le_iInf_iff] at hle
        have hlu := le_iInf_iff.1 (hle u) hu
        obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
          (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex u)
        have hfu_bot := EvenlyConvex.cConj_ne_bot_of_exists_ne_top hf_ex (u.1 - xStar, -yStar, α)
        rw [ha] at hlu ⊢
        induction hfu : EvenlyConvex.cConj f (u.1 - xStar, -yStar, α) with
        | bot => exact absurd hfu hfu_bot
        | top =>
          rw [hfu, EReal.sub_top, le_bot_iff] at hlu
          exact absurd hlu (EReal.coe_ne_bot _)
        | coe r =>
          rw [hfu, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hlu
          rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private lemma cConj_primalObj_add_indicator_zero_zero_pos (f g : X → EReal) (h : T → X → EReal)
    {δ : ℝ} (hδ : 0 < δ) :
    EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
        ((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), δ) =
      -primalVal f g h := by
  rw [EvenlyConvex.cConj_apply, primalVal_def, neg_iInf]
  exact iSup_congr fun x ↦ by rw [EvenlyConvex.cCoupling_zero_dual x hδ, zero_sub]

private lemma exists_dual_of_lt_cConjFenchelLagrangeDualVal {f g : X → EReal} {h : T → X → EReal}
    {a : EReal} (ha : a < cConjFenchelLagrangeDualVal f g h) :
    ∃ (lam : T →₀ NNReal) (w : StrongDual ℝ X × StrongDual ℝ X × ℝ),
      0 < w.2.2 ∧ a < cConjFenchelLagrangeInner f g h lam w := by
  simp only [cConjFenchelLagrangeDualVal_def, lt_iSup_iff, exists_prop] at ha; exact ha

/-- **Theorem 6.2 (i) (characterization of weak duality for `(P)–(D̄_{FL})`)**:
`HasCConjFenchelLagrangeWeakDuality f g h` holds if and only if
`K'' ∩ B ⊆ epi (f - g + δ_A)^c ∩ B`. -/
theorem hasCConjFenchelLagrangeWeakDuality_iff_subset {f g : X → EReal} {h : T → X → EReal}
    (hf_ex : ∃ x, f x ≠ ⊤) (hg_ex : ∃ x, g x ≠ ⊤) (hA : (feasibleSet h).Nonempty) :
    HasCConjFenchelLagrangeWeakDuality f g h ↔
      fenchelLagrangeConjSet f g h ∩ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} ⊆
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
            (p.2 : EReal)} ∩
          {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := by
  constructor
  · rintro hwd ⟨⟨_, _, δ⟩, β⟩ ⟨hpK, rfl, rfl, hp22⟩
    refine ⟨?_, rfl, rfl, hp22⟩
    rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h hp22, neg_le_coe_iff,
      EReal.coe_neg]
    obtain ⟨lam, w, hw, hle⟩ :=
      (mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA hp22 β).1 hpK
    exact hle.trans ((le_cConjFenchelLagrangeDualVal f g h lam hw).trans hwd)
  · intro hsub
    by_contra hnot; rw [hasCConjFenchelLagrangeWeakDuality_iff, not_le] at hnot
    obtain ⟨γ, hP_lt, hγ_lt⟩ := EReal.exists_between_coe_real hnot
    obtain ⟨lam, w, hw, hinner_gt⟩ := exists_dual_of_lt_cConjFenchelLagrangeDualVal hγ_lt
    have hmemK : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -γ) ∈
        fenchelLagrangeConjSet f g h ∩ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} :=
      ⟨(mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA one_pos (-γ)).2
        ⟨lam, w, hw, by rw [EReal.coe_neg, neg_neg]; exact hinner_gt.le⟩, rfl, rfl, one_pos⟩
    have hmemE := (hsub hmemK).1
    rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h one_pos, neg_le_coe_iff,
      neg_neg] at hmemE
    exact (hP_lt.trans_le hmemE).false

private lemma fenchelLagrangeConjSet_subset_epigraph_ecoG {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_ex : ∃ x, g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) :
    fenchelLagrangeConjSet f g h ⊆
      {p | EvenlyConvex.cConj
        (fun x ↦ primalObj f (EvenlyConvex.cPrimeConj (EvenlyConvex.cConj g)) x +
          TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤ (p.2 : EReal)} := by
  intro p hp
  rw [mem_ofPred_eq, EvenlyConvex.cConj_le_iff]
  intro x
  by_cases hx : x ∈ feasibleSet h
  · rw [TauCeti.erealIndicator_of_mem hx, add_zero]
    set ecoG : X → EReal := EvenlyConvex.cPrimeConj (EvenlyConvex.cConj g)
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [primalObj_eq_top_of_eq_top hfx, EReal.sub_top]; exact bot_le
    · rcases eq_or_ne (ecoG x) ⊥ with heco_bot | heco_bot
      · rw [primalObj_of_ne_top hfx, heco_bot, sub_eq_add_neg (f x),
          show -(⊥ : EReal) = ⊤ from rfl, EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
        exact bot_le
      · have heco_top : ecoG x ≠ ⊤ := fun htop ↦
          hdom x hfx (top_le_iff.1 (htop ▸ EvenlyConvex.cPrimeConj_cConj_le g x))
        obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
        obtain ⟨s, hs⟩ := eq_coe_of_ne_top_ne_bot heco_top heco_bot
        obtain ⟨lam, yStar, vStar, α, _, hL_top, hall⟩ := mem_fenchelLagrangeConjSet_iff.1 hp
        obtain ⟨l, hl⟩ := eq_coe_of_ne_top_ne_bot hL_top (cConj_lagrangeTerm_ne_bot ⟨x, hx⟩ lam _)
        have ⟨u₀, hu₀⟩ : ∃ u, EvenlyConvex.cConj g u ≠ ⊤ := by
          by_contra hnone; push Not at hnone
          exact heco_bot (by simp [ecoG, EvenlyConvex.cPrimeConj_cConj_eq_iSup_dom hg_ex x, hnone])
        obtain ⟨a₀, ha₀⟩ := eq_coe_of_ne_top_ne_bot hu₀
          (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex u₀)
        have hvx : vStar x < α := by
          by_contra hnot
          have hsub := hall u₀ hu₀
          have hphi_bot : VariationalAnalysis.erealDomSub (f x)
              (EvenlyConvex.cCoupling x (yStar, vStar, α)) = ⊥ := by
            rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hnot), hr,
              VariationalAnalysis.erealDomSub_coe_left, EReal.sub_top]
          rw [EvenlyConvex.cConj_eq_top_of_eq_bot (x := x) hphi_bot _, ha₀, hl, ← EReal.coe_sub,
            ← EReal.coe_add, top_le_iff] at hsub
          exact EReal.coe_ne_top _ hsub
        have hpx : p.1.2.1 x < p.1.2.2 := by
          by_contra hnot
          have hsub := hall u₀ hu₀
          have hs0 := EvenlyConvex.sub_le_cConj
            (fun z ↦ VariationalAnalysis.erealDomSub (f z)
              (EvenlyConvex.cCoupling z (yStar, vStar, α)))
            x (p.1.1 + u₀.1, p.1.2.1, p.1.2.2)
          rw [EvenlyConvex.cCoupling_of_le (w := (p.1.1 + u₀.1, p.1.2.1, p.1.2.2))
              (not_lt.1 hnot), EvenlyConvex.cCoupling_of_lt hvx, hr,
            VariationalAnalysis.erealDomSub_coe_coe, EReal.top_sub_coe, top_le_iff] at hs0
          rw [hs0, ha₀, hl, ← EReal.coe_sub, ← EReal.coe_add, top_le_iff] at hsub
          exact EReal.coe_ne_top _ hsub
        have hL_ge : -yStar x ≤ l := by
          have hlag_le := lagrangeTerm_nonpos_of_mem_feasibleSet hx lam
          have hlag_top : lagrangeTerm h lam x ≠ ⊤ := fun htop ↦
            EReal.zero_ne_top (top_le_iff.1 (htop ▸ hlag_le))
          obtain ⟨lx, hlx⟩ := eq_coe_of_ne_top_ne_bot hlag_top (lagrangeTerm_ne_bot hh_bot lam x)
          have hlx_nonpos : lx ≤ 0 := by rwa [hlx, EReal.coe_nonpos] at hlag_le
          have hvx_neg : (-vStar) x < α := by
            by_contra hnot
            have hsub := EvenlyConvex.sub_le_cConj (lagrangeTerm h lam) x (-yStar, -vStar, α)
            rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hnot), hlx, EReal.top_sub_coe,
              top_le_iff] at hsub
            exact hL_top hsub
          have hsub := EvenlyConvex.sub_le_cConj (lagrangeTerm h lam) x (-yStar, -vStar, α)
          rw [EvenlyConvex.cCoupling_of_lt hvx_neg, hlx, hl, ← EReal.coe_sub, EReal.coe_le_coe_iff,
            neg_apply] at hsub
          linarith
        rw [EvenlyConvex.cCoupling_of_lt hpx, primalObj_of_ne_top hfx, hr, hs,
          ← EReal.coe_sub, ← EReal.coe_sub]
        have hgoal : ((p.1.1 x - r : ℝ) : EReal) + (s : EReal) ≤ (p.2 : EReal) := by
          rw [← hs, show ecoG x = EvenlyConvex.cPrimeConj (EvenlyConvex.cConj g) x from rfl,
            EvenlyConvex.cPrimeConj_cConj_eq_iSup_dom hg_ex x, coe_add_iSup]
          refine iSup_le fun u ↦ ?_; rw [coe_add_iSup]; refine iSup_le fun hu ↦ ?_
          obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hu
            (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex u)
          have hs0 := EvenlyConvex.sub_le_cConj
            (fun z ↦ VariationalAnalysis.erealDomSub (f z)
              (EvenlyConvex.cCoupling z (yStar, vStar, α)))
            x (p.1.1 + u.1, p.1.2.1, p.1.2.2)
          rw [EvenlyConvex.cCoupling_of_lt (w := (p.1.1 + u.1, p.1.2.1, p.1.2.2)) hpx,
            EvenlyConvex.cCoupling_of_lt hvx, hr,
            VariationalAnalysis.erealDomSub_coe_coe, ← EReal.coe_sub] at hs0
          have hcomb := hs0.trans (hall u hu)
          rw [ha, hl, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, add_apply] at hcomb
          by_cases hux : u.2.1 x < u.2.2
          · rw [EvenlyConvex.cCoupling_of_lt hux, ha, ← EReal.coe_sub, ← EReal.coe_add,
              EReal.coe_le_coe_iff]; linarith
          · have hg_bot : g x ≠ ⊥ := fun hbot_g ↦
              hu (EvenlyConvex.cConj_eq_top_of_eq_bot (x := x) hbot_g u)
            obtain ⟨gx, hgx⟩ := eq_coe_of_ne_top_ne_bot (hdom x hfx) hg_bot
            have hsu := EvenlyConvex.sub_le_cConj g x u
            rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hux), hgx, EReal.top_sub_coe,
              top_le_iff] at hsu
            exact absurd hsu hu
        simpa only [← EReal.coe_add, EReal.coe_le_coe_iff, sub_add] using hgoal
  · rw [TauCeti.erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (primalObj_ne_bot (hf_bot x)
      fun hfx htop ↦ hdom x hfx (top_le_iff.1 (htop ▸ EvenlyConvex.cPrimeConj_cConj_le g x))),
      EReal.sub_top]
    exact bot_le

private lemma epigraph_inter_subset_ePrimeConvexSetHull_inter_of_zeroDualityGap
    {f g : X → EReal} {h : T → X → EReal}
    (hf_ex : ∃ x, f x ≠ ⊤) (hg_ex : ∃ x, g x ≠ ⊤) (hA : (feasibleSet h).Nonempty)
    (hzg : HasCConjFenchelLagrangeZeroDualityGap f g h) :
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
        (p.2 : EReal)} ∩
      {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} ⊆
    EvenlyConvex.ePrimeConvexSetHull
        (fenchelLagrangeConjSet f g h ∩ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2}) ∩
      {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := by
  rw [hasCConjFenchelLagrangeZeroDualityGap_iff] at hzg
  induction hP : primalVal f g h with
  | bot =>
    rintro ⟨⟨_, _, δ⟩, β⟩ ⟨hpE, rfl, rfl, hp22⟩
    rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h hp22, hP, EReal.neg_bot,
      top_le_iff] at hpE
    exact absurd hpE (EReal.coe_ne_top β)
  | top =>
    rintro ⟨⟨_, _, δ⟩, β⟩ ⟨_, rfl, rfl, hp22⟩
    refine ⟨EvenlyConvex.subset_ePrimeConvexSetHull _ ⟨?_, rfl, rfl, hp22⟩, rfl, rfl, hp22⟩
    refine (mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA hp22 β).2 ?_
    obtain ⟨lam, w, hw, h3⟩ := exists_dual_of_lt_cConjFenchelLagrangeDualVal
      (a := (-(β - 1 : ℝ) : EReal)) (by rw [hzg, hP]; exact EReal.coe_lt_top _)
    refine ⟨lam, w, hw, le_trans ?_ h3.le⟩
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
  | coe r =>
    have hD_coe : cConjFenchelLagrangeDualVal f g h = (r : EReal) := hzg.trans hP
    have hgt_sub : {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
        p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -r < p.2} ⊆
        fenchelLagrangeConjSet f g h ∩ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := by
      rintro ⟨⟨_, _, δ⟩, β⟩ ⟨rfl, rfl, h22, hβ⟩
      refine ⟨(mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA h22 β).2 ?_,
        rfl, rfl, h22⟩
      obtain ⟨lam, w, hw, h3⟩ := exists_dual_of_lt_cConjFenchelLagrangeDualVal
        (a := ((-β : ℝ) : EReal)) (by rw [hD_coe, EReal.coe_lt_coe_iff]; linarith)
      exact ⟨lam, w, hw, by rw [← EReal.coe_neg]; exact h3.le⟩
    rintro ⟨⟨_, _, δ⟩, β⟩ ⟨hpE, rfl, rfl, hp22⟩
    refine ⟨?_, rfl, rfl, hp22⟩
    have hp_ge : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), δ), β) ∈
        {q : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
          q.1.1 = 0 ∧ q.1.2.1 = 0 ∧ 0 < q.1.2.2 ∧ -r ≤ q.2} := by
      refine ⟨rfl, rfl, hp22, ?_⟩
      rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h hp22, hP,
        ← EReal.coe_neg, EReal.coe_le_coe_iff] at hpE; linarith
    rw [← EvenlyConvex.ePrimeConvexSetHull_zero_zero_pos_gt (E := X) (-r)] at hp_ge
    exact EvenlyConvex.ePrimeConvexSetHull_mono hgt_sub hp_ge

/-- **Theorem 6.2 (ii) (forward inclusion for zero duality gap)**: when `v(P_e) = v(P)` and
zero duality gap holds for `(P)–(D̄_{FL})`, `ePrimeConvexSetHull K'' ∩ B = epi (f - g + δ_A)^c ∩ B`.
-/
theorem ePrimeConvexSetHull_fenchelLagrangeConjSet_inter_eq_of_zeroDualityGap
    {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_ex : ∃ x, f x ≠ ⊤) (hg_ex : ∃ x, g x ≠ ⊤)
    (hA : (feasibleSet h).Nonempty) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hPe : primalVal f (EvenlyConvex.cPrimeConj (EvenlyConvex.cConj g)) h = primalVal f g h)
    (hzg : HasCConjFenchelLagrangeZeroDualityGap f g h) :
    EvenlyConvex.ePrimeConvexSetHull (fenchelLagrangeConjSet f g h) ∩
        {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} =
      {p | EvenlyConvex.cConj
        (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
          (p.2 : EReal)} ∩
        {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨⟨_, _, δ⟩, β⟩ ⟨hpHull, rfl, rfl, hp22⟩
    refine ⟨?_, rfl, rfl, hp22⟩
    have hpE := EvenlyConvex.ePrimeConvexSetHull_min
      (fenchelLagrangeConjSet_subset_epigraph_ecoG hf_bot hg_ex hh_bot hdom)
      (EvenlyConvex.isEPrimeConvexFun_cConj _).isEPrimeConvexSet_epigraph hpHull
    rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h hp22, ← hPe]
    rwa [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f
      (EvenlyConvex.cPrimeConj (EvenlyConvex.cConj g)) h hp22] at hpE
  · intro p hp
    obtain ⟨hpHull, hpB⟩ :=
      epigraph_inter_subset_ePrimeConvexSetHull_inter_of_zeroDualityGap hf_ex hg_ex hA hzg hp
    exact ⟨EvenlyConvex.ePrimeConvexSetHull_mono inter_subset_left hpHull, hpB⟩

/-- **Theorem 6.2 (ii) (ray-intersection form of zero duality gap for `(P)–(D̄_{FL})`)**:
`HasCConjFenchelLagrangeZeroDualityGap f g h` holds if and only if
`ePrimeConvexSetHull (K'' ∩ B) ∩ B = epi (f - g + δ_A)^c ∩ B`. -/
theorem hasCConjFenchelLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_inter_eq
    {f g : X → EReal} {h : T → X → EReal}
    (hf_ex : ∃ x, f x ≠ ⊤) (hg_ex : ∃ x, g x ≠ ⊤) (hA : (feasibleSet h).Nonempty) :
    HasCConjFenchelLagrangeZeroDualityGap f g h ↔
      EvenlyConvex.ePrimeConvexSetHull
          (fenchelLagrangeConjSet f g h ∩ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2}) ∩
          {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
            (p.2 : EReal)} ∩
          {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := by
  let B : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2}
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
        (p.2 : EReal)} ∩ B
  change HasCConjFenchelLagrangeZeroDualityGap f g h ↔
    EvenlyConvex.ePrimeConvexSetHull (fenchelLagrangeConjSet f g h ∩ B) ∩ B = E_P
  constructor
  · intro hzg
    refine Subset.antisymm ?_
      (epigraph_inter_subset_ePrimeConvexSetHull_inter_of_zeroDualityGap hf_ex hg_ex hA hzg)
    rw [hasCConjFenchelLagrangeZeroDualityGap_iff] at hzg
    induction hP : primalVal f g h with
    | bot =>
      have hE_empty : E_P = ∅ := by
        ext ⟨⟨_, _, δ⟩, β⟩
        simp only [E_P, B, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        rintro hle rfl rfl h22
        rw [cConj_primalObj_add_indicator_zero_zero_pos f g h h22, hP, EReal.neg_bot,
          top_le_iff] at hle; exact EReal.coe_ne_top β hle
      have hK_empty : fenchelLagrangeConjSet f g h ∩ B = ∅ := Subset.antisymm (hE_empty ▸
        (hasCConjFenchelLagrangeWeakDuality_iff_subset hf_ex hg_ex hA).1 (le_of_eq hzg))
        (empty_subset _)
      rw [hK_empty, EvenlyConvex.ePrimeConvexSetHull_empty, empty_inter]; exact empty_subset _
    | top =>
      rintro ⟨⟨_, _, δ⟩, β⟩ ⟨_, rfl, rfl, h22⟩; refine ⟨?_, rfl, rfl, h22⟩
      rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h h22, hP, EReal.neg_top]
      exact bot_le
    | coe r =>
      have hE_eq : E_P = {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
          p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -r ≤ p.2} := by
        ext ⟨⟨_, _, δ⟩, β⟩; simp only [E_P, B, mem_inter_iff, mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨hle, rfl, rfl, h22⟩
          rw [cConj_primalObj_add_indicator_zero_zero_pos f g h h22, hP, ← EReal.coe_neg,
            EReal.coe_le_coe_iff] at hle; exact ⟨rfl, rfl, h22, by linarith⟩
        · rintro ⟨rfl, rfl, h22, hβ⟩; refine ⟨?_, rfl, rfl, h22⟩
          rw [cConj_primalObj_add_indicator_zero_zero_pos f g h h22, hP, ← EReal.coe_neg,
            EReal.coe_le_coe_iff]; linarith
      have hE_ep : EvenlyConvex.IsEPrimeConvexSet E_P := by
        rw [hE_eq]; exact EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-r)
      exact fun p ⟨hpHull, _⟩ ↦ EvenlyConvex.ePrimeConvexSetHull_min
        ((hasCConjFenchelLagrangeWeakDuality_iff_subset hf_ex hg_ex hA).1 (le_of_eq hzg))
        hE_ep hpHull
  · intro heq
    have hwd : HasCConjFenchelLagrangeWeakDuality f g h :=
      (hasCConjFenchelLagrangeWeakDuality_iff_subset hf_ex hg_ex hA).2 fun p hp ↦ by
        have hp' : p ∈ EvenlyConvex.ePrimeConvexSetHull (fenchelLagrangeConjSet f g h ∩ B) ∩ B :=
          ⟨EvenlyConvex.subset_ePrimeConvexSetHull _ hp, hp.2⟩
        rwa [heq] at hp'
    rw [hasCConjFenchelLagrangeZeroDualityGap_iff]; refine le_antisymm hwd ?_
    by_contra hnot; rw [not_le] at hnot
    obtain ⟨γ₁, hD_lt, hγ₁_lt⟩ := EReal.exists_between_coe_real hnot
    obtain ⟨γ₂, hγ₁₂, hγ₂_lt⟩ := EReal.exists_between_coe_real hγ₁_lt
    rw [EReal.coe_lt_coe_iff] at hγ₁₂
    have hmemE : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -γ₂) ∈ E_P := by
      refine ⟨?_, rfl, rfl, one_pos⟩
      rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h one_pos,
        neg_le_coe_iff, neg_neg]; exact hγ₂_lt.le
    rw [← heq] at hmemE
    have hK_sub : fenchelLagrangeConjSet f g h ∩ B ⊆
        {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
          p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -γ₁ ≤ p.2} := by
      rintro ⟨⟨_, _, δ⟩, β⟩ ⟨hpK, rfl, rfl, h22⟩; refine ⟨rfl, rfl, h22, ?_⟩
      obtain ⟨lam, w, hw, hle⟩ :=
        (mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA h22 β).1 hpK
      have hle' : -(β : EReal) ≤ (γ₁ : EReal) :=
        hle.trans ((le_cConjFenchelLagrangeDualVal f g h lam hw).trans hD_lt.le)
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hle'; linarith
    have hp_ge := EvenlyConvex.ePrimeConvexSetHull_min hK_sub
      (EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-γ₁)) hmemE.1
    have hle12 : -γ₁ ≤ -γ₂ := hp_ge.2.2.2; linarith

/-- **Theorem 6.2 (iii) (characterization of strong duality for `(P)–(D̄_{FL})`)**:
assuming `primalVal f g h ≠ ⊤`, `HasCConjFenchelLagrangeStrongDuality f g h` holds if and only if
`K'' ∩ B = epi (f - g + δ_A)^c ∩ B`. -/
theorem hasCConjFenchelLagrangeStrongDuality_iff_inter_eq {f g : X → EReal} {h : T → X → EReal}
    (hf_ex : ∃ x, f x ≠ ⊤) (hg_ex : ∃ x, g x ≠ ⊤) (hA : (feasibleSet h).Nonempty)
    (hP_top : primalVal f g h ≠ ⊤) :
    HasCConjFenchelLagrangeStrongDuality f g h ↔
      fenchelLagrangeConjSet f g h ∩ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
            (p.2 : EReal)} ∩
          {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} := by
  let B : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2}
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
        (p.2 : EReal)} ∩ B
  change HasCConjFenchelLagrangeStrongDuality f g h ↔ fenchelLagrangeConjSet f g h ∩ B = E_P
  constructor
  · rintro ⟨hzg, lam, w, hw, hval⟩
    refine Subset.antisymm
      ((hasCConjFenchelLagrangeWeakDuality_iff_subset hf_ex hg_ex hA).1 (le_of_eq hzg)) ?_
    rintro ⟨⟨_, _, δ⟩, β⟩ ⟨hpE, rfl, rfl, h22⟩; refine ⟨?_, rfl, rfl, h22⟩
    rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h h22, neg_le_coe_iff,
      EReal.coe_neg] at hpE
    exact (mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA h22 β).2
      ⟨lam, w, hw, hval ▸ hpE⟩
  · intro heq
    have hwd : HasCConjFenchelLagrangeWeakDuality f g h :=
      (hasCConjFenchelLagrangeWeakDuality_iff_subset hf_ex hg_ex hA).2 (heq ▸ Subset.rfl)
    refine HasCConjFenchelLagrangeStrongDuality.of_exists_eq_of_weakDuality hwd ?_
    induction hP : primalVal f g h with
    | top => exact absurd hP hP_top
    | bot =>
      refine ⟨0, (0, 0, 1), zero_lt_one, ?_⟩
      have hle := (le_cConjFenchelLagrangeDualVal f g h 0 (w := (0, 0, 1)) zero_lt_one).trans hwd
      rwa [hP, le_bot_iff] at hle
    | coe r =>
      have hmemE : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -r) ∈ E_P := by
        refine ⟨?_, rfl, rfl, one_pos⟩
        rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos f g h one_pos, hP,
          ← EReal.coe_neg]
      rw [← heq] at hmemE
      obtain ⟨lam, w, hw, hle⟩ :=
        (mem_fenchelLagrangeConjSet_zero_zero_pos_iff hf_ex hg_ex hA one_pos (-r)).1 hmemE.1
      rw [EReal.coe_neg, neg_neg] at hle
      have hupper := (le_cConjFenchelLagrangeDualVal f g h lam hw).trans hwd
      rw [hP] at hupper; exact ⟨lam, w, hw, le_antisymm hupper hle⟩

end Theorem62

/-! ### 5. Counterexample to the literal converse of Theorem 6.2 (ii) -/

section Theorem62Counterexamples

private def ce62F (p : ℝ × ℝ) : EReal := by
  classical exact if 0 ≤ p.1 ∧ 0 ≤ p.2 then ((-Real.sqrt (p.1 * p.2) : ℝ) : EReal) else ⊤

private lemma ce62F_of_nonneg {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) :
    ce62F p = ((-Real.sqrt (p.1 * p.2) : ℝ) : EReal) := by rw [ce62F]; exact ite_eq_left ⟨h1, h2⟩

private lemma ce62F_of_not_nonneg {p : ℝ × ℝ} (hnot : ¬(0 ≤ p.1 ∧ 0 ≤ p.2)) : ce62F p = ⊤ := by
  rw [ce62F]; exact ite_eq_right hnot

private lemma ce62F_ne_bot (p : ℝ × ℝ) : ce62F p ≠ ⊥ := by
  by_cases h : 0 ≤ p.1 ∧ 0 ≤ p.2
  · exact (ce62F_of_nonneg h.1 h.2).symm ▸ EReal.coe_ne_bot _
  · exact (ce62F_of_not_nonneg h).symm ▸ top_ne_bot

private abbrev ce62Idx : Type := {u : ℝ × ℝ // u.1 < 0 ∧ u.2 < 0 ∧ (1 / 4 : ℝ) ≤ u.1 * u.2}

private lemma ce62F_iSup_swap (x y : ℝ) :
    (⨆ u : ce62Idx, ((u.1.1 * x + u.1.2 * y : ℝ) : EReal)) =
      ⨆ u : ce62Idx, ((u.1.1 * y + u.1.2 * x : ℝ) : EReal) :=
  let sw (u : ce62Idx) : ce62Idx := ⟨(u.1.2, u.1.1), u.2.2.1, u.2.1, by linarith [u.2.2.2]⟩
  le_antisymm
    (iSup_le fun u ↦ le_iSup_of_le (sw u)
      (by rw [show u.1.1 * x + u.1.2 * y = (sw u).1.1 * y + (sw u).1.2 * x by dsimp [sw]; ring]))
    (iSup_le fun u ↦ le_iSup_of_le (sw u)
      (by rw [show u.1.1 * y + u.1.2 * x = (sw u).1.1 * x + (sw u).1.2 * y by dsimp [sw]; ring]))

private lemma ce62F_zero_le_iSup {y : ℝ} (hy : 0 ≤ y) :
    (0 : EReal) ≤ ⨆ u : ce62Idx, ((u.1.1 * 0 + u.1.2 * y : ℝ) : EReal) := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨r, hr_lt, hr_gt⟩ := EReal.exists_between_coe_real hlt
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr_gt
  set a : ℝ := (y + 1) / (4 * (-r)); have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hle := (le_iSup_of_le ⟨(-a, -(1 / (4 * a))), neg_lt_zero.2 ha,
    neg_lt_zero.2 (div_pos one_pos (by positivity)),
    by rw [neg_mul_neg]; field_simp [ha.ne']; exact le_rfl⟩ le_rfl).trans hr_lt.le
  rw [EReal.coe_le_coe_iff, mul_zero, zero_add, neg_mul] at hle
  rw [show 1 / (4 * a) * y = (-r) * (y / (y + 1)) by
    dsimp [a]; field_simp [ha.ne', (by linarith : y + 1 ≠ 0)]] at hle
  have hlt1 : (-r) * (y / (y + 1)) < -r :=
    mul_lt_of_lt_one_right (by linarith) ((div_lt_one (by linarith : 0 < y + 1)).2 (by linarith))
  linarith

private lemma ce62F_neg_eq_top {x y : ℝ} (hx : x < 0) :
    (⊤ : EReal) = ⨆ u : ce62Idx, ((u.1.1 * x + u.1.2 * y : ℝ) : EReal) := by
  refine (eq_top_of_forall_coe_le fun r ↦ ?_).symm
  set a : ℝ := max 1 ((max r 0 + |y| + 1) / (-x)); have ha1 : 1 ≤ a := le_max_left _ _
  refine le_iSup_of_le ⟨(-a, -(1 / (4 * a))), neg_lt_zero.2 (by linarith),
    neg_lt_zero.2 (div_pos one_pos (by positivity)),
    by rw [neg_mul_neg]; field_simp [(by linarith : a ≠ 0)]; exact le_rfl⟩ ?_
  rw [EReal.coe_le_coe_iff]
  have h1 : max r 0 + |y| + 1 ≤ (-a) * x := by
    rw [neg_mul, ← mul_neg]; exact (div_le_iff₀ (neg_pos.2 hx)).1 (le_max_right _ _)
  have hb_pos : 0 < 1 / (4 * a) := by positivity
  have hb_le : 1 / (4 * a) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  nlinarith [neg_abs_le y, le_abs_self y, le_max_left r 0]

private lemma ce62_sqrt_mul_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (y / x) * x = Real.sqrt (x * y) := by
  conv_lhs => arg 2; rw [← Real.sqrt_sq hx.le]
  rw [← Real.sqrt_mul (div_pos hy hx).le]; congr 1; field_simp [hx.ne']

private lemma ce62F_eq_iSup_affine (p : ℝ × ℝ) :
    ce62F p = ⨆ u : ce62Idx, ((u.1.1 * p.1 + u.1.2 * p.2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun u ↦ ?_)
  · by_cases h : 0 ≤ p.1 ∧ 0 ≤ p.2
    · rw [ce62F_of_nonneg h.1 h.2]
      rcases h.1.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, Real.sqrt_zero, neg_zero, EReal.coe_zero]; exact ce62F_zero_le_iSup h.2
      · rcases h.2.eq_or_lt with h2 | h2
        · rw [← h2, mul_zero, Real.sqrt_zero, neg_zero, EReal.coe_zero, ce62F_iSup_swap]
          exact ce62F_zero_le_iSup h.1
        · set a := Real.sqrt (p.2 / p.1) / 2; set b := Real.sqrt (p.1 / p.2) / 2
          have hab : (1 / 4 : ℝ) ≤ (-a) * (-b) := by
            rw [neg_mul_neg]; dsimp [a, b]
            rw [div_mul_div_comm, ← Real.sqrt_mul (div_pos h2 h1).le, div_mul_div_comm,
              mul_comm p.2 p.1, div_self (mul_pos h1 h2).ne', Real.sqrt_one]; norm_num
          refine le_iSup_of_le ⟨(-a, -b), neg_lt_zero.2 (by positivity),
            neg_lt_zero.2 (by positivity), hab⟩ (le_of_eq ?_)
          congr 1; dsimp [a, b]; rw [neg_mul, div_mul_eq_mul_div, ce62_sqrt_mul_eq h1 h2,
            neg_mul, div_mul_eq_mul_div, ce62_sqrt_mul_eq h2 h1, mul_comm p.2 p.1]; ring
    · rw [ce62F_of_not_nonneg h]; rcases not_and_or.1 h with h1 | h2
      · exact (ce62F_neg_eq_top (lt_of_not_ge h1)).le
      · rw [ce62F_iSup_swap]; exact (ce62F_neg_eq_top (lt_of_not_ge h2)).le
  · by_cases h : 0 ≤ p.1 ∧ 0 ≤ p.2
    · rw [ce62F_of_nonneg h.1 h.2, EReal.coe_le_coe_iff]; rcases u with ⟨⟨u₁, u₂⟩, hu₁, hu₂, hub⟩
      have hsq : Real.sqrt (p.1 * p.2) ≤ (-u₁) * p.1 + (-u₂) * p.2 :=
        Real.sqrt_le_iff.2 ⟨by nlinarith [h.1, h.2],
          by nlinarith [sq_nonneg ((-u₁) * p.1 - (-u₂) * p.2), mul_nonneg h.1 h.2]⟩
      linarith
    · rw [ce62F_of_not_nonneg h]; exact le_top

private lemma isEvenlyConvexFun_ce62F : EvenlyConvex.IsEvenlyConvexFun ce62F := by
  rw [show ce62F = fun p ↦ ⨆ u : ce62Idx, (((u.1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    u.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p + (0 : ℝ) : ℝ) : EReal) by
      ext p; rw [ce62F_eq_iSup_affine]; simp [smul_eq_mul]]
  exact EvenlyConvex.isEvenlyConvexFun_iSup fun _ ↦
    EvenlyConvex.isEvenlyConvexFun_continuousAffine _ 0

private def ce62H (_ : Unit) (p : ℝ × ℝ) : EReal := (p.1 : EReal)

private lemma strongDual_prod_apply (φ : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    φ p = p.1 * φ (1, 0) + p.2 * φ (0, 1) := by
  conv_lhs => rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma cConj_ce62F_eq_zero {uStar vStar : StrongDual ℝ (ℝ × ℝ)} {α : ℝ}
    (hv₁ : vStar (1, 0) ≤ 0) (hv₂ : vStar (0, 1) ≤ 0) (hα : 0 < α)
    (hu₁ : uStar (1, 0) < 0) (hu₂ : uStar (0, 1) < 0)
    (hub : (1 / 4 : ℝ) ≤ uStar (1, 0) * uStar (0, 1)) :
    EvenlyConvex.cConj ce62F (uStar, vStar, α) = 0 := by
  refine le_antisymm (EvenlyConvex.cConj_le fun p ↦ ?_) (le_trans (by
    rw [EvenlyConvex.cCoupling_of_lt (by simpa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using hα),
      show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, ce62F_of_nonneg le_rfl le_rfl]; simp)
    (EvenlyConvex.sub_le_cConj ce62F (0, 0) (uStar, vStar, α)))
  by_cases h : 0 ≤ p.1 ∧ 0 ≤ p.2
  · rw [EvenlyConvex.cCoupling_of_lt (by rw [strongDual_prod_apply]; nlinarith [h.1, h.2]),
      ce62F_of_nonneg h.1 h.2, ← EReal.coe_sub, EReal.coe_nonpos, strongDual_prod_apply]
    have hle : ((uStar (1, 0) * p.1 + uStar (0, 1) * p.2 : ℝ) : EReal) ≤ ce62F p :=
      ce62F_eq_iSup_affine p ▸ le_iSup_of_le ⟨(uStar (1, 0), uStar (0, 1)), hu₁, hu₂, hub⟩ le_rfl
    rw [ce62F_of_nonneg h.1 h.2, EReal.coe_le_coe_iff] at hle; linarith
  · rw [ce62F_of_not_nonneg h, EReal.sub_top]; exact bot_le

private lemma cConj_ce62F_eq_top_of_snd_zero {uStar vStar : StrongDual ℝ (ℝ × ℝ)} {α : ℝ}
    (hu₂ : uStar (0, 1) = 0) : EvenlyConvex.cConj ce62F (uStar, vStar, α) = ⊤ := by
  by_cases hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ⊆ {p | vStar p < α}
  · refine eq_top_of_forall_coe_le fun r ↦ le_trans ?_
      (EvenlyConvex.sub_le_cConj ce62F (1, (max r 0 - uStar (1, 0)) ^ 2 + 1) (uStar, vStar, α))
    rw [EvenlyConvex.cCoupling_of_lt (hsub ⟨zero_le_one, by positivity⟩),
      ce62F_of_nonneg zero_le_one (by positivity), ← EReal.coe_sub, EReal.coe_le_coe_iff,
      strongDual_prod_apply, hu₂, mul_zero, add_zero, one_mul, one_mul]
    have hsq : (max r 0 - uStar (1, 0)) ^ 2 ≤ (max r 0 - uStar (1, 0)) ^ 2 + 1 := by linarith
    linarith [Real.le_sqrt_of_sq_le hsq, le_max_left r 0]
  · refine EvenlyConvex.cConj_eq_top_of_not_subset fun hsub' ↦ hsub fun p hp ↦ hsub' ?_
    rw [mem_ofPred_eq, ce62F_of_nonneg hp.1 hp.2]; exact EReal.coe_ne_top _

private lemma cConj_ce62H_lam_ne_top_imp {lam : Unit →₀ NNReal}
    {w : StrongDual ℝ (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) × ℝ}
    (hw : EvenlyConvex.cConj (lagrangeTerm ce62H lam) w ≠ ⊤) : w.1 (0, 1) = 0 := by
  have hlne (p : ℝ × ℝ) : lagrangeTerm ce62H lam p ≠ ⊤ :=
    (lagrangeTerm_ne_top_iff (fun _ _ ↦ EReal.coe_ne_bot _) lam p).2 fun _ _ ↦ EReal.coe_ne_top _
  have hsub (p : ℝ × ℝ) : w.2.1 p < w.2.2 := by
    by_contra hnot
    exact hw <| EvenlyConvex.cConj_eq_top_of_not_subset fun hsub' ↦ hnot (hsub' (hlne p))
  obtain ⟨c, hc⟩ := eq_coe_of_ne_top_ne_bot hw
    (EvenlyConvex.cConj_ne_bot_of_exists_ne_top ⟨(0, 0), hlne _⟩ w)
  by_contra hne
  have hle := EvenlyConvex.sub_le_cConj (lagrangeTerm ce62H lam) (0, (max c 0 + 1) / w.1 (0, 1)) w
  rw [EvenlyConvex.cCoupling_of_lt (hsub _), strongDual_prod_apply, zero_mul, zero_add,
    lagrangeTerm_def, Finsupp.sum] at hle
  simp only [ce62H, EReal.coe_zero, mul_zero, Finset.sum_const_zero, sub_zero, hc,
    EReal.coe_le_coe_iff] at hle
  rw [div_mul_cancel₀ _ hne] at hle; linarith [le_max_left c 0]

private lemma cConj_ce62H_lam_fst_eq_zero {lam : Unit →₀ NNReal} {α : ℝ} (hα : 0 < α) :
    EvenlyConvex.cConj (lagrangeTerm ce62H lam)
      ((lam () : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ, 0, α) = 0 := by
  have hlam (p : ℝ × ℝ) : lagrangeTerm ce62H lam p = (((lam () : ℝ) * p.1 : ℝ) : EReal) := by
    rw [lagrangeTerm_def, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp [ce62H]
  refine le_antisymm (EvenlyConvex.cConj_le fun p ↦ ?_) (le_trans (by
    rw [EvenlyConvex.cCoupling_of_lt (by simpa using hα), hlam (0, 0), mul_zero]; simp)
    (EvenlyConvex.sub_le_cConj (lagrangeTerm ce62H lam) (0, 0) _))
  rw [EvenlyConvex.cCoupling_of_lt (by simpa using hα), hlam p, ← EReal.coe_sub, EReal.coe_nonpos]
  simp [smul_eq_mul]

/-- **Counterexample to the literal converse of Theorem 6.2 (ii)**:
even when `X = ℝ × ℝ`, `f, g, h` are proper and evenly convex with `g = 0`, `dom f ⊆ dom g`,
`(feasibleSet h).Nonempty`, and `primalVal f g h = 0 ≠ ⊤`, one can have
`ePrimeConvexSetHull K'' ∩ B = epi (f - g + δ_A)^c ∩ B` while `v(D̄_{FL}) = ⊥ < 0 = v(P)`,
so `HasCConjFenchelLagrangeZeroDualityGap f g h` fails. -/
theorem exists_ePrimeConvexSetHull_inter_eq_not_zeroDualityGap :
    ∃ (f g : (ℝ × ℝ) → EReal) (h : Unit → (ℝ × ℝ) → EReal),
      TauCeti.IsProper f ∧ EvenlyConvex.IsEvenlyConvexFun f ∧
      TauCeti.IsProper g ∧ EvenlyConvex.IsEvenlyConvexFun g ∧
      (∀ t, TauCeti.IsProper (h t) ∧ EvenlyConvex.IsEvenlyConvexFun (h t)) ∧
      (∀ x, f x ≠ ⊤ → g x ≠ ⊤) ∧ (feasibleSet h).Nonempty ∧ primalVal f g h ≠ ⊤ ∧
      EvenlyConvex.ePrimeConvexSetHull (fenchelLagrangeConjSet f g h) ∩
          {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤
            (p.2 : EReal)} ∩
          {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} ∧
      ¬ HasCConjFenchelLagrangeZeroDualityGap f g h := by
  have hP0 : primalVal ce62F 0 ce62H = 0 := by
    refine le_antisymm ((primalVal_le ce62F 0 ce62H (x := (0, 0)) (fun _ ↦ by simp [ce62H])).trans
        (by simp [primalObj_of_ne_top, ce62F_of_nonneg])) (le_iInf fun p ↦ ?_)
    by_cases hp : p ∈ feasibleSet ce62H
    · rw [TauCeti.erealIndicator_of_mem hp, add_zero]
      by_cases hnn : 0 ≤ p.1 ∧ 0 ≤ p.2
      · rw [primalObj_of_ne_top (by simp [ce62F_of_nonneg hnn.1 hnn.2]),
          ce62F_of_nonneg hnn.1 hnn.2, le_antisymm (by simpa [ce62H] using hp ()) hnn.1,
          zero_mul, Real.sqrt_zero, neg_zero]; simp
      · rw [primalObj_eq_top_of_eq_top (ce62F_of_not_nonneg hnn)]; exact le_top
    · rw [TauCeti.erealIndicator_of_notMem hp,
        EReal.add_top_of_ne_bot (primalObj_ne_bot (ce62F_ne_bot p) fun _ ↦ EReal.coe_ne_top 0)]
      exact le_top
  have hc0 (u : StrongDual ℝ (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) × ℝ) :
      EvenlyConvex.cConj (0 : (ℝ × ℝ) → EReal) u =
        @ite EReal (u.1 = 0 ∧ u.2.1 = 0 ∧ 0 < u.2.2) (Classical.propDecidable _) 0 ⊤ := by
    simpa [show (0 : (ℝ × ℝ) → EReal) = fun _ ↦ ((0 : ℝ) : EReal) from rfl] using
      EvenlyConvex.cConj_const (E := ℝ × ℝ) 0 u
  refine ⟨ce62F, 0, ce62H, TauCeti.isProper_iff.2 ⟨ce62F_ne_bot, (0, 0),
      by simp [ce62F_of_nonneg]⟩, isEvenlyConvexFun_ce62F, TauCeti.isProper_coe 0,
    EvenlyConvex.isEvenlyConvexFun_const 0, fun _ ↦ ⟨TauCeti.isProper_coe _, ?_⟩,
    fun _ _ ↦ EReal.coe_ne_top 0, ⟨(0, 0), fun _ ↦ by simp [ce62H]⟩,
    by rw [hP0]; exact EReal.coe_ne_top 0, ?_, ?_⟩
  · rw [show ce62H () = fun p : ℝ × ℝ ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ p + (0 : ℝ) : ℝ) : EReal)
      by ext p; simp [ce62H]]; exact EvenlyConvex.isEvenlyConvexFun_continuousAffine _ 0
  · refine Subset.antisymm ?_ ?_
    · intro p ⟨hpHull, hpB⟩; refine ⟨?_, hpB⟩
      have hsub := fenchelLagrangeConjSet_subset_epigraph_ecoG (f := ce62F) (g := 0) (h := ce62H)
        ce62F_ne_bot ⟨(0, 0), EReal.coe_ne_top 0⟩ (fun _ _ ↦ EReal.coe_ne_bot _)
        (fun _ _ ↦ EReal.coe_ne_top _)
      have hzero : EvenlyConvex.cPrimeConj (EvenlyConvex.cConj (0 : (ℝ × ℝ) → EReal)) = 0 :=
        (EvenlyConvex.isEvenlyConvexFun_const (0 : EReal)).cPrimeConj_cConj_eq
          (fun _ ↦ EReal.coe_ne_bot _)
      rw [hzero] at hsub; exact EvenlyConvex.ePrimeConvexSetHull_min hsub
        (EvenlyConvex.isEPrimeConvexFun_cConj _).isEPrimeConvexSet_epigraph hpHull
    · rintro ⟨⟨_, _, δ⟩, β⟩ ⟨hpE, rfl, rfl, hδ⟩
      rw [mem_ofPred_eq, cConj_primalObj_add_indicator_zero_zero_pos ce62F 0 ce62H hδ, hP0,
        neg_zero] at hpE
      change (0 : EReal) ≤ (β : EReal) at hpE; rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hpE
      refine ⟨EvenlyConvex.mem_ePrimeConvexSetHull_iff.2 fun K hK hsub ↦ ?_, rfl, rfl, hδ⟩
      obtain ⟨k, hk, rfl⟩ := EvenlyConvex.isEPrimeConvexSet_iff.1 hK
      obtain ⟨D, hkD⟩ := EvenlyConvex.isEPrimeConvexFun_iff.1 hk
      rw [mem_ofPred_eq, hkD]; refine iSup_le fun d ↦ iSup_le fun hdD ↦ ?_
      rw [EvenlyConvex.cCoupling_zero_dual d.1 hδ, zero_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      have h_nonneg : 0 ≤ d.2 := by
        by_contra hneg; push Not at hneg
        set ε : ℝ := -d.2 / (2 * (|d.1.2| + 1))
        have hε : 0 < ε := div_pos (neg_pos.2 hneg) (by positivity)
        set xStarε : StrongDual ℝ (ℝ × ℝ) := (-ε) • ContinuousLinearMap.snd ℝ ℝ ℝ
        set lamε : Unit →₀ NNReal := Finsupp.single () ⟨1 / (4 * ε), by positivity⟩
        have hq_mem : ((xStarε, 0, δ), (0 : ℝ)) ∈ fenchelLagrangeConjSet ce62F 0 ce62H := by
          have hf_eq : -((-1 / (4 * ε) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
              ((lamε () : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
            rw [← neg_smul]; congr 1; dsimp [lamε]; erw [Finsupp.single_eq_same]
            rw [neg_div, neg_neg]; rfl
          have hev : (xStarε + (-1 / (4 * ε) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) =
              -1 / (4 * ε) ∧
              (xStarε + (-1 / (4 * ε) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = -ε := by
            dsimp only [xStarε]; constructor <;>
              (rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_snd',
                ContinuousLinearMap.coe_fst', smul_eq_mul, smul_eq_mul]; dsimp only; ring)
          refine mem_fenchelLagrangeConjSet_iff.2 ⟨lamε,
            (-1 / (4 * ε) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ, 0, 1, one_pos, ?_, ?_⟩
          · rw [neg_zero, hf_eq, cConj_ce62H_lam_fst_eq_zero one_pos]; exact EReal.coe_ne_top 0
          · intro w hw; rw [mem_ofPred_eq, hc0 w] at hw; rw [hc0 w]; split_ifs at hw with hw_cond
            · rw [ite_eq_left hw_cond, hw_cond.1, add_zero, neg_zero, EReal.coe_zero, zero_add,
                hf_eq, cConj_ce62H_lam_fst_eq_zero one_pos, sub_zero,
                cConj_erealDomSub_cCoupling_zero_zero_pos ce62F _ 0 1 xStarε hδ,
                cConj_ce62F_eq_zero le_rfl le_rfl one_pos
                  (hev.1.symm ▸ div_neg_of_neg_of_pos (by norm_num) (by positivity))
                  (hev.2.symm ▸ neg_lt_zero.2 hε)
                  (by rw [hev.1, hev.2]; field_simp [hε.ne']; exact le_rfl)]
            · exact absurd rfl hw
        have hqK := hsub hq_mem; rw [mem_ofPred_eq, hkD] at hqK
        have hterm := (le_iSup_of_le d (le_iSup_of_le hdD le_rfl)).trans hqK
        rw [EvenlyConvex.cCoupling_of_lt (by simpa using hδ), ← EReal.coe_sub] at hterm
        dsimp only at hterm; rw [EReal.coe_le_coe_iff] at hterm
        simp only [xStarε, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, neg_mul] at hterm
        have h2 : ε * |d.1.2| = (-d.2) * (|d.1.2| / (2 * (|d.1.2| + 1))) := by dsimp [ε]; ring
        have h3 : |d.1.2| / (2 * (|d.1.2| + 1)) < 1 :=
          (div_lt_one (by positivity)).2 (by linarith [abs_nonneg d.1.2])
        nlinarith [neg_abs_le d.1.2, le_abs_self d.1.2]
      linarith
  · intro hzg
    have hD_bot : cConjFenchelLagrangeDualVal ce62F 0 ce62H = ⊥ := by
      simp only [cConjFenchelLagrangeDualVal_def, iSup_eq_bot, cConjFenchelLagrangeInner_def]
      intro lam w _
      by_cases hL : EvenlyConvex.cConj (lagrangeTerm ce62H lam) w = ⊤
      · rw [hL, EReal.sub_top]
      · have hu2 := cConj_ce62H_lam_ne_top_imp hL
        have hinf : (⨅ u ∈ {u | EvenlyConvex.cConj (0 : (ℝ × ℝ) → EReal) u ≠ ⊤},
            (EvenlyConvex.cConj (0 : (ℝ × ℝ) → EReal) u -
              EvenlyConvex.cConj ce62F (u.1 - w.1, -w.2.1, w.2.2))) = ⊥ := by
          rw [← le_bot_iff]
          refine (iInf_le_of_le ((0 : StrongDual ℝ (ℝ × ℝ)), (0 : StrongDual ℝ (ℝ × ℝ)), (1 : ℝ))
            (iInf_le_of_le ?_ le_rfl)).trans (le_of_eq ?_)
          · rw [mem_ofPred_eq, hc0, ite_eq_left ⟨rfl, rfl, one_pos⟩]; exact EReal.coe_ne_top 0
          · rw [hc0, ite_eq_left ⟨rfl, rfl, one_pos⟩, zero_sub,
              cConj_ce62F_eq_top_of_snd_zero (by simp [hu2])]; rfl
        obtain ⟨l, hl⟩ := eq_coe_of_ne_top_ne_bot hL
          (cConj_lagrangeTerm_ne_bot (h := ce62H) ⟨(0, 0), fun _ ↦ by simp [ce62H]⟩ lam w)
        rw [hinf, hl, EReal.bot_sub]
    rw [hasCConjFenchelLagrangeZeroDualityGap_iff, hD_bot, hP0] at hzg
    exact EReal.bot_ne_coe 0 hzg

end Theorem62Counterexamples
end Papers.arxiv_2403_11248
end

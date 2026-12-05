module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, Gábor Somlai, "Degree gap of
   polynomials of small range sum", arXiv:2409.16437, https://arxiv.org/abs/2409.16437. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Linarith

/-!
# Range Sums of Polynomials over Prime Fields and Shifted Character Congruences

This module formalizes the foundational polynomial and character-sum identities under standard Lean
axioms for polynomials $f \in \mathbb{F}_p[x]$ whose integer range sum
$\sum_{x \in \mathbb{F}_p} f(x)$ (identifying $\mathbb{F}_p$ with $\{0, 1, \dots, p - 1\} \subset
\mathbb{Z}$) equals $p$.

## Main declarations

- `Papers.arxiv_2409_16437.ProjectiveLine`, `Papers.arxiv_2409_16437.directionOf`,
  `Papers.arxiv_2409_16437.directionSet`, `Papers.arxiv_2409_16437.card_projectiveLine`,
  `Papers.arxiv_2409_16437.directionSet_eq_univ_of_card_gt_prime`: projective line
  $\mathrm{PG}(1, p)$ and the set of directions determined by $S \subseteq \mathbb{F}_p^2$.
- `Papers.arxiv_2409_16437.polyDegLtEquivEval`, `Papers.arxiv_2409_16437.polyDegLtEquivFin`:
  canonical bijections identifying $\{f \in \mathbb{F}_p[X] \mid \deg f \le p - 1\}$ with
  $\mathbb{F}_p \to \mathbb{F}_p$ and $\mathbb{F}_p \to \{0, \dots, p - 1\}$.
- `Papers.arxiv_2409_16437.rangeSum`: integer-valued range sum
  $\sum_{x \in \mathbb{F}_p} \mathrm{val}(f(x)) \in \mathbb{N}$ of
  $f \in (\mathbb{Z}/p\mathbb{Z})[X]$, together with affine-invariance `rangeSum_comp_linear` and
  degree-invariance `natDegree_comp_linear`.
- `Papers.arxiv_2409_16437.rootFinset`, `Papers.arxiv_2409_16437.excessMultiset`: the root set
  $A = \{x \in \mathbb{F}_p \mid f(x) = 0\}$ and excess multiset $B$ containing each
  $x \in \mathbb{F}_p$ with multiplicity $\mathrm{val}(f(x)) - 1$, pointwise decomposition
  `int_val_eval_eq`, homogeneous decomposition `multiset_eq_sum_toFinset_replicate`, and cardinality
  equality `card_excessMultiset_eq_card_rootFinset` when `rangeSum f = p`.
- `Papers.arxiv_2409_16437.sum_pow_zmod`,
  `Papers.arxiv_2409_16437.sum_eval_monomial_sum_eq_neg_coeff`,
  `Papers.arxiv_2409_16437.sum_eval_monomial_sum_modEq_neg_coeff`,
  `Papers.arxiv_2409_16437.sum_eval_eq_neg_coeff_pred`,
  `Papers.arxiv_2409_16437.sum_eval_eq_neg_coeff_pred_of_natDegree_le_prime`: folklore power-sum
  and polynomial-evaluation congruences modulo $p$.
- `Papers.arxiv_2409_16437.sum_pow_rootFinset_eq_excessMultiset`,
  `Papers.arxiv_2409_16437.prod_X_sub_C_eq_of_sum_pow_eq`,
  `Papers.arxiv_2409_16437.pred_prime_le_card_rootFinset_add_natDegree`,
  `Papers.arxiv_2409_16437.eq_one_or_half_pred_le_natDegree`,
  `Papers.arxiv_2409_16437.eq_one_or_pred_le_two_mul_natDegree`,
  `Papers.arxiv_2409_16437.not_dvd_rangeSum_of_natDegree_eq_pred`,
  `Papers.arxiv_2409_16437.half_sub_three_le_card_rootFinset`,
  `Papers.arxiv_2409_16437.int_sub_three_le_two_mul_card_rootFinset`,
  `Papers.arxiv_2409_16437.half_sub_three_le_card_roots`: power-sum coincidence between $A$ and
  $B$, Newton-identity determination of monic polynomials of degree $< p$, Somlai's unconditional
  degree lower bound $\deg f \ge (p - 1)/2$ for non-one polynomials of range sum $p$, and the
  root-count bounds $(p - 3)/2 \le |A| \le (p + 1)/2$ when $\deg f = (p + 1)/2$.
- `Papers.arxiv_2409_16437.finsetQuadSum`, `Papers.arxiv_2409_16437.multisetQuadSum`,
  `Papers.arxiv_2409_16437.sum_quadraticChar_rootFinset_eq_zmod`,
  `Papers.arxiv_2409_16437.finsetQuadSum_rootFinset_eq_zmod`,
  `Papers.arxiv_2409_16437.sum_legendreSym_rootFinset_modEq`: shifted Legendre-symbol congruence
  relating sums over $A$ and $B$ to the top two coefficients of $f$ when $\deg f \le (p + 1)/2$.

## Source correspondence

- Section 1 (`main.tex:127-130`): `polyDegLtEquivEval`, `polyDegLtEquivFin`,
  `eq_one_or_half_pred_le_natDegree`, `eq_one_or_pred_le_two_mul_natDegree`.
- Section 2 (`main.tex:181-202`, `340-348`): `ProjectiveLine`, `directionSet`, `rangeSum`,
  `rootFinset`, `excessMultiset`, `half_sub_three_le_card_rootFinset`,
  `sum_eval_monomial_sum_modEq_neg_coeff`, `card_excessMultiset_eq_card_rootFinset`.
- Section 3 (`main.tex:377-390`, Equation (2)): `finsetQuadSum_rootFinset_eq_zmod`,
  `sum_legendreSym_rootFinset_modEq`.
-/

public section

namespace Papers.arxiv_2409_16437

/-! ### Range sum of a polynomial over `ZMod p` -/

/-- The integer range sum $\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \mathrm{val}(f(x)) \in \mathbb{N}$
of a polynomial $f \in (\mathbb{Z}/p\mathbb{Z})[X]$, identifying each evaluation $f(x)$ with its
canonical representative in $\{0, 1, \dots, p - 1\}$. -/
def rangeSum {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) : ℕ :=
  ∑ x : ZMod p, (f.eval x).val

/-- Definitional unfolding of `rangeSum`. -/
theorem rangeSum_def {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    rangeSum f = ∑ x : ZMod p, (f.eval x).val := by
  rfl

/-- The range sum of the zero polynomial is `0`. -/
@[simp, grind =]
theorem rangeSum_zero {p : ℕ} [NeZero p] : rangeSum (0 : Polynomial (ZMod p)) = 0 := by
  simp [rangeSum]

/-- The range sum of a constant polynomial `C c` over `ZMod p` is `p * c.val`. -/
theorem rangeSum_C {p : ℕ} [NeZero p] (c : ZMod p) :
    rangeSum (Polynomial.C c) = p * c.val := by
  simp [rangeSum, ZMod.card]

/-- The range sum of the constant polynomial `1` over a prime field `ZMod p` equals `p`. -/
@[simp, grind =]
theorem rangeSum_one {p : ℕ} [Fact p.Prime] : rangeSum (1 : Polynomial (ZMod p)) = p := by
  have hp1 : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [← Polynomial.C_1, rangeSum_C, ZMod.val_one, mul_one]

/-- Integer cast of `rangeSum` as the sum in `ℤ` of canonical evaluation representatives. -/
theorem intCast_rangeSum {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    ((rangeSum f : ℕ) : ℤ) = ∑ x : ZMod p, ((f.eval x).val : ℤ) :=
  Nat.cast_sum Finset.univ fun x ↦ (f.eval x).val

/-- Reduction of `rangeSum` modulo `p` equals the field sum of evaluations of `f`. -/
theorem zmodCast_rangeSum {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    ((rangeSum f : ℕ) : ZMod p) = ∑ x : ZMod p, f.eval x := by
  simp [rangeSum, Nat.cast_sum]

/-- Any polynomial over `ZMod p` (`p` prime) with `rangeSum f = p` is nonzero. -/
theorem ne_zero_of_rangeSum_eq_prime {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : rangeSum f = p) : f ≠ 0 := by
  rintro rfl
  rw [rangeSum_zero] at hf
  exact (Fact.out : p.Prime).ne_zero hf.symm

/-- Bijection `x ↦ a * x + b` on a field when `a ≠ 0`. -/
private noncomputable def affineEquiv {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (b : ZMod p) : ZMod p ≃ ZMod p where
  toFun x := a * x + b
  invFun y := a⁻¹ * (y - b)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]

/-- Invariance of `rangeSum` under invertible affine substitutions `x ↦ a * x + b` (`a ≠ 0`). -/
theorem rangeSum_comp_linear {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) {a : ZMod p}
    (ha : a ≠ 0) (b : ZMod p) :
    rangeSum (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) = rangeSum f := by
  simp only [rangeSum, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  exact Equiv.sum_comp (affineEquiv ha b) fun y ↦ (f.eval y).val

/-- Composing with `C a * X + C b` (`a ≠ 0`) over `ZMod p` preserves `natDegree`. -/
theorem natDegree_comp_linear {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) {a : ZMod p}
    (ha : a ≠ 0) (b : ZMod p) :
    (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree = f.natDegree := by
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
    Polynomial.natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩
  rw [Polynomial.natDegree_comp, hlin, mul_one]

/-! ### Root finset `A` and excess multiset `B` -/

/-- The finite set $A = \{x \in \mathbb{Z}/p\mathbb{Z} \mid f(x) = 0\}$ of roots of `f` in
`ZMod p`. -/
def rootFinset {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun x ↦ f.eval x = 0

/-- Definitional unfolding of `rootFinset`. -/
theorem rootFinset_def {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    rootFinset f = Finset.univ.filter fun x ↦ f.eval x = 0 := by
  rfl

/-- Membership characterization for `rootFinset`. -/
@[simp, grind =]
theorem mem_rootFinset_iff {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)} {x : ZMod p} :
    x ∈ rootFinset f ↔ f.eval x = 0 := by
  simp [rootFinset]

/-- For a nonzero polynomial over a prime field `ZMod p`, `rootFinset f` agrees with
`f.roots.toFinset`. -/
theorem rootFinset_eq_toFinset_roots {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f ≠ 0) : rootFinset f = f.roots.toFinset := by
  ext x
  simp [mem_rootFinset_iff, Polynomial.mem_roots hf]

/-- The number of distinct roots of a nonzero polynomial in `ZMod p` is at most the total root
multiplicity `f.roots.card`. -/
theorem card_rootFinset_le_card_roots {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f ≠ 0) : (rootFinset f).card ≤ f.roots.card := by
  rw [rootFinset_eq_toFinset_roots hf]
  exact Multiset.toFinset_card_le f.roots

/-- A nonzero polynomial over a prime field `ZMod p` has at most `f.natDegree` distinct roots. -/
theorem card_rootFinset_le_natDegree {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f ≠ 0) : (rootFinset f).card ≤ f.natDegree :=
  (card_rootFinset_le_card_roots hf).trans (Polynomial.card_roots' f)

/-- Transformation law for `rootFinset` under an invertible affine substitution `x ↦ a * x + b`. -/
theorem rootFinset_comp_linear {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) {a : ZMod p}
    (ha : a ≠ 0) (b : ZMod p) :
    rootFinset (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
      (rootFinset f).image fun y ↦ a⁻¹ * (y - b) := by
  ext x
  simp only [mem_rootFinset_iff, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨a * x + b, hx, ?_⟩
    exact (affineEquiv ha b).left_inv x
  · rintro ⟨y, hy, rfl⟩
    have hxy : a * (a⁻¹ * (y - b)) + b = y := (affineEquiv ha b).right_inv y
    rwa [hxy]

/-- Invertible affine composition preserves the cardinality of `rootFinset`. -/
theorem card_rootFinset_comp_linear {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) {a : ZMod p}
    (ha : a ≠ 0) (b : ZMod p) :
    (rootFinset (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b))).card =
      (rootFinset f).card := by
  rw [rootFinset_comp_linear f ha b]
  exact Finset.card_image_of_injective _ (affineEquiv ha b).symm.injective

/-! ### Polynomial–function bijection and projective directions (`PG(1, p)`) -/

private noncomputable def fermatLagrangePoly {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    Polynomial (ZMod p) :=
  ∑ a : ZMod p, Polynomial.C (g a) * (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1))

private lemma natDegree_fermatLagrangePoly_le {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    (fermatLagrangePoly g).natDegree ≤ p - 1 := by
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun a _ ↦ ?_⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hc : (Polynomial.C (g a)).natDegree = 0 := Polynomial.natDegree_C (g a)
  rw [hc, zero_add]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hlin : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  exact (Nat.mul_le_mul_left (p - 1) hlin).trans_eq (Nat.mul_one _)

private lemma eval_fermatLagrangePoly {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) (x : ZMod p) :
    (fermatLagrangePoly g).eval x = g x := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_ne : p - 1 ≠ 0 := by omega
  have heval_sum : ∀ (s : Finset (ZMod p)) (h : ZMod p → Polynomial (ZMod p)),
      (∑ a ∈ s, h a).eval x = ∑ a ∈ s, (h a).eval x := fun s h ↦
    Finset.induction_on s (by simp) fun a s has ih ↦ by simp [Finset.sum_insert has, ih]
  rw [fermatLagrangePoly, heval_sum]
  have hterm : ∀ a ∈ (Finset.univ : Finset (ZMod p)),
      (Polynomial.C (g a) * (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1))).eval x =
        if a = x then g x else 0 := by
    intro a _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hax : a = x
    · subst hax
      simp [zero_pow hp1_ne]
    · have hsub : x - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hax)
      rw [ZMod.pow_card_sub_one_eq_one hsub, sub_self, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ (hax h).elim]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ x]
  simp

private lemma eq_of_natDegree_le_pred_of_eval_eq {p : ℕ} [Fact p.Prime]
    {f₁ f₂ : Polynomial (ZMod p)} (hd₁ : f₁.natDegree ≤ p - 1) (hd₂ : f₂.natDegree ≤ p - 1)
    (heval : ∀ x : ZMod p, f₁.eval x = f₂.eval x) : f₁ = f₂ := by
  by_contra hne
  have hsub_ne : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hne
  have huniv : rootFinset (f₁ - f₂) = Finset.univ := by
    ext x
    simp [heval x]
  have hdeg_le : (f₁ - f₂).natDegree ≤ p - 1 :=
    (Polynomial.natDegree_sub_le f₁ f₂).trans (max_le hd₁ hd₂)
  have hp_le : p ≤ p - 1 := by
    calc
      p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
      _ = (rootFinset (f₁ - f₂)).card := by rw [huniv]
      _ ≤ (f₁ - f₂).natDegree := card_rootFinset_le_natDegree hsub_ne
      _ ≤ p - 1 := hdeg_le
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  omega

/-- Natural bijection between polynomials over `ZMod p` of degree at most `p - 1` and functions
`ZMod p → ZMod p`, given by polynomial evaluation (`main.tex` lines 127–128). -/
noncomputable def polyDegLtEquivEval (p : ℕ) [Fact p.Prime] :
    {f : Polynomial (ZMod p) // f.natDegree ≤ p - 1} ≃ (ZMod p → ZMod p) where
  toFun f x := f.1.eval x
  invFun g := ⟨fermatLagrangePoly g, natDegree_fermatLagrangePoly_le g⟩
  left_inv f := by
    ext1
    exact eq_of_natDegree_le_pred_of_eval_eq (natDegree_fermatLagrangePoly_le _) f.2
      fun x ↦ eval_fermatLagrangePoly _ x
  right_inv g := funext fun x ↦ eval_fermatLagrangePoly g x

/-- Evaluation of `polyDegLtEquivEval p f` at `x` is `f.1.eval x`. -/
@[simp]
theorem polyDegLtEquivEval_apply {p : ℕ} [Fact p.Prime]
    (f : {f : Polynomial (ZMod p) // f.natDegree ≤ p - 1}) (x : ZMod p) :
    polyDegLtEquivEval p f x = f.1.eval x := by
  rfl

/-- Natural bijection identifying polynomials over `ZMod p` of degree at most `p - 1` with
functions `ZMod p → Fin p` (`{0, 1, ..., p - 1}`; `main.tex` lines 128–129). -/
noncomputable def polyDegLtEquivFin (p : ℕ) [Fact p.Prime] :
    {f : Polynomial (ZMod p) // f.natDegree ≤ p - 1} ≃ (ZMod p → Fin p) :=
  (polyDegLtEquivEval p).trans
    (Equiv.piCongrRight fun _ ↦
      { toFun := fun y ↦ ⟨y.val, ZMod.val_lt y⟩
        invFun := fun k ↦ (k.val : ZMod p)
        left_inv := fun y ↦ ZMod.natCast_zmod_val y
        right_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt) })

/-- Projective equivalence relation on nonzero vectors in `(ZMod p) × (ZMod p)`: two nonzero
vectors are equivalent when one is a nonzero scalar multiple of the other (`main.tex` line 182). -/
def projLineSetoid (p : ℕ) [Fact p.Prime] : Setoid {v : ZMod p × ZMod p // v ≠ 0} where
  r u v := ∃ c : ZMod p, c ≠ 0 ∧ v.1 = (c * u.1.1, c * u.1.2)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact ⟨1, one_ne_zero, by simp⟩
    · rintro u v ⟨c, hc, h⟩
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [h]
      ext <;> dsimp only <;> rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · rintro u v w ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
      refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩
      rw [h₂, h₁]
      ext <;> dsimp only <;> ring

/-- The projective line $\mathrm{PG}(1, p)$ over $\mathbb{F}_p$, defined as the quotient of nonzero
vectors in $\mathbb{F}_p^2$ modulo nonzero scalar multiplication (`main.tex` line 182). -/
def ProjectiveLine (p : ℕ) [Fact p.Prime] : Type :=
  Quotient (projLineSetoid p)

/-- The direction in $\mathrm{PG}(1, p)$ assigned to a nonzero vector `v ∈ (ZMod p)²`. -/
def directionOf {p : ℕ} [Fact p.Prime] (v : ZMod p × ZMod p) (hv : v ≠ 0) : ProjectiveLine p :=
  Quotient.mk (projLineSetoid p) ⟨v, hv⟩

/-- Two nonzero vectors determine the same element of `ProjectiveLine p` if and only if one is a
nonzero scalar multiple of the other (`main.tex` line 182). -/
theorem directionOf_eq_iff {p : ℕ} [Fact p.Prime] {u v : ZMod p × ZMod p}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    directionOf u hu = directionOf v hv ↔ ∃ c : ZMod p, c ≠ 0 ∧ v = (c * u.1, c * u.2) :=
  Quotient.eq

/-- Explicit bijection `ProjectiveLine p ≃ Option (ZMod p)` (`𝔽_p ∪ {∞}`) sending `[x : y]` to
`some (x * y⁻¹)` when `y ≠ 0` and `none` when `y = 0`. -/
noncomputable def projectiveLineEquivOption (p : ℕ) [Fact p.Prime] :
    ProjectiveLine p ≃ Option (ZMod p) where
  toFun := Quotient.lift
    (fun u : {v : ZMod p × ZMod p // v ≠ 0} ↦
      if u.1.2 = 0 then none else some (u.1.1 * u.1.2⁻¹))
    (by
      rintro u v ⟨c, hc, h⟩
      rw [h]
      dsimp only
      by_cases hy : u.1.2 = 0
      · simp [hy]
      · have hcy : c * u.1.2 ≠ 0 := mul_ne_zero hc hy
        simp only [hy, hcy, ↓reduceIte, Option.some.injEq]
        symm
        calc
          (c * u.1.1) * (c * u.1.2)⁻¹ = (c * c⁻¹) * (u.1.1 * u.1.2⁻¹) := by
            rw [mul_inv_rev]
            ring
          _ = u.1.1 * u.1.2⁻¹ := by rw [mul_inv_cancel₀ hc, one_mul])
  invFun o := match o with
    | none => directionOf (1, 0) (by simp)
    | some m => directionOf (m, 1) (by simp)
  left_inv q := by
    refine Quotient.inductionOn q fun u ↦ ?_
    rcases u with ⟨⟨x, y⟩, hxy⟩
    change (match if y = 0 then none else some (x * y⁻¹) with
      | none => directionOf (1, 0) (by simp)
      | some m => directionOf (m, 1) (by simp)) = directionOf (x, y) hxy
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := fun hx0 ↦ hxy (Prod.ext hx0 rfl)
      simp only [↓reduceIte]
      exact (directionOf_eq_iff (by simp) hxy).mpr ⟨x, hx, by simp⟩
    · simp only [hy, ↓reduceIte]
      refine (directionOf_eq_iff (by simp) hxy).mpr ⟨y, hy, ?_⟩
      ext
      · dsimp only
        rw [mul_comm y, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      · simp
  right_inv o := by
    cases o with
    | none =>
      change (if (0 : ZMod p) = 0 then none else some ((1 : ZMod p) * 0⁻¹)) = none
      simp
    | some m =>
      change (if (1 : ZMod p) = 0 then none else some (m * 1⁻¹)) = some m
      simp

noncomputable instance instFintypeProjectiveLine (p : ℕ) [Fact p.Prime] :
    Fintype (ProjectiveLine p) :=
  Fintype.ofEquiv (Option (ZMod p)) (projectiveLineEquivOption p).symm

noncomputable instance instDecidableEqProjectiveLine (p : ℕ) [Fact p.Prime] :
    DecidableEq (ProjectiveLine p) :=
  (projectiveLineEquivOption p).decidableEq

/-- The projective line $\mathrm{PG}(1, p)$ has cardinality `p + 1`. -/
theorem card_projectiveLine (p : ℕ) [Fact p.Prime] :
    Fintype.card (ProjectiveLine p) = p + 1 := by
  rw [Fintype.card_congr (projectiveLineEquivOption p), Fintype.card_option, ZMod.card]

/-- The finite set of directions in $\mathrm{PG}(1, p)$ determined by nonzero differences of
elements of $S \subseteq \mathbb{F}_p^2$ (`main.tex` lines 181–182). -/
noncomputable def directionSet {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p)) :
    Finset (ProjectiveLine p) :=
  Finset.univ.filter fun d ↦
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, ∃ h : s₁ - s₂ ≠ 0, directionOf (s₁ - s₂) h = d

/-- Membership characterization for `directionSet S`. -/
@[simp]
theorem mem_directionSet_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p × ZMod p)}
    {d : ProjectiveLine p} :
    d ∈ directionSet S ↔
      ∃ s₁ ∈ S, ∃ s₂ ∈ S, ∃ h : s₁ - s₂ ≠ 0, directionOf (s₁ - s₂) h = d := by
  simp [directionSet]

/-- Pigeonhole principle for directions: any subset $S \subseteq \mathbb{F}_p^2$ of cardinality
strictly greater than $p$ determines every direction in $\mathrm{PG}(1, p)$. -/
theorem directionSet_eq_univ_of_card_gt_prime {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} (hS : p < S.card) :
    directionSet S = Finset.univ := by
  ext d
  simp only [Finset.mem_univ, iff_true, mem_directionSet_iff]
  refine Quotient.inductionOn d fun u ↦ ?_
  rcases u with ⟨⟨vx, vy⟩, hv⟩
  have hcard_lt : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rwa [Finset.card_univ, ZMod.card]
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, hlin⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (f := fun s : ZMod p × ZMod p ↦ vy * s.1 - vx * s.2)
      (fun _ _ ↦ Finset.mem_univ _)
  have hsub_ne : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨s₁, hs₁, s₂, hs₂, hsub_ne, ?_⟩
  change directionOf (s₁ - s₂) hsub_ne = directionOf (vx, vy) hv
  rw [directionOf_eq_iff]
  have hdet : vy * (s₁ - s₂).1 = vx * (s₁ - s₂).2 := by
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination hlin
  by_cases hvx : vx = 0
  · subst hvx
    have hvy : vy ≠ 0 := fun hy0 ↦ hv (Prod.ext rfl hy0)
    have dx0 : (s₁ - s₂).1 = 0 := by
      have hm : vy * (s₁ - s₂).1 = 0 := by simpa using hdet
      exact (mul_eq_zero.mp hm).resolve_left hvy
    have dy_ne : (s₁ - s₂).2 ≠ 0 := fun dy0 ↦ hsub_ne (Prod.ext dx0 dy0)
    refine ⟨vy * (s₁ - s₂).2⁻¹, mul_ne_zero hvy (inv_ne_zero dy_ne), ?_⟩
    ext
    · simp [dx0]
    · dsimp only
      rw [mul_assoc, inv_mul_cancel₀ dy_ne, mul_one]
  · have dx_ne : (s₁ - s₂).1 ≠ 0 := by
      intro dx0
      rw [dx0, mul_zero] at hdet
      have dy0 : (s₁ - s₂).2 = 0 := (mul_eq_zero.mp hdet.symm).resolve_left hvx
      exact hsub_ne (Prod.ext dx0 dy0)
    refine ⟨vx * (s₁ - s₂).1⁻¹, mul_ne_zero hvx (inv_ne_zero dx_ne), ?_⟩
    ext
    · dsimp only
      rw [mul_assoc, inv_mul_cancel₀ dx_ne, mul_one]
    · dsimp only
      have hmul : vx * (s₁ - s₂).1⁻¹ * (s₁ - s₂).2 =
          (vx * (s₁ - s₂).2) * (s₁ - s₂).1⁻¹ := by ring
      rw [hmul, ← hdet, mul_assoc, mul_inv_cancel₀ dx_ne, mul_one]

/-- The excess multiset $B$ over `ZMod p`, containing each $x \in \mathbb{Z}/p\mathbb{Z}$ with
multiplicity $\mathrm{val}(f(x)) - 1$ (which is positive precisely when $\mathrm{val}(f(x)) > 1$).
-/
def excessMultiset {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) : Multiset (ZMod p) :=
  Finset.univ.sum fun x : ZMod p ↦ Multiset.replicate ((f.eval x).val - 1) x

/-- Definitional unfolding of `excessMultiset`. -/
theorem excessMultiset_def {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) :
    excessMultiset f =
      Finset.univ.sum fun x : ZMod p ↦ Multiset.replicate ((f.eval x).val - 1) x := by
  rfl

/-- Multiplicity of `x` in `excessMultiset f` equals `(f.eval x).val - 1`. -/
@[simp, grind =]
theorem count_excessMultiset {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) (x : ZMod p) :
    (excessMultiset f).count x = (f.eval x).val - 1 := by
  rw [excessMultiset, Multiset.count_sum']
  simp [Multiset.count_replicate]

/-- An element `x` belongs to `excessMultiset f` if and only if `1 < (f.eval x).val`. -/
@[simp, grind =]
theorem mem_excessMultiset_iff {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)} {x : ZMod p} :
    x ∈ excessMultiset f ↔ 1 < (f.eval x).val := by
  rw [← Multiset.count_pos, count_excessMultiset]
  omega

/-- Roots of `f` never belong to `excessMultiset f`. -/
theorem notMem_excessMultiset_of_mem_rootFinset {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)}
    {x : ZMod p} (hx : x ∈ rootFinset f) : x ∉ excessMultiset f := by
  rw [mem_rootFinset_iff] at hx
  simp [mem_excessMultiset_iff, hx]

/-- Transformation law for `excessMultiset` under an invertible affine substitution
`x ↦ a * x + b`. -/
theorem excessMultiset_comp_linear {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) {a : ZMod p}
    (ha : a ≠ 0) (b : ZMod p) :
    excessMultiset (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
      (excessMultiset f).map fun y ↦ a⁻¹ * (y - b) := by
  ext x
  rw [count_excessMultiset]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hinj : Function.Injective (fun y : ZMod p ↦ a⁻¹ * (y - b)) :=
    (affineEquiv ha b).symm.injective
  have hx : x = (fun y : ZMod p ↦ a⁻¹ * (y - b)) (a * x + b) :=
    ((affineEquiv ha b).left_inv x).symm
  conv_rhs => rw [hx, Multiset.count_map_eq_count' _ _ hinj, count_excessMultiset]

/-- Invertible affine composition preserves the cardinality of `excessMultiset`. -/
theorem card_excessMultiset_comp_linear {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    (excessMultiset (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b))).card =
      (excessMultiset f).card := by
  rw [excessMultiset_comp_linear f ha b, Multiset.card_map]

/-- Pointwise integer decomposition of `(f.eval x).val` into `1`, the root indicator on
`rootFinset f`, and the multiplicity in `excessMultiset f`. -/
theorem int_val_eval_eq {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) (x : ZMod p) :
    ((f.eval x).val : ℤ) =
      1 - (if x ∈ rootFinset f then 1 else 0) + ((excessMultiset f).count x : ℤ) := by
  rw [count_excessMultiset]
  by_cases hx : f.eval x = 0
  · simp [mem_rootFinset_iff, hx]
  · have hpos : 1 ≤ (f.eval x).val :=
      Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (f.eval x)).mpr hx)
    simp only [mem_rootFinset_iff, hx, ↓reduceIte]
    omega

/-- Pointwise decomposition in `ZMod p` of `f.eval x` into `1`, the root indicator on
`rootFinset f`, and the multiplicity in `excessMultiset f`. -/
theorem eval_eq_one_sub_ite_add_count {p : ℕ} [NeZero p] (f : Polynomial (ZMod p)) (x : ZMod p) :
    f.eval x =
      1 - (if x ∈ rootFinset f then 1 else 0) + ((excessMultiset f).count x : ZMod p) := by
  have h := congrArg (Int.cast : ℤ → ZMod p) (int_val_eval_eq f x)
  simpa using h

private lemma sum_count_univ {α : Type*} [Fintype α] [DecidableEq α] (M : Multiset α) :
    (∑ x : α, M.count x) = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp_rw [Multiset.count_cons, Finset.sum_add_distrib, ih, Multiset.card_cons]
    simp

private lemma multiset_sum_map_eq_univ_sum {α β : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid β] (M : Multiset α) (g : α → β) :
    (M.map g).sum = ∑ x : α, M.count x • g x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hstep : ∀ x : α, (a ::ₘ M).count x • g x =
        M.count x • g x + (if x = a then g x else 0) := by
      intro x
      rw [Multiset.count_cons]
      split_ifs with hxa <;> simp [add_smul]
    simp_rw [hstep, Finset.sum_add_distrib]
    simp [add_comm]

/-- Whenever `rangeSum f = p`, the total cardinality of `excessMultiset f` equals the number of
distinct roots `(rootFinset f).card`. -/
theorem card_excessMultiset_eq_card_rootFinset {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : rangeSum f = p) : (excessMultiset f).card = (rootFinset f).card := by
  have hsum : (∑ x : ZMod p, ((f.eval x).val : ℤ)) =
      ∑ x : ZMod p,
        (1 - (if x ∈ rootFinset f then (1 : ℤ) else 0) + ((excessMultiset f).count x : ℤ)) :=
    Finset.sum_congr rfl fun x _ ↦ int_val_eval_eq f x
  rw [← intCast_rangeSum, hf] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one, Finset.sum_boole] at hsum
  have hfilt : (Finset.univ.filter fun x ↦ x ∈ rootFinset f) = rootFinset f := by
    ext x
    simp
  rw [hfilt, ← Nat.cast_sum, sum_count_univ] at hsum
  omega

/-! ### Folklore power-sum and leading-coefficient congruences -/

/-- Sum of `n`-th powers over `ZMod p` for `n ≤ p - 1`: equals `-1` when `n = p - 1` and `0`
otherwise. -/
theorem sum_pow_zmod {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : n ≤ p - 1) :
    (∑ x : ZMod p, x ^ n) = if n = p - 1 then -1 else 0 := by
  split_ifs with hnp
  · subst hnp
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp1_ne : p - 1 ≠ 0 := by omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hp1_ne, zero_add]
    have hones : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) = (1 : ZMod p) := by
      intro x hx
      exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl hones, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
  · have hlt' : n < Fintype.card (ZMod p) - 1 := by
      rw [ZMod.card]
      omega
    exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) n hlt'

/-- Summing a truncated monomial expansion `∑ n ∈ range p, a n * x ^ n` over `x : ZMod p` yields
`-a (p - 1)`. -/
theorem sum_eval_monomial_sum_eq_neg_coeff {p : ℕ} [Fact p.Prime] (a : ℕ → ZMod p) :
    (∑ x : ZMod p, ∑ n ∈ Finset.range p, a n * x ^ n) = -a (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ Finset.range p,
      (∑ x : ZMod p, a n * x ^ n) = if n = p - 1 then -a (p - 1) else 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [← Finset.mul_sum, sum_pow_zmod n (by omega)]
    split_ifs with hnp
    · subst hnp
      ring
    · exact mul_zero _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range p) (p - 1)]
  simp [show p - 1 < p by omega]

/-- Integer modular congruence form of the folklore power-sum identity: for integer coefficients
`a n`, summing `∑ n ∈ range p, a n * x ^ n` over `x ∈ {0, ..., p - 1}` is congruent to
`-a (p - 1)` modulo `p`. -/
theorem sum_eval_monomial_sum_modEq_neg_coeff {p : ℕ} [Fact p.Prime] (a : ℕ → ℤ) :
    (∑ x : ZMod p, ∑ n ∈ Finset.range p, a n * (x.val : ℤ) ^ n) ≡ -a (p - 1) [ZMOD (p : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [ZMod.natCast_zmod_val] using sum_eval_monomial_sum_eq_neg_coeff fun n ↦ (a n : ZMod p)

/-- For any polynomial `f` over `ZMod p` of degree at most `p - 1`, the sum of `f.eval x` over
`x : ZMod p` equals `-f.coeff (p - 1)`. -/
theorem sum_eval_eq_neg_coeff_pred {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hd : f.natDegree ≤ p - 1) : (∑ x : ZMod p, f.eval x) = -f.coeff (p - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hlt : f.natDegree < p := by omega
  simp_rw [Polynomial.eval_eq_sum_range' hlt]
  exact sum_eval_monomial_sum_eq_neg_coeff f.coeff

/-- For an odd prime `p` (`p ≠ 2`) and any polynomial `f` over `ZMod p` of degree at most `p`,
the sum of `f.eval x` over `x : ZMod p` still equals `-f.coeff (p - 1)` because `x ^ p = x` and
`∑ x, x = 0` in `ZMod p` for `p ≥ 3`. -/
theorem sum_eval_eq_neg_coeff_pred_of_natDegree_le_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hd : f.natDegree ≤ p) :
    (∑ x : ZMod p, f.eval x) = -f.coeff (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by omega
  have hlt : f.natDegree < p + 1 := Nat.lt_succ_of_le hd
  simp_rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.sum_add_distrib]
  rw [sum_eval_monomial_sum_eq_neg_coeff]
  have hxp : (∑ x : ZMod p, f.coeff p * x ^ p) = 0 := by
    rw [← Finset.mul_sum]
    have hcard : ∀ x : ZMod p, x ^ p = x ^ 1 := fun x ↦ by rw [ZMod.pow_card, pow_one]
    simp_rw [hcard]
    have h1_le : 1 ≤ p - 1 := by omega
    have h1_ne : (1 : ℕ) ≠ p - 1 := by omega
    rw [sum_pow_zmod 1 h1_le]
    simp [h1_ne]
  rw [hxp, add_zero]

/-! ### Power-sum coincidence, Newton's identities, Somlai's theorem, and root-count bounds -/

/-- Whenever `l + f.natDegree < p - 1`, the `l`-th power sum over `rootFinset f` coincides in
`ZMod p` with the `l`-th power sum over `excessMultiset f`. -/
theorem sum_pow_rootFinset_eq_excessMultiset {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    {l : ℕ} (hl : l + f.natDegree < p - 1) :
    (∑ α ∈ rootFinset f, α ^ l) = ((excessMultiset f).map (· ^ l)).sum := by
  have hg_deg : (Polynomial.X ^ l * f).natDegree < p - 1 := by
    calc
      (Polynomial.X ^ l * f).natDegree ≤ (Polynomial.X ^ l).natDegree + f.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ l + f.natDegree := by rw [Polynomial.natDegree_X_pow]
      _ < p - 1 := hl
  have hsum_zero : (∑ x : ZMod p, x ^ l * f.eval x) = 0 := by
    have heval : ∀ x : ZMod p, x ^ l * f.eval x = (Polynomial.X ^ l * f).eval x := fun x ↦ by
      simp
    simp_rw [heval]
    rw [sum_eval_eq_neg_coeff_pred hg_deg.le, Polynomial.coeff_eq_zero_of_natDegree_lt hg_deg,
      neg_zero]
  have hdecomp : ∀ x : ZMod p, x ^ l * f.eval x =
      x ^ l - (if x ∈ rootFinset f then x ^ l else 0) +
        (excessMultiset f).count x • x ^ l := by
    intro x
    rw [eval_eq_one_sub_ite_add_count f x]
    split_ifs <;> simp [nsmul_eq_mul] <;> ring
  simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_zero
  have hl_lt : l < p - 1 := by omega
  have hl_zero : (∑ x : ZMod p, x ^ l) = 0 := by
    rw [sum_pow_zmod l hl_lt.le]
    simp [hl_lt.ne]
  rw [hl_zero, zero_sub,
    ← Finset.sum_filter (s := Finset.univ) (p := fun x ↦ x ∈ rootFinset f),
    ← multiset_sum_map_eq_univ_sum] at hsum_zero
  have hfilt : (Finset.univ.filter fun x ↦ x ∈ rootFinset f) = rootFinset f := by
    ext x
    simp
  rw [hfilt, neg_add_eq_zero] at hsum_zero
  exact hsum_zero

private noncomputable def revRootPoly {R : Type*} [CommRing R] (M : Multiset R) : Polynomial R :=
  (M.map fun a ↦ 1 - Polynomial.C a * Polynomial.X).prod

private lemma revRootPoly_zero {R : Type*} [CommRing R] : revRootPoly (0 : Multiset R) = 1 := by
  simp [revRootPoly]

private lemma revRootPoly_cons {R : Type*} [CommRing R] (a : R) (M : Multiset R) :
    revRootPoly (a ::ₘ M) = (1 - Polynomial.C a * Polynomial.X) * revRootPoly M := by
  simp [revRootPoly]

private lemma coeff_revRootPoly_zero {R : Type*} [CommRing R] (M : Multiset R) :
    (revRootPoly M).coeff 0 = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [revRootPoly_zero]
  | cons a M ih =>
    rw [revRootPoly_cons, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ih]

private lemma coeff_revRootPoly_cons_succ {R : Type*} [CommRing R] (a : R) (M : Multiset R)
    (k : ℕ) :
    (revRootPoly (a ::ₘ M)).coeff (k + 1) =
      (revRootPoly M).coeff (k + 1) - a * (revRootPoly M).coeff k := by
  rw [revRootPoly_cons, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

private lemma natDegree_revRootPoly_le {R : Type*} [CommRing R] (M : Multiset R) :
    (revRootPoly M).natDegree ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [revRootPoly_zero]
  | cons a M ih =>
    rw [revRootPoly_cons, Multiset.card_cons]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin : (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      have hmul : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have hX : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
        simp [hX]
      simpa using hmul
    omega

private lemma sum_coeff_revRootPoly_cons_mul_pow {R : Type*} [CommRing R] (a : R) (M : Multiset R)
    (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (revRootPoly (a ::ₘ M)).coeff (k - j) * a ^ j) =
      (revRootPoly M).coeff k := by
  induction k with
  | zero => simp [coeff_revRootPoly_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one, pow_succ', ← mul_assoc]
    have hpull : (∑ i ∈ Finset.range (k + 1),
        (revRootPoly (a ::ₘ M)).coeff (k + 1 - (i + 1)) * a * a ^ i) =
        a * ∑ i ∈ Finset.range (k + 1), (revRootPoly (a ::ₘ M)).coeff (k - i) * a ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
      ring
    rw [hpull, ih, coeff_revRootPoly_cons_succ]
    ring

private lemma newton_revRootPoly {R : Type*} [CommRing R] (M : Multiset R) (m : ℕ) :
    -(m : R) * (revRootPoly M).coeff m =
      ∑ j ∈ Finset.range m,
        (revRootPoly M).coeff (m - 1 - j) * (M.map (· ^ (j + 1))).sum := by
  induction M using Multiset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k => simp [revRootPoly_zero, Polynomial.coeff_one]
  | cons a M ih =>
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hmap : ∀ j : ℕ, ((a ::ₘ M).map (· ^ (j + 1))).sum =
          a ^ (j + 1) + (M.map (· ^ (j + 1))).sum := fun j ↦ by simp
      simp_rw [hmap, mul_add, Finset.sum_add_distrib]
      have hpartA : (∑ j ∈ Finset.range (k + 1),
          (revRootPoly (a ::ₘ M)).coeff (k - j) * a ^ (j + 1)) =
          a * (revRootPoly M).coeff k := by
        have hrew : (∑ j ∈ Finset.range (k + 1),
            (revRootPoly (a ::ₘ M)).coeff (k - j) * a ^ (j + 1)) =
            a * ∑ j ∈ Finset.range (k + 1), (revRootPoly (a ::ₘ M)).coeff (k - j) * a ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
        rw [hrew, sum_coeff_revRootPoly_cons_mul_pow]
      have hpartB : (∑ j ∈ Finset.range (k + 1),
          (revRootPoly (a ::ₘ M)).coeff (k - j) * (M.map (· ^ (j + 1))).sum) =
          (∑ j ∈ Finset.range (k + 1),
            (revRootPoly M).coeff (k - j) * (M.map (· ^ (j + 1))).sum) -
          a * (∑ j ∈ Finset.range k,
            (revRootPoly M).coeff (k - 1 - j) * (M.map (· ^ (j + 1))).sum) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, coeff_revRootPoly_zero, one_mul]
        have hinner : ∀ j ∈ Finset.range k,
            (revRootPoly (a ::ₘ M)).coeff (k - j) * (M.map (· ^ (j + 1))).sum =
              (revRootPoly M).coeff (k - j) * (M.map (· ^ (j + 1))).sum -
                a * ((revRootPoly M).coeff (k - 1 - j) * (M.map (· ^ (j + 1))).sum) := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hkj : k - j = (k - 1 - j) + 1 := by omega
          rw [hkj, coeff_revRootPoly_cons_succ]
          ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      have ih1 := ih (k + 1)
      simp only [Nat.add_sub_cancel] at ih1
      rw [hpartA, hpartB, ← ih1, ← ih k, coeff_revRootPoly_cons_succ]
      push_cast
      ring

private lemma natDegree_prod_X_sub_C_le {R : Type*} [CommRing R] (M : Multiset R) :
    (M.map fun a ↦ Polynomial.X - Polynomial.C a).prod.natDegree ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      have hX : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
      simpa using hX
    omega

private lemma coeff_prod_X_sub_C_sub {R : Type*} [CommRing R] (M : Multiset R) {m : ℕ}
    (hm : m ≤ M.card) :
    (M.map fun a ↦ Polynomial.X - Polynomial.C a).prod.coeff (M.card - m) =
      (revRootPoly M).coeff m := by
  induction M using Multiset.induction_on generalizing m with
  | empty =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [revRootPoly_zero]
  | cons a M ih =>
    rw [Multiset.card_cons] at hm
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.sub_zero, coeff_revRootPoly_zero, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hgt : (M.map fun x ↦ Polynomial.X - Polynomial.C x).prod.natDegree < M.card + 1 :=
        Nat.lt_succ_of_le (natDegree_prod_X_sub_C_le M)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero]
      simpa [coeff_revRootPoly_zero] using ih (Nat.zero_le M.card)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [Nat.succ_sub_succ_eq_sub, coeff_revRootPoly_cons_succ]
      have hkm : k ≤ M.card := by omega
      rcases hkm.eq_or_lt with hmk | hlt
      · subst hmk
        simp only [Nat.sub_self, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub]
        have hgt : (revRootPoly M).natDegree < M.card + 1 :=
          Nat.lt_succ_of_le (natDegree_revRootPoly_le M)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_sub]
        congr 2
        simpa using ih (le_refl M.card)
      · have hsub : M.card - k = (M.card - (k + 1)) + 1 := by omega
        rw [hsub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          ← hsub, ih hlt, ih hlt.le]

/-- Newton's identity uniqueness over `ZMod p`: two multisets `M₁, M₂` of equal cardinality `< p`
having equal `l`-th power sums for `1 ≤ l ≤ M₁.card` determine the same monic polynomial
`∏ (X - C a)`. -/
theorem prod_X_sub_C_eq_of_sum_pow_eq {p : ℕ} [Fact p.Prime] {M₁ M₂ : Multiset (ZMod p)}
    (hcard : M₁.card = M₂.card) (hlt : M₁.card < p)
    (hpow : ∀ l ∈ Finset.Icc 1 M₁.card,
      (M₁.map (· ^ l)).sum = (M₂.map (· ^ l)).sum) :
    (M₁.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      (M₂.map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
  have hrev : ∀ m ≤ M₁.card, (revRootPoly M₁).coeff m = (revRootPoly M₂).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [coeff_revRootPoly_zero]
      · have hm_lt_p : m < p := hm.trans_lt hlt
        have hm_ne_zero : (m : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) hm_lt_p
        have hneg_ne : -(m : ZMod p) ≠ 0 := neg_ne_zero.mpr hm_ne_zero
        apply mul_left_cancel₀ hneg_ne
        rw [newton_revRootPoly M₁ m, newton_revRootPoly M₂ m]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hprev : m - 1 - j < m := by omega
        rw [ih (m - 1 - j) hprev (hprev.le.trans hm),
          hpow (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  ext n
  by_cases hn : n ≤ M₁.card
  · have hn₁ : n = M₁.card - (M₁.card - n) := (Nat.sub_sub_self hn).symm
    have hn₂ : n = M₂.card - (M₁.card - n) := by omega
    have hm : M₁.card - n ≤ M₁.card := Nat.sub_le _ _
    have hm' : M₁.card - n ≤ M₂.card := by omega
    conv_lhs => rw [hn₁, coeff_prod_X_sub_C_sub M₁ hm, hrev (M₁.card - n) hm]
    conv_rhs => rw [hn₂, coeff_prod_X_sub_C_sub M₂ hm']
  · push Not at hn
    have hgt₁ : (M₁.map fun a ↦ Polynomial.X - Polynomial.C a).prod.natDegree < n :=
      (natDegree_prod_X_sub_C_le M₁).trans_lt hn
    have hgt₂ : (M₂.map fun b ↦ Polynomial.X - Polynomial.C b).prod.natDegree < n :=
      (natDegree_prod_X_sub_C_le M₂).trans_lt (hcard ▸ hn)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt₁,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt₂]

/-- If `f` has degree at most `p - 1`, `rangeSum f = p`, and no roots in `ZMod p`, then `f = 1`. -/
theorem eq_one_of_rootFinset_eq_empty {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hd : f.natDegree ≤ p - 1) (hf : rangeSum f = p) (hroot : rootFinset f = ∅) :
    f = 1 := by
  have hBcard : (excessMultiset f).card = 0 := by
    rw [card_excessMultiset_eq_card_rootFinset hf, hroot, Finset.card_empty]
  have hB : excessMultiset f = 0 := Multiset.card_eq_zero.mp hBcard
  have heval : ∀ x : ZMod p, f.eval x = 1 := by
    intro x
    rw [eval_eq_one_sub_ite_add_count f x, hroot, hB]
    simp
  by_contra hne
  have hsub_ne : f - 1 ≠ 0 := sub_ne_zero.mpr hne
  have huniv : rootFinset (f - 1) = Finset.univ := by
    ext x
    simp [heval x]
  have hdeg_le : (f - 1).natDegree ≤ p - 1 := by
    refine (Polynomial.natDegree_sub_le f 1).trans ?_
    simp [hd]
  have hp_le : p ≤ p - 1 := by
    calc
      p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
      _ = (rootFinset (f - 1)).card := by rw [huniv]
      _ ≤ (f - 1).natDegree := card_rootFinset_le_natDegree hsub_ne
      _ ≤ p - 1 := hdeg_le
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  omega

/-- Every nonconstant polynomial `f` over `ZMod p` of degree at most `p - 1` with `rangeSum f = p`
has at least one root in `ZMod p`. -/
theorem one_le_card_rootFinset {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hd₁ : 1 ≤ f.natDegree) (hd₂ : f.natDegree ≤ p - 1) (hf : rangeSum f = p) :
    1 ≤ (rootFinset f).card := by
  by_contra hlt
  have hempty : rootFinset f = ∅ := Finset.card_eq_zero.mp (by omega)
  have hf1 : f = 1 := eq_one_of_rootFinset_eq_empty hd₂ hf hempty
  subst hf1
  simp at hd₁

/-- Root-degree inequality for polynomials of range sum `p`: if `1 ≤ f.natDegree ≤ p - 1` and
`rangeSum f = p`, then `p - 1 ≤ (rootFinset f).card + f.natDegree`. -/
theorem pred_prime_le_card_rootFinset_add_natDegree {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hd₁ : 1 ≤ f.natDegree) (hd₂ : f.natDegree ≤ p - 1)
    (hf : rangeSum f = p) :
    p - 1 ≤ (rootFinset f).card + f.natDegree := by
  by_contra hlt
  push Not at hlt
  have hpos : 1 ≤ (rootFinset f).card := one_le_card_rootFinset hd₁ hd₂ hf
  obtain ⟨α, hα⟩ := Finset.card_pos.mp hpos
  have hcard : (rootFinset f).val.card = (excessMultiset f).card :=
    (card_excessMultiset_eq_card_rootFinset hf).symm
  have hcard_lt_p : (rootFinset f).val.card < p := by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    change (rootFinset f).card < p
    omega
  have hpow : ∀ l ∈ Finset.Icc 1 (rootFinset f).val.card,
      ((rootFinset f).val.map (· ^ l)).sum = ((excessMultiset f).map (· ^ l)).sum := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hle : l ≤ (rootFinset f).card := hl.2
    have hl_deg : l + f.natDegree < p - 1 := by omega
    exact sum_pow_rootFinset_eq_excessMultiset hl_deg
  have hprod := prod_X_sub_C_eq_of_sum_pow_eq hcard hcard_lt_p hpow
  have heval_zero :
      (((rootFinset f).val.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval α = 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    refine ⟨α, hα, ?_⟩
    simp
  rw [hprod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
    Multiset.mem_map] at heval_zero
  rcases heval_zero with ⟨β, hβ, hβα⟩
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hβα
  subst hβα
  exact notMem_excessMultiset_of_mem_rootFinset hα hβ

/-- Somlai's unconditional degree lower bound (`main.tex` line 130): any polynomial `f` over
`ZMod p` with `rangeSum f = p` satisfies either `f = 1` or `(p - 1) / 2 ≤ f.natDegree`. -/
theorem eq_one_or_half_pred_le_natDegree {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : rangeSum f = p) :
    f = 1 ∨ (p - 1) / 2 ≤ f.natDegree := by
  by_cases hd : f.natDegree ≤ p - 1
  · rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd_pos
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hf ⊢
      rw [rangeSum_C] at hf
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hval : (f.coeff 0).val = 1 := by
        have h1 : p * (f.coeff 0).val = p * 1 := by rw [mul_one, hf]
        exact Nat.eq_of_mul_eq_mul_left hp_pos h1
      have hc : f.coeff 0 = 1 := by
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) hval
        simpa using hcast
      rw [hc, Polynomial.C_1]
    · right
      have hf_ne : f ≠ 0 := ne_zero_of_rangeSum_eq_prime hf
      have hroot := pred_prime_le_card_rootFinset_add_natDegree hd_pos hd hf
      have hle := card_rootFinset_le_natDegree hf_ne
      omega
  · right
    omega

/-- Untruncated form of Somlai's degree lower bound (`main.tex` line 130): for every prime `p`
(including `p = 2`) and every polynomial `f` over `ZMod p` with `rangeSum f = p`, either `f = 1`
or `p - 1 ≤ 2 * f.natDegree`. -/
theorem eq_one_or_pred_le_two_mul_natDegree {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : rangeSum f = p) :
    f = 1 ∨ p - 1 ≤ 2 * f.natDegree := by
  rcases eq_one_or_half_pred_le_natDegree hf with rfl | hdeg
  · exact Or.inl rfl
  · by_cases hd0 : f.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hf ⊢
      rw [rangeSum_C] at hf
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hval : (f.coeff 0).val = 1 :=
        Nat.eq_of_mul_eq_mul_left hp_pos (by rw [mul_one, hf])
      have hc : f.coeff 0 = 1 := by simpa using congrArg (Nat.cast : ℕ → ZMod p) hval
      rw [hc, Polynomial.C_1]
    · right
      rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hp_odd <;> omega

/-- No polynomial `f` over `ZMod p` of exact degree `p - 1` can have `rangeSum f` divisible by
`p`, since `rangeSum f ≡ -f.coeff (p - 1) ≢ 0 (mod p)`. -/
theorem not_dvd_rangeSum_of_natDegree_eq_pred {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hd : f.natDegree = p - 1) :
    ¬ (p ∣ rangeSum f) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlead : f.coeff (p - 1) ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  intro hdvd
  have hz : ((rangeSum f : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (rangeSum f) p).mpr hdvd
  rw [zmodCast_rangeSum, sum_eval_eq_neg_coeff_pred hd.le, neg_eq_zero] at hz
  exact hlead hz

/-- No polynomial `f` over `ZMod p` of exact degree `p - 1` satisfies `rangeSum f = p`. -/
theorem rangeSum_ne_prime_of_natDegree_eq_pred {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hd : f.natDegree = p - 1) :
    rangeSum f ≠ p := by
  intro hf
  apply not_dvd_rangeSum_of_natDegree_eq_pred hd
  rw [hf]

/-- Over `ZMod 3`, no polynomial of degree `(3 + 1) / 2 = 2` has range sum `3` (explaining why
Section 4's small-prime list begins at `p = 5`). -/
theorem not_exists_poly_three_natDegree_two_rangeSum_eq :
    ¬ ∃ f : Polynomial (ZMod 3), f.natDegree = (3 + 1) / 2 ∧ rangeSum f = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rintro ⟨f, hd, hf⟩
  exact rangeSum_ne_prime_of_natDegree_eq_pred (p := 3) hd hf

/-- Lemma 2.1 (`main.tex` lines 189–191, distinct-root form): for every prime `p`, any polynomial
`f` over `ZMod p` of degree `(p + 1) / 2` with `rangeSum f = p` has at least `(p - 3) / 2`
distinct roots in `ZMod p`. -/
theorem half_sub_three_le_card_rootFinset {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hd : f.natDegree = (p + 1) / 2) (hf : rangeSum f = p) :
    (p - 3) / 2 ≤ (rootFinset f).card := by
  by_cases hp : p = 2
  · subst hp
    simp
  · have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp3 : 3 ≤ p := by omega
    have hd₁ : 1 ≤ f.natDegree := by omega
    have hd₂ : f.natDegree ≤ p - 1 := by omega
    have h := pred_prime_le_card_rootFinset_add_natDegree hd₁ hd₂ hf
    omega

/-- Untruncated integer form of Lemma 2.1 (`main.tex` lines 189–191): for every prime `p`, any
polynomial `f` over `ZMod p` of degree `(p + 1) / 2` with `rangeSum f = p` satisfies
`(p : ℤ) - 3 ≤ 2 * ((rootFinset f).card : ℤ)`. -/
theorem int_sub_three_le_two_mul_card_rootFinset {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hd : f.natDegree = (p + 1) / 2) (hf : rangeSum f = p) :
    (p : ℤ) - 3 ≤ 2 * ((rootFinset f).card : ℤ) := by
  by_cases hp : p = 2
  · subst hp
    exact (rangeSum_ne_prime_of_natDegree_eq_pred (p := 2) hd hf).elim
  · have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h := half_sub_three_le_card_rootFinset hd hf
    omega

/-- Any polynomial `f` over `ZMod p` of degree `(p + 1) / 2` has at most `(p + 1) / 2` distinct
roots in `ZMod p`. -/
theorem card_rootFinset_le_half_add_one {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hd : f.natDegree = (p + 1) / 2) :
    (rootFinset f).card ≤ (p + 1) / 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  exact (card_rootFinset_le_natDegree hf_ne).trans_eq hd

/-- Any polynomial `f` over `ZMod p` of degree `(p + 1) / 2` has at most `(p + 3) / 2` distinct
roots in `ZMod p`. -/
theorem card_rootFinset_le_half_add_three {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hd : f.natDegree = (p + 1) / 2) :
    (rootFinset f).card ≤ (p + 3) / 2 :=
  (card_rootFinset_le_half_add_one hd).trans (by omega)

/-- Lemma 2.1 (`main.tex` lines 189–191, multiplicity form): for every prime `p`, any polynomial
`f` over `ZMod p` of degree `(p + 1) / 2` with `rangeSum f = p` has at least `(p - 3) / 2` roots
counted with multiplicity. -/
theorem half_sub_three_le_card_roots {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hd : f.natDegree = (p + 1) / 2) (hf : rangeSum f = p) :
    (p - 3) / 2 ≤ f.roots.card :=
  (half_sub_three_le_card_rootFinset hd hf).trans
    (card_rootFinset_le_card_roots (ne_zero_of_rangeSum_eq_prime hf))

/-! ### Shifted quadratic-character sums and congruence identity -/

/-- Shifted quadratic-character sum $\sum_{\alpha \in A} \left(\frac{\alpha - \gamma}{p}\right)$
over a finite subset $A \subseteq \mathbb{Z}/p\mathbb{Z}$. -/
def finsetQuadSum {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (γ : ZMod p) : ℤ :=
  ∑ α ∈ A, quadraticChar (ZMod p) (α - γ)

/-- Definitional unfolding of `finsetQuadSum`. -/
theorem finsetQuadSum_def {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (γ : ZMod p) :
    finsetQuadSum A γ = ∑ α ∈ A, quadraticChar (ZMod p) (α - γ) := by
  rfl

/-- `finsetQuadSum` over the empty finset is `0`. -/
@[simp, grind =]
theorem finsetQuadSum_empty {p : ℕ} [Fact p.Prime] (γ : ZMod p) :
    finsetQuadSum (∅ : Finset (ZMod p)) γ = 0 := by
  simp [finsetQuadSum]

/-- `finsetQuadSum` over a singleton `{α}`. -/
@[simp, grind =]
theorem finsetQuadSum_singleton {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    finsetQuadSum ({α} : Finset (ZMod p)) γ = quadraticChar (ZMod p) (α - γ) := by
  simp [finsetQuadSum]

/-- Shifted quadratic-character sum $\sum_{\beta \in B} \left(\frac{\beta - \gamma}{p}\right)$
over a multiset $B$ of elements of $\mathbb{Z}/p\mathbb{Z}$, counted with multiplicity. -/
def multisetQuadSum {p : ℕ} [Fact p.Prime] (B : Multiset (ZMod p)) (γ : ZMod p) : ℤ :=
  (B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum

/-- Definitional unfolding of `multisetQuadSum`. -/
theorem multisetQuadSum_def {p : ℕ} [Fact p.Prime] (B : Multiset (ZMod p)) (γ : ZMod p) :
    multisetQuadSum B γ = (B.map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum := by
  rfl

/-- `multisetQuadSum` over the empty multiset is `0`. -/
@[simp, grind =]
theorem multisetQuadSum_zero {p : ℕ} [Fact p.Prime] (γ : ZMod p) :
    multisetQuadSum (0 : Multiset (ZMod p)) γ = 0 := by
  simp [multisetQuadSum]

/-- `multisetQuadSum` over `β ::ₘ B`. -/
@[simp, grind =]
theorem multisetQuadSum_cons {p : ℕ} [Fact p.Prime] (β : ZMod p) (B : Multiset (ZMod p))
    (γ : ZMod p) :
    multisetQuadSum (β ::ₘ B) γ = quadraticChar (ZMod p) (β - γ) + multisetQuadSum B γ := by
  simp [multisetQuadSum]

/-- `multisetQuadSum` is additive in the multiset argument. -/
@[simp, grind =]
theorem multisetQuadSum_add {p : ℕ} [Fact p.Prime] (B₁ B₂ : Multiset (ZMod p)) (γ : ZMod p) :
    multisetQuadSum (B₁ + B₂) γ = multisetQuadSum B₁ γ + multisetQuadSum B₂ γ := by
  simp [multisetQuadSum]

/-- `multisetQuadSum` on a homogeneous multiset `Multiset.replicate n β`. -/
@[simp, grind =]
theorem multisetQuadSum_replicate {p : ℕ} [Fact p.Prime] (n : ℕ) (β γ : ZMod p) :
    multisetQuadSum (Multiset.replicate n β) γ = (n : ℤ) * quadraticChar (ZMod p) (β - γ) := by
  simp [multisetQuadSum]

/-- `multisetQuadSum` on the underlying multiset of a `Finset` agrees with `finsetQuadSum`. -/
@[simp, grind =]
theorem multisetQuadSum_finset_val {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (γ : ZMod p) :
    multisetQuadSum A.val γ = finsetQuadSum A γ := by
  rfl

/-- Canonical homogeneous decomposition of any multiset `B` into `Multiset.replicate` components
indexed by its distinct elements `B.toFinset` (`main.tex` lines 343–348). -/
theorem multiset_eq_sum_toFinset_replicate {α : Type*} [DecidableEq α] (B : Multiset α) :
    B = ∑ u ∈ B.toFinset, Multiset.replicate (B.count u) u := by
  ext x
  rw [Multiset.count_sum']
  by_cases hx : x ∈ B.toFinset
  · rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hux
      rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (hux h).elim]
    · intro hnot
      exact (hnot hx).elim
  · have h0 : B.count x = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx)
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
    rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (hux h).elim]

/-- Grouping `multisetQuadSum` by distinct elements in `B.toFinset` weighted by multiplicity. -/
theorem multisetQuadSum_eq_sum_toFinset_count {p : ℕ} [Fact p.Prime] (B : Multiset (ZMod p))
    (γ : ZMod p) :
    multisetQuadSum B γ =
      ∑ u ∈ B.toFinset, (B.count u : ℤ) * quadraticChar (ZMod p) (u - γ) := by
  rw [multisetQuadSum, multiset_sum_map_eq_univ_sum]
  simp_rw [nsmul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  rw [Multiset.mem_toFinset] at hu
  rw [Multiset.count_eq_zero.mpr hu, Nat.cast_zero, zero_mul]

/-- Affine covariance of `finsetQuadSum` under `x ↦ a * x + b` (`a ≠ 0`). -/
theorem finsetQuadSum_image_linear {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {a : ZMod p}
    (ha : a ≠ 0) (b γ : ZMod p) :
    finsetQuadSum (A.image fun x ↦ a * x + b) (a * γ + b) =
      quadraticChar (ZMod p) a * finsetQuadSum A γ := by
  have hinj : ∀ x ∈ A, ∀ y ∈ A, a * x + b = a * y + b → x = y :=
    fun x _ y _ hxy ↦ (affineEquiv ha b).injective hxy
  rw [finsetQuadSum, Finset.sum_image hinj, finsetQuadSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub : a * x + b - (a * γ + b) = a * (x - γ) := by ring
  rw [hsub, map_mul]

/-- Affine covariance of `multisetQuadSum` under `x ↦ a * x + b`. -/
theorem multisetQuadSum_map_linear {p : ℕ} [Fact p.Prime] (B : Multiset (ZMod p))
    (a b γ : ZMod p) :
    multisetQuadSum (B.map fun x ↦ a * x + b) (a * γ + b) =
      quadraticChar (ZMod p) a * multisetQuadSum B γ := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    simp only [Multiset.map_cons, multisetQuadSum_cons, ih]
    have hsub : a * x + b - (a * γ + b) = a * (x - γ) := by ring
    rw [hsub, map_mul, mul_add]

private lemma abs_quadraticChar_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |quadraticChar (ZMod p) x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- Triangle-inequality bound `|finsetQuadSum A γ| ≤ A.card`. -/
theorem abs_finsetQuadSum_le_card {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (γ : ZMod p) :
    |finsetQuadSum A γ| ≤ (A.card : ℤ) := by
  calc
    |finsetQuadSum A γ| ≤ ∑ α ∈ A, |quadraticChar (ZMod p) (α - γ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ A, (1 : ℤ) := Finset.sum_le_sum fun α _ ↦ abs_quadraticChar_le_one (α - γ)
    _ = (A.card : ℤ) := by simp

/-- Triangle-inequality bound `|multisetQuadSum B γ| ≤ B.card`. -/
theorem abs_multisetQuadSum_le_card {p : ℕ} [Fact p.Prime] (B : Multiset (ZMod p)) (γ : ZMod p) :
    |multisetQuadSum B γ| ≤ (B.card : ℤ) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons β B ih =>
    rw [multisetQuadSum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have h1 := abs_add_le (quadraticChar (ZMod p) (β - γ)) (multisetQuadSum B γ)
    have h2 := abs_quadraticChar_le_one (β - γ)
    linarith

/-- Compatibility between `legendreSym p` on lifted canonical differences and `quadraticChar` on
`ZMod p`. -/
theorem legendreSym_sub_val {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    legendreSym p ((x.val : ℤ) - (y.val : ℤ)) = quadraticChar (ZMod p) (x - y) := by
  change quadraticChar (ZMod p) (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod p) =
    quadraticChar (ZMod p) (x - y)
  congr 1
  simp

/-- Coefficient of `X ^ m` in `f.comp (X + C γ)` when `f.natDegree ≤ m + 1`. -/
theorem coeff_comp_X_add_C_of_natDegree_le_succ {R : Type*} [CommRing R] (f : Polynomial R)
    {m : ℕ} (hd : f.natDegree ≤ m + 1) (γ : R) :
    (f.comp (Polynomial.X + Polynomial.C γ)).coeff m =
      f.coeff m + ((m + 1 : ℕ) : R) * f.coeff (m + 1) * γ := by
  rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff]
  have hdeg : (Polynomial.hasseDeriv m f).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_hasseDeriv_le f m
    omega
  have hlt : (Polynomial.hasseDeriv m f).natDegree < 2 := Nat.lt_succ_of_le hdeg
  have hchoose : (1 + m).choose m = m + 1 := by
    clear hd hdeg hlt
    rw [add_comm]
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Nat.choose_succ_succ, ih, Nat.choose_self]
  rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    pow_zero, mul_one, pow_one, hchoose]
  rw [add_comm 1 m]

/-- Coefficient of `X ^ n` in `f.comp (C a * X)`. -/
theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (f : Polynomial R) (a : R) (n : ℕ) :
    (f.comp (Polynomial.C a * Polynomial.X)).coeff n = f.coeff n * a ^ n := by
  induction f using Polynomial.induction_on' with
  | add g h ig ih =>
    simp [Polynomial.add_comp, ig, ih, add_mul]
  | monomial k c =>
    have hpow : (Polynomial.C a * Polynomial.X) ^ k =
        Polynomial.C (a ^ k) * Polynomial.X ^ k := by
      rw [mul_pow, Polynomial.C_pow]
    rw [Polynomial.monomial_comp, hpow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    rcases eq_or_ne n k with rfl | hnk
    · simp
    · simp [hnk]

/-- Shifted quadratic-character identity in `ZMod p` for odd primes `p` (`p ≠ 2`) and polynomials
`f` of degree at most `(p + 1) / 2`. -/
theorem sum_quadraticChar_rootFinset_eq_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hd : f.natDegree ≤ (p + 1) / 2) (γ : ZMod p) :
    ((∑ α ∈ rootFinset f, quadraticChar (ZMod p) (α - γ) : ℤ) : ZMod p) =
      ((((excessMultiset f).map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℤ) : ZMod p) +
        (2 : ZMod p)⁻¹ * f.coeff ((p + 1) / 2) * γ + f.coeff ((p - 1) / 2) := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hdiv_eq : Fintype.card (ZMod p) / 2 = (p - 1) / 2 := by
    rw [ZMod.card]
    omega
  have heuler : ∀ z : ZMod p, (quadraticChar (ZMod p) z : ZMod p) = z ^ ((p - 1) / 2) := by
    intro z
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar z, hdiv_eq]
  -- Evaluate S = ∑ x, x ^ ((p - 1) / 2) * f.eval (x + γ) via rootFinset and excessMultiset
  have hS₁ : (∑ x : ZMod p, x ^ ((p - 1) / 2) * f.eval (x + γ)) =
      -(((∑ α ∈ rootFinset f, quadraticChar (ZMod p) (α - γ) : ℤ) : ZMod p)) +
        ((((excessMultiset f).map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℤ) : ZMod p) := by
    have hshift : (∑ x : ZMod p, x ^ ((p - 1) / 2) * f.eval (x + γ)) =
        ∑ y : ZMod p, (y - γ) ^ ((p - 1) / 2) * f.eval y := by
      have heq := Equiv.sum_comp (Equiv.addRight γ)
        fun y : ZMod p ↦ (y - γ) ^ ((p - 1) / 2) * f.eval y
      simpa using heq
    rw [hshift]
    have hpoint : ∀ y : ZMod p, (y - γ) ^ ((p - 1) / 2) * f.eval y =
        (y - γ) ^ ((p - 1) / 2) -
          (if y ∈ rootFinset f then (y - γ) ^ ((p - 1) / 2) else 0) +
          (excessMultiset f).count y • (y - γ) ^ ((p - 1) / 2) := by
      intro y
      rw [eval_eq_one_sub_ite_add_count f y]
      split_ifs <;> simp [nsmul_eq_mul] <;> ring
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hfirst : (∑ y : ZMod p, (y - γ) ^ ((p - 1) / 2)) = 0 := by
      have heq := Equiv.sum_comp (Equiv.subRight γ) fun x : ZMod p ↦ x ^ ((p - 1) / 2)
      rw [show (∑ y : ZMod p, (y - γ) ^ ((p - 1) / 2)) =
          ∑ x : ZMod p, x ^ ((p - 1) / 2) from heq]
      have hhalf_le : (p - 1) / 2 ≤ p - 1 := by omega
      have hhalf_ne : (p - 1) / 2 ≠ p - 1 := by omega
      rw [sum_pow_zmod ((p - 1) / 2) hhalf_le]
      simp [hhalf_ne]
    rw [hfirst, zero_sub,
      ← Finset.sum_filter (s := Finset.univ) (p := fun y ↦ y ∈ rootFinset f),
      ← multiset_sum_map_eq_univ_sum]
    have hfilt : (Finset.univ.filter fun y ↦ y ∈ rootFinset f) = rootFinset f := by
      ext y
      simp
    rw [hfilt]
    simp_rw [← heuler]
    have hBcast :
        (((excessMultiset f).map fun β ↦ (quadraticChar (ZMod p) (β - γ) : ZMod p)).sum) =
          ((((excessMultiset f).map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℤ) : ZMod p) := by
      induction (excessMultiset f) using Multiset.induction_on with
      | empty => simp
      | cons β M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          Int.cast_add, ih]
    rw [Int.cast_sum, hBcast]
  -- Evaluate S via the polynomial g = X ^ ((p - 1) / 2) * f.comp (X + C γ)
  let g : Polynomial (ZMod p) :=
    Polynomial.X ^ ((p - 1) / 2) * f.comp (Polynomial.X + Polynomial.C γ)
  have hg_deg : g.natDegree ≤ p := by
    calc
      g.natDegree ≤ (Polynomial.X ^ ((p - 1) / 2)).natDegree +
          (f.comp (Polynomial.X + Polynomial.C γ)).natDegree := Polynomial.natDegree_mul_le
      _ = (p - 1) / 2 + f.natDegree := by
        rw [Polynomial.natDegree_X_pow, ← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
      _ ≤ (p - 1) / 2 + (p + 1) / 2 := Nat.add_le_add_left hd _
      _ = p := by omega
  have hg_coeff : g.coeff (p - 1) =
      f.coeff ((p - 1) / 2) + (2 : ZMod p)⁻¹ * f.coeff ((p + 1) / 2) * γ := by
    have hp1_split : p - 1 = (p - 1) / 2 + (p - 1) / 2 := by omega
    have hsucc : (p - 1) / 2 + 1 = (p + 1) / 2 := by omega
    conv_lhs => rw [hp1_split]
    rw [show g = Polynomial.X ^ ((p - 1) / 2) * f.comp (Polynomial.X + Polynomial.C γ) from rfl,
      Polynomial.coeff_X_pow_mul,
      coeff_comp_X_add_C_of_natDegree_le_succ f (by omega) γ, hsucc]
    have htwo_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hhalf_cast : (((p + 1) / 2 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ := by
      apply mul_left_cancel₀ htwo_ne
      rw [mul_inv_cancel₀ htwo_ne, show (2 : ZMod p) = (2 : ℕ) by norm_num, ← Nat.cast_mul,
        show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
        Nat.cast_one]
    rw [hhalf_cast]
  have hS₂ : (∑ x : ZMod p, x ^ ((p - 1) / 2) * f.eval (x + γ)) =
      -(f.coeff ((p - 1) / 2) + (2 : ZMod p)⁻¹ * f.coeff ((p + 1) / 2) * γ) := by
    have heval : ∀ x : ZMod p, x ^ ((p - 1) / 2) * f.eval (x + γ) = g.eval x := fun x ↦ by
      simp [g]
    simp_rw [heval]
    rw [sum_eval_eq_neg_coeff_pred_of_natDegree_le_prime hp hg_deg, hg_coeff]
  rw [hS₂] at hS₁
  calc
    ((∑ α ∈ rootFinset f, quadraticChar (ZMod p) (α - γ) : ℤ) : ZMod p) =
        ((((excessMultiset f).map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℤ) : ZMod p) -
          (-(((∑ α ∈ rootFinset f, quadraticChar (ZMod p) (α - γ) : ℤ) : ZMod p)) +
            ((((excessMultiset f).map fun β ↦ quadraticChar (ZMod p) (β - γ)).sum : ℤ) :
              ZMod p)) := by ring
    _ = _ := by
      rw [← hS₁]
      ring

/-- Wrapper form of `sum_quadraticChar_rootFinset_eq_zmod` stated using `finsetQuadSum` and
`multisetQuadSum`. -/
theorem finsetQuadSum_rootFinset_eq_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hd : f.natDegree ≤ (p + 1) / 2) (γ : ZMod p) :
    (finsetQuadSum (rootFinset f) γ : ZMod p) =
      (multisetQuadSum (excessMultiset f) γ : ZMod p) +
        (2 : ZMod p)⁻¹ * f.coeff ((p + 1) / 2) * γ + f.coeff ((p - 1) / 2) := by
  rw [finsetQuadSum_def, multisetQuadSum_def]
  exact sum_quadraticChar_rootFinset_eq_zmod hp hd γ

/-- Integer modular congruence modulo `p` for the shifted Legendre-symbol sums over `rootFinset f`
and `excessMultiset f`. -/
theorem sum_legendreSym_rootFinset_modEq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hd : f.natDegree ≤ (p + 1) / 2) (γ : ZMod p) :
    (∑ α ∈ rootFinset f, legendreSym p ((α.val : ℤ) - (γ.val : ℤ))) ≡
      (((excessMultiset f).map fun β ↦ legendreSym p ((β.val : ℤ) - (γ.val : ℤ))).sum +
        (((2 : ZMod p)⁻¹ * f.coeff ((p + 1) / 2) * γ +
          f.coeff ((p - 1) / 2)).val : ℤ)) [ZMOD (p : ℤ)] := by
  simp_rw [legendreSym_sub_val]
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, ← add_assoc]
  exact sum_quadraticChar_rootFinset_eq_zmod hp hd γ

/-- Integer modular congruence modulo `p` stated with `finsetQuadSum`, `multisetQuadSum`, and the
explicit integer representative `((p + 1) / 2)` for `2⁻¹ (mod p)`. -/
theorem finsetQuadSum_rootFinset_modEq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : Polynomial (ZMod p)} (hd : f.natDegree ≤ (p + 1) / 2) (γ : ZMod p) :
    finsetQuadSum (rootFinset f) γ ≡
      multisetQuadSum (excessMultiset f) γ +
        (((p + 1) / 2 : ℕ) : ℤ) * ((f.coeff ((p + 1) / 2)).val : ℤ) * (γ.val : ℤ) +
        ((f.coeff ((p - 1) / 2)).val : ℤ) [ZMOD (p : ℤ)] := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hhalf_cast : (((p + 1) / 2 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ htwo_ne
    rw [mul_inv_cancel₀ htwo_ne, show (2 : ZMod p) = (2 : ℕ) by norm_num, ← Nat.cast_mul,
      show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hhalf_cast]
  exact finsetQuadSum_rootFinset_eq_zmod hp hd γ

/-- When `f.natDegree ≤ (p + 1) / 2` and `f ≠ 0`, `|finsetQuadSum (rootFinset f) γ| ≤ (p + 1) / 2`.
-/
theorem abs_finsetQuadSum_rootFinset_le {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f ≠ 0) (hd : f.natDegree ≤ (p + 1) / 2) (γ : ZMod p) :
    |finsetQuadSum (rootFinset f) γ| ≤ (((p + 1) / 2 : ℕ) : ℤ) :=
  (abs_finsetQuadSum_le_card (rootFinset f) γ).trans
    (Int.ofNat_le.mpr ((card_rootFinset_le_natDegree hf).trans hd))

/-- When `f.natDegree ≤ (p + 1) / 2` and `rangeSum f = p`,
`|multisetQuadSum (excessMultiset f) γ| ≤ (p + 1) / 2`. -/
theorem abs_multisetQuadSum_excessMultiset_le {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hd : f.natDegree ≤ (p + 1) / 2) (hf : rangeSum f = p) (γ : ZMod p) :
    |multisetQuadSum (excessMultiset f) γ| ≤ (((p + 1) / 2 : ℕ) : ℤ) := by
  refine (abs_multisetQuadSum_le_card (excessMultiset f) γ).trans ?_
  rw [card_excessMultiset_eq_card_rootFinset hf]
  exact Int.ofNat_le.mpr
    ((card_rootFinset_le_natDegree (ne_zero_of_rangeSum_eq_prime hf)).trans hd)

end Papers.arxiv_2409_16437

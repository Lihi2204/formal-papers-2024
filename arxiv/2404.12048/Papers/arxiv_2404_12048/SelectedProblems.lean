module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chad E. Brown, Mikoláš Janota, Mirek Olšák,
   "Symbolic Computation for All the Fun", arXiv:2404.12048, https://arxiv.org/abs/2404.12048.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12048.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Selected Functional Equation Problems (`arXiv:2404.12048`, Sections 1 and 2.1)

This module formalizes the motivational example from Sections 1–2 and the three selected
competition problems with their human proofs from Section 2.1 of Brown, Janota, and Olšák,
*Symbolic Computation for All the Fun* (`arXiv:2404.12048`):

* Motivational example (`main.tex:105-118`, `main.tex:144-154`):
  `f (x + y) = x * f y + y * f x`, with `find`/`prove`/`check` SMT query characterizations.
* Problem U24 (Baltic Way 1998-7, `main.tex:208-225`):
  `f x + f y = f (f x * f y)`.
* Problem C12 (IMO 1992-2, `main.tex:236-258`):
  `f (x ^ 2 + f y) = y + f x ^ 2`.
* Problem U2 (Cauchy equation, `main.tex:262-284`):
  increasing (strictly increasing, plus monotone companion) `f` with `f x + f y = f (x + y)`.
* Template coverage and refutation verdicts corresponding to Table 1(a) (`main.tex:649-660`).
-/

public section

namespace Papers.arxiv_2404_12048

/-! ## Section 1 & 2: Motivational Example (`main.tex:105-118, 144-154`) -/

section MotivationalExample

/-- Specification of the motivational functional equation (`main.tex:106`, eq. (1)):
`∀ x y : ℝ, f (x + y) = x * f y + y * f x`. -/
def motivationalSpec (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + y) = x * f y + y * f x

/-- Characterization of `motivationalSpec`. -/
theorem motivationalSpec_iff (f : ℝ → ℝ) :
    motivationalSpec f ↔ ∀ x y : ℝ, f (x + y) = x * f y + y * f x :=
  Iff.rfl

/-- Substituting `y = 0` in the motivational equation yields `f x = f 0 * x` (`main.tex:109`). -/
theorem motivational_eq_mul_zero {f : ℝ → ℝ} (hf : motivationalSpec f) (x : ℝ) :
    f x = f 0 * x := by
  have h := hf x 0
  rw [add_zero, zero_mul, add_zero] at h
  linarith

/-- Substituting `x = 0` in `f x = f 0 * x` yields `f 0 = 0` (`main.tex:110-112`). -/
theorem motivational_zero {f : ℝ → ℝ} (hf : motivationalSpec f) :
    f 0 = 0 := by
  have h := motivational_eq_mul_zero hf 0
  linarith

/-- Complete solution characterization for the motivational example (`main.tex:117`, eq. (2)):
`f (x + y) = x * f y + y * f x` for all `x, y` iff `f x = 0` for all `x`. -/
theorem motivational_iff (f : ℝ → ℝ) :
    motivationalSpec f ↔ ∀ x : ℝ, f x = 0 := by
  constructor
  · intro hf x
    rw [motivational_eq_mul_zero hf x, motivational_zero hf, zero_mul]
  · intro h x y
    rw [h (x + y), h y, h x]
    ring

/-- Satisfiability of the `find` SMT query for the motivational example (`main.tex:144`). -/
theorem motivational_find_sat :
    FindQuery motivationalSpec :=
  (findQuery_iff _).mpr ⟨fun _ ↦ 0, (motivational_iff _).mpr (fun _ ↦ rfl)⟩

/-- Unsatisfiability of the `prove` SMT query for the motivational example (`main.tex:148`):
there is no solution with `∃ x, f x ≠ 0`. -/
theorem motivational_prove_unsat :
    ¬ ∃ f : ℝ → ℝ, motivationalSpec f ∧ ∃ x : ℝ, f x ≠ 0 := by
  rintro ⟨f, hf, x, hx⟩
  exact hx ((motivational_iff f).mp hf x)

/-- Unsatisfiability of the `check` SMT query for the motivational example (`main.tex:154`):
the constant-zero function cannot violate the specification. -/
theorem motivational_check_unsat :
    ¬ ∃ f : ℝ → ℝ, (∃ x y : ℝ, f (x + y) ≠ x * f y + y * f x) ∧ ∀ x : ℝ, f x = 0 := by
  rintro ⟨f, ⟨x, y, hneq⟩, hzero⟩
  exact hneq ((motivational_iff f).mpr hzero x y)

end MotivationalExample

/-! ## Section 2.1: Problem U24 — Baltic Way 1998-7 (`main.tex:208-225`) -/

section ProblemU24

/-- Specification of Problem U24 (Baltic Way 1998-7, `main.tex:210`):
`∀ x y : ℝ, f x + f y = f (f x * f y)`. -/
def u24Spec (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f x + f y = f (f x * f y)

/-- Characterization of `u24Spec`. -/
theorem u24Spec_iff (f : ℝ → ℝ) :
    u24Spec f ↔ ∀ x y : ℝ, f x + f y = f (f x * f y) :=
  Iff.rfl

/-- Image additivity for U24 (`main.tex:212-214`): if `a` and `b` lie in the range of `f`,
then `f (a * b) = a + b`, and in particular `a + b` lies in the range of `f`. -/
theorem u24_range_add_closed {f : ℝ → ℝ} (hf : u24Spec f) {a b : ℝ}
    (ha : a ∈ Set.range f) (hb : b ∈ Set.range f) :
    f (a * b) = a + b ∧ a + b ∈ Set.range f := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  have h := (hf x y).symm
  exact ⟨h, f x * f y, h⟩

/-- Doubling and quadrupling values in the range of `f` (`main.tex:215-217`):
for any `x₁`, there exist `x₂` and `x₄` with `f x₂ = 2 * f x₁` and `f x₄ = 4 * f x₁`. -/
theorem u24_exists_double_quadruple {f : ℝ → ℝ} (hf : u24Spec f) (x₁ : ℝ) :
    ∃ x₂ x₄ : ℝ, f x₂ = 2 * f x₁ ∧ f x₄ = 4 * f x₁ := by
  have hx₁ : f x₁ ∈ Set.range f := ⟨x₁, rfl⟩
  rcases (u24_range_add_closed hf hx₁ hx₁).2 with ⟨x₂, hx₂⟩
  have h2 : f x₂ = 2 * f x₁ := by linarith
  have hx₂' : f x₂ ∈ Set.range f := ⟨x₂, rfl⟩
  rcases (u24_range_add_closed hf hx₂' hx₂').2 with ⟨x₄, hx₄⟩
  have h4 : f x₄ = 4 * f x₁ := by linarith
  exact ⟨x₂, x₄, h2, h4⟩

/-- Complete solution characterization for Problem U24 (`main.tex:208-224`):
`f x + f y = f (f x * f y)` for all `x, y` iff `f` is identically `0`. -/
theorem u24_iff (f : ℝ → ℝ) :
    u24Spec f ↔ ∀ x : ℝ, f x = 0 := by
  constructor
  · intro hf x₁
    set a := f x₁
    rcases u24_exists_double_quadruple hf x₁ with ⟨x₂, x₄, hx₂, hx₄⟩
    have h4a : 4 * a = f (4 * a ^ 2) := by
      have h := hf x₂ x₂
      rw [hx₂] at h
      have hprod : 2 * a * (2 * a) = 4 * a ^ 2 := by ring
      rw [hprod] at h
      linarith
    have h5a : 5 * a = f (4 * a ^ 2) := by
      have h := hf x₁ x₄
      rw [hx₄] at h
      have hprod : a * (4 * a) = 4 * a ^ 2 := by ring
      rw [hprod] at h
      linarith
    linarith
  · intro h x y
    rw [h x, h y, h (0 * 0), add_zero]

/-- Table 1(a) (`main.tex:660`): every solution of U24 fits all five polynomial templates. -/
theorem u24_all_templates {f : ℝ → ℝ} (hf : u24Spec f) :
    IsConstTemplate f ∧ IsMonomialLinearTemplate f ∧ IsLinearTemplate f ∧
      IsMonomialQuadraticTemplate f ∧ IsQuadraticTemplate f := by
  have h0 : ∀ x, f x = 0 := (u24_iff f).mp hf
  have hc : IsConstTemplate f := (isConstTemplate_iff f).mpr ⟨0, h0⟩
  have hml : IsMonomialLinearTemplate f :=
    (isMonomialLinearTemplate_iff f).mpr ⟨0, fun x ↦ by rw [h0 x, zero_mul]⟩
  have hmq : IsMonomialQuadraticTemplate f :=
    (isMonomialQuadraticTemplate_iff f).mpr ⟨0, fun x ↦ by rw [h0 x, zero_mul]⟩
  exact ⟨hc, hml, hc.toLinear, hmq, hc.toQuadratic⟩

end ProblemU24

/-! ## Section 2.1: Problem C12 — IMO 1992-2 (`main.tex:236-258`) -/

section ProblemC12

/-- Specification of Problem C12 (IMO 1992-2, `main.tex:238`):
`∀ x y : ℝ, f (x ^ 2 + f y) = y + f x ^ 2`. -/
def c12Spec (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x ^ 2 + f y) = y + f x ^ 2

/-- Characterization of `c12Spec`. -/
theorem c12Spec_iff (f : ℝ → ℝ) :
    c12Spec f ↔ ∀ x y : ℝ, f (x ^ 2 + f y) = y + f x ^ 2 :=
  Iff.rfl

/-- Setting `x = 0` in C12 yields `f (f y) = y + f 0 ^ 2` (`main.tex:239`). -/
theorem c12_comp_self {f : ℝ → ℝ} (hf : c12Spec f) (y : ℝ) :
    f (f y) = y + f 0 ^ 2 := by
  have h := hf 0 y
  simpa only [sq, mul_zero, zero_add] using h

/-- Every solution of C12 is bijective (`main.tex:239-240`). -/
theorem c12_bijective {f : ℝ → ℝ} (hf : c12Spec f) :
    Function.Bijective f := by
  have hcomp : Function.Bijective (f ∘ f) := by
    have heq : f ∘ f = fun y ↦ y + f 0 ^ 2 := funext (c12_comp_self hf)
    rw [heq]
    refine ⟨fun y₁ y₂ h ↦ by linarith, fun z ↦ ⟨z - f 0 ^ 2, by ring⟩⟩
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    exact hcomp.1 (congrArg f h)
  · intro z
    rcases hcomp.2 z with ⟨y, hy⟩
    exact ⟨f y, hy⟩

/-- Every solution of C12 satisfies `f 0 = 0` (`main.tex:241-245`). -/
theorem c12_zero {f : ℝ → ℝ} (hf : c12Spec f) :
    f 0 = 0 := by
  have hbij := c12_bijective hf
  rcases hbij.2 0 with ⟨b, hb⟩
  have hneg_sq : f (-b) ^ 2 = 0 := by
    have h1 := hf b 0
    have h2 := hf (-b) 0
    have hsq : (-b) ^ 2 = b ^ 2 := by ring
    rw [hsq, h1, hb] at h2
    linarith
  have hneg : f (-b) = 0 := sq_eq_zero_iff.mp hneg_sq
  have hbe : -b = b := hbij.1 (hneg.trans hb.symm)
  have hb0 : b = 0 := by linarith
  rw [hb0] at hb
  exact hb

/-- Every solution of C12 is involutive: `f (f y) = y` (`main.tex:246`). -/
theorem c12_involutive {f : ℝ → ℝ} (hf : c12Spec f) :
    Function.Involutive f := by
  intro y
  rw [c12_comp_self hf y, c12_zero hf]
  ring

/-- Every solution of C12 is strictly increasing (`main.tex:248-253`). -/
theorem c12_strictMono {f : ℝ → ℝ} (hf : c12Spec f) :
    StrictMono f := by
  have hbij := c12_bijective hf
  have h0 := c12_zero hf
  have hinv := c12_involutive hf
  intro a b hab
  rcases hbij.2 a with ⟨y, hy⟩
  set x := Real.sqrt (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx_sq : x ^ 2 = b - a := Real.sq_sqrt hba.le
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, sq, mul_zero] at hx_sq
    linarith
  have hfx_ne : f x ≠ 0 := by
    intro hfx0
    exact hx_ne (hbij.1 (hfx0.trans h0.symm))
  have hfx_sq_pos : 0 < f x ^ 2 := sq_pos_of_ne_zero hfx_ne
  have hb_eq : x ^ 2 + f y = b := by
    rw [hx_sq, hy]
    ring
  calc
    f a = f (f y) := by rw [hy]
    _ = y := hinv y
    _ < y + f x ^ 2 := lt_add_of_pos_right y hfx_sq_pos
    _ = f (x ^ 2 + f y) := (hf x y).symm
    _ = f b := by rw [hb_eq]

/-- Complete solution characterization for Problem C12 (`main.tex:236-258`):
`f (x ^ 2 + f y) = y + f x ^ 2` for all `x, y` iff `f x = x` for all `x`. -/
theorem c12_iff (f : ℝ → ℝ) :
    c12Spec f ↔ ∀ x : ℝ, f x = x := by
  constructor
  · intro hf y
    have hmono := (c12_strictMono hf).monotone
    have hinv := c12_involutive hf
    rcases le_total y (f y) with hle | hge
    · have h1 : f y ≤ f (f y) := hmono hle
      rw [hinv y] at h1
      exact le_antisymm h1 hle
    · have h1 : f (f y) ≤ f y := hmono hge
      rw [hinv y] at h1
      exact le_antisymm hge h1
  · intro h x y
    rw [h (x ^ 2 + f y), h y, h x]
    ring

/-- Table 1(a) (`main.tex:649`): C12 refutes the constant and monomial quadratic templates
while satisfying the monomial linear, linear, and quadratic templates. -/
theorem c12_templates :
    (∃ f : ℝ → ℝ, c12Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, c12Spec f ∧ ¬ IsMonomialQuadraticTemplate f) ∧
    (∀ f : ℝ → ℝ, c12Spec f →
      IsMonomialLinearTemplate f ∧ IsLinearTemplate f ∧ IsQuadraticTemplate f) := by
  have hid : c12Spec id := (c12_iff id).mpr (fun _ ↦ rfl)
  refine ⟨⟨id, hid, ?_⟩, ⟨id, hid, ?_⟩, ?_⟩
  · intro hc
    rcases (isConstTemplate_iff id).mp hc with ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp only [id_eq] at h0 h1
    linarith
  · intro hq
    rcases (isMonomialQuadraticTemplate_iff id).mp hq with ⟨a, ha⟩
    have h1 := ha 1
    have h2 := ha 2
    simp only [id_eq] at h1 h2
    linarith
  · intro f hf
    have hml : IsMonomialLinearTemplate f :=
      (isMonomialLinearTemplate_iff f).mpr
        ⟨1, fun x ↦ by rw [(c12_iff f).mp hf x, one_mul]⟩
    exact ⟨hml, hml.toLinear, hml.toQuadratic⟩

end ProblemC12

/-! ## Section 2.1: Problem U2 — Cauchy Equation (`main.tex:262-284`) -/

section ProblemU2

/-- Specification of Problem U2 (Cauchy equation, `main.tex:263-264, 283`):
`f` is strictly increasing and satisfies `∀ x y : ℝ, f x + f y = f (x + y)`. -/
def u2Spec (f : ℝ → ℝ) : Prop :=
  StrictMono f ∧ ∀ x y : ℝ, f x + f y = f (x + y)

/-- Characterization of `u2Spec`. -/
theorem u2Spec_iff (f : ℝ → ℝ) :
    u2Spec f ↔ StrictMono f ∧ ∀ x y : ℝ, f x + f y = f (x + y) :=
  Iff.rfl

/-- Monotone companion specification for the Cauchy equation (`f` non-decreasing and additive). -/
def u2MonotoneSpec (f : ℝ → ℝ) : Prop :=
  Monotone f ∧ ∀ x y : ℝ, f x + f y = f (x + y)

/-- Characterization of `u2MonotoneSpec`. -/
theorem u2MonotoneSpec_iff (f : ℝ → ℝ) :
    u2MonotoneSpec f ↔ Monotone f ∧ ∀ x y : ℝ, f x + f y = f (x + y) :=
  Iff.rfl

/-- An additive function `f : ℝ → ℝ` satisfies `f 0 = 0` (`main.tex:267`). -/
theorem additive_zero {f : ℝ → ℝ} (hadd : ∀ x y : ℝ, f x + f y = f (x + y)) :
    f 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  linarith

/-- Induction on `n : ℕ` (`main.tex:266-267`): `f (n * x) = n * f x`. -/
theorem additive_nat_mul {f : ℝ → ℝ} (hadd : ∀ x y : ℝ, f x + f y = f (x + y))
    (n : ℕ) (x : ℝ) : f (n * x) = n * f x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact additive_zero hadd
  | succ k ih =>
    push_cast
    have hmul : ((k : ℝ) + 1) * x = (k : ℝ) * x + x := by ring
    rw [hmul, ← hadd ((k : ℝ) * x) x, ih]
    ring

/-- Oddness of an additive function (`main.tex:273`): `f (-x) = -f x`. -/
theorem additive_neg {f : ℝ → ℝ} (hadd : ∀ x y : ℝ, f x + f y = f (x + y)) (x : ℝ) :
    f (-x) = -f x := by
  have h := hadd x (-x)
  rw [add_neg_cancel, additive_zero hadd] at h
  linarith

/-- Extension of `f (k * x) = k * f x` to all integers `k : ℤ` (`main.tex:273`). -/
theorem additive_int_mul {f : ℝ → ℝ} (hadd : ∀ x y : ℝ, f x + f y = f (x + y))
    (k : ℤ) (x : ℝ) : f (k * x) = k * f x := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using additive_nat_mul hadd n x
  | negSucc n =>
    have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, neg_mul, additive_neg hadd, additive_nat_mul hadd (n + 1) x, neg_mul]

/-- Extension of `f x = f 1 * x` to all rational numbers `q : ℚ` (`main.tex:274-278`). -/
theorem additive_rat_mul {f : ℝ → ℝ} (hadd : ∀ x y : ℝ, f x + f y = f (x + y)) (q : ℚ) :
    f q = f 1 * q := by
  have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hden_ne : (q.den : ℝ) ≠ 0 := hden_pos.ne'
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.den_mul_eq_num q
  have hmul := additive_nat_mul hadd q.den (q : ℝ)
  rw [hq] at hmul
  have hnum := additive_int_mul hadd q.num 1
  rw [mul_one] at hnum
  have heq : (q.den : ℝ) * f q = (q.num : ℝ) * f 1 := hmul.symm.trans hnum
  have hrhs : (q.den : ℝ) * (f 1 * q) = (q.num : ℝ) * f 1 := by
    calc
      (q.den : ℝ) * (f 1 * q) = f 1 * ((q.den : ℝ) * q) := by ring
      _ = f 1 * q.num := by rw [hq]
      _ = q.num * f 1 := by ring
  exact mul_left_cancel₀ hden_ne (heq.trans hrhs.symm)

/-- Complete solution characterization for Problem U2 (`main.tex:262-284`):
a strictly increasing function `f : ℝ → ℝ` satisfies `f x + f y = f (x + y)` iff
there exists `c > 0` such that `f x = c * x` for all `x`. -/
theorem u2_iff (f : ℝ → ℝ) :
    u2Spec f ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, f x = c * x := by
  constructor
  · rintro ⟨hmono, hadd⟩
    set c := f 1
    have hc : 0 < c := by
      have h0 : f 0 = 0 := additive_zero hadd
      have hlt : f 0 < f 1 := hmono (by norm_num : (0 : ℝ) < 1)
      linarith
    refine ⟨c, hc, fun x ↦ ?_⟩
    rcases lt_trichotomy (f x) (c * x) with hlt | heq | hgt
    · have hdiv : f x / c < x := (div_lt_iff₀ hc).mpr (by linarith)
      rcases exists_rat_btwn hdiv with ⟨q, hq1, hq2⟩
      have hfx_lt : f x < f q := by
        rw [additive_rat_mul hadd q]
        have hmul := (div_lt_iff₀ hc).mp hq1
        linarith
      have hfq_lt : f q < f x := hmono hq2
      linarith
    · exact heq
    · have hdiv : x < f x / c := (lt_div_iff₀ hc).mpr (by linarith)
      rcases exists_rat_btwn hdiv with ⟨q, hq1, hq2⟩
      have hfq_lt : f q < f x := by
        rw [additive_rat_mul hadd q]
        have hmul := (lt_div_iff₀ hc).mp hq2
        linarith
      have hfx_lt : f x < f q := hmono hq1
      linarith
  · rintro ⟨c, hc, hcx⟩
    refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · rw [hcx x, hcx y]
      exact mul_lt_mul_of_pos_left hxy hc
    · rw [hcx x, hcx y, hcx (x + y)]
      ring

/-- Companion characterization for monotone (non-decreasing) Cauchy solutions:
`Monotone f ∧ ∀ x y, f x + f y = f (x + y)` iff `∃ c ≥ 0, ∀ x, f x = c * x`. -/
theorem u2Monotone_iff (f : ℝ → ℝ) :
    u2MonotoneSpec f ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, f x = c * x := by
  constructor
  · rintro ⟨hmono, hadd⟩
    have h0 : f 0 = 0 := additive_zero hadd
    have hc_nonneg : 0 ≤ f 1 := by
      have := hmono (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hcpos
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      rcases exists_rat_btwn (lt_add_one x) with ⟨q₂, hxq₂, _⟩
      rcases exists_rat_btwn (sub_lt_self x zero_lt_one) with ⟨q₁, _, hq₁x⟩
      have hle1 : f q₁ ≤ f x := hmono hq₁x.le
      have hle2 : f x ≤ f q₂ := hmono hxq₂.le
      rw [additive_rat_mul hadd q₁, ← hc0, zero_mul] at hle1
      rw [additive_rat_mul hadd q₂, ← hc0, zero_mul] at hle2
      linarith
    · have hstrict : StrictMono f := by
        intro x y hxy
        have hpos : 0 < y - x := sub_pos.mpr hxy
        rcases exists_rat_btwn hpos with ⟨q, hq0, hqy⟩
        have hfq_pos : 0 < f q := by
          rw [additive_rat_mul hadd q]
          exact mul_pos hcpos hq0
        have hfy_sub : f (y - x) = f y - f x := by
          have h := hadd (y - x) x
          rw [sub_add_cancel] at h
          linarith
        have hle : f q ≤ f (y - x) := hmono hqy.le
        linarith
      rcases (u2_iff f).mp ⟨hstrict, hadd⟩ with ⟨c, hc, hcx⟩
      exact ⟨c, hc.le, hcx⟩
  · rintro ⟨c, hc, hcx⟩
    refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · rw [hcx x, hcx y]
      exact mul_le_mul_of_nonneg_left hxy hc
    · rw [hcx x, hcx y, hcx (x + y)]
      ring

/-- Table 1(a) (`main.tex:651`): Problem U2 refutes the constant and monomial quadratic templates
while satisfying the monomial linear, linear, and quadratic templates. -/
theorem u2_templates :
    (∃ f : ℝ → ℝ, u2Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, u2Spec f ∧ ¬ IsMonomialQuadraticTemplate f) ∧
    (∀ f : ℝ → ℝ, u2Spec f →
      IsMonomialLinearTemplate f ∧ IsLinearTemplate f ∧ IsQuadraticTemplate f) := by
  have hid : u2Spec id := (u2_iff id).mpr ⟨1, one_pos, fun x ↦ by simp⟩
  refine ⟨⟨id, hid, ?_⟩, ⟨id, hid, ?_⟩, ?_⟩
  · intro hc
    rcases (isConstTemplate_iff id).mp hc with ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp only [id_eq] at h0 h1
    linarith
  · intro hq
    rcases (isMonomialQuadraticTemplate_iff id).mp hq with ⟨a, ha⟩
    have h1 := ha 1
    have h2 := ha 2
    simp only [id_eq] at h1 h2
    linarith
  · intro f hf
    rcases (u2_iff f).mp hf with ⟨c, _, hcx⟩
    have hml : IsMonomialLinearTemplate f := (isMonomialLinearTemplate_iff f).mpr ⟨c, hcx⟩
    exact ⟨hml, hml.toLinear, hml.toQuadratic⟩

end ProblemU2

end Papers.arxiv_2404_12048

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
public import CslibFrontier.Logics.RealArithmetic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Waldmeister Ring Proofs, Quantifier Elimination, and Lazy Verification (`arXiv:2404.12048`)

This module formalizes the mathematical results from Sections 3.1.1, 3.2, 3.3.1, and Table 1(a)
of Brown, Janota, and Olšák, *Symbolic Computation for All the Fun* (`arXiv:2404.12048`):

* Problem U25 (`main.tex:409-426`): commutative-ring proof of Waldmeister's monomial-linear
  goal `f d = f 1 * d` (via surjectivity, involutivity, `f x ^ 2 = x ^ 2`, `f 0 = 0`, and
  `f (x + 1) = f x + f 1`), plus complete characterization over integral domains and `ℝ`.
* Problem U87 (`main.tex:428-437`): commutative-ring proof of Waldmeister's monomial-linear
  goal `f d = f 1 * d` (via `f (f 0) = 0`, `f 0 = 0`, and `f (f x) = f x`), plus complete
  characterization over integral domains and `ℝ`.
* Quantifier elimination illustration `∃ x : ℝ, a < x ∧ x < b ↔ a < b` (`main.tex:443`).
* Problems U91 (`main.tex:483-491`) and U3 (`main.tex:494-501`): linear template verification,
  explicit `Cslib.Logic.RealArithmetic.Formula` quantifier elimination (for both Z3 and Tarski
  output formulas on U91), and complete characterizations via `template_and_qe_realArithmetic`.
* Problem C1 (`main.tex:610-625`): monomial quadratic QE via `Cslib.Logic.RealArithmetic.Formula`,
  lazy uniqueness verification, and full characterization via `lazy_verification_realArithmetic`.
* Template membership and refutation theorems matching Table 1(a) (`main.tex:652-682`).
-/

public section

namespace Papers.arxiv_2404_12048

open Cslib.Logic.RealArithmetic

/-! ## Section 3.1.1: Problem U25 over Commutative Rings and `ℝ` (`main.tex:409-426`) -/

section ProblemU25

/-- Ring-polymorphic specification of Problem U25 (`main.tex:410`):
`∀ x y : R, f (x * f x + f y) = y + f x ^ 2`. -/
def u25Spec {R : Type*} [CommRing R] (f : R → R) : Prop :=
  ∀ x y : R, f (x * f x + f y) = y + f x ^ 2

/-- Characterization of `u25Spec`. -/
theorem u25Spec_iff {R : Type*} [CommRing R] (f : R → R) :
    u25Spec f ↔ ∀ x y : R, f (x * f x + f y) = y + f x ^ 2 :=
  Iff.rfl

/-- Surjectivity of any solution to U25 (Musil's proof, `main.tex:423`). -/
theorem u25_surjective {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) :
    Function.Surjective f := by
  intro z
  refine ⟨f (z - f 0 ^ 2), ?_⟩
  have h := hf 0 (z - f 0 ^ 2)
  rw [zero_mul, zero_add] at h
  rw [h, sub_add_cancel]

/-- Involutivity of any solution to U25 over any commutative ring (`main.tex:418`):
`f (f x) = x`. -/
theorem u25_involutive {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) :
    Function.Involutive f := by
  rcases u25_surjective hf 0 with ⟨b, hb⟩
  intro y
  have h := hf b y
  rw [hb, mul_zero, zero_add, sq, mul_zero, add_zero] at h
  exact h

/-- Squaring identity for U25 over any commutative ring (`main.tex:419`): `f x ^ 2 = x ^ 2`. -/
theorem u25_sq {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) (x : R) :
    f x ^ 2 = x ^ 2 := by
  have hinv := u25_involutive hf
  have h1 := hf x (f 0)
  have h2 := hf (f x) (f 0)
  rw [hinv x, mul_comm (f x) x] at h2
  have heq : f 0 + f x ^ 2 = f 0 + x ^ 2 := h1.symm.trans h2
  exact add_left_cancel heq

/-- Value at zero for U25 over any commutative ring (`main.tex:421`): `f 0 = 0`. -/
theorem u25_zero {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) :
    f 0 = 0 := by
  have hinv := u25_involutive hf
  have hsq := u25_sq hf
  have h := hf 1 (f 0)
  rw [one_mul, hinv 0, add_zero, hinv 1, hsq 1, one_pow] at h
  have h' : 0 + 1 = f 0 + 1 := by rw [zero_add]; exact h
  exact (add_right_cancel h').symm

/-- Additive-square shift identity for U25 over any commutative ring:
`f (w + x ^ 2) = f w + x * f x`. -/
theorem u25_add_sq {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) (w x : R) :
    f (w + x ^ 2) = f w + x * f x := by
  have hinv := u25_involutive hf
  have hsq := u25_sq hf
  have h := hf x (f (f w))
  rw [hinv (f w), hinv w, hsq x] at h
  have h' := congrArg f h
  rw [hinv (x * f x + f w)] at h'
  rw [add_comm (f w)]
  exact h'.symm

/-- Unit-shift identity for U25 over any commutative ring (`main.tex:425`):
`f (x + 1) = f x + f 1`. -/
theorem u25_add_one {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) (x : R) :
    f (x + 1) = f x + f 1 := by
  have h := u25_add_sq hf x 1
  rw [one_pow, one_mul] at h
  exact h

/-- Waldmeister's commutative-ring theorem for U25 (`main.tex:412-413`):
every solution to U25 over any commutative ring `R` satisfies `f d = f 1 * d`. -/
theorem u25_ring_monomialLinear {R : Type*} [CommRing R] {f : R → R} (hf : u25Spec f) :
    IsMonomialLinearTemplateV2 f := by
  have h0 := u25_zero hf
  have hsq := u25_add_sq hf
  have h1 := u25_add_one hf
  -- Step 1: `f ((y + z) ^ 2) = f (2 * y * z) + y * f y + z * f z`
  have hsum_sq : ∀ y z : R, (y + z) * f (y + z) = f (2 * y * z) + y * f y + z * f z := by
    intro y z
    have hL : f ((y + z) ^ 2) = (y + z) * f (y + z) := by
      have h := hsq 0 (y + z)
      rw [zero_add, h0, zero_add] at h
      exact h
    have hR : f ((y + z) ^ 2) = f (2 * y * z) + y * f y + z * f z := by
      have hexp : (y + z) ^ 2 = (2 * y * z + y ^ 2) + z ^ 2 := by ring
      rw [hexp, hsq (2 * y * z + y ^ 2) z, hsq (2 * y * z) y]
    exact hL.symm.trans hR
  -- Step 2: `f (2 * y) = f y + y * f 1`
  have hdouble : ∀ y : R, f (2 * y) = f y + y * f 1 := by
    intro y
    have h := hsum_sq y 1
    rw [h1 y, mul_one, one_mul] at h
    have hexp : (y + 1) * (f y + f 1) = (f y + y * f 1) + y * f y + f 1 := by ring
    rw [hexp] at h
    exact (add_right_cancel (add_right_cancel h)).symm
  -- Step 3: `f (y + z) = f (y * z + z) - f (y * z) + f y`
  have hadd_formula : ∀ y z : R,
      (y + z) * f (y + z) = f (y * z) + y * z * f 1 + y * f y + z * f z := by
    intro y z
    have h := hsum_sq y z
    have h2 : 2 * y * z = 2 * (y * z) := by ring
    rw [h2, hdouble (y * z)] at h
    exact h
  have hshift : ∀ y z : R, f (y + z) = f (y * z + z) - f (y * z) + f y := by
    intro y z
    have hA := hadd_formula y z
    have hB := hadd_formula (y + 1) z
    have harg1 : y + 1 + z = (y + z) + 1 := by ring
    have harg2 : (y + 1) * z = y * z + z := by ring
    rw [harg1, h1 (y + z), harg2, h1 y] at hB
    have hsub : ((y + z) + 1) * (f (y + z) + f 1) - (y + z) * f (y + z) =
        f (y + z) + (y + z) * f 1 + f 1 := by ring
    have hdiff : f (y + z) + (y + z) * f 1 + f 1 =
        (f (y * z + z) + (y * z + z) * f 1 + (y + 1) * (f y + f 1) + z * f z) -
        (f (y * z) + y * z * f 1 + y * f y + z * f z) := by
      rw [← hsub, hB, hA]
    have hsimp : (f (y * z + z) + (y * z + z) * f 1 + (y + 1) * (f y + f 1) + z * f z) -
        (f (y * z) + y * z * f 1 + y * f y + z * f z) =
        (f (y * z + z) - f (y * z) + f y) + (y + z) * f 1 + f 1 := by ring
    rw [hsimp] at hdiff
    exact add_right_cancel (add_right_cancel hdiff)
  -- Step 4: Set `z = y` to get `f (2 * y) = f y + f y`, then compare with Step 2.
  refine (isMonomialLinearTemplateV2_iff f).mpr fun d ↦ ?_
  have hdd := hshift d d
  have hdd_l : d + d = 2 * d := by ring
  have hdd_r : d * d + d = d + d ^ 2 := by ring
  have hdd_r2 : d * d = d ^ 2 := by ring
  rw [hdd_l, hdd_r, hdd_r2, hsq d d] at hdd
  have hsq0 : f (d ^ 2) = d * f d := by
    have h := hsq 0 d
    rw [zero_add, h0, zero_add] at h
    exact h
  rw [hsq0] at hdd
  have hsimp : f d + d * f d - d * f d + f d = f d + f d := by ring
  rw [hsimp] at hdd
  have hcmp : f d + f d = f d + d * f 1 := hdd.symm.trans (hdouble d)
  have hfd : f d = d * f 1 := add_left_cancel hcmp
  rw [hfd, mul_comm]

/-- Complete characterization of Problem U25 over any commutative integral domain `R`. -/
theorem u25_iff_domain {R : Type*} [CommRing R] [IsDomain R] (f : R → R) :
    u25Spec f ↔ (∀ x : R, f x = x) ∨ (∀ x : R, f x = -x) := by
  constructor
  · intro hf
    have hlin : ∀ x : R, f x = f 1 * x :=
      (isMonomialLinearTemplateV2_iff f).mp (u25_ring_monomialLinear hf)
    have hsq1 : f 1 ^ 2 = 1 ^ 2 := u25_sq hf 1
    rw [one_pow] at hsq1
    have hfac : (f 1 - 1) * (f 1 + 1) = 0 := by
      have : (f 1 - 1) * (f 1 + 1) = f 1 ^ 2 - 1 := by ring
      rw [this, hsq1, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · left
      have hf1 : f 1 = 1 := sub_eq_zero.mp h1
      intro x
      rw [hlin x, hf1, one_mul]
    · right
      have hf1 : f 1 = -1 := eq_neg_of_add_eq_zero_left hm1
      intro x
      rw [hlin x, hf1, neg_one_mul]
  · rintro (h | h) x y
    · rw [h (x * f x + f y), h x, h y]
      ring
    · rw [h (x * f x + f y), h x, h y]
      ring

/-- Complete characterization of Problem U25 over `ℝ` (`main.tex:411`):
the only two real solutions are `f x = x` and `f x = -x`. -/
theorem u25_iff (f : ℝ → ℝ) :
    u25Spec f ↔ (∀ x : ℝ, f x = x) ∨ (∀ x : ℝ, f x = -x) :=
  u25_iff_domain f

/-- Applying Waldmeister ring-to-real transfer (`ring_template_verification_sound`) to U25
(`main.tex:363-395, 412-413`): every real solution fits the monomial linear template. -/
theorem u25_real_isMonomialLinear (f : ℝ → ℝ) (hf : u25Spec f) :
    IsMonomialLinearTemplate f :=
  ring_template_verification_sound
    (RingSpec := fun R _ ↦ u25Spec (R := R))
    (T1 := fun R _ ↦ IsMonomialLinearTemplate (R := R))
    (T2 := fun R _ ↦ IsMonomialLinearTemplateV2 (R := R))
    (fun _ _ _ hg ↦ u25_ring_monomialLinear hg)
    (fun g hg ↦ (isMonomialLinearTemplate_iff_v2 g).mpr hg)
    f hf

/-- Table 1(a) (`main.tex:661`): U25 refutes the constant and monomial quadratic templates
while all solutions fit the monomial linear, linear, and quadratic templates. -/
theorem u25_templates :
    (∃ f : ℝ → ℝ, u25Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, u25Spec f ∧ ¬ IsMonomialQuadraticTemplate f) ∧
    (∀ f : ℝ → ℝ, u25Spec f →
      IsMonomialLinearTemplate f ∧ IsLinearTemplate f ∧ IsQuadraticTemplate f) := by
  have hid : u25Spec id := (u25_iff id).mpr (Or.inl fun _ ↦ rfl)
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
      (isMonomialLinearTemplate_iff_v2 f).mpr (u25_ring_monomialLinear hf)
    exact ⟨hml, hml.toLinear, hml.toQuadratic⟩

end ProblemU25

/-! ## Section 3.1.1: Problem U87 over Commutative Rings and `ℝ` (`main.tex:428-437`) -/

section ProblemU87

/-- Ring-polymorphic specification of Problem U87 (`main.tex:431`):
`∀ x y z : R, f (x + y ^ 2 + z) = f (f x) + y * f y + f z`. -/
def u87Spec {R : Type*} [CommRing R] (f : R → R) : Prop :=
  ∀ x y z : R, f (x + y ^ 2 + z) = f (f x) + y * f y + f z

/-- Characterization of `u87Spec`. -/
theorem u87Spec_iff {R : Type*} [CommRing R] (f : R → R) :
    u87Spec f ↔ ∀ x y z : R, f (x + y ^ 2 + z) = f (f x) + y * f y + f z :=
  Iff.rfl

/-- Waldmeister intermediate identity (`main.tex:435`): `f (f 0) = 0`. -/
theorem u87_zero_zero {R : Type*} [CommRing R] {f : R → R} (hf : u87Spec f) :
    f (f 0) = 0 := by
  have h := hf 0 0 0
  rw [sq, zero_mul, add_zero, add_zero, zero_mul, add_zero] at h
  have h' : 0 + f 0 = f (f 0) + f 0 := by rw [zero_add]; exact h
  exact (add_right_cancel h').symm

/-- Value at zero for U87 over any commutative ring: `f 0 = 0`. -/
theorem u87_zero {R : Type*} [CommRing R] {f : R → R} (hf : u87Spec f) :
    f 0 = 0 := by
  have hcomp : ∀ x : R, f x = f (f x) + f 0 := by
    intro x
    have h := hf x 0 0
    rw [sq, zero_mul, add_zero, add_zero, zero_mul, add_zero] at h
    exact h
  have hadd_sq : ∀ x y : R, f (x + y ^ 2) = f x + y * f y := by
    intro x y
    have h := hf x y 0
    rw [add_zero] at h
    calc
      f (x + y ^ 2) = (f (f x) + f 0) + y * f y := by rw [h]; ring
      _ = f x + y * f y := by rw [← hcomp x]
  have h1 : f 1 = f 0 + f 1 := by
    have h := hadd_sq 0 1
    rw [one_pow, zero_add, one_mul] at h
    exact h
  have h2 : f 1 = 0 + f 1 := by
    have h := hf 0 0 1
    rw [sq, zero_mul, add_zero, zero_add, zero_mul, add_zero, u87_zero_zero hf] at h
    exact h
  exact add_right_cancel (h1.symm.trans h2)

/-- Waldmeister intermediate identity (`main.tex:437`): `f (f x) = f x`. -/
theorem u87_idempotent {R : Type*} [CommRing R] {f : R → R} (hf : u87Spec f) (x : R) :
    f (f x) = f x := by
  have h := hf x 0 0
  rw [sq, zero_mul, add_zero, add_zero, zero_mul, add_zero, u87_zero hf, add_zero] at h
  exact h.symm

/-- Waldmeister's commutative-ring theorem for U87 (`main.tex:428-431`):
every solution to U87 over any commutative ring `R` satisfies `f d = f 1 * d`. -/
theorem u87_ring_monomialLinear {R : Type*} [CommRing R] {f : R → R} (hf : u87Spec f) :
    IsMonomialLinearTemplateV2 f := by
  have h0 := u87_zero hf
  have hidem := u87_idempotent hf
  have hadd : ∀ x z : R, f (x + z) = f x + f z := by
    intro x z
    have h := hf x 0 z
    rw [sq, zero_mul, add_zero, zero_mul, add_zero, hidem x] at h
    exact h
  have hsq : ∀ y : R, f (y ^ 2) = y * f y := by
    intro y
    have h := hf 0 y 0
    rw [zero_add, add_zero, hidem 0, h0, zero_add, add_zero] at h
    exact h
  refine (isMonomialLinearTemplateV2_iff f).mpr fun d ↦ ?_
  have hexp : (d + 1) ^ 2 = d ^ 2 + (d + d) + 1 := by ring
  have hL : f ((d + 1) ^ 2) = d * f d + (f d + f d) + f 1 := by
    rw [hexp, hadd (d ^ 2 + (d + d)) 1, hadd (d ^ 2) (d + d), hadd d d, hsq d]
  have hR : f ((d + 1) ^ 2) = d * f d + d * f 1 + f d + f 1 := by
    rw [hsq (d + 1), hadd d 1]
    ring
  have heq : (d * f d + f d + f 1) + f d = (d * f d + f d + f 1) + d * f 1 := by
    have h := hL.symm.trans hR
    calc
      (d * f d + f d + f 1) + f d = d * f d + (f d + f d) + f 1 := by ring
      _ = d * f d + d * f 1 + f d + f 1 := h
      _ = (d * f d + f d + f 1) + d * f 1 := by ring
  have hfd : f d = d * f 1 := add_left_cancel heq
  rw [hfd, mul_comm]

/-- Complete characterization of Problem U87 over any commutative integral domain `R`. -/
theorem u87_iff_domain {R : Type*} [CommRing R] [IsDomain R] (f : R → R) :
    u87Spec f ↔ (∀ x : R, f x = x) ∨ (∀ x : R, f x = 0) := by
  constructor
  · intro hf
    have hlin : ∀ x : R, f x = f 1 * x :=
      (isMonomialLinearTemplateV2_iff f).mp (u87_ring_monomialLinear hf)
    have hidem1 : f (f 1) = f 1 := u87_idempotent hf 1
    rw [hlin (f 1)] at hidem1
    have hfac : f 1 * (f 1 - 1) = 0 := by
      have : f 1 * (f 1 - 1) = f 1 * f 1 - f 1 := by ring
      rw [this, hidem1, sub_self]
    rcases mul_eq_zero.mp hfac with h0 | h1
    · right
      intro x
      rw [hlin x, h0, zero_mul]
    · left
      have hf1 : f 1 = 1 := sub_eq_zero.mp h1
      intro x
      rw [hlin x, hf1, one_mul]
  · rintro (h | h) x y z
    · rw [h (x + y ^ 2 + z), h (f x), h x, h y, h z]
      ring
    · rw [h (x + y ^ 2 + z), h (f x), h y, h z]
      ring

/-- Complete characterization of Problem U87 over `ℝ` (`main.tex:432`):
the only two real solutions are `f x = x` and `f x = 0`. -/
theorem u87_iff (f : ℝ → ℝ) :
    u87Spec f ↔ (∀ x : ℝ, f x = x) ∨ (∀ x : ℝ, f x = 0) :=
  u87_iff_domain f

/-- Table 1(a) (`main.tex:680`): U87 refutes the constant and monomial quadratic templates
while all solutions fit the monomial linear, linear, and quadratic templates. -/
theorem u87_templates :
    (∃ f : ℝ → ℝ, u87Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, u87Spec f ∧ ¬ IsMonomialQuadraticTemplate f) ∧
    (∀ f : ℝ → ℝ, u87Spec f →
      IsMonomialLinearTemplate f ∧ IsLinearTemplate f ∧ IsQuadraticTemplate f) := by
  have hid : u87Spec id := (u87_iff id).mpr (Or.inl fun _ ↦ rfl)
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
      (isMonomialLinearTemplate_iff_v2 f).mpr (u87_ring_monomialLinear hf)
    exact ⟨hml, hml.toLinear, hml.toQuadratic⟩

end ProblemU87

/-! ## Section 3.2: Quantifier Elimination (`main.tex:443, 483-502`) -/

section QuantifierElimination

/-- Helper subtraction term `s - t` in `Cslib.Logic.RealArithmetic.Term`. -/
private def raSub {n : ℕ} (s t : Term n) : Term n :=
  .add s (.mul (.const (-1)) t)

/-- Helper squaring term `t * t` in `Cslib.Logic.RealArithmetic.Term`. -/
private def raSq {n : ℕ} (t : Term n) : Term n :=
  .mul t t

/-- Helper equality formula `s = t` in `Cslib.Logic.RealArithmetic.Formula`. -/
private def raEq {n : ℕ} (s t : Term n) : Formula n :=
  .eqZero (raSub s t)

/-- Helper non-negativity formula `t ≥ 0` in `Cslib.Logic.RealArithmetic.Formula`. -/
private def raGeZero {n : ℕ} (t : Term n) : Formula n :=
  .not (.ltZero t)

/-- Helper non-positivity formula `t ≤ 0` in `Cslib.Logic.RealArithmetic.Formula`. -/
private def raLeZero {n : ℕ} (t : Term n) : Formula n :=
  .not (.ltZero (.mul (.const (-1)) t))

/-- Quantifier elimination illustration (`main.tex:443`):
`∃ x : ℝ, a < x ∧ x < b` is equivalent to `a < b`. -/
theorem qe_between_iff (a b : ℝ) :
    (∃ x : ℝ, a < x ∧ x < b) ↔ a < b := by
  constructor
  · rintro ⟨x, hax, hxb⟩
    exact lt_trans hax hxb
  · intro hab
    exact ⟨(a + b) / 2, by linarith, by linarith⟩

/-! ### Problem U91 (`main.tex:483-491`) -/

/-- Specification of Problem U91 (`main.tex:483`):
`∀ x y : ℝ, f ((x - y) ^ 2) = f x ^ 2 - 2 * x * f y + y ^ 2`. -/
def u91Spec (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f ((x - y) ^ 2) = f x ^ 2 - 2 * x * f y + y ^ 2

/-- Characterization of `u91Spec`. -/
theorem u91Spec_iff (f : ℝ → ℝ) :
    u91Spec f ↔ ∀ x y : ℝ, f ((x - y) ^ 2) = f x ^ 2 - 2 * x * f y + y ^ 2 :=
  Iff.rfl

/-- Template verification for Problem U91 (`main.tex:484`): every solution is linear. -/
theorem u91_isLinear {f : ℝ → ℝ} (hf : u91Spec f) :
    IsLinearTemplate f := by
  have hdiag : ∀ x : ℝ, f 0 = (f x - x) ^ 2 := by
    intro x
    have h := hf x x
    rw [sub_self, zero_pow (by norm_num)] at h
    linarith [h]
  have hf0_sq : f 0 = f 0 ^ 2 := by
    have h := hdiag 0
    rw [sub_zero] at h
    exact h
  have hf0_cases : f 0 = 0 ∨ f 0 = 1 := by
    have hfac : f 0 * (f 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hf0_cases with hf0 | hf0
  · refine (isLinearTemplate_iff f).mpr ⟨1, 0, fun x ↦ ?_⟩
    have hx := hdiag x
    rw [hf0] at hx
    have hsub : f x - x = 0 := sq_eq_zero_iff.mp hx.symm
    linarith
  · have hpm : ∀ x : ℝ, f x = x + 1 ∨ f x = x - 1 := by
      intro x
      have hx := hdiag x
      rw [hf0] at hx
      have hfac : (f x - x - 1) * (f x - x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | hm1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have h_ne_half : ∀ x : ℝ, x ≠ 1 / 2 → f x = x + 1 := by
      intro x hxhalf
      rcases hpm x with hp | hm
      · exact hp
      · exfalso
        have hx0 : x ≠ 0 := by
          intro hx0
          rw [hx0] at hm
          linarith
        have hsq := hf x 0
        rw [sub_zero, hf0, hm] at hsq
        rcases hpm (x ^ 2) with h2p | h2m
        · apply hx0
          linarith
        · apply hxhalf
          linarith
    have h_half : f (1 / 2) = 1 / 2 + 1 := by
      rcases hpm (1 / 2) with hp | hm
      · exact hp
      · exfalso
        have h1 : f 1 = 2 := by
          have := h_ne_half 1 (by norm_num)
          linarith
        have hq : f (1 / 4) = 5 / 4 := by
          have := h_ne_half (1 / 4) (by norm_num)
          linarith
        have heq := hf (1 / 2) 1
        have hsub : ((1 / 2 : ℝ) - 1) ^ 2 = 1 / 4 := by norm_num
        rw [hsub, hq, hm, h1] at heq
        linarith
    refine (isLinearTemplate_iff f).mpr ⟨1, 1, fun x ↦ ?_⟩
    by_cases hx : x = 1 / 2
    · rw [hx, h_half]; ring
    · rw [h_ne_half x hx]; ring

/-- Inlined `Cslib.Logic.RealArithmetic.Formula` for Problem U91 under the linear template
`f x = a * x + b` (`main.tex:485`), with parameters `(a, b) : Fin 2 → ℝ` and universal
variables `(x, y) : Fin 2 → ℝ`. -/
def u91InlinedFormula : Formula (2 + 2) :=
  let a : Term 4 := .var 0
  let b : Term 4 := .var 1
  let x : Term 4 := .var 2
  let y : Term 4 := .var 3
  let fx : Term 4 := .add (.mul a x) b
  let fy : Term 4 := .add (.mul a y) b
  let lhs : Term 4 := .add (.mul a (raSq (raSub x y))) b
  let rhs : Term 4 := .add (raSub (raSq fx) (.mul (.const 2) (.mul x fy))) (raSq y)
  raEq lhs rhs

/-- Z3 quantifier-elimination output formula for Problem U91 (`main.tex:486-487`):
`a = 1 ∧ (b = 0 ∨ b = 1)`. -/
def u91Z3Formula : Formula 2 :=
  let a : Term 2 := .var 0
  let b : Term 2 := .var 1
  .and (raEq a (.const 1)) (.or (raEq b (.const 0)) (raEq b (.const 1)))

/-- Tarski quantifier-elimination output formula for Problem U91 (`main.tex:490`):
`-1 + a = 0 ∧ b ≥ 0 ∧ -1 + b ≤ 0 ∧ (b = 0 ∨ -1 + b = 0)`. -/
def u91TarskiFormula : Formula 2 :=
  let a : Term 2 := .var 0
  let b : Term 2 := .var 1
  let ma1 : Term 2 := .add (.const (-1)) a
  let mb1 : Term 2 := .add (.const (-1)) b
  .and (.eqZero ma1)
    (.and (raGeZero b)
      (.and (raLeZero mb1) (.or (.eqZero b) (.eqZero mb1))))

/-- Quantifier elimination for Problem U91 (Z3 output, `main.tex:486-487`):
`x ↦ a * x + b` satisfies U91 iff `a = 1 ∧ (b = 0 ∨ b = 1)`. -/
theorem u91_linear_qe_z3 (a b : ℝ) :
    u91Spec (fun x ↦ a * x + b) ↔ a = 1 ∧ (b = 0 ∨ b = 1) := by
  constructor
  · intro h
    have h00 := h 0 0
    have h10 := h 1 0
    have h01 := h 0 1
    have h11 := h 1 1
    have ha : a = 1 := by nlinarith
    have hb_sq : b ^ 2 = b := by nlinarith
    have hb : b = 0 ∨ b = 1 := by
      have hfac : b * (b - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hb0 | hb1
      · exact Or.inl hb0
      · exact Or.inr (sub_eq_zero.mp hb1)
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl | rfl⟩ x y <;> ring

/-- Quantifier elimination for Problem U91 (Tarski output, `main.tex:490`):
`x ↦ a * x + b` satisfies U91 iff
`-1 + a = 0 ∧ b ≥ 0 ∧ -1 + b ≤ 0 ∧ (b = 0 ∨ -1 + b = 0)`. -/
theorem u91_linear_qe_tarski (a b : ℝ) :
    u91Spec (fun x ↦ a * x + b) ↔
      -1 + a = 0 ∧ b ≥ 0 ∧ -1 + b ≤ 0 ∧ (b = 0 ∨ -1 + b = 0) := by
  rw [u91_linear_qe_z3]
  constructor
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, Or.inl rfl⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · rintro ⟨ha, _, _, hb0 | hb1⟩
    · exact ⟨by linarith, Or.inl hb0⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩

/-- Inlining `linearTemplateEval p` into `u91Spec` corresponds exactly to
`u91InlinedFormula.existsForallSolutionSet`. -/
theorem u91_inlined_iff (p : Fin 2 → ℝ) :
    u91Spec (linearTemplateEval p) ↔ p ∈ u91InlinedFormula.existsForallSolutionSet := by
  constructor
  · intro hp y
    have h := hp (y 0) (y 1)
    simp only [linearTemplateEval_apply] at h
    simp only [u91InlinedFormula, raEq, raSub, raSq, Formula.solutionSet, Term.eval,
      Set.mem_ofPred_eq]
    have h0 : Fin.addCases p y (0 : Fin 4) = p 0 := rfl
    have h1 : Fin.addCases p y (1 : Fin 4) = p 1 := rfl
    have h2 : Fin.addCases p y (2 : Fin 4) = y 0 := rfl
    have h3 : Fin.addCases p y (3 : Fin 4) = y 1 := rfl
    rw [h0, h1, h2, h3]
    push_cast
    linarith [h]
  · intro hp x y
    have h := hp (fun i : Fin 2 ↦ if i = 0 then x else y)
    simp only [u91InlinedFormula, raEq, raSub, raSq, Formula.solutionSet, Term.eval,
      Set.mem_ofPred_eq] at h
    have h0 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (0 : Fin 4) = p 0 := rfl
    have h1 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (1 : Fin 4) = p 1 := rfl
    have h2 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (2 : Fin 4) = x := rfl
    have h3 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (3 : Fin 4) = y := rfl
    rw [h0, h1, h2, h3] at h
    push_cast at h
    simp only [linearTemplateEval_apply]
    linarith

/-- `Cslib.Logic.RealArithmetic` QE equivalence for Problem U91 (Z3 output, `main.tex:486`). -/
theorem u91_qe_z3_realArithmetic :
    u91Z3Formula.solutionSet = u91InlinedFormula.existsForallSolutionSet := by
  ext p
  rw [← u91_inlined_iff p]
  have hspec : u91Spec (linearTemplateEval p) ↔ u91Spec (fun x ↦ p 0 * x + p 1) := by
    simp only [u91Spec_iff, linearTemplateEval_apply]
  rw [hspec, u91_linear_qe_z3]
  simp only [u91Z3Formula, raEq, raSub, Formula.solutionSet, Term.eval,
    Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
  push_cast
  constructor
  · rintro ⟨ha, hb0 | hb1⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
  · rintro ⟨ha, hb0 | hb1⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩

/-- `Cslib.Logic.RealArithmetic` QE equivalence for Problem U91 (Tarski output, `main.tex:490`). -/
theorem u91_qe_tarski_realArithmetic :
    u91TarskiFormula.solutionSet = u91InlinedFormula.existsForallSolutionSet := by
  ext p
  rw [← u91_inlined_iff p]
  have hspec : u91Spec (linearTemplateEval p) ↔ u91Spec (fun x ↦ p 0 * x + p 1) := by
    simp only [u91Spec_iff, linearTemplateEval_apply]
  rw [hspec, u91_linear_qe_tarski]
  simp only [u91TarskiFormula, raGeZero, raLeZero, Formula.solutionSet, Term.eval,
    Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  push_cast
  constructor
  · rintro ⟨ha, hge, hle, hb0 | hb1⟩
    · exact ⟨ha, hge, by linarith, Or.inl hb0⟩
    · exact ⟨ha, hge, by linarith, Or.inr hb1⟩
  · rintro ⟨ha, hge, hle, hb0 | hb1⟩
    · exact ⟨ha, hge, by linarith, Or.inl hb0⟩
    · exact ⟨ha, hge, by linarith, Or.inr hb1⟩

/-- Complete solution characterization for Problem U91 (`main.tex:483-491`), obtained via
`template_and_qe_realArithmetic`: `f x = x` or `f x = x + 1`. -/
theorem u91_iff (f : ℝ → ℝ) :
    u91Spec f ↔ (∀ x : ℝ, f x = x) ∨ (∀ x : ℝ, f x = x + 1) := by
  have htemp : ∀ g : ℝ → ℝ, u91Spec g → ∃ p : Fin 2 → ℝ, g = linearTemplateEval p :=
    fun g hg ↦ (isLinearTemplate_iff_exists_eval g).mp (u91_isLinear hg)
  rw [template_and_qe_realArithmetic htemp u91_inlined_iff u91_qe_z3_realArithmetic f]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [u91Z3Formula, raEq, raSub, Formula.solutionSet, Term.eval,
      Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq] at hp
    push_cast at hp
    rcases hp with ⟨ha, hb0 | hb1⟩
    · left
      intro x
      rw [linearTemplateEval_apply]
      have hp0 : p 0 = 1 := by linarith
      have hp1 : p 1 = 0 := by linarith
      rw [hp0, hp1]
      ring
    · right
      intro x
      rw [linearTemplateEval_apply]
      have hp0 : p 0 = 1 := by linarith
      have hp1 : p 1 = 1 := by linarith
      rw [hp0, hp1]
      ring
  · rintro (h | h)
    · refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_, funext fun x ↦ ?_⟩
      · simp only [u91Z3Formula, raEq, raSub, Formula.solutionSet, Term.eval,
          Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        norm_num
      · rw [linearTemplateEval_apply, h x]
        norm_num
    · refine ⟨fun _ ↦ 1, ?_, funext fun x ↦ ?_⟩
      · simp only [u91Z3Formula, raEq, raSub, Formula.solutionSet, Term.eval,
          Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        norm_num
      · rw [linearTemplateEval_apply, h x]
        ring

/-- Table 1(a) (`main.tex:682`): U91 refutes the constant, monomial linear, and monomial
quadratic templates while all solutions fit the linear and quadratic templates. -/
theorem u91_templates :
    (∃ f : ℝ → ℝ, u91Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, u91Spec f ∧ ¬ IsMonomialLinearTemplate f) ∧
    (∃ f : ℝ → ℝ, u91Spec f ∧ ¬ IsMonomialQuadraticTemplate f) ∧
    (∀ f : ℝ → ℝ, u91Spec f → IsLinearTemplate f ∧ IsQuadraticTemplate f) := by
  have h1 : u91Spec (fun x ↦ x + 1) := (u91_iff _).mpr (Or.inr fun _ ↦ rfl)
  refine ⟨⟨fun x ↦ x + 1, h1, ?_⟩, ⟨fun x ↦ x + 1, h1, ?_⟩, ⟨fun x ↦ x + 1, h1, ?_⟩, ?_⟩
  · intro hc
    rcases (isConstTemplate_iff _).mp hc with ⟨c, hc⟩
    have h0 := hc 0
    have h1' := hc 1
    linarith
  · intro hml
    rcases (isMonomialLinearTemplate_iff _).mp hml with ⟨a, ha⟩
    have h0 := ha 0
    linarith
  · intro hmq
    rcases (isMonomialQuadraticTemplate_iff _).mp hmq with ⟨a, ha⟩
    have h0 := ha 0
    linarith
  · intro f hf
    have hlin := u91_isLinear hf
    exact ⟨hlin, hlin.toQuadratic⟩

/-! ### Problem U3 (`main.tex:494-501`) -/

/-- Specification of Problem U3 (`main.tex:495`): `∀ x y : ℝ, f (x + y) = f x + y`. -/
def u3Spec (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + y) = f x + y

/-- Characterization of `u3Spec`. -/
theorem u3Spec_iff (f : ℝ → ℝ) :
    u3Spec f ↔ ∀ x y : ℝ, f (x + y) = f x + y :=
  Iff.rfl

/-- Template verification for Problem U3 (`main.tex:496`): every solution is linear. -/
theorem u3_isLinear {f : ℝ → ℝ} (hf : u3Spec f) :
    IsLinearTemplate f := by
  refine (isLinearTemplate_iff f).mpr ⟨1, f 0, fun x ↦ ?_⟩
  have h := hf 0 x
  rw [zero_add] at h
  linarith

/-- Quantifier elimination for Problem U3 (`main.tex:498`):
`x ↦ a * x + b` satisfies U3 iff `-1 + a = 0`. -/
theorem u3_linear_qe (a b : ℝ) :
    u3Spec (fun x ↦ a * x + b) ↔ -1 + a = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    linarith
  · intro ha x y
    have ha1 : a = 1 := by linarith
    rw [ha1]
    ring

/-- Inlined `Cslib.Logic.RealArithmetic.Formula` for Problem U3 under `f x = a * x + b`. -/
def u3InlinedFormula : Formula (2 + 2) :=
  let a : Term 4 := .var 0
  let b : Term 4 := .var 1
  let x : Term 4 := .var 2
  let y : Term 4 := .var 3
  raEq (.add (.mul a (.add x y)) b) (.add (.add (.mul a x) b) y)

/-- Z3 and Tarski QE output formula for Problem U3 (`main.tex:498`): `-1 + a = 0`. -/
def u3QEFormula : Formula 2 :=
  .eqZero (.add (.const (-1)) (.var 0))

/-- Inlining `linearTemplateEval p` into `u3Spec` matches
`u3InlinedFormula.existsForallSolutionSet`. -/
theorem u3_inlined_iff (p : Fin 2 → ℝ) :
    u3Spec (linearTemplateEval p) ↔ p ∈ u3InlinedFormula.existsForallSolutionSet := by
  constructor
  · intro hp y
    have h := hp (y 0) (y 1)
    simp only [linearTemplateEval_apply] at h
    simp only [u3InlinedFormula, raEq, raSub, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq]
    have h0 : Fin.addCases p y (0 : Fin 4) = p 0 := rfl
    have h1 : Fin.addCases p y (1 : Fin 4) = p 1 := rfl
    have h2 : Fin.addCases p y (2 : Fin 4) = y 0 := rfl
    have h3 : Fin.addCases p y (3 : Fin 4) = y 1 := rfl
    rw [h0, h1, h2, h3]
    push_cast
    linarith
  · intro hp x y
    have h := hp (fun i : Fin 2 ↦ if i = 0 then x else y)
    simp only [u3InlinedFormula, raEq, raSub, Formula.solutionSet, Term.eval,
      Set.mem_ofPred_eq] at h
    have h0 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (0 : Fin 4) = p 0 := rfl
    have h1 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (1 : Fin 4) = p 1 := rfl
    have h2 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (2 : Fin 4) = x := rfl
    have h3 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (3 : Fin 4) = y := rfl
    rw [h0, h1, h2, h3] at h
    push_cast at h
    simp only [linearTemplateEval_apply]
    linarith

/-- `Cslib.Logic.RealArithmetic` QE equivalence for Problem U3 (`main.tex:498`). -/
theorem u3_qe_realArithmetic :
    u3QEFormula.solutionSet = u3InlinedFormula.existsForallSolutionSet := by
  ext p
  rw [← u3_inlined_iff p]
  have hspec : u3Spec (linearTemplateEval p) ↔ u3Spec (fun x ↦ p 0 * x + p 1) := by
    simp only [u3Spec_iff, linearTemplateEval_apply]
  rw [hspec, u3_linear_qe]
  simp only [u3QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq]
  push_cast
  rfl

/-- Complete parameterized characterization of Problem U3 (`main.tex:494-501`), obtained via
`template_and_qe_realArithmetic`: `∃ b : ℝ, ∀ x : ℝ, f x = x + b`. -/
theorem u3_iff (f : ℝ → ℝ) :
    u3Spec f ↔ ∃ b : ℝ, ∀ x : ℝ, f x = x + b := by
  have htemp : ∀ g : ℝ → ℝ, u3Spec g → ∃ p : Fin 2 → ℝ, g = linearTemplateEval p :=
    fun g hg ↦ (isLinearTemplate_iff_exists_eval g).mp (u3_isLinear hg)
  rw [template_and_qe_realArithmetic htemp u3_inlined_iff u3_qe_realArithmetic f]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [u3QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq] at hp
    push_cast at hp
    refine ⟨p 1, fun x ↦ ?_⟩
    rw [linearTemplateEval_apply]
    have hp0 : p 0 = 1 := by linarith
    rw [hp0, one_mul]
  · rintro ⟨b, hb⟩
    refine ⟨fun i ↦ if i = 0 then 1 else b, ?_, funext fun x ↦ ?_⟩
    · simp only [u3QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq]
      norm_num
    · rw [linearTemplateEval_apply, hb x]
      simp

/-- Table 1(a) (`main.tex:652`): U3 refutes the constant, monomial linear, and monomial
quadratic templates while all solutions fit the linear and quadratic templates. -/
theorem u3_templates :
    (∃ f : ℝ → ℝ, u3Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, u3Spec f ∧ ¬ IsMonomialLinearTemplate f) ∧
    (∃ f : ℝ → ℝ, u3Spec f ∧ ¬ IsMonomialQuadraticTemplate f) ∧
    (∀ f : ℝ → ℝ, u3Spec f → IsLinearTemplate f ∧ IsQuadraticTemplate f) := by
  have h1 : u3Spec (fun x ↦ x + 1) := (u3_iff _).mpr ⟨1, fun _ ↦ rfl⟩
  refine ⟨⟨fun x ↦ x + 1, h1, ?_⟩, ⟨fun x ↦ x + 1, h1, ?_⟩, ⟨fun x ↦ x + 1, h1, ?_⟩, ?_⟩
  · intro hc
    rcases (isConstTemplate_iff _).mp hc with ⟨c, hc⟩
    have h0 := hc 0
    have h1' := hc 1
    linarith
  · intro hml
    rcases (isMonomialLinearTemplate_iff _).mp hml with ⟨a, ha⟩
    have h0 := ha 0
    linarith
  · intro hmq
    rcases (isMonomialQuadraticTemplate_iff _).mp hmq with ⟨a, ha⟩
    have h0 := ha 0
    linarith
  · intro f hf
    have hlin := u3_isLinear hf
    exact ⟨hlin, hlin.toQuadratic⟩

end QuantifierElimination

/-! ## Section 3.3.1: Lazy Verification — Problem C1 (`main.tex:599-626`) -/

section ProblemC1

/-- Specification of Problem C1 (`main.tex:611`):
`f (x + y) + 2 * f (x - y) - 4 * f x + x * f y = 3 * y ^ 2 - x ^ 2 - 2 * x * y + x * y ^ 2`
for all `x, y : ℝ`. -/
def c1Spec (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ,
    f (x + y) + 2 * f (x - y) - 4 * f x + x * f y =
      3 * y ^ 2 - x ^ 2 - 2 * x * y + x * y ^ 2

/-- Characterization of `c1Spec`. -/
theorem c1Spec_iff (f : ℝ → ℝ) :
    c1Spec f ↔
      ∀ x y : ℝ,
        f (x + y) + 2 * f (x - y) - 4 * f x + x * f y =
          3 * y ^ 2 - x ^ 2 - 2 * x * y + x * y ^ 2 :=
  Iff.rfl

/-- Quantifier elimination for Problem C1 on the monomial quadratic template (`main.tex:618`):
`x ↦ a * x ^ 2` satisfies C1 iff `-1 + a = 0`. -/
theorem c1_monomialQuadratic_qe (a : ℝ) :
    c1Spec (fun x ↦ a * x ^ 2) ↔ -1 + a = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    linarith
  · intro ha x y
    have ha1 : a = 1 := by linarith
    rw [ha1]
    ring

/-- Inlined `Cslib.Logic.RealArithmetic.Formula` for Problem C1 under `f x = a * x ^ 2`. -/
def c1InlinedFormula : Formula (1 + 2) :=
  let a : Term 3 := .var 0
  let x : Term 3 := .var 1
  let y : Term 3 := .var 2
  let lhs : Term 3 :=
    .add
      (raSub
        (.add (.mul a (raSq (.add x y)))
          (.mul (.const 2) (.mul a (raSq (raSub x y)))))
        (.mul (.const 4) (.mul a (raSq x))))
      (.mul x (.mul a (raSq y)))
  let rhs : Term 3 :=
    .add
      (raSub
        (raSub (.mul (.const 3) (raSq y)) (raSq x))
        (.mul (.const 2) (.mul x y)))
      (.mul x (raSq y))
  raEq lhs rhs

/-- Tarski QE output formula for Problem C1 (`main.tex:618`): `-1 + a = 0`. -/
def c1QEFormula : Formula 1 :=
  .eqZero (.add (.const (-1)) (.var 0))

/-- Inlining `monomialQuadraticTemplateEval p` into `c1Spec` matches
`c1InlinedFormula.existsForallSolutionSet`. -/
theorem c1_inlined_iff (p : Fin 1 → ℝ) :
    c1Spec (monomialQuadraticTemplateEval p) ↔ p ∈ c1InlinedFormula.existsForallSolutionSet := by
  constructor
  · intro hp y
    have h := hp (y 0) (y 1)
    simp only [monomialQuadraticTemplateEval_apply] at h
    simp only [c1InlinedFormula, raEq, raSub, raSq, Formula.solutionSet, Term.eval,
      Set.mem_ofPred_eq]
    have h0 : Fin.addCases p y (0 : Fin 3) = p 0 := rfl
    have h1 : Fin.addCases p y (1 : Fin 3) = y 0 := rfl
    have h2 : Fin.addCases p y (2 : Fin 3) = y 1 := rfl
    rw [h0, h1, h2]
    push_cast
    linarith [h]
  · intro hp x y
    have h := hp (fun i : Fin 2 ↦ if i = 0 then x else y)
    simp only [c1InlinedFormula, raEq, raSub, raSq, Formula.solutionSet, Term.eval,
      Set.mem_ofPred_eq] at h
    have h0 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (0 : Fin 3) = p 0 := rfl
    have h1 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (1 : Fin 3) = x := rfl
    have h2 : Fin.addCases p (fun i : Fin 2 ↦ if i = 0 then x else y) (2 : Fin 3) = y := rfl
    rw [h0, h1, h2] at h
    push_cast at h
    simp only [monomialQuadraticTemplateEval_apply]
    linarith

/-- `Cslib.Logic.RealArithmetic` QE equivalence for Problem C1 (`main.tex:618`). -/
theorem c1_qe_realArithmetic :
    c1QEFormula.solutionSet = c1InlinedFormula.existsForallSolutionSet := by
  ext p
  rw [← c1_inlined_iff p]
  have hspec :
      c1Spec (monomialQuadraticTemplateEval p) ↔ c1Spec (fun x ↦ p 0 * x ^ 2) := by
    simp only [c1Spec_iff, monomialQuadraticTemplateEval_apply]
  rw [hspec, c1_monomialQuadratic_qe]
  simp only [c1QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq]
  push_cast
  rfl

/-- Lazy-verification uniqueness step for Problem C1 (`main.tex:622-625`):
`f (x) = x ^ 2` is the only solution of `c1Spec`. -/
theorem c1_lazy_prove_unsat :
    ProveUnsat c1Spec
      (fun f ↦ ∃ p ∈ c1QEFormula.solutionSet, f = monomialQuadraticTemplateEval p) := by
  rw [proveUnsat_iff]
  intro f hf
  let g : ℝ → ℝ := fun x ↦ f x - x ^ 2
  have hg : ∀ x y : ℝ, g (x + y) + 2 * g (x - y) - 4 * g x + x * g y = 0 := by
    intro x y
    have h := hf x y
    dsimp only [g]
    linarith
  have hgx : ∀ x : ℝ, g x = x * g 0 := by
    intro x
    have h := hg x 0
    rw [add_zero, sub_zero] at h
    linarith
  have hg0 : g 0 = 0 := by
    have h := hg 1 1
    rw [hgx (1 + 1), hgx (1 - 1), hgx 1] at h
    linarith
  refine ⟨fun _ ↦ 1, ?_, funext fun x ↦ ?_⟩
  · simp only [c1QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq]
    norm_num
  · rw [monomialQuadraticTemplateEval_apply]
    have hx := hgx x
    rw [hg0, mul_zero] at hx
    dsimp only [g] at hx
    linarith

/-- Complete solution characterization for Problem C1 (`main.tex:610-625`), obtained via
`lazy_verification_realArithmetic`: `f x = x ^ 2` for all `x`. -/
theorem c1_iff (f : ℝ → ℝ) :
    c1Spec f ↔ ∀ x : ℝ, f x = x ^ 2 := by
  rw [lazy_verification_realArithmetic c1_inlined_iff c1_qe_realArithmetic c1_lazy_prove_unsat f]
  constructor
  · rintro ⟨p, hp, rfl⟩ x
    simp only [c1QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq] at hp
    push_cast at hp
    rw [monomialQuadraticTemplateEval_apply]
    have hp1 : p 0 = 1 := by linarith
    rw [hp1, one_mul]
  · intro h
    refine ⟨fun _ ↦ 1, ?_, funext fun x ↦ ?_⟩
    · simp only [c1QEFormula, Formula.solutionSet, Term.eval, Set.mem_ofPred_eq]
      norm_num
    · rw [monomialQuadraticTemplateEval_apply, h x, one_mul]

/-- Template status for Problem C1 (`main.tex:612-625`): C1 refutes constant, monomial linear,
and linear templates while fitting the monomial quadratic and quadratic templates. -/
theorem c1_templates :
    (∃ f : ℝ → ℝ, c1Spec f ∧ ¬ IsConstTemplate f) ∧
    (∃ f : ℝ → ℝ, c1Spec f ∧ ¬ IsMonomialLinearTemplate f) ∧
    (∃ f : ℝ → ℝ, c1Spec f ∧ ¬ IsLinearTemplate f) ∧
    (∀ f : ℝ → ℝ, c1Spec f → IsMonomialQuadraticTemplate f ∧ IsQuadraticTemplate f) := by
  have hsq : c1Spec (fun x ↦ x ^ 2) := (c1_iff _).mpr (fun _ ↦ rfl)
  refine ⟨⟨fun x ↦ x ^ 2, hsq, ?_⟩, ⟨fun x ↦ x ^ 2, hsq, ?_⟩, ⟨fun x ↦ x ^ 2, hsq, ?_⟩, ?_⟩
  · intro hc
    rcases (isConstTemplate_iff _).mp hc with ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    linarith
  · intro hml
    rcases (isMonomialLinearTemplate_iff _).mp hml with ⟨a, ha⟩
    have h1 := ha 1
    have h2 := ha 2
    linarith
  · intro hlin
    rcases (isLinearTemplate_iff _).mp hlin with ⟨a, b, hab⟩
    have h0 := hab 0
    have h1 := hab 1
    have h2 := hab 2
    linarith
  · intro f hf
    have hmq : IsMonomialQuadraticTemplate f :=
      (isMonomialQuadraticTemplate_iff f).mpr
        ⟨1, fun x ↦ by rw [(c1_iff f).mp hf x, one_mul]⟩
    exact ⟨hmq, hmq.toQuadratic⟩

end ProblemC1

end Papers.arxiv_2404_12048

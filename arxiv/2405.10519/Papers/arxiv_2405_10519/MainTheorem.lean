module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Primes and Bivariate
   Polynomials without Constant Terms: A Recursive Algorithm", arXiv:2405.10519,
   https://arxiv.org/abs/2405.10519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2405_10519.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Recursive Obstruction, Univariate Specialization, and Comparison with Bunyakovsky

This module formalizes the bivariate recursive obstruction criterion, its finite decision
procedure, the minimal obstruction hypothesis, the univariate specialization and obstruction
theorem, case studies, and comparison with Bunyakovsky's conjecture from `arXiv:2405.10519`, in
standard Lean axioms.

## Main declarations

* `SatisfiesBivarObstruction`, `satisfiesBivarObstruction_iff_bounded`, `bivarObstructionCheck`,
  `bivarObstructionCheckList`: bivariate obstruction condition and finite decision procedures.
* `not_prime_of_satisfiesBivarObstruction`, `not_representsPrime_of_satisfiesBivarObstruction`:
  repaired bivariate obstruction theorem (`constantCoeff f = 0`, `f ≠ X 0`, `f ≠ X 1`), with
  sharpness witnesses `satisfiesBivarObstruction_X0`, `satisfiesBivarObstruction_X1`.
* `SatisfiesMinimalObstruction`, `minimalObstruction_of_not_representsPrime`,
  `not_minimalObstruction_zero`: unconditional minimal obstruction for `f ≠ 0` and failure at `0`.
* `SatisfiesUnivObstruction`, `embedVar0`, `specializeAtOne`,
  `not_univRepresentsPrime_of_satisfiesUnivObstruction`: univariate embedding, `g(x, 1)`
  specialization, and repaired univariate obstruction theorem.
* Case studies (`x^2 + y^2 + xy`, `4xy`, `(x + y)^2`) and Bunyakovsky comparisons (`4x`,
  `x^2 + 3x`, contrasted with `x(x + 1)`).

## Source correspondence

* Section 4, Theorem 2 & Remark 1: `SatisfiesBivarObstruction`,
  `not_representsPrime_of_satisfiesBivarObstruction`, `SatisfiesMinimalObstruction`,
  `minimalObstruction_of_not_representsPrime`.
* Section 4 & Section 6, Univariate specialization & Theorem 3: `SatisfiesUnivObstruction`,
  `embedVar0`, `specializeAtOne`, `not_univRepresentsPrime_of_satisfiesUnivObstruction`.
* Section 5 (Algorithm): `satisfiesBivarObstruction_iff_bounded`, `bivarObstructionCheck`,
  `evalBivarList`, `bivarObstructionCheckList`, `univObstructionCheckList`.
* Section 6 (Examples 1–3) & Section 7 (Bunyakovsky): `representsPrime_sq_add_sq_add_mul`,
  `satisfiesBivarObstruction_four_mul_X0_mul_X1`, `not_representsPrime_add_sq`,
  `not_isBunyakovsky_of_eval_zero_of_ne_X`, `comparison_bunyakovsky_of_satisfiesUnivObstruction`.

## Formalization Notes

* Theorem 2 and Theorem 3 in Section 4 omit $f(x, y) \neq x$, $f(x, y) \neq y$, and
  $f(x) \neq x$ (`satisfiesBivarObstruction_X0`, `satisfiesBivarObstruction_X1`,
  `satisfiesUnivObstruction_X` represent primes). Theorem 2's Section 4.1 proof also invokes the
  bounded hypothesis on $x', y' > f(2, 2)$; we prove the repaired theorem modulo $f(1, 1)$.
* Remark 1 in Section 4 conjectures the minimal obstruction property for all prime-free
  polynomials; it holds unconditionally for $f \neq 0$ (`minimalObstruction_of_not_representsPrime`)
  and fails at $f = 0$ (`not_minimalObstruction_zero`).
* Section 6.1 (Example 1, $x^2 + y^2 + xy$) states the condition of Theorem 2 holds, whereas it
  fails at $(1, 1, 1, 1, 1, 1)$ since $f(1, 1) = 3$ is prime.
-/

@[expose] public section

namespace Papers.arxiv_2405_10519

/-! ### 1. Bivariate Recursive Obstruction and Finite Check -/

/-- The recursive obstruction condition on a bivariate polynomial `f : MvPolynomial (Fin 2) ℕ`:
for all positive integers `a, b, c, d, x, y` whose shifted values `x' = x + f(a, b)` and
`y' = y + f(c, d)` satisfy `0 < x', y' ≤ f(2, 2)`, either `f(a, b), f(c, d), f(x, y)` are not all
equal and share a common divisor `> 1`, or all three are equal to a non-prime number. -/
def SatisfiesBivarObstruction (f : MvPolynomial (Fin 2) ℕ) : Prop :=
  ∀ x' y' a b c d x y : ℕ,
    0 < x' → x' ≤ bivarEval f 2 2 →
    0 < y' → y' ≤ bivarEval f 2 2 →
    1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ x → 1 ≤ y →
    x' = x + bivarEval f a b → y' = y + bivarEval f c d →
    (¬ (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y) →
      1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y))) ∧
    (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y →
      ¬ Nat.Prime (bivarEval f a b))

/-- Definitional equality for `SatisfiesBivarObstruction`. -/
theorem satisfiesBivarObstruction_def (f : MvPolynomial (Fin 2) ℕ) :
    SatisfiesBivarObstruction f = (∀ x' y' a b c d x y : ℕ, 0 < x' → x' ≤ bivarEval f 2 2 →
      0 < y' → y' ≤ bivarEval f 2 2 → 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ x → 1 ≤ y →
      x' = x + bivarEval f a b → y' = y + bivarEval f c d →
      (¬ (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y) →
        1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y))) ∧
      (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y →
        ¬ Nat.Prime (bivarEval f a b))) := rfl

/-- Unfolding characterization of `SatisfiesBivarObstruction`. -/
@[simp, grind =]
theorem satisfiesBivarObstruction_iff {f : MvPolynomial (Fin 2) ℕ} :
    SatisfiesBivarObstruction f ↔ ∀ x' y' a b c d x y : ℕ, 0 < x' → x' ≤ bivarEval f 2 2 →
      0 < y' → y' ≤ bivarEval f 2 2 → 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ x → 1 ≤ y →
      x' = x + bivarEval f a b → y' = y + bivarEval f c d →
      (¬ (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y) →
        1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y))) ∧
      (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y →
        ¬ Nat.Prime (bivarEval f a b)) := Iff.rfl

private theorem bivarEval_eq_of_var0_zero {f : MvPolynomial (Fin 2) ℕ}
    (hf : ∀ d ∈ f.support, d 0 = 0) (a₁ a₂ b : ℕ) : bivarEval f a₁ b = bivarEval f a₂ b := by
  rw [bivarEval_sum_coeff, bivarEval_sum_coeff]
  exact Finset.sum_congr rfl fun d hd ↦ by simp [hf d hd]

private theorem bivarEval_eq_of_var1_zero {f : MvPolynomial (Fin 2) ℕ}
    (hf : ∀ d ∈ f.support, d 1 = 0) (a b₁ b₂ : ℕ) : bivarEval f a b₁ = bivarEval f a b₂ := by
  rw [bivarEval_sum_coeff, bivarEval_sum_coeff]
  exact Finset.sum_congr rfl fun d hd ↦ by simp [hf d hd]

private theorem var0_le_bivarEval {f : MvPolynomial (Fin 2) ℕ}
    {d : Fin 2 →₀ ℕ} (hd : d ∈ f.support) (hd0 : 1 ≤ d 0) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ≤ bivarEval f a b := by
  have hc : 1 ≤ f.coeff d := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd)
  have h0 : a ≤ a ^ d 0 := by simpa using Nat.pow_le_pow_right ha hd0
  have hterm : a ≤ f.coeff d * a ^ d 0 * b ^ d 1 := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul hc h0) (Nat.one_le_pow _ _ hb)
  rw [bivarEval_sum_coeff]
  exact le_trans hterm (Finset.single_le_sum (f := fun m ↦ f.coeff m * a ^ m 0 * b ^ m 1)
    (fun _ _ ↦ Nat.zero_le _) hd)

private theorem var1_le_bivarEval {f : MvPolynomial (Fin 2) ℕ}
    {d : Fin 2 →₀ ℕ} (hd : d ∈ f.support) (hd1 : 1 ≤ d 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    b ≤ bivarEval f a b := by
  have hc : 1 ≤ f.coeff d := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd)
  have h1 : b ≤ b ^ d 1 := by simpa using Nat.pow_le_pow_right hb hd1
  have hterm : b ≤ f.coeff d * a ^ d 0 * b ^ d 1 := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.one_le_pow _ _ ha)) h1
  rw [bivarEval_sum_coeff]
  exact le_trans hterm (Finset.single_le_sum (f := fun m ↦ f.coeff m * a ^ m 0 * b ^ m 1)
    (fun _ _ ↦ Nat.zero_le _) hd)

/-- Equivalence between `SatisfiesBivarObstruction f` and a bounded quantification over tuples in
`Finset.Icc 1 (bivarEval f 2 2)`. -/
theorem satisfiesBivarObstruction_iff_bounded (f : MvPolynomial (Fin 2) ℕ) :
    SatisfiesBivarObstruction f ↔
      ∀ a ∈ Finset.Icc 1 (bivarEval f 2 2), ∀ b ∈ Finset.Icc 1 (bivarEval f 2 2),
      ∀ c ∈ Finset.Icc 1 (bivarEval f 2 2), ∀ d ∈ Finset.Icc 1 (bivarEval f 2 2),
      ∀ x ∈ Finset.Icc 1 (bivarEval f 2 2), ∀ y ∈ Finset.Icc 1 (bivarEval f 2 2),
        x + bivarEval f a b ≤ bivarEval f 2 2 → y + bivarEval f c d ≤ bivarEval f 2 2 →
        (¬ (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y) →
          1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y))) ∧
        (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y →
          ¬ Nat.Prime (bivarEval f a b)) := by
  classical
  constructor
  · intro h a ha b hb c hc d hd x hx y hy hxm hym
    simp only [Finset.mem_Icc] at ha hb hc hd hx hy
    exact h (x + bivarEval f a b) (y + bivarEval f c d) a b c d x y
      (by omega) hxm (by omega) hym ha.1 hb.1 hc.1 hd.1 hx.1 hy.1 rfl rfl
  · intro h x' y' a b c d x y hx'0 hx'M hy'0 hy'M ha hb hc hd hx hy hx'eq hy'eq
    have hMpos : 1 ≤ bivarEval f 2 2 := by omega
    have hf0 : f ≠ 0 := by rintro rfl; simp at hMpos
    have hfab_pos : 1 ≤ bivarEval f a b := bivarEval_pos_of_ne_zero hf0 ha hb
    have hfcd_pos : 1 ≤ bivarEval f c d := bivarEval_pos_of_ne_zero hf0 hc hd
    have hvar0 : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → bivarEval f u v ≤ bivarEval f 2 2 →
        ∃ u' ∈ Finset.Icc 1 (bivarEval f 2 2), bivarEval f u' v = bivarEval f u v := by
      intro u v hu hv huvM
      by_cases hdep : ∃ m ∈ f.support, 1 ≤ m 0
      · obtain ⟨m, hm, hm0⟩ := hdep
        exact ⟨u, Finset.mem_Icc.mpr ⟨hu, le_trans (var0_le_bivarEval hm hm0 hu hv) huvM⟩, rfl⟩
      · push Not at hdep
        exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hMpos⟩,
          bivarEval_eq_of_var0_zero (fun m hm ↦ by have := hdep m hm; omega) 1 u v⟩
    have hvar1 : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → bivarEval f u v ≤ bivarEval f 2 2 →
        ∃ v' ∈ Finset.Icc 1 (bivarEval f 2 2), bivarEval f u v' = bivarEval f u v := by
      intro u v hu hv huvM
      by_cases hdep : ∃ m ∈ f.support, 1 ≤ m 1
      · obtain ⟨m, hm, hm1⟩ := hdep
        exact ⟨v, Finset.mem_Icc.mpr ⟨hv, le_trans (var1_le_bivarEval hm hm1 hu hv) huvM⟩, rfl⟩
      · push Not at hdep
        exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hMpos⟩,
          bivarEval_eq_of_var1_zero (fun m hm ↦ by have := hdep m hm; omega) u 1 v⟩
    obtain ⟨a', ha', ha'_eq⟩ := hvar0 a b ha hb (by omega)
    obtain ⟨b', hb', hb'_eq⟩ := hvar1 a' b (Finset.mem_Icc.mp ha').1 hb (by rw [ha'_eq]; omega)
    obtain ⟨c', hc', hc'_eq⟩ := hvar0 c d hc hd (by omega)
    obtain ⟨d', hd', hd'_eq⟩ := hvar1 c' d (Finset.mem_Icc.mp hc').1 hd (by rw [hc'_eq]; omega)
    have hres := h a' ha' b' hb' c' hc' d' hd'
      x (Finset.mem_Icc.mpr ⟨hx, by omega⟩) y (Finset.mem_Icc.mpr ⟨hy, by omega⟩)
      (by rw [hb'_eq.trans ha'_eq, ← hx'eq]; exact hx'M)
      (by rw [hd'_eq.trans hc'_eq, ← hy'eq]; exact hy'M)
    simpa [hb'_eq.trans ha'_eq, hd'_eq.trans hc'_eq] using hres

/-- Decidability of `SatisfiesBivarObstruction f` via the bounded characterization. -/
noncomputable instance decidableSatisfiesBivarObstruction (f : MvPolynomial (Fin 2) ℕ) :
    Decidable (SatisfiesBivarObstruction f) :=
  decidable_of_iff' _ (satisfiesBivarObstruction_iff_bounded f)

/-- Boolean decision procedure checking `SatisfiesBivarObstruction f` over `[1, f(2, 2)]`. -/
noncomputable def bivarObstructionCheck (f : MvPolynomial (Fin 2) ℕ) : Bool :=
  let M := bivarEval f 2 2
  let S := List.range' 1 M
  S.all fun a ↦ S.all fun b ↦ S.all fun c ↦ S.all fun d ↦ S.all fun x ↦ S.all fun y ↦
    let fab := bivarEval f a b; let fcd := bivarEval f c d; let fxy := bivarEval f x y
    !decide (x + fab ≤ M) || !decide (y + fcd ≤ M) ||
      ((decide (fab = fcd ∧ fcd = fxy) || decide (1 < Nat.gcd fab (Nat.gcd fcd fxy))) &&
        (!decide (fab = fcd ∧ fcd = fxy) || !decide (Nat.Prime fab)))

private theorem mem_range'_one_iff (M n : ℕ) : n ∈ List.range' 1 M ↔ 1 ≤ n ∧ n ≤ M := by
  simp only [List.mem_range'_1]
  omega

/-- Soundness and completeness of `bivarObstructionCheck`. -/
theorem bivarObstructionCheck_eq_true_iff (f : MvPolynomial (Fin 2) ℕ) :
    bivarObstructionCheck f = true ↔ SatisfiesBivarObstruction f := by
  rw [satisfiesBivarObstruction_iff_bounded, bivarObstructionCheck]
  simp only [List.all_eq_true, mem_range'_one_iff, Finset.mem_Icc, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h a ha b hb c hc d hd x hx y hy hxm hym
    rcases h a ha b hb c hc d hd x hx y hy with (hnot | hnot) | ⟨h1, h2⟩
    · exact absurd hxm hnot
    · exact absurd hym hnot
    · exact ⟨fun hne ↦ h1.resolve_left hne, fun heq ↦ h2.resolve_left (not_not.mpr heq)⟩
  · intro h a ha b hb c hc d hd x hx y hy
    by_cases hxm : x + bivarEval f a b ≤ bivarEval f 2 2
    · by_cases hym : y + bivarEval f c d ≤ bivarEval f 2 2
      · obtain ⟨h1, h2⟩ := h a ha b hb c hc d hd x hx y hy hxm hym
        by_cases heq : bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y
        · exact Or.inr ⟨Or.inl heq, Or.inr (h2 heq)⟩
        · exact Or.inr ⟨Or.inr (h1 heq), Or.inl heq⟩
      · exact Or.inl (Or.inr hym)
    · exact Or.inl (Or.inl hxm)

/-- Computable bivariate evaluation of a monomial list `[(c, i, j), ...]`. -/
def evalBivarList (mons : List (ℕ × ℕ × ℕ)) (x y : ℕ) : ℕ :=
  mons.foldl (fun acc t ↦ acc + t.1 * x ^ t.2.1 * y ^ t.2.2) 0

/-- Bivariate `MvPolynomial` represented by a list of `(coeff, i, j)` triples. -/
noncomputable def ofBivarList (mons : List (ℕ × ℕ × ℕ)) : MvPolynomial (Fin 2) ℕ :=
  mons.foldl (fun acc t ↦ acc +
    MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1) 0

private theorem bivarEval_foldl (mons : List (ℕ × ℕ × ℕ)) (p : MvPolynomial (Fin 2) ℕ)
    (x y : ℕ) :
    bivarEval (mons.foldl (fun acc t ↦ acc +
      MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1) p) x y =
      mons.foldl (fun acc t ↦ acc + t.1 * x ^ t.2.1 * y ^ t.2.2) (bivarEval p x y) := by
  induction mons generalizing p with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih, bivarEval_add, bivarEval_monomial]
    simp

/-- Agreement between `bivarEval` on `ofBivarList mons` and computable `evalBivarList mons`. -/
@[simp, grind =]
theorem bivarEval_ofBivarList (mons : List (ℕ × ℕ × ℕ)) (x y : ℕ) :
    bivarEval (ofBivarList mons) x y = evalBivarList mons x y := by
  simpa [ofBivarList, evalBivarList, bivarEval_zero] using bivarEval_foldl mons 0 x y

/-- Computable Boolean decision procedure verifying `SatisfiesBivarObstruction` on a bivariate
polynomial given as a list of `(coeff, i, j)` monomials. -/
def bivarObstructionCheckList (mons : List (ℕ × ℕ × ℕ)) : Bool :=
  let M := evalBivarList mons 2 2
  let S := List.range' 1 M
  S.all fun a ↦ S.all fun b ↦ S.all fun c ↦ S.all fun d ↦ S.all fun x ↦ S.all fun y ↦
    let fab := evalBivarList mons a b; let fcd := evalBivarList mons c d
    let fxy := evalBivarList mons x y
    !decide (x + fab ≤ M) || !decide (y + fcd ≤ M) ||
      ((decide (fab = fcd ∧ fcd = fxy) || decide (1 < Nat.gcd fab (Nat.gcd fcd fxy))) &&
        (!decide (fab = fcd ∧ fcd = fxy) || !decide (Nat.Prime fab)))

/-- Correctness of the computable list-based obstruction check against
`SatisfiesBivarObstruction`. -/
theorem bivarObstructionCheckList_eq_true_iff (mons : List (ℕ × ℕ × ℕ)) :
    bivarObstructionCheckList mons = true ↔ SatisfiesBivarObstruction (ofBivarList mons) := by
  rw [← bivarObstructionCheck_eq_true_iff (ofBivarList mons)]
  simp only [bivarObstructionCheckList, bivarObstructionCheck, bivarEval_ofBivarList]

/-! ### 2. Repaired Bivariate Obstruction Theorem and Sharpness -/

private theorem not_bivarEval_one_one_eq_one {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0)
    (hX0 : f ≠ MvPolynomial.X 0) (hX1 : f ≠ MvPolynomial.X 1)
    (hobs : SatisfiesBivarObstruction f) : bivarEval f 1 1 ≠ 1 := by
  classical
  intro hf11_eq1
  have hsum : ∑ d ∈ f.support, f.coeff d = 1 := by simpa [bivarEval_sum_coeff] using hf11_eq1
  obtain ⟨d₀, hd₀⟩ : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun hemp ↦ by rw [hemp, Finset.sum_empty] at hsum; omega
  have hc₀_pos : 1 ≤ f.coeff d₀ := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd₀)
  have huniq : ∀ d ∈ f.support, d = d₀ := fun d hd ↦ by
    by_contra hne
    have hc_pos : 1 ≤ f.coeff d := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd)
    have hpair : ({d₀, d} : Finset (Fin 2 →₀ ℕ)) ⊆ f.support := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hd₀
      · rwa [Finset.mem_singleton.mp hz1]
    have hle := Finset.sum_le_sum_of_subset (f := fun m ↦ f.coeff m) hpair
    rw [Finset.sum_pair (Ne.symm hne), hsum] at hle
    omega
  have hc₀_eq : f.coeff d₀ = 1 := by
    have hle := Finset.single_le_sum (f := fun m ↦ f.coeff m) (fun _ _ ↦ Nat.zero_le _) hd₀
    omega
  have hfeq : f = MvPolynomial.monomial d₀ 1 := by
    rw [← hc₀_eq]; exact MvPolynomial.eq_monomial_of_support_subset_singleton huniq
  have hd₀_ne0 : d₀ ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hd₀ (h0 ▸ hf0)
  have hdeg2 : 2 ≤ d₀ 0 + d₀ 1 := by
    rcases (by omega : 2 ≤ d₀ 0 + d₀ 1 ∨ d₀ 0 + d₀ 1 = 1 ∨ d₀ 0 + d₀ 1 = 0) with
      hge2 | heq1 | heq0
    · exact hge2
    · exfalso
      rcases (by omega : (d₀ 0 = 1 ∧ d₀ 1 = 0) ∨ (d₀ 0 = 0 ∧ d₀ 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hX0 (by
          rw [hfeq, show d₀ = Finsupp.single 0 1 by ext i; fin_cases i <;> simp [h0, h1]]; rfl)
      · exact hX1 (by
          rw [hfeq, show d₀ = Finsupp.single 1 1 by ext i; fin_cases i <;> simp [h0, h1]]; rfl)
    · exfalso; apply hd₀_ne0; ext i; fin_cases i <;> simp <;> omega
  have h22 : 4 ≤ bivarEval f 2 2 := by
    rw [hfeq, bivarEval_monomial, one_mul, ← pow_add]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hdeg2)
  rcases (by omega : 1 ≤ d₀ 0 ∨ 1 ≤ d₀ 1) with h0 | h1
  · have h21 : 2 ≤ bivarEval f 2 1 := by
      rw [hfeq, bivarEval_monomial]; simpa using Nat.pow_le_pow_right (by omega : 0 < 2) h0
    have hgcd := (hobs 3 2 1 1 1 1 2 1 (by omega) (by omega) (by omega) (by omega)
      le_rfl le_rfl le_rfl le_rfl (by omega) le_rfl (by omega) (by omega)).1 (by omega)
    rw [hf11_eq1] at hgcd; simp at hgcd
  · have h12 : 2 ≤ bivarEval f 1 2 := by
      rw [hfeq, bivarEval_monomial]; simpa using Nat.pow_le_pow_right (by omega : 0 < 2) h1
    have hgcd := (hobs 2 3 1 1 1 1 1 2 (by omega) (by omega) (by omega) (by omega)
      le_rfl le_rfl le_rfl le_rfl le_rfl (by omega) (by omega) (by omega)).1 (by omega)
    rw [hf11_eq1] at hgcd; simp at hgcd

/-- If `f` has zero constant term, is neither `X 0` nor `X 1`, and satisfies
`SatisfiesBivarObstruction`, then `f(x, y)` is never prime for `x, y ≥ 1`. -/
theorem not_prime_of_satisfiesBivarObstruction {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0)
    (hX0 : f ≠ MvPolynomial.X 0) (hX1 : f ≠ MvPolynomial.X 1)
    (hobs : SatisfiesBivarObstruction f) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ¬ Nat.Prime (bivarEval f x y) := by
  by_cases hf : f = 0
  · subst hf; simp [Nat.not_prime_zero]
  · have hf11_pos : 1 ≤ bivarEval f 1 1 := bivarEval_pos_of_ne_zero hf le_rfl le_rfl
    have hf11_ne1 : bivarEval f 1 1 ≠ 1 := not_bivarEval_one_one_eq_one hf0 hX0 hX1 hobs
    set m := bivarEval f 1 1
    have hm2 : 2 ≤ m := by omega
    have hm22 : 2 * m ≤ bivarEval f 2 2 := two_mul_bivarEval_one_one_le_two_two hf0
    have hnotprime_m : ¬ Nat.Prime m :=
      (hobs (1 + m) (1 + m) 1 1 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl rfl rfl).2 ⟨rfl, rfl⟩
    intro hp
    let x₀ := (x - 1) % m + 1; let y₀ := (y - 1) % m + 1
    have hx₀_pos : 1 ≤ x₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hy₀_pos : 1 ≤ y₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hx₀_le : x₀ ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    have hy₀_le : y₀ ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    have hx₀_mod : x ≡ x₀ [MOD m] := by
      have := Nat.div_add_mod (x - 1) m; change x % m = x₀ % m
      rw [show x = m * ((x - 1) / m) + x₀ by omega, Nat.mul_add_mod]
    have hy₀_mod : y ≡ y₀ [MOD m] := by
      have := Nat.div_add_mod (y - 1) m; change y % m = y₀ % m
      rw [show y = m * ((y - 1) / m) + y₀ by omega, Nat.mul_add_mod]
    have hpair := hobs (x₀ + m) (y₀ + m) 1 1 1 1 x₀ y₀ (by omega) (by omega) (by omega)
      (by omega) le_rfl le_rfl le_rfl le_rfl hx₀_pos hy₀_pos rfl rfl
    set g := Nat.gcd m (bivarEval f x₀ y₀)
    have hg_gt : 1 < g := by
      by_cases heq : m = bivarEval f x₀ y₀
      · simp [g, ← heq]; omega
      · have hgcd : 1 < Nat.gcd m (Nat.gcd m (bivarEval f x₀ y₀)) := hpair.1 (by tauto)
        rw [← Nat.gcd_assoc, Nat.gcd_self] at hgcd; exact hgcd
    let p := g.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_m : p ∣ m := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hp_dvd_xy0 : p ∣ bivarEval f x₀ y₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have heval_mod_p := bivarEval_modEq_of_modEq f
      (Nat.ModEq.of_dvd hp_dvd_m hx₀_mod) (Nat.ModEq.of_dvd hp_dvd_m hy₀_mod)
    have hp_dvd_xy : p ∣ bivarEval f x y := by
      rw [Nat.dvd_iff_mod_eq_zero] at hp_dvd_xy0 ⊢; rwa [heval_mod_p]
    have hp_eq_xy : p = bivarEval f x y := (Nat.prime_dvd_prime_iff_eq hp_prime hp).mp hp_dvd_xy
    have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hp_dvd_m
    have hp_ne_m : p ≠ m := fun h ↦ hnotprime_m (h ▸ hp_prime)
    have hm_le_xy : m ≤ bivarEval f x y := bivarEval_mono f hx hy
    omega

/-- Repaired bivariate obstruction theorem: if `f` has zero constant term, is neither `X 0` nor
`X 1`, and satisfies `SatisfiesBivarObstruction`, then `f` represents no prime. -/
theorem not_representsPrime_of_satisfiesBivarObstruction {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0)
    (hX0 : f ≠ MvPolynomial.X 0) (hX1 : f ≠ MvPolynomial.X 1)
    (hobs : SatisfiesBivarObstruction f) : ¬ RepresentsPrime f := by
  rw [representsPrime_iff]
  rintro ⟨x, y, hx, hy, hp⟩
  exact not_prime_of_satisfiesBivarObstruction hf0 hX0 hX1 hobs hx hy hp

/-- The coordinate projection `X 0` satisfies `SatisfiesBivarObstruction`, demonstrating why
`f ≠ MvPolynomial.X 0` is necessary. -/
theorem satisfiesBivarObstruction_X0 : SatisfiesBivarObstruction (MvPolynomial.X 0) := by
  intro x' y' a b c d x y hx'0 hx'M hy'0 hy'M ha hb hc hd hx hy hx'eq hy'eq
  simp only [bivarEval_X0] at hx'M hy'M hx'eq hy'eq ⊢
  obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ c = 1 ∧ x = 1 := ⟨by omega, by omega, by omega⟩
  exact ⟨fun hne ↦ absurd ⟨rfl, rfl⟩ hne, fun _ ↦ Nat.not_prime_one⟩

/-- The coordinate projection `X 1` satisfies `SatisfiesBivarObstruction`, demonstrating why
`f ≠ MvPolynomial.X 1` is necessary. -/
theorem satisfiesBivarObstruction_X1 : SatisfiesBivarObstruction (MvPolynomial.X 1) := by
  intro x' y' a b c d x y hx'0 hx'M hy'0 hy'M ha hb hc hd hx hy hx'eq hy'eq
  simp only [bivarEval_X1] at hx'M hy'M hx'eq hy'eq ⊢
  obtain ⟨rfl, rfl, rfl⟩ : b = 1 ∧ d = 1 ∧ y = 1 := ⟨by omega, by omega, by omega⟩
  exact ⟨fun hne ↦ absurd ⟨rfl, rfl⟩ hne, fun _ ↦ Nat.not_prime_one⟩

/-- `MvPolynomial.X 0` represents primes (e.g., `2` at `(2, 1)`). -/
theorem representsPrime_X0 : RepresentsPrime (MvPolynomial.X 0) :=
  representsPrime_iff.mpr ⟨2, 1, by omega, le_rfl, by simp [Nat.prime_two]⟩

/-- `MvPolynomial.X 1` represents primes (e.g., `2` at `(1, 2)`). -/
theorem representsPrime_X1 : RepresentsPrime (MvPolynomial.X 1) :=
  representsPrime_iff.mpr ⟨1, 2, le_rfl, by omega, by simp [Nat.prime_two]⟩

/-! ### 3. Minimal Recursive Obstruction Hypothesis -/

/-- The minimal recursive obstruction condition: there exists at least one tuple of positive
integers `(a, b, c, d, x, y)` with `x' = x + f(a, b) ≤ f(2, 2)` and `y' = y + f(c, d) ≤ f(2, 2)`
for which either `gcd(f(a, b), f(c, d), f(x, y)) > 1` or all three values are equal and not prime.
-/
def SatisfiesMinimalObstruction (f : MvPolynomial (Fin 2) ℕ) : Prop :=
  ∃ x' y' a b c d x y : ℕ, 0 < x' ∧ x' ≤ bivarEval f 2 2 ∧ 0 < y' ∧ y' ≤ bivarEval f 2 2 ∧
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ x ∧ 1 ≤ y ∧
    x' = x + bivarEval f a b ∧ y' = y + bivarEval f c d ∧
    (1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y)) ∨
      (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y ∧
        ¬ Nat.Prime (bivarEval f a b)))

/-- Definitional equality for `SatisfiesMinimalObstruction`. -/
theorem satisfiesMinimalObstruction_def (f : MvPolynomial (Fin 2) ℕ) :
    SatisfiesMinimalObstruction f =
      (∃ x' y' a b c d x y : ℕ, 0 < x' ∧ x' ≤ bivarEval f 2 2 ∧ 0 < y' ∧ y' ≤ bivarEval f 2 2 ∧
        1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ x ∧ 1 ≤ y ∧
        x' = x + bivarEval f a b ∧ y' = y + bivarEval f c d ∧
        (1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y)) ∨
          (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y ∧
            ¬ Nat.Prime (bivarEval f a b)))) := rfl

/-- Unfolding characterization of `SatisfiesMinimalObstruction`. -/
@[simp, grind =]
theorem satisfiesMinimalObstruction_iff {f : MvPolynomial (Fin 2) ℕ} :
    SatisfiesMinimalObstruction f ↔
      ∃ x' y' a b c d x y : ℕ, 0 < x' ∧ x' ≤ bivarEval f 2 2 ∧ 0 < y' ∧ y' ≤ bivarEval f 2 2 ∧
        1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ x ∧ 1 ≤ y ∧
        x' = x + bivarEval f a b ∧ y' = y + bivarEval f c d ∧
        (1 < Nat.gcd (bivarEval f a b) (Nat.gcd (bivarEval f c d) (bivarEval f x y)) ∨
          (bivarEval f a b = bivarEval f c d ∧ bivarEval f c d = bivarEval f x y ∧
            ¬ Nat.Prime (bivarEval f a b))) := Iff.rfl

/-- Unconditional verification of the minimal recursive obstruction property for any nonzero
polynomial `f` with zero constant term that represents no primes. -/
theorem minimalObstruction_of_not_representsPrime {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) (hf : f ≠ 0) (hnr : ¬ RepresentsPrime f) :
    SatisfiesMinimalObstruction f := by
  have h11 := bivarEval_pos_of_ne_zero hf le_rfl le_rfl
  have h22 := two_mul_bivarEval_one_one_le_two_two hf0
  have hnp : ¬ Nat.Prime (bivarEval f 1 1) :=
    fun hp ↦ hnr (representsPrime_iff.mpr ⟨1, 1, le_rfl, le_rfl, hp⟩)
  exact ⟨1 + bivarEval f 1 1, 1 + bivarEval f 1 1, 1, 1, 1, 1, 1, 1, by omega, by omega,
    by omega, by omega, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, rfl, rfl,
    Or.inr ⟨rfl, rfl, hnp⟩⟩

/-- Any nonzero polynomial with zero constant term satisfying `SatisfiesBivarObstruction` also
satisfies `SatisfiesMinimalObstruction`. -/
theorem minimalObstruction_of_satisfiesBivarObstruction {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) (hf : f ≠ 0) (hobs : SatisfiesBivarObstruction f) :
    SatisfiesMinimalObstruction f := by
  have h11 := bivarEval_pos_of_ne_zero hf le_rfl le_rfl
  have h22 := two_mul_bivarEval_one_one_le_two_two hf0
  have hnp : ¬ Nat.Prime (bivarEval f 1 1) :=
    (hobs (1 + bivarEval f 1 1) (1 + bivarEval f 1 1) 1 1 1 1 1 1 (by omega) (by omega)
      (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl rfl rfl).2 ⟨rfl, rfl⟩
  exact ⟨1 + bivarEval f 1 1, 1 + bivarEval f 1 1, 1, 1, 1, 1, 1, 1, by omega, by omega,
    by omega, by omega, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, rfl, rfl,
    Or.inr ⟨rfl, rfl, hnp⟩⟩

/-- The zero polynomial does not satisfy `SatisfiesMinimalObstruction`, showing `f ≠ 0` is needed.
-/
theorem not_minimalObstruction_zero : ¬ SatisfiesMinimalObstruction 0 := by
  rintro ⟨_, _, _, _, _, _, _, _, hx'0, hx'M, _⟩; simp only [bivarEval_zero] at hx'M; omega

/-! ### 4. Univariate Specialization and Obstruction Theorem -/

/-- The univariate recursive obstruction condition on `f : Polynomial ℕ`: for all `a, x ≥ 1` with
`x' = x + f(a) ≤ f(2)`, either `f(a) ≠ f(x)` and `gcd(f(a), f(x)) > 1`, or `f(a) = f(x)` and this
common value is not prime. -/
def SatisfiesUnivObstruction (f : Polynomial ℕ) : Prop :=
  ∀ x' a x : ℕ, 0 < x' → x' ≤ f.eval 2 → 1 ≤ a → 1 ≤ x → x' = x + f.eval a →
    (f.eval a ≠ f.eval x → 1 < Nat.gcd (f.eval a) (f.eval x)) ∧
    (f.eval a = f.eval x → ¬ Nat.Prime (f.eval a))

/-- Definitional equality for `SatisfiesUnivObstruction`. -/
theorem satisfiesUnivObstruction_def (f : Polynomial ℕ) :
    SatisfiesUnivObstruction f =
      (∀ x' a x : ℕ, 0 < x' → x' ≤ f.eval 2 → 1 ≤ a → 1 ≤ x → x' = x + f.eval a →
        (f.eval a ≠ f.eval x → 1 < Nat.gcd (f.eval a) (f.eval x)) ∧
        (f.eval a = f.eval x → ¬ Nat.Prime (f.eval a))) := rfl

/-- Unfolding characterization of `SatisfiesUnivObstruction`. -/
@[simp, grind =]
theorem satisfiesUnivObstruction_iff {f : Polynomial ℕ} :
    SatisfiesUnivObstruction f ↔
      ∀ x' a x : ℕ, 0 < x' → x' ≤ f.eval 2 → 1 ≤ a → 1 ≤ x → x' = x + f.eval a →
        (f.eval a ≠ f.eval x → 1 < Nat.gcd (f.eval a) (f.eval x)) ∧
        (f.eval a = f.eval x → ¬ Nat.Prime (f.eval a)) := Iff.rfl

private theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : f.eval a ≤ f.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private theorem le_eval_of_natDegree_pos {f : Polynomial ℕ} (hdeg : 1 ≤ f.natDegree) {a : ℕ} :
    a ^ f.natDegree ≤ f.eval a := by
  have hlc : 1 ≤ f.coeff f.natDegree := by
    rw [← Polynomial.leadingCoeff]
    exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdeg)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ hlc)

/-- Bounded characterization of `SatisfiesUnivObstruction` over `Finset.Icc 1 (f.eval 2)`. -/
theorem satisfiesUnivObstruction_iff_bounded (f : Polynomial ℕ) :
    SatisfiesUnivObstruction f ↔
      ∀ a ∈ Finset.Icc 1 (f.eval 2), ∀ x ∈ Finset.Icc 1 (f.eval 2),
        x + f.eval a ≤ f.eval 2 →
        (f.eval a ≠ f.eval x → 1 < Nat.gcd (f.eval a) (f.eval x)) ∧
        (f.eval a = f.eval x → ¬ Nat.Prime (f.eval a)) := by
  constructor
  · intro h a ha x hx hle; simp only [Finset.mem_Icc] at ha hx
    exact h (x + f.eval a) a x (by omega) hle ha.1 hx.1 rfl
  · intro h x' a x hx'0 hx'M ha hx hx'eq
    by_cases hdeg : f.natDegree = 0
    · exfalso; have hfc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have ha2 : f.eval a = f.eval 2 := by rw [hfc]; simp
      omega
    · have ha1 : a = 1 := by by_contra hne; have := eval_mono_nat f (by omega : 2 ≤ a); omega
      have hf1_pos : 1 ≤ f.eval 1 := by
        simpa using le_eval_of_natDegree_pos (Nat.pos_of_ne_zero hdeg) (a := 1)
      have hM_pos : 1 ≤ f.eval 2 := by omega
      exact h a (Finset.mem_Icc.mpr ⟨ha, by omega⟩) x (Finset.mem_Icc.mpr ⟨hx, by omega⟩)
        (by omega)

/-- Decidability of `SatisfiesUnivObstruction f` via the bounded characterization. -/
noncomputable instance decidableSatisfiesUnivObstruction (f : Polynomial ℕ) :
    Decidable (SatisfiesUnivObstruction f) :=
  decidable_of_iff' _ (satisfiesUnivObstruction_iff_bounded f)

/-- Computable univariate evaluation of a coefficient list `[c₀, c₁, ...]`. -/
def evalUnivList (coeffs : List ℕ) (x : ℕ) : ℕ := coeffs.foldr (fun c acc ↦ c + x * acc) 0

/-- Univariate polynomial represented by a list of coefficients `[c₀, c₁, ...]`. -/
noncomputable def ofUnivList (coeffs : List ℕ) : Polynomial ℕ :=
  coeffs.foldr (fun c acc ↦ Polynomial.C c + Polynomial.X * acc) 0

@[simp, grind =] theorem eval_ofUnivList (coeffs : List ℕ) (x : ℕ) :
    (ofUnivList coeffs).eval x = evalUnivList coeffs x := by
  induction coeffs with
  | nil => simp [ofUnivList, evalUnivList]
  | cons _ _ ih =>
    simp only [ofUnivList, evalUnivList, List.foldr_cons, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at ih ⊢; rw [ih]

/-- Computable Boolean decision procedure checking `SatisfiesUnivObstruction` on a coefficient
list `[c₀, c₁, ...]`. -/
def univObstructionCheckList (coeffs : List ℕ) : Bool :=
  let M := evalUnivList coeffs 2
  let S := List.range' 1 M
  S.all fun a ↦ S.all fun x ↦
    let fa := evalUnivList coeffs a; let fx := evalUnivList coeffs x
    !decide (x + fa ≤ M) ||
      ((decide (fa = fx) || decide (1 < Nat.gcd fa fx)) &&
        (!decide (fa = fx) || !decide (Nat.Prime fa)))

/-- Correctness of `univObstructionCheckList` against `SatisfiesUnivObstruction`. -/
theorem univObstructionCheckList_eq_true_iff (coeffs : List ℕ) :
    univObstructionCheckList coeffs = true ↔ SatisfiesUnivObstruction (ofUnivList coeffs) := by
  rw [satisfiesUnivObstruction_iff_bounded, univObstructionCheckList]
  simp only [eval_ofUnivList, List.all_eq_true, mem_range'_one_iff, Finset.mem_Icc, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h a ha x hx hxm
    rcases h a ha x hx with hnot | ⟨h1, h2⟩
    · exact absurd hxm hnot
    · exact ⟨fun hne ↦ h1.resolve_left hne, fun heq ↦ h2.resolve_left (not_not.mpr heq)⟩
  · intro h a ha x hx
    by_cases hxm : x + evalUnivList coeffs a ≤ evalUnivList coeffs 2
    · obtain ⟨h1, h2⟩ := h a ha x hx hxm
      by_cases heq : evalUnivList coeffs a = evalUnivList coeffs x
      · exact Or.inr ⟨Or.inl heq, Or.inr (h2 heq)⟩
      · exact Or.inr ⟨Or.inr (h1 heq), Or.inl heq⟩
    · exact Or.inl hxm

/-- Embedding of a univariate polynomial `f : Polynomial ℕ` as a bivariate polynomial depending only
on variable `0`. -/
noncomputable def embedVar0 (f : Polynomial ℕ) : MvPolynomial (Fin 2) ℕ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) f

/-- Definitional equality for `embedVar0`. -/
theorem embedVar0_def (f : Polynomial ℕ) :
    embedVar0 f = Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) f := rfl

@[simp, grind =] theorem embedVar0_zero : embedVar0 0 = 0 := by simp [embedVar0]
@[simp, grind =] theorem embedVar0_one : embedVar0 1 = 1 := by simp [embedVar0]
@[simp, grind =] theorem embedVar0_X : embedVar0 Polynomial.X = MvPolynomial.X 0 := by
  simp [embedVar0]
@[grind =] theorem embedVar0_C (c : ℕ) : embedVar0 (Polynomial.C c) = MvPolynomial.C c := by
  simp [embedVar0]
@[simp, grind =] theorem embedVar0_natCast (c : ℕ) :
    embedVar0 (c : Polynomial ℕ) = (c : MvPolynomial (Fin 2) ℕ) := by simp [embedVar0]
@[simp, grind =] theorem embedVar0_add (f g : Polynomial ℕ) :
    embedVar0 (f + g) = embedVar0 f + embedVar0 g := by simp [embedVar0]
@[simp, grind =] theorem embedVar0_mul (f g : Polynomial ℕ) :
    embedVar0 (f * g) = embedVar0 f * embedVar0 g := by simp [embedVar0]
@[simp, grind =] theorem embedVar0_pow (f : Polynomial ℕ) (n : ℕ) :
    embedVar0 (f ^ n) = embedVar0 f ^ n := by
  induction n with | zero => simp | succ _ ih => simp [pow_succ, ih]

private noncomputable def retractVar0 : MvPolynomial (Fin 2) ℕ →+* Polynomial ℕ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]

private theorem retractVar0_embedVar0 (f : Polynomial ℕ) : retractVar0 (embedVar0 f) = f := by
  rw [embedVar0_def, Polynomial.hom_eval₂]
  have hC : retractVar0.comp MvPolynomial.C = Polynomial.C := by ext c; simp [retractVar0]
  have hX : retractVar0 (MvPolynomial.X 0) = Polynomial.X := by simp [retractVar0]
  rw [hC, hX, Polynomial.eval₂_C_X]

/-- `embedVar0` is injective. -/
theorem embedVar0_injective : Function.Injective embedVar0 := fun f g h ↦ by
  have := congrArg retractVar0 h; rwa [retractVar0_embedVar0, retractVar0_embedVar0] at this

/-- No embedded univariate polynomial equals `MvPolynomial.X 1`. -/
theorem embedVar0_ne_X1 (f : Polynomial ℕ) : embedVar0 f ≠ MvPolynomial.X 1 := fun h ↦ by
  have hr := congrArg retractVar0 h
  have hX1 : retractVar0 (MvPolynomial.X 1) = 0 := by simp [retractVar0]
  rw [retractVar0_embedVar0, hX1] at hr; subst hr; rw [embedVar0_zero] at h
  have h01 := congrArg (fun p ↦ bivarEval p 0 1) h; simp at h01

/-- Evaluating `embedVar0 f` at `(x, y)` agrees with `f.eval x`. -/
@[simp, grind =]
theorem bivarEval_embedVar0 (f : Polynomial ℕ) (x y : ℕ) :
    bivarEval (embedVar0 f) x y = f.eval x := by
  rw [bivarEval_def, embedVar0_def, Polynomial.hom_eval₂]
  have hC : ((MvPolynomial.eval ![x, y]).comp MvPolynomial.C : ℕ →+* ℕ) = RingHom.id ℕ := by
    ext c; simp
  have hX : MvPolynomial.eval ![x, y] (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) = x := by simp
  rw [hC, hX, Polynomial.eval₂_id]

/-- The constant coefficient of `embedVar0 f` equals `f.eval 0`. -/
theorem constantCoeff_embedVar0 (f : Polynomial ℕ) :
    MvPolynomial.constantCoeff (embedVar0 f) = f.eval 0 := by
  rw [← bivarEval_zero_zero, bivarEval_embedVar0]

/-- `embedVar0 f` represents a prime as a bivariate polynomial if and only if `f` represents a
prime as a univariate polynomial. -/
theorem representsPrime_embedVar0_iff (f : Polynomial ℕ) :
    RepresentsPrime (embedVar0 f) ↔ UnivRepresentsPrime f := by
  rw [representsPrime_iff, univRepresentsPrime_iff]
  exact ⟨fun ⟨x, _, hx, _, hp⟩ ↦ ⟨x, hx, by simpa using hp⟩,
    fun ⟨x, hx, hp⟩ ↦ ⟨x, 1, hx, le_rfl, by simpa using hp⟩⟩

/-- Equivalence between `SatisfiesBivarObstruction (embedVar0 f)` and
`SatisfiesUnivObstruction f`. -/
theorem satisfiesBivarObstruction_embedVar0_iff (f : Polynomial ℕ) :
    SatisfiesBivarObstruction (embedVar0 f) ↔ SatisfiesUnivObstruction f := by
  constructor
  · intro h x' a x hx'0 hx'M ha hx hx'eq
    have hres := h x' x' a 1 a 1 x x hx'0 (by simpa using hx'M) hx'0 (by simpa using hx'M)
      ha le_rfl ha le_rfl hx hx (by simpa using hx'eq) (by simpa using hx'eq)
    simp only [bivarEval_embedVar0] at hres
    refine ⟨fun hne ↦ ?_, fun heq ↦ hres.2 ⟨trivial, heq⟩⟩
    simpa [← Nat.gcd_assoc, Nat.gcd_self] using hres.1 (by tauto)
  · intro h x' y' a b c d x y hx'0 hx'M hy'0 hy'M ha hb hc hd hx hy hx'eq hy'eq
    simp only [bivarEval_embedVar0] at hx'M hy'M hx'eq hy'eq ⊢
    by_cases hdeg : f.natDegree = 0
    · exfalso; have hfc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have ha2 : f.eval a = f.eval 2 := by rw [hfc]; simp
      omega
    · have ha1 : a = 1 := by by_contra hne; have := eval_mono_nat f (by omega : 2 ≤ a); omega
      have hc1 : c = 1 := by by_contra hne; have := eval_mono_nat f (by omega : 2 ≤ c); omega
      subst ha1 hc1
      have hres := h x' 1 x hx'0 hx'M le_rfl hx hx'eq
      refine ⟨fun hne ↦ ?_, fun ⟨_, heq⟩ ↦ hres.2 heq⟩
      simpa [← Nat.gcd_assoc, Nat.gcd_self] using hres.1 (by tauto)

/-- Specialization of a bivariate polynomial `g` at `(x, 1)` as a univariate polynomial in `x`. -/
noncomputable def specializeAtOne (g : MvPolynomial (Fin 2) ℕ) : Polynomial ℕ :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] g

/-- Definitional equality for `specializeAtOne`. -/
theorem specializeAtOne_def (g : MvPolynomial (Fin 2) ℕ) :
    specializeAtOne g = MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] g := rfl

@[grind =] theorem specializeAtOne_C (c : ℕ) :
    specializeAtOne (MvPolynomial.C c) = Polynomial.C c := by simp [specializeAtOne]
@[simp, grind =] theorem specializeAtOne_natCast (c : ℕ) :
    specializeAtOne (c : MvPolynomial (Fin 2) ℕ) = (c : Polynomial ℕ) := by
  simp [specializeAtOne]
@[simp, grind =] theorem specializeAtOne_X0 :
    specializeAtOne (MvPolynomial.X 0) = Polynomial.X := by simp [specializeAtOne]
@[simp, grind =] theorem specializeAtOne_X1 :
    specializeAtOne (MvPolynomial.X 1) = 1 := by simp [specializeAtOne]
@[simp, grind =] theorem specializeAtOne_add (g₁ g₂ : MvPolynomial (Fin 2) ℕ) :
    specializeAtOne (g₁ + g₂) = specializeAtOne g₁ + specializeAtOne g₂ := by simp [specializeAtOne]
@[simp, grind =] theorem specializeAtOne_mul (g₁ g₂ : MvPolynomial (Fin 2) ℕ) :
    specializeAtOne (g₁ * g₂) = specializeAtOne g₁ * specializeAtOne g₂ := by simp [specializeAtOne]

/-- Evaluating the specialization `g(x, 1)` at `x` agrees with `bivarEval g x 1`. -/
@[simp, grind =]
theorem eval_specializeAtOne (g : MvPolynomial (Fin 2) ℕ) (x : ℕ) :
    (specializeAtOne g).eval x = bivarEval g x 1 := by
  rw [bivarEval_def, specializeAtOne_def, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℕ := by ext c; simp
  have hX : (fun i ↦ (Polynomial.evalRingHom x) (![Polynomial.X, (1 : Polynomial ℕ)] i)) =
      ![x, 1] := by ext i; fin_cases i <;> simp
  rw [hC, hX]; rfl

/-- If `g` represents no prime on positive pairs, then `g(x, 1)` represents no prime. -/
theorem not_univRepresentsPrime_specializeAtOne_of_not_representsPrime
    {g : MvPolynomial (Fin 2) ℕ} (hg : ¬ RepresentsPrime g) :
    ¬ UnivRepresentsPrime (specializeAtOne g) := by
  rw [univRepresentsPrime_iff]
  rintro ⟨x, hx, hp⟩
  exact hg (representsPrime_iff.mpr ⟨x, 1, hx, le_rfl, by simpa using hp⟩)

/-- Repaired univariate obstruction theorem: if `f(0) = 0`, `f ≠ Polynomial.X`, and
`SatisfiesUnivObstruction f`, then `f(x)` is never prime for `x ≥ 1`. -/
theorem not_prime_of_satisfiesUnivObstruction {f : Polynomial ℕ}
    (hf0 : f.eval 0 = 0) (hX : f ≠ Polynomial.X) (hobs : SatisfiesUnivObstruction f)
    {x : ℕ} (hx : 1 ≤ x) : ¬ Nat.Prime (f.eval x) := by
  have hconst : MvPolynomial.constantCoeff (embedVar0 f) = 0 := by
    rw [constantCoeff_embedVar0, hf0]
  have hne0 : embedVar0 f ≠ MvPolynomial.X 0 :=
    fun h ↦ hX (embedVar0_injective (by rwa [embedVar0_X]))
  simpa using not_prime_of_satisfiesBivarObstruction hconst hne0 (embedVar0_ne_X1 f)
    ((satisfiesBivarObstruction_embedVar0_iff f).mpr hobs) hx le_rfl

/-- Repaired univariate obstruction theorem: if `f(0) = 0`, `f ≠ Polynomial.X`, and
`SatisfiesUnivObstruction f`, then `f` represents no prime. -/
theorem not_univRepresentsPrime_of_satisfiesUnivObstruction {f : Polynomial ℕ}
    (hf0 : f.eval 0 = 0) (hX : f ≠ Polynomial.X) (hobs : SatisfiesUnivObstruction f) :
    ¬ UnivRepresentsPrime f := by
  rw [univRepresentsPrime_iff]
  rintro ⟨x, hx, hp⟩
  exact not_prime_of_satisfiesUnivObstruction hf0 hX hobs hx hp

/-- The identity polynomial `Polynomial.X` satisfies `SatisfiesUnivObstruction`. -/
theorem satisfiesUnivObstruction_X : SatisfiesUnivObstruction Polynomial.X := by
  intro x' a x hx'0 hx'M ha hx hx'eq
  simp only [Polynomial.eval_X] at hx'M hx'eq ⊢
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ x = 1 := ⟨by omega, by omega⟩
  exact ⟨fun hne ↦ absurd rfl hne, fun _ ↦ Nat.not_prime_one⟩

/-- `Polynomial.X` represents primes (e.g., `2` at `x = 2`). -/
theorem univRepresentsPrime_X : UnivRepresentsPrime Polynomial.X :=
  univRepresentsPrime_iff.mpr ⟨2, by omega, by simpa using Nat.prime_two⟩

/-! ### 5. Examples and Case Studies -/

/-- Example 1: `x ^ 2 + y ^ 2 + x * y` represents the prime `7` at `(1, 2)`. -/
theorem representsPrime_sq_add_sq_add_mul :
    RepresentsPrime (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1) := by
  refine representsPrime_iff.mpr ⟨1, 2, le_rfl, by omega, ?_⟩
  simp only [bivarEval_add, bivarEval_pow, bivarEval_mul, bivarEval_X0, bivarEval_X1]; norm_num

/-- Example 1: `x ^ 2 + y ^ 2 + x * y` fails `SatisfiesBivarObstruction` (`f(1, 1) = 3`). -/
theorem not_satisfiesBivarObstruction_sq_add_sq_add_mul :
    ¬ SatisfiesBivarObstruction (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1) := by
  intro hobs
  have h2 := (hobs 4 4 1 1 1 1 1 1 (by omega) (by simp) (by omega) (by simp)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by simp) (by simp)).2 ⟨rfl, rfl⟩
  simp only [bivarEval_add, bivarEval_pow, bivarEval_mul, bivarEval_X0, bivarEval_X1] at h2
  exact h2 (by norm_num)

/-- Example 2: `4 * x * y` satisfies `SatisfiesBivarObstruction`. -/
theorem satisfiesBivarObstruction_four_mul_X0_mul_X1 :
    SatisfiesBivarObstruction (4 * MvPolynomial.X 0 * MvPolynomial.X 1) := by
  intro x' y' a b c d x y hx'0 hx'M hy'0 hy'M ha hb hc hd hx hy hx'eq hy'eq
  simp only [bivarEval_mul, bivarEval_ofNat, bivarEval_X0, bivarEval_X1]
  refine ⟨fun _ ↦ ?_, fun _ hp ↦ ?_⟩
  · have h4 : 4 ∣ Nat.gcd (4 * a * b) (Nat.gcd (4 * c * d) (4 * x * y)) :=
      Nat.dvd_gcd ⟨a * b, by ring⟩ (Nat.dvd_gcd ⟨c * d, by ring⟩ ⟨x * y, by ring⟩)
    have h4le := Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 4) ha) hb)) h4
    omega
  · have h4 : 4 ∣ 4 * a * b := ⟨a * b, by ring⟩
    have heq : 2 = 4 * a * b := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (dvd_trans ⟨2, rfl⟩ h4)
    omega

/-- Example 2: `4 * x * y` represents no prime. -/
theorem not_representsPrime_four_mul_X0_mul_X1 :
    ¬ RepresentsPrime (4 * MvPolynomial.X 0 * MvPolynomial.X 1) := by
  refine not_representsPrime_of_satisfiesBivarObstruction ?_ ?_ ?_
    satisfiesBivarObstruction_four_mul_X0_mul_X1
  · simp [← bivarEval_zero_zero]
  · intro h; have h1 := congrArg (fun p ↦ bivarEval p 1 1) h; simp at h1
  · intro h; have h1 := congrArg (fun p ↦ bivarEval p 1 1) h; simp at h1

/-- Example 3: `(x + y) ^ 2` represents no prime. -/
theorem not_representsPrime_add_sq :
    ¬ RepresentsPrime ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) := by
  rw [representsPrime_iff]
  rintro ⟨x, y, hx, hy, hp⟩
  simp only [bivarEval_pow, bivarEval_add, bivarEval_X0, bivarEval_X1] at hp
  rw [sq] at hp
  exact Nat.not_prime_mul (by omega) (by omega) hp

/-- Example 3: `(x + y) ^ 2` fails `SatisfiesBivarObstruction` at `(1, 1, 1, 2, 1, 1)`. -/
theorem not_satisfiesBivarObstruction_add_sq :
    ¬ SatisfiesBivarObstruction ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) := by
  intro hobs
  have h1 := (hobs 5 10 1 1 1 2 1 1 (by omega) (by simp) (by omega) (by simp)
    le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl (by simp) (by simp)).1
  simp only [bivarEval_pow, bivarEval_add, bivarEval_X0, bivarEval_X1] at h1
  have hgcd := h1 (by norm_num); norm_num at hgcd

/-- Example 3: `(x + y) ^ 2` still satisfies `SatisfiesMinimalObstruction`. -/
theorem satisfiesMinimalObstruction_add_sq :
    SatisfiesMinimalObstruction ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) := by
  refine minimalObstruction_of_not_representsPrime ?_ ?_ not_representsPrime_add_sq
  · simp [← bivarEval_zero_zero]
  · intro h; have h1 := congrArg (fun p ↦ bivarEval p 1 1) h; simp at h1

/-! ### 6. Comparison with Bunyakovsky's Conjecture -/

open PaperLib.Polynomial

private theorem eval_map_int_natCast (f : Polynomial ℕ) (n : ℕ) :
    (f.map (algebraMap ℕ ℤ)).eval (n : ℤ) = ((f.eval n : ℕ) : ℤ) := by
  rw [Polynomial.eval_map]; simp

private theorem algebraMap_nat_int_injective : Function.Injective (algebraMap ℕ ℤ) :=
  Nat.cast_injective

/-- Any `f : Polynomial ℕ` with `f(0) = 0` and `natDegree ≥ 2` maps to a reducible polynomial
over `ℤ`. -/
theorem not_irreducible_map_int_of_eval_zero_of_two_le_natDegree {f : Polynomial ℕ}
    (hf0 : f.eval 0 = 0) (hdeg : 2 ≤ f.natDegree) :
    ¬ Irreducible (f.map (algebraMap ℕ ℤ)) := by
  set fZ := f.map (algebraMap ℕ ℤ)
  have hdegZ : fZ.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective algebraMap_nat_int_injective f
  have hfZ_ne : fZ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegZ; omega
  have hc0 : fZ.coeff 0 = 0 := by
    have hev : fZ.eval 0 = 0 := by simpa [fZ, hf0] using eval_map_int_natCast f 0
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ hfZ_ne (by simp [hg, h0])
  have hg_deg : 1 ≤ g.natDegree := by
    have hsum := hg ▸ Polynomial.natDegree_mul Polynomial.X_ne_zero hg_ne
    rw [Polynomial.natDegree_X] at hsum; omega
  intro hirr
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [Polynomial.natDegree_X] at this; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

/-- Any `f : Polynomial ℕ` with `f(0) = 0` and `f ≠ Polynomial.X` fails `Polynomial.IsBunyakovsky`
after mapping coefficients to `ℤ`. -/
theorem not_isBunyakovsky_of_eval_zero_of_ne_X {f : Polynomial ℕ}
    (hf0 : f.eval 0 = 0) (hX : f ≠ Polynomial.X) :
    ¬ IsBunyakovsky (f.map (algebraMap ℕ ℤ)) := by
  intro hfB
  have hdeg_pos : 0 < (f.map (algebraMap ℕ ℤ)).natDegree := hfB.natDegree_pos
  rw [Polynomial.natDegree_map_eq_of_injective algebraMap_nat_int_injective f] at hdeg_pos
  rcases (by omega : 2 ≤ f.natDegree ∨ f.natDegree = 1) with hge2 | heq1
  · exact not_irreducible_map_int_of_eval_zero_of_two_le_natDegree hf0 hge2 hfB.irreducible
  · have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
      simpa [mul_comm] using Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq heq1)
    have hc0 : f.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    set c : ℕ := f.coeff 1
    have hc_ne1 : c ≠ 1 := fun hc ↦ hX (by rw [hf_eq, hc0, hc]; simp)
    have hfixed : ∀ n : ℕ, 1 ≤ n → (c : ℤ) ∣ (f.map (algebraMap ℕ ℤ)).eval (n : ℤ) := by
      intro n _
      rw [eval_map_int_natCast, hf_eq, hc0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        add_zero, Nat.cast_mul]
      exact ⟨(n : ℤ), rfl⟩
    exact hc_ne1 (hfB.hasNoFixedPrimeDivisor c hfixed)

/-- If `f : Polynomial ℕ` represents no primes, then `f.map (algebraMap ℕ ℤ)` does not have
infinitely many positive prime values. -/
theorem not_hasInfinitelyManyPrimeValues_of_not_univRepresentsPrime {f : Polynomial ℕ}
    (hnr : ¬ UnivRepresentsPrime f) :
    ¬ HasInfinitelyManyPrimeValues (f.map (algebraMap ℕ ℤ)) := by
  intro hinf
  rw [hasInfinitelyManyPrimeValues_iff_natPrime] at hinf
  obtain ⟨n, hn1, _, hpn⟩ := hinf.nonempty
  apply hnr
  refine univRepresentsPrime_iff.mpr ⟨n, hn1, ?_⟩
  rwa [eval_map_int_natCast, Int.toNat_natCast] at hpn

/-- Comparison with Bunyakovsky's conjecture: if `f : Polynomial ℕ` satisfies `f(0) = 0`,
`f ≠ Polynomial.X`, and `SatisfiesUnivObstruction f`, then `f.map (algebraMap ℕ ℤ)` fails
`IsBunyakovsky` and fails `HasInfinitelyManyPrimeValues`, and `f` attains zero prime values. -/
theorem comparison_bunyakovsky_of_satisfiesUnivObstruction {f : Polynomial ℕ}
    (hf0 : f.eval 0 = 0) (hX : f ≠ Polynomial.X) (hobs : SatisfiesUnivObstruction f) :
    ¬ IsBunyakovsky (f.map (algebraMap ℕ ℤ)) ∧
    ¬ HasInfinitelyManyPrimeValues (f.map (algebraMap ℕ ℤ)) ∧
    ¬ UnivRepresentsPrime f :=
  have hnr := not_univRepresentsPrime_of_satisfiesUnivObstruction hf0 hX hobs
  ⟨not_isBunyakovsky_of_eval_zero_of_ne_X hf0 hX,
    not_hasInfinitelyManyPrimeValues_of_not_univRepresentsPrime hnr, hnr⟩

/-- Witness `4 * Polynomial.X`: satisfies `SatisfiesUnivObstruction`. -/
theorem satisfiesUnivObstruction_four_mul_X : SatisfiesUnivObstruction (4 * Polynomial.X) := by
  intro x' a x hx'0 hx'M ha hx hx'eq
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  refine ⟨fun _ ↦ ?_, fun _ hp ↦ ?_⟩
  · have h4le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by omega : 0 < 4) ha))
      (Nat.dvd_gcd ⟨a, rfl⟩ ⟨x, rfl⟩)
    omega
  · have h4 : 4 ∣ 4 * a := ⟨a, rfl⟩
    have heq : 2 = 4 * a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (dvd_trans ⟨2, rfl⟩ h4)
    omega

/-- Algorithmic verification of `SatisfiesUnivObstruction` for `[0, 4]` (`4 * X`) via `decide`. -/
theorem univObstructionCheckList_four_mul_X : univObstructionCheckList [0, 4] = true := by decide

/-- Witness `4 * Polynomial.X`: fails `IsBunyakovsky`, `HasInfinitelyManyPrimeValues`, and
`UnivRepresentsPrime`. -/
theorem comparison_four_mul_X :
    ¬ IsBunyakovsky ((4 * Polynomial.X : Polynomial ℕ).map (algebraMap ℕ ℤ)) ∧
    ¬ HasInfinitelyManyPrimeValues ((4 * Polynomial.X : Polynomial ℕ).map (algebraMap ℕ ℤ)) ∧
    ¬ UnivRepresentsPrime (4 * Polynomial.X) := by
  refine comparison_bunyakovsky_of_satisfiesUnivObstruction (by simp) ?_
    satisfiesUnivObstruction_four_mul_X
  intro h; have h1 := congrArg (fun p ↦ Polynomial.eval 1 p) h; simp at h1

/-- Witness `Polynomial.X ^ 2 + 3 * Polynomial.X`: satisfies `SatisfiesUnivObstruction`. -/
theorem satisfiesUnivObstruction_sq_add_three_mul_X :
    SatisfiesUnivObstruction (Polynomial.X ^ 2 + 3 * Polynomial.X) := by
  intro x' a x hx'0 hx'M ha hx hx'eq
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  have heven : ∀ n : ℕ, 2 ∣ n ^ 2 + 3 * n := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + 3 * k, by ring⟩
    · exact ⟨2 * k ^ 2 + 5 * k + 2, by ring⟩
  refine ⟨fun _ ↦ ?_, fun _ hp ↦ ?_⟩
  · have h2le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by nlinarith))
      (Nat.dvd_gcd (heven a) (heven x))
    omega
  · have heq : 2 = a ^ 2 + 3 * a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (heven a)
    have hge4 : 4 ≤ a ^ 2 + 3 * a := by nlinarith
    omega

/-- Algorithmic verification of `SatisfiesUnivObstruction` for `[0, 3, 1]` (`X ^ 2 + 3 * X`). -/
theorem univObstructionCheckList_sq_add_three_mul_X :
    univObstructionCheckList [0, 3, 1] = true := by decide

/-- Witness `Polynomial.X ^ 2 + 3 * Polynomial.X`: fails `IsBunyakovsky`,
`HasInfinitelyManyPrimeValues`, and `UnivRepresentsPrime`. -/
theorem comparison_sq_add_three_mul_X :
    ¬ IsBunyakovsky
      ((Polynomial.X ^ 2 + 3 * Polynomial.X : Polynomial ℕ).map (algebraMap ℕ ℤ)) ∧
    ¬ HasInfinitelyManyPrimeValues
      ((Polynomial.X ^ 2 + 3 * Polynomial.X : Polynomial ℕ).map (algebraMap ℕ ℤ)) ∧
    ¬ UnivRepresentsPrime (Polynomial.X ^ 2 + 3 * Polynomial.X) := by
  refine comparison_bunyakovsky_of_satisfiesUnivObstruction (by simp) ?_
    satisfiesUnivObstruction_sq_add_three_mul_X
  intro h; have h1 := congrArg (fun p ↦ Polynomial.eval 1 p) h; simp at h1

/-- Contrast witness `Polynomial.X * (Polynomial.X + 1)`: fails `IsBunyakovsky`. -/
theorem not_isBunyakovsky_X_mul_X_add_one :
    ¬ IsBunyakovsky
      ((Polynomial.X * (Polynomial.X + 1) : Polynomial ℕ).map (algebraMap ℕ ℤ)) := by
  refine not_isBunyakovsky_of_eval_zero_of_ne_X (by simp) ?_
  intro h; have h2 := congrArg (fun p ↦ Polynomial.eval 2 p) h; simp at h2

/-- Contrast witness `Polynomial.X * (Polynomial.X + 1)`: fails `HasInfinitelyManyPrimeValues`. -/
theorem not_hasInfinitelyManyPrimeValues_X_mul_X_add_one :
    ¬ HasInfinitelyManyPrimeValues
      ((Polynomial.X * (Polynomial.X + 1) : Polynomial ℕ).map (algebraMap ℕ ℤ)) := by
  intro hinf
  rw [hasInfinitelyManyPrimeValues_iff_natPrime] at hinf
  obtain ⟨n, hn2⟩ := hinf.exists_gt 1
  have hpN : Nat.Prime (n * (n + 1)) := by
    have hp := hn2.1.2.2; rw [eval_map_int_natCast, Int.toNat_natCast] at hp; simpa using hp
  have heven : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have heq : 2 = n * (n + 1) := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpN).mp heven
  have hge6 : 6 ≤ n * (n + 1) := by nlinarith [hn2.2]
  omega

/-- Contrast witness `Polynomial.X * (Polynomial.X + 1)`: attains the prime `2` at `x = 1`. -/
theorem univRepresentsPrime_X_mul_X_add_one :
    UnivRepresentsPrime (Polynomial.X * (Polynomial.X + 1)) :=
  univRepresentsPrime_iff.mpr ⟨1, le_rfl, by simpa using Nat.prime_two⟩

/-- Contrast witness `Polynomial.X * (Polynomial.X + 1)`: fails `SatisfiesUnivObstruction`. -/
theorem not_satisfiesUnivObstruction_X_mul_X_add_one :
    ¬ SatisfiesUnivObstruction (Polynomial.X * (Polynomial.X + 1)) := by
  intro hobs
  have h2 := (hobs 3 1 1 (by omega) (by simp) le_rfl le_rfl (by simp)).2 rfl
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h2
  exact h2 (by norm_num)

end Papers.arxiv_2405_10519

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "First Order Linear
   Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function",
   arXiv:2405.11332, https://arxiv.org/abs/2405.11332. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11332.Defs

/-!
# Deformed $(s,t)$-Chain Rule and $(s,t)$-Substitution Formula

This module formalizes Section 3 of `arXiv:2405.11332` under standard Lean axioms:

* Symbolic $(s,t)$-power identities: differentiation (`stDeriv_symPowAt_succ`), evaluation at
  order one (`symPowAt_one`, `symPow_one`), identity (`symPow_id`), scalar homogeneity
  (`symPowAt_const_mul`), and monomial symbolic powers (`symPow_pow`, `symPow_pow_mul`).
* Deformed $(s,t)$-composition reductions (`stCompABAt_zero_one`, `stExpCompAt_id`,
  `stPantographCompAt_id`).
* Proposition 2 (`stDeriv_stCompABAt`), Corollary 2 (`stDeriv_stCompAt`), and the specialized
  chain rules for the deformed $(s,t)$-exponential (`stDeriv_stExpCompAt`,
  `stDeriv_stExpPhiCompAt`, `stDeriv_stExpPhiConjCompAt`) and the $(s,t)$-pantograph function
  (`stDeriv_stPantographCompAt`).
* Definition 3 linearity (`stSubstSeries_const_mul`, `stSubstSeries_add`, `stSubstSeries_single`)
  and Theorem 2 (the $(s,t)$-substitution formula: `stIntegral_symPowAt_mul_stDeriv`,
  `stIntegral_stCompAt_mul_stDeriv`).
* Example 1 (`example1_ftc`, `example1_subst`, `stSubstSeries_exp_pow_eq`), establishing both
  the chain-rule/FTC and substitution derivations for $\exp_{s,t}[x^n, u]$.
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open scoped BigOperators

/-! ### Auxiliary nonvanishing, integral congruence, and deformed-power identities -/

/-- Nonvanishing of $\{k+1\}_{s,t}$ whenever $\varphi_{s,t} \ne 0$, $s^2 + 4 t \ne 0$, and
$|q| < 1$. -/
theorem stNum_succ_ne_zero_of_norm_lt_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (k : ℕ) :
    stNum s t (k + 1) ≠ 0 := by
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  rw [stNum_succ_eq_pow_mul_qInt hφ hdisc k, QCalculus.qInt_eq_one_sub_pow_div hq1]
  have h1q : 1 - LucasSequence.fibRatio s t ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1qk : 1 - LucasSequence.fibRatio s t ^ (k + 1) ≠ 0 := by
    intro heq
    have hnorm : ‖LucasSequence.fibRatio s t ^ (k + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
    have h1 : ‖LucasSequence.fibRatio s t ^ (k + 1)‖ = 1 := by
      rw [← sub_eq_zero.mp heq]; simp
    linarith
  exact mul_ne_zero (pow_ne_zero k hφ) (div_ne_zero h1qk h1q)

/-- Nonvanishing of $\{n\}_{s,t}!$ whenever $\varphi_{s,t} \ne 0$, $s^2 + 4 t \ne 0$, and
$|q| < 1$. -/
theorem stFact_ne_zero_of_norm_lt_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ) :
    stFact s t n ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [stFact_succ]
    exact mul_ne_zero ih (stNum_succ_ne_zero_of_norm_lt_one hφ hdisc hq k)

/-- Congruence of `stIntegralFromZero` for integrands agreeing on $\mathbb{C} \setminus \{0\}$. -/
theorem stIntegralFromZero_congr_ne_zero {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq0 : LucasSequence.fibRatio s t ≠ 0) {f g : ℂ → ℂ} (hfg : ∀ r ≠ 0, f r = g r) (a : ℂ) :
    stIntegralFromZero s t f a = stIntegralFromZero s t g a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [stIntegralFromZero_def, stIntegralFromZero_def, QCalculus.jacksonIntegral_def,
      QCalculus.jacksonIntegral_def]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hne : a * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t ≠ 0 :=
      div_ne_zero (mul_ne_zero ha (pow_ne_zero n hq0)) hφ
    rw [hfg _ hne]

/-- Congruence of `stIntegral` for integrands agreeing on $\mathbb{C} \setminus \{0\}$. -/
theorem stIntegral_congr_ne_zero {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq0 : LucasSequence.fibRatio s t ≠ 0) {f g : ℂ → ℂ} (hfg : ∀ r ≠ 0, f r = g r)
    (a b : ℂ) : stIntegral s t f a b = stIntegral s t g a b := by
  rw [stIntegral_def, stIntegral_def, stIntegralFromZero_congr_ne_zero hφ hq0 hfg b,
    stIntegralFromZero_congr_ne_zero hφ hq0 hfg a]

/-- Chasles subtraction identity $\int_\eta^b f\,d_{s,t}x - \int_\eta^a f\,d_{s,t}x =
\int_a^b f\,d_{s,t}x$. -/
theorem stIntegral_sub_stIntegral (s t : ℂ) (f : ℂ → ℂ) (η a b : ℂ) :
    stIntegral s t f η b - stIntegral s t f η a = stIntegral s t f a b := by
  rw [stIntegral_def, stIntegral_def, stIntegral_def]
  ring

/-- Specialization $(0 \oplus 1)_{1,u}^n = u^{\binom{n}{2}}$. -/
@[simp] theorem stDeformedPow_zero_one (u : ℂ) (n : ℕ) :
    stDeformedPow 0 1 u n = u ^ (n.choose 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [stDeformedPow_succ, ih, zero_add, one_mul, ← pow_add,
      Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]

/-! ### Symbolic $(s,t)$-powers `symPowAt` and `symPow` -/

/-- Differentiation of the symbolic $(s,t)$-power:
$\mathbf{D}_{s,t} f^{[k+1]}(x) = \{k+1\}_{s,t} f^{[k]}(x) \mathbf{D}_{s,t} f(x)$ for $x \ne 0$. -/
theorem stDeriv_symPowAt_succ {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (η : ℂ) (f : ℂ → ℂ) (k : ℕ) {x : ℂ} (hx : x ≠ 0)
    (hs : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (symPowAt s t η f k (x * LucasSequence.fibRatio s t ^ n) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ n))) :
    stDeriv s t (symPowAt s t η f (k + 1)) x =
      stNum s t (k + 1) * symPowAt s t η f k x * stDeriv s t f x := by
  have hfun : symPowAt s t η f (k + 1) =
      fun r ↦ stNum s t (k + 1) *
        stIntegral s t (fun w ↦ symPowAt s t η f k w * stDeriv s t f w) η r :=
    funext fun r ↦ symPowAt_succ s t η f k r
  rw [hfun, stDeriv_const_mul hφ _ _ hx, stDeriv_stIntegral hφ hdisc _ η hx hs, mul_assoc]

/-- Differentiation of the $0$-anchored symbolic $(s,t)$-power at $x \ne 0$. -/
theorem stDeriv_symPow_succ {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (f : ℂ → ℂ) (k : ℕ) {x : ℂ} (hx : x ≠ 0)
    (hs : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (symPow s t f k (x * LucasSequence.fibRatio s t ^ n) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ n))) :
    stDeriv s t (symPow s t f (k + 1)) x =
      stNum s t (k + 1) * symPow s t f k x * stDeriv s t f x := by
  have hfun : symPow s t f (k + 1) = symPowAt s t 0 f (k + 1) :=
    funext fun r ↦ symPow_def s t f (k + 1) r
  have hs' : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        (symPowAt s t 0 f k (x * LucasSequence.fibRatio s t ^ n) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ n)) :=
    hs.congr fun n ↦ by rw [symPow_def]
  rw [hfun, symPow_def]
  exact stDeriv_symPowAt_succ hφ hdisc 0 f k hx hs'

/-- First symbolic $(s,t)$-power anchored at $\eta$: $f^{[1]}(x) = f(x) - f(\eta)$. -/
theorem symPowAt_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {f : ℂ → ℂ} (hf0 : ContinuousAt f 0) (η x : ℂ)
    (hsη : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        stDeriv s t f (η * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t))
    (hsx : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        stDeriv s t f (x * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) :
    symPowAt s t η f 1 x = f x - f η := by
  rw [symPowAt_succ, stNum_one, one_mul]
  have hfun : (fun r ↦ symPowAt s t η f 0 r * stDeriv s t f r) = stDeriv s t f := by
    ext r; simp
  rw [hfun]
  exact stIntegral_stDeriv hφ hq hf0 η x hsη hsx

/-- First $0$-anchored symbolic $(s,t)$-power: $f^{[1]}(x) = f(x)$ when $f(0) = 0$. -/
theorem symPow_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {f : ℂ → ℂ} (hf0 : ContinuousAt f 0)
    (hfz : f 0 = 0) (x : ℂ)
    (hsx : Summable fun n : ℕ ↦
      LucasSequence.fibRatio s t ^ n *
        stDeriv s t f (x * LucasSequence.fibRatio s t ^ n / LucasSequence.fibConst s t)) :
    symPow s t f 1 x = f x := by
  rw [symPow_def, symPowAt_succ, stNum_one, one_mul, stIntegral_zero_left]
  have hfun : (fun r ↦ symPowAt s t 0 f 0 r * stDeriv s t f r) = stDeriv s t f := by
    ext r; simp
  rw [hfun, stIntegralFromZero_stDeriv hφ hq hf0 x hsx, hfz, sub_zero]

/-- Symbolic $(s,t)$-powers of the identity function: $x^{[k]} = x^k$. -/
theorem symPow_id {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (k : ℕ) (x : ℂ) :
    symPow s t id k x = x ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [symPow_def, symPowAt_succ, stIntegral_zero_left]
    have hfun : (fun r ↦ symPowAt s t 0 id k r * stDeriv s t id r) = fun r ↦ r ^ k := by
      ext r
      rw [← symPow_def, ih r, stDeriv_id hφ hdisc r, mul_one]
    rw [hfun, stIntegralFromZero_pow hφ hdisc hq k x]
    have hne : stNum s t (k + 1) ≠ 0 := stNum_succ_ne_zero_of_norm_lt_one hφ hdisc hq k
    exact mul_div_cancel₀ _ hne

/-- Scalar homogeneity of symbolic $(s,t)$-powers: $(c f)^{[k]}(x) = c^k f^{[k]}(x)$. -/
theorem symPowAt_const_mul {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq0 : LucasSequence.fibRatio s t ≠ 0) (η c : ℂ) (f : ℂ → ℂ) (k : ℕ) (x : ℂ) :
    symPowAt s t η (fun r ↦ c * f r) k x = c ^ k * symPowAt s t η f k x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [symPowAt_succ, symPowAt_succ]
    have hcongr : stIntegral s t
        (fun r ↦ symPowAt s t η (fun w ↦ c * f w) k r * stDeriv s t (fun w ↦ c * f w) r) η x =
        stIntegral s t (fun r ↦ c ^ (k + 1) * (symPowAt s t η f k r * stDeriv s t f r)) η x := by
      refine stIntegral_congr_ne_zero hφ hq0 (fun r hr ↦ ?_) η x
      rw [ih r, stDeriv_const_mul hφ c f hr, pow_succ]
      ring
    rw [hcongr, stIntegral_const_mul]
    ring

/-- Scalar homogeneity of $0$-anchored symbolic $(s,t)$-powers. -/
theorem symPow_const_mul {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq0 : LucasSequence.fibRatio s t ≠ 0) (c : ℂ) (f : ℂ → ℂ) (k : ℕ) (x : ℂ) :
    symPow s t (fun r ↦ c * f r) k x = c ^ k * symPow s t f k x := by
  rw [symPow_def, symPow_def]
  exact symPowAt_const_mul hφ hq0 0 c f k x

/-- Closed-form symbolic $(s,t)$-power of a monomial $r \mapsto r^m$ for $m \ge 1$:
$(x^m)^{[k]} = \frac{\{k\}_{s,t}! \{m\}_{s,t}^k}{\prod_{j=0}^{k-1} \{(j+1)m\}_{s,t}} x^{km}$. -/
theorem symPow_pow {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (x : ℂ) :
    symPow s t (fun r ↦ r ^ m) k x =
      (stFact s t k * stNum s t m ^ k / ∏ j ∈ Finset.range k, stNum s t ((j + 1) * m)) *
        x ^ (k * m) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [symPow_def, symPowAt_succ, stIntegral_zero_left]
    have hfun : (fun r ↦ symPowAt s t 0 (fun w ↦ w ^ m) k r *
          stDeriv s t (fun w ↦ w ^ m) r) =
        fun r ↦ (stFact s t k * stNum s t m ^ (k + 1) /
          ∏ j ∈ Finset.range k, stNum s t ((j + 1) * m)) * r ^ (k * m + (m - 1)) := by
      ext r
      rw [← symPow_def, ih r, stDeriv_pow hφ hdisc m r, pow_succ, pow_add]
      ring
    rw [hfun, stIntegralFromZero_const_mul, stIntegralFromZero_pow hφ hdisc hq (k * m + (m - 1)) x]
    have hexp : k * m + (m - 1) + 1 = (k + 1) * m := by zify [hm]; ring
    rw [hexp, stFact_succ, Finset.prod_range_succ]
    have hne_prod : (∏ j ∈ Finset.range k, stNum s t ((j + 1) * m)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hpos : 1 ≤ (j + 1) * m := Nat.mul_pos (Nat.succ_pos j) hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [hd]
      exact stNum_succ_ne_zero_of_norm_lt_one hφ hdisc hq d
    have hne_last : stNum s t ((k + 1) * m) ≠ 0 := by
      have hpos : 1 ≤ (k + 1) * m := Nat.mul_pos (Nat.succ_pos k) hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [hd]
      exact stNum_succ_ne_zero_of_norm_lt_one hφ hdisc hq d
    field_simp [hne_prod, hne_last]

/-- Scaling homogeneity of monomial symbolic $(s,t)$-powers:
$(r \mapsto r^m)^{[k]}(c x) = c^{km} (r \mapsto r^m)^{[k]}(x)$. -/
theorem symPow_pow_mul {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (m k : ℕ) (c x : ℂ) :
    symPow s t (fun r ↦ r ^ m) k (c * x) = c ^ (k * m) * symPow s t (fun r ↦ r ^ m) k x := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.mul_zero, pow_zero, one_mul]
    cases k with
    | zero => simp
    | succ k =>
      have hzero : ∀ y : ℂ, symPow s t (fun _ ↦ (1 : ℂ)) (k + 1) y = 0 := by
        intro y
        rw [symPow_def, symPowAt_succ, stIntegral_zero_left]
        have h0 : (fun r ↦ symPowAt s t 0 (fun _ ↦ (1 : ℂ)) k r *
            stDeriv s t (fun _ ↦ (1 : ℂ)) r) = fun _ ↦ (0 : ℂ) := by
          ext r; simp
        rw [h0, stIntegralFromZero_def, QCalculus.jacksonIntegral_def]
        simp
      rw [hzero (c * x), hzero x]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [symPow_pow hφ hdisc hq hm1 k (c * x), symPow_pow hφ hdisc hq hm1 k x, mul_pow]
    ring

/-! ### Deformed $(s,t)$-composition reductions and identity evaluations -/

/-- Reduction of the $(1, u)$-deformed composition at $(a, b) = (0, 1)$ to the $u$-deformed
composition (Definition 2). -/
theorem stCompABAt_zero_one (s t η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stCompABAt s t η 0 1 u g f x = stCompAt s t η u g f x := by
  rw [stCompABAt_def, stCompAt_def]
  exact tsum_congr fun n ↦ by rw [stDeformedPow_zero_one]

/-- Reduction of the $0$-anchored $(1, u)$-deformed composition at $(a, b) = (0, 1)$. -/
theorem stCompAB_zero_one (s t u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stCompAB s t 0 1 u g f x = stComp s t u g f x := by
  rw [stCompAB_def, stComp_def]
  exact stCompABAt_zero_one s t 0 u g f x

/-- Reduction of the $(s,t)$-pantograph composition at $(a, b) = (0, 1)$ to the deformed
$(s,t)$-exponential composition. -/
theorem stPantographCompAt_zero_one (s t η u : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    stPantographCompAt s t η 0 1 u f x = stExpCompAt s t η u f x := by
  rw [stPantographCompAt_def, stExpCompAt_def]
  exact stCompABAt_zero_one s t η u (fun _ ↦ 1) f x

/-- Evaluation of `stCompAt` at $f = \mathrm{id}$ anchored at $0$. -/
theorem stCompAt_id {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (u : ℂ) (g : ℕ → ℂ) (x : ℂ) :
    stCompAt s t 0 u g id x = ∑' n : ℕ, u ^ (n.choose 2) * g n * x ^ n / stFact s t n := by
  rw [stCompAt_def]
  refine tsum_congr fun n ↦ ?_
  rw [← symPow_def, symPow_id hφ hdisc hq n x]

/-- Evaluation of `stCompABAt` at $f = \mathrm{id}$ anchored at $0$. -/
theorem stCompABAt_id {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (a b u : ℂ) (g : ℕ → ℂ) (x : ℂ) :
    stCompABAt s t 0 a b u g id x =
      ∑' n : ℕ, stDeformedPow a b u n * g n * x ^ n / stFact s t n := by
  rw [stCompABAt_def]
  refine tsum_congr fun n ↦ ?_
  rw [← symPow_def, symPow_id hφ hdisc hq n x]

/-- Evaluation $\exp_{s,t}[x, u] = \exp_{s,t}(x, u)$ at the identity function. -/
theorem stExpCompAt_id {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (u x : ℂ) :
    stExpCompAt s t 0 u id x = stExp s t x u := by
  rw [stExpCompAt_def, stCompAt_id hφ hdisc hq, stExp_def]
  exact tsum_congr fun n ↦ by ring

/-- Evaluation $\mathrm{Exp}_{s,t}[x] = \mathrm{Exp}_{s,t}(x)$. -/
theorem stExpCompAt_id_fibConst {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (x : ℂ) :
    stExpCompAt s t 0 (LucasSequence.fibConst s t) id x = stExpPhi s t x := by
  rw [stExpPhi_def]
  exact stExpCompAt_id hφ hdisc hq (LucasSequence.fibConst s t) x

/-- Evaluation $\mathrm{Exp}'_{s,t}[x] = \mathrm{Exp}'_{s,t}(x)$. -/
theorem stExpCompAt_id_fibConstConj {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (x : ℂ) :
    stExpCompAt s t 0 (LucasSequence.fibConstConj s t) id x = stExpPhiConj s t x := by
  rw [stExpPhiConj_def]
  exact stExpCompAt_id hφ hdisc hq (LucasSequence.fibConstConj s t) x

/-- Evaluation $\mathrm{E}_{s,t}[a, b; x, u] = \mathrm{E}_{s,t}(a, b; x, u)$ at the identity. -/
theorem stPantographCompAt_id {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (a b u x : ℂ) :
    stPantographCompAt s t 0 a b u id x = stPantograph s t a b x u := by
  rw [stPantographCompAt_def, stCompABAt_id hφ hdisc hq, stPantograph_def]
  exact tsum_congr fun n ↦ by ring

/-! ### Proposition 2 (Deformed $(s,t)$-chain rule) and Corollary 2 -/

/-- Proposition 2 (deformed $(s,t)$-chain rule for $(1, u)$-deformed compositions):
$\mathbf{D}_{s,t}(g_{s,t}[a,b; f, u])(x) =
(a (\mathbf{D}_{s,t} g_{s,t})[a,b; f, u](x) + b (\mathbf{D}_{s,t} g_{s,t})[a,b; u f, u](x))
(\mathbf{D}_{s,t} f)(x)$. -/
theorem stDeriv_stCompABAt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η a b u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * g n * symPowAt s t η f n (LucasSequence.fibConst s t * x) /
        stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * g n * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPowAt s t η f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * g (n + 1) * symPowAt s t η f n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n * g (n + 1) *
        symPowAt s t η (fun r ↦ u * f r) n x / stFact s t n)) :
    stDeriv s t (stCompABAt s t η a b u g f) x =
      (a * stCompABAt s t η a b u (fun n ↦ g (n + 1)) f x +
        b * stCompABAt s t η a b u (fun n ↦ g (n + 1)) (fun r ↦ u * f r) x) *
        stDeriv s t f x := by
  let term : ℕ → ℂ → ℂ := fun n r ↦
    stDeformedPow a b u n * g n * symPowAt s t η f n r / stFact s t n
  have hfun : stCompABAt s t η a b u g f = fun r ↦ ∑' n : ℕ, term n r :=
    funext fun r ↦ stCompABAt_def s t η a b u g f r
  have hsd : Summable fun n : ℕ ↦ stDeriv s t (term n) x := by
    refine ((h1.sub h2).div_const
      ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x)).congr fun n ↦ ?_
    exact (stDeriv_of_ne_zero hφ (term n) hx).symm
  have hterm0 : stDeriv s t (term 0) x = 0 := by
    have hconst : term 0 = fun _ ↦ g 0 := by
      ext r; simp [term]
    rw [hconst, stDeriv_const]
  have hterm_succ : ∀ n : ℕ, stDeriv s t (term (n + 1)) x =
      (a * (stDeformedPow a b u n * g (n + 1) * symPowAt s t η f n x / stFact s t n) +
        b * (stDeformedPow a b u n * g (n + 1) *
          symPowAt s t η (fun r ↦ u * f r) n x / stFact s t n)) *
        stDeriv s t f x := by
    intro n
    have hconst : term (n + 1) =
        fun r ↦ (stDeformedPow a b u (n + 1) * g (n + 1) / stFact s t (n + 1)) *
          symPowAt s t η f (n + 1) r := by
      ext r; simp only [term]; ring
    rw [hconst, stDeriv_const_mul hφ _ _ hx,
      stDeriv_symPowAt_succ hφ hdisc η f n hx (hjack n),
      stFact_succ, stDeformedPow_succ, symPowAt_const_mul hφ hq0 η u f n x]
    have hne_n : stNum s t (n + 1) ≠ 0 := hne n
    calc stDeformedPow a b u n * (a + b * u ^ n) * g (n + 1) /
            (stFact s t n * stNum s t (n + 1)) *
          (stNum s t (n + 1) * symPowAt s t η f n x * stDeriv s t f x)
        = (stDeformedPow a b u n * (a + b * u ^ n) * g (n + 1) * symPowAt s t η f n x /
            stFact s t n) * (stNum s t (n + 1) / stNum s t (n + 1)) * stDeriv s t f x := by ring
      _ = (stDeformedPow a b u n * (a + b * u ^ n) * g (n + 1) * symPowAt s t η f n x /
            stFact s t n) * 1 * stDeriv s t f x := by rw [div_self hne_n]
      _ = (a * (stDeformedPow a b u n * g (n + 1) * symPowAt s t η f n x / stFact s t n) +
            b * (stDeformedPow a b u n * g (n + 1) *
              (u ^ n * symPowAt s t η f n x) / stFact s t n)) *
            stDeriv s t f x := by ring
  rw [hfun, stDeriv_tsum hφ term hx h1 h2, hsd.tsum_eq_zero_add, hterm0, zero_add]
  simp_rw [hterm_succ, tsum_mul_right]
  rw [hsa.tsum_add hsb, tsum_mul_left, tsum_mul_left, stCompABAt_def, stCompABAt_def]

/-- Proposition 2 specialized to $0$-anchored $(1, u)$-deformed compositions. -/
theorem stDeriv_stCompAB {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (a b u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * g n * symPow s t f n (LucasSequence.fibConst s t * x) /
        stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * g n * symPow s t f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPow s t f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * g (n + 1) * symPow s t f n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n * g (n + 1) *
        symPow s t (fun r ↦ u * f r) n x / stFact s t n)) :
    stDeriv s t (stCompAB s t a b u g f) x =
      (a * stCompAB s t a b u (fun n ↦ g (n + 1)) f x +
        b * stCompAB s t a b u (fun n ↦ g (n + 1)) (fun r ↦ u * f r) x) *
        stDeriv s t f x := by
  have hfun : stCompAB s t a b u g f = stCompABAt s t 0 a b u g f :=
    funext fun r ↦ stCompAB_def s t a b u g f r
  rw [hfun, stCompAB_def, stCompAB_def]
  exact stDeriv_stCompABAt hφ hdisc hq0 hne 0 a b u g f hx
    (h1.congr fun n ↦ by rw [symPow_def])
    (h2.congr fun n ↦ by rw [symPow_def])
    (fun n ↦ (hjack n).congr fun k ↦ by rw [symPow_def])
    (hsa.congr fun n ↦ by rw [symPow_def])
    (hsb.congr fun n ↦ by rw [symPow_def])

/-- Corollary 2 (deformed $(s,t)$-chain rule for $u$-deformed compositions):
$\mathbf{D}_{s,t}(g_{s,t}[f, u])(x) =
(\mathbf{D}_{s,t} g_{s,t})[u f, u](x) (\mathbf{D}_{s,t} f)(x)$. -/
theorem stDeriv_stCompAt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * g n * symPowAt s t η f n (LucasSequence.fibConst s t * x) /
        stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * g n * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPowAt s t η f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k))) :
    stDeriv s t (stCompAt s t η u g f) x =
      stCompAt s t η u (fun n ↦ g (n + 1)) (fun r ↦ u * f r) x * stDeriv s t f x := by
  have h1' : Summable fun n : ℕ ↦
      stDeformedPow 0 1 u n * g n * symPowAt s t η f n (LucasSequence.fibConst s t * x) /
        stFact s t n :=
    h1.congr fun n ↦ by rw [stDeformedPow_zero_one]
  have h2' : Summable fun n : ℕ ↦
      stDeformedPow 0 1 u n * g n * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n :=
    h2.congr fun n ↦ by rw [stDeformedPow_zero_one]
  by_cases hdf : stDeriv s t f x = 0
  · let term : ℕ → ℂ → ℂ := fun n r ↦
      u ^ (n.choose 2) * g n * symPowAt s t η f n r / stFact s t n
    have hfun : stCompAt s t η u g f = fun r ↦ ∑' n : ℕ, term n r :=
      funext fun r ↦ stCompAt_def s t η u g f r
    rw [hfun, stDeriv_tsum hφ term hx h1 h2, hdf, mul_zero]
    have hzero : (fun n : ℕ ↦ stDeriv s t (term n) x) = fun _ ↦ (0 : ℂ) := by
      ext n
      cases n with
      | zero =>
        have hconst : term 0 = fun _ ↦ g 0 := by ext r; simp [term]
        rw [hconst, stDeriv_const]
      | succ k =>
        have hconst : term (k + 1) =
            fun r ↦ (u ^ ((k + 1).choose 2) * g (k + 1) / stFact s t (k + 1)) *
              symPowAt s t η f (k + 1) r := by
          ext r; simp only [term]; ring
        rw [hconst, stDeriv_const_mul hφ _ _ hx,
          stDeriv_symPowAt_succ hφ hdisc η f k hx (hjack k), hdf, mul_zero, mul_zero]
    rw [hzero, tsum_zero]
  · let term : ℕ → ℂ → ℂ := fun n r ↦
      u ^ (n.choose 2) * g n * symPowAt s t η f n r / stFact s t n
    have hsd : Summable fun n : ℕ ↦ stDeriv s t (term n) x := by
      refine ((h1.sub h2).div_const
        ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x)).congr fun n ↦ ?_
      exact (stDeriv_of_ne_zero hφ (term n) hx).symm
    have hsd_shift : Summable fun n : ℕ ↦
        (u ^ (n.choose 2) * g (n + 1) * symPowAt s t η (fun r ↦ u * f r) n x / stFact s t n) *
          stDeriv s t f x := by
      refine ((summable_nat_add_iff 1).mpr hsd).congr fun n ↦ ?_
      have hconst : term (n + 1) =
          fun r ↦ (u ^ ((n + 1).choose 2) * g (n + 1) / stFact s t (n + 1)) *
            symPowAt s t η f (n + 1) r := by
        ext r; simp only [term]; ring
      rw [hconst, stDeriv_const_mul hφ _ _ hx,
        stDeriv_symPowAt_succ hφ hdisc η f n hx (hjack n),
        stFact_succ, symPowAt_const_mul hφ hq0 η u f n x,
        Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add]
      have hne_n : stNum s t (n + 1) ≠ 0 := hne n
      calc u ^ n * u ^ (n.choose 2) * g (n + 1) / (stFact s t n * stNum s t (n + 1)) *
            (stNum s t (n + 1) * symPowAt s t η f n x * stDeriv s t f x)
          = (u ^ (n.choose 2) * g (n + 1) * (u ^ n * symPowAt s t η f n x) / stFact s t n) *
              (stNum s t (n + 1) / stNum s t (n + 1)) * stDeriv s t f x := by ring
        _ = (u ^ (n.choose 2) * g (n + 1) * (u ^ n * symPowAt s t η f n x) / stFact s t n) *
              1 * stDeriv s t f x := by rw [div_self hne_n]
        _ = u ^ (n.choose 2) * g (n + 1) * (u ^ n * symPowAt s t η f n x) / stFact s t n *
              stDeriv s t f x := by ring
    have hsa : Summable fun n : ℕ ↦
        0 * (stDeformedPow 0 1 u n * g (n + 1) * symPowAt s t η f n x / stFact s t n) := by
      simp
    have hsb : Summable fun n : ℕ ↦
        1 * (stDeformedPow 0 1 u n * g (n + 1) *
          symPowAt s t η (fun r ↦ u * f r) n x / stFact s t n) := by
      refine (hsd_shift.div_const (stDeriv s t f x)).congr fun n ↦ ?_
      rw [mul_div_cancel_right₀ _ hdf, one_mul, stDeformedPow_zero_one]
    have hcomp_eq : stCompAt s t η u g f = stCompABAt s t η 0 1 u g f :=
      funext fun r ↦ (stCompABAt_zero_one s t η u g f r).symm
    rw [hcomp_eq, stDeriv_stCompABAt hφ hdisc hq0 hne η 0 1 u g f hx h1' h2' hjack hsa hsb,
      zero_mul, zero_add, one_mul, stCompABAt_zero_one]

/-- Corollary 2 specialized to $0$-anchored $u$-deformed compositions. -/
theorem stDeriv_stComp {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * g n * symPow s t f n (LucasSequence.fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * g n * symPow s t f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPow s t f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k))) :
    stDeriv s t (stComp s t u g f) x =
      stComp s t u (fun n ↦ g (n + 1)) (fun r ↦ u * f r) x * stDeriv s t f x := by
  have hfun : stComp s t u g f = stCompAt s t 0 u g f :=
    funext fun r ↦ stComp_def s t u g f r
  rw [hfun, stComp_def]
  exact stDeriv_stCompAt hφ hdisc hq0 hne 0 u g f hx
    (h1.congr fun n ↦ by rw [symPow_def])
    (h2.congr fun n ↦ by rw [symPow_def])
    (fun n ↦ (hjack n).congr fun k ↦ by rw [symPow_def])

/-- Chain rule for the deformed $(s,t)$-exponential composition:
$\mathbf{D}_{s,t}(\exp_{s,t}[f, u])(x) = \exp_{s,t}[u f, u](x) (\mathbf{D}_{s,t} f)(x)$. -/
theorem stDeriv_stExpCompAt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η u : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * symPowAt s t η f n (LucasSequence.fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) / stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPowAt s t η f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k))) :
    stDeriv s t (stExpCompAt s t η u f) x =
      stExpCompAt s t η u (fun r ↦ u * f r) x * stDeriv s t f x := by
  have h1' : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * 1 * symPowAt s t η f n (LucasSequence.fibConst s t * x) / stFact s t n :=
    h1.congr fun n ↦ by ring
  have h2' : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * 1 * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n :=
    h2.congr fun n ↦ by ring
  have hfun : stExpCompAt s t η u f = stCompAt s t η u (fun _ ↦ 1) f :=
    funext fun r ↦ stExpCompAt_def s t η u f r
  rw [hfun, stDeriv_stCompAt hφ hdisc hq0 hne η u (fun _ ↦ 1) f hx h1' h2' hjack, stExpCompAt_def]

/-- Chain rule for $\mathrm{Exp}_{s,t}[f(x)] = \exp_{s,t}[f(x), \varphi_{s,t}]$. -/
theorem stDeriv_stExpPhiCompAt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      LucasSequence.fibConst s t ^ (n.choose 2) *
        symPowAt s t η f n (LucasSequence.fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      LucasSequence.fibConst s t ^ (n.choose 2) *
        symPowAt s t η f n (LucasSequence.fibConstConj s t * x) / stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPowAt s t η f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k))) :
    stDeriv s t (stExpCompAt s t η (LucasSequence.fibConst s t) f) x =
      stExpCompAt s t η (LucasSequence.fibConst s t)
        (fun r ↦ LucasSequence.fibConst s t * f r) x * stDeriv s t f x :=
  stDeriv_stExpCompAt hφ hdisc hq0 hne η (LucasSequence.fibConst s t) f hx h1 h2 hjack

/-- Chain rule for $\mathrm{Exp}'_{s,t}[f(x)] = \exp_{s,t}[f(x), \varphi'_{s,t}]$. -/
theorem stDeriv_stExpPhiConjCompAt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      LucasSequence.fibConstConj s t ^ (n.choose 2) *
        symPowAt s t η f n (LucasSequence.fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      LucasSequence.fibConstConj s t ^ (n.choose 2) *
        symPowAt s t η f n (LucasSequence.fibConstConj s t * x) / stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPowAt s t η f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k))) :
    stDeriv s t (stExpCompAt s t η (LucasSequence.fibConstConj s t) f) x =
      stExpCompAt s t η (LucasSequence.fibConstConj s t)
        (fun r ↦ LucasSequence.fibConstConj s t * f r) x * stDeriv s t f x :=
  stDeriv_stExpCompAt hφ hdisc hq0 hne η (LucasSequence.fibConstConj s t) f hx h1 h2 hjack

/-- Chain rule for the $(s,t)$-pantograph composition:
$\mathbf{D}_{s,t}(\mathrm{E}_{s,t}[a, b; f, u])(x) =
(a \mathrm{E}_{s,t}[a, b; f, u](x) + b \mathrm{E}_{s,t}[a, b; u f, u](x))
(\mathbf{D}_{s,t} f)(x)$. -/
theorem stDeriv_stPantographCompAt {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq0 : LucasSequence.fibRatio s t ≠ 0)
    (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η a b u : ℂ) (f : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η f n (LucasSequence.fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      LucasSequence.fibRatio s t ^ k *
        (symPowAt s t η f n (x * LucasSequence.fibRatio s t ^ k) *
          stDeriv s t f (x * LucasSequence.fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * symPowAt s t η f n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n * symPowAt s t η (fun r ↦ u * f r) n x / stFact s t n)) :
    stDeriv s t (stPantographCompAt s t η a b u f) x =
      (a * stPantographCompAt s t η a b u f x +
        b * stPantographCompAt s t η a b u (fun r ↦ u * f r) x) *
        stDeriv s t f x := by
  have h1' : Summable fun n : ℕ ↦
      stDeformedPow a b u n * 1 * symPowAt s t η f n (LucasSequence.fibConst s t * x) /
        stFact s t n := h1.congr fun n ↦ by ring
  have h2' : Summable fun n : ℕ ↦
      stDeformedPow a b u n * 1 * symPowAt s t η f n (LucasSequence.fibConstConj s t * x) /
        stFact s t n := h2.congr fun n ↦ by ring
  have hsa' : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * 1 * symPowAt s t η f n x / stFact s t n) :=
    hsa.congr fun n ↦ by ring
  have hsb' : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n * 1 * symPowAt s t η (fun r ↦ u * f r) n x / stFact s t n) :=
    hsb.congr fun n ↦ by ring
  have hfun : stPantographCompAt s t η a b u f = stCompABAt s t η a b u (fun _ ↦ 1) f :=
    funext fun r ↦ stPantographCompAt_def s t η a b u f r
  rw [hfun, stDeriv_stCompABAt hφ hdisc hq0 hne η a b u (fun _ ↦ 1) f hx h1' h2' hjack hsa' hsb']
  simp only [stPantographCompAt_def]

/-! ### Definition 3 linearity and Theorem 2 (Substitution formula) -/

/-- Scalar linearity of the substitution integral `stSubstSeries`. -/
theorem stSubstSeries_const_mul (s t η u c : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    stSubstSeries s t η u (fun n ↦ c * g n) f a b = c * stSubstSeries s t η u g f a b := by
  rw [stSubstSeries_def, stSubstSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Additivity of the substitution integral `stSubstSeries`. -/
theorem stSubstSeries_add (s t η u : ℂ) (g₁ g₂ : ℕ → ℂ) (f : ℂ → ℂ) (a b : ℂ)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * g₁ n / stFact s t n * stSubstMono s t η f a b n)
    (h2 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * g₂ n / stFact s t n * stSubstMono s t η f a b n) :
    stSubstSeries s t η u (fun n ↦ g₁ n + g₂ n) f a b =
      stSubstSeries s t η u g₁ f a b + stSubstSeries s t η u g₂ f a b := by
  rw [stSubstSeries_def, stSubstSeries_def, stSubstSeries_def, ← h1.tsum_add h2]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Evaluation of `stSubstSeries` on a single monomial coefficient. -/
theorem stSubstSeries_single (s t η u c : ℂ) (m : ℕ) (f : ℂ → ℂ) (a b : ℂ) :
    stSubstSeries s t η u (fun n ↦ if n = m then c else 0) f a b =
      u ^ (m.choose 2) * c / stFact s t m * stSubstMono s t η f a b m := by
  rw [stSubstSeries_def, tsum_eq_single m]
  · simp
  · intro n hn; simp [hn]

/-- Theorem 2, Part 1 (monomial $(s,t)$-substitution formula):
$\int_a^b f^{[n]}(x) (\mathbf{D}_{s,t} f)(x)\,d_{s,t}x = \sqint_{f(a)}^{f(b)} x^n\,d_{s,t}x$. -/
theorem stIntegral_symPowAt_mul_stDeriv {s t : ℂ} {n : ℕ} (hne : stNum s t (n + 1) ≠ 0)
    (η : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    stIntegral s t (fun r ↦ symPowAt s t η f n r * stDeriv s t f r) a b =
      stSubstMono s t η f a b n := by
  rw [stSubstMono_def, symPowAt_succ, symPowAt_succ, ← mul_sub,
    stIntegral_sub_stIntegral, mul_div_cancel_left₀ _ hne]

/-- Theorem 2, Part 1 specialized to $0$-anchored symbolic $(s,t)$-powers. -/
theorem stIntegral_symPow_mul_stDeriv {s t : ℂ} {n : ℕ} (hne : stNum s t (n + 1) ≠ 0)
    (f : ℂ → ℂ) (a b : ℂ) :
    stIntegral s t (fun r ↦ symPow s t f n r * stDeriv s t f r) a b =
      stSubstMono s t 0 f a b n := by
  have hfun : (fun r ↦ symPow s t f n r * stDeriv s t f r) =
      fun r ↦ symPowAt s t 0 f n r * stDeriv s t f r := by
    ext r; rw [symPow_def]
  rw [hfun]
  exact stIntegral_symPowAt_mul_stDeriv hne 0 f a b

/-- Term-by-term interchange for `stIntegralFromZero` of a deformed composition times
$\mathbf{D}_{s,t} f$. -/
theorem stIntegralFromZero_stCompAt_mul_stDeriv (s t η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (c : ℂ)
    (hsum : Summable fun p : ℕ × ℕ ↦
      LucasSequence.fibRatio s t ^ p.1 *
        (u ^ (p.2.choose 2) * g p.2 / stFact s t p.2 *
          (symPowAt s t η f p.2 (c * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t) *
            stDeriv s t f (c * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t)))) :
    stIntegralFromZero s t (fun r ↦ stCompAt s t η u g f r * stDeriv s t f r) c =
      ∑' m : ℕ, u ^ (m.choose 2) * g m / stFact s t m *
        stIntegralFromZero s t (fun r ↦ symPowAt s t η f m r * stDeriv s t f r) c := by
  rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def]
  have hinner : ∀ k : ℕ,
      LucasSequence.fibRatio s t ^ k *
          (stCompAt s t η u g f (c * LucasSequence.fibRatio s t ^ k /
              LucasSequence.fibConst s t) *
            stDeriv s t f (c * LucasSequence.fibRatio s t ^ k / LucasSequence.fibConst s t)) =
        ∑' m : ℕ, LucasSequence.fibRatio s t ^ k *
          (u ^ (m.choose 2) * g m / stFact s t m *
            (symPowAt s t η f m (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t) *
              stDeriv s t f (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t))) := by
    intro k
    rw [stCompAt_def, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    ring
  simp_rw [hinner]
  rw [hsum.prod_symm.tsum_comm, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def, ← tsum_mul_left]
  have hpull : ∀ k : ℕ,
      LucasSequence.fibRatio s t ^ k *
          (u ^ (m.choose 2) * g m / stFact s t m *
            (symPowAt s t η f m (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t) *
              stDeriv s t f (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t))) =
        (u ^ (m.choose 2) * g m / stFact s t m) *
          (LucasSequence.fibRatio s t ^ k *
            (symPowAt s t η f m (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t) *
              stDeriv s t f (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t))) := fun k ↦ by ring
  simp_rw [hpull, tsum_mul_left]
  ring

/-- Theorem 2, Part 2 (series $(s,t)$-substitution formula):
$\int_a^b g[f(x), u] (\mathbf{D}_{s,t} f)(x)\,d_{s,t}x = \sqint_{f(a)}^{f(b)} g(x, u)\,d_{s,t}x$. -/
theorem stIntegral_stCompAt_mul_stDeriv {s t : ℂ} (hne : ∀ m : ℕ, stNum s t (m + 1) ≠ 0)
    (η u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (a b : ℂ)
    (hsa : Summable fun p : ℕ × ℕ ↦
      LucasSequence.fibRatio s t ^ p.1 *
        (u ^ (p.2.choose 2) * g p.2 / stFact s t p.2 *
          (symPowAt s t η f p.2 (a * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t) *
            stDeriv s t f (a * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t))))
    (hsb : Summable fun p : ℕ × ℕ ↦
      LucasSequence.fibRatio s t ^ p.1 *
        (u ^ (p.2.choose 2) * g p.2 / stFact s t p.2 *
          (symPowAt s t η f p.2 (b * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t) *
            stDeriv s t f (b * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t)))) :
    stIntegral s t (fun r ↦ stCompAt s t η u g f r * stDeriv s t f r) a b =
      stSubstSeries s t η u g f a b := by
  have houter : ∀ (c : ℂ),
      (Summable fun p : ℕ × ℕ ↦
        LucasSequence.fibRatio s t ^ p.1 *
          (u ^ (p.2.choose 2) * g p.2 / stFact s t p.2 *
            (symPowAt s t η f p.2 (c * LucasSequence.fibRatio s t ^ p.1 /
                LucasSequence.fibConst s t) *
              stDeriv s t f (c * LucasSequence.fibRatio s t ^ p.1 /
                LucasSequence.fibConst s t)))) →
      Summable fun m : ℕ ↦
        u ^ (m.choose 2) * g m / stFact s t m *
          stIntegralFromZero s t (fun r ↦ symPowAt s t η f m r * stDeriv s t f r) c := by
    intro c hc
    have hfib : Summable fun m : ℕ ↦
        ∑' k : ℕ, LucasSequence.fibRatio s t ^ k *
          (u ^ (m.choose 2) * g m / stFact s t m *
            (symPowAt s t η f m (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t) *
              stDeriv s t f (c * LucasSequence.fibRatio s t ^ k /
                LucasSequence.fibConst s t))) :=
      hc.prod_symm.prod
    refine (hfib.mul_left ((1 - LucasSequence.fibRatio s t) * c)).congr fun m ↦ ?_
    rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def]
    have hpull : ∀ k : ℕ,
        LucasSequence.fibRatio s t ^ k *
            (u ^ (m.choose 2) * g m / stFact s t m *
              (symPowAt s t η f m (c * LucasSequence.fibRatio s t ^ k /
                  LucasSequence.fibConst s t) *
                stDeriv s t f (c * LucasSequence.fibRatio s t ^ k /
                  LucasSequence.fibConst s t))) =
          (u ^ (m.choose 2) * g m / stFact s t m) *
            (LucasSequence.fibRatio s t ^ k *
              (symPowAt s t η f m (c * LucasSequence.fibRatio s t ^ k /
                  LucasSequence.fibConst s t) *
                stDeriv s t f (c * LucasSequence.fibRatio s t ^ k /
                  LucasSequence.fibConst s t))) := fun k ↦ by ring
    simp_rw [hpull, tsum_mul_left]
    ring
  rw [stIntegral_def, stIntegralFromZero_stCompAt_mul_stDeriv s t η u g f b hsb,
    stIntegralFromZero_stCompAt_mul_stDeriv s t η u g f a hsa,
    ← (houter b hsb).tsum_sub (houter a hsa), stSubstSeries_def]
  refine tsum_congr fun m ↦ ?_
  rw [← mul_sub, ← stIntegral_def, stIntegral_symPowAt_mul_stDeriv (hne m) η f a b]

/-- Theorem 2, Part 2 specialized to $0$-anchored $u$-deformed compositions. -/
theorem stIntegral_stComp_mul_stDeriv {s t : ℂ} (hne : ∀ m : ℕ, stNum s t (m + 1) ≠ 0)
    (u : ℂ) (g : ℕ → ℂ) (f : ℂ → ℂ) (a b : ℂ)
    (hsa : Summable fun p : ℕ × ℕ ↦
      LucasSequence.fibRatio s t ^ p.1 *
        (u ^ (p.2.choose 2) * g p.2 / stFact s t p.2 *
          (symPow s t f p.2 (a * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t) *
            stDeriv s t f (a * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t))))
    (hsb : Summable fun p : ℕ × ℕ ↦
      LucasSequence.fibRatio s t ^ p.1 *
        (u ^ (p.2.choose 2) * g p.2 / stFact s t p.2 *
          (symPow s t f p.2 (b * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t) *
            stDeriv s t f (b * LucasSequence.fibRatio s t ^ p.1 /
              LucasSequence.fibConst s t)))) :
    stIntegral s t (fun r ↦ stComp s t u g f r * stDeriv s t f r) a b =
      stSubstSeries s t 0 u g f a b := by
  have hfun : (fun r ↦ stComp s t u g f r * stDeriv s t f r) =
      fun r ↦ stCompAt s t 0 u g f r * stDeriv s t f r := by
    ext r; rw [stComp_def]
  rw [hfun]
  exact stIntegral_stCompAt_mul_stDeriv hne 0 u g f a b
    (hsa.congr fun p ↦ by rw [symPow_def])
    (hsb.congr fun p ↦ by rw [symPow_def])

/-! ### Example 1: Integration of $r^{n-1} \exp_{s,t}[u r^n, u]$ -/

private lemma stNum_norm_ge {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖LucasSequence.fibConst s t‖ ^ (m - 1) *
        ((1 - ‖LucasSequence.fibRatio s t‖) / ‖1 - LucasSequence.fibRatio s t‖) ≤
      ‖stNum s t m‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  rw [stNum_succ_eq_pow_mul_qInt hφ hdisc k, QCalculus.qInt_eq_one_sub_pow_div hq1,
    norm_mul, norm_pow, norm_div, Nat.succ_sub_one]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) k)
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hpow : ‖LucasSequence.fibRatio s t‖ ^ (k + 1) ≤ ‖LucasSequence.fibRatio s t‖ := by
    calc ‖LucasSequence.fibRatio s t‖ ^ (k + 1)
        = ‖LucasSequence.fibRatio s t‖ ^ k * ‖LucasSequence.fibRatio s t‖ := pow_succ _ _
      _ ≤ 1 * ‖LucasSequence.fibRatio s t‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
      _ = ‖LucasSequence.fibRatio s t‖ := one_mul _
  have htri : 1 - ‖LucasSequence.fibRatio s t ^ (k + 1)‖ ≤
      ‖1 - LucasSequence.fibRatio s t ^ (k + 1)‖ := by
    simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (LucasSequence.fibRatio s t ^ (k + 1))
  rw [norm_pow] at htri
  linarith

private lemma summable_pow_choose_two_mul_pow {ρ M : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM0 : 0 ≤ M) : Summable fun k : ℕ ↦ ρ ^ (k.choose 2) * M ^ k := by
  by_cases hρz : ρ = 0
  · subst hρz
    refine summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by
      have : ¬ k < 2 := Finset.mem_range.not.mp hk
      omega
    have hpos : 0 < k.choose 2 := Nat.choose_pos hk2
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hpos)]
  · have htend : Tendsto (fun K : ℕ ↦ ρ ^ K * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const M
    rw [zero_mul] at htend
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * K + 1)] with k hk
    have hnonneg : 0 ≤ ρ ^ (k.choose 2) * M ^ k :=
      mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hM0 _)
    rw [Real.norm_of_nonneg hnonneg]
    have hch : K * k ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : 2 * (K * k) ≤ k * (k - 1) := by
        have h2K : 2 * K ≤ k - 1 := by omega
        calc 2 * (K * k) = k * (2 * K) := by ring
          _ ≤ k * (k - 1) := Nat.mul_le_mul_left k h2K
      omega
    have hpow_le : ρ ^ (k.choose 2) ≤ (ρ ^ K) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hρ0 hρ1.le hch
    calc ρ ^ (k.choose 2) * M ^ k
        ≤ (ρ ^ K) ^ k * M ^ k := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hM0 k)
      _ = (ρ ^ K * M) ^ k := (mul_pow _ _ k).symm
      _ ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hρ0 K) hM0) hK.le k

private lemma sum_pred_mul_eq (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range k, ((j + 1) * n - 1) = n * k.choose 2 + (n - 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ k 1, Nat.choose_one_right]
    have hpos : 1 ≤ (k + 1) * n := Nat.mul_pos (Nat.succ_pos k) hn
    zify [hn, hpos]
    ring

private lemma stExpCompAt_pow_term_norm_le {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (r : ℂ) :
    ‖u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k r / stFact s t k‖ ≤
      (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) *
        (‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
            (1 - ‖LucasSequence.fibRatio s t‖)) *
          ‖r‖ ^ n / ‖LucasSequence.fibConst s t‖ ^ (n - 1)) ^ k := by
  have hfact : stFact s t k ≠ 0 := stFact_ne_zero_of_norm_lt_one hφ hdisc hq k
  rw [← symPow_def, symPow_pow hφ hdisc hq hn k r]
  have hsimp : u ^ (k.choose 2) *
        ((stFact s t k * stNum s t n ^ k /
            ∏ j ∈ Finset.range k, stNum s t ((j + 1) * n)) * r ^ (k * n)) /
        stFact s t k =
      u ^ (k.choose 2) * stNum s t n ^ k * r ^ (k * n) /
        ∏ j ∈ Finset.range k, stNum s t ((j + 1) * n) := by
    field_simp [hfact]
  rw [hsimp, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_prod]
  set C : ℝ := ‖1 - LucasSequence.fibRatio s t‖ / (1 - ‖LucasSequence.fibRatio s t‖)
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  have hCpos : 0 < C :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq1.symm)) (sub_pos.mpr hq)
  have hφpos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
  have hprod_ge : ‖LucasSequence.fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k ≤
      ∏ j ∈ Finset.range k, ‖stNum s t ((j + 1) * n)‖ := by
    have hprod_eq : ∏ j ∈ Finset.range k,
        (‖LucasSequence.fibConst s t‖ ^ ((j + 1) * n - 1) * C⁻¹) =
        ‖LucasSequence.fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_pred_mul_eq n k hn,
        Finset.prod_const, Finset.card_range]
    rw [← hprod_eq]
    refine Finset.prod_le_prod₀
      (fun j _ ↦ mul_nonneg (pow_nonneg hφpos.le _) (inv_nonneg.mpr hCpos.le))
      (fun j _ ↦ ?_)
    have hge := stNum_norm_ge hφ hdisc hq (Nat.mul_pos (Nat.succ_pos j) hn)
    have hCinv : C⁻¹ = (1 - ‖LucasSequence.fibRatio s t‖) / ‖1 - LucasSequence.fibRatio s t‖ := by
      simp [C]
    simpa [hCinv] using hge
  have hden_pos : 0 < ‖LucasSequence.fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k :=
    mul_pos (pow_pos hφpos _) (pow_pos (inv_pos.mpr hCpos) _)
  calc ‖u‖ ^ (k.choose 2) * ‖stNum s t n‖ ^ k * ‖r‖ ^ (k * n) /
        ∏ j ∈ Finset.range k, ‖stNum s t ((j + 1) * n)‖
      ≤ ‖u‖ ^ (k.choose 2) * ‖stNum s t n‖ ^ k * ‖r‖ ^ (k * n) /
          (‖LucasSequence.fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hprod_ge
    _ = (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) *
          (‖stNum s t n‖ * C * ‖r‖ ^ n / ‖LucasSequence.fibConst s t‖ ^ (n - 1)) ^ k := by
        rw [div_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add,
          inv_pow, mul_comm k n]
        field_simp [hφpos.ne', hCpos.ne']

private lemma stExpCompAt_mul_pow_term_norm_le {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {r : ℂ} (hr : ‖r‖ ≤ R) (k : ℕ) :
    ‖u ^ k * (u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k r / stFact s t k)‖ ≤
      (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) *
        (‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
            (1 - ‖LucasSequence.fibRatio s t‖)) * (‖u‖ * R ^ n) /
          ‖LucasSequence.fibConst s t‖ ^ (n - 1)) ^ k := by
  have hφpos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
  have h1q : 0 < 1 - ‖LucasSequence.fibRatio s t‖ := sub_pos.mpr hq
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left
    (stExpCompAt_pow_term_norm_le hφ hdisc hq hn k r) (pow_nonneg (norm_nonneg u) k)).trans ?_
  have hcombine :
      ‖u‖ ^ k * ((‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) *
        (‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
            (1 - ‖LucasSequence.fibRatio s t‖)) *
          ‖r‖ ^ n / ‖LucasSequence.fibConst s t‖ ^ (n - 1)) ^ k) =
      (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) *
        (‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
            (1 - ‖LucasSequence.fibRatio s t‖)) * (‖u‖ * ‖r‖ ^ n) /
          ‖LucasSequence.fibConst s t‖ ^ (n - 1)) ^ k := by
    rw [← mul_assoc, mul_comm (‖u‖ ^ k), mul_assoc, ← mul_pow]
    congr 1; congr 1; ring
  rw [hcombine]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hφpos.le _)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg r) hr n) (norm_nonneg u))
    (by positivity)

private lemma summable_stExpCompAt_pow {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖ ^ n) (r : ℂ) :
    Summable fun k : ℕ ↦
      u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k r / stFact s t k := by
  have hφpos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
  have hρ0 : 0 ≤ ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n := by positivity
  have hρ1 : ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n < 1 :=
    (div_lt_one (pow_pos hφpos n)).mpr hu
  have h1q : 0 < 1 - ‖LucasSequence.fibRatio s t‖ := sub_pos.mpr hq
  exact Summable.of_norm_bounded
    (summable_pow_choose_two_mul_pow hρ0 hρ1 (by positivity))
    (fun k ↦ stExpCompAt_pow_term_norm_le hφ hdisc hq hn k r)

private lemma continuousAt_stExpCompAt_pow_zero {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖ ^ n) :
    ContinuousAt (stExpCompAt s t 0 u (fun w ↦ w ^ n)) 0 := by
  have hφpos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
  have hρ0 : 0 ≤ ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n := by positivity
  have hρ1 : ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n < 1 :=
    (div_lt_one (pow_pos hφpos n)).mpr hu
  have h1q : 0 < 1 - ‖LucasSequence.fibRatio s t‖ := sub_pos.mpr hq
  set M : ℝ := ‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
      (1 - ‖LucasSequence.fibRatio s t‖)) * 1 ^ n / ‖LucasSequence.fibConst s t‖ ^ (n - 1)
  have hM0 : 0 ≤ M := by positivity
  have hcont : ContinuousOn (stExpCompAt s t 0 u (fun w ↦ w ^ n)) (Metric.closedBall 0 1) := by
    have hfun : stExpCompAt s t 0 u (fun w ↦ w ^ n) =
        fun r ↦ ∑' k : ℕ,
          u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k r / stFact s t k := by
      ext r
      rw [stExpCompAt_def, stCompAt_def]
      exact tsum_congr fun k ↦ by ring
    rw [hfun]
    refine continuousOn_tsum (fun k ↦ ?_)
      (summable_pow_choose_two_mul_pow hρ0 hρ1 hM0) fun k r hr ↦ ?_
    · have hterm :
          (fun r ↦ u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k r / stFact s t k) =
          fun r ↦ (u ^ (k.choose 2) * (stFact s t k * stNum s t n ^ k /
            ∏ j ∈ Finset.range k, stNum s t ((j + 1) * n)) / stFact s t k) * r ^ (k * n) := by
        ext r; rw [← symPow_def, symPow_pow hφ hdisc hq hn k r]; ring
      rw [hterm]
      exact (continuous_const.mul (continuous_pow (k * n))).continuousOn
    · have hr1 : ‖r‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hr
      refine (stExpCompAt_pow_term_norm_le hφ hdisc hq hn k r).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (pow_nonneg hρ0 _)
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hφpos.le _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg r) hr1 n) (by positivity)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)

/-- Evaluation of the substitution series for $\exp_{s,t}(u r, u)$ along $r \mapsto r^n$:
$\sqint_0^{x^n} \exp_{s,t}(u r, u)\,d_{s,t}r = \exp_{s,t}[x^n, u] - 1$ (Example 1). -/
theorem stSubstSeries_exp_pow_eq {s t : ℂ} (hne : ∀ k : ℕ, stNum s t (k + 1) ≠ 0)
    (u : ℂ) (n : ℕ) (x : ℂ)
    (hs : Summable fun k : ℕ ↦
      u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k x / stFact s t k) :
    stSubstSeries s t 0 u (fun k ↦ u ^ k) (fun w ↦ w ^ n) 0 x =
      stExpCompAt s t 0 u (fun w ↦ w ^ n) x - 1 := by
  have hterm : ∀ k : ℕ,
      u ^ (k.choose 2) * u ^ k / stFact s t k *
          stSubstMono s t 0 (fun w ↦ w ^ n) 0 x k =
        u ^ ((k + 1).choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) (k + 1) x /
          stFact s t (k + 1) := by
    intro k
    rw [stSubstMono_def, symPowAt_self, sub_zero, stFact_succ,
      Nat.choose_succ_succ k 1, Nat.choose_one_right, pow_add]
    have hne_k : stNum s t (k + 1) ≠ 0 := hne k
    field_simp [hne_k]
  rw [stSubstSeries_def]
  simp_rw [hterm]
  have hexp : stExpCompAt s t 0 u (fun w ↦ w ^ n) x =
      ∑' k : ℕ, u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k x / stFact s t k := by
    rw [stExpCompAt_def, stCompAt_def]
    exact tsum_congr fun k ↦ by ring
  rw [hexp, hs.tsum_eq_zero_add]
  simp

/-- Example 1 (chain-rule and FTC derivation):
$\{n\}_{s,t} \int_0^x r^{n-1} \exp_{s,t}[u r^n, u]\,d_{s,t}r = \exp_{s,t}[x^n, u] - 1$. -/
theorem example1_ftc {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hq0 : LucasSequence.fibRatio s t ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖ ^ n) (x : ℂ) :
    stNum s t n *
        stIntegral s t (fun r ↦ r ^ (n - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r) 0 x =
      stExpCompAt s t 0 u (fun w ↦ w ^ n) x - 1 := by
  have hne : ∀ k : ℕ, stNum s t (k + 1) ≠ 0 :=
    fun k ↦ stNum_succ_ne_zero_of_norm_lt_one hφ hdisc hq k
  have hjack : ∀ (r : ℂ) (k : ℕ), Summable fun j : ℕ ↦
      LucasSequence.fibRatio s t ^ j *
        (symPowAt s t 0 (fun w ↦ w ^ n) k (r * LucasSequence.fibRatio s t ^ j) *
          stDeriv s t (fun w ↦ w ^ n) (r * LucasSequence.fibRatio s t ^ j)) := by
    intro r k
    set c : ℂ := (stFact s t k * stNum s t n ^ k /
        ∏ j ∈ Finset.range k, stNum s t ((j + 1) * n)) * stNum s t n *
      r ^ (k * n + (n - 1))
    have hnorm : ‖LucasSequence.fibRatio s t ^ ((k + 1) * n)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq
        (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.succ_pos k) hn))
    refine ((summable_geometric_of_norm_lt_one hnorm).mul_left c).congr fun j ↦ ?_
    rw [← symPow_def, symPow_pow hφ hdisc hq hn k, stDeriv_pow hφ hdisc n, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul]
    have hexp : j + (j * (k * n) + j * (n - 1)) = (k + 1) * n * j := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      nlinarith
    calc c * LucasSequence.fibRatio s t ^ ((k + 1) * n * j)
        = c * LucasSequence.fibRatio s t ^ (j + (j * (k * n) + j * (n - 1))) := by rw [hexp]
      _ = LucasSequence.fibRatio s t ^ j *
            ((stFact s t k * stNum s t n ^ k /
                ∏ i ∈ Finset.range k, stNum s t ((i + 1) * n)) *
              (r ^ (k * n) * LucasSequence.fibRatio s t ^ (j * (k * n))) *
              (stNum s t n * (r ^ (n - 1) * LucasSequence.fibRatio s t ^ (j * (n - 1))))) := by
          simp only [c, pow_add]; ring
  have hpoint : ∀ r ≠ 0,
      stDeriv s t (stExpCompAt s t 0 u (fun w ↦ w ^ n)) r =
        stNum s t n * (r ^ (n - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r) := by
    intro r hr
    rw [stDeriv_stExpCompAt hφ hdisc hq0 hne 0 u (fun w ↦ w ^ n) hr
      (summable_stExpCompAt_pow hφ hdisc hq hn hu _)
      (summable_stExpCompAt_pow hφ hdisc hq hn hu _) (hjack r),
      stDeriv_pow hφ hdisc n r]
    ring
  have hint_eq :
      stNum s t n *
          stIntegral s t (fun r ↦ r ^ (n - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r) 0 x =
        stIntegral s t (stDeriv s t (stExpCompAt s t 0 u (fun w ↦ w ^ n))) 0 x := by
    rw [← stIntegral_const_mul]
    exact stIntegral_congr_ne_zero hφ hq0 (fun r hr ↦ (hpoint r hr).symm) 0 x
  rw [hint_eq, stIntegral_zero_left]
  have hftc_sum : Summable fun j : ℕ ↦
      LucasSequence.fibRatio s t ^ j *
        stDeriv s t (stExpCompAt s t 0 u (fun w ↦ w ^ n))
          (x * LucasSequence.fibRatio s t ^ j / LucasSequence.fibConst s t) := by
    by_cases hx : x = 0
    · subst hx
      simpa using (summable_geometric_of_norm_lt_one hq).mul_right
        (stDeriv s t (stExpCompAt s t 0 u (fun w ↦ w ^ n)) 0)
    · have hφpos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
      have h1q : 0 < 1 - ‖LucasSequence.fibRatio s t‖ := sub_pos.mpr hq
      have hρ0 : 0 ≤ ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n := by positivity
      have hρ1 : ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n < 1 :=
        (div_lt_one (pow_pos hφpos n)).mpr hu
      set R : ℝ := ‖x / LucasSequence.fibConst s t‖
      set M : ℝ := ‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
          (1 - ‖LucasSequence.fibRatio s t‖)) * (‖u‖ * R ^ n) /
        ‖LucasSequence.fibConst s t‖ ^ (n - 1)
      have hsumM : Summable fun k : ℕ ↦
          (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) * M ^ k :=
        summable_pow_choose_two_mul_pow hρ0 hρ1 (by positivity)
      set B : ℝ := ‖stNum s t n‖ * R ^ (n - 1) *
        ∑' k : ℕ, (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) * M ^ k
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right B) fun j ↦ ?_
      set rj : ℂ := x * LucasSequence.fibRatio s t ^ j / LucasSequence.fibConst s t
      have hrne : rj ≠ 0 := div_ne_zero (mul_ne_zero hx (pow_ne_zero j hq0)) hφ
      have hrle : ‖rj‖ ≤ R := by
        simp only [rj, R]
        rw [mul_div_right_comm, norm_mul, norm_pow]
        calc ‖x / LucasSequence.fibConst s t‖ * ‖LucasSequence.fibRatio s t‖ ^ j
            ≤ ‖x / LucasSequence.fibConst s t‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
          _ = ‖x / LucasSequence.fibConst s t‖ := mul_one _
      have hterm_le : ∀ k : ℕ,
          ‖u ^ (k.choose 2) * 1 * symPowAt s t 0 (fun w ↦ u * w ^ n) k rj / stFact s t k‖ ≤
            (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) * M ^ k := by
        intro k
        rw [symPowAt_const_mul hφ hq0]
        have hrew : u ^ (k.choose 2) * 1 * (u ^ k * symPowAt s t 0 (fun w ↦ w ^ n) k rj) /
              stFact s t k =
            u ^ k * (u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k rj / stFact s t k) := by
          ring
        rw [hrew]
        exact stExpCompAt_mul_pow_term_norm_le hφ hdisc hq hn hrle k
      have hnorm_sum : Summable fun k : ℕ ↦
          ‖u ^ (k.choose 2) * 1 * symPowAt s t 0 (fun w ↦ u * w ^ n) k rj / stFact s t k‖ :=
        Summable.of_norm_bounded hsumM fun k ↦ by rw [norm_norm]; exact hterm_le k
      have hexp_le : ‖stExpCompAt s t 0 u (fun w ↦ u * w ^ n) rj‖ ≤
          ∑' k : ℕ, (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) * M ^ k := by
        rw [stExpCompAt_def, stCompAt_def]
        exact (norm_tsum_le_tsum_norm hnorm_sum).trans
          (Summable.tsum_le_tsum hterm_le hnorm_sum hsumM)
      rw [hpoint rj hrne, norm_mul, norm_pow, norm_mul, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) j)
      calc ‖stNum s t n‖ * (‖rj‖ ^ (n - 1) * ‖stExpCompAt s t 0 u (fun w ↦ u * w ^ n) rj‖)
          ≤ ‖stNum s t n‖ * (R ^ (n - 1) *
              ∑' k : ℕ, (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) * M ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hrle _) hexp_le
                (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
              (norm_nonneg _)
        _ = B := by simp only [B]; ring
  rw [stIntegralFromZero_stDeriv hφ hq (continuousAt_stExpCompAt_pow_zero hφ hdisc hq hn hu)
    x hftc_sum, stExpCompAt_self]

/-- Example 1 (substitution-formula derivation):
$\{n\}_{s,t} \int_0^x r^{n-1} \exp_{s,t}[u r^n, u]\,d_{s,t}r =
\sqint_0^{x^n} \exp_{s,t}(u r, u)\,d_{s,t}r = \exp_{s,t}[x^n, u] - 1$. -/
theorem example1_subst {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hq0 : LucasSequence.fibRatio s t ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖ ^ n) (x : ℂ) :
    stNum s t n *
        stIntegral s t (fun r ↦ r ^ (n - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r) 0 x =
      stSubstSeries s t 0 u (fun k ↦ u ^ k) (fun w ↦ w ^ n) 0 x ∧
      stSubstSeries s t 0 u (fun k ↦ u ^ k) (fun w ↦ w ^ n) 0 x =
        stExpCompAt s t 0 u (fun w ↦ w ^ n) x - 1 := by
  have hne : ∀ k : ℕ, stNum s t (k + 1) ≠ 0 :=
    fun k ↦ stNum_succ_ne_zero_of_norm_lt_one hφ hdisc hq k
  have hcomp_eq : ∀ r : ℂ,
      stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r =
        stCompAt s t 0 u (fun k ↦ u ^ k) (fun w ↦ w ^ n) r := by
    intro r
    rw [stExpCompAt_def, stCompAt_def, stCompAt_def]
    refine tsum_congr fun k ↦ ?_
    rw [symPowAt_const_mul hφ hq0]
    ring
  have hfubini : ∀ c : ℂ, Summable fun p : ℕ × ℕ ↦
      LucasSequence.fibRatio s t ^ p.1 *
        (u ^ (p.2.choose 2) * u ^ p.2 / stFact s t p.2 *
          (symPowAt s t 0 (fun w ↦ w ^ n) p.2
              (c * LucasSequence.fibRatio s t ^ p.1 / LucasSequence.fibConst s t) *
            stDeriv s t (fun w ↦ w ^ n)
              (c * LucasSequence.fibRatio s t ^ p.1 / LucasSequence.fibConst s t))) := by
    intro c
    have hφpos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
    have h1q : 0 < 1 - ‖LucasSequence.fibRatio s t‖ := sub_pos.mpr hq
    have hρ0 : 0 ≤ ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n := by positivity
    have hρ1 : ‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n < 1 :=
      (div_lt_one (pow_pos hφpos n)).mpr hu
    set R : ℝ := ‖c / LucasSequence.fibConst s t‖
    set M : ℝ := ‖stNum s t n‖ * (‖1 - LucasSequence.fibRatio s t‖ /
        (1 - ‖LucasSequence.fibRatio s t‖)) * (‖u‖ * R ^ n) /
      ‖LucasSequence.fibConst s t‖ ^ (n - 1)
    have hS1 : Summable fun j : ℕ ↦
        (‖stNum s t n‖ * R ^ (n - 1)) * ‖LucasSequence.fibRatio s t‖ ^ j :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
    have hS2 : Summable fun k : ℕ ↦
        (‖u‖ / ‖LucasSequence.fibConst s t‖ ^ n) ^ (k.choose 2) * M ^ k :=
      summable_pow_choose_two_mul_pow hρ0 hρ1 (by positivity)
    refine Summable.of_norm_bounded (hS1.mul_of_nonneg hS2 (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)) fun p ↦ ?_
    rcases p with ⟨j, k⟩
    set rj : ℂ := c * LucasSequence.fibRatio s t ^ j / LucasSequence.fibConst s t
    have hrle : ‖rj‖ ≤ R := by
      simp only [rj, R]
      rw [mul_div_right_comm, norm_mul, norm_pow]
      calc ‖c / LucasSequence.fibConst s t‖ * ‖LucasSequence.fibRatio s t‖ ^ j
          ≤ ‖c / LucasSequence.fibConst s t‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
        _ = ‖c / LucasSequence.fibConst s t‖ := mul_one _
    dsimp only
    rw [stDeriv_pow hφ hdisc n]
    have hrearr :
        LucasSequence.fibRatio s t ^ j *
          (u ^ (k.choose 2) * u ^ k / stFact s t k *
            (symPowAt s t 0 (fun w ↦ w ^ n) k rj * (stNum s t n * rj ^ (n - 1)))) =
        (stNum s t n * rj ^ (n - 1) * LucasSequence.fibRatio s t ^ j) *
          (u ^ k * (u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k rj / stFact s t k)) := by
      ring
    rw [hrearr, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrle _) (norm_nonneg _))
        (pow_nonneg (norm_nonneg _) j))
      (stExpCompAt_mul_pow_term_norm_le hφ hdisc hq hn hrle k)
      (norm_nonneg _) (by positivity)
  refine ⟨?_, stSubstSeries_exp_pow_eq hne u n x (summable_stExpCompAt_pow hφ hdisc hq hn hu x)⟩
  rw [← stIntegral_const_mul]
  have hint :
      (fun r ↦ stNum s t n * (r ^ (n - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r)) =
        fun r ↦ stCompAt s t 0 u (fun k ↦ u ^ k) (fun w ↦ w ^ n) r *
          stDeriv s t (fun w ↦ w ^ n) r := by
    ext r
    rw [hcomp_eq r, stDeriv_pow hφ hdisc n r]
    ring
  rw [hint]
  exact stIntegral_stCompAt_mul_stDeriv hne 0 u (fun k ↦ u ^ k) (fun w ↦ w ^ n) 0 x
    (hfubini 0) (hfubini x)

end

end Papers.arxiv_2405_11332

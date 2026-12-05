module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2403_03732.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.GaussSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Necessity of Non-Diagonal Structure for Ternary Quadratic Expansion

This file formalizes the necessity counterexample from Section 1 of Nuno Arala and Sam Chow,
*Expansion properties of polynomials over finite fields* (`arXiv:2403.03732v1`), proved under
standard Lean axioms. For diagonal ternary quadratic forms
$Q(x, y, z) = a x^2 + b y^2 + c z^2$ ($a, b, c \in \mathbb{F}_p^\times$) over sufficiently large
primes $p$, the quarter-interval preimages $X = \{x \in \mathbb{F}_p : 1 \le r(a x^2) \le p/4\}$,
$Y = \{y \in \mathbb{F}_p : 1 \le r(b y^2) \le p/4\}$, and
$Z = \{z \in \mathbb{F}_p : 1 \le r(c z^2) \le p/4\}$ each have cardinality
$(1/4 + o(1)) p \ge p / 5$ by the Pólya–Vinogradov inequality, whereas $|Q(X, Y, Z)| \le 3p / 4$.

## Main declarations

* `abs_sum_quadraticChar_Icc_le`: explicit Pólya–Vinogradov bound
  $\left|\sum_{m=1}^N \chi(m)\right| \le \sqrt{p}\,(1 + \log p)$ for the quadratic character on
  `ZMod p` ($p \ne 2$ prime, $N < p$).
* `quadResQuarterSet`, `abs_card_quadResQuarterSet_sub_le`: the quarter-interval preimage
  $\{x \in \mathbb{F}_p : 1 \le r(a x^2) \le p/4\}$ and its cardinality estimate
  $\bigl||X| - p/4\bigr| \le 1 + \sqrt{p}\,(1 + \log p)$.
* `card_evalImage_diagQuad_quadResQuarterSet_le`: upper bound $|Q(X, Y, Z)| \le 3p / 4$ on the
  image of $Q(x, y, z) = a x^2 + b y^2 + c z^2$.
* `exists_prime_counterexample_notstronggen_diagQuad`: for every $K \in \mathbb{R}$, existence of
  an odd prime $p$ where every non-degenerate diagonal ternary quadratic form admits subsets
  $X, Y, Z \subseteq \mathbb{F}_p$ of size $\ge p / 5$ with $|Q(X, Y, Z)| < p - K$.

## Source correspondence

* Necessity counterexample for diagonal ternary quadratics (`main.tex`, lines 400–415, refuting
  `\label{notstronggen}`, `\label{maingen}`, and `\label{modgen}` when $Q$ has separated-variable
  form): `abs_sum_quadraticChar_Icc_le`, `quadResQuarterSet`, `abs_card_quadResQuarterSet_sub_le`,
  `card_evalImage_diagQuad_quadResQuarterSet_le`,
  `exists_prime_counterexample_notstronggen_diagQuad`.

-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial

/-! ### Pólya–Vinogradov inequality for `quadraticChar (ZMod p)` -/

section PolyaVinogradov

private noncomputable def stdZModAddChar (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero).pow_eq_one

private lemma stdZModAddChar_isPrimitive (p : ℕ) [Fact p.Prime] :
    (stdZModAddChar p).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)

private lemma stdZModAddChar_natCast (p : ℕ) [Fact p.Prime] (k : ℕ) :
    stdZModAddChar p (k : ZMod p) =
      Complex.exp (((2 * (Real.pi * k / p) : ℝ) : ℂ) * Complex.I) := by
  have h : stdZModAddChar p (k : ZMod p) =
      (Complex.exp (2 * Real.pi * Complex.I / p)) ^ k :=
    AddChar.zmodChar_apply' _ k
  rw [h, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private noncomputable def quadMulCharC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma quadMulCharC_apply (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    quadMulCharC p x = (quadraticChar (ZMod p) x : ℂ) := rfl

private lemma norm_quadMulCharC_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    ‖quadMulCharC p x‖ = 1 := by
  rw [quadMulCharC_apply]
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

private lemma norm_gaussSum_quadMulCharC {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ‖gaussSum (quadMulCharC p) (stdZModAddChar p)‖ = Real.sqrt (p : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hχ₁ : quadMulCharC p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hχ₂ : (quadMulCharC p).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hsq := gaussSum_sq hχ₁ hχ₂ (stdZModAddChar_isPrimitive p)
  have hneg1 : (-1 : ZMod p) ≠ 0 := by
    let inst : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact neg_ne_zero.mpr one_ne_zero
  have hnorm_sq : ‖gaussSum (quadMulCharC p) (stdZModAddChar p)‖ ^ 2 = (p : ℝ) := by
    have h1 := congrArg norm hsq
    rw [norm_pow, norm_mul, norm_quadMulCharC_of_ne_zero hneg1, one_mul, ZMod.card,
      Complex.norm_natCast] at h1
    exact h1
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]

private lemma mul_gaussSum_quadMulCharC_eq_sum {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ≠ 0) :
    quadMulCharC p x * gaussSum (quadMulCharC p) (stdZModAddChar p) =
      ∑ k : ZMod p, quadMulCharC p k * stdZModAddChar p (k * x) := by
  have hinv : (quadMulCharC p)⁻¹ = quadMulCharC p :=
    ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv
  have hshift := gaussSum_mulShift_eq (quadMulCharC p) (stdZModAddChar p) (Units.mk0 x hx)
  rw [hinv, Units.val_mk0] at hshift
  rw [← hshift]
  change ∑ k : ZMod p, quadMulCharC p k * (stdZModAddChar p).mulShift x k = _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddChar.mulShift_apply, mul_comm x k]

private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have hexp : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * ((2 : ℂ) * (Real.sin θ : ℂ) * Complex.I) := by
    have h1 : (((2 * θ : ℝ) : ℂ) * Complex.I) =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have h0 : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [h1, Complex.exp_add, h2, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma natCast_zmod_ne_zero {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := fun h0 ↦ by
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hkp, ZMod.val_zero] at hv
  omega

private lemma norm_geom_sum_stdZModAddChar_le {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (N : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p (k : ZMod p)) ^ m‖ ≤
      (Real.sin (Real.pi * k / p))⁻¹ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hkp_lt : k < p := by omega
  have hk_ne : (k : ZMod p) ≠ 0 := natCast_zmod_ne_zero hk1 hkp_lt
  set w : ℂ := stdZModAddChar p (k : ZMod p)
  have hw_ne_one : w ≠ 1 := fun hw1 ↦
    hk_ne (((stdZModAddChar_isPrimitive p).zmod_char_eq_one_iff p (k : ZMod p)).mp hw1)
  set θ : ℝ := Real.pi * k / p
  have hw_eq : w = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := stdZModAddChar_natCast p k
  have hw_norm : ‖w‖ = 1 := by rw [hw_eq]; exact Complex.norm_exp_ofReal_mul_I (2 * θ)
  have hθ_pos : 0 < θ :=
    div_pos (mul_pos Real.pi_pos (by exact_mod_cast hk1)) (by exact_mod_cast hp_pos)
  have hθ_lt : θ < Real.pi := by
    have hp_rpos : (0 : ℝ) < p := by exact_mod_cast hp_pos
    have hkp_r : (k : ℝ) < p := by exact_mod_cast hkp_lt
    rw [div_lt_iff₀ hp_rpos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hdenom : ‖w - 1‖ = 2 * Real.sin θ := by
    rw [hw_eq, norm_exp_two_mul_I_sub_one, abs_of_pos hsin_pos]
  have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum : ∑ m ∈ Finset.Icc 1 N, w ^ m = (w ^ (N + 1) - w ^ 1) / (w - 1) := by
    rw [hIco, geom_sum_Ico hw_ne_one (by omega)]
  have hnum : ‖w ^ (N + 1) - w ^ 1‖ ≤ 2 := by
    calc
      ‖w ^ (N + 1) - w ^ 1‖ ≤ ‖w ^ (N + 1)‖ + ‖w ^ 1‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_pow, hw_norm, one_pow, one_pow]
      _ = 2 := by norm_num
  rw [hsum, norm_div, hdenom]
  calc
    ‖w ^ (N + 1) - w ^ 1‖ / (2 * Real.sin θ) ≤ 2 / (2 * Real.sin θ) := by gcongr
    _ = (Real.sin θ)⁻¹ := by field_simp

private lemma sum_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  have hbij : ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) =
      ∑ j ∈ Finset.range M, (1 / ((j + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 2; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  rw [hbij, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.cast_one, div_one]
  have hstep : ∀ j ∈ Finset.range m,
      (1 / ((j + 1 + 1 : ℕ) : ℝ)) ≤
        Real.log ((j + 1 + 1 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := by
    intro j _
    set a : ℝ := ((j + 1 : ℕ) : ℝ)
    set b : ℝ := ((j + 1 + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : b = a + 1 := by simp [a, b]
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [inv_div, Real.log_div hb.ne' ha.ne'] at hlog
    have h1 : 1 - a / b = 1 / b := by rw [hab]; field_simp; ring
    linarith
  calc
    (∑ j ∈ Finset.range m, 1 / ((j + 1 + 1 : ℕ) : ℝ)) + 1
        ≤ (∑ j ∈ Finset.range m,
            (Real.log ((j + 1 + 1 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ))) + 1 := by
          gcongr with j hj; exact hstep j hj
    _ = (Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((0 + 1 : ℕ) : ℝ)) + 1 := by
          rw [Finset.sum_range_sub (fun j ↦ Real.log ((j + 1 : ℕ) : ℝ)) m]
    _ = 1 + Real.log ((m + 1 : ℕ) : ℝ) := by simp [add_comm]

private lemma sum_inv_sin_Icc_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * k / p))⁻¹ ≤
      (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp
  have hp3 : 3 ≤ p := by have h2 := hp_prime.two_le; omega
  set M : ℕ := p / 2
  have hM1 : 1 ≤ M := by omega
  have hpM : p = 2 * M + 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hp1 : p - 1 = 2 * M := by omega
  have hsplit : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
  have hsymm : ∑ k ∈ Finset.Icc (M + 1) (2 * M), (Real.sin (Real.pi * k / p))⁻¹ =
      ∑ j ∈ Finset.Icc 1 M, (Real.sin (Real.pi * j / p))⁻¹ := by
    refine Finset.sum_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hkp : k ≤ p := by omega
      have hp_rpos : (p : ℝ) ≠ 0 := by positivity
      have harg : Real.pi * ((p - k : ℕ) : ℝ) / p = Real.pi - Real.pi * k / p := by
        rw [Nat.cast_sub hkp]; field_simp
      rw [harg, Real.sin_pi_sub]
  have hhalf : ∀ k ∈ Finset.Icc 1 M,
      (Real.sin (Real.pi * k / p))⁻¹ ≤ (p : ℝ) / (2 * k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hp_pos : (0 : ℝ) < p := by positivity
    set θ : ℝ := Real.pi * k / p
    have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg Real.pi_pos.le hk_pos.le) hp_pos.le
    have hθpi : θ ≤ Real.pi / 2 := by
      have h2k : (2 * k : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * k ≤ p)
      rw [div_le_div_iff₀ hp_pos two_pos]; nlinarith [Real.pi_pos]
    have hsin_ge := Real.mul_le_sin hθ0 hθpi
    have h2k_pos : 0 < 2 * (k : ℝ) / p := by positivity
    have hlhs : 2 / Real.pi * θ = 2 * (k : ℝ) / p := by
      simp only [θ]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    rw [hlhs] at hsin_ge
    simpa [one_div, inv_div] using inv_anti₀ h2k_pos hsin_ge
  rw [hp1, hsplit, Finset.sum_union hdisj, hsymm, ← two_mul]
  calc
    2 * ∑ k ∈ Finset.Icc 1 M, (Real.sin (Real.pi * k / p))⁻¹
        ≤ 2 * ∑ k ∈ Finset.Icc 1 M, ((p : ℝ) / (2 * k)) := by
          gcongr with k hk; exact hhalf k hk
    _ = (p : ℝ) * ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (p : ℝ) * (1 + Real.log (M : ℝ)) := by gcongr; exact sum_inv_le_one_add_log hM1
    _ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := by gcongr; omega

private lemma sum_zmod_eq_sum_Icc {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf0 : f 0 = 0) :
    ∑ x : ZMod p, f x = ∑ k ∈ Finset.Icc 1 (p - 1), f (k : ZMod p) := by
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have huniv : ∑ x : ZMod p, f x = ∑ k ∈ Finset.range p, f (k : ZMod p) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_range] at hk₁ hk₂
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [huniv, hrange, Finset.sum_insert (by simp), Nat.cast_zero, hf0, zero_add]

/-- **Pólya–Vinogradov inequality** for the quadratic character on `ZMod p`: for any odd prime `p`
and `N < p`, the partial character sum over `1, ..., N` has absolute value at most
`√p * (1 + log p)`. -/
theorem abs_sum_quadraticChar_Icc_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (N : ℕ)
    (hN : N < p) :
    |∑ m ∈ Finset.Icc 1 N, (quadraticChar (ZMod p) (m : ZMod p) : ℝ)| ≤
      Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hid : (∑ m ∈ Finset.Icc 1 N, quadMulCharC p (m : ZMod p)) *
      gaussSum (quadMulCharC p) (stdZModAddChar p) =
      ∑ k : ZMod p, quadMulCharC p k *
        ∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p k) ^ m := by
    rw [Finset.sum_mul]
    have hterm : ∀ m ∈ Finset.Icc 1 N,
        quadMulCharC p (m : ZMod p) * gaussSum (quadMulCharC p) (stdZModAddChar p) =
          ∑ k : ZMod p, quadMulCharC p k * (stdZModAddChar p k) ^ m := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [mul_gaussSum_quadMulCharC_eq_sum (natCast_zmod_ne_zero hm.1 (lt_of_le_of_lt hm.2 hN))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkm : k * (m : ZMod p) = m • k := by rw [nsmul_eq_mul, mul_comm]
      rw [hkm, AddChar.map_nsmul_eq_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hnorm_prod :
      |∑ m ∈ Finset.Icc 1 N, (quadraticChar (ZMod p) (m : ZMod p) : ℝ)| * Real.sqrt (p : ℝ) ≤
        (p : ℝ) * (1 + Real.log (p : ℝ)) := by
    have hlhs : ‖(∑ m ∈ Finset.Icc 1 N, quadMulCharC p (m : ZMod p)) *
        gaussSum (quadMulCharC p) (stdZModAddChar p)‖ =
        |∑ m ∈ Finset.Icc 1 N, (quadraticChar (ZMod p) (m : ZMod p) : ℝ)| *
          Real.sqrt (p : ℝ) := by
      rw [norm_mul, norm_gaussSum_quadMulCharC hp]
      congr 1
      have hcast : ∑ m ∈ Finset.Icc 1 N, quadMulCharC p (m : ZMod p) =
          Complex.ofReal (∑ m ∈ Finset.Icc 1 N, (quadraticChar (ZMod p) (m : ZMod p) : ℝ)) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [quadMulCharC_apply]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hlhs, hid]
    calc
      ‖∑ k : ZMod p, quadMulCharC p k * ∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p k) ^ m‖
          ≤ ∑ k : ZMod p, ‖quadMulCharC p k * ∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p k) ^ m‖ :=
            norm_sum_le _ _
      _ = ∑ k : ZMod p, ‖quadMulCharC p k‖ * ‖∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p k) ^ m‖ :=
            Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            ‖quadMulCharC p (k : ZMod p)‖ *
              ‖∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p (k : ZMod p)) ^ m‖ :=
            sum_zmod_eq_sum_Icc _ (by simp [quadMulCharC_apply])
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            ‖∑ m ∈ Finset.Icc 1 N, (stdZModAddChar p (k : ZMod p)) ^ m‖ := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [norm_quadMulCharC_of_ne_zero (natCast_zmod_ne_zero hk.1 (by omega)), one_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * k / p))⁻¹ := by
            gcongr with k hk; rw [Finset.mem_Icc] at hk
            exact norm_geom_sum_stdZModAddChar_le hk.1 hk.2 N
      _ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := sum_inv_sin_Icc_le hp
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp_pos)
  have hp_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hrhs : (p : ℝ) * (1 + Real.log (p : ℝ)) =
      (Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ) := by
    calc
      (p : ℝ) * (1 + Real.log (p : ℝ))
          = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * (1 + Real.log (p : ℝ)) := by rw [hp_sq]
      _ = (Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ) := by ring
  rw [hrhs] at hnorm_prod
  exact le_of_mul_le_mul_right hnorm_prod hsqrt_pos

end PolyaVinogradov

/-! ### Quarter-interval quadratic preimage sets -/

section QuarterSet

/-- The subset $\{x \in \mathbb{Z}/p\mathbb{Z} : 1 \le r(a x^2) \le \lfloor p/4 \rfloor\}$ where
$r(s) \in \{0, \ldots, p - 1\}$ denotes the canonical representative `s.val`. -/
def quadResQuarterSet (p : ℕ) [NeZero p] (a : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter fun x ↦ 1 ≤ (a * x ^ 2).val ∧ (a * x ^ 2).val ≤ p / 4

/-- Unfolding `quadResQuarterSet`. -/
theorem quadResQuarterSet_def (p : ℕ) [NeZero p] (a : ZMod p) :
    quadResQuarterSet p a =
      Finset.univ.filter fun x ↦ 1 ≤ (a * x ^ 2).val ∧ (a * x ^ 2).val ≤ p / 4 := by
  rfl

@[simp, grind =]
theorem mem_quadResQuarterSet_iff {p : ℕ} [NeZero p] {a x : ZMod p} :
    x ∈ quadResQuarterSet p a ↔ 1 ≤ (a * x ^ 2).val ∧ (a * x ^ 2).val ≤ p / 4 := by
  simp [quadResQuarterSet]

private lemma card_filter_mul_sq_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ZMod p} (ha : a ≠ 0)
    (y : ZMod p) :
    ((Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 = y).card : ℝ) =
      1 + (quadraticChar (ZMod p) a⁻¹ : ℝ) * (quadraticChar (ZMod p) y : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hset : (Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 = y) =
      {x : ZMod p | x ^ 2 = a⁻¹ * y}.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ ha],
      fun h ↦ by rw [h, mul_inv_cancel_left₀ ha]⟩
  have hcard_z : ((Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 = y).card : ℤ) =
      1 + quadraticChar (ZMod p) a⁻¹ * quadraticChar (ZMod p) y := by
    rw [hset, quadraticChar_card_sqrts hchar (a⁻¹ * y), map_mul, add_comm]
  exact_mod_cast hcard_z

/-- For any odd prime `p` and non-zero `a : ZMod p`, the cardinality of `quadResQuarterSet p a`
differs from `p / 4` by at most `1 + √p * (1 + log p)`. -/
theorem abs_card_quadResQuarterSet_sub_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    |((quadResQuarterSet p a).card : ℝ) - (p : ℝ) / 4| ≤
      1 + Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp4_lt : p / 4 < p := Nat.div_lt_self hp_pos (by decide)
  let S : ℕ → Finset (ZMod p) := fun m ↦
    Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 = (m : ZMod p)
  have hbiU : quadResQuarterSet p a = (Finset.Icc 1 (p / 4)).biUnion S := by
    ext x
    simp only [mem_quadResQuarterSet_iff, Finset.mem_biUnion, Finset.mem_Icc, S,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨(a * x ^ 2).val, hx, (ZMod.natCast_zmod_val _).symm⟩, ?_⟩
    rintro ⟨m, hm, hmx⟩
    have hm_lt : m < p := lt_of_le_of_lt hm.2 hp4_lt
    rw [hmx, ZMod.val_natCast_of_lt hm_lt]
    exact hm
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (p / 4) : Set ℕ) S := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hm1_lt : m₁ < p := lt_of_le_of_lt hm₁.2 hp4_lt
    have hm2_lt : m₂ < p := lt_of_le_of_lt hm₂.2 hp4_lt
    have hv := congrArg ZMod.val (hx1.symm.trans hx2)
    rw [ZMod.val_natCast_of_lt hm1_lt, ZMod.val_natCast_of_lt hm2_lt] at hv
    exact hne hv
  have hcard_sum : ((quadResQuarterSet p a).card : ℝ) =
      ((p / 4 : ℕ) : ℝ) + (quadraticChar (ZMod p) a⁻¹ : ℝ) *
        ∑ m ∈ Finset.Icc 1 (p / 4), (quadraticChar (ZMod p) (m : ZMod p) : ℝ) := by
    rw [hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hterm : ∀ m ∈ Finset.Icc 1 (p / 4),
        ((S m).card : ℝ) =
          1 + (quadraticChar (ZMod p) a⁻¹ : ℝ) * (quadraticChar (ZMod p) (m : ZMod p) : ℝ) :=
      fun m _ ↦ card_filter_mul_sq_eq hp ha (m : ZMod p)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Nat.card_Icc]
  have hfloor : |((p / 4 : ℕ) : ℝ) - (p : ℝ) / 4| ≤ 1 := by
    have h1 : (4 : ℝ) * ((p / 4 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p 4
    have h2 : (p : ℝ) < (4 : ℝ) * ((p / 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (by omega : p < 4 * (p / 4) + 4)
    rw [abs_le]
    constructor <;> linarith
  have hqa : |(quadraticChar (ZMod p) a⁻¹ : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy (inv_ne_zero ha) with h | h <;> simp [h]
  have hdiff : ((quadResQuarterSet p a).card : ℝ) - (p : ℝ) / 4 =
      (((p / 4 : ℕ) : ℝ) - (p : ℝ) / 4) +
        (quadraticChar (ZMod p) a⁻¹ : ℝ) *
          ∑ m ∈ Finset.Icc 1 (p / 4), (quadraticChar (ZMod p) (m : ZMod p) : ℝ) := by
    rw [hcard_sum]
    ring
  rw [hdiff]
  calc
    |(((p / 4 : ℕ) : ℝ) - (p : ℝ) / 4) +
        (quadraticChar (ZMod p) a⁻¹ : ℝ) *
          ∑ m ∈ Finset.Icc 1 (p / 4), (quadraticChar (ZMod p) (m : ZMod p) : ℝ)|
        ≤ |((p / 4 : ℕ) : ℝ) - (p : ℝ) / 4| +
            |(quadraticChar (ZMod p) a⁻¹ : ℝ) *
              ∑ m ∈ Finset.Icc 1 (p / 4), (quadraticChar (ZMod p) (m : ZMod p) : ℝ)| :=
          abs_add_le _ _
    _ = |((p / 4 : ℕ) : ℝ) - (p : ℝ) / 4| +
          |∑ m ∈ Finset.Icc 1 (p / 4), (quadraticChar (ZMod p) (m : ZMod p) : ℝ)| := by
          rw [abs_mul, hqa, one_mul]
    _ ≤ 1 + Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) :=
          add_le_add hfloor (abs_sum_quadraticChar_Icc_le hp (p / 4) hp4_lt)

end QuarterSet

/-! ### Image size bound and failure of strong-proportion expansion -/

section Counterexample

/-- Evaluating $Q(x, y, z) = a x^2 + b y^2 + c z^2$ on the quarter-interval preimages
`quadResQuarterSet p a`, `quadResQuarterSet p b`, and `quadResQuarterSet p c` produces at most
`3p / 4` distinct values in `ZMod p`. -/
theorem card_evalImage_diagQuad_quadResQuarterSet_le {p : ℕ} [Fact p.Prime]
    (a b c : ZMod p) :
    ((evalImage
        (C a * X (0 : Fin 3) ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2)
        ![(quadResQuarterSet p a : Set (ZMod p)),
          (quadResQuarterSet p b : Set (ZMod p)),
          (quadResQuarterSet p c : Set (ZMod p))]).ncard : ℝ) ≤
      3 * (p : ℝ) / 4 := by
  set Q : MvPolynomial (Fin 3) (ZMod p) := C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2
  set A : Fin 3 → Set (ZMod p) :=
    ![(quadResQuarterSet p a : Set (ZMod p)),
      (quadResQuarterSet p b : Set (ZMod p)),
      (quadResQuarterSet p c : Set (ZMod p))]
  let T : Finset (ZMod p) := (Finset.Icc 1 (3 * (p / 4))).image ((↑) : ℕ → ZMod p)
  have hsub : evalImage Q A ⊆ (T : Set (ZMod p)) := by
    intro y hy
    rw [mem_evalImage_iff] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hv0 : v 0 ∈ quadResQuarterSet p a := by simpa [A] using hv 0
    have hv1 : v 1 ∈ quadResQuarterSet p b := by simpa [A] using hv 1
    have hv2 : v 2 ∈ quadResQuarterSet p c := by simpa [A] using hv 2
    rw [mem_quadResQuarterSet_iff] at hv0 hv1 hv2
    set n₀ : ℕ := (a * v 0 ^ 2).val
    set n₁ : ℕ := (b * v 1 ^ 2).val
    set n₂ : ℕ := (c * v 2 ^ 2).val
    have heval : eval v Q = ((n₀ + n₁ + n₂ : ℕ) : ZMod p) := by
      simp only [Q, map_add, map_mul, map_pow, eval_C, eval_X, Nat.cast_add]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heval, Finset.mem_coe, Finset.mem_image]
    exact ⟨n₀ + n₁ + n₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hncard : (evalImage Q A).ncard ≤ 3 * (p / 4) := by
    calc
      (evalImage Q A).ncard ≤ (T : Set (ZMod p)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ (Finset.Icc 1 (3 * (p / 4))).card := Finset.card_image_le
      _ = 3 * (p / 4) := by simp [Nat.card_Icc]
  have hreal : (4 : ℝ) * ((3 * (p / 4) : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by
    exact_mod_cast (by omega : 4 * (3 * (p / 4)) ≤ 3 * p)
  have hle : ((evalImage Q A).ncard : ℝ) ≤ ((3 * (p / 4) : ℕ) : ℝ) := by exact_mod_cast hncard
  linarith

private lemma one_add_sqrt_mul_one_add_log_le_div_twenty {p : ℕ} (hp : 80 ^ 4 ≤ p) :
    1 + Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) ≤ (p : ℝ) / 20 := by
  have hp_pos : (0 : ℝ) < p := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  have hp_ge : (80 : ℝ) ^ 4 ≤ (p : ℝ) := by exact_mod_cast hp
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
  set t : ℝ := Real.sqrt s
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hs2 : s ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have ht4 : t ^ 4 = (p : ℝ) := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [ht2]
      _ = (p : ℝ) := hs2
  have ht80 : 80 ≤ t := by
    by_contra! hlt
    have hlt2 : t ^ 2 < 80 ^ 2 := by nlinarith [ht_pos]
    have hlt4 : t ^ 4 < 80 ^ 4 := by nlinarith [sq_nonneg t]
    linarith
  have hlog_p : Real.log (p : ℝ) = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]
    norm_num
  have hlog_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hstep1 : 1 + s * (1 + Real.log (p : ℝ)) ≤ 1 + 4 * t ^ 3 - 3 * t ^ 2 := by
    rw [← ht2, hlog_p]
    nlinarith [sq_nonneg t]
  have hcub : 0 ≤ t ^ 3 * (t - 80) :=
    mul_nonneg (pow_nonneg ht_pos.le 3) (sub_nonneg.mpr ht80)
  have hsq : (80 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
  have hstep2 : 1 + 4 * t ^ 3 - 3 * t ^ 2 ≤ (p : ℝ) / 20 := by
    rw [← ht4]
    linarith
  exact hstep1.trans hstep2

/-- For every constant `K : ℝ`, there exists an odd prime `p` such that for every non-degenerate
diagonal ternary quadratic form $Q(x, y, z) = a x^2 + b y^2 + c z^2$ ($a, b, c \ne 0$ in
`ZMod p`), one can find subsets $X, Y, Z \subseteq \mathbb{F}_p$ of cardinality at least `p / 5`
whose polynomial image $Q(X, Y, Z)$ has cardinality strictly less than `p - K`. -/
theorem exists_prime_counterexample_notstronggen_diagQuad (K : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ≠ 2 ∧
        ∀ (a b c : ZMod p), a ≠ 0 → b ≠ 0 → c ≠ 0 →
          let Q : MvPolynomial (Fin 3) (ZMod p) :=
            C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2
          ∃ (X Y Z : Finset (ZMod p)),
            (1 / 5 : ℝ) * (p : ℝ) ≤ (X.card : ℝ) ∧
              (1 / 5 : ℝ) * (p : ℝ) ≤ (Y.card : ℝ) ∧
              (1 / 5 : ℝ) * (p : ℝ) ≤ (Z.card : ℝ) ∧
              ((evalImage Q ![(X : Set (ZMod p)), (Y : Set (ZMod p)),
                (Z : Set (ZMod p))]).ncard : ℝ) < (p : ℝ) - K := by
  let N₀ : ℕ := max (80 ^ 4) (Nat.ceil (4 * K) + 1)
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N₀
  have hp80 : 80 ^ 4 ≤ p := le_trans (le_max_left _ _) hpN
  have hpK_nat : Nat.ceil (4 * K) + 1 ≤ p := le_trans (le_max_right _ _) hpN
  have hp_ne_two : p ≠ 2 := by omega
  let instPrime : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, instPrime, hp_ne_two, fun a b c ha hb hc ↦ ?_⟩
  intro Q
  have herr := one_add_sqrt_mul_one_add_log_le_div_twenty hp80
  have hcard : ∀ {u : ZMod p}, u ≠ 0 →
      (1 / 5 : ℝ) * (p : ℝ) ≤ ((quadResQuarterSet p u).card : ℝ) := by
    intro u hu
    have habs := (abs_le.mp (abs_card_quadResQuarterSet_sub_le hp_ne_two hu)).1
    linarith
  have hpK : 4 * K < (p : ℝ) := by
    have h1 : 4 * K ≤ (Nat.ceil (4 * K) : ℝ) := Nat.le_ceil (4 * K)
    have h2 : (Nat.ceil (4 * K) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpK_nat
    linarith
  refine ⟨quadResQuarterSet p a, quadResQuarterSet p b, quadResQuarterSet p c,
    hcard ha, hcard hb, hcard hc, ?_⟩
  have himg := card_evalImage_diagQuad_quadResQuarterSet_le a b c
  linarith

end Counterexample

end Papers.arxiv_2403_03732

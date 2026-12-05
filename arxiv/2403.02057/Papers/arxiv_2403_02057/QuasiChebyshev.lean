module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Shiguang Feng, Lvzhou Li,
   "Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma",
   arXiv:2403.02057, https://arxiv.org/abs/2403.02057, DOI:
   https://doi.org/10.1007/s11704-025-50626-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2403_02057.Defs
import Papers.arxiv_2403_02057.Combinatorics
import Papers.arxiv_2403_02057.TangentSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Quasi-Chebyshev Lemma (Lemma 1) and Denominator Identity (Lemma 3)

This module proves Section 4.1 and Lemma 1 (`lem:chebyshev` / `lem:chebyshev_copy`) of
Guanzhong Li, Shiguang Feng, and Lvzhou Li (`arXiv:2403.02057`):

## Main results

* `Papers.arxiv_2403_02057.exp_neg_I_mul_two_mul_arctan`: the rational parameterization
  $e^{-i \cdot 2 \arctan t} = (1 - it) / (1 + it)$ (Eqs. (25)–(30)).
* `Papers.arxiv_2403_02057.quasiChebyshevNum_eq_C_den_mul_poly`: the factorization
  $N_n^\gamma(X) = D_n(\gamma) a_n^\gamma(X)$ (Section 4.1).
* `Papers.arxiv_2403_02057.quasiChebyshevDen_eq_num_eval_one`: Remark 1, showing
  $D_n(\gamma) = N_n^\gamma(1)$.
* `Papers.arxiv_2403_02057.chebyshevT_eq_prod_tan_sq`: the polynomial identity
  $p(X) = X \prod_{n=1}^l (X^2 + (X^2 - 1) \tan^2(n\pi / L)) = T_L(X)$ (Eq. `eq:D_transform`).
* `Papers.arxiv_2403_02057.quasiChebyshevDen_eq_pow_mul_chebyshevT`: Lemma 3 (`lem:D_L`),
  showing $D_L(\gamma) = \gamma^L T_L(1/\gamma)$.
* `Papers.arxiv_2403_02057.quasiChebyshevPoly_eval_eq`,
  `Papers.arxiv_2403_02057.quasiChebyshevPoly_eval_real`,
  `Papers.arxiv_2403_02057.quasiChebyshevPoly_eq`,
  `Papers.arxiv_2403_02057.quasiChebyshevPoly_natDegree`,
  `Papers.arxiv_2403_02057.quasiChebyshevPoly_eval_neg`: Lemma 1 (`lem:chebyshev`),
  establishing that $a_L^\gamma(x)$ is an odd polynomial of degree $L = 2l + 1$ with
  $a_L^\gamma(x) = T_L(x/\gamma) / T_L(1/\gamma)$.
-/

public section

namespace Papers.arxiv_2403_02057

open Polynomial

/-! ### Phase Parameterization and Factorization $N_n^\gamma = D_n \cdot a_n^\gamma$ -/

private theorem one_add_I_mul_ofReal_ne_zero (t : ℝ) :
    (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- Rational parameterization $e^{-i \cdot 2\arctan(t)} = (1 - it)/(1 + it)$ for $t \in \mathbb{R}$
(`arXiv:2403.02057`, Section 4.1). -/
theorem exp_neg_I_mul_two_mul_arctan (t : ℝ) :
    Complex.exp (-Complex.I * ((2 * Real.arctan t : ℝ) : ℂ)) =
      (1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ)) := by
  set θ : ℝ := Real.arctan t
  have hden : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero t
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h1tC : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1t.ne'
  have hcos2 : Real.cos (2 * θ) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul', Real.cos_sq_arctan, Real.sin_sq_arctan]
    ring
  have hsin2 : Real.sin (2 * θ) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t.le
    have hsqrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr h1t
    field_simp [hsqrt_ne]
    rw [hsq]
  have hexp : Complex.exp (-Complex.I * ((2 * θ : ℝ) : ℂ)) =
      (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) := by
    have harg : -Complex.I * ((2 * θ : ℝ) : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, hcos2, hsin2]
  push_cast
  rw [eq_div_iff hden]
  field_simp [h1tC]
  linear_combination -2 * (t : ℂ) ^ 2 * Complex.I_sq

/-- Derived identity $1 + e^{-i \cdot 2\arctan(t)} = 2 / (1 + it)$. -/
theorem one_add_exp_neg_I_mul_two_mul_arctan (t : ℝ) :
    1 + Complex.exp (-Complex.I * ((2 * Real.arctan t : ℝ) : ℂ)) =
      2 / (1 + Complex.I * (t : ℂ)) := by
  have hden : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero t
  rw [exp_neg_I_mul_two_mul_arctan]
  field_simp [hden]
  ring

/-- Every denominator $D_n(\gamma) = \prod_{k=0}^{n-1} (1 + i t_k)$ is nonzero. -/
theorem quasiChebyshevDen_ne_zero (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevDen l γ n ≠ 0 := by
  rw [quasiChebyshevDen_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ one_add_I_mul_ofReal_ne_zero _

/-- Factorization $N_n^\gamma(X) = D_n(\gamma) \, a_n^\gamma(X)$ for all $n \in \mathbb{N}$
(`arXiv:2403.02057`, Section 4.1). -/
theorem quasiChebyshevNum_eq_C_den_mul_poly (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevNum l γ n =
      C (quasiChebyshevDen l γ n) * quasiChebyshevPoly (quasiChebyshevAngle l γ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [quasiChebyshevNum_succ_succ, quasiChebyshevPoly_succ_succ,
        ih (m + 1) (by omega), ih m (by omega)]
      have hD2 : quasiChebyshevDen l γ (m + 2) =
          quasiChebyshevDen l γ (m + 1) * (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) :=
        quasiChebyshevDen_succ l γ (m + 1)
      have hD1 : quasiChebyshevDen l γ (m + 1) =
          quasiChebyshevDen l γ m * (1 + Complex.I * (scaledTan l γ m : ℂ)) :=
        quasiChebyshevDen_succ l γ m
      have hne : (1 : ℂ) + Complex.I * (scaledTan l γ (m + 1) : ℂ) ≠ 0 :=
        one_add_I_mul_ofReal_ne_zero _
      rw [quasiChebyshevAngle_eq, one_add_exp_neg_I_mul_two_mul_arctan,
        exp_neg_I_mul_two_mul_arctan, hD2, mul_sub]
      have hCsplit :
          C (quasiChebyshevDen l γ (m + 1) * (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) =
          C (quasiChebyshevDen l γ (m + 1)) * C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) :=
        map_mul C _ _
      rw [hCsplit]
      have hterm1 :
          C (quasiChebyshevDen l γ (m + 1)) *
            C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
            (X * C (2 / (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) *
              quasiChebyshevPoly (quasiChebyshevAngle l γ) (m + 1)) =
          C 2 * X * (C (quasiChebyshevDen l γ (m + 1)) *
            quasiChebyshevPoly (quasiChebyshevAngle l γ) (m + 1)) := by
        have hcancel :
            C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
              C (2 / (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) = C 2 := by
          rw [← map_mul, mul_div_cancel₀ _ hne]
        calc C (quasiChebyshevDen l γ (m + 1)) *
              C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
              (X * C (2 / (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) *
                quasiChebyshevPoly (quasiChebyshevAngle l γ) (m + 1))
            = (C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
                C (2 / (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)))) * X *
                (C (quasiChebyshevDen l γ (m + 1)) *
                  quasiChebyshevPoly (quasiChebyshevAngle l γ) (m + 1)) := by ring
          _ = C 2 * X * (C (quasiChebyshevDen l γ (m + 1)) *
                quasiChebyshevPoly (quasiChebyshevAngle l γ) (m + 1)) := by rw [hcancel]
      have hterm2 :
          C (quasiChebyshevDen l γ (m + 1)) *
            C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
            (C ((1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) /
                (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) *
              quasiChebyshevPoly (quasiChebyshevAngle l γ) m) =
          C ((1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
              (1 + Complex.I * (scaledTan l γ m : ℂ))) *
            (C (quasiChebyshevDen l γ m) *
              quasiChebyshevPoly (quasiChebyshevAngle l γ) m) := by
        have hcancel :
            C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
              C ((1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) /
                (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) =
            C (1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) := by
          rw [← map_mul, mul_div_cancel₀ _ hne]
        rw [hD1, map_mul]
        calc C (quasiChebyshevDen l γ m) * C (1 + Complex.I * (scaledTan l γ m : ℂ)) *
              C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
              (C ((1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) /
                  (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ))) *
                quasiChebyshevPoly (quasiChebyshevAngle l γ) m)
            = (C (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
                C ((1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) /
                  (1 + Complex.I * (scaledTan l γ (m + 1) : ℂ)))) *
              C (1 + Complex.I * (scaledTan l γ m : ℂ)) *
              (C (quasiChebyshevDen l γ m) *
                quasiChebyshevPoly (quasiChebyshevAngle l γ) m) := by ring
          _ = C (1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
              C (1 + Complex.I * (scaledTan l γ m : ℂ)) *
              (C (quasiChebyshevDen l γ m) *
                quasiChebyshevPoly (quasiChebyshevAngle l γ) m) := by rw [hcancel]
          _ = C ((1 - Complex.I * (scaledTan l γ (m + 1) : ℂ)) *
                (1 + Complex.I * (scaledTan l γ m : ℂ))) *
              (C (quasiChebyshevDen l γ m) *
                quasiChebyshevPoly (quasiChebyshevAngle l γ) m) := by rw [← map_mul]
      rw [hterm1, hterm2]

/-- Remark 1 (`arXiv:2403.02057`, Section 4.1): $D_n(\gamma) = N_n^\gamma(1)$ for every
$n \in \mathbb{N}$. -/
theorem quasiChebyshevDen_eq_num_eval_one (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevDen l γ n = (quasiChebyshevNum l γ n).eval 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [quasiChebyshevNum_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, ← ih (m + 1) (by omega), ← ih m (by omega),
        quasiChebyshevDen_succ l γ (m + 1), quasiChebyshevDen_succ l γ m]
      ring

/-! ### Lemma 3 (`lem:D_L`): Explicit Formula for $D_L(\gamma)$ -/

/-- Pairing identity (Eq. `eq:D_L_lin2`): for $|\gamma| \le 1$ and $L = 2l + 1$,
$$D_L(\gamma) = \prod_{n=1}^l \left(1 + (1 - \gamma^2) \tan^2\left(\frac{n\pi}{L}\right)\right).$$
-/
theorem quasiChebyshevDen_eq_prod_one_add_sq (l : ℕ) {γ : ℝ} (hγ : |γ| ≤ 1) :
    quasiChebyshevDen l γ (2 * l + 1) =
      ∏ n ∈ Finset.Icc 1 l,
        ((1 + (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2 : ℝ) : ℂ) := by
  rw [quasiChebyshevDen_eq_prod]
  let L := 2 * l + 1
  have h1 : Finset.range L = insert 0 (Finset.Icc 1 l ∪ Finset.Icc (l + 1) (2 * l)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, L]
    omega
  have h0not : 0 ∉ Finset.Icc 1 l ∪ Finset.Icc (l + 1) (2 * l) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) (2 * l)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  rw [h1, Finset.prod_insert h0not, Finset.prod_union hdisj]
  simp only [scaledTan_zero, Complex.ofReal_zero, mul_zero, add_zero, one_mul]
  -- Pair k ∈ [l+1, 2l] with n = L - k ∈ [1, l] using t_{L - n} = -t_n.
  have hpair : ∏ k ∈ Finset.Icc (l + 1) (2 * l), (1 + Complex.I * (scaledTan l γ k : ℂ)) =
      ∏ n ∈ Finset.Icc 1 l, (1 - Complex.I * (scaledTan l γ n : ℂ)) := by
    refine Finset.prod_nbij (fun k ↦ L - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at heq
      omega
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Icc] at hn
      refine ⟨L - n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
      dsimp only
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hneg : scaledTan l γ k = -scaledTan l γ (L - k) := by
        rw [← scaledTanZMod_natCast l γ k, ← scaledTanZMod_natCast l γ (L - k),
          ← scaledTanZMod_neg]
        congr 1
        have hle : k ≤ L := by omega
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, neg_neg]
      rw [hneg, Complex.ofReal_neg]
      ring
  rw [hpair, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hnn : 0 ≤ 1 - γ ^ 2 := by
    have hsq : γ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hγ]
    linarith
  have hsq : (scaledTan l γ n) ^ 2 =
      (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2 := by
    rw [scaledTan_eq, mul_pow, Real.sq_sqrt hnn]
  have hC : ((1 + (scaledTan l γ n) ^ 2 : ℝ) : ℂ) =
      (1 + Complex.I * (scaledTan l γ n : ℂ)) * (1 - Complex.I * (scaledTan l γ n : ℂ)) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [← hsq, hC]

/-- Polynomial identity (Eq. `eq:D_transform` in the proof of Lemma 3 of `arXiv:2403.02057`):
for every $l \in \mathbb{N}$ and $L = 2l + 1$,
$$X \prod_{n=1}^l \left(X^2 + (X^2 - 1)\tan^2\left(\frac{n\pi}{L}\right)\right) = T_L(X).$$ -/
theorem chebyshevT_eq_prod_tan_sq (l : ℕ) :
    X * ∏ n ∈ Finset.Icc 1 l,
        (X ^ 2 + (X ^ 2 - 1) * C (Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2)) =
      Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ) := by
  let L : ℕ := 2 * l + 1
  have hLodd : Odd L := ⟨l, rfl⟩
  have hLpos : (0 : ℝ) < L := by positivity
  let p : ℝ[X] :=
    X * ∏ n ∈ Finset.Icc 1 l,
      (X ^ 2 + (X ^ 2 - 1) * C (Real.tan ((n : ℝ) * Real.pi / L) ^ 2))
  let r : ℤ → ℝ := fun m ↦ Real.sin ((m : ℝ) * Real.pi / L)
  let q : ℝ[X] := ∏ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), (X - C (r m))
  let c : ℝ := ∏ n ∈ Finset.Icc 1 l, (Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹
  -- Step 1: Factor p = C c * q.
  have hp_eq : p = C c * q := by
    have hIcc_split : Finset.Icc (-(l : ℤ)) (l : ℤ) =
        insert 0 ((Finset.Icc 1 l).image (fun n : ℕ ↦ (n : ℤ)) ∪
          (Finset.Icc 1 l).image (fun n : ℕ ↦ -(n : ℤ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hm
        by_cases h0 : m = 0
        · exact Or.inl h0
        · right
          by_cases hpos : 0 < m
          · left; exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
    have h0_not : (0 : ℤ) ∉ (Finset.Icc 1 l).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.Icc 1 l).image (fun n : ℕ ↦ -(n : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 l).image (fun n : ℕ ↦ (n : ℤ)))
        ((Finset.Icc 1 l).image (fun n : ℕ ↦ -(n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      rcases Finset.mem_image.mp h1 with ⟨n₁, hn₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨n₂, hn₂, h⟩
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    have hq_eq : q = X * ∏ n ∈ Finset.Icc 1 l,
        (X ^ 2 - C (Real.sin ((n : ℝ) * Real.pi / L) ^ 2)) := by
      dsimp only [q]
      rw [hIcc_split, Finset.prod_insert h0_not, Finset.prod_union hdisj]
      have hr0 : r 0 = 0 := by simp [r]
      rw [hr0, map_zero, sub_zero]
      congr 1
      rw [Finset.prod_image (f := fun x : ℤ ↦ X - C (r x))
          (fun _ _ _ _ h ↦ Nat.cast_injective h),
        Finset.prod_image (f := fun x : ℤ ↦ X - C (r x))
          (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h)),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hr_pos : r (n : ℤ) = Real.sin ((n : ℝ) * Real.pi / L) := by simp [r]
      have hr_neg : r (-(n : ℤ)) = -Real.sin ((n : ℝ) * Real.pi / L) := by
        simp only [r, Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, Real.sin_neg]
      rw [hr_pos, hr_neg, map_neg, sub_neg_eq_add]
      have hsq : C (Real.sin ((n : ℝ) * Real.pi / L) ^ 2) =
          C (Real.sin ((n : ℝ) * Real.pi / L)) ^ 2 := by rw [map_pow]
      rw [hsq]
      ring
    rw [hq_eq]
    dsimp only [p, c]
    rw [map_prod]
    calc X * ∏ n ∈ Finset.Icc 1 l,
            (X ^ 2 + (X ^ 2 - 1) * C (Real.tan ((n : ℝ) * Real.pi / L) ^ 2))
        = X * ∏ n ∈ Finset.Icc 1 l,
            (C ((Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹) *
              (X ^ 2 - C (Real.sin ((n : ℝ) * Real.pi / L) ^ 2))) := by
          congr 1
          refine Finset.prod_congr rfl fun n _ ↦ ?_
          have hcos : Real.cos ((n : ℝ) * Real.pi / L) ≠ 0 :=
            cos_int_mul_pi_div_odd_ne_zero hLodd (n : ℤ)
          have hcos2 : Real.cos ((n : ℝ) * Real.pi / L) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
          have h1 : 1 + Real.tan ((n : ℝ) * Real.pi / L) ^ 2 =
              (Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹ := by
            rw [Real.tan_eq_sin_div_cos, div_pow]
            field_simp [hcos2]
            linarith [Real.cos_sq_add_sin_sq ((n : ℝ) * Real.pi / L)]
          have h2 : Real.tan ((n : ℝ) * Real.pi / L) ^ 2 =
              (Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹ *
                Real.sin ((n : ℝ) * Real.pi / L) ^ 2 := by
            rw [Real.tan_eq_sin_div_cos, div_pow]
            field_simp [hcos2]
          calc X ^ 2 + (X ^ 2 - 1) * C (Real.tan ((n : ℝ) * Real.pi / L) ^ 2)
              = X ^ 2 * C (1 + Real.tan ((n : ℝ) * Real.pi / L) ^ 2) -
                  C (Real.tan ((n : ℝ) * Real.pi / L) ^ 2) := by
                rw [map_add, map_one]; ring
            _ = X ^ 2 * C ((Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹) -
                  C ((Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹ *
                    Real.sin ((n : ℝ) * Real.pi / L) ^ 2) := by rw [h1, h2]
            _ = C ((Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹) *
                  (X ^ 2 - C (Real.sin ((n : ℝ) * Real.pi / L) ^ 2)) := by
                rw [map_mul]; ring
      _ = (∏ n ∈ Finset.Icc 1 l, C ((Real.cos ((n : ℝ) * Real.pi / L) ^ 2)⁻¹)) *
            (X * ∏ n ∈ Finset.Icc 1 l, (X ^ 2 - C (Real.sin ((n : ℝ) * Real.pi / L) ^ 2))) := by
          rw [Finset.prod_mul_distrib]; ring
  -- Step 2: q divides T_L because all 2l+1 distinct values r(m) are roots of T_L.
  have hr_inj : Set.InjOn r (Finset.Icc (-(l : ℤ)) (l : ℤ)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    have hmem : ∀ m : ℤ, -(l : ℤ) ≤ m → m ≤ (l : ℤ) →
        (m : ℝ) * Real.pi / L ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro m hlo hhi
      have hloR : -(l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
      have hhiR : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hhi
      have hpi : 0 < Real.pi := Real.pi_pos
      have hLR : (L : ℝ) = 2 * (l : ℝ) + 1 := by simp [L]
      constructor
      · rw [le_div_iff₀ hLpos]; nlinarith
      · rw [div_le_iff₀ hLpos]; nlinarith
    have hangle := Real.strictMonoOn_sin.injOn (hmem m₁ hm₁.1 hm₁.2) (hmem m₂ hm₂.1 hm₂.2) heq
    have hreal : (m₁ : ℝ) = (m₂ : ℝ) := by
      have h := congrArg (· * (L : ℝ) / Real.pi) hangle
      field_simp [hLpos.ne', Real.pi_ne_zero] at h
      exact h
    exact_mod_cast hreal
  have hroot_T : ∀ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      (Polynomial.Chebyshev.T ℝ (L : ℤ)).eval (r m) = 0 := by
    intro m _
    have hsin_eq : r m = Real.cos (Real.pi / 2 - (m : ℝ) * Real.pi / L) := by
      rw [Real.cos_pi_div_two_sub]
    rw [hsin_eq, Polynomial.Chebyshev.T_real_cos]
    have harg : ((L : ℤ) : ℝ) * (Real.pi / 2 - (m : ℝ) * Real.pi / L) =
        (2 * ((l : ℤ) - m) + 1) * Real.pi / 2 := by
      simp only [Int.cast_natCast]
      have hLR : (L : ℝ) = 2 * (l : ℝ) + 1 := by simp [L]
      field_simp [hLpos.ne']
      rw [hLR]
      ring
    rw [harg]
    exact Real.cos_eq_zero_iff.mpr ⟨(l : ℤ) - m, by push_cast; ring⟩
  have hq_dvd : q ∣ Polynomial.Chebyshev.T ℝ (L : ℤ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have hne : r a ≠ r b := fun heq ↦ hab (hr_inj ha hb heq)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro m hm
      exact Polynomial.dvd_iff_isRoot.mpr (hroot_T m hm)
  -- Step 3: Compare degrees and evaluate at 1 to conclude p = T_L.
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hq_deg : q.natDegree = L := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Int.card_Icc, smul_eq_mul, mul_one]
    omega
  rcases hq_dvd with ⟨R, hR⟩
  have hT_deg : (Polynomial.Chebyshev.T ℝ (L : ℤ)).natDegree = L := by
    simp
  have hT_ne : Polynomial.Chebyshev.T ℝ (L : ℤ) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 1) h0
    simp at h1
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hT_ne hR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [hT_deg, Polynomial.natDegree_mul hq_monic.ne_zero hR_ne, hq_deg] at hdeg
    omega
  have hR_C : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  have hp_one : p.eval 1 = 1 := by
    simp [p, Polynomial.eval_prod]
  have hT_one : (Polynomial.Chebyshev.T ℝ (L : ℤ)).eval 1 = 1 := by simp
  have hq_one_mul_c : c * q.eval 1 = 1 := by
    have := congrArg (Polynomial.eval 1) hp_eq
    simpa [hp_one] using this.symm
  have hq_one_mul_a : R.coeff 0 * q.eval 1 = 1 := by
    have := congrArg (Polynomial.eval 1) hR
    rw [hT_one, hR_C, Polynomial.eval_mul, Polynomial.eval_C, mul_comm] at this
    exact this.symm
  have hq_one_ne : q.eval 1 ≠ 0 := right_ne_zero_of_mul_eq_one hq_one_mul_c
  have hac : R.coeff 0 = c := mul_right_cancel₀ hq_one_ne (hq_one_mul_a.trans hq_one_mul_c.symm)
  have hcast : (L : ℤ) = (2 * l + 1 : ℤ) := by simp [L]
  have hp_final : p = Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ) := by
    calc p = C c * q := hp_eq
      _ = q * C (R.coeff 0) := by rw [hac, mul_comm]
      _ = q * R := by rw [← hR_C]
      _ = Polynomial.Chebyshev.T ℝ (L : ℤ) := hR.symm
      _ = Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ) := by rw [hcast]
  simpa [p, L] using hp_final

/-- Lemma 3 (`lem:D_L`, Eq. `eq:final_D`) of `arXiv:2403.02057`: for $L = 2l + 1$ and
$\gamma \in [-1, 1] \setminus \{0\}$ (in particular $\gamma \in (0, 1]$),
$$D_L(\gamma) = \gamma^L T_L(1/\gamma).$$ -/
theorem quasiChebyshevDen_eq_pow_mul_chebyshevT (l : ℕ) {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : |γ| ≤ 1) :
    quasiChebyshevDen l γ (2 * l + 1) =
      (γ : ℂ) ^ (2 * l + 1) * (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ)) := by
  rw [quasiChebyshevDen_eq_prod_one_add_sq l hγ1]
  have hreal : ∏ n ∈ Finset.Icc 1 l,
        (1 + (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2) =
      γ ^ (2 * l + 1) * (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) := by
    rw [← chebyshevT_eq_prod_tan_sq l, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    have hpow : γ ^ (2 * l + 1) = γ * (γ ^ 2) ^ l := by
      rw [pow_succ, pow_mul]; ring
    rw [hpow]
    have hcard : (Finset.Icc 1 l).card = l := by simp
    have hprod_mul : (γ ^ 2) ^ l * ∏ n ∈ Finset.Icc 1 l,
        ((1 / γ) ^ 2 + ((1 / γ) ^ 2 - 1) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2) =
        ∏ n ∈ Finset.Icc 1 l,
          (1 + (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2) := by
      have hconst : (γ ^ 2) ^ l = ∏ _n ∈ Finset.Icc 1 l, γ ^ 2 := by
        rw [Finset.prod_const, hcard]
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      field_simp [hγ0]
    have heval_prod :
        ∏ n ∈ Finset.Icc 1 l,
          (X ^ 2 + (X ^ 2 - 1) * C (Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2)).eval
            (1 / γ) =
        ∏ n ∈ Finset.Icc 1 l,
          ((1 / γ) ^ 2 + ((1 / γ) ^ 2 - 1) *
            Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2) := by
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      simp
    rw [heval_prod]
    calc ∏ n ∈ Finset.Icc 1 l,
            (1 + (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2)
        = (γ ^ 2) ^ l * ∏ n ∈ Finset.Icc 1 l,
            ((1 / γ) ^ 2 + ((1 / γ) ^ 2 - 1) *
              Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2) := hprod_mul.symm
      _ = (γ * (1 / γ)) * ((γ ^ 2) ^ l * ∏ n ∈ Finset.Icc 1 l,
            ((1 / γ) ^ 2 + ((1 / γ) ^ 2 - 1) *
              Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2)) := by
          rw [mul_one_div_cancel hγ0, one_mul]
      _ = γ * (γ ^ 2) ^ l * (1 / γ * ∏ n ∈ Finset.Icc 1 l,
            ((1 / γ) ^ 2 + ((1 / γ) ^ 2 - 1) *
              Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) ^ 2)) := by ring
  have hC := congrArg Complex.ofReal hreal
  rw [Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_pow,
    Polynomial.Chebyshev.complex_ofReal_eval_T, Complex.ofReal_div, Complex.ofReal_one] at hC
  exact hC

/-! ### Lemma 1 (`lem:chebyshev` / `lem:chebyshev_copy`): Explicit Quasi-Chebyshev Formula -/

/-- Parity symmetry of `quasiChebyshevPoly`: $a_n(-x) = (-1)^n a_n(x)$ for any angle sequence
$\phi : \mathbb{N} \to \mathbb{R}$. In particular, for odd $L = 2l + 1$, $a_L(x)$ is an odd
polynomial. -/
theorem quasiChebyshevPoly_eval_neg (φ : ℕ → ℝ) (n : ℕ) (x : ℂ) :
    (quasiChebyshevPoly φ n).eval (-x) = (-1 : ℂ) ^ n * (quasiChebyshevPoly φ n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      simp only [quasiChebyshevPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ih (m + 1) (by omega), ih m (by omega), pow_succ, pow_succ]
      ring

/-- Lemma 1 (`lem:chebyshev` / `lem:chebyshev_copy`) of `arXiv:2403.02057`, complex evaluation
form: for $L = 2l + 1$, $\gamma \in (0, 1]$, and every $x \in \mathbb{C}$,
$$a_L^\gamma(x) = \frac{T_L(x/\gamma)}{T_L(1/\gamma)}.$$ -/
theorem quasiChebyshevPoly_eval_eq (l : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x : ℂ) :
    (quasiChebyshevPoly (quasiChebyshevAngle l γ) (2 * l + 1)).eval x =
      (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / (γ : ℂ)) /
        (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ)) := by
  have hγne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ0.ne'
  have hγabs : |γ| ≤ 1 := abs_le.mpr ⟨by linarith, hγ1⟩
  have hD_ne : quasiChebyshevDen l γ (2 * l + 1) ≠ 0 :=
    quasiChebyshevDen_ne_zero l γ (2 * l + 1)
  have hD_eq := quasiChebyshevDen_eq_pow_mul_chebyshevT l hγ0.ne' hγabs
  have hN_eq := quasiChebyshevNum_eval_eq_pow_mul_chebyshevT l hγ0 hγ1 x
  have hfac := congrArg (Polynomial.eval x) (quasiChebyshevNum_eq_C_den_mul_poly l γ (2 * l + 1))
  rw [Polynomial.eval_mul, Polynomial.eval_C] at hfac
  have hT1_ne : (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hD_eq
    exact hD_ne hD_eq
  have hpow_ne : (γ : ℂ) ^ (2 * l + 1) ≠ 0 := pow_ne_zero _ hγne
  calc (quasiChebyshevPoly (quasiChebyshevAngle l γ) (2 * l + 1)).eval x
      = (quasiChebyshevNum l γ (2 * l + 1)).eval x / quasiChebyshevDen l γ (2 * l + 1) := by
        rw [hfac, mul_div_cancel_left₀ _ hD_ne]
    _ = ((γ : ℂ) ^ (2 * l + 1) * (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / (γ : ℂ))) /
          ((γ : ℂ) ^ (2 * l + 1) *
            (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ))) := by
        rw [hN_eq, hD_eq]
    _ = (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / (γ : ℂ)) /
          (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ)) :=
        mul_div_mul_left _ _ hpow_ne

/-- Lemma 1 (`lem:chebyshev`) specialized to real arguments $x \in \mathbb{R}$, returning a real
quotient of real Chebyshev polynomials $T_L(x/\gamma) / T_L(1/\gamma)$. -/
theorem quasiChebyshevPoly_eval_real (l : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x : ℝ) :
    (quasiChebyshevPoly (quasiChebyshevAngle l γ) (2 * l + 1)).eval (x : ℂ) =
      (((Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (x / γ) /
        (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) : ℝ) : ℂ) := by
  rw [quasiChebyshevPoly_eval_eq l hγ0 hγ1 (x : ℂ), Complex.ofReal_div,
    Polynomial.Chebyshev.complex_ofReal_eval_T, Polynomial.Chebyshev.complex_ofReal_eval_T,
    Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]

/-- Lemma 1 (`lem:chebyshev`) as an identity in the polynomial ring $\mathbb{C}[X]$:
$$a_L^\gamma(X) = \frac{1}{T_L(1/\gamma)} T_L(X / \gamma).$$ -/
theorem quasiChebyshevPoly_eq (l : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    quasiChebyshevPoly (quasiChebyshevAngle l γ) (2 * l + 1) =
      C (((Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ)))⁻¹) *
        (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).comp (C ((γ : ℂ)⁻¹) * X) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [quasiChebyshevPoly_eval_eq l hγ0 hγ1 x, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simp only [div_eq_inv_mul, mul_one]

/-- The quasi-Chebyshev polynomial $a_L^\gamma(X)$ has exact degree $L = 2l + 1$. -/
theorem quasiChebyshevPoly_natDegree (l : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (quasiChebyshevPoly (quasiChebyshevAngle l γ) (2 * l + 1)).natDegree = 2 * l + 1 := by
  rw [quasiChebyshevPoly_eq l hγ0 hγ1]
  have hγinv : ((γ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hγ0.ne')
  have hT1_ne : (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (1 / (γ : ℂ)) ≠ 0 := by
    have h1 : 1 ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
    have hpos : 1 ≤ (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) :=
      Polynomial.Chebyshev.one_le_eval_T_real (2 * l + 1 : ℤ) h1
    have hneR : (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) ≠ 0 := by linarith
    have hC := Polynomial.Chebyshev.complex_ofReal_eval_T (1 / γ) (2 * l + 1 : ℤ)
    rw [Complex.ofReal_div, Complex.ofReal_one] at hC
    rw [← hC]
    exact Complex.ofReal_ne_zero.mpr hneR
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hT1_ne), Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul_X _ hγinv, mul_one, Polynomial.Chebyshev.natDegree_T]
  omega

end Papers.arxiv_2403_02057

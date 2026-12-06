module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jimmy Calvo-Monge,
   "The density and distribution of CM elliptic curves over Q", arXiv:2411.13526,
   https://arxiv.org/abs/2411.13526, DOI: https://doi.org/10.1016/j.jmaa.2024.129192. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_13526.ScalingDecomposition

import PaperLib.NumberTheory.ArithmeticFunction.PowerFree
import PaperLib.NumberTheory.Farey.MoebiusDilation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Brumer's Asymptotic Formula for Minimal-Pair Short Weierstrass Curves over $\mathbb{Q}$

Formalizes the lattice-box enumeration of $\mathcal{D}'(X)$, real-dilation Möbius inversion,
Dirichlet-tail and trivial Möbius estimates, and Armand Brumer's $O(X^{7/12})$ asymptotic formula
for $\#\mathcal{E}(X)$ under the naive height normalization
$h^{\mathrm{naive}}(E_{A,B}) = \max(4|A|^3, 27|B|^2)$ for Adrian Barquero-Sanchez and Jimmy
Calvo-Monge, *The density and distribution of CM elliptic curves over $\mathbb{Q}$*
(`arXiv:2411.13526`, `Densities.tex`, Section 1 `\label{thm:brumer}`
and Section 2 `\label{eqn:elliptic-count}`, lines 627–699).

## Main declarations

- `Papers.arxiv_2411_13526.ncard_shortCurvesLe`,
  `Papers.arxiv_2411_13526.ncard_nonzeroShortCurvesLe`: exact rectangular lattice-box counts for
  `#\mathcal{D}(X)` and `#\mathcal{D}'(X)` (`\label{eqn:D-prime-count}`).
- `Papers.arxiv_2411_13526.cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius`,
  `Papers.arxiv_2411_13526.cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius_floor`: exact
  Möbius inversion formulas for `#\mathcal{M}(X)` on $X \ge 1$.
- `Papers.arxiv_2411_13526.isBigO_minimalPairShortCurvesLe_ncard_sub_sum_moebius`,
  `Papers.arxiv_2411_13526.isBigO_mul_sum_Icc_moebius_div_pow_ten_sub`,
  `Papers.arxiv_2411_13526.isBigO_sum_Icc_moebius_rpow_one_twelfth`,
  `Papers.arxiv_2411_13526.isBigO_minimalPairShortCurvesLe_ncard_sub`: intermediate Möbius
  estimates and `#\mathcal{M}(X) = \frac{2^{4/3}}{3^{3/2} \zeta(10)} X^{5/6} + O(X^{7/12})`.
- `Papers.arxiv_2411_13526.brumerMainConst`,
  `Papers.arxiv_2411_13526.brumerMainConst_pos`,
  `Papers.arxiv_2411_13526.isBigO_minimalShortCurvesLe_ncard_sub`,
  `Papers.arxiv_2411_13526.tendsto_ncard_minimalShortCurvesLe_div_rpow`: Brumer's theorem
  `#\mathcal{E}(X) = \frac{2^{4/3}}{3^{3/2} \zeta(10)} X^{5/6} + O(X^{7/12})` and normalized limit.

## Source correspondence

Coverage of `Densities.tex` (`arXiv:2411.13526`), Section 1
(`lines 321–327`) and Section 2 (`lines 627–699`):
- Lattice-box count `\label{eqn:D-prime-count}` (`lines 627–630`), real-dilation Möbius inversion
  (`lines 632–649`), `\label{eq:M(X)-expression}` (`lines 650–655`),
  `\label{eq:M(X)-expression-first-term-asymptotic}` (`lines 658–679`),
  `\label{eq:mu-sum-trivial-bound}` (`lines 681–684`), and `\label{eq:M(X)-asymptotic}`
  (`lines 685–689`): `Papers.arxiv_2411_13526.ncard_nonzeroShortCurvesLe`,
  `Papers.arxiv_2411_13526.cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius`,
  `Papers.arxiv_2411_13526.cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius_floor`,
  `Papers.arxiv_2411_13526.isBigO_minimalPairShortCurvesLe_ncard_sub_sum_moebius`,
  `Papers.arxiv_2411_13526.isBigO_mul_sum_Icc_moebius_div_pow_ten_sub`,
  `Papers.arxiv_2411_13526.isBigO_sum_Icc_moebius_rpow_one_twelfth`,
  `Papers.arxiv_2411_13526.isBigO_minimalPairShortCurvesLe_ncard_sub`.
- Brumer's theorem (`\label{thm:brumer}`, `\label{eqn:brumer-elliptic-count}`,
  `\label{eqn:elliptic-count}`, `lines 321–327, 553–559, 690–699`):
  `Papers.arxiv_2411_13526.brumerMainConst`,
  `Papers.arxiv_2411_13526.brumerMainConst_pos`,
  `Papers.arxiv_2411_13526.isBigO_minimalShortCurvesLe_ncard_sub`,
  `Papers.arxiv_2411_13526.tendsto_ncard_minimalShortCurvesLe_div_rpow`.

## Formalization notes

None (the floor-discrepancy remainder $\sum_{1 \le d \le X^{1/12}} \mu(d)\,O(X^{1/2})$ in
`\label{eq:M(X)-expression}` is bounded via the triangle inequality and $|\mu(d)| \le 1$ in
`abs_cast_ncard_minimalPairShortCurvesLe_sub_sum_moebius_le` and
`isBigO_minimalPairShortCurvesLe_ncard_sub_sum_moebius`, alongside the signed sum bound
`isBigO_sum_Icc_moebius_rpow_one_twelfth`).
-/

public section

namespace Papers.arxiv_2411_13526

open WeierstrassCurve
open scoped Asymptotics

/-! ### Lattice-box count, real-dilation Möbius inversion, and $\mathcal{M}(X)$ asymptotic -/

private lemma abs_intCast_le_iff_mem_Icc_floor {A : ℤ} {R : ℝ} (hR : 0 ≤ R) :
    |(A : ℝ)| ≤ R ↔ A ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ) := by
  have habs : |(A : ℝ)| = (A.natAbs : ℝ) := by
    have hnn : (0 : ℝ) ≤ (A.natAbs : ℝ) := Nat.cast_nonneg A.natAbs
    rcases Int.natAbs_eq A with h | h
    · have hA : (A : ℝ) = (A.natAbs : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
      rw [hA, abs_of_nonneg hnn]
    · have hA : (A : ℝ) = -(A.natAbs : ℝ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
      rw [hA, abs_neg, abs_of_nonneg hnn]
  rw [habs, ← Nat.le_floor_iff hR, Finset.mem_Icc]
  omega

/-- Exact lattice-box count for $\mathcal{D}(X)$: for every $X \ge 0$,
`#\mathcal{D}(X) = (2 ⌊X^{1/3} / 2^{2/3}⌋₊ + 1) (2 ⌊X^{1/2} / 3^{3/2}⌋₊ + 1)`. -/
theorem ncard_shortCurvesLe {X : ℝ} (hX : 0 ≤ X) :
    (shortCurvesLe X).ncard =
      (2 * ⌊X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)⌋₊ + 1) *
        (2 * ⌊X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ)⌋₊ + 1) := by
  let M : ℕ := ⌊X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)⌋₊
  let N : ℕ := ⌊X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ)⌋₊
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsc_inj : Function.Injective (fun p : ℤ × ℤ ↦ shortCurve p.1 p.2) := by
    rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
    rw [shortCurve_int_inj] at h
    exact Prod.ext h.1 h.2
  have heq : shortCurvesLe X =
      ((box.map ⟨fun p : ℤ × ℤ ↦ shortCurve p.1 p.2, hsc_inj⟩ : Finset (WeierstrassCurve ℤ)) :
        Set (WeierstrassCurve ℤ)) := by
    ext W
    simp only [mem_shortCurvesLe_iff, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe, box, Finset.mem_product]
    constructor
    · rintro ⟨hS, hle⟩
      have hle' : ((shortCurve W.a₄ W.a₆).shortEquationHeight : ℝ) ≤ X := by
        rwa [W.shortCurve_a₄_a₆]
      rw [shortEquationHeight_shortCurve_le_iff hX,
        abs_intCast_le_iff_mem_Icc_floor (by positivity),
        abs_intCast_le_iff_mem_Icc_floor (by positivity)] at hle'
      exact ⟨(W.a₄, W.a₆), hle', W.shortCurve_a₄_a₆⟩
    · rintro ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
      refine ⟨inferInstance, ?_⟩
      rw [shortEquationHeight_shortCurve_le_iff hX,
        abs_intCast_le_iff_mem_Icc_floor (by positivity),
        abs_intCast_le_iff_mem_Icc_floor (by positivity)]
      exact ⟨hA, hB⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_map, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hM : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  have hN : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hM, hN]

/-- Exact lattice-box count for $\mathcal{D}'(X)$: for every $X \ge 0$,
`#\mathcal{D}'(X) = (2 ⌊X^{1/3} / 2^{2/3}⌋₊ + 1) (2 ⌊X^{1/2} / 3^{3/2}⌋₊ + 1) - 1`. -/
theorem ncard_nonzeroShortCurvesLe {X : ℝ} (hX : 0 ≤ X) :
    (nonzeroShortCurvesLe X).ncard =
      (2 * ⌊X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)⌋₊ + 1) *
        (2 * ⌊X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ)⌋₊ + 1) - 1 := by
  have h0_mem : shortCurve 0 0 ∈ shortCurvesLe X := by
    rw [shortCurve_mem_shortCurvesLe_iff, shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
    simpa using hX
  rw [nonzeroShortCurvesLe_eq_diff_singleton, Set.ncard_sdiff_singleton_of_mem h0_mem,
    ncard_shortCurvesLe hX]

/-- Exact Möbius inversion formula for `#\mathcal{M}(X)`: for every $X \ge 1$,
`#\mathcal{M}(X) = \sum_{d=1}^{\lfloor X^{1/12} \rfloor} \mu(d) #\mathcal{D}'(X / d^{12})`. -/
theorem cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius {X : ℝ} (hX : 1 ≤ X) :
    ((minimalPairShortCurvesLe X).ncard : ℤ) =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        ArithmeticFunction.moebius d *
          ((nonzeroShortCurvesLe (X / (d : ℝ) ^ 12)).ncard : ℤ) := by
  let F : ℝ → ℤ := fun y ↦ ((minimalPairShortCurvesLe (y ^ (12 : ℝ))).ncard : ℤ)
  let G : ℝ → ℤ := fun y ↦ ((nonzeroShortCurvesLe (y ^ (12 : ℝ))).ncard : ℤ)
  have hG : ∀ y : ℝ, 1 ≤ y → G y = ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, F (y / (m : ℝ)) := by
    intro y hy
    have hy0 : 0 ≤ y := zero_le_one.trans hy
    have hfloor_eq : ⌊(y ^ (12 : ℝ)) ^ (1 / 12 : ℝ)⌋₊ = ⌊y⌋₊ := by
      rw [← Real.rpow_mul hy0]
      norm_num
    have hnat := congrArg (Nat.cast (R := ℤ)) (ncard_nonzeroShortCurvesLe_eq_sum (y ^ (12 : ℝ)))
    rw [Nat.cast_sum, hfloor_eq] at hnat
    refine hnat.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    dsimp only [F]
    rw [Real.div_rpow hy0 (Nat.cast_nonneg m), Real.rpow_ofNat (x := (m : ℝ))]
  have hx1 : 1 ≤ X ^ (1 / 12 : ℝ) := Real.one_le_rpow hX (by positivity)
  have hinv := ArithmeticFunction.eq_sum_Icc_floor_moebius_smul_div hG hx1
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hX_rpow : (X ^ (1 / 12 : ℝ)) ^ (12 : ℝ) = X := by
    rw [← Real.rpow_mul hX0]
    norm_num
  dsimp only [F, G] at hinv
  rw [hX_rpow] at hinv
  refine hinv.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [zsmul_eq_mul, Int.cast_id, Real.div_rpow (by positivity) (Nat.cast_nonneg d), hX_rpow,
    Real.rpow_ofNat]

/-- Expanded lattice-floor Möbius formula for `#\mathcal{M}(X)`: for every $X \ge 1$,
`#\mathcal{M}(X) = \sum_{d=1}^{\lfloor X^{1/12} \rfloor} \mu(d)
  \{ (2 ⌊X^{1/3} / (d^4 2^{2/3})⌋₊ + 1) (2 ⌊X^{1/2} / (d^6 3^{3/2})⌋₊ + 1) - 1 \}`. -/
theorem cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius_floor {X : ℝ} (hX : 1 ≤ X) :
    ((minimalPairShortCurvesLe X).ncard : ℤ) =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        ArithmeticFunction.moebius d *
          (((2 * ⌊X ^ (1 / 3 : ℝ) / ((d : ℝ) ^ 4 * 2 ^ (2 / 3 : ℝ))⌋₊ + 1) *
            (2 * ⌊X ^ (1 / 2 : ℝ) / ((d : ℝ) ^ 6 * 3 ^ (3 / 2 : ℝ))⌋₊ + 1) - 1 : ℕ) : ℤ) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  rw [cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius hX]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [Finset.mem_Icc] at hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1
  have hXd_nonneg : 0 ≤ X / (d : ℝ) ^ 12 := by positivity
  rw [ncard_nonzeroShortCurvesLe hXd_nonneg]
  have h1 : (X / (d : ℝ) ^ 12) ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ) =
      X ^ (1 / 3 : ℝ) / ((d : ℝ) ^ 4 * 2 ^ (2 / 3 : ℝ)) := by
    rw [Real.div_rpow hX0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
      div_div]
    norm_num
  have h2 : (X / (d : ℝ) ^ 12) ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ) =
      X ^ (1 / 2 : ℝ) / ((d : ℝ) ^ 6 * 3 ^ (3 / 2 : ℝ)) := by
    rw [Real.div_rpow hX0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
      div_div]
    norm_num
  rw [h1, h2]

/-- Explicit lattice-box main-term approximation for $\mathcal{D}'(Y)$: for every $Y \ge 1$,
`|\#\mathcal{D}'(Y) - (2^{4/3} / 3^{3/2}) Y^{5/6}| ≤ 6 Y^{1/2}`. -/
theorem abs_cast_ncard_nonzeroShortCurvesLe_sub_le {Y : ℝ} (hY : 1 ≤ Y) :
    |((nonzeroShortCurvesLe Y).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * Y ^ (5 / 6 : ℝ)| ≤ 6 * Y ^ (1 / 2 : ℝ) := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  let u : ℝ := Y ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)
  let v : ℝ := Y ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hprod_ge_one : 1 ≤ (2 * ⌊u⌋₊ + 1) * (2 * ⌊v⌋₊ + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcast : ((nonzeroShortCurvesLe Y).ncard : ℝ) =
      (2 * (⌊u⌋₊ : ℝ) + 1) * (2 * (⌊v⌋₊ : ℝ) + 1) - 1 := by
    rw [ncard_nonzeroShortCurvesLe hY0, Nat.cast_sub hprod_ge_one]
    push_cast
    rfl
  let ε₁ : ℝ := 2 * (⌊u⌋₊ : ℝ) + 1 - 2 * u
  let ε₂ : ℝ := 2 * (⌊v⌋₊ : ℝ) + 1 - 2 * v
  have hε₁_abs : |ε₁| ≤ 1 := by
    rw [abs_le]
    have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
    have hlt_fl : u < (⌊u⌋₊ : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
    dsimp only [ε₁]
    constructor <;> linarith
  have hε₂_abs : |ε₂| ≤ 1 := by
    rw [abs_le]
    have hfl_le : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv0
    have hlt_fl : v < (⌊v⌋₊ : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one v
    dsimp only [ε₂]
    constructor <;> linarith
  have huv : 4 * u * v = (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * Y ^ (5 / 6 : ℝ) := by
    dsimp only [u, v]
    have h2 : (4 : ℝ) / 2 ^ (2 / 3 : ℝ) = 2 ^ (4 / 3 : ℝ) := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_sub (by positivity)]
      norm_num
    have hY_mul : Y ^ (1 / 3 : ℝ) * Y ^ (1 / 2 : ℝ) = Y ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hY)]
      norm_num
    calc 4 * (Y ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ)) * (Y ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ))
      _ = ((4 : ℝ) / 2 ^ (2 / 3 : ℝ)) / 3 ^ (3 / 2 : ℝ) *
            (Y ^ (1 / 3 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
      _ = (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * Y ^ (5 / 6 : ℝ) := by rw [h2, hY_mul]
  have hexpand : ((nonzeroShortCurvesLe Y).ncard : ℝ) -
      (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * Y ^ (5 / 6 : ℝ) =
      2 * u * ε₂ + 2 * v * ε₁ + (ε₁ * ε₂ - 1) := by
    rw [hcast, ← huv]
    dsimp only [ε₁, ε₂]
    ring
  have h2pow_ge : (1 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have h3pow_ge : (1 : ℝ) ≤ 3 ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have hY_one_le : (1 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := Real.one_le_rpow hY (by positivity)
  have hY_third_le_half : Y ^ (1 / 3 : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hu_le : u ≤ Y ^ (1 / 2 : ℝ) :=
    (div_le_self (by positivity) h2pow_ge).trans hY_third_le_half
  have hv_le : v ≤ Y ^ (1 / 2 : ℝ) := div_le_self (by positivity) h3pow_ge
  have hterm1 : |2 * u * ε₂| ≤ 2 * Y ^ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * u)]
    calc 2 * u * |ε₂| ≤ 2 * u * 1 := mul_le_mul_of_nonneg_left hε₂_abs (by positivity)
      _ = 2 * u := mul_one _
      _ ≤ 2 * Y ^ (1 / 2 : ℝ) := by linarith
  have hterm2 : |2 * v * ε₁| ≤ 2 * Y ^ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * v)]
    calc 2 * v * |ε₁| ≤ 2 * v * 1 := mul_le_mul_of_nonneg_left hε₁_abs (by positivity)
      _ = 2 * v := mul_one _
      _ ≤ 2 * Y ^ (1 / 2 : ℝ) := by linarith
  have hterm3 : |ε₁ * ε₂ - 1| ≤ 2 * Y ^ (1 / 2 : ℝ) := by
    have hmul_le : |ε₁ * ε₂| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul hε₁_abs hε₂_abs (abs_nonneg _) zero_le_one
    calc |ε₁ * ε₂ - 1| ≤ |ε₁ * ε₂| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 1 + 1 := by simpa using hmul_le
      _ = 2 := by norm_num
      _ ≤ 2 * Y ^ (1 / 2 : ℝ) := by linarith
  rw [hexpand]
  have htri1 := abs_add_le (2 * u * ε₂ + 2 * v * ε₁) (ε₁ * ε₂ - 1)
  have htri2 := abs_add_le (2 * u * ε₂) (2 * v * ε₁)
  linarith

/-- Explicit remainder bound for the truncated Möbius approximation to `#\mathcal{M}(X)`: for every
$X \ge 1$, subtracting the truncated Möbius sum times $X^{5/6}$ from `#\mathcal{M}(X)` is bounded
in absolute value by $6 X^{7/12}$. -/
theorem abs_cast_ncard_minimalPairShortCurvesLe_sub_sum_moebius_le {X : ℝ} (hX : 1 ≤ X) :
    |((minimalPairShortCurvesLe X).ncard : ℝ) -
        ((2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) * X ^ (5 / 6 : ℝ)| ≤
      6 * X ^ (7 / 12 : ℝ) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hcast := congrArg (Int.cast (R := ℝ))
    (cast_ncard_minimalPairShortCurvesLe_eq_sum_moebius hX)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hcast
  have hdiff : ((minimalPairShortCurvesLe X).ncard : ℝ) -
      ((2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
        ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) * X ^ (5 / 6 : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        (ArithmeticFunction.moebius d : ℝ) *
          (((nonzeroShortCurvesLe (X / (d : ℝ) ^ 12)).ncard : ℝ) -
            (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * (X / (d : ℝ) ^ 12) ^ (5 / 6 : ℝ)) := by
    rw [hcast, mul_assoc, mul_comm (∑ d ∈ _, _) (X ^ (5 / 6 : ℝ)), ← mul_assoc,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Icc] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1
    have hd10 : ((d : ℝ) ^ 12) ^ (5 / 6 : ℝ) = (d : ℝ) ^ 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, ← Real.rpow_natCast]
      norm_num
    rw [Real.div_rpow hX0 (by positivity), hd10]
    ring
  rw [hdiff]
  have hsum_le :
      |∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) *
            (((nonzeroShortCurvesLe (X / (d : ℝ) ^ 12)).ncard : ℝ) -
              (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * (X / (d : ℝ) ^ 12) ^ (5 / 6 : ℝ))| ≤
        ∑ _d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, 6 * X ^ (1 / 2 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    simp only [Finset.mem_Icc] at hd
    rw [abs_mul]
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hd_le_rpow : (d : ℝ) ≤ X ^ (1 / 12 : ℝ) :=
      (Nat.cast_le.mpr hd.2).trans (Nat.floor_le (by positivity))
    have hd12_le_X : (d : ℝ) ^ 12 ≤ X := by
      have h12 : (X ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
        norm_num
      calc (d : ℝ) ^ 12 ≤ (X ^ (1 / 12 : ℝ)) ^ 12 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_rpow 12
        _ = X := h12
    have hd12_ge_one : (1 : ℝ) ≤ (d : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast hd.1)
    have hY1 : 1 ≤ X / (d : ℝ) ^ 12 := (one_le_div (by positivity)).mpr hd12_le_X
    have hY_le_X : X / (d : ℝ) ^ 12 ≤ X := div_le_self hX0 hd12_ge_one
    have herr := (abs_cast_ncard_nonzeroShortCurvesLe_sub_le hY1).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hY_le_X (by positivity)) (by positivity))
    simpa only [one_mul] using mul_le_mul hmu herr (abs_nonneg _) zero_le_one
  refine hsum_le.trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc (⌊X ^ (1 / 12 : ℝ)⌋₊ : ℝ) * (6 * X ^ (1 / 2 : ℝ))
    _ ≤ X ^ (1 / 12 : ℝ) * (6 * X ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = 6 * (X ^ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
    _ = 6 * X ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add (zero_lt_one.trans_le hX)]; norm_num

/-- Subtracting the truncated Möbius main term from `#\mathcal{M}(X)` leaves an $O(X^{7/12})$
remainder as $X \to \infty$. -/
theorem isBigO_minimalPairShortCurvesLe_ncard_sub_sum_moebius :
    (fun X : ℝ ↦
      ((minimalPairShortCurvesLe X).ncard : ℝ) -
        ((2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) * X ^ (5 / 6 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (7 / 12 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_cast_ncard_minimalPairShortCurvesLe_sub_sum_moebius_le hX

/-- Explicit quantitative bound for the truncated Möbius Dirichlet series at $s = 10$: for every
$X \ge 1$,
`|(2^{4/3} / 3^{3/2}) \sum_{d=1}^{\lfloor X^{1/12} \rfloor} \mu(d) / d^{10} -
  2^{4/3} / (3^{3/2} \mathrm{Re}\,\zeta(10))| ≤ (10 / 9) (2^{4/3} / 3^{3/2}) X^{-9/12}`. -/
theorem abs_mul_sum_Icc_moebius_div_pow_ten_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |(2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
        (∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) -
      2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)| ≤
      ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (-9 / 12 : ℝ) := by
  have hx : 1 ≤ X ^ (1 / 12 : ℝ) := Real.one_le_rpow hX (by positivity)
  have htail := ArithmeticFunction.abs_sum_Icc_moebius_div_rpow_sub_le
    (s := (10 : ℝ)) (x := X ^ (1 / 12 : ℝ)) (by norm_num) hx
  have hsum_cast :
      (∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ (10 : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 :=
    Finset.sum_congr rfl fun d _ ↦ by rw [Real.rpow_ofNat]
  have hzeta_cast : ((10 : ℝ) : ℂ) = 10 := by norm_num
  have hrpow_exp : (X ^ (1 / 12 : ℝ)) ^ ((1 : ℝ) - 10) = X ^ (-9 / 12 : ℝ) := by
    rw [← Real.rpow_mul (zero_le_one.trans hX)]
    norm_num
  rw [hsum_cast, hzeta_cast, hrpow_exp, show (10 : ℝ) / (10 - 1) = 10 / 9 by norm_num] at htail
  have hfactor :
      (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
        (∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) -
      2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re) =
      (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
        ((∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) -
          1 / (riemannZeta 10).re) := by
    ring
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity)]
  calc (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
        |(∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) - 1 / (riemannZeta 10).re|
    _ ≤ (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) * ((10 / 9 : ℝ) * X ^ (-9 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (-9 / 12 : ℝ) := by ring

/-- Asymptotic evaluation of the truncated Möbius Dirichlet series up to $X^{1/12}$:
`(2^{4/3} / 3^{3/2}) \sum_{1 \le d \le X^{1/12}} \mu(d) / d^{10} =
  2^{4/3} / (3^{3/2} \mathrm{Re}\,\zeta(10)) + O(X^{-9/12})`. -/
theorem isBigO_mul_sum_Icc_moebius_div_pow_ten_sub :
    (fun X : ℝ ↦
      (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
        (∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10) -
      2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (-9 / 12 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_mul_sum_Icc_moebius_div_pow_ten_sub_le hX

/-- Explicit trivial bound on the Möbius partial sum up to $X^{1/12}$: for every $X \ge 0$,
`|\sum_{1 \le d \le \lfloor X^{1/12} \rfloor} \mu(d)| ≤ X^{1/12}`. -/
theorem abs_sum_Icc_moebius_le_rpow_one_twelfth {X : ℝ} (hX : 0 ≤ X) :
    |∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)| ≤
      X ^ (1 / 12 : ℝ) := by
  calc |∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)|
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ = (⌊X ^ (1 / 12 : ℝ)⌋₊ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    _ ≤ X ^ (1 / 12 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX (1 / 12 : ℝ))

/-- Trivial asymptotic bound `\sum_{1 \le d \le X^{1/12}} \mu(d) = O(X^{1/12})` on the Möbius
partial sum as $X \to \infty$. -/
theorem isBigO_sum_Icc_moebius_rpow_one_twelfth :
    (fun X : ℝ ↦ ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
  exact abs_sum_Icc_moebius_le_rpow_one_twelfth hX

/-- Leading constant $\frac{2^{4/3}}{3^{3/2} \mathrm{Re}\,\zeta(10)}$ in Brumer's asymptotic count
of elliptic curves over $\mathbb{Q}$ ordered by naive height. -/
noncomputable def brumerMainConst : ℝ :=
  2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)

theorem brumerMainConst_def :
    brumerMainConst = 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re) := by
  rfl

/-- Strict positivity of `brumerMainConst`. -/
theorem brumerMainConst_pos : 0 < brumerMainConst := by
  rw [brumerMainConst_def]
  have hzeta : 0 < (riemannZeta 10).re := by
    have hre := riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 10)
    simpa only [show ((10 : ℝ) : ℂ) = 10 by norm_num] using hre
  positivity

/-- Explicit non-asymptotic remainder bound for `#\mathcal{M}(X)` on $X \ge 1$. -/
theorem abs_cast_ncard_minimalPairShortCurvesLe_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |((minimalPairShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ)| ≤
      (6 + (10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (7 / 12 : ℝ) := by
  let S_trunc : ℝ :=
    (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) *
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10
  have h1 := abs_cast_ncard_minimalPairShortCurvesLe_sub_sum_moebius_le hX
  have h2 := abs_mul_sum_Icc_moebius_div_pow_ten_sub_le hX
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have h2_mul : |(S_trunc - 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) *
      X ^ (5 / 6 : ℝ)| ≤
      ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (7 / 12 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ X ^ (5 / 6 : ℝ))]
    calc |S_trunc - 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)| * X ^ (5 / 6 : ℝ)
      _ ≤ (((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (-9 / 12 : ℝ)) *
            X ^ (5 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) *
            (X ^ (-9 / 12 : ℝ) * X ^ (5 / 6 : ℝ)) := by ring
      _ = ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
      _ ≤ ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (7 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
            (by positivity)
  have hsplit :
      ((minimalPairShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ) =
      (((minimalPairShortCurvesLe X).ncard : ℝ) - S_trunc * X ^ (5 / 6 : ℝ)) +
        (S_trunc - 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) *
          X ^ (5 / 6 : ℝ) := by
    ring
  rw [hsplit]
  calc |(((minimalPairShortCurvesLe X).ncard : ℝ) - S_trunc * X ^ (5 / 6 : ℝ)) +
        (S_trunc - 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ)|
    _ ≤ |((minimalPairShortCurvesLe X).ncard : ℝ) - S_trunc * X ^ (5 / 6 : ℝ)| +
          |(S_trunc - 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) *
            X ^ (5 / 6 : ℝ)| := abs_add_le _ _
    _ ≤ 6 * X ^ (7 / 12 : ℝ) +
          ((10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (7 / 12 : ℝ) :=
        add_le_add h1 h2_mul
    _ = (6 + (10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) * X ^ (7 / 12 : ℝ) := by ring

/-- Asymptotic formula for minimal-pair short equations (including singular ones):
`#\mathcal{M}(X) = (2^{4/3} / (3^{3/2} \mathrm{Re}\,\zeta(10))) X^{5/6} + O(X^{7/12})`. -/
theorem isBigO_minimalPairShortCurvesLe_ncard_sub :
    (fun X : ℝ ↦
      ((minimalPairShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (7 / 12 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (6 + (10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_cast_ncard_minimalPairShortCurvesLe_sub_le hX

/-! ### Brumer's asymptotic theorem for $\#\mathcal{E}(X)$ -/

/-- Explicit non-asymptotic remainder bound for `#\mathcal{E}(X)` on $X \ge 1$. -/
theorem abs_cast_ncard_minimalShortCurvesLe_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |((minimalShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ)| ≤
      (6 + (10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) +
        2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) * X ^ (7 / 12 : ℝ) := by
  have hM := abs_cast_ncard_minimalPairShortCurvesLe_sub_le hX
  have hS : ((singularMinimalPairShortCurvesLe X).ncard : ℝ) ≤
      (2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) * X ^ (7 / 12 : ℝ) :=
    (ncard_singularMinimalPairShortCurvesLe_le (zero_le_one.trans hX)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
        (by positivity))
  have hsplit :
      ((minimalShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ) =
      (((minimalPairShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ)) -
      ((singularMinimalPairShortCurvesLe X).ncard : ℝ) := by
    rw [cast_ncard_minimalShortCurvesLe_eq_sub]
    ring
  rw [hsplit]
  have htri := abs_sub
    (((minimalPairShortCurvesLe X).ncard : ℝ) -
      (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ))
    ((singularMinimalPairShortCurvesLe X).ncard : ℝ)
  have hS_abs : |((singularMinimalPairShortCurvesLe X).ncard : ℝ)| =
      ((singularMinimalPairShortCurvesLe X).ncard : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  linarith

/-- Brumer's asymptotic formula: the number of minimal-pair integral short Weierstrass elliptic
curves over $\mathbb{Q}$ of naive height at most $X$ satisfies
`#\mathcal{E}(X) = (2^{4/3} / (3^{3/2} \mathrm{Re}\,\zeta(10))) X^{5/6} + O(X^{7/12})` as
$X \to \infty$. -/
theorem isBigO_minimalShortCurvesLe_ncard_sub :
    (fun X : ℝ ↦
      ((minimalShortCurvesLe X).ncard : ℝ) -
        (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)) * X ^ (5 / 6 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (7 / 12 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (6 + (10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) +
      2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_cast_ncard_minimalShortCurvesLe_sub_le hX

/-- Reformulation of `isBigO_minimalShortCurvesLe_ncard_sub` in terms of `brumerMainConst`. -/
theorem isBigO_minimalShortCurvesLe_ncard_sub_brumerMainConst :
    (fun X : ℝ ↦ ((minimalShortCurvesLe X).ncard : ℝ) - brumerMainConst * X ^ (5 / 6 : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (7 / 12 : ℝ)) := by
  rw [brumerMainConst_def]
  exact isBigO_minimalShortCurvesLe_ncard_sub

/-- Normalized asymptotic limit deduced from Brumer's theorem:
`#\mathcal{E}(X) / X^{5/6} \to 2^{4/3} / (3^{3/2} \mathrm{Re}\,\zeta(10))` as $X \to \infty$. -/
theorem tendsto_ncard_minimalShortCurvesLe_div_rpow :
    Filter.Tendsto
      (fun X : ℝ ↦ ((minimalShortCurvesLe X).ncard : ℝ) / X ^ (5 / 6 : ℝ))
      Filter.atTop
      (nhds (2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re))) := by
  let c : ℝ := 2 ^ (4 / 3 : ℝ) / (3 ^ (3 / 2 : ℝ) * (riemannZeta 10).re)
  let C : ℝ := 6 + (10 / 9 : ℝ) * (2 ^ (4 / 3 : ℝ) / 3 ^ (3 / 2 : ℝ)) +
    2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)
  have hbigO :
      (fun X : ℝ ↦ ((minimalShortCurvesLe X).ncard : ℝ) / X ^ (5 / 6 : ℝ) - c)
        =O[Filter.atTop] (fun X : ℝ ↦ X ^ (-1 / 4 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := zero_lt_one.trans_le hX
    have hX56_pos : 0 < X ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hdiv : ((minimalShortCurvesLe X).ncard : ℝ) / X ^ (5 / 6 : ℝ) - c =
        (((minimalShortCurvesLe X).ncard : ℝ) - c * X ^ (5 / 6 : ℝ)) / X ^ (5 / 6 : ℝ) := by
      field_simp [hX56_pos.ne']
    rw [hdiv, abs_div, abs_of_nonneg hX56_pos.le, div_le_iff₀ hX56_pos]
    calc |((minimalShortCurvesLe X).ncard : ℝ) - c * X ^ (5 / 6 : ℝ)|
      _ ≤ C * X ^ (7 / 12 : ℝ) := abs_cast_ncard_minimalShortCurvesLe_sub_le hX
      _ = C * (X ^ (-1 / 4 : ℝ) * X ^ (5 / 6 : ℝ)) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
      _ = C * X ^ (-1 / 4 : ℝ) * X ^ (5 / 6 : ℝ) := by ring
  have hlim_zero : Filter.Tendsto (fun X : ℝ ↦ X ^ (-1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hsub_zero := hbigO.trans_tendsto hlim_zero
  simpa only [sub_add_cancel, zero_add] using hsub_zero.add_const c

/-- Reformulation of `tendsto_ncard_minimalShortCurvesLe_div_rpow` in terms of `brumerMainConst`. -/
theorem tendsto_ncard_minimalShortCurvesLe_div_rpow_brumerMainConst :
    Filter.Tendsto
      (fun X : ℝ ↦ ((minimalShortCurvesLe X).ncard : ℝ) / X ^ (5 / 6 : ℝ))
      Filter.atTop (nhds brumerMainConst) := by
  rw [brumerMainConst_def]
  exact tendsto_ncard_minimalShortCurvesLe_div_rpow

end Papers.arxiv_2411_13526

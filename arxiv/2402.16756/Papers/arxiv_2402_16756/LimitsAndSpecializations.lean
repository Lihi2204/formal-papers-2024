module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Daniels, Nghiem V. Nguyen, "Exact
   Jacobi elliptic solutions of the $abcd$-system", arXiv:2402.16756,
   https://arxiv.org/abs/2402.16756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16756.CaseCNonzero
public import Papers.arxiv_2402_16756.CaseCZero

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Parameter Specializations, $c \to 0$ Limit, and Solitary-Wave Limits

This module formalizes the interconnections among the exact traveling-wave families of the
Boussinesq $abcd$-system and their solitary-wave degenerations as the elliptic modulus $m \to 1^-$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16756.tendsto_soln412_bottom_c_zero`: convergence of the bottom-sign
  $c \ne 0$ family `(soln412J, soln412K)` to the second-degree $c = 0$ family `(soln422J, soln422K)`
  as $c \to 0$ ($c \ne 0$) whenever $\sigma(b - 2d) > 0$ and $d \ne 0$.
* `Papers.arxiv_2402_16756.soln412_top_at_zero_eq_soln43`,
  `Papers.arxiv_2402_16756.soln412_bottom_at_a_zero_eq_soln43`,
  `Papers.arxiv_2402_16756.soln422_at_a_zero_eq_soln43`: the three algebraic specializations
  recovering the semi-trivial solution `(soln43J, soln43K)`.
* `Papers.arxiv_2402_16756.solitary412_isAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.solitary422_isAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.solitary421_isAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.solitary43_isAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.solitary411_isAbcdOdeSolution`: exact hyperbolic secant
  solitary-wave profiles obtained at $m = 1$, together with their $m \to 1^-$ convergence
  theorems (`tendsto_soln412_solitary`, `tendsto_soln422_solitary`, `tendsto_soln421_solitary`,
  `tendsto_soln43_solitary`) and parameter checks (`fig51a_valid`, `fig51b_valid`,
  `fig52a_valid`, `fig52b_valid`).

## Source correspondence

* Section 5 (`Conclusion`, `abcdsystem.tex` lines 1364–1484):
  - `tendsto_soln412_bottom_c_zero`: limit as $c \to 0$ of solution \eqref{soln:4.1.2} (bottom
    signs) to solution \eqref{soln:4.2.2} when $\sigma(b - 2d) > 0$.
  - `soln412_top_at_zero_eq_soln43`, `soln412_bottom_at_a_zero_eq_soln43`,
    `soln422_at_a_zero_eq_soln43`: the three specializations to solution \eqref{soln:4.3}.
  - `solitary412_isAbcdOdeSolution`, `solitary422_isAbcdOdeSolution`,
    `solitary421_isAbcdOdeSolution`, `solitary43_isAbcdOdeSolution`,
    `solitary411_isAbcdOdeSolution` and `tendsto_soln*_solitary`: solitary-wave forms
    \eqref{soli-wave-form-1}, \eqref{soli-wave-form-2}, and \eqref{soli-wave-form-3} at $m = 1$
    and as $m \to 1^-$.
  - `fig51a_valid`, `fig51b_valid`, `fig52a_valid`, `fig52b_valid`: parameter captions of
    Figures \ref{soli_4.1.2}, \ref{soli_4.2.2}, \ref{soli_4.2.1}, and \ref{soli_4.1.1}.

## Formalization Notes

* In Section 5 (`abcdsystem.tex` line 1427), the solitary-wave form \eqref{soli-wave-form-2}
  evaluates \eqref{soln:4.2.1} at $m = 1$; `solitary421_isAbcdOdeSolution` uses the repaired $-8$
  leading numerator coefficient in $j_0$ from `soln421J`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16756

open TauCeti.Real Filter
open scoped Topology

/-! ### Limit `c → 0` from the bottom-sign `c ≠ 0` family to the second-degree `c = 0` family -/

private lemma tendsto_sqrt_disc_zero (a u : ℝ) (hu : 0 < u) :
    Tendsto (fun c : ℝ ↦ √(8 * a * c + u ^ 2)) (𝓝 0) (𝓝 u) := by
  have hcont : Continuous (fun c : ℝ ↦ √(8 * a * c + u ^ 2)) := by fun_prop
  simpa [Real.sqrt_sq hu.le] using (hcont.tendsto 0)

private lemma tendsto_sqrt_disc_slope (a u : ℝ) (hu : 0 < u) :
    Tendsto (fun c : ℝ ↦ (√(8 * a * c + u ^ 2) - u) / c) (𝓝[≠] 0) (𝓝 (4 * a / u)) := by
  have hcont_g : Continuous (fun c : ℝ ↦ (8 * a) / (√(8 * a * c + u ^ 2) + u)) := by
    refine Continuous.div continuous_const ((by fun_prop : Continuous fun c ↦
      √(8 * a * c + u ^ 2) + u)) fun c ↦ ?_
    have h1 : 0 ≤ √(8 * a * c + u ^ 2) := Real.sqrt_nonneg _
    linarith
  have hlim_g : Tendsto (fun c : ℝ ↦ (8 * a) / (√(8 * a * c + u ^ 2) + u))
      (𝓝[≠] 0) (𝓝 (4 * a / u)) := by
    have h0 : (8 * a) / (√(8 * a * (0 : ℝ) + u ^ 2) + u) = 4 * a / u := by
      rw [mul_zero, zero_add, Real.sqrt_sq hu.le]
      field_simp [hu.ne']
      ring
    rw [← h0]
    exact (hcont_g.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim_g.congr' ?_
  have hev : ∀ᶠ c : ℝ in 𝓝[≠] 0, 0 < 8 * a * c + u ^ 2 := by
    have hcont : Continuous (fun c : ℝ ↦ 8 * a * c + u ^ 2) := by fun_prop
    have hpos0 : 0 < 8 * a * (0 : ℝ) + u ^ 2 := by
      simpa using sq_pos_of_pos hu
    exact ((hcont.tendsto 0).eventually (lt_mem_nhds hpos0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with c hc hne
  have hpos_sum : √(8 * a * c + u ^ 2) + u ≠ 0 := by
    have h1 : 0 ≤ √(8 * a * c + u ^ 2) := Real.sqrt_nonneg _
    linarith
  have hsq : √(8 * a * c + u ^ 2) ^ 2 = 8 * a * c + u ^ 2 := Real.sq_sqrt hc.le
  rw [div_eq_div_iff hpos_sum hne]
  linear_combination -hsq

private def num412K0Reduced (a d lam m sig c gc : ℝ) (b : ℝ) : ℝ :=
  -64 * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 + 32 * d ^ 2 * lam ^ 2 * sig ^ 2 +
    8 * d * sig ^ 2 - 4 * a - 32 * a * c * lam ^ 2 * m ^ 2 + 16 * a * lam ^ 2 * c +
    sig * gc *
      (8 * b * c * lam ^ 2 * m ^ 2 + 16 * c * d * lam ^ 2 * m ^ 2 -
        4 * b * c * lam ^ 2 - 8 * c * d * lam ^ 2 + b - 2 * c)

private def den412K0Reduced (d sig c gc : ℝ) : ℝ :=
  2 * (4 * d * sig - c * gc)

private def num412J0Reduced (a b d lam m sig c gc : ℝ) : ℝ :=
  -64 * a * b * d * lam ^ 2 * m ^ 2 * sig ^ 2 + 32 * a * b * d * lam ^ 2 * sig ^ 2 -
    32 * a * b ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 + 16 * a * b ^ 2 * lam ^ 2 * sig ^ 2 -
    128 * a * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 + 64 * a * d ^ 2 * lam ^ 2 * sig ^ 2 -
    32 * d ^ 2 * sig ^ 2 + 8 * a ^ 2 - 64 * a ^ 2 * c * lam ^ 2 * m ^ 2 +
    32 * a ^ 2 * c * lam ^ 2 - 16 * a * c +
    (1 / 2) * b ^ 2 * sig ^ 2 * gc ^ 2 +
    sig * gc *
      (8 * b ^ 3 * lam ^ 2 * m ^ 2 * sig ^ 2 + 32 * a * b * c * lam ^ 2 * m ^ 2 +
        32 * a * c * d * lam ^ 2 * m ^ 2 - 4 * b ^ 3 * lam ^ 2 * sig ^ 2 -
        16 * a * b * c * lam ^ 2 - 16 * a * c * d * lam ^ 2 - 4 * a * b + 4 * b * c + 8 * c * d)

private def den412J0Reduced (a b d sig c gc : ℝ) : ℝ :=
  4 * (4 * a * c + 8 * d ^ 2 * sig ^ 2 - sig * (b + 2 * d) * c * gc)

private lemma soln412K_zero_eq_reduced {a b c d lam m sig : ℝ} (hc : c ≠ 0) :
    soln412K a b c d lam m sig (-1) 0 =
      num412K0Reduced a d lam m sig c
        ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c) b /
      den412K0Reduced d sig c
        ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c) := by
  generalize hgc_def : (√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c = gc
  have hgc : gc * c = √(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d) := by
    rw [← hgc_def]
    exact div_mul_cancel₀ _ hc
  have hR : √(8 * a * c + (sig * (b - 2 * d)) ^ 2) = sig * (b - 2 * d) + gc * c := by linarith
  have hden : 2 * c * (sig * (b + 2 * d) + -1 * √(8 * a * c + (sig * (b - 2 * d)) ^ 2)) =
      c * den412K0Reduced d sig c gc := by
    rw [hR]
    dsimp [den412K0Reduced]
    ring
  have hnum :
      -8 * b ^ 2 * c * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * c * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * a * c ^ 2 * lam ^ 2 * m ^ 2 +
        4 * b ^ 2 * c * lam ^ 2 * sig ^ 2 +
        16 * c * d ^ 2 * lam ^ 2 * sig ^ 2 +
        16 * a * lam ^ 2 * c ^ 2 -
        b ^ 2 * sig ^ 2 +
        2 * b * c * sig ^ 2 +
        2 * b * d * sig ^ 2 +
        4 * c * d * sig ^ 2 -
        4 * a * c -
        sig * (-1 * √(8 * a * c + (sig * (b - 2 * d)) ^ 2)) *
          (8 * b * c * lam ^ 2 * m ^ 2 + 16 * c * d * lam ^ 2 * m ^ 2 -
            4 * b * c * lam ^ 2 - 8 * c * d * lam ^ 2 + b - 2 * c) =
      c * num412K0Reduced a d lam m sig c gc b := by
    rw [hR]
    dsimp [num412K0Reduced]
    ring
  have hsig_eq : sig ^ 2 * (b - 2 * d) ^ 2 = (sig * (b - 2 * d)) ^ 2 := by ring
  simp only [soln412K_zero, hsig_eq, one_div, hden, hnum]
  rw [inv_mul_eq_div, mul_div_mul_left _ _ hc]

private lemma soln412J_zero_eq_reduced {a b c d lam m sig : ℝ} (hc : c ≠ 0)
    (hsq_nonneg : 0 ≤ 8 * a * c + (sig * (b - 2 * d)) ^ 2) :
    soln412J a b c d lam m sig (-1) 0 =
      num412J0Reduced a b d lam m sig c
        ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c) /
      den412J0Reduced a b d sig c
        ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c) := by
  generalize hgc_def : (√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c = gc
  have hgc : gc * c = √(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d) := by
    rw [← hgc_def]
    exact div_mul_cancel₀ _ hc
  have hR : √(8 * a * c + (sig * (b - 2 * d)) ^ 2) = sig * (b - 2 * d) + gc * c := by linarith
  have hquad : 2 * sig * (b - 2 * d) * gc + c * gc ^ 2 = 8 * a := by
    have hsq := Real.sq_sqrt hsq_nonneg
    rw [hR] at hsq
    have hmul : c * (2 * sig * (b - 2 * d) * gc + c * gc ^ 2 - 8 * a) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)
  have hden :
      4 * c ^ 2 * (4 * a * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) +
        sig * (b + 2 * d) * (-1 * √(8 * a * c + (sig * (b - 2 * d)) ^ 2))) =
      c ^ 2 * den412J0Reduced a b d sig c gc := by
    rw [hR]
    dsimp [den412J0Reduced]
    ring
  have hnum :
      -8 * b ^ 4 * c * lam ^ 2 * m ^ 2 * sig ^ 4 +
        16 * b ^ 3 * c * d * lam ^ 2 * m ^ 2 * sig ^ 4 -
        64 * a * b ^ 2 * c ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 -
        32 * a * b * c ^ 2 * d * lam ^ 2 * m ^ 2 * sig ^ 2 -
        64 * a * c ^ 2 * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 +
        4 * b ^ 4 * c * lam ^ 2 * sig ^ 4 -
        8 * b ^ 3 * c * d * lam ^ 2 * sig ^ 4 -
        64 * a ^ 2 * c ^ 3 * lam ^ 2 * m ^ 2 +
        32 * a * b ^ 2 * c ^ 2 * lam ^ 2 * sig ^ 2 +
        16 * a * b * c ^ 2 * d * lam ^ 2 * sig ^ 2 +
        32 * a * c ^ 2 * d ^ 2 * lam ^ 2 * sig ^ 2 +
        b ^ 4 * sig ^ 4 -
        4 * b ^ 3 * d * sig ^ 4 +
        4 * b ^ 2 * d ^ 2 * sig ^ 4 +
        32 * a ^ 2 * c ^ 3 * lam ^ 2 +
        8 * a * b ^ 2 * c * sig ^ 2 -
        8 * a * b * c * d * sig ^ 2 -
        4 * b ^ 2 * c ^ 2 * sig ^ 2 -
        16 * c ^ 2 * d ^ 2 * sig ^ 2 +
        8 * a ^ 2 * c ^ 2 -
        16 * a * c ^ 3 -
        sig * (-1 * √(8 * a * c + (sig * (b - 2 * d)) ^ 2)) *
          (8 * b ^ 3 * c * lam ^ 2 * m ^ 2 * sig ^ 2 +
            32 * a * b * c ^ 2 * lam ^ 2 * m ^ 2 +
            32 * a * c ^ 2 * d * lam ^ 2 * m ^ 2 -
            4 * b ^ 3 * c * lam ^ 2 * sig ^ 2 -
            16 * a * b * c ^ 2 * lam ^ 2 -
            16 * a * c ^ 2 * d * lam ^ 2 -
            b ^ 3 * sig ^ 2 +
            2 * b ^ 2 * d * sig ^ 2 -
            4 * a * b * c +
            4 * b * c ^ 2 +
            8 * c ^ 2 * d) =
      c ^ 2 * num412J0Reduced a b d lam m sig c gc := by
    rw [hR]
    dsimp [num412J0Reduced]
    linear_combination -((1 / 2) * b ^ 2 * c * sig ^ 2) * hquad
  have hsig_eq : sig ^ 2 * (b - 2 * d) ^ 2 = (sig * (b - 2 * d)) ^ 2 := by ring
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simp only [soln412J_zero, hsig_eq, one_div, hden, hnum]
  rw [inv_mul_eq_div, mul_div_mul_left _ _ hc2]

private lemma tendsto_soln412_bottom_k2 {a b d lam m sig : ℝ} (hu : 0 < sig * (b - 2 * d)) :
    Tendsto (fun c : ℝ ↦ soln412K a b c d lam m sig (-1) 2) (𝓝[≠] 0)
      (𝓝 (soln422K a b d lam m sig 2)) := by
  set u := sig * (b - 2 * d)
  have h1 : Tendsto (fun c : ℝ ↦
      3 * lam ^ 2 * m ^ 2 * (sig * (b + 2 * d) + (-1) * √(8 * a * c + u ^ 2)))
      (𝓝[≠] 0) (𝓝 (3 * lam ^ 2 * m ^ 2 * (sig * (b + 2 * d) + (-1) * u))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_sqrt_disc_zero a u hu).mono_left nhdsWithin_le_nhds))).const_mul _
  have heq : 3 * lam ^ 2 * m ^ 2 * (sig * (b + 2 * d) + (-1) * u) = soln422K a b d lam m sig 2 := by
    simp only [u, soln422K_two]
    ring
  have hsig_eq : sig ^ 2 * (b - 2 * d) ^ 2 = u ^ 2 := by
    dsimp [u]
    ring
  simp only [soln412K_two, hsig_eq]
  rw [← heq]
  exact h1

private lemma tendsto_soln412_bottom_j2 {a b d lam m sig : ℝ} (hu : 0 < sig * (b - 2 * d)) :
    Tendsto (fun c : ℝ ↦ soln412J a b c d lam m sig (-1) 2) (𝓝[≠] 0)
      (𝓝 (soln422J a b d lam m sig 2)) := by
  set u := sig * (b - 2 * d)
  have hsig : sig ≠ 0 := left_ne_zero_of_mul hu.ne'
  have hbd : b - 2 * d ≠ 0 := right_ne_zero_of_mul hu.ne'
  have hlim : Tendsto (fun c : ℝ ↦
      (3 * lam ^ 2 * m ^ 2 / 2) * (4 * a - b * sig * ((√(8 * a * c + u ^ 2) - u) / c)))
      (𝓝[≠] 0) (𝓝 ((3 * lam ^ 2 * m ^ 2 / 2) * (4 * a - b * sig * (4 * a / u)))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_sqrt_disc_slope a u hu))).const_mul _
  have heq : (3 * lam ^ 2 * m ^ 2 / 2) * (4 * a - b * sig * (4 * a / u)) =
      soln422J a b d lam m sig 2 := by
    simp only [u, soln422J_two]
    field_simp [hsig, hbd]
    ring
  have hsig_eq : sig ^ 2 * (b - 2 * d) ^ 2 = u ^ 2 := by
    dsimp [u]
    ring
  rw [← heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hne
  simp only [soln412J_two, hsig_eq, u]
  apply mul_right_cancel₀ hne
  have hdiv : (√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c * c =
      √(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d) :=
    div_mul_cancel₀ _ hne
  calc
    (3 * lam ^ 2 * m ^ 2 / 2 * (4 * a - b * sig * ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) -
          sig * (b - 2 * d)) / c))) * c =
      (3 * lam ^ 2 * m ^ 2 / 2) * (4 * a * c - b * sig * (√(8 * a * c + (sig * (b - 2 * d)) ^ 2) -
          sig * (b - 2 * d))) := by
      linear_combination -(3 * lam ^ 2 * m ^ 2 / 2 * b * sig) * hdiv
    _ = (3 * lam ^ 2 * m ^ 2 / (2 * c) * (4 * a * c + b * sig ^ 2 * (b - 2 * d) +
          b * sig * (-1 * √(8 * a * c + (sig * (b - 2 * d)) ^ 2)))) * c := by
      have hc : (3 * lam ^ 2 * m ^ 2 / (2 * c)) * c = 3 * lam ^ 2 * m ^ 2 / 2 := by
        rw [← div_div, div_mul_cancel₀ _ hne]
      linear_combination
        -(4 * a * c + b * sig ^ 2 * (b - 2 * d) +
            b * sig * (-1 * √(8 * a * c + (sig * (b - 2 * d)) ^ 2))) * hc

private lemma tendsto_soln412_bottom_k0 {a b d lam m sig : ℝ}
    (hu : 0 < sig * (b - 2 * d)) (hd : d ≠ 0) :
    Tendsto (fun c : ℝ ↦ soln412K a b c d lam m sig (-1) 0) (𝓝[≠] 0)
      (𝓝 (soln422K a b d lam m sig 0)) := by
  set u := sig * (b - 2 * d)
  have hsig : sig ≠ 0 := left_ne_zero_of_mul hu.ne'
  have hbd : b - 2 * d ≠ 0 := right_ne_zero_of_mul hu.ne'
  let g := fun c : ℝ ↦ (√(8 * a * c + u ^ 2) - u) / c
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 (4 * a / u)) := tendsto_sqrt_disc_slope a u hu
  have hid : Tendsto (fun c : ℝ ↦ c) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hQ0_ne : den412K0Reduced d sig 0 (4 * a / u) ≠ 0 := by
    dsimp [den412K0Reduced]
    simp only [zero_mul, sub_zero]
    exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hd) hsig)
  have hPcont : Continuous (fun p : ℝ × ℝ ↦ num412K0Reduced a d lam m sig p.1 p.2 b) := by
    unfold num412K0Reduced
    repeat
      first
      | apply Continuous.add
      | apply Continuous.mul
      | apply Continuous.neg
      | exact continuous_const
      | exact continuous_fst
      | exact continuous_snd
  have hQcont : Continuous (fun p : ℝ × ℝ ↦ den412K0Reduced d sig p.1 p.2) := by
    unfold den412K0Reduced
    repeat
      first
      | apply Continuous.add
      | apply Continuous.mul
      | apply Continuous.neg
      | exact continuous_const
      | exact continuous_fst
      | exact continuous_snd
  have hP : Tendsto (fun c ↦ num412K0Reduced a d lam m sig c (g c) b) (𝓝[≠] 0)
      (𝓝 (num412K0Reduced a d lam m sig 0 (4 * a / u) b)) :=
    (hPcont.tendsto (0, 4 * a / u)).comp (hid.prodMk_nhds hg)
  have hQ : Tendsto (fun c ↦ den412K0Reduced d sig c (g c)) (𝓝[≠] 0)
      (𝓝 (den412K0Reduced d sig 0 (4 * a / u))) :=
    (hQcont.tendsto (0, 4 * a / u)).comp (hid.prodMk_nhds hg)
  have hratio : num412K0Reduced a d lam m sig 0 (4 * a / u) b /
      den412K0Reduced d sig 0 (4 * a / u) = soln422K a b d lam m sig 0 := by
    dsimp [num412K0Reduced, den412K0Reduced, u]
    have hgc : 4 * a / (sig * (b - 2 * d)) * (sig * (b - 2 * d)) = 4 * a :=
      div_mul_cancel₀ _ (mul_ne_zero hsig hbd)
    rw [div_eq_div_iff (by
        simp only [zero_mul, sub_zero]
        exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
          (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hd) hsig))
      (mul_ne_zero hsig hbd)]
    apply mul_right_cancel₀ (mul_ne_zero hsig hbd)
    linear_combination (sig * b * (sig * (b - 2 * d))) * hgc
  rw [← hratio]
  refine (hP.div hQ hQ0_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hne
  exact (soln412K_zero_eq_reduced hne).symm

private lemma num412J0Reduced_ratio {a b d lam m sig : ℝ}
    (hsig : sig ≠ 0) (hbd : b - 2 * d ≠ 0) (hd : d ≠ 0) :
    num412J0Reduced a b d lam m sig 0 (4 * a / (sig * (b - 2 * d))) /
      den412J0Reduced a b d sig 0 (4 * a / (sig * (b - 2 * d))) = soln422J a b d lam m sig 0 := by
  dsimp [num412J0Reduced, den412J0Reduced]
  have hgc : 4 * a / (sig * (b - 2 * d)) * (sig * (b - 2 * d)) = 4 * a :=
    div_mul_cancel₀ _ (mul_ne_zero hsig hbd)
  have hgc2 : (4 * a / (sig * (b - 2 * d))) ^ 2 * (sig * (b - 2 * d)) ^ 2 = (4 * a) ^ 2 := by
    linear_combination (4 * a / (sig * (b - 2 * d)) * (sig * (b - 2 * d)) + 4 * a) * hgc
  have hsq_u : sig ^ 2 * (b - 2 * d) ^ 2 = (sig * (b - 2 * d)) ^ 2 := by ring
  rw [div_eq_div_iff (by
      simp only [mul_zero, zero_mul, sub_zero]
      positivity)
    (mul_ne_zero (pow_ne_zero 2 hsig) (pow_ne_zero 2 hbd))]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, hsq_u]
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hsig hbd))
  generalize hA_def :
    (-64 * a * b * d * lam ^ 2 * m ^ 2 * sig ^ 2 + 32 * a * b * d * lam ^ 2 * sig ^ 2 -
      32 * a * b ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 + 16 * a * b ^ 2 * lam ^ 2 * sig ^ 2 -
      128 * a * d ^ 2 * lam ^ 2 * m ^ 2 * sig ^ 2 + 64 * a * d ^ 2 * lam ^ 2 * sig ^ 2 -
      32 * d ^ 2 * sig ^ 2 + 8 * a ^ 2) = A
  generalize hB_def :
    (8 * b ^ 3 * lam ^ 2 * m ^ 2 * sig ^ 2 - 4 * b ^ 3 * lam ^ 2 * sig ^ 2 - 4 * a * b) = B
  suffices hpoly :
      A * (sig * (b - 2 * d)) ^ 2 + (1 / 2) * b ^ 2 * sig ^ 2 * (4 * a) ^ 2 +
        sig * (4 * a) * B * (sig * (b - 2 * d)) =
      (a ^ 2 - sig ^ 2 * (b - 2 * d) *
          (b - 2 * d * (1 + 2 * a * lam ^ 2 * (2 * m ^ 2 - 1)))) *
        (4 * (8 * d ^ 2 * sig ^ 2)) by
    have hpoly' :
        (A * (sig * (b - 2 * d)) ^ 2 + (1 / 2) * b ^ 2 * sig ^ 2 * (4 * a) ^ 2 +
            sig * (4 * a) * B * (sig * (b - 2 * d))) *
          (sig * (b - 2 * d)) ^ 2 =
        ((a ^ 2 - sig ^ 2 * (b - 2 * d) *
              (b - 2 * d * (1 + 2 * a * lam ^ 2 * (2 * m ^ 2 - 1)))) *
            (4 * (8 * d ^ 2 * sig ^ 2))) *
          (sig * (b - 2 * d)) ^ 2 :=
      congrArg (· * (sig * (b - 2 * d)) ^ 2) hpoly
    linear_combination
      ((1 / 2) * b ^ 2 * sig ^ 2 * (sig * (b - 2 * d)) ^ 2) * hgc2 +
      (sig * B * (sig * (b - 2 * d)) ^ 2 * (sig * (b - 2 * d))) * hgc + hpoly'
  rw [← hA_def, ← hB_def]
  ring

private lemma tendsto_num412J0Reduced (a b d lam m sig c₀ gc₀ : ℝ)
    {c gc : ℝ → ℝ} (hc : Tendsto c (𝓝[≠] 0) (𝓝 c₀)) (hgc : Tendsto gc (𝓝[≠] 0) (𝓝 gc₀)) :
    Tendsto (fun t ↦ num412J0Reduced a b d lam m sig (c t) (gc t))
      (𝓝[≠] 0) (𝓝 (num412J0Reduced a b d lam m sig c₀ gc₀)) := by
  unfold num412J0Reduced
  repeat
    first
    | apply Tendsto.add
    | apply Tendsto.mul
    | apply Tendsto.neg
    | exact tendsto_const_nhds
    | exact hc
    | exact hgc

private lemma tendsto_den412J0Reduced (a b d sig c₀ gc₀ : ℝ)
    {c gc : ℝ → ℝ} (hc : Tendsto c (𝓝[≠] 0) (𝓝 c₀)) (hgc : Tendsto gc (𝓝[≠] 0) (𝓝 gc₀)) :
    Tendsto (fun t ↦ den412J0Reduced a b d sig (c t) (gc t))
      (𝓝[≠] 0) (𝓝 (den412J0Reduced a b d sig c₀ gc₀)) := by
  unfold den412J0Reduced
  repeat
    first
    | apply Tendsto.add
    | apply Tendsto.mul
    | apply Tendsto.neg
    | exact tendsto_const_nhds
    | exact hc
    | exact hgc

private lemma tendsto_num412J0Reduced_div {a b d lam m sig : ℝ}
    (hu : 0 < sig * (b - 2 * d)) (hd : d ≠ 0) :
    Tendsto
      (fun c : ℝ ↦
        num412J0Reduced a b d lam m sig c
            ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c) /
          den412J0Reduced a b d sig c
            ((√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c))
      (𝓝[≠] 0)
      (𝓝 (num412J0Reduced a b d lam m sig 0 (4 * a / (sig * (b - 2 * d))) /
        den412J0Reduced a b d sig 0 (4 * a / (sig * (b - 2 * d))))) := by
  have hsig : sig ≠ 0 := left_ne_zero_of_mul hu.ne'
  have hg : Tendsto (fun c : ℝ ↦ (√(8 * a * c + (sig * (b - 2 * d)) ^ 2) - sig * (b - 2 * d)) / c)
      (𝓝[≠] 0) (𝓝 (4 * a / (sig * (b - 2 * d)))) :=
    tendsto_sqrt_disc_slope a (sig * (b - 2 * d)) hu
  have hid : Tendsto (fun c : ℝ ↦ c) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hD0_ne : den412J0Reduced a b d sig 0 (4 * a / (sig * (b - 2 * d))) ≠ 0 := by
    dsimp [den412J0Reduced]
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  exact (tendsto_num412J0Reduced a b d lam m sig 0 (4 * a / (sig * (b - 2 * d))) hid hg).div
    (tendsto_den412J0Reduced a b d sig 0 (4 * a / (sig * (b - 2 * d))) hid hg) hD0_ne

private lemma tendsto_soln412_bottom_j0 {a b d lam m sig : ℝ}
    (hu : 0 < sig * (b - 2 * d)) (hd : d ≠ 0) :
    Tendsto (fun c : ℝ ↦ soln412J a b c d lam m sig (-1) 0) (𝓝[≠] 0)
      (𝓝 (soln422J a b d lam m sig 0)) := by
  have hsig : sig ≠ 0 := left_ne_zero_of_mul hu.ne'
  have hbd : b - 2 * d ≠ 0 := right_ne_zero_of_mul hu.ne'
  have hev : ∀ᶠ c : ℝ in 𝓝[≠] 0, 0 ≤ 8 * a * c + (sig * (b - 2 * d)) ^ 2 := by
    have hcont : Continuous (fun c : ℝ ↦ 8 * a * c + (sig * (b - 2 * d)) ^ 2) := by fun_prop
    have hpos0 : 0 < 8 * a * (0 : ℝ) + (sig * (b - 2 * d)) ^ 2 := by
      simpa using sq_pos_of_pos hu
    exact (((hcont.tendsto 0).eventually (lt_mem_nhds hpos0)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h ↦ h.le
  have hlim : Tendsto (fun c : ℝ ↦ soln412J a b c d lam m sig (-1) 0) (𝓝[≠] 0)
      (𝓝 (num412J0Reduced a b d lam m sig 0 (4 * a / (sig * (b - 2 * d))) /
        den412J0Reduced a b d sig 0 (4 * a / (sig * (b - 2 * d))))) := by
    refine (tendsto_num412J0Reduced_div hu hd).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with c hc_nonneg hne
    exact (soln412J_zero_eq_reduced hne hc_nonneg).symm
  have hratio :
      num412J0Reduced a b d lam m sig 0 (4 * a / (sig * (b - 2 * d))) /
        den412J0Reduced a b d sig 0 (4 * a / (sig * (b - 2 * d))) =
      soln422J a b d lam m sig 0 :=
    num412J0Reduced_ratio (a := a) (b := b) (d := d) (lam := lam) (m := m) (sig := sig)
      hsig hbd hd
  rwa [hratio] at hlim

/-- As `c → 0` (`c ≠ 0`), the bottom-sign `c ≠ 0` family `(soln412J, soln412K)` converges
coefficientwise and pointwise in `ξ` to the second-degree `c = 0` family `(soln422J, soln422K)`
whenever `0 < sig * (b - 2 * d)` and `d ≠ 0`. -/
theorem tendsto_soln412_bottom_c_zero {a b d lam m sig : ℝ}
    (hu : 0 < sig * (b - 2 * d)) (hd : d ≠ 0) (ξ : ℝ) :
    Tendsto (fun c : ℝ ↦ cnoidalEval (soln412J a b c d lam m sig (-1)) 2 lam m ξ)
        (𝓝[≠] 0) (𝓝 (cnoidalEval (soln422J a b d lam m sig) 2 lam m ξ)) ∧
      Tendsto (fun c : ℝ ↦ cnoidalEval (soln412K a b c d lam m sig (-1)) 2 lam m ξ)
        (𝓝[≠] 0) (𝓝 (cnoidalEval (soln422K a b d lam m sig) 2 lam m ξ)) := by
  have hj0 := tendsto_soln412_bottom_j0 (a := a) (b := b) (d := d) (lam := lam) (m := m)
    (sig := sig) hu hd
  have hj2 := tendsto_soln412_bottom_j2 (a := a) (b := b) (d := d) (lam := lam) (m := m)
    (sig := sig) hu
  have hk0 := tendsto_soln412_bottom_k0 (a := a) (b := b) (d := d) (lam := lam) (m := m)
    (sig := sig) hu hd
  have hk2 := tendsto_soln412_bottom_k2 (a := a) (b := b) (d := d) (lam := lam) (m := m)
    (sig := sig) hu
  simp only [cnoidalEval_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, pow_one, soln412J_one, soln422J_one, soln412K_one, soln422K_one,
    zero_mul, add_zero]
  exact ⟨hj0.add (hj2.mul tendsto_const_nhds), hk0.add (hk2.mul tendsto_const_nhds)⟩

/-! ### Three algebraic specializations recovering the semi-trivial solution -/

/-- Evaluating the top-sign `c ≠ 0` family at `a = b = 0` when `0 < d * sig` and `c ≠ 0`
recovers the semi-trivial solution `(soln43J, soln43K)`. -/
theorem soln412_top_at_zero_eq_soln43 {c d lam m sig : ℝ}
    (hc : c ≠ 0) (hds : 0 < d * sig) :
    soln412J 0 0 c d lam m sig 1 = soln43J ∧
      soln412K 0 0 c d lam m sig 1 = soln43K d lam m sig := by
  have hd : d ≠ 0 := left_ne_zero_of_mul hds.ne'
  have hsig : sig ≠ 0 := right_ne_zero_of_mul hds.ne'
  have hsqrt : √(8 * (0 : ℝ) * c + sig ^ 2 * (0 - 2 * d) ^ 2) = 2 * (d * sig) := by
    have heq : 8 * (0 : ℝ) * c + sig ^ 2 * (0 - 2 * d) ^ 2 = (2 * (d * sig)) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  constructor
  · ext r
    rcases r with _ | _ | _ | r
    · simp only [soln412J_zero, soln43J_zero, hsqrt]
      field_simp [hc, hd, hsig]
      ring_nf
      field_simp [hd, hsig]
    · simp
    · simp
    · simp
  · ext r
    rcases r with _ | _ | _ | r
    · simp only [soln412K_zero, soln43K_zero, hsqrt]
      field_simp [hc, hd, hsig]
      ring
    · simp
    · rw [soln412K_two, soln43K_two, hsqrt]
      ring
    · simp

/-- Evaluating the bottom-sign `c ≠ 0` family at `a = 0` when `0 < sig * (b - 2 * d)`, `c ≠ 0`,
and `d ≠ 0` recovers the semi-trivial solution `(soln43J, soln43K)`. -/
theorem soln412_bottom_at_a_zero_eq_soln43 {b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hu : 0 < sig * (b - 2 * d)) :
    soln412J 0 b c d lam m sig (-1) = soln43J ∧
      soln412K 0 b c d lam m sig (-1) = soln43K d lam m sig := by
  have hsig : sig ≠ 0 := left_ne_zero_of_mul hu.ne'
  have hsqrt : √(8 * (0 : ℝ) * c + sig ^ 2 * (b - 2 * d) ^ 2) = sig * (b - 2 * d) := by
    have heq : 8 * (0 : ℝ) * c + sig ^ 2 * (b - 2 * d) ^ 2 = (sig * (b - 2 * d)) ^ 2 := by ring
    rw [heq, Real.sqrt_sq hu.le]
  have hden2 :
      4 * c ^ 2 * (4 * (0 : ℝ) * c + sig ^ 2 * (b ^ 2 + 4 * d ^ 2) +
        sig * (b + 2 * d) * (-1 * (sig * (b - 2 * d)))) = 32 * c ^ 2 * d ^ 2 * sig ^ 2 := by
    ring
  have hden1 :
      2 * c * (sig * (b + 2 * d) + -1 * (sig * (b - 2 * d))) = 8 * c * d * sig := by
    ring
  constructor
  · ext r
    rcases r with _ | _ | _ | r
    · simp only [soln412J_zero, soln43J_zero, hsqrt, one_div, hden2]
      field_simp [hc, hd, hsig]
      ring
    · simp
    · rw [soln412J_two, hsqrt, soln43J_succ]
      ring
    · simp
  · ext r
    rcases r with _ | _ | _ | r
    · simp only [soln412K_zero, soln43K_zero, hsqrt, one_div, hden1]
      field_simp [hc, hd, hsig]
      ring
    · simp
    · rw [soln412K_two, soln43K_two, hsqrt]
      ring
    · simp

/-- Evaluating the second-degree `c = 0` family at `a = 0` when `b - 2 * d ≠ 0` and `sig ≠ 0`
recovers the semi-trivial solution `(soln43J, soln43K)`. -/
theorem soln422_at_a_zero_eq_soln43 {b d lam m sig : ℝ}
    (hbd : b - 2 * d ≠ 0) (hsig : sig ≠ 0) :
    soln422J 0 b d lam m sig = soln43J ∧
      soln422K 0 b d lam m sig = soln43K d lam m sig := by
  constructor
  · ext r
    rcases r with _ | _ | _ | r
    · simp only [soln422J_zero, soln43J_zero]
      field_simp [hbd, hsig]
      ring
    · simp
    · simp
    · simp
  · ext r
    rcases r with _ | _ | _ | r
    · simp only [soln422K_zero, soln43K_zero]
      field_simp [hbd, hsig]
      ring
    · simp
    · simp
    · simp

/-! ### Solitary-wave evaluations at `m = 1` -/

/-- Exact hyperbolic secant solitary-wave profile obtained by evaluating `(soln412J, soln412K)` at
`m = 1`, solving the traveling-wave $abcd$-ODE system. -/
theorem solitary412_isAbcdOdeSolution {a b c d lam sig sgn : ℝ}
    (hc : c ≠ 0) (hdisc : 0 < 8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2)
    (hden : sig * (b + 2 * d) + sgn * √(8 * a * c + sig ^ 2 * (b - 2 * d) ^ 2) ≠ 0)
    (hlam : 0 < lam) (hsig : sig ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsAbcdOdeSolution a b c d sig
      (fun ξ ↦ soln412J a b c d lam 1 sig sgn 0 +
        soln412J a b c d lam 1 sig sgn 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)
      (fun ξ ↦ soln412K a b c d lam 1 sig sgn 0 +
        soln412K a b c d lam 1 sig sgn 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2) := by
  have hode := soln412_isAbcdOdeSolution hc hdisc hden hlam hsig
    (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) hsgn
  have h1 : cnoidalEval (soln412J a b c d lam 1 sig sgn) 2 lam 1 =
      fun ξ ↦ soln412J a b c d lam 1 sig sgn 0 +
        soln412J a b c d lam 1 sig sgn 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  have h2 : cnoidalEval (soln412K a b c d lam 1 sig sgn) 2 lam 1 =
      fun ξ ↦ soln412K a b c d lam 1 sig sgn 0 +
        soln412K a b c d lam 1 sig sgn 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  rwa [h1, h2] at hode

/-- Exact hyperbolic secant solitary-wave profile obtained by evaluating `(soln422J, soln422K)` at
`m = 1`, solving the traveling-wave $abcd$-ODE system at `c = 0`. -/
theorem solitary422_isAbcdOdeSolution {a b d lam sig : ℝ}
    (hbd : b - 2 * d ≠ 0) (hlam : 0 < lam) (hsig : sig ≠ 0) :
    IsAbcdOdeSolution a b 0 d sig
      (fun ξ ↦ soln422J a b d lam 1 sig 0 +
        soln422J a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)
      (fun ξ ↦ soln422K a b d lam 1 sig 0 +
        soln422K a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2) := by
  have hode := soln422_isAbcdOdeSolution (a := a) hbd hlam hsig
    (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
  have h1 : cnoidalEval (soln422J a b d lam 1 sig) 2 lam 1 =
      fun ξ ↦ soln422J a b d lam 1 sig 0 +
        soln422J a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  have h2 : cnoidalEval (soln422K a b d lam 1 sig) 2 lam 1 =
      fun ξ ↦ soln422K a b d lam 1 sig 0 +
        soln422K a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  rwa [h1, h2] at hode

/-- Exact fourth-degree hyperbolic secant solitary-wave profile obtained by evaluating
`(soln421J, soln421K)` at `m = 1`, solving the traveling-wave $abcd$-ODE system at `c = 0`. -/
theorem solitary421_isAbcdOdeSolution {a b d lam sig : ℝ}
    (hbd : 4 * b - d ≠ 0) (hlam : 0 < lam) (hsig : sig ≠ 0) :
    IsAbcdOdeSolution a b 0 d sig
      (fun ξ ↦ soln421J a b d lam 1 sig 0 +
        soln421J a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 +
        soln421J a b d lam 1 sig 4 * (Real.cosh (lam * ξ))⁻¹ ^ 4)
      (fun ξ ↦ soln421K a b d lam 1 sig 0 +
        soln421K a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2) := by
  have hode := soln421_isAbcdOdeSolution (a := a) hbd hlam hsig
    (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
  have h1 : cnoidalEval (soln421J a b d lam 1 sig) 4 lam 1 =
      fun ξ ↦ soln421J a b d lam 1 sig 0 +
        soln421J a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 +
        soln421J a b d lam 1 sig 4 * (Real.cosh (lam * ξ))⁻¹ ^ 4 := by
    ext ξ
    simp [cnoidalEval_solitary]
  have h2 : cnoidalEval (soln421K a b d lam 1 sig) 4 lam 1 =
      fun ξ ↦ soln421K a b d lam 1 sig 0 +
        soln421K a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  rwa [h1, h2] at hode

/-- Exact semi-trivial hyperbolic secant solitary-wave profile obtained by evaluating
`(soln43J, soln43K)` at `m = 1`. -/
theorem solitary43_isAbcdOdeSolution {c d lam sig : ℝ}
    (hlam : 0 < lam) (hsig : sig ≠ 0) :
    IsAbcdOdeSolution 0 0 c d sig
      (fun _ ↦ (-1 : ℝ))
      (fun ξ ↦ soln43K d lam 1 sig 0 +
        soln43K d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2) := by
  have hode := soln43_isAbcdOdeSolution (c := c) (d := d) hlam hsig
    (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
  have h1 : cnoidalEval soln43J 2 lam 1 = fun _ ↦ (-1 : ℝ) := by
    ext ξ
    exact cnoidalEval_soln43J lam 1 ξ
  have h2 : cnoidalEval (soln43K d lam 1 sig) 2 lam 1 =
      fun ξ ↦ soln43K d lam 1 sig 0 +
        soln43K d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  rwa [h1, h2] at hode

/-- Exact first- and second-order hyperbolic secant solitary-wave profile obtained by evaluating
`(soln411J, soln411K)` at `m = 1`. -/
theorem solitary411_isAbcdOdeSolution {a b c d tau1 tau2 : ℝ}
    (h1 : a * c * (b - 6 * d) * (3 * b - 2 * d) < 0)
    (h2 : c * (b + 2 * d) * (3 * b + 2 * d) < 0)
    (h3 : 0 ≤ (3 * b + 2 * d) * (b - d))
    (ht1 : tau1 = 1 ∨ tau1 = -1)
    (ht2 : tau2 = 1 ∨ tau2 = -1) :
    let lam := soln411Lam b c d 1
    let sig := soln411Sig a b c d tau1
    IsAbcdOdeSolution a b c d sig
      (fun ξ ↦ soln411J a b c d 1 tau1 tau2 0 +
        soln411J a b c d 1 tau1 tau2 1 * (Real.cosh (lam * ξ))⁻¹ +
        soln411J a b c d 1 tau1 tau2 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)
      (fun ξ ↦ soln411K a b c d 1 tau1 tau2 0 +
        soln411K a b c d 1 tau1 tau2 1 * (Real.cosh (lam * ξ))⁻¹ +
        soln411K a b c d 1 tau1 tau2 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2) := by
  have h2' : c * (2 * (1 : ℝ) ^ 2 - 1) * (b + 2 * d) * (3 * b + 2 * d) < 0 := by linarith
  have h3' : 0 ≤ (2 * (1 : ℝ) ^ 2 - 1) * (3 * b + 2 * d) * (b - d) := by linarith
  have hode := soln411_isAbcdOdeSolution h1 h2' h3'
    (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ht1 ht2
  have hj : cnoidalEval (soln411J a b c d 1 tau1 tau2) 2 (soln411Lam b c d 1) 1 =
      fun ξ ↦ soln411J a b c d 1 tau1 tau2 0 +
        soln411J a b c d 1 tau1 tau2 1 * (Real.cosh (soln411Lam b c d 1 * ξ))⁻¹ +
        soln411J a b c d 1 tau1 tau2 2 * (Real.cosh (soln411Lam b c d 1 * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  have hk : cnoidalEval (soln411K a b c d 1 tau1 tau2) 2 (soln411Lam b c d 1) 1 =
      fun ξ ↦ soln411K a b c d 1 tau1 tau2 0 +
        soln411K a b c d 1 tau1 tau2 1 * (Real.cosh (soln411Lam b c d 1 * ξ))⁻¹ +
        soln411K a b c d 1 tau1 tau2 2 * (Real.cosh (soln411Lam b c d 1 * ξ))⁻¹ ^ 2 := by
    ext ξ
    simp [cnoidalEval_solitary]
  dsimp only
  rwa [hj, hk] at hode

private lemma tendsto_jacobiCnExt_nhdsLT_one (lam ξ : ℝ) :
    Tendsto (fun m : ℝ ↦ jacobiCnExt m (lam * ξ)) (𝓝[<] 1)
      (𝓝 ((Real.cosh (lam * ξ))⁻¹)) := by
  have h0 := cnoidalEval_tendsto_solitary (fun r ↦ if r = 1 then (1 : ℝ) else 0) 1 lam ξ
  simpa [cnoidalEval_def, cnoidalEval_solitary, Finset.sum_range_succ] using h0

/-- Pointwise convergence as `m → 1⁻` of the `c ≠ 0` two-branch cnoidal solution `(4.1.2)` to its
hyperbolic secant solitary-wave profile at `m = 1`. -/
theorem tendsto_soln412_solitary (a b c d lam sig sgn ξ : ℝ) :
    Tendsto (fun m : ℝ ↦ cnoidalEval (soln412J a b c d lam m sig sgn) 2 lam m ξ)
        (𝓝[<] 1) (𝓝 (soln412J a b c d lam 1 sig sgn 0 +
          soln412J a b c d lam 1 sig sgn 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)) ∧
      Tendsto (fun m : ℝ ↦ cnoidalEval (soln412K a b c d lam m sig sgn) 2 lam m ξ)
        (𝓝[<] 1) (𝓝 (soln412K a b c d lam 1 sig sgn 0 +
          soln412K a b c d lam 1 sig sgn 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)) := by
  have hj0 : Continuous (fun m : ℝ ↦ soln412J a b c d lam m sig sgn 0) := by
    simp only [soln412J_zero]
    fun_prop
  have hj2 : Continuous (fun m : ℝ ↦ soln412J a b c d lam m sig sgn 2) := by
    simp only [soln412J_two]
    fun_prop
  have hk0 : Continuous (fun m : ℝ ↦ soln412K a b c d lam m sig sgn 0) := by
    simp only [soln412K_zero]
    fun_prop
  have hk2 : Continuous (fun m : ℝ ↦ soln412K a b c d lam m sig sgn 2) := by
    simp only [soln412K_two]
    fun_prop
  have hcn := tendsto_jacobiCnExt_nhdsLT_one lam ξ
  simp only [cnoidalEval_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, pow_one, soln412J_one, soln412K_one, zero_mul, add_zero]
  exact ⟨(hj0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hj2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2)),
    (hk0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hk2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2))⟩

/-- Pointwise convergence as `m → 1⁻` of the second-degree `c = 0` cnoidal solution `(4.2.2)` to
its hyperbolic secant solitary-wave profile at `m = 1`. -/
theorem tendsto_soln422_solitary (a b d lam sig ξ : ℝ) :
    Tendsto (fun m : ℝ ↦ cnoidalEval (soln422J a b d lam m sig) 2 lam m ξ)
        (𝓝[<] 1) (𝓝 (soln422J a b d lam 1 sig 0 +
          soln422J a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)) ∧
      Tendsto (fun m : ℝ ↦ cnoidalEval (soln422K a b d lam m sig) 2 lam m ξ)
        (𝓝[<] 1) (𝓝 (soln422K a b d lam 1 sig 0 +
          soln422K a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)) := by
  have hj0 : Continuous (fun m : ℝ ↦ soln422J a b d lam m sig 0) := by
    simp only [soln422J_zero]
    fun_prop
  have hj2 : Continuous (fun m : ℝ ↦ soln422J a b d lam m sig 2) := by
    simp only [soln422J_two]
    fun_prop
  have hk0 : Continuous (fun m : ℝ ↦ soln422K a b d lam m sig 0) := by
    simp only [soln422K_zero]
    fun_prop
  have hk2 : Continuous (fun m : ℝ ↦ soln422K a b d lam m sig 2) := by
    simp only [soln422K_two]
    fun_prop
  have hcn := tendsto_jacobiCnExt_nhdsLT_one lam ξ
  simp only [cnoidalEval_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, pow_one, soln422J_one, soln422K_one, zero_mul, add_zero]
  exact ⟨(hj0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hj2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2)),
    (hk0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hk2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2))⟩

/-- Pointwise convergence as `m → 1⁻` of the fourth-degree `c = 0` cnoidal solution `(4.2.1)` to
its fourth-order hyperbolic secant solitary-wave profile at `m = 1`. -/
theorem tendsto_soln421_solitary (a b d lam sig ξ : ℝ) :
    Tendsto (fun m : ℝ ↦ cnoidalEval (soln421J a b d lam m sig) 4 lam m ξ)
        (𝓝[<] 1) (𝓝 (soln421J a b d lam 1 sig 0 +
          soln421J a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2 +
          soln421J a b d lam 1 sig 4 * (Real.cosh (lam * ξ))⁻¹ ^ 4)) ∧
      Tendsto (fun m : ℝ ↦ cnoidalEval (soln421K a b d lam m sig) 4 lam m ξ)
        (𝓝[<] 1) (𝓝 (soln421K a b d lam 1 sig 0 +
          soln421K a b d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)) := by
  have hj0 : Continuous (fun m : ℝ ↦ soln421J a b d lam m sig 0) := by
    simp only [soln421J_zero]
    fun_prop
  have hj2 : Continuous (fun m : ℝ ↦ soln421J a b d lam m sig 2) := by
    simp only [soln421J_two]
    fun_prop
  have hj4 : Continuous (fun m : ℝ ↦ soln421J a b d lam m sig 4) := by
    simp only [soln421J_four]
    fun_prop
  have hk0 : Continuous (fun m : ℝ ↦ soln421K a b d lam m sig 0) := by
    simp only [soln421K_zero]
    fun_prop
  have hk2 : Continuous (fun m : ℝ ↦ soln421K a b d lam m sig 2) := by
    simp only [soln421K_two]
    fun_prop
  have hcn := tendsto_jacobiCnExt_nhdsLT_one lam ξ
  simp only [cnoidalEval_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, pow_one, soln421J_one, soln421J_three, soln421K_one,
    soln421K_three, soln421K_four, zero_mul, add_zero]
  exact ⟨((hj0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hj2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2))).add
      ((hj4.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 4)),
    (hk0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hk2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2))⟩

/-- Pointwise convergence as `m → 1⁻` of the semi-trivial cnoidal solution `(4.3)` to its
hyperbolic secant solitary-wave profile at `m = 1`. -/
theorem tendsto_soln43_solitary (d lam sig ξ : ℝ) :
    Tendsto (fun m : ℝ ↦ cnoidalEval (soln43K d lam m sig) 2 lam m ξ)
      (𝓝[<] 1) (𝓝 (soln43K d lam 1 sig 0 +
        soln43K d lam 1 sig 2 * (Real.cosh (lam * ξ))⁻¹ ^ 2)) := by
  have hk0 : Continuous (fun m : ℝ ↦ soln43K d lam m sig 0) := by
    simp only [soln43K_zero]
    fun_prop
  have hk2 : Continuous (fun m : ℝ ↦ soln43K d lam m sig 2) := by
    simp only [soln43K_two]
    fun_prop
  have hcn := tendsto_jacobiCnExt_nhdsLT_one lam ξ
  simp only [cnoidalEval_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, pow_one, soln43K_one, zero_mul, add_zero]
  exact (hk0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
    ((hk2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hcn.pow 2))

/-! ### Non-vacuity parameter checks for the solitary-wave specializations -/

/-- Parameter check for the solitary-wave evaluation of `(soln412J, soln412K)` at `m = 1`,
`lam = 1`, `sig = 1`, `a = 1`, `b = -8 / 3`, `c = 1`, `d = 1`, `sgn = 1`. -/
theorem fig51a_valid :
    (1 : ℝ) + (-8 / 3) + 1 + 1 = 1 / 3 ∧
      (1 : ℝ) ≠ 0 ∧
      0 < 8 * (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * (-8 / 3 - 2 * 1) ^ 2 ∧
      (1 : ℝ) * (-8 / 3 + 2 * 1) +
        (1 : ℝ) * √(8 * (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * (-8 / 3 - 2 * 1) ^ 2) ≠ 0 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, Or.inl rfl⟩
  have hgt : 1 < √(8 * (1 : ℝ) * 1 + (1 : ℝ) ^ 2 * (-8 / 3 - 2 * 1) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Parameter check for the solitary-wave evaluation of `(soln422J, soln422K)` at `m = 1`,
`lam = 1`, `sig = -1`, `a = -11 / 3`, `b = 2`, `d = 2`. -/
theorem fig51b_valid :
    (-11 / 3 : ℝ) + 2 + 0 + 2 = 1 / 3 ∧
      (2 : ℝ) - 2 * 2 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) ≠ 0 := by
  norm_num

/-- Parameter check for the solitary-wave evaluation of `(soln421J, soln421K)` at `m = 1`,
`lam = 1`, `sig = 1`, `a = 0`, `b = 1 / 6`, `d = 1 / 6`. -/
theorem fig52a_valid :
    IsAbcdParams 0 (1 / 6) 0 (1 / 6) ∧
      4 * (1 / 6 : ℝ) - 1 / 6 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 := by
  exact ⟨coupledBBM_isAbcdParams, by norm_num, by norm_num, by norm_num⟩

/-- Parameter check for the solitary-wave evaluation of `(soln411J, soln411K)` at `m = 1`,
`a = -5 / 6`, `b = 1`, `c = -1 / 6`, `d = 1 / 3`, `tau1 = 1`, `tau2 = -1`. -/
theorem fig52b_valid :
    IsAbcdParams (-5 / 6) 1 (-1 / 6) (1 / 3) ∧
      (-5 / 6 : ℝ) * (-1 / 6) * (1 - 6 * (1 / 3)) * (3 * 1 - 2 * (1 / 3)) < 0 ∧
      (-1 / 6 : ℝ) * (1 + 2 * (1 / 3)) * (3 * 1 + 2 * (1 / 3)) < 0 ∧
      0 ≤ (3 * (1 : ℝ) + 2 * (1 / 3)) * (1 - 1 / 3) ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧ ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := by
  have hsq : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨√(2 / 3), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by norm_num)⟩,
      by linarith, by linarith⟩, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inr rfl⟩

end Papers.arxiv_2402_16756

end

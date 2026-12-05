module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2406_19510.IntervalBoundary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Chebyshev Polynomial Descriptions of Interval Eigenmaps

Formalization of Section 4.6 of Akwei et al., *Convergence, optimization and stability of singular
eigenmaps* (`arXiv:2406.19510v2`): Chebyshev-polynomial identities for the Neumann and Dirichlet
eigenfunctions on `[-1, 1]`, sign errata witnesses, and exact image descriptions for the
two-dimensional Neumann and Dirichlet eigenmaps.
All declarations live in `namespace Papers.arxiv_2406_19510` under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open Set

/-! ### Eigenmaps and Chebyshev Polynomials -/

section ChebyshevEigenmaps

/-- Corrected Proposition: for every `j : ℕ` and `x : ℝ`,
`φ_j(x) = (-1)^(j / 2) T_j(φ_1(x))`. -/
theorem neumannEigenfun_eq_chebyshevT (j : ℕ) (x : ℝ) :
    neumannEigenfun j x =
      (-1 : ℝ) ^ (j / 2) * (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (neumannEigenfun 1 x) := by
  set θ : ℝ := Real.pi * (x - 1) / 2
  have hφ1 : neumannEigenfun 1 x = Real.cos θ := by
    rw [neumannEigenfun_one, show θ = Real.pi * x / 2 - Real.pi / 2 by dsimp only [θ]; ring,
      Real.cos_sub_pi_div_two]
  rw [hφ1, Polynomial.Chebyshev.T_real_cos]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m) / 2 = m by omega, neumannEigenfun_even ⟨m, rfl⟩,
      show (((m + m : ℕ) : ℝ) * Real.pi * x / 2) =
        (((m + m : ℕ) : ℤ) : ℝ) * θ + (m : ℝ) * Real.pi by dsimp only [θ]; push_cast; ring,
      Real.cos_add_nat_mul_pi]
  · rw [show (2 * m + 1) / 2 = m by omega, neumannEigenfun_odd ⟨m, rfl⟩,
      show (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x / 2) =
        ((((2 * m + 1 : ℕ) : ℤ) : ℝ) * θ + (m : ℝ) * Real.pi) + Real.pi / 2 by
          dsimp only [θ]; push_cast; ring,
      Real.sin_add_pi_div_two, Real.cos_add_nat_mul_pi]

theorem neumannEigenfun_even_eq_chebyshevT (m : ℕ) (x : ℝ) :
    neumannEigenfun (2 * m) x =
      (-1 : ℝ) ^ m * (Polynomial.Chebyshev.T ℝ (2 * m : ℤ)).eval (neumannEigenfun 1 x) := by
  simpa [show (2 * m) / 2 = m by omega] using neumannEigenfun_eq_chebyshevT (2 * m) x

theorem neumannEigenfun_odd_eq_chebyshevT (m : ℕ) (x : ℝ) :
    neumannEigenfun (2 * m + 1) x =
      (-1 : ℝ) ^ m * (Polynomial.Chebyshev.T ℝ (2 * m + 1 : ℤ)).eval (neumannEigenfun 1 x) := by
  simpa [show (2 * m + 1) / 2 = m by omega] using neumannEigenfun_eq_chebyshevT (2 * m + 1) x

/-- Erratum witness (even case): the printed formula `(-1)^((j+2)/2) T_j(φ_1(x))` has opposite
sign, failing at `j = 2, x = 0` (`1 ≠ -1`) and `j = 0, x = 0` (`1 ≠ -1`). -/
theorem erratum_neumann_chebyshev_sign_even :
    neumannEigenfun 2 0 ≠
        (-1 : ℝ) ^ ((2 + 2) / 2) * (Polynomial.Chebyshev.T ℝ 2).eval (neumannEigenfun 1 0) ∧
      neumannEigenfun 0 0 ≠
        (-1 : ℝ) ^ ((0 + 2) / 2) * (Polynomial.Chebyshev.T ℝ 0).eval (neumannEigenfun 1 0) := by
  constructor
  · rw [neumannEigenfun_two, neumannEigenfun_one, Polynomial.Chebyshev.T_two]; simp; norm_num
  · rw [neumannEigenfun_zero, Polynomial.Chebyshev.T_zero]; simp; norm_num

/-- Erratum witness (odd case): the printed formula `(-1)^((j+1)/2) T_j(φ_1(x))` has opposite
sign, failing at `j = 1, x = 1` (`1 ≠ -1`). -/
theorem erratum_neumann_chebyshev_sign_odd :
    neumannEigenfun 1 1 ≠
      (-1 : ℝ) ^ ((1 + 1) / 2) * (Polynomial.Chebyshev.T ℝ 1).eval (neumannEigenfun 1 1) := by
  rw [neumannEigenfun_one, Polynomial.Chebyshev.T_one]; simp [Real.sin_pi_div_two]; norm_num

/-- Erratum witness: `φ_2(x) = -T_2(φ_1(x)) = 1 - 2 φ_1(x)^2`, not `+T_2(φ_1(x))`. -/
theorem erratum_neumann_two_chebyshev_sign :
    (∀ x : ℝ, neumannEigenfun 2 x =
        -((Polynomial.Chebyshev.T ℝ 2).eval (neumannEigenfun 1 x))) ∧
      neumannEigenfun 2 0 ≠ (Polynomial.Chebyshev.T ℝ 2).eval (neumannEigenfun 1 0) := by
  refine ⟨fun x ↦ by simpa using neumannEigenfun_eq_chebyshevT 2 x, ?_⟩
  rw [neumannEigenfun_two, neumannEigenfun_one, Polynomial.Chebyshev.T_two]; simp; norm_num

/-- Corollary: the two-dimensional Neumann eigenmap
`x ↦ (φ_1(x), φ_2(x))` maps `[-1, 1]` onto `{(s, 1 - 2s^2) : s ∈ [-1, 1]}`. -/
theorem image_neumannEigenmap_Icc :
    (fun x : ℝ ↦ (neumannEigenfun 1 x, neumannEigenfun 2 x)) '' Set.Icc (-1 : ℝ) 1 =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 = 1 - 2 * p.1 ^ 2} := by
  ext ⟨s, t⟩
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, _, rfl, rfl⟩
    exact ⟨by rw [neumannEigenfun_one]; exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩,
      neumannEigenfun_two_eq x⟩
  · rintro ⟨⟨hsL, hsR⟩, rfl⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have harc := Real.arcsin_mem_Icc s; rw [Set.mem_Icc] at harc
    have harg : Real.pi * (2 * Real.arcsin s / Real.pi) / 2 = Real.arcsin s := by
      field_simp [hpi.ne']
    refine ⟨2 * Real.arcsin s / Real.pi,
      ⟨(le_div_iff₀ hpi).mpr (by linarith [harc.1]),
        (div_le_iff₀ hpi).mpr (by linarith [harc.2])⟩,
      by rw [neumannEigenfun_one, harg, Real.sin_arcsin hsL hsR],
      by rw [neumannEigenfun_two_eq, neumannEigenfun_one, harg, Real.sin_arcsin hsL hsR]⟩

/-- Remark: negating the second Neumann eigenfunction yields
`{(s, 2s^2 - 1) : s ∈ [-1, 1]}`, the graph of `T_2` on `[-1, 1]`. -/
theorem image_neumannEigenmap_neg_Icc :
    (fun x : ℝ ↦ (neumannEigenfun 1 x, -neumannEigenfun 2 x)) '' Set.Icc (-1 : ℝ) 1 =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 = 2 * p.1 ^ 2 - 1} := by
  ext ⟨s, t⟩
  have hmem : (s, -t) ∈ (fun x : ℝ ↦ (neumannEigenfun 1 x, neumannEigenfun 2 x)) ''
      Set.Icc (-1 : ℝ) 1 ↔
      (s, -t) ∈ {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 = 1 - 2 * p.1 ^ 2} := by
    rw [image_neumannEigenmap_Icc]
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, Prod.mk.injEq] at hmem ⊢
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    have h := hmem.mp ⟨x, hx, rfl, by ring⟩; exact ⟨h.1, by linarith [h.2]⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨x, hx, hx1, hx2⟩ := hmem.mpr ⟨hs, by linarith⟩
    exact ⟨x, hx, hx1, by linarith⟩

/-- Odd Dirichlet eigenfunctions satisfy `ψ_{2m+1}(x) = T_{2m+1}(ψ_1(x))`. -/
theorem dirichletEigenfun_odd_eq_chebyshevT (m : ℕ) (x : ℝ) :
    dirichletEigenfun (2 * m + 1) x =
      (Polynomial.Chebyshev.T ℝ (2 * m + 1 : ℤ)).eval (dirichletEigenfun 1 x) := by
  rw [dirichletEigenfun_odd ⟨m, rfl⟩, dirichletEigenfun_one, Polynomial.Chebyshev.T_real_cos]
  congr 1; push_cast; ring

/-- Even Dirichlet eigenfunctions (`m ≥ 1`) satisfy
`ψ_{2m}(x) = sin(πx / 2) * U_{2m-1}(ψ_1(x))` on all of `ℝ`. -/
theorem dirichletEigenfun_even_eq_sin_mul_chebyshevU {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    dirichletEigenfun (2 * m) x =
      Real.sin (Real.pi * x / 2) *
        (Polynomial.Chebyshev.U ℝ ((2 * m - 1 : ℕ) : ℤ)).eval (dirichletEigenfun 1 x) := by
  rw [dirichletEigenfun_even ⟨m, by omega⟩, dirichletEigenfun_one]
  have hU := Polynomial.Chebyshev.U_real_cos (n := ((2 * m - 1 : ℕ) : ℤ)) (θ := Real.pi * x / 2)
  rw [mul_comm (Real.sin (Real.pi * x / 2)), hU]
  congr 1
  have hcast : (((2 * m - 1 : ℕ) : ℤ) : ℝ) + 1 = ((2 * m : ℕ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hcast]; ring

/-- On `[0, 1]`, `sin(πx / 2) = √(1 - ψ_1(x)^2)`, giving
`ψ_{2m}(x) = √(1 - ψ_1(x)^2) * U_{2m-1}(ψ_1(x))`. -/
theorem dirichletEigenfun_even_eq_sqrt_mul_chebyshevU_of_nonneg {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dirichletEigenfun (2 * m) x =
      Real.sqrt (1 - (dirichletEigenfun 1 x) ^ 2) *
        (Polynomial.Chebyshev.U ℝ ((2 * m - 1 : ℕ) : ℤ)).eval (dirichletEigenfun 1 x) := by
  rw [dirichletEigenfun_even_eq_sin_mul_chebyshevU hm x, dirichletEigenfun_one]
  congr 1
  have hnn : 0 ≤ Real.sin (Real.pi * x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  rw [show 1 - Real.cos (Real.pi * x / 2) ^ 2 = Real.sin (Real.pi * x / 2) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2)], Real.sqrt_sq hnn]

/-- On `[-1, 0]`, `sin(πx / 2) = -√(1 - ψ_1(x)^2)`, giving
`ψ_{2m}(x) = -√(1 - ψ_1(x)^2) * U_{2m-1}(ψ_1(x))`. -/
theorem dirichletEigenfun_even_eq_neg_sqrt_mul_chebyshevU_of_nonpos {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    dirichletEigenfun (2 * m) x =
      -Real.sqrt (1 - (dirichletEigenfun 1 x) ^ 2) *
        (Polynomial.Chebyshev.U ℝ ((2 * m - 1 : ℕ) : ℤ)).eval (dirichletEigenfun 1 x) := by
  rw [dirichletEigenfun_even_eq_sin_mul_chebyshevU hm x, dirichletEigenfun_one]
  congr 1
  have hnp : 0 ≤ -Real.sin (Real.pi * x / 2) := by
    rw [← Real.sin_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.2])
      (by nlinarith [Real.pi_pos, hx.1])
  rw [show 1 - Real.cos (Real.pi * x / 2) ^ 2 = (-Real.sin (Real.pi * x / 2)) ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2)], Real.sqrt_sq hnp, neg_neg]

/-- Erratum witness: the nonnegative square-root identity
`ψ_{2m}(x) = √(1 - ψ_1(x)^2) U_{2m-1}(ψ_1(x))` fails on `[-1, 0)`, witnessed at `m = 1` and
`x = -1/2 ∈ [-1, 1]`, where `ψ_2(-1/2) = -1 ≠ 1`. -/
theorem erratum_dirichlet_chebyshevU_sqrt_sign :
    ((-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ∧
      dirichletEigenfun 2 (-1 / 2) ≠
        Real.sqrt (1 - (dirichletEigenfun 1 (-1 / 2)) ^ 2) *
          (Polynomial.Chebyshev.U ℝ 1).eval (dirichletEigenfun 1 (-1 / 2)) := by
  refine ⟨by norm_num, ?_⟩
  have h1 : dirichletEigenfun 1 (-1 / 2) = Real.sqrt 2 / 2 := by
    rw [dirichletEigenfun_one, show Real.pi * (-1 / 2 : ℝ) / 2 = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.cos_pi_div_four]
  have h2 : dirichletEigenfun 2 (-1 / 2) = -1 := by
    rw [dirichletEigenfun_two, show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
  rw [h2, h1, Polynomial.Chebyshev.U_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  have hsq : 1 - (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsq, Real.sqrt_sq (by positivity), ← mul_assoc,
    show Real.sqrt 2 / 2 * 2 = Real.sqrt 2 by ring,
    show Real.sqrt 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2) ^ 2 / 2 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Image of `[-1, 1]` under the two-dimensional Dirichlet eigenmap `x ↦ (ψ_1(x), ψ_2(x))`:
both branches `z = ±2y √(1 - y^2)` for `y ∈ [0, 1]`. -/
theorem image_dirichletEigenmap_Icc :
    (fun x : ℝ ↦ (dirichletEigenfun 1 x, dirichletEigenfun 2 x)) '' Set.Icc (-1 : ℝ) 1 =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (p.2 = 2 * p.1 * Real.sqrt (1 - p.1 ^ 2) ∨
          p.2 = -(2 * p.1 * Real.sqrt (1 - p.1 ^ 2)))} := by
  ext ⟨y, z⟩
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨hxL, hxR⟩, rfl, rfl⟩
    have hy0 : 0 ≤ dirichletEigenfun 1 x := by
      rw [dirichletEigenfun_one]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hy1 : dirichletEigenfun 1 x ≤ 1 := by
      rw [dirichletEigenfun_one]; exact Real.cos_le_one _
    refine ⟨⟨hy0, hy1⟩, ?_⟩
    rcases le_total 0 x with hx | hx
    · left
      have h := dirichletEigenfun_even_eq_sqrt_mul_chebyshevU_of_nonneg (m := 1) le_rfl ⟨hx, hxR⟩
      simp only [Nat.mul_one, show ((2 * 1 - 1 : ℕ) : ℤ) = 1 by norm_num,
        Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at h; linarith
    · right
      have h := dirichletEigenfun_even_eq_neg_sqrt_mul_chebyshevU_of_nonpos (m := 1) le_rfl
        ⟨hxL, hx⟩
      simp only [Nat.mul_one, show ((2 * 1 - 1 : ℕ) : ℤ) = 1 by norm_num,
        Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at h; linarith
  · rintro ⟨⟨hy0, hy1⟩, hz | hz⟩
    · have hpi : 0 < Real.pi := Real.pi_pos
      have h0 : 0 ≤ 2 * Real.arccos y / Real.pi :=
        div_nonneg (mul_nonneg zero_le_two (Real.arccos_nonneg y)) hpi.le
      have h1 : 2 * Real.arccos y / Real.pi ≤ 1 :=
        (div_le_iff₀ hpi).mpr (by linarith [Real.arccos_le_pi_div_two.mpr hy0])
      refine ⟨2 * Real.arccos y / Real.pi, ⟨by linarith, h1⟩, ?_, ?_⟩
      · have harg : Real.pi * (2 * Real.arccos y / Real.pi) / 2 = Real.arccos y := by
          field_simp [hpi.ne']
        rw [dirichletEigenfun_one, harg, Real.cos_arccos (by linarith) hy1]
      · have harg : Real.pi * (2 * Real.arccos y / Real.pi) = 2 * Real.arccos y := by
          field_simp [hpi.ne']
        rw [dirichletEigenfun_two, harg, Real.sin_two_mul, Real.sin_arccos,
          Real.cos_arccos (by linarith) hy1, hz]; ring
    · have hpi : 0 < Real.pi := Real.pi_pos
      have h0 : 0 ≤ 2 * Real.arccos y / Real.pi :=
        div_nonneg (mul_nonneg zero_le_two (Real.arccos_nonneg y)) hpi.le
      have h1 : 2 * Real.arccos y / Real.pi ≤ 1 :=
        (div_le_iff₀ hpi).mpr (by linarith [Real.arccos_le_pi_div_two.mpr hy0])
      refine ⟨-(2 * Real.arccos y / Real.pi), ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [dirichletEigenfun_one,
          show Real.pi * (-(2 * Real.arccos y / Real.pi)) / 2 = -Real.arccos y by
            field_simp [hpi.ne'],
          Real.cos_neg, Real.cos_arccos (by linarith) hy1]
      · rw [dirichletEigenfun_two,
          show Real.pi * (-(2 * Real.arccos y / Real.pi)) = -(2 * Real.arccos y) by
            field_simp [hpi.ne'],
          Real.sin_neg, Real.sin_two_mul, Real.sin_arccos,
          Real.cos_arccos (by linarith) hy1, hz]; ring

end ChebyshevEigenmaps

end Papers.arxiv_2406_19510

end

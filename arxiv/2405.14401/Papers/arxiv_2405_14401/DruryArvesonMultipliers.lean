module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingbo Xia, Congquan Yan, Danjun Zhao, and Jingming Zhu, "Roots and logarithms of multipliers",
arXiv:2405.14401 (staged LaTeX source; published in Proc. Amer. Math. Soc., 2025,
DOI: https://doi.org/10.1090/proc/17094), https://arxiv.org/abs/2405.14401.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.UnitBallSpace.NormEquivalence
public import Papers.arxiv_2405_14401.BesovMultipliers

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Roots, Reciprocals, and Logarithms of Multipliers on the Drury--Arveson Space

Deduction of the Drury--Arveson space $H^2_n$ multiplier theorems (`Complex.DruryArvesonSpace n`)
from the Besov--Dirichlet multiplier theorems via the norm-equivalence identity (1.1)
(`Complex.isMultiplier_druryArveson_iff_besovDirichlet` for $2m_0 - k_0 = n$), together with a
concrete non-vacuity witness on `Complex.DruryArvesonSpace 2`.

## Main declarations

* `exists_differentiableOn_of_isMultiplier_druryArveson`: holomorphic extension of any multiplier
  of `Complex.DruryArvesonSpace n` to `Complex.unitBall n`.
* `isMultiplier_exp_mul_log_of_isMultiplier_druryArveson`,
  `isMultiplier_unitBallRpow_of_isMultiplier_druryArveson`,
  `isMultiplier_rpow_of_isMultiplier_druryArveson`:
  real powers $f^t$ ($t \in \mathbb{R}$) of lower-bounded multipliers of $H^2_n$.
* `isMultiplier_inv_of_isMultiplier_druryArveson`:
  one-function corona theorem ($f^{-1}$ is a multiplier of $H^2_n$ when $|f| \ge c > 0$).
* `isMultiplier_log_iff_bddAbove_druryArveson`,
  `isMultiplier_unitBallLog_iff_bddAbove_druryArveson`,
  `exists_log_isMultiplier_iff_bddAbove_druryArveson`:
  boundedness characterization of logarithmic multipliers of $H^2_n$.
* `druryArveson_fin2_roots_logs_witness`:
  concrete non-vacuity witness on `Complex.DruryArvesonSpace 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.14401`, Section 1):
* Theorem 1.1 (one-function corona theorem for $H^2_n$ via eq. (1.1) and Theorem 1.2 / 1.3):
  `isMultiplier_inv_of_isMultiplier_druryArveson`.
* Section 1, eq. (1.1) + Theorem 1.3 corollary for $H^2_n$ (real powers $f^t$):
  `isMultiplier_exp_mul_log_of_isMultiplier_druryArveson`,
  `isMultiplier_unitBallRpow_of_isMultiplier_druryArveson`,
  `isMultiplier_rpow_of_isMultiplier_druryArveson`.
* Section 1, eq. (1.1) + Theorem 1.4 corollary for $H^2_n$ (logarithm boundedness equivalence):
  `isMultiplier_log_iff_bddAbove_druryArveson`,
  `isMultiplier_unitBallLog_iff_bddAbove_druryArveson`,
  `exists_log_isMultiplier_iff_bddAbove_druryArveson`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set Topology
open scoped Complex.UnitBallSpace

namespace Papers.arxiv_2405_14401

/-! ### Holomorphic Extension and Real-Power Multipliers on $H^2_n$ -/

section RealPowers

/-- Every pointwise multiplier `f : unitBall n → ℂ` of `DruryArvesonSpace n` extends to a
complex-differentiable function on `unitBall n`. -/
theorem exists_differentiableOn_of_isMultiplier_druryArveson {n : ℕ}
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (DruryArvesonSpace n) f) :
    ∃ fExt : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ fExt (unitBall n) ∧ ∀ z : unitBall n, fExt z.1 = f z := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  exact exists_differentiableOn_of_isMultiplier_besovDirichlet
    ((isMultiplier_druryArveson_iff_besovDirichlet h_eq f).mp hf)

/-- **Branch-independent real-power multiplier theorem on `DruryArvesonSpace n`.**
If `f` is a multiplier of `DruryArvesonSpace n`, bounded below in modulus by `c > 0` on
`unitBall n`, and `g` is any holomorphic logarithm of `f` on `unitBall n`, then
`z ↦ exp (t * g z)` is a multiplier of `DruryArvesonSpace n` for every `t : ℝ`. -/
theorem isMultiplier_exp_mul_log_of_isMultiplier_druryArveson {n : ℕ} {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (DruryArvesonSpace n) f)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖f z‖)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg_diff : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ z : unitBall n, Complex.exp (g z.1) = f z) (t : ℝ) :
    RKHS.IsMultiplier (DruryArvesonSpace n)
      (fun z : unitBall n ↦ Complex.exp ((t : ℂ) * g z.1)) := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  exact (isMultiplier_druryArveson_iff_besovDirichlet h_eq _).mpr
    (isMultiplier_exp_mul_log_of_isMultiplier_besovDirichlet
      ((isMultiplier_druryArveson_iff_besovDirichlet h_eq f).mp hf) hc hg_diff hexp t)

/-- **Real-power multiplier theorem for `Complex.unitBallRpow` on `DruryArvesonSpace n`.**
If the restriction of `fExt` to `unitBall n` is a multiplier of `DruryArvesonSpace n` and bounded
away from zero on `unitBall n`, then `unitBallRpow fExt t` restricted to `unitBall n` is a
multiplier of `DruryArvesonSpace n` for every `t : ℝ`. -/
theorem isMultiplier_unitBallRpow_of_isMultiplier_druryArveson {n : ℕ}
    {fExt : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ fExt z.1))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖fExt z.1‖) (t : ℝ) :
    RKHS.IsMultiplier (DruryArvesonSpace n)
      (fun z : unitBall n ↦ unitBallRpow fExt t z.1) := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  exact (isMultiplier_druryArveson_iff_besovDirichlet h_eq _).mpr
    (isMultiplier_unitBallRpow_of_isMultiplier_besovDirichlet
      ((isMultiplier_druryArveson_iff_besovDirichlet h_eq _).mp hf) hc t)

/-- **Existential real-power multiplier theorem on `DruryArvesonSpace n`.**
If `f : unitBall n → ℂ` is a multiplier of `DruryArvesonSpace n` satisfying `c ≤ ‖f z‖` on
`unitBall n` for some `c > 0`, then for every `t : ℝ`, `f` admits a holomorphic logarithm `g` on
`unitBall n` such that `z ↦ exp (t * g z)` is a multiplier of `DruryArvesonSpace n`. -/
theorem isMultiplier_rpow_of_isMultiplier_druryArveson {n : ℕ}
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (DruryArvesonSpace n) f)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖f z‖) (t : ℝ) :
    ∃ F : unitBall n → ℂ,
      (∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ g (unitBall n) ∧
        (∀ z : unitBall n, Complex.exp (g z.1) = f z) ∧
        ∀ z : unitBall n, F z = Complex.exp ((t : ℂ) * g z.1)) ∧
      RKHS.IsMultiplier (DruryArvesonSpace n) F := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  obtain ⟨F, hF_ex, hF_mult⟩ := isMultiplier_rpow_of_isMultiplier_besovDirichlet
    ((isMultiplier_druryArveson_iff_besovDirichlet h_eq f).mp hf) hc t
  exact ⟨F, hF_ex, (isMultiplier_druryArveson_iff_besovDirichlet h_eq F).mpr hF_mult⟩

/-- **One-function corona theorem on `DruryArvesonSpace n`.**
If `f : unitBall n → ℂ` is a multiplier of `DruryArvesonSpace n` and `c ≤ ‖f z‖` on `unitBall n`
for some `c > 0`, then `z ↦ (f z)⁻¹` is also a multiplier of `DruryArvesonSpace n`. -/
theorem isMultiplier_inv_of_isMultiplier_druryArveson {n : ℕ}
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (DruryArvesonSpace n) f)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖f z‖) :
    RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ (f z)⁻¹) := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  exact (isMultiplier_druryArveson_iff_besovDirichlet h_eq _).mpr
    (isMultiplier_inv_of_isMultiplier_besovDirichlet
      ((isMultiplier_druryArveson_iff_besovDirichlet h_eq f).mp hf) hc)

end RealPowers

/-! ### Logarithms of Non-Vanishing Multipliers on $H^2_n$ -/

section Logarithms

/-- **Branch-independent logarithmic multiplier characterization on `DruryArvesonSpace n`.**
If `f : unitBall n → ℂ` is a multiplier of `DruryArvesonSpace n` and `g` is a holomorphic
logarithm of `f` on `unitBall n`, then `z ↦ g z` is a multiplier of `DruryArvesonSpace n` if and
only if `g` is bounded on `unitBall n`. -/
theorem isMultiplier_log_iff_bddAbove_druryArveson {n : ℕ} {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (DruryArvesonSpace n) f)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg_diff : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ z : unitBall n, Complex.exp (g z.1) = f z) :
    RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ g z.1) ↔
      BddAbove (Set.range fun z : unitBall n ↦ ‖g z.1‖) := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  exact (isMultiplier_druryArveson_iff_besovDirichlet h_eq _).trans
    (isMultiplier_log_iff_bddAbove_besovDirichlet
      ((isMultiplier_druryArveson_iff_besovDirichlet h_eq f).mp hf) hg_diff hexp)

/-- **Canonical logarithmic multiplier characterization for `Complex.unitBallLog` on
`DruryArvesonSpace n`.** If the restriction of `fExt` to `unitBall n` is a nowhere-vanishing
multiplier of `DruryArvesonSpace n`, then `unitBallLog fExt` is a multiplier of
`DruryArvesonSpace n` if and only if it is bounded on `unitBall n`. -/
theorem isMultiplier_unitBallLog_iff_bddAbove_druryArveson {n : ℕ}
    {fExt : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ fExt z.1))
    (hf_ne : ∀ z ∈ unitBall n, fExt z ≠ 0) :
    RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ unitBallLog fExt z.1) ↔
      BddAbove (Set.range fun z : unitBall n ↦ ‖unitBallLog fExt z.1‖) := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  exact (isMultiplier_druryArveson_iff_besovDirichlet h_eq _).trans
    (isMultiplier_unitBallLog_iff_bddAbove_besovDirichlet
      ((isMultiplier_druryArveson_iff_besovDirichlet h_eq _).mp hf) hf_ne)

/-- **Existential logarithmic multiplier characterization on `DruryArvesonSpace n`.**
If `f : unitBall n → ℂ` is a nowhere-vanishing multiplier of `DruryArvesonSpace n`, then `f` admits
a holomorphic logarithm `g` on `unitBall n` such that `g` is a multiplier of `DruryArvesonSpace n`
if and only if `g` is bounded on `unitBall n`. -/
theorem exists_log_isMultiplier_iff_bddAbove_druryArveson {n : ℕ}
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (DruryArvesonSpace n) f)
    (hf_ne : ∀ z : unitBall n, f z ≠ 0) :
    ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ g (unitBall n) ∧
      (∀ z : unitBall n, Complex.exp (g z.1) = f z) ∧
      (RKHS.IsMultiplier (DruryArvesonSpace n) (fun z : unitBall n ↦ g z.1) ↔
        BddAbove (Set.range fun z : unitBall n ↦ ‖g z.1‖)) := by
  obtain ⟨m₀, k₀, _, h_eq⟩ := exists_besovParams_of_dim n
  obtain ⟨g, hg_diff, hexp, h_iff⟩ := exists_log_isMultiplier_iff_bddAbove_besovDirichlet
    ((isMultiplier_druryArveson_iff_besovDirichlet h_eq f).mp hf) hf_ne
  exact ⟨g, hg_diff, hexp, (isMultiplier_druryArveson_iff_besovDirichlet h_eq _).trans h_iff⟩

end Logarithms

/-! ### Non-Vacuity Concrete Witness on `DruryArvesonSpace 2` -/

section Witness

/-- Concrete non-vacuity witness on `DruryArvesonSpace 2`: for the affine multiplier
`f(z) = 2 + z_0`, we have `1 ≤ ‖f z‖ ≤ 3` on `unitBall 2`, so `f⁻¹`, `f^(1/2)`
(`unitBallRpow fExt (1 / 2)`), and `unitBallLog fExt` are all multipliers of
`DruryArvesonSpace 2`. -/
theorem druryArveson_fin2_roots_logs_witness :
    let fExt : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 2 + z 0
    let f : unitBall 2 → ℂ := fun z ↦ fExt z.1
    RKHS.IsMultiplier (DruryArvesonSpace 2) f ∧
      (∀ z : unitBall 2, 1 ≤ ‖f z‖ ∧ ‖f z‖ ≤ 3) ∧
      RKHS.IsMultiplier (DruryArvesonSpace 2) (fun z : unitBall 2 ↦ (f z)⁻¹) ∧
      RKHS.IsMultiplier (DruryArvesonSpace 2)
        (fun z : unitBall 2 ↦ unitBallRpow fExt (1 / 2) z.1) ∧
      RKHS.IsMultiplier (DruryArvesonSpace 2)
        (fun z : unitBall 2 ↦ unitBallLog fExt z.1) := by
  intro fExt f
  have hf : RKHS.IsMultiplier (DruryArvesonSpace 2) f :=
    (RKHS.isMultiplier_const (DruryArvesonSpace 2) 2).add
      (DruryArvesonSpace.isMultiplier_coord 2 0)
  have hf_bounds : ∀ z : unitBall 2, 1 ≤ ‖f z‖ ∧ ‖f z‖ ≤ 3 := fun z ↦ by
    have hz0 : ‖z.1 0‖ < 1 := (PiLp.norm_apply_le z.1 0).trans_lt (mem_unitBall_iff.mp z.2)
    have hlo : 1 ≤ ‖(2 : ℂ) + z.1 0‖ := by
      have h1 := norm_sub_norm_le (2 : ℂ) (-(z.1 0))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at h1; linarith
    exact ⟨hlo, (norm_add_le (2 : ℂ) (z.1 0)).trans (by rw [Complex.norm_ofNat]; linarith)⟩
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall 2, c ≤ ‖f z‖ :=
    ⟨1, zero_lt_one, fun z ↦ (hf_bounds z).1⟩
  have hfExt_ne : ∀ z ∈ unitBall 2, fExt z ≠ 0 := fun z hz h0 ↦ by
    have := (hf_bounds ⟨z, hz⟩).1; change 1 ≤ ‖fExt z‖ at this; rw [h0, norm_zero] at this; linarith
  have hlog_eq : ∀ z : unitBall 2, unitBallLog fExt z.1 = Complex.log (fExt z.1) := by
    have hfExt_diff_all : Differentiable ℂ fExt :=
      (differentiable_const (2 : ℂ)).fun_add
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
    have hslit : ∀ z ∈ unitBall 2, fExt z ∈ Complex.slitPlane := fun z hz ↦ Or.inl <| by
      have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_unitBall_iff.mp hz)
      have hre : |(z 0).re| < 1 := (Complex.abs_re_le_norm (z 0)).trans_lt hz0
      have hre_val : (fExt z).re = 2 + (z 0).re := by simp [fExt]
      linarith [(abs_lt.mp hre).1]
    have hg_diff : DifferentiableOn ℂ (fun z ↦ Complex.log (fExt z)) (unitBall 2) := fun z hz ↦
      ((Complex.differentiableAt_log (hslit z hz)).comp z (hfExt_diff_all z)).differentiableWithinAt
    exact fun z ↦ (eqOn_unitBallLog_of_exp_eqOn hfExt_diff_all.differentiableOn hfExt_ne
      hg_diff.continuousOn (fun z hz ↦ Complex.exp_log (hfExt_ne z hz)) rfl z.2).symm
  have hlog_bdd : BddAbove (Set.range fun z : unitBall 2 ↦ ‖unitBallLog fExt z.1‖) := by
    refine ⟨Real.log 3 + Real.pi, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only; rw [hlog_eq z]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (Complex.log (fExt z.1))
    have hre : |(Complex.log (fExt z.1)).re| ≤ Real.log 3 := by
      rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (hf_bounds z).1)]
      exact Real.log_le_log (by linarith [(hf_bounds z).1]) (hf_bounds z).2
    linarith [Complex.log_im (fExt z.1) ▸ Complex.abs_arg_le_pi (fExt z.1)]
  exact ⟨hf, hf_bounds, isMultiplier_inv_of_isMultiplier_druryArveson hf hc,
    isMultiplier_unitBallRpow_of_isMultiplier_druryArveson hf hc (1 / 2),
    (isMultiplier_unitBallLog_iff_bddAbove_druryArveson hf hfExt_ne).mpr hlog_bdd⟩

end Witness

end Papers.arxiv_2405_14401

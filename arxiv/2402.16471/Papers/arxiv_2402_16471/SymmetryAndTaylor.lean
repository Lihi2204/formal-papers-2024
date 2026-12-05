module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.Basic
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Papers.arxiv_2402_16471.PhaseModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetries, Taylor Expansions, and Pitchfork Bifurcations

Formalizes the single-harmonic degenerate vertical branch, zero-phase-shift parameter symmetry
and necessity of nonzero phase shifts $\gamma_m$, Hansel--Mato--Meunier (HMM) 2-harmonic symmetry,
analytic smoothness, third-order Taylor expansions at $\psi \in \{0, \pi\}$, and the pitchfork
bifurcation and emerging-branch stability bridge via `Bifurcation.ScalarNormalForm` for
Ocampo-Espindola, Kiss, Bick, and Wedgwood (`arXiv:2402.16471`). All results are proved under
standard Lean axioms.

## Main declarations

- **Single-harmonic degenerate branch**: `critD1Zero_single_harmonic`, `critD1Pi_single_harmonic`,
  `phaseDiffField_single_harmonic_vertical`.
- **Zero-phase-shift and even-harmonic symmetries**: `phaseDiffField_pi_sub`,
  `hasDerivAt_pi_sub_of_phaseDiff`, `phaseDiffField_midpoint_zero`,
  `critD1Pi_pi_sub_of_gamma_zero`, `litD1Pi_pi_sub_of_gamma_zero`,
  `critD3Pi_pi_sub_of_gamma_zero`, `litD3Pi_pi_sub_of_gamma_zero`,
  `phaseDiffField_pi_div_two_eq_zero_of_even_zero`, `critD1Zero_pi_div_two_eq_zero_of_even_zero`,
  `critD1Pi_pi_div_two_eq_zero_of_even_zero`, `critD1Pi_eq_neg_critD1Zero_of_even_zero`,
  `critD3Pi_eq_neg_critD3Zero_of_even_zero`, `identical_criticality_of_gamma_zero`.
- **HMM 2-harmonic symmetry**: `hmmAmps`, `hmmAmps_def`, `hmmAmps_apply`,
  `hmmCoupling_eq_couplingFn_hmmAmps`, `hmm_identical_criticality`,
  `hmm_critD1Pi_unique_of_abs_le_half`, `hmm_identical_criticality_of_abs_le_half`.
- **Smoothness and Taylor expansions**: `phaseDiffFieldPi`, `phaseDiffFieldPi_def`,
  `phaseDiffFieldPi_apply`, `phaseDiffFieldPi_zero_right`, `deriv_phaseDiffFieldPi_eq`,
  `phaseDiffField_contDiff`, `phaseDiffFieldPi_contDiff`, `deriv_phaseDiffField_zero`,
  `iteratedDeriv_two_phaseDiffField_zero`, `iteratedDeriv_three_phaseDiffField_zero`,
  `deriv_phaseDiffFieldPi_zero`, `iteratedDeriv_two_phaseDiffFieldPi_zero`,
  `iteratedDeriv_three_phaseDiffFieldPi_zero`, `hasDerivAt_critD1Zero`, `deriv_critD1Zero_eq`,
  `hasDerivAt_critD1Pi`, `deriv_critD1Pi_eq`, `phaseDiffField_taylor_zero`,
  `phaseDiffFieldPi_taylor_zero`.
- **Pitchfork bifurcation and emerging-branch stability**: `isBifurcationPoint_zero_of_transverse`,
  `pitchfork_supercritical_zero`, `pitchfork_subcritical_zero`, `pitchfork_at_zero_of_transverse`,
  `isBifurcationPoint_pi_of_transverse`, `isBifurcationPointAlong_pi_of_transverse`,
  `pitchfork_supercritical_pi`, `pitchfork_subcritical_pi`, `pitchfork_at_pi_of_transverse`.

## Source correspondence

- `GoingStrong_FINAL.tex:283-286` (single-harmonic vertical branch):
  `critD1Zero_single_harmonic`, `critD1Pi_single_harmonic`,
  `phaseDiffField_single_harmonic_vertical`.
- `GoingStrong_FINAL.tex:299-306` ($\gamma_m = 0$ symmetry and necessity):
  `phaseDiffField_pi_sub`, `hasDerivAt_pi_sub_of_phaseDiff`, `phaseDiffField_midpoint_zero`,
  `critD1Pi_pi_sub_of_gamma_zero`, `critD3Pi_pi_sub_of_gamma_zero`,
  `phaseDiffField_pi_div_two_eq_zero_of_even_zero`, `identical_criticality_of_gamma_zero`.
- `GoingStrong_FINAL.tex:315-341` (Taylor expansion, pitchfork bifurcations, criticality):
  `phaseDiffFieldPi`, `deriv_phaseDiffField_zero`, `iteratedDeriv_three_phaseDiffField_zero`,
  `deriv_phaseDiffFieldPi_zero`, `iteratedDeriv_three_phaseDiffFieldPi_zero`,
  `phaseDiffField_taylor_zero`, `phaseDiffFieldPi_taylor_zero`,
  `isBifurcationPoint_zero_of_transverse`, `pitchfork_at_zero_of_transverse`,
  `isBifurcationPoint_pi_of_transverse`, `pitchfork_at_pi_of_transverse`.
- `GoingStrong_FINAL.tex:684-690` (HMM 2-harmonic symmetry): `hmmAmps`,
  `hmm_identical_criticality`, `hmm_identical_criticality_of_abs_le_half`.

## Formalization Notes

None beyond those documented in `Papers/arxiv_2402_16471/PhaseModel.lean`. Notice that the
supercritical/subcritical stability statements in `pitchfork_at_zero_of_transverse` and
`pitchfork_at_pi_of_transverse` use the exact Taylor coefficients `critD3Zero` and `critD3Pi`.
-/

public section

namespace Papers.arxiv_2402_16471

open scoped Topology

/-! ### Single-harmonic degenerate vertical branch -/

section SingleHarmonic

private lemma cos_eq_zero_iff_pi_div_two_add_int_mul_pi (α : ℝ) :
    Real.cos α = 0 ↔ ∃ q : ℤ, α = Real.pi / 2 + q * Real.pi := by
  have h : Real.cos α = 0 ↔ Real.sin (α - Real.pi / 2) = 0 := by
    rw [Real.sin_sub_pi_div_two, neg_eq_zero]
  rw [h, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, by linarith⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, by ring⟩

private lemma sum_single_harmonic {n : ℕ} {s a γ : ℕ → ℝ} {α : ℝ} (hn : 1 ≤ n)
    (hγ1 : γ 1 = 0) (ha : ∀ m ∈ Finset.Icc 2 n, a m = 0) :
    ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * α + γ m) =
      s 1 * a 1 * Real.cos α := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [Finset.sum_eq_single (1 : ℕ)
    (fun m hm hm1 ↦ by
      have hm2 : m ∈ Finset.Icc 2 n :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
      simp [ha m hm2])
    (fun hnot ↦ absurd h1 hnot)]
  simp [hγ1]

/-- For a single nontrivial harmonic ($a_1 \ne 0$, $\gamma_1 = 0$, $a_m = 0$ for $2 \le m \le n$),
the exact linear stability coefficient at $\psi = 0$ vanishes iff
$\alpha = \pi/2 + q\pi$ for some $q \in \mathbb{Z}$. -/
theorem critD1Zero_single_harmonic {n : ℕ} {a γ : ℕ → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (ha1 : a 1 ≠ 0) (hγ1 : γ 1 = 0) (ha : ∀ m ∈ Finset.Icc 2 n, a m = 0) :
    critD1Zero n a γ α = 0 ↔ ∃ q : ℤ, α = Real.pi / 2 + q * Real.pi := by
  have hsum : critD1Zero n a γ α = -(a 1 * Real.cos α) := by
    rw [critD1Zero_apply]
    have hs := sum_single_harmonic (s := fun _ ↦ 1) (α := α) hn hγ1 ha
    simpa [one_mul] using congrArg Neg.neg hs
  rw [hsum, neg_eq_zero, mul_eq_zero, or_iff_right ha1]
  exact cos_eq_zero_iff_pi_div_two_add_int_mul_pi α

/-- For a single nontrivial harmonic ($a_1 \ne 0$, $\gamma_1 = 0$, $a_m = 0$ for $2 \le m \le n$),
the exact linear stability coefficient at $\psi = \pi$ vanishes iff
$\alpha = \pi/2 + q\pi$ for some $q \in \mathbb{Z}$. -/
theorem critD1Pi_single_harmonic {n : ℕ} {a γ : ℕ → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (ha1 : a 1 ≠ 0) (hγ1 : γ 1 = 0) (ha : ∀ m ∈ Finset.Icc 2 n, a m = 0) :
    critD1Pi n a γ α = 0 ↔ ∃ q : ℤ, α = Real.pi / 2 + q * Real.pi := by
  have hsum : critD1Pi n a γ α = a 1 * Real.cos α := by
    rw [critD1Pi_apply, sum_single_harmonic (s := fun m ↦ (-1 : ℝ) ^ m) hn hγ1 ha]
    ring
  rw [hsum, mul_eq_zero, or_iff_right ha1]
  exact cos_eq_zero_iff_pi_div_two_add_int_mul_pi α

/-- Along the vertical branch $\alpha = \pi/2 + q\pi$ ($q \in \mathbb{Z}$) of a single-harmonic
coupling function ($\gamma_1 = 0$, $a_m = 0$ for $2 \le m \le n$), every phase difference
$\psi \in \mathbb{R}$ is an equilibrium of the reduced phase-difference field. -/
theorem phaseDiffField_single_harmonic_vertical {n : ℕ} {a γ : ℕ → ℝ} {α : ℝ}
    (hγ1 : γ 1 = 0) (ha : ∀ m ∈ Finset.Icc 2 n, a m = 0)
    {q : ℤ} (hα : α = Real.pi / 2 + q * Real.pi) (ψ : ℝ) :
    phaseDiffField n a γ α ψ = 0 := by
  rw [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  by_cases hm1 : m = 1
  · subst hm1
    simp [hγ1, (cos_eq_zero_iff_pi_div_two_add_int_mul_pi α).mpr ⟨q, hα⟩]
  · have hm2 : m ∈ Finset.Icc 2 n :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
    simp [ha m hm2]

end SingleHarmonic

/-! ### Zero-phase-shift parameter symmetry and necessity -/

section Symmetry

private lemma couplingFn_neg_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (φ : ℝ) :
    couplingFn n a γ (-φ) = -couplingFn n a γ φ := by
  rw [couplingFn_apply, couplingFn_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hγ m hm, add_zero, add_zero, mul_neg, Real.sin_neg]
  ring

/-- When all harmonic phase shifts vanish ($\gamma_m = 0$ for $1 \le m \le n$), the reduced
phase-difference field satisfies the parameter symmetry
$(\psi, \alpha) \mapsto (\pi - \psi, \pi - \alpha)$ reversing time. -/
theorem phaseDiffField_pi_sub {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (α ψ : ℝ) :
    phaseDiffField n a γ (Real.pi - α) (Real.pi - ψ) = -phaseDiffField n a γ α ψ := by
  rw [phaseDiffField_apply, phaseDiffField_apply]
  have h1 : -(Real.pi - ψ) + (Real.pi - α) = -(-ψ + α) := by ring
  have h2 : (Real.pi - ψ) + (Real.pi - α) = -(ψ + α) + 2 * Real.pi := by ring
  rw [h1, h2, couplingFn_periodic n a γ (-(ψ + α)),
    couplingFn_neg_of_gamma_zero hγ (-ψ + α),
    couplingFn_neg_of_gamma_zero hγ (ψ + α)]
  ring

/-- Under $\gamma_m = 0$, reflecting any trajectory $\psi(t)$ of the reduced phase-difference ODE
at parameter $\alpha$ yields a trajectory $\pi - \psi(t)$ at parameter $\pi - \alpha$. -/
theorem hasDerivAt_pi_sub_of_phaseDiff {n : ℕ} {a γ : ℕ → ℝ} {α : ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) {ψ : ℝ → ℝ}
    (hψ : ∀ t : ℝ, HasDerivAt ψ (phaseDiffField n a γ α (ψ t)) t) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ Real.pi - ψ s)
      (phaseDiffField n a γ (Real.pi - α) (Real.pi - ψ t)) t := by
  intro t
  have hd := (hasDerivAt_const t Real.pi).sub (hψ t)
  convert hd using 1
  rw [phaseDiffField_pi_sub hγ α (ψ t)]
  ring

/-- Under $\gamma_m = 0$, the midpoint $\psi = \pi/2$ is an equilibrium at $\alpha = \pi/2$. -/
theorem phaseDiffField_midpoint_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) :
    phaseDiffField n a γ (Real.pi / 2) (Real.pi / 2) = 0 := by
  have h := phaseDiffField_pi_sub (a := a) hγ (Real.pi / 2) (Real.pi / 2)
  have harg : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [harg] at h
  linarith

private lemma cos_nat_mul_pi_sub (m : ℕ) (α : ℝ) :
    Real.cos (m * (Real.pi - α)) = (-1 : ℝ) ^ m * Real.cos (m * α) := by
  rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]

private lemma neg_one_pow_sq (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← mul_pow]
  simp

/-- Under $\gamma_m = 0$, the exact linear Taylor coefficient at $\psi = \pi$ evaluated at
$\pi - \alpha$ equals the exact linear Taylor coefficient at $\psi = 0$ evaluated at $\alpha$. -/
theorem critD1Pi_pi_sub_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (α : ℝ) :
    critD1Pi n a γ (Real.pi - α) = critD1Zero n a γ α := by
  rw [critD1Pi_apply, critD1Zero_apply]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hγ m hm, add_zero, add_zero, cos_nat_mul_pi_sub]
  calc
    (-1 : ℝ) ^ m * (m : ℝ) * a m * ((-1 : ℝ) ^ m * Real.cos (m * α))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m : ℝ) * a m * Real.cos (m * α)) := by ring
    _ = (m : ℝ) * a m * Real.cos (m * α) := by rw [neg_one_pow_sq, one_mul]

/-- Literal-coefficient form of `critD1Pi_pi_sub_of_gamma_zero`. -/
theorem litD1Pi_pi_sub_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (α : ℝ) :
    litD1Pi n a γ (Real.pi - α) = litD1Zero n a γ α := by
  rw [litD1Pi_eq_neg, litD1Zero_eq_neg, critD1Pi_pi_sub_of_gamma_zero hγ α]

/-- Under $\gamma_m = 0$, the exact cubic criticality coefficient at $\psi = \pi$ evaluated at
$\pi - \alpha$ equals `critD3Zero n a γ α`. -/
theorem critD3Pi_pi_sub_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (α : ℝ) :
    critD3Pi n a γ (Real.pi - α) = critD3Zero n a γ α := by
  rw [critD3Pi_apply, critD3Zero_apply]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hγ m hm, add_zero, add_zero, cos_nat_mul_pi_sub]
  calc
    (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * ((-1 : ℝ) ^ m * Real.cos (m * α))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m : ℝ) ^ 3 * a m * Real.cos (m * α)) := by ring
    _ = (m : ℝ) ^ 3 * a m * Real.cos (m * α) := by rw [neg_one_pow_sq, one_mul]

/-- Literal-coefficient form of `critD3Pi_pi_sub_of_gamma_zero`. -/
theorem litD3Pi_pi_sub_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (α : ℝ) :
    litD3Pi n a γ (Real.pi - α) = litD3Zero n a γ α := by
  rw [litD3Pi_eq_neg, litD3Zero_eq_neg, critD3Pi_pi_sub_of_gamma_zero hγ α]

private lemma cos_odd_mul_pi_div_two {m : ℕ} (hm : ¬ Even m) :
    Real.cos (m * (Real.pi / 2)) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hm
  refine (cos_eq_zero_iff_pi_div_two_add_int_mul_pi _).mpr ⟨k, ?_⟩
  push_cast
  ring

/-- When $\gamma_m = 0$ and all even harmonics vanish ($a_m = 0$ for even $m \in \{1, \dots, n\}$),
the vector field vanishes identically in $\psi$ at $\alpha = \pi/2$. -/
theorem phaseDiffField_pi_div_two_eq_zero_of_even_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0)
    (heven : ∀ m ∈ Finset.Icc 1 n, Even m → a m = 0) (ψ : ℝ) :
    phaseDiffField n a γ (Real.pi / 2) ψ = 0 := by
  rw [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  by_cases hm_even : Even m
  · simp [heven m hm hm_even]
  · simp [hγ m hm, cos_odd_mul_pi_div_two hm_even]

/-- Under $\gamma_m = 0$ and vanishing even harmonics, `critD1Zero` vanishes at $\alpha = \pi/2$. -/
theorem critD1Zero_pi_div_two_eq_zero_of_even_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0)
    (heven : ∀ m ∈ Finset.Icc 1 n, Even m → a m = 0) :
    critD1Zero n a γ (Real.pi / 2) = 0 := by
  rw [critD1Zero_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  by_cases hm_even : Even m
  · simp [heven m hm hm_even]
  · simp [hγ m hm, cos_odd_mul_pi_div_two hm_even]

/-- Under $\gamma_m = 0$ and vanishing even harmonics, `critD1Pi` vanishes at $\alpha = \pi/2$. -/
theorem critD1Pi_pi_div_two_eq_zero_of_even_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0)
    (heven : ∀ m ∈ Finset.Icc 1 n, Even m → a m = 0) :
    critD1Pi n a γ (Real.pi / 2) = 0 := by
  have harg : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [← harg, critD1Pi_pi_sub_of_gamma_zero hγ (Real.pi / 2)]
  exact critD1Zero_pi_div_two_eq_zero_of_even_zero hγ heven

private lemma neg_one_pow_of_not_even {m : ℕ} (hm : ¬ Even m) : (-1 : ℝ) ^ m = -1 := by
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hm
  simp [pow_add, pow_mul]

/-- For arbitrary phase shifts $\gamma_m$, if all even harmonics vanish ($a_m = 0$ for even $m$),
then `critD1Pi` is the negative of `critD1Zero` at every $\alpha$. -/
theorem critD1Pi_eq_neg_critD1Zero_of_even_zero {n : ℕ} {a γ : ℕ → ℝ}
    (heven : ∀ m ∈ Finset.Icc 1 n, Even m → a m = 0) (α : ℝ) :
    critD1Pi n a γ α = -critD1Zero n a γ α := by
  rw [critD1Pi_apply, critD1Zero_apply, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  by_cases hm_even : Even m
  · simp [heven m hm hm_even]
  · rw [neg_one_pow_of_not_even hm_even]
    ring

/-- For arbitrary phase shifts $\gamma_m$, if all even harmonics vanish ($a_m = 0$ for even $m$),
then `critD3Pi` is the negative of `critD3Zero` at every $\alpha$. -/
theorem critD3Pi_eq_neg_critD3Zero_of_even_zero {n : ℕ} {a γ : ℕ → ℝ}
    (heven : ∀ m ∈ Finset.Icc 1 n, Even m → a m = 0) (α : ℝ) :
    critD3Pi n a γ α = -critD3Zero n a γ α := by
  rw [critD3Pi_apply, critD3Zero_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  by_cases hm_even : Even m
  · simp [heven m hm hm_even]
  · rw [neg_one_pow_of_not_even hm_even]
    ring

/-- Necessity of nonzero phase shifts: when $\gamma_m = 0$ for all $1 \le m \le n$ and
`critD1Pi` has at most one root in $(0, \pi)$, any bifurcation points $\alpha_0, \alpha_\pi \in
(0, \pi)$ of $\psi = 0$ and $\psi = \pi$ satisfy $\alpha_\pi = \pi - \alpha_0$ and have
identical criticality `critD3Pi n a γ απ = critD3Zero n a γ α₀`. -/
theorem identical_criticality_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ} {α₀ απ : ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0)
    (hα₀ : α₀ ∈ Set.Ioo 0 Real.pi) (hαπ : απ ∈ Set.Ioo 0 Real.pi)
    (h0 : critD1Zero n a γ α₀ = 0) (hπ : critD1Pi n a γ απ = 0)
    (huniq : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ y ∈ Set.Ioo 0 Real.pi,
      critD1Pi n a γ x = 0 → critD1Pi n a γ y = 0 → x = y) :
    απ = Real.pi - α₀ ∧ critD3Pi n a γ απ = critD3Zero n a γ α₀ := by
  have hsub_mem : Real.pi - α₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨sub_pos.mpr hα₀.2, sub_lt_self Real.pi hα₀.1⟩
  have hsub_zero : critD1Pi n a γ (Real.pi - α₀) = 0 := by
    rw [critD1Pi_pi_sub_of_gamma_zero hγ α₀, h0]
  have heq : απ = Real.pi - α₀ := huniq απ hαπ (Real.pi - α₀) hsub_mem hπ hsub_zero
  refine ⟨heq, ?_⟩
  rw [heq, critD3Pi_pi_sub_of_gamma_zero hγ α₀]

/-- Harmonic amplitude sequence for the 2-harmonic Hansel--Mato--Meunier (HMM) coupling
function: $a_1 = 2$, $a_2 = -2r$, and $a_m = 0$ for $m \notin \{1, 2\}$. -/
def hmmAmps (r : ℝ) : ℕ → ℝ :=
  fun m ↦ if m = 1 then 2 else if m = 2 then -2 * r else 0

/-- Definitional unfolding of `hmmAmps`. -/
theorem hmmAmps_def (r : ℝ) :
    hmmAmps r = fun m ↦ if m = 1 then 2 else if m = 2 then -2 * r else 0 := by
  rfl

/-- Pointwise evaluation of `hmmAmps`. -/
@[simp]
theorem hmmAmps_apply (r : ℝ) (m : ℕ) :
    hmmAmps r m = if m = 1 then 2 else if m = 2 then -2 * r else 0 := by
  rfl

/-- Expresses `hmmCoupling` via `couplingFn` and `hmmAmps`. -/
theorem hmmCoupling_eq_couplingFn_hmmAmps (r τ φ : ℝ) :
    hmmCoupling r τ φ = couplingFn 2 (hmmAmps r) (fun _ ↦ 0) (φ - τ) := by
  simpa [hmmAmps_def] using hmmCoupling_eq_couplingFn r τ φ

/-- Symmetry of criticality coefficients for the 2-harmonic HMM coupling at $\gamma = 0$. -/
theorem hmm_identical_criticality (r α : ℝ) :
    critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) (Real.pi - α) =
        critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α ∧
      critD3Pi 2 (hmmAmps r) (fun _ ↦ 0) (Real.pi - α) =
        critD3Zero 2 (hmmAmps r) (fun _ ↦ 0) α :=
  ⟨critD1Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl) α,
    critD3Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl) α⟩

private lemma hmm_critD1Pi_eq (r α : ℝ) :
    critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) α =
      2 * (4 * r * Real.cos α ^ 2 + Real.cos α - 2 * r) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD1Pi_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, one_mul, add_zero, Nat.cast_ofNat, hmmAmps_apply, ↓reduceIte,
    show (2 : ℕ) ≠ 1 by norm_num]
  rw [Real.cos_two_mul]
  ring

private lemma cos_Ioo_bounds {z : ℝ} (hz : z ∈ Set.Ioo 0 Real.pi) :
    -1 < Real.cos z ∧ Real.cos z < 1 :=
  ⟨Real.cos_pi ▸ Real.strictAntiOn_cos ⟨hz.1.le, hz.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hz.2,
   Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1⟩

/-- For $|r| \le 1/2$, the HMM linear coefficient `critD1Pi 2 (hmmAmps r) (fun _ ↦ 0)` has at
most one root in $(0, \pi)$. -/
theorem hmm_critD1Pi_unique_of_abs_le_half {r : ℝ} (hr : |r| ≤ 1 / 2)
    {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (hy : y ∈ Set.Ioo 0 Real.pi)
    (hx0 : critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) x = 0)
    (hy0 : critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) y = 0) :
    x = y := by
  rw [hmm_critD1Pi_eq] at hx0 hy0
  have hqx : 4 * r * Real.cos x ^ 2 + Real.cos x - 2 * r = 0 := by linarith
  have hqy : 4 * r * Real.cos y ^ 2 + Real.cos y - 2 * r = 0 := by linarith
  obtain ⟨hcx_neg1, hcx_pos1⟩ := cos_Ioo_bounds hx
  obtain ⟨hcy_neg1, hcy_pos1⟩ := cos_Ioo_bounds hy
  have hcos_eq : Real.cos x = Real.cos y := by
    by_contra hne
    have hdiff : (Real.cos x - Real.cos y) * (4 * r * (Real.cos x + Real.cos y) + 1) = 0 := by
      linear_combination hqx - hqy
    have hsum : 4 * r * (Real.cos x + Real.cos y) + 1 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hr0 : r ≠ 0 := by rintro rfl; norm_num at hsum
    have hprod_eq : 16 * r ^ 2 * (2 * Real.cos x * Real.cos y + 1) = 0 := by
      linear_combination 4 * r * (Real.cos x + Real.cos y) * hsum - 4 * r * hqx - 4 * r * hqy
    have h2xy : 2 * Real.cos x * Real.cos y + 1 = 0 :=
      (mul_eq_zero.mp hprod_eq).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0))
    have h1m : 4 * r * (1 - Real.cos x) * (1 - Real.cos y) = 2 * r + 1 := by
      linear_combination -hsum + 2 * r * h2xy
    have h1p : 4 * r * (1 + Real.cos x) * (1 + Real.cos y) = 2 * r - 1 := by
      linear_combination hsum + 2 * r * h2xy
    have hpos_m : 0 < (1 - Real.cos x) * (1 - Real.cos y) :=
      mul_pos (sub_pos.mpr hcx_pos1) (sub_pos.mpr hcy_pos1)
    have hpos_p : 0 < (1 + Real.cos x) * (1 + Real.cos y) := mul_pos (by linarith) (by linarith)
    have hrb := abs_le.mp hr
    rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
    · have : 4 * r * (1 - Real.cos x) * (1 - Real.cos y) < 0 := by
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos (by linarith) hpos_m
      linarith [hrb.1, h1m]
    · have : 0 < 4 * r * (1 + Real.cos x) * (1 + Real.cos y) := by
        rw [mul_assoc]; exact mul_pos (by linarith) hpos_p
      linarith [hrb.2, h1p]
  exact Real.strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hcos_eq

/-- For the 2-harmonic HMM coupling with $|r| \le 1/2$, any bifurcation points
$\alpha_0, \alpha_\pi \in (0, \pi)$ of $\psi = 0$ and $\psi = \pi$ satisfy
$\alpha_\pi = \pi - \alpha_0$ and have identical criticality. -/
theorem hmm_identical_criticality_of_abs_le_half {r α₀ απ : ℝ} (hr : |r| ≤ 1 / 2)
    (hα₀ : α₀ ∈ Set.Ioo 0 Real.pi) (hαπ : απ ∈ Set.Ioo 0 Real.pi)
    (h0 : critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α₀ = 0)
    (hπ : critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) απ = 0) :
    απ = Real.pi - α₀ ∧
      critD3Pi 2 (hmmAmps r) (fun _ ↦ 0) απ = critD3Zero 2 (hmmAmps r) (fun _ ↦ 0) α₀ :=
  identical_criticality_of_gamma_zero (fun _ _ ↦ rfl) hα₀ hαπ h0 hπ
    (fun _ hx _ hy hx0 hy0 ↦ hmm_critD1Pi_unique_of_abs_le_half hr hx hy hx0 hy0)

end Symmetry

/-! ### Smoothness, Taylor expansions, and pitchfork bifurcations -/

section SmoothnessAndTaylor

/-- Anti-phase-centered reduced phase-difference vector field $u \mapsto
\mathrm{phaseDiffField}(n, a, \gamma, \alpha, \pi + u)$. -/
noncomputable def phaseDiffFieldPi (n : ℕ) (a γ : ℕ → ℝ) (α u : ℝ) : ℝ :=
  phaseDiffField n a γ α (Real.pi + u)

/-- Definitional unfolding of `phaseDiffFieldPi`. -/
theorem phaseDiffFieldPi_def (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffFieldPi n a γ α = fun u ↦ phaseDiffField n a γ α (Real.pi + u) := by
  rfl

/-- Pointwise evaluation of `phaseDiffFieldPi`. -/
@[simp]
theorem phaseDiffFieldPi_apply (n : ℕ) (a γ : ℕ → ℝ) (α u : ℝ) :
    phaseDiffFieldPi n a γ α u = phaseDiffField n a γ α (Real.pi + u) := by
  rfl

/-- Trivial equilibrium $u = 0$ of `phaseDiffFieldPi`. -/
theorem phaseDiffFieldPi_zero_right (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffFieldPi n a γ α 0 = 0 := by
  simp [phaseDiffFieldPi_apply]

/-- Derivative bridge between `phaseDiffFieldPi` and `phaseDiffField`. -/
theorem deriv_phaseDiffFieldPi_eq (n : ℕ) (a γ : ℕ → ℝ) (α u : ℝ) :
    deriv (phaseDiffFieldPi n a γ α) u = deriv (phaseDiffField n a γ α) (Real.pi + u) := by
  rw [phaseDiffFieldPi_def]
  exact deriv_comp_const_add (phaseDiffField n a γ α) Real.pi u

/-- The reduced phase-difference field $(\alpha, \psi) \mapsto \mathrm{phaseDiffField}(n, a, \gamma,
\alpha, \psi)$ is analytic ($C^\omega / C^\infty$). -/
theorem phaseDiffField_contDiff (n : ℕ) (a γ : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) =
      fun p ↦ couplingFn n a γ (-p.2 + p.1) - couplingFn n a γ (p.2 + p.1) := by
    ext p
    rw [phaseDiffField_apply]
  rw [heq]
  exact ((couplingFn_contDiff n a γ).comp (contDiff_snd.neg.add contDiff_fst)).sub
    ((couplingFn_contDiff n a γ).comp (contDiff_snd.add contDiff_fst))

/-- The anti-phase-centered vector field $(\alpha, u) \mapsto \mathrm{phaseDiffFieldPi}(n, a,
\gamma, \alpha, u)$ is analytic ($C^\omega / C^\infty$). -/
theorem phaseDiffFieldPi_contDiff (n : ℕ) (a γ : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ phaseDiffFieldPi n a γ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ phaseDiffFieldPi n a γ p.1 p.2) =
      fun p ↦ phaseDiffField n a γ p.1 (Real.pi + p.2) := by
    ext p
    rw [phaseDiffFieldPi_apply]
  rw [heq]
  exact (phaseDiffField_contDiff n a γ).comp
    (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

private noncomputable def harmonicSum (n : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  -∑ m ∈ Finset.Icc 1 n, w m * Real.sin (m * u)

private lemma phaseDiffField_eq_harmonicSum (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffField n a γ α =
      harmonicSum n (fun m ↦ a m * Real.cos (m * α + γ m)) := by
  ext u
  rw [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, harmonicSum]

private lemma sin_nat_mul_pi_add (m : ℕ) (u : ℝ) :
    Real.sin (m * (Real.pi + u)) = (-1 : ℝ) ^ m * Real.sin (m * u) := by
  rw [mul_add, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_add]

private lemma phaseDiffFieldPi_eq_harmonicSum (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffFieldPi n a γ α =
      harmonicSum n (fun m ↦ (-1 : ℝ) ^ m * a m * Real.cos (m * α + γ m)) := by
  ext u
  rw [phaseDiffFieldPi_apply, phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, harmonicSum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sin_nat_mul_pi_add]
  ring

private noncomputable def harmonicD1 (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  -∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * α + γ m)

private noncomputable def harmonicD3 (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)

private lemma harmonicD1_one_eq_critD1Zero (n : ℕ) (a γ : ℕ → ℝ) :
    harmonicD1 n (fun _ ↦ 1) a γ = critD1Zero n a γ := by
  ext α; rw [harmonicD1, critD1Zero_apply]; simp only [one_mul]

private lemma harmonicD3_one_eq_critD3Zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    harmonicD3 n (fun _ ↦ 1) a γ α = critD3Zero n a γ α := by
  rw [harmonicD3, critD3Zero_apply]; simp only [one_mul]

private lemma harmonicD1_alt_eq_critD1Pi (n : ℕ) (a γ : ℕ → ℝ) :
    harmonicD1 n (fun m ↦ (-1 : ℝ) ^ m) a γ = critD1Pi n a γ := by
  rw [critD1Pi_def]; rfl

private lemma harmonicD3_alt_eq_critD3Pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    harmonicD3 n (fun m ↦ (-1 : ℝ) ^ m) a γ α = critD3Pi n a γ α := by
  rw [harmonicD3, critD3Pi_apply]

private lemma hasDerivAt_nat_mul (m : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x) (m : ℝ) u := by
  simpa using (hasDerivAt_id u).const_mul (m : ℝ)

private lemma hasDerivAt_harmonicSum (n : ℕ) (w : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (harmonicSum n w)
      (-∑ m ∈ Finset.Icc 1 n, (m : ℝ) * w m * Real.cos (m * u)) u := by
  have hsum : HasDerivAt (fun x ↦ ∑ m ∈ Finset.Icc 1 n, w m * Real.sin (m * x))
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * w m * Real.cos (m * u)) u := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    exact ((hasDerivAt_nat_mul m u).sin.const_mul (w m)).congr_deriv (by ring)
  exact hsum.fun_neg

private lemma hasDerivAt_deriv_harmonicSum (n : ℕ) (w : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (deriv (harmonicSum n w))
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * w m * Real.sin (m * u)) u := by
  have hd : deriv (harmonicSum n w) =
      fun x ↦ -∑ m ∈ Finset.Icc 1 n, (m : ℝ) * w m * Real.cos (m * x) :=
    funext fun x ↦ (hasDerivAt_harmonicSum n w x).deriv
  rw [hd]
  have hsum : HasDerivAt (fun x ↦ ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * w m * Real.cos (m * x))
      (-∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * w m * Real.sin (m * u)) u := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    exact ((hasDerivAt_nat_mul m u).cos.const_mul ((m : ℝ) * w m)).congr_deriv (by ring)
  simpa using hsum.fun_neg

private lemma hasDerivAt_deriv_deriv_harmonicSum (n : ℕ) (w : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (deriv (deriv (harmonicSum n w)))
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * w m * Real.cos (m * u)) u := by
  have hd : deriv (deriv (harmonicSum n w)) =
      fun x ↦ ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * w m * Real.sin (m * x) :=
    funext fun x ↦ (hasDerivAt_deriv_harmonicSum n w x).deriv
  rw [hd]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  exact ((hasDerivAt_nat_mul m u).sin.const_mul ((m : ℝ) ^ 2 * w m)).congr_deriv (by ring)

/-- First derivative of `phaseDiffField n a γ α` at $\psi = 0$ equals `critD1Zero n a γ α`. -/
theorem deriv_phaseDiffField_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    deriv (phaseDiffField n a γ α) 0 = critD1Zero n a γ α := by
  rw [phaseDiffField_eq_harmonicSum, (hasDerivAt_harmonicSum _ _ 0).deriv, critD1Zero_apply]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [mul_zero, Real.cos_zero, mul_one]
  ring

/-- Second derivative of `phaseDiffField n a γ α` at $\psi = 0$ vanishes by odd symmetry. -/
theorem iteratedDeriv_two_phaseDiffField_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    iteratedDeriv 2 (phaseDiffField n a γ α) 0 = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, phaseDiffField_eq_harmonicSum,
    (hasDerivAt_deriv_harmonicSum _ _ 0).deriv]
  simp

/-- Third derivative of `phaseDiffField n a γ α` at $\psi = 0$ equals
`6 * critD3Zero n a γ α`. -/
theorem iteratedDeriv_three_phaseDiffField_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    iteratedDeriv 3 (phaseDiffField n a γ α) 0 = 6 * critD3Zero n a γ α := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, phaseDiffField_eq_harmonicSum,
    (hasDerivAt_deriv_deriv_harmonicSum _ _ 0).deriv, critD3Zero_apply, ← mul_assoc]
  norm_num; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

/-- First derivative of `phaseDiffFieldPi n a γ α` at $u = 0$ equals `critD1Pi n a γ α`. -/
theorem deriv_phaseDiffFieldPi_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    deriv (phaseDiffFieldPi n a γ α) 0 = critD1Pi n a γ α := by
  rw [phaseDiffFieldPi_eq_harmonicSum, (hasDerivAt_harmonicSum _ _ 0).deriv, critD1Pi_apply]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [mul_zero, Real.cos_zero, mul_one]
  ring

/-- Second derivative of `phaseDiffFieldPi n a γ α` at $u = 0$ vanishes by odd symmetry. -/
theorem iteratedDeriv_two_phaseDiffFieldPi_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    iteratedDeriv 2 (phaseDiffFieldPi n a γ α) 0 = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, phaseDiffFieldPi_eq_harmonicSum,
    (hasDerivAt_deriv_harmonicSum _ _ 0).deriv]
  simp

/-- Third derivative of `phaseDiffFieldPi n a γ α` at $u = 0$ equals
`6 * critD3Pi n a γ α`. -/
theorem iteratedDeriv_three_phaseDiffFieldPi_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    iteratedDeriv 3 (phaseDiffFieldPi n a γ α) 0 = 6 * critD3Pi n a γ α := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, phaseDiffFieldPi_eq_harmonicSum,
    (hasDerivAt_deriv_deriv_harmonicSum _ _ 0).deriv, critD3Pi_apply, ← mul_assoc]
  norm_num; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

private lemma hasDerivAt_harmonicD1 (n : ℕ) (s a γ : ℕ → ℝ) (α : ℝ) :
    HasDerivAt (harmonicD1 n s a γ)
      (∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m)) α := by
  have hsum : HasDerivAt
      (fun x ↦ ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * x + γ m))
      (-∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m)) α := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hcos := ((hasDerivAt_nat_mul m α).add_const (γ m)).cos
    exact (hcos.const_mul (s m * (m : ℝ) * a m)).congr_deriv (by ring)
  rw [show harmonicD1 n s a γ =
      fun x ↦ -∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * x + γ m) from rfl]
  exact hsum.fun_neg.congr_deriv (neg_neg _)

/-- Differentiability and explicit parameter derivative of `critD1Zero`. -/
theorem hasDerivAt_critD1Zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    HasDerivAt (critD1Zero n a γ)
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m)) α := by
  rw [← harmonicD1_one_eq_critD1Zero]
  simpa only [one_mul] using hasDerivAt_harmonicD1 n (fun _ ↦ 1) a γ α

/-- Explicit parameter derivative formula for `critD1Zero`. -/
theorem deriv_critD1Zero_eq (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    deriv (critD1Zero n a γ) α =
      ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m) :=
  (hasDerivAt_critD1Zero n a γ α).deriv

/-- Differentiability and explicit parameter derivative of `critD1Pi`. -/
theorem hasDerivAt_critD1Pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    HasDerivAt (critD1Pi n a γ)
      (∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m)) α := by
  rw [← harmonicD1_alt_eq_critD1Pi]
  exact hasDerivAt_harmonicD1 n (fun m ↦ (-1 : ℝ) ^ m) a γ α

/-- Explicit parameter derivative formula for `critD1Pi`. -/
theorem deriv_critD1Pi_eq (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    deriv (critD1Pi n a γ) α =
      ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 2 * a m * Real.sin (m * α + γ m) :=
  (hasDerivAt_critD1Pi n a γ α).deriv

private lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦
    (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hderiv t).deriv, sub_nonneg]; exact Real.sin_ge_sub_cube (interior_subset ht)
  have h0 := hmono (by simp) hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦
    (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by ring)).sub (Real.hasDerivAt_sin t))
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hderiv t).deriv, sub_nonneg]; exact cos_le_taylor_four (interior_subset ht)
  have h0 := hmono (by simp) hx hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.sin_zero] at h0
  linarith

private lemma abs_sin_sub_taylor_three_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  wlog hx : 0 ≤ x
  · have h := this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    rw [abs_neg, Real.sin_neg] at h
    have hneg : -Real.sin x - (-x - (-x) ^ 3 / 6) = -(Real.sin x - (x - x ^ 3 / 6)) := by ring
    rwa [hneg, abs_neg] at h
  rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.sin_ge_sub_cube hx))]
  linarith [sin_le_taylor_five hx]

private lemma harmonicSum_taylor_zero (n : ℕ) (w : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ u : ℝ,
      |harmonicSum n w u -
          ((-∑ m ∈ Finset.Icc 1 n, (m : ℝ) * w m) * u +
            ((1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * w m) * u ^ 3)| ≤
        C * |u| ^ 5 := by
  refine ⟨∑ m ∈ Finset.Icc 1 n, |w m| * (m : ℝ) ^ 5 / 120,
    Finset.sum_nonneg fun m _ ↦ by positivity, fun u ↦ ?_⟩
  have hdiff :
      harmonicSum n w u -
          ((-∑ m ∈ Finset.Icc 1 n, (m : ℝ) * w m) * u +
            ((1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * w m) * u ^ 3) =
        -∑ m ∈ Finset.Icc 1 n,
          w m * (Real.sin (m * u) - ((m : ℝ) * u - ((m : ℝ) * u) ^ 3 / 6)) := by
    rw [harmonicSum, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hdiff, abs_neg, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul]
  have hm5 : |(m : ℝ) * u| ^ 5 / 120 = (m : ℝ) ^ 5 / 120 * |u| ^ 5 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), mul_pow]; ring
  calc
    |w m| * |Real.sin ((m : ℝ) * u) - ((m : ℝ) * u - ((m : ℝ) * u) ^ 3 / 6)|
        ≤ |w m| * (|(m : ℝ) * u| ^ 5 / 120) :=
          mul_le_mul_of_nonneg_left (abs_sin_sub_taylor_three_le _) (abs_nonneg _)
    _ = |w m| * (m : ℝ) ^ 5 / 120 * |u| ^ 5 := by rw [hm5]; ring

/-- Fifth-order Taylor remainder estimate for `phaseDiffField` around $\psi = 0$. -/
theorem phaseDiffField_taylor_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    ∃ C ≥ 0, ∀ ψ : ℝ,
      |phaseDiffField n a γ α ψ - (critD1Zero n a γ α * ψ + critD3Zero n a γ α * ψ ^ 3)| ≤
        C * |ψ| ^ 5 := by
  obtain ⟨C, hC, hbound⟩ := harmonicSum_taylor_zero n (fun m ↦ a m * Real.cos (m * α + γ m))
  refine ⟨C, hC, fun ψ ↦ ?_⟩
  convert hbound ψ using 2
  rw [phaseDiffField_eq_harmonicSum, critD1Zero_apply, critD3Zero_apply]
  simp_rw [mul_assoc]

/-- Fifth-order Taylor remainder estimate for `phaseDiffFieldPi` around $u = 0$. -/
theorem phaseDiffFieldPi_taylor_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    ∃ C ≥ 0, ∀ u : ℝ,
      |phaseDiffFieldPi n a γ α u - (critD1Pi n a γ α * u + critD3Pi n a γ α * u ^ 3)| ≤
        C * |u| ^ 5 := by
  obtain ⟨C, hC, hbound⟩ :=
    harmonicSum_taylor_zero n (fun m ↦ (-1 : ℝ) ^ m * a m * Real.cos (m * α + γ m))
  refine ⟨C, hC, fun u ↦ ?_⟩
  have h1 : critD1Pi n a γ α =
      -∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ((-1 : ℝ) ^ m * a m * Real.cos (m * α + γ m)) := by
    rw [critD1Pi_apply]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h3 : critD3Pi n a γ α =
      (1 / 6 : ℝ) *
        ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * ((-1 : ℝ) ^ m * a m * Real.cos (m * α + γ m)) := by
    rw [critD3Pi_apply]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [phaseDiffFieldPi_eq_harmonicSum, h1, h3]
  exact hbound u

/-! ### Pitchfork bifurcation and emerging-branch stability bridge -/

private lemma local_strict_min_of_contDiffOn {φ : ℝ → ℝ} {y₀ ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo (-ε₁) ε₁)) (hφ0 : φ 0 = y₀) (hd0 : deriv φ 0 = 0)
    (hdd : 0 < deriv (deriv φ) 0) :
    ∃ ε ∈ Set.Ioo 0 ε₁,
      StrictAntiOn φ (Set.Icc (-ε) 0) ∧
      StrictMonoOn φ (Set.Icc 0 ε) ∧
      ∀ u ∈ Set.Icc (-ε) ε, u ≠ 0 → y₀ < φ u := by
  have hφ1 : ContDiffOn ℝ 1 (deriv φ) (Set.Ioo (-ε₁) ε₁) :=
    hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdd_cont : ContinuousAt (deriv (deriv φ)) 0 :=
    (hφ1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₁, hε₁⟩)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hdd_cont.eventually (lt_mem_nhds hdd))
  let ε := min (ε₁ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₁) (half_pos hδ)
  have hε_lt₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)
  have hsub : Set.Icc (-ε) ε ⊆ Set.Ioo (-ε₁) ε₁ := Set.Icc_subset_Ioo (neg_lt_neg hε_lt₁) hε_lt₁
  have hd_mono : StrictMonoOn (deriv φ) (Set.Icc (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hφ1.continuousOn.mono hsub) fun u hu ↦ ?_
    have hu' := interior_subset hu
    refine hδ_ball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hu'.1, min_le_right (ε₁ / 2) (δ / 2)],
      by linarith [hu'.2, min_le_right (ε₁ / 2) (δ / 2)]⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
  have hanti : StrictAntiOn φ (Set.Icc (-ε) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hφ.continuousOn.mono ((Set.Icc_subset_Icc_right hε_pos.le).trans hsub)) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    simpa [hd0] using hd_mono ⟨hu.1.le, by linarith [hu.2]⟩ h0_Icc hu.2
  have hmono : StrictMonoOn φ (Set.Icc 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hφ.continuousOn.mono ((Set.Icc_subset_Icc_left (by linarith)).trans hsub)) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    simpa [hd0] using hd_mono h0_Icc ⟨by linarith [hu.1], hu.2.le⟩ hu.1
  refine ⟨ε, ⟨hε_pos, hε_lt₁⟩, hanti, hmono, fun u hu hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [hφ0] using hanti ⟨hu.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · simpa [hφ0] using hmono ⟨le_rfl, by linarith⟩ ⟨hgt.le, hu.2⟩ hgt

private lemma secondary_branch_turning_pos {f : ℝ × ℝ → ℝ} {αCurve : ℝ → ℝ} {α₀ ε₁ η : ℝ}
    (hε₁ : 0 < ε₁) (hη : 0 < η)
    (hαC : ContDiffOn ℝ 2 αCurve (Set.Ioo (-ε₁) ε₁))
    (hαC0 : αCurve 0 = α₀) (hd1 : deriv αCurve 0 = 0)
    (hd2_pos : 0 < deriv (deriv αCurve) 0)
    (hf0 : ∀ α, f (α, 0) = 0)
    (hzero_iff : ∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ u ∈ Set.Ioo (-ε₁) ε₁,
      f (α, u) = 0 ↔ u = 0 ∨ α = αCurve u) :
    ∃ ε ∈ Set.Ioo 0 ε₁,
      (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → α₀ < αCurve u) ∧
      (∀ α ∈ Set.Ioc (α₀ - η) α₀, {u ∈ Set.Ioo (-ε) ε | f (α, u) = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
        ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
          {u ∈ Set.Ioo (-ε) ε | f (α, u) = 0} = {0, u₁, u₂}) := by
  obtain ⟨ε, hε_mem, hanti, hmono, hgt⟩ :=
    local_strict_min_of_contDiffOn hε₁ hαC hαC0 hd1 hd2_pos
  have hsubε : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₁) ε₁ :=
    Set.Ioo_subset_Ioo (neg_le_neg hε_mem.2.le) hε_mem.2.le
  have hsubε_Icc : Set.Icc (-ε) ε ⊆ Set.Ioo (-ε₁) ε₁ :=
    Set.Icc_subset_Ioo (neg_lt_neg hε_mem.2) hε_mem.2
  have hcontL : ContinuousOn αCurve (Set.Icc (-ε) 0) :=
    hαC.continuousOn.mono ((Set.Icc_subset_Icc_right hε_mem.1.le).trans hsubε_Icc)
  have hcontR : ContinuousOn αCurve (Set.Icc 0 ε) :=
    hαC.continuousOn.mono ((Set.Icc_subset_Icc_left (by linarith [hε_mem.1])).trans hsubε_Icc)
  let dL := αCurve (-ε) - α₀
  let dR := αCurve ε - α₀
  have hdL_pos : 0 < dL :=
    sub_pos.mpr (hgt (-ε) ⟨le_rfl, by linarith [hε_mem.1]⟩ (neg_ne_zero.mpr hε_mem.1.ne'))
  have hdR_pos : 0 < dR :=
    sub_pos.mpr (hgt ε ⟨by linarith [hε_mem.1], le_rfl⟩ hε_mem.1.ne')
  let η₀ := min (η / 2) (min dL dR)
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hη) (lt_min hdL_pos hdR_pos)
  have hη₀_lt : η₀ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  refine ⟨ε, hε_mem, fun u hu hne ↦ hgt u (Set.Ioo_subset_Icc_self hu) hne, ?_,
    ⟨η₀, ⟨hη₀_pos, hη₀_lt⟩, ?_⟩⟩
  · intro α hα
    have hα_Ioo : α ∈ Set.Ioo (α₀ - η) (α₀ + η) := ⟨hα.1, by linarith [hα.2]⟩
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu, hfu⟩ ↦ ?_, fun h ↦ by
      subst h; exact ⟨⟨neg_lt_zero.mpr hε_mem.1, hε_mem.1⟩, hf0 α⟩⟩
    rcases (hzero_iff α hα_Ioo u (hsubε hu)).mp hfu with rfl | hα_eq
    · rfl
    · by_contra hne; linarith [hα.2, hα_eq, hgt u (Set.Ioo_subset_Icc_self hu) hne]
  · intro α hα
    have hα_Ioo : α ∈ Set.Ioo (α₀ - η) (α₀ + η) := ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hηdL : η₀ ≤ dL := le_trans (min_le_right _ _) (min_le_left _ _)
    have hηdR : η₀ ≤ dR := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := intermediate_value_Icc' (by linarith [hε_mem.1] : -ε ≤ 0)
      hcontL ⟨hαC0 ▸ hα.1.le, by linarith [hα.2, hηdL]⟩
    obtain ⟨u₂, hu₂_Icc, hu₂_eq⟩ := intermediate_value_Icc hε_mem.1.le hcontR
      ⟨hαC0 ▸ hα.1.le, by linarith [hα.2, hηdR]⟩
    have hu₁_Ioo : u₁ ∈ Set.Ioo (-ε) 0 :=
      ⟨lt_of_le_of_ne hu₁_Icc.1 fun h ↦ by linarith [show αCurve (-ε) = α from h ▸ hu₁_eq,
          hα.2, hηdL],
        lt_of_le_of_ne hu₁_Icc.2 fun h ↦ by linarith [show α₀ = α from hαC0 ▸ h ▸ hu₁_eq, hα.1]⟩
    have hu₂_Ioo : u₂ ∈ Set.Ioo 0 ε :=
      ⟨lt_of_le_of_ne hu₂_Icc.1 fun h ↦ by linarith [show α₀ = α from hαC0 ▸ h.symm ▸ hu₂_eq,
          hα.1],
        lt_of_le_of_ne hu₂_Icc.2 fun h ↦ by linarith [show αCurve ε = α from h ▸ hu₂_eq,
          hα.2, hηdR]⟩
    refine ⟨u₁, hu₁_Ioo, u₂, hu₂_Ioo, ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu, hfu⟩ ↦ ?_, ?_⟩
    · rcases (hzero_iff α hα_Ioo u (hsubε hu)).mp hfu with rfl | hα_eq
      · exact Or.inl rfl
      · rcases lt_trichotomy u 0 with hlt | rfl | hgt'
        · exact Or.inr (Or.inl (hanti.injOn ⟨hu.1.le, hlt.le⟩ hu₁_Icc
            (hα_eq.symm.trans hu₁_eq.symm)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hmono.injOn ⟨hgt'.le, hu.2.le⟩ hu₂_Icc
            (hα_eq.symm.trans hu₂_eq.symm)))
    · rintro (rfl | h1 | h2)
      · exact ⟨⟨neg_lt_zero.mpr hε_mem.1, hε_mem.1⟩, hf0 α⟩
      · rw [h1]
        have hmem : u₁ ∈ Set.Ioo (-ε) ε := ⟨hu₁_Ioo.1, hu₁_Ioo.2.trans hε_mem.1⟩
        exact ⟨hmem, (hzero_iff α hα_Ioo u₁ (hsubε hmem)).mpr (Or.inr hu₁_eq.symm)⟩
      · rw [h2]
        have hmem : u₂ ∈ Set.Ioo (-ε) ε :=
          ⟨(neg_lt_zero.mpr hε_mem.1).trans hu₂_Ioo.1, hu₂_Ioo.2⟩
        exact ⟨hmem, (hzero_iff α hα_Ioo u₂ (hsubε hmem)).mpr (Or.inr hu₂_eq.symm)⟩

private lemma secondary_branch_turning_neg {f : ℝ × ℝ → ℝ} {αCurve : ℝ → ℝ} {α₀ ε₁ η : ℝ}
    (hε₁ : 0 < ε₁) (hη : 0 < η)
    (hαC : ContDiffOn ℝ 2 αCurve (Set.Ioo (-ε₁) ε₁))
    (hαC0 : αCurve 0 = α₀) (hd1 : deriv αCurve 0 = 0)
    (hd2_neg : deriv (deriv αCurve) 0 < 0)
    (hf0 : ∀ α, f (α, 0) = 0)
    (hzero_iff : ∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ u ∈ Set.Ioo (-ε₁) ε₁,
      f (α, u) = 0 ↔ u = 0 ∨ α = αCurve u) :
    ∃ ε ∈ Set.Ioo 0 ε₁,
      (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < α₀) ∧
      (∀ α ∈ Set.Ico α₀ (α₀ + η), {u ∈ Set.Ioo (-ε) ε | f (α, u) = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
        ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
          {u ∈ Set.Ioo (-ε) ε | f (α, u) = 0} = {0, u₁, u₂}) := by
  have hd_neg : deriv (fun u ↦ -αCurve u) 0 = 0 := by simp [deriv.fun_neg, hd1]
  have hdd_pos : 0 < deriv (deriv (fun u ↦ -αCurve u)) 0 := by
    rw [show deriv (fun u ↦ -αCurve u) = fun u ↦ -deriv αCurve u from
      funext fun _ ↦ deriv.fun_neg, deriv.fun_neg]
    linarith
  obtain ⟨ε, hε_mem, hgt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    secondary_branch_turning_pos (f := fun p : ℝ × ℝ ↦ f (-p.1, p.2))
      (αCurve := fun u ↦ -αCurve u) (α₀ := -α₀) hε₁ hη hαC.neg (by simp [hαC0])
      hd_neg hdd_pos (fun α ↦ hf0 (-α))
      (fun α hα u hu ↦ by
        simpa [neg_eq_iff_eq_neg] using
          hzero_iff (-α) ⟨by linarith [hα.2], by linarith [hα.1]⟩ u hu)
  refine ⟨ε, hε_mem, fun u hu hne ↦ by linarith [hgt u hu hne],
    fun α hα ↦ by simpa using htriv (-α) ⟨by linarith [hα.2], by linarith [hα.1]⟩,
    ⟨η₀, hη₀, fun α hα ↦ ?_⟩⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hset⟩ := htwo (-α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
  exact ⟨u₁, hu₁, u₂, hu₂, by simpa using hset⟩

private lemma harmonicSum_stability_sign {n : ℕ} {s a γ : ℕ → ℝ} {α₀ ε₀ : ℝ}
    {αCurve : ℝ → ℝ} (hε₀ : 0 < ε₀)
    (hαC : ContDiffOn ℝ 2 αCurve (Set.Ioo (-ε₀) ε₀)) (hαC0 : αCurve 0 = α₀)
    (hd1 : deriv αCurve 0 = 0)
    (hd2 : deriv (deriv αCurve) 0 = -(2 * harmonicD3 n s a γ α₀) /
        (∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α₀ + γ m)))
    (h1 : harmonicD1 n s a γ α₀ = 0)
    (htrans : ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α₀ + γ m) ≠ 0)
    (h3 : harmonicD3 n s a γ α₀ ≠ 0) :
    ∃ ε₁ ∈ Set.Ioo 0 ε₀,
      ((harmonicD3 n s a γ α₀ < 0 → ∀ u ∈ Set.Ioo (-ε₁) ε₁, u ≠ 0 →
          deriv (harmonicSum n (fun m ↦ s m * a m * Real.cos (m * αCurve u + γ m))) u < 0) ∧
       (0 < harmonicD3 n s a γ α₀ → ∀ u ∈ Set.Ioo (-ε₁) ε₁, u ≠ 0 →
          0 < deriv (harmonicSum n (fun m ↦ s m * a m * Real.cos (m * αCurve u + γ m))) u)) := by
  let g : ℝ → ℝ := fun u ↦
    -∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) * a m * Real.cos (m * αCurve u + γ m) * Real.cos (m * u)
  let g₁ : ℝ → ℝ := fun u ↦
    ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m *
      (Real.sin (m * αCurve u + γ m) * deriv αCurve u * Real.cos (m * u) +
        Real.cos (m * αCurve u + γ m) * Real.sin (m * u))
  have hg_eq : ∀ u : ℝ,
      deriv (harmonicSum n (fun m ↦ s m * a m * Real.cos (m * αCurve u + γ m))) u = g u := by
    intro u; rw [(hasDerivAt_harmonicSum n _ u).deriv]; simp only [g]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hg_cont : ContDiffOn ℝ 2 g (Set.Ioo (-ε₀) ε₀) := by
    refine ContDiffOn.neg (ContDiffOn.sum fun m _ ↦ ?_)
    have hc1 := Real.contDiff_cos.comp_contDiffOn
      ((contDiffOn_const (c := (m : ℝ)).mul hαC).add (contDiffOn_const (c := γ m)))
    have hc2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.cos ((m : ℝ) * x)) (Set.Ioo (-ε₀) ε₀) :=
      Real.contDiff_cos.comp_contDiffOn ((contDiffOn_const (c := (m : ℝ))).mul contDiffOn_id)
    exact (contDiffOn_const (c := s m * (m : ℝ) * a m).mul hc1).mul hc2
  have hg0 : g 0 = 0 := by
    rw [harmonicD1] at h1
    simpa only [g, hαC0, mul_zero, Real.cos_zero, mul_one] using h1
  have hg_deriv : ∀ u ∈ Set.Ioo (-ε₀) ε₀, HasDerivAt g (g₁ u) u := by
    intro u hu
    have hα_at : HasDerivAt αCurve (deriv αCurve u) u :=
      ((hαC.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
    have hsum : HasDerivAt
        (fun x ↦ ∑ m ∈ Finset.Icc 1 n,
          s m * (m : ℝ) * a m * Real.cos (m * αCurve x + γ m) * Real.cos (m * x))
        (-g₁ u) u := by
      simp only [g₁, ← Finset.sum_neg_distrib]
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hc1 := ((hα_at.const_mul (m : ℝ)).add_const (γ m)).cos
      have hc2 := (hasDerivAt_nat_mul m u).cos
      exact ((hc1.const_mul (s m * (m : ℝ) * a m)).fun_mul hc2).congr_deriv (by ring)
    rw [show g = fun x ↦ -∑ m ∈ Finset.Icc 1 n,
        s m * (m : ℝ) * a m * Real.cos (m * αCurve x + γ m) * Real.cos (m * x) from rfl]
    exact hsum.fun_neg.congr_deriv (neg_neg _)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨neg_lt_zero.mpr hε₀, hε₀⟩
  have h0_nhds : Set.Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  have hg_deriv0 : deriv g 0 = 0 := by rw [(hg_deriv 0 h0_mem).deriv]; simp [g₁, hd1]
  have hg_deriv_ev : deriv g =ᶠ[𝓝 0] g₁ := by
    filter_upwards [h0_nhds] with u hu; exact (hg_deriv u hu).deriv
  have hg_dd0 : deriv (deriv g) 0 = 4 * harmonicD3 n s a γ α₀ := by
    have hd_α' : HasDerivAt (deriv αCurve) (deriv (deriv αCurve) 0) 0 :=
      (((hαC.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt h0_nhds).differentiableAt
        one_ne_zero).hasDerivAt
    have hα_diff0 : DifferentiableAt ℝ αCurve 0 :=
      (hαC.contDiffAt h0_nhds).differentiableAt (by norm_num)
    have hg1_at : HasDerivAt g₁
        (∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m *
          (Real.sin (m * α₀ + γ m) * deriv (deriv αCurve) 0 +
            (m : ℝ) * Real.cos (m * α₀ + γ m))) 0 := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hsin_diff : DifferentiableAt ℝ (fun x ↦ Real.sin (m * αCurve x + γ m)) 0 :=
        Real.differentiable_sin.differentiableAt.comp 0
          (((differentiableAt_const (m : ℝ)).mul hα_diff0).add_const (γ m))
      have hcos_at : HasDerivAt (fun x : ℝ ↦ Real.cos ((m : ℝ) * x))
          (-Real.sin ((m : ℝ) * 0) * (m : ℝ)) 0 :=
        (hasDerivAt_nat_mul m 0).cos
      have hp : HasDerivAt
          (fun x ↦ Real.sin (m * αCurve x + γ m) * deriv αCurve x * Real.cos (m * x))
          (Real.sin (m * α₀ + γ m) * deriv (deriv αCurve) 0) 0 :=
        ((hsin_diff.hasDerivAt.fun_mul hd_α').fun_mul hcos_at).congr_deriv
          (by simp [hd1, hαC0])
      have hcos_diff : DifferentiableAt ℝ (fun x ↦ Real.cos (m * αCurve x + γ m)) 0 :=
        Real.differentiable_cos.differentiableAt.comp 0
          (((differentiableAt_const (m : ℝ)).mul hα_diff0).add_const (γ m))
      have hsin_at : HasDerivAt (fun x : ℝ ↦ Real.sin ((m : ℝ) * x))
          (Real.cos ((m : ℝ) * 0) * (m : ℝ)) 0 :=
        (hasDerivAt_nat_mul m 0).sin
      have hq : HasDerivAt (fun x ↦ Real.cos (m * αCurve x + γ m) * Real.sin (m * x))
          ((m : ℝ) * Real.cos (m * α₀ + γ m)) 0 :=
        (hcos_diff.hasDerivAt.fun_mul hsin_at).congr_deriv (by simp [hαC0]; ring)
      exact ((hp.fun_add hq).const_mul (s m * (m : ℝ) ^ 2 * a m)).congr_deriv (by ring)
    rw [hg_deriv_ev.deriv_eq, hg1_at.deriv]
    have h6 : (6 : ℝ) * harmonicD3 n s a γ α₀ =
        ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 3 * a m * Real.cos (m * α₀ + γ m) := by
      rw [harmonicD3, ← mul_assoc]; norm_num
    have hsplit :
        ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m *
            (Real.sin (m * α₀ + γ m) * deriv (deriv αCurve) 0 +
              (m : ℝ) * Real.cos (m * α₀ + γ m)) =
          deriv (deriv αCurve) 0 *
            (∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α₀ + γ m)) +
            6 * harmonicD3 n s a γ α₀ := by
      rw [Finset.mul_sum, h6, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, hd2, div_mul_cancel₀ _ htrans]
    ring
  rcases lt_or_gt_of_ne h3 with hc_neg | hc_pos
  · have hdd_neg_pos : 0 < deriv (deriv (fun u ↦ -g u)) 0 := by
      rw [show deriv (fun u ↦ -g u) = fun u ↦ -deriv g u from
        funext fun _ ↦ deriv.fun_neg, deriv.fun_neg, hg_dd0]
      linarith
    obtain ⟨ε₁, hε₁_mem, -, -, hgt_neg⟩ := local_strict_min_of_contDiffOn (y₀ := 0) hε₀
      hg_cont.neg (by simp [hg0]) (by simp [deriv.fun_neg, hg_deriv0]) hdd_neg_pos
    refine ⟨ε₁, hε₁_mem, fun _ u hu hne ↦ ?_, fun hc ↦ absurd hc (by linarith)⟩
    rw [hg_eq]; linarith [hgt_neg u (Set.Ioo_subset_Icc_self hu) hne]
  · obtain ⟨ε₁, hε₁_mem, -, -, hgt_pos⟩ := local_strict_min_of_contDiffOn (y₀ := 0) hε₀
      hg_cont hg0 hg_deriv0 (by rw [hg_dd0]; linarith)
    refine ⟨ε₁, hε₁_mem, fun hc ↦ absurd hc (by linarith), fun _ u hu hne ↦ ?_⟩
    rw [hg_eq]; exact hgt_pos u (Set.Ioo_subset_Icc_self hu) hne

private lemma harmonic_jets {n : ℕ} {s a γ : ℕ → ℝ} {α₀ : ℝ} {F : ℝ × ℝ → ℝ}
    (hFeq : ∀ α u, F (α, u) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m)) u) :
    (∀ α : ℝ, (α, (0 : ℝ)) ∈ Set.univ → F (α, 0) = 0) ∧
    (∀ α : ℝ, deriv (fun u ↦ F (α, u)) 0 = harmonicD1 n s a γ α) ∧
    deriv (deriv (fun u ↦ F (α₀, u))) 0 = 0 ∧
    iteratedDeriv 3 (fun u ↦ F (α₀, u)) 0 = 6 * harmonicD3 n s a γ α₀ := by
  refine ⟨fun α _ ↦ by simp [hFeq, harmonicSum], fun α ↦ ?_, ?_, ?_⟩
  · rw [show (fun u ↦ F (α, u)) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m))
      from funext (hFeq α), (hasDerivAt_harmonicSum n _ 0).deriv, harmonicD1]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [mul_zero, Real.cos_zero, mul_one]; ring
  · rw [show (fun u ↦ F (α₀, u)) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α₀ + γ m))
      from funext (hFeq α₀), (hasDerivAt_deriv_harmonicSum n _ 0).deriv]
    simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      show (fun u ↦ F (α₀, u)) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α₀ + γ m))
        from funext (hFeq α₀),
      (hasDerivAt_deriv_deriv_harmonicSum n _ 0).deriv, harmonicD3, ← mul_assoc]
    norm_num; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

private lemma pitchfork_den_eq {n : ℕ} {s a γ : ℕ → ℝ} {α₀ : ℝ} {F : ℝ × ℝ → ℝ}
    (hFeq : ∀ α u, F (α, u) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m)) u) :
    -iteratedDeriv 3 (fun u ↦ F (α₀, u)) 0 /
        (3 * deriv (fun α ↦ deriv (fun u ↦ F (α, u)) 0) α₀) =
      -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ := by
  obtain ⟨-, hd_u, -, hd3_u⟩ := harmonic_jets hFeq (α₀ := α₀)
  rw [hd3_u, show (fun α ↦ deriv (fun u ↦ F (α, u)) 0) = harmonicD1 n s a γ from funext hd_u,
    show -(6 * harmonicD3 n s a γ α₀) = 3 * -(2 * harmonicD3 n s a γ α₀) by ring,
    mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

private lemma isBifurcationPoint_harmonic_of_transverse {n : ℕ} {s a γ : ℕ → ℝ} {α₀ : ℝ}
    {F : ℝ × ℝ → ℝ} (hFc : ContDiff ℝ ⊤ F)
    (hFeq : ∀ α u, F (α, u) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m)) u)
    (h1 : harmonicD1 n s a γ α₀ = 0) (htrans : deriv (harmonicD1 n s a γ) α₀ ≠ 0) :
    Bifurcation.IsBifurcationPoint F α₀ := by
  obtain ⟨hf0, hd_u, -, -⟩ := harmonic_jets hFeq (α₀ := α₀)
  exact Bifurcation.isBifurcationPoint_of_dividedSlope isOpen_univ (Set.mem_univ (α₀, 0))
    (by decide : (1 : ℕ∞) ≤ ⊤) (hFc.contDiffOn.of_le le_top) hf0
    (by rw [hd_u α₀]; exact h1)
    (by
      rw [show (fun α ↦ deriv (fun u ↦ F (α, u)) 0) = harmonicD1 n s a γ from funext hd_u]
      exact htrans)

private lemma pitchfork_harmonic_of_transverse {n : ℕ} {s a γ : ℕ → ℝ} {α₀ : ℝ}
    {F : ℝ × ℝ → ℝ} (hFc : ContDiff ℝ ⊤ F)
    (hFeq : ∀ α u, F (α, u) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m)) u)
    (h1 : harmonicD1 n s a γ α₀ = 0) (htrans : deriv (harmonicD1 n s a γ) α₀ ≠ 0)
    (h3 : harmonicD3 n s a γ α₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧
      deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ ∧
      deriv (deriv αCurve) 0 ≠ 0 ∧ (∀ u ∈ Set.Ioo (-ε) ε, F (αCurve u, u) = 0) ∧
      (∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ u ∈ Set.Ioo (-ε) ε,
        F (α, u) = 0 ↔ u = 0 ∨ α = αCurve u) ∧
      (0 < -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ →
        (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → α₀ < αCurve u) ∧
        (∀ α ∈ Set.Ioc (α₀ - η) α₀, {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0}) ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
          ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
            {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0, u₁, u₂})) ∧
      (-(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ < 0 →
        (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < α₀) ∧
        (∀ α ∈ Set.Ico α₀ (α₀ + η), {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0}) ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
          ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
            {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0, u₁, u₂})) ∧
      (harmonicD3 n s a γ α₀ < 0 → ∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 →
        deriv (fun y ↦ F (αCurve u, y)) u < 0) ∧
      (0 < harmonicD3 n s a γ α₀ → ∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 →
        0 < deriv (fun y ↦ F (αCurve u, y)) u) := by
  obtain ⟨hf0, hd_u, hd2_u, hd3_u⟩ := harmonic_jets hFeq (α₀ := α₀)
  have htrans' : deriv (fun α ↦ deriv (fun u ↦ F (α, u)) 0) α₀ ≠ 0 := by
    rw [show (fun α ↦ deriv (fun u ↦ F (α, u)) 0) = harmonicD1 n s a γ from funext hd_u]
    exact htrans
  obtain ⟨ε₀, hε₀, η, hη, -, αCurve, hαC, hαC0, hαC_mem, hαC_sol, hG_iff, hzero_iff, -⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope (f := F) (Ω := Set.univ) (μ₀ := α₀)
      (k := ⊤) isOpen_univ (Set.mem_univ (α₀, 0)) (by decide) (hFc.contDiffOn.of_le le_top)
      hf0 (by rw [hd_u α₀]; exact h1) htrans'
  have h0_nhds : Set.Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩
  have hG_ev : ∀ᶠ u in 𝓝 (0 : ℝ), Bifurcation.dividedSlope F (αCurve u, u) = 0 := by
    filter_upwards [h0_nhds] with u hu; exact (hG_iff (αCurve u) (hαC_mem u hu) u hu).mpr rfl
  obtain ⟨hd1, hd2_raw, hd2_ne⟩ := Bifurcation.deriv_deriv_secondary_branch_of_pitchfork
    isOpen_univ (Set.mem_univ (α₀, (0 : ℝ))) (hFc.contDiffOn.of_le (by norm_num))
    (fun μ _ ↦ hf0 μ (Set.mem_univ _)) htrans' hd2_u
    (by rw [hd3_u]; exact mul_ne_zero (by norm_num) h3)
    ((hαC.contDiffAt h0_nhds).of_le (by norm_num)) hαC0 hG_ev
  have hd2 : deriv (deriv αCurve) 0 =
      -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ := by
    rw [hd2_raw, pitchfork_den_eq hFeq]
  have hd₁_eq : deriv (harmonicD1 n s a γ) α₀ =
      ∑ m ∈ Finset.Icc 1 n, s m * (m : ℝ) ^ 2 * a m * Real.sin (m * α₀ + γ m) :=
    (hasDerivAt_harmonicD1 n s a γ α₀).deriv
  obtain ⟨ε₁, hε₁_mem, hstab_neg, hstab_pos⟩ := harmonicSum_stability_sign hε₀
    (hαC.of_le (by norm_num)) hαC0 hd1 (hd₁_eq ▸ hd2) h1 (hd₁_eq ▸ htrans) h3
  have hsub₁ : Set.Ioo (-ε₁) ε₁ ⊆ Set.Ioo (-ε₀) ε₀ :=
    Set.Ioo_subset_Ioo (neg_le_neg hε₁_mem.2.le) hε₁_mem.2.le
  have hαC₁ : ContDiffOn ℝ 2 αCurve (Set.Ioo (-ε₁) ε₁) := (hαC.of_le (by norm_num)).mono hsub₁
  have hzero₁ : ∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ u ∈ Set.Ioo (-ε₁) ε₁,
      F (α, u) = 0 ↔ u = 0 ∨ α = αCurve u := fun α hα u hu ↦ hzero_iff α hα u (hsub₁ hu)
  have hF_deriv_eq : ∀ u, deriv (fun y ↦ F (αCurve u, y)) u =
      deriv (harmonicSum n (fun m ↦ s m * a m * Real.cos (m * αCurve u + γ m))) u := fun u ↦ by
    rw [show (fun y ↦ F (αCurve u, y)) =
      harmonicSum n (fun m ↦ s m * a m * Real.cos (m * αCurve u + γ m)) from funext (hFeq _)]
  have hbranches :
      ∃ ε ∈ Set.Ioo 0 ε₁,
        (0 < -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ →
          (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → α₀ < αCurve u) ∧
          (∀ α ∈ Set.Ioc (α₀ - η) α₀, {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
            ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
              {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0, u₁, u₂})) ∧
        (-(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ < 0 →
          (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < α₀) ∧
          (∀ α ∈ Set.Ico α₀ (α₀ + η), {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0}) ∧
          (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
            ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
              {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0, u₁, u₂})) := by
    rcases lt_or_gt_of_ne hd2_ne with hdd_neg | hdd_pos
    · obtain ⟨ε, hε_mem, hlt, htriv, hthree⟩ := secondary_branch_turning_neg
        hε₁_mem.1 hη hαC₁ hαC0 hd1 hdd_neg (fun α ↦ hf0 α (Set.mem_univ _)) hzero₁
      exact ⟨ε, hε_mem, fun hpos ↦ absurd (hd2 ▸ hpos) (by linarith), fun _ ↦ ⟨hlt, htriv, hthree⟩⟩
    · obtain ⟨ε, hε_mem, hgt, htriv, hthree⟩ := secondary_branch_turning_pos
        hε₁_mem.1 hη hαC₁ hαC0 hd1 hdd_pos (fun α ↦ hf0 α (Set.mem_univ _)) hzero₁
      exact ⟨ε, hε_mem, fun _ ↦ ⟨hgt, htriv, hthree⟩, fun hneg ↦ absurd (hd2 ▸ hneg) (by linarith)⟩
  obtain ⟨ε, hε_mem, hpos_branch, hneg_branch⟩ := hbranches
  have hsubε₁ : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₁) ε₁ :=
    Set.Ioo_subset_Ioo (neg_le_neg hε_mem.2.le) hε_mem.2.le
  have hsubε₀ := hsubε₁.trans hsub₁
  refine ⟨ε, hε_mem.1, η, hη, αCurve, hαC.mono hsubε₀, hαC0, hd1, hd2, hd2_ne,
    fun u hu ↦ hαC_sol u (hsubε₀ hu), fun α hα u hu ↦ hzero_iff α hα u (hsubε₀ hu),
    hpos_branch, hneg_branch,
    fun hc u hu hne ↦ by rw [hF_deriv_eq]; exact hstab_neg hc u (hsubε₁ hu) hne,
    fun hc u hu hne ↦ by rw [hF_deriv_eq]; exact hstab_pos hc u (hsubε₁ hu) hne⟩

private lemma pitchfork_supercritical_harmonic {n : ℕ} {s a γ : ℕ → ℝ} {α₀ : ℝ}
    {F : ℝ × ℝ → ℝ} (hFc : ContDiff ℝ ⊤ F)
    (hFeq : ∀ α u, F (α, u) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m)) u)
    (h1 : harmonicD1 n s a γ α₀ = 0) (htrans : deriv (harmonicD1 n s a γ) α₀ ≠ 0)
    (hpitch : 0 < -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧
      deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ ∧
      0 < deriv (deriv αCurve) 0 ∧ (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → α₀ < αCurve u) ∧
      (∀ α ∈ Set.Ioc (α₀ - η) α₀, {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
        ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
          {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0, u₁, u₂}) := by
  obtain ⟨hf0, hd_u, hd2_u, -⟩ := harmonic_jets hFeq (α₀ := α₀)
  have hden := pitchfork_den_eq hFeq (α₀ := α₀)
  obtain ⟨ε, hε, η, hη, -, αCurve, hαC, hαC0, hd1, hd2, hdd_pos, hgt, htriv, htwo⟩ :=
    Bifurcation.exists_pitchfork_supercritical (f := F) (Ω := Set.univ) (μ₀ := α₀) (k := ⊤)
      isOpen_univ (Set.mem_univ (α₀, 0)) (by decide) (hFc.contDiffOn.of_le le_top) hf0
      (by rw [hd_u α₀]; exact h1)
      (by
        rw [show (fun α ↦ deriv (fun u ↦ F (α, u)) 0) = harmonicD1 n s a γ from funext hd_u]
        exact htrans)
      hd2_u (hden ▸ hpitch)
  exact ⟨ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hden ▸ hd2, hdd_pos, hgt, htriv, htwo⟩

private lemma pitchfork_subcritical_harmonic {n : ℕ} {s a γ : ℕ → ℝ} {α₀ : ℝ}
    {F : ℝ × ℝ → ℝ} (hFc : ContDiff ℝ ⊤ F)
    (hFeq : ∀ α u, F (α, u) = harmonicSum n (fun m ↦ s m * a m * Real.cos (m * α + γ m)) u)
    (h1 : harmonicD1 n s a γ α₀ = 0) (htrans : deriv (harmonicD1 n s a γ) α₀ ≠ 0)
    (hpitch : -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ < 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧
      deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * harmonicD3 n s a γ α₀) / deriv (harmonicD1 n s a γ) α₀ ∧
      deriv (deriv αCurve) 0 < 0 ∧ (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < α₀) ∧
      (∀ α ∈ Set.Ico α₀ (α₀ + η), {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
        ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
          {u ∈ Set.Ioo (-ε) ε | F (α, u) = 0} = {0, u₁, u₂}) := by
  obtain ⟨hf0, hd_u, hd2_u, -⟩ := harmonic_jets hFeq (α₀ := α₀)
  have hden := pitchfork_den_eq hFeq (α₀ := α₀)
  obtain ⟨ε, hε, η, hη, -, αCurve, hαC, hαC0, hd1, hd2, hdd_neg, hlt, htriv, htwo⟩ :=
    Bifurcation.exists_pitchfork_subcritical (f := F) (Ω := Set.univ) (μ₀ := α₀) (k := ⊤)
      isOpen_univ (Set.mem_univ (α₀, 0)) (by decide) (hFc.contDiffOn.of_le le_top) hf0
      (by rw [hd_u α₀]; exact h1)
      (by
        rw [show (fun α ↦ deriv (fun u ↦ F (α, u)) 0) = harmonicD1 n s a γ from funext hd_u]
        exact htrans)
      hd2_u (hden ▸ hpitch)
  exact ⟨ε, hε, η, hη, αCurve, hαC, hαC0, hd1, hden ▸ hd2, hdd_neg, hlt, htriv, htwo⟩

private lemma phaseDiffField_eq_harmonicSum_one (n : ℕ) (a γ : ℕ → ℝ) (α u : ℝ) :
    phaseDiffField n a γ α u =
      harmonicSum n (fun m ↦ (1 : ℝ) * a m * Real.cos (m * α + γ m)) u := by
  rw [phaseDiffField_eq_harmonicSum]; simp only [one_mul]

/-- Transverse crossing of `critD1Zero` guarantees bifurcation from the in-phase equilibrium
$\psi = 0$ at $\alpha_0$. -/
theorem isBifurcationPoint_zero_of_transverse {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h1 : critD1Zero n a γ α₀ = 0) (htrans : deriv (critD1Zero n a γ) α₀ ≠ 0) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) α₀ := by
  have hd_eq := harmonicD1_one_eq_critD1Zero n a γ
  exact isBifurcationPoint_harmonic_of_transverse (phaseDiffField_contDiff n a γ)
    (phaseDiffField_eq_harmonicSum_one n a γ) (by rwa [hd_eq]) (by rwa [hd_eq])

/-- Supercritical pitchfork bifurcation at $\psi = 0$ when
$-2\,\mathrm{critD3Zero}(\alpha_0) / D_1'(\alpha_0) > 0$. -/
theorem pitchfork_supercritical_zero {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h1 : critD1Zero n a γ α₀ = 0) (htrans : deriv (critD1Zero n a γ) α₀ ≠ 0)
    (hpitch : 0 < -(2 * critD3Zero n a γ α₀) / deriv (critD1Zero n a γ) α₀) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧ deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * critD3Zero n a γ α₀) / deriv (critD1Zero n a γ) α₀ ∧
      0 < deriv (deriv αCurve) 0 ∧ (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → α₀ < αCurve ψ) ∧
      (∀ α ∈ Set.Ioc (α₀ - η) α₀,
        {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
        ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
          {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂}) := by
  have hd_eq := harmonicD1_one_eq_critD1Zero n a γ
  have hc_eq := harmonicD3_one_eq_critD3Zero n a γ α₀
  have hres := pitchfork_supercritical_harmonic (phaseDiffField_contDiff n a γ)
    (phaseDiffField_eq_harmonicSum_one n a γ) (by rwa [hd_eq]) (by rwa [hd_eq])
    (by rwa [hd_eq, hc_eq])
  rw [hd_eq, hc_eq] at hres; exact hres

/-- Subcritical pitchfork bifurcation at $\psi = 0$ when
$-2\,\mathrm{critD3Zero}(\alpha_0) / D_1'(\alpha_0) < 0$. -/
theorem pitchfork_subcritical_zero {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h1 : critD1Zero n a γ α₀ = 0) (htrans : deriv (critD1Zero n a γ) α₀ ≠ 0)
    (hpitch : -(2 * critD3Zero n a γ α₀) / deriv (critD1Zero n a γ) α₀ < 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧ deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * critD3Zero n a γ α₀) / deriv (critD1Zero n a γ) α₀ ∧
      deriv (deriv αCurve) 0 < 0 ∧ (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → αCurve ψ < α₀) ∧
      (∀ α ∈ Set.Ico α₀ (α₀ + η),
        {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
        ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
          {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂}) := by
  have hd_eq := harmonicD1_one_eq_critD1Zero n a γ
  have hc_eq := harmonicD3_one_eq_critD3Zero n a γ α₀
  have hres := pitchfork_subcritical_harmonic (phaseDiffField_contDiff n a γ)
    (phaseDiffField_eq_harmonicSum_one n a γ) (by rwa [hd_eq]) (by rwa [hd_eq])
    (by rwa [hd_eq, hc_eq])
  rw [hd_eq, hc_eq] at hres; exact hres

/-- Full pitchfork bifurcation and emerging-branch stability theorem at the in-phase equilibrium
$\psi = 0$ for any transverse zero-crossing of `critD1Zero` with `critD3Zero ≠ 0`. -/
theorem pitchfork_at_zero_of_transverse {n : ℕ} {a γ : ℕ → ℝ} {α₀ : ℝ}
    (h1 : critD1Zero n a γ α₀ = 0) (htrans : deriv (critD1Zero n a γ) α₀ ≠ 0)
    (h3 : critD3Zero n a γ α₀ ≠ 0) :
    let d₁ := deriv (critD1Zero n a γ) α₀
    let c₃ := critD3Zero n a γ α₀
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = α₀ ∧
      deriv αCurve 0 = 0 ∧ deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧
      deriv (deriv αCurve) 0 ≠ 0 ∧
      (∀ ψ ∈ Set.Ioo (-ε) ε, phaseDiffField n a γ (αCurve ψ) ψ = 0) ∧
      (∀ α ∈ Set.Ioo (α₀ - η) (α₀ + η), ∀ ψ ∈ Set.Ioo (-ε) ε,
        phaseDiffField n a γ α ψ = 0 ↔ ψ = 0 ∨ α = αCurve ψ) ∧
      (0 < -(2 * c₃) / d₁ →
        (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → α₀ < αCurve ψ) ∧
        (∀ α ∈ Set.Ioc (α₀ - η) α₀,
          {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo α₀ (α₀ + η₀),
          ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
            {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂})) ∧
      (-(2 * c₃) / d₁ < 0 →
        (∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 → αCurve ψ < α₀) ∧
        (∀ α ∈ Set.Ico α₀ (α₀ + η),
          {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0}) ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (α₀ - η₀) α₀,
          ∃ ψ₁ ∈ Set.Ioo (-ε) 0, ∃ ψ₂ ∈ Set.Ioo 0 ε,
            {ψ ∈ Set.Ioo (-ε) ε | phaseDiffField n a γ α ψ = 0} = {0, ψ₁, ψ₂})) ∧
      (c₃ < 0 → ∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 →
        deriv (phaseDiffField n a γ (αCurve ψ)) ψ < 0) ∧
      (0 < c₃ → ∀ ψ ∈ Set.Ioo (-ε) ε, ψ ≠ 0 →
        0 < deriv (phaseDiffField n a γ (αCurve ψ)) ψ) := by
  have hd_eq := harmonicD1_one_eq_critD1Zero n a γ
  have hc_eq := harmonicD3_one_eq_critD3Zero n a γ α₀
  have hres := pitchfork_harmonic_of_transverse (phaseDiffField_contDiff n a γ)
    (phaseDiffField_eq_harmonicSum_one n a γ) (by rwa [hd_eq]) (by rwa [hd_eq])
    (by rwa [hc_eq])
  dsimp only; rw [hd_eq, hc_eq] at hres; exact hres

/-- Transverse crossing of `critD1Pi` guarantees bifurcation of `phaseDiffFieldPi` from
$u = 0$ at $\alpha_\pi$. -/
theorem isBifurcationPoint_pi_of_transverse {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h1 : critD1Pi n a γ απ = 0) (htrans : deriv (critD1Pi n a γ) απ ≠ 0) :
    Bifurcation.IsBifurcationPoint (fun p : ℝ × ℝ ↦ phaseDiffFieldPi n a γ p.1 p.2) απ := by
  have hd_eq := harmonicD1_alt_eq_critD1Pi n a γ
  exact isBifurcationPoint_harmonic_of_transverse (s := fun m ↦ (-1 : ℝ) ^ m)
    (phaseDiffFieldPi_contDiff n a γ)
    (fun α u ↦ congr_fun (phaseDiffFieldPi_eq_harmonicSum n a γ α) u)
    (by rwa [hd_eq]) (by rwa [hd_eq])

/-- Transverse crossing of `critD1Pi` guarantees bifurcation of `phaseDiffField` along the
anti-phase branch $\psi = \pi$ at $\alpha_\pi$. -/
theorem isBifurcationPointAlong_pi_of_transverse {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h1 : critD1Pi n a γ απ = 0) (htrans : deriv (critD1Pi n a γ) απ ≠ 0) :
    Bifurcation.IsBifurcationPointAlong
      (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 p.2) (fun _ ↦ Real.pi) απ := by
  rw [Bifurcation.isBifurcationPointAlong_iff_isBifurcationPoint_translate continuousAt_const]
  rw [show (fun p : ℝ × ℝ ↦ phaseDiffField n a γ p.1 (Real.pi + p.2)) =
      fun p : ℝ × ℝ ↦ phaseDiffFieldPi n a γ p.1 p.2 from
    funext fun p ↦ (phaseDiffFieldPi_apply n a γ p.1 p.2).symm]
  exact isBifurcationPoint_pi_of_transverse h1 htrans

/-- Supercritical pitchfork bifurcation at $\psi = \pi$ when
$-2\,\mathrm{critD3Pi}(\alpha_\pi) / D_{1,\pi}'(\alpha_\pi) > 0$. -/
theorem pitchfork_supercritical_pi {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h1 : critD1Pi n a γ απ = 0) (htrans : deriv (critD1Pi n a γ) απ ≠ 0)
    (hpitch : 0 < -(2 * critD3Pi n a γ απ) / deriv (critD1Pi n a γ) απ) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = απ ∧ deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * critD3Pi n a γ απ) / deriv (critD1Pi n a γ) απ ∧
      0 < deriv (deriv αCurve) 0 ∧ (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → απ < αCurve u) ∧
      (∀ α ∈ Set.Ioc (απ - η) απ,
        {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo απ (απ + η₀),
        ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
          {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂}) := by
  have hd_eq := harmonicD1_alt_eq_critD1Pi n a γ
  have hc_eq := harmonicD3_alt_eq_critD3Pi n a γ απ
  have hres := pitchfork_supercritical_harmonic (s := fun m ↦ (-1 : ℝ) ^ m)
    (phaseDiffFieldPi_contDiff n a γ)
    (fun α u ↦ congr_fun (phaseDiffFieldPi_eq_harmonicSum n a γ α) u)
    (by rwa [hd_eq]) (by rwa [hd_eq]) (by rwa [hd_eq, hc_eq])
  rw [hd_eq, hc_eq] at hres; exact hres

/-- Subcritical pitchfork bifurcation at $\psi = \pi$ when
$-2\,\mathrm{critD3Pi}(\alpha_\pi) / D_{1,\pi}'(\alpha_\pi) < 0$. -/
theorem pitchfork_subcritical_pi {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h1 : critD1Pi n a γ απ = 0) (htrans : deriv (critD1Pi n a γ) απ ≠ 0)
    (hpitch : -(2 * critD3Pi n a γ απ) / deriv (critD1Pi n a γ) απ < 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = απ ∧ deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * critD3Pi n a γ απ) / deriv (critD1Pi n a γ) απ ∧
      deriv (deriv αCurve) 0 < 0 ∧ (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < απ) ∧
      (∀ α ∈ Set.Ico απ (απ + η),
        {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
      (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (απ - η₀) απ,
        ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
          {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂}) := by
  have hd_eq := harmonicD1_alt_eq_critD1Pi n a γ
  have hc_eq := harmonicD3_alt_eq_critD3Pi n a γ απ
  have hres := pitchfork_subcritical_harmonic (s := fun m ↦ (-1 : ℝ) ^ m)
    (phaseDiffFieldPi_contDiff n a γ)
    (fun α u ↦ congr_fun (phaseDiffFieldPi_eq_harmonicSum n a γ α) u)
    (by rwa [hd_eq]) (by rwa [hd_eq]) (by rwa [hd_eq, hc_eq])
  rw [hd_eq, hc_eq] at hres; exact hres

/-- Full pitchfork bifurcation and emerging-branch stability theorem at the anti-phase equilibrium
$\psi = \pi$ (`phaseDiffFieldPi`) for any transverse zero-crossing of `critD1Pi` with
`critD3Pi ≠ 0`. -/
theorem pitchfork_at_pi_of_transverse {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h1 : critD1Pi n a γ απ = 0) (htrans : deriv (critD1Pi n a γ) απ ≠ 0)
    (h3 : critD3Pi n a γ απ ≠ 0) :
    let d₁ := deriv (critD1Pi n a γ) απ
    let c₃ := critD3Pi n a γ απ
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧ αCurve 0 = απ ∧
      deriv αCurve 0 = 0 ∧ deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧
      deriv (deriv αCurve) 0 ≠ 0 ∧
      (∀ u ∈ Set.Ioo (-ε) ε, phaseDiffFieldPi n a γ (αCurve u) u = 0) ∧
      (∀ α ∈ Set.Ioo (απ - η) (απ + η), ∀ u ∈ Set.Ioo (-ε) ε,
        phaseDiffFieldPi n a γ α u = 0 ↔ u = 0 ∨ α = αCurve u) ∧
      (0 < -(2 * c₃) / d₁ →
        (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → απ < αCurve u) ∧
        (∀ α ∈ Set.Ioc (απ - η) απ,
          {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo απ (απ + η₀),
          ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
            {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂})) ∧
      (-(2 * c₃) / d₁ < 0 →
        (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → αCurve u < απ) ∧
        (∀ α ∈ Set.Ico απ (απ + η),
          {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0}) ∧
        (∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (απ - η₀) απ,
          ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
            {u ∈ Set.Ioo (-ε) ε | phaseDiffFieldPi n a γ α u = 0} = {0, u₁, u₂})) ∧
      (c₃ < 0 → ∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 →
        deriv (phaseDiffFieldPi n a γ (αCurve u)) u < 0) ∧
      (0 < c₃ → ∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 →
        0 < deriv (phaseDiffFieldPi n a γ (αCurve u)) u) := by
  have hd_eq := harmonicD1_alt_eq_critD1Pi n a γ
  have hc_eq := harmonicD3_alt_eq_critD3Pi n a γ απ
  have hres := pitchfork_harmonic_of_transverse (s := fun m ↦ (-1 : ℝ) ^ m)
    (phaseDiffFieldPi_contDiff n a γ)
    (fun α u ↦ congr_fun (phaseDiffFieldPi_eq_harmonicSum n a γ α) u)
    (by rwa [hd_eq]) (by rwa [hd_eq]) (by rwa [hc_eq])
  dsimp only; rw [hd_eq, hc_eq] at hres; exact hres

end SmoothnessAndTaylor

end Papers.arxiv_2402_16471

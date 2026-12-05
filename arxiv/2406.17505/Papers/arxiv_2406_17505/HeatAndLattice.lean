module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import Papers.arxiv_2406_17505.WalkCounting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Papers.arxiv_2406_17505.SpecialFunctionExpansions

/-!
# Heat and Schrödinger Kernels and Lattice Walk Generating Functions

Analytic and lattice results of Sections 6.3 and 6.4 of Gong, Li, and Liu,
*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs* (`arXiv:2406.17505v3`):
- **Section 6.3**: `heatKernelCoeff`, `schrodingerKernelCoeff`, Remark 6.2
  (`heatKernelCoeff_one`, `schrodingerKernelCoeff_one`), Proposition 6.3 (`heatKernelCoeff_re_ge`,
  `heatKernelCoeff_re_le`, `heatKernelCoeff_re_le_of_nat`,
  `heatKernelCoeff_re_lt_unscaled_counterexample`,
  `heatKernelCoeff_zero_re_gt_scaled_upper_counterexample`), and Remark 6.3
  (`heatKernelCoeff_eq_sub_tsum`).
- **Section 6.4**: finite-matrix Kronecker lemmas supporting Lemma 6.5
  (`exp_smul_add_of_commute`, `exp_smul_kronecker_sum`, `laplacian_kronecker_sum`,
  `exp_neg_smul_laplacian_kronecker_sum`; `HeatAndLattice.lean` provides these finite-matrix
  Kronecker lemmas, while the general regular-graph Cartesian product `serreBoxProd` and
  bounded `ℓ²` operator semigroup factorization of Lemma 6.5 live in
  `Papers.arxiv_2406_17505.GraphCartesianProduct`), Propositions 6.4–6.5, and Corollary 6.4
  (`latticeGraph`, `latticeWalkCount`, `latticeHeatKernel`,
  `hasSum_latticeWalkCount_mul_pow_div_factorial`, `latticeHeatKernel_eq_exp_mul_prod_besselI`,
  `latticeWalkCount_dist_add_two_mul`).
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph
open scoped BigOperators Matrix Kronecker

/-! ### Section 6.3: Heat and Schrödinger kernel coefficients -/

section HeatAndSchrodinger

/-- Heat kernel expansion coefficient $h_{r,q}(t)$ along non-backtracking operators $A_r$
(Eq. (`\ref{eq:heat}`) of `arXiv:2406.17505v3`):
$$h_{r,q}(t) = \frac{e^{-(q+1)t}}{t} \sum_{k=0}^{\infty}
q^{-(r+2k+1)/2} (r + 1 + 2k) I_{r + 1 + 2k}(2 q^{1/2} t).$$ -/
@[expose] noncomputable def heatKernelCoeff (r : ℕ) (q : ℝ) (t : ℂ) : ℂ :=
  (Complex.exp (-(q + 1) * t) / t) *
    ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
      ((r + 1 + 2 * k : ℂ) * Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))

/-- Definitional unfolding of `heatKernelCoeff`. -/
theorem heatKernelCoeff_def (r : ℕ) (q : ℝ) (t : ℂ) :
    heatKernelCoeff r q t =
      (Complex.exp (-(q + 1) * t) / t) *
        ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
          ((r + 1 + 2 * k : ℂ) *
            Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t)) := rfl

/-- Schrödinger kernel expansion coefficient $w_{r,q}(t) = h_{r,q}(it)$ along non-backtracking
operators $A_r$ for $e^{-it\Delta}$:
$$w_{r,q}(t) = \frac{e^{-i(q+1)t}}{t} \sum_{k=0}^{\infty}
q^{-(r+2k+1)/2} i^{r+2k} (r+1+2k) J_{r+1+2k}(2q^{1/2}t).$$
(Note: Eq. (`\ref{wave}`) and Remark 6.2 of `arXiv:2406.17505v3` contain sign/phase typos; see
`Papers/arxiv_2406_17505/README.md`, `## Formalization Notes`.) -/
@[expose] noncomputable def schrodingerKernelCoeff (r : ℕ) (q : ℝ) (t : ℂ) : ℂ :=
  (Complex.exp (-Complex.I * (q + 1) * t) / t) *
    ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
      (Complex.I ^ (r + 2 * k) *
        ((r + 1 + 2 * k : ℂ) * Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t)))

/-- Definitional unfolding of `schrodingerKernelCoeff`. -/
theorem schrodingerKernelCoeff_def (r : ℕ) (q : ℝ) (t : ℂ) :
    schrodingerKernelCoeff r q t =
      (Complex.exp (-Complex.I * (q + 1) * t) / t) *
        ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
          (Complex.I ^ (r + 2 * k) *
            ((r + 1 + 2 * k : ℂ) *
              Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) := rfl

/-- **Remark 6.2 (`\ref{lattice1}`, heat kernel at `q = 1`)**: for `t ≠ 0`,
$h_{r,1}(t) = e^{-2t} I_r(2t)$. -/
theorem heatKernelCoeff_one (r : ℕ) {t : ℂ} (ht : t ≠ 0) :
    heatKernelCoeff r 1 t = Complex.exp (-2 * t) * Complex.besselI r (2 * t) := by
  dsimp [heatKernelCoeff]; simp only [Complex.one_cpow, one_mul, mul_one]
  have heq :
      (∑' k : ℕ, ((r : ℂ) + 1 + 2 * (k : ℂ)) * Complex.besselI (r + 1 + 2 * k) (2 * t)) =
      ∑' k : ℕ, ((r : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselI (r + 2 * k + 1) (2 * t) :=
    tsum_congr fun k ↦ by
      rw [show (r : ℂ) + 1 + 2 * (k : ℂ) = ((r + 2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
        show (r : ℂ) + 2 * (k : ℂ) + 1 = ((r + 2 * k + 1 : ℕ) : ℂ) by push_cast; ring]
  rw [heq, (hasSum_odd_mul_besselI_eq_mul_besselI r t).tsum_eq,
    show -((1 : ℂ) + 1) * t = -2 * t by ring,
    div_mul_eq_mul_div, ← mul_assoc, mul_right_comm _ t _, mul_div_cancel_right₀ _ ht]

/-- **Remark 6.2 (`\ref{lattice1}`, Schrödinger kernel at `q = 1`)**: for `t ≠ 0`,
$w_{r,1}(t) = h_{r,1}(it) = i^r e^{-2it} J_r(2t)$. -/
theorem schrodingerKernelCoeff_one (r : ℕ) {t : ℂ} (ht : t ≠ 0) :
    schrodingerKernelCoeff r 1 t =
      Complex.I ^ r * Complex.exp (-2 * Complex.I * t) *
        Complex.besselJ r (2 * t) := by
  have hsum := (hasSum_odd_mul_besselI_eq_mul_besselI r (Complex.I * t)).tsum_eq
  dsimp [schrodingerKernelCoeff]; simp only [Complex.one_cpow, one_mul, mul_one]
  have hterm :
      (∑' k : ℕ, Complex.I ^ (r + 2 * k) *
        (((r : ℂ) + 1 + 2 * (k : ℂ)) * Complex.besselJ (r + 1 + 2 * k) (2 * t))) =
      (-Complex.I) *
        ∑' k : ℕ, ((r : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselI (r + 2 * k + 1) (2 * (Complex.I * t)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hb := besselI_I_mul_natCast (r + 2 * k + 1) (2 * t)
    push_cast at hb
    rw [show ((r : ℂ) + 2 * (k : ℂ) + 1) = (r : ℂ) + 1 + 2 * (k : ℂ) by ring] at hb ⊢
    rw [show 2 * (Complex.I * t) = Complex.I * (2 * t) by ring, hb]
    have hpow : Complex.I ^ (r + 2 * k + 1) = Complex.I ^ (r + 2 * k) * Complex.I := by
      rw [pow_succ]
    have hI2 : (-Complex.I) * (Complex.I ^ (r + 2 * k) * Complex.I) = Complex.I ^ (r + 2 * k) := by
      linear_combination -Complex.I ^ (r + 2 * k) * Complex.I_sq
    rw [hpow, show (r : ℂ) + 1 + 2 * (k : ℂ) = ((r + 2 * k + 1 : ℕ) : ℂ) by push_cast; ring]
    rw [show ((r + 2 * k + 1 : ℕ) : ℂ) = (r : ℂ) + 1 + 2 * (k : ℂ) by push_cast; ring]
    calc Complex.I ^ (r + 2 * k) *
          (((r : ℂ) + 1 + 2 * (k : ℂ)) * Complex.besselJ ((r : ℂ) + 1 + 2 * (k : ℂ)) (2 * t))
        = ((-Complex.I) * (Complex.I ^ (r + 2 * k) * Complex.I)) *
            ((r : ℂ) + 1 + 2 * (k : ℂ)) * Complex.besselJ ((r : ℂ) + 1 + 2 * (k : ℂ)) (2 * t) := by
          rw [hI2]; ring
      _ = -Complex.I * (((r : ℂ) + 1 + 2 * (k : ℂ)) *
            (Complex.I ^ (r + 2 * k) * Complex.I *
              Complex.besselJ ((r : ℂ) + 1 + 2 * (k : ℂ)) (2 * t))) := by ring
  have hb0 := besselI_I_mul_natCast r (2 * t)
  rw [hterm, hsum, show 2 * (Complex.I * t) = Complex.I * (2 * t) by ring, hb0,
    show -Complex.I * ((1 : ℂ) + 1) * t = -2 * Complex.I * t by ring]
  have hI2 : (-Complex.I) * (Complex.I * t) = t := by linear_combination -t * Complex.I_sq
  have hmul : (-Complex.I) * (Complex.I * t * (Complex.I ^ r * Complex.besselJ r (2 * t))) =
      (Complex.I ^ r * Complex.besselJ r (2 * t)) * t := by
    linear_combination (Complex.I ^ r * Complex.besselJ r (2 * t)) * hI2
  rw [hmul, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ ht]; ring

private lemma besselI_add_two_mul_le_of_pos (r : ℕ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.besselI (r + 1 + 2 * k) x ≤ Real.besselI (r + 1) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ ih
    have hrec := Real.two_mul_self_mul_besselI ((r + 1 + 2 * k + 1 : ℕ) : ℝ) x
    have hb : 0 < Real.besselI ((r + 1 + 2 * k + 1 : ℕ) : ℝ) x :=
      Real.besselI_pos (by have := Nat.cast_nonneg (α := ℝ) (r + 1 + 2 * k + 1); linarith) hx
    have hpos : 0 < 2 * ((r + 1 + 2 * k + 1 : ℕ) : ℝ) *
        Real.besselI ((r + 1 + 2 * k + 1 : ℕ) : ℝ) x := by positivity
    rw [show ((r + 1 + 2 * k + 1 : ℕ) : ℝ) - 1 = (r : ℝ) + 1 + 2 * (k : ℝ) by push_cast; ring,
      show ((r + 1 + 2 * k + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 1 + 2 * ((k + 1 : ℕ) : ℝ) by
        push_cast; ring] at hrec
    have := pos_of_mul_pos_right (hrec ▸ hpos) hx.le
    linarith

private lemma hasSum_coe_add_one_mul_geom {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * u ^ k) ((1 - u)⁻¹ ^ 2) := by
  have hnorm : ‖u‖ < 1 := by rwa [Real.norm_of_nonneg hu0]
  have hsum : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * u ^ k) (u / (1 - u) ^ 2 + (1 - u)⁻¹) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_lt_one hu0 hu1)).congr_fun fun k ↦ by ring
  convert hsum using 1; field_simp [sub_ne_zero.mpr hu1.ne']; ring

private lemma tsum_two_mul_coe_add_one_mul_geom {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑' k : ℕ, (2 * (k : ℝ) + 1) * u ^ k) = (1 + u) * (1 - u)⁻¹ ^ 2 := by
  have hsum : HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * u ^ k)
      (2 * (1 - u)⁻¹ ^ 2 - (1 - u)⁻¹) :=
    (((hasSum_coe_add_one_mul_geom hu0 hu1).mul_left 2).sub
      (hasSum_geometric_of_lt_one hu0 hu1)).congr_fun fun k ↦ by ring
  rw [hsum.tsum_eq]; field_simp [sub_ne_zero.mpr hu1.ne']; ring

private lemma rpow_neg_add_two_mul_div_two {q : ℝ} (hq : 0 < q) (r k : ℕ) :
    q ^ (-((r + 2 * k + 1 : ℝ) / 2)) = q ^ (-((r + 1 : ℝ) / 2)) * (q⁻¹) ^ k := by
  rw [show -((r + 2 * (k : ℝ) + 1) / 2) = -((r + 1 : ℝ) / 2) + (-(k : ℝ)) by ring,
    Real.rpow_add hq, Real.rpow_neg hq.le (k : ℝ), Real.rpow_natCast, ← inv_pow]

private lemma heatKernelCoeff_re_eq_tsum (r : ℕ) {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    let x := 2 * Real.sqrt q * t
    let a : ℕ → ℝ := fun k ↦
      q ^ (-((r + 2 * k + 1 : ℝ) / 2)) * ((r + 1 + 2 * k : ℝ) * Real.besselI (r + 1 + 2 * k) x)
    Summable a ∧
      (heatKernelCoeff r q (t : ℂ)).re = (∑' k : ℕ, a k) / (t * Real.exp ((q + 1) * t)) := by
  intro x a
  have hq_pos : 0 < q := by linarith
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hu0 : 0 ≤ q⁻¹ := by positivity
  have hu1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hnorm : ‖q⁻¹‖ < 1 := by rwa [Real.norm_of_nonneg hu0]
  have hb_pos : ∀ k : ℕ, 0 < Real.besselI ((r : ℝ) + 1 + 2 * (k : ℝ)) x := fun k ↦
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]) hx_pos
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by have := hb_pos k; dsimp [a]; positivity
  have ha_le : ∀ k : ℕ, a k ≤
      (q ^ (-((r + 1 : ℝ) / 2)) * ((r : ℝ) + 1) * Real.besselI (r + 1) x) *
        ((2 * (k : ℝ) + 1) * (q⁻¹) ^ k) := by
    intro k; dsimp [a]
    have hlin : (r + 1 + 2 * (k : ℝ)) ≤ ((r : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
    rw [rpow_neg_add_two_mul_div_two hq_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hlin (besselI_add_two_mul_le_of_pos r hx_pos k)
      (hb_pos k).le (by positivity)) (by positivity)).trans_eq (by ring)
  have hsum_dom : Summable (fun k : ℕ ↦
      (q ^ (-((r + 1 : ℝ) / 2)) * ((r : ℝ) + 1) * Real.besselI (r + 1) x) *
        ((2 * (k : ℝ) + 1) * (q⁻¹) ^ k)) :=
    ((((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left 2).add
      (summable_geometric_of_lt_one hu0 hu1)).congr fun k ↦ by ring).mul_left _
  refine ⟨Summable.of_nonneg_of_le ha_nonneg ha_le hsum_dom, ?_⟩
  have hterm_c :
      (fun k : ℕ ↦
        (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
          ((r + 1 + 2 * k : ℂ) *
            Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ)))) =
      fun k : ℕ ↦ ((a k : ℝ) : ℂ) := by
    ext k
    have hq_cpow : (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) =
        ((q ^ (-((r + 2 * k + 1 : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hq_pos.le]; push_cast; rfl
    have hsqrt : (2 * (q : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ)) = (x : ℂ) := by
      have hq12 : (q : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt q : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq_pos.le]; push_cast; rfl
      rw [hq12]; dsimp [x]; push_cast; rfl
    have hb_c : Complex.besselI (r + 1 + 2 * k) (x : ℂ) =
        ((Real.besselI ((r : ℝ) + 1 + 2 * (k : ℝ)) x : ℝ) : ℂ) := by
      have := Real.ofReal_besselI_of_pos ((r + 1 + 2 * k : ℕ) : ℝ) hx_pos
      push_cast at this; exact this.symm
    rw [hq_cpow, hsqrt, hb_c]; dsimp [a]; push_cast; rfl
  dsimp [heatKernelCoeff]
  rw [hterm_c, ← Complex.ofReal_tsum,
    show -((q : ℂ) + 1) * (t : ℂ) = (((-(q + 1) * t : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re,
    show -(q + 1) * t = -((q + 1) * t) by ring, Real.exp_neg]
  ring

/-- **Proposition 6.3 (`\ref{coefficientofeq}`, lower bound)**: for `1 < q`, `0 < t`, and `r : ℕ`,
$$q^{-(r+1)/2} (r + 1) \frac{I_{r+1}(2 q^{1/2} t)}{t e^{(q+1)t}} \le h_{r,q}(t).$$ -/
theorem heatKernelCoeff_re_ge (r : ℕ) {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    q ^ (-((r + 1 : ℝ) / 2)) * (r + 1) * Real.besselI (r + 1) (2 * Real.sqrt q * t) /
        (t * Real.exp ((q + 1) * t)) ≤
      (heatKernelCoeff r q (t : ℂ)).re := by
  obtain ⟨ha_sum, hre⟩ := heatKernelCoeff_re_eq_tsum r hq ht
  rw [hre]
  have hx_pos : 0 < 2 * Real.sqrt q * t := by positivity
  have hle0 := ha_sum.le_tsum 0 fun k _ ↦ by
    have hb : 0 < Real.besselI ((r : ℝ) + 1 + 2 * (k : ℝ)) (2 * Real.sqrt q * t) :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]) hx_pos
    positivity
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa [mul_assoc] using hle0

private lemma heatKernelCoeff_re_le_of_bound (r : ℕ) {q t S : ℝ} (hq : 1 < q) (ht : 0 < t)
    {f : ℕ → ℝ} (hlin : ∀ k : ℕ, (r + 1 + 2 * (k : ℝ)) ≤ ((r : ℝ) + 1) * f k)
    (hsum : Summable (fun k : ℕ ↦ f k * (q⁻¹) ^ k))
    (htsum : (∑' k : ℕ, f k * (q⁻¹) ^ k) = S) :
    (heatKernelCoeff r q (t : ℂ)).re ≤
      S * q ^ (-((r + 1 : ℝ) / 2)) * (r + 1) *
        Real.besselI (r + 1) (2 * Real.sqrt q * t) / (t * Real.exp ((q + 1) * t)) := by
  obtain ⟨ha_sum, hre⟩ := heatKernelCoeff_re_eq_tsum r hq ht
  rw [hre]
  have hq_pos : 0 < q := by linarith
  have hx_pos : 0 < 2 * Real.sqrt q * t := by positivity
  let C := q ^ (-((r + 1 : ℝ) / 2)) * ((r : ℝ) + 1) * Real.besselI (r + 1) (2 * Real.sqrt q * t)
  have hle : ∀ k : ℕ,
      q ^ (-((r + 2 * k + 1 : ℝ) / 2)) *
          ((r + 1 + 2 * k : ℝ) * Real.besselI (r + 1 + 2 * k) (2 * Real.sqrt q * t)) ≤
        C * (f k * (q⁻¹) ^ k) := by
    intro k
    have hb : 0 < Real.besselI ((r : ℝ) + 1 + 2 * (k : ℝ)) (2 * Real.sqrt q * t) :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]) hx_pos
    have hk_lin := hlin k
    have hfk : 0 ≤ f k := by nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
    rw [rpow_neg_add_two_mul_div_two hq_pos]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hk_lin (besselI_add_two_mul_le_of_pos r hx_pos k) hb.le (by positivity))
      (by positivity)).trans_eq (by dsimp [C]; ring)
  have htsum_le := ha_sum.tsum_le_tsum hle (hsum.mul_left C)
  rw [tsum_mul_left, htsum] at htsum_le
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  dsimp [C] at htsum_le; convert htsum_le using 1; ring

/-- **Proposition 6.3 (`\ref{coefficientofeq}`, upper bound for `1 ≤ r`)**: for `1 < q`, `0 < t`,
and `1 ≤ r`, with $c_q = (1 - q^{-1})^{-2} - 1$,
$$h_{r,q}(t) \le (1 + c_q) q^{-(r+1)/2} (r + 1) \frac{I_{r+1}(2 q^{1/2} t)}{t e^{(q+1)t}}.$$
The hypothesis `1 ≤ r` is sharp: see `heatKernelCoeff_zero_re_gt_scaled_upper_counterexample`
for `r = 0`, and `heatKernelCoeff_re_le_of_nat` for the bound valid for all `r : ℕ`. -/
theorem heatKernelCoeff_re_le {r : ℕ} (hr : 1 ≤ r) {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    (heatKernelCoeff r q (t : ℂ)).re ≤
      (1 + ((1 - q⁻¹)⁻¹ ^ 2 - 1)) * q ^ (-((r + 1 : ℝ) / 2)) * (r + 1) *
        Real.besselI (r + 1) (2 * Real.sqrt q * t) / (t * Real.exp ((q + 1) * t)) := by
  have hu0 : 0 ≤ q⁻¹ := by positivity
  have hu1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hg := hasSum_coe_add_one_mul_geom hu0 hu1
  convert heatKernelCoeff_re_le_of_bound r hq ht (f := fun k : ℕ ↦ (k : ℝ) + 1)
    (fun k ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hg.summable hg.tsum_eq using 2
  ring

/-- Unconditional upper bound for `heatKernelCoeff` valid for all `r : ℕ` (including `r = 0`),
using $\sum_{k=0}^\infty (2k+1) q^{-k} = (1 + q^{-1})(1 - q^{-1})^{-2}$. -/
theorem heatKernelCoeff_re_le_of_nat (r : ℕ) {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    (heatKernelCoeff r q (t : ℂ)).re ≤
      (1 + q⁻¹) * (1 - q⁻¹)⁻¹ ^ 2 * q ^ (-((r + 1 : ℝ) / 2)) * (r + 1) *
        Real.besselI (r + 1) (2 * Real.sqrt q * t) / (t * Real.exp ((q + 1) * t)) := by
  have hu0 : 0 ≤ q⁻¹ := by positivity
  have hu1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hnorm : ‖q⁻¹‖ < 1 := by rwa [Real.norm_of_nonneg hu0]
  exact heatKernelCoeff_re_le_of_bound r hq ht (f := fun k : ℕ ↦ 2 * (k : ℝ) + 1)
    (fun k ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k])
    ((((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left 2).add
      (summable_geometric_of_lt_one hu0 hu1)).congr fun k ↦ by ring)
    (tsum_two_mul_coe_add_one_mul_geom hu0 hu1)

/-- Counterexample at `q = 4, r = 1, t = 1/4` showing that the unscaled expression
$(r + 1) I_{r+1}(2 q^{1/2} t) / (t e^{(q+1)t})$ in Proposition 6.3 of `arXiv:2406.17505v3`
(which omits $q^{-(r+1)/2}$) strictly exceeds $h_{r,q}(t)$. -/
theorem heatKernelCoeff_re_lt_unscaled_counterexample :
    (heatKernelCoeff 1 4 ((1 / 4 : ℝ) : ℂ)).re <
      ((1 : ℝ) + 1) * Real.besselI (1 + 1) (2 * Real.sqrt 4 * (1 / 4)) /
        ((1 / 4) * Real.exp ((4 + 1) * (1 / 4))) := by
  have hub := heatKernelCoeff_re_le (r := 1) le_rfl (by norm_num : (1 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hqpow : (4 : ℝ) ^ (-(((1 : ℕ) + 1 : ℝ) / 2)) = 1 / 4 := by
    rw [show -(((1 : ℕ) + 1 : ℝ) / 2) = (-1 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have hpref :
      (1 + ((1 - (4 : ℝ)⁻¹)⁻¹ ^ 2 - 1)) * (4 : ℝ) ^ (-(((1 : ℕ) + 1 : ℝ) / 2)) = 4 / 9 := by
    rw [hqpow]; norm_num
  have hb_pos : 0 < Real.besselI (1 + 1) (2 * Real.sqrt 4 * (1 / 4)) := by
    refine Real.besselI_pos (by norm_num) ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine lt_of_le_of_lt hub ?_
  push_cast at hpref ⊢; rw [mul_assoc _ ((1 : ℝ) + 1), hpref]
  exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- Counterexample at `r = 0`, `q = 49`, `t = 1` showing that even after restoring the
$q^{-(r+1)/2}$ scaling factor in Proposition 6.3 of `arXiv:2406.17505v3`, the upper bound with
$1 + c_q = (1 - q^{-1})^{-2}$ fails at `r = 0`. -/
theorem heatKernelCoeff_zero_re_gt_scaled_upper_counterexample :
    ∃ q t : ℝ, 1 < q ∧ 0 < t ∧
      (q ^ (-(1 / 2 : ℝ)) * ((1 - q⁻¹)⁻¹ ^ 2 *
        ((Complex.besselI 1 ((2 * q ^ (1 / 2 : ℝ) * t : ℝ))).re /
          (t * Real.exp ((q + 1) * t))))) <
      (heatKernelCoeff 0 q t).re := by
  refine ⟨49, 1, by norm_num, by norm_num, ?_⟩
  obtain ⟨ha_sum, hre⟩ :=
    heatKernelCoeff_re_eq_tsum 0 (q := 49) (t := 1) (by norm_num) (by norm_num)
  rw [hre]
  have hsqrt : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx_eq : 2 * Real.sqrt 49 * 1 = 14 := by rw [hsqrt]; norm_num
  have hqpow : (49 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 7 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hsqrt]; norm_num
  have hrec := Real.two_mul_self_mul_besselI 2 14
  have hb3_pos : 0 < Real.besselI 3 14 := Real.besselI_pos (by norm_num) (by norm_num)
  have hb1_pos : 0 < Real.besselI 1 14 := Real.besselI_pos (by norm_num) (by norm_num)
  have h2_le_1 : Real.besselI 2 14 ≤ Real.besselI 1 14 := by
    let a : ℕ → ℝ := fun j ↦
      (7 : ℝ) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
    let b : ℕ → ℝ := fun j ↦
      (7 : ℝ) ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))
    have ha_sum_I1 : HasSum a (Real.besselI 1 14) := by
      simpa [a, show (14 : ℝ) / 2 = 7 by norm_num] using Real.hasSum_besselI_natCast 1 14
    have hb_sum_I2 : HasSum b (Real.besselI 2 14) := by
      simpa [b, show (14 : ℝ) / 2 = 7 by norm_num] using Real.hasSum_besselI_natCast 2 14
    have ha_split := (hasSum_nat_add_iff' 8).mpr ha_sum_I1
    have hb_split := (hasSum_nat_add_iff' 8).mpr hb_sum_I2
    have hpref_le : (∑ j ∈ Finset.range 8, b j) ≤ ∑ j ∈ Finset.range 8, a j := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [a, b, Nat.factorial]
    have htail_le : (∑' j : ℕ, b (j + 8)) ≤ ∑' j : ℕ, a (j + 8) := by
      refine hb_split.summable.tsum_le_tsum (fun j ↦ ?_) ha_split.summable
      dsimp [a, b]
      have hpow : (7 : ℝ) ^ (2 * (j + 8) + 2) = (7 : ℝ) ^ (2 * (j + 8) + 1) * 7 := by
        rw [← pow_succ]
      have hfac : ((j + 8 + 2).factorial : ℝ) =
          ((j + 8 + 1).factorial : ℝ) * ((j + 8 : ℕ) + 2 : ℝ) := by
        exact_mod_cast (by
          rw [show j + 8 + 2 = (j + 8 + 1) + 1 by ring, Nat.factorial_succ]; ring)
      rw [hpow, hfac, ← mul_assoc]
      have h7 : (7 : ℝ) ≤ (j + 8 : ℕ) + 2 := by
        have : (8 : ℝ) ≤ ((j + 8 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 8 j
        linarith
      have hden_pos : 0 < ((j + 8).factorial : ℝ) * ((j + 8 + 1).factorial : ℝ) * 7 := by
        positivity
      calc (7 : ℝ) ^ (2 * (j + 8) + 1) * 7 /
              (((j + 8).factorial : ℝ) * ((j + 8 + 1).factorial : ℝ) * ((j + 8 : ℕ) + 2 : ℝ))
          ≤ (7 : ℝ) ^ (2 * (j + 8) + 1) * 7 /
              (((j + 8).factorial : ℝ) * ((j + 8 + 1).factorial : ℝ) * 7) := by gcongr
        _ = (7 : ℝ) ^ (2 * (j + 8) + 1) /
              (((j + 8).factorial : ℝ) * ((j + 8 + 1).factorial : ℝ)) := by field_simp
    linarith [ha_split.tsum_eq, hb_split.tsum_eq]
  have h3_ge : (5 / 7 : ℝ) * Real.besselI 1 14 ≤ Real.besselI 3 14 := by
    norm_num at hrec
    linarith
  have hsum2 : (∑ k ∈ Finset.range 2,
      (49 : ℝ) ^ (-(((0 : ℕ) + 2 * k + 1 : ℝ) / 2)) *
        (((0 : ℕ) + 1 + 2 * k : ℝ) *
          Real.besselI ((0 : ℕ) + 1 + 2 * k) (2 * Real.sqrt 49 * 1))) ≤
      ∑' k : ℕ,
        (49 : ℝ) ^ (-(((0 : ℕ) + 2 * k + 1 : ℝ) / 2)) *
          (((0 : ℕ) + 1 + 2 * k : ℝ) *
            Real.besselI ((0 : ℕ) + 1 + 2 * k) (2 * Real.sqrt 49 * 1)) :=
    ha_sum.sum_le_tsum (Finset.range 2) fun k _ ↦ by
      have hb : 0 < Real.besselI ((0 : ℝ) + 1 + 2 * (k : ℝ)) (2 * Real.sqrt 49 * 1) :=
        Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      simp only [Nat.cast_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hb.le)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum2
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one] at hsum2
  have hqpow0 : (49 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 7 := hqpow
  have hqpow1 : (49 : ℝ) ^ (-(((2 : ℝ) + 1) / 2)) = 1 / 343 := by
    rw [show -(((2 : ℝ) + 1) / 2) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
      Real.rpow_mul (by norm_num), ← Real.sqrt_eq_rpow, hsqrt]
    norm_num
  rw [hqpow0, hqpow1] at hsum2
  have hc_arg : ((2 * (49 : ℝ) ^ (1 / 2 : ℝ) * 1 : ℝ) : ℂ) = (14 : ℂ) := by
    rw [← Real.sqrt_eq_rpow, hsqrt]; norm_num
  have hb1' : Complex.besselI 1 (14 : ℂ) = ((Real.besselI 1 14 : ℝ) : ℂ) := by
    simpa using (Real.ofReal_besselI_of_pos 1 (by norm_num : (0 : ℝ) < 14)).symm
  rw [hc_arg, hb1', Complex.ofReal_re, hqpow]
  have hnum_lt :
      (1 / 7 : ℝ) * ((1 - (49 : ℝ)⁻¹)⁻¹ ^ 2 * Real.besselI 1 14) <
        (1 / 7 : ℝ) * ((1 + 0) * Real.besselI (1 + 0) (2 * Real.sqrt 49)) +
          (1 / 343 : ℝ) * ((1 + 2) * Real.besselI (1 + 2) (2 * Real.sqrt 49)) := by
    rw [show 2 * Real.sqrt 49 = 14 by rw [hsqrt]; norm_num]
    norm_num
    nlinarith
  have hden_pos : 0 < (1 : ℝ) * Real.exp ((49 + 1) * 1) := by positivity
  have htsum_eq :
      (∑' k : ℕ,
          (49 : ℝ) ^ (-(((0 : ℕ) + 2 * k + 1 : ℝ) / 2)) *
            (((0 : ℕ) + 1 + 2 * k : ℝ) *
              Real.besselI ((0 : ℕ) + 1 + 2 * k) (2 * Real.sqrt 49 * 1))) =
        ∑' k : ℕ,
          (49 : ℝ) ^ (-((2 * (k : ℝ) + 1) / 2)) *
            ((1 + 2 * (k : ℝ)) * Real.besselI (1 + 2 * (k : ℝ)) (2 * Real.sqrt 49)) :=
    tsum_congr fun k ↦ by simp only [Nat.cast_zero, zero_add, mul_one]
  rw [htsum_eq]
  calc (1 / 7 : ℝ) * ((1 - (49 : ℝ)⁻¹)⁻¹ ^ 2 *
        (Real.besselI 1 14 / ((1 : ℝ) * Real.exp ((49 + 1) * 1))))
      = ((1 / 7 : ℝ) * ((1 - (49 : ℝ)⁻¹)⁻¹ ^ 2 * Real.besselI 1 14)) /
          ((1 : ℝ) * Real.exp ((49 + 1) * 1)) := by ring
    _ < ((1 / 7 : ℝ) * ((1 + 0) * Real.besselI (1 + 0) (2 * Real.sqrt 49)) +
          (1 / 343 : ℝ) * ((1 + 2) * Real.besselI (1 + 2) (2 * Real.sqrt 49))) /
          ((1 : ℝ) * Real.exp ((49 + 1) * 1)) := div_lt_div_of_pos_right hnum_lt hden_pos
    _ ≤ (∑' k : ℕ,
          (49 : ℝ) ^ (-((2 * (k : ℝ) + 1) / 2)) *
            ((1 + 2 * (k : ℝ)) * Real.besselI (1 + 2 * (k : ℝ)) (2 * Real.sqrt 49))) /
          ((1 : ℝ) * Real.exp ((49 + 1) * 1)) := div_le_div_of_nonneg_right hsum2 hden_pos.le

private lemma hasSum_real_pow_div_factorial (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma norm_besselI_natCast_le (m : ℕ) (w : ℂ) :
    ‖Complex.besselI m w‖ ≤ ((‖w‖ / 2) ^ m / m.factorial) * Real.exp ((‖w‖ / 2) ^ 2) := by
  have hdom :=
    (hasSum_real_pow_div_factorial ((‖w‖ / 2) ^ 2)).mul_left ((‖w‖ / 2) ^ m / m.factorial)
  have hterm_le : ∀ j : ℕ,
      ‖(w / 2) ^ (2 * j + m) / ((j.factorial : ℂ) * ((j + m).factorial : ℂ))‖ ≤
        ((‖w‖ / 2) ^ m / m.factorial) * (((‖w‖ / 2) ^ 2) ^ j / j.factorial) := by
    intro j
    simp only [norm_div, norm_pow, Complex.norm_ofNat, norm_mul, Complex.norm_natCast,
      pow_add, pow_mul]
    have hfact :
        (m.factorial : ℝ) * (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ((j + m).factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega)))
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfact).trans_eq (by ring)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom.summable
  rw [← (Complex.hasSum_besselI_natCast m w).tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm_le hdom.summable).trans_eq hdom.tsum_eq)

/-- **Remark 6.3** (Chinta–Jorgenson–Karlsson form): for `0 < q` and `t ≠ 0`,
$$h_{r,q}(t) = q^{-r/2} e^{-(q+1)t} I_r(2 q^{1/2} t) - (q - 1) \sum_{k=1}^{\infty}
q^{-(r+2k)/2} e^{-(q+1)t} I_{r+2k}(2 q^{1/2} t).$$ -/
theorem heatKernelCoeff_eq_sub_tsum (r : ℕ) {q : ℝ} (hq : 0 < q) {t : ℂ} (ht : t ≠ 0) :
    heatKernelCoeff r q t =
      (q : ℂ) ^ (-(r : ℂ) / 2) * Complex.exp (-(q + 1) * t) *
          Complex.besselI r (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t) -
        (q - 1 : ℂ) * ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * (k + 1) : ℂ) / 2)) *
          Complex.exp (-(q + 1) * t) *
          Complex.besselI (r + 2 * (k + 1)) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  let w : ℂ := 2 * (q : ℂ) ^ (1 / 2 : ℂ) * t
  let g : ℕ → ℂ := fun k ↦ (q : ℂ) ^ (-((r + 2 * k : ℂ) / 2)) * Complex.besselI (r + 2 * k) w
  have hg_norm : ∀ k : ℕ, ‖g k‖ ≤
      ((q ^ (-(r : ℝ) / 2)) * (‖w‖ / 2) ^ r * Real.exp ((‖w‖ / 2) ^ 2)) *
        (((q⁻¹ * (‖w‖ / 2) ^ 2) ^ k) / (k.factorial : ℝ)) := by
    intro k; dsimp [g]; rw [norm_mul]
    have hq_norm : ‖(q : ℂ) ^ (-((r + 2 * (k : ℂ)) / 2))‖ = q ^ (-(r : ℝ) / 2) * (q⁻¹) ^ k := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq,
        show (-((r + 2 * (k : ℂ)) / 2)).re = -(r : ℝ) / 2 + (-(k : ℝ)) by simp; ring,
        Real.rpow_add hq, Real.rpow_neg hq.le (k : ℝ), Real.rpow_natCast, ← inv_pow]
    have hb : ‖Complex.besselI (r + 2 * (k : ℂ)) w‖ ≤
        ((‖w‖ / 2) ^ (r + 2 * k) / ((r + 2 * k).factorial : ℝ)) * Real.exp ((‖w‖ / 2) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_besselI_natCast_le (r + 2 * k) w
    have hfact : (k.factorial : ℝ) ≤ ((r + 2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hb2 : ‖Complex.besselI (r + 2 * (k : ℂ)) w‖ ≤
        ((‖w‖ / 2) ^ r * Real.exp ((‖w‖ / 2) ^ 2)) * (((‖w‖ / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
      refine hb.trans ?_; rw [pow_add, pow_mul]
      exact (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hfact)
        (Real.exp_nonneg _)).trans_eq (by ring)
    rw [hq_norm]
    exact (mul_le_mul_of_nonneg_left hb2 (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hg_sum : Summable g :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm
      ((hasSum_real_pow_div_factorial (q⁻¹ * (‖w‖ / 2) ^ 2)).summable.mul_left _)).of_norm
  have hterm :
      (fun k : ℕ ↦ (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
        ((r + 1 + 2 * k : ℂ) * Complex.besselI (r + 1 + 2 * k) w)) =
      fun k : ℕ ↦ t * ((g k - g (k + 1)) - ((q : ℂ) - 1) * g (k + 1)) := by
    ext k
    have hrec := besselI_sub_besselI_add_two (r + 2 * k) w
    rw [show ((r + 2 * k : ℕ) : ℂ) + 1 = r + 1 + 2 * (k : ℂ) by push_cast; ring,
      show ((r + 2 * k : ℕ) : ℂ) + 2 = r + 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((r + 2 * k : ℕ) : ℂ) = r + 2 * (k : ℂ) by push_cast; ring] at hrec
    have hq_step1 : (q : ℂ) ^ (-((r + 2 * (k : ℂ) + 1) / 2)) * (q : ℂ) ^ (1 / 2 : ℂ) =
        (q : ℂ) ^ (-((r + 2 * (k : ℂ)) / 2)) := by
      rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    have hq_step2 : (q : ℂ) ^ (-((r + 2 * (k : ℂ)) / 2)) =
        (q : ℂ) * (q : ℂ) ^ (-((r + 2 * ((k + 1 : ℕ) : ℂ)) / 2)) := by
      symm; nth_rw 1 [← Complex.cpow_one (q : ℂ)]
      rw [← Complex.cpow_add _ _ hq_ne]; congr 1; push_cast; ring
    have hhalf : ((r + 1 + 2 * (k : ℂ)) * Complex.besselI (r + 1 + 2 * (k : ℂ)) w) =
        t * (q : ℂ) ^ (1 / 2 : ℂ) *
          (Complex.besselI (r + 2 * (k : ℂ)) w -
            Complex.besselI (r + 2 * ((k + 1 : ℕ) : ℂ)) w) := by
      have h2 : 2 * ((r + 1 + 2 * (k : ℂ)) * Complex.besselI (r + 1 + 2 * (k : ℂ)) w) =
          w * (Complex.besselI (r + 2 * (k : ℂ)) w -
            Complex.besselI (r + 2 * ((k + 1 : ℕ) : ℂ)) w) := by linear_combination -hrec
      linear_combination (1 / 2 : ℂ) * h2
    calc
      (q : ℂ) ^ (-((r + 2 * (k : ℂ) + 1) / 2)) *
          ((r + 1 + 2 * (k : ℂ)) * Complex.besselI (r + 1 + 2 * (k : ℂ)) w)
        = t * (((q : ℂ) ^ (-((r + 2 * (k : ℂ) + 1) / 2)) * (q : ℂ) ^ (1 / 2 : ℂ)) *
            (Complex.besselI (r + 2 * (k : ℂ)) w -
              Complex.besselI (r + 2 * ((k + 1 : ℕ) : ℂ)) w)) := by rw [hhalf]; dsimp [w]; ring
      _ = t * (g k - (q : ℂ) * g (k + 1)) := by
            rw [hq_step1]; dsimp [g]; rw [mul_sub, hq_step2]; ring
      _ = t * ((g k - g (k + 1)) - ((q : ℂ) - 1) * g (k + 1)) := by ring
  have htele : HasSum (fun k : ℕ ↦ g k - g (k + 1)) (g 0) :=
    (hasSum_iff_tendsto_nat_of_summable_norm
      (hg_sum.sub ((summable_nat_add_iff 1).mpr hg_sum)).norm).mpr (by
        simp_rw [Finset.sum_range_sub']
        simpa using tendsto_const_nhds.sub hg_sum.tendsto_atTop_zero)
  have hshift : HasSum (fun k : ℕ ↦ ((q : ℂ) - 1) * g (k + 1))
      (((q : ℂ) - 1) * ∑' k : ℕ, g (k + 1)) :=
    ((summable_nat_add_iff 1).mpr hg_sum).hasSum.mul_left _
  dsimp [heatKernelCoeff]
  change (Complex.exp (-(q + 1) * t) / t) *
      ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
        ((r + 1 + 2 * k : ℂ) * Complex.besselI (r + 1 + 2 * k) w) = _
  rw [hterm, tsum_mul_left, (htele.sub hshift).tsum_eq,
    div_mul_eq_mul_div, ← mul_assoc, mul_right_comm _ t _, mul_div_cancel_right₀ _ ht, mul_sub]
  congr 1
  · dsimp [g, w]; simp only [Nat.cast_zero, mul_zero, add_zero]; rw [neg_div]; ring
  · rw [← mul_assoc, mul_comm (Complex.exp _) ((q : ℂ) - 1), mul_assoc, ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; dsimp [g, w]; push_cast; ring

end HeatAndSchrodinger

/-! ### Section 6.4: Graph Cartesian product and lattices $L^D$

`HeatAndLattice.lean` provides the finite-matrix Kronecker lemmas below; the general
regular-graph Cartesian product `serreBoxProd` and bounded `ℓ²` operator semigroup factorization
of Lemma 6.5 (`\ref{graphprod}`) live in `Papers.arxiv_2406_17505.GraphCartesianProduct`. -/

section CartesianProductAndLattices

/-- **Lemma 6.5 (`\ref{graphprod}`, commuting operator exponential)**: if `B₁` and `B₂` commute
in a complex Banach algebra, then $\exp(z (B_1 + B_2)) = \exp(z B_1) \exp(z B_2)$. -/
theorem exp_smul_add_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (z : ℂ) {B₁ B₂ : 𝔸} (hB : Commute B₁ B₂) :
    NormedSpace.exp (z • (B₁ + B₂)) = NormedSpace.exp (z • B₁) * NormedSpace.exp (z • B₂) := by
  have : NormedAlgebra ℚ 𝔸 := RestrictScalars.normedAlgebra ℚ ℂ 𝔸
  rw [smul_add]; exact NormedSpace.exp_add_of_commute ((hB.smul_left z).smul_right z)

/-- **Lemma 6.5 (`\ref{graphprod}`, Kronecker sum exponential)**: for finite square complex
matrices $A_1, A_2$ and $z \in \mathbb{C}$,
$$\exp\bigl(z (A_1 \otimes I + I \otimes A_2)\bigr) = \exp(z A_1) \otimes \exp(z A_2).$$ -/
theorem exp_smul_kronecker_sum {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (z : ℂ) (A₁ : Matrix V₁ V₁ ℂ) (A₂ : Matrix V₂ V₂ ℂ) :
    NormedSpace.exp (z • (A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℂ) + (1 : Matrix V₁ V₁ ℂ) ⊗ₖ A₂)) =
      NormedSpace.exp (z • A₁) ⊗ₖ NormedSpace.exp (z • A₂) := by
  have hcomm : Commute (A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℂ)) ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ A₂) := by
    dsimp [Commute, SemiconjBy]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((hcomm.smul_left z).smul_right z)]
  let fL : Matrix V₁ V₁ ℂ →+* Matrix (V₁ × V₂) (V₁ × V₂) ℂ :=
    { toFun := fun M ↦ M ⊗ₖ (1 : Matrix V₂ V₂ ℂ), map_one' := Matrix.one_kronecker_one,
      map_mul' := fun M N ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      map_zero' := Matrix.zero_kronecker _, map_add' := fun M N ↦ Matrix.add_kronecker M N _ }
  let fR : Matrix V₂ V₂ ℂ →+* Matrix (V₁ × V₂) (V₁ × V₂) ℂ :=
    { toFun := fun N ↦ (1 : Matrix V₁ V₁ ℂ) ⊗ₖ N, map_one' := Matrix.one_kronecker_one,
      map_mul' := fun M N ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      map_zero' := Matrix.kronecker_zero _, map_add' := fun M N ↦ Matrix.kronecker_add _ M N }
  have hfL : Continuous fL := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun M : Matrix V₁ V₁ ℂ ↦ M i.1 j.1 * (1 : Matrix V₂ V₂ ℂ) i.2 j.2; fun_prop
  have hfR : Continuous fR := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun N : Matrix V₂ V₂ ℂ ↦ (1 : Matrix V₁ V₁ ℂ) i.1 j.1 * N i.2 j.2; fun_prop
  have hexpL : NormedSpace.exp (z • (A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℂ))) =
      NormedSpace.exp (z • A₁) ⊗ₖ (1 : Matrix V₂ V₂ ℂ) := by
    rw [← Matrix.smul_kronecker z A₁ (1 : Matrix V₂ V₂ ℂ)]
    open scoped Matrix.Norms.Operator in exact (NormedSpace.map_exp fL hfL (z • A₁)).symm
  have hexpR : NormedSpace.exp (z • ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ A₂)) =
      (1 : Matrix V₁ V₁ ℂ) ⊗ₖ NormedSpace.exp (z • A₂) := by
    rw [← Matrix.kronecker_smul z (1 : Matrix V₁ V₁ ℂ) A₂]
    open scoped Matrix.Norms.Operator in exact (NormedSpace.map_exp fR hfR (z • A₂)).symm
  rw [hexpL, hexpR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Cartesian product decomposition of regular-graph Laplacians:
$(d_1 + d_2) I - (A_1 \otimes I + I \otimes A_2) =
(d_1 I - A_1) \otimes I + I \otimes (d_2 I - A_2)$. -/
theorem laplacian_kronecker_sum {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (d₁ d₂ : ℂ) (A₁ : Matrix V₁ V₁ ℂ) (A₂ : Matrix V₂ V₂ ℂ) :
    (d₁ + d₂) • (1 : Matrix (V₁ × V₂) (V₁ × V₂) ℂ) -
        (A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℂ) + (1 : Matrix V₁ V₁ ℂ) ⊗ₖ A₂) =
      (d₁ • (1 : Matrix V₁ V₁ ℂ) - A₁) ⊗ₖ (1 : Matrix V₂ V₂ ℂ) +
        (1 : Matrix V₁ V₁ ℂ) ⊗ₖ (d₂ • (1 : Matrix V₂ V₂ ℂ) - A₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.kroneckerMap_apply, h1, h2]; ring

/-- **Lemma 6.5 (`\ref{graphprod}`, Laplacian heat semigroup)**: for finite square complex
matrices $\Delta_1, \Delta_2$ and $t \in \mathbb{C}$,
$$\exp\bigl(-t (\Delta_1 \otimes I + I \otimes \Delta_2)\bigr) =
\exp(-t \Delta_1) \otimes \exp(-t \Delta_2).$$ -/
theorem exp_neg_smul_laplacian_kronecker_sum {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (t : ℂ) (Δ₁ : Matrix V₁ V₁ ℂ) (Δ₂ : Matrix V₂ V₂ ℂ) :
    NormedSpace.exp ((-t) • (Δ₁ ⊗ₖ (1 : Matrix V₂ V₂ ℂ) + (1 : Matrix V₁ V₁ ℂ) ⊗ₖ Δ₂)) =
      NormedSpace.exp ((-t) • Δ₁) ⊗ₖ NormedSpace.exp ((-t) • Δ₂) :=
  exp_smul_kronecker_sum (-t) Δ₁ Δ₂

/-- The `D`-dimensional grid lattice $L^D$ (Cayley graph of $\mathbb{Z}^D$ with standard unit
generators $\{\pm e_1, \dots, \pm e_D\}$) realized as a `SerreGraph`. -/
@[expose] def latticeGraph (D : ℕ) : SerreGraph where
  V := Fin D → ℤ
  E := (Fin D → ℤ) × (Fin D × Bool)
  src e := e.1
  rev e := (Function.update e.1 e.2.1 (e.1 e.2.1 + if e.2.2 then 1 else -1), e.2.1, !e.2.2)
  rev_rev e := by
    rcases e with ⟨x, l, s⟩; ext
    · simp only [Function.update_self, Function.update_idem]
      cases s <;> simp [Function.update_eq_self]
    · rfl
    · simp
  rev_ne e := fun h ↦ by have hs := congrArg (fun d ↦ d.2.2) h; simp at hs

/-- Target vertex of a dart in `latticeGraph D`. -/
theorem latticeGraph_tgt (D : ℕ) (e : (latticeGraph D).E) :
    (latticeGraph D).tgt e =
      Function.update e.1 e.2.1 (e.1 e.2.1 + if e.2.2 then 1 else -1) := rfl

/-- The `D`-dimensional grid lattice $L^D$ is `(2 * D)`-regular. -/
theorem isRegular_latticeGraph (D : ℕ) : IsRegular (latticeGraph D) (2 * D) := by
  intro x
  let f : Fin D × Bool → (latticeGraph D).E := fun p ↦ (x, p)
  have himg : outDarts (latticeGraph D) x = f '' Set.univ := by
    ext e; simp only [mem_outDarts_iff, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨e.2, Prod.ext hx.symm rfl⟩, by rintro ⟨p, rfl⟩; rfl⟩
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  change (outDarts (latticeGraph D) x).Finite ∧ (outDarts (latticeGraph D) x).ncard = 2 * D
  rw [himg]; refine ⟨Set.finite_univ.image f, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool,
    Nat.mul_comm]

/-- Number of walks of length `n` from `m₁` to `m₂` in the `D`-dimensional grid lattice $L^D$. -/
@[expose] noncomputable def latticeWalkCount (D n : ℕ) (m₁ m₂ : Fin D → ℤ) : ℕ :=
  walkCount (latticeGraph D) n m₁ m₂

private theorem latticeWalkCount_zero (D : ℕ) (m₁ m₂ : Fin D → ℤ) :
    latticeWalkCount D 0 m₁ m₂ = if m₁ = m₂ then 1 else 0 :=
  @walkCount_zero (latticeGraph D) (inferInstanceAs (DecidableEq (Fin D → ℤ))) m₁ m₂

private theorem latticeWalkCount_succ (D n : ℕ) (m₁ m₂ : Fin D → ℤ) :
    latticeWalkCount D (n + 1) m₁ m₂ =
      ∑ l : Fin D, (latticeWalkCount D n (Function.update m₁ l (m₁ l + 1)) m₂ +
        latticeWalkCount D n (Function.update m₁ l (m₁ l - 1)) m₂) := by
  classical
  have hΓ := (isRegular_latticeGraph D).isLocallyFinite
  rw [latticeWalkCount, walkCount_succ hΓ n m₁ m₂]
  let f : Fin D × Bool → (latticeGraph D).E := fun p ↦ (m₁, p)
  have hfin_eq : (hΓ m₁).toFinset = Finset.univ.image f := by
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨e.2, Prod.ext ((hΓ m₁).mem_toFinset.mp hx).symm rfl⟩,
      by rintro ⟨p, rfl⟩; exact (hΓ m₁).mem_toFinset.mpr rfl⟩
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  rw [hfin_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [f, latticeWalkCount, sub_eq_add_neg]; rfl

private lemma binomWalk1D_succ (n : ℕ) (y : ℤ) :
    (if Int.natAbs (y + 1) ≤ n ∧ (n - Int.natAbs (y + 1)) % 2 = 0 then
      n.choose ((n - Int.natAbs (y + 1)) / 2) else 0) +
    (if Int.natAbs (y - 1) ≤ n ∧ (n - Int.natAbs (y - 1)) % 2 = 0 then
      n.choose ((n - Int.natAbs (y - 1)) / 2) else 0) =
    if Int.natAbs y ≤ n + 1 ∧ (n + 1 - Int.natAbs y) % 2 = 0 then
      (n + 1).choose ((n + 1 - Int.natAbs y) / 2) else 0 := by
  wlog hy : 0 ≤ y generalizing y
  · have hw := this (-y) (by omega)
    rw [show Int.natAbs (-y + 1) = Int.natAbs (y - 1) by omega,
      show Int.natAbs (-y - 1) = Int.natAbs (y + 1) by omega, Int.natAbs_neg y, add_comm] at hw
    exact hw
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [zero_add, zero_sub, Int.natAbs_zero, Int.natAbs_one, Int.natAbs_neg,
      Nat.zero_le, Nat.sub_zero, true_and]
    by_cases hev : (n + 1) % 2 = 0
    · rw [ite_eq_left hev, ite_eq_left (⟨by omega, by omega⟩ : 1 ≤ n ∧ (n - 1) % 2 = 0)]
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have h : (k + (k + 1)).choose k = (k + (k + 1)).choose (k + 1) := Nat.choose_symm_add
        rwa [show k + (k + 1) = 2 * k + 1 by omega] at h
      have hchoose := Nat.choose_succ_succ (2 * k + 1) k
      simp only [Nat.succ_eq_add_one] at hchoose; omega
    · rw [ite_eq_right hev, ite_eq_right (by omega)]
  · rw [show Int.natAbs (y + 1) = Int.natAbs y + 1 by omega,
      show Int.natAbs (y - 1) = Int.natAbs y - 1 by omega]
    set d := Int.natAbs y
    by_cases hcond : d ≤ n + 1 ∧ (n + 1 - d) % 2 = 0
    · rw [ite_eq_left hcond, ite_eq_left (⟨by omega, by omega⟩ : d - 1 ≤ n ∧ (n - (d - 1)) % 2 = 0)]
      by_cases hc1 : d + 1 ≤ n ∧ (n - (d + 1)) % 2 = 0
      · rw [ite_eq_left hc1]
        set k := (n + 1 - d) / 2
        rw [show (n - (d + 1)) / 2 = k - 1 by omega, show (n - (d - 1)) / 2 = k by omega]
        have hchoose := Nat.choose_succ_succ n (k - 1)
        simp only [Nat.succ_eq_add_one] at hchoose
        rw [show k - 1 + 1 = k by omega] at hchoose; omega
      · rw [ite_eq_right hc1, zero_add, show (n + 1 - d) / 2 = 0 by omega,
          show (n - (d - 1)) / 2 = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]
    · rw [ite_eq_right hcond, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Exact binomial walk count on the 1-dimensional lattice $L^1 \cong \mathbb{Z}$. -/
theorem latticeWalkCount_one (n : ℕ) (m₁ m₂ : Fin 1 → ℤ) :
    latticeWalkCount 1 n m₁ m₂ =
      if Int.natAbs (m₁ 0 - m₂ 0) ≤ n ∧ (n - Int.natAbs (m₁ 0 - m₂ 0)) % 2 = 0 then
        n.choose ((n - Int.natAbs (m₁ 0 - m₂ 0)) / 2)
      else 0 := by
  induction n generalizing m₁ with
  | zero =>
    rw [latticeWalkCount_zero]
    have heq : m₁ = m₂ ↔ m₁ 0 = m₂ 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    by_cases h0 : m₁ 0 = m₂ 0
    · simp [heq.mpr h0]
    · have hm : m₁ ≠ m₂ := fun h ↦ h0 (heq.mp h)
      have hne : m₁ 0 - m₂ 0 ≠ 0 := by omega
      simp [hm, hne]
  | succ n ih =>
    rw [latticeWalkCount_succ, Fin.sum_univ_one, ih, ih]
    simp only [Function.update_self]
    rw [show m₁ 0 + 1 - m₂ 0 = (m₁ 0 - m₂ 0) + 1 by ring,
      show m₁ 0 - 1 - m₂ 0 = (m₁ 0 - m₂ 0) - 1 by ring]
    exact binomWalk1D_succ n (m₁ 0 - m₂ 0)

private def fixedSumPi (D n : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.range (n + 1)).filter (fun a ↦ ∑ l : Fin D, a l = n)

private lemma mem_fixedSumPi_iff {D n : ℕ} {a : Fin D → ℕ} :
    a ∈ fixedSumPi D n ↔ ∑ l : Fin D, a l = n := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ l)).trans h.le))

private lemma sum_update_eq {D : ℕ} (a : Fin D → ℕ) (l : Fin D) (v : ℕ) :
    (∑ j : Fin D, Function.update a l v j) + a l = (∑ j : Fin D, a j) + v := by
  have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ l)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update a l v) (Finset.mem_univ l)
  have herase : ∑ j ∈ Finset.univ.erase l, Function.update a l v j =
      ∑ j ∈ Finset.univ.erase l, a j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  simp only [Function.update_self, herase] at h2; omega

private lemma prod_factorial_dvd_factorial_sum {D : ℕ} (a : Fin D → ℕ) :
    (∏ l : Fin D, (a l).factorial) ∣ (∑ l : Fin D, a l).factorial := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    exact dvd_trans (Nat.mul_dvd_mul_left _ (ih (Fin.tail a)))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma multinomial_succ_eq_sum {D n : ℕ} {a : Fin D → ℕ} (ha : ∑ l : Fin D, a l = n + 1) :
    (n + 1).factorial / ∏ l : Fin D, (a l).factorial =
      ∑ l ∈ Finset.univ.filter (fun l : Fin D ↦ 0 < a l),
        n.factorial / ∏ j : Fin D, (Function.update a l (a l - 1) j).factorial := by
  have hprod_pos : 0 < ∏ l : Fin D, (a l).factorial := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hprod_pos ?_
  rw [Nat.div_mul_cancel (ha ▸ prod_factorial_dvd_factorial_sum a), Finset.sum_mul,
    Nat.factorial_succ, ← ha, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hl
  · have hsum_upd : ∑ j : Fin D, Function.update a l (a l - 1) j = n := by
      have := sum_update_eq a l (a l - 1); omega
    have hprod_split : (∏ j : Fin D, (a j).factorial) =
        a l * ∏ j : Fin D, (Function.update a l (a l - 1) j).factorial := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ (Function.update a l (a l - 1) j).factorial) (Finset.mem_univ l)]
      simp only [Function.update_self]
      have herase : ∏ j ∈ Finset.univ.erase l, (Function.update a l (a l - 1) j).factorial =
          ∏ j ∈ Finset.univ.erase l, (a j).factorial :=
        Finset.prod_congr rfl fun j hj ↦
          congrArg Nat.factorial (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
      rw [herase, ← mul_assoc, Nat.mul_factorial_pred hl.ne']
    rw [hprod_split, ← mul_assoc, mul_comm _ (a l), mul_assoc,
      Nat.div_mul_cancel (hsum_upd ▸ prod_factorial_dvd_factorial_sum _)]
  · simp [(by omega : a l = 0)]

private theorem latticeWalkCount_eq_sum_multinomial (D n : ℕ) (m₁ m₂ : Fin D → ℤ) :
    latticeWalkCount D n m₁ m₂ =
      ∑ a ∈ fixedSumPi D n,
        (n.factorial / ∏ l : Fin D, (a l).factorial) *
          ∏ l : Fin D, latticeWalkCount 1 (a l) (fun _ ↦ m₁ l) (fun _ ↦ m₂ l) := by
  induction n generalizing m₁ with
  | zero =>
    rw [latticeWalkCount_zero]
    have h0 : fixedSumPi D 0 = {fun _ ↦ 0} := by
      ext a; simp [mem_fixedSumPi_iff, Finset.sum_eq_zero_iff, funext_iff]
    rw [h0, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Finset.prod_const_one, Nat.div_self zero_lt_one, one_mul,
      latticeWalkCount_zero]
    by_cases hm : m₁ = m₂
    · subst hm; simp
    · rw [ite_eq_right hm]
      obtain ⟨l, hl⟩ : ∃ l : Fin D, m₁ l ≠ m₂ l := by
        by_contra hall; push Not at hall; exact hm (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [funext_iff, hl])).symm
  | succ n ih =>
    rw [latticeWalkCount_succ]; simp_rw [ih]
    have hstep :
        (∑ a ∈ fixedSumPi D (n + 1),
          ((n + 1).factorial / ∏ l : Fin D, (a l).factorial) *
            ∏ l : Fin D, latticeWalkCount 1 (a l) (fun _ ↦ m₁ l) (fun _ ↦ m₂ l)) =
        ∑ l : Fin D, ∑ a ∈ (fixedSumPi D (n + 1)).filter (fun a ↦ 0 < a l),
          (n.factorial / ∏ j : Fin D, (Function.update a l (a l - 1) j).factorial) *
            ∏ j : Fin D, latticeWalkCount 1 (a j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j) := by
      have h1 :
          (∑ a ∈ fixedSumPi D (n + 1),
            ((n + 1).factorial / ∏ l : Fin D, (a l).factorial) *
              ∏ l : Fin D, latticeWalkCount 1 (a l) (fun _ ↦ m₁ l) (fun _ ↦ m₂ l)) =
          ∑ a ∈ fixedSumPi D (n + 1), ∑ l : Fin D, if 0 < a l then
            (n.factorial / ∏ j : Fin D, (Function.update a l (a l - 1) j).factorial) *
              ∏ j : Fin D, latticeWalkCount 1 (a j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j) else 0 :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [multinomial_succ_eq_sum (mem_fixedSumPi_iff.mp ha), Finset.sum_mul, Finset.sum_filter]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_filter _ _).symm
    rw [hstep]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine (Finset.sum_nbij' (fun a ↦ Function.update a l (a l - 1))
      (fun b ↦ Function.update b l (b l + 1)) ?_ ?_ ?_ ?_ ?_).symm
    · intro a ha; rw [Finset.mem_filter, mem_fixedSumPi_iff] at ha
      rw [mem_fixedSumPi_iff]; have := sum_update_eq a l (a l - 1); omega
    · intro b hb; rw [mem_fixedSumPi_iff] at hb; rw [Finset.mem_filter, mem_fixedSumPi_iff]
      have := sum_update_eq b l (b l + 1); exact ⟨by omega, by simp⟩
    · intro a ha; rw [Finset.mem_filter] at ha
      ext j; by_cases hj : j = l <;> simp [hj]; omega
    · intro b _; ext j; by_cases hj : j = l <;> simp [hj]
    · intro a ha; rw [Finset.mem_filter] at ha
      set b := Function.update a l (a l - 1)
      have herase_prod : ∀ (c : Fin D → ℕ) (x : ℤ),
          (∏ j ∈ Finset.univ.erase l,
            latticeWalkCount 1 (c j) (fun _ ↦ Function.update m₁ l x j) (fun _ ↦ m₂ j)) =
          ∏ j ∈ Finset.univ.erase l, latticeWalkCount 1 (c j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j) :=
        fun c x ↦ Finset.prod_congr rfl fun j hj ↦
          congrArg (fun z ↦ latticeWalkCount 1 (c j) (fun _ ↦ z) (fun _ ↦ m₂ j))
            (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
      have hupd : ∀ x : ℤ, Function.update (fun _ : Fin 1 ↦ m₁ l) 0 x = fun _ ↦ x :=
        fun x ↦ funext fun i ↦ by fin_cases i; simp
      have herase1 :
          (∏ j ∈ Finset.univ.erase l, latticeWalkCount 1 (a j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j)) =
          ∏ j ∈ Finset.univ.erase l, latticeWalkCount 1 (b j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          dsimp [b]; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hprod_a :
          (∏ j : Fin D, latticeWalkCount 1 (a j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j)) =
            (∏ j : Fin D, latticeWalkCount 1 (b j)
              (fun _ ↦ Function.update m₁ l (m₁ l + 1) j) (fun _ ↦ m₂ j)) +
            (∏ j : Fin D, latticeWalkCount 1 (b j)
              (fun _ ↦ Function.update m₁ l (m₁ l - 1) j) (fun _ ↦ m₂ j)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
          ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ latticeWalkCount 1 (b j)
              (fun _ ↦ Function.update m₁ l (m₁ l + 1) j) (fun _ ↦ m₂ j)) (Finset.mem_univ l),
          ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ latticeWalkCount 1 (b j)
              (fun _ ↦ Function.update m₁ l (m₁ l - 1) j) (fun _ ↦ m₂ j)) (Finset.mem_univ l)]
        simp only [Function.update_self]
        have hal : a l = b l + 1 := by dsimp [b]; simp only [Function.update_self]; omega
        rw [hal, latticeWalkCount_succ, Fin.sum_univ_one, hupd, hupd, herase1,
          herase_prod, herase_prod]; ring
      rw [hprod_a, mul_add]

private theorem hasSum_latticeWalkCount_one_mul_pow_div_factorial (t : ℂ) (x y : ℤ) :
    HasSum
      (fun n : ℕ ↦ (latticeWalkCount 1 n (fun _ ↦ x) (fun _ ↦ y) : ℂ) * t ^ n / (n.factorial : ℂ))
      (Complex.besselI (Int.natAbs (x - y)) (2 * t)) := by
  set d := Int.natAbs (x - y)
  let emb : ℕ → ℕ := fun k ↦ d + 2 * k
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ by dsimp [emb] at h; omega
  rw [← hemb_inj.hasSum_iff]
  · refine (Complex.hasSum_besselI_natCast d (2 * t)).congr_fun fun k ↦ ?_; dsimp [emb]
    rw [latticeWalkCount_one,
      ite_eq_left (⟨by omega, by omega⟩ : d ≤ d + 2 * k ∧ (d + 2 * k - d) % 2 = 0),
      show (d + 2 * k - d) / 2 = k by omega, mul_div_cancel_left₀ _ two_ne_zero]
    have hchoose : ((2 * k + d).choose k : ℂ) * (k.factorial : ℂ) * ((k + d).factorial : ℂ) =
        ((2 * k + d).factorial : ℂ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + d by omega)
      rw [show 2 * k + d - k = k + d by omega] at h; exact_mod_cast h
    have hf : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 :=
      fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.add_comm d (2 * k), div_eq_div_iff (hf _) (mul_ne_zero (hf _) (hf _))]
    linear_combination t ^ (2 * k + d) * hchoose
  · intro n hn
    rw [latticeWalkCount_one,
      ite_eq_right (fun ⟨hdn, hmod⟩ ↦ hn ⟨(n - d) / 2, by dsimp [emb]; omega⟩),
      Nat.cast_zero, zero_mul, zero_div]

private theorem summable_norm_latticeWalkCount_one_mul_pow_div_factorial (t : ℂ) (x y : ℤ) :
    Summable fun n : ℕ ↦
      ‖(latticeWalkCount 1 n (fun _ ↦ x) (fun _ ↦ y) : ℂ) * t ^ n / (n.factorial : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hasSum_real_pow_div_factorial (2 * ‖t‖)).summable
  simp only [norm_div, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  have hle : (latticeWalkCount 1 n (fun _ ↦ x) (fun _ ↦ y) : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [latticeWalkCount_one]
    by_cases h : Int.natAbs (x - y) ≤ n ∧ (n - Int.natAbs (x - y)) % 2 = 0
    · rw [ite_eq_left h]
      exact_mod_cast Nat.choose_le_two_pow (n := n) (k := (n - Int.natAbs (x - y)) / 2)
    · rw [ite_eq_right h, Nat.cast_zero]; exact pow_nonneg (zero_le_two (α := ℝ)) n
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg t) n)) (Nat.cast_nonneg _)

private theorem latticeWalkCount_mul_pow_div_factorial_eq_sum
    (D n : ℕ) (t : ℂ) (m₁ m₂ : Fin D → ℤ) :
    (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ) =
      ∑ a ∈ fixedSumPi D n, ∏ l : Fin D,
        ((latticeWalkCount 1 (a l) (fun _ ↦ m₁ l) (fun _ ↦ m₂ l) : ℂ) *
          t ^ (a l) / ((a l).factorial : ℂ)) := by
  rw [latticeWalkCount_eq_sum_multinomial, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hasum := mem_fixedSumPi_iff.mp ha
  have hdiv_c : ((n.factorial / ∏ l : Fin D, (a l).factorial : ℕ) : ℂ) *
      (∏ l : Fin D, ((a l).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel (hasum ▸ prod_factorial_dvd_factorial_sum a)
  have hf : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 :=
    fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.cast_mul, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hasum,
    div_eq_div_iff (hf n) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hf (a l))]
  linear_combination
    (∏ l : Fin D, (latticeWalkCount 1 (a l) (fun _ ↦ m₁ l) (fun _ ↦ m₂ l) : ℂ)) * t ^ n * hdiv_c

private theorem latticeWalkCount_succ_term_eq_antidiagonal
    (D n : ℕ) (t : ℂ) (m₁ m₂ : Fin (D + 1) → ℤ) :
    (latticeWalkCount (D + 1) n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ) =
      ∑ kl ∈ Finset.antidiagonal n,
        ((latticeWalkCount 1 kl.1 (fun _ ↦ m₁ 0) (fun _ ↦ m₂ 0) : ℂ) *
          t ^ kl.1 / (kl.1.factorial : ℂ)) *
        ((latticeWalkCount D kl.2 (Fin.tail m₁) (Fin.tail m₂) : ℂ) *
          t ^ kl.2 / (kl.2.factorial : ℂ)) := by
  symm; rw [latticeWalkCount_mul_pow_div_factorial_eq_sum]
  simp_rw [Fin.prod_univ_succ,
    latticeWalkCount_mul_pow_div_factorial_eq_sum D _ t (Fin.tail m₁) (Fin.tail m₂),
    Finset.mul_sum]
  let g : (Σ _ : ℕ × ℕ, Fin D → ℕ) → ℂ := fun p ↦
    ((latticeWalkCount 1 p.1.1 (fun _ ↦ m₁ 0) (fun _ ↦ m₂ 0) : ℂ) *
      t ^ p.1.1 / (p.1.1.factorial : ℂ)) *
    ∏ l : Fin D, ((latticeWalkCount 1 (p.2 l) (fun _ ↦ Fin.tail m₁ l) (fun _ ↦ Fin.tail m₂ l) : ℂ) *
      t ^ (p.2 l) / ((p.2 l).factorial : ℂ))
  rw [(Finset.sum_sigma (Finset.antidiagonal n) (fun kl ↦ fixedSumPi D kl.2) g).symm]
  refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1.1 p.2)
    (fun a ↦ ⟨(a 0, ∑ j : Fin D, Fin.tail a j), Fin.tail a⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨k₁, k₂⟩, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_fixedSumPi_iff] at hp; dsimp only at hp
    rw [mem_fixedSumPi_iff, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega
  · intro a ha; rw [mem_fixedSumPi_iff, Fin.sum_univ_succ] at ha
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_fixedSumPi_iff]; exact ⟨ha, rfl⟩
  · rintro ⟨⟨k₁, k₂⟩, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_fixedSumPi_iff] at hp
    ext <;> simp [Fin.cons_zero, Fin.tail_cons, hp.2]
  · intro a _; exact Fin.cons_self_tail a
  · rintro ⟨⟨k₁, k₂⟩, b⟩ _; rfl

private theorem hasSum_antidiagonal_mul {f g : ℕ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hf_norm : Summable fun n ↦ ‖f n‖) (hg_norm : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (a * b) ∧
      Summable (fun n : ℕ ↦ ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖) := by
  have hprod := summable_mul_of_summable_norm hf_norm hg_norm
  have htsum := (hf_norm.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg_norm.of_norm hprod).symm
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  refine ⟨htsum ▸ (summable_sum_mul_antidiagonal_of_summable_mul hprod).hasSum,
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_sum_mul_antidiagonal_of_summable_mul
        (summable_mul_of_summable_norm hf_norm.norm hg_norm.norm))⟩
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)

/-- **Proposition 6.5 (`\ref{walkgenerating}`)**: exponential generating function of walks on the
`D`-dimensional grid lattice $L^D$,
$$\sum_{n=0}^{\infty} \frac{W_n(\mathbf{m}_1, \mathbf{m}_2; L^D)}{n!} t^n =
\prod_{l=1}^D I_{|m_{1,l} - m_{2,l}|}(2t).$$ -/
theorem hasSum_latticeWalkCount_mul_pow_div_factorial (D : ℕ) (t : ℂ) (m₁ m₂ : Fin D → ℤ) :
    HasSum (fun n : ℕ ↦ (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ))
      (∏ l : Fin D, Complex.besselI (Int.natAbs (m₁ l - m₂ l)) (2 * t)) := by
  have hboth : ∀ (D : ℕ) (m₁ m₂ : Fin D → ℤ),
      HasSum (fun n : ℕ ↦ (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ))
        (∏ l : Fin D, Complex.besselI (Int.natAbs (m₁ l - m₂ l)) (2 * t)) ∧
      Summable (fun n : ℕ ↦ ‖(latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ)‖) := by
    intro D; induction D with
    | zero =>
      intro m₁ m₂; obtain rfl : m₁ = m₂ := funext fun i ↦ Fin.elim0 i
      have hfn : (fun n : ℕ ↦ (latticeWalkCount 0 n m₁ m₁ : ℂ) * t ^ n / (n.factorial : ℂ)) =
          fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
        ext n; rcases n with _ | n
        · rw [latticeWalkCount_zero, ite_eq_left rfl]; simp
        · rw [latticeWalkCount_mul_pow_div_factorial_eq_sum]
          have hemp : fixedSumPi 0 (n + 1) = ∅ := by ext a; simp [mem_fixedSumPi_iff]
          simp [hemp]
      have hfn_norm : (fun n : ℕ ↦ ‖(latticeWalkCount 0 n m₁ m₁ : ℂ) * t ^ n / (n.factorial : ℂ)‖) =
          fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
        ext n; rw [congrFun hfn n]; split_ifs <;> simp
      rw [hfn, hfn_norm, Fin.prod_univ_zero]
      exact ⟨hasSum_ite_eq 0 1, (hasSum_ite_eq 0 1).summable⟩
    | succ D ih =>
      intro m₁ m₂; obtain ⟨hfTail_sum, hfTail_norm⟩ := ih (Fin.tail m₁) (Fin.tail m₂)
      have hconv :
          (fun n : ℕ ↦ (latticeWalkCount (D + 1) n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ)) =
            fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
              ((latticeWalkCount 1 kl.1 (fun _ ↦ m₁ 0) (fun _ ↦ m₂ 0) : ℂ) *
                t ^ kl.1 / (kl.1.factorial : ℂ)) *
              ((latticeWalkCount D kl.2 (Fin.tail m₁) (Fin.tail m₂) : ℂ) *
                t ^ kl.2 / (kl.2.factorial : ℂ)) :=
        funext fun n ↦ latticeWalkCount_succ_term_eq_antidiagonal D n t m₁ m₂
      rw [Fin.prod_univ_succ, hconv]
      convert hasSum_antidiagonal_mul
        (f := fun k ↦ (latticeWalkCount 1 k (fun _ ↦ m₁ 0) (fun _ ↦ m₂ 0) : ℂ) *
          t ^ k / (k.factorial : ℂ))
        (g := fun k ↦ (latticeWalkCount D k (Fin.tail m₁) (Fin.tail m₂) : ℂ) *
          t ^ k / (k.factorial : ℂ))
        (hasSum_latticeWalkCount_one_mul_pow_div_factorial t (m₁ 0) (m₂ 0)) hfTail_sum
        (summable_norm_latticeWalkCount_one_mul_pow_div_factorial t (m₁ 0) (m₂ 0))
        hfTail_norm using 2
      · rfl
      · exact funext fun n ↦ congrArg norm (congrFun hconv n)
  exact (hboth D m₁ m₂).1

/-- `tsum` form of Proposition 6.5 (`\ref{walkgenerating}`). -/
theorem tsum_latticeWalkCount_mul_pow_div_factorial (D : ℕ) (t : ℂ) (m₁ m₂ : Fin D → ℤ) :
    (∑' n : ℕ, (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ)) =
      ∏ l : Fin D, Complex.besselI (Int.natAbs (m₁ l - m₂ l)) (2 * t) :=
  (hasSum_latticeWalkCount_mul_pow_div_factorial D t m₁ m₂).tsum_eq

/-- Heat kernel matrix entry $e^{-2Dt} (e^{t A_{L^D}})_{\mathbf{m}_1, \mathbf{m}_2}$ on the
`D`-dimensional grid lattice $L^D$. -/
@[expose] noncomputable def latticeHeatKernel (D : ℕ) (t : ℂ) (m₁ m₂ : Fin D → ℤ) : ℂ :=
  Complex.exp (-2 * (D : ℂ) * t) *
    ∑' n : ℕ, (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ)

/-- **Proposition 6.4**: closed-form heat kernel on the `D`-dimensional grid lattice $L^D$,
$$\left(e^{-t \Delta_{L^D}}\right)_{\mathbf{m}_1, \mathbf{m}_2} =
e^{-2Dt} \prod_{l=1}^D I_{|m_{1,l} - m_{2,l}|}(2t).$$ -/
theorem latticeHeatKernel_eq_exp_mul_prod_besselI (D : ℕ) (t : ℂ) (m₁ m₂ : Fin D → ℤ) :
    latticeHeatKernel D t m₁ m₂ =
      Complex.exp (-2 * (D : ℂ) * t) *
        ∏ l : Fin D, Complex.besselI (Int.natAbs (m₁ l - m₂ l)) (2 * t) := by
  rw [latticeHeatKernel, tsum_latticeWalkCount_mul_pow_div_factorial]

/-- **Corollary 6.4**: walk counting formula on the `D`-dimensional grid lattice $L^D$ for
$d = \sum_{l=1}^D |m_{1,l} - m_{2,l}|$ and $k \in \mathbb{N}$:
$$W_{d + 2k}(\mathbf{m}_1, \mathbf{m}_2; L^D) = \sum_{c_1 + \dots + c_D = k}
\frac{(d + 2k)!}{\prod_{l=1}^D c_l! (c_l + |m_{1,l} - m_{2,l}|)!}.$$ -/
theorem latticeWalkCount_dist_add_two_mul (D : ℕ) (m₁ m₂ : Fin D → ℤ) (k : ℕ) :
    let d := ∑ l : Fin D, Int.natAbs (m₁ l - m₂ l)
    latticeWalkCount D (d + 2 * k) m₁ m₂ =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin D ↦ Finset.range (k + 1)).filter
          (fun c ↦ ∑ l : Fin D, c l = k),
        (d + 2 * k).factorial /
          ∏ l : Fin D, ((c l).factorial * (c l + Int.natAbs (m₁ l - m₂ l)).factorial) := by
  classical
  dsimp only
  set d := ∑ l : Fin D, Int.natAbs (m₁ l - m₂ l)
  let δ : Fin D → ℕ := fun l ↦ Int.natAbs (m₁ l - m₂ l)
  change latticeWalkCount D (d + 2 * k) m₁ m₂ =
    ∑ c ∈ fixedSumPi D k, (d + 2 * k).factorial /
      ∏ l : Fin D, ((c l).factorial * (c l + δ l).factorial)
  rw [latticeWalkCount_eq_sum_multinomial]
  let P : (Fin D → ℕ) → Prop := fun a ↦ ∀ l : Fin D, δ l ≤ a l ∧ (a l - δ l) % 2 = 0
  rw [← Finset.sum_subset (Finset.filter_subset P (fixedSumPi D (d + 2 * k)))]
  · refine Finset.sum_nbij' (fun a l ↦ (a l - δ l) / 2) (fun c l ↦ δ l + 2 * c l) ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_filter, mem_fixedSumPi_iff] at ha; rw [mem_fixedSumPi_iff]
      have h2 : 2 * ∑ l : Fin D, (a l - δ l) / 2 = ∑ l : Fin D, (a l - δ l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by have := (ha.2 l).2; omega
      have hsum_sub : (∑ l : Fin D, (a l - δ l)) + d = ∑ l : Fin D, a l := by
        dsimp [d, δ]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (ha.2 l).1
      omega
    · intro c hc; rw [mem_fixedSumPi_iff] at hc; rw [Finset.mem_filter, mem_fixedSumPi_iff]
      exact ⟨by dsimp [d, δ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc],
        fun l ↦ by dsimp only; exact ⟨by omega, by omega⟩⟩
    · intro a ha; rw [Finset.mem_filter] at ha; ext l; dsimp only; have := ha.2 l; omega
    · intro c _; ext l; dsimp only; omega
    · intro a ha; rw [Finset.mem_filter] at ha
      have hprod1 :
          (∏ l : Fin D, latticeWalkCount 1 (a l) (fun _ ↦ m₁ l) (fun _ ↦ m₂ l)) =
            ∏ l : Fin D, (a l).choose ((a l - δ l) / 2) :=
        Finset.prod_congr rfl fun l _ ↦ by rw [latticeWalkCount_one, ite_eq_left (ha.2 l)]
      have hprod_id :
          (∏ l : Fin D, (a l).factorial) =
            (∏ l : Fin D, (a l).choose ((a l - δ l) / 2)) *
              ∏ l : Fin D, (((a l - δ l) / 2).factorial * ((a l - δ l) / 2 + δ l).factorial) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
        have := ha.2 l
        have hch := Nat.choose_mul_factorial_mul_factorial (show (a l - δ l) / 2 ≤ a l by omega)
        rw [show a l - (a l - δ l) / 2 = (a l - δ l) / 2 + δ l by omega] at hch
        rw [← mul_assoc]; exact hch.symm
      have hdvd_a : (∏ l : Fin D, (a l).factorial) ∣ (d + 2 * k).factorial :=
        mem_fixedSumPi_iff.mp ha.1 ▸ prod_factorial_dvd_factorial_sum a
      have hdvd_c :
          (∏ l : Fin D, (((a l - δ l) / 2).factorial * ((a l - δ l) / 2 + δ l).factorial)) ∣
            (d + 2 * k).factorial :=
        dvd_trans ⟨∏ l : Fin D, (a l).choose ((a l - δ l) / 2), by rw [hprod_id, mul_comm]⟩ hdvd_a
      have hpos :
          0 < ∏ l : Fin D, (((a l - δ l) / 2).factorial * ((a l - δ l) / 2 + δ l).factorial) :=
        Finset.prod_pos fun _ _ ↦ Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      rw [hprod1]
      exact Nat.eq_of_mul_eq_mul_right hpos
        (by rw [mul_assoc, ← hprod_id, Nat.div_mul_cancel hdvd_a, Nat.div_mul_cancel hdvd_c])
  · intro a ha hnotP
    obtain ⟨l, hl⟩ : ∃ l : Fin D, ¬(δ l ≤ a l ∧ (a l - δ l) % 2 = 0) := by
      by_contra hall; push Not at hall; exact hnotP (Finset.mem_filter.mpr ⟨ha, hall⟩)
    rw [Finset.prod_eq_zero (f := fun j ↦ latticeWalkCount 1 (a j) (fun _ ↦ m₁ j) (fun _ ↦ m₂ j))
      (Finset.mem_univ l) (by rw [latticeWalkCount_one, ite_eq_right hl]), mul_zero]

end CartesianProductAndLattices

end Papers.arxiv_2406_17505

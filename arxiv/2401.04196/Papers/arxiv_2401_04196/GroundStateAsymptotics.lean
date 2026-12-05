module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2401_04196.SpectralSuperconvergence

import PaperLib.Analysis.Matrix.IsolatedSpectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Imaginary-Time Ground-State Asymptotics and All-Time Relative Error Bounds

Continuous imaginary-time ground-state convergence, infinite-time ($k \in \mathbb{N}$) relative
imaginary-part boundedness and superconvergence, and long-time discrete absolute and relative
Rayleigh-quotient ground-state energy bounds for symmetric-conjugate splitting methods
(`arXiv:2401.04196v1`), proved without assuming global spectrum simplicity (`Function.Injective`
eigenvalues) beyond strict dominance of the ground-state eigenvalue $E_{j_0}$.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exactRealMatOp_mulVec_eq_sum_eigenvectorBasis`, `exactRealMatOp_mulVec_dominant_decomp`,
  `rayleighQuotient_eigenvectorBasis`, `norm_normalized_exactRealMatOp_sub_groundState_le`,
  `tendsto_normalized_exactRealMatOp_groundState`,
  `tendsto_rayleighQuotient_exactRealMatOp_groundState`.
- `vecRePart`, `SplittingScheme.matStepOp_pow_mulVec_ne_zero_and_relImPart_le_one`,
  `SplittingScheme.exists_allTime_relImPart_bound`,
  `SplittingScheme.exists_allTime_relImPart_superconvergence_of_even`,
  `SplittingScheme.exists_longTime_rayleighQuotient_groundState_bound`,
  `SplittingScheme.exists_longTime_relRayleighQuotient_groundState_bound`.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`): Section 3 Conclusion (iii) (lines 739–748) and
  Section 4 ground-state asymptotics and discrete Rayleigh-quotient error formulas (lines 781–820,
  892–912).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology BigOperators
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

private abbrev symmHerm {n : Type*} {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A + B).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)

/-! ### 1. Continuous Imaginary-Time Ground-State Asymptotics and Rayleigh Quotient -/

section ContinuousGroundState

private lemma transpose_eigenvectorUnitary_mulVec_apply {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (u : EuclideanSpace ℝ n) (m : n) :
    (((hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *ᵥ u.ofLp) m =
      @inner ℝ _ _ (hM.eigenvectorBasis m) u := by
  simp [Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply,
    PiLp.inner_apply, mul_comm]

private lemma exp_smul_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ) (d : n → ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) = Matrix.diagonal (fun m ↦ Real.exp (t * d m)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  have hsmul : t • Matrix.diagonal d = Matrix.diagonal (fun m ↦ t * d m) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsmul, Matrix.exp_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [Pi.exp_def, Real.exp_eq_exp_ℝ]
  · simp [hij]

private lemma exists_pos_eigenvalue_gap_of_dom {n : Type*} [Finite n] (eig : n → ℝ) {j₀ : n}
    (hdom : ∀ m : n, m ≠ j₀ → eig m < eig j₀) :
    ∃ gap > 0, ∀ m : n, m ≠ j₀ → gap ≤ eig j₀ - eig m := by
  classical
  cases nonempty_fintype n
  by_cases hne : (Finset.univ.erase j₀).Nonempty
  · exact ⟨(Finset.univ.erase j₀).inf' hne (fun m ↦ eig j₀ - eig m),
      (Finset.lt_inf'_iff _).mpr fun m hm ↦ sub_pos.mpr (hdom m (Finset.ne_of_mem_erase hm)),
      fun m hm ↦ Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)⟩
  · exact ⟨1, zero_lt_one, fun m hm ↦
      False.elim (hne ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩⟩)⟩

/-- Spectral eigenbasis expansion $u(T) = \sum_m \langle v_m, u_0 \rangle e^{T E_m} v_m$ of the
exact real matrix evolution $\exp(T (A + B)) u_0$ for real symmetric matrices $A, B$. -/
theorem exactRealMatOp_mulVec_eq_sum_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (T : ℝ) (u₀ : EuclideanSpace ℝ n) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    WithLp.toLp 2 (exactRealMatOp A B T *ᵥ u₀.ofLp) =
      ∑ m : n, (@inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ *
        Real.exp (T * hAB.eigenvalues m)) • hAB.eigenvectorBasis m := by
  dsimp only; let hAB := symmHerm hA hB; let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
  have hspec := exactRealMatOp_pow_eq_spectral hA hB T 1; dsimp only at hspec
  rw [pow_one, Nat.cast_one, one_mul, exp_smul_diagonal_real] at hspec
  have hdiag : Matrix.diagonal (fun m ↦ Real.exp (T * hAB.eigenvalues m)) *ᵥ (U₀ᵀ *ᵥ u₀.ofLp) =
      fun m ↦ Real.exp (T * hAB.eigenvalues m) * @inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ :=
    funext fun m ↦ by rw [Matrix.mulVec_diagonal, transpose_eigenvectorUnitary_mulVec_apply]
  ext i
  rw [PiLp.toLp_apply, hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdiag]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dominant ground-state factorization isolating the $j_0$-th eigenmode when
$\langle v_{j_0}, u_0 \rangle \ne 0$. -/
theorem exactRealMatOp_mulVec_dominant_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n} {u₀ : EuclideanSpace ℝ n}
    (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0) (T : ℝ) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    WithLp.toLp 2 (exactRealMatOp A B T *ᵥ u₀.ofLp) =
      (@inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ * Real.exp (T * hAB.eigenvalues j₀)) •
        (hAB.eigenvectorBasis j₀ + ∑ m ∈ Finset.univ.erase j₀,
          ((@inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ /
              @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀) *
            Real.exp (-T * (hAB.eigenvalues j₀ - hAB.eigenvalues m))) •
              hAB.eigenvectorBasis m) := by
  dsimp only; let hAB := symmHerm hA hB
  rw [exactRealMatOp_mulVec_eq_sum_eigenvectorBasis hA hB T u₀,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), smul_add, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul]; congr 1
  have hexp : Real.exp (T * hAB.eigenvalues j₀) *
      Real.exp (-T * (hAB.eigenvalues j₀ - hAB.eigenvalues m)) =
      Real.exp (T * hAB.eigenvalues m) := by rw [← Real.exp_add]; congr 1; ring
  rw [mul_mul_mul_comm, mul_div_cancel₀ _ hc₀, hexp]

/-- Each normalized eigenvector $v_{j_0}$ of $A + B$ satisfies both the quadratic-form identity
$v_{j_0}^{\mathsf{T}} (A + B) v_{j_0} = E_{j_0}$ and the `Matrix.rayleighQuotient` identity. -/
theorem rayleighQuotient_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (j₀ : n) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    (hAB.eigenvectorBasis j₀).ofLp ⬝ᵥ ((A + B) *ᵥ (hAB.eigenvectorBasis j₀).ofLp) =
        hAB.eigenvalues j₀ ∧
      Matrix.rayleighQuotient (A + B) (hAB.eigenvectorBasis j₀).ofLp = hAB.eigenvalues j₀ := by
  dsimp only; let hAB := symmHerm hA hB; set v := hAB.eigenvectorBasis j₀
  have hdot_self : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    calc v.ofLp ⬝ᵥ v.ofLp = @inner ℝ _ _ v v := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
       _ = 1 := by rw [real_inner_self_eq_norm_sq, hAB.eigenvectorBasis.orthonormal.1 j₀, one_pow]
  have hquad : v.ofLp ⬝ᵥ ((A + B) *ᵥ v.ofLp) = hAB.eigenvalues j₀ := by
    rw [hAB.mulVec_eigenvectorBasis j₀, dotProduct_smul, hdot_self, smul_eq_mul, mul_one]
  exact ⟨hquad, by rw [Matrix.rayleighQuotient_def, hquad, hdot_self, div_one]⟩

/-- Quantitative exponential convergence bound for the normalized imaginary-time trajectory
$\|u(T)\|^{-1} u(T)$ toward $\pm v_{j_0}$ under a lower bound $\Delta \le E_{j_0} - E_m$ ($m \ne
j_0$). -/
theorem norm_normalized_exactRealMatOp_sub_groundState_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n} {gap : ℝ}
    (hgap : ∀ m : n, m ≠ j₀ → gap ≤
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀ -
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m)
    {u₀ : EuclideanSpace ℝ n}
    (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    let uT : EuclideanSpace ℝ n := WithLp.toLp 2 (exactRealMatOp A B T *ᵥ u₀.ofLp)
    let sgn : ℝ := if 0 < @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ then 1 else -1
    uT ≠ 0 ∧ ‖(‖uT‖⁻¹) • uT - sgn • hAB.eigenvectorBasis j₀‖ ≤
      2 * (∑ m ∈ Finset.univ.erase j₀,
        |@inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ /
          @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀|) * Real.exp (-gap * T) := by
  dsimp only; let hAB := symmHerm hA hB
  set e := hAB.eigenvectorBasis j₀; set c₀ := @inner ℝ _ _ e u₀
  set α := c₀ * Real.exp (T * hAB.eigenvalues j₀)
  set r : EuclideanSpace ℝ n := ∑ m ∈ Finset.univ.erase j₀,
    ((@inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ / c₀) *
      Real.exp (-T * (hAB.eigenvalues j₀ - hAB.eigenvalues m))) • hAB.eigenvectorBasis m
  set uT : EuclideanSpace ℝ n := WithLp.toLp 2 (exactRealMatOp A B T *ᵥ u₀.ofLp)
  set sgn : ℝ := if 0 < c₀ then 1 else -1
  have huT_eq : uT = α • (e + r) := exactRealMatOp_mulVec_dominant_decomp hA hB hc₀ T
  have he_norm : ‖e‖ = 1 := hAB.eigenvectorBasis.orthonormal.1 j₀
  have horth : @inner ℝ _ _ e r = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun m hm ↦ by
      rw [inner_smul_right,
        hAB.eigenvectorBasis.orthonormal.2 (Finset.ne_of_mem_erase hm).symm, mul_zero]
  have hpyth : ‖e + r‖ ^ 2 = 1 + ‖r‖ ^ 2 := by
    have hsq := norm_add_sq_real e r; rw [he_norm, horth] at hsq; linarith
  have her_ge_one : 1 ≤ ‖e + r‖ := by nlinarith [norm_nonneg (e + r), sq_nonneg ‖r‖]
  have her_pos : 0 < ‖e + r‖ := lt_of_lt_of_le zero_lt_one her_ge_one
  have her_le : ‖e + r‖ ≤ 1 + ‖r‖ := by simpa [he_norm] using norm_add_le e r
  have huT_ne : uT ≠ 0 := by
    rw [huT_eq]; exact smul_ne_zero (mul_ne_zero hc₀ (Real.exp_pos _).ne') (norm_pos_iff.mp her_pos)
  refine ⟨huT_ne, ?_⟩
  have hsgn_mul : |α|⁻¹ * α = sgn := by
    dsimp [α, sgn]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    split_ifs with hpos
    · rw [abs_of_pos hpos, inv_mul_cancel₀ (mul_ne_zero hpos.ne' (Real.exp_pos _).ne')]
    · have hneg : c₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc₀
      rw [abs_of_neg hneg]
      have hne : c₀ * Real.exp (T * hAB.eigenvalues j₀) ≠ 0 :=
        mul_ne_zero hneg.ne (Real.exp_pos _).ne'
      field_simp [hne]
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hnorm_uT : ‖uT‖⁻¹ • uT = sgn • (‖e + r‖⁻¹ • (e + r)) := by
    rw [huT_eq, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
    congr 1; rw [← hsgn_mul]; ring
  have hdiff_le : ‖(‖uT‖⁻¹) • uT - sgn • e‖ ≤ 2 * ‖r‖ := by
    rw [hnorm_uT, ← smul_sub, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul,
      show ‖e + r‖⁻¹ • (e + r) - e = (‖e + r‖⁻¹ - 1) • (e + r) + r by
        rw [sub_smul, one_smul, sub_add, sub_right_inj, add_sub_cancel_right]]
    have h1 : ‖(‖e + r‖⁻¹ - 1) • (e + r)‖ = ‖e + r‖ - 1 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ her_ge_one))]
      calc -(‖e + r‖⁻¹ - 1) * ‖e + r‖ = ‖e + r‖ - ‖e + r‖⁻¹ * ‖e + r‖ := by ring
        _ = ‖e + r‖ - 1 := by rw [inv_mul_cancel₀ her_pos.ne']
    linarith [norm_add_le ((‖e + r‖⁻¹ - 1) • (e + r)) r, h1, her_le]
  have hr_le : ‖r‖ ≤ (∑ m ∈ Finset.univ.erase j₀,
      |@inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ / c₀|) * Real.exp (-gap * T) := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [norm_smul, hAB.eigenvectorBasis.orthonormal.1 m, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [hgap m (Finset.ne_of_mem_erase hm)]
  linarith [mul_le_mul_of_nonneg_left hr_le zero_le_two]

/-- As $T \to \infty$, the normalized exact imaginary-time solution $\|u(T)\|^{-1} u(T)$ converges
to $\mathrm{sgn}(\langle v_{j_0}, u_0 \rangle) v_{j_0}$ whenever $E_{j_0}$ is strictly dominant and
$\langle v_{j_0}, u_0 \rangle \ne 0$. -/
theorem tendsto_normalized_exactRealMatOp_groundState {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n}
    (hdom : ∀ m : n, m ≠ j₀ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m <
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀)
    {u₀ : EuclideanSpace ℝ n}
    (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    let sgn : ℝ := if 0 < @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ then 1 else -1
    Tendsto (fun T : ℝ ↦
      let uT : EuclideanSpace ℝ n := WithLp.toLp 2 (exactRealMatOp A B T *ᵥ u₀.ofLp)
      (‖uT‖⁻¹) • uT) atTop (𝓝 (sgn • hAB.eigenvectorBasis j₀)) := by
  dsimp only; let hAB := symmHerm hA hB
  obtain ⟨gap, hgap_pos, hgap⟩ := exists_pos_eigenvalue_gap_of_dom hAB.eigenvalues hdom
  set K : ℝ := 2 * ∑ m ∈ Finset.univ.erase j₀,
    |@inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ / @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp_zero : Tendsto (fun T : ℝ ↦ K * Real.exp (-gap * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap_pos) tendsto_id)).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_zero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (norm_normalized_exactRealMatOp_sub_groundState_le hA hB hgap hc₀ hT).2

/-- As $T \to \infty$, the Rayleigh quotient of the exact imaginary-time solution
$\exp(T (A + B)) u_0$ converges to the dominant ground-state eigenvalue $E_{j_0}$. -/
theorem tendsto_rayleighQuotient_exactRealMatOp_groundState {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n}
    (hdom : ∀ m : n, m ≠ j₀ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m <
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀)
    {u₀ : EuclideanSpace ℝ n}
    (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    Tendsto (fun T : ℝ ↦ Matrix.rayleighQuotient (A + B) (exactRealMatOp A B T *ᵥ u₀.ofLp))
      atTop (𝓝 (hAB.eigenvalues j₀)) := by
  dsimp only; let hAB := symmHerm hA hB
  set sgn : ℝ := if 0 < @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ then 1 else -1
  set vStar : EuclideanSpace ℝ n := sgn • hAB.eigenvectorBasis j₀
  obtain ⟨_, _, hgap⟩ := exists_pos_eigenvalue_gap_of_dom hAB.eigenvalues hdom
  have hlin_cont : Continuous (fun w : EuclideanSpace ℝ n ↦
      @inner ℝ _ _ ((A + B).toEuclideanLin w) w) :=
    (LinearMap.continuous_of_finiteDimensional (A + B).toEuclideanLin).inner continuous_id
  have hvStar_norm : ‖vStar‖ = 1 := by
    dsimp [vStar, sgn]
    rw [norm_smul, hAB.eigenvectorBasis.orthonormal.1 j₀, mul_one, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hvStar_val : @inner ℝ _ _ ((A + B).toEuclideanLin vStar) vStar = hAB.eigenvalues j₀ := by
    rw [← Matrix.rayleighQuotient_eq_inner_of_norm_eq_one (A + B) hvStar_norm,
      WithLp.ofLp_smul, Matrix.rayleighQuotient_smul (A + B) hsgn_ne,
      (rayleighQuotient_eigenvectorBasis hA hB j₀).2]
  refine (hvStar_val ▸ (hlin_cont.tendsto vStar).comp
    (tendsto_normalized_exactRealMatOp_groundState hA hB hdom hc₀)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  set uT : EuclideanSpace ℝ n := WithLp.toLp 2 (exactRealMatOp A B T *ᵥ u₀.ofLp)
  have huT_ne : uT ≠ 0 := (norm_normalized_exactRealMatOp_sub_groundState_le hA hB hgap hc₀ hT).1
  have hunit : ‖(‖uT‖⁻¹) • uT‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr huT_ne)]
  change @inner ℝ _ _ ((A + B).toEuclideanLin ((‖uT‖⁻¹) • uT)) ((‖uT‖⁻¹) • uT) =
    Matrix.rayleighQuotient (A + B) uT.ofLp
  rw [← Matrix.rayleighQuotient_eq_inner_of_norm_eq_one (A + B) hunit, WithLp.ofLp_smul,
    Matrix.rayleighQuotient_smul (A + B) (inv_ne_zero (norm_ne_zero_iff.mpr huT_ne))]

end ContinuousGroundState

/-! ### 2. Infinite-Time Relative Imaginary-Part & Ground-State Energy Boundedness -/

section AllTimeBounds

/-- Euclidean vector of entrywise real parts of a complex vector $v : n \to \mathbb{C}$. -/
def vecRePart {n : Type*} (v : n → ℂ) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (v i).re)

lemma vecRePart_def {n : Type*} (v : n → ℂ) :
    vecRePart v = WithLp.toLp 2 (fun i ↦ (v i).re) := by rfl

@[simp, grind =] lemma vecRePart_apply {n : Type*} (v : n → ℂ) (i : n) :
    (vecRePart v).ofLp i = (v i).re := by rfl

private lemma norm_toLp_ofReal {n : Type*} [Fintype n] (w : n → ℝ) :
    ‖WithLp.toLp 2 (fun m ↦ (w m : ℂ))‖ = ‖WithLp.toLp 2 w‖ := by
  have hsq : ∑ m : n, ‖(w m : ℂ)‖ ^ 2 = ∑ m : n, ‖w m‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [Complex.norm_real]
  simpa only [PiLp.norm_eq_of_L2, PiLp.toLp_apply] using congr_arg Real.sqrt hsq

private lemma norm_sq_eq_vecRePart_add_vecImPart {n : Type*} [Fintype n] (v : n → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ‖vecRePart v‖ ^ 2 + ‖vecImPart v‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, vecRePart_apply, vecImPart_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_vecRePart_le {n : Type*} [Fintype n] (v : n → ℂ) :
    ‖vecRePart v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  nlinarith [norm_sq_eq_vecRePart_add_vecImPart v, norm_nonneg (WithLp.toLp 2 v),
    norm_nonneg (vecRePart v), sq_nonneg ‖vecImPart v‖]

private lemma norm_vecImPart_le' {n : Type*} [Fintype n] (v : n → ℂ) :
    ‖vecImPart v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  nlinarith [norm_sq_eq_vecRePart_add_vecImPart v, norm_nonneg (WithLp.toLp 2 v),
    norm_nonneg (vecImPart v), sq_nonneg ‖vecRePart v‖]

private lemma norm_real_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (w : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 w‖ := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_toLp] using
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M) (WithLp.toLp 2 w)

private lemma norm_complex_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (w : n → ℂ) :
    ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 w‖ := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_toLp] using
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) (WithLp.toLp 2 w)

private lemma vecRePart_real_smul {n : Type*} (s : ℝ) (w : n → ℂ) :
    vecRePart ((s : ℂ) • w) = s • vecRePart w := by ext i; simp

private lemma vecImPart_real_smul {n : Type*} (s : ℝ) (w : n → ℂ) :
    vecImPart ((s : ℂ) • w) = s • vecImPart w := by ext i; simp

private lemma isHermitian_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal).IsHermitian := by ext i j; simp [← hM.apply j i]

private lemma map_ofReal_exp {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    (NormedSpace.exp X).map Complex.ofReal = NormedSpace.exp (X.map Complex.ofReal) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hcont : Continuous (RingHom.mapMatrix (m := n) Complex.ofRealHom) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  exact NormedSpace.map_exp (RingHom.mapMatrix (m := n) Complex.ofRealHom) hcont X

private lemma norm_map_ofReal_le {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    ‖X.map Complex.ofReal‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x ↦ ?_
  have hre : vecRePart ((X.map Complex.ofReal) *ᵥ x.ofLp) =
      WithLp.toLp 2 (X *ᵥ (vecRePart x.ofLp).ofLp) := by
    ext i; simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have him : vecImPart ((X.map Complex.ofReal) *ᵥ x.ofLp) =
      WithLp.toLp 2 (X *ᵥ (vecImPart x.ofLp).ofLp) := by
    ext i; simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  have h1 : ‖vecRePart ((X.map Complex.ofReal) *ᵥ x.ofLp)‖ ≤ ‖X‖ * ‖vecRePart x.ofLp‖ := by
    simpa only [hre, WithLp.toLp_ofLp] using norm_real_mulVec_le X (vecRePart x.ofLp).ofLp
  have h2 : ‖vecImPart ((X.map Complex.ofReal) *ᵥ x.ofLp)‖ ≤ ‖X‖ * ‖vecImPart x.ofLp‖ := by
    simpa only [him, WithLp.toLp_ofLp] using norm_real_mulVec_le X (vecImPart x.ofLp).ofLp
  have hsq1 : ‖vecRePart ((X.map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖X‖ ^ 2 * ‖vecRePart x.ofLp‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ‖vecImPart ((X.map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖X‖ ^ 2 * ‖vecImPart x.ofLp‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [← WithLp.toLp_ofLp (p := 2) x, Matrix.toEuclideanCLM_toLp]
  have hsq : ‖WithLp.toLp 2 ((X.map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2 ≤
      (‖X‖ * ‖WithLp.toLp 2 x.ofLp‖) ^ 2 := by
    rw [norm_sq_eq_vecRePart_add_vecImPart, mul_pow, norm_sq_eq_vecRePart_add_vecImPart x.ofLp,
      mul_add]
    exact add_le_add hsq1 hsq2
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg X) (norm_nonneg _))

private lemma norm_unitary_le_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma exp_unitary_conj {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (D : Matrix n n 𝕜) :
    NormedSpace.exp (U * D * Uᴴ) = U * NormedSpace.exp D * Uᴴ := by
  let u : (Matrix n n 𝕜)ˣ :=
    ⟨U, Uᴴ, Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩
  exact Matrix.exp_units_conj u D

private lemma eigenvalues_map_ofReal_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (isHermitian_map_ofReal hM).eigenvalues =
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues := by
  let hMR := Matrix.isHermitian_iff_isSymm.mpr hM
  let hMC := isHermitian_map_ofReal hM
  have hchar : (M.map Complex.ofReal).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (hMR.eigenvalues i : ℂ)) := by
    have hmap : M.map Complex.ofReal = Matrix.map M (Complex.ofRealHom : ℝ →+* ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, hMR.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp
  have hrootsC : (M.map Complex.ofReal).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hMR.eigenvalues) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmult : ((M.map Complex.ofReal).charpoly.roots.map RCLike.re) =
      (M.charpoly.roots.map RCLike.re) := by
    rw [hrootsC, hMR.roots_charpoly_eq_eigenvalues]; simp [Multiset.map_map]
  have heig0 : hMC.eigenvalues₀ = hMR.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hMC.sort_roots_charpoly_eq_eigenvalues₀,
      ← hMR.sort_roots_charpoly_eq_eigenvalues₀, hmult]
  ext j
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.apply_symm_apply j, hMC.eigenvalues_apply_equivOfCardEq,
    hMR.eigenvalues_apply_equivOfCardEq, heig0]

private lemma abs_eigenvalues_sub_le_norm {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (j : n) :
    |hX.eigenvalues j - hY.eigenvalues j| ≤ ‖X - Y‖ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.apply_symm_apply j, hX.eigenvalues_apply_equivOfCardEq,
    hY.eigenvalues_apply_equivOfCardEq]
  exact hX.abs_eigenvalues₀_sub_le_norm hY (e.symm j)

private lemma eigenvalues_eq_of_eq_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) {Y : Matrix n n ℝ} (hY : Y.IsSymm)
    (hXY : X = Y.map Complex.ofReal) :
    hX.eigenvalues = (Matrix.isHermitian_iff_isSymm.mpr hY).eigenvalues := by
  have heq : hX.eigenvalues = (isHermitian_map_ofReal hY).eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, hXY]
  exact heq.trans (eigenvalues_map_ofReal_eq hY)

private def ofRealMatAlgHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →ₐ[ℝ] Matrix n n ℂ :=
  { RingHom.mapMatrix Complex.ofRealHom with
    commutes' := fun r ↦ by
      ext i j
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [RingHom.mapMatrix_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      · simp [RingHom.mapMatrix_apply, hij] }

private noncomputable def unitaryDiagAlgHom {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) : (n → ℝ) →ₐ[ℝ] Matrix n n ℂ where
  toFun f := V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ
  map_one' := by
    have hd1 : (Matrix.diagonal (1 : n → ℝ)).map Complex.ofReal = 1 := by
      ext a b; by_cases hab : a = b; · subst hab; simp
      · simp [hab]
    rw [hd1, mul_one, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV]
  map_mul' f g := by
    have hdm : (Matrix.diagonal (f * g)).map Complex.ofReal =
        (Matrix.diagonal f).map Complex.ofReal * (Matrix.diagonal g).map Complex.ofReal := by
      ext a b
      simp only [Matrix.map_apply, Pi.mul_apply, Matrix.diagonal_apply, Matrix.mul_apply]
      by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a]
        · simp [Complex.ofReal_mul]
        · intro c _ hca; simp [Ne.symm hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hab, ↓reduceIte, Complex.ofReal_zero]; symm
        exact Finset.sum_eq_zero fun c _ ↦ by
          by_cases hac : a = c; · subst hac; simp [hab]
          · simp [hac]
    have hVV : Vᴴ * V = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hV
    rw [hdm]
    calc V * ((Matrix.diagonal f).map Complex.ofReal * (Matrix.diagonal g).map Complex.ofReal) * Vᴴ
        = V * (Matrix.diagonal f).map Complex.ofReal * (Vᴴ * V) *
            (Matrix.diagonal g).map Complex.ofReal * Vᴴ := by rw [hVV, mul_one]; simp [mul_assoc]
      _ = (V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ) *
            (V * (Matrix.diagonal g).map Complex.ofReal * Vᴴ) := by simp [mul_assoc]
  map_zero' := by
    have hd0 : (Matrix.diagonal (0 : n → ℝ)).map Complex.ofReal = 0 := by ext a b; simp
    rw [hd0, mul_zero, zero_mul]
  map_add' f g := by
    have hda : (Matrix.diagonal (f + g)).map Complex.ofReal =
        (Matrix.diagonal f).map Complex.ofReal + (Matrix.diagonal g).map Complex.ofReal := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hda, mul_add, add_mul]
  commutes' r := by
    have hdr : (Matrix.diagonal (algebraMap ℝ (n → ℝ) r)).map Complex.ofReal =
        algebraMap ℝ (Matrix n n ℂ) r := by
      ext a b; simp only [Matrix.map_apply, Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      · simp [hab]
    rw [hdr, (Algebra.commutes r V).symm, mul_assoc, ← Matrix.star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hV, mul_one]

private lemma norm_unitaryDiagAlgHom_le {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) {f : n → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ m : n, |f m| ≤ B) : ‖unitaryDiagAlgHom hV f‖ ≤ B := by
  change ‖V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ‖ ≤ B
  have hdiag : ‖(Matrix.diagonal f).map Complex.ofReal‖ ≤ B := by
    rw [show (Matrix.diagonal f).map Complex.ofReal = Matrix.diagonal (fun m ↦ (f m : ℂ)) by
      ext a b; by_cases hab : a = b <;> simp [hab], Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hB).mpr fun m ↦ by simpa [Real.norm_eq_abs] using hf m
  have hVn : ‖V‖ ≤ 1 := norm_unitary_le_one hV
  have hVhn : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hVn
  calc ‖V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ‖
      ≤ ‖V * (Matrix.diagonal f).map Complex.ofReal‖ * ‖Vᴴ‖ := norm_mul_le _ _
    _ ≤ (‖V‖ * ‖(Matrix.diagonal f).map Complex.ofReal‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hVhn (norm_nonneg _) (by positivity)
    _ ≤ (1 * B) * 1 := mul_le_mul_of_nonneg_right (mul_le_mul hVn hdiag (norm_nonneg _) zero_le_one)
        zero_le_one
    _ = B := by ring

private lemma exp_real_smul_unitaryDiagAlgHom {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) (t : ℝ) (f : n → ℝ) :
    NormedSpace.exp ((t : ℂ) • unitaryDiagAlgHom hV f) =
      unitaryDiagAlgHom hV (fun m ↦ Real.exp (t * f m)) := by
  change NormedSpace.exp ((t : ℂ) • (V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ)) =
    V * (Matrix.diagonal fun m ↦ Real.exp (t * f m)).map Complex.ofReal * Vᴴ
  have hsmul : (t : ℂ) • (V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ) =
      V * Matrix.diagonal (fun m ↦ ((t * f m : ℝ) : ℂ)) * Vᴴ := by
    rw [show (t : ℂ) • (V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ) =
      V * ((t : ℂ) • (Matrix.diagonal f).map Complex.ofReal) * Vᴴ by simp]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hsmul, exp_unitary_conj hV, Matrix.exp_diagonal]
  congr 2; ext a b; by_cases hab : a = b
  · subst hab; simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp [hab]

private noncomputable def lagrangeSubPoly {n : Type*} (d : n → ℝ) (j : n) (t : Finset n) :
    Polynomial ℝ := ∏ i ∈ t, Polynomial.C ((d j - d i)⁻¹) * (Polynomial.X - Polynomial.C (d i))

private noncomputable def lagrangeProj {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℝ) (j : n) (t : Finset n) : Matrix n n ℂ :=
  Polynomial.aeval (R := ℝ) M (lagrangeSubPoly d j t)

private lemma lagrangeProj_empty {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℝ) (j : n) : lagrangeProj M d j ∅ = 1 := by
  simp [lagrangeProj, lagrangeSubPoly]

private lemma lagrangeProj_insert {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℝ) (j i : n) {t : Finset n} (hi : i ∉ t) :
    lagrangeProj M d j (insert i t) =
      (((d j - d i)⁻¹ : ℝ) • (M - (d i : ℂ) • (1 : Matrix n n ℂ))) * lagrangeProj M d j t := by
  rw [lagrangeProj, lagrangeSubPoly, Finset.prod_insert hi, map_mul, ← lagrangeSubPoly,
    ← lagrangeProj]; congr 1
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (d i)]; rfl

private lemma lagrangeProj_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (M_R : Matrix n n ℝ) (d : n → ℝ) (j : n) (t : Finset n) :
    lagrangeProj (M_R.map Complex.ofReal) d j t =
      (Polynomial.aeval (R := ℝ) M_R (lagrangeSubPoly d j t)).map Complex.ofReal :=
  Polynomial.aeval_algHom_apply (ofRealMatAlgHom n) M_R (lagrangeSubPoly d j t)

private lemma lagrangeProj_univ_erase_eq_rank_one {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) {d : n → ℝ} {j : n}
    (hd : ∀ i : n, i ≠ j → d j ≠ d i) :
    lagrangeProj (unitaryDiagAlgHom hV d) d j (Finset.univ.erase j) =
      unitaryDiagAlgHom hV (Pi.single j (1 : ℝ)) := by
  rw [lagrangeProj, Polynomial.aeval_algHom_apply (unitaryDiagAlgHom hV) d]; congr 1; ext m
  have heval : Polynomial.aeval d (lagrangeSubPoly d j (Finset.univ.erase j)) m =
      Polynomial.eval (d m) (lagrangeSubPoly d j (Finset.univ.erase j)) := by
    rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp [Finset.sum_apply, Pi.pow_apply]
  rw [heval, lagrangeSubPoly, Polynomial.eval_prod]
  by_cases hmj : m = j
  · subst hmj; rw [Pi.single_eq_same]; refine Finset.prod_eq_one fun i hi ↦ ?_
    have hsub_ne : d m - d i ≠ 0 := sub_ne_zero.mpr (hd i (Finset.ne_of_mem_erase hi))
    simp [Polynomial.eval_mul, Polynomial.eval_sub, inv_mul_cancel₀ hsub_ne]
  · rw [Pi.single_eq_of_ne hmj]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (by simp)

private lemma continuousAt_eigenvalues_of_continuousAt {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} (hM : ∀ h, (M h).IsHermitian) (hcont : ContinuousAt M 0) (k : n) :
    ContinuousAt (fun h : ℝ ↦ (hM h).eigenvalues k) 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ', hδ', hb'⟩ := Metric.continuousAt_iff.mp hcont ε hε
  exact ⟨δ', hδ', fun {h} hh ↦ (Real.dist_eq _ _ ▸ abs_eigenvalues_sub_le_norm _ _ k).trans_lt
    (dist_eq_norm (M h) (M 0) ▸ hb' hh)⟩

private lemma lagrangeProj_sub_isBigO_of_dom {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n}
    (hdom : ∀ m : n, m ≠ j₀ → (symmHerm hA hB).eigenvalues m < (symmHerm hA hB).eigenvalues j₀)
    {M₁ M₂ : ℝ → Matrix n n ℂ} (hM₁ : ∀ h, (M₁ h).IsHermitian) (hM₂ : ∀ h, (M₂ h).IsHermitian)
    (hcont₁ : ContinuousAt M₁ 0) (hcont₂ : ContinuousAt M₂ 0)
    (h0₁ : M₁ 0 = (A + B).map Complex.ofReal) (h0₂ : M₂ 0 = (A + B).map Complex.ofReal)
    {r : ℕ} (hdiff : (fun h : ℝ ↦ M₁ h - M₂ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ r))
    (t : Finset n) (hjt : j₀ ∉ t) :
    let P₁ := fun h : ℝ ↦ lagrangeProj (M₁ h) (hM₁ h).eigenvalues j₀ t
    let P₂ := fun h : ℝ ↦ lagrangeProj (M₂ h) (hM₂ h).eigenvalues j₀ t
    ContinuousAt P₁ 0 ∧ ContinuousAt P₂ 0 ∧
      (fun h : ℝ ↦ P₁ h - P₂ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ r) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  dsimp only; let hAB := symmHerm hA hB
  obtain ⟨gap, hgap_pos, hgap0⟩ := exists_pos_eigenvalue_gap_of_dom hAB.eigenvalues hdom
  have heig0_1 := eigenvalues_eq_of_eq_map_ofReal (hM₁ 0) (hA.add hB) h0₁
  have heig0_2 := eigenvalues_eq_of_eq_map_ofReal (hM₂ 0) (hA.add hB) h0₂
  have hev_gap : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i : n, i ≠ j₀ →
      gap / 2 ≤ (hM₁ h).eigenvalues j₀ - (hM₁ h).eigenvalues i ∧
      gap / 2 ≤ (hM₂ h).eigenvalues j₀ - (hM₂ h).eigenvalues i := by
    filter_upwards [hcont₁.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < gap / 4)),
      hcont₂.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < gap / 4))] with h hb₁ hb₂ i hi
    have hn₁ : ‖M₁ h - M₁ 0‖ < gap / 4 := by simpa [dist_eq_norm] using hb₁
    have hn₂ : ‖M₂ h - M₂ 0‖ < gap / 4 := by simpa [dist_eq_norm] using hb₂
    have hw₁j := heig0_1 ▸ abs_eigenvalues_sub_le_norm (hM₁ h) (hM₁ 0) j₀
    have hw₁i := heig0_1 ▸ abs_eigenvalues_sub_le_norm (hM₁ h) (hM₁ 0) i
    have hw₂j := heig0_2 ▸ abs_eigenvalues_sub_le_norm (hM₂ h) (hM₂ 0) j₀
    have hw₂i := heig0_2 ▸ abs_eigenvalues_sub_le_norm (hM₂ h) (hM₂ 0) i
    exact ⟨by linarith [hgap0 i hi, abs_le.mp hw₁j, abs_le.mp hw₁i],
      by linarith [hgap0 i hi, abs_le.mp hw₂j, abs_le.mp hw₂i]⟩
  have heig_cont₁ := continuousAt_eigenvalues_of_continuousAt hM₁ hcont₁
  have heig_cont₂ := continuousAt_eigenvalues_of_continuousAt hM₂ hcont₂
  induction t using Finset.induction with
  | empty =>
    simp only [lagrangeProj_empty, sub_self]
    exact ⟨continuousAt_const, continuousAt_const, isBigO_zero _ _⟩
  | @insert i s hi ih =>
    have hij : i ≠ j₀ := fun h ↦ hjt (h ▸ Finset.mem_insert_self i s)
    obtain ⟨hQ₁_cont, hQ₂_cont, hQ_diff⟩ := ih (fun h ↦ hjt (Finset.mem_insert_of_mem h))
    set Q₁ := fun h : ℝ ↦ lagrangeProj (M₁ h) (hM₁ h).eigenvalues j₀ s
    set Q₂ := fun h : ℝ ↦ lagrangeProj (M₂ h) (hM₂ h).eigenvalues j₀ s
    set d₁ := fun h : ℝ ↦ (hM₁ h).eigenvalues; set d₂ := fun h : ℝ ↦ (hM₂ h).eigenvalues
    set F₁ := fun h : ℝ ↦ (((d₁ h j₀ - d₁ h i)⁻¹ : ℝ) • (M₁ h - (d₁ h i : ℂ) • (1 : Matrix n n ℂ)))
    set F₂ := fun h : ℝ ↦ (((d₂ h j₀ - d₂ h i)⁻¹ : ℝ) • (M₂ h - (d₂ h i : ℂ) • (1 : Matrix n n ℂ)))
    have hstep₁ : ∀ h, lagrangeProj (M₁ h) (d₁ h) j₀ (insert i s) = F₁ h * Q₁ h :=
      fun _ ↦ lagrangeProj_insert _ _ j₀ i hi
    have hstep₂ : ∀ h, lagrangeProj (M₂ h) (d₂ h) j₀ (insert i s) = F₂ h * Q₂ h :=
      fun _ ↦ lagrangeProj_insert _ _ j₀ i hi
    have hsub0_1 : d₁ 0 j₀ - d₁ 0 i ≠ 0 := by dsimp [d₁]; rw [heig0_1]; linarith [hgap0 i hij]
    have hsub0_2 : d₂ 0 j₀ - d₂ 0 i ≠ 0 := by dsimp [d₂]; rw [heig0_2]; linarith [hgap0 i hij]
    have hF₁_cont : ContinuousAt F₁ 0 :=
      (((heig_cont₁ j₀).sub (heig_cont₁ i)).inv₀ hsub0_1).smul
        (hcont₁.sub ((Complex.continuous_ofReal.continuousAt.comp (heig_cont₁ i)).smul
          continuousAt_const))
    have hF₂_cont : ContinuousAt F₂ 0 :=
      (((heig_cont₂ j₀).sub (heig_cont₂ i)).inv₀ hsub0_2).smul
        (hcont₂.sub ((Complex.continuous_ofReal.continuousAt.comp (heig_cont₂ i)).smul
          continuousAt_const))
    have hinv_diff : (fun h : ℝ ↦ (d₁ h j₀ - d₁ h i)⁻¹ - (d₂ h j₀ - d₂ h i)⁻¹) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ r) := by
      refine (IsBigO.of_bound (8 / gap ^ 2) ?_).trans hdiff
      filter_upwards [hev_gap] with h hg
      obtain ⟨hg₁, hg₂⟩ := hg i hij
      have hpos₁ : 0 < d₁ h j₀ - d₁ h i := lt_of_lt_of_le (half_pos hgap_pos) hg₁
      have hpos₂ : 0 < d₂ h j₀ - d₂ h i := lt_of_lt_of_le (half_pos hgap_pos) hg₂
      rw [inv_sub_inv hpos₁.ne' hpos₂.ne', Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hpos₁, abs_of_pos hpos₂, div_le_iff₀ (mul_pos hpos₁ hpos₂)]
      have hnum : |(d₂ h j₀ - d₂ h i) - (d₁ h j₀ - d₁ h i)| ≤ 2 * ‖M₁ h - M₂ h‖ := by
        rw [show (d₂ h j₀ - d₂ h i) - (d₁ h j₀ - d₁ h i) =
          -(d₁ h j₀ - d₂ h j₀) + (d₁ h i - d₂ h i) by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
        linarith [abs_eigenvalues_sub_le_norm (hM₁ h) (hM₂ h) j₀,
          abs_eigenvalues_sub_le_norm (hM₁ h) (hM₂ h) i]
      have hden : (gap / 2) * (gap / 2) ≤ (d₁ h j₀ - d₁ h i) * (d₂ h j₀ - d₂ h i) :=
        mul_le_mul hg₁ hg₂ (half_pos hgap_pos).le hpos₁.le
      calc |(d₂ h j₀ - d₂ h i) - (d₁ h j₀ - d₁ h i)| ≤ 2 * ‖M₁ h - M₂ h‖ := hnum
        _ = (8 / gap ^ 2) * ‖M₁ h - M₂ h‖ * ((gap / 2) * (gap / 2)) := by
            field_simp [hgap_pos.ne']; ring
        _ ≤ (8 / gap ^ 2) * ‖M₁ h - M₂ h‖ * ((d₁ h j₀ - d₁ h i) * (d₂ h j₀ - d₂ h i)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    have hmat_diff : (fun h : ℝ ↦ (M₁ h - (d₁ h i : ℂ) • (1 : Matrix n n ℂ)) -
        (M₂ h - (d₂ h i : ℂ) • (1 : Matrix n n ℂ))) =O[𝓝 0] (fun h : ℝ ↦ h ^ r) := by
      refine (IsBigO.of_bound 2 (Filter.Eventually.of_forall fun h ↦ ?_)).trans hdiff
      rw [show (M₁ h - (d₁ h i : ℂ) • (1 : Matrix n n ℂ)) -
          (M₂ h - (d₂ h i : ℂ) • (1 : Matrix n n ℂ)) =
          (M₁ h - M₂ h) - ((d₁ h i - d₂ h i : ℝ) : ℂ) • (1 : Matrix n n ℂ) by
        push_cast; rw [sub_smul]; abel]
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      nlinarith [abs_eigenvalues_sub_le_norm (hM₁ h) (hM₂ h) i, abs_nonneg (d₁ h i - d₂ h i)]
    have hF_diff : (fun h : ℝ ↦ F₁ h - F₂ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ r) := by
      rw [show (fun h : ℝ ↦ F₁ h - F₂ h) = fun h : ℝ ↦
          ((d₁ h j₀ - d₁ h i)⁻¹ - (d₂ h j₀ - d₂ h i)⁻¹) •
            (M₁ h - (d₁ h i : ℂ) • (1 : Matrix n n ℂ)) +
          (d₂ h j₀ - d₂ h i)⁻¹ • ((M₁ h - (d₁ h i : ℂ) • (1 : Matrix n n ℂ)) -
            (M₂ h - (d₂ h i : ℂ) • (1 : Matrix n n ℂ))) by
        funext h; dsimp [F₁, F₂]; simp only [sub_smul, smul_sub]; abel]
      have hmat_O1 : (fun h : ℝ ↦ M₁ h - (d₁ h i : ℂ) • (1 : Matrix n n ℂ)) =O[𝓝 0]
          (fun _ : ℝ ↦ (1 : ℝ)) :=
        (hcont₁.sub ((Complex.continuous_ofReal.continuousAt.comp (heig_cont₁ i)).smul
          continuousAt_const)).isBigO_one ℝ
      have hinv₂_O1 : (fun h : ℝ ↦ (d₂ h j₀ - d₂ h i)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (((heig_cont₂ j₀).sub (heig_cont₂ i)).inv₀ hsub0_2).isBigO_one ℝ
      refine IsBigO.add ?_ ?_
      · simpa only [smul_eq_mul, mul_one] using hinv_diff.smul hmat_O1
      · simpa only [smul_eq_mul, one_mul] using hinv₂_O1.smul hmat_diff
    have hFQ_diff : (fun h : ℝ ↦ F₁ h * Q₁ h - F₂ h * Q₂ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ r) := by
      rw [show (fun h : ℝ ↦ F₁ h * Q₁ h - F₂ h * Q₂ h) =
        fun h : ℝ ↦ (F₁ h - F₂ h) * Q₁ h + F₂ h * (Q₁ h - Q₂ h) from funext fun _ ↦ by noncomm_ring]
      refine IsBigO.add ?_ ?_
      · simpa only [mul_one] using hF_diff.mul (hQ₁_cont.isBigO_one ℝ)
      · simpa only [one_mul] using (hF₂_cont.isBigO_one ℝ).mul hQ_diff
    have hFQ₁_cont : ContinuousAt (fun h : ℝ ↦ F₁ h * Q₁ h) 0 := hF₁_cont.mul hQ₁_cont
    have hFQ₂_cont : ContinuousAt (fun h : ℝ ↦ F₂ h * Q₂ h) 0 := hF₂_cont.mul hQ₂_cont
    have hFQ₁_eq : (fun h : ℝ ↦ lagrangeProj (M₁ h) (hM₁ h).eigenvalues j₀ (insert i s)) =
        fun h : ℝ ↦ F₁ h * Q₁ h := funext hstep₁
    have hFQ₂_eq : (fun h : ℝ ↦ lagrangeProj (M₂ h) (hM₂ h).eigenvalues j₀ (insert i s)) =
        fun h : ℝ ↦ F₂ h * Q₂ h := funext hstep₂
    have hFQ_sub_eq : (fun h : ℝ ↦ lagrangeProj (M₁ h) (hM₁ h).eigenvalues j₀ (insert i s) -
          lagrangeProj (M₂ h) (hM₂ h).eigenvalues j₀ (insert i s)) =
        fun h : ℝ ↦ F₁ h * Q₁ h - F₂ h * Q₂ h := funext fun h ↦ by rw [hstep₁ h, hstep₂ h]
    exact ⟨hFQ₁_eq ▸ hFQ₁_cont, hFQ₂_eq ▸ hFQ₂_cont, hFQ_sub_eq ▸ hFQ_diff⟩

private lemma hermitian_dominant_semigroup_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {j₀ : n} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ m : n, m ≠ j₀ → γ ≤ hM.eigenvalues j₀ - hM.eigenvalues m) :
    let lam₀ := hM.eigenvalues j₀
    let P := lagrangeProj M hM.eigenvalues j₀ (Finset.univ.erase j₀)
    let Q := (1 : Matrix n n ℂ) - P
    let G := M - (lam₀ : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • P
    ‖P‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧ P * P = P ∧
      (∀ (h : ℝ), 0 ≤ h → ∀ k : ℕ,
        ‖(NormedSpace.exp ((h : ℂ) • G)) ^ k‖ ≤ Real.exp (-γ * ((k : ℝ) * h))) ∧
      (∀ (h : ℝ) (k : ℕ), P * ((NormedSpace.exp ((h : ℂ) • G)) ^ k * Q) = 0) ∧
      (∀ (h : ℝ) (k : ℕ), NormedSpace.exp (((k : ℝ) * h : ℂ) • M) =
        (Real.exp (((k : ℝ) * h) * lam₀) : ℂ) • (P + (NormedSpace.exp ((h : ℂ) • G)) ^ k * Q)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  dsimp only; set lam₀ := hM.eigenvalues j₀
  set P := lagrangeProj M hM.eigenvalues j₀ (Finset.univ.erase j₀)
  set Q := (1 : Matrix n n ℂ) - P
  set G := M - (lam₀ : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • P
  let V : Matrix n n ℂ := ↑hM.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hM.eigenvectorUnitary.prop
  set ψ := unitaryDiagAlgHom hV
  have hM_eq : M = ψ hM.eigenvalues := by
    change M = V * (Matrix.diagonal hM.eigenvalues).map Complex.ofReal * Vᴴ
    rw [← show Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) =
      (Matrix.diagonal hM.eigenvalues).map Complex.ofReal by
        ext a b; by_cases hab : a = b <;> simp [hab]]
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  have hd_ne : ∀ i : n, i ≠ j₀ → hM.eigenvalues j₀ ≠ hM.eigenvalues i :=
    fun i hi _ ↦ by linarith [hgap i hi]
  have hP_eq : P = ψ (Pi.single j₀ (1 : ℝ)) :=
    (congr_arg (fun X ↦ lagrangeProj X hM.eigenvalues j₀ (Finset.univ.erase j₀)) hM_eq).trans
      (lagrangeProj_univ_erase_eq_rank_one hV hd_ne)
  have hQ_eq : Q = ψ (1 - Pi.single j₀ (1 : ℝ)) := by
    dsimp [Q]; rw [hP_eq, ← map_one ψ, ← map_sub ψ]
  have hr_smul : ∀ (r : ℝ) (f : n → ℝ), (r : ℂ) • ψ f = ψ (r • f) := fun r f ↦ by
    rw [map_smul ψ]; ext a b; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  set g : n → ℝ := fun m ↦ hM.eigenvalues m - lam₀ - γ * (Pi.single j₀ (1 : ℝ) : n → ℝ) m
  have hG_eq : G = ψ g := by
    dsimp only [G]
    rw [hM_eq, hP_eq, show (1 : Matrix n n ℂ) = ψ 1 from (map_one ψ).symm, hr_smul, hr_smul,
      ← map_sub ψ, ← map_sub ψ]
    congr 1; ext m; simp [g]
  have hexpG_pow : ∀ (h : ℝ) (k : ℕ),
      (NormedSpace.exp ((h : ℂ) • G)) ^ k = ψ (fun m ↦ Real.exp (((k : ℝ) * h) * g m)) :=
    fun h k ↦ by
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        show (k : ℂ) * (h : ℂ) = (((k : ℝ) * h : ℝ) : ℂ) by push_cast; rfl,
        hG_eq, exp_real_smul_unitaryDiagAlgHom]
  have hg_le : ∀ m : n, g m ≤ -γ := fun m ↦ by
    dsimp [g]; by_cases hm : m = j₀; · subst hm; simp [lam₀]
    · simp only [Pi.single_eq_of_ne hm, mul_zero, sub_zero]; linarith [hgap m hm]
  refine ⟨?_, ?_, ?_, fun h hh k ↦ ?_, fun h k ↦ ?_, fun h k ↦ ?_⟩
  · rw [hP_eq]
    exact norm_unitaryDiagAlgHom_le hV zero_le_one fun m ↦ by by_cases hm : m = j₀ <;> simp [hm]
  · rw [hQ_eq]
    exact norm_unitaryDiagAlgHom_le hV zero_le_one fun m ↦ by by_cases hm : m = j₀ <;> simp [hm]
  · rw [hP_eq, ← map_mul ψ]; congr 1; ext m; by_cases hm : m = j₀ <;> simp [hm]
  · rw [hexpG_pow]; refine norm_unitaryDiagAlgHom_le hV (Real.exp_pos _).le fun m ↦ ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [hg_le m, mul_nonneg (Nat.cast_nonneg k) hh])
  · rw [hP_eq, hQ_eq, hexpG_pow, ← map_mul ψ, ← map_mul ψ, ← map_zero ψ]
    congr 1; ext m; by_cases hm : m = j₀ <;> simp [hm]
  · rw [hM_eq, show ((k : ℝ) * h : ℂ) = (((k : ℝ) * h : ℝ) : ℂ) by push_cast; rfl,
      exp_real_smul_unitaryDiagAlgHom, hP_eq, hQ_eq, hexpG_pow, ← map_mul ψ, ← map_add ψ, hr_smul]
    congr 1; ext m
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    by_cases hm : m = j₀
    · subst hm; simp [lam₀]
    · simp only [Pi.single_eq_of_ne hm, zero_add, sub_zero, mul_one, g, mul_zero, ← Real.exp_add]
      congr 1; ring

private lemma lagrangeProj_zero_mulVec_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n}
    (hdom : ∀ m : n, m ≠ j₀ → (symmHerm hA hB).eigenvalues m < (symmHerm hA hB).eigenvalues j₀)
    (u₀ : EuclideanSpace ℝ n) :
    let hAB := symmHerm hA hB
    let P₀ := lagrangeProj ((A + B).map Complex.ofReal)
      (isHermitian_map_ofReal (hA.add hB)).eigenvalues j₀ (Finset.univ.erase j₀)
    P₀ *ᵥ (fun i ↦ (u₀.ofLp i : ℂ)) =
      fun i ↦ (((@inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀) •
        hAB.eigenvectorBasis j₀).ofLp i : ℂ) := by
  dsimp only; let hAB := symmHerm hA hB
  let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
  let U₀_C : Matrix n n ℂ := U₀.map Complex.ofReal
  have hU₀_unit : U₀_C ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have horth : U₀ᵀ * U₀ = 1 := by
      simpa [U₀, Matrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem hAB.eigenvectorUnitary.2
    rw [show star U₀_C = U₀ᵀ.map Complex.ofReal by ext a b; simp [U₀_C]]
    change U₀ᵀ.map Complex.ofRealHom * U₀.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, horth]; ext a b; by_cases hab : a = b; · subst hab; simp
    · simp [hab]
  have hspecR : A + B = U₀ * Matrix.diagonal hAB.eigenvalues * U₀ᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [U₀, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hAB.spectral_theorem
  have hspecC : (A + B).map Complex.ofReal = unitaryDiagAlgHom hU₀_unit hAB.eigenvalues := by
    change (A + B).map Complex.ofRealHom = U₀_C * (Matrix.diagonal hAB.eigenvalues).map
      Complex.ofReal * U₀_Cᴴ
    conv_lhs => rw [hspecR]
    rw [Matrix.map_mul, Matrix.map_mul, show U₀ᵀ.map Complex.ofRealHom = U₀_Cᴴ by
      ext a b; simp [U₀_C]]; rfl
  have hP₀ : lagrangeProj ((A + B).map Complex.ofReal)
      (isHermitian_map_ofReal (hA.add hB)).eigenvalues j₀ (Finset.univ.erase j₀) =
      U₀_C * (Matrix.diagonal (Pi.single j₀ (1 : ℝ))).map Complex.ofReal * U₀_Cᴴ := by
    rw [eigenvalues_map_ofReal_eq (hA.add hB), hspecC]
    exact lagrangeProj_univ_erase_eq_rank_one hU₀_unit fun i hi ↦ (hdom i hi).ne'
  rw [hP₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set c₀ := @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀
  have hmid : (Matrix.diagonal (Pi.single j₀ (1 : ℝ))).map Complex.ofReal *ᵥ
      (U₀_Cᴴ *ᵥ fun i ↦ (u₀.ofLp i : ℂ)) = (c₀ : ℂ) • Pi.single j₀ (1 : ℂ) := by
    rw [show (Matrix.diagonal (Pi.single j₀ (1 : ℝ))).map Complex.ofReal =
      Matrix.diagonal (Pi.single j₀ (1 : ℂ)) by
        ext a b; by_cases hab : a = b
        · subst hab; by_cases haj : a = j₀ <;> simp [haj]
        · simp [hab]]
    ext m; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hmj : m = j₀
    · subst hmj
      have hUh : (U₀_Cᴴ *ᵥ fun i ↦ (u₀.ofLp i : ℂ)) m = ((U₀ᵀ *ᵥ u₀.ofLp) m : ℂ) := by
        simp [U₀_C, Matrix.mulVec, dotProduct]
      rw [hUh, transpose_eigenvectorUnitary_mulVec_apply hAB u₀ m]; simp [c₀]
    · simp [hmj]
  rw [hmid, Matrix.mulVec_smul]
  have hcol : U₀_C *ᵥ Pi.single j₀ (1 : ℂ) = fun i ↦ ((hAB.eigenvectorBasis j₀).ofLp i : ℂ) := by
    ext i
    have hi := congr_arg Complex.ofReal (congr_fun (hAB.eigenvectorUnitary_mulVec j₀) i)
    simp only [Matrix.mulVec_single_one] at hi ⊢
    simp [U₀_C, U₀] at hi ⊢
  rw [hcol]; ext i; simp [c₀]

private lemma ring_pow_sub_pow_eq_sum {𝔸 : Type*} [Ring 𝔸] (E₁ E₂ : 𝔸) (k : ℕ) :
    E₁ ^ k - E₂ ^ k = ∑ j ∈ Finset.range k, E₁ ^ (k - 1 - j) * (E₁ - E₂) * E₂ ^ j := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hfac : ∑ j ∈ Finset.range n, E₁ ^ (n + 1 - 1 - j) * (E₁ - E₂) * E₂ ^ j =
        E₁ * ∑ j ∈ Finset.range n, E₁ ^ (n - 1 - j) * (E₁ - E₂) * E₂ ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ']; simp [mul_assoc]
    rw [hfac, ← ih, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, pow_succ', pow_succ']
    noncomm_ring

private lemma norm_pow_sub_pow_le_of_exp_decay {n : Type*} [Fintype n] [DecidableEq n]
    {E₁ E₂ : Matrix n n ℂ} {γ h B : ℝ} (hγ : 0 < γ) (hh_pos : 0 < h) (hh_le : h ≤ 1) (hB : 0 ≤ B)
    (hE₁ : ∀ m : ℕ, ‖E₁ ^ m‖ ≤ Real.exp (-γ * ((m : ℝ) * h)))
    (hE₂ : ∀ m : ℕ, ‖E₂ ^ m‖ ≤ Real.exp (-γ * ((m : ℝ) * h)))
    (hstep : ‖E₁ - E₂‖ ≤ h * B) (k : ℕ) : ‖E₁ ^ k - E₂ ^ k‖ ≤ (Real.exp γ / γ) * B := by
  rcases k with _ | m
  · simp only [pow_zero, sub_self, norm_zero]; positivity
  · rw [ring_pow_sub_pow_eq_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ‖E₁ ^ (m + 1 - 1 - j) * (E₁ - E₂) * E₂ ^ j‖ ≤
          Real.exp (γ * h) * Real.exp (-γ * (((m + 1 : ℕ) : ℝ) * h)) * (h * B) := fun j hj ↦ by
      have hjlt : j < m + 1 := Finset.mem_range.mp hj
      have hexp_eq : Real.exp (-γ * (((m + 1 - 1 - j : ℕ) : ℝ) * h)) *
          Real.exp (-γ * ((j : ℝ) * h)) =
          Real.exp (γ * h) * Real.exp (-γ * (((m + 1 : ℕ) : ℝ) * h)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        have hnat : ((m + 1 - 1 - j : ℕ) : ℝ) + (j : ℝ) = (m : ℝ) := by
          exact_mod_cast (show m + 1 - 1 - j + j = m by omega)
        rw [show (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 by push_cast; ring]
        linear_combination -γ * h * hnat
      calc ‖E₁ ^ (m + 1 - 1 - j) * (E₁ - E₂) * E₂ ^ j‖
          ≤ (‖E₁ ^ (m + 1 - 1 - j)‖ * ‖E₁ - E₂‖) * ‖E₂ ^ j‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = (‖E₁ ^ (m + 1 - 1 - j)‖ * ‖E₂ ^ j‖) * ‖E₁ - E₂‖ := by ring
        _ ≤ (Real.exp (-γ * (((m + 1 - 1 - j : ℕ) : ℝ) * h)) *
              Real.exp (-γ * ((j : ℝ) * h))) * (h * B) :=
            mul_le_mul (mul_le_mul (hE₁ _) (hE₂ _) (norm_nonneg _) (Real.exp_pos _).le) hstep
              (norm_nonneg _) (by positivity)
        _ = Real.exp (γ * h) * Real.exp (-γ * (((m + 1 : ℕ) : ℝ) * h)) * (h * B) := by
            rw [hexp_eq]
    set t : ℝ := ((m + 1 : ℕ) : ℝ) * h
    have ht_exp : t * Real.exp (-γ * t) ≤ γ⁻¹ := by
      rw [← one_div, le_div_iff₀ hγ]
      calc t * Real.exp (-γ * t) * γ = (γ * t) * Real.exp (-γ * t) := by ring
        _ ≤ Real.exp (γ * t) * Real.exp (-γ * t) := mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (γ * t)]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hsum : ‖∑ j ∈ Finset.range (m + 1), E₁ ^ (m + 1 - 1 - j) * (E₁ - E₂) * E₂ ^ j‖ ≤
        ((m + 1 : ℕ) : ℝ) * (Real.exp (γ * h) * Real.exp (-γ * t) * (h * B)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp [t]))
    calc ‖∑ j ∈ Finset.range (m + 1), E₁ ^ (m + 1 - 1 - j) * (E₁ - E₂) * E₂ ^ j‖
        ≤ (Real.exp (γ * h) * (t * Real.exp (-γ * t))) * B := hsum.trans_eq (by dsimp [t]; ring)
      _ ≤ (Real.exp γ * γ⁻¹) * B := mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) ht_exp (by positivity)
            (Real.exp_pos _).le) hB
      _ = (Real.exp γ / γ) * B := by rw [div_eq_mul_inv]

private lemma abs_rayleighQuotient_sub_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (j₀ : n)
    {δ : EuclideanSpace ℝ n} (hδ : ‖δ‖ ≤ 1 / 2) :
    let hAB := symmHerm hA hB; let v : EuclideanSpace ℝ n := hAB.eigenvectorBasis j₀ + δ
    1 / 2 ≤ ‖v‖ ∧ |Matrix.rayleighQuotient (A + B) v.ofLp - hAB.eigenvalues j₀| ≤
      2 * (‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖ := by
  dsimp only; let hAB := symmHerm hA hB
  set e := hAB.eigenvectorBasis j₀; set v : EuclideanSpace ℝ n := e + δ
  have hv_ge : 1 / 2 ≤ ‖v‖ := by
    have he_norm : ‖e‖ = 1 := hAB.eigenvectorBasis.orthonormal.1 j₀
    have htri : ‖e‖ ≤ ‖v‖ + ‖δ‖ := by simpa [v, add_sub_cancel_right] using norm_add_le (e + δ) (-δ)
    linarith
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv_ge
  refine ⟨hv_ge, ?_⟩
  rw [Matrix.rayleighQuotient_eq_re_inner_div_sq_norm (A + B) v, RCLike.re_to_real]
  have hnum_eq : @inner ℝ _ _ ((A + B).toEuclideanLin v) v - hAB.eigenvalues j₀ * ‖v‖ ^ 2 =
      @inner ℝ _ _ ((A + B).toEuclideanLin δ - hAB.eigenvalues j₀ • δ) v := by
    have he_eig : (A + B).toEuclideanLin e = hAB.eigenvalues j₀ • e := by
      ext i; change ((A + B) *ᵥ e.ofLp) i = (hAB.eigenvalues j₀ • e.ofLp) i
      rw [hAB.mulVec_eigenvectorBasis j₀]
    rw [← real_inner_self_eq_norm_sq v, ← real_inner_smul_left, ← inner_sub_left]
    congr 1; dsimp only [v]; rw [LinearMap.map_add, smul_add, he_eig]
    exact add_sub_add_left_eq_sub _ _ _
  have hnum_le : |@inner ℝ _ _ ((A + B).toEuclideanLin δ - hAB.eigenvalues j₀ • δ) v| ≤
      (‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖ * ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ hv_pos.le)
    calc ‖(A + B).toEuclideanLin δ - hAB.eigenvalues j₀ • δ‖
        ≤ ‖(A + B).toEuclideanLin δ‖ + ‖hAB.eigenvalues j₀ • δ‖ := norm_sub_le _ _
      _ ≤ ‖A + B‖ * ‖δ‖ + |hAB.eigenvalues j₀| * ‖δ‖ :=
          add_le_add (norm_real_mulVec_le (A + B) δ.ofLp) (by rw [norm_smul, Real.norm_eq_abs])
      _ = (‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖ := by ring
  have hquot : @inner ℝ _ _ ((A + B).toEuclideanLin v) v / ‖v‖ ^ 2 - hAB.eigenvalues j₀ =
      @inner ℝ _ _ ((A + B).toEuclideanLin δ - hAB.eigenvalues j₀ • δ) v / ‖v‖ ^ 2 := by
    rw [← hnum_eq, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hv_pos.ne')]
  calc |@inner ℝ _ _ ((A + B).toEuclideanLin v) v / ‖v‖ ^ 2 - hAB.eigenvalues j₀|
      = |@inner ℝ _ _ ((A + B).toEuclideanLin δ - hAB.eigenvalues j₀ • δ) v| / ‖v‖ ^ 2 := by
        rw [hquot, abs_div, abs_of_pos (pow_pos hv_pos 2)]
    _ ≤ ((‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖ * ‖v‖) / ‖v‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ = ((‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖) / ‖v‖ := by
        rw [sq, mul_div_mul_right _ _ hv_pos.ne']
    _ ≤ 2 * (‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖ := by
        rw [div_le_iff₀ hv_pos]
        have hnn : 0 ≤ (‖A + B‖ + |hAB.eigenvalues j₀|) * ‖δ‖ := by positivity
        nlinarith [hv_ge]

/-- For any symmetric-conjugate splitting scheme applied to real symmetric matrices $A, B$ and
nonzero real initial vector $u_0 \ne 0$, every discrete iterate $u_k = (\mathcal{S}_h)^k u_0$ is
nonzero and satisfies $\|\mathrm{Im}(u_k)\| / \|u_k\| \le 1$. -/
theorem SplittingScheme.matStepOp_pow_mulVec_ne_zero_and_relImPart_le_one {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) (k : ℕ)
    {u₀ : EuclideanSpace ℝ n} (hu₀ : u₀ ≠ 0) :
    WithLp.toLp 2 (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ)) ≠ 0 ∧
      ‖vecImPart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ /
        ‖WithLp.toLp 2 (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ 1 := by
  have hunit_step : IsUnit (S.matStepOp A B h) := by
    rw [← S.exp_smul_effectiveGenerator hS hA hB h]; exact Matrix.isUnit_exp _
  obtain ⟨u, hu⟩ := hunit_step.pow k
  set uk : EuclideanSpace ℂ n :=
    WithLp.toLp 2 (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))
  have huk_ne : uk ≠ 0 := fun hzero ↦ by
    have hvec0 : ((S.matStepOp A B h) ^ k) *ᵥ (fun i ↦ (u₀.ofLp i : ℂ)) = 0 :=
      congr_arg WithLp.ofLp hzero
    rw [← hu] at hvec0
    have hinv := congr_arg (fun v ↦ (↑u⁻¹ : Matrix n n ℂ) *ᵥ v) hvec0
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hu₀ (by ext i; exact Complex.ofReal_eq_zero.mp (congr_fun hinv i))
  exact ⟨huk_ne, (div_le_one (norm_pos_iff.mpr huk_ne)).mpr (norm_vecImPart_le' _)⟩

private lemma exists_allTime_relImPart_of_skew_isBigO {s : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {j₀ : n}
    (hdom : ∀ m : n, m ≠ j₀ → (symmHerm hA hB).eigenvalues m < (symmHerm hA hB).eigenvalues j₀)
    {u₀ : EuclideanSpace ℝ n} (hc₀ : @inner ℝ _ _ ((symmHerm hA hB).eigenvectorBasis j₀) u₀ ≠ 0)
    {q : ℕ} (hskew_q : (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ q)) :
    ∃ C > 0, ∃ h₀ > 0, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
      ‖vecImPart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ /
        ‖WithLp.toLp 2 (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ C * h ^ q := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  let hAB := symmHerm hA hB; set e := hAB.eigenvectorBasis j₀; set c₀ := @inner ℝ _ _ e u₀
  have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc₀
  obtain ⟨gap, hgap_pos, hgap0⟩ := exists_pos_eigenvalue_gap_of_dom hAB.eigenvalues hdom
  set γ : ℝ := gap / 2; have hγ_pos : 0 < γ := half_pos hgap_pos
  let M₁ : ℝ → Matrix n n ℂ := S.effectiveGenerator A B
  have hM₁ : ∀ h, (M₁ h).IsHermitian := fun h ↦ S.effectiveGenerator_isHermitian hS hA hB h
  let H_R : ℝ → Matrix n n ℝ := fun h ↦ (A + B) + S.effectiveSymmError A B h
  have hHR_symm : ∀ h, (H_R h).IsSymm := fun h ↦
    (hA.add hB).add (S.effectiveSymmError_isSymm hS hA hB h)
  let M₂ : ℝ → Matrix n n ℂ := fun h ↦ (H_R h).map Complex.ofReal
  have hM₂ : ∀ h, (M₂ h).IsHermitian := fun h ↦ isHermitian_map_ofReal (hHR_symm h)
  have hcont₁ : ContinuousAt M₁ 0 := (S.analyticAt_effectiveGenerator hS hcons hA hB).continuousAt
  have hcont_map : Continuous (fun X : Matrix n n ℝ ↦ X.map Complex.ofReal) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  have hcont₂ : ContinuousAt M₂ 0 := hcont_map.continuousAt.comp
    (continuousAt_const.add (S.analyticAt_effectiveSymmError hS hcons hA hB).continuousAt)
  have h0₁ : M₁ 0 = (A + B).map Complex.ofReal := S.effectiveGenerator_zero A B
  have h0₂ : M₂ 0 = (A + B).map Complex.ofReal := by simp [M₂, H_R]
  have hM12_eq : ∀ h, M₁ h - M₂ h =
      Complex.I • (S.effectiveSkewError A B h).map Complex.ofReal := fun h ↦ by
    rw [show M₁ h = S.effectiveGenerator A B h from rfl, (S.effectiveGenerator_decomp hS hA hB h).1,
      show (A + B).map Complex.ofReal + (S.effectiveSymmError A B h).map Complex.ofReal = M₂ h by
        ext i j; simp [M₂, H_R], add_sub_cancel_left]
  have hM12_O : (fun h ↦ M₁ h - M₂ h) =O[𝓝 0] (fun h ↦ h ^ q) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
      rw [hM12_eq h, norm_smul, Complex.norm_I, one_mul, one_mul]
      exact norm_map_ofReal_le _)).trans hskew_q
  set t_er := Finset.univ.erase j₀
  obtain ⟨hP₁_cont, _, hP12_O⟩ := lagrangeProj_sub_isBigO_of_dom hA hB hdom hM₁ hM₂
    hcont₁ hcont₂ h0₁ h0₂ hM12_O t_er (Finset.notMem_erase j₀ _)
  set P₁ := fun h : ℝ ↦ lagrangeProj (M₁ h) (hM₁ h).eigenvalues j₀ t_er
  set P₂ := fun h : ℝ ↦ lagrangeProj (M₂ h) (hM₂ h).eigenvalues j₀ t_er
  set P₀ := lagrangeProj ((A + B).map Complex.ofReal)
    (isHermitian_map_ofReal (hA.add hB)).eigenvalues j₀ t_er
  have hP₁0 : P₁ 0 = P₀ := congr_arg₂ (fun X d ↦ lagrangeProj X d j₀ t_er) h0₁
    (by rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, h0₁])
  obtain ⟨cM, hcM⟩ := isBigO_iff.mp hM12_O; obtain ⟨cP, hcP⟩ := isBigO_iff.mp hP12_O
  have hev_M₁ : ∀ᶠ h in 𝓝 (0 : ℝ), ‖M₁ h - M₁ 0‖ < gap / 4 := by
    simpa [dist_eq_norm] using hcont₁.eventually (Metric.ball_mem_nhds _ (by positivity))
  have hev_M₂ : ∀ᶠ h in 𝓝 (0 : ℝ), ‖M₂ h - M₂ 0‖ < gap / 4 := by
    simpa [dist_eq_norm] using hcont₂.eventually (Metric.ball_mem_nhds _ (by positivity))
  have hev_P₁ : ∀ᶠ h in 𝓝 (0 : ℝ), ‖P₁ h - P₁ 0‖ < |c₀| / (2 * (‖u₀‖ + 1)) := by
    simpa [dist_eq_norm] using hP₁_cont.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hev_M₁.and (hev_M₂.and (hev_P₁.and (hcM.and hcP))))
  set cM' := max cM 1; set cP' := max cP 1; set cG' := 2 * cM' + γ * cP'
  set M_G := ‖(A + B).map Complex.ofReal‖ + |hAB.eigenvalues j₀| + gap / 2 + γ + cG'
  set C_E := (Real.exp γ / γ) * (Real.exp M_G * cG'); set C_W := 2 * cP' + C_E
  set C := (2 * C_W * (‖u₀‖ + 1)) / |c₀|
  have hcM'_pos : 0 < cM' := lt_of_lt_of_le zero_lt_one (le_max_right cM 1)
  have hcP'_pos : 0 < cP' := lt_of_lt_of_le zero_lt_one (le_max_right cP 1)
  have hcG_pos : 0 < cG' := by dsimp [cG']; positivity
  have hCE_pos : 0 < C_E := by dsimp [C_E]; positivity
  have hCW_pos : 0 < C_W := by dsimp [C_W]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set h₀ := min (δ / 2) 1
  refine ⟨C, hC_pos, h₀, lt_min (half_pos hδ) zero_lt_one, fun h hh_pos hh_le k ↦ ?_⟩
  have hh_le_one : h ≤ 1 := hh_le.trans (min_le_right _ _)
  have hdist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (hh_le.trans (min_le_left _ _)) (half_lt_self hδ)
  obtain ⟨hM₁_lt, hM₂_lt, hP₁_lt, hM12_raw, hP12_raw⟩ := hball hdist
  have hM12_le : ‖M₁ h - M₂ h‖ ≤ cM' * h ^ q := by
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hM12_raw
    exact hM12_raw.trans (mul_le_mul_of_nonneg_right (le_max_left cM 1) (by positivity))
  have hP12_le : ‖P₁ h - P₂ h‖ ≤ cP' * h ^ q := by
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hP12_raw
    exact hP12_raw.trans (mul_le_mul_of_nonneg_right (le_max_left cP 1) (by positivity))
  have heig0_1 := eigenvalues_eq_of_eq_map_ofReal (hM₁ 0) (hA.add hB) h0₁
  have heig0_2 := eigenvalues_eq_of_eq_map_ofReal (hM₂ 0) (hA.add hB) h0₂
  have hgap₁ : ∀ m : n, m ≠ j₀ → γ ≤ (hM₁ h).eigenvalues j₀ - (hM₁ h).eigenvalues m := fun m hm ↦ by
    have hwj := heig0_1 ▸ abs_eigenvalues_sub_le_norm (hM₁ h) (hM₁ 0) j₀
    have hwm := heig0_1 ▸ abs_eigenvalues_sub_le_norm (hM₁ h) (hM₁ 0) m
    dsimp [γ]; linarith [hgap0 m hm, abs_le.mp hwj, abs_le.mp hwm]
  have hgap₂ : ∀ m : n, m ≠ j₀ → γ ≤ (hM₂ h).eigenvalues j₀ - (hM₂ h).eigenvalues m := fun m hm ↦ by
    have hwj := heig0_2 ▸ abs_eigenvalues_sub_le_norm (hM₂ h) (hM₂ 0) j₀
    have hwm := heig0_2 ▸ abs_eigenvalues_sub_le_norm (hM₂ h) (hM₂ 0) m
    dsimp [γ]; linarith [hgap0 m hm, abs_le.mp hwj, abs_le.mp hwm]
  obtain ⟨hP₁_norm, hQ₁_norm, hP₁_idem, hE₁_decay, hP₁_orth, hexp₁⟩ :=
    hermitian_dominant_semigroup_decomp (hM₁ h) hγ_pos hgap₁
  obtain ⟨hP₂_norm, _, _, hE₂_decay, _, _⟩ :=
    hermitian_dominant_semigroup_decomp (hM₂ h) hγ_pos hgap₂
  set Q₁ := (1 : Matrix n n ℂ) - P₁ h; set Q₂ := (1 : Matrix n n ℂ) - P₂ h
  set G₁ := M₁ h - ((hM₁ h).eigenvalues j₀ : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • P₁ h
  set G₂ := M₂ h - ((hM₂ h).eigenvalues j₀ : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • P₂ h
  set E₁ := NormedSpace.exp ((h : ℂ) • G₁); set E₂ := NormedSpace.exp ((h : ℂ) • G₂)
  have hG12_le : ‖G₁ - G₂‖ ≤ cG' * h ^ q := by
    have hid : G₁ - G₂ = (M₁ h - M₂ h) -
        (((hM₁ h).eigenvalues j₀ - (hM₂ h).eigenvalues j₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
        (γ : ℂ) • (P₁ h - P₂ h) := by
      dsimp [G₁, G₂]; rw [sub_smul, smul_sub]; abel
    rw [hid]
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have heig12 := abs_eigenvalues_sub_le_norm (hM₁ h) (hM₂ h) j₀
    have hn1 := (norm_sub_le ((M₁ h - M₂ h) -
      (((hM₁ h).eigenvalues j₀ - (hM₂ h).eigenvalues j₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ))
      ((γ : ℂ) • (P₁ h - P₂ h))).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hγ_pos.le] at hn1
    dsimp only [cG']; nlinarith [abs_nonneg ((hM₁ h).eigenvalues j₀ - (hM₂ h).eigenvalues j₀)]
  have hG₂_le : ‖G₂‖ + ‖G₁ - G₂‖ ≤ M_G := by
    have hM₂_n : ‖M₂ h‖ ≤ ‖(A + B).map Complex.ofReal‖ + gap / 4 := by
      have htr := norm_le_norm_sub_add (M₂ h) (M₂ 0)
      rw [h0₂] at htr hM₂_lt; linarith
    have heig₂_n : |(hM₂ h).eigenvalues j₀| ≤ |hAB.eigenvalues j₀| + gap / 4 := by
      have hw := heig0_2 ▸ abs_eigenvalues_sub_le_norm (hM₂ h) (hM₂ 0) j₀
      linarith [abs_sub_abs_le_abs_sub ((hM₂ h).eigenvalues j₀) (hAB.eigenvalues j₀)]
    have hG₂_n : ‖G₂‖ ≤ ‖(A + B).map Complex.ofReal‖ + |hAB.eigenvalues j₀| + gap / 2 + γ := by
      have hn := (norm_sub_le (M₂ h - ((hM₂ h).eigenvalues j₀ : ℂ) • (1 : Matrix n n ℂ))
        ((γ : ℂ) • P₂ h)).trans (add_le_add (norm_sub_le _ _) le_rfl)
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hγ_pos.le] at hn
      have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      nlinarith [abs_nonneg ((hM₂ h).eigenvalues j₀)]
    have hG12_bdd : ‖G₁ - G₂‖ ≤ cG' :=
      hG12_le.trans (mul_le_of_le_one_right hcG_pos.le (pow_le_one₀ hh_pos.le hh_le_one))
    dsimp [M_G]; linarith
  have hE12_step : ‖E₁ - E₂‖ ≤ h * (Real.exp M_G * cG' * h ^ q) := by
    have hp := NormedSpace.norm_exp_smul_add_sub_exp_smul_le (h : ℂ) G₂ (G₁ - G₂)
    rw [add_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hh_pos.le] at hp
    have hexp_le : Real.exp (h * (‖G₂‖ + ‖G₁ - G₂‖)) ≤ Real.exp M_G :=
      Real.exp_le_exp.mpr ((mul_le_mul hh_le_one hG₂_le (by positivity) zero_le_one).trans_eq
        (one_mul _))
    calc ‖E₁ - E₂‖ ≤ h * Real.exp (h * (‖G₂‖ + ‖G₁ - G₂‖)) * ‖G₁ - G₂‖ := hp
      _ ≤ h * Real.exp M_G * (cG' * h ^ q) := by gcongr
      _ = h * (Real.exp M_G * cG' * h ^ q) := by ring
  have hEk_diff : ‖E₁ ^ k - E₂ ^ k‖ ≤ C_E * h ^ q :=
    (norm_pow_sub_pow_le_of_exp_decay hγ_pos hh_pos hh_le_one (by positivity)
      (hE₁_decay h hh_pos.le) (hE₂_decay h hh_pos.le) hE12_step k).trans_eq (by dsimp [C_E]; ring)
  set W₁ := P₁ h + E₁ ^ k * Q₁; set W₂ := P₂ h + E₂ ^ k * Q₂
  have hW_diff : ‖W₁ - W₂‖ ≤ C_W * h ^ q := by
    rw [show W₁ - W₂ = (P₁ h - P₂ h) + (E₁ ^ k - E₂ ^ k) * Q₁ - E₂ ^ k * (P₁ h - P₂ h) by
      dsimp [W₁, W₂, Q₁, Q₂]; noncomm_ring]
    have hE₂_le_one : ‖E₂ ^ k‖ ≤ 1 := by
      refine (hE₂_decay h hh_pos.le k).trans ?_; rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le])
    have ht1 : ‖(E₁ ^ k - E₂ ^ k) * Q₁‖ ≤ C_E * h ^ q :=
      (norm_mul_le _ _).trans ((mul_le_mul hEk_diff hQ₁_norm (norm_nonneg _)
        (mul_nonneg hCE_pos.le (pow_nonneg hh_pos.le q))).trans_eq (mul_one _))
    have ht2 : ‖E₂ ^ k * (P₁ h - P₂ h)‖ ≤ cP' * h ^ q :=
      (norm_mul_le _ _).trans ((mul_le_mul hE₂_le_one hP12_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    dsimp [C_W]; linarith
  set u_C : n → ℂ := fun i ↦ (u₀.ofLp i : ℂ)
  have hu_C_norm : ‖WithLp.toLp 2 u_C‖ = ‖u₀‖ := norm_toLp_ofReal u₀.ofLp
  have hW₂_real : ∃ W₂_R : Matrix n n ℝ, W₂ = W₂_R.map Complex.ofReal := by
    let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
    let φ := RingHom.mapMatrix (m := n) Complex.ofRealHom
    let P₂_R : Matrix n n ℝ :=
      Polynomial.aeval (R := ℝ) (H_R h) (lagrangeSubPoly (hM₂ h).eigenvalues j₀ t_er)
    let Q₂_R : Matrix n n ℝ := 1 - P₂_R
    let G₂_R : Matrix n n ℝ := H_R h - (hM₂ h).eigenvalues j₀ • 1 - γ • P₂_R
    have hP₂_map : P₂ h = φ P₂_R := lagrangeProj_map_ofReal (H_R h) (hM₂ h).eigenvalues j₀ t_er
    have hQ₂_map : Q₂ = φ Q₂_R := by dsimp [Q₂, Q₂_R]; rw [hP₂_map, map_sub, map_one]
    have hG₂_map : (h : ℂ) • G₂ = φ (h • G₂_R) := by
      ext a b; have hp : P₂ h a b = (P₂_R a b : ℂ) := congr_fun₂ hP₂_map a b
      by_cases hab : a = b
      · subst hab; simp [G₂, G₂_R, M₂, φ, hp, mul_sub]
      · simp [G₂, G₂_R, M₂, φ, hp, hab, mul_sub]
    have hE₂_map : E₂ = φ (NormedSpace.exp (h • G₂_R)) := by
      change NormedSpace.exp ((h : ℂ) • G₂) = φ (NormedSpace.exp (h • G₂_R))
      rw [hG₂_map]; exact (map_ofReal_exp (h • G₂_R)).symm
    refine ⟨P₂_R + (NormedSpace.exp (h • G₂_R)) ^ k * Q₂_R, ?_⟩
    change W₂ = φ (P₂_R + (NormedSpace.exp (h • G₂_R)) ^ k * Q₂_R)
    dsimp [W₂]; rw [map_add, map_mul, map_pow, ← hP₂_map, ← hE₂_map, ← hQ₂_map]
  have him_W₁ : ‖vecImPart (W₁ *ᵥ u_C)‖ ≤ C_W * ‖u₀‖ * h ^ q := by
    obtain ⟨W₂_R, hW₂_eq⟩ := hW₂_real
    have heq : vecImPart (W₁ *ᵥ u_C) = vecImPart ((W₁ - W₂) *ᵥ u_C) := by
      ext i; rw [Matrix.sub_mulVec, vecImPart_apply, vecImPart_apply, Pi.sub_apply,
        Complex.sub_im, hW₂_eq]
      rw [show ((W₂_R.map Complex.ofReal *ᵥ u_C) i).im = 0 by
        simp [u_C, Matrix.mulVec, dotProduct, Complex.im_sum], sub_zero]
    rw [heq]
    calc ‖vecImPart ((W₁ - W₂) *ᵥ u_C)‖
        ≤ ‖WithLp.toLp 2 ((W₁ - W₂) *ᵥ u_C)‖ := norm_vecImPart_le' _
      _ ≤ ‖W₁ - W₂‖ * ‖WithLp.toLp 2 u_C‖ := norm_complex_mulVec_le _ _
      _ ≤ (C_W * h ^ q) * ‖u₀‖ := by
          rw [hu_C_norm]; exact mul_le_mul_of_nonneg_right hW_diff (norm_nonneg u₀)
      _ = C_W * ‖u₀‖ * h ^ q := by ring
  have hP₀_norm : ‖WithLp.toLp 2 (P₀ *ᵥ u_C)‖ = |c₀| := by
    rw [lagrangeProj_zero_mulVec_ofReal hA hB hdom u₀, norm_toLp_ofReal, WithLp.toLp_ofLp,
      norm_smul, Real.norm_eq_abs, hAB.eigenvectorBasis.orthonormal.1 j₀, mul_one]
  have hP₁u_ge : |c₀| / 2 ≤ ‖WithLp.toLp 2 (P₁ h *ᵥ u_C)‖ := by
    have hdiff_u : ‖WithLp.toLp 2 ((P₁ h - P₀) *ᵥ u_C)‖ ≤ |c₀| / 2 := by
      rw [hP₁0] at hP₁_lt
      have h1 : ‖WithLp.toLp 2 ((P₁ h - P₀) *ᵥ u_C)‖ ≤ ‖P₁ h - P₀‖ * (‖u₀‖ + 1) :=
        (norm_complex_mulVec_le _ _).trans (by
          rw [hu_C_norm]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * (‖u₀‖ + 1))).mp hP₁_lt]
    have htri : ‖WithLp.toLp 2 (P₀ *ᵥ u_C)‖ ≤
        ‖WithLp.toLp 2 (P₁ h *ᵥ u_C)‖ + ‖WithLp.toLp 2 ((P₁ h - P₀) *ᵥ u_C)‖ := by
      rw [show WithLp.toLp 2 (P₀ *ᵥ u_C) =
        WithLp.toLp 2 (P₁ h *ᵥ u_C) - WithLp.toLp 2 ((P₁ h - P₀) *ᵥ u_C) by
          ext i; simp [Matrix.sub_mulVec]]
      exact norm_sub_le _ _
    rw [hP₀_norm] at htri; linarith
  have hW₁_ge : |c₀| / 2 ≤ ‖WithLp.toLp 2 (W₁ *ᵥ u_C)‖ := by
    have hproj_W₁ : P₁ h * W₁ = P₁ h := by
      dsimp [W₁]; rw [mul_add, hP₁_idem, hP₁_orth h k, add_zero]
    refine hP₁u_ge.trans ?_
    calc ‖WithLp.toLp 2 (P₁ h *ᵥ u_C)‖
        = ‖WithLp.toLp 2 (P₁ h *ᵥ (W₁ *ᵥ u_C))‖ := by rw [Matrix.mulVec_mulVec, hproj_W₁]
      _ ≤ ‖P₁ h‖ * ‖WithLp.toLp 2 (W₁ *ᵥ u_C)‖ := norm_complex_mulVec_le _ _
      _ ≤ 1 * ‖WithLp.toLp 2 (W₁ *ᵥ u_C)‖ := mul_le_mul_of_nonneg_right hP₁_norm (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (W₁ *ᵥ u_C)‖ := one_mul _
  have hstep_pow : (S.matStepOp A B h) ^ k =
      (Real.exp (((k : ℝ) * h) * (hM₁ h).eigenvalues j₀) : ℂ) • W₁ := by
    rw [show (S.matStepOp A B h) ^ k = NormedSpace.exp (((k : ℝ) * h : ℂ) • M₁ h) by
      rw [← S.exp_smul_effectiveGenerator hS hA hB h, ← NormedSpace.exp_nsmul]
      congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl, hexp₁ h k]
  set s_exp := Real.exp (((k : ℝ) * h) * (hM₁ h).eigenvalues j₀)
  have hs_pos : 0 < s_exp := Real.exp_pos _
  rw [hstep_pow, Matrix.smul_mulVec, vecImPart_real_smul, WithLp.toLp_smul,
    norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
    mul_div_mul_left _ _ hs_pos.ne', div_le_iff₀ (lt_of_lt_of_le (half_pos hc₀_pos) hW₁_ge)]
  calc ‖vecImPart (W₁ *ᵥ u_C)‖ ≤ C_W * ‖u₀‖ * h ^ q := him_W₁
    _ ≤ C_W * (‖u₀‖ + 1) * h ^ q := by gcongr; linarith
    _ = (C * h ^ q) * (|c₀| / 2) := by dsimp [C]; field_simp [hc₀_pos.ne']
    _ ≤ (C * h ^ q) * ‖WithLp.toLp 2 (W₁ *ᵥ u_C)‖ :=
        mul_le_mul_of_nonneg_left hW₁_ge (by positivity)

/-- **Infinite-time relative imaginary-part boundedness**: for any consistent symmetric-conjugate
splitting scheme of classical order $p$ on real symmetric matrices $A, B$ with strictly dominant
eigenvalue $E_{j_0}$ and $\langle v_{j_0}, u_0 \rangle \ne 0$, the relative imaginary-part error
$\|\mathrm{Im}(u_k)\| / \|u_k\|$ satisfies a uniform $\mathcal{O}(h^p)$ bound across **all**
discrete steps $k \in \mathbb{N}$. -/
theorem SplittingScheme.exists_allTime_relImPart_bound {s : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {j₀ : n} (hdom : ∀ m : n, m ≠ j₀ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m <
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀)
    {u₀ : EuclideanSpace ℝ n} (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0)
    {p : ℕ} (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    ∃ C > 0, ∃ h₀ > 0, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
      ‖vecImPart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ /
        ‖WithLp.toLp 2 (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ C * h ^ p :=
  exists_allTime_relImPart_of_skew_isBigO S hS hcons hA hB hdom hc₀
    (S.effectiveSymmError_and_skewError_base_isBigO hS hA hB hord).2

/-- **Infinite-time even-order relative imaginary-part superconvergence**: when the classical order
$p$ is even, the relative imaginary-part error $\|\mathrm{Im}(u_k)\| / \|u_k\|$ satisfies a uniform
$\mathcal{O}(h^{p+1})$ bound across **all** discrete steps $k \in \mathbb{N}$. -/
theorem SplittingScheme.exists_allTime_relImPart_superconvergence_of_even {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {j₀ : n} (hdom : ∀ m : n, m ≠ j₀ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m <
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀)
    {u₀ : EuclideanSpace ℝ n} (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0)
    {p : ℕ} (hp : Even p)
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    ∃ C > 0, ∃ h₀ > 0, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
      ‖vecImPart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ /
        ‖WithLp.toLp 2 (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          C * h ^ (p + 1) :=
  exists_allTime_relImPart_of_skew_isBigO S hS hcons hA hB hdom hc₀
    (S.effectiveSymmError_and_skewError_isBigO_of_even hS hcons hA hB hp hord).2

/-- **Long-time discrete ground-state Rayleigh quotient bound**: for a consistent
symmetric-conjugate splitting scheme of classical order $p$ on real symmetric matrices $A, B$ with
strictly dominant eigenvalue $E_{j_0}$ and $\langle v_{j_0}, u_0 \rangle \ne 0$, the Rayleigh
quotient of $\mathrm{Re}((\mathcal{S}_h)^k u_0)$ approximates $E_{j_0}$ uniformly to within
$\mathcal{O}(h^p + e^{-\gamma k h})$ for all $k h \ge T_0$ without secular drift. -/
theorem SplittingScheme.exists_longTime_rayleighQuotient_groundState_bound {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {j₀ : n} (hdom : ∀ m : n, m ≠ j₀ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m <
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀)
    {u₀ : EuclideanSpace ℝ n} (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0)
    {p : ℕ} (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    ∃ C > 0, ∃ γ > 0, ∃ h₀ > 0, ∃ T₀ > 0, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
      T₀ ≤ (k : ℝ) * h →
        let u_re := (vecRePart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))).ofLp
        u_re ≠ 0 ∧ |Matrix.rayleighQuotient (A + B) u_re - hAB.eigenvalues j₀| ≤
          C * (h ^ p + Real.exp (-γ * ((k : ℝ) * h))) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  dsimp only; let hAB := symmHerm hA hB
  set q : ℕ := max p 1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_right p 1)
  set e := hAB.eigenvectorBasis j₀; set c₀ := @inner ℝ _ _ e u₀
  have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc₀
  obtain ⟨gap, hgap_pos, hgap0⟩ := exists_pos_eigenvalue_gap_of_dom hAB.eigenvalues hdom
  set γ : ℝ := gap / 2; have hγ_pos : 0 < γ := half_pos hgap_pos
  let M₁ : ℝ → Matrix n n ℂ := S.effectiveGenerator A B
  have hM₁ : ∀ h, (M₁ h).IsHermitian := fun h ↦ S.effectiveGenerator_isHermitian hS hA hB h
  let M₀ : ℝ → Matrix n n ℂ := fun _ ↦ (A + B).map Complex.ofReal
  have hM₀ : ∀ h, (M₀ h).IsHermitian := fun _ ↦ isHermitian_map_ofReal (hA.add hB)
  have hcont₁ : ContinuousAt M₁ 0 := (S.analyticAt_effectiveGenerator hS hcons hA hB).continuousAt
  have h0₁ : M₁ 0 = (A + B).map Complex.ofReal := S.effectiveGenerator_zero A B
  have hH_O : (fun h : ℝ ↦ M₁ h - M₀ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa [M₀, h0₁, q] using
        (S.analyticAt_effectiveGenerator hS hcons hA hB).differentiableAt.isBigO_sub
    · dsimp [q]; rw [max_eq_left hp]
      exact (S.hasClassicalOrderOn_iff_effectiveGenerator_isBigO hS hA hB p).mp hord
  obtain ⟨_, _, hP_diff⟩ := lagrangeProj_sub_isBigO_of_dom hA hB hdom hM₁ hM₀
    hcont₁ continuousAt_const h0₁ rfl hH_O (Finset.univ.erase j₀) (Finset.notMem_erase j₀ _)
  set P₁ := fun h : ℝ ↦ lagrangeProj (M₁ h) (hM₁ h).eigenvalues j₀ (Finset.univ.erase j₀)
  set P₀ := lagrangeProj ((A + B).map Complex.ofReal)
    (isHermitian_map_ofReal (hA.add hB)).eigenvalues j₀ (Finset.univ.erase j₀)
  obtain ⟨cP, hcP⟩ := isBigO_iff.mp hP_diff
  have hev_M₁ : ∀ᶠ h in 𝓝 (0 : ℝ), ‖M₁ h - M₁ 0‖ < gap / 4 := by
    simpa [dist_eq_norm] using
      hcont₁.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < gap / 4))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_M₁.and hcP)
  set cP' := max cP 1; set C₁ : ℝ := |c₀|⁻¹ * (‖u₀‖ + 1) * cP'
  have hC₁_pos : 0 < C₁ := by
    have : 0 < cP' := lt_of_lt_of_le zero_lt_one (le_max_right cP 1)
    dsimp [C₁]; positivity
  have ht_h : Tendsto (fun h : ℝ ↦ C₁ * |h| ^ q) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hq_pos.ne'] using ((tendsto_id (x := 𝓝 (0 : ℝ))).abs.pow q).const_mul C₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp
    (ht_h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have ht_T : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-γ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos) tendsto_id)).const_mul C₁
  obtain ⟨T_raw, hT_raw⟩ := eventually_atTop.mp
    (ht_T.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  set h₀ := min (min (δ / 2) (δ₂ / 2)) 1; set T₀ := max T_raw 1
  set C₂ : ℝ := 2 * (‖A + B‖ + |hAB.eigenvalues j₀|) + 1
  refine ⟨C₂ * C₁, mul_pos (by positivity) hC₁_pos, γ, hγ_pos, h₀,
    lt_min (lt_min (half_pos hδ) (half_pos hδ₂)) zero_lt_one, T₀,
    lt_of_lt_of_le zero_lt_one (le_max_right T_raw 1), fun h hh_pos hh_le k hT ↦ ?_⟩
  have hh_le_one : h ≤ 1 := hh_le.trans (min_le_right _ _)
  have hdist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_le_of_lt ((hh_le.trans (min_le_left _ _)).trans (min_le_left _ _)) (half_lt_self hδ)
  obtain ⟨hM₁_lt, hP_raw⟩ := hball hdist
  have hP_bound : ‖P₁ h - P₀‖ ≤ cP' * h ^ q := by
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hP_raw
    exact hP_raw.trans (mul_le_mul_of_nonneg_right (le_max_left cP 1) (by positivity))
  have heig0_1 := eigenvalues_eq_of_eq_map_ofReal (hM₁ 0) (hA.add hB) h0₁
  have hgap₁ : ∀ m : n, m ≠ j₀ → γ ≤ (hM₁ h).eigenvalues j₀ - (hM₁ h).eigenvalues m :=
    fun m hm ↦ by
      have hwj := heig0_1 ▸ abs_eigenvalues_sub_le_norm (hM₁ h) (hM₁ 0) j₀
      have hwm := heig0_1 ▸ abs_eigenvalues_sub_le_norm (hM₁ h) (hM₁ 0) m
      dsimp [γ]; linarith [hgap0 m hm, abs_le.mp hwj, abs_le.mp hwm]
  obtain ⟨_, hQ₁_norm, _, hE₁_decay, _, hexp₁⟩ :=
    hermitian_dominant_semigroup_decomp (hM₁ h) hγ_pos hgap₁
  set Q₁ := (1 : Matrix n n ℂ) - P₁ h
  set G₁ := M₁ h - ((hM₁ h).eigenvalues j₀ : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • P₁ h
  set R₁ := (NormedSpace.exp ((h : ℂ) • G₁)) ^ k * Q₁
  have hR₁_norm : ‖R₁‖ ≤ Real.exp (-γ * ((k : ℝ) * h)) :=
    (norm_mul_le _ _).trans ((mul_le_mul (hE₁_decay h hh_pos.le k) hQ₁_norm (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_one _))
  set s_exp := Real.exp (((k : ℝ) * h) * (hM₁ h).eigenvalues j₀)
  have hs_pos : 0 < s_exp := Real.exp_pos _
  set α : ℝ := s_exp * c₀; have hα_ne : α ≠ 0 := mul_ne_zero hs_pos.ne' hc₀
  set u_C : n → ℂ := fun i ↦ (u₀.ofLp i : ℂ)
  have hstep_pow : (S.matStepOp A B h) ^ k = (s_exp : ℂ) • (P₁ h + R₁) := by
    have hpow : (S.matStepOp A B h) ^ k = NormedSpace.exp (((k : ℝ) * h : ℂ) • M₁ h) := by
      rw [← S.exp_smul_effectiveGenerator hS hA hB h, ← NormedSpace.exp_nsmul]
      congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl
    rw [hpow, hexp₁ h k]
  set u_re_Lp : EuclideanSpace ℝ n := vecRePart (((S.matStepOp A B h) ^ k) *ᵥ u_C)
  set δvec : EuclideanSpace ℝ n := α⁻¹ • u_re_Lp - e
  have hδ_eq : δvec = c₀⁻¹ • vecRePart (((P₁ h - P₀) + R₁) *ᵥ u_C) := by
    have hP₀_re : vecRePart (P₀ *ᵥ u_C) = c₀ • e := by
      rw [lagrangeProj_zero_mulVec_ofReal hA hB hdom u₀]; ext i; simp [c₀, e]
    ext i
    have hi_step : u_re_Lp.ofLp i = s_exp * (vecRePart ((P₁ h + R₁) *ᵥ u_C)).ofLp i := by
      dsimp [u_re_Lp]; rw [hstep_pow, Matrix.smul_mulVec, vecRePart_real_smul]; rfl
    have hi_P₀ : (c₀ • e).ofLp i = ((P₀ *ᵥ u_C) i).re :=
      congr_fun (congr_arg WithLp.ofLp hP₀_re.symm) i
    simp only [δvec, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hi_step, vecRePart_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply,
      Complex.add_re, Complex.sub_re, α]
    have hmul_e : e.ofLp i = c₀⁻¹ * ((P₀ *ᵥ u_C) i).re := by
      rw [← hi_P₀]; simp [inv_mul_cancel_left₀ hc₀]
    rw [hmul_e]; field_simp [hs_pos.ne', hc₀]; ring
  have hδ_bound : ‖δvec‖ ≤ C₁ * (h ^ q + Real.exp (-γ * ((k : ℝ) * h))) := by
    rw [hδ_eq, norm_smul, Real.norm_eq_abs, abs_inv]
    have h1 : ‖vecRePart (((P₁ h - P₀) + R₁) *ᵥ u_C)‖ ≤ (‖P₁ h - P₀‖ + ‖R₁‖) * (‖u₀‖ + 1) :=
      (norm_vecRePart_le _).trans ((norm_complex_mulVec_le _ _).trans (by
        rw [norm_toLp_ofReal]
        exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg u₀)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))
    have h2 : ‖P₁ h - P₀‖ + ‖R₁‖ ≤ cP' * (h ^ q + Real.exp (-γ * ((k : ℝ) * h))) := by
      have hcP1 : 1 ≤ cP' := le_max_right cP 1
      nlinarith [hP_bound, hR₁_norm, Real.exp_pos (-γ * ((k : ℝ) * h))]
    calc |c₀|⁻¹ * ‖vecRePart (((P₁ h - P₀) + R₁) *ᵥ u_C)‖
        ≤ |c₀|⁻¹ * ((cP' * (h ^ q + Real.exp (-γ * ((k : ℝ) * h)))) * (‖u₀‖ + 1)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (by positivity)
      _ = C₁ * (h ^ q + Real.exp (-γ * ((k : ℝ) * h))) := by dsimp [C₁]; ring
  have hδ_half : ‖δvec‖ ≤ 1 / 2 := by
    have hd2 : dist h 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact lt_of_le_of_lt ((hh_le.trans (min_le_left _ _)).trans (min_le_right _ _))
        (half_lt_self hδ₂)
    have hh_q : C₁ * h ^ q < 1 / 4 := by simpa [Set.mem_Iio, abs_of_pos hh_pos] using hb₂ hd2
    have hT_exp := hT_raw ((k : ℝ) * h) ((le_max_left T_raw 1).trans hT)
    linarith [hδ_bound]
  obtain ⟨hv_ge, hrq_le⟩ := abs_rayleighQuotient_sub_eigenvalue_le hA hB j₀ hδ_half
  have hv_eq : e + δvec = α⁻¹ • u_re_Lp := by simp [δvec]
  have hu_re_ne : u_re_Lp.ofLp ≠ 0 := fun h0 ↦ by
    have hv0 : e + δvec = 0 := by
      rw [hv_eq, show u_re_Lp = 0 by ext i; exact congr_fun h0 i, smul_zero]
    rw [hv0, norm_zero] at hv_ge; norm_num at hv_ge
  have hqp : h ^ q ≤ h ^ p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa [q] using hh_le_one
    · exact le_of_eq (by dsimp [q]; rw [max_eq_left hp])
  refine ⟨hu_re_ne, ?_⟩
  rw [show Matrix.rayleighQuotient (A + B) u_re_Lp.ofLp =
      Matrix.rayleighQuotient (A + B) (e + δvec).ofLp by
    rw [hv_eq, WithLp.ofLp_smul, Matrix.rayleighQuotient_smul (A + B) (inv_ne_zero hα_ne)]]
  calc |Matrix.rayleighQuotient (A + B) (e + δvec).ofLp - hAB.eigenvalues j₀|
      ≤ C₂ * ‖δvec‖ := hrq_le.trans (by dsimp [C₂]; nlinarith [norm_nonneg δvec])
    _ ≤ (C₂ * C₁) * (h ^ q + Real.exp (-γ * ((k : ℝ) * h))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ_bound (by positivity)
    _ ≤ (C₂ * C₁) * (h ^ p + Real.exp (-γ * ((k : ℝ) * h))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hqp _) (by positivity)

/-- **Long-time discrete relative ground-state Rayleigh quotient bound**: when the strictly
dominant ground-state eigenvalue $E_{j_0}$ of $A + B$ is nonzero (for instance whenever
$-(A + B)$ is positive definite), the relative discrete Rayleigh-quotient error
$|\mathrm{rayleighQuotient}(A + B, \mathrm{Re}(u_k)) - E_{j_0}| / |E_{j_0}|$ is uniformly bounded
by $\mathcal{O}(h^p + e^{-\gamma k h})$ for all $k h \ge T_0$ without secular drift. -/
theorem SplittingScheme.exists_longTime_relRayleighQuotient_groundState_bound {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {j₀ : n} (hdom : ∀ m : n, m ≠ j₀ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues m <
        (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀)
    (hE₀ : (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues j₀ ≠ 0)
    {u₀ : EuclideanSpace ℝ n} (hc₀ : @inner ℝ _ _
      ((Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvectorBasis j₀) u₀ ≠ 0)
    {p : ℕ} (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    ∃ C > 0, ∃ γ > 0, ∃ h₀ > 0, ∃ T₀ > 0, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
      T₀ ≤ (k : ℝ) * h →
        let u_re := (vecRePart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))).ofLp
        u_re ≠ 0 ∧
          |Matrix.rayleighQuotient (A + B) u_re - hAB.eigenvalues j₀| / |hAB.eigenvalues j₀| ≤
            C * (h ^ p + Real.exp (-γ * ((k : ℝ) * h))) := by
  dsimp only; let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  have hE₀_pos : 0 < |hAB.eigenvalues j₀| := abs_pos.mpr hE₀
  obtain ⟨C, hC, γ, hγ, h₀, hh₀, T₀, hT₀, hrq⟩ :=
    S.exists_longTime_rayleighQuotient_groundState_bound hS hcons hA hB hdom hc₀ hord
  refine ⟨C / |hAB.eigenvalues j₀|, div_pos hC hE₀_pos, γ, hγ, h₀, hh₀, T₀, hT₀,
    fun h hh_pos hh_le k hT ↦ ⟨(hrq hh_pos hh_le k hT).1, (div_le_iff₀ hE₀_pos).mpr ?_⟩⟩
  exact (hrq hh_pos hh_le k hT).2.trans_eq (by field_simp [hE₀_pos.ne'])

end AllTimeBounds

end Papers.arxiv_2401_04196

end

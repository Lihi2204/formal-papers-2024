module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2404_06999.TechnicalEstimates
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Explicit Monodromy Terms, Homological Generator, and Conjugation Bounds

This module defines the explicit leading monodromy operators $\mathcal{M}^{(0)}$,
$\mathcal{M}^{(d)}$, and $\mathcal{M}^{(1)}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$, establishes
their $t = -2\pi$ adjoint relations, constructs the skew-adjoint homological generator $G$ and its
unitary exponential $S = e^{-G}$, and proves the matrix-entry bounds for $G^n$,
$\mathcal{M}^{(1)}$, $e^{\pm G} - I \mp G$, and the conjugated monodromy remainder
$e^G \mathcal{M} e^{-G} - \mathcal{M}^{(0)} - \mathcal{M}^{(d)}$.

## Main declarations

* `Papers.arxiv_2404_06999.monodromyM0At` and `Papers.arxiv_2404_06999.monodromyM0`:
  unimodular diagonal free-evolution operator $\mathcal{M}^{(0)}(T)$ and its specialization at
  $T = 2\pi$.
* `Papers.arxiv_2404_06999.monodromyMdAt` and `Papers.arxiv_2404_06999.monodromyMd`:
  anti-diagonal resonant correction $\mathcal{M}^{(d)}(T)$ and its specialization at $T = 2\pi$.
* `Papers.arxiv_2404_06999.monodromyM1At` and `Papers.arxiv_2404_06999.monodromyM1`:
  first-order non-resonant correction $\mathcal{M}^{(1)}(T)$ and its specialization at $T = 2\pi$.
* `Papers.arxiv_2404_06999.homologicalGen`: skew-adjoint homological generator $G$ with
  matrix-entry decay bounds for $G$ and all powers $G^n$ ($n \ge 2$).
* `Papers.arxiv_2404_06999.homologicalUnitary`,
  `Papers.arxiv_2404_06999.homologicalExpRemPos`, and
  `Papers.arxiv_2404_06999.homologicalExpRemNeg`: unitary exponential $S = e^{-G}$ and the
  quadratic remainders $G^{\pm} = e^{\pm G} - I \mp G$.
* `Papers.arxiv_2404_06999.monodromyM1_sub_comm_homologicalGen` and
  `Papers.arxiv_2404_06999.norm_seqMatrixEntry_conj_sub_le`: exact homological cancellation
  $\mathcal{M}^{(1)} - [\mathcal{M}^{(0)}, G] = 0$ and the conjugated remainder estimate for
  $S^* \mathcal{M} S - \mathcal{M}^{(0)} - \mathcal{M}^{(d)}$.

## Source correspondence

* Explicit operators $\mathcal{M}^{(0)}$, $\mathcal{M}^{(d)}$,
  and $\mathcal{M}^{(1)}$: `monodromyM0At`, `monodromyM0`, `monodromyMdAt`, `monodromyMd`,
  `monodromyM1At`, `monodromyM1`.
* Adjoint identities at $t = -2\pi$ (Section 3): `adjoint_monodromyM0At`,
  `adjoint_monodromyMdAt`, `adjoint_monodromyM1At`.
* Skew-adjoint generator $G$, Lemma 2.1, and Corollary 2.1: `homologicalGen`,
  `adjoint_homologicalGen`,
  `norm_seqMatrixEntry_homologicalGen_le`, `norm_seqMatrixEntry_homologicalGen_pow_le`,
  `norm_seqMatrixEntry_monodromyM1At_le`, `norm_seqMatrixEntry_monodromyM1_le`.
* Unitary exponential $S = e^{-G}$, eq. (2.4), homological identity
  $\mathcal{K}^{(1)} = 0$, and Corollary 2.2:
  `homologicalUnitary`, `homologicalUnitary_mem_unitary`, `adjoint_homologicalUnitary`,
  `homologicalExpRemPos`, `homologicalExpRemNeg`, `expRemConst`,
  `norm_seqMatrixEntry_homologicalExpRemPos_le`,
  `norm_seqMatrixEntry_homologicalExpRemNeg_le`, `monodromyM1_sub_comm_homologicalGen`,
  `conjRemConst`, `norm_seqMatrixEntry_conj_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Phase factors and explicit monodromy terms -/

private lemma real_div_I_mul_eq (a h : ℝ) :
    (a : ℂ) / (Complex.I * (h : ℂ)) = ((-(a / h) : ℝ) : ℂ) * Complex.I := by
  push_cast
  rw [div_eq_mul_inv, mul_inv, Complex.inv_I, div_eq_mul_inv]
  ring

private lemma re_real_div_I_mul (a h : ℝ) : ((a : ℂ) / (Complex.I * (h : ℂ))).re = 0 := by
  rw [real_div_I_mul_eq, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

private lemma norm_exp_real_div_I_mul (a h : ℝ) :
    ‖Complex.exp ((a : ℂ) / (Complex.I * (h : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, re_real_div_I_mul, Real.exp_zero]

private lemma star_exp_real_div_I_mul (a h : ℝ) :
    star (Complex.exp ((a : ℂ) / (Complex.I * (h : ℂ)))) =
      Complex.exp (((-a : ℝ) : ℂ) / (Complex.I * (h : ℂ))) := by
  rw [RCLike.star_def, ← Complex.exp_conj, real_div_I_mul_eq, real_div_I_mul_eq,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma monodromyPhase_norm (h T : ℝ) (k : ℤ) :
    ‖Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))‖ = 1 := by
  have hcast : ((T : ℂ) * (k : ℂ) ^ 2) = (((T * (k : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, norm_exp_real_div_I_mul]

private lemma monodromyPhase_star (h T : ℝ) (k : ℤ) :
    star (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) =
      Complex.exp ((((-T : ℝ) : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) := by
  have h1 : ((T : ℂ) * (k : ℂ) ^ 2) = (((T * (k : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  have h2 : (((-T : ℝ) : ℂ) * (k : ℂ) ^ 2) = (((-(T * (k : ℝ) ^ 2) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h1, h2, star_exp_real_div_I_mul]

private lemma monodromyPhase_bddAbove (h T : ℝ) :
    BddAbove (Set.range fun k : ℤ ↦
      ‖Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))‖) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (monodromyPhase_norm h T k).le⟩

/-- The free diagonal monodromy propagator $\mathcal{M}^{(0)}(T)$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$ with matrix entries
$\delta_{jk} \exp(T k^2 / (i h))$. -/
noncomputable def monodromyM0At (h T : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  mkDiagCLM (fun k : ℤ ↦ Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))))
    (monodromyPhase_bddAbove h T)

/-- The free diagonal monodromy operator $\mathcal{M}^{(0)} = \mathcal{M}^{(0)}(2\pi)$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def monodromyM0 (h : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  monodromyM0At h (2 * Real.pi)

lemma monodromyM0_def (h : ℝ) : monodromyM0 h = monodromyM0At h (2 * Real.pi) := by rfl

lemma monodromyM0At_apply (h T : ℝ) (x : SeqL2) (k : ℤ) :
    (monodromyM0At h T x) k =
      Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) * x k :=
  mkDiagCLM_apply _ _ x k

@[simp, grind =]
theorem seqMatrixEntry_monodromyM0At (h T : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromyM0At h T) j k =
      if j = k then Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) else 0 := by
  rw [monodromyM0At, seqMatrixEntry_mkDiagCLM]
  split_ifs with hjk
  · subst hjk; rfl
  · rfl

@[simp, grind =]
theorem seqMatrixEntry_monodromyM0 (h : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromyM0 h) j k =
      if j = k then
        Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))
      else 0 := by
  rw [monodromyM0_def, seqMatrixEntry_monodromyM0At]; norm_cast

/-- The free propagator $\mathcal{M}^{(0)}(T)$ is unitary for every $h, T \in \mathbb{R}$. -/
theorem monodromyM0At_mem_unitary (h T : ℝ) :
    monodromyM0At h T ∈ unitary (SeqL2 →L[ℂ] SeqL2) :=
  mkDiagCLM_mem_unitary _ _ (monodromyPhase_norm h T)

/-- The free monodromy operator $\mathcal{M}^{(0)}$ is unitary for every $h \in \mathbb{R}$. -/
theorem monodromyM0_mem_unitary (h : ℝ) : monodromyM0 h ∈ unitary (SeqL2 →L[ℂ] SeqL2) :=
  monodromyM0At_mem_unitary h (2 * Real.pi)

theorem norm_monodromyM0At_le (h T : ℝ) : ‖monodromyM0At h T‖ ≤ 1 :=
  norm_mkDiagCLM_le _ _ fun k ↦ (monodromyPhase_norm h T k).le

theorem norm_monodromyM0_le (h : ℝ) : ‖monodromyM0 h‖ ≤ 1 :=
  norm_monodromyM0At_le h (2 * Real.pi)

/-- Adjoint time-reversal symmetry $(\mathcal{M}^{(0)}(T))^* = \mathcal{M}^{(0)}(-T)$. -/
theorem adjoint_monodromyM0At_eq (h T : ℝ) :
    ContinuousLinearMap.adjoint (monodromyM0At h T) = monodromyM0At h (-T) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_monodromyM0At, seqMatrixEntry_monodromyM0At]
  split_ifs with h1 h2 h2
  · simp [monodromyPhase_star, h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Time-$2\pi$ adjoint relation $(\mathcal{M}^{(0)}(2\pi))^* = \mathcal{M}^{(0)}(-2\pi)$. -/
theorem adjoint_monodromyM0At (h : ℝ) :
    ContinuousLinearMap.adjoint (monodromyM0At h (2 * Real.pi)) =
      monodromyM0At h (-2 * Real.pi) := by
  simpa [neg_mul] using adjoint_monodromyM0At_eq h (2 * Real.pi)

private noncomputable def mdKernel (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h T : ℝ) (j k : ℤ) : ℂ :=
  if j = -k then
    (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) / (Complex.I * (h : ℂ))) *
      ∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k) τ
  else 0

private lemma norm_mdKernel_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (j k : ℤ) :
    ‖mdKernel V h T j k‖ ≤
      (if h = 0 then 0 else |T| * c_v / |h|) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket (j - k)) ^ α := by
  by_cases hjk : j = -k
  · subst hjk
    have hcoeff : ∀ τ ∈ Set.uIoc (0 : ℝ) T,
        ‖spatialFourierCoeff V (-2 * k) τ‖ ≤
          c_v * Real.exp (-β * |((-k - k : ℤ) : ℝ)|) / (japaneseBracket (-k - k)) ^ α := by
      intro τ _
      have heq : (-2 : ℤ) * k = -k - k := by ring
      simpa [heq] using hV.norm_spatialFourierCoeff_le (-2 * k) τ
    have hint : ‖∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k) τ‖ ≤
        (c_v * Real.exp (-β * |((-k - k : ℤ) : ℝ)|) / (japaneseBracket (-k - k)) ^ α) * |T| := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hcoeff
    by_cases hh0 : h = 0
    · simp only [mdKernel, ↓reduceIte, hh0, Complex.ofReal_zero, mul_zero, div_zero, zero_mul,
        norm_zero, zero_div, le_rfl]
    · have hnorm_pref :
          ‖Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) /
              (Complex.I * (h : ℂ))‖ = 1 / |h| := by
        rw [norm_div, monodromyPhase_norm, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
      simp only [mdKernel, ↓reduceIte, hh0]
      rw [norm_mul, hnorm_pref]
      calc
        (1 / |h|) * ‖∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k) τ‖ ≤
            (1 / |h|) *
              ((c_v * Real.exp (-β * |((-k - k : ℤ) : ℝ)|) /
                (japaneseBracket (-k - k)) ^ α) * |T|) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
        _ = (|T| * c_v / |h|) * Real.exp (-β * |((-k : ℤ) : ℝ) - (k : ℝ)|) /
              (japaneseBracket (-k - k)) ^ α := by
          simp only [Int.cast_sub]; ring
  · simp only [mdKernel, hjk, ↓reduceIte, norm_zero]
    split_ifs
    · simp
    · exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg T) hV.cv_nonneg)
        (abs_nonneg h)) (Real.exp_pos _).le) (japaneseBracket_pow_pos _ α).le

private lemma norm_mdKernel_le_const {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (j k : ℤ) :
    ‖mdKernel V h T j k‖ ≤ if h = 0 then 0 else |T| * c_v / |h| := by
  have h1 := norm_mdKernel_le hV h T j k
  have hC : 0 ≤ if h = 0 then 0 else |T| * c_v / |h| := by
    split_ifs <;> [exact le_rfl; exact div_nonneg (mul_nonneg (abs_nonneg T) hV.cv_nonneg)
      (abs_nonneg h)]
  have hexp : Real.exp (-β * |(j - k : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k : ℝ)])
  refine h1.trans ?_
  calc
    (if h = 0 then 0 else |T| * c_v / |h|) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket (j - k)) ^ α ≤
        (if h = 0 then 0 else |T| * c_v / |h|) * 1 / 1 :=
      div_le_div₀ (mul_nonneg hC zero_le_one)
        (mul_le_mul_of_nonneg_left hexp hC) zero_lt_one (one_le_japaneseBracket_pow _ α)
    _ = if h = 0 then 0 else |T| * c_v / |h| := by ring

private lemma mdKernel_row_summable (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h T : ℝ) (j : ℤ) :
    Summable (fun k : ℤ ↦ ‖mdKernel V h T j k‖) :=
  summable_of_ne_finset_zero (s := {-j}) fun k hk ↦ by
    have hne : j ≠ -k := fun heq ↦ hk (Finset.mem_singleton.mpr (by omega))
    simp [mdKernel, hne]

private lemma mdKernel_col_summable (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h T : ℝ) (k : ℤ) :
    Summable (fun j : ℤ ↦ ‖mdKernel V h T j k‖) :=
  summable_of_ne_finset_zero (s := {-k}) fun j hj ↦ by
    have hne : j ≠ -k := fun heq ↦ hj (Finset.mem_singleton.mpr heq)
    simp [mdKernel, hne]

private lemma mdKernel_row_tsum_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (j : ℤ) :
    (∑' k : ℤ, ‖mdKernel V h T j k‖) ≤ if h = 0 then 0 else |T| * c_v / |h| := by
  rw [tsum_eq_single (-j)]
  · exact norm_mdKernel_le_const hV h T j (-j)
  · intro k hk
    have hne : j ≠ -k := fun heq ↦ hk (by omega)
    simp [mdKernel, hne]

private lemma mdKernel_col_tsum_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (k : ℤ) :
    (∑' j : ℤ, ‖mdKernel V h T j k‖) ≤ if h = 0 then 0 else |T| * c_v / |h| := by
  rw [tsum_eq_single (-k)]
  · exact norm_mdKernel_le_const hV h T (-k) k
  · intro j hj; simp [mdKernel, hj]

/-- The anti-diagonal resonant monodromy term $\mathcal{M}^{(d)}(T)$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$ with $(j, k)$-entry
$\delta_{-j, k} \frac{\exp(T k^2 / (ih))}{ih} \int_0^T v_{-2k}(\tau)\,d\tau$. -/
noncomputable def monodromyMdAt (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  let C : ℝ := if h = 0 then 0 else |T| * c_v / |h|
  have hC : 0 ≤ C := by
    dsimp only [C]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (abs_nonneg T) hV.cv_nonneg) (abs_nonneg h)
  mkSchurCLM (mdKernel V h T) hC hC (mdKernel_row_summable V h T)
    (mdKernel_row_tsum_le hV h T) (mdKernel_col_summable V h T) (mdKernel_col_tsum_le hV h T)

/-- The time-$2\pi$ anti-diagonal resonant monodromy term
$\mathcal{M}^{(d)} = \mathcal{M}^{(d)}(2\pi)$. -/
noncomputable def monodromyMd (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  monodromyMdAt V hV h (2 * Real.pi)

lemma monodromyMd_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) :
    monodromyMd V hV h = monodromyMdAt V hV h (2 * Real.pi) := by rfl

@[simp, grind =]
theorem seqMatrixEntry_monodromyMdAt (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromyMdAt V hV h T) j k =
      if j = -k then
        (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) / (Complex.I * (h : ℂ))) *
          ∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k) τ
      else 0 :=
  seqMatrixEntry_mkSchurCLM _ _ _ _ _ _ _ j k

@[simp, grind =]
theorem seqMatrixEntry_monodromyMd (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromyMd V hV h) j k =
      if j = -k then
        (Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) /
          (Complex.I * (h : ℂ))) *
          ∫ τ in (0 : ℝ)..(2 * Real.pi), spatialFourierCoeff V (-2 * k) τ
      else 0 := by
  rw [monodromyMd_def, seqMatrixEntry_monodromyMdAt]; norm_cast

/-- Adjoint identity at $t = -2\pi$ for the anti-diagonal resonant term:
$(\mathcal{M}^{(d)}(2\pi))^* = \mathcal{M}^{(d)}(-2\pi)$. -/
theorem adjoint_monodromyMdAt (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h : ℝ) :
    ContinuousLinearMap.adjoint (monodromyMdAt V hV h (2 * Real.pi)) =
      monodromyMdAt V hV h (-2 * Real.pi) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_monodromyMdAt, seqMatrixEntry_monodromyMdAt]
  by_cases hjk : j = -k
  · have hkj : k = -j := by omega
    split_ifs
    have hper := (periodic_spatialFourierCoeff hV.periodic_time (-2 * k)).intervalIntegral_add_eq
      (-2 * Real.pi) 0
    have hint_neg :
        (∫ τ in (0 : ℝ)..(-2 * Real.pi), spatialFourierCoeff V (-2 * k) τ) =
          -∫ τ in (0 : ℝ)..(2 * Real.pi), spatialFourierCoeff V (-2 * k) τ := by
      rw [intervalIntegral.integral_symm]
      congr 1
      simpa using hper
    have hconj_int :
        star (∫ τ in (0 : ℝ)..(2 * Real.pi), spatialFourierCoeff V (-2 * j) τ) =
          ∫ τ in (0 : ℝ)..(2 * Real.pi), spatialFourierCoeff V (-2 * k) τ := by
      change conj (∫ τ in (0 : ℝ)..(2 * Real.pi), spatialFourierCoeff V (-2 * j) τ) = _
      rw [← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      change star (spatialFourierCoeff V (-2 * j) τ) = spatialFourierCoeff V (-2 * k) τ
      rw [← spatialFourierCoeff_neg V (-2 * j) τ]
      congr 2; omega
    have hj_sq : (j : ℂ) ^ 2 = (k : ℂ) ^ 2 := by rw [hjk]; push_cast; ring
    have hstar_I : star (Complex.I * (h : ℂ)) = -(Complex.I * (h : ℂ)) := by
      simp [mul_comm]
    rw [star_mul, star_div₀, hstar_I, hconj_int, hint_neg]
    have hph :
        star (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (j : ℂ) ^ 2 / (Complex.I * (h : ℂ)))) =
          Complex.exp ((((-2 * Real.pi : ℝ) : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) := by
      rw [← hj_sq, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring]
      exact monodromyPhase_star h (2 * Real.pi) j
    rw [hph]
    ring
  · have hkj : k ≠ -j := fun heq ↦ hjk (by omega)
    split_ifs with h1
    · exact absurd h1 hkj
    · simp

/-- Decay bound for the matrix entries of $\mathcal{M}^{(d)}(T)$ when $h > 0$. -/
theorem norm_seqMatrixEntry_monodromyMdAt_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v h : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hh : 0 < h)
    (T : ℝ) (j k : ℤ) :
    ‖seqMatrixEntry (monodromyMdAt V hV h T) j k‖ ≤
      (|T| * c_v / h) * Real.exp (-β * |(j - k : ℝ)|) / (japaneseBracket (j - k)) ^ α := by
  have h0 := norm_mdKernel_le hV h T j k
  have hne : h ≠ 0 := hh.ne'
  have habs : |h| = h := abs_of_pos hh
  simpa [monodromyMdAt, seqMatrixEntry_mkSchurCLM, hne, habs] using h0

/-- Decay bound for $\mathcal{M}^{(d)}$ in the form used by the conjugation remainder estimate. -/
theorem norm_seqMatrixEntry_monodromyMd_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v h : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hh : 0 < h)
    (hα : 1 ≤ α) (j k : ℤ) :
    ‖seqMatrixEntry (monodromyMd V hV h) j k‖ ≤
      (4 * Real.pi * c_v / h) * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  by_cases hjk : j = -k
  · have hbase := norm_seqMatrixEntry_monodromyMdAt_le V hV hh (2 * Real.pi) j k
    have h2pi : |2 * Real.pi| = 2 * Real.pi := abs_of_pos Real.two_pi_pos
    rw [← monodromyMd_def, h2pi] at hbase
    have hjb_le : japaneseBracket j + japaneseBracket k ≤ 2 * japaneseBracket (j - k) := by
      have hjk_abs : |(j : ℝ)| = |(k : ℝ)| := by rw [hjk]; simp
      have hdiff_abs : |(j - k : ℝ)| = 2 * |(k : ℝ)| := by
        rw [hjk]; push_cast
        rw [show (-(k : ℝ) - k) = -(2 * (k : ℝ)) by ring, abs_neg, abs_mul, abs_of_pos two_pos]
      simp only [japaneseBracket_def, Int.cast_sub, hjk_abs, hdiff_abs]
      linarith [abs_nonneg (k : ℝ)]
    have hpow_eq : (japaneseBracket (j - k)) ^ α =
        japaneseBracket (j - k) * (japaneseBracket (j - k)) ^ (α - 1) := by
      have : α = (α - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hden_le : (japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ (α - 1) ≤
        2 * (japaneseBracket (j - k)) ^ α := by
      rw [hpow_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hjb_le (japaneseBracket_pow_pos _ _).le
    have hnum_nonneg : 0 ≤ 2 * Real.pi * c_v * Real.exp (-β * |(j - k : ℝ)|) := by
      positivity
    refine hbase.trans ?_
    have hden1 : 0 < (japaneseBracket (j - k)) ^ α := japaneseBracket_pow_pos _ α
    have hden2 : 0 < (japaneseBracket j + japaneseBracket k) *
        (japaneseBracket (j - k)) ^ (α - 1) :=
      mul_pos (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k))
        (japaneseBracket_pow_pos _ _)
    rw [div_le_div_iff₀ hden1 hden2]
    calc
      2 * Real.pi * c_v / h * Real.exp (-β * |(j - k : ℝ)|) *
          ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ (α - 1)) =
          (2 * Real.pi * c_v * Real.exp (-β * |(j - k : ℝ)|) / h) *
            ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ (α - 1)) := by
        ring
      _ ≤ (2 * Real.pi * c_v * Real.exp (-β * |(j - k : ℝ)|) / h) *
            (2 * (japaneseBracket (j - k)) ^ α) :=
        mul_le_mul_of_nonneg_left hden_le (div_nonneg hnum_nonneg hh.le)
      _ = 4 * Real.pi * c_v / h * Real.exp (-β * |(j - k : ℝ)|) *
            (japaneseBracket (j - k)) ^ α := by ring
  · simp only [monodromyMd_def, seqMatrixEntry_monodromyMdAt, hjk, ↓reduceIte, norm_zero]
    exact div_nonneg (mul_nonneg (div_nonneg (by positivity) hh.le)
      (Real.exp_pos _).le) (mul_nonneg (add_pos (japaneseBracket_pos j)
      (japaneseBracket_pos k)).le (japaneseBracket_pow_pos _ _).le)

private noncomputable def mkDecaySchurCLM (K : ℤ → ℤ → ℂ) {α : ℕ} (hα : 2 ≤ α) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ j k : ℤ, ‖K j k‖ ≤ C / (japaneseBracket (j - k)) ^ α) :
    SeqL2 →L[ℂ] SeqL2 :=
  let S : ℝ := C * ∑' m : ℤ, 1 / (japaneseBracket m) ^ α
  have hsum_base : Summable (fun m : ℤ ↦ C * (1 / (japaneseBracket m) ^ α)) :=
    (summable_inv_japaneseBracket_pow hα).mul_left C
  have hrow : ∀ j : ℤ, Summable (fun k : ℤ ↦ ‖K j k‖) := fun j ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hK j k).trans_eq (div_eq_mul_one_div _ _))
      ((Equiv.subLeft j).summable_iff.mpr hsum_base)
  have hcol : ∀ k : ℤ, Summable (fun j : ℤ ↦ ‖K j k‖) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hK j k).trans_eq (div_eq_mul_one_div _ _))
      ((Equiv.subRight k).summable_iff.mpr hsum_base)
  have hS : 0 ≤ S := mul_nonneg hC (tsum_nonneg fun _ ↦ div_nonneg zero_le_one
    (japaneseBracket_pow_pos _ α).le)
  have hC₁ : ∀ j : ℤ, (∑' k : ℤ, ‖K j k‖) ≤ S := fun j ↦
    ((hrow j).tsum_le_tsum (fun k ↦ (hK j k).trans_eq (div_eq_mul_one_div _ _))
      ((Equiv.subLeft j).summable_iff.mpr hsum_base)).trans_eq <| by
        have hts := (Equiv.subLeft j).tsum_eq (fun m ↦ C * (1 / (japaneseBracket m) ^ α))
        simpa [Function.comp_def, S, tsum_mul_left] using hts
  have hC₂ : ∀ k : ℤ, (∑' j : ℤ, ‖K j k‖) ≤ S := fun k ↦
    ((hcol k).tsum_le_tsum (fun j ↦ (hK j k).trans_eq (div_eq_mul_one_div _ _))
      ((Equiv.subRight k).summable_iff.mpr hsum_base)).trans_eq <| by
        have hts := (Equiv.subRight k).tsum_eq (fun m ↦ C * (1 / (japaneseBracket m) ^ α))
        simpa [Function.comp_def, S, tsum_mul_left] using hts
  mkSchurCLM K hS hS hrow hC₁ hcol hC₂

private noncomputable def m1Kernel (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h T : ℝ) (j k : ℤ) : ℂ :=
  if j ^ 2 = k ^ 2 then 0
  else
    spatialFourierCoeff V (j - k) 0 *
      (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
        Complex.exp (((T : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
      ((k : ℂ) ^ 2 - (j : ℂ) ^ 2)

private lemma norm_m1Kernel_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (j k : ℤ) :
    ‖m1Kernel V h T j k‖ ≤
      6 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) := by
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  by_cases hsq : j ^ 2 = k ^ 2
  · simp only [m1Kernel, hsq, ↓reduceIte, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)).le
        (japaneseBracket_pow_pos _ α).le)
  · simp only [m1Kernel, hsq, ↓reduceIte]
    have hcoeff := hV.norm_spatialFourierCoeff_le (j - k) 0
    simp only [Int.cast_sub] at hcoeff
    have hphase :
        ‖Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
            Complex.exp (((T : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [monodromyPhase_norm, monodromyPhase_norm]; norm_num)
    have hdiv :
        (1 : ℝ) / ‖(k : ℂ) ^ 2 - (j : ℂ) ^ 2‖ ≤ 3 / (japaneseBracket j + japaneseBracket k) := by
      have hnorm_eq : ‖(k : ℂ) ^ 2 - (j : ℂ) ^ 2‖ = |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
        have hcast : ((k : ℂ) ^ 2 - (j : ℂ) ^ 2) = (((k : ℝ) ^ 2 - (j : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm_eq]
      exact inv_abs_sq_sub_sq_le_of_sq_ne hsq
    rw [norm_div, norm_mul, div_eq_mul_one_div]
    calc
      ‖spatialFourierCoeff V (j - k) 0‖ *
          ‖Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
            Complex.exp (((T : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))‖ *
          (1 / ‖(k : ℂ) ^ 2 - (j : ℂ) ^ 2‖) ≤
          (c_v * Real.exp (-β * |(j : ℝ) - (k : ℝ)|) / (japaneseBracket (j - k)) ^ α) * 2 *
            (3 / (japaneseBracket j + japaneseBracket k)) := by
        refine mul_le_mul (mul_le_mul hcoeff hphase (norm_nonneg _)
          (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
            (japaneseBracket_pow_pos _ α).le)) hdiv (one_div_nonneg.mpr (norm_nonneg _))
          (mul_nonneg (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
            (japaneseBracket_pow_pos _ α).le) zero_le_two)
      _ = 6 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
            ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) := by
        have hne1 : (japaneseBracket (j - k)) ^ α ≠ 0 := (japaneseBracket_pow_pos _ α).ne'
        have hne2 : japaneseBracket j + japaneseBracket k ≠ 0 :=
          (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)).ne'
        field_simp [hne1, hne2]; ring

private lemma norm_m1Kernel_decay_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (h T : ℝ) (j k : ℤ) :
    ‖m1Kernel V h T j k‖ ≤ 6 * c_v / (japaneseBracket (j - k)) ^ α := by
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  refine (norm_m1Kernel_le hV h T j k).trans ?_
  have hexp : Real.exp (-β * |(j - k : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k : ℝ)])
  have hjb : 1 ≤ japaneseBracket j + japaneseBracket k := by
    linarith [one_le_japaneseBracket j, one_le_japaneseBracket k]
  calc
    6 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) ≤
        6 * c_v * 1 / (1 * (japaneseBracket (j - k)) ^ α) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp (by positivity))
        (by simpa using japaneseBracket_pow_pos (j - k) α)
        (mul_le_mul_of_nonneg_right hjb (japaneseBracket_pow_pos _ α).le)
    _ = 6 * c_v / (japaneseBracket (j - k)) ^ α := by ring

/-- The first-order non-resonant monodromy correction $\mathcal{M}^{(1)}(T)$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def monodromyM1At (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h T : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  mkDecaySchurCLM (m1Kernel V h T) hα (by have hcv := hV.cv_nonneg; positivity)
    (norm_m1Kernel_decay_le hV h T)

/-- The time-$2\pi$ first-order non-resonant monodromy correction
$\mathcal{M}^{(1)} = \mathcal{M}^{(1)}(2\pi)$. -/
noncomputable def monodromyM1 (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  monodromyM1At V hV hα h (2 * Real.pi)

lemma monodromyM1_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) :
    monodromyM1 V hV hα h = monodromyM1At V hV hα h (2 * Real.pi) := by rfl

@[simp, grind =]
theorem seqMatrixEntry_monodromyM1At (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h T : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromyM1At V hV hα h T) j k =
      if j ^ 2 = k ^ 2 then 0
      else
        spatialFourierCoeff V (j - k) 0 *
          (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
            Complex.exp (((T : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
          ((k : ℂ) ^ 2 - (j : ℂ) ^ 2) :=
  seqMatrixEntry_mkSchurCLM _ _ _ _ _ _ _ j k

@[simp, grind =]
theorem seqMatrixEntry_monodromyM1 (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromyM1 V hV hα h) j k =
      if j ^ 2 = k ^ 2 then 0
      else
        spatialFourierCoeff V (j - k) 0 *
          (Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
            Complex.exp (((2 * Real.pi : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
          ((k : ℂ) ^ 2 - (j : ℂ) ^ 2) := by
  rw [monodromyM1_def, seqMatrixEntry_monodromyM1At]; norm_cast

/-- Adjoint time-reversal symmetry $(\mathcal{M}^{(1)}(T))^* = \mathcal{M}^{(1)}(-T)$. -/
theorem adjoint_monodromyM1At_eq (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h T : ℝ) :
    ContinuousLinearMap.adjoint (monodromyM1At V hV hα h T) =
      monodromyM1At V hV hα h (-T) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_monodromyM1At, seqMatrixEntry_monodromyM1At]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · have hcoeff : star (spatialFourierCoeff V (k - j) 0) = spatialFourierCoeff V (j - k) 0 := by
      rw [← spatialFourierCoeff_neg, neg_sub]
    have hden : star ((j : ℂ) ^ 2 - (k : ℂ) ^ 2) = -((k : ℂ) ^ 2 - (j : ℂ) ^ 2) := by
      simp
    rw [star_div₀, star_mul, star_sub, hcoeff, hden, monodromyPhase_star, monodromyPhase_star,
      div_neg]
    ring

/-- Time-$2\pi$ adjoint relation $(\mathcal{M}^{(1)}(2\pi))^* = \mathcal{M}^{(1)}(-2\pi)$. -/
theorem adjoint_monodromyM1At (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) :
    ContinuousLinearMap.adjoint (monodromyM1At V hV hα h (2 * Real.pi)) =
      monodromyM1At V hV hα h (-2 * Real.pi) := by
  simpa [neg_mul] using adjoint_monodromyM1At_eq V hV hα h (2 * Real.pi)

/-- Decay bound for the matrix entries of $\mathcal{M}^{(1)}(T)$. -/
theorem norm_seqMatrixEntry_monodromyM1At_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h T : ℝ)
    (j k : ℤ) :
    ‖seqMatrixEntry (monodromyM1At V hV hα h T) j k‖ ≤
      6 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) := by
  simpa [monodromyM1At, mkDecaySchurCLM] using norm_m1Kernel_le hV h T j k

/-- Decay bound for the matrix entries of $\mathcal{M}^{(1)}$. -/
theorem norm_seqMatrixEntry_monodromyM1_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ)
    (j k : ℤ) :
    ‖seqMatrixEntry (monodromyM1 V hV hα h) j k‖ ≤
      6 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) :=
  norm_seqMatrixEntry_monodromyM1At_le V hV hα h (2 * Real.pi) j k

/-! ### 2. Skew-adjoint homological generator $G$ and entry bounds -/

private noncomputable def gKernel (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (j k : ℤ) : ℂ :=
  if j ^ 2 = k ^ 2 then 0 else spatialFourierCoeff V (j - k) 0 / ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)

private lemma norm_gKernel_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (j k : ℤ) :
    ‖gKernel V j k‖ ≤
      3 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) := by
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  by_cases hsq : j ^ 2 = k ^ 2
  · simp only [gKernel, hsq, ↓reduceIte, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)).le
        (japaneseBracket_pow_pos _ α).le)
  · simp only [gKernel, hsq, ↓reduceIte]
    have hcoeff := hV.norm_spatialFourierCoeff_le (j - k) 0
    simp only [Int.cast_sub] at hcoeff
    have hdiv :
        (1 : ℝ) / ‖(j : ℂ) ^ 2 - (k : ℂ) ^ 2‖ ≤ 3 / (japaneseBracket j + japaneseBracket k) := by
      have hnorm_eq : ‖(j : ℂ) ^ 2 - (k : ℂ) ^ 2‖ = |(j : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
        have hcast : ((j : ℂ) ^ 2 - (k : ℂ) ^ 2) = (((j : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]
      exact inv_abs_sq_sub_sq_le_of_sq_ne hsq
    rw [norm_div, div_eq_mul_one_div]
    calc
      ‖spatialFourierCoeff V (j - k) 0‖ * (1 / ‖(j : ℂ) ^ 2 - (k : ℂ) ^ 2‖) ≤
          (c_v * Real.exp (-β * |(j : ℝ) - (k : ℝ)|) / (japaneseBracket (j - k)) ^ α) *
            (3 / (japaneseBracket j + japaneseBracket k)) :=
        mul_le_mul hcoeff hdiv (one_div_nonneg.mpr (norm_nonneg _))
          (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le) (japaneseBracket_pow_pos _ α).le)
      _ = 3 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
            ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) := by
        rw [div_mul_div_comm]; ring

private lemma norm_gKernel_decay_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (j k : ℤ) :
    ‖gKernel V j k‖ ≤ 3 * c_v / (japaneseBracket (j - k)) ^ α := by
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  refine (norm_gKernel_le hV j k).trans ?_
  have hexp : Real.exp (-β * |(j - k : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k : ℝ)])
  have hjb : 1 ≤ japaneseBracket j + japaneseBracket k := by
    linarith [one_le_japaneseBracket j, one_le_japaneseBracket k]
  calc
    3 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) ≤
        3 * c_v * 1 / (1 * (japaneseBracket (j - k)) ^ α) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp (by positivity))
        (by simpa using japaneseBracket_pow_pos (j - k) α)
        (mul_le_mul_of_nonneg_right hjb (japaneseBracket_pow_pos _ α).le)
    _ = 3 * c_v / (japaneseBracket (j - k)) ^ α := by ring

/-- The skew-adjoint homological generator $G$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ with matrix
entries $G_{jk} = v_{j-k}(0) / (j^2 - k^2)$ for $j^2 \ne k^2$ and $0$ otherwise. -/
noncomputable def homologicalGen (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) : SeqL2 →L[ℂ] SeqL2 :=
  mkDecaySchurCLM (gKernel V) hα (by have hcv := hV.cv_nonneg; positivity)
    (norm_gKernel_decay_le hV)

@[simp, grind =]
theorem seqMatrixEntry_homologicalGen (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (j k : ℤ) :
    seqMatrixEntry (homologicalGen V hV hα) j k =
      if j ^ 2 = k ^ 2 then 0
      else spatialFourierCoeff V (j - k) 0 / ((j : ℂ) ^ 2 - (k : ℂ) ^ 2) :=
  seqMatrixEntry_mkSchurCLM _ _ _ _ _ _ _ j k

/-- Anti-selfadjointness of the homological generator: $G^* = -G$. -/
theorem adjoint_homologicalGen (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) :
    ContinuousLinearMap.adjoint (homologicalGen V hV hα) = -homologicalGen V hV hα := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_neg, seqMatrixEntry_homologicalGen,
    seqMatrixEntry_homologicalGen]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · have hcoeff : star (spatialFourierCoeff V (k - j) 0) = spatialFourierCoeff V (j - k) 0 := by
      rw [← spatialFourierCoeff_neg, neg_sub]
    have hden : star ((k : ℂ) ^ 2 - (j : ℂ) ^ 2) = -((j : ℂ) ^ 2 - (k : ℂ) ^ 2) := by
      simp
    rw [star_div₀, hcoeff, hden, div_neg]

/-- Matrix-entry decay estimate for the homological generator $G$. -/
theorem norm_seqMatrixEntry_homologicalGen_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (j k : ℤ) :
    ‖seqMatrixEntry (homologicalGen V hV hα) j k‖ ≤
      3 * c_v * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α) := by
  simpa [homologicalGen, mkDecaySchurCLM] using norm_gKernel_le hV j k

private lemma norm_seqMatrixEntry_comp_le {A B : SeqL2 →L[ℂ] SeqL2} {C₁ C₂ : ℝ} {ν : ℕ} {β : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hν : 2 ≤ ν) (hβ : 0 ≤ β)
    (hA : ∀ j s : ℤ, ‖seqMatrixEntry A j s‖ ≤
      C₁ * Real.exp (-β * |(j - s : ℝ)|) / (japaneseBracket j * (japaneseBracket (j - s)) ^ ν))
    (hB : ∀ s k : ℤ, ‖seqMatrixEntry B s k‖ ≤
      C₂ * Real.exp (-β * |(s - k : ℝ)|) / (japaneseBracket k * (japaneseBracket (s - k)) ^ ν))
    (j k : ℤ) :
    ‖seqMatrixEntry (A.comp B) j k‖ ≤
      C₁ * C₂ * convConst (ν : ℝ) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν) := by
  rw [seqMatrixEntry_comp]
  have hterm_le : ∀ s : ℤ,
      ‖seqMatrixEntry A j s * seqMatrixEntry B s k‖ ≤
        (C₁ * C₂ / (japaneseBracket j * japaneseBracket k)) *
          (Real.exp (-β * |(j - s : ℝ)| - β * |(s - k : ℝ)|) /
            ((japaneseBracket (j - s)) ^ ν * (japaneseBracket (s - k)) ^ ν)) := fun s ↦ by
    rw [norm_mul]
    have hmul := mul_le_mul (hA j s) (hB s k) (norm_nonneg _)
      (div_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le)
        (mul_pos (japaneseBracket_pos j) (japaneseBracket_pow_pos _ ν)).le)
    refine hmul.trans_eq ?_
    have hexp : Real.exp (-β * |(j - s : ℝ)|) * Real.exp (-β * |(s - k : ℝ)|) =
        Real.exp (-β * |(j - s : ℝ)| - β * |(s - k : ℝ)|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [div_mul_div_comm, mul_mul_mul_comm, hexp]
    ring
  have hsum_maj : Summable (fun s : ℤ ↦
      (C₁ * C₂ / (japaneseBracket j * japaneseBracket k)) *
        (Real.exp (-β * |(j - s : ℝ)| - β * |(s - k : ℝ)|) /
          ((japaneseBracket (j - s)) ^ ν * (japaneseBracket (s - k)) ^ ν))) :=
    (summable_exp_japaneseBracket_pow hν hβ j k).mul_left
      (C₁ * C₂ / (japaneseBracket j * japaneseBracket k))
  have hnorm_sum : Summable (fun s : ℤ ↦ ‖seqMatrixEntry A j s * seqMatrixEntry B s k‖) :=
    (summable_seqMatrixEntry_comp A B j k).norm
  have hconv := tsum_exp_japaneseBracket_pow_le hν hβ j k
  calc
    ‖∑' s : ℤ, seqMatrixEntry A j s * seqMatrixEntry B s k‖ ≤
        ∑' s : ℤ, ‖seqMatrixEntry A j s * seqMatrixEntry B s k‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' s : ℤ, (C₁ * C₂ / (japaneseBracket j * japaneseBracket k)) *
          (Real.exp (-β * |(j - s : ℝ)| - β * |(s - k : ℝ)|) /
            ((japaneseBracket (j - s)) ^ ν * (japaneseBracket (s - k)) ^ ν)) :=
      hnorm_sum.tsum_le_tsum hterm_le hsum_maj
    _ = (C₁ * C₂ / (japaneseBracket j * japaneseBracket k)) *
          ∑' s : ℤ, Real.exp (-β * |(j - s : ℝ)| - β * |(s - k : ℝ)|) /
            ((japaneseBracket (j - s)) ^ ν * (japaneseBracket (s - k)) ^ ν) := tsum_mul_left
    _ ≤ (C₁ * C₂ / (japaneseBracket j * japaneseBracket k)) *
          (convConst (ν : ℝ) * Real.exp (-β * |(j - k : ℝ)|) / (japaneseBracket (j - k)) ^ ν) :=
      mul_le_mul_of_nonneg_left hconv
        (div_nonneg (mul_nonneg hC₁ hC₂) (mul_pos (japaneseBracket_pos j)
          (japaneseBracket_pos k)).le)
    _ = C₁ * C₂ * convConst (ν : ℝ) * Real.exp (-β * |(j - k : ℝ)|) /
          (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν) := by ring

private lemma le_of_add_jb_bound {z : ℂ} {C β : ℝ} {ν : ℕ} {j k : ℤ}
    (hz : ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ ν)) :
    ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) / (japaneseBracket j * (japaneseBracket (j - k)) ^ ν) ∧
    ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      (japaneseBracket k * (japaneseBracket (j - k)) ^ ν) := by
  have hden : 0 < (japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ ν :=
    mul_pos (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)) (japaneseBracket_pow_pos _ ν)
  have hC : 0 ≤ C * Real.exp (-β * |(j - k : ℝ)|) :=
    (mul_nonneg ((norm_nonneg z).trans hz) hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
  refine ⟨hz.trans ?_, hz.trans ?_⟩
  · exact div_le_div_of_nonneg_left hC
      (mul_pos (japaneseBracket_pos j) (japaneseBracket_pow_pos _ ν))
      (mul_le_mul_of_nonneg_right (by linarith [japaneseBracket_pos k])
        (japaneseBracket_pow_pos _ ν).le)
  · exact div_le_div_of_nonneg_left hC
      (mul_pos (japaneseBracket_pos k) (japaneseBracket_pow_pos _ ν))
      (mul_le_mul_of_nonneg_right (by linarith [japaneseBracket_pos j])
        (japaneseBracket_pow_pos _ ν).le)

private lemma le_of_mul_jb_bound {z : ℂ} {C β : ℝ} {ν : ℕ} {j k : ℤ}
    (hz : ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν)) :
    ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) / (japaneseBracket j * (japaneseBracket (j - k)) ^ ν) ∧
    ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      (japaneseBracket k * (japaneseBracket (j - k)) ^ ν) := by
  have hden : 0 < japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν :=
    mul_pos (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k)) (japaneseBracket_pow_pos _ ν)
  have hC : 0 ≤ C * Real.exp (-β * |(j - k : ℝ)|) :=
    (mul_nonneg ((norm_nonneg z).trans hz) hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
  refine ⟨hz.trans ?_, hz.trans ?_⟩
  · refine div_le_div_of_nonneg_left hC
      (mul_pos (japaneseBracket_pos j) (japaneseBracket_pow_pos _ ν))
      (mul_le_mul_of_nonneg_right ?_ (japaneseBracket_pow_pos _ ν).le)
    calc
      japaneseBracket j = japaneseBracket j * 1 := (mul_one _).symm
      _ ≤ japaneseBracket j * japaneseBracket k :=
        mul_le_mul_of_nonneg_left (one_le_japaneseBracket k) (japaneseBracket_pos j).le
  · refine div_le_div_of_nonneg_left hC
      (mul_pos (japaneseBracket_pos k) (japaneseBracket_pow_pos _ ν))
      (mul_le_mul_of_nonneg_right ?_ (japaneseBracket_pow_pos _ ν).le)
    calc
      japaneseBracket k = 1 * japaneseBracket k := (one_mul _).symm
      _ ≤ japaneseBracket j * japaneseBracket k :=
        mul_le_mul_of_nonneg_right (one_le_japaneseBracket j) (japaneseBracket_pos k).le

/-- Matrix-entry decay estimate for powers $G^n$ ($n \ge 2$) of the homological generator. -/
theorem norm_seqMatrixEntry_homologicalGen_pow_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {n : ℕ}
    (hn : 2 ≤ n) (j k : ℤ) :
    ‖seqMatrixEntry ((homologicalGen V hV hα) ^ n) j k‖ ≤
      (3 * c_v) ^ n * (convConst (α : ℝ)) ^ (n - 1) * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α) := by
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  induction n, hn using Nat.le_induction generalizing j k with
  | base =>
    rw [pow_two]
    change ‖seqMatrixEntry ((homologicalGen V hV hα).comp (homologicalGen V hV hα)) j k‖ ≤ _
    have hcomp := norm_seqMatrixEntry_comp_le (by positivity) (by positivity) hα hV.beta_nonneg
      (fun a b ↦ (le_of_add_jb_bound (norm_seqMatrixEntry_homologicalGen_le V hV hα a b)).1)
      (fun a b ↦ (le_of_add_jb_bound (norm_seqMatrixEntry_homologicalGen_le V hV hα a b)).2)
      j k
    simpa [pow_two, pow_one, mul_assoc] using hcomp
  | succ m hm ih =>
    rw [pow_succ]
    change ‖seqMatrixEntry (((homologicalGen V hV hα) ^ m).comp (homologicalGen V hV hα)) j k‖ ≤ _
    have hC1 : 0 ≤ (3 * c_v) ^ m * (convConst (α : ℝ)) ^ (m - 1) :=
      mul_nonneg (pow_nonneg (by positivity) m) (pow_nonneg (convConst_nonneg _) _)
    have hcomp := norm_seqMatrixEntry_comp_le hC1 (by positivity) hα hV.beta_nonneg
      (fun a b ↦ (le_of_mul_jb_bound (ih a b)).1)
      (fun a b ↦ (le_of_add_jb_bound (norm_seqMatrixEntry_homologicalGen_le V hV hα a b)).2)
      j k
    have hm1 : (m + 1) - 1 = (m - 1) + 1 := by omega
    refine hcomp.trans_eq ?_
    rw [hm1, pow_succ (3 * c_v) m, pow_succ (convConst (α : ℝ)) (m - 1)]
    ring

/-! ### 3. Unitary exponential $S = e^{-G}$, remainders, and conjugation bounds -/

/-- The unitary conjugation operator $S = e^{-G}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def homologicalUnitary (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) : SeqL2 →L[ℂ] SeqL2 :=
  NormedSpace.exp (-homologicalGen V hV hα)

lemma homologicalUnitary_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) :
    homologicalUnitary V hV hα = NormedSpace.exp (-homologicalGen V hV hα) := by rfl

/-- The conjugation operator $S = e^{-G}$ is unitary. -/
theorem homologicalUnitary_mem_unitary (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) :
    homologicalUnitary V hV hα ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  have : NormedAlgebra ℚ (SeqL2 →L[ℂ] SeqL2) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_neg, ContinuousLinearMap.star_eq_adjoint,
    adjoint_homologicalGen V hV hα]

/-- Adjoint identity $(e^{-G})^* = e^G$. -/
theorem adjoint_homologicalUnitary (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) :
    ContinuousLinearMap.adjoint (homologicalUnitary V hV hα) =
      NormedSpace.exp (homologicalGen V hV hα) := by
  rw [homologicalUnitary_def, ← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp,
    star_neg, ContinuousLinearMap.star_eq_adjoint, adjoint_homologicalGen V hV hα, neg_neg]

/-- Second-order remainder $G^+ = e^G - I - G$. -/
noncomputable def homologicalExpRemPos (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) : SeqL2 →L[ℂ] SeqL2 :=
  NormedSpace.exp (homologicalGen V hV hα) - 1 - homologicalGen V hV hα

lemma homologicalExpRemPos_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) :
    homologicalExpRemPos V hV hα =
      NormedSpace.exp (homologicalGen V hV hα) - 1 - homologicalGen V hV hα := by rfl

/-- Second-order remainder $G^- = e^{-G} - I + G$. -/
noncomputable def homologicalExpRemNeg (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) : SeqL2 →L[ℂ] SeqL2 :=
  NormedSpace.exp (-homologicalGen V hV hα) - 1 + homologicalGen V hV hα

lemma homologicalExpRemNeg_def (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) :
    homologicalExpRemNeg V hV hα =
      NormedSpace.exp (-homologicalGen V hV hα) - 1 + homologicalGen V hV hα := by rfl

/-- Explicit constant $c_e(c_v, \alpha)$ bounding the matrix entries of $G^{\pm}$. -/
noncomputable def expRemConst (c_v : ℝ) (α : ℕ) : ℝ :=
  (9 / 2) * c_v ^ 2 * convConst (α : ℝ) * Real.exp (3 * |c_v| * convConst (α : ℝ))

lemma expRemConst_def (c_v : ℝ) (α : ℕ) :
    expRemConst c_v α =
      (9 / 2) * c_v ^ 2 * convConst (α : ℝ) * Real.exp (3 * |c_v| * convConst (α : ℝ)) := by rfl

lemma expRemConst_nonneg (c_v : ℝ) (α : ℕ) : 0 ≤ expRemConst c_v α := by
  rw [expRemConst_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c_v)) (convConst_nonneg _))
    (Real.exp_pos _).le

private noncomputable def seqMatrixEntryCLM (j k : ℤ) : (SeqL2 →L[ℂ] SeqL2) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ seqMatrixEntry T j k
      map_add' := fun T₁ T₂ ↦ seqMatrixEntry_add T₁ T₂ j k
      map_smul' := fun c T ↦ seqMatrixEntry_smul c T j k }
    1 (fun T ↦ by simpa using norm_seqMatrixEntry_le_opNorm T j k)

private lemma norm_exp_sub_one_sub_entry_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (j k : ℤ) :
    ‖seqMatrixEntry
        (NormedSpace.exp ((s : ℂ) • homologicalGen V hV hα) - 1 -
          (s : ℂ) • homologicalGen V hV hα) j k‖ ≤
      expRemConst c_v α * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α) := by
  let G := homologicalGen V hV hα
  let T := (s : ℂ) • G
  have hhas_exp : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • T ^ n) (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T
  have hhas_rem :
      HasSum (fun n : ℕ ↦ (Nat.factorial (n + 2) : ℂ)⁻¹ • T ^ (n + 2))
        (NormedSpace.exp T - 1 - T) := by
    have h01 : ∑ i ∈ Finset.range 2, (Nat.factorial i : ℂ)⁻¹ • T ^ i = 1 + T := by
      simp [Finset.sum_range_succ]
    simpa [h01, sub_sub] using (hasSum_nat_add_iff' 2).mpr hhas_exp
  have hhas_entry :
      HasSum (fun n : ℕ ↦ (Nat.factorial (n + 2) : ℂ)⁻¹ * seqMatrixEntry (T ^ (n + 2)) j k)
        (seqMatrixEntry (NormedSpace.exp T - 1 - T) j k) := by
    have hm := hhas_rem.map (seqMatrixEntryCLM j k) (seqMatrixEntryCLM j k).continuous
    refine hm.congr_fun fun n ↦ ?_
    rw [Function.comp_apply]
    exact (seqMatrixEntry_smul _ _ _ _).symm
  let w : ℝ := Real.exp (-β * |(j - k : ℝ)|) /
    (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α)
  have hw : 0 ≤ w := div_nonneg (Real.exp_pos _).le
    (mul_nonneg (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k)).le
      (japaneseBracket_pow_pos _ α).le)
  have hs_abs : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> simp
  have hT_pow : ∀ n : ℕ, ‖seqMatrixEntry (T ^ (n + 2)) j k‖ =
      ‖seqMatrixEntry (G ^ (n + 2)) j k‖ := fun n ↦ by
    have hpow_gen : ∀ m : ℕ, T ^ m = (s : ℂ) ^ m • G ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        dsimp only [T]
        rw [pow_succ, pow_succ, ih, pow_succ, smul_mul_smul_comm]
    rw [hpow_gen (n + 2), seqMatrixEntry_smul, norm_mul, norm_pow, hs_abs, one_pow, one_mul]
  let A : ℝ := (9 / 2) * c_v ^ 2 * convConst (α : ℝ)
  let x : ℝ := 3 * |c_v| * convConst (α : ℝ)
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  have hbound : ∀ n : ℕ,
      ‖(Nat.factorial (n + 2) : ℂ)⁻¹ * seqMatrixEntry (T ^ (n + 2)) j k‖ ≤
        (A * w) * (x ^ n / (Nat.factorial n : ℝ)) :=
    fun n ↦ by
      rw [norm_mul, hT_pow n, norm_inv, Complex.norm_natCast]
      have hg := norm_seqMatrixEntry_homologicalGen_pow_le V hV hα (by omega : 2 ≤ n + 2) j k
      have h2fac : (2 : ℝ) * (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 2) : ℝ) := by
        have hnat : 2 * Nat.factorial n ≤ Nat.factorial (n + 2) := by
          rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        exact_mod_cast hnat
      have hfac_inv : (Nat.factorial (n + 2) : ℝ)⁻¹ ≤ (2 * (Nat.factorial n : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos two_pos (by exact_mod_cast Nat.factorial_pos n)) h2fac
      have hcv_abs : |c_v| = c_v := abs_of_nonneg hcv
      calc
        (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖seqMatrixEntry (G ^ (n + 2)) j k‖ ≤
            (Nat.factorial (n + 2) : ℝ)⁻¹ *
              ((3 * c_v) ^ (n + 2) * (convConst (α : ℝ)) ^ (n + 1) * w) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
          simpa [w, mul_div_assoc'] using hg
        _ ≤ (2 * (Nat.factorial n : ℝ))⁻¹ *
              ((3 * c_v) ^ (n + 2) * (convConst (α : ℝ)) ^ (n + 1) * w) :=
          mul_le_mul_of_nonneg_right hfac_inv
            (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
              (pow_nonneg (convConst_nonneg _) _)) hw)
        _ = (A * w) * (x ^ n / (Nat.factorial n : ℝ)) := by
          simp only [A, x, hcv_abs, pow_add, pow_two, pow_one]
          ring
  have hhas_real :
      HasSum (fun n : ℕ ↦ (A * w) * (x ^ n / (Nat.factorial n : ℝ))) ((A * w) * Real.exp x) := by
    have hexp : HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
    exact hexp.mul_left (A * w)
  have hsum_norm :
      Summable (fun n : ℕ ↦
        ‖(Nat.factorial (n + 2) : ℂ)⁻¹ * seqMatrixEntry (T ^ (n + 2)) j k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hhas_real.summable
  rw [← hhas_entry.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine (hsum_norm.tsum_le_tsum hbound hhas_real.summable).trans_eq ?_
  rw [hhas_real.tsum_eq]
  simp only [A, x, expRemConst_def, w]
  ring

/-- Matrix-entry remainder bound for $G^+ = e^G - I - G$. -/
theorem norm_seqMatrixEntry_homologicalExpRemPos_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (j k : ℤ) :
    ‖seqMatrixEntry (homologicalExpRemPos V hV hα) j k‖ ≤
      expRemConst c_v α * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α) := by
  simpa [homologicalExpRemPos_def] using
    norm_exp_sub_one_sub_entry_le V hV hα 1 (Or.inl rfl) j k

/-- Matrix-entry remainder bound for $G^- = e^{-G} - I + G$. -/
theorem norm_seqMatrixEntry_homologicalExpRemNeg_le (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (j k : ℤ) :
    ‖seqMatrixEntry (homologicalExpRemNeg V hV hα) j k‖ ≤
      expRemConst c_v α * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α) := by
  have h := norm_exp_sub_one_sub_entry_le V hV hα (-1) (Or.inr rfl) j k
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at h
  simpa [homologicalExpRemNeg_def] using h

/-- Exact homological cancellation for general period $T$:
$\mathcal{M}^{(1)}(T) - \mathcal{M}^{(0)}(T) G + G \mathcal{M}^{(0)}(T) = 0$. -/
theorem monodromyM1At_sub_comm_homologicalGen (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h T : ℝ) :
    monodromyM1At V hV hα h T - (monodromyM0At h T).comp (homologicalGen V hV hα) +
      (homologicalGen V hV hα).comp (monodromyM0At h T) = 0 := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_add, seqMatrixEntry_sub, seqMatrixEntry_zero, seqMatrixEntry_comp,
    seqMatrixEntry_comp, seqMatrixEntry_monodromyM1At]
  have hleft :
      (∑' s : ℤ, seqMatrixEntry (monodromyM0At h T) j s *
          seqMatrixEntry (homologicalGen V hV hα) s k) =
        Complex.exp (((T : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ))) *
          seqMatrixEntry (homologicalGen V hV hα) j k := by
    rw [tsum_eq_single j]
    · simp
    · intro s hs; simp [seqMatrixEntry_monodromyM0At, hs.symm]
  have hright :
      (∑' s : ℤ, seqMatrixEntry (homologicalGen V hV hα) j s *
          seqMatrixEntry (monodromyM0At h T) s k) =
        seqMatrixEntry (homologicalGen V hV hα) j k *
          Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) := by
    rw [tsum_eq_single k]
    · simp
    · intro s hs; simp [seqMatrixEntry_monodromyM0At, hs]
  rw [hleft, hright, seqMatrixEntry_homologicalGen]
  by_cases hsq : j ^ 2 = k ^ 2
  · simp [hsq]
  · simp only [hsq, ↓reduceIte]
    have hden : ((j : ℂ) ^ 2 - (k : ℂ) ^ 2) ≠ 0 := by
      intro heq
      apply hsq
      have hsub : ((j ^ 2 - k ^ 2 : ℤ) : ℂ) = 0 := by simpa using heq
      have hsub' : j ^ 2 - k ^ 2 = 0 := by exact_mod_cast hsub
      omega
    have hden' : ((k : ℂ) ^ 2 - (j : ℂ) ^ 2) ≠ 0 := by
      intro heq; apply hden; linear_combination -heq
    field_simp [hden, hden']
    ring

/-- Exact homological cancellation at $T = 2\pi$:
$\mathcal{M}^{(1)} - \mathcal{M}^{(0)} G + G \mathcal{M}^{(0)} = 0$. -/
theorem monodromyM1_sub_comm_homologicalGen (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ) :
    monodromyM1 V hV hα h - (monodromyM0 h).comp (homologicalGen V hV hα) +
      (homologicalGen V hV hα).comp (monodromyM0 h) = 0 :=
  monodromyM1At_sub_comm_homologicalGen V hV hα h (2 * Real.pi)

/-- Explicit remainder constant in the unitary conjugation estimate for $S^* \mathcal{M} S$. -/
noncomputable def conjRemConst (c_v h : ℝ) (α : ℕ) (c_M : ℝ) : ℝ :=
  let C_e := expRemConst c_v α
  let C_G := 3 * |c_v| + 2 * C_e
  let C_R := 4 * Real.pi * |c_v| / |h| + 6 * |c_v| + 2 * max c_M 0
  let c_nu := convConst ((α - 1 : ℕ) : ℝ)
  max c_M 0 + 2 * C_e + 2 * C_R * C_G * c_nu + C_G ^ 2 * c_nu + C_G ^ 2 * C_R * c_nu ^ 2

lemma conjRemConst_nonneg (c_v h : ℝ) (α : ℕ) (c_M : ℝ) : 0 ≤ conjRemConst c_v h α c_M := by
  dsimp only [conjRemConst]
  have hCe := expRemConst_nonneg c_v α
  have hcnu := convConst_nonneg ((α - 1 : ℕ) : ℝ)
  positivity

private lemma step_alpha_sub_one_bound {z : ℂ} {C β : ℝ} {α : ℕ} {j k : ℤ}
    (hz : ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α)) :
    ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hden : 0 < (japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ α :=
    mul_pos (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)) (japaneseBracket_pow_pos _ α)
  have hnum : 0 ≤ C * Real.exp (-β * |(j - k : ℝ)|) :=
    (mul_nonneg ((norm_nonneg z).trans hz) hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
  refine hz.trans (div_le_div_of_nonneg_left hnum
    (mul_pos (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k))
      (japaneseBracket_pow_pos _ _)) ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_japaneseBracket _) (Nat.sub_le α 1))
    (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)).le

private lemma step_alpha_sub_one_mul_bound {z : ℂ} {C β : ℝ} {α : ℕ} {j k : ℤ}
    (hz : ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α)) :
    ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hden : 0 < japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ α :=
    mul_pos (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k)) (japaneseBracket_pow_pos _ α)
  have hnum : 0 ≤ C * Real.exp (-β * |(j - k : ℝ)|) :=
    (mul_nonneg ((norm_nonneg z).trans hz) hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
  refine hz.trans (div_le_div_of_nonneg_left hnum
    (mul_pos (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k))
      (japaneseBracket_pow_pos _ _)) ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_japaneseBracket _) (Nat.sub_le α 1))
    (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k)).le

private lemma mul_to_add_jb_bound {z : ℂ} {C β : ℝ} {ν : ℕ} {j k : ℤ}
    (hz : ‖z‖ ≤ C * Real.exp (-β * |(j - k : ℝ)|) /
      (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν)) :
    ‖z‖ ≤ (2 * C) * Real.exp (-β * |(j - k : ℝ)|) /
      ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ ν) := by
  have hden1 : 0 < japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν :=
    mul_pos (mul_pos (japaneseBracket_pos j) (japaneseBracket_pos k)) (japaneseBracket_pow_pos _ ν)
  have hnum : 0 ≤ C * Real.exp (-β * |(j - k : ℝ)|) :=
    (mul_nonneg ((norm_nonneg z).trans hz) hden1.le).trans_eq (div_mul_cancel₀ _ hden1.ne')
  have hj_ge : 1 ≤ japaneseBracket j := one_le_japaneseBracket j
  have hk_ge : 1 ≤ japaneseBracket k := one_le_japaneseBracket k
  have hjb :
      japaneseBracket j + japaneseBracket k ≤ 2 * (japaneseBracket j * japaneseBracket k) := by
    nlinarith
  have hden2 : 0 < (japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ ν :=
    mul_pos (add_pos (japaneseBracket_pos j) (japaneseBracket_pos k)) (japaneseBracket_pow_pos _ ν)
  refine hz.trans ?_
  rw [div_le_div_iff₀ hden1 hden2]
  calc
    C * Real.exp (-β * |(j - k : ℝ)|) *
        ((japaneseBracket j + japaneseBracket k) * (japaneseBracket (j - k)) ^ ν) ≤
        C * Real.exp (-β * |(j - k : ℝ)|) *
          (2 * (japaneseBracket j * japaneseBracket k) * (japaneseBracket (j - k)) ^ ν) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hjb (japaneseBracket_pow_pos _ ν).le) hnum
    _ = 2 * C * Real.exp (-β * |(j - k : ℝ)|) *
          (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ ν) := by ring

private lemma norm_seqMatrixEntry_monodromyM0_comp_le (h : ℝ) (A : SeqL2 →L[ℂ] SeqL2)
    (j k : ℤ) : ‖seqMatrixEntry ((monodromyM0 h).comp A) j k‖ = ‖seqMatrixEntry A j k‖ := by
  rw [seqMatrixEntry_comp, tsum_eq_single j]
  · have hph : ‖Complex.exp (((2 * Real.pi : ℂ) * (j : ℂ) ^ 2) / (Complex.I * (h : ℂ)))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using monodromyPhase_norm h (2 * Real.pi) j
    simp only [seqMatrixEntry_monodromyM0, ↓reduceIte, norm_mul, hph, one_mul]
  · intro s hs; simp [seqMatrixEntry_monodromyM0, hs.symm]

private lemma norm_seqMatrixEntry_comp_monodromyM0_le (h : ℝ) (A : SeqL2 →L[ℂ] SeqL2)
    (j k : ℤ) : ‖seqMatrixEntry (A.comp (monodromyM0 h)) j k‖ = ‖seqMatrixEntry A j k‖ := by
  rw [seqMatrixEntry_comp, tsum_eq_single k]
  · have hph : ‖Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using monodromyPhase_norm h (2 * Real.pi) k
    simp only [seqMatrixEntry_monodromyM0, ↓reduceIte, norm_mul, hph, mul_one]
  · intro s hs; simp [seqMatrixEntry_monodromyM0, hs]

/-- Algebraic expansion of the unitary conjugation $S^* \mathcal{M} S$:
$e^G \mathcal{M} e^{-G} - \mathcal{M}^{(0)} - \mathcal{M}^{(d)}$ equals
$\mathcal{K}^{(1)} + \mathcal{K}^{(2)}$. -/
theorem conj_sub_eq_homological_add_rem (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ)
    (M : SeqL2 →L[ℂ] SeqL2) :
    let G := homologicalGen V hV hα
    let Gp := homologicalExpRemPos V hV hα
    let Gm := homologicalExpRemNeg V hV hα
    let M0 := monodromyM0 h
    let Md := monodromyMd V hV h
    let M1 := monodromyM1 V hV hα h
    let M2 := M - M0 - Md - M1
    let R := Md + M1 + M2
    (ContinuousLinearMap.adjoint (homologicalUnitary V hV hα)).comp
        (M.comp (homologicalUnitary V hV hα)) - M0 - Md =
      M2 + M0.comp Gm + Gp.comp M0 + R.comp (-G + Gm) + (G + Gp).comp R +
        ((G + Gp).comp M0).comp (-G + Gm) + ((G + Gp).comp R).comp (-G + Gm) := by
  intro G Gp Gm M0 Md M1 M2 R
  have hS : homologicalUnitary V hV hα = 1 + (-G + Gm) := by
    dsimp only [G, Gm]
    rw [homologicalUnitary_def, homologicalExpRemNeg_def]
    abel
  have hS_adj : ContinuousLinearMap.adjoint (homologicalUnitary V hV hα) = 1 + (G + Gp) := by
    dsimp only [G, Gp]
    rw [adjoint_homologicalUnitary, homologicalExpRemPos_def]
    abel
  have hM : M = M0 + R := by
    dsimp only [R, M2]
    abel
  have hK1 : M1 - M0.comp G + G.comp M0 = 0 :=
    monodromyM1_sub_comm_homologicalGen V hV hα h
  change ContinuousLinearMap.adjoint (homologicalUnitary V hV hα) *
      (M * homologicalUnitary V hV hα) - M0 - Md =
    M2 + M0 * Gm + Gp * M0 + R * (-G + Gm) + (G + Gp) * R +
      ((G + Gp) * M0) * (-G + Gm) + ((G + Gp) * R) * (-G + Gm)
  have h1 : M0 * (-G + Gm) = -(M0 * G) + M0 * Gm := by rw [mul_add, mul_neg]
  have h2 : (G + Gp) * M0 = G * M0 + Gp * M0 := by rw [add_mul]
  have h3 : R - Md = M1 + M2 := by dsimp only [R]; abel
  have hcancel : (R - Md) + M0 * (-G + Gm) + (G + Gp) * M0 = M2 + M0 * Gm + Gp * M0 := by
    rw [h1, h2, h3]
    calc
      M1 + M2 + (-(M0 * G) + M0 * Gm) + (G * M0 + Gp * M0) =
          (M1 - M0 * G + G * M0) + (M2 + M0 * Gm + Gp * M0) := by abel
      _ = M2 + M0 * Gm + Gp * M0 := by rw [show M1 - M0 * G + G * M0 = 0 from hK1, zero_add]
  rw [hS_adj, hS, hM]
  calc
    (1 + (G + Gp)) * ((M0 + R) * (1 + (-G + Gm))) - M0 - Md =
        ((R - Md) + M0 * (-G + Gm) + (G + Gp) * M0) + R * (-G + Gm) + (G + Gp) * R +
          ((G + Gp) * M0) * (-G + Gm) + ((G + Gp) * R) * (-G + Gm) := by
      simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc]; abel
    _ = M2 + M0 * Gm + Gp * M0 + R * (-G + Gm) + (G + Gp) * R +
          ((G + Gp) * M0) * (-G + Gm) + ((G + Gp) * R) * (-G + Gm) := by
      rw [hcancel]

/-- Conjugation remainder estimate: for $h > 0$, $\alpha > 2$, $V \in C^{\alpha,\beta,\gamma}$,
and any operator $\mathcal{M}$ whose third-order remainder
$\mathcal{M}^{(2)} = \mathcal{M} - \mathcal{M}^{(0)} - \mathcal{M}^{(d)} - \mathcal{M}^{(1)}$
satisfies the entry bound with constant $c_M$, the unitarily conjugated operator
$\mathcal{N} = S^* \mathcal{M} S$ differs from $\mathcal{M}^{(0)} + \mathcal{M}^{(d)}$ by a
compact-type remainder controlled uniformly by `conjRemConst c_v h α c_M`. -/
theorem norm_seqMatrixEntry_conj_sub_le
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v h c_M : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hh : 0 < h) (hα : 2 < α)
    (M : SeqL2 →L[ℂ] SeqL2)
    (hM2 : ∀ j k : ℤ,
      ‖seqMatrixEntry (M - monodromyM0 h - monodromyMd V hV h -
        monodromyM1 V hV (Nat.le_of_lt hα) h) j k‖ ≤
          c_M * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)))
    (j k : ℤ) :
    ‖seqMatrixEntry
      ((ContinuousLinearMap.adjoint (homologicalUnitary V hV (Nat.le_of_lt hα))).comp
        (M.comp (homologicalUnitary V hV (Nat.le_of_lt hα))) -
        monodromyM0 h - monodromyMd V hV h) j k‖ ≤
      conjRemConst c_v h α c_M * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hα2 : 2 ≤ α := Nat.le_of_lt hα
  have hα1 : 1 ≤ α := by omega
  have hα_sub : 2 ≤ α - 1 := by omega
  have hcM0 : 0 ≤ c_M := by
    have h00 := hM2 0 0
    simp only [Int.cast_zero, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
      japaneseBracket_zero, one_pow, div_one] at h00
    exact (norm_nonneg _).trans h00
  set G := homologicalGen V hV hα2
  set Gp := homologicalExpRemPos V hV hα2
  set Gm := homologicalExpRemNeg V hV hα2
  set M0 := monodromyM0 h
  set Md := monodromyMd V hV h
  set M1 := monodromyM1 V hV hα2 h
  set M2 := M - M0 - Md - M1
  set R := Md + M1 + M2
  let C_e : ℝ := expRemConst c_v α
  let C_G : ℝ := 3 * c_v + 2 * C_e
  let C_R : ℝ := 4 * Real.pi * c_v / h + 6 * c_v + 2 * c_M
  let c_nu : ℝ := convConst ((α - 1 : ℕ) : ℝ)
  have hcv : 0 ≤ c_v := hV.cv_nonneg
  have hCe0 : 0 ≤ C_e := expRemConst_nonneg c_v α
  have hCG0 : 0 ≤ C_G := by positivity
  have hCR0 : 0 ≤ C_R := by positivity
  have hCG_eq : 3 * |c_v| + 2 * C_e = C_G := by
    simp [C_G, abs_of_nonneg hcv]
  have hCR_eq : 4 * Real.pi * |c_v| / |h| + 6 * |c_v| + 2 * max c_M 0 = C_R := by
    simp [C_R, abs_of_nonneg hcv, abs_of_pos hh, max_eq_left hcM0]
  have hcM_eq : max c_M 0 = c_M := max_eq_left hcM0
  have hconj_const : conjRemConst c_v h α c_M =
      c_M + 2 * C_e + 2 * C_R * C_G * c_nu + C_G ^ 2 * c_nu + C_G ^ 2 * C_R * c_nu ^ 2 := by
    dsimp only [conjRemConst]
    rw [show expRemConst c_v α = C_e from rfl, hCG_eq, hCR_eq, hcM_eq]
  have hGp_mul : ∀ a b : ℤ, ‖seqMatrixEntry Gp a b‖ ≤
      C_e * Real.exp (-β * |(a - b : ℝ)|) /
        (japaneseBracket a * japaneseBracket b * (japaneseBracket (a - b)) ^ (α - 1)) :=
    fun a b ↦ step_alpha_sub_one_mul_bound
      (norm_seqMatrixEntry_homologicalExpRemPos_le V hV hα2 a b)
  have hGm_mul : ∀ a b : ℤ, ‖seqMatrixEntry Gm a b‖ ≤
      C_e * Real.exp (-β * |(a - b : ℝ)|) /
        (japaneseBracket a * japaneseBracket b * (japaneseBracket (a - b)) ^ (α - 1)) :=
    fun a b ↦ step_alpha_sub_one_mul_bound
      (norm_seqMatrixEntry_homologicalExpRemNeg_le V hV hα2 a b)
  have hG_add : ∀ a b : ℤ, ‖seqMatrixEntry G a b‖ ≤
      3 * c_v * Real.exp (-β * |(a - b : ℝ)|) /
        ((japaneseBracket a + japaneseBracket b) * (japaneseBracket (a - b)) ^ (α - 1)) :=
    fun a b ↦ step_alpha_sub_one_bound (norm_seqMatrixEntry_homologicalGen_le V hV hα2 a b)
  have hGp_sum : ∀ a b : ℤ, ‖seqMatrixEntry (G + Gp) a b‖ ≤
      C_G * Real.exp (-β * |(a - b : ℝ)|) /
        ((japaneseBracket a + japaneseBracket b) * (japaneseBracket (a - b)) ^ (α - 1)) := by
    intro a b
    rw [seqMatrixEntry_add]
    refine (norm_add_le _ _).trans ?_
    have h2 := mul_to_add_jb_bound (hGp_mul a b)
    have hadd := add_le_add (hG_add a b) h2
    refine hadd.trans_eq ?_; ring
  have hGm_sum : ∀ a b : ℤ, ‖seqMatrixEntry (-G + Gm) a b‖ ≤
      C_G * Real.exp (-β * |(a - b : ℝ)|) /
        ((japaneseBracket a + japaneseBracket b) * (japaneseBracket (a - b)) ^ (α - 1)) := by
    intro a b
    rw [seqMatrixEntry_add, seqMatrixEntry_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h2 := mul_to_add_jb_bound (hGm_mul a b)
    have hadd := add_le_add (hG_add a b) h2
    refine hadd.trans_eq ?_; ring
  have hR_sum : ∀ a b : ℤ, ‖seqMatrixEntry R a b‖ ≤
      C_R * Real.exp (-β * |(a - b : ℝ)|) /
        ((japaneseBracket a + japaneseBracket b) * (japaneseBracket (a - b)) ^ (α - 1)) := by
    intro a b
    change ‖seqMatrixEntry (Md + M1 + M2) a b‖ ≤ _
    rw [seqMatrixEntry_add, seqMatrixEntry_add]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have h1 := norm_seqMatrixEntry_monodromyMd_le V hV hh hα1 a b
    have h2 := step_alpha_sub_one_bound (norm_seqMatrixEntry_monodromyM1_le V hV hα2 h a b)
    have h3 := mul_to_add_jb_bound (hM2 a b)
    have hadd := add_le_add (add_le_add h1 h2) h3
    refine hadd.trans_eq ?_; ring
  have hM0Gm : ‖seqMatrixEntry (M0.comp Gm) j k‖ ≤
      C_e * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
    rw [norm_seqMatrixEntry_monodromyM0_comp_le]; exact hGm_mul j k
  have hGpM0 : ‖seqMatrixEntry (Gp.comp M0) j k‖ ≤
      C_e * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
    rw [norm_seqMatrixEntry_comp_monodromyM0_le]; exact hGp_mul j k
  have hRGm : ‖seqMatrixEntry (R.comp (-G + Gm)) j k‖ ≤
      C_R * C_G * c_nu * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) :=
    norm_seqMatrixEntry_comp_le hCR0 hCG0 hα_sub hV.beta_nonneg
      (fun a b ↦ (le_of_add_jb_bound (hR_sum a b)).1)
      (fun a b ↦ (le_of_add_jb_bound (hGm_sum a b)).2) j k
  have hGpR : ∀ a b : ℤ, ‖seqMatrixEntry ((G + Gp).comp R) a b‖ ≤
      C_G * C_R * c_nu * Real.exp (-β * |(a - b : ℝ)|) /
        (japaneseBracket a * japaneseBracket b * (japaneseBracket (a - b)) ^ (α - 1)) :=
    fun a b ↦ norm_seqMatrixEntry_comp_le hCG0 hCR0 hα_sub hV.beta_nonneg
      (fun u v ↦ (le_of_add_jb_bound (hGp_sum u v)).1)
      (fun u v ↦ (le_of_add_jb_bound (hR_sum u v)).2) a b
  have hGpM0Gm : ‖seqMatrixEntry (((G + Gp).comp M0).comp (-G + Gm)) j k‖ ≤
      C_G ^ 2 * c_nu * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
    have hleft : ∀ a b : ℤ, ‖seqMatrixEntry ((G + Gp).comp M0) a b‖ ≤
        C_G * Real.exp (-β * |(a - b : ℝ)|) /
          (japaneseBracket a * (japaneseBracket (a - b)) ^ (α - 1)) := fun a b ↦ by
      rw [norm_seqMatrixEntry_comp_monodromyM0_le]
      exact (le_of_add_jb_bound (hGp_sum a b)).1
    simpa [sq] using norm_seqMatrixEntry_comp_le hCG0 hCG0 hα_sub hV.beta_nonneg hleft
      (fun a b ↦ (le_of_add_jb_bound (hGm_sum a b)).2) j k
  have hGpRGm : ‖seqMatrixEntry (((G + Gp).comp R).comp (-G + Gm)) j k‖ ≤
      C_G ^ 2 * C_R * c_nu ^ 2 * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
    have hleft : ∀ a b : ℤ, ‖seqMatrixEntry ((G + Gp).comp R) a b‖ ≤
        C_G * C_R * c_nu * Real.exp (-β * |(a - b : ℝ)|) /
          (japaneseBracket a * (japaneseBracket (a - b)) ^ (α - 1)) :=
      fun a b ↦ (le_of_mul_jb_bound (hGpR a b)).1
    have hmul := norm_seqMatrixEntry_comp_le
      (mul_nonneg (mul_nonneg hCG0 hCR0) (convConst_nonneg _)) hCG0 hα_sub hV.beta_nonneg
      hleft (fun a b ↦ (le_of_add_jb_bound (hGm_sum a b)).2) j k
    refine hmul.trans_eq ?_; ring
  have heq := conj_sub_eq_homological_add_rem V hV hα2 h M
  dsimp only at heq
  rw [heq]
  simp only [seqMatrixEntry_add]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hGpRGm).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) hGpM0Gm) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) (hGpR j k)) le_rfl)
    le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) hRGm) le_rfl)
    le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) hGpM0)
    le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hM2 j k)
    hM0Gm) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl).trans_eq ?_
  rw [hconj_const]
  ring

/-! ### 4. Benchmark verification on the cosine potential -/

/-- Non-degenerate sanity check: on `exampleCosPotential`, the potential is nontrivial
($V(0, 0) = 1$), the homological conjugation operator $S = e^{-G}$ is unitary, and
`norm_seqMatrixEntry_conj_sub_le` controls the unitarily conjugated approximate monodromy
$\mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(1)}$ with remainder constant
`conjRemConst (exp β * 2 ^ α) h α 0`. -/
theorem exampleCosPotential_homological_conjugation {α γ : ℕ} {β h : ℝ}
    (hβ : 0 ≤ β) (hh : 0 < h) (hα : 2 < α) :
    let hV := (isSmoothPotential_exampleCosPotential α γ hβ).2
    let hα2 := Nat.le_of_lt hα
    let M := monodromyM0 h + monodromyMd exampleCosPotential hV h +
      monodromyM1 exampleCosPotential hV hα2 h
    exampleCosPotential 0 0 = 1 ∧
      homologicalUnitary exampleCosPotential hV hα2 ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      ∀ j k : ℤ,
        ‖seqMatrixEntry
          ((ContinuousLinearMap.adjoint (homologicalUnitary exampleCosPotential hV hα2)).comp
            (M.comp (homologicalUnitary exampleCosPotential hV hα2)) -
            monodromyM0 h - monodromyMd exampleCosPotential hV h) j k‖ ≤
          conjRemConst (Real.exp β * 2 ^ α) h α 0 * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  intro hV hα2 M
  refine ⟨(isSmoothPotential_exampleCosPotential α γ hβ).1,
    homologicalUnitary_mem_unitary exampleCosPotential hV hα2, ?_⟩
  refine norm_seqMatrixEntry_conj_sub_le hV hh hα M (fun j k ↦ ?_)
  have hzero : M - monodromyM0 h - monodromyMd exampleCosPotential hV h -
      monodromyM1 exampleCosPotential hV hα2 h = 0 := by
    dsimp only [M]; abel
  rw [hzero, seqMatrixEntry_zero, norm_zero, zero_mul, zero_div]

end Papers.arxiv_2404_06999

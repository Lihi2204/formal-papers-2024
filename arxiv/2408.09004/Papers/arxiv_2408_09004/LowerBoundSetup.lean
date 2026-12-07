module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v2), https://arxiv.org/abs/2408.09004v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.Estimator

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Fourier.Monomial

/-!
# First-Axis Modes, Grid DFT Aliasing, and Finite Mixture Setup for Lower Bounds

This module develops the geometric, spectral, and measure-theoretic ingredients for the Appendix E
excess risk lower bound (`\label{appdx:proof_lower}`, `main.tex:1087-1194`) of `arXiv:2408.09004v2`:
first-axis lattice modes $q r = (q, 0, \dots, 0) \in \mathbb{Z}^d$, repaired Sobolev norm bounds and
scaling weights $\gamma_m$, uniform-grid DFT aliasing at mode $0$, Parseval mode-residual formulas,
and finite weighted Dirac mixtures with product expectations.

## Main declarations

* `Papers.arxiv_2408_09004.axisMode`, `Papers.arxiv_2408_09004.maxNormInt_axisMode`,
  `Papers.arxiv_2408_09004.norm_symmFourierSobolev_sq`,
  `Papers.arxiv_2408_09004.norm_symmFourierSobolev_axisMode_le`,
  `Papers.arxiv_2408_09004.modeScale`.
* `Papers.arxiv_2408_09004.gridDFT_smul_symmFourierSobolev_zero`,
  `Papers.arxiv_2408_09004.norm_dftModeEstimator_zero_sq`,
  `Papers.arxiv_2408_09004.residual_sq_axisMode`,
  `Papers.arxiv_2408_09004.residual_sq_zero_axisMode`,
  `Papers.arxiv_2408_09004.residual_sq_truncated_axisMode`,
  `Papers.arxiv_2408_09004.residual_sq_truncated_zero_axisMode`.
* `Papers.arxiv_2408_09004.diracMix`, `Papers.arxiv_2408_09004.isProbabilityMeasure_diracMix`,
  `Papers.arxiv_2408_09004.ae_diracMix`, `Papers.arxiv_2408_09004.integral_diracMix`,
  `Papers.arxiv_2408_09004.integral_pi_diracMix`,
  `Papers.arxiv_2408_09004.sum_prod_weight_eq_one`,
  `Papers.arxiv_2408_09004.sum_prod_weight_avoid`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`), Appendix E
  (`\label{appdx:proof_lower}`, `main.tex:1100-1155`).

## Formalization Notes

1. **Sobolev $(2\pi)^{2s}$ derivative scaling (`main.tex:1108-1114`)**: On $\mathbb{T}^d$,
   differentiating $\psi_m(x)$ with respect to $x_1$ $k_1$ times introduces $(2\pi m_1)^{k_1}$
   (matching Section 2.3 and Appendix C, `main.tex:666`). Scaling
   $\gamma_m = B / (\sqrt{\frac{18}{35}(s + 1)}\,(2\pi |m|_\infty)^s)$ for $m = (q, 0, \dots, 0)$
   ($q \ge 1$) ensures $\|\gamma_m \psi_m\|_{\mathcal{H}^s} \le B$ for $s \ge 1$ and
   $|\sqrt{2}\gamma_{Nr} / \gamma_0| = \sqrt{2} / (2\pi N)^s \le 1$ for every $B > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

/-! ### 1. First-Axis Lattice Modes and Repaired Sobolev Scaling -/

/-- First-coordinate lattice mode $q r = (q, 0, \dots, 0) \in \mathbb{Z}^d$ (`main.tex:1100`). -/
def axisMode {d : ℕ} (hd : 0 < d) (q : ℕ) : Fin d → ℤ :=
  Pi.single ⟨0, hd⟩ (q : ℤ)

/-- Unfolding equation for `axisMode`. -/
theorem axisMode_def {d : ℕ} (hd : 0 < d) (q : ℕ) :
    axisMode hd q = Pi.single ⟨0, hd⟩ (q : ℤ) := by rfl

/-- At frequency `0`, `axisMode hd 0` is the zero lattice vector. -/
@[simp]
theorem axisMode_zero {d : ℕ} (hd : 0 < d) : axisMode hd 0 = 0 := by simp [axisMode_def]

/-- For $q \ge 1$, `axisMode hd q` is nonzero. -/
theorem axisMode_ne_zero {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : 1 ≤ q) : axisMode hd q ≠ 0 := by
  intro h; have h0 := congrFun h ⟨0, hd⟩
  simp only [axisMode_def, Pi.single_eq_same, Pi.zero_apply, Int.natCast_eq_zero] at h0; omega

/-- The $\ell^\infty$ mode norm of `axisMode hd q` equals `q`. -/
@[simp]
theorem maxNormInt_axisMode {d : ℕ} (hd : 0 < d) (q : ℕ) : maxNormInt (axisMode hd q) = q := by
  refine le_antisymm (maxNormInt_le_iff.2 fun i ↦ ?_)
    (by simpa [axisMode_def] using natAbs_le_maxNormInt (axisMode hd q) ⟨0, hd⟩)
  by_cases hi : i = ⟨0, hd⟩
  · subst hi; simp [axisMode_def]
  · simp [axisMode_def, Pi.single_eq_of_ne hi]

private theorem sobolevModeWeight_neg {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    sobolevModeWeight s (-m) = sobolevModeWeight s m := by
  simp_rw [sobolevModeWeight_def, derivSymbol_neg_eq_conj, RCLike.norm_conj]

private theorem sobolevModeWeight_zero {d : ℕ} (s : ℕ) :
    sobolevModeWeight s (0 : Fin d → ℤ) = 1 := by
  rw [sobolevModeWeight_def, Finset.sum_eq_single (0 : Fin d → Fin (s + 1))]
  · change ‖derivSymbol (0 : Fin d → ℕ) 0‖ ^ 2 = 1; simp
  · intro k _ hk; rw [norm_derivSymbol_sq]
    have ⟨i, hi⟩ : ∃ i : Fin d, (k i).1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext fun i ↦ Fin.ext (hall i))
    have h2k : 2 * (k i).1 ≠ 0 := by omega
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h2k])
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem sobolevModeWeight_axisMode {d : ℕ} (hd : 0 < d) (s q : ℕ) :
    sobolevModeWeight s (axisMode hd q) =
      ∑ r : Fin (s + 1), (2 * Real.pi * (q : ℝ)) ^ (2 * r.1) := by
  rw [sobolevModeWeight_def]
  let i₀ : Fin d := ⟨0, hd⟩
  let emb : Fin (s + 1) → (Fin d → Fin (s + 1)) := fun r ↦ Pi.single i₀ r
  have hinj : Function.Injective emb := fun r₁ r₂ h ↦ by simpa [emb] using congrFun h i₀
  symm; apply Fintype.sum_of_injective emb hinj
  · intro k hk; rw [norm_derivSymbol_sq]
    have ⟨i, hi₀, hik⟩ : ∃ i : Fin d, i ≠ i₀ ∧ (k i).1 ≠ 0 := by
      by_contra hall; push Not at hall; refine hk ⟨k i₀, funext fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp [emb]
      · exact Fin.ext (by simp [emb, Pi.single_eq_of_ne hi, hall i hi])
    have hzero : axisMode hd q i = 0 := by simp [axisMode_def, i₀, Pi.single_eq_of_ne hi₀]
    have h2k : 2 * (k i).1 ≠ 0 := by omega
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero, h2k])
  · intro r; rw [norm_derivSymbol_sq, Finset.prod_eq_single i₀]
    · simp [emb, i₀, axisMode_def]
    · intro i _ hi; simp [emb, Pi.single_eq_of_ne hi]
    · exact fun h ↦ (h (Finset.mem_univ i₀)).elim

private theorem mode_ne_neg_of_ne_zero {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) : m ≠ -m := fun h ↦
  hm <| funext fun i ↦ by have hi := congrFun h i; simp at hi ⊢; omega

/-- Exact squared Sobolev norm of any symmetrized real Fourier mode $\psi_m$:
$\|\psi_m\|_{\mathcal{H}^s}^2 = \mathrm{sobolevModeWeight}\,s\,m$. -/
theorem norm_symmFourierSobolev_sq {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    ‖symmFourierSobolev s m‖ ^ 2 = sobolevModeWeight s m := by
  let z₀ : Fin d → ℤ := 0
  have hsum := SobolevTorus.hasSum_sobolev_norm_sq (symmFourierSobolev s m)
  rw [symmFourierSobolev_toL2] at hsum
  by_cases hm : m = 0
  · subst hm; refine hsum.unique <| (hasSum_ite_eq z₀ (sobolevModeWeight s z₀)).congr_fun fun k ↦ ?_
    rw [realFourierCoeff_symmFourierL2]; by_cases hk : k = z₀ <;> simp [z₀, hk]
  · have hm_neg : m ≠ -m := mode_ne_neg_of_ne_zero hm
    have h1 : HasSum (fun k ↦ sobolevModeWeight s k * ‖realFourierCoeff (symmFourierL2 m) k‖ ^ 2)
        (sobolevModeWeight s m / 2 + sobolevModeWeight s (-m) / 2) := by
      refine ((hasSum_ite_eq m (sobolevModeWeight s m / 2)).add
        (hasSum_ite_eq (-m) (sobolevModeWeight s (-m) / 2))).congr_fun fun k ↦ ?_
      rw [realFourierCoeff_symmFourierL2]; simp only [hm, ↓reduceIte]
      by_cases hk1 : k = m
      · subst hk1; simp [hm_neg]; ring
      · by_cases hk2 : k = -m
        · subst hk2; simp [hm_neg.symm]; ring
        · simp [hk1, hk2]
    rw [hsum.unique h1, sobolevModeWeight_neg]; ring

private theorem norm_symmFourierSobolev_zero {d : ℕ} (s : ℕ) :
    ‖symmFourierSobolev s (0 : Fin d → ℤ)‖ = 1 := by
  have hsq : ‖symmFourierSobolev s (0 : Fin d → ℤ)‖ ^ 2 = 1 := by
    rw [norm_symmFourierSobolev_sq, sobolevModeWeight_zero]
  nlinarith [norm_nonneg (symmFourierSobolev s (0 : Fin d → ℤ))]

/-- Repaired Sobolev norm upper bound for first-axis modes (`main.tex:1108-1114`): for $q \ge 1$,
$\|\psi_{qr}\|_{\mathcal{H}^s} \le \sqrt{s + 1}\,(2\pi q)^s$. -/
theorem norm_symmFourierSobolev_axisMode_le {d : ℕ} (hd : 0 < d) (s : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ‖symmFourierSobolev s (axisMode hd q)‖ ≤
      Real.sqrt ((s : ℝ) + 1) * (2 * Real.pi * (q : ℝ)) ^ s := by
  have hbase : 1 ≤ 2 * Real.pi * (q : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq; nlinarith [Real.two_le_pi]
  have hsq : ‖symmFourierSobolev s (axisMode hd q)‖ ^ 2 ≤
      (Real.sqrt ((s : ℝ) + 1) * (2 * Real.pi * (q : ℝ)) ^ s) ^ 2 := by
    rw [norm_symmFourierSobolev_sq, sobolevModeWeight_axisMode, mul_pow,
      Real.sq_sqrt (by positivity), ← pow_mul, mul_comm s 2]
    exact (Finset.sum_le_sum fun r _ ↦ pow_le_pow_right₀ hbase
      (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.1 r.2))).trans_eq (by simp [Nat.cast_add])
  nlinarith [norm_nonneg (symmFourierSobolev s (axisMode hd q)),
    show 0 ≤ Real.sqrt ((s : ℝ) + 1) * (2 * Real.pi * (q : ℝ)) ^ s by positivity]

/-- Sharp geometric-series Sobolev norm upper bound for first-axis modes when $s, q \ge 1$:
$\|\psi_{qr}\|_{\mathcal{H}^s} \le \sqrt{\frac{18}{35}(s + 1)}\,(2\pi q)^s$. -/
theorem norm_symmFourierSobolev_axisMode_sharp_le {d : ℕ} (hd : 0 < d) {s : ℕ} (hs : 1 ≤ s)
    {q : ℕ} (hq : 1 ≤ q) :
    ‖symmFourierSobolev s (axisMode hd q)‖ ≤
      Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) * (2 * Real.pi * (q : ℝ)) ^ s := by
  let a : ℝ := (2 * Real.pi * (q : ℝ)) ^ 2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq
  have ha36 : 36 ≤ a := by
    have hbase : 6 ≤ 2 * Real.pi * (q : ℝ) := by nlinarith
    nlinarith
  have ha_sub_pos : 0 < a - 1 := by linarith
  have hgeom : (∑ r : Fin (s + 1), a ^ r.1) ≤ (36 / 35 : ℝ) * a ^ s := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ a ^ r)]
    have hmul : (∑ r ∈ Finset.range (s + 1), a ^ r) * (a - 1) = a ^ (s + 1) - 1 := by
      simpa using geom_sum_mul a (s + 1)
    have hle : 35 * (∑ r ∈ Finset.range (s + 1), a ^ r) * (a - 1) ≤ 36 * (a - 1) * a ^ s := by
      have ha_nn : 0 ≤ a ^ s := by positivity
      calc 35 * (∑ r ∈ Finset.range (s + 1), a ^ r) * (a - 1)
          = 35 * ((∑ r ∈ Finset.range (s + 1), a ^ r) * (a - 1)) := by ring
        _ = 35 * (a ^ (s + 1) - 1) := by rw [hmul]
        _ ≤ 35 * (a * a ^ s) := by rw [pow_succ']; linarith
        _ ≤ 36 * (a - 1) * a ^ s := by nlinarith
    have hmul' : (∑ r ∈ Finset.range (s + 1), a ^ r) * (a - 1) ≤ (36 / 35 : ℝ) * a ^ s * (a - 1) :=
      by linarith
    exact le_of_mul_le_mul_right hmul' ha_sub_pos
  have hsq : ‖symmFourierSobolev s (axisMode hd q)‖ ^ 2 ≤
      (Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) * (2 * Real.pi * (q : ℝ)) ^ s) ^ 2 := by
    rw [norm_symmFourierSobolev_sq, sobolevModeWeight_axisMode, mul_pow,
      Real.sq_sqrt (by positivity), ← pow_mul, mul_comm s 2]
    have hs1 : (2 : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ s + 1)
    have hsum_eq : (∑ r : Fin (s + 1), (2 * Real.pi * (q : ℝ)) ^ (2 * r.1)) =
        ∑ r : Fin (s + 1), a ^ r.1 :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp [a]; rw [← pow_mul, mul_comm 2 r.1]
    have hpow_eq : a ^ s = (2 * Real.pi * (q : ℝ)) ^ (2 * s) := by
      dsimp [a]; rw [← pow_mul, mul_comm 2 s]
    calc (∑ r : Fin (s + 1), (2 * Real.pi * (q : ℝ)) ^ (2 * r.1))
        = ∑ r : Fin (s + 1), a ^ r.1 := hsum_eq
      _ ≤ (36 / 35 : ℝ) * a ^ s := hgeom
      _ ≤ (18 / 35 : ℝ) * ((s : ℝ) + 1) * a ^ s := by nlinarith [show 0 ≤ a ^ s by positivity]
      _ = (18 / 35 : ℝ) * ((s : ℝ) + 1) * (2 * Real.pi * (q : ℝ)) ^ (2 * s) := by rw [hpow_eq]
  nlinarith [norm_nonneg (symmFourierSobolev s (axisMode hd q)),
    show 0 ≤ Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) * (2 * Real.pi * (q : ℝ)) ^ s by
      positivity]

/-- Repaired Sobolev amplitude weight $\gamma_{qr}$ for first-axis mode $q \in \mathbb{N}$
(`main.tex:1114`). -/
def modeScale (s : ℕ) (B : ℝ) (q : ℕ) : ℝ :=
  if q = 0 then B / Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1))
  else B / (Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) * (2 * Real.pi * (q : ℝ)) ^ s)

/-- Unfolding equation for `modeScale`. -/
theorem modeScale_def (s : ℕ) (B : ℝ) (q : ℕ) :
    modeScale s B q =
      if q = 0 then B / Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1))
      else B / (Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) * (2 * Real.pi * (q : ℝ)) ^ s) := by rfl

private theorem modeScale_zero_pos {s : ℕ} {B : ℝ} (hB : 0 < B) : 0 < modeScale s B 0 := by
  simp only [modeScale, ↓reduceIte]; positivity

theorem modeScale_nonneg {s : ℕ} {B : ℝ} (hB : 0 ≤ B) (q : ℕ) : 0 ≤ modeScale s B q := by
  unfold modeScale; split_ifs <;> positivity

theorem norm_modeScale_zero_smul_le {d s : ℕ} (hs : 1 ≤ s) {B : ℝ} (hB : 0 ≤ B) :
    ‖modeScale s B 0 • symmFourierSobolev s (0 : Fin d → ℤ)‖ ≤ B := by
  rw [norm_smul, norm_symmFourierSobolev_zero, mul_one, Real.norm_of_nonneg (modeScale_nonneg hB 0)]
  simp only [modeScale, ↓reduceIte]
  have hs1 : (2 : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ s + 1)
  exact div_le_self hB <| (Real.le_sqrt zero_le_one (by positivity)).2 (by linarith)

theorem norm_modeScale_smul_axisMode_le {d s : ℕ} (hd : 0 < d) (hs : 1 ≤ s) {B : ℝ} (hB : 0 ≤ B)
    {q : ℕ} (hq : 1 ≤ q) :
    ‖modeScale s B q • symmFourierSobolev s (axisMode hd q)‖ ≤ B := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hden_pos :
      0 < Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) * (2 * Real.pi * (q : ℝ)) ^ s := by
    positivity
  rw [norm_smul, Real.norm_of_nonneg (modeScale_nonneg hB q)]
  simp only [modeScale, hq0, ↓reduceIte]
  exact (mul_le_mul_of_nonneg_left (norm_symmFourierSobolev_axisMode_sharp_le hd hs hq)
    (div_nonneg hB hden_pos.le)).trans_eq (div_mul_cancel₀ B hden_pos.ne')

theorem modeScale_sq_eq (s : ℕ) (B : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    modeScale s B q ^ 2 = (35 / 6 : ℝ) *
      (B ^ 2 / (3 * ((s : ℝ) + 1) * (2 * Real.pi) ^ (2 * s))) * (1 / (q : ℝ) ^ (2 * s)) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [modeScale, hq0, ↓reduceIte]
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm s 2, mul_pow]
  field_simp [hs_pos.ne', hpi_pos.ne', hq_pos.ne']; ring

theorem modeScale_anti {s : ℕ} {B : ℝ} (hB : 0 ≤ B) {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hle : q₁ ≤ q₂) : modeScale s B q₂ ≤ modeScale s B q₁ := by
  have hq1_ne : q₁ ≠ 0 := by omega
  have hq2_ne : q₂ ≠ 0 := by omega
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.2 (by omega)
  simp only [modeScale, hq1_ne, hq2_ne, ↓reduceIte]
  exact div_le_div_of_nonneg_left hB (by positivity) <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hle) (by positivity)) s) (by positivity)

private theorem sqrt_two_mul_modeScale_div_le_one {s N : ℕ} {B : ℝ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hB : 0 < B) : Real.sqrt 2 * modeScale s B N / modeScale s B 0 ≤ 1 := by
  have hN0 : N ≠ 0 := by omega
  have hs_pos : 0 < Real.sqrt ((18 / 35 : ℝ) * ((s : ℝ) + 1)) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpow_pos : 0 < (2 * Real.pi * (N : ℝ)) ^ s := by positivity
  have hratio : Real.sqrt 2 * modeScale s B N / modeScale s B 0 =
      Real.sqrt 2 / (2 * Real.pi * (N : ℝ)) ^ s := by
    simp only [modeScale, ↓reduceIte, hN0]; field_simp [hB.ne', hs_pos.ne', hpow_pos.ne']
  rw [hratio, div_le_one hpow_pos]
  have hbase : 4 ≤ 2 * Real.pi * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN; nlinarith [Real.two_le_pi]
  have hsqrt2 : Real.sqrt 2 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  exact (hsqrt2.trans hbase).trans
    ((pow_one (2 * Real.pi * (N : ℝ))).symm.le.trans (pow_le_pow_right₀ (by linarith) hs))

/-! ### 2. Grid DFT of Symmetrized Axis Modes and Parseval Mode Residuals -/

private theorem eval_smul_symmFourierSobolev {d : ℕ} (s : ℕ) (c : ℝ) (m : Fin d → ℤ) :
    (c • symmFourierSobolev s m).eval = fun x ↦ c * symmFourierFun m x := by
  let supp : Finset (Fin d → ℤ) := {0, m, -m}
  have hsupp : ∀ k ∉ supp, ‖realFourierCoeff (symmFourierSobolev s m).toL2 k‖ = 0 := fun k hk ↦ by
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [symmFourierSobolev_toL2, realFourierCoeff_symmFourierL2]
    by_cases hm : m = 0 <;> simp [hm, hk.1, hk.2.1, hk.2.2]
  obtain ⟨-, hu, -⟩ := SobolevTorus.hasSum_eval_of_summable
    (summable_of_ne_finset_zero (s := supp) hsupp)
  obtain ⟨-, hcu, -⟩ := SobolevTorus.hasSum_eval_of_summable
    (u := c • symmFourierSobolev s m) <| summable_of_ne_finset_zero (s := supp) fun k hk ↦ by
      rw [SobolevTorus.toL2_smul, realFourierCoeff_smul, norm_mul, hsupp k hk, mul_zero]
  ext x; have h1 := (hu x).mul_left c; rw [eval_symmFourierSobolev] at h1
  exact ((hcu x).congr_fun fun k ↦ by
    rw [SobolevTorus.toL2_smul, realFourierCoeff_smul, mul_assoc, Complex.re_ofReal_mul]).unique h1

private theorem sum_fourier_grid_eq {N : ℕ} (hN : 0 < N) (q : ℕ) :
    (∑ t : Fin N, fourier (q : ℤ) ((((t : ℕ) : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) =
      if N ∣ q then (N : ℂ) else 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hNc_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  by_cases hdvd : N ∣ q
  · simp only [hdvd, ↓reduceIte]; rcases hdvd with ⟨k, rfl⟩
    have hterm (t : Fin N) :
        fourier ((N * k : ℕ) : ℤ) ((((t : ℕ) : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) = 1 := by
      rw [fourier_coe_apply]
      have hexp : 2 * (Real.pi : ℂ) * I * (((N * k : ℕ) : ℤ) : ℂ) *
          ((((t : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) / (1 : ℝ) =
          ((k * (t : ℕ) : ℕ) : ℂ) * (2 * Real.pi * I) := by push_cast; field_simp [hNc_ne]
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t]; simp
  · simp only [hdvd, ↓reduceIte]
    let ω : ℂ := fourier (q : ℤ) ((1 / (N : ℝ) : ℝ) : UnitAddCircle)
    have hpow (k : ℕ) : fourier (q : ℤ) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) = ω ^ k := by
      induction k with
      | zero => rw [Nat.cast_zero, zero_div, AddCircle.coe_zero, fourier_eval_zero, pow_zero]
      | succ k ih =>
        have hadd : (((k : ℝ) + 1) / (N : ℝ) : UnitAddCircle) =
            (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) +
              ((1 / (N : ℝ) : ℝ) : UnitAddCircle) := by rw [← AddCircle.coe_add]; congr 1; ring
        rw [Nat.cast_succ, hadd, TauCeti.fourier_apply_add, ih, pow_succ]
    have hωN : ω ^ N = 1 := by
      rw [← hpow N, div_self hN_ne, AddCircle.coe_period, fourier_eval_zero]
    have hω_ne : ω ≠ 1 := fun h1 ↦ hdvd <| by
      dsimp only [ω] at h1; rw [fourier_coe_apply] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
      have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hqk : (((q : ℝ) / (N : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := mul_left_cancel₀ h2pi <| by
        calc 2 * (Real.pi : ℂ) * I * (((q : ℝ) / (N : ℝ) : ℝ) : ℂ)
            = 2 * (Real.pi : ℂ) * I * (q : ℤ) * ((1 / (N : ℝ) : ℝ) : ℂ) / (1 : ℝ) := by
              push_cast; ring
          _ = 2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ) := by rw [hk]; push_cast; ring
      have hint : (q : ℤ) = k * (N : ℤ) := by
        exact_mod_cast (div_eq_iff hN_ne).1 (Complex.ofReal_inj.1 hqk)
      exact Int.ofNat_dvd.1 ⟨k, by linarith⟩
    rw [show (∑ t : Fin N, fourier (q : ℤ) ((((t : ℕ) : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) =
        ∑ k ∈ Finset.range N, ω ^ k from (Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) N ▸
          Finset.sum_congr rfl fun t _ ↦ hpow (t : ℕ))]
    have hgeom := mul_geom_sum ω N; rw [hωN, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hω_ne)

theorem gridDFT_smul_symmFourierSobolev_zero {d s N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (c : ℝ) (q : ℕ) :
    gridDFT (gridValues N (c • symmFourierSobolev s (axisMode hd q)).eval) 0 =
      (c : ℂ) * (if q = 0 then 1 else if N ∣ q then (Real.sqrt 2 : ℂ) else 0) := by
  have hNd_ne : ((N : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.2 hN.ne')
  rw [eval_smul_symmFourierSobolev, gridDFT_def]
  simp only [gridValues_apply, mFourier_zero, ContinuousMap.one_apply, mul_one, Complex.ofReal_mul]
  simp_rw [← Finset.mul_sum]
  suffices h : (1 / (N : ℂ) ^ d) * (∑ j : Fin d → Fin N,
        (symmFourierFun (axisMode hd q) (gridPoint j) : ℂ)) =
      if q = 0 then 1 else if N ∣ q then (Real.sqrt 2 : ℂ) else 0 by
    rw [← h]; ring
  by_cases hq0 : q = 0
  · subst hq0; simp [symmFourierFun_def, Finset.sum_const, Fintype.card_pi, hNd_ne]
  · have hm_ne : axisMode hd q ≠ 0 := axisMode_ne_zero hd (by omega)
    simp only [hq0, ↓reduceIte]
    let i₀ : Fin d := ⟨0, hd⟩
    let e := Equiv.piSplitAt i₀ (fun _ : Fin d ↦ Fin N)
    have hmFour (j : Fin d → Fin N) : mFourier (axisMode hd q) (gridPoint j) =
        fourier (q : ℤ) ((((j i₀ : ℕ) : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) := by
      simp only [mFourier, ContinuousMap.coe_mk, gridPoint_def, axisMode_def]
      refine (Finset.prod_eq_single i₀ (fun i _ hi ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)).trans (by simp [i₀])
      rw [Pi.single_eq_of_ne hi, fourier_zero]
    have hsum_mFour : (∑ j : Fin d → Fin N, mFourier (axisMode hd q) (gridPoint j)) =
        if N ∣ q then ((N : ℂ) ^ d) else 0 := by
      simp_rw [hmFour]; rw [← Equiv.sum_comp e.symm]
      have hsplit (p : Fin N × ({i : Fin d // i ≠ i₀} → Fin N)) : e.symm p i₀ = p.1 := by simp [e]
      simp_rw [hsplit]; rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, sum_fourier_grid_eq hN q]
      split_ifs with hdvd
      · have hcard : Fintype.card ({i : Fin d // i ≠ i₀} → Fin N) * N = N ^ d := by
          calc Fintype.card ({i : Fin d // i ≠ i₀} → Fin N) * N
              = Fintype.card (Fin N × ({i : Fin d // i ≠ i₀} → Fin N)) := by
                rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
            _ = Fintype.card (Fin d → Fin N) := Fintype.card_congr e.symm
            _ = N ^ d := by simp
        exact_mod_cast hcard
      · ring
    have hsum_symm : (∑ j : Fin d → Fin N, (symmFourierFun (axisMode hd q) (gridPoint j) : ℂ)) =
        (Real.sqrt 2 : ℂ) *
          (((∑ j : Fin d → Fin N, mFourier (axisMode hd q) (gridPoint j)).re : ℝ) : ℂ) := by
      have hpt (j : Fin d → Fin N) : symmFourierFun (axisMode hd q) (gridPoint j) =
          Real.sqrt 2 * (mFourier (axisMode hd q) (gridPoint j)).re := by
        simp [symmFourierFun_def, hm_ne]
      simp_rw [hpt]; push_cast; rw [← Finset.mul_sum]; congr 1
      exact_mod_cast (map_sum Complex.reCLM _ _).symm
    rw [hsum_symm, hsum_mFour]; split_ifs with hdvd
    · have hre : (((N : ℂ) ^ d).re : ℂ) = (N : ℂ) ^ d := by
        rw [show ((N : ℂ) ^ d) = (((N ^ d : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      rw [hre]; field_simp [hNd_ne]
    · simp

theorem norm_dftModeEstimator_zero_sq {d s n N : ℕ} {B : ℝ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hB : 0 < B) {vG wG : Fin n → (Fin d → Fin N) → ℝ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∃ i : Fin n, p i)
    (hv : ∀ i : Fin n, gridDFT (vG i) (-0) = if p i then (modeScale s B 0 : ℂ) else 0)
    (hw : ∀ i : Fin n, p i → gridDFT (wG i) (-0) = (Real.sqrt 2 * modeScale s B N : ℂ)) :
    ‖dftModeEstimator 1 vG wG 0‖ ^ 2 * modeScale s B 0 ^ 2 = 2 * modeScale s B N ^ 2 := by
  let γ₀ : ℝ := modeScale s B 0
  let γN : ℝ := modeScale s B N
  let cnt : ℝ := ∑ i : Fin n, if p i then (1 : ℝ) else 0
  have hcnt_pos : 0 < cnt := by
    rcases hp with ⟨i₀, hi₀⟩
    have h1 : (1 : ℝ) ≤ cnt := by
      simpa [hi₀, cnt] using Finset.single_le_sum (f := fun i : Fin n ↦ if p i then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
    linarith
  have hcnt_c : (cnt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcnt_pos.ne'
  have hγ₀_pos : 0 < γ₀ := modeScale_zero_pos hB
  have hγ₀_c : (γ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ₀_pos.ne'
  have hden : (∑ i : Fin n, ‖gridDFT (vG i) (-0)‖ ^ 2) = cnt * γ₀ ^ 2 := by
    rw [show (∑ i : Fin n, ‖gridDFT (vG i) (-0)‖ ^ 2) =
        ∑ i : Fin n, (if p i then (1 : ℝ) else 0) * γ₀ ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hv i]; split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, γ₀]]
    exact (Finset.sum_mul _ _ _).symm
  have hnum : (∑ i : Fin n, conj (gridDFT (vG i) (-0)) * gridDFT (wG i) (-0)) =
      (cnt : ℂ) * (γ₀ : ℂ) * (Real.sqrt 2 * γN : ℂ) := by
    have hcongr : (∑ i : Fin n, conj (gridDFT (vG i) (-0)) * gridDFT (wG i) (-0)) =
        ∑ i : Fin n, ((if p i then (1 : ℝ) else 0) : ℂ) * ((γ₀ : ℂ) * (Real.sqrt 2 * γN : ℂ)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : p i
        · rw [hv i, hw i hi]; simp [hi, γ₀, γN]
        · rw [hv i]; simp [hi]
    have hcnt_cast : (∑ i : Fin n, ((if p i then (1 : ℝ) else 0) : ℂ)) = (cnt : ℂ) := by simp [cnt]
    rw [hcongr, ← Finset.sum_mul, hcnt_cast]; ring
  have hden_ne : cnt * γ₀ ^ 2 ≠ 0 := by positivity
  have hlam : dftModeEstimator 1 vG wG 0 = ((Real.sqrt 2 * γN / γ₀ : ℝ) : ℂ) := by
    rw [dftModeEstimator_def, hden, hnum]; simp only [hden_ne, ↓reduceIte]
    have hdiv : (cnt : ℂ) * (γ₀ : ℂ) * (Real.sqrt 2 * γN : ℂ) / ((cnt * γ₀ ^ 2 : ℝ) : ℂ) =
        ((Real.sqrt 2 * γN / γ₀ : ℝ) : ℂ) := by push_cast; field_simp [hcnt_c, hγ₀_c]
    rw [hdiv, projDisk_of_norm_le]
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (Real.sqrt_nonneg 2) (modeScale_nonneg hB.le N)) hγ₀_pos.le)]
    exact sqrt_two_mul_modeScale_div_le_one hs hN hB
  rw [hlam, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (Real.sqrt 2 * γN / γ₀) ^ 2 * γ₀ ^ 2 = 2 * γN ^ 2
  field_simp [hγ₀_pos.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

theorem residual_sq_axisMode {d s : ℕ} (hd : 0 < d) (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ‖fourierLinearOp lam hlam (a • symmFourierSobolev s (axisMode hd q)).toL2 -
        realToComplexL2 (b • symmFourierSobolev s (axisMode hd q)).toL2‖ ^ 2 =
      (‖lam (axisMode hd q) * (a : ℂ) - (b : ℂ)‖ ^ 2 +
        ‖lam (-axisMode hd q) * (a : ℂ) - (b : ℂ)‖ ^ 2) / 2 := by
  let m₀ : Fin d → ℤ := axisMode hd q
  have hm₀ : m₀ ≠ 0 := axisMode_ne_zero hd hq
  have hm_neg : m₀ ≠ -m₀ := mode_ne_neg_of_ne_zero hm₀
  have hsum := hasSum_fourierLinearOp_sub_sq lam hlam
    (a • symmFourierSobolev s m₀).toL2 (b • symmFourierSobolev s m₀).toL2
  have hsqrt2_sq : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine (hsum.unique <| ((hasSum_ite_eq m₀ (‖lam m₀ * (a : ℂ) - (b : ℂ)‖ ^ 2 / 2)).add
    (hasSum_ite_eq (-m₀) (‖lam (-m₀) * (a : ℂ) - (b : ℂ)‖ ^ 2 / 2))).congr_fun fun k ↦ ?_).trans
    (by ring)
  simp only [SobolevTorus.toL2_smul, symmFourierSobolev_toL2, realFourierCoeff_smul,
    realFourierCoeff_symmFourierL2, hm₀, ↓reduceIte]
  rcases eq_or_ne k m₀ with rfl | hk1
  · simp only [↓reduceIte, hm_neg, add_zero]
    rw [show lam m₀ * ((a : ℂ) * (1 / (Real.sqrt 2 : ℂ))) - (b : ℂ) * (1 / (Real.sqrt 2 : ℂ)) =
      (lam m₀ * (a : ℂ) - (b : ℂ)) / (Real.sqrt 2 : ℂ) by ring, norm_div, div_pow, hsqrt2_sq]
  · rcases eq_or_ne k (-m₀) with rfl | hk2
    · simp only [hm_neg.symm, ↓reduceIte, zero_add]
      rw [show lam (-m₀) * ((a : ℂ) * (1 / (Real.sqrt 2 : ℂ))) -
          (b : ℂ) * (1 / (Real.sqrt 2 : ℂ)) =
        (lam (-m₀) * (a : ℂ) - (b : ℂ)) / (Real.sqrt 2 : ℂ) by ring, norm_div, div_pow, hsqrt2_sq]
    · simp [hk1, hk2]

theorem residual_sq_zero_axisMode {d s : ℕ} (hd : 0 < d) (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ‖fourierLinearOp lam hlam (a • symmFourierSobolev s (0 : Fin d → ℤ)).toL2 -
        realToComplexL2 (b • symmFourierSobolev s (axisMode hd q)).toL2‖ ^ 2 =
      ‖lam 0‖ ^ 2 * a ^ 2 + b ^ 2 := by
  let m₀ : Fin d → ℤ := axisMode hd q
  have hm₀ : m₀ ≠ 0 := axisMode_ne_zero hd hq
  have hm_neg : m₀ ≠ -m₀ := mode_ne_neg_of_ne_zero hm₀
  have hneg_ne0 : -m₀ ≠ 0 := neg_ne_zero.2 hm₀
  have hsum := hasSum_fourierLinearOp_sub_sq lam hlam
    (a • symmFourierSobolev s (0 : Fin d → ℤ)).toL2 (b • symmFourierSobolev s m₀).toL2
  have hsqrt2_sq : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine (hsum.unique <| (((hasSum_ite_eq (0 : Fin d → ℤ) (‖lam 0‖ ^ 2 * a ^ 2)).add
    (hasSum_ite_eq m₀ (b ^ 2 / 2))).add
    (hasSum_ite_eq (-m₀) (b ^ 2 / 2))).congr_fun fun k ↦ ?_).trans (by ring)
  simp only [SobolevTorus.toL2_smul, symmFourierSobolev_toL2, realFourierCoeff_smul,
    realFourierCoeff_symmFourierL2, hm₀, ↓reduceIte]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hm₀.symm, hneg_ne0.symm, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · rcases eq_or_ne k m₀ with rfl | hk1
    · simp only [hk0, ↓reduceIte, hm_neg, zero_add, add_zero, mul_zero, zero_sub, norm_neg]
      rw [show (b : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = (b : ℂ) / (Real.sqrt 2 : ℂ) by ring,
        norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsqrt2_sq]
    · rcases eq_or_ne k (-m₀) with rfl | hk2
      · simp only [hneg_ne0, ↓reduceIte, hm_neg.symm, zero_add, add_zero, mul_zero,
          zero_sub, norm_neg]
        rw [show (b : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = (b : ℂ) / (Real.sqrt 2 : ℂ) by ring,
          norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsqrt2_sq]
      · simp [hk0, hk1, hk2]

theorem residual_sq_truncated_axisMode {d s : ℕ} (hd : 0 < d) (K : ℕ)
    (lam : (Fin d → ℤ) → ℂ) {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ‖truncatedFourierOp K lam (a • symmFourierSobolev s (axisMode hd q)).toL2 -
        realToComplexL2 (b • symmFourierSobolev s (axisMode hd q)).toL2‖ ^ 2 =
      (‖(if axisMode hd q ∈ modesLe d K then lam (axisMode hd q) else 0) * (a : ℂ) - (b : ℂ)‖ ^ 2 +
        ‖(if -axisMode hd q ∈ modesLe d K then lam (-axisMode hd q) else 0) *
            (a : ℂ) - (b : ℂ)‖ ^ 2) / 2 := by
  rw [truncatedFourierOp_eq_fourierLinearOp, residual_sq_axisMode hd _ _ hq]

theorem residual_sq_truncated_zero_axisMode {d s : ℕ} (hd : 0 < d) (K : ℕ)
    (lam : (Fin d → ℤ) → ℂ) {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ‖truncatedFourierOp K lam (a • symmFourierSobolev s (0 : Fin d → ℤ)).toL2 -
        realToComplexL2 (b • symmFourierSobolev s (axisMode hd q)).toL2‖ ^ 2 =
      ‖lam 0‖ ^ 2 * a ^ 2 + b ^ 2 := by
  rw [truncatedFourierOp_eq_fourierLinearOp, residual_sq_zero_axisMode hd _ _ hq]
  have h0 : (0 : Fin d → ℤ) ∈ modesLe d K := by simp
  simp [h0]

/-! ### 3. Finite Weighted Dirac Measures and Product Expectations -/

/-- Finite weighted mixture $\sum_{a \in \iota} w_a \delta_{x_a}$ of Dirac point masses. -/
def diracMix {ι α : Type*} [Fintype ι] [MeasurableSpace α] (w : ι → ℝ≥0) (x : ι → α) :
    Measure α :=
  ∑ a : ι, (w a : ℝ≥0∞) • Measure.dirac (x a)

/-- Unfolding equation for `diracMix`. -/
theorem diracMix_def {ι α : Type*} [Fintype ι] [MeasurableSpace α] (w : ι → ℝ≥0) (x : ι → α) :
    diracMix w x = ∑ a : ι, (w a : ℝ≥0∞) • Measure.dirac (x a) := by rfl

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private theorem diracMix_apply {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : ι → ℝ≥0) (x : ι → α) (A : Set α) :
    diracMix w x A = ∑ a : ι, (w a : ℝ≥0∞) * Measure.dirac (x a) A := by
  rw [diracMix, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_apply, smul_eq_mul]

theorem isProbabilityMeasure_diracMix {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {w : ι → ℝ≥0} (hw : (∑ a : ι, (w a : ℝ)) = 1) (x : ι → α) :
    IsProbabilityMeasure (diracMix w x) := by
  refine ⟨?_⟩; rw [diracMix_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  have hw_nn : (∑ a : ι, w a) = 1 := by ext; simpa using hw
  rw [show (∑ a : ι, (w a : ℝ≥0∞)) = ((∑ a : ι, w a : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
    hw_nn, ENNReal.coe_one]

theorem ae_diracMix {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : ι → ℝ≥0) (x : ι → α) {P : α → Prop}
    (hP : ∀ a : ι, P (x a)) : ∀ᵐ p ∂diracMix w x, P p := by
  rw [ae_iff, diracMix_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hnot : x a ∉ {p : α | ¬ P p} := by simp [hP a]
  simp [hnot]

theorem integral_diracMix {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : ι → ℝ≥0) (x : ι → α) (f : α → ℝ) :
    (∫ p, f p ∂diracMix w x) = ∑ a : ι, (w a : ℝ) * f (x a) := by
  have hint (a : ι) (_ : a ∈ (Finset.univ : Finset ι)) :
      Integrable f ((w a : ℝ≥0∞) • Measure.dirac (x a)) :=
    (integrable_dirac (a := x a) eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  rw [diracMix, integral_finsetSum_measure hint]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]

private theorem pi_diracMix {ι α : Type*} [Fintype ι] [MeasurableSpace α] {n : ℕ}
    {w : ι → ℝ≥0} (hw : (∑ a : ι, (w a : ℝ)) = 1) (x : ι → α) :
    Measure.pi (fun _ : Fin n ↦ diracMix w x) =
      diracMix (fun u : Fin n → ι ↦ ∏ i : Fin n, w (u i)) (fun u i ↦ x (u i)) := by
  have _ : IsProbabilityMeasure (diracMix w x) := isProbabilityMeasure_diracMix hw x
  refine Measure.pi_eq fun s hs ↦ ?_
  have hs_pi : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi Set.countable_univ fun i _ ↦ hs i
  rw [diracMix_apply]; simp_rw [diracMix_apply w x]
  classical
  have hterm (u : Fin n → ι) :
      ((∏ i : Fin n, w (u i) : ℝ≥0) : ℝ≥0∞) *
          Measure.dirac (fun i : Fin n ↦ x (u i)) (Set.pi Set.univ s) =
        ∏ i : Fin n, (w (u i) : ℝ≥0∞) * Measure.dirac (x (u i)) (s i) := by
    rw [Measure.dirac_apply' _ hs_pi]; push_cast
    by_cases hall : ∀ i : Fin n, x (u i) ∈ s i
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 hall), Pi.one_apply, mul_one]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hall i), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (mt Set.mem_univ_pi.1 hall), mul_zero]
      push Not at hall; rcases hall with ⟨i, hi⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi, mul_zero]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun (i : Fin n) (a : ι) ↦ (w a : ℝ≥0∞) * Measure.dirac (x a) (s i)).symm

theorem integral_pi_diracMix {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} {w : ι → ℝ≥0} (hw : (∑ a : ι, (w a : ℝ)) = 1)
    (x : ι → α) (G : (Fin n → α) → ℝ) :
    (∫ S, G S ∂Measure.pi (fun _ : Fin n ↦ diracMix w x)) =
      ∑ u : Fin n → ι, (∏ i : Fin n, (w (u i) : ℝ)) * G (fun i : Fin n ↦ x (u i)) := by
  rw [pi_diracMix hw x, integral_diracMix]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

theorem sum_prod_weight_eq_one {ι : Type*} [Fintype ι] {n : ℕ} {w : ι → ℝ≥0}
    (hw : (∑ a : ι, (w a : ℝ)) = 1) :
    (∑ u : Fin n → ι, ∏ i : Fin n, (w (u i) : ℝ)) = 1 := by
  rw [(Fintype.prod_sum fun (_ : Fin n) (a : ι) ↦ (w a : ℝ)).symm]; simp [hw]

theorem sum_prod_weight_avoid {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {w : ι → ℝ≥0} (hw : (∑ a : ι, (w a : ℝ)) = 1) (a₀ : ι) :
    (∑ u : Fin n → ι, if (∀ i : Fin n, u i ≠ a₀) then (∏ i : Fin n, (w (u i) : ℝ)) else 0) =
      (1 - (w a₀ : ℝ)) ^ n := by
  have hterm (u : Fin n → ι) :
      (if (∀ i : Fin n, u i ≠ a₀) then (∏ i : Fin n, (w (u i) : ℝ)) else 0) =
        ∏ i : Fin n, if u i ≠ a₀ then (w (u i) : ℝ) else 0 := by
    split_ifs with hall
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [hall i]
    · push Not at hall; rcases hall with ⟨i, hi⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (_ : Fin n) (a : ι) ↦ if a ≠ a₀ then (w a : ℝ) else 0).symm]
  have hsingle : (∑ a : ι, if a ≠ a₀ then (w a : ℝ) else 0) = 1 - (w a₀ : ℝ) := by
    have hsplit : (∑ a : ι, (w a : ℝ)) =
        (∑ a : ι, if a ≠ a₀ then (w a : ℝ) else 0) +
          (∑ a : ι, if a = a₀ then (w a : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a = a₀ <;> simp [ha]
    have hsingleton : (∑ a : ι, if a = a₀ then (w a : ℝ) else 0) = (w a₀ : ℝ) := by simp
    linarith
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsingle]

end Papers.arxiv_2408_09004

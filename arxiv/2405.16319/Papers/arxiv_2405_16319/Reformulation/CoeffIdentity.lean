module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Caratheodory.MasterCert

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Papers.arxiv_2405_16319.Caratheodory.Fourier
import Papers.arxiv_2405_16319.HolomorphicDomains

/-!
# Power-Series Quotients and Iterated Subtraction Coefficient Identities

Formal reciprocal and quotient power-series coefficients, analytic positivity bridges on open discs,
iterated and masked monomial-subtraction sequences, the double-induction quotient-coefficient
identity, and the bidirectional characterization of formal Shimorin certificates via iterated
quotient nonnegativity for McCullough and Tsikalas, *"The complete Pick property for pairs of
kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under standard Lean axioms.

## Main declarations
* `invSeriesCoeff`, `sum_invSeriesCoeff_mul_eq_ite`, `divSeriesCoeff`, `sum_divSeriesCoeff_mul_eq`,
  `forall_le_sum_mul_eq_iff_divSeriesCoeff`, `divSeriesCoeff_mul_eq`.
* `exists_ball_hasSum_invSeriesCoeff_and_divSeriesCoeff`, `nonneg_divSeriesCoeff_of_posSemidef_div`,
  `hasSum_and_posSemidef_div_of_nonneg_divSeriesCoeff`, `posSemidef_div_iff_nonneg_divSeriesCoeff`,
  `isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff`.
* `iterSubSeqCoeff`, `iterSubSeqKernel`, `hasSum_iterSubSeqCoeff`, `iterSubSeqCoeff_id`,
  `iterSubSeqKernel_id`, `maskedSubCoeff`, `maskedSubCoeff_eq_iterSubSeqCoeff`.
* `divSeriesCoeff_maskedSubCoeff_succ_eq`, `divSeriesCoeff_maskedSubCoeff_succ_eq_auxSeq`,
  `divSeriesCoeff_maskedSubCoeff_succ_nonneg`,
  `isFormalShimorinCertificate_masterCertCoeff_finOne_iff_iterSubSeqCoeff`,
  `hasMatrixCompleteCaratheodory_finOne_iff_iterSubSeqCoeff`,
  `hasFormalShimorinCertificate_finOne_iff_iterSubSeqCoeff`.

## Source correspondence
`The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`: Section 9 (reform), Eq. (9.1) (maybeneg),
Eq. (9.2) (fund), Eq. (9.3) (newnot), Eq. (9.4) (coeff), Eq. (9.5) (indstep), Eq. (9.6) (runout),
Eq. (9.7) (secgoal), Eq. (9.8) (nicc) (lines 2839–3029).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Formal Reciprocal and Quotient Power-Series Coefficients -/

section FormalPowerSeries

/-- Formal reciprocal power-series coefficients `b_n` of `kc : ℕ → ℝ` (`b_0 = 1`,
`b_{n+1} = - ∑_{j=0}^n b_j * kc (n + 1 - j)`). -/
def invSeriesCoeff (kc : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else - ∑ j ∈ (Finset.range n).attach,
    have : j.1 < n := Finset.mem_range.mp j.2
    invSeriesCoeff kc j.1 * kc (n - j.1)
termination_by n

@[simp] theorem invSeriesCoeff_zero (kc : ℕ → ℝ) : invSeriesCoeff kc 0 = 1 := by
  rw [invSeriesCoeff]; simp
/-- Recursive formula `b_{n+1} = - ∑_{j=0}^n b_j * kc (n + 1 - j)` for `invSeriesCoeff`. -/
theorem invSeriesCoeff_succ (kc : ℕ → ℝ) (n : ℕ) : invSeriesCoeff kc (n + 1) =
    - ∑ j ∈ Finset.range (n + 1), invSeriesCoeff kc j * kc (n + 1 - j) := by
  rw [invSeriesCoeff]; simp only [Nat.succ_ne_zero, ↓reduceIte, neg_inj]
  exact Finset.sum_attach _ fun j ↦ invSeriesCoeff kc j * kc (n + 1 - j)
@[simp] theorem invSeriesCoeff_one (kc : ℕ → ℝ) : invSeriesCoeff kc 1 = - kc 1 := by
  rw [invSeriesCoeff_succ]; simp
/-- Second formal reciprocal coefficient `b_2 = kc 1 ^ 2 - kc 2`. -/
theorem invSeriesCoeff_two (kc : ℕ → ℝ) : invSeriesCoeff kc 2 = kc 1 ^ 2 - kc 2 := by
  rw [invSeriesCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
/-- Cauchy-product cancellation `∑_{j=0}^{n+1} b_j * kc (n + 1 - j) = 0` when `kc 0 = 1`. -/
theorem sum_invSeriesCoeff_mul_eq_zero {kc : ℕ → ℝ} (hk0 : kc 0 = 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), invSeriesCoeff kc j * kc (n + 1 - j) = 0 := by
  rw [Finset.sum_range_succ, Nat.sub_self, hk0, mul_one, invSeriesCoeff_succ]; ring
/-- Discrete Kronecker-delta identity `(b ★ kc)_n = δ_{n, 0}` for normalized `kc 0 = 1`. -/
theorem sum_invSeriesCoeff_mul_eq_ite {kc : ℕ → ℝ} (hk0 : kc 0 = 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), invSeriesCoeff kc j * kc (n - j) = if n = 0 then 1 else 0 := by
  cases n with | zero => simp [hk0] | succ m => simpa using sum_invSeriesCoeff_mul_eq_zero hk0 m
private lemma sum_range_conv_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (∑ p ∈ Finset.range (j + 1), f p * g (j - p)) * h (n - j)) =
      ∑ p ∈ Finset.range (n + 1), f p * ∑ q ∈ Finset.range (n - p + 1), g q * h (n - p - q) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, p⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨j₁, p₁⟩ hx₁ ⟨j₂, p₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂; dsimp only at heq
    have hp : p₁ = p₂ := congrArg Sigma.fst heq; subst hp
    have hq : j₁ - p₁ = j₂ - p₁ := eq_of_heq (Sigma.ext_iff.mp heq).2
    exact Sigma.ext (by dsimp only at *; omega) HEq.rfl
  · rintro ⟨p, q⟩ hy; simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact ⟨⟨p + q, p⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
      Sigma.ext rfl (heq_of_eq (by dsimp only; omega))⟩
  · rintro ⟨j, p⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
    rw [show n - j = n - p - (j - p) by omega]

/-- Formal quotient power-series coefficient `(f / k)_n = ∑_{j=0}^n f_{n - j} * b_j`. -/
def divSeriesCoeff (fc kc : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), fc (n - j) * invSeriesCoeff kc j
theorem divSeriesCoeff_def (fc kc : ℕ → ℝ) (n : ℕ) :
    divSeriesCoeff fc kc n = ∑ j ∈ Finset.range (n + 1), fc (n - j) * invSeriesCoeff kc j := by rfl
@[simp] theorem divSeriesCoeff_zero (fc kc : ℕ → ℝ) : divSeriesCoeff fc kc 0 = fc 0 := by
  simp [divSeriesCoeff]
/-- First quotient power-series coefficient `(f / k)_1 = f_1 - f_0 * kc_1`. -/
theorem divSeriesCoeff_one (fc kc : ℕ → ℝ) : divSeriesCoeff fc kc 1 = fc 1 - fc 0 * kc 1 := by
  rw [divSeriesCoeff, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
/-- Second quotient coefficient `(f / k)_2 = f_2 - f_1 * kc_1 + f_0 * (kc_1^2 - kc_2)`. -/
theorem divSeriesCoeff_two (fc kc : ℕ → ℝ) :
    divSeriesCoeff fc kc 2 = fc 2 - fc 1 * kc 1 + fc 0 * (kc 1 ^ 2 - kc 2) := by
  rw [divSeriesCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [invSeriesCoeff_two]; ring
/-- Locality of `divSeriesCoeff`: `(f / k)_n` depends only on `f_0, ..., f_n`. -/
theorem divSeriesCoeff_congr {f g : ℕ → ℝ} (kc : ℕ → ℝ) {n : ℕ} (h : ∀ m ≤ n, f m = g m) :
    divSeriesCoeff f kc n = divSeriesCoeff g kc n :=
  Finset.sum_congr rfl fun j _ ↦ by rw [h (n - j) (Nat.sub_le n j)]
/-- Subtracting `c * x^n` shifts `(f / k)_n` to `(f / k)_n - c`. -/
theorem divSeriesCoeff_sub_ite_self (fc kc : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    divSeriesCoeff (fun m ↦ fc m - if m = n then c else 0) kc n = divSeriesCoeff fc kc n - c := by
  simp only [divSeriesCoeff, sub_mul, Finset.sum_sub_distrib, sub_right_inj]
  rw [Finset.sum_eq_single 0]; · simp
  · intro j hj hne; have := Finset.mem_range.mp hj; rw [ite_eq_right (by omega), zero_mul]
  · simp
private lemma divSeriesCoeff_eq_sum_reflect (fc kc : ℕ → ℝ) (n : ℕ) :
    divSeriesCoeff fc kc n = ∑ p ∈ Finset.range (n + 1), fc p * invSeriesCoeff kc (n - p) := by
  rw [divSeriesCoeff, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := Finset.mem_range.mp hp
  rw [show n + 1 - 1 - p = n - p by omega, show n - (n - p) = p by omega]

/-- Cauchy-product identity `((f / k) ★ k)_n = f_n` when `kc 0 = 1`. -/
theorem sum_divSeriesCoeff_mul_eq {kc : ℕ → ℝ} (hk0 : kc 0 = 1) (fc : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), divSeriesCoeff fc kc j * kc (n - j) = fc n := by
  simp_rw [divSeriesCoeff_eq_sum_reflect]; rw [sum_range_conv_assoc, Finset.sum_eq_single n]
  · rw [Nat.sub_self, sum_invSeriesCoeff_mul_eq_ite hk0 0]; simp
  · intro p hp _; have := Finset.mem_range.mp hp
    rw [sum_invSeriesCoeff_mul_eq_ite hk0 (n - p), ite_eq_right (by omega), mul_zero]
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Truncated discrete Cauchy-product equivalence `(g ★ k = f on {0, ..., n}) ↔ (g = f / k on
{0, ..., n})` when `kc 0 = 1`. -/
theorem forall_le_sum_mul_eq_iff_divSeriesCoeff {kc : ℕ → ℝ} (hk0 : kc 0 = 1) (fc gc : ℕ → ℝ)
    (n : ℕ) : (∀ m ≤ n, ∑ j ∈ Finset.range (m + 1), gc j * kc (m - j) = fc m) ↔
      ∀ m ≤ n, gc m = divSeriesCoeff fc kc m := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ sum_divSeriesCoeff_mul_eq hk0 fc m ▸
    Finset.sum_congr rfl fun j hj ↦ by
      rw [h j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm)]⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have heq := (h m hm).trans (sum_divSeriesCoeff_mul_eq hk0 fc m).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hk0, mul_one, mul_one,
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hm)]] at heq
    linarith

/-- Left-inverse Cauchy-product identity `((g ★ k) / k)_n = g_n` when `kc 0 = 1`. -/
theorem divSeriesCoeff_mul_eq {kc : ℕ → ℝ} (hk0 : kc 0 = 1) (gc : ℕ → ℝ) (n : ℕ) :
    divSeriesCoeff (fun m ↦ ∑ j ∈ Finset.range (m + 1), gc j * kc (m - j)) kc n = gc n :=
  ((forall_le_sum_mul_eq_iff_divSeriesCoeff hk0 _ gc n).mp (fun _ _ ↦ rfl) n le_rfl).symm

end FormalPowerSeries

/-! ### 2. Analytic Quotient Kernel Bridge on Open Discs -/

section AnalyticQuotientBridge

private def finOneNatEquiv : ℕ ≃ (Fin 1 → ℕ) :=
  ⟨fun n _ ↦ n, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun j ↦ by fin_cases j; rfl⟩
private lemma finOne_norm_eq (x : Fin 1 → ℂ) : ‖x‖ = ‖x 0‖ := by
  rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton, coe_nnNorm]; rfl
private lemma mem_ball_finOne {z : Fin 1 → ℂ} {r : ℝ} :
    z ∈ ball (0 : Fin 1 → ℂ) r ↔ z 0 ∈ ball (0 : ℂ) r := by simp [finOne_norm_eq]
private lemma summable_abs_mul_pow_of_hasSum_ball {fc : ℕ → ℝ} {F : ℂ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w))
    {s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r ^ 2) : Summable fun n : ℕ ↦ |fc n| * s ^ n := by
  have hρ : (Real.sqrt s : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
    exact Real.sqrt_sq hr.le ▸ Real.sqrt_lt_sqrt hs0 hsr
  refine (hF _ hρ _ hρ).summable.norm.congr fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, RCLike.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s), ← sq, Real.sq_sqrt hs0]
private lemma ball_subset_diagConvDomain_of_summable {g : ℕ → ℝ} {R : ℝ}
    (hsum : ∀ s : ℝ, 0 ≤ s → s < R ^ 2 → Summable fun n : ℕ ↦ |g n| * s ^ n) :
    ball (0 : Fin 1 → ℂ) R ⊆ Complex.diagConvDomain (fun a : Fin 1 → ℕ ↦ g (a 0)) := by
  intro x hx; rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  exact ⟨ε, hε, fun y hy ↦ (finOneNatEquiv.symm.summable_iff.mpr (hsum (‖y 0‖ ^ 2) (sq_nonneg _)
    (pow_lt_pow_left₀ (mem_ball_zero_iff.mp (mem_ball_finOne.mp (hball hy))) (norm_nonneg _)
      two_ne_zero))).congr fun _ ↦ by simp [finOneNatEquiv, pow_mul]⟩
private lemma hasSum_cauchy_pow {a b : ℕ → ℝ} {x A B : ℂ}
    (ha : HasSum (fun n : ℕ ↦ (a n : ℂ) * x ^ n) A)
    (hb : HasSum (fun n : ℕ ↦ (b n : ℂ) * x ^ n) B) :
    HasSum (fun n : ℕ ↦ ((∑ j ∈ Finset.range (n + 1), a j * b (n - j) : ℝ) : ℂ) * x ^ n)
      (A * B) := by
  let fa : ℕ → ℂ := fun n ↦ (a n : ℂ) * x ^ n; let fb : ℕ → ℂ := fun n ↦ (b n : ℂ) * x ^ n
  have hprod : Summable fun p : ℕ × ℕ ↦ fa p.1 * fb p.2 := Summable.of_norm_bounded
    (ha.summable.norm.mul_of_nonneg hb.summable.norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)) fun _ ↦ (norm_mul _ _).le
  rw [← ha.tsum_eq, ← hb.tsum_eq, ha.summable.tsum_mul_tsum_eq_tsum_sum_range hb.summable hprod]
  refine (summable_sum_mul_range_of_summable_mul (f := fa) (g := fb) hprod).hasSum.congr_fun
    fun n ↦ ?_
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only [fa, fb]; rw [show ((a j : ℂ) * x ^ j) * ((b (n - j) : ℂ) * x ^ (n - j)) =
    (a j : ℂ) * (b (n - j) : ℂ) * (x ^ j * x ^ (n - j)) by ring, ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- On a small open sub-disc `ball (0 : ℂ) δ ⊆ ball (0 : ℂ) r` (`0 < δ ≤ r`), every normalized
diagonal series `k` is nonvanishing, `invSeriesCoeff kc` converges to `(k z w)⁻¹`, and
`divSeriesCoeff fc kc` converges to `F z w / k z w`. -/
theorem exists_ball_hasSum_invSeriesCoeff_and_divSeriesCoeff {kc fc : ℕ → ℝ}
    {k F : ℂ → ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk0 : kc 0 = 1)
    (hk : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (kc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (k z w))
    (hF : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w)) :
    ∃ δ > 0, δ ≤ r ∧ ∀ z ∈ ball (0 : ℂ) δ, ∀ w ∈ ball (0 : ℂ) δ, k z w ≠ 0 ∧
      HasSum (fun n : ℕ ↦ (invSeriesCoeff kc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (k z w)⁻¹ ∧
      HasSum (fun n : ℕ ↦ (divSeriesCoeff fc kc n : ℂ) * (z * starRingEnd ℂ w) ^ n)
        (F z w / k z w) := by
  let ρ₂ : ℝ := (r / 2) ^ 2; have hρ₂_pos : 0 < ρ₂ := by positivity
  have hk_sum := summable_abs_mul_pow_of_hasSum_ball hr hk hρ₂_pos.le (by dsimp [ρ₂]; nlinarith)
  let C : ℝ := ∑' n : ℕ, |kc n| * ρ₂ ^ n; have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
  let A : ℝ := ρ₂⁻¹; have hA_pos : 0 < A := inv_pos.mpr hρ₂_pos
  have hk_le (m : ℕ) : |kc m| ≤ C * A ^ m := by
    have hle := hk_sum.le_tsum m fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hρ₂_pos.le _)
    have hρm : ρ₂ ^ m ≠ 0 := pow_ne_zero m hρ₂_pos.ne'
    calc |kc m| = (|kc m| * ρ₂ ^ m) * A ^ m := by dsimp [A]; rw [inv_pow]; field_simp [hρm]
      _ ≤ C * A ^ m := mul_le_mul_of_nonneg_right hle (by positivity)
  have hinv_bound (n : ℕ) : |invSeriesCoeff kc n| ≤ ((C + 1) * A) ^ n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with | zero => simp | succ m =>
        rw [invSeriesCoeff_succ, abs_neg]
        calc |∑ j ∈ Finset.range (m + 1), invSeriesCoeff kc j * kc (m + 1 - j)|
            ≤ ∑ j ∈ Finset.range (m + 1), |invSeriesCoeff kc j| * |kc (m + 1 - j)| := by
              simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
                (fun j ↦ invSeriesCoeff kc j * kc (m + 1 - j)) (Finset.range (m + 1))
          _ ≤ ∑ j ∈ Finset.range (m + 1), ((C + 1) * A) ^ j * (C * A ^ (m + 1 - j)) :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul (ih j (Finset.mem_range.mp hj))
                (hk_le (m + 1 - j)) (abs_nonneg _) (by positivity)
          _ = A ^ (m + 1) * ((∑ j ∈ Finset.range (m + 1), (C + 1) ^ j) * C) := by
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [mul_pow, show (C + 1) ^ j * A ^ j * (C * A ^ (m + 1 - j)) =
                (A ^ j * A ^ (m + 1 - j)) * ((C + 1) ^ j * C) by ring, ← pow_add,
                Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
          _ = A ^ (m + 1) * ((C + 1) ^ (m + 1) - 1) := by
              congr 1; simpa only [add_sub_cancel_right] using geom_sum_mul (C + 1) (m + 1)
          _ ≤ ((C + 1) * A) ^ (m + 1) := by
              rw [mul_pow, mul_comm ((C + 1) ^ (m + 1))]
              exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hA_pos.le _)
  have hden_pos : 0 < 2 * (C + 1) * A := by positivity
  let δ : ℝ := min (r / 2) (1 / Real.sqrt (2 * (C + 1) * A))
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (div_pos one_pos (Real.sqrt_pos.mpr hden_pos))
  have hδ_le_r : δ ≤ r := (min_le_left _ _).trans (by linarith)
  refine ⟨δ, hδ_pos, hδ_le_r, fun z hz w hw ↦ ?_⟩
  have hzr := ball_subset_ball hδ_le_r hz; have hwr := ball_subset_ball hδ_le_r hw
  let x : ℂ := z * starRingEnd ℂ w
  have hx_lt_δ : ‖x‖ < δ ^ 2 := by
    dsimp [x]; rw [norm_mul, RCLike.norm_conj, sq]
    exact (mul_le_mul (le_max_left ‖z‖ ‖w‖) (le_max_right ‖z‖ ‖w‖) (norm_nonneg _)
      (by positivity)).trans_lt (mul_self_lt_mul_self (by positivity)
        (max_lt (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hw)))
  have hδ_sq : δ ^ 2 ≤ (2 * (C + 1) * A)⁻¹ :=
    (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2).trans_eq <| by
      rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le, one_div]
  have hprod_le : (C + 1) * A * ‖x‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hx_lt_δ.le.trans hδ_sq) (by positivity)).trans_eq
      (by field_simp [hden_pos.ne'])
  have hb_abs : Summable fun n : ℕ ↦ |invSeriesCoeff kc n| * ‖x‖ ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦
      (mul_le_mul_of_nonneg_right (hinv_bound n) (pow_nonneg (norm_nonneg x) _)).trans
        ((mul_pow _ _ _).symm.le.trans (pow_le_pow_left₀ (by positivity) hprod_le n)))
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hb_cpx : Summable fun n : ℕ ↦ (invSeriesCoeff kc n : ℂ) * x ^ n :=
    Summable.of_norm_bounded hb_abs fun _ ↦ by simp [norm_pow]
  have hdelta : HasSum (fun n : ℕ ↦
      ((∑ j ∈ Finset.range (n + 1), invSeriesCoeff kc j * kc (n - j) : ℝ) : ℂ) * x ^ n) 1 := by
    simp_rw [sum_invSeriesCoeff_mul_eq_ite hk0]
    exact (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by split_ifs with hn <;> simp [hn]
  have hmul_one := (hasSum_cauchy_pow hb_cpx.hasSum (hk z hzr w hwr)).unique hdelta
  have hinv_hasSum : HasSum (fun n : ℕ ↦ (invSeriesCoeff kc n : ℂ) * x ^ n) (k z w)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul_one ▸ hb_cpx.hasSum
  exact ⟨right_ne_zero_of_mul_eq_one hmul_one, hinv_hasSum, div_eq_mul_inv (F z w) (k z w) ▸
    (hasSum_cauchy_pow (hF z hzr w hwr) hinv_hasSum).congr_fun fun n ↦ by
      rw [divSeriesCoeff_eq_sum_reflect]⟩

/-- If `(z, w) ↦ F z w / k z w` is positive semidefinite on `ball (0 : ℂ) r` (`0 < r`) for diagonal
series `k` (`kc 0 = 1`) and `F`, then every `divSeriesCoeff fc kc n` is nonnegative. -/
theorem nonneg_divSeriesCoeff_of_posSemidef_div {kc fc : ℕ → ℝ} {k F : ℂ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hk0 : kc 0 = 1)
    (hk : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (kc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (k z w))
    (hF : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w))
    (hpsd : Matrix.PosSemidef fun z w : ball (0 : ℂ) r ↦ F z.1 w.1 / k z.1 w.1) (n : ℕ) :
    0 ≤ divSeriesCoeff fc kc n := by
  obtain ⟨δ, hδ_pos, hδ_le_r, hloc⟩ :=
    exists_ball_hasSum_invSeriesCoeff_and_divSeriesCoeff hr hk0 hk hF
  have hsub_δ := ball_subset_diagConvDomain_of_summable fun s hs0 hsδ ↦
    summable_abs_mul_pow_of_hasSum_ball hδ_pos (fun z hz w hw ↦ (hloc z hz w hw).2.2) hs0 hsδ
  let c : (Fin 1 → ℕ) → ℝ := fun a ↦ divSeriesCoeff fc kc (a 0)
  let emb : ball (0 : Fin 1 → ℂ) δ → ball (0 : ℂ) r :=
    fun z ↦ ⟨z.1 0, ball_subset_ball hδ_le_r (mem_ball_finOne.mp z.2)⟩
  have hker_eq : (fun z w : ball (0 : Fin 1 → ℂ) δ ↦ Complex.diagSeriesKernel c z.1 w.1) =
      (Matrix.of fun z w : ball (0 : ℂ) r ↦ F z.1 w.1 / k z.1 w.1).submatrix emb emb := by
    ext z w; simp only [Matrix.submatrix_apply, Matrix.of_apply, Complex.diagSeriesKernel_def, emb]
    rw [← (hloc (z.1 0) (mem_ball_finOne.mp z.2) (w.1 0) (mem_ball_finOne.mp w.2)).2.2.tsum_eq,
      ← finOneNatEquiv.tsum_eq]
    exact tsum_congr fun m ↦ by simp [c, finOneNatEquiv]
  exact nonneg_coeff_of_posSemidef_diagSeries hδ_pos hsub_δ (hker_eq ▸ hpsd.submatrix emb)
    (fun _ ↦ n)

private lemma differentiableOn_sesqui_of_hasSum_ball {fc : ℕ → ℝ} {F : ℂ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w)) :
    DifferentiableOn ℂ (fun p : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ F (p.1 0) ((star p.2) 0))
      (ball (0 : Fin 1 → ℂ) r ×ˢ (star '' ball (0 : Fin 1 → ℂ) r)) := by
  have hpart (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hgle : ∀ n, g n ≤ |fc n|) :
      ball (0 : Fin 1 → ℂ) r ⊆ Complex.diagConvDomain (fun a ↦ g (a 0)) ∧
      DifferentiableOn ℂ (fun p : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
          Complex.diagSeriesKernel (fun a ↦ g (a 0)) p.1 (star p.2))
        (ball (0 : Fin 1 → ℂ) r ×ˢ (star '' ball (0 : Fin 1 → ℂ) r)) := by
    have hsub := ball_subset_diagConvDomain_of_summable (g := g) fun s hs0 hsr ↦
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (hg0 n)]; exact hgle n)
          (pow_nonneg hs0 n))
        (summable_abs_mul_pow_of_hasSum_ball hr hF hs0 hsr)
    exact ⟨hsub, ((Complex.isHolomorphicKernelOn_def _ _).mp
      ((Complex.isHolomorphicKernelOn_diagSeriesKernel (fun a ↦ hg0 (a 0))).mono hsub)).2⟩
  obtain ⟨hsub_pos, hdiff_pos⟩ := hpart (fun n ↦ max (fc n) 0) (fun _ ↦ le_max_right _ _)
    fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  obtain ⟨hsub_neg, hdiff_neg⟩ := hpart (fun n ↦ max (-fc n) 0) (fun _ ↦ le_max_right _ _)
    fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  refine (hdiff_pos.sub hdiff_neg).congr fun p ⟨hp1, q, hq, hqp⟩ ↦ ?_
  change F (p.1 0) ((star p.2) 0) =
    Complex.diagSeriesKernel (fun a ↦ max (fc (a 0)) 0) p.1 (star p.2) -
      Complex.diagSeriesKernel (fun a ↦ max (-fc (a 0)) 0) p.1 (star p.2)
  rw [show star p.2 = q by rw [← hqp, star_star], Complex.diagSeriesKernel_def,
    Complex.diagSeriesKernel_def]
  have hs_pos :=
    Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hsub_pos hp1) (hsub_pos hq)
  have hs_neg :=
    Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hsub_neg hp1) (hsub_neg hq)
  have hsub_hasSum : HasSum (fun a : Fin 1 → ℕ ↦ (fc (a 0) : ℂ) *
      ∏ j : Fin 1, (p.1 j * starRingEnd ℂ (q j)) ^ a j) _ :=
    (hs_pos.hasSum.sub hs_neg.hasSum).congr_fun fun a ↦ by
      have hdiff_eq : max (fc (a 0)) 0 - max (-fc (a 0)) 0 = fc (a 0) := by
        rcases le_total 0 (fc (a 0)) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_neg_eq_add, zero_add]
      rw [← sub_mul, ← Complex.ofReal_sub, hdiff_eq]
  exact ((finOneNatEquiv.symm.hasSum_iff
    (f := fun n ↦ (fc n : ℂ) * (p.1 0 * starRingEnd ℂ (q 0)) ^ n).mpr
      (hF (p.1 0) (mem_ball_finOne.mp hp1) (q 0) (mem_ball_finOne.mp hq))).congr_fun fun a ↦ by
        simp [finOneNatEquiv]).unique hsub_hasSum

/-- If `k` (`kc 0 = 1`) is nonvanishing on `ball (0 : ℂ) r` (`0 < r`) and every `divSeriesCoeff fc
kc n` is nonnegative, then `divSeriesCoeff fc kc` converges to `F z w / k z w` on all of `ball 0 r`
and `(z, w) ↦ F z w / k z w` is positive semidefinite on `ball (0 : ℂ) r`. -/
theorem hasSum_and_posSemidef_div_of_nonneg_divSeriesCoeff {kc fc : ℕ → ℝ} {k F : ℂ → ℂ → ℂ}
    {r : ℝ} (hr : 0 < r) (hk0 : kc 0 = 1)
    (hk : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (kc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (k z w))
    (hF : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w))
    (hk_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, k z w ≠ 0)
    (hnn : ∀ n : ℕ, 0 ≤ divSeriesCoeff fc kc n) :
    (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (divSeriesCoeff fc kc n : ℂ) * (z * starRingEnd ℂ w) ^ n)
        (F z w / k z w)) ∧
      Matrix.PosSemidef fun z w : ball (0 : ℂ) r ↦ F z.1 w.1 / k z.1 w.1 := by
  let c : (Fin 1 → ℕ) → ℝ := fun a ↦ divSeriesCoeff fc kc (a 0)
  have hc_nn : ∀ a, 0 ≤ c a := fun a ↦ hnn (a 0)
  obtain ⟨δ, hδ_pos, _, hloc⟩ := exists_ball_hasSum_invSeriesCoeff_and_divSeriesCoeff hr hk0 hk hF
  have hsub_δ := ball_subset_diagConvDomain_of_summable fun s hs0 hsδ ↦
    summable_abs_mul_pow_of_hasSum_ball hδ_pos (fun z hz w hw ↦ (hloc z hz w hw).2.2) hs0 hsδ
  let Ω : Set (Fin 1 → ℂ) := ball (0 : Fin 1 → ℂ) r
  let kExt : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ := fun z w ↦ F (z 0) (w 0) / k (z 0) (w 0)
  have hkExt_diff : DifferentiableOn ℂ (fun p : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ kExt p.1 (star p.2))
      (Ω ×ˢ (star '' Ω)) := by
    refine ((differentiableOn_sesqui_of_hasSum_ball hr hF).mul
      ((differentiableOn_sesqui_of_hasSum_ball hr hk).inv fun p ⟨hp1, q, hq, hqp⟩ ↦ ?_)).congr
      fun p _ ↦ div_eq_mul_inv _ _
    rw [show star p.2 = q by rw [← hqp, star_star]]
    exact hk_ne (p.1 0) (mem_ball_finOne.mp hp1) (q 0) (mem_ball_finOne.mp hq)
  have heq_on (z w : Fin 1 → ℂ) (hz : z ∈ Ω ∩ Complex.diagConvDomain c)
      (hw : w ∈ Ω ∩ Complex.diagConvDomain c) : kExt z w = Complex.diagSeriesKernel c z w := by
    have hz_c := mem_ball_finOne.mp hz.1; have hw_c := mem_ball_finOne.mp hw.1
    have hc_hasSum : HasSum (fun n : ℕ ↦ (divSeriesCoeff fc kc n : ℂ) *
        (z 0 * starRingEnd ℂ (w 0)) ^ n) (Complex.diagSeriesKernel c z w) := by
      rw [Complex.diagSeriesKernel_def]
      exact (finOneNatEquiv.hasSum_iff.mpr
        (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hz.2 hw.2).hasSum).congr_fun
        fun n ↦ by simp [c, finOneNatEquiv]
    have hprod_F : HasSum (fun n : ℕ ↦ ((∑ j ∈ Finset.range (n + 1),
        divSeriesCoeff fc kc j * kc (n - j) : ℝ) : ℂ) * (z 0 * starRingEnd ℂ (w 0)) ^ n)
        (F (z 0) (w 0)) := by
      simp_rw [sum_divSeriesCoeff_mul_eq hk0 fc]; exact hF (z 0) hz_c (w 0) hw_c
    exact ((eq_div_iff (hk_ne (z 0) hz_c (w 0) hw_c)).mpr
      ((hasSum_cauchy_pow hc_hasSum (hk (z 0) hz_c (w 0) hw_c)).unique hprod_F)).symm
  have hΩ_sub : Ω ⊆ Complex.diagConvDomain c :=
    subset_diagConvDomain_of_eqOn hc_nn (hsub_δ (mem_ball_self hδ_pos)) isOpen_ball
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hkExt_diff
      fun z hz w hw ↦ heq_on z w hz hw
  refine ⟨fun z hz w hw ↦ ?_, ?_⟩
  · have hz₁ : (fun _ : Fin 1 ↦ z) ∈ Ω := mem_ball_finOne.mpr hz
    have hw₁ : (fun _ : Fin 1 ↦ w) ∈ Ω := mem_ball_finOne.mpr hw
    have heq := heq_on _ _ ⟨hz₁, hΩ_sub hz₁⟩ ⟨hw₁, hΩ_sub hw₁⟩
    dsimp only [kExt] at heq; rw [heq, Complex.diagSeriesKernel_def]
    exact (finOneNatEquiv.hasSum_iff.mpr
      (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hΩ_sub hz₁)
        (hΩ_sub hw₁)).hasSum).congr_fun fun n ↦ by simp [c, finOneNatEquiv]
  · let emb : ball (0 : ℂ) r → Ω := fun z ↦ ⟨fun _ ↦ z.1, mem_ball_finOne.mpr z.2⟩
    have hker_eq : (fun z w : ball (0 : ℂ) r ↦ F z.1 w.1 / k z.1 w.1) =
        (Matrix.of fun z w : Ω ↦ Complex.diagSeriesKernel c z.1 w.1).submatrix emb emb := by
      ext z w; exact heq_on (emb z).1 (emb w).1 ⟨(emb z).2, hΩ_sub (emb z).2⟩
        ⟨(emb w).2, hΩ_sub (emb w).2⟩
    exact hker_eq ▸ (((Complex.isHolomorphicKernelOn_diagSeriesKernel hc_nn).mono
      hΩ_sub).posSemidef).submatrix emb

/-- Equivalence between positive semidefiniteness of `(z, w) ↦ F z w / k z w` on `ball (0 : ℂ) r`
and nonnegativity of all `divSeriesCoeff fc kc n` when `k` (`kc 0 = 1`) is nonvanishing on `ball 0
r`. -/
theorem posSemidef_div_iff_nonneg_divSeriesCoeff {kc fc : ℕ → ℝ} {k F : ℂ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hk0 : kc 0 = 1)
    (hk : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (kc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (k z w))
    (hF : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w))
    (hk_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, k z w ≠ 0) :
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ F z.1 w.1 / k z.1 w.1) ↔
      ∀ n : ℕ, 0 ≤ divSeriesCoeff fc kc n :=
  ⟨nonneg_divSeriesCoeff_of_posSemidef_div hr hk0 hk hF,
    fun hnn ↦ (hasSum_and_posSemidef_div_of_nonneg_divSeriesCoeff hr hk0 hk hF hk_ne hnn).2⟩

/-- Univariate-to-`Fin 1` characterization of `IsNormalizedDiagHolomorphicKernelOn` on an open disc
`ball (0 : Fin 1 → ℂ) r`. -/
theorem isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff {r : ℝ} {k : ℂ → ℂ → ℂ} {kc : ℕ → ℝ} :
    IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r) (fun z w ↦ k (z 0) (w 0))
        (fun a ↦ kc (a 0)) ↔
      0 < r ∧ kc 0 = 1 ∧ (∀ n, 0 < kc n) ∧ ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        HasSum (fun n : ℕ ↦ (kc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (k z w) := by
  constructor
  · intro hk; have h0_mem := hk.isDiagHolomorphicKernelOn.zero_mem
    rw [mem_ball_zero_iff, norm_zero] at h0_mem
    exact ⟨h0_mem, hk.coeff_zero, fun n ↦ hk.isDiagHolomorphicKernelOn.coeff_pos (fun _ ↦ n),
      fun z hz w hw ↦ (finOneNatEquiv.hasSum_iff.mpr
        (hk.isDiagHolomorphicKernelOn.hasSum (mem_ball_finOne (z := fun _ ↦ z).mpr hz)
          (mem_ball_finOne (z := fun _ ↦ w).mpr hw))).congr_fun fun n ↦ by simp [finOneNatEquiv]⟩
  · rintro ⟨hr, hk0, hk_pos, hk_sum⟩
    rw [isNormalizedDiagHolomorphicKernelOn_iff, isDiagHolomorphicKernelOn_iff_diagConvDomain]
    refine ⟨⟨isOpen_ball, (convex_ball 0 r).isPreconnected, mem_ball_self hr,
      fun a ↦ hk_pos (a 0), ball_subset_diagConvDomain_of_summable fun s hs0 hsr ↦
        summable_abs_mul_pow_of_hasSum_ball hr hk_sum hs0 hsr, fun z hz w hw ↦ ?_⟩, hk0⟩
    rw [Complex.diagSeriesKernel_def,
      ← (hk_sum (z 0) (mem_ball_finOne.mp hz) (w 0) (mem_ball_finOne.mp hw)).tsum_eq,
      ← finOneNatEquiv.tsum_eq]
    exact tsum_congr fun n ↦ by simp [finOneNatEquiv]

end AnalyticQuotientBridge

/-! ### 3. Iterated and Masked Monomial-Subtraction Sequences -/

section IteratedAndMaskedSubtraction

/-- Coefficient sequence of the iterated subtraction kernel `ℓ_{(m_0, ..., m_j)}`. -/
def iterSubSeqCoeff (kc ℓc : ℕ → ℝ) (m : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, n => if n = m 0 then ℓc n - divSeriesCoeff ℓc kc (m 0) else ℓc n
  | j + 1, n => if n = m (j + 1) then
      iterSubSeqCoeff kc ℓc m j n - divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m (j + 1))
    else iterSubSeqCoeff kc ℓc m j n
@[simp] theorem iterSubSeqCoeff_zero (kc ℓc : ℕ → ℝ) (m : ℕ → ℕ) (n : ℕ) :
    iterSubSeqCoeff kc ℓc m 0 n =
      if n = m 0 then ℓc n - divSeriesCoeff ℓc kc (m 0) else ℓc n := by rfl
@[simp] theorem iterSubSeqCoeff_succ (kc ℓc : ℕ → ℝ) (m : ℕ → ℕ) (j n : ℕ) :
    iterSubSeqCoeff kc ℓc m (j + 1) n = if n = m (j + 1) then
      iterSubSeqCoeff kc ℓc m j n - divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m (j + 1))
    else iterSubSeqCoeff kc ℓc m j n := by rfl
private lemma iterSubSeqCoeff_eq_of_forall_ne (kc ℓc : ℕ → ℝ) (m : ℕ → ℕ) {j n : ℕ}
    (hne : ∀ k ≤ j, n ≠ m k) : iterSubSeqCoeff kc ℓc m j n = ℓc n := by
  induction j with
  | zero => simp [hne 0 le_rfl]
  | succ j ih => simp [hne (j + 1) le_rfl, ih fun k hk ↦ hne k (Nat.le_succ_of_le hk)]
private lemma iterSubSeqCoeff_eq_of_forall_gt (kc ℓc : ℕ → ℝ) (m : ℕ → ℕ) {i j n : ℕ}
    (hij : i ≤ j) (hgt : ∀ k, i < k → k ≤ j → n < m k) :
    ∀ q ≤ n, iterSubSeqCoeff kc ℓc m j q = iterSubSeqCoeff kc ℓc m i q := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact fun _ _ ↦ rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact fun _ _ ↦ rfl
    · intro q h; have := hgt (j + 1) hlt le_rfl; rw [iterSubSeqCoeff_succ, ite_eq_right (by omega)]
      exact ih (Nat.lt_succ_iff.mp hlt) (fun k hik hkj ↦ hgt k hik (Nat.le_succ_of_le hkj)) q h
/-- The `m_j`-th quotient coefficient of `iterSubSeqCoeff kc ℓc m j` vanishes identically. -/
@[simp] theorem divSeriesCoeff_iterSubSeqCoeff_self (kc ℓc : ℕ → ℝ) (m : ℕ → ℕ) (j : ℕ) :
    divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m j) = 0 := by
  cases j with
  | zero =>
    rw [show iterSubSeqCoeff kc ℓc m 0 = fun q ↦ ℓc q - if q = m 0 then divSeriesCoeff ℓc kc (m 0)
      else 0 by ext q; simp only [iterSubSeqCoeff_zero]; split_ifs <;> ring,
      divSeriesCoeff_sub_ite_self, sub_self]
  | succ j =>
    rw [show iterSubSeqCoeff kc ℓc m (j + 1) = fun q ↦ iterSubSeqCoeff kc ℓc m j q -
      if q = m (j + 1) then divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m (j + 1)) else 0 by
        ext q; simp only [iterSubSeqCoeff_succ]; split_ifs <;> ring,
      divSeriesCoeff_sub_ite_self, sub_self]
/-- Iterated subtraction kernel `ℓ_{(m_0, ..., m_j)}(z, w)` associated with `(kc, ℓc, ℓ)` and `m`.
-/
def iterSubSeqKernel (kc ℓc : ℕ → ℝ) (ℓ : ℂ → ℂ → ℂ) (m : ℕ → ℕ) : ℕ → ℂ → ℂ → ℂ
  | 0, z, w => ℓ z w - (divSeriesCoeff ℓc kc (m 0) : ℂ) * (z * starRingEnd ℂ w) ^ m 0
  | j + 1, z, w => iterSubSeqKernel kc ℓc ℓ m j z w -
      (divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m (j + 1)) : ℂ) *
        (z * starRingEnd ℂ w) ^ m (j + 1)
@[simp] theorem iterSubSeqKernel_zero (kc ℓc : ℕ → ℝ) (ℓ : ℂ → ℂ → ℂ) (m : ℕ → ℕ) (z w : ℂ) :
    iterSubSeqKernel kc ℓc ℓ m 0 z w =
      ℓ z w - (divSeriesCoeff ℓc kc (m 0) : ℂ) * (z * starRingEnd ℂ w) ^ m 0 := by rfl
@[simp] theorem iterSubSeqKernel_succ (kc ℓc : ℕ → ℝ) (ℓ : ℂ → ℂ → ℂ) (m : ℕ → ℕ) (j : ℕ)
    (z w : ℂ) : iterSubSeqKernel kc ℓc ℓ m (j + 1) z w = iterSubSeqKernel kc ℓc ℓ m j z w -
      (divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m (j + 1)) : ℂ) *
        (z * starRingEnd ℂ w) ^ m (j + 1) := by rfl
/-- Power-series expansion of `iterSubSeqKernel kc ℓc ℓ m j z w` with coefficients
`iterSubSeqCoeff kc ℓc m j`. -/
theorem hasSum_iterSubSeqCoeff {kc ℓc : ℕ → ℝ} {ℓ : ℂ → ℂ → ℂ} (m : ℕ → ℕ) (j : ℕ) {z w : ℂ}
    (hℓ : HasSum (fun n : ℕ ↦ (ℓc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (ℓ z w)) :
    HasSum (fun n : ℕ ↦ (iterSubSeqCoeff kc ℓc m j n : ℂ) * (z * starRingEnd ℂ w) ^ n)
      (iterSubSeqKernel kc ℓc ℓ m j z w) := by
  induction j with
  | zero =>
    refine (hℓ.sub (hasSum_ite_eq (m 0)
      ((divSeriesCoeff ℓc kc (m 0) : ℂ) * (z * starRingEnd ℂ w) ^ m 0))).congr_fun fun n ↦ ?_
    simp only [iterSubSeqCoeff_zero]; split_ifs with hn; · subst hn; push_cast; ring
    · simp
  | succ j ih =>
    refine (ih.sub (hasSum_ite_eq (m (j + 1))
      ((divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc (m (j + 1)) : ℂ) *
        (z * starRingEnd ℂ w) ^ m (j + 1)))).congr_fun fun n ↦ ?_
    simp only [iterSubSeqCoeff_succ]; split_ifs with hn; · subst hn; push_cast; ring
    · simp
/-- For `m = id` (`m_k = k`), `iterSubSeqCoeff kc ℓc id j` truncates `ℓ_0, ..., ℓ_j` to `0`. -/
theorem iterSubSeqCoeff_id (kc ℓc : ℕ → ℝ) (j n : ℕ) :
    iterSubSeqCoeff kc ℓc id j n = if j < n then ℓc n else 0 := by
  induction j generalizing n with
  | zero => by_cases hn : n = 0 <;> simp [hn, Nat.pos_iff_ne_zero]
  | succ j ih =>
    have hdiv : divSeriesCoeff (iterSubSeqCoeff kc ℓc id j) kc (j + 1) = ℓc (j + 1) := by
      rw [divSeriesCoeff, Finset.sum_eq_single 0]; · simp [ih (j + 1)]
      · intro r hr _; have := Finset.mem_range.mp hr
        simp [ih (j + 1 - r), show ¬ j < j + 1 - r by omega]
      · simp
    rw [iterSubSeqCoeff_succ, id_eq, hdiv]
    by_cases hn : n = j + 1; · subst hn; simp [ih (j + 1)]
    · rw [ite_eq_right hn, ih n]; simp [show (j < n) ↔ (j + 1 < n) by omega]
/-- For `m = id`, `iterSubSeqKernel kc ℓc ℓ id j z w = ℓ z w - ∑_{k=0}^j ℓ_k (z conj w)^k`. -/
theorem iterSubSeqKernel_id (kc ℓc : ℕ → ℝ) (ℓ : ℂ → ℂ → ℂ) (j : ℕ) (z w : ℂ) :
    iterSubSeqKernel kc ℓc ℓ id j z w =
      ℓ z w - ∑ k ∈ Finset.range (j + 1), (ℓc k : ℂ) * (z * starRingEnd ℂ w) ^ k := by
  induction j with | zero => simp | succ j ih =>
    have hdiv : divSeriesCoeff (iterSubSeqCoeff kc ℓc id j) kc (j + 1) = ℓc (j + 1) := by
      rw [divSeriesCoeff, Finset.sum_eq_single 0]; · simp [iterSubSeqCoeff_id]
      · intro r hr _; have := Finset.mem_range.mp hr
        simp [iterSubSeqCoeff_id, show ¬ j < j + 1 - r by omega]
      · simp
    rw [iterSubSeqKernel_succ, ih, id_eq, hdiv,
      Finset.sum_range_succ (fun k ↦ (ℓc k : ℂ) * (z * starRingEnd ℂ w) ^ k) (j + 1)]; ring

/-- Masked subtraction sequence `ℓ_{[0, 1, ..., m]}` (Eq. (9.3) (newnot)). -/
def maskedSubCoeff (kc ℓc aTilde : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then ℓc 0 - aTilde 0 * divSeriesCoeff ℓc kc 0 else ℓc n
  | m + 1, n => if n = m + 1 then maskedSubCoeff kc ℓc aTilde m n -
      aTilde (m + 1) * divSeriesCoeff (maskedSubCoeff kc ℓc aTilde m) kc (m + 1)
    else maskedSubCoeff kc ℓc aTilde m n
@[simp] theorem maskedSubCoeff_zero (kc ℓc aTilde : ℕ → ℝ) (n : ℕ) :
    maskedSubCoeff kc ℓc aTilde 0 n =
      if n = 0 then ℓc 0 - aTilde 0 * divSeriesCoeff ℓc kc 0 else ℓc n := by rfl
@[simp] theorem maskedSubCoeff_succ (kc ℓc aTilde : ℕ → ℝ) (m n : ℕ) :
    maskedSubCoeff kc ℓc aTilde (m + 1) n = if n = m + 1 then maskedSubCoeff kc ℓc aTilde m n -
      aTilde (m + 1) * divSeriesCoeff (maskedSubCoeff kc ℓc aTilde m) kc (m + 1)
    else maskedSubCoeff kc ℓc aTilde m n := by rfl
private lemma maskedSubCoeff_of_lt (kc ℓc aTilde : ℕ → ℝ) {m p : ℕ} (hmp : m < p) :
    maskedSubCoeff kc ℓc aTilde m p = ℓc p := by
  induction m with
  | zero => simp [show p ≠ 0 by omega]
  | succ m ih => rw [maskedSubCoeff_succ, ite_eq_right (by omega)]; exact ih (by omega)
private lemma maskedSubCoeff_at_zero (kc ℓc aTilde : ℕ → ℝ) (m : ℕ) :
    maskedSubCoeff kc ℓc aTilde m 0 = ℓc 0 - aTilde 0 * divSeriesCoeff ℓc kc 0 := by
  induction m with | zero => simp | succ _ ih => simp [ih]
private lemma maskedSubCoeff_of_le (kc ℓc aTilde : ℕ → ℝ) {q m : ℕ} (hqm : q + 1 ≤ m) :
    maskedSubCoeff kc ℓc aTilde m (q + 1) =
      ℓc (q + 1) - aTilde (q + 1) * divSeriesCoeff (maskedSubCoeff kc ℓc aTilde q) kc (q + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hqm with heq | hlt
    · cases Nat.succ.inj heq
      rw [maskedSubCoeff_succ, ite_eq_left rfl, maskedSubCoeff_of_lt _ _ _ (Nat.lt_succ_self q)]
    · rw [maskedSubCoeff_succ, ite_eq_right (by omega)]; exact ih (Nat.lt_succ_iff.mp hlt)
private lemma maskedSubCoeff_eq_of_forall_zero_Ioc (kc ℓc : ℕ → ℝ) {aTilde : ℕ → ℝ} {q p : ℕ}
    (hqp : q ≤ p) (hz : ∀ r, q < r → r ≤ p → aTilde r = 0) :
    maskedSubCoeff kc ℓc aTilde p = maskedSubCoeff kc ℓc aTilde q := by
  induction p with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hqp; rfl
  | succ p ih =>
    rcases eq_or_lt_of_le hqp with rfl | hlt; · rfl
    · ext n; rw [maskedSubCoeff_succ, hz (p + 1) hlt le_rfl, zero_mul, sub_zero,
        ih (Nat.lt_succ_iff.mp hlt) fun r hqr hrp ↦ hz r hqr (Nat.le_succ_of_le hrp)]
      split_ifs <;> rfl

/-- When `aTilde` vanishes on `{0, ..., m}`, `maskedSubCoeff kc ℓc aTilde m = ℓc`. -/
theorem maskedSubCoeff_eq_self_of_forall_zero (kc ℓc : ℕ → ℝ) {aTilde : ℕ → ℝ} {m : ℕ}
    (hz : ∀ r ≤ m, aTilde r = 0) : maskedSubCoeff kc ℓc aTilde m = ℓc := by
  rw [maskedSubCoeff_eq_of_forall_zero_Ioc kc ℓc (Nat.zero_le m) fun r _ hrm ↦ hz r hrm]
  ext n; simp only [maskedSubCoeff_zero, hz 0 (Nat.zero_le m), zero_mul, sub_zero]
  split_ifs with hn <;> simp [hn]

/-- When `m : ℕ → ℕ` is strictly increasing with `m i ≤ p` and `aTilde` is the `{0, 1}` indicator
of `{m 0, ..., m i}` on `{0, ..., p}`, `maskedSubCoeff kc ℓc aTilde p = iterSubSeqCoeff kc ℓc m i`.
-/
theorem maskedSubCoeff_eq_iterSubSeqCoeff (kc ℓc : ℕ → ℝ) {m : ℕ → ℕ} (hm : StrictMono m)
    {aTilde : ℕ → ℝ} {i p : ℕ} (hmip : m i ≤ p)
    (ha : ∀ r ≤ p, aTilde r = if ∃ k ≤ i, m k = r then 1 else 0) :
    maskedSubCoeff kc ℓc aTilde p = iterSubSeqCoeff kc ℓc m i := by
  induction i generalizing p with
  | zero =>
    rw [maskedSubCoeff_eq_of_forall_zero_Ioc kc ℓc hmip fun r hmr hrp ↦ by
      rw [ha r hrp, ite_eq_right]; rintro ⟨k, hk0, rfl⟩; obtain rfl := Nat.eq_zero_of_le_zero hk0
      omega]
    cases hm0 : m 0 with
    | zero =>
      have ha0 : aTilde 0 = 1 := by rw [ha 0 (Nat.zero_le p), ite_eq_left ⟨0, le_rfl, hm0⟩]
      ext n; simp only [maskedSubCoeff_zero, iterSubSeqCoeff_zero, hm0, ha0, one_mul,
        divSeriesCoeff_zero]; split_ifs with hn; · subst hn; rfl
      · rfl
    | succ q =>
      have hq_eq : maskedSubCoeff kc ℓc aTilde q = ℓc :=
        maskedSubCoeff_eq_self_of_forall_zero kc ℓc fun r hrq ↦ by
          rw [ha r (by omega), ite_eq_right]; rintro ⟨k, hk0, rfl⟩
          obtain rfl := Nat.eq_zero_of_le_zero hk0; omega
      have haq : aTilde (q + 1) = 1 := by rw [ha (q + 1) (by omega), ite_eq_left ⟨0, le_rfl, hm0⟩]
      ext n; rw [maskedSubCoeff_succ, hq_eq, haq, one_mul, iterSubSeqCoeff_zero, hm0]
  | succ i ih =>
    rw [maskedSubCoeff_eq_of_forall_zero_Ioc kc ℓc hmip fun r hmr hrp ↦ by
      rw [ha r hrp, ite_eq_right]; rintro ⟨k, hki, rfl⟩; have := hm.monotone hki; omega]
    have hlt_m : m i < m (i + 1) := hm (Nat.lt_succ_self i)
    obtain ⟨q, hmq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m (i + 1) ≠ 0)
    have hprev := ih (by omega : m i ≤ q) fun r hrq ↦ by
      rw [ha r (by omega)]; refine if_congr ⟨fun ⟨k, hk, hkr⟩ ↦ ⟨k, ?_, hkr⟩,
        fun ⟨k, hk, hkr⟩ ↦ ⟨k, Nat.le_succ_of_le hk, hkr⟩⟩ rfl rfl
      by_contra hnot; have := hm.monotone (show i + 1 ≤ k by omega); omega
    have haq : aTilde (q + 1) = 1 := by
      rw [ha (q + 1) (by omega), ite_eq_left ⟨i + 1, le_rfl, hmq⟩]
    ext n; rw [hmq, maskedSubCoeff_succ, hprev, haq, one_mul, iterSubSeqCoeff_succ, hmq]

end IteratedAndMaskedSubtraction

/-! ### 4. Double-Induction Coefficient Identity and Bidirectional Characterization -/

section DoubleInductionAndCharacterization

private lemma invSeriesCoeff_succ_mul_eq {kc : ℕ → ℝ} (hk0 : kc 0 = 1) (d : ℕ) (x : ℝ) :
    invSeriesCoeff kc (d + 1) * x =
      - (x * kc (d + 1)) - ∑ i ∈ Finset.range d, invSeriesCoeff kc (i + 1) * (x * kc (d - i)) := by
  have hz := sum_invSeriesCoeff_mul_eq_zero hk0 d
  rw [Finset.sum_range_succ', Finset.sum_range_succ] at hz
  simp only [invSeriesCoeff_zero, one_mul, Nat.sub_zero, Nat.sub_self, hk0, mul_one,
    Nat.succ_sub_succ_eq_sub] at hz
  rw [show invSeriesCoeff kc (d + 1) = - kc (d + 1) -
      ∑ i ∈ Finset.range d, invSeriesCoeff kc (i + 1) * kc (d - i) by linarith,
    sub_mul, neg_mul, Finset.sum_mul, mul_comm (kc (d + 1)) x]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Double-induction quotient-coefficient identity Eq. (9.4) (coeff): for normalized
`kc, ℓc : ℕ → ℝ`
(`kc 0 = 1`, `ℓc 0 = 1`), `aTilde r = 1 - a r`, `v 0 = a 0`, and
`v (r + 1) = a (r + 1) * (ℓc (r + 1) - ∑ j ∈ range (r + 1), v j * kc (r + 1 - j))`, every `n : ℕ`
satisfies `(ℓ_{[0, ..., n]} / k)_{n+1} = ℓ_{n+1} - ∑_{m=0}^n v_m * k_{n+1-m}`. -/
theorem divSeriesCoeff_maskedSubCoeff_succ_eq {kc ℓc a aTilde v : ℕ → ℝ} (hk0 : kc 0 = 1)
    (hℓ0 : ℓc 0 = 1) (haTilde : ∀ r, aTilde r = 1 - a r) (hv0 : v 0 = a 0)
    (hv_succ : ∀ r,
      v (r + 1) = a (r + 1) * (ℓc (r + 1) - ∑ j ∈ Finset.range (r + 1), v j * kc (r + 1 - j)))
    (n : ℕ) : divSeriesCoeff (maskedSubCoeff kc ℓc aTilde n) kc (n + 1) =
      ℓc (n + 1) - ∑ m ∈ Finset.range (n + 1), v m * kc (n + 1 - m) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Nat.zero_add, divSeriesCoeff_one, maskedSubCoeff_of_lt kc ℓc aTilde zero_lt_one,
        maskedSubCoeff_at_zero, divSeriesCoeff_zero, hℓ0, mul_one, haTilde 0, Finset.sum_range_one,
        Nat.sub_zero, hv0]; ring
    | succ ρ =>
      let b : ℕ → ℝ := invSeriesCoeff kc; let F : ℕ → ℝ := maskedSubCoeff kc ℓc aTilde (ρ + 1)
      let P (t : ℕ) : ℝ := ℓc (ρ + 2) - (∑ m ∈ Finset.range t, v m * kc (ρ + 2 - m)) +
          (∑ i ∈ Finset.range (ρ + 1 - t), b (i + 1) * (a (ρ + 1 - i) *
              (ℓc (ρ + 1 - i) - ∑ m ∈ Finset.range t, v m * kc (ρ + 1 - i - m)) +
            aTilde (ρ + 1 - i) * ∑ m ∈ Finset.Ico t (ρ + 1 - i), v m * kc (ρ + 1 - i - m))) +
          b (ρ + 2 - t) * v t
      have hLHS : divSeriesCoeff F kc (ρ + 2) = P 0 := by
        rw [divSeriesCoeff, Finset.sum_range_succ', Finset.sum_range_succ]
        change (∑ i ∈ Finset.range (ρ + 1), F (ρ + 2 - (i + 1)) * b (i + 1)) +
          F (ρ + 2 - (ρ + 1 + 1)) * b (ρ + 1 + 1) + F (ρ + 2 - 0) * b 0 = P 0
        have htop : F (ρ + 2 - 0) * b 0 = ℓc (ρ + 2) := by
          dsimp only [F, b]; rw [Nat.sub_zero, invSeriesCoeff_zero, mul_one,
            maskedSubCoeff_of_lt kc ℓc aTilde (Nat.lt_succ_self (ρ + 1))]
        have hbot : F (ρ + 2 - (ρ + 1 + 1)) * b (ρ + 1 + 1) = b (ρ + 2) * v 0 := by
          rw [Nat.sub_self]; dsimp only [F, b]
          rw [maskedSubCoeff_at_zero, divSeriesCoeff_zero, hℓ0, mul_one, haTilde 0, sub_sub_cancel,
            ← hv0, mul_comm]
        have hmid : (∑ i ∈ Finset.range (ρ + 1), F (ρ + 2 - (i + 1)) * b (i + 1)) =
            ∑ i ∈ Finset.range (ρ + 1), b (i + 1) * (a (ρ + 1 - i) * (ℓc (ρ + 1 - i) - 0) +
              aTilde (ρ + 1 - i) * ∑ m ∈ Finset.Ico 0 (ρ + 1 - i), v m * kc (ρ + 1 - i - m)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have := Finset.mem_range.mp hi; let q : ℕ := ρ - i
            rw [show ρ + 2 - (i + 1) = q + 1 by omega, show ρ + 1 - i = q + 1 by omega]
            dsimp only [F]; rw [maskedSubCoeff_of_le kc ℓc aTilde (by omega : q + 1 ≤ ρ + 1),
              ih q (by omega : q < ρ + 1), Nat.Ico_zero_eq_range, haTilde (q + 1)]; ring
        rw [htop, hbot, hmid]; dsimp only [P]; simp only [Nat.sub_zero, Finset.range_zero,
          Finset.sum_empty]; ring
      have hP_step : ∀ t ≤ ρ, P t = P (t + 1) := fun t ht ↦ by
        have hb_step : b (ρ + 2 - t) * v t = - (v t * kc (ρ + 2 - t)) -
            ∑ i ∈ Finset.range (ρ + 1 - t), b (i + 1) * (v t * kc (ρ + 1 - i - t)) := by
          have h := invSeriesCoeff_succ_mul_eq hk0 (ρ + 1 - t) (v t)
          rw [show ρ + 1 - t + 1 = ρ + 2 - t by omega] at h; refine h.trans ?_; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            have := Finset.mem_range.mp hi; rw [show ρ + 1 - t - i = ρ + 1 - i - t by omega]
        have hmid : (∑ i ∈ Finset.range (ρ + 1 - t), b (i + 1) * (a (ρ + 1 - i) *
                (ℓc (ρ + 1 - i) - ∑ m ∈ Finset.range t, v m * kc (ρ + 1 - i - m)) +
              aTilde (ρ + 1 - i) * ∑ m ∈ Finset.Ico t (ρ + 1 - i), v m * kc (ρ + 1 - i - m))) -
            (∑ i ∈ Finset.range (ρ + 1 - t), b (i + 1) * (v t * kc (ρ + 1 - i - t))) =
            (∑ i ∈ Finset.range (ρ + 1 - (t + 1)), b (i + 1) * (a (ρ + 1 - i) *
                (ℓc (ρ + 1 - i) - ∑ m ∈ Finset.range (t + 1), v m * kc (ρ + 1 - i - m)) +
              aTilde (ρ + 1 - i) *
                ∑ m ∈ Finset.Ico (t + 1) (ρ + 1 - i), v m * kc (ρ + 1 - i - m))) +
              b (ρ + 2 - (t + 1)) * v (t + 1) := by
          rw [← Finset.sum_sub_distrib, show (∑ i ∈ Finset.range (ρ + 1 - t), _) =
            ∑ i ∈ Finset.range (ρ + 1 - t), b (i + 1) * (a (ρ + 1 - i) *
                (ℓc (ρ + 1 - i) - ∑ m ∈ Finset.range (t + 1), v m * kc (ρ + 1 - i - m)) +
              aTilde (ρ + 1 - i) * ∑ m ∈ Finset.Ico (t + 1) (ρ + 1 - i), v m * kc (ρ + 1 - i - m))
            from Finset.sum_congr rfl fun i hi ↦ by
              have hlt_p : t < ρ + 1 - i := by have := Finset.mem_range.mp hi; omega
              rw [Finset.sum_eq_sum_Ico_succ_bot hlt_p, Finset.sum_range_succ _ t,
                haTilde (ρ + 1 - i)]; ring,
            show ρ + 1 - t = (ρ + 1 - (t + 1)) + 1 by omega, Finset.sum_range_succ]
          congr 1; rw [show ρ + 1 - (ρ + 1 - (t + 1)) = t + 1 by omega,
            show (ρ + 1 - (t + 1)) + 1 = ρ + 2 - (t + 1) by omega,
            Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, hv_succ t]
        dsimp only [P]; rw [Finset.sum_range_succ _ t]; linarith [hb_step, hmid]
      have hP_end : ∀ s ≤ ρ + 1, P 0 = P s := fun s hs ↦ by
        induction s with
        | zero => rfl
        | succ s ihs => exact (ihs (Nat.le_of_succ_le hs)).trans (hP_step s (Nat.lt_succ_iff.mp hs))
      rw [hLHS, hP_end (ρ + 1) le_rfl]; dsimp only [P, b]
      rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero,
        show ρ + 2 - (ρ + 1) = 1 by omega, invSeriesCoeff_one, Finset.sum_range_succ _ (ρ + 1),
        show ρ + 2 - (ρ + 1) = 1 by omega]; ring

private lemma sum_erase_multiBox_finOne_eq_range (f g : (Fin 1 → ℕ) → ℝ) (m : ℕ) :
    ∑ u ∈ (multiBox (fun _ : Fin 1 ↦ m)).erase (fun _ : Fin 1 ↦ m),
        f u * g ((fun _ : Fin 1 ↦ m) - u) =
      ∑ j ∈ Finset.range m, f (fun _ ↦ j) * g (fun _ ↦ m - j) := by
  classical
  refine Finset.sum_bij (fun u _ ↦ u 0) ?_ ?_ ?_ ?_
  · intro u hu; obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hu; rw [mem_multiBox_iff] at hle
    exact Finset.mem_range.mpr (lt_of_le_of_ne (hle 0) fun heq ↦
      hne (funext fun r ↦ by fin_cases r; exact heq))
  · intro u₁ _ u₂ _ heq; exact funext fun r ↦ by fin_cases r; exact heq
  · intro j hj; refine ⟨fun _ ↦ j, Finset.mem_erase.mpr ⟨fun heq ↦ ?_, mem_multiBox_iff.mpr
      fun r ↦ ?_⟩, rfl⟩
    · have := congrFun heq 0; have := Finset.mem_range.mp hj; omega
    · fin_cases r; exact (Finset.mem_range.mp hj).le
  · intro u _
    rw [← (show u = fun _ ↦ u 0 from funext fun r ↦ by fin_cases r; rfl),
      show ((fun _ : Fin 1 ↦ m) - u) = fun _ ↦ m - u 0 from funext fun r ↦ by fin_cases r; rfl]

/-- Specialization of `divSeriesCoeff_maskedSubCoeff_succ_eq` to `auxSeq` on `Fin 1 → ℕ` (covering
Eq. (9.4) (coeff) for every choice-sequence zero-set `S`). -/
theorem divSeriesCoeff_maskedSubCoeff_succ_eq_auxSeq {kc ℓc : ℕ → ℝ} (hk0 : kc 0 = 1)
    (hℓ0 : ℓc 0 = 1) (S : Set (Fin 1 → ℕ)) {aTilde : ℕ → ℝ}
    (haTilde : ∀ r, ((fun _ : Fin 1 ↦ r) ∈ S → aTilde r = 1) ∧
      ((fun _ : Fin 1 ↦ r) ∉ S → aTilde r = 0)) (n : ℕ) :
    divSeriesCoeff (maskedSubCoeff kc ℓc aTilde n) kc (n + 1) = ℓc (n + 1) -
      ∑ m ∈ Finset.range (n + 1),
        auxSeq (fun u : Fin 1 → ℕ ↦ kc (u 0)) (fun u : Fin 1 → ℕ ↦ ℓc (u 0)) S (fun _ ↦ m) *
          kc (n + 1 - m) := by
  classical
  let kc₁ : (Fin 1 → ℕ) → ℝ := fun u ↦ kc (u 0); let ℓ₁ : (Fin 1 → ℕ) → ℝ := fun u ↦ ℓc (u 0)
  let a : ℕ → ℝ := fun r ↦ if (fun _ : Fin 1 ↦ r) ∈ S then 0 else 1
  refine divSeriesCoeff_maskedSubCoeff_succ_eq (a := a) hk0 hℓ0 (fun r ↦ ?_) ?_ (fun r ↦ ?_) n
  · dsimp only [a]; by_cases hrS : (fun _ : Fin 1 ↦ r) ∈ S
    · rw [(haTilde r).1 hrS, ite_eq_left hrS, sub_zero]
    · rw [(haTilde r).2 hrS, ite_eq_right hrS, sub_self]
  · change auxSeq kc₁ ℓ₁ S 0 = if (0 : Fin 1 → ℕ) ∈ S then 0 else 1
    by_cases h0 : (0 : Fin 1 → ℕ) ∈ S
    · rw [auxSeq_of_mem kc₁ ℓ₁ h0, ite_eq_left h0]
    · rw [auxSeq_zero_of_notMem kc₁ ℓ₁ h0, ite_eq_right h0]
  · dsimp only [a]; by_cases hrS : (fun _ : Fin 1 ↦ r + 1) ∈ S
    · rw [auxSeq_of_mem kc₁ ℓ₁ hrS, ite_eq_left hrS, zero_mul]
    · rw [auxSeq_ne_zero_of_notMem kc₁ ℓ₁ (fun h ↦ Nat.succ_ne_zero r (congrFun h 0)) hrS,
        ite_eq_right hrS, one_mul, sum_erase_multiBox_finOne_eq_range (auxSeq kc₁ ℓ₁ S) kc₁ (r + 1)]

/-- Nonnegativity Eq. (9.6) (runout) of `(ℓ_{[0, ..., n]} / k)_{n+1}` under
`HasMatrixCompleteCaratheodory`. -/
theorem divSeriesCoeff_maskedSubCoeff_succ_nonneg {kc ℓc : ℕ → ℝ} (hk_nn : ∀ n, 0 ≤ kc n)
    (hℓ_pos : ∀ n, 0 < ℓc n) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1)
    (hCC : HasMatrixCompleteCaratheodory (fun u : Fin 1 → ℕ ↦ kc (u 0))
      (fun u : Fin 1 → ℕ ↦ ℓc (u 0))) (S : Set (Fin 1 → ℕ)) {aTilde : ℕ → ℝ}
    (haTilde : ∀ r, ((fun _ : Fin 1 ↦ r) ∈ S → aTilde r = 1) ∧
      ((fun _ : Fin 1 ↦ r) ∉ S → aTilde r = 0)) (n : ℕ) :
    0 ≤ divSeriesCoeff (maskedSubCoeff kc ℓc aTilde n) kc (n + 1) := by
  classical
  let kc₁ : (Fin 1 → ℕ) → ℝ := fun u ↦ kc (u 0); let ℓ₁ : (Fin 1 → ℕ) → ℝ := fun u ↦ ℓc (u 0)
  let d : Fin 1 → ℕ := fun _ ↦ n + 1
  rw [divSeriesCoeff_maskedSubCoeff_succ_eq_auxSeq hk0 hℓ0 S haTilde n]
  obtain ⟨_, hsum_le⟩ := auxSeq_nonneg_and_sum_le (kc := kc₁) (ℓc := ℓ₁)
    (fun u ↦ hk_nn (u 0)) (fun u ↦ hℓ_pos (u 0)) hk0 hℓ0 hCC S d
  rw [← Finset.add_sum_erase _ _ (mem_multiBox_iff.mpr le_rfl),
    sum_erase_multiBox_finOne_eq_range (auxSeq kc₁ ℓ₁ S) kc₁ (n + 1),
    show kc₁ (d - d) = 1 by simpa [kc₁, d] using hk0, mul_one] at hsum_le
  change 0 ≤ ℓ₁ d -
    ∑ m ∈ Finset.range (n + 1), auxSeq kc₁ ℓ₁ S (fun _ ↦ m) * kc₁ (fun _ ↦ n + 1 - m)
  linarith

/-- Bidirectional univariate coefficient characterization: for normalized strictly positive
`kc, ℓc : ℕ → ℝ`, `masterCertCoeff kc₁` is a formal Shimorin certificate for `(kc₁, ℓ₁)` on
`Fin 1 → ℕ` iff `(ℓ / k)_n ≥ 0` and `(ℓ_{(m_0, ..., m_j)} / k)_n ≥ 0` for all `StrictMono m`. -/
theorem isFormalShimorinCertificate_masterCertCoeff_finOne_iff_iterSubSeqCoeff {kc ℓc : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < kc n) (hℓ_pos : ∀ n, 0 < ℓc n) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) :
    IsFormalShimorinCertificate (fun a : Fin 1 → ℕ ↦ kc (a 0)) (fun a : Fin 1 → ℕ ↦ ℓc (a 0))
        (masterCertCoeff (fun a : Fin 1 → ℕ ↦ kc (a 0))) ↔
      (∀ n : ℕ, 0 ≤ divSeriesCoeff ℓc kc n) ∧ ∀ m : ℕ → ℕ, StrictMono m →
        ∀ j n : ℕ, 0 ≤ divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc n := by
  classical
  let kc₁ : (Fin 1 → ℕ) → ℝ := fun a ↦ kc (a 0); let ℓ₁ : (Fin 1 → ℕ) → ℝ := fun a ↦ ℓc (a 0)
  have hk_nn : ∀ n, 0 ≤ kc n := fun n ↦ (hk_pos n).le
  have hk₁_nn : ∀ a, 0 ≤ kc₁ a := fun a ↦ hk_nn (a 0)
  constructor
  · intro hcert
    have hCC := (isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory
      (fun a ↦ hk_pos (a 0)) (fun a ↦ hℓ_pos (a 0)) hk0 hℓ0).mp hcert
    have h0_nn (n : ℕ) : 0 ≤ divSeriesCoeff ℓc kc n := by
      cases n with
      | zero => rw [divSeriesCoeff_zero, hℓ0]; exact zero_le_one
      | succ p =>
        rw [← maskedSubCoeff_eq_self_of_forall_zero kc ℓc (aTilde := fun _ ↦ 0) (m := p)
          fun _ _ ↦ rfl]
        exact divSeriesCoeff_maskedSubCoeff_succ_nonneg hk_nn hℓ_pos hk0 hℓ0 hCC ∅
          (fun _ ↦ ⟨fun h ↦ h.elim, fun _ ↦ rfl⟩) p
    refine ⟨h0_nn, fun m hm j n ↦ ?_⟩; by_cases hlt0 : n < m 0
    · rw [divSeriesCoeff_congr kc fun q hqn ↦ iterSubSeqCoeff_eq_of_forall_ne kc ℓc m fun k _ ↦ by
        have := hm.monotone (Nat.zero_le k); omega]; exact h0_nn n
    · let valid : Finset ℕ := (Finset.range (j + 1)).filter fun k ↦ m k ≤ n
      have hvalid_ne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ j), Nat.not_lt.mp hlt0⟩⟩
      let i : ℕ := valid.max' hvalid_ne
      obtain ⟨hi_lt, hmi_le⟩ := Finset.mem_filter.mp (Finset.max'_mem valid hvalid_ne)
      have hgt : ∀ k, i < k → k ≤ j → n < m k := fun k hik hkj ↦ by
        by_contra hnot; have := Finset.le_max' valid k (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkj), Nat.not_lt.mp hnot⟩); omega
      rw [divSeriesCoeff_congr kc (iterSubSeqCoeff_eq_of_forall_gt kc ℓc m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_lt)) hgt)]
      rcases eq_or_lt_of_le hmi_le with hmi_eq | hmi_lt
      · change m i = n at hmi_eq; rw [← hmi_eq]
        exact (divSeriesCoeff_iterSubSeqCoeff_self kc ℓc m i).ge
      · cases n with | zero => omega | succ p =>
          let S : Set (Fin 1 → ℕ) := {u | ∃ k ≤ i, m k = u 0}
          rw [← maskedSubCoeff_eq_iterSubSeqCoeff kc ℓc hm
            (aTilde := fun r ↦ if (fun _ : Fin 1 ↦ r) ∈ S then 1 else 0)
            (Nat.lt_succ_iff.mp hmi_lt) fun _ _ ↦ rfl]
          exact divSeriesCoeff_maskedSubCoeff_succ_nonneg hk_nn hℓ_pos hk0 hℓ0 hCC S
            (fun _ ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩) p
  · rintro ⟨h0_nn, hiter_nn⟩; rw [isFormalShimorinCertificate_iff_le]
    refine ⟨masterCertCoeff_zero kc₁, masterCertCoeff_nonneg' hk₁_nn,
      (show 0 ≤ ℓ₁ 0 by simp [ℓ₁, hℓ0]), (show kc₁ 0 ≤ 1 by simp [kc₁, hk0]),
      fun a ha ↦ ?_, fun a ha ↦ le_sum_masterCertCoeff_mul hk₁_nn hk0 ha⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 : a 0 = 0 ↦
      ha (funext fun r ↦ by fin_cases r; exact h0)
    have ha_eq : a = fun _ ↦ n + 1 := funext fun r ↦ (by fin_cases r; exact hn); subst ha_eq
    let d : Fin 1 → ℕ := fun _ ↦ n + 1
    let S : Set (Fin 1 → ℕ) := {b | masterCertCoeff kc₁ (d - b) = 0}
    let aTilde : ℕ → ℝ := fun r ↦ if (fun _ : Fin 1 ↦ r) ∈ S then 1 else 0
    have hconv := sum_auxSeq_zeroSet_mul_eq_sum_cert_mul (kc := kc₁) (ℓc := ℓ₁)
      (tc := masterCertCoeff kc₁) (S := S) (d := d) hℓ0 ha (fun _ _ _ ↦ Iff.rfl) fun w _ hw0 ↦ by
        rw [masterCertCoeff_ne_zero_of_nonneg kc₁ (hk₁_nn w) hw0]; exact max_choice 0 _
    have hid := divSeriesCoeff_maskedSubCoeff_succ_eq_auxSeq hk0 hℓ0 S (aTilde := aTilde)
      (fun _ ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩) n
    have hmask_nn : 0 ≤ divSeriesCoeff (maskedSubCoeff kc ℓc aTilde n) kc (n + 1) := by
      let Z : Finset ℕ := (Finset.range (n + 1)).filter fun r ↦ (fun _ : Fin 1 ↦ r) ∈ S
      rcases Z.eq_empty_or_nonempty with hZ_emp | hZ_ne
      · rw [maskedSubCoeff_eq_self_of_forall_zero kc ℓc fun r hr ↦ ite_eq_right fun hS ↦ by
          have : r ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hS⟩
          simp [hZ_emp] at this]; exact h0_nn (n + 1)
      · obtain ⟨j, hj_card⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hZ_ne).ne'
        let emb : Fin (j + 1) ↪o ℕ := Z.orderEmbOfFin hj_card
        let m : ℕ → ℕ := fun k ↦ if hk : k < j + 1 then emb ⟨k, hk⟩ else n + 1 + (k - (j + 1))
        have hemb_le (u : Fin (j + 1)) : emb u ≤ n := Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_filter.mp (Z.orderEmbOfFin_mem hj_card u)).1)
        have hm_strict : StrictMono m := fun k₁ k₂ hk12 ↦ by
          dsimp only [m]; split_ifs with h1 h2 h2
          · exact emb.strictMono hk12
          · have := hemb_le ⟨k₁, h1⟩; omega
          all_goals omega
        have hmj_le : m j ≤ n := by
          dsimp only [m]; rw [dite_eq_left (Nat.lt_succ_self j)]
          exact hemb_le ⟨j, Nat.lt_succ_self j⟩
        have ha_ind : ∀ r ≤ n, aTilde r = if ∃ k ≤ j, m k = r then 1 else 0 := fun r hr ↦ by
          refine if_congr ?_ rfl rfl
          rw [show ((fun _ : Fin 1 ↦ r) ∈ S) ↔ r ∈ Z from
            ⟨fun hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hS⟩,
              fun hZ ↦ (Finset.mem_filter.mp hZ).2⟩,
            ← Finset.mem_coe, ← Finset.range_orderEmbOfFin Z hj_card, Set.mem_range]
          exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, Nat.lt_succ_iff.mp u.2,
              by dsimp only [m]; rw [dite_eq_left u.2]; exact hu⟩,
            fun ⟨k, hkj, hk⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkj⟩,
              by dsimp only [m] at hk; rwa [dite_eq_left (Nat.lt_succ_of_le hkj)] at hk⟩⟩
        rw [maskedSubCoeff_eq_iterSubSeqCoeff kc ℓc hm_strict hmj_le ha_ind]
        exact hiter_nn m hm_strict j (n + 1)
    change ∑ u ∈ multiBoxPos d, masterCertCoeff kc₁ u * ℓ₁ (d - u) ≤ ℓc (n + 1)
    rw [← hconv, sum_erase_multiBox_finOne_eq_range (auxSeq kc₁ ℓ₁ S) kc₁ (n + 1)]
    change ∑ m ∈ Finset.range (n + 1), auxSeq kc₁ ℓ₁ S (fun _ ↦ m) * kc (n + 1 - m) ≤ ℓc (n + 1)
    linarith
/-- Equivalence between `HasMatrixCompleteCaratheodory` on `Fin 1 → ℕ` and nonnegativity of all
iterated subtraction quotient coefficients for normalized positive sequences `(kc, ℓc)`. -/
theorem hasMatrixCompleteCaratheodory_finOne_iff_iterSubSeqCoeff {kc ℓc : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < kc n) (hℓ_pos : ∀ n, 0 < ℓc n) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) :
    HasMatrixCompleteCaratheodory (fun a : Fin 1 → ℕ ↦ kc (a 0)) (fun a : Fin 1 → ℕ ↦ ℓc (a 0)) ↔
      (∀ n : ℕ, 0 ≤ divSeriesCoeff ℓc kc n) ∧ ∀ m : ℕ → ℕ, StrictMono m →
        ∀ j n : ℕ, 0 ≤ divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc n :=
  (isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory
    (fun a ↦ hk_pos (a 0)) (fun a ↦ hℓ_pos (a 0)) hk0 hℓ0).symm.trans <|
    isFormalShimorinCertificate_masterCertCoeff_finOne_iff_iterSubSeqCoeff hk_pos hℓ_pos hk0 hℓ0
/-- Equivalence between `HasFormalShimorinCertificate` on `Fin 1 → ℕ` and nonnegativity of all
iterated subtraction quotient coefficients for normalized positive sequences `(kc, ℓc)`. -/
theorem hasFormalShimorinCertificate_finOne_iff_iterSubSeqCoeff {kc ℓc : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < kc n) (hℓ_pos : ∀ n, 0 < ℓc n) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) :
    HasFormalShimorinCertificate (fun a : Fin 1 → ℕ ↦ kc (a 0)) (fun a : Fin 1 → ℕ ↦ ℓc (a 0)) ↔
      (∀ n : ℕ, 0 ≤ divSeriesCoeff ℓc kc n) ∧ ∀ m : ℕ → ℕ, StrictMono m →
        ∀ j n : ℕ, 0 ≤ divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc n :=
  (hasMatrixCompleteCaratheodory_iff_hasFormalShimorinCertificate
    (fun a ↦ hk_pos (a 0)) (fun a ↦ hℓ_pos (a 0)) hk0 hℓ0).symm.trans <|
    hasMatrixCompleteCaratheodory_finOne_iff_iterSubSeqCoeff hk_pos hℓ_pos hk0 hℓ0
end DoubleInductionAndCharacterization
end Papers.arxiv_2405_16319

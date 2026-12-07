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

public import Papers.arxiv_2405_16319.Reformulation.CoeffIdentity

import Papers.arxiv_2405_16319.Characterization.DiagonalPairs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2405_16319.Characterization.BergmanLike
import Papers.arxiv_2405_16319.NecessaryConditions
import Papers.arxiv_2405_16319.Sufficiency.Leech

/-!
# Iterated Quotient Characterization of Univariate Complete Pick Pairs

Formalization of Section 9 of McCullough and Tsikalas, *"The complete Pick
property for pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under
standard Lean axioms:

1. **Iterated quotient characterization**: a pair `(k, ℓ)` of normalized
   diagonal holomorphic kernels on an open disc `ball (0 : ℂ) r` is a complete Pick pair if and
   only if `ℓ / k ⪰ 0` and `ℓ_{(m_0, ..., m_j)} / k ⪰ 0` for every strictly increasing sequence
   `m : ℕ → ℕ` and every `j : ℕ`.
2. **Tail-truncation stability** (Remark 9.2 (remark81), Eq. (9.8) (nicc), Eq. (9.9) (pair)):
   for every
   normalized diagonal holomorphic complete Pick pair `(k, ℓ)` on `ball (0 : ℂ) r` and every
   `j : ℕ`, both `(ℓ - ∑_{m=0}^j ℓ_m (z conj w)^m) / k ⪰ 0` and the truncated pair
   `(k, ℓ - ∑_{m=0}^j ℓ_m (z conj w)^m)` is itself a complete Pick pair with the same master
   certificate as a strong Shimorin certificate.
3. **Failure of CP stability for general iterated subtractions**: for the
   Bergman kernel `𝔟` and `ℓ(z, w) = (1 - 2 z conj w)⁻¹` on `ball (0 : ℂ) (1 / √2)`, `(𝔟, ℓ)` is
   a complete Pick pair and `ℓ_{(2)} / 𝔟 ⪰ 0`, yet `(ℓ_{(2)} - 1) / 𝔟` is not positive semidefinite
   and `(𝔟, ℓ_{(2)})` is not a complete Pick pair.
4. **Necessity of strict monotonicity**: for the same pair `(𝔟, ℓ)` and the
   non-increasing index sequence `(2, 0, ...)`, `ℓ_{(2, 0)} / 𝔟` is not positive semidefinite on
   `ball (0 : ℂ) (1 / √2)`.

## Main declarations

* `isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel`,
  `isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel'`.
* `posSemidef_tail_div_of_isCompletePickPair_finOne`,
  `isStrongShimorinCertificate_tail_of_isCompletePickPair_finOne`,
  `isCompletePickPair_tail_of_isCompletePickPair_finOne`.
* `isNormalizedDiagHolomorphicKernelOn_bergmanKernel_finOne`,
  `isNormalizedDiagHolomorphicKernelOn_szegoTwo_finOne`,
  `isCompletePickPair_bergman_szegoTwo`.
* `remark82_bergman_iterSubSeq_two`, `remark83_bergman_iterSubSeq_two_zero`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Theorem 9.1 (sometheorem) (lines 2847–3017):
  `isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel`,
  `isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel'`.
* Remark 9.2 (remark81), Eq. (9.8) (nicc), Eq. (9.9) (pair) (lines 3020–3029):
  `posSemidef_tail_div_of_isCompletePickPair_finOne`,
  `isStrongShimorinCertificate_tail_of_isCompletePickPair_finOne`,
  `isCompletePickPair_tail_of_isCompletePickPair_finOne`.
* Remark 9.3 (remark82) (lines 3030–3042):
  `isNormalizedDiagHolomorphicKernelOn_bergmanKernel_finOne`,
  `isNormalizedDiagHolomorphicKernelOn_szegoTwo_finOne`, `isCompletePickPair_bergman_szegoTwo`,
  `remark82_bergman_iterSubSeq_two`.
* Remark 9.4 (remark83) (lines 3043–3047): `remark83_bergman_iterSubSeq_two_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Univariate / `Fin 1` Transport and Cauchy-Product Helpers -/

section Helpers

private def finOneNatEquiv : ℕ ≃ (Fin 1 → ℕ) :=
  ⟨fun n _ ↦ n, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun i ↦ by fin_cases i; rfl⟩

private lemma finOne_norm_eq (z : Fin 1 → ℂ) : ‖z‖ = ‖z 0‖ := by
  rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton, coe_nnNorm]; rfl

private lemma mem_ball_finOne {z : Fin 1 → ℂ} {r : ℝ} :
    z ∈ ball (0 : Fin 1 → ℂ) r ↔ z 0 ∈ ball (0 : ℂ) r := by
  simp [finOne_norm_eq]

private def ballFinOneEquiv (r : ℝ) : ball (0 : ℂ) r ≃ ball (0 : Fin 1 → ℂ) r where
  toFun z := ⟨fun _ ↦ z.1, mem_ball_finOne.mpr z.2⟩
  invFun z := ⟨z.1 0, mem_ball_finOne.mp z.2⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)

private lemma isCompletePickPair_comp_equiv {X Y : Type*} (e : X ≃ Y) {k ℓ : Y → Y → ℂ}
    (hcp : IsCompletePickPair k ℓ) :
    IsCompletePickPair (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y)) := by
  rcases isCompletePickPair_iff.mp hcp with ⟨hk_psd, hℓ_psd, hcp_int⟩
  refine isCompletePickPair_iff.mpr ⟨hk_psd.submatrix e, hℓ_psd.submatrix e, fun n N z W hP ↦ ?_⟩
  have hP' : (pickMatrix k ℓ (fun i ↦ e (z i)) W).PosSemidef := by
    have heq : pickMatrix k ℓ (fun i ↦ e (z i)) W =
        pickMatrix (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y)) z W := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply]
    exact heq ▸ hP
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp_int n N (fun i ↦ e (z i)) W hP'
  refine ⟨fun x ↦ Φ (e x), ?_, hΦ_int⟩
  have heq : matrixMultiplierDefect (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y))
        (fun x ↦ Φ (e x)) =
      (matrixMultiplierDefect k ℓ Φ).submatrix (Prod.map e id) (Prod.map e id) := by
    ext ⟨x, a⟩ ⟨y, b⟩; simp [matrixMultiplierDefect_apply]
  exact heq ▸ hΦ_psd.submatrix _

private lemma isStrongShimorinCertificate_comp_equiv {X Y : Type*} (e : X ≃ Y)
    {k ℓ s : Y → Y → ℂ} (hstr : IsStrongShimorinCertificate k ℓ s) :
    IsStrongShimorinCertificate (fun x y ↦ k (e x) (e y)) (fun x y ↦ ℓ (e x) (e y))
      (fun x y ↦ s (e x) (e y)) := by
  rcases isStrongShimorinCertificate_iff.mp hstr with
    ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨q, hq_psd, hℓ_fac⟩⟩
  refine isStrongShimorinCertificate_iff.mpr
    ⟨isCompletePickKernel_iff.mpr
        (isCompletePickPair_comp_equiv e (isCompletePickKernel_iff.mp hs_cp)),
      ⟨fun x y ↦ h (e x) (e y), hh_psd.submatrix e, fun x y ↦ hk_fac (e x) (e y)⟩,
      ⟨fun x y ↦ q (e x) (e y), hq_psd.submatrix e, fun x y ↦ hℓ_fac (e x) (e y)⟩⟩

private lemma isCompletePickPair_ball_iff_finOne {r : ℝ} {k ℓ : ℂ → ℂ → ℂ} :
    IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
        (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ↔
      IsCompletePickPair (fun z w : ball (0 : Fin 1 → ℂ) r ↦ k (z.1 0) (w.1 0))
        (fun z w : ball (0 : Fin 1 → ℂ) r ↦ ℓ (z.1 0) (w.1 0)) :=
  ⟨fun h ↦ isCompletePickPair_comp_equiv (ballFinOneEquiv r).symm h,
    fun h ↦ isCompletePickPair_comp_equiv (ballFinOneEquiv r) h⟩

private lemma hasSum_cauchy_pow {a b : ℕ → ℝ} {x A B : ℂ}
    (ha : HasSum (fun n : ℕ ↦ (a n : ℂ) * x ^ n) A)
    (hb : HasSum (fun n : ℕ ↦ (b n : ℂ) * x ^ n) B) :
    HasSum (fun n : ℕ ↦ ((∑ j ∈ Finset.range (n + 1), a j * b (n - j) : ℝ) : ℂ) * x ^ n)
      (A * B) := by
  let fa : ℕ → ℂ := fun n ↦ (a n : ℂ) * x ^ n
  let fb : ℕ → ℂ := fun n ↦ (b n : ℂ) * x ^ n
  have hprod : Summable fun p : ℕ × ℕ ↦ fa p.1 * fb p.2 := Summable.of_norm_bounded
    (ha.summable.norm.mul_of_nonneg hb.summable.norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)) fun _ ↦ (norm_mul _ _).le
  rw [← ha.tsum_eq, ← hb.tsum_eq, ha.summable.tsum_mul_tsum_eq_tsum_sum_range hb.summable hprod]
  refine (summable_sum_mul_range_of_summable_mul (f := fa) (g := fb) hprod).hasSum.congr_fun
    fun n ↦ ?_
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only [fa, fb]
  rw [show ((a j : ℂ) * x ^ j) * ((b (n - j) : ℂ) * x ^ (n - j)) =
      (a j : ℂ) * (b (n - j) : ℂ) * (x ^ j * x ^ (n - j)) by ring,
    ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma sum_multiBoxPos_finOne_eq_range {f g : (Fin 1 → ℕ) → ℝ} (hf0 : f 0 = 0)
    (n : ℕ) :
    ∑ u ∈ multiBoxPos (fun _ : Fin 1 ↦ n), f u * g ((fun _ : Fin 1 ↦ n) - u) =
      ∑ m ∈ Finset.range (n + 1), f (fun _ ↦ m) * g (fun _ ↦ n - m) := by
  classical
  have h0_eq : f (fun _ ↦ 0) * g (fun _ ↦ n - 0) = 0 := by
    rw [show (fun _ : Fin 1 ↦ 0) = (0 : Fin 1 → ℕ) from rfl, hf0, zero_mul]
  rw [Finset.sum_range_succ', h0_eq, add_zero]
  refine Finset.sum_bij (fun u _ ↦ u 0 - 1) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hle, hu0⟩ := mem_multiBoxPos_iff.mp hu
    have hu_pos : 0 < u 0 := Nat.pos_of_ne_zero fun h0 ↦
      hu0 (funext fun i ↦ by fin_cases i; exact h0)
    have hu_le : u 0 ≤ n := hle 0
    exact Finset.mem_range.mpr (by omega)
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 0 < u₁ 0 := Nat.pos_of_ne_zero fun h0 ↦
      (mem_multiBoxPos_iff.mp hu₁).2 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    have h2 : 0 < u₂ 0 := Nat.pos_of_ne_zero fun h0 ↦
      (mem_multiBoxPos_iff.mp hu₂).2 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    exact funext fun i ↦ by rw [Subsingleton.elim i 0]; omega
  · intro m hm
    have hm_lt := Finset.mem_range.mp hm
    refine ⟨fun _ ↦ m + 1, mem_multiBoxPos_iff.mpr ⟨fun i ↦ by fin_cases i; exact hm_lt,
      fun h0 ↦ Nat.succ_ne_zero m (congrFun h0 0)⟩, Nat.add_sub_cancel m 1⟩
  · intro u hu
    have hu_pos : 0 < u 0 := Nat.pos_of_ne_zero fun h0 ↦
      (mem_multiBoxPos_iff.mp hu).2 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    have hu_eq : u = fun _ ↦ u 0 - 1 + 1 := funext fun i ↦ by rw [Subsingleton.elim i 0]; omega
    have hsub : ((fun _ : Fin 1 ↦ n) - u) = fun _ ↦ n - (u 0 - 1 + 1) :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; simp only [Pi.sub_apply]; omega
    rw [← hu_eq, hsub]

private lemma one_sub_diagSeriesKernel_ne_zero_of_mem_diagUnitDomain
    {c : (Fin 1 → ℕ) → ℝ} (hc0 : c 0 = 0) (hc_nn : ∀ a, 0 ≤ c a)
    {z w : Fin 1 → ℂ} (hz : z ∈ diagUnitDomain c) (hw : w ∈ diagUnitDomain c) :
    1 - Complex.diagSeriesKernel c z w ≠ 0 := by
  obtain ⟨hz_conv, hz_lt⟩ := mem_diagUnitDomain_iff.mp hz
  obtain ⟨hw_conv, hw_lt⟩ := mem_diagUnitDomain_iff.mp hw
  have hsum_z : Summable fun a : Fin 1 → ℕ ↦ c a * ∏ j : Fin 1, ‖z j‖ ^ (2 * a j) := by
    obtain ⟨ρ, hρ, hball⟩ := (Set.ext_iff.mp
      (Complex.diagConvDomain_eq_setOf_exists_ball_summable c) z).mp hz_conv
    exact (hball z (mem_ball_self hρ)).congr fun a ↦ by rw [abs_of_nonneg (hc_nn a)]
  have hsum_w : Summable fun a : Fin 1 → ℕ ↦ c a * ∏ j : Fin 1, ‖w j‖ ^ (2 * a j) := by
    obtain ⟨ρ, hρ, hball⟩ := (Set.ext_iff.mp
      (Complex.diagConvDomain_eq_setOf_exists_ball_summable c) w).mp hw_conv
    exact (hball w (mem_ball_self hρ)).congr fun a ↦ by rw [abs_of_nonneg (hc_nn a)]
  have htz : (∑' a : Fin 1 → ℕ, c a * ∏ j : Fin 1, ‖z j‖ ^ (2 * a j)) < 1 := by
    refine (tsum_congr fun a ↦ ?_).trans_lt hz_lt
    by_cases ha : a = 0
    · subst ha; simp [hc0]
    · simp [ha]
  have htw : (∑' a : Fin 1 → ℕ, c a * ∏ j : Fin 1, ‖w j‖ ^ (2 * a j)) < 1 := by
    refine (tsum_congr fun a ↦ ?_).trans_lt hw_lt
    by_cases ha : a = 0
    · subst ha; simp [hc0]
    · simp [ha]
  have hsum_zw := Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hz_conv hw_conv
  have havg_sum : Summable fun a : Fin 1 → ℕ ↦
      (c a * ∏ j : Fin 1, ‖z j‖ ^ (2 * a j) + c a * ∏ j : Fin 1, ‖w j‖ ^ (2 * a j)) / 2 :=
    (hsum_z.add hsum_w).div_const 2
  have hle_term (a : Fin 1 → ℕ) :
      ‖(c a : ℂ) * ∏ j : Fin 1, (z j * starRingEnd ℂ (w j)) ^ a j‖ ≤
        (c a * ∏ j : Fin 1, ‖z j‖ ^ (2 * a j) + c a * ∏ j : Fin 1, ‖w j‖ ^ (2 * a j)) / 2 := by
    simp only [Fin.prod_univ_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn a),
      norm_pow, RCLike.norm_conj, mul_pow]
    rw [mul_comm 2 (a 0), pow_mul, pow_mul]
    nlinarith [hc_nn a, sq_nonneg (‖z 0‖ ^ a 0 - ‖w 0‖ ^ a 0)]
  have hnorm_lt : ‖Complex.diagSeriesKernel c z w‖ < 1 := by
    rw [Complex.diagSeriesKernel_def]
    calc ‖∑' a : Fin 1 → ℕ, (c a : ℂ) * ∏ j : Fin 1, (z j * starRingEnd ℂ (w j)) ^ a j‖
        ≤ ∑' a : Fin 1 → ℕ, ‖(c a : ℂ) * ∏ j : Fin 1, (z j * starRingEnd ℂ (w j)) ^ a j‖ :=
          norm_tsum_le_tsum_norm hsum_zw.norm
      _ ≤ ∑' a : Fin 1 → ℕ,
            (c a * ∏ j : Fin 1, ‖z j‖ ^ (2 * a j) + c a * ∏ j : Fin 1, ‖w j‖ ^ (2 * a j)) / 2 :=
          hsum_zw.norm.tsum_le_tsum hle_term havg_sum
      _ = ((∑' a : Fin 1 → ℕ, c a * ∏ j : Fin 1, ‖z j‖ ^ (2 * a j)) +
            ∑' a : Fin 1 → ℕ, c a * ∏ j : Fin 1, ‖w j‖ ^ (2 * a j)) / 2 := by
          rw [tsum_div_const, hsum_z.tsum_add hsum_w]
      _ < 1 := by linarith
  exact sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hnorm_lt)

end Helpers

/-! ### 2. Iterated Quotient Characterization -/

section IteratedQuotientTheorem

/-- **Iterated quotient characterization of univariate complete Pick pairs**: a pair `(k, ℓ)` of
normalized diagonal holomorphic kernels on an open disc `ball (0 : ℂ) r` is a complete Pick pair if
and only if `ℓ / k` is positive semidefinite on `ball (0 : ℂ) r` and every iterated subtraction
quotient `iterSubSeqKernel kc ℓc ℓ m j / k` (for strictly increasing `m : ℕ → ℕ` and `j : ℕ`) is
positive semidefinite on `ball (0 : ℂ) r`. -/
theorem isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel
    {r : ℝ} {k ℓ : ℂ → ℂ → ℂ} {kc ℓc : ℕ → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ k (z 0) (w 0)) (fun a ↦ kc (a 0)))
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓc (a 0))) :
    IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
        (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ↔
      Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1 / k z.1 w.1) ∧
        ∀ (m : ℕ → ℕ), StrictMono m → ∀ j : ℕ,
          Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦
            iterSubSeqKernel kc ℓc ℓ m j z.1 w.1 / k z.1 w.1) := by
  obtain ⟨hr, hk0, hk_pos, hk_hasSum⟩ := isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff.mp hk
  obtain ⟨_, hℓ0, hℓ_pos, hℓ_hasSum⟩ := isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff.mp hℓ
  constructor
  · intro hcp
    have hcp₁ := isCompletePickPair_ball_iff_finOne.mp hcp
    have hℓ00 : ℓ 0 0 = 1 := by
      have h0 := hℓ_hasSum 0 (mem_ball_self hr) 0 (mem_ball_self hr)
      have h1 : HasSum (fun n : ℕ ↦ (ℓc n : ℂ) * (0 * starRingEnd ℂ (0 : ℂ)) ^ n) 1 :=
        (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by
          cases n with | zero => simp [hℓ0] | succ m => simp
      exact h0.unique h1
    have hk_ne₁ := ne_zero_of_isCompletePickPair_of_holomorphic
      isOpen_ball (convex_ball (0 : Fin 1 → ℂ) r).isPreconnected
      hk.isDiagHolomorphicKernelOn.isHolomorphicKernelOn
      hℓ.isDiagHolomorphicKernelOn.isHolomorphicKernelOn
      ⟨0, mem_ball_self hr, 0, mem_ball_self hr, by simp [hℓ00]⟩ hcp₁
    have hk_ne : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, k z w ≠ 0 := fun z hz w hw ↦
      hk_ne₁ (fun _ ↦ z) (mem_ball_finOne.mpr hz) (fun _ ↦ w) (mem_ball_finOne.mpr hw)
    have hcert := (isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk hℓ).mp hcp₁
    obtain ⟨h0_nn, hiter_nn⟩ :=
      (isFormalShimorinCertificate_masterCertCoeff_finOne_iff_iterSubSeqCoeff
        hk_pos hℓ_pos hk0 hℓ0).mp hcert
    exact ⟨(hasSum_and_posSemidef_div_of_nonneg_divSeriesCoeff
        hr hk0 hk_hasSum hℓ_hasSum hk_ne h0_nn).2,
      fun m hm j ↦ (hasSum_and_posSemidef_div_of_nonneg_divSeriesCoeff hr hk0 hk_hasSum
        (fun z hz w hw ↦ hasSum_iterSubSeqCoeff m j (hℓ_hasSum z hz w hw))
        hk_ne (hiter_nn m hm j)).2⟩
  · rintro ⟨hdiv_psd, hiter_psd⟩
    have h0_nn : ∀ n : ℕ, 0 ≤ divSeriesCoeff ℓc kc n :=
      nonneg_divSeriesCoeff_of_posSemidef_div hr hk0 hk_hasSum hℓ_hasSum hdiv_psd
    have hiter_nn : ∀ m : ℕ → ℕ, StrictMono m → ∀ j n : ℕ,
        0 ≤ divSeriesCoeff (iterSubSeqCoeff kc ℓc m j) kc n := fun m hm j ↦
      nonneg_divSeriesCoeff_of_posSemidef_div hr hk0 hk_hasSum
        (fun z hz w hw ↦ hasSum_iterSubSeqCoeff m j (hℓ_hasSum z hz w hw)) (hiter_psd m hm j)
    have hcert :=
      (isFormalShimorinCertificate_masterCertCoeff_finOne_iff_iterSubSeqCoeff
        hk_pos hℓ_pos hk0 hℓ0).mpr ⟨h0_nn, hiter_nn⟩
    exact isCompletePickPair_ball_iff_finOne.mpr
      ((isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk hℓ).mpr hcert)

/-- `Fin 1 → ℂ` domain variant of `isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel`.
-/
theorem isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel'
    {r : ℝ} {k ℓ : ℂ → ℂ → ℂ} {kc ℓc : ℕ → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ k (z 0) (w 0)) (fun a ↦ kc (a 0)))
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓc (a 0))) :
    IsCompletePickPair (fun z w : ball (0 : Fin 1 → ℂ) r ↦ k (z.1 0) (w.1 0))
        (fun z w : ball (0 : Fin 1 → ℂ) r ↦ ℓ (z.1 0) (w.1 0)) ↔
      Matrix.PosSemidef (fun z w : ball (0 : Fin 1 → ℂ) r ↦ ℓ (z.1 0) (w.1 0) / k (z.1 0) (w.1 0)) ∧
        ∀ (m : ℕ → ℕ), StrictMono m → ∀ j : ℕ,
          Matrix.PosSemidef (fun z w : ball (0 : Fin 1 → ℂ) r ↦
            iterSubSeqKernel kc ℓc ℓ m j (z.1 0) (w.1 0) / k (z.1 0) (w.1 0)) := by
  rw [← isCompletePickPair_ball_iff_finOne,
    isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel hk hℓ]
  refine ⟨fun ⟨h0, hiter⟩ ↦ ⟨h0.submatrix (ballFinOneEquiv r).symm,
      fun m hm j ↦ (hiter m hm j).submatrix (ballFinOneEquiv r).symm⟩,
    fun ⟨h0, hiter⟩ ↦ ⟨h0.submatrix (ballFinOneEquiv r),
      fun m hm j ↦ (hiter m hm j).submatrix (ballFinOneEquiv r)⟩⟩

end IteratedQuotientTheorem

/-! ### 3. Tail-Truncation Stability -/

section TailTruncation

/-- For any normalized diagonal holomorphic complete Pick pair `(k, ℓ)` on `ball (0 : ℂ) r` and
every `j : ℕ`, the quotient `(ℓ - ∑_{m=0}^j ℓ_m (z conj w)^m) / k` is positive semidefinite on
`ball (0 : ℂ) r`. -/
theorem posSemidef_tail_div_of_isCompletePickPair_finOne
    {r : ℝ} {k ℓ : ℂ → ℂ → ℂ} {kc ℓc : ℕ → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ k (z 0) (w 0)) (fun a ↦ kc (a 0)))
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓc (a 0)))
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) (j : ℕ) :
    Matrix.PosSemidef fun z w : ball (0 : ℂ) r ↦
      (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓc m : ℂ) * (z.1 * starRingEnd ℂ w.1) ^ m) /
        k z.1 w.1 := by
  have h := ((isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel hk hℓ).mp hcp).2
    id strictMono_id j
  simpa only [iterSubSeqKernel_id] using h

/-- For any normalized diagonal holomorphic complete Pick pair `(k, ℓ)` on `ball (0 : ℂ) r` and
every `j : ℕ`, the master certificate of `k` remains a strong Shimorin certificate for the
tail-truncated pair `(k, ℓ - ∑_{m=0}^j ℓ_m (z conj w)^m)` on `ball (0 : ℂ) r`. -/
theorem isStrongShimorinCertificate_tail_of_isCompletePickPair_finOne
    {r : ℝ} {k ℓ : ℂ → ℂ → ℂ} {kc ℓc : ℕ → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ k (z 0) (w 0)) (fun a ↦ kc (a 0)))
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓc (a 0)))
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) (j : ℕ) :
    IsStrongShimorinCertificate
      (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦
        ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓc m : ℂ) * (z.1 * starRingEnd ℂ w.1) ^ m)
      (fun z w : ball (0 : ℂ) r ↦
        masterCertKernel (fun a : Fin 1 → ℕ ↦ kc (a 0)) (fun _ ↦ z.1) (fun _ ↦ w.1)) := by
  obtain ⟨_, _, hℓ_pos, hℓ_hasSum⟩ := isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff.mp hℓ
  let kc₁ : (Fin 1 → ℕ) → ℝ := fun a ↦ kc (a 0)
  let ℓ₁ : (Fin 1 → ℕ) → ℝ := fun a ↦ ℓc (a 0)
  let ϑ₁ : (Fin 1 → ℕ) → ℝ := masterCertCoeff kc₁
  let ϑ : ℕ → ℝ := fun n ↦ ϑ₁ (fun _ ↦ n)
  have hcp₁ := isCompletePickPair_ball_iff_finOne.mp hcp
  have hstr₁ := (isCompletePickPair_iff_isStrongShimorinCertificate_masterCertKernel hk hℓ).mp hcp₁
  have hstr_ball := isStrongShimorinCertificate_comp_equiv (ballFinOneEquiv r) hstr₁
  rcases isStrongShimorinCertificate_iff.mp hstr_ball with ⟨hs_cp, hk_fac_part, -⟩
  obtain ⟨hΩ_sub_ℓ, hℓ_sub_unit, -, -, -⟩ := domains_of_isCompletePickPair_normalized hk hℓ hcp₁
  have hΩ_sub_unit : ball (0 : Fin 1 → ℂ) r ⊆ diagUnitDomain ϑ₁ := hΩ_sub_ℓ.trans hℓ_sub_unit
  have hcert := (isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk hℓ).mp hcp₁
  obtain ⟨hϑ₁0, hϑ₁_nn, -, -, hℓ_ineq, -⟩ := isFormalShimorinCertificate_iff_le.mp hcert
  have hϑ0 : ϑ 0 = 0 := hϑ₁0
  have hϑ_nn : ∀ n : ℕ, 0 ≤ ϑ n := fun n ↦ hϑ₁_nn (fun _ ↦ n)
  let ℓ_tail_c : ℕ → ℝ := fun n ↦ if j < n then ℓc n else 0
  let g_tail_c : ℕ → ℝ := fun n ↦ ℓ_tail_c n - ∑ m ∈ Finset.range (n + 1), ϑ m * ℓ_tail_c (n - m)
  have hg_bounds (n : ℕ) : 0 ≤ g_tail_c n ∧ g_tail_c n ≤ ℓc n := by
    by_cases hjn : j < n
    · have hn0 : n ≠ 0 := by omega
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (n + 1), ϑ m * ℓ_tail_c (n - m) :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (hϑ_nn m) (by
          dsimp only [ℓ_tail_c]; split_ifs; exacts [(hℓ_pos _).le, le_rfl])
      have hsum_le : ∑ m ∈ Finset.range (n + 1), ϑ m * ℓ_tail_c (n - m) ≤
          ∑ m ∈ Finset.range (n + 1), ϑ m * ℓc (n - m) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (by
          dsimp only [ℓ_tail_c]; split_ifs; exacts [le_rfl, (hℓ_pos _).le]) (hϑ_nn m)
      have hineq := hℓ_ineq (fun _ ↦ n) (fun h ↦ hn0 (congrFun h 0))
      rw [sum_multiBoxPos_finOne_eq_range (g := ℓ₁) hϑ₁0 n] at hineq
      dsimp only [g_tail_c, ℓ_tail_c]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hjn).elim]
      exact ⟨by linarith, by linarith⟩
    · have hsum0 : ∑ m ∈ Finset.range (n + 1), ϑ m * ℓ_tail_c (n - m) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          dsimp only [ℓ_tail_c]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
      have htail0 : ℓ_tail_c n = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hjn
      dsimp only [g_tail_c]
      rw [htail0, hsum0, sub_zero]
      exact ⟨le_rfl, (hℓ_pos n).le⟩
  let g₁ : (Fin 1 → ℕ) → ℝ := fun a ↦ g_tail_c (a 0)
  have hg₁_nn : ∀ a : Fin 1 → ℕ, 0 ≤ g₁ a := fun a ↦ (hg_bounds (a 0)).1
  have hΩ_sub_g : ball (0 : Fin 1 → ℂ) r ⊆ Complex.diagConvDomain g₁ :=
    hΩ_sub_ℓ.trans <| diagConvDomain_mono fun a ↦ by
      rw [abs_of_nonneg (hg₁_nn a), abs_of_pos (hℓ_pos (a 0))]; exact (hg_bounds (a 0)).2
  let q : ball (0 : ℂ) r → ball (0 : ℂ) r → ℂ :=
    fun z w ↦ Complex.diagSeriesKernel g₁ (fun _ ↦ z.1) (fun _ ↦ w.1)
  have hq_psd : Matrix.PosSemidef q :=
    (((Complex.isHolomorphicKernelOn_diagSeriesKernel hg₁_nn).mono hΩ_sub_g).posSemidef).submatrix
      (ballFinOneEquiv r)
  refine isStrongShimorinCertificate_iff.mpr ⟨hs_cp, hk_fac_part, ⟨q, hq_psd, fun z w ↦ ?_⟩⟩
  have hz₁ : (fun _ : Fin 1 ↦ z.1) ∈ ball (0 : Fin 1 → ℂ) r := mem_ball_finOne.mpr z.2
  have hw₁ : (fun _ : Fin 1 ↦ w.1) ∈ ball (0 : Fin 1 → ℂ) r := mem_ball_finOne.mpr w.2
  let x : ℂ := z.1 * starRingEnd ℂ w.1
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 1 else -ϑ n
  have hϑ_hasSum : HasSum (fun n : ℕ ↦ (ϑ n : ℂ) * x ^ n)
      (Complex.diagSeriesKernel ϑ₁ (fun _ ↦ z.1) (fun _ ↦ w.1)) := by
    rw [Complex.diagSeriesKernel_def]
    exact (finOneNatEquiv.hasSum_iff.mpr
      (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
        (mem_diagUnitDomain_iff.mp (hΩ_sub_unit hz₁)).1
        (mem_diagUnitDomain_iff.mp (hΩ_sub_unit hw₁)).1).hasSum).congr_fun fun n ↦ by
      simp [ϑ, finOneNatEquiv, x]
  have hb_hasSum : HasSum (fun n : ℕ ↦ (b n : ℂ) * x ^ n)
      (1 - Complex.diagSeriesKernel ϑ₁ (fun _ ↦ z.1) (fun _ ↦ w.1)) :=
    ((hasSum_ite_eq (0 : ℕ) (1 : ℂ)).sub hϑ_hasSum).congr_fun fun n ↦ by
      cases n with | zero => simp [b, hϑ0] | succ m => simp [b]
  have htail_hasSum : HasSum (fun n : ℕ ↦ (ℓ_tail_c n : ℂ) * x ^ n)
      (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓc m : ℂ) * x ^ m) := by
    have h := hasSum_iterSubSeqCoeff (kc := kc) id j (hℓ_hasSum z.1 z.2 w.1 w.2)
    rw [iterSubSeqKernel_id] at h
    exact h.congr_fun fun n ↦ by rw [iterSubSeqCoeff_id]
  have hcauchy : HasSum (fun n : ℕ ↦ (g_tail_c n : ℂ) * x ^ n)
      ((1 - Complex.diagSeriesKernel ϑ₁ (fun _ ↦ z.1) (fun _ ↦ w.1)) *
        (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓc m : ℂ) * x ^ m)) := by
    refine (hasSum_cauchy_pow hb_hasSum htail_hasSum).congr_fun fun n ↦ ?_
    congr 1; norm_cast
    rw [Finset.sum_range_succ', show b 0 = 1 by simp [b], one_mul, Nat.sub_zero,
      show ∑ m ∈ Finset.range n, b (m + 1) * ℓ_tail_c (n - (m + 1)) =
        - ∑ m ∈ Finset.range (n + 1), ϑ m * ℓ_tail_c (n - m) by
          rw [Finset.sum_range_succ', hϑ0, zero_mul, add_zero, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [b]]
    dsimp only [g_tail_c]; ring
  have hq_hasSum : HasSum (fun n : ℕ ↦ (g_tail_c n : ℂ) * x ^ n) (q z w) := by
    dsimp only [q]; rw [Complex.diagSeriesKernel_def]
    exact (finOneNatEquiv.hasSum_iff.mpr
      (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
        (hΩ_sub_g hz₁) (hΩ_sub_g hw₁)).hasSum).congr_fun fun n ↦ by
      simp [g₁, finOneNatEquiv, x]
  have hq_eq : q z w = (1 - Complex.diagSeriesKernel ϑ₁ (fun _ ↦ z.1) (fun _ ↦ w.1)) *
      (ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓc m : ℂ) * x ^ m) := hq_hasSum.unique hcauchy
  have hden_ne : 1 - Complex.diagSeriesKernel ϑ₁ (fun _ ↦ z.1) (fun _ ↦ w.1) ≠ 0 :=
    one_sub_diagSeriesKernel_ne_zero_of_mem_diagUnitDomain hϑ₁0 hϑ₁_nn
      (hΩ_sub_unit hz₁) (hΩ_sub_unit hw₁)
  rw [masterCertKernel_apply, show masterCertCoeff (fun a ↦ kc (a 0)) = ϑ₁ from rfl, hq_eq,
    inv_mul_cancel_left₀ hden_ne]

/-- For any normalized diagonal holomorphic complete Pick pair `(k, ℓ)` on `ball (0 : ℂ) r` and
every `j : ℕ`, the tail-truncated pair `(k, ℓ - ∑_{m=0}^j ℓ_m (z conj w)^m)` is a complete Pick
pair on `ball (0 : ℂ) r`. -/
theorem isCompletePickPair_tail_of_isCompletePickPair_finOne
    {r : ℝ} {k ℓ : ℂ → ℂ → ℂ} {kc ℓc : ℕ → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ k (z 0) (w 0)) (fun a ↦ kc (a 0)))
    (hℓ : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) r)
      (fun z w ↦ ℓ (z 0) (w 0)) (fun a ↦ ℓc (a 0)))
    (hcp : IsCompletePickPair (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1)) (j : ℕ) :
    IsCompletePickPair
      (fun z w : ball (0 : ℂ) r ↦ k z.1 w.1)
      (fun z w : ball (0 : ℂ) r ↦
        ℓ z.1 w.1 - ∑ m ∈ Finset.range (j + 1), (ℓc m : ℂ) * (z.1 * starRingEnd ℂ w.1) ^ m) :=
  isCompletePickPair_of_hasStrongShimorinCertificate_leech
    (isCompletePickPair_iff.mp hcp).1 (diag_ne_zero_of_isCompletePickPair hcp)
    (hasStrongShimorinCertificate_iff.mpr
      ⟨_, isStrongShimorinCertificate_tail_of_isCompletePickPair_finOne hk hℓ hcp j⟩)

end TailTruncation

/-! ### 4. Counterexample Remarks (Remark 9.3 (remark82) and Remark 9.4 (remark83)) -/

section CounterexampleRemarks

private lemma inv_sqrt_two_pos : (0 : ℝ) < 1 / Real.sqrt 2 :=
  div_pos one_pos (Real.sqrt_pos.mpr two_pos)

private lemma norm_mul_conj_lt_half {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 2)) (hw : w ∈ ball (0 : ℂ) (1 / Real.sqrt 2)) :
    ‖z * starRingEnd ℂ w‖ < 1 / 2 := by
  have hz' : ‖z‖ < 1 / Real.sqrt 2 := mem_ball_zero_iff.mp hz
  have hw' : ‖w‖ < 1 / Real.sqrt 2 := mem_ball_zero_iff.mp hw
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt two_pos.le]
  rw [norm_mul, RCLike.norm_conj]
  exact (mul_lt_mul'' hz' hw' (norm_nonneg z) (norm_nonneg w)).trans_eq hsq

private lemma prodBergmanCoeff_two_eq (a : Fin 1 → ℕ) :
    prodBergmanCoeff ![2] a = (a 0 : ℝ) + 1 := by
  simp [prodBergmanCoeff_def, Nat.choose_one_right]

/-- The univariate Bergman kernel is a normalized diagonal holomorphic kernel on
`ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2)` with coefficients `n ↦ (n : ℝ) + 1`. -/
theorem isNormalizedDiagHolomorphicKernelOn_bergmanKernel_finOne :
    IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2))
      (fun z w ↦ bergmanKernel (z 0) (w 0)) (fun a ↦ (a 0 : ℝ) + 1) := by
  have hp : ∀ i : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; norm_num
  have hpoly := isNormalizedDiagHolomorphicKernelOn_prodBergmanKernel hp
  have hsub : ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2) ⊆ {z : Fin 1 → ℂ | ∀ i, ‖z i‖ < 1} := by
    intro z hz i; fin_cases i
    have hz' : ‖z 0‖ < 1 / Real.sqrt 2 := by simpa [mem_ball_zero_iff, finOne_norm_eq] using hz
    have hlt1 : 1 / Real.sqrt 2 < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr two_pos)).mpr (by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one one_lt_two)
    exact hz'.trans hlt1
  have hker_eq : (fun z w : Fin 1 → ℂ ↦ bergmanKernel (z 0) (w 0)) = prodBergmanKernel ![2] := by
    funext z w; simp [bergmanKernel_apply, prodBergmanKernel_apply]
  have hcoeff_eq : (fun a : Fin 1 → ℕ ↦ (a 0 : ℝ) + 1) = prodBergmanCoeff ![2] :=
    funext fun a ↦ (prodBergmanCoeff_two_eq a).symm
  rw [hker_eq, hcoeff_eq, isNormalizedDiagHolomorphicKernelOn_iff,
    isDiagHolomorphicKernelOn_iff_diagConvDomain]
  exact ⟨⟨isOpen_ball, (convex_ball 0 _).isPreconnected, mem_ball_self inv_sqrt_two_pos,
    hpoly.isDiagHolomorphicKernelOn.coeff_pos,
    hsub.trans hpoly.isDiagHolomorphicKernelOn.subset_diagConvDomain,
    fun z hz w hw ↦ hpoly.isDiagHolomorphicKernelOn.eq_diagSeriesKernel (hsub hz) (hsub hw)⟩,
    hpoly.coeff_zero⟩

/-- The scaled Szegő kernel `(1 - 2 z conj w)⁻¹` is a normalized diagonal holomorphic kernel on
`ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2)` with coefficients `n ↦ 2 ^ n`. -/
theorem isNormalizedDiagHolomorphicKernelOn_szegoTwo_finOne :
    IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2))
      (fun z w ↦ (1 - 2 * (z 0 * starRingEnd ℂ (w 0)))⁻¹) (fun a ↦ (2 : ℝ) ^ (a 0)) := by
  refine (isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff
    (k := fun z w ↦ (1 - 2 * (z * starRingEnd ℂ w))⁻¹) (kc := fun n ↦ (2 : ℝ) ^ n)).mpr
    ⟨inv_sqrt_two_pos, by norm_num, fun _ ↦ by positivity, fun z hz w hw ↦ ?_⟩
  have hlt : ‖(2 : ℂ) * (z * starRingEnd ℂ w)‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith [norm_mul_conj_lt_half hz hw]
  exact (hasSum_geometric_of_norm_lt_one hlt).congr_fun fun n ↦ by
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat, ← mul_pow]

/-- The pair `(bergmanKernel, (1 - 2 z conj w)⁻¹)` is a complete Pick pair on
`ball (0 : ℂ) (1 / Real.sqrt 2)`. -/
theorem isCompletePickPair_bergman_szegoTwo :
    IsCompletePickPair
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ (1 - 2 * (z.1 * starRingEnd ℂ w.1))⁻¹) := by
  have hk := isNormalizedDiagHolomorphicKernelOn_bergmanKernel_finOne
  have hℓ := isNormalizedDiagHolomorphicKernelOn_szegoTwo_finOne
  rw [isCompletePickPair_ball_iff_finOne (k := bergmanKernel)
      (ℓ := fun z w ↦ (1 - 2 * (z * starRingEnd ℂ w))⁻¹),
    isCompletePickPair_iff_isFormalShimorinCertificate_masterCertCoeff hk hℓ,
    isFormalShimorinCertificate_iff_le]
  have hp : ∀ i : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; norm_num
  have hcoeff_eq : (fun a : Fin 1 → ℕ ↦ (a 0 : ℝ) + 1) = prodBergmanCoeff ![2] :=
    funext fun a ↦ (prodBergmanCoeff_two_eq a).symm
  have hϑ0 : masterCertCoeff (fun a : Fin 1 → ℕ ↦ (a 0 : ℝ) + 1) 0 = 0 := masterCertCoeff_zero _
  have hϑ1 : masterCertCoeff (fun a : Fin 1 → ℕ ↦ (a 0 : ℝ) + 1) (fun _ ↦ 1) = 2 := by
    rw [hcoeff_eq, show (fun _ : Fin 1 ↦ (1 : ℕ)) = Pi.single 0 1 by
        ext i; fin_cases i; simp,
      masterCertCoeff_prodBergmanCoeff_single hp 0]
    norm_num
  have hϑ_ge2 : ∀ n : ℕ, 2 ≤ n →
      masterCertCoeff (fun a : Fin 1 → ℕ ↦ (a 0 : ℝ) + 1) (fun _ ↦ n) = 0 := fun n hn ↦ by
    rw [hcoeff_eq]
    exact masterCertCoeff_prodBergmanCoeff_of_two_le hp (by simpa [multiLen_def] using hn)
  have hk_nn : ∀ a : Fin 1 → ℕ, 0 ≤ (a 0 : ℝ) + 1 := fun a ↦ by positivity
  refine ⟨hϑ0, masterCertCoeff_nonneg' hk_nn, by norm_num, by norm_num, fun a ha ↦ ?_,
    fun a ha ↦ le_sum_masterCertCoeff_mul hk_nn (by norm_num) ha⟩
  have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
  have ha_eq : a = fun _ ↦ m + 1 := funext fun i ↦ by fin_cases i; exact hm
  rw [ha_eq, sum_multiBoxPos_finOne_eq_range (g := fun u : Fin 1 → ℕ ↦ (2 : ℝ) ^ (u 0)) hϑ0
      (m + 1), Finset.sum_eq_single 1]
  · rw [hϑ1, Nat.add_sub_cancel, pow_succ']
  · intro r hr hr1
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [show (fun _ : Fin 1 ↦ (0 : ℕ)) = 0 from rfl, hϑ0, zero_mul]
    · rw [hϑ_ge2 r (by omega), zero_mul]
  · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim

/-- For `k = bergmanKernel` and `ℓ(z, w) = (1 - 2 z conj w)⁻¹` on `ball (0 : ℂ) (1 / Real.sqrt 2)`
with `m₂ j = j + 2`, we have `ℓ_{(2)} / 𝔟 ⪰ 0` and `(ℓ_{(2)})_0 = 1`, `(ℓ_{(2)})_1 = 2`,
`(ℓ_{(2)})_2 = 3`, yet `(ℓ_{(2)} - 1) / 𝔟` is not positive semidefinite and `(𝔟, ℓ_{(2)})` is not
a complete Pick pair. -/
theorem remark82_bergman_iterSubSeq_two :
    let kc_b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let ℓc_s : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let ℓ_s : ℂ → ℂ → ℂ := fun z w ↦ (1 - 2 * (z * starRingEnd ℂ w))⁻¹
    let m₂ : ℕ → ℕ := fun j ↦ j + 2
    let ℓ₂ : ℂ → ℂ → ℂ := iterSubSeqKernel kc_b ℓc_s ℓ_s m₂ 0
    Matrix.PosSemidef
        (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ ℓ₂ z.1 w.1 / bergmanKernel z.1 w.1) ∧
      (iterSubSeqCoeff kc_b ℓc_s m₂ 0 0 = 1 ∧
        iterSubSeqCoeff kc_b ℓc_s m₂ 0 1 = 2 ∧
        iterSubSeqCoeff kc_b ℓc_s m₂ 0 2 = 3) ∧
      ¬ Matrix.PosSemidef
        (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ (ℓ₂ z.1 w.1 - 1) / bergmanKernel z.1 w.1) ∧
      ¬ IsCompletePickPair
        (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ bergmanKernel z.1 w.1)
        (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ ℓ₂ z.1 w.1) := by
  intro kc_b ℓc_s ℓ_s m₂ ℓ₂
  have hk := isNormalizedDiagHolomorphicKernelOn_bergmanKernel_finOne
  have hℓ := isNormalizedDiagHolomorphicKernelOn_szegoTwo_finOne
  obtain ⟨hr, hk0, _, hk_hasSum⟩ :=
    (isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff (k := bergmanKernel) (kc := kc_b)).mp hk
  obtain ⟨_, _, _, hℓ_hasSum⟩ :=
    (isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff (k := ℓ_s) (kc := ℓc_s)).mp hℓ
  have hm₂ : StrictMono m₂ := fun a b hab ↦ Nat.add_lt_add_right hab 2
  have hdiv2 : divSeriesCoeff ℓc_s kc_b 2 = 1 := by
    rw [divSeriesCoeff_two]; dsimp only [kc_b, ℓc_s]; norm_num
  have hcoeff_eq (n : ℕ) : iterSubSeqCoeff kc_b ℓc_s m₂ 0 n = if n = 2 then 3 else (2 : ℝ) ^ n := by
    rw [iterSubSeqCoeff_zero, show m₂ 0 = 2 from rfl, hdiv2]
    split_ifs with hn <;> [subst hn; skip] <;> simp [ℓc_s]; norm_num
  have h012 : iterSubSeqCoeff kc_b ℓc_s m₂ 0 0 = 1 ∧
      iterSubSeqCoeff kc_b ℓc_s m₂ 0 1 = 2 ∧ iterSubSeqCoeff kc_b ℓc_s m₂ 0 2 = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hcoeff_eq] <;> norm_num
  have hpsd_div : Matrix.PosSemidef
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ ℓ₂ z.1 w.1 / bergmanKernel z.1 w.1) :=
    ((isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel
        (k := bergmanKernel) (ℓ := ℓ_s) (kc := kc_b) (ℓc := ℓc_s) hk hℓ).mp
      isCompletePickPair_bergman_szegoTwo).2 m₂ hm₂ 0
  have hℓ₂_hasSum (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 2))
      (w : ℂ) (hw : w ∈ ball (0 : ℂ) (1 / Real.sqrt 2)) :
      HasSum (fun n : ℕ ↦ (iterSubSeqCoeff kc_b ℓc_s m₂ 0 n : ℂ) * (z * starRingEnd ℂ w) ^ n)
        (ℓ₂ z w) :=
    hasSum_iterSubSeqCoeff m₂ 0 (hℓ_hasSum z hz w hw)
  have hnot_psd : ¬ Matrix.PosSemidef
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ (ℓ₂ z.1 w.1 - 1) / bergmanKernel z.1 w.1) := by
    intro hpsd
    let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else iterSubSeqCoeff kc_b ℓc_s m₂ 0 n
    have hf_hasSum (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 2))
        (w : ℂ) (hw : w ∈ ball (0 : ℂ) (1 / Real.sqrt 2)) :
        HasSum (fun n : ℕ ↦ (f n : ℂ) * (z * starRingEnd ℂ w) ^ n) (ℓ₂ z w - 1) :=
      ((hℓ₂_hasSum z hz w hw).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun n ↦ by
        cases n with | zero => simp [f, h012.1] | succ m => simp [f]
    have hnn := nonneg_divSeriesCoeff_of_posSemidef_div hr hk0 hk_hasSum hf_hasSum hpsd 2
    rw [divSeriesCoeff_two] at hnn
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 2 := by simp only [f, one_ne_zero, ↓reduceIte, h012.2.1]
    have hf2 : f 2 = 3 := by simp only [f, OfNat.ofNat_ne_zero, ↓reduceIte, h012.2.2]
    rw [hf0, hf1, hf2] at hnn
    dsimp only [kc_b] at hnn; norm_num at hnn
  have hnot_cp : ¬ IsCompletePickPair
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ bergmanKernel z.1 w.1)
      (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦ ℓ₂ z.1 w.1) := by
    intro hcp₂
    have hℓ₂_norm : IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) (1 / Real.sqrt 2))
        (fun z w ↦ ℓ₂ (z 0) (w 0)) (fun a ↦ iterSubSeqCoeff kc_b ℓc_s m₂ 0 (a 0)) := by
      refine (isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff
        (k := ℓ₂) (kc := iterSubSeqCoeff kc_b ℓc_s m₂ 0)).mpr
        ⟨inv_sqrt_two_pos, h012.1, fun n ↦ ?_, hℓ₂_hasSum⟩
      rw [hcoeff_eq]; split_ifs <;> positivity
    have htail := posSemidef_tail_div_of_isCompletePickPair_finOne
      (k := bergmanKernel) (ℓ := ℓ₂) (kc := kc_b) (ℓc := iterSubSeqCoeff kc_b ℓc_s m₂ 0)
      hk hℓ₂_norm hcp₂ 0
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, h012.1, Complex.ofReal_one]
      at htail
    exact hnot_psd htail
  exact ⟨hpsd_div, h012, hnot_psd, hnot_cp⟩

/-- Strict monotonicity of the index sequence in
`isCompletePickPair_finOne_ball_iff_posSemidef_iterSubSeqKernel` is necessary: for
`k = bergmanKernel`, `ℓ(z, w) = (1 - 2 z conj w)⁻¹`, and the non-increasing sequence
`m₂₀ = (2, 0, ...)`, the iterated subtraction coefficients satisfy `(ℓ_{(2, 0)})_0 = 0`,
`(ℓ_{(2, 0)})_1 = 2`, `(ℓ_{(2, 0)})_2 = 3`, and `ℓ_{(2, 0)} / 𝔟` is not positive semidefinite on
`ball (0 : ℂ) (1 / Real.sqrt 2)`. -/
theorem remark83_bergman_iterSubSeq_two_zero :
    let kc_b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let ℓc_s : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let ℓ_s : ℂ → ℂ → ℂ := fun z w ↦ (1 - 2 * (z * starRingEnd ℂ w))⁻¹
    let m₂₀ : ℕ → ℕ := fun j ↦ if j = 0 then 2 else 0
    iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 0 = 0 ∧
      iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 1 = 2 ∧
      iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 2 = 3 ∧
      ¬ Matrix.PosSemidef (fun z w : ball (0 : ℂ) (1 / Real.sqrt 2) ↦
        iterSubSeqKernel kc_b ℓc_s ℓ_s m₂₀ 1 z.1 w.1 / bergmanKernel z.1 w.1) := by
  intro kc_b ℓc_s ℓ_s m₂₀
  have hk := isNormalizedDiagHolomorphicKernelOn_bergmanKernel_finOne
  have hℓ := isNormalizedDiagHolomorphicKernelOn_szegoTwo_finOne
  obtain ⟨hr, hk0, _, hk_hasSum⟩ :=
    (isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff (k := bergmanKernel) (kc := kc_b)).mp hk
  obtain ⟨_, _, _, hℓ_hasSum⟩ :=
    (isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff (k := ℓ_s) (kc := ℓc_s)).mp hℓ
  have hdiv2 : divSeriesCoeff ℓc_s kc_b 2 = 1 := by
    rw [divSeriesCoeff_two]; dsimp only [kc_b, ℓc_s]; norm_num
  have h0_eq (n : ℕ) : iterSubSeqCoeff kc_b ℓc_s m₂₀ 0 n = if n = 2 then 3 else (2 : ℝ) ^ n := by
    rw [iterSubSeqCoeff_zero, show m₂₀ 0 = 2 from rfl, hdiv2]
    split_ifs with hn <;> [subst hn; skip] <;> simp [ℓc_s]; norm_num
  have h1_eq (n : ℕ) : iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 n =
      if n = 0 then 0 else if n = 2 then 3 else (2 : ℝ) ^ n := by
    rw [iterSubSeqCoeff_succ, show m₂₀ 1 = 0 from rfl, divSeriesCoeff_zero, h0_eq n]
    by_cases hn0 : n = 0
    · subst hn0; simp [h0_eq 0]
    · simp [hn0]
  have h0 : iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 0 = 0 := by rw [h1_eq]; norm_num
  have h1 : iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 1 = 2 := by rw [h1_eq]; norm_num
  have h2 : iterSubSeqCoeff kc_b ℓc_s m₂₀ 1 2 = 3 := by rw [h1_eq]; norm_num
  refine ⟨h0, h1, h2, fun hpsd ↦ ?_⟩
  have hnn := nonneg_divSeriesCoeff_of_posSemidef_div hr hk0 hk_hasSum
    (fun z hz w hw ↦ hasSum_iterSubSeqCoeff m₂₀ 1 (hℓ_hasSum z hz w hw)) hpsd 2
  rw [divSeriesCoeff_two, h0, h1, h2] at hnn
  dsimp only [kc_b] at hnn; norm_num at hnn

end CounterexampleRemarks

end Papers.arxiv_2405_16319

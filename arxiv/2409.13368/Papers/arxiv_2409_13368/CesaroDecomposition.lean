module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.Defs
public import Papers.arxiv_2409_13368.CesaroPerron

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Combinatorial Identities, Cesàro Iteration, and Main Terms (`§2`)

This module formalizes the combinatorial inclusion-exclusion decomposition and Cesàro main-term
estimates in Section 2 of Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`, §2):

* **Circle-method orthogonality and inclusion-exclusion (`\eqref{B_k}`, `\eqref{tong S_k}`)**:
  expansion of `S_0(α, x)^k = ∑_{n ≤ kx} B_k(n, x) e(n α)`, extraction of partial sums via
  `∫_0^1 S_0(α, x)^k I(X, -α) dα`, definition of the partial-weight sums `I_i`, and the
  inclusion-exclusion identity decomposing `S_k(X)` into `I_0, I_1, …, I_k`.
* **Main term of `I_k` (`\eqref{I_k}`)**: exact binomial identity `I_k = \binom{⌊X⌋₊}{k}` and
  asymptotic `I_k = X^k / k! + O(X^{k - 1})`.
* **Iterated Chebyshev sums `ψ_j(x)` and `I_{k-1}` (`\eqref{j+1}`, `\eqref{j}`, `\eqref{I_k-1}`)**:
  integral recursion `ψ_{j+1}(x) = ∫_0^x ψ_j(t) dt`, difference bound
  `ψ_j(x + 1) - ψ_j(x) = O(x^j)` for `j ≥ 1`, unconditional Montgomery–Vaughan explicit formula
  for `ψ_1(x)`, inductive explicit formula for `ψ_j(x)` (`j ≥ 1`), and main term of `I_{k-1}`.
* **Iterated Goldbach sums `T_j(X, m)`, `I_i` (`\eqref{Tj}`, `\eqref{I_i}`), and binomial
  cancellation**: integral recursion `T_{j+1}(X, m) = ∫_0^X T_j(t, m) dt`, approximation
  `I_i = T_i(X, k - i) + O(X^{k - 1})`, inductive main-term propagation, binomial cancellation
  identities, and first-difference bound `|H_k(n) - H_k(n - 1)| ≤ C n^{k - 1}`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 2 main-term evaluation of `I_k`,
  iterated Chebyshev explicit formulas `\eqref{j}`, `\eqref{I_k-1}`, iterated Goldbach sums
  `\eqref{Tj}`, `\eqref{I_i}`, binomial cancellation, and `H_k` first-difference bound.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Topology
open TauCeti TauCeti.Contour RiemannZeta
open scoped BigOperators ArithmeticFunction

private noncomputable def vLine (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * I

private noncomputable def explicitKernel (x s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * x ^ (s + 1) / (s * (s + 1))

private noncomputable def perronDiff (n : ℕ) (c T v : ℝ) : ℂ :=
  truncatedPerronKernel (v / (n : ℝ)) c T - perronStep (v / (n : ℝ))

private noncomputable def lTermΛ (s : ℂ) (n : ℕ) : ℂ := LSeries.term (fun m ↦ (Λ m : ℂ)) s n


private lemma prod_range_two_eq (z : ℂ) : ∏ r ∈ range 2, (z + (r : ℂ)) = z * (z + 1) := by
  simp [prod_range_succ]

private lemma prod_norm_range_ge_half_norm_sq {k : ℕ} (hk : 2 ≤ k) {ρ : ℂ}
    (hre : |ρ.re| ≤ 1) (him : 1 < |ρ.im|) (hnorm : 2 < ‖ρ‖) :
    ‖ρ‖ ^ 2 / 2 ≤ ‖∏ j ∈ Finset.range k, (ρ + (j : ℂ))‖ := by
  rw [norm_prod, ← Finset.mul_prod_erase (range k) _ (mem_range.mpr (by omega : 0 < k)),
    ← Finset.mul_prod_erase ((range k).erase 0) _
      (mem_erase.mpr ⟨by decide, mem_range.mpr (by omega : 1 < k)⟩)]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  have htail : 1 ≤ ∏ j ∈ ((range k).erase 0).erase 1, ‖ρ + (j : ℂ)‖ := by
    refine Finset.induction_on (((range k).erase 0).erase 1) (by simp) fun a s ha ih ↦ ?_
    rw [prod_insert ha]; exact one_le_mul_of_one_le_of_one_le (him.le.trans
      ((by simp : |ρ.im| = |(ρ + (a : ℂ)).im|).trans_le (Complex.abs_im_le_norm _))) ih
  have h1 : ‖ρ‖ / 2 ≤ ‖ρ + (1 : ℂ)‖ := by
    have := Complex.norm_le_abs_re_add_abs_im ρ; exact (by linarith : ‖ρ‖ / 2 ≤ |ρ.im|).trans
      ((by simp : |ρ.im| = |(ρ + (1 : ℂ)).im|).trans_le (Complex.abs_im_le_norm _))
  have := le_mul_of_one_le_right (norm_nonneg (ρ + (1 : ℂ))) htail; nlinarith [show 0 < ‖ρ‖ by
    linarith]

private noncomputable def cesaroZeroTerm (m : ℕ) (X : ℝ) (i : Complex.ZetaZeroIdx) : ℂ :=
  (X : ℂ) ^ (Complex.zetaZeroVal i + (m : ℂ) - 1) /
    (∏ r ∈ Finset.range m, (Complex.zetaZeroVal i + (r : ℂ)))

private noncomputable def cesaroZeroSum (m : ℕ) (X : ℝ) : ℂ :=
  ∑' i : Complex.ZetaZeroIdx, cesaroZeroTerm m X i

private lemma goldbachZeroTerm_eq_neg_mul_cesaroZeroTerm (m : ℕ) (X : ℝ) (i : Complex.ZetaZeroIdx) :
    goldbachZeroTerm m X i = -(m : ℂ) * cesaroZeroTerm m X i := by
  rw [goldbachZeroTerm_def, cesaroZeroTerm]; ring

private lemma summable_cesaroZeroTerm {m : ℕ} (hm : 2 ≤ m) {X : ℝ} (hX : 0 < X) :
    Summable (cesaroZeroTerm m X) := by
  refine ((summable_goldbachZeroTerm hm hX).mul_left (-(m : ℂ))⁻¹).congr fun i ↦ ?_
  rw [goldbachZeroTerm_eq_neg_mul_cesaroZeroTerm,
    inv_mul_cancel_left₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))]

private lemma goldbachZeroSum_eq_neg_mul_re (m : ℕ) (X : ℝ) :
    goldbachZeroSum m X = -(m : ℝ) * (cesaroZeroSum m X).re := by
  rw [goldbachZeroSum_def, cesaroZeroSum]; simp_rw [goldbachZeroTerm_eq_neg_mul_cesaroZeroTerm]
  rw [tsum_mul_left]; simp

private noncomputable def cesaroZeroMaj (m : ℕ) (M : ℝ) (i : Complex.ZetaZeroIdx) : ℝ :=
  M * if i ∈ (Complex.finite_zetaZeroIdx_norm_le 2).toFinset then
    (1 : ℝ) / ‖∏ r ∈ Finset.range m, (Complex.zetaZeroVal i + (r : ℂ))‖
  else 2 * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹

private lemma cesaroZeroMaj_nonneg (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (i : Complex.ZetaZeroIdx) :
    0 ≤ cesaroZeroMaj m M i := by dsimp only [cesaroZeroMaj]; split_ifs <;> positivity

private lemma summable_cesaroZeroMaj (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : Summable (cesaroZeroMaj m M) :=
  by
  let F : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_norm_le 2).toFinset
  let f1 : Complex.ZetaZeroIdx → ℝ := fun i ↦
    if i ∈ F then M * ((1 : ℝ) / ‖∏ r ∈ Finset.range m, (Complex.zetaZeroVal i + (r : ℂ))‖) else 0
  let f2 : Complex.ZetaZeroIdx → ℝ := fun i ↦ 2 * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ * M
  refine ((summable_of_ne_finset_zero (f := f1) (s := F) fun i hi ↦ by
      dsimp only [f1]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim).add
    ((Complex.summable_zetaZeroVal_inv_norm_sq.mul_left 2).mul_right M)).of_nonneg_of_le
    (cesaroZeroMaj_nonneg m hM) fun i ↦ by
      dsimp only [cesaroZeroMaj, f1, f2]; split_ifs with h1
      · exact le_add_of_nonneg_right (by positivity)
      · simp only [zero_add]; ring_nf; exact le_rfl

private lemma norm_cesaroZeroTerm_le_maj {m : ℕ} (hm : 2 ≤ m) {X M : ℝ} (hX1 : 1 ≤ X)
    (hXM : X ^ m ≤ M) (i : Complex.ZetaZeroIdx) :
    ‖cesaroZeroTerm m X i‖ ≤ cesaroZeroMaj m M i := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX1; have hM0 : 0 ≤ M := (pow_nonneg hX0.le m).trans hXM
  set ρ : ℂ := Complex.zetaZeroVal i; have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hnum : ‖(X : ℂ) ^ (ρ + (m : ℂ) - 1)‖ ≤ M := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; simp only [add_re, sub_re, natCast_re, one_re]
    exact ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hstrip.2.1])).trans_eq
      (Real.rpow_natCast X m)).trans hXM
  dsimp only [cesaroZeroMaj]; rw [cesaroZeroTerm, norm_div]; split_ifs with hiF
  · rw [mul_div_assoc', mul_one]; exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  · have hgt2 : 2 < ‖ρ‖ := not_le.mp (by simpa [Set.Finite.mem_toFinset] using hiF)
    have hre_le : |ρ.re| ≤ 1 := by rw [abs_of_pos hstrip.1]; exact hstrip.2.1.le
    have him_gt1 : 1 < |ρ.im| := by
      by_contra hle; push Not at hle; linarith [Complex.norm_le_abs_re_add_abs_im ρ]
    have hden := prod_norm_range_ge_half_norm_sq hm hre_le him_gt1 hgt2
    have hρ_pos : 0 < ‖ρ‖ := by linarith
    dsimp only [ρ] at hden hρ_pos ⊢
    exact (div_le_div₀ hM0 hnum (by positivity) hden).trans_eq (by field_simp [hρ_pos.ne'])

private lemma exists_norm_cesaroZeroSum_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ‖cesaroZeroSum m X‖ ≤ C * X ^ m := by
  let C : ℝ := (∑' i : Complex.ZetaZeroIdx, cesaroZeroMaj m 1 i) + 1
  have hnn : 0 ≤ ∑' i : Complex.ZetaZeroIdx, cesaroZeroMaj m 1 i :=
    tsum_nonneg (cesaroZeroMaj_nonneg m zero_le_one)
  refine ⟨C, by dsimp only [C]; linarith, fun {X} hX1 ↦ ?_⟩
  have hX0 : 0 < X := zero_lt_one.trans_le hX1; have hsum := summable_cesaroZeroTerm hm hX0
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum (norm_cesaroZeroTerm_le_maj hm hX1 le_rfl)
      (summable_cesaroZeroMaj m (pow_nonneg hX0.le m))).trans ?_)
  rw [show (fun i ↦ cesaroZeroMaj m (X ^ m) i) = fun i ↦ X ^ m * cesaroZeroMaj m 1 i by
    ext i; dsimp only [cesaroZeroMaj]; ring, tsum_mul_left]
  dsimp only [C]; nlinarith [pow_nonneg hX0.le m]

private lemma zetaZeroMult_eq_zetaZeroOrder {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (hζ : riemannZeta ρ = 0) :
    ∃ hsupp : ρ ∈ (MeromorphicOn.divisor LFunctions.zetaEntireCompletion Set.univ).support,
      Complex.zetaZeroMult ⟨ρ, hsupp⟩ = zetaZeroOrder ρ := by
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hre0
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre1; linarith
  refine ⟨Function.mem_support.mpr ((Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr
    ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre0 hρ1).mpr hζ)), ?_⟩
  have hgerm : LFunctions.zetaEntireCompletion =ᶠ[𝓝 ρ]
      fun z : ℂ ↦ (z * Complex.Gammaℝ z) * riemannZeta₁ z := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).sdiff
      (by simp : IsClosed ({0, 1} : Set ℂ))).mem_nhds ⟨hre0, by simp [hρ0, hρ1]⟩] with z ⟨hz_re,
        hz01⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz01
    have h1 := (riemannZeta_def_of_ne_zero hz01.1).symm.trans (riemannZeta_eq_inv_sub_mul hz01.2)
    have hΓ_ne := Complex.Gammaℝ_ne_zero_of_re_pos hz_re; have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr
      hz01.2
    rw [LFunctions.zetaEntireCompletion_eq_mul hz01.1 hz01.2]; field_simp [hΓ_ne, hsub1] at h1
    linear_combination z * h1
  have hΓ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * Complex.Gammaℝ z) {z : ℂ | 0 < z.re} := by
    intro z (hz : 0 < z.re)
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (π : ℂ) ^ (-w / 2)) z :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt.comp
        z ((differentiableAt_id.neg).div_const 2))
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
      (Complex.differentiableAt_Gamma (z / 2) fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp
        z (differentiableAt_id.div_const 2)
    exact ((differentiableAt_id.mul (h1.mul h2)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [Complex.Gammaℝ_def])).differentiableWithinAt
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ z * Complex.Gammaℝ z) ρ :=
    hΓ_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) ρ hre0
  have hord_eq : analyticOrderAt LFunctions.zetaEntireCompletion ρ = analyticOrderAt riemannZeta₁ ρ
    :=
    (analyticOrderAt_congr hgerm).trans ((analyticOrderAt_mul hg_an (analyticAt_riemannZeta₁
      ρ)).trans
      (by rw [hg_an.analyticOrderAt_eq_zero.mpr
        (mul_ne_zero hρ0 (Complex.Gammaℝ_ne_zero_of_re_pos hre0)), zero_add]))
  suffices h : (Complex.zetaZeroMult ⟨ρ, _⟩ : ℤ) = (zetaZeroOrder ρ : ℤ) from Int.ofNat.inj h
  have hmer : MeromorphicOn LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ (LFunctions.differentiable_zetaEntireCompletion.analyticAt z).meromorphicAt
  have hm := meromorphicOrderAt_riemannZeta₁_eq ρ; rw [(analyticAt_riemannZeta₁
    ρ).meromorphicOrderAt_eq] at hm
  rw [Complex.intCast_zetaZeroMult, MeromorphicOn.divisor_apply hmer (Set.mem_univ ρ),
    (LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ).meromorphicOrderAt_eq,
    hord_eq, hm, WithTop.untop₀_coe]

private noncomputable def zeroImBoxFinset (T' : ℝ) : Finset Complex.ZetaZeroIdx :=
  (Complex.finite_zetaZeroIdx_norm_le (1 + T')).toFinset.filter
    fun i ↦ |(Complex.zetaZeroVal i).im| ≤ T'

private lemma mem_zeroImBoxFinset {T' : ℝ} (i : Complex.ZetaZeroIdx) :
    i ∈ zeroImBoxFinset T' ↔ |(Complex.zetaZeroVal i).im| ≤ T' := by
  simp only [zeroImBoxFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_pos hstrip.1]; linarith)

private lemma sum_zeroImBoxFinset_eq_box (x T' : ℝ) :
    (∑ i ∈ zeroImBoxFinset T', cesaroZeroTerm 2 x i) = ∑ ρ ∈ zetaZerosInBox 0 T',
      (zetaZeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) := by
  rw [← Finset.sum_fiberwise_of_maps_to fun i hi ↦ by
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have h1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith
    exact mem_zetaZerosInBox.mpr ⟨(Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
      hstrip.1 h1).mp (Complex.zetaEntireCompletion_zetaZeroVal i), hstrip.1.le, hstrip.2.1.le,
      (mem_zeroImBoxFinset i).mp hi⟩]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_; obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
  obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  obtain ⟨hsupp, hmult_eq⟩ := zetaZeroMult_eq_zetaZeroOrder hre0 hre1 hζ
  let sρ : Complex.ZetaZeroSupport := ⟨ρ, hsupp⟩; rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [cesaroZeroTerm, (Finset.mem_filter.mp hi).2, prod_range_two_eq,
      show ρ + ((2 : ℕ) : ℂ) - 1 = ρ + 1 by push_cast; ring], Finset.sum_const, nsmul_eq_mul]
  congr 1; norm_cast; have hcard : (Finset.univ : Finset (Fin (Complex.zetaZeroMult sρ))).card =
      ((zeroImBoxFinset T').filter (fun i ↦ Complex.zetaZeroVal i = ρ)).card :=
    Finset.card_bij (fun (j : Fin (Complex.zetaZeroMult sρ)) _ ↦ (⟨sρ, j⟩ : Complex.ZetaZeroIdx))
      (fun j _ ↦ Finset.mem_filter.mpr
        ⟨(mem_zeroImBoxFinset ⟨sρ, j⟩).mpr (by rw [Complex.zetaZeroVal_def]; exact him),
         Complex.zetaZeroVal_def ⟨sρ, j⟩⟩)
      (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) fun i hi ↦ by
        have hs_eq : i.1 = sρ :=
          Subtype.ext ((Complex.zetaZeroVal_def i).symm.trans (Finset.mem_filter.mp hi).2)
        rcases i with ⟨si, ji⟩; dsimp only at hs_eq; subst hs_eq
        exact ⟨ji, Finset.mem_univ ji, rfl⟩
  rw [← hcard, Finset.card_univ, Fintype.card_fin, hmult_eq]

private lemma cesaroZeroSum_sub_box_norm_le {x T' : ℝ} (hx4 : 4 ≤ x) (hT' : x ^ 3 ≤ T') :
    ‖cesaroZeroSum 2 x - ∑ ρ ∈ zetaZerosInBox 0 T',
          (zetaZeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤
      (2 * ∑' i : Complex.ZetaZeroIdx, ‖Complex.zetaZeroVal i‖ ^ (-(3 / 2 : ℝ))) * x := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let B := zeroImBoxFinset T'
  have hsum_all := summable_cesaroZeroTerm (by norm_num : 2 ≤ 2) hx_pos
  have hB_sum :
      Summable (fun i : Complex.ZetaZeroIdx ↦ if i ∈ B then cesaroZeroTerm 2 x i else 0) :=
    summable_of_ne_finset_zero (s := B) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim
  let tail : Complex.ZetaZeroIdx → ℂ := fun i ↦ if i ∈ B then 0 else cesaroZeroTerm 2 x i
  have htail_sum : Summable tail := (hsum_all.sub hB_sum).congr fun i ↦ by
    dsimp only [tail]; by_cases hi : i ∈ B <;> simp [hi]
  have htail_eq : cesaroZeroSum 2 x - ∑ ρ ∈ zetaZerosInBox 0 T',
      (zetaZeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) = ∑' i, tail i := by
    have hB_tsum : (∑' i, if i ∈ B then cesaroZeroTerm 2 x i else 0) =
        ∑ i ∈ B, cesaroZeroTerm 2 x i :=
      (tsum_eq_sum' (Function.support_subset_iff.mpr fun i hi ↦ by
        by_contra hnot; exact hi (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim))).trans
        (Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim)
    rw [← sum_zeroImBoxFinset_eq_box x T', ← hB_tsum,
      cesaroZeroSum, ← hsum_all.tsum_sub hB_sum]
    exact tsum_congr fun i ↦ by dsimp only [tail]; by_cases hi : i ∈ B <;> simp [hi]
  rw [htail_eq]
  have hpt_tail : ∀ i : Complex.ZetaZeroIdx,
      ‖tail i‖ ≤ (2 * x) * ‖Complex.zetaZeroVal i‖ ^ (-(3 / 2 : ℝ)) := fun i ↦ by
    dsimp only [tail]; split_ifs with hi
    · simp only [norm_zero]; positivity
    · set ρ : ℂ := Complex.zetaZeroVal i; have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
      have hρ_ge_x3 : x ^ 3 ≤ ‖ρ‖ :=
        hT'.trans ((not_le.mp ((mem_zeroImBoxFinset i).not.mp hi)).le.trans
          (Complex.abs_im_le_norm ρ))
      have hx3_ge : (64 : ℝ) ≤ x ^ 3 := by nlinarith [sq_nonneg x]
      have hρ_pos : 0 < ‖ρ‖ := by linarith
      have hre_le : |ρ.re| ≤ 1 := by rw [abs_of_pos hstrip.1]; exact hstrip.2.1.le
      have hnorm_le := Complex.norm_le_abs_re_add_abs_im ρ
      have hden := prod_norm_range_ge_half_norm_sq (by norm_num : 2 ≤ 2) hre_le
        (by linarith) (by linarith : 2 < ‖ρ‖)
      rw [prod_range_two_eq] at hden; have hnum : ‖(x : ℂ) ^ (ρ + 1)‖ ≤ x ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp only [add_re, one_re]
        exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith [hstrip.2.1])).trans_eq
          (Real.rpow_natCast x 2)
      have hx_half : x ^ 2 * (x ^ 3) ^ (-1 / 2 : ℝ) ≤ x := by
        rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast x 2,
          ← Real.rpow_add hx_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
      rw [show cesaroZeroTerm 2 x i = (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) by
        rw [cesaroZeroTerm, prod_range_two_eq]; congr 2; push_cast; ring, norm_div]
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ((by
        rw [div_div_eq_mul_div, mul_comm (x ^ 2) 2, mul_div_assoc, ← Real.rpow_natCast ‖ρ‖ 2,
          div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le,
          show -((2 : ℕ) : ℝ) = (-1 / 2 : ℝ) + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hρ_pos]; ring
            :
        x ^ 2 / (‖ρ‖ ^ 2 / 2) = 2 * (x ^ 2 * ‖ρ‖ ^ (-1 / 2 : ℝ)) * ‖ρ‖ ^ (-(3 / 2 : ℝ))).trans_le
          ?_)
      have hpow_mono : ‖ρ‖ ^ (-1 / 2 : ℝ) ≤ (x ^ 3) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hx_pos 3) hρ_ge_x3 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hpow_mono (sq_nonneg x)).trans hx_half)
          zero_le_two) (by positivity)
  exact (norm_tsum_le_tsum_norm htail_sum.norm).trans ((htail_sum.norm.tsum_le_tsum hpt_tail
    ((Complex.summable_zetaZeroVal_norm_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
      (2 * x))).trans_eq (by rw [tsum_mul_left]; ring))

private lemma analyticAt_x_cpow_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + 1)) s :=
  ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).comp (differentiable_id.add_const 1)).analyticAt s

private lemma meromorphicAt_riemannZeta_point (s : ℂ) : MeromorphicAt riemannZeta s := by
  refine (((analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))).meromorphicAt.inv).mul
    (analyticAt_riemannZeta₁ s).meromorphicAt).congr (Filter.EventuallyEq.symm ?_)
  by_cases hs : s = 1
  · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
  · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
    exact riemannZeta_eq_inv_sub_mul hz

private lemma meromorphicAt_cesaroExplicitIntegrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ explicitKernel (x : ℂ) z) s := by
  have hmζ := meromorphicAt_riemannZeta_point s
  have hlog : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [show logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z from
      funext (logDeriv_apply riemannZeta)]; exact hmζ.deriv.div hmζ
  exact (hlog.neg.mul (analyticAt_x_cpow_add_one hx s).meromorphicAt).div
    (analyticAt_id.mul (analyticAt_id.add (analyticAt_const (v := (1 : ℂ))))).meromorphicAt

private lemma residue_cesaroExplicit_zero {x : ℝ} (hx : 0 < x) :
    residue (fun z : ℂ ↦ explicitKernel (x : ℂ) z) 0 = -logDeriv riemannZeta 0 * (x : ℂ) := by
  refine residue_eq_of_tendsto_sub_mul (meromorphicAt_cesaroExplicitIntegrand hx 0) ?_
  have hlim := (((((analyticOn_riemannZeta 0 zero_ne_one).logDeriv
    (by rw [riemannZeta_zero]; norm_num)).neg.mul
    (analyticAt_x_cpow_add_one hx 0)).continuousAt.div
    (continuousAt_id.add (continuousAt_const (y := (1 : ℂ)))) (by norm_num)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
  simp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply, Pi.add_apply, id_eq, zero_add,
    div_one] at hlim
  rw [cpow_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply, Pi.add_apply, id_eq]
  dsimp only [explicitKernel]; field_simp [hz]; ring

private lemma residue_cesaroExplicit_one {x : ℝ} (hx : 0 < x) :
    residue (fun z : ℂ ↦ explicitKernel (x : ℂ) z) 1 = (x : ℂ) ^ 2 / 2 := by
  refine residue_eq_of_tendsto_sub_mul (meromorphicAt_cesaroExplicitIntegrand hx 1) ?_
  have hlog1 := (analyticAt_riemannZeta₁ 1).logDeriv
    (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hlim := (((continuousAt_const (y := (1 : ℂ))).sub
      ((continuousAt_id.sub (continuousAt_const (y := (1 : ℂ)))).mul
      hlog1.continuousAt)).mul ((analyticAt_x_cpow_add_one hx 1).continuousAt.div
        (continuousAt_id.mul (continuousAt_id.add (continuousAt_const (y := (1 : ℂ)))))
        (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.add_apply, id_eq, sub_self,
    zero_mul, sub_zero, one_mul] at hlim
  rw [show (x : ℂ) ^ ((1 : ℂ) + 1) / ((1 : ℂ) + 1) = (x : ℂ) ^ 2 / 2 by
    rw [show (1 : ℂ) + 1 = (2 : ℕ) by norm_num, Complex.cpow_natCast]; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ -1)),
    riemannZeta₁_ne_zero_of_near_one.filter_mono (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))] with
      z (hz1 : z ≠ 1) (hz_neg1 : z ≠ -1) hζ₁
  have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hz_add1 : z + 1 ≠ 0 := fun h ↦ hz_neg1 (by linear_combination h)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.add_apply, id_eq]
  dsimp only [explicitKernel]
  rw [show logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]; field_simp [hsub1, hζ₁]]
  field_simp [hsub1, hz_add1]; ring

private lemma residue_cesaroExplicit_zero_box {x T' : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ : ρ ∈ zetaZerosInBox 0 T') :
    residue (fun z : ℂ ↦ explicitKernel (x : ℂ) z) ρ =
      -(zetaZeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) := by
  obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hre0
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre1; linarith
  have hρ_neg1 : ρ + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  refine residue_eq_of_tendsto_sub_mul (meromorphicAt_cesaroExplicitIntegrand hx ρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ = ((zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hinv : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr (show riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) *
        riemannZeta₁ from (by
          filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
          exact riemannZeta_eq_inv_sub_mul hz)),
      meromorphicOrderAt_mul hinv.meromorphicAt (analyticAt_riemannZeta₁ ρ).meromorphicAt,
      hinv.meromorphicOrderAt_eq, hinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr
        hρ1)),
      meromorphicOrderAt_riemannZeta₁_eq]; simp
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta_point ρ) hord
  have hlim := (((continuousAt_const (y := (zetaZeroOrder ρ : ℂ))).add
      ((continuousAt_id.sub (continuousAt_const (y := ρ))).mul
      (hg_an.logDeriv hg_ne).continuousAt)).neg.mul
      ((analyticAt_x_cpow_add_one hx ρ).continuousAt.div
        (continuousAt_id.mul (continuousAt_id.add (continuousAt_const (y := (1 : ℂ)))))
        (mul_ne_zero hρ0 hρ_neg1))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ : Set ℂ)))
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq] at hlim
  rw [show (-((zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) *
    ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
    -(zetaZeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) by ring] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]
  dsimp only [explicitKernel]
  rw [show logDeriv riemannZeta z = (zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z by
    simpa only [Int.cast_natCast] using hgz]; field_simp [sub_ne_zero.mpr hzρ]

private lemma norm_integral_cesaroExplicit_left_le {x T' C_left : ℝ}
    (hx4 : 4 ≤ x) (hT'hi : T' ≤ x ^ 3 + 1) (hT'_pos : 0 < T') (hC_left : 0 < C_left)
    (hleft : ∀ t : ℝ, ‖logDeriv riemannZeta (-1 / 2 + (t : ℂ) * I)‖ ≤ C_left * Real.log (|t| + 2)) :
    ‖∫ y in (-T')..T', explicitKernel (x : ℂ) (vLine (-1 / 2) y)‖ ≤ 64 * π * C_left * x := by
  have hx_pos : 0 < x := by linarith
  have hcont : Continuous fun y : ℝ ↦ ((1 : ℝ) + y ^ 2)⁻¹ :=
    ((continuous_const (y := (1 : ℝ))).add (continuous_pow 2)).inv₀ fun y ↦ by dsimp; positivity
  have hle_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T' ≤
    T')
    (Eventually.of_forall fun y hy ↦ by
      set z : ℂ := vLine (-1 / 2) y; have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hld : ‖logDeriv riemannZeta z‖ ≤ 4 * C_left * Real.log x := by
        rw [show z = -1 / 2 + (y : ℂ) * I by dsimp only [z, vLine]; push_cast; ring]
        exact (hleft y).trans ((mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
          (by nlinarith [sq_nonneg x] : |y| + 2 ≤ x ^ 4)).trans_eq (by rw [Real.log_pow]))
          hC_left.le).trans_eq (by ring))
      have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp [z, vLine]; norm_num
      have hxhalf_log : x ^ (1 / 2 : ℝ) * Real.log x ≤ 2 * x := by
        have := Real.log_le_self (Real.rpow_nonneg hx_pos.le (1 / 2 : ℝ))
        exact (by rw [Real.log_rpow hx_pos]; ring :
          x ^ (1 / 2 : ℝ) * Real.log x = 2 * (x ^ (1 / 2 : ℝ) * Real.log (x ^ (1 / 2 :
            ℝ)))).trans_le
          ((by gcongr : 2 * (x ^ (1 / 2 : ℝ) * Real.log (x ^ (1 / 2 : ℝ))) ≤
            2 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ))).trans_eq
            (by rw [← Real.rpow_add hx_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
              Real.rpow_one]))
      have hden : (1 + y ^ 2) / 8 ≤ ‖z * (z + 1)‖ := by
        rw [norm_mul]
        have h1 : (1 / 2 : ℝ) ≤ ‖z‖ :=
          (by simp [z, vLine]; norm_num : (1 / 2 : ℝ) ≤ |z.re|).trans (Complex.abs_re_le_norm z)
        have h2 : (1 / 2 : ℝ) ≤ ‖z + 1‖ :=
          (by simp [z, vLine]; norm_num : (1 / 2 : ℝ) ≤ |(z + 1).re|).trans
            (Complex.abs_re_le_norm (z + 1))
        have hy1 : |y| ≤ ‖z‖ := by simpa [z, vLine] using Complex.abs_im_le_norm z
        have hy2 : |y| ≤ ‖z + 1‖ := by simpa [z, vLine] using Complex.abs_im_le_norm (z + 1)
        have : y ^ 2 ≤ ‖z‖ * ‖z + 1‖ := (by rw [← sq, sq_abs] : y ^ 2 = |y| * |y|).trans_le
            (mul_le_mul hy1 hy2 (abs_nonneg y) (norm_nonneg _))
        nlinarith
      change ‖-logDeriv riemannZeta z * (x : ℂ) ^ (z + 1) / (z * (z + 1))‖ ≤ _
      rw [norm_div, norm_mul, norm_neg, hpow]
      have hnum_nn : 0 ≤ (4 * C_left * Real.log x) * x ^ (1 / 2 : ℝ) :=
        mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
          (rpow_nonneg hx_pos.le _)
      exact (div_le_div₀ hnum_nn (by gcongr) (by positivity) hden).trans
        ((by field_simp [(by positivity : (0 : ℝ) < 1 + y ^ 2).ne']; ring :
          (4 * C_left * Real.log x) * x ^ (1 / 2 : ℝ) / ((1 + y ^ 2) / 8) =
          32 * C_left * (x ^ (1 / 2 : ℝ) * Real.log x) * (1 + y ^ 2)⁻¹).trans_le
          ((by gcongr : 32 * C_left * (x ^ (1 / 2 : ℝ) * Real.log x) * (1 + y ^ 2)⁻¹ ≤
            32 * C_left * (2 * x) * (1 + y ^ 2)⁻¹).trans_eq (by dsimp only [Pi.mul_apply]; ring))))
    (((continuous_const (y := 64 * C_left * x)).mul hcont).intervalIntegrable (-T') T')
  simp only [Pi.mul_apply] at hle_int
  have harctan : ∫ y in (-T')..T', ((1 : ℝ) + y ^ 2)⁻¹ ≤ π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (Real.hasDerivAt_arctan y).congr_deriv (one_div _)) (hcont.intervalIntegrable _ _)]
    linarith [Real.arctan_lt_pi_div_two T', Real.neg_pi_div_two_lt_arctan (-T')]
  rw [intervalIntegral.integral_const_mul] at hle_int
  exact hle_int.trans ((mul_le_mul_of_nonneg_left harctan (by positivity)).trans_eq (by ring))

private lemma exists_cesaro_contour_explicit_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 4 ≤ x →
      |psiIterated 1 x - (x ^ 2 / 2 - (cesaroZeroSum 2 x).re)| ≤ C * x := by
  obtain ⟨C_per, _, hper⟩ := exists_cesaro_perron_error_le
  obtain ⟨C_hor, _, hhor⟩ := exists_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := exists_norm_logDeriv_riemannZeta_neg_half_le
  let C_tail : ℝ := 2 * ∑' i : Complex.ZetaZeroIdx, ‖Complex.zetaZeroVal i‖ ^ (-(3 / 2 : ℝ))
  let C_h : ℝ := (63 * C_hor * Real.exp 1) / (2 * π); let C_l : ℝ := 32 * C_left
  refine ⟨C_per + C_h + C_l + ‖logDeriv riemannZeta 0‖ + C_tail + 1, by positivity, fun {x} hx4 ↦
    ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  obtain ⟨hlogx_gt1, hxc⟩ := rpow_one_add_inv_log hx4
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1; set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le3 : c ≤ 3 := by
    have := (div_le_one hlogx_pos).mpr hlogx_gt1.le; dsimp only [c]; linarith
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor (x ^ 3) (by nlinarith [sq_nonneg x])
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity) hT'lo
  set G : ℂ → ℂ := explicitKernel (x : ℂ)
  set z_bl : ℂ := ((-1 / 2 : ℝ) : ℂ) - (T' : ℂ) * I; set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hzw : z_bl.re = -1 / 2 ∧ z_bl.im = -T' ∧ w_tr.re = c ∧ w_tr.im = T' := by simp [z_bl, w_tr]
  have hrect_mem : ∀ s : ℂ, s ∈ Complex.Rectangle z_bl w_tr ↔
      s.re ∈ Set.Icc (-1 / 2 : ℝ) c ∧ s.im ∈ Set.Icc (-T') T' := fun s ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
  set U : Set ℂ := Set.Ioo (-3 / 4 : ℝ) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := (hrect_mem s).mp hs
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  set S_all : Finset ℂ := insert 0 (insert 1 (zetaZerosInBox (-3 / 4) (T' + 1)))
  have hF_diff : DifferentiableOn ℂ G (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS (mem_coe.mpr (h ▸ mem_insert_self _ _))
    have hs1 : s ≠ 1 := fun h ↦ hsS (mem_coe.mpr (h ▸ mem_insert_of_mem (mem_insert_self _ _)))
    have hs_neg1 : s + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [hsU.1.1]
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS (mem_coe.mpr (mem_insert_of_mem (mem_insert_of_mem
      (mem_zetaZerosInBox.mpr ⟨h0, hsU.1.1.le, by
        by_contra hgt; push Not at hgt
        exact riemannZeta_ne_zero_of_one_le_re hgt.le h0, abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩))))
    exact ((((analyticOn_riemannZeta s hs1).logDeriv
      hζs).differentiableAt.neg.mul (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl hx0)).comp (differentiable_id.add_const 1)) s)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (mul_ne_zero hs0 hs_neg1)).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) :=
    fun s hs hmem ↦ by
      rw [Complex.frontier_rectangle, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2,
        Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
      rw [mem_coe, mem_insert, mem_insert, mem_zetaZerosInBox] at hmem
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      rcases hmem with rfl | rfl | ⟨hζ, _, _, _⟩
      · simp only [zero_re, zero_im] at hs; rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
      · simp only [one_re, one_im] at hs; rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
      · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
        · exact hno_zero s hζ (by rw [him, abs_neg, abs_of_pos hT'_pos])
        · exact hno_zero s hζ (by rw [him, abs_of_pos hT'_pos])
        · exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) (by linarith) hζ
        · linarith
  have hres := classicalResidueTheorem_nullHomologous (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun s _ _ ↦ meromorphicAt_cesaroExplicitIntegrand hx_pos s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (isNullHomologous_rectBoundary hRect_sub)
  set Zsum : ℂ :=
    ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))
  have hsub_box_sum :
      (∑ ρ ∈ zetaZerosInBox (-3 / 4) (T' + 1),
        windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ * residue G ρ) =
      ∑ ρ ∈ zetaZerosInBox 0 T',
        windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ * residue G ρ :=
    (sum_subset
      (fun ρ hρ ↦ by
        obtain ⟨hζ, _, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
        exact mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩)
      (fun ρ hρ hnot ↦ by
        obtain ⟨hζ, _, hhi, _⟩ := mem_zetaZerosInBox.mp hρ
        have hgt0 : 0 < ρ.re := by
          by_contra h; push Not at h
          exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
        rw [windingNumber_rectBoundary_eq_zero fun hmem ↦ by
          obtain ⟨_, h2⟩ := (hrect_mem ρ).mp hmem
          exact hnot (mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, abs_le.mpr h2⟩), zero_mul])).symm
  have hsum_res : ∑ s ∈ S_all, windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        residue G s = -logDeriv riemannZeta 0 * (x : ℂ) + (x : ℂ) ^ 2 / 2 - Zsum := by
    rw [sum_insert (by
          simp only [mem_insert, zero_ne_one, false_or, mem_zetaZerosInBox]
          intro h; have hζ := h.1; rw [riemannZeta_zero] at hζ; norm_num at hζ),
      sum_insert (by
          simp only [mem_zetaZerosInBox]
          rintro ⟨hζ, _⟩; exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hζ),
      windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2]
          simp only [zero_re, zero_im, Set.mem_Ioo]; constructor <;> constructor <;> linarith),
      windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2]
          simp only [one_re, one_im, Set.mem_Ioo]; constructor <;> constructor <;> linarith),
      one_mul, one_mul, residue_cesaroExplicit_zero hx_pos, residue_cesaroExplicit_one hx_pos,
      hsub_box_sum,
      show ∑ ρ ∈ zetaZerosInBox 0 T',
          windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ * residue G ρ = -Zsum from (by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
        obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        rw [windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2]
            exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp (lt_of_le_of_ne him (hno_zero ρ hζ))⟩),
          one_mul, residue_cesaroExplicit_zero_box hx_pos hρ]; ring)]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2] at hrect_int; rw [hrect_int, hsum_res] at hres
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, G (vLine σ (-T'))
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, G (vLine σ T')
  set I_left : ℂ := ∫ y in (-T')..T', G (vLine (-1 / 2) y)
  set I_right : ℂ := ∫ y in (-T')..T', G (vLine c y)
  have hdiv_res : ((2 * π : ℝ) : ℂ)⁻¹ * I_right =
      (-logDeriv riemannZeta 0 * (x : ℂ) + (x : ℂ) ^ 2 / 2 - Zsum) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) (by
      have hres' : I_bot - I_top + I * I_right - I * I_left =
          2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 * (x : ℂ) + (x : ℂ) ^ 2 / 2 - Zsum) := by
        simpa only [I_bot, I_top, I_left, I_right, vLine, smul_eq_mul, ofReal_neg] using hres
      linear_combination hres' :
      I * I_right = 2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 * (x : ℂ) + (x : ℂ) ^ 2 / 2 - Zsum) +
        (I_top - I_bot + I * I_left))
    rwa [(by push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      (2 * (π : ℂ) * I)⁻¹ * (I * I_right) = ((2 * π : ℝ) : ℂ)⁻¹ * I_right),
      mul_add, ← mul_assoc, inv_mul_cancel₀
        (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero),
      one_mul] at hmul
  have hhor_edge : ∀ y : ℝ, |y| = T' → (∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        ‖logDeriv riemannZeta (vLine σ y)‖ ≤ C_hor * (Real.log (x ^ 3)) ^ 2) →
      ‖∫ σ in (-1 / 2 : ℝ)..c, G (vLine σ y)‖ ≤ (63 / 2) * C_hor * Real.exp 1 * x :=
    fun y hy hly ↦ by
      have hlen : |c - (-1 / 2 : ℝ)| ≤ 7 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 9 * C_hor * Real.exp 1 * x)
        fun σ hσ ↦ ?_).trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring))
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hpow : ‖(x : ℂ) ^ (vLine σ y + 1)‖ ≤ x ^ 2 * Real.exp 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp only [vLine, add_re, ofReal_re,
          mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
        exact (Real.rpow_le_rpow_of_exponent_le (z := c + 1) (by linarith)
          (by linarith [hσ.2])).trans_eq (by rw [rpow_add hx_pos, rpow_one, hxc]; ring)
      have hden : x ^ 6 ≤ ‖vLine σ y * (vLine σ y + 1)‖ := by
        rw [norm_mul]; exact (by ring : x ^ 6 = x ^ 3 * x ^ 3).trans_le (mul_le_mul
          ((by linarith : x ^ 3 ≤ |y|).trans ((by simp [vLine] :
            |y| = |(vLine σ y).im|).trans_le (Complex.abs_im_le_norm _)))
          ((by linarith : x ^ 3 ≤ |y|).trans ((by simp [vLine] :
            |y| = |(vLine σ y + 1).im|).trans_le (Complex.abs_im_le_norm _)))
          (by positivity) (norm_nonneg _))
      have hlogT_sq : (Real.log (x ^ 3)) ^ 2 ≤ 9 * x ^ 5 := by
        rw [← Real.rpow_natCast x 3, Real.log_rpow hx_pos]; norm_num
        have := Real.log_le_self hx_pos.le; have := hlogx_pos.le
        nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
      dsimp only [G, explicitKernel]; rw [norm_div, norm_mul, norm_neg]
      exact (div_le_div₀ (by positivity) (mul_le_mul (hly σ hσ.1.le (hσ.2.trans hc_le3)) hpow
        (norm_nonneg _) (by positivity)) (by positivity) hden).trans ((by gcongr :
        (C_hor * (Real.log (x ^ 3)) ^ 2) * (x ^ 2 * Real.exp 1) / x ^ 6 ≤
        (C_hor * (9 * x ^ 5)) * (x ^ 2 * Real.exp 1) / x ^ 6).trans_eq (by field_simp [hx_pos.ne']))
  have hI_top := hhor_edge T' (abs_of_pos hT'_pos) fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1
  have hI_bot := hhor_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos]) fun σ h1 h2 ↦ by
    rw [show vLine σ (-T') = (σ : ℂ) - (T' : ℂ) * I by dsimp only [vLine]; push_cast; ring]
    exact (hhor_bd σ h1 h2).2
  have hI_left := norm_integral_cesaroExplicit_left_le hx4 hT'hi hT'_pos hC_left hleft
  set D : ℂ := ((psiIterated 1 x : ℝ) : ℂ) - (((x ^ 2 / 2 : ℝ) : ℂ) - cesaroZeroSum 2 x)
  have hD_eq : D = -(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (psiIterated 1 x : ℂ)) +
      (-logDeriv riemannZeta 0 * (x : ℂ)) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) + (cesaroZeroSum 2 x - Zsum) := by
    dsimp only [D]; rw [show (((x ^ 2 / 2 : ℝ) : ℂ)) = (x : ℂ) ^ 2 / 2 by push_cast; ring]
    linear_combination hdiv_res
  have h4 : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le I_top I_bot)
  have htri : ‖D‖ ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (psiIterated 1 x : ℂ)‖ +
      ‖logDeriv riemannZeta 0‖ * x + (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) +
      ‖cesaroZeroSum 2 x - Zsum‖ := by
    rw [hD_eq]; refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (by
        rw [norm_neg, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]))
      (by rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]; gcongr))) le_rfl)
  have hper_I : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (psiIterated 1 x : ℂ)‖ ≤ C_per * x := by
    rw [show I_right = ∫ t in (-T')..T',
        (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) * cesaroPerronIntegrand x c t from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [cesaroPerronIntegrand_def]; dsimp only [G, explicitKernel, vLine]; ring]
    exact hper hx4 hT'lo hT'hi
  have hedges_bd : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) ≤ (C_h + C_l) * x :=
    (mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hI_top hI_bot) hI_left).trans_eq
      (by ring : (63 / 2 : ℝ) * C_hor * Real.exp 1 * x + (63 / 2 : ℝ) * C_hor * Real.exp 1 * x +
        64 * π * C_left * x =
        ((63 / 2 : ℝ) * C_hor * Real.exp 1 + (63 / 2 : ℝ) * C_hor * Real.exp 1 +
          64 * π * C_left) * x))
      (by positivity)).trans_eq (by dsimp only [C_h, C_l]; field_simp [Real.pi_ne_zero]; ring)
  have hbox_bd := cesaroZeroSum_sub_box_norm_le hx4 hT'lo
  have hre_le : |psiIterated 1 x - (x ^ 2 / 2 - (cesaroZeroSum 2 x).re)| ≤ ‖D‖ :=
    (by dsimp only [D]; simp only [sub_re, ofReal_re] :
      psiIterated 1 x - (x ^ 2 / 2 - (cesaroZeroSum 2 x).re) = D.re) ▸ Complex.abs_re_le_norm D
  linarith

/-- **Montgomery–Vaughan explicit formula for `ψ_1(x)`**: unconditionally, there exists `C > 0`
such that for all `x ≥ 1`,
`|ψ_1(x) - (x^2 / 2 - Re ∑_ρ x^{ρ + 1} / (ρ (ρ + 1)))| ≤ C x`. -/
theorem exists_abs_psiIterated_one_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → |psiIterated 1 x -
        (x ^ 2 / 2 - (∑' i : Complex.ZetaZeroIdx, ((x : ℂ) ^ (Complex.zetaZeroVal i + 1) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))).re)| ≤ C * x := by
  obtain ⟨C_big, hC_big, hbig⟩ := exists_cesaro_contour_explicit_le
  obtain ⟨C_z, hC_z, hz⟩ := exists_norm_cesaroZeroSum_le (by norm_num : 2 ≤ 2)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let C_small : ℝ := 4 * (Real.log 4 + 4) + 2 + 16 * C_z + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le hC_big (le_max_left _ _), fun {x} hx1 ↦ ?_⟩
  rw [show (∑' i : Complex.ZetaZeroIdx, ((x : ℂ) ^ (Complex.zetaZeroVal i + 1) /
    (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))).re = (cesaroZeroSum 2 x).re by
    congr 1; exact tsum_congr fun i ↦ by
      rw [cesaroZeroTerm, prod_range_two_eq,
        show Complex.zetaZeroVal i + ((2 : ℕ) : ℂ) - 1 = Complex.zetaZeroVal i + 1 by
          push_cast; ring]]
  rcases le_or_gt 4 x with hx4 | hx_lt4
  · exact (hbig hx4).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hx0 : 0 ≤ x := by linarith
    have hψ : |psiIterated 1 x| ≤ 4 * (Real.log 4 + 4) * x := by
      rw [abs_of_nonneg (psiIterated_nonneg 1 hx0)]
      have h1 := psiIterated_le_const_mul_rpow 1 hx0
      simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_succ] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (by nlinarith : x ^ 2 ≤ 4 * x)
        (by positivity)).trans_eq (by ring))
    have hcz : |(cesaroZeroSum 2 x).re| ≤ 16 * C_z * x :=
      (Complex.abs_re_le_norm _).trans ((hz hx1).trans
        ((mul_le_mul_of_nonneg_left (by nlinarith : x ^ 2 ≤ 16 * x) hC_z.le).trans_eq (by ring)))
    rw [abs_le] at hψ hcz
    rw [abs_sub_le_iff]; constructor <;>
      (dsimp only [C_small]; nlinarith [mul_le_mul_of_nonneg_right (le_max_right C_big C_small)
        hx0])

private lemma countable_zetaZeroIdx : Countable Complex.ZetaZeroIdx := Set.countable_univ_iff.mp <|
  (Set.countable_iUnion fun n : ℕ ↦ (Complex.finite_zetaZeroIdx_norm_le n).countable).mono
    fun i _ ↦ Set.mem_iUnion.mpr ⟨⌈‖Complex.zetaZeroVal i‖⌉₊, Nat.le_ceil ‖Complex.zetaZeroVal i‖⟩

private lemma continuousOn_cesaroZeroTerm (m : ℕ) {a b : ℝ} (ha : 0 < a) (i : Complex.ZetaZeroIdx) :
    ContinuousOn (fun t : ℝ ↦ cesaroZeroTerm m t i) (Set.Icc a b) := fun t ht ↦
  (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Or.inl (by simp [ha.trans_le ht.1])) |>.div_const _).continuousWithinAt

private lemma hasDerivAt_cesaroZeroTerm {m : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Complex.ZetaZeroIdx) :
    HasDerivAt (fun u : ℝ ↦ cesaroZeroTerm (m + 1) u i) (cesaroZeroTerm m t i) t := by
  set ρ : ℂ := Complex.zetaZeroVal i; have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hρm : ρ + (m : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m, hstrip.1]
  have hd : HasDerivAt (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (ρ + (m : ℂ)))
      ((ρ + (m : ℂ)) * (t : ℂ) ^ (ρ + (m : ℂ) - 1) * (1 : ℂ)) t :=
    ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [ht]))).comp_ofReal
  rw [show (fun u : ℝ ↦ cesaroZeroTerm (m + 1) u i) =
      fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (ρ + (m : ℂ)) / ∏ r ∈ range (m + 1), (ρ + (r : ℂ)) by
    ext u; dsimp only [cesaroZeroTerm]; congr 2; push_cast; ring]
  refine (hd.div_const _).congr_deriv ?_
  rw [cesaroZeroTerm, prod_range_succ, mul_one, mul_comm (∏ _ ∈ range m, _) _,
    mul_div_mul_left _ _ hρm]

private lemma lintegral_cesaroZeroTerm_ne_top {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    (∑' i : Complex.ZetaZeroIdx, ∫⁻ t in Set.Ioc a b, ‖cesaroZeroTerm m t i‖ₑ) ≠ ⊤ := by
  rw [ne_eq, ← top_le_iff, not_le]; have hM : (0 : ℝ) ≤ max 1 (b ^ m) := by positivity
  refine lt_of_le_of_lt (tsum_le_tsum (g := fun i : Complex.ZetaZeroIdx ↦
    ENNReal.ofReal (cesaroZeroMaj m (max 1 (b ^ m)) i) * ENNReal.ofReal (b - a)) fun i ↦ ?_) ?_
  · refine (lintegral_mono_ae ?_).trans_eq ((setLIntegral_const (s := Set.Ioc a b) _).trans
      (by rw [Real.volume_Ioc]))
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht; rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_cesaroZeroTerm_le_maj hm (ha.trans ht.1.le)
      ((pow_le_pow_left₀ (by linarith [ht.1]) ht.2 m).trans (le_max_right 1 (b ^ m))) i)
  · simp_rw [← ENNReal.ofReal_mul (cesaroZeroMaj_nonneg m hM _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (cesaroZeroMaj_nonneg m hM i)
      (sub_nonneg.mpr hab)) ((summable_cesaroZeroMaj m hM).mul_right (b - a))]
    exact ENNReal.ofReal_lt_top

private lemma intervalIntegrable_cesaroZeroSum {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (cesaroZeroSum m) volume a b :=
  (continuousOn_tsum (continuousOn_cesaroZeroTerm m (zero_lt_one.trans_le ha))
    (summable_cesaroZeroMaj m (by positivity)) fun i t ht ↦ norm_cesaroZeroTerm_le_maj hm
      (ha.trans ht.1) ((pow_le_pow_left₀ (by linarith [ht.1]) ht.2 m).trans (le_max_right 1 (b ^
        m)))
      i).intervalIntegrable_of_Icc hab

private lemma integral_re_cesaroZeroSum {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (cesaroZeroSum m t).re) =
      (cesaroZeroSum (m + 1) b).re - (cesaroZeroSum (m + 1) a).re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have : Countable Complex.ZetaZeroIdx := countable_zetaZeroIdx
  have hint_c : (∫ t in a..b, cesaroZeroSum m t) = cesaroZeroSum (m + 1) b - cesaroZeroSum (m + 1) a
    := by
    rw [intervalIntegral.integral_of_le hab, show (∫ t in Set.Ioc a b, cesaroZeroSum m t) =
        ∫ t in Set.Ioc a b, ∑' i, cesaroZeroTerm m t i from rfl,
      integral_tsum (fun i ↦ ((continuousOn_cesaroZeroTerm m ha0 i).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (lintegral_cesaroZeroTerm_ne_top hm ha hab)]
    simp_rw [(fun i : Complex.ZetaZeroIdx ↦ (intervalIntegral.integral_of_le hab).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; exact hasDerivAt_cesaroZeroTerm (ha0.trans_le ht.1) i)
        ((continuousOn_cesaroZeroTerm m ha0 i).intervalIntegrable_of_Icc hab)) :
      ∀ i : Complex.ZetaZeroIdx, ∫ t in Set.Ioc a b, cesaroZeroTerm m t i =
        cesaroZeroTerm (m + 1) b i - cesaroZeroTerm (m + 1) a i)]
    exact (summable_cesaroZeroTerm (by omega) (ha0.trans_le hab)).tsum_sub
      (summable_cesaroZeroTerm (by omega) ha0)
  have hre := congrArg Complex.re hint_c; rwa [← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_cesaroZeroSum hm ha hab)] at hre

private lemma integral_pow_eq (m : ℕ) (a b : ℝ) :
    ∫ t in a..b, t ^ m = (b ^ (m + 1) - a ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) := by
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (((hasDerivAt_id u).pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv
      (by simp only [id_eq, Nat.add_sub_cancel, mul_one]; field_simp [hm1]))
    ((continuous_pow m : Continuous fun t : ℝ ↦ t ^ m).intervalIntegrable a b)]
  simp only [Pi.pow_apply, id_eq, sub_div]

private noncomputable def iteratedSum (w : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ((j.factorial : ℝ))⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, w n * (x - (n : ℝ)) ^ j

private lemma iterated_step_asymptotic (w : ℕ → ℝ) {a : ℝ} (ha : 1 ≤ a)
    {r M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : 0 ≤ α) {p : ℕ} (hp_a : p = 0 ∨ 0 < Real.log a)
    {C_r : ℝ} (hC_r : 0 < C_r) (hIH : ∀ {t : ℝ}, a ≤ t →
      |iteratedSum w r t - (t ^ M / (M.factorial : ℝ) - α * (cesaroZeroSum M t).re)| ≤
        C_r * t ^ (M - 1) * (Real.log t) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, a ≤ X → |iteratedSum w (r + 1) X -
        (X ^ (M + 1) / ((M + 1).factorial : ℝ) - α * (cesaroZeroSum (M + 1) X).re)| ≤
        C * X ^ M * (Real.log X) ^ p := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let C₀ : ℝ := |iteratedSum w (r + 1) a| + a ^ (M + 1) / ((M + 1).factorial : ℝ) +
    α * |(cesaroZeroSum (M + 1) a).re|
  let C_base : ℝ := if p = 0 then C₀ else C₀ / (Real.log a) ^ p; have hCb_nn : 0 ≤ C_base := by
    dsimp only [C_base]; split_ifs with hp0; · positivity
    · have := hp_a.resolve_left hp0; positivity
  refine ⟨C_r / (M : ℝ) + C_base + 1, by positivity, fun {X} hXa ↦ ?_⟩
  have hX1 : 1 ≤ X := ha.trans hXa; have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hi1 := intervalIntegrable_iteratedSum w r ha0.le hXa
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ M / (M.factorial : ℝ)) volume a X :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ M / (M.factorial : ℝ)).intervalIntegrable a X
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ α * (cesaroZeroSum M t).re) volume a X :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hXa).mpr (Complex.reCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hXa).mp
        (intervalIntegrable_cesaroZeroSum hM ha hXa)))).const_mul α
  set diff : ℝ → ℝ := fun t ↦ iteratedSum w r t - (t ^ M / (M.factorial : ℝ) - α * (cesaroZeroSum M
    t).re)
  have hint_bd : |∫ t in a..X, diff t| ≤ (C_r / (M : ℝ)) * X ^ M * (Real.log X) ^ p := by
    rw [← Real.norm_eq_abs]; have hconst_nn : 0 ≤ C_r * (Real.log X) ^ p := by positivity
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hXa (ae_of_all _ fun t ht
      ↦ by
      rw [Real.norm_eq_abs]; have ht_ge : a ≤ t := ht.1.le
      exact ((hIH ht_ge).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (ha.trans ht_ge)) (Real.log_le_log (ha0.trans_le ht_ge)
          ht.2) p)
        (mul_nonneg hC_r.le (pow_nonneg (ha0.trans_le ht_ge).le (M - 1))))).trans_eq
        (by dsimp only [Pi.mul_apply]; ring))
      (((continuous_const : Continuous fun _ : ℝ ↦ C_r * (Real.log X) ^ p).mul
        (continuous_pow (M - 1))).intervalIntegrable a X)
    simp only [Pi.mul_apply] at hle
    rw [intervalIntegral.integral_const_mul, integral_pow_eq, show (M - 1) + 1 = M by omega] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self (X ^ M) (pow_nonneg ha0.le M)) (Nat.cast_nonneg M)) hconst_nn).trans_eq (by
        ring))
  set base0 : ℝ := iteratedSum w (r + 1) a - a ^ (M + 1) / ((M + 1).factorial : ℝ) +
    α * (cesaroZeroSum (M + 1) a).re
  have h0_bd : |base0| ≤ C_base * X ^ M * (Real.log X) ^ p := by
    have htri0 : |base0| ≤ C₀ := by
      have := abs_add_le (iteratedSum w (r + 1) a - a ^ (M + 1) / ((M + 1).factorial : ℝ))
        (α * (cesaroZeroSum (M + 1) a).re)
      have := abs_sub (iteratedSum w (r + 1) a) (a ^ (M + 1) / ((M + 1).factorial : ℝ))
      rw [abs_of_nonneg (by positivity : 0 ≤ a ^ (M + 1) / ((M + 1).factorial : ℝ)),
        abs_mul, abs_of_nonneg hα] at *; dsimp only [base0, C₀]; linarith
    have hxM : 1 ≤ X ^ M := one_le_pow₀ hX1; rcases eq_or_ne p 0 with rfl | hp0
    · dsimp only [C_base] at hCb_nn ⊢; simp only [↓reduceIte, pow_zero, mul_one] at hCb_nn ⊢
      nlinarith
    · have hpos : 0 < Real.log a := hp_a.resolve_left hp0
      have h1 : C₀ ≤ C_base * (Real.log X) ^ p :=
        (by dsimp only [C_base]; rw [ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim]
            field_simp [(pow_pos hpos p).ne'] : C₀ = C_base * (Real.log a) ^ p).trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le (Real.log_le_log ha0 hXa) p) hCb_nn)
      nlinarith [mul_nonneg hCb_nn (pow_nonneg hlogX p)]
  have hrec := iteratedSum_succ_eq_integral w r (ha0.le.trans hXa)
  have ha' := iteratedSum_succ_eq_integral w r ha0.le
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_iteratedSum w r le_rfl ha0.le) hi1
  have hpow_int : ∫ t in a..X, t ^ M / (M.factorial : ℝ) =
      X ^ (M + 1) / ((M + 1).factorial : ℝ) - a ^ (M + 1) / ((M + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, integral_pow_eq, Nat.factorial_succ, Nat.cast_mul]; ring
  rw [show iteratedSum w (r + 1) X - (X ^ (M + 1) / ((M + 1).factorial : ℝ) -
      α * (cesaroZeroSum (M + 1) X).re) = base0 + ∫ t in a..X, diff t by
    dsimp only [base0, diff, iteratedSum] at hrec ha' ⊢
    rw [hrec, show α * (cesaroZeroSum (M + 1) X).re =
      α * (cesaroZeroSum (M + 1) a).re + ∫ t in a..X, α * (cesaroZeroSum M t).re by
        rw [intervalIntegral.integral_const_mul, integral_re_cesaroZeroSum hM ha hXa]; ring,
      intervalIntegral.integral_sub hi1 (hi2.sub hi3), intervalIntegral.integral_sub hi2 hi3]
    linarith]
  exact (abs_add_le base0 (∫ t in a..X, diff t)).trans
    (by nlinarith [mul_nonneg (pow_nonneg (ha0.le.trans hXa) M) (pow_nonneg hlogX p)])

/-- Explicit formula for iterated Chebyshev sums: for `j ≥ 1`, there exists `C > 0` such that
for all `x ≥ 1`,
`|ψ_j(x) - (x^{j + 1} / (j + 1)! - Re ∑_ρ x^{ρ + j} / (ρ (ρ + 1) ⋯ (ρ + j)))| ≤ C x^j`. -/
theorem exists_abs_psiIterated_sub_le {j : ℕ} (hj : 1 ≤ j) : ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x →
      |psiIterated j x - (x ^ (j + 1) / ((j + 1).factorial : ℝ) - (∑' i : Complex.ZetaZeroIdx,
            ((x : ℂ) ^ (Complex.zetaZeroVal i + (j : ℂ)) / (∏ r ∈ Finset.range (j + 1),
                (Complex.zetaZeroVal i + (r : ℂ))))).re)| ≤ C * x ^ j := by
  have hrew : ∀ (m : ℕ) (x : ℝ), (∑' i : Complex.ZetaZeroIdx,
      ((x : ℂ) ^ (Complex.zetaZeroVal i + (m : ℂ)) /
        (∏ r ∈ range (m + 1), (Complex.zetaZeroVal i + (r : ℂ))))).re =
      (cesaroZeroSum (m + 1) x).re := fun m x ↦ congrArg Complex.re <| tsum_congr fun i ↦ by
    rw [cesaroZeroTerm, show Complex.zetaZeroVal i + ((m + 1 : ℕ) : ℂ) - 1 =
      Complex.zetaZeroVal i + (m : ℂ) by push_cast; ring]
  simp_rw [hrew, psiIterated_def]; induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨C, hC, h⟩ := exists_abs_psiIterated_one_sub_le
    refine ⟨C, hC, fun {x} hx ↦ ?_⟩; have h1 := h hx
    rw [show (∑' i : Complex.ZetaZeroIdx, ((x : ℂ) ^ (Complex.zetaZeroVal i + 1) /
      (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))).re = (cesaroZeroSum 2 x).re by
      congr 1; exact tsum_congr fun i ↦ by
        rw [cesaroZeroTerm, prod_range_two_eq,
          show Complex.zetaZeroVal i + ((2 : ℕ) : ℂ) - 1 = Complex.zetaZeroVal i + 1 by
            push_cast; ring],
      psiIterated_def] at h1
    simpa using h1
  | succ m hm ih =>
    obtain ⟨C_m, hC_m, hIH⟩ := ih
    obtain ⟨C, hC, hstep⟩ := iterated_step_asymptotic Λ (a := 1) le_rfl
      (by omega : 2 ≤ m + 1) zero_le_one (p := 0) (Or.inl rfl) hC_m
      (fun {t} ht ↦ by have ht' := hIH ht; simpa only [iteratedSum, one_mul, Nat.add_sub_cancel,
        pow_zero, mul_one] using ht')
    exact ⟨C, hC, fun {x} hx ↦ by
      have h' := hstep hx; simpa only [iteratedSum, one_mul, pow_zero, mul_one] using h'⟩

/-! ### 4. Iterated Goldbach sums `T_j(X, m)`, `I_i` (`\eqref{Tj}`), and cancellation -/

private lemma abs_sub_le_of_bounds {a b c e₁ e₂ : ℝ} (h₁ : |a - b| ≤ e₁) (h₂ : |b - c| ≤ e₂) :
    |a - c| ≤ e₁ + e₂ := by rw [abs_sub_le_iff] at *; constructor <;> linarith

private lemma subGoldbachSum_eq_sum_goldbachWeight_mul_choose {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k - 1) (X : ℝ) :
    subGoldbachSum k i X =
      ∑ m ∈ Icc 1 ⌊X⌋₊, goldbachWeight (k - i) m * ((⌊X⌋₊ - m).choose i : ℝ) := by
  rw [subGoldbachSum_eq_sum_piFin]; let d : ℕ := k - i; have hd1 : 1 ≤ d := by dsimp only [d]; omega
  let e : Fin i ⊕ Fin d ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega : i ≤ k)))
  let join : (Fin i → ℕ) → (Fin d → ℕ) → Fin k → ℕ := fun c b r ↦ Sum.elim c b (e.symm r)
  have hsum_join : ∀ c b, ∑ r : Fin k, join c b r = (∑ j : Fin i, c j) + (∑ j : Fin d, b j) :=
    fun c b ↦ by rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp [join]
  have hprod_join : ∀ c b,
      (∏ r ∈ univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (join c b r)) = ∏ j : Fin d, Λ (b j) :=
    fun c b ↦ (prod_nbij (fun j : Fin d ↦ e (Sum.inr j))
      (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [e]⟩) (fun _ _ _ _ h ↦ Sum.inr.inj (e.injective
        h))
      (fun r hr ↦ by
        rcases hx : e.symm r with j | j
        · exfalso; have h1 := congrArg (fun u ↦ (e u : ℕ)) hx
          rw [Equiv.apply_symm_apply] at h1; simp [e] at h1; have := (mem_filter.mp hr).2; omega
        · exact ⟨j, mem_univ j, ((Equiv.symm_apply_eq e).mp hx).symm⟩)
      (fun _ _ ↦ by simp [join])).symm
  have hinner_n : ∀ n ∈ Icc 1 ⌊X⌋₊,
      (∑ a ∈ piFin k n,
        if ∑ r, a r = n then ∏ r ∈ univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (a r) else 0) =
      ∑ m ∈ Icc 1 ⌊X⌋₊, goldbachWeight d m *
        ∑ c ∈ piFin i n, if ∑ j, c j = n - m ∧ m < n then (1 : ℝ) else 0 := fun n hn ↦ by
    have hnX : n ≤ ⌊X⌋₊ := (mem_Icc.mp hn).2
    have hnbij :
        (∑ p ∈ (piFin i n) ×ˢ (piFin d n),
          if ∑ j, p.1 j + ∑ j, p.2 j = n then ∏ j, Λ (p.2 j) else 0) =
        ∑ a ∈ piFin k n,
          if ∑ r, a r = n then ∏ r ∈ univ.filter (fun r : Fin k ↦ i ≤ (r : ℕ)), Λ (a r) else 0 :=
      sum_nbij (fun p : (Fin i → ℕ) × (Fin d → ℕ) ↦ join p.1 p.2)
        (fun p hp ↦ Fintype.mem_piFinset.mpr fun r ↦ by
          rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
          rcases hx : e.symm r with j | j <;> simp [join, hx, hp.1, hp.2])
        (fun _ _ _ _ h ↦ Prod.ext
          (funext fun j ↦ by simpa [join] using congrFun h (e (Sum.inl j)))
          (funext fun j ↦ by simpa [join] using congrFun h (e (Sum.inr j))))
        (fun a ha ↦ ⟨(fun j ↦ a (e (Sum.inl j)), fun j ↦ a (e (Sum.inr j))),
          mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp ha _,
            Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp ha _⟩,
          funext fun r ↦ by
            dsimp only [join]; rcases hx : e.symm r with j | j <;>
              (have h2 := congrArg e hx; rw [Equiv.apply_symm_apply] at h2; simp [h2])⟩)
        (fun _ _ ↦ by simp only [hsum_join, hprod_join])
    have hsplit_m :
        (∑ b ∈ piFin d n, ∑ c ∈ piFin i n,
          if ∑ j, c j + ∑ j, b j = n then ∏ j, Λ (b j) else 0) =
        ∑ b ∈ piFin d n, ∑ c ∈ piFin i n, ∑ m ∈ Icc 1 ⌊X⌋₊,
          if ∑ j, b j = m ∧ ∑ j, c j = n - m ∧ m < n then ∏ j, Λ (b j) else 0 :=
      sum_congr rfl fun b hb ↦ sum_congr rfl fun c hc ↦ by
        have hsb_lo : 1 ≤ ∑ j, b j := by
          have := single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (mem_univ ⟨0, hd1⟩)
          have := (mem_Icc.mp (Fintype.mem_piFinset.mp hb ⟨0, hd1⟩)).1; omega
        have hsc_lo : 1 ≤ ∑ j, c j := by
          have := single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ ⟨0, hi1⟩)
          have := (mem_Icc.mp (Fintype.mem_piFinset.mp hc ⟨0, hi1⟩)).1; omega
        set sb := ∑ j, b j; set sc := ∑ j, c j; by_cases hsum : sc + sb = n
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hsum).elim), sum_eq_single sb]
          · simp [show sc = n - sb by omega, show sb < n by omega]
          · intro m _ hms; simp [Ne.symm hms]
          · exact fun hnot ↦ (hnot (mem_Icc.mpr ⟨hsb_lo, by omega⟩)).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hsum h).elim)]; symm; refine sum_eq_zero fun m _ ↦ ?_
          by_cases hm : sb = m
          · have hne : ¬ (sc = n - m ∧ m < n) := by intro ⟨h1, h2⟩; apply hsum; omega
            simp [hm, hne]
          · simp [hm]
    have hswap1 :
        (∑ b ∈ piFin d n, ∑ c ∈ piFin i n, ∑ m ∈ Icc 1 ⌊X⌋₊,
          if ∑ j, b j = m ∧ ∑ j, c j = n - m ∧ m < n then ∏ j, Λ (b j) else 0) =
        ∑ m ∈ Icc 1 ⌊X⌋₊, ∑ b ∈ piFin d n, ∑ c ∈ piFin i n,
          if ∑ j, b j = m ∧ ∑ j, c j = n - m ∧ m < n then ∏ j, Λ (b j) else 0 :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    have hinner_m : ∀ m : ℕ,
        (∑ b ∈ piFin d n, ∑ c ∈ piFin i n,
          if ∑ j, b j = m ∧ ∑ j, c j = n - m ∧ m < n then ∏ j, Λ (b j) else 0) =
        goldbachWeight d m * ∑ c ∈ piFin i n, if ∑ j, c j = n - m ∧ m < n then (1 : ℝ) else 0 :=
      fun m ↦ by
        rw [show (∑ b ∈ piFin d n, ∑ c ∈ piFin i n,
              if ∑ j, b j = m ∧ ∑ j, c j = n - m ∧ m < n then ∏ j, Λ (b j) else 0) =
            (∑ b ∈ piFin d n, if ∑ j, b j = m then ∏ j, Λ (b j) else 0) *
              ∑ c ∈ piFin i n, if ∑ j, c j = n - m ∧ m < n then (1 : ℝ) else 0 by
          rw [sum_mul]; exact sum_congr rfl fun b _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun c _ ↦ by
              by_cases hb : ∑ j, b j = m <;>
                by_cases hc : ∑ j, c j = n - m ∧ m < n <;> simp [hb, hc]]
        by_cases hmn : m < n
        · congr 1
          rw [← show
              (∑ b ∈ piFin d m, if ∑ j, b j = m then ∏ j, Λ (b j) else 0) = goldbachWeight d m
            by
            rw [goldbachWeight_eq_sum_pi d m, sum_pi_univ_eq_piFinset (Icc 1 m)
              (fun b ↦ if ∑ j, b j = m then ∏ j, Λ (b j) else 0)]]
          exact sum_piFin_eq_of_le hmn.le _ fun b hb hnot ↦
            ite_eq_right_iff.mpr fun hsum ↦ (hnot (mem_piFin_of_sum_eq hb hsum)).elim
        · rw [sum_eq_zero (s := piFin i n) fun _ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hmn, mul_zero, mul_zero]
    rw [← hnbij, sum_product, sum_comm, hsplit_m, hswap1]
    exact Finset.sum_congr rfl fun m _ ↦ hinner_m m
  rw [Finset.sum_congr rfl hinner_n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1; rw [← mul_sum]; congr 1
  have hinner_sub : (∑ n ∈ Icc 1 ⌊X⌋₊, ∑ c ∈ piFin i n,
      if ∑ j, c j = n - m ∧ m < n then (1 : ℝ) else 0) =
      ∑ n ∈ Icc (m + 1) ⌊X⌋₊, ∑ c ∈ piFin i (n - m),
        if ∑ j, c j = n - m then (1 : ℝ) else 0 := by
    refine (sum_subset (s₁ := Icc (m + 1) ⌊X⌋₊) (s₂ := Icc 1 ⌊X⌋₊)
      (fun n hn ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega, (mem_Icc.mp hn).2⟩)
      (fun n hn hnot ↦ sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun (h : _ ∧ m < n) ↦
        False.elim (hnot (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hn).2⟩)))).symm.trans
      (sum_congr rfl fun n hn ↦ ?_)
    have hmn : m < n := by have := (mem_Icc.mp hn).1; omega
    simp only [hmn, and_true]
    exact sum_piFin_eq_of_le (Nat.sub_le n m) _ fun c hc hnot ↦
      ite_eq_right_iff.mpr fun hsum ↦ (hnot (mem_piFin_of_sum_eq hc hsum)).elim
  rw [hinner_sub]
  have hshift : (∑ n ∈ Icc (m + 1) ⌊X⌋₊, ∑ c ∈ piFin i (n - m),
      if ∑ j, c j = n - m then (1 : ℝ) else 0) =
      ∑ s ∈ Icc 1 (⌊X⌋₊ - m), ∑ c ∈ piFin i s, if ∑ j, c j = s then (1 : ℝ) else 0 :=
    sum_nbij' (fun n ↦ n - m) (fun s ↦ s + m)
      (fun n hn ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,
        Nat.sub_le_sub_right (mem_Icc.mp hn).2 m⟩)
      (fun s hs ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega,
        by have := (mem_Icc.mp hs).2; have := (mem_Icc.mp hs).1; omega⟩)
      (fun n hn ↦ by have := (mem_Icc.mp hn).1; omega) (fun _ _ ↦ Nat.add_sub_cancel _ _)
      fun _ _ ↦ rfl
  rw [hshift]
  refine (sum_congr rfl fun s _ ↦ (card_pos_tuples_sum_eq i s).trans ?_).trans
    (sum_Icc_choose_eq_choose hi1 (⌊X⌋₊ - m))
  have hi0 : i ≠ 0 := by omega
  simp only [hi1, true_and, hi0, false_and, ↓reduceIte]

private lemma abs_sum_weight_mul_choose_sub_iterated_le {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    {X : ℝ} (hX : (k : ℝ) ≤ X) :
    |(∑ m ∈ Icc 1 ⌊X⌋₊, goldbachWeight (k - i) m * ((⌊X⌋₊ - m).choose i : ℝ)) -
        goldbachIterated i (k - i) X| ≤
      ((i : ℝ) + (i : ℝ) ^ 2) * X ^ (i - 1) * goldbachAverage (k - i) X := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hX0 : 0 ≤ X := by linarith
  rw [show goldbachIterated i (k - i) X =
      ∑ m ∈ Icc 1 ⌊X⌋₊, goldbachWeight (k - i) m * ((X - (m : ℝ)) ^ i / (i.factorial : ℝ)) by
    rw [goldbachIterated_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m hm ↦ ?_).trans_eq
    (by rw [← mul_sum, goldbachAverage_def]))
  have hch := abs_choose_sub_rpow_div_factorial_le hi1
    (sub_nonneg.mpr ((Nat.le_floor_iff hX0).mp (mem_Icc.mp hm).2))
  rw [Nat.floor_sub_natCast] at hch; rw [← mul_sub, abs_mul, abs_of_nonneg (goldbachWeight_nonneg _
    _)]
  have hpow : (max (1 : ℝ) (X - (m : ℝ))) ^ (i - 1) ≤ X ^ (i - 1) :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_left (1 : ℝ) _))
      (max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])) (i - 1)
  have h1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (i : ℝ) + (i : ℝ) ^ 2)
  have := mul_le_mul_of_nonneg_left hch (goldbachWeight_nonneg (k - i) m)
  have := mul_le_mul_of_nonneg_left h1 (goldbachWeight_nonneg (k - i) m); linarith

private lemma goldbachAverage_le_psi_pow (d : ℕ) (X : ℝ) :
    goldbachAverage d X ≤ (Chebyshev.psi X) ^ d := by
  rcases le_or_gt 1 X with hX1 | hX1
  · have hwt : ∀ n ∈ Icc 1 ⌊X⌋₊, goldbachWeight d n =
        ∑ a ∈ piFin d ⌊X⌋₊, if ∑ r, a r = n then ∏ r, Λ (a r) else 0 := fun n hn ↦ by
      rw [goldbachWeight_eq_sum_pi d n, sum_pi_univ_eq_piFinset (Icc 1 n)
        (fun a : Fin d → ℕ ↦ if ∑ r : Fin d, a r = n then ∏ r : Fin d, Λ (a r) else 0)]
      exact (sum_piFin_eq_of_le (mem_Icc.mp hn).2 _ fun a ha hnot ↦
        ite_eq_right_iff.mpr fun hsum ↦ (hnot (mem_piFin_of_sum_eq ha hsum)).elim).symm
    rw [goldbachAverage_def, show Chebyshev.psi X = ∑ n ∈ Icc 1 ⌊X⌋₊, Λ n from (by
        rw [Chebyshev.psi]; congr 1),
      show (∑ n ∈ Icc 1 ⌊X⌋₊, Λ n) ^ d =
        ∏ _ ∈ (univ : Finset (Fin d)), ∑ n ∈ Icc 1 ⌊X⌋₊, Λ n by simp,
      Finset.prod_univ_sum, sum_congr rfl hwt, sum_comm]
    refine sum_le_sum fun a _ ↦ ?_; set s := ∑ r : Fin d, a r
    by_cases hs : s ∈ Icc 1 ⌊X⌋₊
    · exact (Finset.sum_eq_single s (fun n _ hns ↦ by simp [Ne.symm hns])
        (fun hnot ↦ (hnot hs).elim)).trans_le (by simp)
    · exact (Finset.sum_eq_zero fun n hn ↦ by
        simp [show s ≠ n from fun h ↦ hs (h ▸ hn)]).trans_le
        (prod_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  · rw [goldbachAverage_of_lt_one d hX1]; exact pow_nonneg (Chebyshev.psi_nonneg X) d

/-- Main term of `I_{k-1}`: for `k ≥ 2`, there exists `C > 0` such that for all `X ≥ k`,
`|I_{k-1} - (X^k / k! - Re ∑_ρ X^{ρ + k - 1} / (ρ (ρ + 1) ⋯ (ρ + k - 1)))| ≤ C X^{k - 1}`. -/
theorem exists_abs_subGoldbachSum_pred_sub_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X → |subGoldbachSum k (k - 1) X -
        (X ^ k / (k.factorial : ℝ) - (∑' i : Complex.ZetaZeroIdx,
              ((X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
                (∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))))).re)| ≤
        C * X ^ (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨C₁, hC₁, hψ⟩ := exists_abs_psiIterated_sub_le hk1
  let C_err : ℝ := ((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) ^ 2
  refine ⟨C₁ + C_err * (Real.log 4 + 4) + 1, by positivity, fun {X} hXk ↦ ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hcomb := abs_sum_weight_mul_choose_sub_iterated_le hk1 le_rfl hXk
  rw [← subGoldbachSum_eq_sum_goldbachWeight_mul_choose hk1 le_rfl X,
    show k - (k - 1) = 1 by omega, show goldbachIterated (k - 1) 1 X = psiIterated (k - 1) X by
      rw [goldbachIterated_def, psiIterated_def]
      exact congrArg _ (sum_congr rfl fun n _ ↦ by rw [goldbachWeight_one, mul_comm])] at hcomb
  have hcomb2 : |subGoldbachSum k (k - 1) X - psiIterated (k - 1) X| ≤
      C_err * (Real.log 4 + 4) * X ^ (k - 1) := by
    have havg1 : goldbachAverage 1 X ≤ (Real.log 4 + 4) * X :=
      (goldbachAverage_le_psi_pow 1 X).trans
        (by rw [pow_one]; exact Chebyshev.psi_le_const_mul_self hX0)
    refine hcomb.trans ((mul_le_mul_of_nonneg_left havg1 (by positivity)).trans_eq ?_)
    have hpow : X ^ (k - 1 - 1) * X = X ^ (k - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    linear_combination (C_err * (Real.log 4 + 4)) * hpow
  have hψX := hψ hX1; rw [show (k - 1) + 1 = k by omega, show ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp,
    show (∑' i : Complex.ZetaZeroIdx, ((X : ℂ) ^ (Complex.zetaZeroVal i + ((k : ℂ) - 1)) /
        (∏ r ∈ range k, (Complex.zetaZeroVal i + (r : ℂ))))).re =
      (∑' i : Complex.ZetaZeroIdx, ((X : ℂ) ^ (Complex.zetaZeroVal i + (k : ℂ) - 1) /
        (∏ j ∈ Finset.range k, (Complex.zetaZeroVal i + (j : ℂ))))).re by
      congr 1; exact tsum_congr fun i ↦ by ring_nf] at hψX
  exact (abs_sub_le_of_bounds hcomb2 hψX).trans (by nlinarith [pow_nonneg hX0 (k - 1)])

/-- Integral recursion `T_{j+1}(X, m) = ∫_0^X T_j(t, m) dt` for `j, m : ℕ` and `0 ≤ X`. -/
theorem goldbachIterated_succ_eq_integral (j m : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    goldbachIterated (j + 1) m X = ∫ t in (0 : ℝ)..X, goldbachIterated j m t := by
  simp_rw [show ∀ s t, goldbachIterated s m t = iteratedSum (fun n ↦ goldbachWeight m n) s t by
    intro s t; rw [goldbachIterated_def, iteratedSum]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _), iteratedSum]
  exact iteratedSum_succ_eq_integral (fun n ↦ goldbachWeight m n) j hX

/-- **Approximation of `I_i` by `T_i(X, k - i)`**: for `k ≥ 2` and `1 ≤ i ≤ k - 2`, there exists
`C > 0` such that `|I_i - T_i(X, k - i)| ≤ C X^{k - 1}` for all `X ≥ k`. -/
theorem subGoldbachSum_eq_goldbachIterated_add_error {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i)
    (hik : i ≤ k - 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |subGoldbachSum k i X - goldbachIterated i (k - i) X| ≤ C * X ^ (k - 1) := by
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let C_err : ℝ := (i : ℝ) + (i : ℝ) ^ 2
  refine ⟨C_err * (Real.log 4 + 4) ^ (k - i) + 1, by positivity, fun {X} hXk ↦ ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hX0 : 0 ≤ X := by linarith
  have hcomb := abs_sum_weight_mul_choose_sub_iterated_le hi1 (by omega : i ≤ k - 1) hXk
  rw [← subGoldbachSum_eq_sum_goldbachWeight_mul_choose hi1 (by omega : i ≤ k - 1) X] at hcomb
  exact (hcomb.trans (mul_le_mul_of_nonneg_left ((goldbachAverage_le_psi_pow (k - i) X).trans
    ((pow_le_pow_left₀ (Chebyshev.psi_nonneg X) (Chebyshev.psi_le_const_mul_self hX0)
      (k - i)).trans_eq (mul_pow _ _ _))) (by positivity))).trans
    ((by rw [show C_err * X ^ (i - 1) * ((Real.log 4 + 4) ^ (k - i) * X ^ (k - i)) =
          C_err * (Real.log 4 + 4) ^ (k - i) * (X ^ (i - 1) * X ^ (k - i)) by ring, ← pow_add,
        show (i - 1) + (k - i) = k - 1 by omega] :
      C_err * X ^ (i - 1) * ((Real.log 4 + 4) ^ (k - i) * X ^ (k - i)) =
        C_err * (Real.log 4 + 4) ^ (k - i) * X ^ (k - 1)).trans_le
      (by nlinarith [pow_nonneg hX0 (k - 1)]))

/-- Inductive main term for iterated Goldbach sums: if `S_m(x)` satisfies the explicit asymptotic
formula with error `O(x^{m-1} (log x)^3)` for `x ≥ m ≥ 2`, then for every `j : ℕ`, `T_j(X, m)`
satisfies the integrated explicit formula with error `O(X^{m+j-1} (log X)^3)` for `X ≥ m`. -/
theorem exists_abs_goldbachIterated_sub_le {m : ℕ} (hm : 2 ≤ m)
    (hIH : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {x : ℝ}, (m : ℝ) ≤ x →
      |goldbachAverage m x - (x ^ m / (m.factorial : ℝ) + goldbachZeroSum m x)| ≤
        C₀ * x ^ (m - 1) * (Real.log x) ^ 3)
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (m : ℝ) ≤ X → |goldbachIterated j m X -
        (X ^ (m + j) / ((m + j).factorial : ℝ) - (m : ℝ) * (∑' idx : Complex.ZetaZeroIdx,
              ((X : ℂ) ^ (Complex.zetaZeroVal idx + (m + j : ℕ) - 1) /
                (∏ r ∈ Finset.range (m + j), (Complex.zetaZeroVal idx + (r : ℂ))))).re)| ≤
        C * X ^ (m + j - 1) * (Real.log X) ^ 3 := by
  have hgeq : ∀ s t, goldbachIterated s m t = iteratedSum (fun n ↦ goldbachWeight m n) s t :=
    fun s t ↦ by
      rw [goldbachIterated_def, iteratedSum]
      exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp_rw [hgeq, show ∀ (d : ℕ) (X : ℝ), (∑' idx : Complex.ZetaZeroIdx,
      ((X : ℂ) ^ (Complex.zetaZeroVal idx + (d : ℕ) - 1) /
        (∏ r ∈ range d, (Complex.zetaZeroVal idx + (r : ℂ))))).re = (cesaroZeroSum d X).re by
    intro d X; exact congrArg Complex.re <| tsum_congr fun idx ↦ by rw [cesaroZeroTerm]]
  induction j with
  | zero =>
    obtain ⟨C₀, hC₀, h0⟩ := hIH; refine ⟨C₀, hC₀, fun {X} hXm ↦ ?_⟩
    rw [← hgeq, goldbachIterated_zero_eq]; have h := h0 hXm; rw [goldbachZeroSum_eq_neg_mul_re] at h
    simpa only [Nat.add_zero, sub_eq_add_neg, neg_mul] using h
  | succ r ih =>
    obtain ⟨C_r, hC_r, hI⟩ := ih; have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    obtain ⟨C, hC, hstep⟩ := iterated_step_asymptotic (fun n ↦ goldbachWeight m n) (a := (m : ℝ))
      (by linarith) (by omega : 2 ≤ m + r) (by linarith) (p := 3)
      (Or.inr (Real.log_pos (by linarith))) hC_r (fun {t} ht ↦ hI ht)
    exact ⟨C, hC, fun {X} hXm ↦ by have h' := hstep hXm; simp only [Nat.add_assoc] at h' ⊢; exact
      h'⟩

/-- Main term of `I_i`: assuming the asymptotic formula for `S_{k-i}(x)` (`1 ≤ i ≤ k - 2`),
`I_i = X^k / k! - (k - i) Re ∑_ρ X^{ρ + k - 1} / (ρ (ρ + 1) ⋯ (ρ + k - 1)) + O(X^{k - 1} (log X)^3)`
for `X ≥ k`. -/
theorem exists_abs_subGoldbachSum_sub_le {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2)
    (hIH : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {x : ℝ}, ((k - i : ℕ) : ℝ) ≤ x → |goldbachAverage (k - i) x -
          (x ^ (k - i) / ((k - i).factorial : ℝ) + goldbachZeroSum (k - i) x)| ≤
        C₀ * x ^ (k - i - 1) * (Real.log x) ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X → |subGoldbachSum k i X - (X ^ k / (k.factorial : ℝ) -
          ((k - i : ℕ) : ℝ) * (∑' idx : Complex.ZetaZeroIdx,
              ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
                (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re)| ≤
        C * X ^ (k - 1) * (Real.log X) ^ 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := subGoldbachSum_eq_goldbachIterated_add_error hk hi1 hik
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_goldbachIterated_sub_le (by omega : 2 ≤ k - i) hIH i
  refine ⟨C₁ + C₂ + 1, by positivity, fun {X} hXk ↦ ?_⟩
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have hlog : 1 ≤ Real.log X :=
    (by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9] :
      (1 : ℝ) ≤ Real.log 3).trans (Real.log_le_log (by norm_num) (by linarith))
  have h2' := h2 ((Nat.cast_le.mpr (Nat.sub_le k i)).trans hXk)
  rw [show (k - i) + i = k by omega] at h2'
  have hnn : 0 ≤ X ^ (k - 1) := pow_nonneg (by linarith) (k - 1)
  have hlog3 : 1 ≤ (Real.log X) ^ 3 := one_le_pow₀ (n := 3) hlog
  exact (abs_sub_le_of_bounds (h1 hXk) h2').trans (by nlinarith [mul_nonneg hC₁.le hnn])

/-- First binomial cancellation identity: `∑_{i=1}^k (-1)^{i+1} \binom{k}{i} = 1` for `k ≥ 1`. -/
theorem sum_Icc_neg_one_pow_mul_choose {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) = 1 := by
  have hpow := add_pow (-1 : ℝ) 1 k
  rw [neg_add_cancel, zero_pow (by omega : k ≠ 0), sum_range_succ', Nat.choose_zero_right] at hpow
  simp only [one_pow, mul_one, pow_zero, Nat.cast_one] at hpow
  rw [show (∑ i ∈ range k, (-1 : ℝ) ^ (i + 1) * (k.choose (i + 1) : ℝ)) =
      ∑ i ∈ Icc 1 k, (-1 : ℝ) ^ i * (k.choose i : ℝ) from sum_nbij' (fun i ↦ i + 1) (fun j ↦ j - 1)
      (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
      (fun j hj ↦ mem_range.mpr (by have := mem_Icc.mp hj; omega))
      (fun _ _ ↦ by omega) (fun j hj ↦ by have := mem_Icc.mp hj; omega) fun _ _ ↦ rfl] at hpow
  have hneg : ∑ i ∈ Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) =
      -(∑ i ∈ Icc 1 k, (-1 : ℝ) ^ i * (k.choose i : ℝ)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  linarith

/-- Second binomial cancellation identity:
`∑_{i=1}^k (-1)^{i+1} \binom{k}{i} (k - i) = k` for `k ≥ 2`. -/
theorem sum_Icc_neg_one_pow_mul_choose_mul_sub {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) = (k : ℝ) := by
  have hchoose_mul_sub : ∀ k i : ℕ, i ≤ k - 1 → k.choose i * (k - i) = k * (k - 1).choose i := by
    intro k; induction k with
    | zero => intro i h; rcases Nat.eq_zero_of_le_zero h with rfl; simp
    | succ m ih =>
      intro i hi; cases i with
      | zero => simp
      | succ r =>
        rcases eq_or_lt_of_le hi with rfl | hlt
        · simp
        · simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
          have h1 := ih (r + 1) (by omega); have h2 := ih r (by omega)
          have hm1 : m = (m - 1) + 1 := by omega
          have hch : m.choose (r + 1) = (m - 1).choose r + (m - 1).choose (r + 1) := by
            have h0 := Nat.choose_succ_succ (m - 1) r
            simp only [Nat.succ_eq_add_one] at h0; rwa [← hm1] at h0
          have hsub1 : m + 1 - (r + 1) = m - r := by omega
          have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
          calc (m.choose r + m.choose (r + 1)) * (m + 1 - (r + 1))
              = (m.choose r + m.choose (r + 1)) * (m - r) := by rw [hsub1]
            _ = m.choose r * (m - r) + m.choose (r + 1) * ((m - (r + 1)) + 1) := by
                  rw [hsub2]; ring
            _ = m.choose r * (m - r) + m.choose (r + 1) * (m - (r + 1)) + m.choose (r + 1) := by
                  ring
            _ = m * (m - 1).choose r + m * (m - 1).choose (r + 1) + m.choose (r + 1) := by
                  rw [h1, h2]
            _ = (m + 1) * m.choose (r + 1) := by
                  rw [hch]; ring
  rw [← add_sum_erase (Icc 1 k) _ (mem_Icc.mpr ⟨by omega, le_rfl⟩),
    show (Icc 1 k).erase k = Icc 1 (k - 1) by ext i; simp only [mem_erase, mem_Icc]; omega,
    Nat.sub_self, Nat.cast_zero, mul_zero, zero_add,
    sum_congr rfl fun i hi ↦ (by
      have hch : (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) = (k : ℝ) * ((k - 1).choose i : ℝ) := by
        exact_mod_cast hchoose_mul_sub k i (mem_Icc.mp hi).2
      rw [mul_assoc, hch, mul_left_comm]),
    ← mul_sum, sum_Icc_neg_one_pow_mul_choose (by omega : 1 ≤ k - 1), mul_one]

/-- **First-difference bound for `H_k(n)`**: for `k ≥ 2`, there exists `C > 0` such that for all
`n ≥ 2`, `|H_k(n) - H_k(n - 1)| ≤ C n^{k - 1}`. -/
theorem exists_abs_goldbachZeroSum_natCast_sub_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      |goldbachZeroSum k (n : ℝ) - goldbachZeroSum k ((n - 1 : ℕ) : ℝ)| ≤
        C * (n : ℝ) ^ (k - 1) := by
  simp_rw [goldbachZeroSum_eq_neg_mul_re]; rcases eq_or_lt_of_le hk with rfl | hk3
  · obtain ⟨C₁, hC₁, hψ₁⟩ := exists_abs_psiIterated_one_sub_le
    obtain ⟨C₂, hC₂, hdiff₁⟩ := exists_abs_psiIterated_add_one_sub_le (by norm_num : 1 ≤ 1)
    refine ⟨2 * (2 * C₁ + C₂ + 2), by positivity, fun {n} hn2 ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hneq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) :=
      by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    have hsum_eq : ∀ x : ℝ, (∑' i : Complex.ZetaZeroIdx, ((x : ℂ) ^ (Complex.zetaZeroVal i + 1) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)))).re = (cesaroZeroSum 2 x).re :=
      fun x ↦ congrArg Complex.re <| tsum_congr fun i ↦ by
        rw [cesaroZeroTerm, prod_range_two_eq,
          show Complex.zetaZeroVal i + ((2 : ℕ) : ℂ) - 1 = Complex.zetaZeroVal i + 1 by
            push_cast; ring]
    have h1 := hψ₁ (by linarith : (1 : ℝ) ≤ (n : ℝ)); rw [hsum_eq] at h1
    have h2 := hψ₁ hn1; rw [hsum_eq] at h2
    have h3 : |psiIterated 1 (n : ℝ) - psiIterated 1 ((n - 1 : ℕ) : ℝ)| ≤ C₂ * (n : ℝ) := by
      have h3' := hneq ▸ hdiff₁ hn1; rw [pow_one] at h3'
      exact h3'.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂.le)
    have h4 : |(n : ℝ) ^ 2 / 2 - ((n - 1 : ℕ) : ℝ) ^ 2 / 2| ≤ 2 * (n : ℝ) := by
      rw [← hneq, show (((n - 1 : ℕ) : ℝ) + 1) ^ 2 / 2 - ((n - 1 : ℕ) : ℝ) ^ 2 / 2 =
        ((n - 1 : ℕ) : ℝ) + 1 / 2 by ring, abs_of_pos (by linarith)]; linarith
    have hdiff_cz : |(cesaroZeroSum 2 (n : ℝ)).re - (cesaroZeroSum 2 ((n - 1 : ℕ) : ℝ)).re| ≤
        (2 * C₁ + C₂ + 2) * (n : ℝ) := by
      rw [abs_sub_le_iff] at h1 h2 h3 h4 ⊢; constructor <;> nlinarith
    rw [show -(2 : ℕ) * (cesaroZeroSum 2 (n : ℝ)).re -
      -(2 : ℕ) * (cesaroZeroSum 2 ((n - 1 : ℕ) : ℝ)).re =
      -2 * ((cesaroZeroSum 2 (n : ℝ)).re - (cesaroZeroSum 2 ((n - 1 : ℕ) : ℝ)).re) by
        push_cast; ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num; nlinarith
  · obtain ⟨C', hC', hcz⟩ := exists_norm_cesaroZeroSum_le (by omega : 2 ≤ k - 1)
    refine ⟨(k : ℝ) * C', by positivity, fun {n} hn2 ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hnle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hneq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) :=
      by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    have hint := integral_re_cesaroZeroSum (by omega : 2 ≤ k - 1) hn1 hnle
    rw [show (k - 1) + 1 = k by omega] at hint; rw [show -(k : ℝ) * (cesaroZeroSum k (n : ℝ)).re -
      -(k : ℝ) * (cesaroZeroSum k ((n - 1 : ℕ) : ℝ)).re =
      -(k : ℝ) * ((cesaroZeroSum k (n : ℝ)).re - (cesaroZeroSum k ((n - 1 : ℕ) : ℝ)).re) by ring,
      abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)), ← hint, ← Real.norm_eq_abs,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C' * (n : ℝ) ^ (k - 1))
      fun t ht ↦ by
        rw [Set.uIoc_of_le hnle] at ht; rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans ((hcz (hn1.trans ht.1.le)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [ht.1]) ht.2 _) hC'.le))
    rwa [show |(n : ℝ) - ((n - 1 : ℕ) : ℝ)| = 1 by rw [← hneq]; norm_num, mul_one] at h1

end Papers.arxiv_2409_13368

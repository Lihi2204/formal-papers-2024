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

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2409_13368.PrimeProgressions

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.NumberTheory.Primorial
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Landau–Page Uniqueness and Log-Log Primorial Arithmetic Progressions

Proves the Landau–Page zero-free region and the unconditional log-log primorial arithmetic
progression lower bound `exists_page_primorial_psiMod_lower_bound` on `Chebyshev.psiMod` for
Section 5 of Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`).

* **Source correspondence** (`arXiv:2409.13368v1`): Section 5 repaired primorial modulus
  progression lower bound (`Chebyshev.psiMod q (a : ZMod q) (2 * x) ≥ x / (2 * φ(q))`).
* **Source discrepancies**: Section 5 states a full primorial modulus `∏_{p < x, p ∤ q₁} p` rather
  than a subexponential Landau–Page cutoff; see `README.md#formalization-notes`.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Set Topology
open MeasureTheory.PolynomialSiegelWalfisz
open scoped LSeries.notation

/-! ### Four-Character Positivity and Landau–Page Zero-Free Region -/

/-- The common-level product of two distinct primitive Dirichlet characters, at least one
quadratic, is nonprincipal. -/
theorem mul_ne_one_of_isPrimitive_quad_ne {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive) (hquad₂ : χ₂.IsQuadratic)
    (hne : ¬ ∃ h : q₁ = q₂, h ▸ χ₁ = χ₂) : χ₁.mul χ₂ ≠ 1 :=
  (hprim₁.mul_eq_one_iff hprim₂ hquad₂).not.mpr hne

/-- For any two quadratic Dirichlet characters `χ₁, χ₂` and real `σ > 1`, the four-character sum
`-Re(ζ'/ζ(σ) + L'/L(σ, χ₁) + L'/L(σ, χ₂) + L'/L(σ, χ₁.mul χ₂))` is nonnegative. -/
theorem four_char_neg_re_logDeriv_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hquad₁ : χ₁.IsQuadratic) (hquad₂ : χ₂.IsQuadratic) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv riemannZeta σ).re + (-logDeriv χ₁.LFunction σ).re +
      (-logDeriv χ₂.LFunction σ).re +
      (-logDeriv (@DirichletCharacter.LFunction (Nat.lcm q₁ q₂)
        ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩ (χ₁.mul χ₂)) σ).re := by
  have hlcm : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  have hld : ∀ {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m),
      -logDeriv ψ.LFunction σ = LSeries (↗ψ * ↗vonMangoldt) σ :=
    fun ψ ↦ by rw [ψ.logDeriv_LFunction_eq_neg_LSeries h1, neg_neg]
  rw [neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt h1, hld χ₁, hld χ₂, hld (χ₁.mul χ₂)]
  have hζ := ArithmeticFunction.LSeriesSummable_vonMangoldt h1
  have h₁ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ h1
  have h₂ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ h1
  have h₁₂ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁.mul χ₂) h1
  have sre {f : ℕ → ℂ} (hf : Summable f) := (Complex.hasSum_re hf.hasSum).summable
  rw [LSeries, LSeries, LSeries, LSeries, Complex.re_tsum hζ, Complex.re_tsum h₁,
    Complex.re_tsum h₂, Complex.re_tsum h₁₂, ← (sre hζ).tsum_add (sre h₁),
    ← ((sre hζ).add (sre h₁)).tsum_add (sre h₂),
    ← (((sre hζ).add (sre h₁)).add (sre h₂)).tsum_add (sre h₁₂)]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  · have hcoeff : 0 ≤ 1 + (χ₁ n).re + (χ₂ n).re + ((χ₁.mul χ₂) n).re := by
      rw [DirichletCharacter.mul_natCast]
      rcases hquad₁ n with h1' | h1' | h1' <;> rcases hquad₂ n with h2' | h2' | h2' <;>
        simp [h1', h2']
      norm_num
    refine (mul_nonneg hcoeff (div_nonneg (vonMangoldt_nonneg (n := n))
      (by positivity : 0 ≤ (n : ℝ) ^ σ))).trans_eq ?_
    simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply,
      show (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)],
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.re_mul_ofReal]; ring

/-- Landau's local logarithmic-derivative bound for nonprincipal `L(s, χ)` at `(1 + η) + i t`,
retaining any finite set `T` of zeros in `closedBall ((1 + η) + i t) (1 / 4)`. -/
theorem neg_re_logDeriv_LFunction_le_of_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η t : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall ((1 + η : ℝ) + t * I) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (-logDeriv χ.LFunction ((1 + η : ℝ) + t * I)).re ≤
      100 * Real.log (4 * (q : ℝ) * (|t| + 3) / η) -
        ∑ ρ ∈ T, ((((1 + η : ℝ) + t * I) - ρ)⁻¹).re := by
  let s₀ : ℂ := (1 + η : ℝ) + t * I
  have hs₀_re : s₀.re = 1 + η := (by simp [s₀]); have hs₀_im : s₀.im = t := (by simp [s₀])
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne : χ.LFunction s₀ ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
  have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
    have hbd := norm_inv_LFunction_le χ hs₀_gt1; rw [hs₀_re, add_sub_cancel_left] at hbd
    linarith [(le_inv_comm₀ zero_lt_two hη0).mpr (by linarith : η ≤ 2⁻¹),
      show η⁻¹ + η⁻¹ = 2 / η by ring]
  let M : ℝ := Real.log (4 * (q : ℝ) * (|t| + 3) / η)
  have hM_pos : 0 < M := Real.log_pos (by
    rw [one_lt_div hη0]; nlinarith [(by exact_mod_cast NeZero.pos q : (1 : ℝ) ≤ q), abs_nonneg t])
  have hbd : ∀ z ∈ closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
    intro z hz; have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hdz)
    have him := (Complex.abs_im_le_norm _).trans hdz
    rw [Complex.sub_re, hs₀_re] at hre; rw [Complex.sub_im, hs₀_im] at him
    have hzn : ‖z‖ ≤ |t| + 3 := (Complex.norm_le_abs_re_add_abs_im z).trans (by
      rw [abs_of_nonneg (by linarith)]; linarith [abs_sub_abs_le_abs_sub z.im t])
    have hL_le : ‖χ.LFunction z‖ ≤ 2 * (q : ℝ) * (|t| + 3) :=
      (χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < z.re)).trans <|
        (div_le_iff₀ (by linarith : 0 < z.re)).mpr <| by
          nlinarith [mul_le_mul_of_nonneg_left hzn (by linarith : (0 : ℝ) ≤ q),
            show 0 ≤ (q : ℝ) * (|t| + 3) by positivity]
    rw [Real.exp_log (by have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q); positivity),
      ← div_le_iff₀ (norm_pos_iff.mpr hs₀_ne), div_eq_mul_inv, ← norm_inv]
    exact (mul_le_mul hL_le hinv_s₀ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hlandau := neg_re_logDeriv_le_sub_sum_of_re_le (R := 1 / 2) (by norm_num) hM_pos
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (subset_univ _)) hs₀_ne hbd (fun ρ _ hρ0 ↦ not_lt.mp fun hgt ↦
        χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (hs₀_gt1.trans hgt).le hρ0)
    T (fun ρ hρ ↦ (by norm_num : (1 / 2 : ℝ) / 2 = 1 / 4) ▸ hT ρ hρ)
  rw [show (50 : ℝ) * M / (1 / 2) = 100 * M by ring] at hlandau; simpa [s₀, M] using hlandau

private lemma log_le_of_le_exp_bound {a : ℝ} {n : ℕ} (ha0 : 0 < a)
    (han : a ≤ (2.7 : ℝ) ^ n) : Real.log a ≤ n := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) n
  rw [← Real.exp_nat_mul, mul_one] at h; exact (Real.log_le_iff_le_exp ha0).mpr (han.trans h)

private lemma log_ratio_sq_le_three_lg_add_two_K {a B K : ℝ}
    (ha0 : 0 < a) (hB : 1 ≤ B) (hK : 1 ≤ K) (hale : a ≤ 12 * B ^ 2) :
    Real.log (a / (1 / (K ^ 2 * (Real.log B + 2)))) ≤ 3 * (Real.log B + 2) + 2 * K := by
  let lg : ℝ := Real.log B + 2
  have hlg_log : Real.log lg ≤ lg :=
    (Real.log_le_sub_one_of_pos (by linarith [Real.log_nonneg hB])).trans (by linarith)
  have hK_log : Real.log (K ^ 2) ≤ 2 * K := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < K)]
  have hlg_pos : 0 < lg := by linarith [Real.log_nonneg hB]
  have hlog := Real.log_le_log (by positivity)
    (show a / (1 / (K ^ 2 * lg)) ≤ 12 * B ^ 2 * (K ^ 2 * lg) by
      rw [div_div_eq_mul_div, div_one]; exact mul_le_mul_of_nonneg_right hale (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog; push_cast at hlog
  dsimp only [lg] at hlog hlg_log
  linarith [(log_le_of_le_exp_bound (n := 3) (by norm_num)
    (by norm_num : (12 : ℝ) ≤ 2.7 ^ 3)).trans_eq Nat.cast_ofNat, Real.log_nonneg hB]

private lemma prim_zero_reduction {Q : ℕ} (hQ3 : 3 ≤ Q) {c_P c_zf : ℝ}
    (hc_P_pos : 0 < c_P) (hc_P_le : c_P ≤ c_zf) (hc_P_le1 : c_P ≤ 1)
    (hzf : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ ≠ 1 → ∀ s : ℂ,
      1 - c_zf / (Real.log ((d : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
      (¬ ψ.IsQuadratic ∨ s.im ≠ 0) → ψ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] (hq_le : q ≤ Q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 - c_P / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re)
    (hL0 : χ.LFunction s = 0) :
    2 ≤ χ.conductor ∧ χ.conductor ≤ q ∧ χ.primitiveCharacter.IsPrimitive ∧
      χ.primitiveCharacter.IsQuadratic ∧ χ.primitiveCharacter ≠ 1 ∧
      1 - c_P / (Real.log ((Q : ℝ) * 3) + 2) ≤ s.re ∧ s.re < 1 ∧ s.im = 0 ∧
      @DirichletCharacter.LFunction χ.conductor ⟨χ.conductor_ne_zero⟩
        χ.primitiveCharacter (s.re : ℂ) = 0 := by
  have hre1 : s.re < 1 := not_le.mp fun h1 ↦ χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h1 hL0
  have hs_pos : 0 < s.re := by
    have h1 : 1 ≤ (Q : ℝ) * (|s.im| + 3) := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ Q)) (by linarith [abs_nonneg s.im])
    linarith [div_le_div₀ zero_le_one hc_P_le1 (by positivity : (0 : ℝ) < 2)
      (by linarith [Real.log_nonneg h1] : 2 ≤ Real.log ((Q : ℝ) * (|s.im| + 3)) + 2)]
  let d : ℕ := χ.conductor; let ψ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hd_nz : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hd_le_q : d ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hψ_ne1 : ψ ≠ 1 := fun h1 ↦ hχ (by
    have hce := χ.changeLevel_primitiveCharacter
    rw [show χ.primitiveCharacter = 1 from h1, DirichletCharacter.changeLevel_one] at hce
    exact hce.symm)
  have hψ0 : ψ.LFunction s = 0 := (DirichletCharacter.LFunction_changeLevel_eq_zero_iff ψ
    χ.conductor_dvd_level hs_pos (Or.inl hψ_ne1)).mp (by rwa [χ.changeLevel_primitiveCharacter])
  have hs_d : 1 - c_zf / (Real.log ((d : ℝ) * (|s.im| + 3)) + 2) ≤ s.re := by
    have h1 : 1 ≤ (d : ℝ) * (|s.im| + 3) := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast NeZero.pos d) (by linarith [abs_nonneg s.im])
    have hpos : 0 < Real.log ((d : ℝ) * (|s.im| + 3)) + 2 := by linarith [Real.log_nonneg h1]
    linarith [div_le_div₀ (by linarith) hc_P_le hpos (add_le_add (Real.log_le_log
      (by linarith only [h1]) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd_le_q.trans hq_le))
        (by positivity : 0 ≤ |s.im| + 3))) le_rfl)]
  obtain ⟨hψ_quad, him0⟩ : ψ.IsQuadratic ∧ s.im = 0 := by
    by_contra hcon; rw [not_and_or] at hcon; exact hzf d ψ hψ_ne1 s hs_d hcon hψ0
  have hd2 : 2 ≤ d := by
    by_contra! hd1; exact hψ_ne1 (DirichletCharacter.level_one' ψ (by have := NeZero.pos d; omega))
  rw [him0, abs_zero, zero_add] at hs
  rw [show s = (s.re : ℂ) from Complex.ext rfl (by simp [him0])] at hψ0
  exact ⟨hd2, hd_le_q, χ.primitiveCharacter_isPrimitive, hψ_quad, hψ_ne1, hs, hre1, him0, hψ0⟩

/-- **Landau–Page uniqueness theorem.** There is an absolute constant `c_P > 0` such that for
every `Q ≥ 3`, there exists `q₁ ≤ Q` (`q₁ = 1`, or `q₁ ≥ 2` with a primitive quadratic `χ₁ ≠ 1`)
such that for all `1 ≤ q ≤ Q` with `q₁ = 1 ∨ ¬ q₁ ∣ q`, every nonprincipal `χ` mod `q`, and every
`s` with `Re s ≥ 1 - c_P / (log (Q * (|Im s| + 3)) + 2)`, we have `χ.LFunction s ≠ 0`. -/
theorem exists_landau_page_zeroFree_region :
    ∃ c_P : ℝ, 0 < c_P ∧ ∀ Q : ℕ, 3 ≤ Q →
      ∃ q₁ : ℕ, q₁ ≤ Q ∧
        (q₁ = 1 ∨ (2 ≤ q₁ ∧ ∃ χ₁ : DirichletCharacter ℂ q₁,
          χ₁.IsPrimitive ∧ χ₁.IsQuadratic ∧ χ₁ ≠ 1)) ∧
        ∀ (q : ℕ) [NeZero q], q ≤ Q → (q₁ = 1 ∨ ¬ q₁ ∣ q) →
          ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ s : ℂ, 1 - c_P / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
              χ.LFunction s ≠ 0 := by
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ := exists_LFunction_zeroFree_region
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let M₀ : ℝ := max Cζ 0; let K : ℝ := max (10000 + 4 * M₀) 64
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _; have hK_ge64 : 64 ≤ K := le_max_right _ _
  let c_P : ℝ := min c_zf (1 / (10 * K ^ 2))
  have hc_P_pos : 0 < c_P := lt_min hc_zf_pos (by positivity)
  have hc_P_K : c_P ≤ 1 / (10 * K ^ 2) := min_le_right _ _
  have hc_P_le1 : c_P ≤ 1 := hc_P_K.trans (by rw [div_le_one (by positivity)]; nlinarith)
  refine ⟨c_P, hc_P_pos, fun Q hQ3 ↦ ?_⟩
  let Bad : Prop := ∃ (d : ℕ) (_ : NeZero d), 2 ≤ d ∧ d ≤ Q ∧
    ∃ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive ∧ ψ.IsQuadratic ∧ ψ ≠ 1 ∧
      ∃ β : ℝ, 1 - c_P / (Real.log ((Q : ℝ) * 3) + 2) ≤ β ∧ β < 1 ∧ ψ.LFunction (β : ℂ) = 0
  by_cases hBad : Bad
  · obtain ⟨q₁, hq₁_nz, hq₁_2, hq₁_le, χ₁, hprim₁, hquad₁, hne₁, β₁, hβ₁_lo, hβ₁_lt, hβ₁_0⟩ := hBad
    refine ⟨q₁, hq₁_le, Or.inr ⟨hq₁_2, χ₁, hprim₁, hquad₁, hne₁⟩,
      fun q hq_nz hq_le hcond χ hχ s hs hL0 ↦ ?_⟩
    have hnotdvd : ¬ q₁ ∣ q := hcond.resolve_left (by omega)
    obtain ⟨_, hq₂_le, hprim₂, hquad₂, hne₂, hβ₂_lo, hβ₂_lt, _, hβ₂_0⟩ :=
      prim_zero_reduction hQ3 hc_P_pos (min_le_left _ _) hc_P_le1 hzf hq_le hχ hs hL0
    let q₂ : ℕ := χ.conductor; let χ₂ : DirichletCharacter ℂ q₂ := χ.primitiveCharacter
    have hq₂_nz : NeZero q₂ := ⟨χ.conductor_ne_zero⟩
    have hlcm : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    have hmul_ne : χ₁.mul χ₂ ≠ 1 := mul_ne_one_of_isPrimitive_quad_ne hprim₁ hprim₂ hquad₂
      (by rintro ⟨rfl, _⟩; exact hnotdvd χ.conductor_dvd_level)
    let B : ℝ := (Q : ℝ) * 3; let lg : ℝ := Real.log B + 2; let η : ℝ := 1 / (K ^ 2 * lg)
    have hB_ge9 : 9 ≤ B := by dsimp only [B]; exact_mod_cast (by omega : 9 ≤ Q * 3)
    have hlg_ge2 : 2 ≤ lg := by linarith [Real.log_nonneg (by linarith : 1 ≤ B)]
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 16 := by
      dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsub_eta : c_P / lg ≤ η / 10 :=
      (div_le_div_of_nonneg_right hc_P_K (by positivity)).trans_eq (by dsimp only [η]; field_simp)
    have hball_of : ∀ {β : ℝ}, β < 1 → 1 - β ≤ η / 10 →
        (β : ℂ) ∈ closedBall (((1 + η : ℝ) : ℂ) + (0 : ℝ) * I) (1 / 4) := fun {β} h1 h2 ↦ by
      rw [mem_closedBall, dist_eq_norm, ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    have hge_of : ∀ {β : ℝ}, β < 1 → 1 - β ≤ η / 10 → 10 / (11 * η) ≤ (η + (1 - β))⁻¹ :=
      fun {β} _ hβ ↦ (div_le_iff₀ (by positivity)).mpr <| by
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by linarith : 0 < η + (1 - β))]; linarith
    have h4 := four_char_neg_re_logDeriv_nonneg hquad₁ hquad₂ (by linarith : 1 < 1 + η)
    have hζ1 : (-logDeriv riemannZeta (1 + η : ℝ)).re ≤ η⁻¹ + M₀ := by
      have hre := (Complex.abs_re_le_norm _).trans (hCζ η hη_pos (by linarith))
      rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
      rw [show ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) by push_cast; ring]
      linarith [le_abs_self ((-logDeriv riemannZeta (1 + (η : ℂ))).re - η⁻¹), le_max_left Cζ 0]
    have hL1 := neg_re_logDeriv_LFunction_le_of_zero hne₁ (η := η) (t := 0) hη_pos hη_le {(β₁ : ℂ)}
      fun ρ hρ ↦ (Finset.mem_singleton.mp hρ) ▸ ⟨hball_of hβ₁_lt (by linarith), hβ₁_0⟩
    have hL2 := neg_re_logDeriv_LFunction_le_of_zero hne₂ (η := η) (t := 0) hη_pos hη_le
      {(s.re : ℂ)} fun ρ hρ ↦
        (Finset.mem_singleton.mp hρ) ▸ ⟨hball_of hβ₂_lt (by linarith), hβ₂_0⟩
    have hL12 := neg_re_logDeriv_LFunction_le_of_zero hmul_ne (η := η) (t := 0) hη_pos hη_le ∅
      (by simp)
    simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      abs_zero] at hL1 hL2 hL12
    have hpole : ∀ β : ℝ, ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re = (η + (1 - β))⁻¹ := fun β ↦ by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]; ring_nf
    rw [hpole β₁] at hL1; rw [hpole s.re] at hL2
    have hge1 := hge_of hβ₁_lt (by linarith); have hge2 := hge_of hβ₂_lt (by linarith)
    have hq₁B : (q₁ : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (by omega : q₁ ≤ Q * 3)
    have hq₂B : (q₂ : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (by omega : q₂ ≤ Q * 3)
    have hlcm_le : (Nat.lcm q₁ q₂ : ℝ) ≤ B ^ 2 := (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂)) (Nat.lcm_dvd_mul q₁ q₂))).trans
      (by push_cast; nlinarith)
    have hlog_fn : ∀ a : ℝ, 0 < a → a ≤ 12 * B ^ 2 → Real.log (a / η) ≤ 3 * lg + 2 * K :=
      fun a ha0 hale ↦ log_ratio_sq_le_three_lg_add_two_K ha0 (by linarith) (by linarith) hale
    have hmain : 0 ≤ -(9 / 11 : ℝ) * (K ^ 2 * lg) + (900 + M₀) * lg + 600 * K := by
      have h11 : (10 : ℝ) / (11 * η) = (10 / 11) * η⁻¹ := by field_simp
      have hη_inv : η⁻¹ = K ^ 2 * lg := by dsimp only [η]; simp
      rw [h11, hη_inv] at hge1 hge2; rw [hη_inv] at hζ1
      linarith only [h4, hζ1, hL1, hL2, hL12, hge1, hge2,
        hlog_fn (4 * (q₁ : ℝ) * 3) (by positivity) (by nlinarith),
        hlog_fn (4 * (q₂ : ℝ) * 3) (by positivity) (by nlinarith),
        hlog_fn (4 * (Nat.lcm q₁ q₂ : ℝ) * 3) (by positivity) (by linarith),
        le_mul_of_one_le_right hM0_nn (by linarith : 1 ≤ lg)]
    have hnn : 0 ≤ (900 + M₀) * lg * (K - 1) + 600 * K * (lg - 1) := add_nonneg
      (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (by linarith))
    linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 9 / 11)).mp
      (by linarith [le_max_left (10000 + 4 * M₀) 64] : (900 + M₀ + 600) / (9 / 11 : ℝ) < K))
      (by positivity : 0 < K * lg), show (900 + M₀ + 600) * (K * lg) -
        ((900 + M₀) * lg + 600 * K) = (900 + M₀) * lg * (K - 1) + 600 * K * (lg - 1) by ring]
  · refine ⟨1, by omega, Or.inl rfl, fun q hq_nz hq_le _ χ hχ s hs hL0 ↦ ?_⟩
    obtain ⟨hd2, hd_le_q, hprim, hquad, hne1, hβ_lo, hβ_lt, _, hβ_0⟩ :=
      prim_zero_reduction hQ3 hc_P_pos (min_le_left _ _) hc_P_le1 hzf hq_le hχ hs hL0
    exact hBad ⟨χ.conductor, ⟨χ.conductor_ne_zero⟩, hd2, hd_le_q.trans hq_le, χ.primitiveCharacter,
      hprim, hquad, hne1, s.re, hβ_lo, hβ_lt, hβ_0⟩

/-! ### Log-Log Primorial Arithmetic Progression Lower Bound -/

private lemma totient_ratio_primorial_ge {u : ℝ} (hu : 4 ≤ u) :
    Real.exp (-|EulerProduct.meisselMertensConstant| - 16) * Real.log u ≤
      ((primorial ⌊u⌋₊ : ℝ) / ((primorial ⌊u⌋₊).totient : ℝ)) := by
  let M : ℕ := ⌊u⌋₊; let q : ℕ := primorial M
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_floor hu
  have hpos : ∀ p ∈ Nat.primesLE M, 0 < 1 - 1 / (p : ℝ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    linarith [one_div_le_one_div_of_le two_pos hp2]
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ Nat.primesLE M, (1 - 1 / (p : ℝ)) := by
    dsimp only [q]; rw [← primeFactors_primorial M]
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  have hlog_prod : EulerProduct.mertensSecondSum (M : ℝ) ≤ Real.log ((q : ℝ) / q.totient) := by
    rw [htot, div_mul_eq_div_div, div_self (by exact_mod_cast (primorial_pos M).ne'), one_div,
      Real.log_inv, Real.log_prod fun p hp ↦ (hpos p hp).ne', ← Finset.sum_neg_distrib,
      EulerProduct.mertensSecondSum_eq, Nat.floor_natCast]
    exact Finset.sum_le_sum fun p hp ↦ by linarith [Real.log_le_sub_one_of_pos (hpos p hp)]
  have hlogM1 : 1 < Real.log (M : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < M)
  have hmert := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith : (2 : ℝ) ≤ M))).1
  have hlog_u_le : Real.log u ≤ 1 + Real.log (M : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one u] : u ≤ 2 * (M : ℝ))).trans
      (by rw [Real.log_mul two_ne_zero (by linarith : (M : ℝ) ≠ 0)]; linarith [Real.log_two_lt_d9])
  have hlog_log_u : Real.log (Real.log u) ≤ 1 + Real.log (Real.log (M : ℝ)) :=
    (Real.log_le_log (Real.log_pos (by linarith))
      (by linarith : Real.log u ≤ 2 * Real.log (M : ℝ))).trans
      (by rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_two_lt_d9])
  have h15 : 15 / Real.log (M : ℝ) ≤ 15 := div_le_self (by norm_num) hlogM1.le
  have hB := neg_abs_le EulerProduct.meisselMertensConstant
  simpa [Real.exp_add, Real.exp_log (Real.log_pos (by linarith : 1 < u)), mul_comm] using
    (Real.exp_le_exp.mpr (by linarith :
      -|EulerProduct.meisselMertensConstant| - 16 + Real.log (Real.log u) ≤
        Real.log ((q : ℝ) / q.totient))).trans_eq (Real.exp_log (div_pos
          (by exact_mod_cast primorial_pos M)
          (by exact_mod_cast Nat.totient_pos.mpr (primorial_pos M))))

private lemma totient_ratio_div_minFac_ge {M p₁ : ℕ} (hp₁ : p₁.Prime) (hp₁_dvd : p₁ ∣ primorial M) :
    (1 / 2 : ℝ) * ((primorial M : ℝ) / ((primorial M).totient : ℝ)) ≤
      ((primorial M / p₁ : ℕ) : ℝ) / ((primorial M / p₁).totient : ℝ) := by
  let q := primorial M / p₁
  have hndvd : ¬ p₁ ∣ q := fun h ↦ hp₁.ne_one (Nat.isUnit_iff.mp ((squarefree_primorial M) p₁
    (Nat.mul_div_cancel' hp₁_dvd ▸ mul_dvd_mul_left p₁ h)))
  have hmul : primorial M = p₁ * q := (Nat.mul_div_cancel' hp₁_dvd).symm
  have htot_mul : (primorial M).totient = (p₁ - 1) * q.totient := by
    rw [hmul, Nat.totient_mul (hp₁.coprime_iff_not_dvd.mpr hndvd), Nat.totient_prime hp₁]
  have hp1_ge2 : (2 : ℝ) ≤ p₁ := by exact_mod_cast hp₁.two_le
  nth_rw 1 [hmul]
  rw [htot_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pred hp₁.pos, ← div_mul_div_comm, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (by rw [div_mul_div_comm, one_mul, div_le_one (by linarith)]; linarith)

private lemma psiMod_lower_of_bounds {q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) {x : ℝ}
    (hqx : (q : ℝ) ≤ x) (hx32 : (2 ^ 32 : ℝ) ≤ x) {C_pnt c_pnt : ℝ}
    (hC_pnt : 0 < C_pnt) (hc_pnt : 0 < c_pnt)
    (hPNT : ∀ y : ℝ, 3 ≤ y →
      |Chebyshev.psi y - y| ≤ C_pnt * y * Real.exp (-c_pnt * Real.sqrt (Real.log y)))
    (h8C : (8 * C_pnt / c_pnt) ^ 2 ≤ Real.log (2 * x))
    (htwist : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      (q.totient : ℝ) * ‖Chebyshev.psiTwist χ (2 * x)‖ ≤ x / 4) :
    x / (2 * (q.totient : ℝ)) ≤ Chebyshev.psiMod q (a : ZMod q) (2 * x) := by
  classical
  have hnq : NeZero q := ⟨by omega⟩; have hx16 : (16 : ℝ) ≤ x := le_trans (by norm_num) hx32
  have hdefect : ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) (2 * x) -
      (Chebyshev.psi (2 * x) : ℂ)‖ ≤ x / 4 := by
    have hprim1 : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q).primitiveCharacter (2 * x) =
        (Chebyshev.psi (2 * x) : ℂ) := by
      rw [Chebyshev.psiTwist_def, Chebyshev.psi, Complex.ofReal_sum,
        DirichletCharacter.primitiveCharacter_one]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [MulChar.one_apply (by simp [ZMod.isUnit_iff_coprime,
          DirichletCharacter.conductor_one]), mul_one]
    have htw1 := Chebyshev.norm_psiTwist_sub_primitiveCharacter_le (1 : DirichletCharacter ℂ q)
      (by linarith : 2 ≤ 2 * x); rw [hprim1] at htw1
    have hlog_sq : (Real.log (2 * x)) ^ 2 ≤ 16 * Real.sqrt (2 * x) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 2 * x) (1 / 4))
      rw [Real.log_rpow (by linarith)] at h1
      refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (by linarith : Real.log (2 * x) ≤ 4 * (2 * x) ^ (1 / 4 : ℝ)) 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((2 * x) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith),
        Real.sqrt_eq_rpow]; norm_num
    have hlogq := Real.log_le_log (by positivity : (0 : ℝ) < q) (by linarith : (q : ℝ) ≤ 2 * x)
    have hq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    have hsqrt_x : 128 * Real.sqrt (2 * x) ≤ x := le_of_pow_le_pow_left₀ two_ne_zero (by linarith)
      (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num at hx32; nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hlogq (Real.log_nonneg (by linarith : 1 ≤ 2 * x))]
  have hpnt : |Chebyshev.psi (2 * x) - 2 * x| ≤ x / 4 := by
    have hinv : 8 * C_pnt * Real.exp (-c_pnt * Real.sqrt (Real.log (2 * x))) ≤ 1 := by
      have h1 : 8 * C_pnt / c_pnt ≤ Real.sqrt (Real.log (2 * x)) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h8C)
      have hmul := mul_le_mul_of_nonneg_left h1 hc_pnt.le
      rw [mul_div_cancel₀ _ hc_pnt.ne'] at hmul
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hmul.trans (by linarith [Real.add_one_le_exp (c_pnt * Real.sqrt (Real.log (2 * x)))])
    exact (hPNT (2 * x) (by linarith)).trans <|
      le_of_eq_of_le (by ring) (mul_le_of_le_one_right (by linarith) hinv)
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (· ≠ 1)
  have hdiff_c : ((Chebyshev.psiMod q (a : ZMod q) (2 * x) - 2 * x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ((Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) (2 * x) - (Chebyshev.psi (2 * x) : ℂ)) +
          ((Chebyshev.psi (2 * x) : ℂ) - (2 * x : ℂ)) +
          ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ (2 * x)) := by
    push_cast; rw [Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha_unit (2 * x),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply ha_unit, star_one, one_mul,
      show Finset.univ.erase (1 : DirichletCharacter ℂ q) = nonprinc by ext χ; simp [nonprinc]]
    ring
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsum_nonprinc : ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ (2 * x)‖ ≤ x / 4 := by
    have hcard : (nonprinc.card : ℝ) ≤ q.totient := Nat.cast_le.mpr <|
      (Finset.card_le_univ nonprinc).trans_eq <| by
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact (Finset.sum_le_sum fun χ hχ ↦ (le_div_iff₀ htot_pos).mpr <| mul_comm (q.totient : ℝ) _ ▸
      htwist χ (Finset.mem_filter.mp hχ).2).trans <| by
        simpa [mul_div_cancel₀ _ htot_pos.ne'] using
          mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ x / 4 / q.totient)
  have hnorm_sum : ‖(Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) (2 * x) -
        (Chebyshev.psi (2 * x) : ℂ)) + ((Chebyshev.psi (2 * x) : ℂ) - (2 * x : ℂ)) +
      ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ (2 * x)‖ ≤ x := by
    have hpnt_c : ‖(Chebyshev.psi (2 * x) : ℂ) - 2 * (x : ℂ)‖ ≤ x / 4 := by
      simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub] using hpnt
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun χ _ ↦ by
        rw [norm_mul, norm_star]; exact mul_le_of_le_one_left (norm_nonneg _)
          (χ.norm_le_one a)).trans hsum_nonprinc))).trans
      (by linarith only [hdefect, hpnt_c, hx16]))
  have habs_diff :
      |Chebyshev.psiMod q (a : ZMod q) (2 * x) - 2 * x / q.totient| ≤ x / q.totient := by
    have hn := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hn
    rw [hn, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
  linarith [(abs_le.mp habs_diff).1,
    div_le_div_of_nonneg_left (by positivity : 0 ≤ x) htot_pos
      (by linarith : (q.totient : ℝ) ≤ 2 * q.totient),
    show 2 * x / (q.totient : ℝ) - x / (q.totient : ℝ) = x / (q.totient : ℝ) by ring]

private lemma exists_page_twist_bound {c₀ c_P : ℝ} (hc₀ : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20)
    (hc_P : 0 < c_P) (hc₀_P : 9 * c₀ ^ 2 ≤ c_P) :
    ∃ U_tw : ℝ, 0 < U_tw ∧ ∀ {x : ℝ}, 16 ≤ x → U_tw ≤ Real.log x →
      ∀ {Q q : ℕ} [NeZero q], 1 ≤ Q → q ≤ Q →
        (q : ℝ) ≤ Real.exp ((c₀ / 16) * Real.sqrt (Real.log (2 * x))) →
        (Q : ℝ) ≤ 2 * Real.exp ((c₀ / 8) * Real.sqrt (Real.log (2 * x))) →
        ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
          (∀ s : ℂ, 1 - c_P / (Real.log ((Q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
            χ.LFunction s ≠ 0) →
          (q.totient : ℝ) * ‖Chebyshev.psiTwist χ (2 * x)‖ ≤ x / 4 := by
  obtain ⟨C_p, hC_p, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r, hrect⟩ := exists_logDeriv_LFunction_bound_of_zeroFree
  let C_tw : ℝ := C_p + 20 * (4 * C_r / c₀ ^ 2)
  obtain ⟨K_abs, hK_abs_pos, hK_abs_raw⟩ := rpow_log_mul_exp_neg_sqrt_le (c₀ / 2) 3 (by positivity)
  let U_tw : ℝ := max ((128 / c₀) ^ 2) ((32 * C_tw * K_abs / c₀) ^ 2)
  refine ⟨U_tw, by positivity, fun {x} hx hU {Q q} _ hQ1 hq_le_Q hq_exp hQ_le {χ} hχ hzf ↦ ?_⟩
  have h128 : (128 / c₀) ^ 2 ≤ Real.log x := (le_max_left _ _).trans hU
  let N : ℕ := ⌊2 * x⌋₊; let y : ℝ := (N : ℝ) + 1 / 2; let u : ℝ := Real.log y
  let r : ℝ := c₀ / Real.sqrt u; let T : ℝ := Real.exp (c₀ * Real.sqrt u)
  have hxy : x ≤ y := by dsimp only [y]; linarith only [Nat.lt_floor_add_one (2 * x)]
  have hlogx_le_u : Real.log x ≤ u := Real.log_le_log (by linarith only [hx]) hxy
  have hu4 : 4 ≤ u := by
    have h1 : (2 : ℝ) ≤ 128 / c₀ := by rw [le_div_iff₀ hc₀]; linarith only [hc₀_20]
    exact (by nlinarith only [h1] : 4 ≤ (128 / c₀) ^ 2).trans (h128.trans hlogx_le_u)
  have hsqrt_rel : Real.sqrt (Real.log (2 * x)) ≤ 2 * Real.sqrt u := by
    have h1 := Real.log_le_log (by linarith only [hx] : 0 < 2 * x)
      (by linarith only [hxy] : 2 * x ≤ 2 * y)
    rw [Real.log_mul two_ne_zero (by linarith only [hx, hxy] : y ≠ 0)] at h1
    refine (Real.sqrt_le_sqrt (by linarith only [h1, hu4, Real.log_two_lt_d9] :
      Real.log (2 * x) ≤ 2 ^ 2 * u)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  have hc₀_sqrt_u : 128 ≤ c₀ * Real.sqrt u := by
    have h1 := (Real.sqrt_sq (by positivity : 0 ≤ 128 / c₀)).symm.trans_le
      (Real.sqrt_le_sqrt (h128.trans hlogx_le_u))
    simpa [mul_div_cancel₀ _ hc₀.ne'] using mul_le_mul_of_nonneg_left h1 hc₀.le
  have hT2 : 2 ≤ T := (Real.exp_log zero_lt_two).symm ▸
    Real.exp_le_exp.mpr (by linarith only [hc₀_sqrt_u, Real.log_two_lt_d9])
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hlog_QT4 : Real.log ((Q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
    have hprod : (Q : ℝ) * (T + 4) ≤ 6 * Real.exp ((5 / 4 : ℝ) * c₀ * Real.sqrt u) := by
      have hQ_ub : (Q : ℝ) ≤ 2 * Real.exp ((c₀ / 4) * Real.sqrt u) := hQ_le.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hsqrt_rel, hc₀]))
          zero_le_two)
      exact (mul_le_mul hQ_ub (by linarith only [hT2] : T + 4 ≤ 3 * T)
        (by positivity) (by positivity)).trans_eq
        (by dsimp only [T]; rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf)
    have hlog6 : Real.log 6 ≤ 2 := by
      exact_mod_cast log_le_of_le_exp_bound (n := 2) (by norm_num) (by norm_num : (6 : ℝ) ≤ 2.7 ^ 2)
    linarith only [(Real.log_le_log (by positivity) hprod).trans_eq
      (by rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]), hlog6, hc₀_sqrt_u]
  have hzf_rect : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0 := by
    intro w hw_re hw_im; refine hzf w ?_
    have h1 : Real.log ((Q : ℝ) * (|w.im| + 3)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
      linarith only [hlog_QT4, Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
        (by linarith only [hw_im] : |w.im| + 3 ≤ T + 4) (by positivity : (0 : ℝ) ≤ Q))]
    have h3r : 3 * r ≤ c_P / (2 * c₀ * Real.sqrt u) := by
      have hsu := Real.sqrt_pos.mpr (by linarith only [hu4])
      dsimp only [r]; rw [mul_div_assoc', div_le_div_iff₀ hsu (by positivity)]
      nlinarith only [hc₀_P, hc₀, hsu]
    have hQ_pos : 1 ≤ (Q : ℝ) * (|w.im| + 3) := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hQ1) (by linarith [abs_nonneg w.im])
    linarith only [hw_re, h3r.trans (div_le_div_of_nonneg_left hc_P.le
      (by linarith only [Real.log_nonneg hQ_pos]) h1)]
  have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u :=
    le_trans (add_le_add (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hq_le_Q) (by positivity : 0 ≤ T + 4))) le_rfl) hlog_QT4
  have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hr_pos : 0 < r := (by positivity)
  have hr20 : r ≤ 1 / 20 := (div_le_self hc₀.le <| by
    nlinarith [Real.sqrt_nonneg u, Real.sq_sqrt (by linarith : 0 ≤ u)]).trans hc₀_20
  let c : ℝ := 1 + 1 / u; let M_coef : ℝ := 4 * C_r / c₀ ^ 2
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]; linarith [(div_le_one (by linarith : 0 < u)).mpr (by linarith : 1 ≤ u)]
  have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
      ‖-logDeriv χ.LFunction z‖ ≤ M_coef * u ^ 2 := fun z hz_lo hz_hi hz_im _ ↦ by
    rw [norm_neg]
    refine (hrect q χ hχ r T hr_pos hr20 (by linarith) hzf_rect z hz_lo (hz_hi.trans hc_le2)
      hz_im).trans ?_
    have hsqrt_le : Real.sqrt u ≤ u :=
      (Real.sqrt_le_sqrt (by nlinarith : u ≤ u ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    have hlog_bd : Real.log ((q : ℝ) * (T + 4) / r) + 1 ≤ 4 * u / c₀ := by
      rw [Real.log_div (by positivity) hr_pos.ne']
      have hM_le : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * u := hlog_qT.trans
        (mul_le_mul (by linarith : 2 * c₀ ≤ 2) hsqrt_le (by positivity) zero_le_two)
      dsimp only [r]; linarith [le_div_self (by linarith : 0 ≤ 2 * u) hc₀ (by linarith),
        neg_log_div_sqrt_le hc₀ (by linarith) hu4,
        show 2 * u / c₀ + 2 * u / c₀ = 4 * u / c₀ by ring]
    calc C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r
        ≤ C_r * (4 * u / c₀) / (c₀ / Real.sqrt u) := by gcongr
      _ = M_coef * (u * Real.sqrt u) := by dsimp only [M_coef]; field_simp
      _ ≤ M_coef * u ^ 2 := by rw [sq]; gcongr
  have hrc : 1 - r ≤ c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hH_diff : DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s))
      (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := fun z hz ↦ by
    have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hrc] using hz.1
    have him : -T ≤ z.im ∧ z.im ≤ T := by simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2
    exact ((((DirichletCharacter.differentiable_LFunction hχ).analyticAt
      z).deriv.differentiableAt.div (DirichletCharacter.differentiable_LFunction hχ z)
      (hzf_rect z (by linarith) ((abs_le.mpr him).trans (by linarith)))).neg.mul
      ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr
        (by linarith)))).div differentiableAt_id
        (Complex.ne_zero_of_re_pos (s := z) (by linarith)))).differentiableWithinAt
  have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗vonMangoldt) n‖ ≤ vonMangoldt n := fun n ↦ by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one n)
  have hmain := perron_rect_shift_error hC_p hperron hN3 (rfl : y = _) (rfl : u = _)
    (rfl : r = _) (rfl : T = _) (rfl : c = _) hc₀ hc₀_20 (by positivity : 0 < M_coef) hu4 hT2
    hf_bd (F := fun s ↦ -logDeriv χ.LFunction s) (R := 0)
    (fun t ↦ by
      have hc_re : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
      rw [χ.logDeriv_LFunction_eq_neg_LSeries (by
        rw [hc_re]; dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < u)]), neg_neg])
    hH_diff (fun s _ _ ↦ by simp only [zero_mul, sub_zero]) hF_bd
  have htw : ‖Chebyshev.psiTwist χ (2 * x)‖ ≤ C_tw * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    rwa [show ∑ n ∈ Finset.Icc 1 N, (↗χ * ↗vonMangoldt) n = Chebyshev.psiTwist χ (2 * x) by
      rw [Chebyshev.psiTwist_def, show Finset.Icc 1 N = Finset.Ioc 0 N by ext n; simp; omega]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm], sub_zero] at hmain
  have hinv_exp : 12 * C_tw * K_abs * Real.exp (-((3 / 8 : ℝ) * c₀ * Real.sqrt u)) ≤ 1 := by
    have hsq : 32 * C_tw * K_abs / c₀ ≤ Real.sqrt u := (Real.sqrt_sq
      (by positivity : 0 ≤ 32 * C_tw * K_abs / c₀)).symm.trans_le
        (Real.sqrt_le_sqrt (((le_max_right _ _).trans hU).trans hlogx_le_u))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ (3 / 8 : ℝ) * c₀))).trans
      (by linarith only [Real.add_one_le_exp ((3 / 8 : ℝ) * c₀ * Real.sqrt u)])
  have hexp_split : Real.exp ((c₀ / 8) * Real.sqrt u) * Real.exp (-c₀ * Real.sqrt u) =
      Real.exp (-(c₀ / 2) * Real.sqrt u) * Real.exp (-((3 / 8 : ℝ) * c₀ * Real.sqrt u)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (q.totient : ℝ) * ‖Chebyshev.psiTwist χ (2 * x)‖
      ≤ C_tw * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
          Real.exp (-((3 / 8 : ℝ) * c₀ * Real.sqrt u)) := by
        refine (mul_le_mul ((Nat.cast_le.mpr (Nat.totient_le q)).trans (hq_exp.trans
          (Real.exp_le_exp.mpr (by nlinarith only [hsqrt_rel, hc₀] :
            (c₀ / 16) * Real.sqrt (Real.log (2 * x)) ≤ (c₀ / 8) * Real.sqrt u)))) htw
          (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [show Real.exp ((c₀ / 8) * Real.sqrt u) * (C_tw * y * u ^ 3 *
          Real.exp (-c₀ * Real.sqrt u)) = C_tw * y * u ^ 3 *
            (Real.exp ((c₀ / 8) * Real.sqrt u) * Real.exp (-c₀ * Real.sqrt u)) by ring,
          hexp_split]; ring
    _ ≤ C_tw * (3 * x) * K_abs * Real.exp (-((3 / 8 : ℝ) * c₀ * Real.sqrt u)) := by
        have hy_le_3x : y ≤ 3 * x := by
          dsimp only [y]; linarith only [Nat.floor_le (by linarith only [hx] : 0 ≤ 2 * x), hx]
        have habs : u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u) ≤ K_abs := by
          simpa [u, Real.rpow_natCast] using hK_abs_raw y (by linarith only [hx, hxy])
        gcongr
    _ ≤ x / 4 := le_of_eq_of_le (by ring)
        ((mul_le_mul_of_nonneg_left hinv_exp (by linarith only [hx])).trans_eq (mul_one _))

/-- Landau–Page primorial arithmetic progression lower bound: there exist `c > 0` and `X₀ ≥ 16`
such that for all `x ≥ X₀`, there is a squarefree modulus `1 ≤ q ≤ x` satisfying
`c * Real.log (Real.log x) ≤ q / φ(q)` and
`Chebyshev.psiMod q (a : ZMod q) (2 * x) ≥ x / (2 * φ(q))` for every `a` coprime to `q`. -/
theorem exists_page_primorial_psiMod_lower_bound :
    ∃ c > 0, ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ q : ℕ, Squarefree q ∧ 1 ≤ q ∧ (q : ℝ) ≤ x ∧
        c * Real.log (Real.log x) ≤ (q : ℝ) / (q.totient : ℝ) ∧
        ∀ a : ℕ, Nat.Coprime a q →
          x / (2 * (q.totient : ℝ)) ≤ Chebyshev.psiMod q (a : ZMod q) (2 * x) := by
  obtain ⟨c_P, hc_P_pos, hLP⟩ := exists_landau_page_zeroFree_region
  obtain ⟨C_pnt, c_pnt, hC_pnt_pos, hc_pnt_pos, hPNT⟩ := exists_pnt_psi_exp_error
  let c₀ : ℝ := min (Real.sqrt (c_P / 9)) (1 / 20)
  have hc₀_pos : 0 < c₀ := lt_min (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  have hc₀_P : 9 * c₀ ^ 2 ≤ c_P := by
    have h1 := pow_le_pow_left₀ hc₀_pos.le (min_le_left _ _ : c₀ ≤ Real.sqrt (c_P / 9)) 2
    rw [Real.sq_sqrt (by positivity)] at h1; linarith
  obtain ⟨U_tw, _, htw_step⟩ := exists_page_twist_bound hc₀_pos (min_le_right _ _) hc_P_pos hc₀_P
  let U₁ := max 32 ((128 / c₀) ^ 2); let U₂ := max ((8 * C_pnt / c_pnt) ^ 2) U_tw
  let U₀ : ℝ := max (max U₁ U₂) (Real.exp (4 * (-Real.log (c₀ / 32))))
  let c : ℝ := (1 / 8 : ℝ) * Real.exp (-|EulerProduct.meisselMertensConstant| - 16)
  refine ⟨c, by positivity, max (2 ^ 32 : ℝ) (Real.exp U₀),
    le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 32) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx32 : (2 ^ 32 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx16 : (16 : ℝ) ≤ x := le_trans (by norm_num) hx32
  have hU₀ : U₀ ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith only [hx16])).mpr ((le_max_right _ _).trans hx)
  have hU₁ : U₁ ≤ Real.log x := (le_max_left _ _).trans ((le_max_left _ _).trans hU₀)
  have hU₂ : U₂ ≤ Real.log x := (le_max_right _ _).trans ((le_max_left _ _).trans hU₀)
  have hlogx_32 : 32 ≤ Real.log x := (le_max_left _ _).trans hU₁
  have hlog2x_ge : Real.log x ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith only [hx16]) (by linarith only [hx16])
  have hsqrt_2x : 128 / c₀ ≤ Real.sqrt (Real.log (2 * x)) := (Real.sqrt_sq
    (by positivity : 0 ≤ 128 / c₀)).symm.trans_le
      (Real.sqrt_le_sqrt (((le_max_right _ _).trans hU₁).trans hlog2x_ge))
  let Q : ℕ := ⌈Real.exp ((c₀ / 8) * Real.sqrt (Real.log (2 * x)))⌉₊
  have hQ3 : 3 ≤ Q := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_2x (by positivity : 0 ≤ c₀ / 8)
    rw [show (c₀ / 8) * (128 / c₀) = 16 by field_simp; ring] at h1
    exact_mod_cast (by linarith [Real.add_one_le_exp (16 : ℝ)] : (3 : ℝ) ≤ Real.exp 16).trans
      ((Real.exp_le_exp.mpr h1).trans (Nat.le_ceil _))
  obtain ⟨q₁, hq₁_le, hq₁_cases, hLP_Q⟩ := hLP Q hQ3
  let u_m : ℝ := (c₀ / 32) * Real.sqrt (Real.log (2 * x)); let M : ℕ := ⌊u_m⌋₊
  have hu_m4 : 4 ≤ u_m := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_2x (by positivity : 0 ≤ c₀ / 32)
    rw [show (c₀ / 32) * (128 / c₀) = 4 by field_simp; ring] at h1; exact h1
  let q : ℕ := if q₁ = 1 then primorial M
    else if q₁.minFac ∣ primorial M then primorial M / q₁.minFac else primorial M
  have hq_dvd : q ∣ primorial M := by dsimp only [q]; split_ifs with _ h2 <;>
    first | exact dvd_refl _ | exact Nat.div_dvd_of_dvd h2
  have hnq : NeZero q := ⟨(Nat.pos_of_dvd_of_pos hq_dvd (primorial_pos M)).ne'⟩
  have hq_exp : (q : ℝ) ≤ Real.exp ((c₀ / 16) * Real.sqrt (Real.log (2 * x))) := by
    refine (Nat.cast_le.mpr (Nat.le_of_dvd (primorial_pos M) hq_dvd)).trans <|
      (by exact_mod_cast primorial_le_four_pow M : (primorial M : ℝ) ≤ (4 : ℝ) ^ M).trans ?_
    rw [← Real.rpow_natCast (4 : ℝ) M, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog4 : Real.log 4 ≤ 2 := by
      exact_mod_cast log_le_of_le_exp_bound (n := 2) (by norm_num) (by norm_num : (4 : ℝ) ≤ 2.7 ^ 2)
    exact Real.exp_le_exp.mpr <| le_trans (mul_le_mul hlog4
      (Nat.floor_le (by linarith : 0 ≤ u_m)) (by positivity) (by positivity))
      (by dsimp only [u_m]; linarith only)
  have hq_le_Q : q ≤ Q := Nat.cast_le.mp (hq_exp.trans ((Real.exp_le_exp.mpr
    (by nlinarith [Real.sqrt_nonneg (Real.log (2 * x))])).trans (Nat.le_ceil _)))
  have hq_le_x : (q : ℝ) ≤ x := by
    have hsq := (Real.sqrt_le_sqrt (by nlinarith only [hlogx_32, hlog2x_ge] :
      Real.log (2 * x) ≤ (Real.log (2 * x)) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith only [hlogx_32, hlog2x_ge]))
    have h2x_sq : Real.log (2 * x) ≤ 2 * Real.log x := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        (by nlinarith only [hx16] : 2 * x ≤ x ^ 2)
    refine hq_exp.trans ((Real.exp_le_exp.mpr <| by
      nlinarith only [show c₀ ≤ 1 / 20 from min_le_right _ _, hsq, h2x_sq, hlogx_32,
        Real.sqrt_nonneg (Real.log (2 * x))]).trans_eq (Real.exp_log (by linarith only [hx16])))
  have hq_notdvd : q₁ = 1 ∨ ¬ q₁ ∣ q := by
    rcases hq₁_cases with rfl | ⟨hq₁_2, _⟩; · exact Or.inl rfl
    · right; have hq₁_ne1 : q₁ ≠ 1 := by omega
      dsimp only [q]; simp only [hq₁_ne1, ↓reduceIte]; split_ifs with hdvd
      · exact fun hq₁_dvd ↦ (Nat.minFac_prime hq₁_ne1).ne_one (Nat.isUnit_iff.mp
          ((squarefree_primorial M) _ (Nat.mul_div_cancel' hdvd ▸
            mul_dvd_mul_left q₁.minFac ((Nat.minFac_dvd q₁).trans hq₁_dvd))))
      · exact fun hq₁_dvd ↦ hdvd ((Nat.minFac_dvd q₁).trans hq₁_dvd)
  have hq_totient_ge : c * Real.log (Real.log x) ≤ (q : ℝ) / (q.totient : ℝ) := by
    have hprim_half : (1 / 2 : ℝ) * ((primorial M : ℝ) / ((primorial M).totient : ℝ)) ≤
        (q : ℝ) / (q.totient : ℝ) := by
      dsimp only [q]; split_ifs with h1 h2 <;>
        first | exact mul_le_of_le_one_left (by positivity) (by norm_num) |
          exact totient_ratio_div_minFac_ge (Nat.minFac_prime h1) h2
    have hlog_um : (1 / 4 : ℝ) * Real.log (Real.log x) ≤ Real.log u_m := by
      have h2 := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog2x_ge) (by positivity : 0 ≤ c₀ / 32))
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by linarith only [hlogx_32])).ne',
        Real.sqrt_eq_rpow, Real.log_rpow (by linarith only [hlogx_32])] at h2
      linarith only [h2, (Real.le_log_iff_exp_le (by linarith only [hlogx_32])).mpr
        ((le_max_right _ _).trans hU₀)]
    exact le_of_eq_of_le (by dsimp only [c]; ring) ((mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hlog_um (Real.exp_pos _).le).trans
        (totient_ratio_primorial_ge hu_m4)) (by norm_num)).trans hprim_half)
  exact ⟨q, (squarefree_primorial M).squarefree_of_dvd hq_dvd, NeZero.pos q, hq_le_x, hq_totient_ge,
    fun a ha ↦ psiMod_lower_of_bounds (NeZero.pos q) ha hq_le_x hx32 hC_pnt_pos hc_pnt_pos hPNT
      (((le_max_left _ _).trans hU₂).trans hlog2x_ge)
      (fun χ hχ ↦ htw_step hx16 ((le_max_right _ _).trans hU₂) (by omega : 1 ≤ Q) hq_le_Q
        hq_exp ((Nat.ceil_lt_add_one (by positivity)).le.trans <| by
          have := Real.one_le_exp (by positivity : 0 ≤ (c₀ / 8) * Real.sqrt (Real.log (2 * x)))
          linarith only [this]) hχ (fun s hs ↦ hLP_Q q hq_le_Q hq_notdvd χ hχ s hs))⟩

end Papers.arxiv_2409_13368

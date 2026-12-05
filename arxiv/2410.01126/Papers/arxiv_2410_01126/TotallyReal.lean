module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Knapp, Chi Hoi Yip, "Upper Bounds on
   Polynomial Root Separation", arXiv:2410.01126, https://arxiv.org/abs/2410.01126, DOI:
   https://doi.org/10.1017/S0004972724001199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_01126.Defs

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Totally Real Polynomial Root Separation Bounds

Formalization of the totally real root separation bounds in `arXiv:2410.01126v1` (Knapp and
Yip, *Upper Bounds on Polynomial Root Separation*): Lemma 3.4, Wendel's Gamma inequality, the
explicit `6.33 / n` bound, the asymptotic `C_real n / n` bound (`C_real n → 2 * e`), and the
sharp arithmetic-progression family `totallyRealSharpPoly`.

## Main declarations

* `centralBinom_le_pow_div_sqrt`, `binom_middle_le` (`\label{lem:binom}`), `wendel_gamma_half`
* `C_real`, `C_real_def`, `tendsto_C_real`
* `totallyRealSeparation_explicit_asymp`, `totallyRealSeparation_explicit_asymp_of_all_roots_real`
* `totallyRealSeparation_const`, `totallyRealSeparation_const_of_all_roots_real`
* `totallyRealSharpPoly`, `totallyRealSharpPoly_def`, `totallyRealSharpPoly_odd_eq`,
  `totallyRealSharpPoly_even_eq`, `totallyRealSeparation_asymp_sharp`
* `eq_mOfGLowerBound_counterexample` (erratum counterexample to `\label{eq:mOfGLowerBound}`)

## Formalization notes

* Section 3, line 269 (`\label{eq:mOfGLowerBound}` in `arXiv:2410.01126v1`) asserts that in the
  opposite-sign case with `β ≤ 0` and `|β| ≤ r / 2`,
  `∏_{i=1}^T |β + r i| * ∏_{j=1}^S |β - r j| ≥ r^(n-1) ∏_{i=1}^T (i-1/2) ∏_{j=1}^S (j+1/2)`.
  This fails when `β = 0` and `T < S` (e.g. `(x-2)x(x+2)(x+4)(x+6)(x+8)` has `n=6`, `r=2`,
  `β=0`, `T=1`, `S=4`, `M(g)=768 < 945`); see `eq_mOfGLowerBound_counterexample`. Replacing
  `(T, S)` by `(max T S, min T S)` repairs the inequality via `(k-|β|/r)(k+|β|/r) ≥ k^2-1/4`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2410_01126

/-! ### Central binomial limit, Lemma 3.4, and Wendel's Gamma inequality -/

private lemma tendsto_exp_inv_add (c : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.exp (1 / (12 * (k : ℝ) + c))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ ↦ 1 / (12 * (k : ℝ) + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0

private lemma centralBinomHalf_eq_factorial (m : ℕ) :
    Real.centralBinomHalf m = ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega, mul_assoc, ← sq] at h
  have hcho : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    exact_mod_cast h
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]; exact hcho

private lemma tendsto_centralBinomHalf_sq_mul_add (c : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.centralBinomHalf m ^ 2 * ((m : ℝ) + c))
      atTop (𝓝 (1 / Real.pi)) := by
  let s : ℕ → ℝ := fun k ↦
    (k.factorial : ℝ) / (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k)
  have hs : Tendsto s atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_exp_inv_add 1)
      (tendsto_exp_inv_add 0) ?_ ?_ <;>
      refine (eventually_ge_atTop 1).mono fun k hk ↦ ?_ <;>
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    · exact ((lt_div_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact Real.stirling_robbins_lt_factorial hk)).le
    · exact ((div_lt_iff₀ (by positivity)).mpr
        (by rw [add_zero, mul_comm]; exact Real.factorial_lt_stirling_robbins hk)).le
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩
  have hlim : Tendsto (fun m : ℕ ↦ (1 / Real.pi) * (s (2 * m) / s m ^ 2) ^ 2)
      atTop (𝓝 (1 / Real.pi)) := by
    simpa using tendsto_const_nhds.mul (((hs.comp h2m).div (hs.pow 2) (by norm_num)).pow 2)
  have hsq : Tendsto (fun m : ℕ ↦ Real.centralBinomHalf m ^ 2 * (m : ℝ))
      atTop (𝓝 (1 / Real.pi)) := by
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only [s]; rw [centralBinomHalf_eq_factorial]; simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; simp only [← pow_mul]
    rw [show (4 : ℝ) ^ (m * 2) = (2 : ℝ) ^ (2 * m * 2) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m * 2) = 2 * m * 2 by ring],
      show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring, show m * 2 = 2 * m by ring, mul_pow]
    field_simp [(Real.exp_pos 1).ne']
  have hadd : Tendsto (fun m : ℕ ↦
      Real.centralBinomHalf m ^ 2 * (m : ℝ) + c * Real.centralBinomHalf m ^ 2)
      atTop (𝓝 (1 / Real.pi)) := by
    simpa using hsq.add ((Real.tendsto_centralBinomHalf_atTop.pow 2).const_mul c)
  exact hadd.congr fun m ↦ by ring

/-- Sharp central binomial upper bound: for all `ℓ : ℕ`,
`(2 * ℓ).choose ℓ ≤ 2 ^ (2 * ℓ) / √(π * (ℓ + 1 / 4))`. -/
theorem centralBinom_le_pow_div_sqrt (ℓ : ℕ) :
    (Nat.choose (2 * ℓ) ℓ : ℝ) ≤
      (2 : ℝ) ^ (2 * ℓ) / Real.sqrt (Real.pi * ((ℓ : ℝ) + 1 / 4)) := by
  let a : ℕ → ℝ := fun m ↦ Real.centralBinomHalf m ^ 2 * ((m : ℝ) + 1 / 4)
  have hmono : Monotone a := (strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [a]; rw [Real.centralBinomHalf_succ]
    have hpos : 0 < Real.centralBinomHalf m ^ 2 := sq_pos_of_pos (Real.centralBinomHalf_pos m)
    have hlt : (m : ℝ) + 1 / 4 <
        ((2 * (m : ℝ) + 1) / (2 * (m + 1 : ℝ))) ^ 2 * (((m + 1 : ℕ) : ℝ) + 1 / 4) := by
      push_cast; rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; nlinarith
    nlinarith).monotone
  have ha_le : a ℓ * Real.pi ≤ 1 := (le_div_iff₀ Real.pi_pos).mp (ge_of_tendsto
    (tendsto_centralBinomHalf_sq_mul_add (1 / 4))
    ((eventually_ge_atTop ℓ).mono fun _ hm ↦ hmono hm))
  have hsq : Real.centralBinomHalf ℓ ^ 2 ≤ (1 / Real.sqrt (Real.pi * ((ℓ : ℝ) + 1 / 4))) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
    dsimp [a] at ha_le; linarith
  have hc_le := (sq_le_sq₀ (Real.centralBinomHalf_pos ℓ).le (by positivity)).mp hsq
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
    show (4 : ℝ) ^ ℓ = (2 : ℝ) ^ (2 * ℓ) by rw [pow_mul]; norm_num,
    div_le_iff₀ (by positivity)] at hc_le
  simpa [div_eq_mul_inv, mul_comm] using hc_le

/-- Middle binomial coefficient bound (`\label{lem:binom}`): for `n ≥ 1`,
`n.choose (n / 2) ≤ 2 ^ (n + 1) / √(π * (2 * n + 1))`. -/
theorem binom_middle_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.choose n (n / 2) : ℝ) ≤
      (2 : ℝ) ^ (n + 1) / Real.sqrt (Real.pi * (2 * (n : ℝ) + 1)) := by
  have hsqrt : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.pi * (x + 1 / 4)) =
      Real.sqrt (Real.pi * (4 * x + 1)) / 2 := fun x hx ↦ by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) / 2 = k by omega]
    have h := centralBinom_le_pow_div_sqrt k
    rw [hsqrt k (Nat.cast_nonneg k), div_div_eq_mul_div, mul_comm _ (2 : ℝ), ← pow_succ'] at h
    simpa [show 4 * (k : ℝ) + 1 = 2 * ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring] using h
  · rw [show (2 * k + 1) / 2 = k by omega]
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega, Nat.factorial_succ] at h1
    rw [show 2 * k - k = k by omega] at h2
    have hcho : ((2 * k + 1).choose k : ℝ) =
        ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * ((2 * k).choose k : ℝ) := by
      have hc : (2 * k + 1).choose k * (k + 1) * (k.factorial * k.factorial) =
          (2 * k + 1) * (2 * k).choose k * (k.factorial * k.factorial) := by
        calc _ = (2 * k + 1).choose k * k.factorial * ((k + 1) * k.factorial) := by ring
          _ = (2 * k + 1) * (2 * k).factorial := by rw [h1, Nat.factorial_succ]
          _ = _ := by rw [← h2]; ring
      have hcR := congr_arg (Nat.cast : ℕ → ℝ)
        (mul_right_cancel₀ (mul_ne_zero k.factorial_ne_zero k.factorial_ne_zero) hc)
      push_cast at hcR ⊢; field_simp; linarith
    have hk_bound : ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) *
        ((2 : ℝ) ^ (2 * k) / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 4))) ≤
        (2 : ℝ) ^ (2 * k + 1 + 1) / Real.sqrt (Real.pi * (2 * ((2 * k + 1 : ℕ) : ℝ) + 1)) := by
      rw [hsqrt k (Nat.cast_nonneg k)]; push_cast
      rw [show (2 : ℝ) ^ (2 * k + 1 + 1) = 4 * (2 : ℝ) ^ (2 * k) by rw [pow_succ, pow_succ]; ring,
        div_div_eq_mul_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : (2 * (k : ℝ) + 1) * Real.sqrt (Real.pi * (2 * (2 * (k : ℝ) + 1) + 1)) ≤
          2 * ((k : ℝ) + 1) * Real.sqrt (Real.pi * (4 * (k : ℝ) + 1)) := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have := mul_le_mul_of_nonneg_left (show (2 * (k : ℝ) + 1) ^ 2 *
          (2 * (2 * (k : ℝ) + 1) + 1) ≤ (2 * ((k : ℝ) + 1)) ^ 2 * (4 * (k : ℝ) + 1) by nlinarith)
          Real.pi_pos.le
        linarith
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) * 2 by positivity]
    rw [hcho]
    exact (mul_le_mul_of_nonneg_left (centralBinom_le_pow_div_sqrt k) (by positivity)).trans
      hk_bound

/-- **Wendel's Gamma inequality** at half-integers: `m! / √(m + 1 / 2) < Γ(m + 1 / 2)`. -/
theorem wendel_gamma_half (m : ℕ) :
    (m.factorial : ℝ) / Real.sqrt ((m : ℝ) + 1 / 2) < Real.Gamma ((m : ℝ) + 1 / 2) := by
  have hGamma : Real.Gamma ((m : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * Real.centralBinomHalf m * (m.factorial : ℝ) := by
    rw [Real.Gamma_nat_add_half_eq_factorial, centralBinomHalf_eq_factorial]
    field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  let b : ℕ → ℝ := fun k ↦ Real.centralBinomHalf k ^ 2 * ((k : ℝ) + 1 / 2)
  have hanti : StrictAnti b := strictAnti_nat_of_succ_lt fun k ↦ by
    dsimp [b]; rw [Real.centralBinomHalf_succ]
    have hpos : 0 < Real.centralBinomHalf k ^ 2 := sq_pos_of_pos (Real.centralBinomHalf_pos k)
    have hlt : ((2 * (k : ℝ) + 1) / (2 * (k + 1 : ℝ))) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1 / 2) <
        (k : ℝ) + 1 / 2 := by
      push_cast; rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hb_gt : 1 / Real.pi < b m := (le_of_tendsto (tendsto_centralBinomHalf_sq_mul_add (1 / 2))
    ((eventually_ge_atTop (m + 1)).mono fun _ hk ↦ hanti.antitone hk)).trans_lt
    (hanti (Nat.lt_succ_self m))
  have hsq : (1 / Real.sqrt ((m : ℝ) + 1 / 2)) ^ 2 <
      (Real.sqrt Real.pi * Real.centralBinomHalf m) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le,
      div_lt_iff₀ (by positivity)]
    dsimp [b] at hb_gt; rw [div_lt_iff₀ Real.pi_pos] at hb_gt; linarith
  have hlt := (sq_lt_sq₀ (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.centralBinomHalf_pos m).le)).mp hsq
  have hm_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [hGamma]
  calc (m.factorial : ℝ) / Real.sqrt ((m : ℝ) + 1 / 2)
      = (1 / Real.sqrt ((m : ℝ) + 1 / 2)) * m.factorial := by ring
    _ < Real.sqrt Real.pi * Real.centralBinomHalf m * m.factorial :=
        mul_lt_mul_of_pos_right hlt hm_pos


/-! ### Arithmetic-progression polynomials, root separation, and Mahler measure -/

private lemma separable_prod_X_sub_C {ι : Type*} (s : Finset ι) {u : ι → ℂ}
    (hinj : Set.InjOn u s) : (∏ i ∈ s, (X - C (u i))).Separable := by
  classical
  induction s using Finset.induction with
  | empty => simp [separable_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact separable_X_sub_C.mul (ih (hinj.mono (Finset.subset_insert a s)))
      (IsCoprime.prod_right fun i hi ↦ isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (u a - u i)
        (sub_ne_zero.mpr fun h ↦ ha (hinj (mem_insert_self a s) (mem_insert_of_mem hi) h ▸ hi))))

private lemma mahlerMeasure_prod_X_sub_C {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    mahlerMeasure (∏ i ∈ s, (X - C (u i))) = ∏ i ∈ s, max 1 ‖u i‖ := by
  classical
  rw [mahlerMeasure_def]
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, mahlerMeasure_X_sub_C, ih]

private def arithPolyR (a r : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range n, (X - C (a + (k : ℝ) * r))

private lemma arithPolyR_monic (a r : ℝ) (n : ℕ) : (arithPolyR a r n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

private lemma arithPolyR_natDegree (a r : ℝ) (n : ℕ) : (arithPolyR a r n).natDegree = n := by
  rw [arithPolyR, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma arithPolyR_map (a r : ℝ) (n : ℕ) :
    (arithPolyR a r n).map (algebraMap ℝ ℂ) =
      ∏ k ∈ Finset.range n, (X - C ((a + (k : ℝ) * r : ℝ) : ℂ)) := by
  simp [arithPolyR, Polynomial.map_prod]

private lemma arithPolyR_separable (a : ℝ) {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (arithPolyR a r n).Separable := by
  refine (separable_map (algebraMap ℝ ℂ)).mp (arithPolyR_map a r n ▸ separable_prod_X_sub_C _
    fun i _ j _ hij ↦ ?_)
  exact Nat.cast_injective (mul_right_cancel₀ hr (add_left_cancel (by exact_mod_cast hij)))

private lemma arithPolyR_isRoot_complex_iff (a r : ℝ) (n : ℕ) (z : ℂ) :
    ((arithPolyR a r n).map (algebraMap ℝ ℂ)).IsRoot z ↔
      ∃ k ∈ Finset.range n, ((a + (k : ℝ) * r : ℝ) : ℂ) = z := by
  rw [arithPolyR_map, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma arithPolyR_hasSignature (a : ℝ) {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    HasSignature (arithPolyR a r n) n 0 := by
  classical
  have hset : (arithPolyR a r n).rootSet ℝ =
      (Finset.range n).image (fun k : ℕ ↦ a + (k : ℝ) * r) := by
    ext x; rw [mem_rootSet_of_ne (arithPolyR_monic a r n).ne_zero, aeval_def,
      Algebra.algebraMap_self, eval₂_id, arithPolyR, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  have him : {z ∈ ((arithPolyR a r n).map (algebraMap ℝ ℂ)).rootSet ℂ | 0 < z.im} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, mem_rootSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz him; obtain ⟨k, -, rfl⟩ := (arithPolyR_isRoot_complex_iff a r n z).mp hz.2; simp at him
  rw [hasSignature_iff]
  refine ⟨(arithPolyR_monic a r n).ne_zero, ?_, by rw [him, Set.ncard_empty]⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn
    (fun i _ j _ hij ↦ Nat.cast_injective (mul_right_cancel₀ hr (add_left_cancel hij))),
    Finset.card_range]

private lemma arithPolyR_sep (a : ℝ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    sep ((arithPolyR a r n).map (algebraMap ℝ ℂ)) = r := by
  rw [sep_def]; set fC := (arithPolyR a r n).map (algebraMap ℝ ℂ)
  have hfC_ne : fC ≠ 0 := ((arithPolyR_monic a r n).map (algebraMap ℝ ℂ)).ne_zero
  have hr0 : fC.IsRoot (a : ℂ) :=
    (arithPolyR_isRoot_complex_iff a r n _).mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hr1 : fC.IsRoot ((a + r : ℝ) : ℂ) :=
    (arithPolyR_isRoot_complex_iff a r n _).mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  have hcard2 : 2 ≤ (fC.rootSet ℂ).ncard := by
    have hcard := Polynomial.card_rootSet_eq_natDegree
      ((arithPolyR_separable a hr.ne' n).map (f := algebraMap ℝ ℂ))
      (IsAlgClosed.splits (fC.map (algebraMap ℂ ℂ)))
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, arithPolyR_natDegree] at hcard
    change (fC.rootSet ℂ).ncard = n at hcard; omega
  refine le_antisymm ?_ ?_
  · calc fC.rootSeparation ≤ ‖(a : ℂ) - ((a + r : ℝ) : ℂ)‖ :=
          rootSeparation_le_norm_sub hfC_ne hr0 hr1 fun h ↦ by
            have := congrArg Complex.re h; simp at this; linarith
      _ = r := by rw [show (a : ℂ) - ((a + r : ℝ) : ℂ) = ((-r : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
  · rw [le_rootSeparation_iff hcard2]; intro α β hα hβ hne
    obtain ⟨i, -, rfl⟩ := (arithPolyR_isRoot_complex_iff a r n α).mp hα
    obtain ⟨j, -, rfl⟩ := (arithPolyR_isRoot_complex_iff a r n β).mp hβ
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    rw [show ((a + (i : ℝ) * r : ℝ) : ℂ) - ((a + (j : ℝ) * r : ℝ) : ℂ) =
        ((((i : ℝ) - j) * r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - j| :=
        Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_injective.ne hij))
      exact_mod_cast this
    nlinarith

private lemma arithPolyR_mahlerMeasure (a r : ℝ) (n : ℕ) :
    mahlerMeasure ((arithPolyR a r n).map (algebraMap ℝ ℂ)) =
      ∏ k ∈ Finset.range n, max 1 |a + (k : ℝ) * r| := by
  rw [arithPolyR_map, mahlerMeasure_prod_X_sub_C]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]

private lemma arithPolyR_mahlerMeasure_split (β r : ℝ) (S₀ T₀ : ℕ) :
    mahlerMeasure ((arithPolyR (β - (S₀ : ℝ) * r) r (S₀ + T₀ + 1)).map (algebraMap ℝ ℂ)) =
      (∏ i ∈ Finset.Icc 1 T₀, max 1 |β + (i : ℝ) * r|) * max 1 |β| *
        (∏ j ∈ Finset.Icc 1 S₀, max 1 |β - (j : ℝ) * r|) := by
  rw [arithPolyR_mahlerMeasure, show Finset.range (S₀ + T₀ + 1) =
      Finset.range S₀ ∪ {S₀} ∪ Finset.Ico (S₀ + 1) (S₀ + T₀ + 1) by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
        omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega),
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega),
    Finset.prod_singleton]
  have hL : ∏ k ∈ Finset.range S₀, max 1 |β - (S₀ : ℝ) * r + (k : ℝ) * r| =
      ∏ j ∈ Finset.Icc 1 S₀, max 1 |β - (j : ℝ) * r| :=
    Finset.prod_bij (fun k _ ↦ S₀ - k) (fun _ hk ↦ by simp at hk ⊢; omega)
      (fun _ h1 _ h2 _ ↦ by simp at h1 h2; omega)
      (fun j hj ↦ ⟨S₀ - j, by simp at hj ⊢; omega, by simp at hj; omega⟩)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; congr 2; rw [Nat.cast_sub hk.le]; ring)
  have hR : ∏ k ∈ Finset.Ico (S₀ + 1) (S₀ + T₀ + 1), max 1 |β - (S₀ : ℝ) * r + (k : ℝ) * r| =
      ∏ i ∈ Finset.Icc 1 T₀, max 1 |β + (i : ℝ) * r| :=
    Finset.prod_bij (fun k _ ↦ k - S₀) (fun _ hk ↦ by simp at hk ⊢; omega)
      (fun _ h1 _ h2 _ ↦ by simp at h1 h2; omega)
      (fun i hi ↦ ⟨S₀ + i, by simp at hi ⊢; omega, by simp at hi; omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; congr 2; rw [Nat.cast_sub (by omega)]; ring)
  rw [hL, hR, show β - (S₀ : ℝ) * r + (S₀ : ℝ) * r = β by ring]; ring

/-! ### Proposition 3.1: totally real root separation bounds -/

private lemma abs_shift_right_le {α z d : ℝ} (hmin : |α| ≤ |z|) (hlt : α < z) (hd : 0 ≤ d)
    (hle : α + d ≤ z) : |α + d| ≤ |z| := by
  rcases le_or_gt 0 α with hα | hα
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hle
  · have hz : 0 ≤ z := by
      by_contra h; rw [abs_of_neg hα, abs_of_neg (not_le.mp h)] at hmin; linarith
    rw [abs_of_neg hα, abs_of_nonneg hz] at hmin
    rw [abs_of_nonneg hz]; exact abs_le.mpr ⟨by linarith, hle⟩

private lemma abs_shift_left_le {α z d : ℝ} (hmin : |α| ≤ |z|) (hlt : z < α) (hd : 0 ≤ d)
    (hle : z ≤ α - d) : |α - d| ≤ |z| := by
  have h := abs_shift_right_le (α := -α) (z := -z) (d := d)
    (by simpa [abs_neg] using hmin) (by linarith) hd (by linarith)
  rwa [show -α + d = -(α - d) by ring, abs_neg, abs_neg] at h

private lemma hasSignature_natDegree_zero_of_all_roots_real {f : ℝ[X]} (hf : f ≠ 0)
    (hsep : f.Separable) (hreal : ∀ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, z.im = 0) :
    HasSignature f f.natDegree 0 := by
  classical
  set fC := f.map (algebraMap ℝ ℂ); have hfC : fC ≠ 0 := map_ne_zero hf
  have hcard_C : (fC.rootSet ℂ).ncard = f.natDegree := by
    have hcard := Polynomial.card_rootSet_eq_natDegree (hsep.map (f := algebraMap ℝ ℂ))
      (IsAlgClosed.splits (fC.map (algebraMap ℂ ℂ)))
    rwa [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq] at hcard
  have hZ_eq : fC.rootSet ℂ = Complex.ofReal '' f.rootSet ℝ := by
    ext z; simp only [fC, mem_rootSet_of_ne hfC, mem_rootSet_of_ne hf, Set.mem_image]
    refine ⟨fun hz ↦ ⟨z.re, ?_, Complex.ext rfl (hreal z ((mem_rootSet_of_ne hfC).mpr hz)).symm⟩,
      ?_⟩
    · have him : z.im = 0 := hreal z ((mem_rootSet_of_ne hfC).mpr hz)
      have hz' : fC.IsRoot (z.re : ℂ) := by
        simpa [fC, IsRoot, eval_map, aeval_def,
          show (z.re : ℂ) = z from Complex.ext rfl him.symm] using hz
      simpa [IsRoot, aeval_def] using (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective).mp hz'
    · rintro ⟨x, hx, rfl⟩
      simpa [IsRoot, eval_map, aeval_def] using
        (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective).mpr (by simpa [IsRoot, aeval_def]
          using hx)
  have hpos_empty : {z ∈ fC.rootSet ℂ | 0 < z.im} = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz ↦ by linarith [hreal z hz.1, hz.2]
  rw [hasSignature_iff]
  exact ⟨hf, by rw [← hcard_C, hZ_eq, Set.ncard_image_of_injective _ Complex.ofReal_injective],
    by rw [hpos_empty, Set.ncard_empty]⟩

private lemma mahlerMeasure_ge_arithPoly_of_totallyReal {f : ℝ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 2 ≤ f.natDegree) (hsig : HasSignature f f.natDegree 0) :
    ∃ (α : ℝ) (s t : ℕ), s + t + 1 = f.natDegree ∧
      mahlerMeasure ((arithPolyR (α - (s : ℝ) * sep (f.map (algebraMap ℝ ℂ)))
        (sep (f.map (algebraMap ℝ ℂ))) f.natDegree).map (algebraMap ℝ ℂ)) ≤
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) := by
  classical
  rw [hasSignature_iff] at hsig
  set n := f.natDegree; set fC := f.map (algebraMap ℝ ℂ); set r := sep fC
  have hr_pos : 0 < r := by
    rw [show r = fC.rootSeparation from sep_def fC]
    exact hsep.map.rootSeparation_pos
      (by rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hn)
  have hfin : (f.rootSet ℝ).Finite := (f.rootSet ℝ).toFinite
  let S : Finset ℝ := hfin.toFinset
  have hcard : S.card = n := by
    rw [← Set.ncard_coe_finset S, show (S : Set ℝ) = f.rootSet ℝ from hfin.coe_toFinset]
    exact hsig.2.1
  let e : Fin n ≃o S := S.orderIsoOfFin hcard
  let ρ : Fin n → ℝ := fun i ↦ (e i : ℝ)
  have hρ_mono : StrictMono ρ := fun _ _ hij ↦ e.strictMono hij
  have hρ_rootC : ∀ i : Fin n, fC.IsRoot (ρ i : ℂ) := fun i ↦
    (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective).mpr
      (mem_rootSet.mp (hfin.mem_toFinset.mp (e i).2)).2
  have hfC_prod : fC = ∏ i : Fin n, (X - C (ρ i : ℂ)) :=
    eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
      (hf.map (algebraMap ℝ ℂ))
      (Fintype.prod_dvd_of_coprime (fun i j hij ↦ isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ (sub_ne_zero.mpr (Complex.ofReal_injective.ne fun h ↦
          hij (hρ_mono.injective h))))) fun i ↦ dvd_iff_isRoot.mpr (hρ_rootC i))
      (by rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
            natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; simp [n])
  have hM_fC : mahlerMeasure fC = ∏ i : Fin n, max 1 |ρ i| := by
    rw [hfC_prod, mahlerMeasure_prod_X_sub_C]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  have hstep_d : ∀ (d : ℕ) (a b : Fin n), (b : ℕ) = (a : ℕ) + d → (d : ℝ) * r ≤ ρ b - ρ a := by
    intro d; induction d with
    | zero => intro a b h; have : a = b := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      intro a b h; let c : Fin n := ⟨(a : ℕ) + d, by omega⟩
      have h1 := ih a c rfl
      have hcb : c < b := Fin.mk_lt_mk.mpr (by omega)
      have h2 := rootSeparation_le_norm_sub (hf.map (algebraMap ℝ ℂ)).ne_zero (hρ_rootC b)
        (hρ_rootC c) (Complex.ofReal_injective.ne (hρ_mono hcb).ne')
      rw [← sep_def, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (hρ_mono hcb))] at h2
      push_cast; linarith
  obtain ⟨k₀, -, hk₀_min⟩ := Finset.univ.exists_min_image (fun k : Fin n ↦ |ρ k|)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set α := ρ k₀; set s := (k₀ : ℕ); set t := n - 1 - (k₀ : ℕ)
  refine ⟨α, s, t, by omega, ?_⟩
  rw [arithPolyR_mahlerMeasure, hM_fC, ← Fin.prod_univ_eq_prod_range
    (fun k : ℕ ↦ max 1 |(α - (s : ℝ) * r) + (k : ℝ) * r|) n]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ max_le_max le_rfl ?_
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · have hle := hstep_d ((k₀ : ℕ) - (k : ℕ)) k k₀ (by omega)
    rw [show α - (s : ℝ) * r + (k : ℝ) * r = α - (((k₀ : ℕ) - (k : ℕ) : ℕ) : ℝ) * r by
      rw [Nat.cast_sub hlt.le]; dsimp [s]; ring]
    exact abs_shift_left_le (hk₀_min k (mem_univ k)) (hρ_mono hlt) (by positivity) (by linarith)
  · simp [α, s]
  · have hle := hstep_d ((k : ℕ) - (k₀ : ℕ)) k₀ k (by omega)
    rw [show α - (s : ℝ) * r + (k : ℝ) * r = α + (((k : ℕ) - (k₀ : ℕ) : ℕ) : ℝ) * r by
      rw [Nat.cast_sub hgt.le]; dsimp [s]; ring]
    exact abs_shift_right_le (hk₀_min k (mem_univ k)) (hρ_mono hgt) (by positivity) (by linarith)

private lemma same_sign_arithPoly_mahler_ge {a r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (hsgn : (∀ k < n, 0 ≤ a + (k : ℝ) * r) ∨ (∀ k < n, a + (k : ℝ) * r ≤ 0)) :
    ((n - 1).factorial : ℝ) * r ^ (n - 1) ≤
      mahlerMeasure ((arithPolyR a r n).map (algebraMap ℝ ℂ)) := by
  rw [arithPolyR_mahlerMeasure]
  have hfac_m : ∀ m : ℕ, ∏ k ∈ Finset.range (m + 1), (if k = 0 then (1 : ℝ) else (k : ℝ) * r) =
      (m.factorial : ℝ) * r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        Nat.factorial_succ, pow_succ]; push_cast; ring
  have hfac_id : ∏ k ∈ Finset.range n, (if k = 0 then (1 : ℝ) else (k : ℝ) * r) =
      ((n - 1).factorial : ℝ) * r ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hfac_m m
  rcases hsgn with hpos | hneg
  · have ha0 : 0 ≤ a := by simpa using hpos 0 hn
    rw [← hfac_id]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> positivity) fun k hk ↦ ?_
    split_ifs with hk0
    · exact le_max_left 1 _
    · refine le_trans ?_ (le_max_right 1 _)
      rw [abs_of_nonneg (hpos k (mem_range.mp hk))]; linarith
  · have halast : a + ((n - 1 : ℕ) : ℝ) * r ≤ 0 := hneg (n - 1) (by omega)
    have hrew : ∏ k ∈ Finset.range n,
          (if k = n - 1 then (1 : ℝ) else ((n - 1 - k : ℕ) : ℝ) * r) =
        ((n - 1).factorial : ℝ) * r ^ (n - 1) :=
      (Finset.prod_congr rfl fun k hk ↦ by
        have hk_lt : k < n := mem_range.mp hk; split_ifs <;> first | rfl | omega).trans
        ((Finset.prod_range_reflect (fun k ↦ if k = 0 then (1 : ℝ) else (k : ℝ) * r) n).trans
          hfac_id)
    rw [← hrew]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> positivity) fun k hk ↦ ?_
    have hk_lt : k < n := mem_range.mp hk
    split_ifs with hkl
    · exact le_max_left 1 _
    · refine le_trans ?_ (le_max_right 1 _)
      rw [abs_of_nonpos (hneg k hk_lt), Nat.cast_sub (by omega)]; linarith

private lemma factorial_pred_gt_pow {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ (n - 1) < ((n - 1).factorial : ℝ) := by
  have hm : 1 ≤ n - 1 := by omega
  have hm_ge3 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
  have hsqrt_gt : Real.exp 1 < Real.sqrt (2 * Real.pi * ((n - 1 : ℕ) : ℝ)) :=
    lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
      (Real.lt_sqrt_of_sq_lt (by nlinarith [Real.pi_gt_three, hm_ge3]))
  have hratio : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) < Real.exp 1 := by
    have h1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [← this]; field_simp [hm_pos.ne']
    have h2 := pow_lt_pow_left₀ (show 1 + 1 / ((n - 1 : ℕ) : ℝ) <
      Real.exp (1 / ((n - 1 : ℕ) : ℝ)) by
        linarith [Real.add_one_lt_exp (show (1 / ((n - 1 : ℕ) : ℝ)) ≠ 0 by positivity)])
      (by positivity) (by omega : n - 1 ≠ 0)
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne', ← h1] at h2
  rw [show ((n : ℝ) / Real.exp 1) ^ (n - 1) =
    ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * (((n - 1 : ℕ) : ℝ) / Real.exp 1) ^ (n - 1) by
      rw [← mul_pow]; congr 1; field_simp [hm_pos.ne']]
  exact lt_trans (lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (lt_trans hratio hsqrt_gt) (by positivity))
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
    (Real.stirling_robbins_lt_factorial hm)

private lemma prod_half_le_shift (A B : ℕ) (hAB : A ≤ B) {x : ℝ} (hx0 : 0 ≤ x)
    (hx12 : x ≤ 1 / 2) :
    (∏ i ∈ Finset.Icc 1 B, ((i : ℝ) - 1 / 2)) * (∏ j ∈ Finset.Icc 1 A, ((j : ℝ) + 1 / 2)) ≤
        (∏ i ∈ Finset.Icc 1 B, ((i : ℝ) - x)) * (∏ j ∈ Finset.Icc 1 A, ((j : ℝ) + x)) ∧
      (∏ i ∈ Finset.Icc 1 B, ((i : ℝ) - 1 / 2)) * (∏ j ∈ Finset.Icc 1 A, ((j : ℝ) + 1 / 2)) ≤
        (∏ i ∈ Finset.Icc 1 A, ((i : ℝ) - x)) * (∏ j ∈ Finset.Icc 1 B, ((j : ℝ) + x)) := by
  have hsplit : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Icc (A + 1) B := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) B) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hge1 : ∀ k a b : ℕ, k ∈ Finset.Icc a b → 1 ≤ a → (1 : ℝ) ≤ k := fun k _ _ hk ha ↦ by
    exact_mod_cast le_trans ha (Finset.mem_Icc.mp hk).1
  have hp1 : (∏ k ∈ Finset.Icc 1 A, ((k : ℝ) - 1 / 2)) *
        (∏ k ∈ Finset.Icc 1 A, ((k : ℝ) + 1 / 2)) ≤
      (∏ k ∈ Finset.Icc 1 A, ((k : ℝ) - x)) * (∏ k ∈ Finset.Icc 1 A, ((k : ℝ) + x)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun k hk ↦ by have := hge1 k 1 A hk le_rfl; nlinarith)
      fun k _ ↦ by nlinarith [(sq_le_sq₀ hx0 (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hx12]
  have hp2a : ∏ i ∈ Finset.Icc (A + 1) B, ((i : ℝ) - 1 / 2) ≤
      ∏ i ∈ Finset.Icc (A + 1) B, ((i : ℝ) - x) :=
    Finset.prod_le_prod₀ (fun i hi ↦ by have := hge1 i (A + 1) B hi (by omega); linarith)
      fun _ _ ↦ by linarith
  have hp2b : ∏ i ∈ Finset.Icc (A + 1) B, ((i : ℝ) - x) ≤
      ∏ j ∈ Finset.Icc (A + 1) B, ((j : ℝ) + x) :=
    Finset.prod_le_prod₀ (fun i hi ↦ by have := hge1 i (A + 1) B hi (by omega); linarith)
      fun _ _ ↦ by linarith
  have hnn1 : 0 ≤ ∏ i ∈ Finset.Icc (A + 1) B, ((i : ℝ) - 1 / 2) :=
    Finset.prod_nonneg fun i hi ↦ by have := hge1 i (A + 1) B hi (by omega); linarith
  have hnn2 : 0 ≤ (∏ k ∈ Finset.Icc 1 A, ((k : ℝ) - x)) *
      (∏ k ∈ Finset.Icc 1 A, ((k : ℝ) + x)) :=
    mul_nonneg (Finset.prod_nonneg fun k hk ↦ by have := hge1 k 1 A hk le_rfl; linarith)
      (Finset.prod_nonneg fun k hk ↦ by have := hge1 k 1 A hk le_rfl; linarith)
  simp only [hsplit, Finset.prod_union hdisj]
  exact ⟨by have := mul_le_mul hp1 hp2a hnn1 hnn2; linarith,
    by have := mul_le_mul hp1 (hp2a.trans hp2b) hnn1 hnn2; linarith⟩

private lemma opposite_sign_arithPoly_mahler_ge {a r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hopp : ¬ ((∀ k < n, 0 ≤ a + (k : ℝ) * r) ∨ (∀ k < n, a + (k : ℝ) * r ≤ 0))) :
    ∃ S T : ℕ, S + T + 1 = n ∧
      r ^ (n - 1) * (∏ i ∈ Finset.Icc 1 T, ((i : ℝ) - 1 / 2)) *
          (∏ j ∈ Finset.Icc 1 S, ((j : ℝ) + 1 / 2)) ≤
        mahlerMeasure ((arithPolyR a r n).map (algebraMap ℝ ℂ)) := by
  let γ : Fin n → ℝ := fun k ↦ a + (k : ℝ) * r
  have hγ_mono : StrictMono γ := fun i j hij ↦ by
    dsimp [γ]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith
  obtain ⟨kb, -, hkb_min⟩ := Finset.univ.exists_min_image (fun k : Fin n ↦ |γ k|)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set β := γ kb
  have hex_neg : ∃ k₁ : Fin n, γ k₁ < 0 := by
    by_contra h; push Not at h; exact hopp (Or.inl fun k hk ↦ h ⟨k, hk⟩)
  have hex_pos : ∃ k₂ : Fin n, 0 < γ k₂ := by
    by_contra h; push Not at h; exact hopp (Or.inr fun k hk ↦ h ⟨k, hk⟩)
  have hβ_bound : |β| ≤ r / 2 := by
    by_contra hgt; rw [not_le] at hgt
    have hβ0 : β ≠ 0 := fun h ↦ by rw [h, abs_zero] at hgt; linarith
    rcases lt_or_gt_of_ne hβ0 with hβ | hβ
    · obtain ⟨k₂, hk₂⟩ := hex_pos
      have hlt : kb < k₂ := by by_contra hle; linarith [hγ_mono.monotone (not_lt.mp hle)]
      have hsucc : (kb : ℕ) + 1 < n := by have := Fin.lt_def.mp hlt; have := k₂.isLt; omega
      have hmin := hkb_min ⟨(kb : ℕ) + 1, hsucc⟩ (Finset.mem_univ _)
      have hval : γ ⟨(kb : ℕ) + 1, hsucc⟩ = β + r := by dsimp [β, γ]; push_cast; ring
      rw [abs_of_neg hβ] at hgt; rw [hval, abs_of_neg hβ] at hmin
      have : |β + r| < -β := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
    · obtain ⟨k₁, hk₁⟩ := hex_neg
      have hlt : k₁ < kb := by by_contra hle; linarith [hγ_mono.monotone (not_lt.mp hle)]
      have hmin := hkb_min ⟨(kb : ℕ) - 1, by omega⟩ (Finset.mem_univ _)
      have hval : γ ⟨(kb : ℕ) - 1, by omega⟩ = β - r := by
        dsimp [β, γ]; rw [Nat.cast_sub (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), Nat.cast_one]
        ring
      rw [abs_of_pos hβ] at hgt; rw [hval, abs_of_pos hβ] at hmin
      have : |β - r| < β := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
  set S₀ := (kb : ℕ); set T₀ := n - 1 - (kb : ℕ); let x := |β| / r
  have hx0 : 0 ≤ x := by positivity
  have hx12 : x ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith [hβ_bound])
  have hM_eq : mahlerMeasure ((arithPolyR a r n).map (algebraMap ℝ ℂ)) =
      (∏ i ∈ Finset.Icc 1 T₀, max 1 |β + (i : ℝ) * r|) * max 1 |β| *
        (∏ j ∈ Finset.Icc 1 S₀, max 1 |β - (j : ℝ) * r|) := by
    rw [show a = β - (S₀ : ℝ) * r by dsimp [β, γ, S₀]; ring, show n = S₀ + T₀ + 1 by omega]
    exact arithPolyR_mahlerMeasure_split β r S₀ T₀
  have hβ_div : -(1 / 2 : ℝ) ≤ β / r ∧ β / r ≤ 1 / 2 :=
    ⟨(le_div_iff₀ hr).mpr (by linarith [neg_le_of_abs_le hβ_bound]),
      (div_le_iff₀ hr).mpr (by linarith [le_abs_self β, hβ_bound])⟩
  have hside : ∀ (K : ℕ) (s : ℝ), s = 1 ∨ s = -1 →
      0 ≤ r ^ K * ∏ k ∈ Finset.Icc 1 K, ((k : ℝ) + s * (β / r)) ∧
      r ^ K * ∏ k ∈ Finset.Icc 1 K, ((k : ℝ) + s * (β / r)) ≤
        ∏ k ∈ Finset.Icc 1 K, max 1 |β + s * ((k : ℝ) * r)| := fun K s hs ↦ by
    have hnn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ (k : ℝ) + s * (β / r) := fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      rcases hs with rfl | rfl <;> linarith [hβ_div.1, hβ_div.2]
    refine ⟨mul_nonneg (pow_nonneg hr.le _) (Finset.prod_nonneg hnn), ?_⟩
    rw [show r ^ K = ∏ _k ∈ Finset.Icc 1 K, r by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k hk ↦ mul_nonneg hr.le (hnn k hk)) fun k hk ↦ ?_
    refine le_trans ?_ (le_max_right 1 _)
    have hEq : β + s * ((k : ℝ) * r) = s * (r * ((k : ℝ) + s * (β / r))) := by
      rcases hs with rfl | rfl <;> field_simp [hr.ne'] <;> ring
    rw [hEq, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
      abs_of_nonneg (mul_nonneg hr.le (hnn k hk))]
  have h1 := hside T₀ 1 (Or.inl rfl); have h2 := hside S₀ (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  have hM_ge_raw : r ^ (n - 1) * ((∏ i ∈ Finset.Icc 1 T₀, ((i : ℝ) + β / r)) *
      (∏ j ∈ Finset.Icc 1 S₀, ((j : ℝ) - β / r))) ≤
      mahlerMeasure ((arithPolyR a r n).map (algebraMap ℝ ℂ)) := by
    rw [hM_eq, show r ^ (n - 1) = r ^ T₀ * r ^ S₀ by rw [← pow_add, show T₀ + S₀ = n - 1 by omega]]
    have h3 : (1 : ℝ) ≤ max 1 |β| := le_max_left 1 _
    calc (r ^ T₀ * r ^ S₀) * ((∏ i ∈ Finset.Icc 1 T₀, ((i : ℝ) + β / r)) *
          (∏ j ∈ Finset.Icc 1 S₀, ((j : ℝ) - β / r)))
        = (r ^ T₀ * ∏ i ∈ Finset.Icc 1 T₀, ((i : ℝ) + β / r)) * 1 *
            (r ^ S₀ * ∏ j ∈ Finset.Icc 1 S₀, ((j : ℝ) - β / r)) := by ring
      _ ≤ _ := by have := h1.1; have := h2.1; gcongr; exacts [h1.2, h2.2]
  have hprod : (∏ i ∈ Finset.Icc 1 (max S₀ T₀), ((i : ℝ) - 1 / 2)) *
        (∏ j ∈ Finset.Icc 1 (min S₀ T₀), ((j : ℝ) + 1 / 2)) ≤
      (∏ i ∈ Finset.Icc 1 T₀, ((i : ℝ) + β / r)) *
        (∏ j ∈ Finset.Icc 1 S₀, ((j : ℝ) - β / r)) := by
    rcases le_or_gt β 0 with hβ0 | hβ0
    · rw [show β / r = -x by dsimp [x]; rw [abs_of_nonpos hβ0, neg_div, neg_neg]]
      simp only [← sub_eq_add_neg, sub_neg_eq_add]
      rcases le_or_gt S₀ T₀ with hST | hTS
      · rw [max_eq_right hST, min_eq_left hST]; exact (prod_half_le_shift S₀ T₀ hST hx0 hx12).1
      · rw [max_eq_left hTS.le, min_eq_right hTS.le]
        exact (prod_half_le_shift T₀ S₀ hTS.le hx0 hx12).2
    · rw [show β / r = x by dsimp [x]; rw [abs_of_pos hβ0],
        mul_comm (∏ i ∈ Finset.Icc 1 T₀, ((i : ℝ) + x))]
      rcases le_or_gt T₀ S₀ with hTS | hST
      · rw [max_eq_left hTS, min_eq_right hTS]; exact (prod_half_le_shift T₀ S₀ hTS hx0 hx12).1
      · rw [max_eq_right hST.le, min_eq_left hST.le]
        exact (prod_half_le_shift S₀ T₀ hST.le hx0 hx12).2
  exact ⟨min S₀ T₀, max S₀ T₀, by omega, by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans hM_ge_raw⟩

private lemma half_shifted_prod_gt_robbins {S T n : ℕ} (hn : 4 ≤ n) (hsum : S + T + 1 = n) :
    ((n : ℝ) / (2 * Real.exp 1)) ^ n *
      (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * Real.exp (1 / (12 * (n : ℝ) + 1)) /
        ((n : ℝ) + 1)) <
      (∏ i ∈ Finset.Icc 1 T, ((i : ℝ) - 1 / 2)) * (∏ j ∈ Finset.Icc 1 S, ((j : ℝ) + 1 / 2)) := by
  have hpi := Real.pi_pos
  have h_range : ∀ K : ℕ, ∏ j ∈ Finset.range K, ((1 / 2 : ℝ) + (j : ℝ)) =
      Real.Gamma ((K : ℝ) + 1 / 2) / Real.sqrt Real.pi := fun K ↦ by
    rw [eq_div_iff (Real.sqrt_pos.mpr hpi).ne', ← Real.Gamma_one_half_eq]
    simpa [add_comm] using Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) K
  have hT_prod : ∏ i ∈ Finset.Icc 1 T, ((i : ℝ) - 1 / 2) =
      Real.Gamma ((T : ℝ) + 1 / 2) / Real.sqrt Real.pi :=
    (h_range T).symm ▸ Finset.prod_bij (fun i _ ↦ i - 1)
      (fun _ hi ↦ by simp at hi ⊢; omega) (fun _ h1 _ h2 _ ↦ by simp at h1 h2; omega)
      (fun j hj ↦ ⟨j + 1, by simp at hj ⊢; omega, by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.cast_sub hi.1, Nat.cast_one]; ring)
  have hS_prod : ∏ j ∈ Finset.Icc 1 S, ((j : ℝ) + 1 / 2) =
      2 * Real.Gamma (((S + 1 : ℕ) : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
    rw [mul_div_assoc, ← h_range (S + 1), Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [show ∏ j ∈ Finset.range S, ((1 / 2 : ℝ) + ((j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.Icc 1 S, ((j : ℝ) + 1 / 2) from
      Finset.prod_bij (fun j _ ↦ j + 1) (fun _ hj ↦ by simp at hj ⊢; omega)
        (fun _ _ _ _ heq ↦ by omega) (fun k hk ↦ ⟨k - 1, by simp at hk ⊢; omega, by
          simp at hk; omega⟩) (fun _ _ ↦ by push_cast; ring)]; ring
  have hT_gt : (T.factorial : ℝ) / Real.sqrt (Real.pi * ((T : ℝ) + 1 / 2)) <
      ∏ i ∈ Finset.Icc 1 T, ((i : ℝ) - 1 / 2) := by
    rw [hT_prod, Real.sqrt_mul hpi.le, div_mul_eq_div_div_swap]
    exact div_lt_div_of_pos_right (wendel_gamma_half T) (Real.sqrt_pos.mpr hpi)
  have hS_gt : 2 * ((S + 1).factorial : ℝ) / Real.sqrt (Real.pi * ((S : ℝ) + 3 / 2)) <
      ∏ j ∈ Finset.Icc 1 S, ((j : ℝ) + 1 / 2) := by
    rw [hS_prod, show (S : ℝ) + 3 / 2 = ((S + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      Real.sqrt_mul hpi.le, div_mul_eq_div_div_swap, mul_div_assoc]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (wendel_gamma_half (S + 1)) (by norm_num)) (Real.sqrt_pos.mpr hpi)
  have hcho_pos : (0 : ℝ) < n.choose T := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcho2_pos : (0 : ℝ) < n.choose (n / 2) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hchoR : (T.factorial : ℝ) * ((S + 1).factorial : ℝ) =
      (n.factorial : ℝ) / (n.choose T : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : T ≤ n)
    rw [← show S + 1 = n - T by omega] at h
    exact eq_div_of_mul_eq hcho_pos.ne' (by exact_mod_cast (by linarith :
      T.factorial * (S + 1).factorial * n.choose T = n.factorial))
  have hsqrt_amgm : Real.sqrt (((T : ℝ) + 1 / 2) * ((S : ℝ) + 3 / 2)) ≤ ((n : ℝ) + 1) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsumR : (T : ℝ) + (S : ℝ) + 1 = n := by exact_mod_cast (by omega : T + S + 1 = n)
    nlinarith [sq_nonneg ((T : ℝ) - (S : ℝ) - 1)]
  have hbinom_comb : 4 * (n.factorial : ℝ) / (Real.pi * (n.choose (n / 2) : ℝ) * ((n : ℝ) + 1)) ≤
      ((T.factorial : ℝ) / Real.sqrt (Real.pi * ((T : ℝ) + 1 / 2))) *
        (2 * ((S + 1).factorial : ℝ) / Real.sqrt (Real.pi * ((S : ℝ) + 3 / 2))) := by
    rw [div_mul_div_comm, ← mul_assoc, mul_comm _ 2, mul_assoc, mul_assoc, hchoR,
      ← Real.sqrt_mul (by positivity), show Real.pi * ((T : ℝ) + 1 / 2) *
        (Real.pi * ((S : ℝ) + 3 / 2)) = Real.pi ^ 2 * (((T : ℝ) + 1 / 2) * ((S : ℝ) + 3 / 2))
        by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpi.le, mul_div_assoc', div_div,
      mul_comm (n.choose T : ℝ), ← mul_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcho_mid : (n.choose T : ℝ) ≤ n.choose (n / 2) := by
      exact_mod_cast Nat.choose_le_middle T n
    calc 4 * (n.factorial : ℝ) *
          (Real.pi * Real.sqrt (((T : ℝ) + 1 / 2) * ((S : ℝ) + 3 / 2)) * (n.choose T : ℝ))
        ≤ 4 * (n.factorial : ℝ) * (Real.pi * (((n : ℝ) + 1) / 2) * (n.choose (n / 2) : ℝ)) := by
            gcongr
      _ = 2 * (n.factorial : ℝ) * (Real.pi * (n.choose (n / 2) : ℝ) * ((n : ℝ) + 1)) := by ring
  have hstep1 : (n.factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1) /
      (Real.sqrt Real.pi * (2 : ℝ) ^ (n - 1) * ((n : ℝ) + 1)) ≤
      4 * (n.factorial : ℝ) / (Real.pi * (n.choose (n / 2) : ℝ) * ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := (le_div_iff₀ (by positivity)).mp (binom_middle_le (by omega : 1 ≤ n))
    have hpow : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
      rw [show n + 1 = n - 1 + 2 by omega, pow_add]; ring
    calc (n.factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1) *
          (Real.pi * (n.choose (n / 2) : ℝ) * ((n : ℝ) + 1))
        = (n.factorial : ℝ) * (Real.sqrt Real.pi * Real.sqrt Real.pi) * ((n : ℝ) + 1) *
            (n.choose (n / 2) : ℝ) * Real.sqrt (2 * (n : ℝ) + 1) := by
          rw [Real.mul_self_sqrt hpi.le]; ring
      _ = (n.factorial : ℝ) * Real.sqrt Real.pi * ((n : ℝ) + 1) *
            ((n.choose (n / 2) : ℝ) * Real.sqrt (Real.pi * (2 * (n : ℝ) + 1))) := by
          rw [Real.sqrt_mul hpi.le]; ring
      _ ≤ (n.factorial : ℝ) * Real.sqrt Real.pi * ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1) := by gcongr
      _ = 4 * (n.factorial : ℝ) * (Real.sqrt Real.pi * (2 : ℝ) ^ (n - 1) * ((n : ℝ) + 1)) := by
          rw [hpow]; ring
  have hstep2 : ((n : ℝ) / (2 * Real.exp 1)) ^ n *
      (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * Real.exp (1 / (12 * (n : ℝ) + 1)) /
        ((n : ℝ) + 1)) <
      (n.factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1) /
        (Real.sqrt Real.pi * (2 : ℝ) ^ (n - 1) * ((n : ℝ) + 1)) := by
    have hlhs : ((n : ℝ) / (2 * Real.exp 1)) ^ n *
          (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * Real.exp (1 / (12 * (n : ℝ) + 1)) /
            ((n : ℝ) + 1)) =
        (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
            Real.exp (1 / (12 * (n : ℝ) + 1))) * Real.sqrt (2 * (n : ℝ) + 1) /
          (Real.sqrt Real.pi * (2 : ℝ) ^ (n - 1) * ((n : ℝ) + 1)) := by
      have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hsqrt_a : Real.sqrt (2 * Real.pi * n) = Real.sqrt Real.pi * Real.sqrt (2 * n) := by
        rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * n) by ring, Real.sqrt_mul hpi.le]
      have hsqrt_b : Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) =
          Real.sqrt (2 * n) * Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_mul (by positivity) _
      have hne : Real.sqrt Real.pi * (2 : ℝ) ^ (n - 1) * ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [div_pow, mul_pow, hpow2, hsqrt_a, hsqrt_b]; field_simp [hne, (Real.exp_pos 1).ne']
    rw [hlhs]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (Real.stirling_robbins_lt_factorial (by omega : 1 ≤ n))
      (Real.sqrt_pos.mpr (by positivity))) (by positivity)
  exact lt_trans (lt_of_lt_of_le (lt_of_lt_of_le hstep2 hstep1) hbinom_comb)
    (mul_lt_mul'' hT_gt hS_gt (by positivity) (by positivity))

private def kappa (n : ℕ) : ℝ :=
  2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) * Real.exp (1 / (12 * (n : ℝ) + 1)) /
    ((n : ℝ) + 1)

/-- Explicit asymptotic constant sequence `C_real n` for totally real root separation,
satisfying `Tendsto C_real atTop (𝓝 (2 * exp 1))` and providing a valid bound for all `n ≥ 4`. -/
@[expose]
def C_real (n : ℕ) : ℝ :=
  max (Real.exp 1)
    (2 * Real.exp 1 *
      ((2 * Real.exp 1) /
        ((n : ℝ) * (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) *
          Real.exp (1 / (12 * (n : ℝ) + 1)) / ((n : ℝ) + 1)))) ^
        (1 / ((n : ℝ) - 1)))

/-- Defining formula for `C_real`. -/
theorem C_real_def (n : ℕ) :
    C_real n =
      max (Real.exp 1)
        (2 * Real.exp 1 *
          ((2 * Real.exp 1) /
            ((n : ℝ) * (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) *
              Real.exp (1 / (12 * (n : ℝ) + 1)) / ((n : ℝ) + 1)))) ^
            (1 / ((n : ℝ) - 1))) := rfl

private lemma C_real_eq_kappa (n : ℕ) :
    C_real n =
      max (Real.exp 1)
        (2 * Real.exp 1 * ((2 * Real.exp 1) / ((n : ℝ) * kappa n)) ^ (1 / ((n : ℝ) - 1))) := by
  unfold C_real kappa; rfl

private lemma kappa_gt_346 {n : ℕ} (hn : 4 ≤ n) : (3.46 : ℝ) < kappa n := by
  unfold kappa; by_cases hn4 : n = 4
  · subst hn4
    have hexp : (50 / 49 : ℝ) < Real.exp (1 / 49) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 49 : ℝ) ≠ 0)]
    have hsq : ((3.46 : ℝ) * 49 * 5) ^ 2 < (2 * Real.sqrt 72 * 50) ^ 2 := by
      simp only [mul_pow]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hbase : (3.46 : ℝ) < 2 * Real.sqrt 72 * (50 / 49) / 5 := by
      nlinarith [Real.sqrt_nonneg 72]
    exact hbase.trans (by norm_num; gcongr)
  · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
    have hsq : ((3.46 : ℝ) * ((n : ℝ) + 1)) ^ 2 <
        (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    have hbase : (3.46 : ℝ) < 2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 1) :=
      (lt_div_iff₀ (by positivity)).mpr
        (by nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) * (2 * (n : ℝ) + 1))])
    exact lt_of_lt_of_le hbase (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) (by positivity))

private lemma tendsto_nat_div_pred :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀
      (by norm_num)
  refine h1.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  dsimp only; field_simp [hn_pos.ne', hn1]

private lemma tendsto_rpow_one_div_pred_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ f n ^ (1 / ((n : ℝ) - 1))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (f n) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    ((Real.continuousAt_log hL.ne').tendsto.comp hf).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (f n) / ((n : ℝ) - 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  refine hexp.congr' ((hf.eventually (lt_mem_nhds hL)).mono fun n hn ↦ ?_)
  dsimp only; rw [Real.rpow_def_of_pos hn]; congr 1; ring

private lemma tendsto_nat_rpow_one_div_pred :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((n : ℝ) - 1))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)))
      atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).mul tendsto_nat_div_pred
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    h0.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      dsimp only; field_simp [hn_pos.ne'])
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  exact hexp.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring)

private lemma tendsto_rpow_one_div_pred {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / ((n : ℝ) - 1))) atTop (𝓝 1) :=
  tendsto_rpow_one_div_pred_of_tendsto hc tendsto_const_nhds

private lemma tendsto_mul_nat_rpow_one_div_pred {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (c * (n : ℝ)) ^ (1 / ((n : ℝ) - 1))) atTop (𝓝 1) := by
  have hmul : Tendsto (fun n : ℕ ↦ c ^ (1 / ((n : ℝ) - 1)) * (n : ℝ) ^ (1 / ((n : ℝ) - 1)))
      atTop (𝓝 1) := by simpa using (tendsto_rpow_one_div_pred hc).mul tendsto_nat_rpow_one_div_pred
  exact hmul.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [Real.mul_rpow hc.le hn_pos.le])

private lemma tendsto_kappa : Tendsto kappa atTop (𝓝 4) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h4 : 2 * Real.sqrt (2 * (2 + 0)) / (1 + 0) = (4 : ℝ) := by
    rw [show (2 * (2 + 0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hbase : Tendsto (fun n : ℕ ↦
      2 * Real.sqrt (2 * (2 + 1 / (n : ℝ))) / (1 + 1 / (n : ℝ))) atTop (𝓝 4) :=
    h4 ▸ (((tendsto_const_nhds.add hinv).const_mul 2).sqrt.const_mul 2).div
      (tendsto_const_nhds.add hinv) (by norm_num)
  have hbase' : Tendsto (fun n : ℕ ↦
      2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 1)) atTop (𝓝 4) := by
    refine hbase.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnum : Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) =
        (n : ℝ) * Real.sqrt (2 * (2 + 1 / (n : ℝ))) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    dsimp only; rw [hnum]; field_simp [hn_pos.ne']
  have hmul : Tendsto (fun n : ℕ ↦
      (2 * Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 1)) *
        Real.exp (1 / (12 * (n : ℝ) + 1))) atTop (𝓝 4) := by
    simpa using hbase'.mul (tendsto_exp_inv_add 1)
  exact hmul.congr fun n ↦ by unfold kappa; ring

/-- Asymptotic limit `C_real n → 2 * exp 1` as `n → ∞`. -/
theorem tendsto_C_real : Tendsto C_real atTop (𝓝 (2 * Real.exp 1)) := by
  have hk_lim := tendsto_rpow_one_div_pred_of_tendsto (by positivity : 0 < 2 * Real.exp 1 / 4)
    (tendsto_const_nhds.div tendsto_kappa (by norm_num))
  have hrpow_lim : Tendsto (fun n : ℕ ↦
      ((2 * Real.exp 1) / ((n : ℝ) * kappa n)) ^ (1 / ((n : ℝ) - 1))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦
        ((2 * Real.exp 1) / kappa n) ^ (1 / ((n : ℝ) - 1)) /
          (n : ℝ) ^ (1 / ((n : ℝ) - 1))) atTop (𝓝 1) := by
      simpa [Pi.div_def] using hk_lim.div tendsto_nat_rpow_one_div_pred one_ne_zero
    refine hdiv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : 0 < kappa n := by unfold kappa; positivity
    dsimp only
    rw [show (2 * Real.exp 1) / ((n : ℝ) * kappa n) = ((2 * Real.exp 1) / kappa n) / (n : ℝ) by
      ring, Real.div_rpow (by positivity) hn_pos.le]
  have h2_lim : Tendsto (fun n : ℕ ↦
      2 * Real.exp 1 * ((2 * Real.exp 1) / ((n : ℝ) * kappa n)) ^ (1 / ((n : ℝ) - 1)))
      atTop (𝓝 (2 * Real.exp 1)) := by simpa using tendsto_const_nhds.mul hrpow_lim
  have hmax := tendsto_const_nhds (x := Real.exp 1) |>.max h2_lim
  rw [max_eq_right (by linarith [Real.exp_pos 1])] at hmax
  exact hmax.congr fun n ↦ (C_real_eq_kappa n).symm

private lemma rpow_one_div_pred_pow {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    (a ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) = a := by
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [← Real.rpow_natCast (a ^ _) (n - 1), ← Real.rpow_mul ha, Nat.cast_sub (by omega),
    Nat.cast_one, one_div_mul_cancel hnm1.ne', Real.rpow_one]

private lemma rpow_one_div_pred_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    (a * b ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = a ^ (1 / ((n : ℝ) - 1)) * b := by
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [Real.mul_rpow ha (pow_nonneg hb _), ← Real.rpow_natCast b (n - 1), ← Real.rpow_mul hb,
    Nat.cast_sub (by omega), Nat.cast_one, mul_one_div_cancel hnm1.ne', Real.rpow_one]

private lemma totallyRealSeparation_explicit_and_const_aux {f : ℝ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 4 ≤ f.natDegree) (hsig : HasSignature f f.natDegree 0) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
        (C_real f.natDegree / (f.natDegree : ℝ)) *
          mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) ∧
      sep (f.map (algebraMap ℝ ℂ)) ≤
        (6.33 / (f.natDegree : ℝ)) *
          mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) := by
  set n := f.natDegree; set fC := f.map (algebraMap ℝ ℂ); set r := sep fC
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hr_pos : 0 < r := by
    rw [show r = fC.rootSeparation from sep_def fC]
    exact hsep.map.rootSeparation_pos
      (by rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; omega)
  have hM_pos : 0 < mahlerMeasure fC := by
    rw [mahlerMeasure_def]; exact mahlerMeasure_pos_of_ne_zero (hf.map (algebraMap ℝ ℂ)).ne_zero
  obtain ⟨α, s, t, -, hMg_le⟩ := mahlerMeasure_ge_arithPoly_of_totallyReal hf hsep (by omega) hsig
  have hpow_M := rpow_one_div_pred_pow hM_pos.le (by omega : 2 ≤ n)
  by_cases hsgn : (∀ k < n, 0 ≤ (α - (s : ℝ) * r) + (k : ℝ) * r) ∨
      (∀ k < n, (α - (s : ℝ) * r) + (k : ℝ) * r ≤ 0)
  · have hM_low : ((n : ℝ) / Real.exp 1) ^ (n - 1) * r ^ (n - 1) < mahlerMeasure fC :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (factorial_pred_gt_pow hn) (pow_pos hr_pos _))
        ((same_sign_arithPoly_mahler_ge hr_pos (by omega : 1 ≤ n) hsgn).trans hMg_le)
    have hpow_le : r ^ (n - 1) ≤
        ((Real.exp 1 / (n : ℝ)) * mahlerMeasure fC ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) := by
      have hle : r ^ (n - 1) ≤ mahlerMeasure fC / ((n : ℝ) / Real.exp 1) ^ (n - 1) :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hM_low.le)
      refine hle.trans_eq ?_
      rw [mul_pow, hpow_M, div_pow, div_pow]; field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
    have hr_le := le_of_pow_le_pow_left₀ (by omega : n - 1 ≠ 0) (by positivity) hpow_le
    have hexp_lt : Real.exp 1 < 6.33 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hC_ge : Real.exp 1 ≤ C_real n := by rw [C_real_def]; exact le_max_left _ _
    exact ⟨hr_le.trans (by gcongr), hr_le.trans (by gcongr)⟩
  · obtain ⟨S, T, hsum, hM_opp⟩ := opposite_sign_arithPoly_mahler_ge hr_pos (by omega : 2 ≤ n) hsgn
    have hk_pos : 0 < kappa n := by unfold kappa; positivity
    have hM_low : r ^ (n - 1) * (((n : ℝ) / (2 * Real.exp 1)) ^ n * kappa n) <
        mahlerMeasure fC := by
      have hrob := mul_lt_mul_of_pos_left (half_shifted_prod_gt_robbins hn hsum)
        (pow_pos hr_pos (n - 1))
      have hle := hM_opp.trans hMg_le; rw [mul_assoc] at hle
      exact hrob.trans_le hle
    have hpow_split : ∀ x : ℝ, x ^ n = x * x ^ (n - 1) := fun x ↦ by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h1 : r ≤ (C_real n / (n : ℝ)) * mahlerMeasure fC ^ (1 / ((n : ℝ) - 1)) := by
      let c_opp : ℝ :=
        2 * Real.exp 1 * ((2 * Real.exp 1) / ((n : ℝ) * kappa n)) ^ (1 / ((n : ℝ) - 1))
      have hc_le : c_opp ≤ C_real n := by rw [C_real_eq_kappa]; exact le_max_right _ _
      have hpow_c : (c_opp / (n : ℝ) * mahlerMeasure fC ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) =
          mahlerMeasure fC / (((n : ℝ) / (2 * Real.exp 1)) ^ n * kappa n) := by
        rw [mul_pow, hpow_M, div_pow]; dsimp [c_opp]
        rw [mul_pow, rpow_one_div_pred_pow (by positivity) (by omega : 2 ≤ n), div_pow,
          hpow_split (2 * Real.exp 1), hpow_split (n : ℝ)]
        have hne : (n : ℝ) ^ (n - 1) * ((n : ℝ) * kappa n) ≠ 0 := by positivity
        field_simp [hne]
      have hpow_le : r ^ (n - 1) ≤
          (c_opp / (n : ℝ) * mahlerMeasure fC ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) := by
        rw [hpow_c, le_div_iff₀ (by positivity)]; exact hM_low.le
      exact (le_of_pow_le_pow_left₀ (by omega : n - 1 ≠ 0) (by positivity) hpow_le).trans
        (by gcongr)
    have h2 : r ≤ (6.33 / (n : ℝ)) * mahlerMeasure fC ^ (1 / ((n : ℝ) - 1)) := by
      have hk346 := kappa_gt_346 hn
      have hM_346 : r ^ (n - 1) * ((3.46 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) ^ n) <
          mahlerMeasure fC := by
        have h346 : (3.46 : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) ^ n <
            ((n : ℝ) / (2 * Real.exp 1)) ^ n * kappa n := by
          rw [mul_comm (3.46 : ℝ)]; exact mul_lt_mul_of_pos_left hk346 (by positivity)
        exact (mul_lt_mul_of_pos_left h346 (pow_pos hr_pos _)).trans hM_low
      have h4n : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
      have he2 : 2 * Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
      have h_coeff : (2 * Real.exp 1) ^ n ≤ (3.46 * (n : ℝ)) * (6.33 : ℝ) ^ (n - 1) := by
        rw [hpow_split (2 * Real.exp 1)]
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (by positivity) (by positivity)
      have hpow_le : r ^ (n - 1) ≤
          ((6.33 / (n : ℝ)) * mahlerMeasure fC ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) := by
        rw [mul_pow, hpow_M, div_pow]
        refine le_trans ((le_div_iff₀ (by positivity)).mpr hM_346.le) ?_
        rw [div_le_iff₀ (by positivity), div_pow, show (6.33 : ℝ) ^ (n - 1) / (n : ℝ) ^ (n - 1) *
            mahlerMeasure fC * (3.46 * ((n : ℝ) ^ n / (2 * Real.exp 1) ^ n)) =
            mahlerMeasure fC * ((3.46 * (n : ℝ) * (6.33 : ℝ) ^ (n - 1)) /
              (2 * Real.exp 1) ^ n) by rw [hpow_split (n : ℝ)]; field_simp]
        exact le_mul_of_one_le_right hM_pos.le ((one_le_div (by positivity)).mpr h_coeff)
      exact le_of_pow_le_pow_left₀ (by omega : n - 1 ≠ 0) (by positivity) hpow_le
    exact ⟨h1, h2⟩

/-- Explicit asymptotic separation bound for monic separable totally real polynomials of degree
`n ≥ 4`: `sep(f) ≤ (C_real n / n) * M(f) ^ (1 / (n - 1))` where `C_real n → 2 * exp 1`. -/
theorem totallyRealSeparation_explicit_asymp {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 4 ≤ f.natDegree) (hsig : HasSignature f f.natDegree 0) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      (C_real f.natDegree / (f.natDegree : ℝ)) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) :=
  (totallyRealSeparation_explicit_and_const_aux hf hsep hn hsig).1

/-- Explicit asymptotic separation bound for monic separable real polynomials of degree `n ≥ 4`
whose complex roots are all real. -/
theorem totallyRealSeparation_explicit_asymp_of_all_roots_real {f : ℝ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 4 ≤ f.natDegree)
    (hreal : ∀ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, z.im = 0) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      (C_real f.natDegree / (f.natDegree : ℝ)) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) :=
  totallyRealSeparation_explicit_asymp hf hsep hn
    (hasSignature_natDegree_zero_of_all_roots_real hf.ne_zero hsep hreal)

/-- Uniform separation bound for monic separable totally real polynomials of degree `n ≥ 4`:
`sep(f) ≤ (6.33 / n) * M(f) ^ (1 / (n - 1))`. -/
theorem totallyRealSeparation_const {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 4 ≤ f.natDegree) (hsig : HasSignature f f.natDegree 0) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      (6.33 / (f.natDegree : ℝ)) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) :=
  (totallyRealSeparation_explicit_and_const_aux hf hsep hn hsig).2

/-- Uniform separation bound for monic separable real polynomials of degree `n ≥ 4` whose
complex roots are all real. -/
theorem totallyRealSeparation_const_of_all_roots_real {f : ℝ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 4 ≤ f.natDegree)
    (hreal : ∀ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, z.im = 0) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      (6.33 / (f.natDegree : ℝ)) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / ((f.natDegree : ℝ) - 1)) :=
  totallyRealSeparation_const hf hsep hn
    (hasSignature_natDegree_zero_of_all_roots_real hf.ne_zero hsep hreal)

/-- Counterexample to the literal inequality in Section 3 (`\label{eq:mOfGLowerBound}`, line 269
of `arXiv:2410.01126v1`): `g(x) = (x - 2)x(x + 2)(x + 4)(x + 6)(x + 8)` is monic, separable, and
totally real of degree `6`, with `r = 2`, `β = 0 ≤ 0`, `T = 1`, `S = 4`, yet `M(g) = 768 < 945`. -/
theorem eq_mOfGLowerBound_counterexample :
    let gR : ℝ[X] := (X - 2) * X * (X + 2) * (X + 4) * (X + 6) * (X + 8)
    let gC : ℂ[X] := gR.map (algebraMap ℝ ℂ)
    gR.Monic ∧ gR.Separable ∧ gR.natDegree = 6 ∧ HasSignature gR 6 0 ∧ sep gC = 2 ∧
      mahlerMeasure gC = 768 ∧
      (2 : ℝ) ^ 5 * (∏ i ∈ Finset.Icc (1 : ℕ) 1, ((i : ℝ) - 1 / 2)) *
        (∏ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) + 1 / 2)) = 945 ∧
      mahlerMeasure gC <
        (2 : ℝ) ^ 5 * (∏ i ∈ Finset.Icc (1 : ℕ) 1, ((i : ℝ) - 1 / 2)) *
          (∏ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) + 1 / 2)) := by
  intro gR gC
  have hg_eq : gR = arithPolyR (-8) 2 6 := by
    unfold arithPolyR; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
    norm_num [gR]; simp only [map_ofNat]; ring
  have hM_val : mahlerMeasure gC = 768 := by
    change mahlerMeasure (gR.map (algebraMap ℝ ℂ)) = 768
    rw [hg_eq, arithPolyR_mahlerMeasure]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num
  have h945 : (2 : ℝ) ^ 5 * (∏ i ∈ Finset.Icc (1 : ℕ) 1, ((i : ℝ) - 1 / 2)) *
      (∏ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) + 1 / 2)) = 945 := by
    rw [Finset.Icc_self, Finset.prod_singleton, Finset.prod_Icc_succ_top (by decide),
      Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.prod_singleton]; norm_num
  refine ⟨hg_eq ▸ arithPolyR_monic (-8) 2 6, hg_eq ▸ arithPolyR_separable (-8) (by norm_num) 6,
    hg_eq ▸ arithPolyR_natDegree (-8) 2 6, hg_eq ▸ arithPolyR_hasSignature (-8) (by norm_num) 6,
    ?_, hM_val, h945, by linarith⟩
  change sep (gR.map (algebraMap ℝ ℂ)) = 2
  rw [hg_eq]; exact arithPolyR_sep (-8) (by norm_num) (by decide)

/-! ### Asymptotic sharpness family -/

/-- The arithmetic-progression polynomial family `totallyRealSharpPoly r n`:
`∏_{j=-m}^m (X - j * r)` for `n = 2 * m + 1`, and `∏_{j=-m}^{m+1} (X - j * r)` for
`n = 2 * m + 2`. -/
@[expose]
def totallyRealSharpPoly (r : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range n, (X - C (-(((n - 1) / 2 : ℕ) : ℝ) * r + (k : ℝ) * r))

/-- Defining formula for `totallyRealSharpPoly`. -/
theorem totallyRealSharpPoly_def (r : ℝ) (n : ℕ) :
    totallyRealSharpPoly r n =
      ∏ k ∈ Finset.range n, (X - C (-(((n - 1) / 2 : ℕ) : ℝ) * r + (k : ℝ) * r)) :=
  rfl

private lemma totallyRealSharpPoly_eq_arithPolyR (r : ℝ) (n : ℕ) :
    totallyRealSharpPoly r n = arithPolyR (-(((n - 1) / 2 : ℕ) : ℝ) * r) r n := by
  unfold totallyRealSharpPoly arithPolyR; rfl

private lemma prod_range_shift_eq_Icc (r : ℝ) (m u : ℕ) :
    ∏ k ∈ Finset.range (m + u + 1), (X - C (-(m : ℝ) * r + (k : ℝ) * r)) =
      ∏ j ∈ Finset.Icc (-(m : ℤ)) (u : ℤ), (X - C ((j : ℝ) * r)) :=
  Finset.prod_bij (fun k _ ↦ (k : ℤ) - m)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ heq ↦ by omega)
    (fun j hj ↦ ⟨(j + m).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by
      rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ by congr 2; push_cast; ring)

/-- Odd-degree representation `totallyRealSharpPoly r (2 * m + 1) = ∏_{j=-m}^m (X - j * r)`. -/
theorem totallyRealSharpPoly_odd_eq (r : ℝ) (m : ℕ) :
    totallyRealSharpPoly r (2 * m + 1) =
      ∏ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (X - C ((j : ℝ) * r)) := by
  rw [totallyRealSharpPoly_def, show (2 * m + 1 - 1) / 2 = m by omega,
    show 2 * m + 1 = m + m + 1 by omega]
  exact prod_range_shift_eq_Icc r m m

/-- Even-degree representation `totallyRealSharpPoly r (2 * m + 2) = ∏_{j=-m}^{m+1} (X - j * r)`. -/
theorem totallyRealSharpPoly_even_eq (r : ℝ) (m : ℕ) :
    totallyRealSharpPoly r (2 * m + 2) =
      ∏ j ∈ Finset.Icc (-(m : ℤ)) ((m + 1 : ℕ) : ℤ), (X - C ((j : ℝ) * r)) := by
  rw [totallyRealSharpPoly_def, show (2 * m + 2 - 1) / 2 = m by omega,
    show 2 * m + 2 = m + (m + 1) + 1 by omega]
  exact prod_range_shift_eq_Icc r m (m + 1)

private lemma totallyRealSharpPoly_mahlerMeasure {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    mahlerMeasure ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) =
      (((n - 1) / 2).factorial : ℝ) * ((n / 2).factorial : ℝ) * r ^ (n - 1) := by
  set m := (n - 1) / 2; set u := n / 2
  rw [totallyRealSharpPoly_eq_arithPolyR, show -((m : ℕ) : ℝ) * r = 0 - (m : ℝ) * r by ring,
    show n = m + u + 1 by omega, arithPolyR_mahlerMeasure_split 0 r m u]
  have hside : ∀ (s : ℝ) (a : ℕ), |s| = 1 →
      ∏ k ∈ Finset.Icc 1 a, max 1 |s * (k : ℝ) * r| = (a.factorial : ℝ) * r ^ a := fun s a hs ↦ by
    induction a with
    | zero => simp
    | succ a ih =>
      have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have habs : |s * ((a + 1 : ℕ) : ℝ) * r| = ((a + 1 : ℕ) : ℝ) * r := by
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
          abs_of_pos (by linarith)]
      rw [Finset.prod_Icc_succ_top (by omega), ih, habs, max_eq_right (by nlinarith),
        Nat.factorial_succ, pow_succ]; push_cast; ring
  have hL := hside (-1) m (by norm_num); have hR := hside 1 u (by norm_num)
  simp only [neg_mul, one_mul] at hL hR
  simp only [zero_add, zero_sub, hL, hR, abs_zero, max_eq_left zero_le_one, mul_one]
  rw [show m + u + 1 - 1 = m + u by omega, pow_add]; ring

private lemma half_split_pow_bounds {n : ℕ} (hn : 4 ≤ n) :
    (3 / 4 : ℝ) * (((n : ℝ) - 1) / 2) ^ (n - 1) ≤
        ((((n - 1) / 2 : ℕ) : ℝ) ^ ((n - 1) / 2) * (((n / 2 : ℕ) : ℝ) ^ (n / 2))) ∧
      ((((n - 1) / 2 : ℕ) : ℝ) ^ ((n - 1) / 2) * (((n / 2 : ℕ) : ℝ) ^ (n / 2))) ≤
        2 * (((n : ℝ) - 1) / 2) ^ (n - 1) := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
    rw [show (2 * (k + 1) - 1) / 2 = k by omega, show (2 * (k + 1)) / 2 = k + 1 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    set x : ℝ := (k : ℝ) + 1 / 2; have hx_pos : 0 < x := by positivity
    rw [show (((2 * (k + 1) : ℕ) : ℝ) - 1) / 2 = x by dsimp [x]; push_cast; ring]
    push_cast
    rw [show (k : ℝ) ^ k * ((k : ℝ) + 1) ^ (k + 1) =
      ((k : ℝ) * ((k : ℝ) + 1)) ^ k * ((k : ℝ) + 1) by rw [pow_succ, mul_pow]; ring]
    refine ⟨?_, ?_⟩
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ha : -2 ≤ -(1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
        have : 1 / ((2 * (k : ℝ) + 1) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
      have hbern : 1 - (k : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
          (1 + -(1 / ((2 * (k : ℝ) + 1) ^ 2))) ^ k := by
        calc 1 - (k : ℝ) / (2 * (k : ℝ) + 1) ^ 2
            = 1 + (k : ℝ) * -(1 / (2 * (k : ℝ) + 1) ^ 2) := by ring
          _ ≤ (1 + -(1 / (2 * (k : ℝ) + 1) ^ 2)) ^ k := one_add_mul_le_pow ha k
      have hratio : (k : ℝ) * ((k : ℝ) + 1) = x ^ 2 * (1 + -(1 / ((2 * (k : ℝ) + 1) ^ 2))) := by
        dsimp [x]; field_simp; ring
      have h34 : (3 / 4 : ℝ) ≤ 1 - (k : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) := by
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
        nlinarith
      have hk_ge : x ≤ (k : ℝ) + 1 := by dsimp [x]; linarith
      rw [hratio, mul_pow, pow_succ, ← pow_mul]
      calc (3 / 4 : ℝ) * (x ^ (2 * k) * x)
          ≤ (1 - (k : ℝ) / (2 * (k : ℝ) + 1) ^ 2) * (x ^ (2 * k) * ((k : ℝ) + 1)) := by gcongr
        _ ≤ (1 + -(1 / (2 * (k : ℝ) + 1) ^ 2)) ^ k * (x ^ (2 * k) * ((k : ℝ) + 1)) := by gcongr
        _ = x ^ (2 * k) * (1 + -(1 / (2 * (k : ℝ) + 1) ^ 2)) ^ k * ((k : ℝ) + 1) := by ring
    · have hle1 : (k : ℝ) * ((k : ℝ) + 1) ≤ x ^ 2 := by dsimp [x]; nlinarith
      have hle2 : (k : ℝ) + 1 ≤ 2 * x := by dsimp [x]; linarith
      calc ((k : ℝ) * ((k : ℝ) + 1)) ^ k * ((k : ℝ) + 1) ≤ (x ^ 2) ^ k * (2 * x) := by gcongr
        _ = 2 * x ^ (2 * k + 1) := by rw [← pow_mul, pow_succ]; ring
  · rw [show (2 * t + 1 - 1) / 2 = t by omega, show (2 * t + 1) / 2 = t by omega,
      show 2 * t + 1 - 1 = 2 * t by omega, ← mul_pow,
      show (((2 * t + 1 : ℕ) : ℝ) - 1) / 2 = t by push_cast; ring,
      show (t : ℝ) * t = t ^ 2 by ring, ← pow_mul]
    have hnn : (0 : ℝ) ≤ (t : ℝ) ^ (2 * t) := by positivity
    exact ⟨by linarith, by linarith⟩

private lemma prod_half_factorial_bounds {n : ℕ} (hn : 4 ≤ n) :
    (3 * Real.pi / 2) * ((((n : ℝ) - 1) / (2 * Real.exp 1)) ^ (n - 1)) ≤
        (((n - 1) / 2).factorial : ℝ) * ((n / 2).factorial : ℝ) ∧
      (((n - 1) / 2).factorial : ℝ) * ((n / 2).factorial : ℝ) ≤
        4 * Real.pi * Real.exp (1 / 6) * (n : ℝ) *
          ((((n : ℝ) - 1) / (2 * Real.exp 1)) ^ (n - 1)) := by
  set m := (n - 1) / 2; set u := n / 2; have hpi := Real.pi_pos
  have hm1 : 1 ≤ m := by omega
  have hu1 : 1 ≤ u := by omega
  have hmu : m + u = n - 1 := by omega
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have hu_ge : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have hu_le : (u : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have hpow_rew : ((m : ℝ) / Real.exp 1) ^ m * ((u : ℝ) / Real.exp 1) ^ u =
      ((m : ℝ) ^ m * (u : ℝ) ^ u) / Real.exp 1 ^ (n - 1) := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, hmu]
  have hrew : ((((n : ℝ) - 1) / (2 * Real.exp 1)) ^ (n - 1)) =
      ((((n : ℝ) - 1) / 2) ^ (n - 1)) / Real.exp 1 ^ (n - 1) := by
    rw [div_pow, div_pow, mul_pow, div_div]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  refine ⟨?_, ?_⟩
  · have hsplit := (half_split_pow_bounds hn).1
    have hsqrt_ge : 2 * Real.pi ≤
        Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * u) :=
      (Real.mul_self_sqrt (by positivity)).symm.trans_le
        (mul_le_mul (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_le_sqrt (by nlinarith))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hexp_ge : 1 ≤ Real.exp (1 / (12 * (m : ℝ) + 1)) * Real.exp (1 / (12 * (u : ℝ) + 1)) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
        (Real.one_le_exp (by positivity))
    have hmul := (mul_lt_mul'' (Real.stirling_robbins_lt_factorial hm1)
      (Real.stirling_robbins_lt_factorial hu1) (by positivity) (by positivity)).le
    calc (3 * Real.pi / 2) * ((((n : ℝ) - 1) / (2 * Real.exp 1)) ^ (n - 1))
        = (2 * Real.pi) *
            ((3 / 4 : ℝ) * (((n : ℝ) - 1) / 2) ^ (n - 1) / Real.exp 1 ^ (n - 1)) * 1 := by
          rw [hrew]; ring
      _ ≤ (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * u)) *
            (((m : ℝ) / Real.exp 1) ^ m * ((u : ℝ) / Real.exp 1) ^ u) *
            (Real.exp (1 / (12 * (m : ℝ) + 1)) * Real.exp (1 / (12 * (u : ℝ) + 1))) := by
          rw [hpow_rew]; gcongr
      _ ≤ (m.factorial : ℝ) * u.factorial := by refine le_trans ?_ hmul; ring_nf; rfl
  · have hsplit := (half_split_pow_bounds hn).2
    have hsqrt_le : Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * u) ≤
        2 * Real.pi * n :=
      (mul_le_mul (Real.sqrt_le_sqrt (by gcongr)) (Real.sqrt_le_sqrt (by gcongr))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
    have hexp_le : Real.exp (1 / (12 * (m : ℝ))) * Real.exp (1 / (12 * (u : ℝ))) ≤
        Real.exp (1 / 6) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have ha := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12)
        (by linarith : 12 ≤ 12 * (m : ℝ))
      have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12)
        (by linarith : 12 ≤ 12 * (u : ℝ))
      linarith
    have hmul := (mul_lt_mul'' (Real.factorial_lt_stirling_robbins hm1)
      (Real.factorial_lt_stirling_robbins hu1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).le
    calc (m.factorial : ℝ) * u.factorial
        ≤ (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * u)) *
            (((m : ℝ) / Real.exp 1) ^ m * ((u : ℝ) / Real.exp 1) ^ u) *
            (Real.exp (1 / (12 * (m : ℝ))) * Real.exp (1 / (12 * (u : ℝ)))) :=
          hmul.trans_eq (by ring)
      _ ≤ (2 * Real.pi * n) * ((2 * (((n : ℝ) - 1) / 2) ^ (n - 1)) / Real.exp 1 ^ (n - 1)) *
            Real.exp (1 / 6) := by rw [hpow_rew]; gcongr
      _ = 4 * Real.pi * Real.exp (1 / 6) * n *
            ((((n : ℝ) - 1) / (2 * Real.exp 1)) ^ (n - 1)) := by rw [hrew]; ring

/-- Asymptotic sharpness of `2 * exp 1` on `totallyRealSharpPoly r n` for every fixed `r > 1`. -/
theorem totallyRealSeparation_asymp_sharp {r : ℝ} (hr : 1 < r) :
    (∀ n : ℕ, 4 ≤ n →
        (totallyRealSharpPoly r n).Monic ∧ (totallyRealSharpPoly r n).Separable ∧
          (totallyRealSharpPoly r n).natDegree = n ∧
          HasSignature (totallyRealSharpPoly r n) n 0 ∧
          sep ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) = r) ∧
      Tendsto (fun n : ℕ ↦
          (n : ℝ) * sep ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) /
            mahlerMeasure ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) ^
              (1 / ((n : ℝ) - 1)))
        atTop (𝓝 (2 * Real.exp 1)) := by
  have hr0 : r ≠ 0 := by linarith
  have hr_pos : 0 < r := by linarith
  refine ⟨fun n hn ↦ by
    rw [totallyRealSharpPoly_eq_arithPolyR]
    exact ⟨arithPolyR_monic _ r n, arithPolyR_separable _ hr0 n, arithPolyR_natDegree _ r n,
      arithPolyR_hasSignature _ hr0 n, arithPolyR_sep _ hr_pos (by omega)⟩, ?_⟩
  have hpi := Real.pi_pos
  let lo : ℕ → ℝ := fun n ↦ 2 * Real.exp 1 * ((n : ℝ) / ((n : ℝ) - 1)) /
    (4 * Real.pi * Real.exp (1 / 6) * (n : ℝ)) ^ (1 / ((n : ℝ) - 1))
  let hi : ℕ → ℝ := fun n ↦
    2 * Real.exp 1 * ((n : ℝ) / ((n : ℝ) - 1)) / (3 * Real.pi / 2) ^ (1 / ((n : ℝ) - 1))
  have hnum : Tendsto (fun n : ℕ ↦ 2 * Real.exp 1 * ((n : ℝ) / ((n : ℝ) - 1)))
      atTop (𝓝 (2 * Real.exp 1)) := by simpa using tendsto_const_nhds.mul tendsto_nat_div_pred
  have h_lo_lim : Tendsto lo atTop (𝓝 (2 * Real.exp 1)) := by
    simpa [lo, Pi.div_def] using hnum.div (tendsto_mul_nat_rpow_one_div_pred (by positivity))
      one_ne_zero
  have h_hi_lim : Tendsto hi atTop (𝓝 (2 * Real.exp 1)) := by
    simpa [hi, Pi.div_def] using hnum.div (tendsto_rpow_one_div_pred (by positivity)) one_ne_zero
  have hseq_eq : ∀ {n : ℕ}, 4 ≤ n →
      (n : ℝ) * sep ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) /
        mahlerMeasure ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) ^
          (1 / ((n : ℝ) - 1)) =
      (n : ℝ) / ((((n - 1) / 2).factorial : ℝ) * ((n / 2).factorial : ℝ)) ^
        (1 / ((n : ℝ) - 1)) := fun {n} hn ↦ by
    have hsep_eq : sep ((totallyRealSharpPoly r n).map (algebraMap ℝ ℂ)) = r := by
      rw [totallyRealSharpPoly_eq_arithPolyR]; exact arithPolyR_sep _ hr_pos (by omega)
    rw [hsep_eq, totallyRealSharpPoly_mahlerMeasure hr (by omega),
      rpow_one_div_pred_mul (by positivity) hr_pos.le (by omega), mul_div_mul_right _ _ hr0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 4] with n hn <;>
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  · have h := Real.rpow_le_rpow (by positivity) (prod_half_factorial_bounds hn).2
      (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1))
    rw [rpow_one_div_pred_mul (by positivity) (by positivity) (by omega)] at h
    rw [hseq_eq hn]; dsimp [lo]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * Real.exp 1 * ((n : ℝ) / ((n : ℝ) - 1)) *
          ((((n - 1) / 2).factorial : ℝ) * ((n / 2).factorial : ℝ)) ^ (1 / ((n : ℝ) - 1))
        ≤ 2 * Real.exp 1 * ((n : ℝ) / ((n : ℝ) - 1)) *
            ((4 * Real.pi * Real.exp (1 / 6) * (n : ℝ)) ^ (1 / ((n : ℝ) - 1)) *
              (((n : ℝ) - 1) / (2 * Real.exp 1))) := by gcongr
      _ = (n : ℝ) * (4 * Real.pi * Real.exp (1 / 6) * (n : ℝ)) ^ (1 / ((n : ℝ) - 1)) := by
          field_simp [hnm1_pos.ne']
  · have h := Real.rpow_le_rpow (by positivity) (prod_half_factorial_bounds hn).1
      (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1))
    rw [rpow_one_div_pred_mul (by positivity) (by positivity) (by omega)] at h
    rw [hseq_eq hn]; dsimp [hi]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * (3 * Real.pi / 2) ^ (1 / ((n : ℝ) - 1))
        = 2 * Real.exp 1 * ((n : ℝ) / ((n : ℝ) - 1)) *
            ((3 * Real.pi / 2) ^ (1 / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (2 * Real.exp 1))) := by
          field_simp [hnm1_pos.ne']
      _ ≤ _ := by gcongr

end Papers.arxiv_2410_01126

end

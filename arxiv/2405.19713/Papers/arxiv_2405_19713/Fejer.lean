module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Fejer

/-!
# Fejér's Theorem for Matrix Fourier Series (Proposition 3.6)

Under standard Lean axioms, this module formalizes Proposition 3.6 (`prop:sylvester_Cesaro`) of
Rongbiao Wang, JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series*
(`arXiv:2405.19713v2`), together with its supporting scalar and Jordan-block results:

1. `fejer_tendsto_of_continuous_periodic`: pointwise convergence of the Cesàro means of the
   Fourier series of a continuous `2π`-periodic function `g : ℝ → ℂ`.
2. `fourierCoeffReal_iteratedDeriv`: the Fourier coefficient identity
   `\widehat{f^{(j)}}(k) = (ik)^j \widehat{f}(k)` for `C^j` `2π`-periodic functions.
3. `exp_smul_upperJordanBlock_apply`: explicit upper-triangular formula for
   `NormedSpace.exp (c • Matrix.upperJordanBlock m μ)`.
4. `primaryMatrixFun_eq_conj_jordan`: basis-independence of `primaryMatrixFun` via Hermite
   polynomial interpolation on the Jordan blocks.
5. `fejer_matrix_fourier_tendsto`: Proposition 3.6 (`prop:sylvester_Cesaro`), Fejér's theorem for
   matrices `X ∈ ℂ^{d × d}` with real spectrum and `2π`-periodic `f ∈ C^{d-1}(ℝ)`.

## Source correspondence

Corresponds to Section 3.1, Proposition 3.6 (`prop:sylvester_Cesaro`, lines 460–521) of
`arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Polynomial

/-! ### 1. Scalar Fejér theorem for 2π-periodic continuous functions -/

private theorem fourier_sub_eq_mul_neg {T : ℝ} (m : ℤ) (x y : AddCircle T) :
    fourier m (x - y) = fourier m x * fourier (-m) y := by
  rw [fourier_apply, smul_sub, sub_eq_add_neg, AddCircle.toCircle_add,
    Circle.coe_mul, ← neg_smul, ← fourier_apply, ← fourier_apply]

private theorem sum_range_double_sub_eq_cesaro (n : ℕ) (c : ℤ → ℂ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c ((i : ℤ) - j) =
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit_i (i : ℕ) :
        ∑ j ∈ Finset.range (n + 1), c ((i : ℤ) - j) =
          (∑ j ∈ Finset.range n, c ((i : ℤ) - j)) + c ((i : ℤ) - n) :=
      Finset.sum_range_succ _ n
    rw [Finset.sum_range_succ (fun i ↦ ∑ j ∈ Finset.range (n + 1), c ((i : ℤ) - j)) n,
      Finset.sum_congr rfl fun i _ ↦ hsplit_i i, Finset.sum_add_distrib, ih,
      Finset.sum_range_succ (fun m ↦ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), c k) n,
      Finset.sum_range_succ (fun j ↦ c ((n : ℤ) - j)) n]
    have hpos :
        ∑ j ∈ Finset.range n, c ((n : ℤ) - j) = ∑ k ∈ Finset.Icc (1 : ℤ) n, c k := by
      refine Finset.sum_bij (fun j _ ↦ (n : ℤ) - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun k hk ↦ ?_)
        (fun _ _ ↦ rfl)
      simp only [Finset.mem_Icc] at hk
      refine ⟨(n - k).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · rw [Int.toNat_of_nonneg (by omega)]
        ring
    have hneg :
        ∑ i ∈ Finset.range n, c ((i : ℤ) - n) = ∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), c k := by
      refine Finset.sum_bij (fun i _ ↦ (i : ℤ) - n)
        (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega)
        (fun i₁ _ i₂ _ h ↦ by omega)
        (fun k hk ↦ ?_)
        (fun _ _ ↦ rfl)
      simp only [Finset.mem_Icc] at hk
      refine ⟨(k + n).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · rw [Int.toNat_of_nonneg (by omega)]
        ring
    have hIcc :
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c k =
          (∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), c k) + c 0 + ∑ k ∈ Finset.Icc (1 : ℤ) n, c k := by
      have hdisj1 : Disjoint (Finset.Icc (-(n : ℤ)) (-1)) {0} := by
        simp [Finset.disjoint_singleton_right]
      have hdisj2 : Disjoint (Finset.Icc (-(n : ℤ)) (-1) ∪ {0}) (Finset.Icc (1 : ℤ) n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hk1 hk2
        omega
      have hunion :
          Finset.Icc (-(n : ℤ)) (n : ℤ) =
            (Finset.Icc (-(n : ℤ)) (-1) ∪ {0}) ∪ Finset.Icc (1 : ℤ) n := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    rw [sub_self, hpos, hneg, hIcc]
    ring

private theorem fourier_one_eq_one_iff_eq_zero {T : ℝ} (hT : T ≠ 0) (u : AddCircle T) :
    fourier 1 u = 1 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ fourier_eval_zero 1⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [fourier_coe_apply, Int.cast_one, mul_one, Complex.exp_eq_one_iff] at hu
  obtain ⟨k, hk⟩ := hu
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : t = k • T := by
    have hk' : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (((k : ℤ) : ℂ) * (T : ℂ)) := by
      have hk1 := congrArg (fun w : ℂ ↦ w * (T : ℂ)) hk
      rw [div_mul_cancel₀ _ hT_c] at hk1
      rw [hk1]
      ring
    have hcoeff : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have htc : (t : ℂ) = ((k : ℤ) : ℂ) * (T : ℂ) := mul_left_cancel₀ hcoeff hk'
    have htr : t = (k : ℝ) * T := by exact_mod_cast htc
    simpa [zsmul_eq_mul] using htr
  change (t : AddCircle T) = 0
  rw [ht, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]

private theorem integral_fejerKernel_mul_eq {T : ℝ} [Fact (0 < T)]
    (G : AddCircle T → ℂ) (hG_cont : Continuous G) (x : ℝ) (n : ℕ) :
    (∫ z : AddCircle T,
        (TauCeti.fejerKernel n ((x : AddCircle T) - z) : ℂ) * G z
          ∂AddCircle.haarAddCircle) =
      ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        fourierCoeff G k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (T : ℂ)) := by
  let x₀ : AddCircle T := x
  have hlhs :
      (fun z : AddCircle T ↦ (TauCeti.fejerKernel n (x₀ - z) : ℂ) * G z) =
        fun z ↦ (n : ℂ)⁻¹ *
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            fourier ((i : ℤ) - j) (x₀ - z) * G z := by
    ext z
    rw [TauCeti.ofReal_fejerKernel, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hlhs, MeasureTheory.integral_const_mul]
  have hcont_ij (i j : ℕ) :
      Continuous (fun z : AddCircle T ↦ fourier ((i : ℤ) - j) (x₀ - z) * G z) :=
    ((fourier ((i : ℤ) - j)).continuous.comp (continuous_const.sub continuous_id)).mul hG_cont
  have hint_ij (i j : ℕ) : MeasureTheory.Integrable
      (fun z : AddCircle T ↦ fourier ((i : ℤ) - j) (x₀ - z) * G z)
      AddCircle.haarAddCircle :=
    (hcont_ij i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_i (i : ℕ) : MeasureTheory.Integrable
      (fun z : AddCircle T ↦
        ∑ j ∈ Finset.range n, fourier ((i : ℤ) - j) (x₀ - z) * G z)
      AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun z : AddCircle T ↦
      ∑ j ∈ Finset.range n, fourier ((i : ℤ) - j) (x₀ - z) * G z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sum_lhs :
      (∫ z : AddCircle T,
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          fourier ((i : ℤ) - j) (x₀ - z) * G z ∂AddCircle.haarAddCircle) =
        ∑ i ∈ Finset.range n, ∫ z : AddCircle T,
          ∑ j ∈ Finset.range n, fourier ((i : ℤ) - j) (x₀ - z) * G z
            ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_finsetSum (Finset.range n) fun i _ ↦ hint_i i
  have hterm (i j : ℕ) :
      (∫ z : AddCircle T,
        fourier ((i : ℤ) - j) (x₀ - z) * G z ∂AddCircle.haarAddCircle) =
        fourierCoeff G ((i : ℤ) - j) *
          Complex.exp (2 * Real.pi * Complex.I * (((i : ℤ) - j : ℤ) : ℂ) * (x : ℂ) / (T : ℂ)) := by
    simp_rw [fourier_sub_eq_mul_neg, mul_assoc, MeasureTheory.integral_const_mul]
    rw [mul_comm]
    have hfc :
        (∫ z : AddCircle T, fourier (-((i : ℤ) - j)) z * G z
          ∂AddCircle.haarAddCircle) = fourierCoeff G ((i : ℤ) - j) := rfl
    rw [hfc]
    congr 1
    dsimp only [x₀]
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hinner (i : ℕ) :
      (∫ z : AddCircle T,
        ∑ j ∈ Finset.range n, fourier ((i : ℤ) - j) (x₀ - z) * G z
          ∂AddCircle.haarAddCircle) =
        ∑ j ∈ Finset.range n,
          fourierCoeff G ((i : ℤ) - j) *
            Complex.exp
              (2 * Real.pi * Complex.I * (((i : ℤ) - j : ℤ) : ℂ) * (x : ℂ) / (T : ℂ)) := by
    rw [MeasureTheory.integral_finsetSum (Finset.range n) fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hint_sum_lhs]
  simp_rw [hinner]
  congr 1
  exact sum_range_double_sub_eq_cesaro n
    (fun k ↦ fourierCoeff G k *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (T : ℂ)))

private theorem integral_fejerKernel_mul_tendsto {T : ℝ} [hT : Fact (0 < T)]
    (G : AddCircle T → ℂ) (hG_cont : Continuous G) (x₀ : AddCircle T) :
    Tendsto
      (fun n : ℕ ↦ ∫ z : AddCircle T,
        (TauCeti.fejerKernel n (x₀ - z) : ℂ) * G z ∂AddCircle.haarAddCircle)
      atTop (𝓝 (G x₀)) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.bddAbove_image hG_cont.norm.continuousOn
  set B : ℝ := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hbdd (z : AddCircle T) : ‖G z‖ ≤ B :=
    (hB₀ (Set.mem_image_of_mem _ (Set.mem_univ z))).trans (le_max_right _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (hG_cont.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  let K : Set (AddCircle T) := {u | δ ≤ ‖u‖}
  have hK_compact : IsCompact K :=
    (isClosed_le continuous_const continuous_norm).isCompact
  have hsin_bound : ∃ c : ℝ, 0 < c ∧
      ∀ u ∈ K, c ≤ ‖fourier (T := T) 1 u - 1‖ ^ 2 := by
    by_cases hK : K.Nonempty
    · have hcont_den : Continuous (fun u : AddCircle T ↦
          ‖fourier (T := T) 1 u - 1‖ ^ 2) := by
        fun_prop
      obtain ⟨u₀, hu₀, hmin⟩ := hK_compact.exists_isMinOn hK hcont_den.continuousOn
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        have : δ ≤ ‖u₀‖ := hu₀
        rw [h0, norm_zero] at this
        linarith
      have hne1 : fourier (T := T) 1 u₀ - 1 ≠ 0 :=
        sub_ne_zero.mpr (mt (fourier_one_eq_one_iff_eq_zero hT.out.ne' u₀).mp hu₀_ne)
      exact ⟨‖fourier (T := T) 1 u₀ - 1‖ ^ 2,
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne1), fun u hu ↦ hmin hu⟩
    · refine ⟨1, one_pos, fun u hu ↦ False.elim (hK ⟨u, hu⟩)⟩
  obtain ⟨c, hc_pos, hc_le⟩ := hsin_bound
  let tailC : ℝ := 8 * B / c
  have htailC_nonneg : 0 ≤ tailC := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * tailC / ε)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsub :
      (∫ z : AddCircle T,
          (TauCeti.fejerKernel n (x₀ - z) : ℂ) * G z ∂AddCircle.haarAddCircle) =
        ∫ u : AddCircle T,
          (TauCeti.fejerKernel n u : ℂ) * G (x₀ - u) ∂AddCircle.haarAddCircle := by
    have heq := MeasureTheory.integral_sub_left_eq_self
      (fun z : AddCircle T ↦ (TauCeti.fejerKernel n (x₀ - z) : ℂ) * G z)
      AddCircle.haarAddCircle x₀
    simpa only [sub_sub_cancel] using heq.symm
  have h1 : G x₀ = ∫ u : AddCircle T,
      (TauCeti.fejerKernel n u : ℂ) * G x₀ ∂AddCircle.haarAddCircle := by
    have hI : ∫ u : AddCircle T,
        (TauCeti.fejerKernel n u : ℂ) ∂AddCircle.haarAddCircle = 1 := by
      have hint : MeasureTheory.Integrable
          (TauCeti.fejerKernel (T := T) n) AddCircle.haarAddCircle :=
        (TauCeti.continuous_fejerKernel n).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint
      change ∫ u : AddCircle T,
          Complex.ofRealCLM (TauCeti.fejerKernel n u) ∂AddCircle.haarAddCircle = 1
      rw [hcomm, TauCeti.integral_fejerKernel n hn1]
      simp
    rw [MeasureTheory.integral_mul_const, hI, one_mul]
  have hint1 : MeasureTheory.Integrable
      (fun u : AddCircle T ↦ (TauCeti.fejerKernel n u : ℂ) * G (x₀ - u))
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel n)).mul
      (hG_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : MeasureTheory.Integrable
      (fun u : AddCircle T ↦ (TauCeti.fejerKernel n u : ℂ) * G x₀)
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel n)).mul
      continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Complex.dist_eq, hsub]
  conv_lhs => rw [h1, ← MeasureTheory.integral_sub hint1 hint2]
  simp_rw [← mul_sub]
  have hpt (u : AddCircle T) :
      ‖(TauCeti.fejerKernel n u : ℂ) * (G (x₀ - u) - G x₀)‖ ≤
        TauCeti.fejerKernel n u * (ε / 2) + tailC / n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (TauCeti.fejerKernel_nonneg n u)]
    by_cases hu : ‖u‖ < δ
    · have hsmall : ‖G (x₀ - u) - G x₀‖ < ε / 2 := by
        refine lt_of_eq_of_lt (Complex.dist_eq _ _).symm (hcont ?_)
        simpa [dist_eq_norm] using hu
      have h2 : TauCeti.fejerKernel n u * ‖G (x₀ - u) - G x₀‖ ≤
          TauCeti.fejerKernel n u * (ε / 2) :=
        mul_le_mul_of_nonneg_left hsmall.le (TauCeti.fejerKernel_nonneg n u)
      have h3 : 0 ≤ tailC / n := by positivity
      linarith
    · push Not at hu
      have huK : u ∈ K := hu
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hu; linarith
      have hne1 : fourier (T := T) 1 u ≠ 1 :=
        mt (fourier_one_eq_one_iff_eq_zero hT.out.ne' u).mp hu_ne
      have hfk : TauCeti.fejerKernel n u ≤ (4 / n : ℝ) / c :=
        (TauCeti.fejerKernel_le n u hne1).trans
          (div_le_div_of_nonneg_left (by positivity) hc_pos (hc_le u huK))
      have hnorm_diff : ‖G (x₀ - u) - G x₀‖ ≤ 2 * B := by
        calc ‖G (x₀ - u) - G x₀‖ ≤ ‖G (x₀ - u)‖ + ‖G x₀‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hbdd _) (hbdd _)
          _ = 2 * B := by ring
      have h1' : TauCeti.fejerKernel n u * ‖G (x₀ - u) - G x₀‖ ≤ ((4 / n : ℝ) / c) * (2 * B) :=
        mul_le_mul hfk hnorm_diff (norm_nonneg _) (by positivity)
      have h2' : ((4 / n : ℝ) / c) * (2 * B) = tailC / n := by
        dsimp only [tailC]; ring
      have h3' : 0 ≤ TauCeti.fejerKernel n u * (ε / 2) :=
        mul_nonneg (TauCeti.fejerKernel_nonneg n u) (half_pos hε).le
      linarith
  have hint_lhs : MeasureTheory.Integrable
      (fun u : AddCircle T ↦ ‖(TauCeti.fejerKernel n u : ℂ) * (G (x₀ - u) - G x₀)‖)
      AddCircle.haarAddCircle := by
    simpa only [Pi.sub_apply, ← mul_sub] using (hint1.sub hint2).norm
  have hint_rhs : MeasureTheory.Integrable
      (fun u : AddCircle T ↦ TauCeti.fejerKernel n u * (ε / 2) + tailC / n)
      AddCircle.haarAddCircle :=
    (((TauCeti.continuous_fejerKernel n).mul continuous_const).add
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle :
      ‖∫ u : AddCircle T,
          (TauCeti.fejerKernel n u : ℂ) * (G (x₀ - u) - G x₀) ∂AddCircle.haarAddCircle‖ ≤
        ε / 2 + tailC / n := by
    calc ‖∫ u : AddCircle T,
          (TauCeti.fejerKernel n u : ℂ) * (G (x₀ - u) - G x₀) ∂AddCircle.haarAddCircle‖
      _ ≤ ∫ u : AddCircle T,
            ‖(TauCeti.fejerKernel n u : ℂ) * (G (x₀ - u) - G x₀)‖ ∂AddCircle.haarAddCircle :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u : AddCircle T,
            (TauCeti.fejerKernel n u * (ε / 2) + tailC / n) ∂AddCircle.haarAddCircle :=
          MeasureTheory.integral_mono hint_lhs hint_rhs hpt
      _ = (∫ u : AddCircle T, TauCeti.fejerKernel n u ∂AddCircle.haarAddCircle) *
            (ε / 2) + tailC / n := by
          rw [MeasureTheory.integral_add
            (f := fun u : AddCircle T ↦ TauCeti.fejerKernel n u * (ε / 2))
            (g := fun _ : AddCircle T ↦ tailC / n)
            (((TauCeti.continuous_fejerKernel n).mul
              continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (MeasureTheory.integrable_const _),
            MeasureTheory.integral_mul_const, MeasureTheory.integral_const]
          simp
      _ = ε / 2 + tailC / n := by
          rw [TauCeti.integral_fejerKernel n hn1, one_mul]
  have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have htail_lt : tailC / n < ε / 2 := by
    have hlt : 2 * tailC / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith
  linarith

/-- **Scalar Fejér theorem for `2π`-periodic continuous functions**: the Cesàro means of the
Fourier series of `g` converge pointwise to `g x` at every `x : ℝ`. -/
theorem fejer_tendsto_of_continuous_periodic {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n,
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          fourierCoeffReal g k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 (g x)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G : AddCircle (2 * Real.pi) → ℂ := hg_per.lift
  have hG_coe (t : ℝ) : G (t : AddCircle (2 * Real.pi)) = g t := hg_per.lift_coe t
  have hG_cont : Continuous G := continuous_coinduced_dom.mpr hg_cont
  have hfourier (k : ℤ) : fourierCoeff G k = fourierCoeffReal g k := by
    rw [fourierCoeff_eq_intervalIntegral G k (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div,
      Complex.real_smul, Complex.ofReal_inv, fourierCoeffReal_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fourier_coe_apply, smul_eq_mul, hG_coe, mul_comm]
    congr 2
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have heq (n : ℕ) :
      (∫ z : AddCircle (2 * Real.pi),
          (TauCeti.fejerKernel n ((x : AddCircle (2 * Real.pi)) - z) : ℂ) * G z
            ∂AddCircle.haarAddCircle) =
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          fourierCoeffReal g k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [integral_fejerKernel_mul_eq G hG_cont x n]
    simp_rw [hfourier, show ∀ k : ℤ,
      (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * (x : ℂ) by
      intro k
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]]
  rw [← hG_coe x]
  exact (integral_fejerKernel_mul_tendsto G hG_cont x).congr heq

/-! ### 2. Fourier coefficients of iterated derivatives -/

private theorem fourierCoeffReal_deriv {g : ℝ → ℂ} (hg_diff : Differentiable ℝ g)
    (hg_cont : Continuous (deriv g)) (hg_per : Function.Periodic g (2 * Real.pi)) (k : ℤ) :
    fourierCoeffReal (deriv g) k = (Complex.I * (k : ℂ)) * fourierCoeffReal g k := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))
  let u' : ℝ → ℂ := fun t ↦
    -(Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (k : ℂ) * (s : ℂ)))
        (-(Complex.I * (k : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [mul_assoc] using (h1.const_mul (-(Complex.I * (k : ℂ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by ring)
    have hcexp := hlin.cexp
    simpa [u, u', mul_comm (Complex.exp _)] using hcexp
  have hu'_cont : Continuous u' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal).neg)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
    (u := u) (v := g) (u' := u') (v' := deriv g)
    (fun t _ ↦ hu_deriv t) (fun t _ ↦ (hg_diff t).hasDerivAt)
    (hu'_cont.intervalIntegrable (-Real.pi) Real.pi)
    (hg_cont.intervalIntegrable (-Real.pi) Real.pi)
  have hper_g : g Real.pi = g (-Real.pi) := by
    have harg : Real.pi = -Real.pi + 2 * Real.pi := by ring
    conv_lhs => rw [harg]
    exact hg_per (-Real.pi)
  have hper_u : u Real.pi = u (-Real.pi) := by
    dsimp only [u]
    have harg : -(Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        -(Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) +
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hbd : u Real.pi * g Real.pi - u (-Real.pi) * g (-Real.pi) = 0 := by
    rw [hper_g, hper_u, sub_self]
  rw [hbd, zero_sub] at hibp
  have hint_lhs :
      (∫ t in (-Real.pi)..Real.pi, deriv g t * u t) =
        ∫ t in (-Real.pi)..Real.pi, u t * deriv g t := by
    refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hint_rhs :
      -(∫ t in (-Real.pi)..Real.pi, u' t * g t) =
        (Complex.I * (k : ℂ)) * ∫ t in (-Real.pi)..Real.pi, g t * u t := by
    have hfun : (fun t : ℝ ↦ u' t * g t) =
        fun t : ℝ ↦ (-(Complex.I * (k : ℂ))) * (g t * u t) := by
      ext t; dsimp only [u', u]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  rw [fourierCoeffReal_def, fourierCoeffReal_def]
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi, deriv g t * u t =
    (Complex.I * (k : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g t * u t)
  rw [hint_lhs, hibp, hint_rhs]
  ring

/-- **Fourier coefficient of the `j`-th derivative**: for `f ∈ C^j(ℝ)` `2π`-periodic,
`fourierCoeffReal (iteratedDeriv j f) k = (Complex.I * k) ^ j * fourierCoeffReal f k`. -/
theorem fourierCoeffReal_iteratedDeriv {f : ℝ → ℂ} {j : ℕ}
    (hf_diff : ContDiff ℝ j f) (hf_per : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    fourierCoeffReal (iteratedDeriv j f) k =
      (Complex.I * (k : ℂ)) ^ j * fourierCoeffReal f k := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hf_j : ContDiff ℝ j f := hf_diff.of_le (by exact_mod_cast Nat.le_succ j)
    have hcont_succ : Continuous (iteratedDeriv (j + 1) f) :=
      hf_diff.continuous_iteratedDeriv' (j + 1)
    have hdiff_j : Differentiable ℝ (iteratedDeriv j f) :=
      hf_diff.differentiable_iteratedDeriv j (by exact_mod_cast j.lt_succ_self)
    have hderiv :
        fourierCoeffReal (deriv (iteratedDeriv j f)) k =
          (Complex.I * (k : ℂ)) * fourierCoeffReal (iteratedDeriv j f) k :=
      fourierCoeffReal_deriv hdiff_j (by rwa [← iteratedDeriv_succ])
        (hf_per.iteratedDeriv j) k
    rw [iteratedDeriv_succ, hderiv, ih hf_j, pow_succ']
    ring

/-! ### 3. Exponential of an upper Jordan block -/

/-- Entrywise formula for the matrix exponential of `c • Matrix.upperJordanBlock m μ`. -/
theorem exp_smul_upperJordanBlock_apply (c μ : ℂ) (m : ℕ) (i j : Fin m) :
    NormedSpace.exp (c • Matrix.upperJordanBlock m μ) i j =
      if (i : ℕ) ≤ j then
        (c ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℂ)) * Complex.exp (c * μ)
      else 0 := by
  let S : Matrix (Fin m) (Fin m) ℂ := (c * μ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  let T : Matrix (Fin m) (Fin m) ℂ :=
    (TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) ℂ)
  let N : Matrix (Fin m) (Fin m) ℂ := c • T
  have hsplit : c • Matrix.upperJordanBlock m μ = S + N := by
    rw [Matrix.upperJordanBlock_eq_algebraMap_add, Algebra.algebraMap_eq_smul_one, smul_add,
      smul_smul]
  have hcomm : Commute S N := (Commute.one_left N).smul_left (c * μ)
  have hexp_add : NormedSpace.exp (S + N) = NormedSpace.exp S * NormedSpace.exp N :=
    Matrix.exp_add_of_commute S N hcomm
  have hexp_S : NormedSpace.exp S = Complex.exp (c * μ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hterm (k : ℕ) : (k.factorial⁻¹ : ℂ) • S ^ k =
        ((k.factorial⁻¹ : ℂ) * (c * μ) ^ k) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      dsimp only [S]
      rw [smul_pow, one_pow, smul_smul]
    simp_rw [hterm]
    let L : ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Matrix (Fin m) (Fin m) ℂ)
    have hsum_c : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * (c * μ) ^ k)
        (Complex.exp (c * μ)) := by
      have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * μ)
      rw [← Complex.exp_eq_exp_ℂ] at hs
      simpa [smul_eq_mul] using hs
    exact (hsum_c.map L L.continuous).tsum_eq
  have hT_eq : T = Matrix.upperJordanBlock m (0 : ℂ) := by
    dsimp only [T]
    rw [Matrix.upperJordanBlock_eq_algebraMap_add]
    simp
  have hT_pow_zero {k : ℕ} (hk : m ≤ k) : T ^ k = 0 := by
    rw [hT_eq]
    ext a b
    rw [Matrix.upperJordanBlock_pow_apply, Matrix.zero_apply]
    split_ifs with hab
    · have hne : k - ((b : ℕ) - a) ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    · rfl
  have hexp_N : NormedSpace.exp N =
      ∑ k ∈ Finset.range m, ((k.factorial⁻¹ : ℂ) * c ^ k) • T ^ k := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hterm (k : ℕ) : (k.factorial⁻¹ : ℂ) • N ^ k = ((k.factorial⁻¹ : ℂ) * c ^ k) • T ^ k := by
      dsimp only [N]
      rw [smul_pow, smul_smul]
    simp_rw [hterm]
    rw [tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [hT_pow_zero hk, smul_zero]
  have hsum_apply :
      (∑ k ∈ Finset.range m, ((k.factorial⁻¹ : ℂ) * c ^ k) • T ^ k) i j =
        if (i : ℕ) ≤ j then (((j : ℕ) - i).factorial⁻¹ : ℂ) * c ^ ((j : ℕ) - i) else 0 := by
    rw [hT_eq, Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.upperJordanBlock_pow_apply]
    by_cases hij : (i : ℕ) ≤ j
    · simp only [hij, ↓reduceIte]
      have hlt : (j : ℕ) - i < m := by omega
      rw [Finset.sum_eq_single ((j : ℕ) - i)]
      · simp
      · intro k _ hkne
        have hzero : (k.choose ((j : ℕ) - i) : ℂ) * (0 : ℂ) ^ (k - ((j : ℕ) - i)) = 0 := by
          rcases lt_or_gt_of_ne hkne with hlt' | hgt'
          · simp [Nat.choose_eq_zero_of_lt hlt']
          · have hpos : k - ((j : ℕ) - i) ≠ 0 := by omega
            simp [zero_pow hpos]
        rw [hzero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hlt) hmem
    · simp [hij]
  rw [hsplit, hexp_add, hexp_S, hexp_N, smul_mul_assoc, one_mul, Matrix.smul_apply, hsum_apply]
  by_cases hij : (i : ℕ) ≤ j
  · simp only [hij, ↓reduceIte, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  · simp [hij]

/-! ### 4. Basis-independence of `primaryMatrixFun` -/

private theorem pow_dvd_iterate_derivative_of_pow_dvd {a : ℂ} {p : ℂ[X]} :
    ∀ m K : ℕ, m ≤ K → (Polynomial.X - Polynomial.C a) ^ K ∣ p →
      (Polynomial.X - Polynomial.C a) ^ (K - m) ∣ Polynomial.derivative^[m] p
  | 0, _, _, hp => by simpa using hp
  | m + 1, K, hmK, hp => by
    have ih := pow_dvd_iterate_derivative_of_pow_dvd m K (Nat.le_of_succ_le hmK) hp
    set r := K - (m + 1)
    have hKm : K - m = r + 1 := by omega
    rw [hKm] at ih
    obtain ⟨s, hs⟩ := ih
    rw [Function.iterate_succ_apply', hs, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hdx : Polynomial.derivative (Polynomial.X - Polynomial.C a) = 1 := by simp
    rw [hdx, mul_one, show r + 1 - 1 = r by omega]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) s
    · rw [pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem eval_iterate_derivative_eq_zero_of_pow_dvd {a : ℂ} {N m : ℕ} {p : ℂ[X]}
    (hm : m < N) (hdvd : (Polynomial.X - Polynomial.C a) ^ N ∣ p) :
    (Polynomial.derivative^[m] p).eval a = 0 := by
  have hd := pow_dvd_iterate_derivative_of_pow_dvd m N hm.le hdvd
  have h1 : Polynomial.X - Polynomial.C a ∣ (Polynomial.X - Polynomial.C a) ^ (N - m) := by
    rw [show N - m = (N - m - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left _ _
  have h2 : Polynomial.X - Polynomial.C a ∣ Polynomial.derivative^[m] p := h1.trans hd
  obtain ⟨s, hs⟩ := h2
  rw [hs, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul]

private theorem iterate_derivative_C_mul (m : ℕ) (c : ℂ) (p : ℂ[X]) :
    Polynomial.derivative^[m] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[m] p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Polynomial.derivative_C_mul, ih]

private theorem iterate_derivative_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℂ[X]) :
    Polynomial.derivative^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[m] (f i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem iterate_derivative_X_sub_C_pow_self (a : ℂ) :
    ∀ k : ℕ, Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ k) =
      Polynomial.C (k.factorial : ℂ)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply, Polynomial.derivative_pow]
    have hdx : Polynomial.derivative (Polynomial.X - Polynomial.C a) = 1 := by simp
    rw [hdx, mul_one, show k + 1 - 1 = k by omega,
      iterate_derivative_C_mul, iterate_derivative_X_sub_C_pow_self a k, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

private theorem exists_polynomial_hermite (S : Finset ℂ) (N : ℕ) (val : ℂ → ℕ → ℂ) :
    ∃ q : ℂ[X], ∀ a ∈ S, ∀ m < N, (Polynomial.derivative^[m] q).eval a = val a m := by
  let qLocal (a : ℂ) : ℂ[X] :=
    ∑ k ∈ Finset.range N,
      Polynomial.C (val a k / (k.factorial : ℂ)) * (Polynomial.X - Polynomial.C a) ^ k
  have hLocal (a : ℂ) {m : ℕ} (hm : m < N) :
      (Polynomial.derivative^[m] (qLocal a)).eval a = val a m := by
    dsimp only [qLocal]
    rw [iterate_derivative_sum]
    have heval_sum (s : Finset ℕ) (g : ℕ → ℂ[X]) :
        (∑ k ∈ s, g k).eval a = ∑ k ∈ s, (g k).eval a :=
      map_sum (Polynomial.evalRingHom a) g s
    simp_rw [iterate_derivative_C_mul, heval_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single m]
    · rw [iterate_derivative_X_sub_C_pow_self, Polynomial.eval_C]
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact div_mul_cancel₀ _ hfac
    · intro k hk hkm
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · have hdeg : ((Polynomial.X - Polynomial.C a) ^ k).natDegree < m := by
          have h1 : ((Polynomial.X - Polynomial.C a) ^ k).natDegree ≤ k :=
            (Polynomial.natDegree_pow_le).trans (by simp)
          exact lt_of_le_of_lt h1 hlt
        rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, mul_zero]
      · rw [eval_iterate_derivative_eq_zero_of_pow_dvd hgt (dvd_refl _), mul_zero]
    · intro hm_not
      exact absurd (Finset.mem_range.mpr hm) hm_not
  let I : S → Ideal ℂ[X] := fun a ↦ Ideal.span {(Polynomial.X - Polynomial.C a.1) ^ N}
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hbase : IsCoprime (Polynomial.X - Polynomial.C a.1) (Polynomial.X - Polynomial.C b.1) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hbase.pow)
  let e := Ideal.quotientInfRingEquivPiQuotient I hcop
  obtain ⟨q₀, hq₀⟩ := e.surjective (fun a : S ↦ Ideal.Quotient.mk (I a) (qLocal a.1))
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q₀
  refine ⟨q, fun a ha m hm ↦ ?_⟩
  have hmk : Ideal.Quotient.mk (I ⟨a, ha⟩) q = Ideal.Quotient.mk (I ⟨a, ha⟩) (qLocal a) := by
    have hfun := congrFun hq₀ ⟨a, ha⟩
    simpa [e, Ideal.quotientInfRingEquivPiQuotient_mk_apply] using hfun
  have hdvd : (Polynomial.X - Polynomial.C a) ^ N ∣ q - qLocal a := by
    rw [← Ideal.mem_span_singleton]
    exact (Ideal.Quotient.eq (I := I ⟨a, ha⟩)).mp hmk
  have hzero := eval_iterate_derivative_eq_zero_of_pow_dvd hm hdvd
  have hsub : Polynomial.derivative^[m] (q - qLocal a) =
      Polynomial.derivative^[m] q - Polynomial.derivative^[m] (qLocal a) := by
    clear hmk hdvd hzero hq₀ hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sub]
  rw [hsub, Polynomial.eval_sub, sub_eq_zero] at hzero
  exact hzero.trans (hLocal a hm)

private def conjAlgEquiv {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun M := P.val * M * P.inv
  invFun M := P.inv * M * P.val
  left_inv M := by simp [mul_assoc]
  right_inv M := by simp [mul_assoc]
  map_mul' M N := by
    simp only [mul_assoc]
    congr 2
    rw [← mul_assoc P.inv P.val (N * P.inv), P.inv_val, one_mul]
  map_add' M N := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, P.val_inv]

private theorem aeval_jordanNormalMatrix_eq_sigmaBlockDiag {p d : ℕ} (r : Fin p → ℕ)
    (μ : Fin p → ℝ) (hsum : ∑ i, r i = d) (f : ℝ → ℂ) (q : ℂ[X])
    (hq : ∀ i : Fin p, ∀ m < r i,
      (Polynomial.derivative^[m] q).eval (μ i : ℂ) = iteratedDeriv m f (μ i)) :
    Polynomial.aeval (Matrix.jordanNormalMatrix r (fun i ↦ (μ i : ℂ)) hsum) q =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFun f (r i) (μ i)) := by
  rw [Matrix.aeval_jordanNormalMatrix]
  refine congrArg (Matrix.sigmaBlockDiag r hsum) (funext fun i ↦ ?_)
  ext a b
  rw [jordanBlockFun_apply]
  by_cases hab : (a : ℕ) ≤ b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
      Matrix.aeval_upperJordanBlock_charZero_apply (r i) (μ i : ℂ) q hab]
    have hlt : (b : ℕ) - a < r i := by omega
    rw [hq i ((b : ℕ) - a) hlt]
  · have hgt : (b : ℕ) < a := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
      Matrix.aeval_upperJordanBlock_apply_of_gt (r i) (μ i : ℂ) q hgt]

private theorem im_eq_zero_of_isSimilar_jordanNormalMatrix {d p : ℕ}
    {X : Matrix (Fin d) (Fin d) ℂ} (hspec : ∀ z ∈ spectrum ℂ X, z.im = 0)
    {r : Fin p → ℕ} {μ : Fin p → ℂ} {hsum : ∑ i, r i = d}
    (hr : ∀ i, 0 < r i)
    (hsim : Matrix.IsSimilar X (Matrix.jordanNormalMatrix r μ hsum)) (i : Fin p) :
    (μ i).im = 0 := by
  have heigJ : Module.End.HasEigenvalue (Matrix.jordanNormalMatrix r μ hsum).mulVecLin (μ i) :=
    (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr ⟨i, rfl⟩
  have heigX : Module.End.HasEigenvalue X.mulVecLin (μ i) :=
    (hsim.hasEigenvalue_iff (μ i)).mpr heigJ
  have hmem_lin : μ i ∈ spectrum ℂ X.mulVecLin := heigX.mem_spectrum
  have hlin_eq : Matrix.toLinAlgEquiv' X = X.mulVecLin := by
    ext v k
    simp [Matrix.toLinAlgEquiv'_apply]
  rw [← hlin_eq, AlgEquiv.spectrum_eq] at hmem_lin
  exact hspec (μ i) hmem_lin

/-- **Basis-independence of `primaryMatrixFun`**: for any matrix `X` with real eigenvalues and any
Jordan decomposition `P * X * P⁻¹ = J`, `primaryMatrixFun f X = P⁻¹ * f(J) * P`. -/
theorem primaryMatrixFun_eq_conj_jordan {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hspec : ∀ z ∈ spectrum ℂ X, z.im = 0) (f : ℝ → ℂ)
    {p : ℕ} {r : Fin p → ℕ} {μ : Fin p → ℝ} (hsum : ∑ i, r i = d)
    (hr : ∀ i, 0 < r i) (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (hconj : P.val * X * P.inv = Matrix.jordanNormalMatrix r (fun i ↦ (μ i : ℂ)) hsum) :
    primaryMatrixFun f X =
      P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFun f (r i) (μ i)) * P.val := by
  obtain ⟨p₀, r₀, μ₀, hsum₀, P₀, hpos₀, hconj₀, hpmf⟩ := primaryMatrixFun_exists_jordan f X
  have hre₀ : ∀ i : Fin p₀, (((μ₀ i).re : ℝ) : ℂ) = μ₀ i := fun i ↦ by
    have him : (μ₀ i).im = 0 :=
      im_eq_zero_of_isSimilar_jordanNormalMatrix hspec hpos₀ ⟨P₀, hconj₀⟩ i
    exact Complex.ext rfl him.symm
  have hconj₀' : P₀.val * X * P₀.inv =
      Matrix.jordanNormalMatrix r₀ (fun i ↦ (((μ₀ i).re : ℝ) : ℂ)) hsum₀ := by
    simpa [hre₀] using hconj₀
  let S : Finset ℂ := Finset.univ.image (fun j : Fin p₀ ↦ (((μ₀ j).re : ℝ) : ℂ))
  obtain ⟨q, hq⟩ := exists_polynomial_hermite S d (fun z m ↦ iteratedDeriv m f z.re)
  have hq₀ : ∀ i : Fin p₀, ∀ m < r₀ i,
      (Polynomial.derivative^[m] q).eval (((μ₀ i).re : ℝ) : ℂ) =
        iteratedDeriv m f (μ₀ i).re := by
    intro i m hm
    have hmem : (((μ₀ i).re : ℝ) : ℂ) ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hmd : m < d := lt_of_lt_of_le hm
      (hsum₀ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    simpa using hq _ hmem m hmd
  have hq₁ : ∀ i : Fin p, ∀ m < r i,
      (Polynomial.derivative^[m] q).eval (μ i : ℂ) = iteratedDeriv m f (μ i) := by
    intro i m hm
    have heigJ : Module.End.HasEigenvalue
        (Matrix.jordanNormalMatrix r (fun k ↦ (μ k : ℂ)) hsum).mulVecLin (μ i : ℂ) :=
      (Matrix.hasEigenvalue_jordanNormalMatrix_iff r (fun k ↦ (μ k : ℂ)) hsum hr (μ i : ℂ)).mpr
        ⟨i, rfl⟩
    have heigX : Module.End.HasEigenvalue X.mulVecLin (μ i : ℂ) :=
      (Matrix.IsSimilar.hasEigenvalue_iff ⟨P, hconj⟩ (μ i : ℂ)).mpr heigJ
    have heigJ₀ : Module.End.HasEigenvalue
        (Matrix.jordanNormalMatrix r₀ (fun k ↦ (((μ₀ k).re : ℝ) : ℂ)) hsum₀).mulVecLin
          (μ i : ℂ) :=
      (Matrix.IsSimilar.hasEigenvalue_iff ⟨P₀, hconj₀'⟩ (μ i : ℂ)).mp heigX
    obtain ⟨j, hj⟩ :=
      (Matrix.hasEigenvalue_jordanNormalMatrix_iff r₀
        (fun k ↦ (((μ₀ k).re : ℝ) : ℂ)) hsum₀ hpos₀ (μ i : ℂ)).mp heigJ₀
    have hmem : (μ i : ℂ) ∈ S := hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hmd : m < d := lt_of_lt_of_le hm
      (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    simpa using hq _ hmem m hmd
  have hLHS : Polynomial.aeval X q = primaryMatrixFun f X := by
    have haeval : (conjAlgEquiv P₀) (Polynomial.aeval X q) =
        Polynomial.aeval ((conjAlgEquiv P₀) X) q :=
      (Polynomial.aeval_algHom_apply (conjAlgEquiv P₀).toAlgHom X q).symm
    change P₀.val * Polynomial.aeval X q * P₀.inv = Polynomial.aeval (P₀.val * X * P₀.inv) q
      at haeval
    rw [hconj₀', aeval_jordanNormalMatrix_eq_sigmaBlockDiag r₀ (fun i ↦ (μ₀ i).re) hsum₀ f q hq₀]
      at haeval
    calc Polynomial.aeval X q
      _ = P₀.inv * (P₀.val * Polynomial.aeval X q * P₀.inv) * P₀.val := by simp [mul_assoc]
      _ = primaryMatrixFun f X := by rw [haeval, ← hpmf]
  have hRHS : Polynomial.aeval X q =
      P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFun f (r i) (μ i)) * P.val := by
    have haeval : (conjAlgEquiv P) (Polynomial.aeval X q) =
        Polynomial.aeval ((conjAlgEquiv P) X) q :=
      (Polynomial.aeval_algHom_apply (conjAlgEquiv P).toAlgHom X q).symm
    change P.val * Polynomial.aeval X q * P.inv = Polynomial.aeval (P.val * X * P.inv) q at haeval
    rw [hconj, aeval_jordanNormalMatrix_eq_sigmaBlockDiag r μ hsum f q hq₁] at haeval
    calc Polynomial.aeval X q
      _ = P.inv * (P.val * Polynomial.aeval X q * P.inv) * P.val := by simp [mul_assoc]
      _ = P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFun f (r i) (μ i)) * P.val := by
          rw [haeval]
  exact hLHS.symm.trans hRHS

/-! ### 5. Proposition 3.6: Fejér's theorem for matrix Fourier series -/

private theorem exp_conj_units {d : ℕ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (P.inv * A * P.val) = P.inv * NormedSpace.exp A * P.val :=
  Matrix.exp_units_conj' P A

private theorem exp_sigmaBlockDiag {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    NormedSpace.exp (Matrix.sigmaBlockDiag r hsum B) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (B i)) := by
  have hps (M : ℕ) :
      (∑ m ∈ Finset.range M, (m.factorial⁻¹ : ℂ) • (Matrix.sigmaBlockDiag r hsum B) ^ m) =
        Matrix.sigmaBlockDiag r hsum
          (fun i ↦ ∑ m ∈ Finset.range M, (m.factorial⁻¹ : ℂ) • B i ^ m) := by
    have hpow (m : ℕ) :
        (m.factorial⁻¹ : ℂ) • (Matrix.sigmaBlockDiag r hsum B) ^ m =
          Matrix.sigmaBlockDiag r hsum (fun i ↦ (m.factorial⁻¹ : ℂ) • B i ^ m) := by
      rw [← Matrix.sigmaBlockDiag_pow, ← Matrix.sigmaBlockDiag_smul]
      rfl
    simp_rw [hpow]
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (Matrix.sigmaBlockDiag_zero r hsum).symm
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ← Matrix.sigmaBlockDiag_add]
      congr 1
      ext i a b
      simp [Finset.sum_range_succ]
  have hLHS : Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
        (m.factorial⁻¹ : ℂ) • (Matrix.sigmaBlockDiag r hsum B) ^ m)
      atTop (𝓝 (NormedSpace.exp (Matrix.sigmaBlockDiag r hsum B))) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      (Matrix.sigmaBlockDiag r hsum B)).tendsto_sum_nat
  have hRHS_block (i : Fin p) : Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range M, (m.factorial⁻¹ : ℂ) • B i ^ m)
      atTop (𝓝 (NormedSpace.exp (B i))) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (B i)).tendsto_sum_nat
  let Φ : (∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := Matrix.sigmaBlockDiag r hsum
      map_add' := Matrix.sigmaBlockDiag_add r hsum
      map_smul' := Matrix.sigmaBlockDiag_smul r hsum }
  have hRHS_pi : Tendsto
      (fun M : ℕ ↦ fun i : Fin p ↦ ∑ m ∈ Finset.range M, (m.factorial⁻¹ : ℂ) • B i ^ m)
      atTop (𝓝 (fun i : Fin p ↦ NormedSpace.exp (B i))) :=
    tendsto_pi_nhds.mpr hRHS_block
  have hRHS : Tendsto
      (fun M : ℕ ↦ Matrix.sigmaBlockDiag r hsum
        (fun i ↦ ∑ m ∈ Finset.range M, (m.factorial⁻¹ : ℂ) • B i ^ m))
      atTop (𝓝 (Matrix.sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (B i)))) :=
    Φ.continuous_of_finiteDimensional.continuousAt.tendsto.comp hRHS_pi
  exact tendsto_nhds_unique hLHS (hRHS.congr fun M ↦ (hps M).symm)

private theorem matrix_eq_sum_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    A = ∑ a : Fin m, ∑ b : Fin m, A a b • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp only [true_and, ite_eq_right_iff]
      intro hb
      exact absurd hb hbj
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [ite_eq_right_iff, and_imp]
    intro ha _
    exact absurd ha hai
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem tendsto_sum_finset {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {l : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_matrix_of_entrywise {m : ℕ} {M : ℕ → Matrix (Fin m) (Fin m) ℂ}
    {L : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ a b : Fin m, Tendsto (fun n ↦ M n a b) atTop (𝓝 (L a b))) :
    Tendsto M atTop (𝓝 L) := by
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ a : Fin m, ∑ b : Fin m, M n a b • Matrix.single a b (1 : ℂ))
      atTop (𝓝 (∑ a : Fin m, ∑ b : Fin m, L a b • Matrix.single a b (1 : ℂ))) := by
    refine tendsto_sum_finset Finset.univ fun a _ ↦
      tendsto_sum_finset Finset.univ fun b _ ↦ ?_
    exact (h a b).smul tendsto_const_nhds
  simpa only [← matrix_eq_sum_single] using hsum

/-- **Proposition 3.6 (`prop:sylvester_Cesaro`, Fejér's theorem for matrix Fourier series)**:
if `X : Matrix (Fin d) (Fin d) ℂ` has all eigenvalues real and `f : ℝ → ℂ` is `ContDiff ℝ (d - 1) f`
and `2π`-periodic, then the Cesàro means of `∑_{k} \widehat{f}(k) e^{ikX}` converge to
`primaryMatrixFun f X`. -/
theorem fejer_matrix_fourier_tendsto {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℂ} (hspec : ∀ z ∈ spectrum ℂ X, z.im = 0)
    {f : ℝ → ℂ} (hf_diff : ContDiff ℝ (d - 1) f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n,
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          fourierCoeffReal f k • NormedSpace.exp ((Complex.I * (k : ℂ)) • X))
      atTop (𝓝 (primaryMatrixFun f X)) := by
  obtain ⟨p, r, μ₀, hsum, P, hpos, hconj₀, hpmf⟩ := primaryMatrixFun_exists_jordan f X
  let μ : Fin p → ℝ := fun i ↦ (μ₀ i).re
  have hre : ∀ i : Fin p, ((μ i : ℝ) : ℂ) = μ₀ i := fun i ↦ by
    have him : (μ₀ i).im = 0 :=
      im_eq_zero_of_isSimilar_jordanNormalMatrix hspec hpos ⟨P, hconj₀⟩ i
    exact Complex.ext rfl him.symm
  have hconj : P.val * X * P.inv = Matrix.jordanNormalMatrix r (fun i ↦ (μ i : ℂ)) hsum := by
    simpa [hre] using hconj₀
  have hX : X = P.inv * Matrix.jordanNormalMatrix r (fun i ↦ (μ i : ℂ)) hsum * P.val := by
    calc X = P.inv * (P.val * X * P.inv) * P.val := by simp [mul_assoc]
      _ = P.inv * Matrix.jordanNormalMatrix r (fun i ↦ (μ i : ℂ)) hsum * P.val := by rw [hconj]
  have hexp_X (k : ℤ) :
      NormedSpace.exp ((Complex.I * (k : ℂ)) • X) =
        P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦
          NormedSpace.exp ((Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ))) *
          P.val := by
    have hsmul : (Complex.I * (k : ℂ)) • X =
        P.inv * ((Complex.I * (k : ℂ)) •
          Matrix.jordanNormalMatrix r (fun i ↦ (μ i : ℂ)) hsum) * P.val := by
      rw [hX, ← smul_mul_assoc, ← mul_smul_comm]
    rw [hsmul, exp_conj_units, Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_smul]
    change P.inv * NormedSpace.exp (Matrix.sigmaBlockDiag r hsum
      (fun i ↦ (Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ))) * P.val = _
    rw [exp_sigmaBlockDiag]
  let Ψ : (∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun B ↦ P.inv * Matrix.sigmaBlockDiag r hsum B * P.val
      map_add' := fun A B ↦ by
        rw [Matrix.sigmaBlockDiag_add, mul_add, add_mul]
      map_smul' := fun c A ↦ by
        rw [Matrix.sigmaBlockDiag_smul, mul_smul_comm, smul_mul_assoc]
        rfl }
  have hrew (n : ℕ) :
      ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          fourierCoeffReal f k • NormedSpace.exp ((Complex.I * (k : ℂ)) • X) =
        Ψ (fun i ↦ ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          fourierCoeffReal f k •
            NormedSpace.exp ((Complex.I * (k : ℂ)) •
              Matrix.upperJordanBlock (r i) (μ i : ℂ))) := by
    simp_rw [hexp_X]
    change ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        fourierCoeffReal f k • Ψ (fun i ↦ NormedSpace.exp
          ((Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ))) = _
    simp only [← map_smul, ← map_sum]
    congr 1
    ext i a b
    simp
  have hblock (i : Fin p) : Tendsto
      (fun n : ℕ ↦ ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        fourierCoeffReal f k •
          NormedSpace.exp ((Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ)))
      atTop (𝓝 (jordanBlockFun f (r i) (μ i))) := by
    refine tendsto_matrix_of_entrywise fun a b ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, jordanBlockFun_apply]
    by_cases hab : (a : ℕ) ≤ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
      set j : ℕ := (b : ℕ) - a
      have hj_le : j ≤ d - 1 := by
        have hri : r i ≤ d :=
          hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hb : (b : ℕ) < r i := b.isLt
        omega
      have hj_le' : (j : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) - 1 := by
        have hri : r i ≤ d :=
          hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hd0 : d ≠ 0 := by
          have hb : (b : ℕ) < r i := b.isLt
          omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        subst hk
        have hsub : ((k + 1 : ℕ) : WithTop ℕ∞) - 1 = (k : WithTop ℕ∞) := by norm_cast
        rw [Nat.succ_eq_add_one, hsub]
        exact_mod_cast (by omega : j ≤ k)
      have hf_j : ContDiff ℝ j f := hf_diff.of_le hj_le'
      have hterm (k : ℤ) :
          fourierCoeffReal f k *
              NormedSpace.exp ((Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ))
                a b =
            ((j.factorial : ℂ)⁻¹) *
              (fourierCoeffReal (iteratedDeriv j f) k *
                Complex.exp (Complex.I * (k : ℂ) * (μ i : ℂ))) := by
        rw [exp_smul_upperJordanBlock_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
          fourierCoeffReal_iteratedDeriv hf_j hf_per k]
        change fourierCoeffReal f k *
            ((Complex.I * (k : ℂ)) ^ j / (j.factorial : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (μ i : ℂ))) = _
        rw [div_eq_mul_inv]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have heq_fn : (fun n : ℕ ↦ ((n : ℂ)⁻¹) *
          ((j.factorial : ℂ)⁻¹ * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            fourierCoeffReal (iteratedDeriv j f) k *
              Complex.exp (Complex.I * (k : ℂ) * (μ i : ℂ)))) =
          fun n : ℕ ↦ ((j.factorial : ℂ)⁻¹) * (((n : ℂ)⁻¹) *
            ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
              fourierCoeffReal (iteratedDeriv j f) k *
                Complex.exp (Complex.I * (k : ℂ) * (μ i : ℂ))) := by
        ext n; ring
      rw [heq_fn, div_eq_inv_mul]
      exact tendsto_const_nhds.mul
        (fejer_tendsto_of_continuous_periodic (hf_j.continuous_iteratedDeriv' j)
          (hf_per.iteratedDeriv j) (μ i))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      have hzero (n : ℕ) :
          ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            fourierCoeffReal f k *
              NormedSpace.exp ((Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ))
                a b = 0 := by
        simp [exp_smul_upperJordanBlock_apply, hab]
      simp_rw [hzero]
      exact tendsto_const_nhds
  have hpi : Tendsto
      (fun n : ℕ ↦ fun i : Fin p ↦ ((n : ℂ)⁻¹) • ∑ m ∈ Finset.range n,
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          fourierCoeffReal f k •
            NormedSpace.exp ((Complex.I * (k : ℂ)) • Matrix.upperJordanBlock (r i) (μ i : ℂ)))
      atTop (𝓝 (fun i : Fin p ↦ jordanBlockFun f (r i) (μ i))) :=
    tendsto_pi_nhds.mpr hblock
  have htend_Ψ := Ψ.continuous_of_finiteDimensional.continuousAt.tendsto.comp hpi
  rw [hpmf]
  exact htend_Ψ.congr fun n ↦ (hrew n).symm

end Papers.arxiv_2405_19713

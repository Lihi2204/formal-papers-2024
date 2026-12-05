module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2404_11902.HMinus

import PaperLib.Analysis.MellinTransform.Differential
import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2404_11902.HilbertPolyaSpace
import Papers.arxiv_2404_11902.MellinKernels

/-!
# Mellin Representation and Contour Shift for $Z^{-1}F$ on $\mathcal{H}_-$

This module establishes the Mellin representation and vertical contour shift to $\mathrm{Re}\,s = 1$
of the Möbius inverse $Z^{-1}F$ for $F \in \mathcal{H}_-$, used in the proofs of Lemma 2.1
and Theorem 1.1 of Xian-Jin Li, *"On the spectrum of a differential operator on a
Hilbert–Pólya space"* (`arXiv:2404.11902`):

## Main declarations

* `norm_zetaInv_le_rpow`, `continuousOn_zetaInv_Ioi`: polynomial decay at $+\infty$ and
  continuity on $(0, \infty)$ for `zetaInv F` when `IsHMinus F`.
* `mellinConvergent_zetaInv`, `mellin_zetaInv_eq_div_riemannZeta`: convergence and identity
  `mellin (zetaInv F) s = mellin F s / riemannZeta s` for `1 < s.re`.
* `zetaInv_eq_mellinInv_one_div_riemannZeta`: contour shift from $\mathrm{Re}\,s = 3$ to
  $\mathrm{Re}\,s = 1$ expressing `zetaInv F x` as the vertical inverse Mellin transform of
  `mellin F s / riemannZeta s` along $\mathrm{Re}\,s = 1$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Pointwise Decay, Continuity, and Mellin Transform of $Z^{-1}F$ -/

private lemma norm_moebius_mul_le (n : ℕ+) (z : ℂ) :
    ‖(ArithmeticFunction.moebius n : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_intCast]
  have hmoeb : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  exact mul_le_of_le_one_left (norm_nonneg _) hmoeb

/-- Rapid power decay `‖zetaInv F x‖ ≤ C * x ^ (-max α 2)` on `(0, ∞)` for `IsHMinus F`. -/
theorem norm_zetaInv_le_rpow {F : ℝ → ℂ} (hF : IsHMinus F) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ‖zetaInv F x‖ ≤ C * x ^ (-max α 2) := by
  set β : ℝ := max α 2
  have hβ2 : (2 : ℝ) ≤ β := le_max_right α 2
  obtain ⟨C₀, hC₀, hbd⟩ := hF.norm_mul_rpow_le β
  have hsum : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-β)) :=
    summable_pnat_rpow_neg_two.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun n ↦ Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr n.pos) (by linarith))
  refine ⟨C₀ * ∑' n : ℕ+, (n : ℝ) ^ (-β),
    mul_pos hC₀ (hsum.tsum_pos (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 1
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (1 : ℕ+).pos) (-β))), fun x hx ↦ ?_⟩
  rw [zetaInv_apply_pos hx]
  have hterm : ∀ n : ℕ+, ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖ ≤
      (C₀ * x ^ (-β)) * (n : ℝ) ^ (-β) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx
    refine (norm_moebius_mul_le n _).trans ?_
    have h1 : ‖F ((n : ℝ) * x)‖ ≤ C₀ * ((n : ℝ) * x) ^ (-β) := by
      rw [Real.rpow_neg hnx_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hnx_pos _)]
      exact hbd _ hnx_pos
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hn_pos.le hx.le]; ring
  have hsum_norm : Summable (fun n : ℕ+ ↦ ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖) :=
    (hsum.mul_left (C₀ * x ^ (-β))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine (hsum_norm.tsum_mono (hsum.mul_left (C₀ * x ^ (-β))) hterm).trans_eq ?_
  rw [tsum_mul_left]; ring

/-- Continuity of `zetaInv F` on `(0, ∞)` for `IsHMinus F`. -/
theorem continuousOn_zetaInv_Ioi {F : ℝ → ℂ} (hF : IsHMinus F) :
    ContinuousOn (zetaInv F) (Set.Ioi 0) := by
  have hF_cont : ContinuousOn F (Set.Ioi 0) :=
    ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd F).mp hF).2.1.continuousOn
  obtain ⟨C₀, _, hbd⟩ := hF.norm_mul_rpow_le 2
  intro x₀ hx₀
  obtain ⟨a, ha0, hax₀⟩ := exists_between hx₀
  have hcongr : Set.EqOn (zetaInv F)
      (fun x : ℝ ↦ ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)) (Set.Ioi a) :=
    fun x hx ↦ zetaInv_apply_pos (ha0.trans hx)
  have hcont_a : ContinuousOn
      (fun x : ℝ ↦ ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x))
      (Set.Ioi a) := by
    refine continuousOn_tsum (u := fun n : ℕ+ ↦ (C₀ * a ^ (-2 : ℝ)) * (n : ℝ) ^ (-2 : ℝ))
      (fun n ↦ continuousOn_const.mul (hF_cont.comp
        ((continuous_const.mul continuous_id').continuousOn)
        fun x hx ↦ mul_pos (Nat.cast_pos.mpr n.pos) (ha0.trans hx)))
      (summable_pnat_rpow_neg_two.mul_left _) fun n x hx ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos (ha0.trans hx)
    refine (norm_moebius_mul_le n _).trans ?_
    have h1 : ‖F ((n : ℝ) * x)‖ ≤ C₀ * ((n : ℝ) * x) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hnx_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hnx_pos _)]
      exact hbd _ hnx_pos
    refine h1.trans ?_
    rw [Real.mul_rpow hn_pos.le (ha0.trans hx).le]
    have hxa : x ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha0 (le_of_lt hx) (by norm_num)
    calc C₀ * ((n : ℝ) ^ (-2 : ℝ) * x ^ (-2 : ℝ))
        ≤ C₀ * ((n : ℝ) ^ (-2 : ℝ) * a ^ (-2 : ℝ)) := by gcongr
      _ = (C₀ * a ^ (-2 : ℝ)) * (n : ℝ) ^ (-2 : ℝ) := by ring
  exact ((hcont_a.congr hcongr).continuousAt (isOpen_Ioi.mem_nhds hax₀)).continuousWithinAt

private lemma norm_zetaInv_le_inv_of_Ioc {F : ℝ → ℂ} (hF : IsHMinus F) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ‖zetaInv F x‖ ≤ C * x ^ (-1 : ℝ) := by
  obtain ⟨M₀, hM₀, hbd₀⟩ := hF.norm_mul_rpow_le 0
  obtain ⟨M₂, hM₂, hbd₂⟩ := hF.norm_mul_rpow_le 2
  refine ⟨2 * M₀ + M₂, by positivity, fun x hx0 hx1 ↦ ?_⟩
  rw [zetaInv_apply_pos hx0]
  have hterm_bd : ∀ n : ℕ+, ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖ ≤
      (M₂ * x ^ (-2 : ℝ)) * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx0
    refine (norm_moebius_mul_le n _).trans ?_
    have h1 : ‖F ((n : ℝ) * x)‖ ≤ M₂ * ((n : ℝ) * x) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hnx_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hnx_pos _)]
      exact hbd₂ _ hnx_pos
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hn_pos.le hx0.le]; ring
  have hsum_norm : Summable (fun n : ℕ+ ↦ ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖) :=
    (summable_pnat_rpow_neg_two.mul_left (M₂ * x ^ (-2 : ℝ))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_bd
  let g : ℕ → ℝ := fun k ↦
    ‖(ArithmeticFunction.moebius (k + 1) : ℂ) * F (((k + 1 : ℕ) : ℝ) * x)‖
  have hg_eq : ∀ n : ℕ+, g (Equiv.pnatEquivNat n) =
      ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖ := by
    intro n
    have hn : (Equiv.pnatEquivNat n : ℕ) + 1 = (n : ℕ) := by simp [Equiv.pnatEquivNat]
    dsimp [g]; rw [hn]
  have hsum_nat : Summable g :=
    Equiv.pnatEquivNat.summable_iff.mp (hsum_norm.congr fun n ↦ (hg_eq n).symm)
  have htsum_eq : (∑' n : ℕ+, ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖) =
      ∑' k : ℕ, g k := by
    rw [← Equiv.pnatEquivNat.tsum_eq g]
    exact tsum_congr fun n ↦ (hg_eq n).symm
  let N : ℕ := Nat.ceil (1 / x)
  have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hN_ge : 1 / x ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 / x := by
    have h1 : (N : ℝ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / x := (one_le_div hx0).mpr hx1
    linarith [show (2 : ℝ) / x = 1 / x + 1 / x by ring]
  have hhead : (∑ k ∈ Finset.range N, g k) ≤ 2 * M₀ * x ^ (-1 : ℝ) := by
    calc (∑ k ∈ Finset.range N, g k)
        ≤ ∑ _k ∈ Finset.range N, M₀ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hpos_k : 0 < k + 1 := Nat.succ_pos k
          refine (norm_moebius_mul_le ⟨k + 1, hpos_k⟩ _).trans ?_
          simpa using hbd₀ (((k + 1 : ℕ) : ℝ) * x) (mul_pos (by positivity) hx0)
      _ = (N : ℝ) * M₀ := by simp
      _ ≤ (2 / x) * M₀ := mul_le_mul_of_nonneg_right hN_le hM₀.le
      _ = 2 * M₀ * x ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
  have htail : (∑' k : ℕ, g (k + N)) ≤ M₂ * x ^ (-1 : ℝ) := by
    have hshift_rpow : Summable (fun k : ℕ ↦ ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ)) := by
        refine (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun m ↦ ?_
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
      exact (summable_nat_add_iff (N + 1)).mpr (h1.congr fun m ↦ by congr 1)
    have hterm_tail : ∀ k : ℕ, g (k + N) ≤
        (M₂ * x ^ (-2 : ℝ)) * ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun k ↦ by
      have h1 := hterm_bd ⟨k + N + 1, Nat.succ_pos _⟩
      simpa [g] using h1
    have htail_le : (∑' k : ℕ, g (k + N)) ≤
        (M₂ * x ^ (-2 : ℝ)) * ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [← tsum_mul_left]
      exact ((hsum_nat.comp_injective (add_left_injective N))).tsum_mono
        (hshift_rpow.mul_left _) hterm_tail
    have htele : (∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) ≤ x := by
      refine hshift_rpow.tsum_le_of_sum_le fun Ffin ↦ ?_
      let M : ℕ := Ffin.sup id
      have hsub : Ffin ⊆ Finset.range (M + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
      calc (∑ k ∈ Ffin, ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ))
          ≤ ∑ k ∈ Finset.range (M + 1), ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ ∑ k ∈ Finset.range (M + 1),
              (((N + k : ℕ) : ℝ)⁻¹ - ((N + (k + 1) : ℕ) : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_pos : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
            have hnk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
            have hnk1_eq : ((N + (k + 1) : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by
              congr 1; omega
            have hnk_eq : ((N + k : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) - 1 := by
              have hnat : N + k + 1 = k + N + 1 := by omega
              have hcast : ((N + k + 1 : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by rw [hnat]
              rw [Nat.cast_add, Nat.cast_one] at hcast; linarith
            rw [Real.rpow_neg hk_pos.le, hnk1_eq, hnk_eq]
            have hdiff : (((k + N + 1 : ℕ) : ℝ) - 1)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ =
                (((k + N + 1 : ℕ) : ℝ) * (((k + N + 1 : ℕ) : ℝ) - 1))⁻¹ := by
              have hne : ((k + N + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith [hnk_pos, hnk_eq]
              field_simp [hk_pos.ne', hne]; ring
            rw [hdiff]
            refine inv_anti₀ (mul_pos hk_pos (by linarith [hnk_pos, hnk_eq])) ?_
            have hlin : ((k + N + 1 : ℕ) : ℝ) * (((k + N + 1 : ℕ) : ℝ) - 1) =
                ((k + N + 1 : ℕ) : ℝ) ^ 2 - ((k + N + 1 : ℕ) : ℝ) := by ring
            rw [hlin, Real.rpow_two]
            exact sub_le_self _ hk_pos.le
        _ = (N : ℝ)⁻¹ - ((N + (M + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_range_sub' (fun i : ℕ ↦ ((N + i : ℕ) : ℝ)⁻¹) (M + 1), Nat.add_zero]
        _ ≤ (N : ℝ)⁻¹ := by
            have hpos : (0 : ℝ) < ((N + (M + 1) : ℕ) : ℝ) := by positivity
            linarith [inv_pos.mpr hpos]
        _ ≤ x := by
            rw [inv_le_comm₀ (by positivity) hx0]
            simpa [one_div] using hN_ge
    calc (∑' k : ℕ, g (k + N))
        ≤ (M₂ * x ^ (-2 : ℝ)) * ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := htail_le
      _ ≤ (M₂ * x ^ (-2 : ℝ)) * x := mul_le_mul_of_nonneg_left htele (by positivity)
      _ = M₂ * x ^ (-1 : ℝ) := by
          rw [Real.rpow_neg hx0.le, Real.rpow_neg_one]
          norm_num; field_simp [hx0.ne']
  calc ‖∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖
      ≤ ∑' n : ℕ+, ‖(ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' k : ℕ, g k := htsum_eq
    _ = (∑ k ∈ Finset.range N, g k) + ∑' k : ℕ, g (k + N) :=
        (hsum_nat.sum_add_tsum_nat_add N).symm
    _ ≤ 2 * M₀ * x ^ (-1 : ℝ) + M₂ * x ^ (-1 : ℝ) := add_le_add hhead htail
    _ = (2 * M₀ + M₂) * x ^ (-1 : ℝ) := by ring

private lemma integrableOn_comp_mul_left_Ioi {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {b : ℝ} (hb : 0 < b) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun x ↦ g (b * x)) (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hg ⊢
  have heq : (Set.Ioi (0 : ℝ)).indicator (fun x ↦ g (b * x)) =
      fun x ↦ (Set.Ioi (0 : ℝ)).indicator g (b * x) := by
    ext x
    by_cases hx : 0 < x
    · simp [hx, mul_pos hb hx]
    · have hbx : ¬ (0 < b * x) := fun h ↦ hx (pos_of_mul_pos_right h hb.le)
      simp [hx, hbx]
  rw [heq]
  exact hg.comp_mul_left' hb.ne'

/-- Convergence of `mellin (zetaInv F) s` on the half-plane `1 < s.re` for `IsHMinus F`. -/
theorem mellinConvergent_zetaInv {F : ℝ → ℂ} (hF : IsHMinus F) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (zetaInv F) s := by
  have hloc : LocallyIntegrableOn (zetaInv F) (Set.Ioi 0) :=
    (continuousOn_zetaInv_Ioi hF).locallyIntegrableOn measurableSet_Ioi
  obtain ⟨C, _, hC⟩ := norm_zetaInv_le_rpow hF (s.re + 1)
  have htop : zetaInv F =O[atTop] (· ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound C ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact (hC x hx0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith [le_max_left (s.re + 1) 2]))
      (by positivity))
  have hbot : zetaInv F =O[𝓝[>] 0] (· ^ (-1 : ℝ)) := by
    obtain ⟨C₀, _, hC₀⟩ := norm_zetaInv_le_inv_of_Ioc hF
    have hball : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Metric.ball (0 : ℝ) 1 :=
      Filter.eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    refine Asymptotics.IsBigO.of_bound C₀
      (eventually_nhdsWithin_iff.mpr (hball.mono fun x hball hx0 ↦ ?_))
    have hx1 : x ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0] at hball; exact hball.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact hC₀ x hx0 hx1
  exact mellinConvergent_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)

/-- Mellin identity `mellin (zetaInv F) s = mellin F s / riemannZeta s` for `1 < s.re`. -/
theorem mellin_zetaInv_eq_div_riemannZeta {F : ℝ → ℂ} (hF : IsHMinus F) {s : ℂ} (hs : 1 < s.re) :
    mellin (zetaInv F) s = mellin F s / riemannZeta s := by
  have hterm_int : ∀ n : ℕ+,
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
        ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x))) (Set.Ioi 0) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hconv : IntegrableOn (fun x : ℝ ↦ (((n : ℝ) * x : ℝ) : ℂ) ^ (s - 1) • F ((n : ℝ) * x))
        (Set.Ioi 0) :=
      integrableOn_comp_mul_left_Ioi hn_pos (mellinConvergent_of_isHMinus hF s)
    have hscaled := hconv.smul ((ArithmeticFunction.moebius n : ℂ) * ((n : ℝ) : ℂ) ^ (1 - s))
    refine IntegrableOn.congr_fun hscaled (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.smul_apply]
    have hmul : (((n : ℝ) * x : ℝ) : ℂ) = ((n : ℝ) : ℂ) * (x : ℂ) := Complex.ofReal_mul _ _
    have hcpow : ((x : ℂ) ^ (s - 1)) =
        ((n : ℝ) : ℂ) ^ (1 - s) * (((n : ℝ) * x : ℝ) : ℂ) ^ (s - 1) := by
      rw [hmul, Complex.mul_cpow_ofReal_nonneg hn_pos.le hx.le, ← mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
      ring_nf; simp
    rw [smul_eq_mul, smul_eq_mul, hcpow]; ring
  have hterm_val : ∀ n : ℕ+,
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) •
        ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x))) =
      ((ArithmeticFunction.moebius n : ℂ) * ((n : ℝ) : ℂ) ^ (-s)) * mellin F s := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have heq : Set.EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
          ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)))
        (fun x : ℝ ↦ ((ArithmeticFunction.moebius n : ℂ) * ((n : ℝ) : ℂ) ^ (1 - s)) *
          ((((n : ℝ) * x : ℝ) : ℂ) ^ (s - 1) • F ((n : ℝ) * x))) (Set.Ioi 0) := by
      intro x (hx : 0 < x)
      dsimp only
      have hmul : (((n : ℝ) * x : ℝ) : ℂ) = ((n : ℝ) : ℂ) * (x : ℂ) := Complex.ofReal_mul _ _
      have hcpow : ((x : ℂ) ^ (s - 1)) =
          ((n : ℝ) : ℂ) ^ (1 - s) * (((n : ℝ) * x : ℝ) : ℂ) ^ (s - 1) := by
        rw [hmul, Complex.mul_cpow_ofReal_nonneg hn_pos.le hx.le, ← mul_assoc,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
        ring_nf; simp
      rw [smul_eq_mul, smul_eq_mul, hcpow]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • F u) 0 hn_pos, mul_zero,
      Complex.real_smul, mellin]
    have hinv : (((n : ℝ)⁻¹ : ℝ) : ℂ) = ((n : ℝ) : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.ofReal_inv, Complex.cpow_neg_one]
    rw [hinv, ← mul_assoc,
      mul_assoc _ (((n : ℝ) : ℂ) ^ (1 - s)) (((n : ℝ) : ℂ) ^ (-1 : ℂ)),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
    congr 2; ring_nf
  have hsum_norm : Summable (fun n : ℕ+ ↦ ∫ x in Set.Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) • ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x))‖) := by
    have hsub : Summable (fun n : ℕ+ ↦ ((n : ℝ) ^ s.re)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hs).comp_injective PNat.coe_injective
    have hpnat : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-s.re) * mellinL1Norm F s.re) :=
      (hsub.mul_right _).congr fun n ↦ by
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
    refine hpnat.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hle_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
        ‖(x : ℂ) ^ (s - 1) • ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x))‖ ≤
        (n : ℝ) ^ (1 - s.re) * ((((n : ℝ) * x) ^ (s.re - 1)) * ‖F ((n : ℝ) * x)‖) := by
      intro x (hx : 0 < x)
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
      refine (mul_le_mul_of_nonneg_left (norm_moebius_mul_le n _)
        (Real.rpow_nonneg hx.le _)).trans_eq ?_
      have hx_pow : x ^ (s.re - 1) = (n : ℝ) ^ (1 - s.re) * ((n : ℝ) * x) ^ (s.re - 1) := by
        rw [Real.mul_rpow hn_pos.le hx.le, ← mul_assoc, ← Real.rpow_add hn_pos]
        ring_nf; simp
      rw [hx_pow]; ring
    have hint_base : IntegrableOn (fun u : ℝ ↦ u ^ (s.re - 1) * ‖F u‖) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (mellinConvergent_of_isHMinus hF s.re).norm (fun u (hu : 0 < u) ↦ by
        simp [Complex.norm_cpow_eq_rpow_re_of_pos hu]) measurableSet_Ioi
    have hint_rhs : IntegrableOn
        (fun x : ℝ ↦ (n : ℝ) ^ (1 - s.re) * ((((n : ℝ) * x) ^ (s.re - 1)) * ‖F ((n : ℝ) * x)‖))
        (Set.Ioi 0) :=
      (integrableOn_comp_mul_left_Ioi hn_pos hint_base).const_mul ((n : ℝ) ^ (1 - s.re))
    refine (setIntegral_mono_on (hterm_int n).norm hint_rhs measurableSet_Ioi hle_pt).trans_eq ?_
    rw [integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (s.re - 1) * ‖F u‖) 0 hn_pos, mul_zero, smul_eq_mul,
      ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    have hnorm_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ (s.re - 1) * ‖F u‖) = mellinL1Norm F s.re := by
      rw [← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      simp [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    rw [hnorm_eq]; ring_nf
  have hcongr_mellin : mellin (zetaInv F) s =
      ∫ x in Set.Ioi (0 : ℝ), ∑' n : ℕ+,
        (x : ℂ) ^ (s - 1) • ((ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hsum : Summable (fun n : ℕ+ ↦
        (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x)) := by
      obtain ⟨C₀, _, hbd⟩ := hF.norm_mul_rpow_le 2
      refine (summable_pnat_rpow_neg_two.mul_left (C₀ * x ^ (-2 : ℝ))).of_norm_bounded
        fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx
      refine (norm_moebius_mul_le n _).trans ?_
      have h1 : ‖F ((n : ℝ) * x)‖ ≤ C₀ * ((n : ℝ) * x) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hnx_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hnx_pos _)]
        exact hbd _ hnx_pos
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hn_pos.le hx.le]; ring
    rw [zetaInv_apply_pos hx, ← hsum.tsum_const_smul]
  rw [hcongr_mellin, ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_norm]
  simp_rw [hterm_val, tsum_mul_right]
  have hlseries : (∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * ((n : ℝ) : ℂ) ^ (-s)) =
      (riemannZeta s)⁻¹ := by
    have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hprod
    rw [← eq_inv_of_mul_eq_one_right hprod, LSeries]
    have hsumL : Summable (LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s) :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    rw [hsumL.tsum_eq_zero_add]
    have h0 : LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s 0 = 0 := by
      simp [LSeries.term]
    rw [h0, zero_add, ← Equiv.pnatEquivNat.tsum_eq
      (fun k : ℕ ↦ LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s (k + 1))]
    refine tsum_congr fun n ↦ ?_
    have hn_succ : Equiv.pnatEquivNat n + 1 = (n : ℕ) := by simp [Equiv.pnatEquivNat]
    rw [hn_succ, LSeries.term_of_ne_zero n.ne_zero, div_eq_mul_inv, Complex.cpow_neg,
      ← Complex.ofReal_natCast]
  rw [hlseries, div_eq_mul_inv, mul_comm]

/-! ### 2. Contour Shift to $\mathrm{Re}\,s = 1$ -/

private noncomputable def invZetaExt (s : ℂ) : ℂ :=
  (s - 1) * (riemannZeta₁ s)⁻¹

private lemma invZetaExt_eq_inv {s : ℂ} (hs : s ≠ 1) :
    invZetaExt s = (riemannZeta s)⁻¹ :=
  (inv_riemannZeta_eq_sub_mul_of_ne_one hs).symm

private lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, riemannZeta₁_one]; exact one_ne_zero
  · rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff h1]; exact riemannZeta_ne_zero_of_one_le_re hs

private lemma differentiableAt_invZetaExt_of_riemannZeta₁_ne_zero {s : ℂ}
    (hs : riemannZeta₁ s ≠ 0) : DifferentiableAt ℂ invZetaExt s :=
  ((differentiable_id.sub (differentiable_const 1)) s).mul ((differentiable_riemannZeta₁ s).inv hs)

private lemma exists_norm_pow_mul_norm_mellin_strip_le {F : ℝ → ℂ} (hF : IsHMinus F) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 → ‖s‖ ^ n * ‖mellin F s‖ ≤ M := by
  have hG : IsHMinus (eulerDiffOp^[n] F) := by
    induction n generalizing F with
    | zero => exact hF
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih (eulerDiffOp_mem_HMinus hF)
  let M : ℝ := max (mellinL1Norm (eulerDiffOp^[n] F) (1 / 2) +
    mellinL1Norm (eulerDiffOp^[n] F) 3) 1
  refine ⟨M, by positivity, fun s hs1 hs2 ↦ ?_⟩
  have hid : ‖s‖ ^ n * ‖mellin F s‖ = ‖mellin (eulerDiffOp^[n] F) s‖ := by
    rw [mellin_eulerDiffOp_iterate_of_isHMinus hF n s, norm_mul, norm_pow]
  rw [hid]
  refine (MeasureTheory.norm_mellin_le_mellinL1Norm (eulerDiffOp^[n] F) s).trans ?_
  have hint_half : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (mellinConvergent_of_isHMinus hG (1 / 2)).norm (fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]) measurableSet_Ioi
  have hint_three : IntegrableOn (fun t : ℝ ↦ t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (mellinConvergent_of_isHMinus hG 3).norm (fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]) measurableSet_Ioi
  have hle_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(t : ℂ) ^ ((s.re : ℂ) - 1) • (eulerDiffOp^[n] F) t‖ ≤
      t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ +
        t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ := by
    intro t (ht : 0 < t)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.ofReal_re, Complex.one_re]
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht ht1
          (y := s.re - 1) (z := (1 / 2 : ℝ) - 1) (by linarith))
        (norm_nonneg ((eulerDiffOp^[n] F) t))
      have h2 : 0 ≤ t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ := by positivity
      exact h1.trans (le_add_of_nonneg_right h2)
    · have h1 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ht1.le
          (y := s.re - 1) (z := (3 : ℝ) - 1) (by linarith))
        (norm_nonneg ((eulerDiffOp^[n] F) t))
      have h2 : 0 ≤ t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ := by positivity
      exact h1.trans (le_add_of_nonneg_left h2)
  have hnorm_re :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (eulerDiffOp^[n] F) t‖) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s.re : ℂ) - 1) • (eulerDiffOp^[n] F) t‖ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rw [← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm, hnorm_re]
  refine (setIntegral_mono_on (mellinConvergent_of_isHMinus hG (s.re : ℂ)).norm
    (hint_half.add hint_three) measurableSet_Ioi hle_pt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hint_half hint_three]
  have heq_half :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖) =
      MeasureTheory.mellinL1Norm (eulerDiffOp^[n] F) (1 / 2) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℂ)).re by norm_num,
      ← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have heq_three :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖) =
      MeasureTheory.mellinL1Norm (eulerDiffOp^[n] F) 3 := by
    rw [show (3 : ℝ) = ((3 : ℂ)).re by norm_num,
      ← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rw [heq_half, heq_three]
  exact le_max_left _ _

private lemma continuous_riemannZeta_vertical (σ : ℝ) (hσ : 1 < σ) :
    Continuous (fun y : ℝ ↦ riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
  continuous_iff_continuousAt.mpr fun y : ℝ ↦
    (differentiableAt_riemannZeta (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt

/-- Vertical Mellin inversion representation of `zetaInv F x` along `Re s = 1` for `IsHMinus F`. -/
theorem zetaInv_eq_mellinInv_one_div_riemannZeta {F : ℝ → ℂ} (hF : IsHMinus F)
    {x : ℝ} (hx : 0 < x) :
    zetaInv F x = mellinInv 1 (fun s : ℂ ↦ mellin F s / riemannZeta s) x := by
  let φ : ℂ → ℂ := fun s ↦ mellin F s / riemannZeta s
  have hvi_3 : Complex.VerticalIntegrable φ 3 := by
    refine ((verticalIntegrable_mellin_of_isHMinus hF 3).norm.const_mul 4).mono'
      ((((differentiable_mellin_of_isHMinus hF).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).div
        (continuous_riemannZeta_vertical 3 (by norm_num)) fun y ↦
          riemannZeta_ne_zero_of_one_le_re (by norm_num))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [φ]; rw [div_eq_mul_inv, norm_mul, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re (by norm_num)) (norm_nonneg _)
  have h3_eq : zetaInv F x = mellinInv 3 φ x := by
    have hvi3_m : Complex.VerticalIntegrable (mellin (zetaInv F)) 3 :=
      hvi_3.congr (Filter.Eventually.of_forall fun y : ℝ ↦
        (mellin_zetaInv_eq_div_riemannZeta hF
          (s := (3 : ℂ) + (y : ℂ) * Complex.I) (by simp)).symm)
    rw [← mellinInv_mellin_eq 3 (zetaInv F) hx (mellinConvergent_zetaInv hF (by norm_num)) hvi3_m
      ((continuousOn_zetaInv_Ioi hF).continuousAt (isOpen_Ioi.mem_nhds hx))]
    rw [mellinInv, mellinInv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [φ]
    rw [mellin_zetaInv_eq_div_riemannZeta hF]; simp
  obtain ⟨Cz, r₀, hCz, hr₀, _, hzeta_ge1, _⟩ := exists_inv_norm_riemannZeta_le_of_one_le_re
  obtain ⟨M7, hM7, hmellin7⟩ := exists_norm_pow_mul_norm_mellin_strip_le hF 7
  have hbox_cont : ContinuousOn invZetaExt
      (Metric.closedBall (1 : ℂ) 3 ∩ {z : ℂ | 1 ≤ z.re}) :=
    fun z hz ↦ (differentiableAt_invZetaExt_of_riemannZeta₁_ne_zero
      (riemannZeta₁_ne_zero_of_one_le_re hz.2)).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (1 : ℂ) 3).inter_right
    (isClosed_le continuous_const Complex.continuous_re)).exists_bound_of_continuousOn hbox_cont
  let Cdom : ℝ := max (4 * M₀ * M7) (128 * Cz * M7)
  have hCdom_pos : 0 < Cdom := by positivity
  have hstrip_bd : ∀ (σ y : ℝ), 1 ≤ σ → σ ≤ 2 →
      ‖mellin F ((σ : ℂ) + (y : ℂ) * Complex.I) *
        invZetaExt ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Cdom * (1 + |y|) ^ (-2 : ℝ) := by
    intro σ y hσ1 hσ2
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hs_re1 : 1 ≤ s.re := by simp [s, hσ1]
    have hs_re2 : s.re ≤ 2 := by simp [s, hσ2]
    have hy_pos : 0 < 1 + |y| := by positivity
    have hy_ge1 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
    rcases le_or_gt |y| 1 with hy1 | hy1
    · have hs_ball : s ∈ Metric.closedBall (1 : ℂ) 3 ∩ {z : ℂ | 1 ≤ z.re} := by
        refine ⟨?_, hs_re1⟩
        rw [Metric.mem_closedBall, Complex.dist_eq]
        calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = (σ - 1) + |y| := by simp [s, abs_of_nonneg (sub_nonneg.mpr hσ1)]
          _ ≤ 3 := by linarith
      have hm7_le : ‖mellin F s‖ ≤ M7 := by
        have hs1 : 1 ≤ ‖s‖ := by
          have : (1 : ℝ) ≤ |s.re| := by dsimp [s]; simp [abs_of_pos (by linarith : 0 < σ), hσ1]
          exact this.trans (Complex.abs_re_le_norm s)
        have h1 : 1 ^ 7 * ‖mellin F s‖ ≤ M7 :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hs1 7)
            (norm_nonneg _)).trans (hmellin7 s (by linarith) (by linarith))
        simpa using h1
      have hpow2 : (1 : ℝ) ≤ 4 * (1 + |y|) ^ (-2 : ℝ) := by
        have h1 : (2 : ℝ) ^ (-2 : ℝ) ≤ (1 + |y|) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by norm_num)
        rw [Real.rpow_neg hy_pos.le]
        norm_num at h1 ⊢; linarith
      rw [norm_mul, mul_comm]
      calc ‖invZetaExt s‖ * ‖mellin F s‖ ≤ M₀ * M7 :=
            mul_le_mul (hM₀ s hs_ball) hm7_le (norm_nonneg _)
              ((norm_nonneg _).trans (hM₀ s hs_ball))
        _ ≤ (4 * M₀ * M7) * (1 + |y|) ^ (-2 : ℝ) := by
            have hnonneg : 0 ≤ M₀ * M7 :=
              mul_nonneg ((norm_nonneg _).trans (hM₀ s hs_ball)) hM7.le
            calc M₀ * M7 = (M₀ * M7) * 1 := by ring
              _ ≤ (M₀ * M7) * (4 * (1 + |y|) ^ (-2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow2 hnonneg
              _ = (4 * M₀ * M7) * (1 + |y|) ^ (-2 : ℝ) := by ring
        _ ≤ Cdom * (1 + |y|) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy_pos.le _)
    · have hs_ne1 : s ≠ 1 := by
        intro h
        have hy0 : y = 0 := by simpa [s] using congrArg Complex.im h
        subst hy0; norm_num at hy1
      have hnorm_s : 1 + |y| ≤ 2 * ‖s‖ := by
        have hre : 1 ≤ |s.re| := by dsimp [s]; simp [abs_of_pos (by linarith : 0 < σ), hσ1]
        have him : |y| ≤ |s.im| := by simp [s]
        linarith [Complex.abs_re_le_norm s, Complex.abs_im_le_norm s]
      have hm7 : ‖mellin F s‖ ≤ M7 * ((1 + |y|) / 2) ^ (-7 : ℝ) := by
        have hp7 : ((1 + |y|) / 2) ^ 7 ≤ ‖s‖ ^ 7 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 7
        have h1 : ((1 + |y|) / 2) ^ 7 * ‖mellin F s‖ ≤ M7 :=
          (mul_le_mul_of_nonneg_right hp7 (norm_nonneg _)).trans
            (hmellin7 s (by linarith) (by linarith))
        rw [Real.rpow_neg (by positivity),
          le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
        norm_num at h1 ⊢; rw [mul_comm]; exact h1
      have hz_bd : ‖invZetaExt s‖ ≤ Cz * (1 + |y|) ^ (5 : ℝ) := by
        rw [invZetaExt_eq_inv hs_ne1]
        have h1 := hzeta_ge1 s hs_re1 hs_re2 (by simp [s]; linarith)
        simpa [s] using h1
      rw [norm_mul, mul_comm]
      calc ‖invZetaExt s‖ * ‖mellin F s‖
          ≤ (Cz * (1 + |y|) ^ (5 : ℝ)) * (M7 * ((1 + |y|) / 2) ^ (-7 : ℝ)) :=
            mul_le_mul hz_bd hm7 (norm_nonneg _) (by positivity)
        _ = (128 * Cz * M7) * (1 + |y|) ^ (-2 : ℝ) := by
            rw [Real.div_rpow hy_pos.le (by norm_num),
              show (2 : ℝ) ^ (-7 : ℝ) = (128 : ℝ)⁻¹ by norm_num, div_eq_mul_inv, inv_inv]
            have hpow : (1 + |y|) ^ (5 : ℝ) * (1 + |y|) ^ (-7 : ℝ) = (1 + |y|) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hy_pos]; congr 1; ring
            calc Cz * (1 + |y|) ^ (5 : ℝ) * (M7 * ((1 + |y|) ^ (-7 : ℝ) * 128))
                = (128 * Cz * M7) * ((1 + |y|) ^ (5 : ℝ) * (1 + |y|) ^ (-7 : ℝ)) := by ring
              _ = (128 * Cz * M7) * (1 + |y|) ^ (-2 : ℝ) := by rw [hpow]
        _ ≤ Cdom * (1 + |y|) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy_pos.le _)
  have hint_rpow2 : Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-2 : ℝ)) volume := by
    refine integrable_inv_one_add_sq.mono'
      (((continuous_const.add continuous_abs).rpow_const fun y ↦
        Or.inl (by dsimp; positivity)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy_pos : 0 < 1 + |y| := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), Real.rpow_neg hy_pos.le]
    norm_num
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg y, sq_abs y]
  let ψ : ℂ → ℂ := fun s ↦ mellin F s * invZetaExt s
  have hψ_eq_φ : ∀ s : ℂ, s ≠ 1 → ψ s = φ s := fun s hs ↦ by
    dsimp [ψ, φ]; rw [invZetaExt_eq_inv hs, div_eq_mul_inv]
  have hψ_diff_strip : DifferentiableOn ℂ ψ {s : ℂ | 1 < s.re ∧ s.re < 4} := by
    intro s hs
    exact ((differentiable_mellin_of_isHMinus hF s).mul
      (differentiableAt_invZetaExt_of_riemannZeta₁_ne_zero
        (riemannZeta₁_ne_zero_of_one_le_re hs.1.le))).differentiableWithinAt
  have hφ_diff_strip : DifferentiableOn ℂ φ {s : ℂ | 1 < s.re ∧ s.re < 4} :=
    hψ_diff_strip.congr fun s hs ↦ (hψ_eq_φ s (by intro h1; subst h1; norm_num at hs)).symm
  have hvi_strip : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → Complex.VerticalIntegrable ψ σ := by
    intro σ hσ1 hσ2
    have hcont_on : ContinuousOn invZetaExt {z : ℂ | 1 ≤ z.re} :=
      fun z hz ↦ (differentiableAt_invZetaExt_of_riemannZeta₁_ne_zero
        (riemannZeta₁_ne_zero_of_one_le_re hz)).continuousAt.continuousWithinAt
    have hcont_inv : Continuous (fun y : ℝ ↦ invZetaExt ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
      hcont_on.comp_continuous (by fun_prop) fun y ↦ by simp [hσ1]
    refine (hint_rpow2.const_mul Cdom).mono'
      (((differentiable_mellin_of_isHMinus hF).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul
        hcont_inv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hstrip_bd σ y hσ1 hσ2)
  have hshift_n : ∀ n : ℕ, mellinInv 3 φ x = mellinInv (1 + 1 / ((n : ℝ) + 2)) φ x := by
    intro n
    set σn : ℝ := 1 + 1 / ((n : ℝ) + 2)
    have hσn_gt1 : 1 < σn := by
      dsimp [σn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hσn_lt2 : σn < 2 := by
      dsimp [σn]
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hvi_n : Complex.VerticalIntegrable φ σn :=
      (hvi_strip σn hσn_gt1.le hσn_lt2.le).congr (Filter.Eventually.of_forall fun y : ℝ ↦
        hψ_eq_φ ((σn : ℂ) + (y : ℂ) * Complex.I) (by
          intro h1; have := congrArg Complex.re h1; simp at this; linarith))
    obtain ⟨M6, _, hmellin6⟩ := exists_norm_pow_mul_norm_mellin_strip_le hF 6
    let K6 : ℝ := max (256 * M6) (64 * Cz * M6)
    refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
      (a := 1) (b := 4) ⟨by norm_num, by norm_num⟩ ⟨hσn_gt1, by linarith⟩ hx
      hφ_diff_strip hvi_3 hvi_n fun ε hε ↦ ?_
    refine ⟨max 1 (K6 / ε), fun t ht σ hσ ↦ ?_⟩
    have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
    have hσ1 : 1 ≤ σ := (le_min (by norm_num) hσn_gt1.le).trans hσ.1
    have hσ3 : σ ≤ 3 := hσ.2.trans (max_le (by norm_num) (by linarith))
    have ht_pos : 0 < 1 + |t| := by positivity
    have hnorm_s : 1 + |t| ≤ 2 * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre : 1 ≤ |((σ : ℂ) + (t : ℂ) * Complex.I).re| := by
        simp [abs_of_pos (by linarith : 0 < σ), hσ1]
      have him : |t| ≤ |((σ : ℂ) + (t : ℂ) * Complex.I).im| := by simp
      linarith [Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I),
        Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)]
    have hm6 : ‖mellin F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M6 * 64 * (1 + |t|) ^ (-6 : ℝ) := by
      have hp6 : ((1 + |t|) / 2) ^ 6 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have h1 := (mul_le_mul_of_nonneg_right hp6 (norm_nonneg _)).trans
        (hmellin6 _ (by simp; linarith) (by simp [hσ3]))
      rw [Real.rpow_neg ht_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
      norm_num at h1 ⊢
      calc ‖mellin F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ 6
          = 64 * (((1 + |t|) / 2) ^ 6 * ‖mellin F ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
        _ ≤ 64 * M6 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = M6 * 64 := by ring
    have hz_inv : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
        max 4 Cz * (1 + |t|) ^ (5 : ℝ) := by
      rcases le_or_gt σ 2 with hσ2 | hσ2
      · have h1 := hzeta_ge1 ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ1]) (by simp [hσ2])
          (by simp [ht1])
        simpa using h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have h1 := RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
        have hp5 : (1 : ℝ) ≤ (1 + |t|) ^ (5 : ℝ) :=
          Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
        calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ 4 * 1 := by linarith
          _ ≤ max 4 Cz * (1 + |t|) ^ (5 : ℝ) := mul_le_mul (le_max_left _ _) hp5 zero_le_one
              (by positivity)
    dsimp [φ]; rw [div_eq_mul_inv, norm_mul, norm_inv]
    have hprod : ‖mellin F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
        (M6 * 64 * max 4 Cz) * (1 + |t|) ^ (-1 : ℝ) := by
      calc ‖mellin F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
          ≤ (M6 * 64 * (1 + |t|) ^ (-6 : ℝ)) * (max 4 Cz * (1 + |t|) ^ (5 : ℝ)) :=
            mul_le_mul hm6 hz_inv (by positivity) (by positivity)
        _ = (M6 * 64 * max 4 Cz) * ((1 + |t|) ^ (-6 : ℝ) * (1 + |t|) ^ (5 : ℝ)) := by ring
        _ = (M6 * 64 * max 4 Cz) * (1 + |t|) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
    have ht_ge : K6 / ε ≤ 1 + |t| := by
      have h1 : K6 / ε ≤ |t| := (le_max_right _ _).trans ht
      linarith
    have hconst_le : M6 * 64 * max 4 Cz ≤ K6 := by
      rcases le_total 4 Cz with h4c | hc4
      · rw [max_eq_right h4c]
        exact (le_of_eq (by ring)).trans (le_max_right _ _)
      · rw [max_eq_left hc4]
        exact (le_of_eq (by ring)).trans (le_max_left _ _)
    refine hprod.trans ?_
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ ht_pos]
    calc M6 * 64 * max 4 Cz ≤ K6 := hconst_le
      _ = ε * (K6 / ε) := by field_simp [hε.ne']
      _ ≤ ε * (1 + |t|) := mul_le_mul_of_nonneg_left ht_ge hε.le
  have hlim : Tendsto (fun n : ℕ ↦ mellinInv (1 + 1 / ((n : ℝ) + 2)) φ x) atTop
      (𝓝 (mellinInv 1 ψ x)) := by
    simp_rw [mellinInv]
    refine (MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ max (x ^ (-1 : ℝ)) (x ^ (-2 : ℝ)) * (Cdom * (1 + |y|) ^ (-2 : ℝ)))
      (fun n ↦ ?_) ((hint_rpow2.const_mul Cdom).const_mul _)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)).const_smul _
    · set σn : ℝ := 1 + 1 / ((n : ℝ) + 2)
      have hσn1 : 1 < σn := by
        dsimp [σn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hσn2 : σn ≤ 2 := by
        dsimp [σn]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have hvi_n : Complex.VerticalIntegrable φ σn :=
        (hvi_strip σn hσn1.le hσn2).congr (Filter.Eventually.of_forall fun y : ℝ ↦
          hψ_eq_φ ((σn : ℂ) + (y : ℂ) * Complex.I) (by
            intro h1; have := congrArg Complex.re h1; simp at this; linarith))
      exact (((differentiable_id.neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuous.comp
        (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable.smul
        hvi_n.aestronglyMeasurable)
    · set σn : ℝ := 1 + 1 / ((n : ℝ) + 2)
      have hσn1 : 1 < σn := by
        dsimp [σn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hσn2 : σn ≤ 2 := by
        dsimp [σn]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have hs_ne1 : ((σn : ℂ) + (y : ℂ) * Complex.I) ≠ 1 := by
        intro h1; have := congrArg Complex.re h1; simp at this; linarith
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre : (-((σn : ℂ) + (y : ℂ) * Complex.I)).re = -σn := by simp
      rw [hre, ← hψ_eq_φ _ hs_ne1]
      have hx_pow : x ^ (-σn) ≤ max (x ^ (-1 : ℝ)) (x ^ (-2 : ℝ)) := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith)).trans (le_max_right _ _)
      exact mul_le_mul hx_pow (hstrip_bd σn y hσn1.le hσn2) (norm_nonneg _) (by positivity)
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hσ_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h0
      have harg_tend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          atTop (𝓝 ((1 : ℂ) + (y : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hσ_tend).add tendsto_const_nhds
      have hψ_cont : ContinuousAt ψ ((1 : ℂ) + (y : ℂ) * Complex.I) :=
        ((differentiable_mellin_of_isHMinus hF _).mul
          (differentiableAt_invZetaExt_of_riemannZeta₁_ne_zero
            (riemannZeta₁_ne_zero_of_one_le_re (by simp)))).continuousAt
      have hpow_tend : Tendsto
          (fun n : ℕ ↦ (x : ℂ) ^ (-(((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
          atTop (𝓝 ((x : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)))) :=
        ((differentiable_id.neg.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).tendsto.comp
          harg_tend
      have hev : ∀ᶠ n : ℕ in atTop,
          (x : ℂ) ^ (-(((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) •
            φ (((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          (x : ℂ) ^ (-(((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) •
            ψ (((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        refine Filter.Eventually.of_forall fun n ↦ ?_
        congr 1; refine (hψ_eq_φ _ ?_).symm
        intro h1; have hre1 := congrArg Complex.re h1
        have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re] at hre1
        linarith
      exact (hpow_tend.smul (hψ_cont.tendsto.comp harg_tend)).congr' (hev.mono fun _ h ↦ h.symm)
  rw [h3_eq]
  have heq_const : mellinInv 3 φ x = mellinInv 1 ψ x :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hshift_n n) hlim
  rw [heq_const, mellinInv, mellinInv]
  congr 1
  refine integral_congr_ae ?_
  have hae : ∀ᵐ y : ℝ, y ≠ 0 := by
    rw [ae_iff]; simp
  refine hae.mono fun y hy ↦ ?_
  dsimp only
  rw [hψ_eq_φ _ fun h1 ↦ hy (by simpa using congrArg Complex.im h1)]

end Papers.arxiv_2404_11902

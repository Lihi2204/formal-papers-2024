module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_06411.Counterexample

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Examples of Mixing and Ergodic Inner Sequences and Subsequence Dichotomy

Formalizes Corollary 6.2 (`\label{cor:examples}`) and Corollary 1.5 (`\label{cor:mix1}`) of
*Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`):

- **Corollary 6.2(i) (`\label{cor:examples}`)**: if `∑ (1 - |g_n'(0)|) = ∞`, then `{\hat{G}_n}`
  admits a mixing subsequence (`exists_mixing_subseq_of_not_summable`).
- **Corollary 6.2(ii) (`\label{cor:examples}`)**: if there exist `0 < λ < 1`, `0 < c`, and `M₀`
  such that `# {n ∈ [a, b) : |g_n'(0)| ≤ λ} ≥ c (b - a)` whenever `b - a > M₀`, then `{\hat{G}_n}`
  is mixing (`isMixingSeq_of_uniform_density_deriv_le`).
- **Corollary 6.2(iii)(a) (`\label{cor:examples}`)**: if `∑ (1 - |g_n'(0)|) < ∞` and
  `arg g_n'(0) → θ` with `θ / (2π) ∉ ℚ` (van der Corput's difference theorem), then
  `{\hat{G}_n}` is ergodic (`isErgodicSeq_of_tendsto_arg_irrational`).
- **Corollary 6.2(iii)(b) (`\label{cor:examples}`)**: if `∑ (1 - |g_n'(0)|) < ∞` almost surely
  and the normalized arguments `arg g_n'(0) / (2π)` are i.i.d. with a non-atomic law (Robbins'
  theorem), then `{\hat{G}_n}` is ergodic with probability `1`
  (`ae_isErgodicSeq_of_iid_arg_nonAtomic`).
- **Corollary 1.5 (`\label{cor:mix1}`)**: `{g_n}` is contracting if and only if `{\hat{G}_n}`
  admits a mixing subsequence (`isContractingInnerSeq_iff_exists_mixing_subseq`).

## Main declarations

- `Papers.«arxiv-2405.06411».exists_mixing_subseq_of_not_summable`
- `Papers.«arxiv-2405.06411».isMixingSeq_of_uniform_density_deriv_le`
- `Papers.«arxiv-2405.06411».isErgodicSeq_of_tendsto_arg_irrational`
- `Papers.«arxiv-2405.06411».counterexample_cor_examples_iii_a_radian_literal`
- `Papers.«arxiv-2405.06411».ae_isErgodicSeq_of_iid_arg_nonAtomic`
- `Papers.«arxiv-2405.06411».isContractingInnerSeq_iff_exists_mixing_subseq`

## Source correspondence

- `\label{cor:examples}` (parts (i), (ii), (iii)(a), (iii)(b)):
  `exists_mixing_subseq_of_not_summable`, `isMixingSeq_of_uniform_density_deriv_le`,
  `isErgodicSeq_of_tendsto_arg_irrational`, `ae_isErgodicSeq_of_iid_arg_nonAtomic`.
- `\label{cor:mix1}`: `isContractingInnerSeq_iff_exists_mixing_subseq`.

## Formalization notes

- In `arXiv:2405.06411` (`main.tex`, Corollary 6.2(iii)(a), line 504), the hypothesis on the
  limiting argument $\theta = \lim_{n \to \infty} \arg g_n'(0)$ (measured in radians, so that
  $e^{i\theta} \in \partial\mathbb{D}$) is stated as $\theta \in \mathbb{R} \setminus \mathbb{Q}$
  rather than $\theta / (2\pi) \in \mathbb{R} \setminus \mathbb{Q}$. For $\theta = \pi \notin
  \mathbb{Q}$ and $g_n(z) = -z$, one has $\arg g_n'(0) = \pi$ and $G_n(z) = (-1)^n z$, which is
  periodic of period $2$ and hence not ergodic (`counterexample_cor_examples_iii_a_radian_literal`).
  `isErgodicSeq_of_tendsto_arg_irrational` states the repaired condition `Irrational (θ / (2 * π))`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

section ExamplesAndSubsequenceDichotomy

/-! ### Helper identities for arguments and exponential sums -/

private lemma stdExp_div_two_pi (θ : ℝ) :
    CircleMethod.stdExp (θ / (2 * Real.pi)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [CircleMethod.stdExp_def]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma stdExp_eq_one_iff_exists_int (x : ℝ) :
    CircleMethod.stdExp x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro hx
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one x
    rw [hx, sub_self, norm_zero] at h4
    have h0 : Real.distInt x = 0 := le_antisymm (by linarith) (Real.distInt_nonneg x)
    exact Real.distInt_eq_zero_iff.mp h0
  · rintro ⟨k, rfl⟩
    exact CircleMethod.stdExp_intCast k

private lemma unit_eq_stdExp_arg {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) = CircleMethod.stdExp (w.arg / (2 * Real.pi)) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  rw [stdExp_div_two_pi, div_eq_iff hn, mul_comm, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

private lemma deriv_innerCompSeq_ne_zero_of_forall_ne_zero {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hd_ne : ∀ n, deriv (g n) 0 ≠ 0) (n : ℕ) :
    deriv (innerCompSeq g n) 0 ≠ 0 := by
  rw [deriv_innerCompSeq_zero hg hg0 n]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd_ne k

private lemma unit_deriv_innerCompSeq_pow_eq_stdExp {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hd_ne : ∀ n, deriv (g n) 0 ≠ 0) (ℓ n : ℕ) :
    (deriv (innerCompSeq g n) 0 / (‖deriv (innerCompSeq g n) 0‖ : ℂ)) ^ ℓ =
      CircleMethod.stdExp ((ℓ : ℝ) *
        ∑ k ∈ Finset.range n, (deriv (g k) 0).arg / (2 * Real.pi)) := by
  have h1 : deriv (innerCompSeq g n) 0 / (‖deriv (innerCompSeq g n) 0‖ : ℂ) =
      CircleMethod.stdExp (∑ k ∈ Finset.range n, (deriv (g k) 0).arg / (2 * Real.pi)) := by
    induction n with
    | zero => rw [innerCompSeq_zero]; simp
    | succ m ih =>
        have hdm : deriv (innerCompSeq g m) 0 ≠ 0 :=
          deriv_innerCompSeq_ne_zero_of_forall_ne_zero hg hg0 hd_ne m
        have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
        have hd1 : DifferentiableAt ℂ (g m) (innerCompSeq g m 0) := by
          rw [innerCompSeq_apply_zero hg0 m]
          exact (hg m).differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
        have hd2 : DifferentiableAt ℂ (innerCompSeq g m) 0 :=
          (isInnerFunction_innerCompSeq hg m).differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds h0)
        rw [innerCompSeq_succ, deriv_comp 0 hd1 hd2, innerCompSeq_apply_zero hg0 m,
          norm_mul, Complex.ofReal_mul, mul_div_mul_comm, ih, unit_eq_stdExp_arg (hd_ne m),
          Finset.sum_range_succ, add_comm, CircleMethod.stdExp_add]
  rw [h1, CircleMethod.stdExp_nat_mul]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (le_trans (h0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg s h0 h1

private lemma tendsto_finset_sum_aux {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {ι : Type*} (S : Finset ι) (f : ι → α → E) (a : ι → E)
    (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i S hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i S, f j x) = fun x ↦ f i x + ∑ j ∈ S, f j x := by
        ext x; exact Finset.sum_insert hi
      rw [heq, Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_Icc_sub_mul_eq_sum_sum (H : ℕ) (w : ℂ) :
    ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * w ^ d =
      ∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k, w ^ d := by
  induction H with
  | zero => simp
  | succ H ih =>
      rcases Nat.eq_zero_or_pos H with rfl | hH
      · simp
      · have hH1 : H = H - 1 + 1 := by omega
        have hstep_lhs : ∑ d ∈ Finset.Icc 1 H, ((H + 1 - d : ℕ) : ℝ) * w ^ d =
            (∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * w ^ d) +
              ∑ d ∈ Finset.Icc 1 H, w ^ d := by
          conv_lhs => rw [hH1, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (H - 1))]
          simp only [← hH1, Nat.add_sub_self_left]
          rw [hH1, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (H - 1))]
          simp only [← hH1, Nat.cast_one, Complex.ofReal_one, one_mul, ← add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdH : d ≤ H := le_trans (Finset.mem_Icc.mp hd).2 (Nat.sub_le H 1)
          have hsub : ((H + 1 - d : ℕ) : ℝ) = ((H - d : ℕ) : ℝ) + 1 := by
            have hNat : H + 1 - d = (H - d) + 1 := by omega
            rw [hNat]; push_cast; ring
          rw [hsub]; push_cast; ring
        have hstep_rhs : ∑ k ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 k, w ^ d =
            (∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k, w ^ d) +
              ∑ d ∈ Finset.Icc 1 H, w ^ d := by
          conv_lhs => rw [hH1, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (H - 1))]
          simp only [← hH1]
        rw [Nat.add_sub_cancel, hstep_lhs, hstep_rhs, ih]

private lemma norm_sum_Icc_pow_le {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne1 : w ≠ 1) (k : ℕ) :
    ‖∑ d ∈ Finset.Icc 1 k, w ^ d‖ ≤ 2 / ‖w - 1‖ := by
  have hsum_eq : ∑ d ∈ Finset.Icc 1 k, w ^ d = w * ∑ j ∈ Finset.range k, w ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ ↦ d - 1) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
    · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_Icc] at hd₁ hd₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd; simp only [Finset.mem_Icc] at hd
      rw [← pow_succ', show d - 1 + 1 = d by omega]
  rw [hsum_eq, geom_sum_eq hw_ne1, norm_mul, hw_norm, one_mul, norm_div]
  have hnum : ‖w ^ k - 1‖ ≤ 2 := by
    calc ‖w ^ k - 1‖ ≤ ‖w ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw_norm, one_pow, norm_one]; norm_num
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

/-! ### Corollary 6.2(i): Mixing Subsequences from Divergence of `∑ (1 - |g_n'(0)|)` -/

/-- **Corollary 6.2(i) (`\label{cor:examples}`)**: if `∑ (1 - |g_n'(0)|) = ∞`, then `{\hat{G}_n}`
admits a mixing subsequence. -/
theorem exists_mixing_subseq_of_not_summable {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hdiv : ¬ Summable (fun n : ℕ ↦ 1 - ‖deriv (g n) 0‖)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ (∀ k, 1 ≤ sub k) ∧
      IsMixingSeq Complex.unitCircleMeasure (fun k ↦ innerBoundarySeq g (sub (k - 1))) := by
  let d : ℕ → ℝ := fun n ↦ 1 - ‖deriv (g n) 0‖
  have hd_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦
    sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_closedBall (hg n).differentiableOn (hg0 n)
      (fun w hw ↦ ((hg n).norm_lt_one hw).le))
  have htends : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, d j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hd_nonneg).mp hdiv
  have hex_block : ∀ a : ℕ, ∃ b : ℕ, a < b ∧
      ∏ j ∈ Finset.Ico a b, ‖deriv (g j) 0‖ ≤ (1 / 2 : ℝ) := by
    intro a
    let C : ℝ := ∑ j ∈ Finset.range a, d j
    have htends_tail : Tendsto (fun b : ℕ ↦ ∑ j ∈ Finset.Ico a b, d j) atTop atTop := by
      have hsub : Tendsto (fun b : ℕ ↦ (∑ j ∈ Finset.range b, d j) - C) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-C) htends
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop a] with b hb
      have hsplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
        ext j; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico]
          at hj1 hj2; omega
      dsimp [C]
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (htends_tail.eventually_ge_atTop (Real.log 2))
    let b : ℕ := max (a + 1) B
    refine ⟨b, by dsimp [b]; omega, ?_⟩
    have hlog : Real.log 2 ≤ ∑ j ∈ Finset.Ico a b, d j := hB b (le_max_right _ _)
    have hprod_le_exp : ∏ j ∈ Finset.Ico a b, ‖deriv (g j) 0‖ ≤
        Real.exp (-∑ j ∈ Finset.Ico a b, d j) := by
      have hterm : ∀ j ∈ Finset.Ico a b, ‖deriv (g j) 0‖ ≤ Real.exp (-d j) := fun j _ ↦ by
        have h := Real.add_one_le_exp (-d j)
        dsimp [d] at h ⊢
        linarith
      calc ∏ j ∈ Finset.Ico a b, ‖deriv (g j) 0‖
          ≤ ∏ j ∈ Finset.Ico a b, Real.exp (-d j) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) hterm
        _ = Real.exp (∑ j ∈ Finset.Ico a b, -d j) := (Real.exp_sum _ _).symm
        _ = Real.exp (-∑ j ∈ Finset.Ico a b, d j) := by rw [Finset.sum_neg_distrib]
    calc ∏ j ∈ Finset.Ico a b, ‖deriv (g j) 0‖
        ≤ Real.exp (-∑ j ∈ Finset.Ico a b, d j) := hprod_le_exp
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = (1 / 2 : ℝ) := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  let sub0 : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hex_block prev).choose
  have hsub0_step : ∀ k : ℕ, sub0 k < sub0 (k + 1) ∧
      ∏ j ∈ Finset.Ico (sub0 k) (sub0 (k + 1)), ‖deriv (g j) 0‖ ≤ (1 / 2 : ℝ) :=
    fun k ↦ (hex_block (sub0 k)).choose_spec
  have hsub0_mono : StrictMono sub0 := strictMono_nat_of_lt_succ fun k ↦ (hsub0_step k).1
  let sub : ℕ → ℕ := fun k ↦ sub0 (k + 1)
  have hsub_mono : StrictMono sub := fun a b hab ↦ hsub0_mono (Nat.add_lt_add_right hab 1)
  have hsub1 : ∀ k : ℕ, 1 ≤ sub k := fun k ↦ by
    change 0 < sub k
    exact hsub0_mono (Nat.succ_pos k)
  refine ⟨sub, hsub_mono, hsub1, ?_⟩
  let gtilde : ℕ → ℂ → ℂ := fun k ↦ innerCompBlock g (sub0 k) (sub0 (k + 1))
  have hgt_inner : ∀ k : ℕ, Complex.IsInnerFunction (gtilde k) := fun k ↦
    isInnerFunction_innerCompBlock hg (sub0 k) (sub0 (k + 1))
  have hgt_zero : ∀ k : ℕ, gtilde k 0 = 0 := fun k ↦
    innerCompBlock_apply_zero hg0 (sub0 k) (sub0 (k + 1))
  have hgt_deriv_le : ∀ k : ℕ, ‖deriv (gtilde k) 0‖ ≤ (1 / 2 : ℝ) := by
    intro k
    dsimp [gtilde]
    rw [deriv_innerCompBlock_zero hg hg0 (hsub0_step k).1.le, norm_prod]
    exact (hsub0_step k).2
  have hcomp_gt : ∀ n : ℕ, innerCompSeq gtilde n = innerCompSeq g (sub0 n) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [innerCompSeq_succ, ih]
        dsimp [gtilde]
        exact innerCompBlock_comp_innerCompSeq g (hsub0_step k).1.le
  have hmix_gt : IsMixingSeq Complex.unitCircleMeasure (innerBoundarySeq gtilde) := by
    refine isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt hgt_inner hgt_zero ?_
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M₀, fun N M hM0 hMN ↦ ?_⟩
    have hprod_le : ∏ k ∈ Finset.Ico (N - M) N, ‖deriv (gtilde k) 0‖ ≤ (1 / 2 : ℝ) ^ M := by
      calc ∏ k ∈ Finset.Ico (N - M) N, ‖deriv (gtilde k) 0‖
          ≤ ∏ _k ∈ Finset.Ico (N - M) N, (1 / 2 : ℝ) :=
            prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hgt_deriv_le k)
        _ = (1 / 2 : ℝ) ^ M := by
            simp [Nat.card_Ico, show N - (N - M) = M by omega]
    have hpow_lt : (1 / 2 : ℝ) ^ M < ε :=
      (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr hM0 |>.trans hM₀
    exact hprod_le.trans_lt hpow_lt
  intro σ hσ hσ1 φ hφ
  refine (hmix_gt σ hσ hσ1 φ hφ).congr fun N ↦ ?_
  have hterm_eq : ∀ k : ℕ, innerBoundarySeq gtilde (σ (k - 1)) =
      innerBoundarySeq g (sub (σ (k - 1) - 1)) := by
    intro k
    have hσk1 : 1 ≤ σ (k - 1) := hσ1 (k - 1)
    have harg_eq : σ (k - 1) - 1 + 1 = σ (k - 1) := by omega
    have hidx : sub (σ (k - 1) - 1) = sub0 (σ (k - 1)) := by
      dsimp [sub]
      rw [harg_eq]
    rw [innerBoundarySeq_def, innerBoundarySeq_def, hidx, hcomp_gt]
  congr 2; ext x; congr 4
  refine Finset.sum_congr (M := ℂ) rfl fun n _ ↦ ?_
  dsimp only
  rw [hterm_eq n]

/-! ### Corollary 6.2(ii): Mixing under Uniform Density of Small Derivatives -/

/-- **Corollary 6.2(ii) (`\label{cor:examples}`)**: if there exist `0 < λ < 1`, `0 < c`, and `M₀`
such that `# {n ∈ [a, b) : |g_n'(0)| ≤ λ} ≥ c (b - a)` whenever `b - a > M₀`, then `{\hat{G}_n}`
is mixing. -/
theorem isMixingSeq_of_uniform_density_deriv_le {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) (M₀ : ℕ)
    (hdens : ∀ a b : ℕ, M₀ < b - a →
      c * ((b - a : ℕ) : ℝ) ≤
        (((Finset.Ico a b).filter (fun n ↦ ‖deriv (g n) 0‖ ≤ lam)).card : ℝ)) :
    IsMixingSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  refine isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt hg hg0 ?_
  intro ε hε
  have hbase_lt : lam ^ c < 1 := Real.rpow_lt_one hlam0.le hlam1 hc
  obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one hε hbase_lt
  refine ⟨max M₀ M₁, fun N M hM_gt hMN ↦ ?_⟩
  have hM_gt0 : M₀ < M := (le_max_left M₀ M₁).trans_lt hM_gt
  have hM_gt1 : M₁ < M := (le_max_right M₀ M₁).trans_lt hM_gt
  let s : Finset ℕ := Finset.Ico (N - M) N
  let p : ℕ → Prop := fun n ↦ ‖deriv (g n) 0‖ ≤ lam
  have hsub_eq : N - (N - M) = M := by omega
  have hcard_ge : c * (M : ℝ) ≤ ((s.filter p).card : ℝ) := by
    have h1 := hdens (N - M) N (by omega)
    rwa [hsub_eq] at h1
  have hgood_le : ∏ j ∈ s.filter p, ‖deriv (g j) 0‖ ≤ lam ^ ((s.filter p).card) := by
    calc ∏ j ∈ s.filter p, ‖deriv (g j) 0‖
        ≤ ∏ _j ∈ s.filter p, lam :=
          prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ (Finset.mem_filter.mp hj).2
      _ = lam ^ ((s.filter p).card) := by simp
  have hbad_le : ∏ j ∈ s.filter (fun n ↦ ¬ p n), ‖deriv (g j) 0‖ ≤ 1 :=
    prod_le_one_of_nonneg_le_one _ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
      norm_deriv_zero_le_one_of_mapsTo_closedBall (hg j).differentiableOn (hg0 j)
        (fun w hw ↦ ((hg j).norm_lt_one hw).le)
  have hprod_split : ∏ j ∈ s, ‖deriv (g j) 0‖ ≤ lam ^ ((s.filter p).card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s p (fun j ↦ ‖deriv (g j) 0‖)]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hbad_le).trans
      hgood_le
  have hrpow_le : lam ^ ((s.filter p).card : ℝ) ≤ (lam ^ c) ^ M := by
    rw [← Real.rpow_natCast (lam ^ c) M, ← Real.rpow_mul hlam0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1.le hcard_ge
  rw [Real.rpow_natCast] at hrpow_le
  have hpow_lt : (lam ^ c) ^ M < ε :=
    ((pow_lt_pow_iff_right_of_lt_one₀ (Real.rpow_pos_of_pos hlam0 c) hbase_lt).mpr
      hM_gt1).trans hM₁
  exact hprod_split.trans_lt (hrpow_le.trans_lt hpow_lt)

/-! ### Corollary 6.2(iii)(a): Ergodicity from Irrational Limiting Argument -/

/-- **Corollary 6.2(iii)(a) (`\label{cor:examples}`)**: if `∑ (1 - |g_n'(0)|) < ∞` (so `{g_n}` is
not contracting) and `arg g_n'(0) → θ` with `θ / (2π) ∉ ℚ`, then `{\hat{G}_n}` is ergodic.
(See `README.md#formalization-notes` and `counterexample_cor_examples_iii_a_radian_literal` for why
irrationality of
`θ / (2π)` rather than `θ` is required.) -/
theorem isErgodicSeq_of_tendsto_arg_irrational {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hg_deriv : ∀ n, deriv (g n) 0 ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ 1 - ‖deriv (g n) 0‖))
    {θ : ℝ} (hirr : Irrational (θ / (2 * Real.pi)))
    (harg : Tendsto (fun n : ℕ ↦ (deriv (g n) 0).arg) atTop (𝓝 θ)) :
    IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  have hncont : ¬ IsContractingInnerSeq g := fun hcont ↦
    ((isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv hg hg0).mp hcont) hsum
  have hz_unit : ∀ n : ℕ, 1 ≤ n →
      ‖deriv (innerCompSeq g n) 0 / (‖deriv (innerCompSeq g n) 0‖ : ℂ)‖ = 1 := by
    intro n _
    have hd_ne : deriv (innerCompSeq g n) 0 ≠ 0 :=
      deriv_innerCompSeq_ne_zero_of_forall_ne_zero hg hg0 hg_deriv n
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hd_ne)]
  rw [isErgodicSeq_innerBoundarySeq_iff_of_not_contracting hg hg0 hg_deriv hncont,
    isEquidistributedOnCircle_iff_tendsto_pow_avg hz_unit]
  intro ℓ hℓ
  let α : ℝ := θ / (2 * Real.pi)
  let x : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (deriv (g k) 0).arg / (2 * Real.pi)
  let z : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((ℓ : ℝ) * x n)
  have hz_eq : ∀ n : ℕ,
      (deriv (innerCompSeq g n) 0 / (‖deriv (innerCompSeq g n) 0‖ : ℂ)) ^ ℓ = z n :=
    unit_deriv_innerCompSeq_pow_eq_stdExp hg hg0 hg_deriv ℓ
  simp_rw [hz_eq]
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let w : ℂ := CircleMethod.stdExp ((ℓ : ℝ) * α)
  have hw_norm : ‖w‖ = 1 := CircleMethod.norm_stdExp _
  have hw_ne1 : w ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := (stdExp_eq_one_iff_exists_int ((ℓ : ℝ) * α)).mp h1
    exact (hirr.natCast_mul (by omega : ℓ ≠ 0)).ne_int k hk
  have hw_sub_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne1)
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (2 * (1 + 4 / ‖w - 1‖) / (ε ^ 2 / 2))
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_trans (by positivity) hH_gt
  have hH_ge1 : 1 ≤ H := Nat.cast_pos.mp hH_pos
  have hH_bound : 1 / (H : ℝ) + 4 / ((H : ℝ) * ‖w - 1‖) < ε ^ 2 / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hH_gt
    have hpos2 : 0 < 1 + 4 / ‖w - 1‖ := by positivity
    have h1 : 1 / (H : ℝ) + 4 / ((H : ℝ) * ‖w - 1‖) =
        (1 + 4 / ‖w - 1‖) / (H : ℝ) := by field_simp [hH_pos.ne', hw_sub_pos.ne']
    rw [h1, div_lt_iff₀ hH_pos]
    linarith
  have hcorr_tend : ∀ d ∈ Finset.Icc 1 (H - 1),
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j))
        atTop (𝓝 (w ^ d)) := by
    intro d hd
    have hterm_tend : Tendsto (fun j : ℕ ↦ z (j + d) * star (z j)) atTop (𝓝 (w ^ d)) := by
      have hdiff_tend : Tendsto (fun j : ℕ ↦ x (j + d) - x j) atTop (𝓝 ((d : ℝ) * α)) := by
        have hsum_tend : Tendsto (fun j : ℕ ↦
              ∑ r ∈ Finset.range d, (deriv (g (j + r)) 0).arg / (2 * Real.pi))
            atTop (𝓝 (∑ _r ∈ Finset.range d, α)) :=
          tendsto_finset_sum_aux _ _ _ fun r _ ↦
            (harg.comp (tendsto_add_atTop_nat r)).div_const (2 * Real.pi)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_tend
        refine hsum_tend.congr fun j ↦ ?_
        dsimp [x]
        have hrange : Finset.range (j + d) = Finset.range j ∪ Finset.Ico j (j + d) := by
          ext k; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.range j) (Finset.Ico j (j + d)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico]
            at hk1 hk2; omega
        rw [hrange, Finset.sum_union hdisj, add_sub_cancel_left]
        refine Finset.sum_bij (fun r _ ↦ j + r) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hexp_tend : Tendsto (fun j : ℕ ↦ CircleMethod.stdExp ((ℓ : ℝ) * (x (j + d) - x j)))
          atTop (𝓝 (CircleMethod.stdExp ((ℓ : ℝ) * ((d : ℝ) * α)))) :=
        ((CircleMethod.continuous_stdExp.continuousAt.tendsto).comp
          (tendsto_const_nhds.mul hdiff_tend))
      dsimp [z, w]
      have hgoal_eq : (d : ℝ) * ((ℓ : ℝ) * α) = (ℓ : ℝ) * ((d : ℝ) * α) := by ring
      rw [← CircleMethod.stdExp_nat_mul, hgoal_eq]
      refine hexp_tend.congr' ?_
      filter_upwards with j
      rw [← Complex.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
      congr 1; ring
    have hces := tendsto_cesaro_avg_of_tendsto_zero
      (a := fun j : ℕ ↦ ‖z (j + d) * star (z j) - w ^ d‖)
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hterm_tend))
    have htail : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (d : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
        (d : ℝ)
    have hsum_lim : Tendsto (fun N : ℕ ↦
        ((N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, ‖z (j + d) * star (z j) - w ^ d‖) +
          (N : ℝ)⁻¹ * (d : ℝ)) atTop (𝓝 0) := by
      simpa using hces.add htail
    refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (d + 1)] with N hN
    have hdecomp : (N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j) - w ^ d =
        (N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), (z (j + d) * star (z j) - w ^ d) -
          (N : ℂ)⁻¹ * ((d : ℂ) * w ^ d) := by
      have hcard : (Finset.Icc 1 (N - d)).card = N - d := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega)]
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp [hN_ne]
      ring
    rw [hdecomp]
    have hsub_le : ∑ j ∈ Finset.Icc 1 (N - d), ‖z (j + d) * star (z j) - w ^ d‖ ≤
        ∑ j ∈ Finset.Icc 1 N, ‖z (j + d) * star (z j) - w ^ d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun _ _ _ ↦ norm_nonneg _
    have htail_norm : ‖(N : ℂ)⁻¹ * ((d : ℂ) * w ^ d)‖ = (N : ℝ)⁻¹ * (d : ℝ) := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
        hw_norm, one_pow, mul_one]
    calc ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), (z (j + d) * star (z j) - w ^ d) -
            (N : ℂ)⁻¹ * ((d : ℂ) * w ^ d)‖
        ≤ ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), (z (j + d) * star (z j) - w ^ d)‖ +
            ‖(N : ℂ)⁻¹ * ((d : ℂ) * w ^ d)‖ := norm_sub_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), ‖z (j + d) * star (z j) - w ^ d‖ +
            (N : ℝ)⁻¹ * (d : ℝ) := by
          rw [norm_mul, norm_inv, Complex.norm_natCast, htail_norm]
          have hns := norm_sum_le (Finset.Icc 1 (N - d)) (fun j ↦ z (j + d) * star (z j) - w ^ d)
          gcongr
      _ ≤ ((N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, ‖z (j + d) * star (z j) - w ^ d‖) +
            (N : ℝ)⁻¹ * (d : ℝ) := by
          gcongr
  let L : ℝ := 1 / (H : ℝ) + (2 / ((H : ℝ) ^ 2)) *
      ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re
  have hL_lt : L < ε ^ 2 / 2 := by
    have hsum_norm : ‖∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * w ^ d‖ ≤
        2 * (H : ℝ) / ‖w - 1‖ := by
      rw [sum_Icc_sub_mul_eq_sum_sum]
      calc ‖∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k, w ^ d‖
          ≤ ∑ k ∈ Finset.Icc 1 (H - 1), ‖∑ d ∈ Finset.Icc 1 k, w ^ d‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 (H - 1), (2 / ‖w - 1‖) :=
            Finset.sum_le_sum fun k _ ↦ norm_sum_Icc_pow_le hw_norm hw_ne1 k
        _ = ((H - 1 : ℕ) : ℝ) * (2 / ‖w - 1‖) := by simp [Nat.card_Icc]
        _ ≤ (H : ℝ) * (2 / ‖w - 1‖) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
        _ = 2 * (H : ℝ) / ‖w - 1‖ := by ring
    have hre_le : ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re ≤
        2 * (H : ℝ) / ‖w - 1‖ := by
      have hcast : ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re =
          (∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * w ^ d).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by simp
      rw [hcast]
      exact (Complex.re_le_norm _).trans hsum_norm
    have hprod_le : (2 / ((H : ℝ) ^ 2)) *
        ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re ≤
          4 / ((H : ℝ) * ‖w - 1‖) := by
      calc (2 / ((H : ℝ) ^ 2)) *
            ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re
          ≤ (2 / ((H : ℝ) ^ 2)) * (2 * (H : ℝ) / ‖w - 1‖) :=
            mul_le_mul_of_nonneg_left hre_le (by positivity)
        _ = 4 / ((H : ℝ) * ‖w - 1‖) := by field_simp [hH_pos.ne', hw_sub_pos.ne']; ring
    dsimp [L]
    linarith
  let U : ℕ → ℝ := fun N ↦
    ((N + H - 1 : ℝ) / ((N : ℝ) * (H : ℝ) ^ 2)) *
      ((H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) *
        ((N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j)).re)
  have hU_tend : Tendsto U atTop (𝓝 L) := by
    have hpref : Tendsto (fun N : ℕ ↦ (N + H - 1 : ℝ) / ((N : ℝ) * (H : ℝ) ^ 2))
        atTop (𝓝 (((H : ℝ) ^ 2)⁻¹)) := by
      have hH2_ne : (H : ℝ) ^ 2 ≠ 0 := by positivity
      have hrew : ∀ᶠ N : ℕ in atTop,
          (N + H - 1 : ℝ) / ((N : ℝ) * (H : ℝ) ^ 2) =
            ((H : ℝ) ^ 2)⁻¹ * (1 + ((H : ℝ) - 1) * ((N : ℝ))⁻¹) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN_ne : (N : ℝ) ≠ 0 := by positivity
        field_simp [hN_ne, hH2_ne]
        ring
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have h1 : Tendsto (fun N : ℕ ↦ 1 + ((H : ℝ) - 1) * ((N : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
            ((H : ℝ) - 1))
      simpa using h1.const_mul (((H : ℝ) ^ 2)⁻¹)
    have hsum_tend : Tendsto (fun N : ℕ ↦
        (H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) *
          ((N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j)).re)
        atTop (𝓝 ((H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_finset_sum_aux _ _ _ fun d hd ↦ ?_))
      exact tendsto_const_nhds.mul
        (Complex.continuous_re.continuousAt.tendsto.comp (hcorr_tend d hd))
    have hmul := hpref.mul hsum_tend
    have hL_eq : ((H : ℝ) ^ 2)⁻¹ *
        ((H : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) * (w ^ d).re) = L := by
      dsimp [L]; field_simp [hH_pos.ne']
    rwa [hL_eq] at hmul
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hU_tend.eventually_lt_const hL_lt)
  refine ⟨max N₁ H, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := by have := le_max_right N₁ H; omega
  have hN_ge_H : H ≤ N := le_max_right N₁ H |>.trans hN
  have hvdc := Real.sq_norm_avg_shift_le_re_sum_of_one_le
    (z := z) (fun n _ ↦ (CircleMethod.norm_stdExp _).le) hN_ge1 hH_ge1 0
  simp only [Nat.add_zero] at hvdc
  have hmin : min (H - 1) (N - 1) = H - 1 := min_eq_left (by omega)
  rw [hmin] at hvdc
  have hU_eq : ((N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
      ((H : ℝ) * (N : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1),
        ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j)).re) = U N := by
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hsum_factor : ∑ d ∈ Finset.Icc 1 (H - 1),
        ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j)).re =
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℝ) *
          ((N : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (N - d), z (j + d) * star (z j)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      field_simp [hN_ne]
    rw [hsum_factor]
    dsimp [U]
    field_simp [hN_ne, hH_pos.ne']
  have hsq_lt : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2 < ε ^ 2 := by
    calc ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n‖ ^ 2
        ≤ U N := by rwa [hU_eq] at hvdc
      _ < ε ^ 2 / 2 := hN₁ N ((le_max_left N₁ H).trans hN)
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z n), hε]

/-- **Errata witness for `main.tex:504` (Corollary 6.2(iii)(a))**: the rotation sequence
`g_n(z) = -z` has `arg g_n'(0) = π ∈ ℝ \ ℚ` (irrational in radians) and
`∑ (1 - |g_n'(0)|) = 0 < ∞`, yet `G_n(z) = (-1)^n z` is periodic of period `2` and therefore
**not** ergodic on `(∂𝔻, m)`. -/
theorem counterexample_cor_examples_iii_a_radian_literal :
    let g : ℕ → ℂ → ℂ := fun _ z ↦ -z
    (∀ n, Complex.IsInnerFunction (g n)) ∧
    (∀ n, g n 0 = 0) ∧
    (∀ n, deriv (g n) 0 ≠ 0) ∧
    Summable (fun n : ℕ ↦ 1 - ‖deriv (g n) 0‖) ∧
    Irrational Real.pi ∧
    Tendsto (fun n : ℕ ↦ (deriv (g n) 0).arg) atTop (𝓝 Real.pi) ∧
    ¬ IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  intro g
  have hg_inner : ∀ n, Complex.IsInnerFunction (g n) := by
    intro n
    refine ⟨differentiableOn_id.neg, fun z hz ↦ ?_, ?_⟩
    · simpa [g] using hz
    · filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      refine ⟨-ξ, ?_, ?_⟩
      · simpa [Complex.mem_unitCircleSet_iff] using Complex.mem_unitCircleSet_iff.mp hξ
      · dsimp [g]
        have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) * ξ) :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hg_zero : ∀ n, g n 0 = 0 := fun _ ↦ by simp [g]
  have hg_deriv_eq : ∀ n, deriv (g n) 0 = -1 := by
    intro n
    have hd : HasDerivAt (fun z : ℂ ↦ -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    exact hd.deriv
  refine ⟨hg_inner, hg_zero, fun n ↦ by simp [hg_deriv_eq n], ?_, irrational_pi, ?_, ?_⟩
  · simp [hg_deriv_eq]
  · simp [hg_deriv_eq, Complex.arg_neg_one]
  · intro herg
    rw [isErgodicSeq_innerBoundarySeq_iff hg_inner hg_zero] at herg
    have herg2 := herg 2 (by norm_num)
    have hsq_one : ∀ m n : ℕ, m ≤ n →
        ((deriv (innerCompBlock g m n) 0) ^ 2).re = 1 := by
      intro m n hmn
      rw [deriv_innerCompBlock_zero hg_inner hg_zero hmn]
      simp [hg_deriv_eq, ← pow_mul]
    have hlower : ∀ N : ℕ, 4 ≤ N → (1 / 9 : ℝ) ≤
        ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1),
          ∑ n ∈ Finset.Icc (m + 1) N, ((deriv (innerCompBlock g m n) 0) ^ 2).re := by
      intro N hN
      have hsum_val : ∑ m ∈ Finset.Icc 1 (N - 1),
            ∑ n ∈ Finset.Icc (m + 1) N, ((deriv (innerCompBlock g m n) 0) ^ 2).re =
          ∑ m ∈ Finset.Icc 1 (N - 1), ((N - m : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have h1 : ∑ n ∈ Finset.Icc (m + 1) N, ((deriv (innerCompBlock g m n) 0) ^ 2).re =
            ∑ _n ∈ Finset.Icc (m + 1) N, (1 : ℝ) :=
          Finset.sum_congr rfl fun n hn ↦ hsq_one m n (by have := (Finset.mem_Icc.mp hn).1; omega)
        rw [h1]
        simp [Nat.card_Icc]
      rw [hsum_val]
      have hge_half : ((N / 2 : ℕ) : ℝ) * ((N / 2 : ℕ) : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 (N - 1), ((N - m : ℕ) : ℝ) := by
        have hsub : Finset.Icc 1 (N / 2) ⊆ Finset.Icc 1 (N - 1) :=
          Finset.Icc_subset_Icc_right (by omega)
        calc ((N / 2 : ℕ) : ℝ) * ((N / 2 : ℕ) : ℝ)
            = ∑ _m ∈ Finset.Icc 1 (N / 2), ((N / 2 : ℕ) : ℝ) := by simp [Nat.card_Icc]
          _ ≤ ∑ m ∈ Finset.Icc 1 (N / 2), ((N - m : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_le : m ≤ N / 2 := (Finset.mem_Icc.mp hm).2
              exact_mod_cast (by omega : N / 2 ≤ N - m)
          _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1), ((N - m : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      have hN_le : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ 3 * (N / 2))
      have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      rw [le_inv_mul_iff₀ hN2_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (N / 2)]
    have hlim_ge : (1 / 9 : ℝ) ≤ 0 :=
      ge_of_tendsto herg2 ((Filter.eventually_ge_atTop 4).mono hlower)
    norm_num at hlim_ge

/-! ### Corollary 6.2(iii)(b): Almost-Sure Ergodicity for I.I.D. Non-Atomic Arguments -/

private lemma integrable_finset_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S', f i x) = fun x ↦ f a x + ∑ i ∈ S', f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a S')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ S, f i x ∂μ = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S', f i x) = fun x ↦ f a x + ∑ i ∈ S', f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a S'))
        (integrable_finset_sum_aux S' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Corollary 6.2(iii)(b) (`\label{cor:examples}`)**: if `∑ (1 - |g_n'(0)|) < ∞` almost surely
and the normalized arguments `arg g_n'(0) / (2π)` are i.i.d. with a non-atomic distribution
(Robbins' equidistribution theorem `[Rob53, Theorem 2]`), then `{\hat{G}_n}` is ergodic with
probability `1`. -/
theorem ae_isErgodicSeq_of_iid_arg_nonAtomic {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {g : Ω → ℕ → ℂ → ℂ}
    (hg : ∀ᵐ ω ∂ℙ, ∀ n, Complex.IsInnerFunction (g ω n))
    (hg0 : ∀ᵐ ω ∂ℙ, ∀ n, g ω n 0 = 0)
    (hg_deriv : ∀ᵐ ω ∂ℙ, ∀ n, deriv (g ω n) 0 ≠ 0)
    (hsum : ∀ᵐ ω ∂ℙ, Summable (fun n : ℕ ↦ 1 - ‖deriv (g ω n) 0‖))
    (hX_meas : ∀ n : ℕ, Measurable (fun ω : Ω ↦ (deriv (g ω n) 0).arg / (2 * Real.pi)))
    (hX_indep : ProbabilityTheory.iIndepFun
      (fun n : ℕ ↦ fun ω : Ω ↦ (deriv (g ω n) 0).arg / (2 * Real.pi)) ℙ)
    (hX_ident : ∀ n : ℕ, ProbabilityTheory.IdentDistrib
      (fun ω : Ω ↦ (deriv (g ω n) 0).arg / (2 * Real.pi))
      (fun ω : Ω ↦ (deriv (g ω 0) 0).arg / (2 * Real.pi)) ℙ ℙ)
    (hX_nonatomic : MeasureTheory.NullSingletonClass
      (ℙ.map (fun ω : Ω ↦ (deriv (g ω 0) 0).arg / (2 * Real.pi)))) :
    ∀ᵐ ω ∂ℙ, IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq (g ω)) := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ (deriv (g ω n) 0).arg / (2 * Real.pi)
  have hae_equidist : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᵐ ω ∂ℙ,
      Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((ℓ : ℝ) * ∑ k ∈ Finset.range n, X k ω))
        atTop (𝓝 0) := by
    intro ℓ hℓ
    let Y : ℕ → Ω → ℂ := fun n ω ↦ CircleMethod.stdExp ((ℓ : ℝ) * X n ω)
    have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
      CircleMethod.continuous_stdExp.measurable.comp (measurable_const.mul (hX_meas n))
    have hY_indep : ProbabilityTheory.iIndepFun Y ℙ :=
      hX_indep.comp (fun _ t ↦ CircleMethod.stdExp ((ℓ : ℝ) * t)) fun _ ↦
        CircleMethod.continuous_stdExp.measurable.comp (measurable_const.mul measurable_id)
    have hY_ident : ∀ n : ℕ, ProbabilityTheory.IdentDistrib (Y n) (Y 0) ℙ ℙ := fun n ↦
      (hX_ident n).comp
        (CircleMethod.continuous_stdExp.measurable.comp (measurable_const.mul measurable_id))
    let c : ℂ := ∫ ω, Y 0 ω ∂ℙ
    have hc_le1 : ‖c‖ ≤ 1 := by
      calc ‖c‖ ≤ ∫ ω, ‖Y 0 ω‖ ∂ℙ := norm_integral_le_integral_norm _
        _ = ∫ _ω, (1 : ℝ) ∂ℙ := by simp [Y, CircleMethod.norm_stdExp]
        _ = 1 := by simp
    have hc_lt1 : ‖c‖ < 1 := by
      refine lt_of_le_of_ne hc_le1 fun hc1 ↦ ?_
      have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let u : ℂ := star c
      have hu_norm : ‖u‖ = 1 := by simp [u, hc1]
      have hre_nonneg : (0 : Ω → ℝ) ≤ fun ω : Ω ↦ 1 - (u * Y 0 ω).re := fun ω ↦ by
        have h1 : (u * Y 0 ω).re ≤ ‖u * Y 0 ω‖ := Complex.re_le_norm _
        rw [norm_mul, hu_norm, CircleMethod.norm_stdExp, mul_one] at h1
        dsimp; linarith
      have hre_int : Integrable (fun ω : Ω ↦ 1 - (u * Y 0 ω).re) ℙ :=
        (integrable_const 1).sub
          (Complex.reCLM.integrable_comp ((Integrable.of_bound (hY_meas 0).aestronglyMeasurable 1
            (Eventually.of_forall fun _ ↦ (CircleMethod.norm_stdExp _).le)).const_mul u))
      have hre_int_zero : ∫ ω, (1 - (u * Y 0 ω).re) ∂ℙ = 0 := by
        have hY0_int : Integrable (Y 0) ℙ :=
          Integrable.of_bound (hY_meas 0).aestronglyMeasurable 1
            (Eventually.of_forall fun _ ↦ (CircleMethod.norm_stdExp _).le)
        have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) ℙ := integrable_const (1 : ℝ)
        have hu_int : Integrable (fun ω : Ω ↦ (u * Y 0 ω).re) ℙ :=
          Complex.reCLM.integrable_comp (hY0_int.const_mul u)
        rw [integral_sub h1_int hu_int]
        have hre_comm : (∫ ω, (u * Y 0 ω).re ∂ℙ) = (u * c).re := by
          change (∫ ω, Complex.reCLM (u * Y 0 ω) ∂ℙ) = Complex.reCLM (u * c)
          rw [Complex.reCLM.integral_comp_comm (hY0_int.const_mul u), integral_const_mul]
        rw [hre_comm]
        have huc : u * c = 1 := by
          dsimp [u]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
          norm_num
        simp [huc]
      have hae_re1 : ∀ᵐ ω ∂ℙ, 1 - (u * Y 0 ω).re = 0 :=
        (integral_eq_zero_iff_of_nonneg hre_nonneg hre_int).mp hre_int_zero
      have hae_Y0 : ∀ᵐ ω ∂ℙ, Y 0 ω = c := by
        filter_upwards [hae_re1] with ω hω
        have hre1 : (u * Y 0 ω).re = 1 := by linarith
        have hnorm1 : ‖u * Y 0 ω‖ = 1 := by
          rw [norm_mul, hu_norm, CircleMethod.norm_stdExp, mul_one]
        have him0 : (u * Y 0 ω).im = 0 := by
          have hsq : (u * Y 0 ω).re ^ 2 + (u * Y 0 ω).im ^ 2 = 1 := by
            simp only [sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm1, mul_one]
          nlinarith [sq_nonneg (u * Y 0 ω).im]
        have hprod1 : u * Y 0 ω = 1 := Complex.ext hre1 him0
        have hu_inv : star u = c := star_star c
        calc Y 0 ω = (star u * u) * Y 0 ω := by
              rw [Complex.star_def, mul_comm (starRingEnd ℂ u), Complex.mul_conj,
                Complex.normSq_eq_norm_sq, hu_norm]; norm_num
          _ = star u * (u * Y 0 ω) := by ring
          _ = c := by rw [hprod1, mul_one, hu_inv]
      let α₀ : ℝ := c.arg / (2 * Real.pi)
      have hc_stdExp : CircleMethod.stdExp α₀ = c := by
        dsimp [α₀]
        rw [stdExp_div_two_pi, mul_comm Complex.I]
        have h := Complex.norm_mul_exp_arg_mul_I c
        rw [hc1, Complex.ofReal_one, one_mul] at h
        exact h
      let atom : ℤ → Set Ω := fun k ↦ {ω : Ω | X 0 ω = (α₀ + (k : ℝ)) / (ℓ : ℝ)}
      have hatom_null : ∀ k : ℤ, ℙ (atom k) = 0 := by
        intro k
        have hsing : (ℙ.map (X 0)) {((α₀ + (k : ℝ)) / (ℓ : ℝ))} = 0 :=
          measure_singleton _
        rwa [Measure.map_apply (hX_meas 0) (measurableSet_singleton _)] at hsing
      have hunion_null : ℙ (⋃ k : ℤ, atom k) = 0 := measure_iUnion_null hatom_null
      have hae_not_union : ∀ᵐ ω ∂ℙ, ω ∉ ⋃ k : ℤ, atom k := by
        change ℙ {ω : Ω | ¬ ω ∉ ⋃ k : ℤ, atom k} = 0
        have hset : {ω : Ω | ¬ ω ∉ ⋃ k : ℤ, atom k} = ⋃ k : ℤ, atom k := by
          ext ω; exact not_not
        rw [hset]
        exact hunion_null
      have hae_false : ∀ᵐ ω ∂ℙ, False := by
        refine (hae_Y0.and hae_not_union).mono fun ω ⟨hYω, hnotω⟩ ↦ ?_
        have hstd1 : CircleMethod.stdExp ((ℓ : ℝ) * X 0 ω - α₀) = 1 := by
          have h1 : CircleMethod.stdExp ((ℓ : ℝ) * X 0 ω) = CircleMethod.stdExp α₀ :=
            hYω.trans hc_stdExp.symm
          rw [CircleMethod.stdExp_sub, h1, div_self (by rw [hc_stdExp]; exact hc_ne)]
        obtain ⟨k, hk⟩ := (stdExp_eq_one_iff_exists_int _).mp hstd1
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
        have hx_mem : ω ∈ atom k := by
          dsimp [atom]
          field_simp [hℓ_ne]
          linarith
        exact hnotω (Set.mem_iUnion.mpr ⟨k, hx_mem⟩)
      exact hae_false.exists.choose_spec
    let P : ℕ → Ω → ℂ := fun n ω ↦ ∏ k ∈ Finset.range n, Y k ω
    have hP_eq : ∀ n ω, CircleMethod.stdExp ((ℓ : ℝ) * ∑ k ∈ Finset.range n, X k ω) = P n ω := by
      intro n ω
      rw [Finset.mul_sum]
      induction n with
      | zero => simp [P]
      | succ k ih =>
          rw [Finset.sum_range_succ, CircleMethod.stdExp_add, ih]
          dsimp [P]
          rw [Finset.prod_range_succ, mul_comm]
    have hP_meas : ∀ n : ℕ, Measurable (P n) := fun n ↦
      Finset.measurable_fun_prod _ fun k _ ↦ hY_meas k
    have hP_norm : ∀ n ω, ‖P n ω‖ = 1 := fun n ω ↦ by
      dsimp [P]; rw [norm_prod]; exact Finset.prod_eq_one fun k _ ↦ CircleMethod.norm_stdExp _
    have hcross_int : ∀ m n : ℕ, m ≤ n →
        ∫ ω, P n ω * star (P m ω) ∂ℙ = c ^ (n - m) := by
      intro m n hmn
      have hprod_eq : (fun ω : Ω ↦ P n ω * star (P m ω)) =
          fun ω : Ω ↦ ∏ k ∈ Finset.Ico m n, Y k ω := by
        ext ω
        dsimp [P]
        have hsplit : Finset.range n = Finset.range m ∪ Finset.Ico m n := by
          ext k; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico]
            at hk1 hk2; omega
        rw [hsplit, Finset.prod_union hdisj, mul_right_comm]
        have hstar_prod : (starRingEnd ℂ) (∏ k ∈ Finset.range m, Y k ω) =
            ∏ k ∈ Finset.range m, star (Y k ω) := by
          simp only [map_prod, Complex.star_def]
        rw [hstar_prod,
          ← (Finset.prod_mul_distrib (f := fun k ↦ Y k ω) (g := fun k ↦ star (Y k ω)))]
        have hunit : ∏ k ∈ Finset.range m, Y k ω * star (Y k ω) = 1 := by
          refine Finset.prod_eq_one fun k _ ↦ ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            CircleMethod.norm_stdExp]
          norm_num
        rw [hunit, one_mul]
      rw [hprod_eq]
      have hY_sub : ProbabilityTheory.iIndepFun (fun i : ↥(Finset.Ico m n) ↦ Y i.1) ℙ :=
        hY_indep.precomp Subtype.val_injective
      have hind := hY_sub.integral_prod_eq_prod_integral
        (fun i ↦ (hY_meas i.1).aestronglyMeasurable)
      have hprod_coe : ∀ x : Ω,
          (∏ c : ↥(Finset.Ico m n), Y c.1 x) = ∏ k ∈ Finset.Ico m n, Y k x :=
        fun x ↦ Finset.prod_coe_sort (Finset.Ico m n) (fun k ↦ Y k x)
      have hprod_int_coe : (∏ i : ↥(Finset.Ico m n), ∫ x, Y i.1 x ∂ℙ) =
          ∏ k ∈ Finset.Ico m n, ∫ x, Y k x ∂ℙ :=
        Finset.prod_coe_sort (Finset.Ico m n) (fun k ↦ ∫ x, Y k x ∂ℙ)
      simp_rw [Finset.prod_apply, hprod_coe, hprod_int_coe] at hind
      rw [hind]
      have hconst : ∀ k ∈ Finset.Ico m n, ∫ ω, Y k ω ∂ℙ = c := fun k _ ↦
        (hY_ident k).integral_eq
      rw [Finset.prod_congr rfl hconst]
      simp [Nat.card_Ico]
    let A : ℕ → Ω → ℂ := fun N ω ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P n ω
    have hA_meas : ∀ N : ℕ, Measurable (A N) := fun N ↦
      measurable_const.mul (Finset.measurable_fun_sum _ fun n _ ↦ hP_meas n)
    have hA_norm_le : ∀ N : ℕ, 1 ≤ N → ∀ ω : Ω, ‖A N ω‖ ≤ 1 := by
      intro N hN ω
      dsimp [A]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, P n ω‖ ≤ (N : ℝ) :=
        (norm_sum_le _ _).trans_eq (by simp [hP_norm])
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    let C₀ : ℝ := 2 / (1 - ‖c‖)
    have hL2_bound : ∀ N : ℕ, 1 ≤ N → ∫ ω, ‖A N ω‖ ^ 2 ∂ℙ ≤ C₀ / (N : ℝ) := by
      intro N hN
      have hexpand : ∀ ω : Ω, ‖A N ω‖ ^ 2 =
          ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (P n ω * star (P m ω)).re := by
        intro ω
        dsimp [A]
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
          ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.mul_sum, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Complex.re_sum]
      have hterm_int : ∀ m n : ℕ, Integrable (fun ω : Ω ↦ (P n ω * star (P m ω)).re) ℙ := by
        intro m n
        refine Complex.reCLM.integrable_comp (Integrable.of_bound
          ((hP_meas n).mul (continuous_star.measurable.comp (hP_meas m))).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ ?_))
        rw [norm_mul, norm_star, hP_norm, hP_norm, mul_one]
      have hint_eq : ∫ ω, ‖A N ω‖ ^ 2 ∂ℙ =
          ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (∫ ω, P n ω * star (P m ω) ∂ℙ).re := by
        simp_rw [hexpand]
        rw [integral_const_mul, integral_finset_sum_aux _ _ fun m _ ↦
          integrable_finset_sum_aux _ _ fun n _ ↦ hterm_int m n]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_finset_sum_aux _ _ fun n _ ↦ hterm_int m n]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hcomp_int : Integrable (fun ω : Ω ↦ P n ω * star (P m ω)) ℙ :=
          Integrable.of_bound
            ((hP_meas n).mul (continuous_star.measurable.comp (hP_meas m))).aestronglyMeasurable 1
            (Eventually.of_forall fun ω ↦ by rw [norm_mul, norm_star, hP_norm, hP_norm, mul_one])
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hcomp_int
      rw [hint_eq]
      have hrow_le : ∀ m ∈ Finset.Icc 1 N,
          ∑ n ∈ Finset.Icc 1 N, (∫ ω, P n ω * star (P m ω) ∂ℙ).re ≤ C₀ := by
        intro m hm
        have hterm_le : ∀ n ∈ Finset.Icc 1 N,
            (∫ ω, P n ω * star (P m ω) ∂ℙ).re ≤
              ‖c‖ ^ (if m ≤ n then n - m else m - n) := by
          intro n _
          by_cases hmn : m ≤ n
          · split_ifs
            rw [hcross_int m n hmn]
            exact (Complex.re_le_norm _).trans_eq (norm_pow _ _)
          · split_ifs
            have hnm : n ≤ m := by omega
            have hconj_eq : ∫ ω, P n ω * star (P m ω) ∂ℙ =
                star (∫ ω, P m ω * star (P n ω) ∂ℙ) := by
              have h1 : (fun ω : Ω ↦ P n ω * star (P m ω)) =
                  fun ω : Ω ↦ star (P m ω * star (P n ω)) := by
                ext ω; rw [star_mul, star_star]
              have hm_int : Integrable (fun ω : Ω ↦ P m ω * star (P n ω)) ℙ :=
                Integrable.of_bound
                  ((hP_meas m).mul
                    (continuous_star.measurable.comp (hP_meas n))).aestronglyMeasurable
                  1 (Eventually.of_forall fun ω ↦ by
                    rw [norm_mul, norm_star, hP_norm, hP_norm, mul_one])
              rw [h1]
              change (∫ ω, Complex.conjCLE (P m ω * star (P n ω)) ∂ℙ) =
                Complex.conjCLE (∫ ω, P m ω * star (P n ω) ∂ℙ)
              simpa only [ContinuousLinearEquiv.coe_coe] using
                (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hm_int
            rw [hconj_eq, hcross_int n m hnm, Complex.star_def, Complex.conj_re]
            exact (Complex.re_le_norm _).trans_eq (norm_pow _ _)
        have hsplit_row : ∑ n ∈ Finset.Icc 1 N, ‖c‖ ^ (if m ≤ n then n - m else m - n) ≤
            2 * ∑ d ∈ Finset.range (N + 1), ‖c‖ ^ d := by
          have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
          have hIcc : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) N) := by
            rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
          rw [hIcc, Finset.sum_union hdisj]
          have hleft_le : ∑ n ∈ Finset.Icc 1 m, ‖c‖ ^ (if m ≤ n then n - m else m - n) ≤
              ∑ d ∈ Finset.range (N + 1), ‖c‖ ^ d := by
            have hbij : ∑ n ∈ Finset.Icc 1 m, ‖c‖ ^ (if m ≤ n then n - m else m - n) =
                ∑ d ∈ Finset.range m, ‖c‖ ^ d := by
              refine Finset.sum_bij (fun n _ ↦ m - n) ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
              · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
              · intro d hd; simp only [Finset.mem_range] at hd
                exact ⟨m - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                simp only [Finset.mem_Icc] at hn
                split_ifs with hcond
                · congr 1; omega
                · rfl
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun _ _ _ ↦ pow_nonneg (norm_nonneg _) _
          have hright_le : ∑ n ∈ Finset.Icc (m + 1) N, ‖c‖ ^ (if m ≤ n then n - m else m - n) ≤
              ∑ d ∈ Finset.range (N + 1), ‖c‖ ^ d := by
            have hbij : ∑ n ∈ Finset.Icc (m + 1) N, ‖c‖ ^ (if m ≤ n then n - m else m - n) =
                ∑ d ∈ Finset.Icc 1 (N - m), ‖c‖ ^ d := by
              refine Finset.sum_bij (fun n _ ↦ n - m) ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
              · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
              · intro d hd; simp only [Finset.mem_Icc] at hd
                exact ⟨m + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                simp only [Finset.mem_Icc] at hn
                rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m ≤ n) h]
            rw [hbij]
            have hsub : Finset.Icc 1 (N - m) ⊆ Finset.range (N + 1) := by
              intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ pow_nonneg (norm_nonneg _) _
          linarith
        have hgeom_le : ∑ d ∈ Finset.range (N + 1), ‖c‖ ^ d ≤ (1 - ‖c‖)⁻¹ :=
          (Summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
            (summable_geometric_of_lt_one (norm_nonneg _) hc_lt1)).trans_eq
            (tsum_geometric_of_lt_one (norm_nonneg _) hc_lt1)
        calc ∑ n ∈ Finset.Icc 1 N, (∫ ω, P n ω * star (P m ω) ∂ℙ).re
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖c‖ ^ (if m ≤ n then n - m else m - n) :=
              Finset.sum_le_sum hterm_le
          _ ≤ 2 * ∑ d ∈ Finset.range (N + 1), ‖c‖ ^ d := hsplit_row
          _ ≤ 2 * (1 - ‖c‖)⁻¹ := mul_le_mul_of_nonneg_left hgeom_le zero_le_two
          _ = C₀ := by dsimp [C₀]; rw [div_eq_mul_inv]
      have hdouble_le : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (∫ ω, P n ω * star (P m ω) ∂ℙ).re ≤ (N : ℝ) * C₀ := by
        calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (∫ ω, P n ω * star (P m ω) ∂ℙ).re
            ≤ ∑ _m ∈ Finset.Icc 1 N, C₀ := Finset.sum_le_sum hrow_le
          _ = (N : ℝ) * C₀ := by simp [Nat.card_Icc]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      calc ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (∫ ω, P n ω * star (P m ω) ∂ℙ).re
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * C₀) :=
            mul_le_mul_of_nonneg_left hdouble_le (by positivity)
        _ = C₀ / (N : ℝ) := by field_simp [hN_pos.ne']
    let M : ℕ → ℕ := fun m ↦ (m + 1) ^ 4
    let E : ℕ → Set Ω := fun m ↦ {ω : Ω | ((m + 1 : ℝ))⁻¹ ≤ ‖A (M m) ω‖}
    have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦
      measurableSet_le measurable_const (hA_meas (M m)).norm
    have hE_le : ∀ m : ℕ, ℙ (E m) ≤ ENNReal.ofReal (C₀ / ((m + 1 : ℝ) ^ 2)) := by
      intro m
      let r : ℝ := ((m + 1 : ℝ))⁻¹
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hint_sq : Integrable (fun ω : Ω ↦ ‖A (M m) ω‖ ^ 2) ℙ :=
        Integrable.of_bound ((hA_meas (M m)).norm.pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_one₀ (norm_nonneg _) (hA_norm_le (M m) (Nat.one_le_pow _ _ (by omega)) ω))
      have hmarkov : r ^ 2 * (ℙ (E m)).toReal ≤ ∫ ω, ‖A (M m) ω‖ ^ 2 ∂ℙ := by
        calc r ^ 2 * (ℙ (E m)).toReal
            = ∫ _ω in E m, r ^ 2 ∂ℙ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
          _ ≤ ∫ ω in E m, ‖A (M m) ω‖ ^ 2 ∂ℙ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top ℙ (E m)))
                hint_sq.integrableOn (hE_meas m) fun ω hω ↦ pow_le_pow_left₀ hr_pos.le hω 2
          _ ≤ ∫ ω, ‖A (M m) ω‖ ^ 2 ∂ℙ :=
              setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hM_cast : ((M m : ℕ) : ℝ) = (m + 1 : ℝ) ^ 4 := by dsimp [M]; push_cast; rfl
      have hbd := hmarkov.trans ((hL2_bound (M m) (Nat.one_le_pow _ _ (by omega))).trans_eq
        (by rw [hM_cast]))
      have htoReal_le : (ℙ (E m)).toReal ≤ C₀ / ((m + 1 : ℝ) ^ 2) := by
        have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        have hrew : r ^ 2 * (ℙ (E m)).toReal = (ℙ (E m)).toReal / ((m + 1 : ℝ) ^ 2) := by
          dsimp [r]; field_simp [hm1_ne]
        rw [hrew] at hbd
        have hdiv4 : C₀ / ((m + 1 : ℝ) ^ 4) = (C₀ / ((m + 1 : ℝ) ^ 2)) / ((m + 1 : ℝ) ^ 2) := by
          dsimp [C₀]; field_simp [hm1_ne]
        rw [hdiv4] at hbd
        exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (m + 1 : ℝ) ^ 2)).mp hbd
      calc ℙ (E m) = ENNReal.ofReal (ℙ (E m)).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top ℙ (E m))).symm
        _ ≤ ENNReal.ofReal (C₀ / ((m + 1 : ℝ) ^ 2)) := ENNReal.ofReal_le_ofReal htoReal_le
    have hsum_ne_top : ∑' m : ℕ, ℙ (E m) ≠ ⊤ := by
      have hsum_p : Summable (fun m : ℕ ↦ C₀ / ((m + 1 : ℝ) ^ 2)) := by
        have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹) := by
          have hshift : (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹) =
              fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            funext m; push_cast; rfl
          rw [hshift]
          exact (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
            (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
        simpa [div_eq_mul_inv] using hbase.mul_left C₀
      have htop : ∑' m : ℕ, ENNReal.ofReal (C₀ / ((m + 1 : ℝ) ^ 2)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [C₀]; positivity) hsum_p]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top htop (tsum_le_tsum hE_le)
    have hbc : ℙ (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
    have hae_not_limsup : ∀ᵐ ω ∂ℙ, ω ∉ limsup E atTop :=
      ae_iff.mpr (by simpa using hbc)
    filter_upwards [hae_not_limsup] with ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    have hsub_lim : Tendsto (fun m : ℕ ↦ A (M m) ω) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hω] with m hm
      dsimp [E] at hm
      push Not at hm
      exact hm.le
    simp_rw [hP_eq]
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hsub_lim)
      (ε / 2) (by positivity)
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (30 / ε)
    let m_star : ℕ := max m₀ m₁
    refine ⟨M m_star, fun N hN ↦ ?_⟩
    have hex_m : ∃ m : ℕ, m_star ≤ m ∧ M m ≤ N ∧ N < M (m + 1) := by
      have hbound : ∀ k : ℕ, N < M (m_star + k + 1) →
          ∃ m : ℕ, m_star ≤ m ∧ M m ≤ N ∧ N < M (m + 1) := by
        intro k
        induction k with
        | zero =>
            intro hk
            exact ⟨m_star, le_rfl, hN, hk⟩
        | succ k ih =>
            intro hk
            by_cases hlt : N < M (m_star + k + 1)
            · exact ih hlt
            · exact ⟨m_star + k + 1, by omega, Nat.not_lt.mp hlt, hk⟩
      refine hbound N ?_
      have h1 : N < m_star + N + 2 := by omega
      have h2 : m_star + N + 2 ≤ (m_star + N + 2) ^ 4 :=
        Nat.le_self_pow (by omega) (m_star + N + 2)
      dsimp [M]
      have hstep : m_star + N + 1 + 1 = m_star + N + 2 := by omega
      rw [hstep]
      omega
    obtain ⟨m, hm_ge, hMm_le, hN_lt⟩ := hex_m
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := (Nat.one_le_pow 4 (m + 1) (by omega)).trans hMm_le
      positivity
    have hdiff_card : N - M m ≤ 15 * (m + 1) ^ 3 := by
      have hpow4 : (m + 2) ^ 4 = (m + 1) ^ 4 + 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 +
          4 * (m + 1) + 1 := by ring
      have h1 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by omega) (m + 1)
      have h3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (by omega)
      have hm_nonneg : 0 ≤ m := Nat.zero_le m
      dsimp [M, m_star] at hN_lt hMm_le hm_ge ⊢
      have hstep : (m + 1 + 1) ^ 4 = (m + 2) ^ 4 := by ring
      omega
    have hdecomp : A N ω = ((M m : ℂ) / (N : ℂ)) * A (M m) ω +
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (M m + 1) N, P n ω := by
      have hIcc : Finset.Icc 1 N = Finset.Icc 1 (M m) ∪ Finset.Icc (M m + 1) N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M m)) (Finset.Icc (M m + 1) N) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
      dsimp [A]
      rw [hIcc, Finset.sum_union hdisj, mul_add]
      congr 1
      have hMm_ne : (M m : ℂ) ≠ 0 := by
        have : 1 ≤ M m := Nat.one_le_pow 4 (m + 1) (by omega)
        exact_mod_cast (by omega : M m ≠ 0)
      field_simp [hMm_ne]
    have hpart1 : ‖((M m : ℂ) / (N : ℂ)) * A (M m) ω‖ < ε / 2 := by
      have hratio_le : ‖(M m : ℂ) / (N : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hN_pos]
        exact_mod_cast hMm_le
      have hsub_lt : ‖A (M m) ω‖ < ε / 2 := by
        have hd := hm₀ m ((le_max_left m₀ m₁).trans hm_ge)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      calc ‖((M m : ℂ) / (N : ℂ)) * A (M m) ω‖
          = ‖(M m : ℂ) / (N : ℂ)‖ * ‖A (M m) ω‖ := norm_mul _ _
        _ ≤ 1 * ‖A (M m) ω‖ := mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
        _ < ε / 2 := by linarith
    have hpart2 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (M m + 1) N, P n ω‖ < ε / 2 := by
      have hsum_le : ‖∑ n ∈ Finset.Icc (M m + 1) N, P n ω‖ ≤ (15 * (m + 1) ^ 3 : ℝ) := by
        calc ‖∑ n ∈ Finset.Icc (M m + 1) N, P n ω‖
            ≤ ∑ _n ∈ Finset.Icc (M m + 1) N, (1 : ℝ) :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ hP_norm n ω)
          _ = ((N - M m : ℕ) : ℝ) := by simp [Nat.card_Icc]
          _ ≤ (15 * (m + 1) ^ 3 : ℝ) := by exact_mod_cast hdiff_card
      have hm_gt : (30 / ε : ℝ) < (m + 1 : ℝ) := by
        have hm1_le : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_right m₀ m₁).trans hm_ge)
        linarith
      have hMm_cast : ((m + 1 : ℝ) ^ 4) ≤ (N : ℝ) := by
        have h1 : ((M m : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMm_le
        dsimp [M] at h1; push_cast at h1; exact h1
      have hratio : (15 * (m + 1 : ℝ) ^ 3) / (N : ℝ) < ε / 2 := by
        calc (15 * (m + 1 : ℝ) ^ 3) / (N : ℝ)
            ≤ (15 * (m + 1 : ℝ) ^ 3) / ((m + 1 : ℝ) ^ 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hMm_cast
          _ = 15 / (m + 1 : ℝ) := by
              have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hm1_ne]
          _ < ε / 2 := by
              rw [div_lt_iff₀ (by positivity)] at hm_gt ⊢
              linarith
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right hsum_le hN_pos.le).trans_lt hratio
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    change ‖A N ω‖ < ε
    rw [hdecomp]
    exact ((norm_add_le _ _).trans_lt (add_lt_add hpart1 hpart2)).trans_eq (add_halves ε)
  have hae_all_ℓ : ∀ᵐ ω ∂ℙ, ∀ ℓ : ℕ, 1 ≤ ℓ →
      Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((ℓ : ℝ) * ∑ k ∈ Finset.range n, X k ω))
        atTop (𝓝 0) :=
    ae_all_iff.mpr fun ℓ ↦ ae_all_iff.mpr fun hℓ ↦ hae_equidist ℓ hℓ
  filter_upwards [hg, hg0, hg_deriv, hsum, hae_all_ℓ] with ω hω_in hω_0 hω_d hω_sum hω_eq
  have hncont : ¬ IsContractingInnerSeq (g ω) := fun hcont ↦
    ((isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv hω_in hω_0).mp hcont) hω_sum
  have hz_unit : ∀ n : ℕ, 1 ≤ n →
      ‖deriv (innerCompSeq (g ω) n) 0 / (‖deriv (innerCompSeq (g ω) n) 0‖ : ℂ)‖ = 1 := by
    intro n _
    have hd_ne : deriv (innerCompSeq (g ω) n) 0 ≠ 0 :=
      deriv_innerCompSeq_ne_zero_of_forall_ne_zero hω_in hω_0 hω_d n
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hd_ne)]
  rw [isErgodicSeq_innerBoundarySeq_iff_of_not_contracting hω_in hω_0 hω_d hncont,
    isEquidistributedOnCircle_iff_tendsto_pow_avg hz_unit]
  intro ℓ hℓ
  simp_rw [unit_deriv_innerCompSeq_pow_eq_stdExp hω_in hω_0 hω_d ℓ]
  exact hω_eq ℓ hℓ

/-! ### Corollary 1.5: Subsequence Mixing Dichotomy -/

/-- **Corollary 1.5 (`\label{cor:mix1}`)**: a sequence `{g_n}` of inner functions fixing `0` is
contracting if and only if `{\hat{G}_n}` admits a mixing subsequence. -/
theorem isContractingInnerSeq_iff_exists_mixing_subseq {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) :
    IsContractingInnerSeq g ↔
      ∃ sub : ℕ → ℕ, StrictMono sub ∧ (∀ k, 1 ≤ sub k) ∧
        IsMixingSeq Complex.unitCircleMeasure (fun k ↦ innerBoundarySeq g (sub (k - 1))) := by
  constructor
  · intro hcont
    rw [isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv hg hg0] at hcont
    exact exists_mixing_subseq_of_not_summable hg hg0 hcont
  · rintro ⟨sub, hsub, hsub1, hmix⟩
    by_contra hncont
    let F : ℕ → ℂ → ℂ := fun k ↦ innerCompSeq g (sub k)
    have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball (0 : ℂ) 1) := fun k ↦
      (isInnerFunction_innerCompSeq hg (sub k)).differentiableOn
    have hF_bdd : TauCeti.IsLocallyBoundedOn F (Metric.ball (0 : ℂ) 1) := by
      simp only [TauCeti.isLocallyBoundedOn_def]
      exact fun _ hK_sub _ ↦
        ⟨1, fun k w hw ↦ ((isInnerFunction_innerCompSeq hg (sub k)).norm_lt_one (hK_sub hw)).le⟩
    obtain ⟨ψ, H, hψ_mono, _hH_diff, hH_loc⟩ := TauCeti.montel isOpen_ball hF_diff hF_bdd
    have hlim_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Tendsto (fun m : ℕ ↦ innerCompSeq g (sub (ψ m)) z) atTop (𝓝 (H z)) := fun z hz ↦
      hH_loc.tendsto_at hz
    obtain ⟨_hH_inner, _hH0, hH_nonconst⟩ :=
      tendsto_subseq_innerCompSeq_isInnerFunction hg hg0 hncont (hsub.comp hψ_mono) hlim_pt
    push Not at hH_nonconst
    obtain ⟨z₀, hz₀_ball, hz₀_ne⟩ := hH_nonconst
    let T : ℕ → ℂ → ℂ := fun m ↦ innerBoundarySeq g (sub (ψ (m - 1)))
    have hT_erg : IsErgodicSeq Complex.unitCircleMeasure T :=
      hmix (fun m ↦ ψ m + 1) (fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) 1)
        (fun _ ↦ by omega)
    have : IsProbabilityMeasure Complex.unitCircleMeasure :=
      Complex.isProbabilityMeasure_unitCircleMeasure
    have hid_mem : MemLp (id : ℂ → ℂ) 2 Complex.unitCircleMeasure :=
      MemLp.of_bound measurable_id.aestronglyMeasurable 1
        (Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
          simp [Complex.mem_unitCircleSet_iff.mp hξ])
    have hid_int : ∫ ξ, (id : ℂ → ℂ) ξ ∂Complex.unitCircleMeasure = 0 := by
      have h2 := integral_innerRadialMap_mul_star_pow_eq
        (Complex.isInnerFunction_pow (by norm_num : 1 ≤ 2)) 1
      have hderiv0 : iteratedDeriv 1 (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
        rw [iteratedDeriv_one]
        have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((2 : ℂ) * (0 : ℂ) ^ 1) 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℂ)
        simp [hd.deriv]
      rw [hderiv0, zero_div] at h2
      have hae : (fun ξ : ℂ ↦ Complex.innerRadialMap (fun z : ℂ ↦ z ^ 2) ξ * (star ξ) ^ 1) =ᵐ[
          Complex.unitCircleMeasure] id := by
        filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
        rw [Complex.innerRadialMap_of_continuousAt hξ (continuous_pow 2).continuousAt, pow_one,
          sq, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.mem_unitCircleSet_iff.mp hξ]
        simp
      exact (integral_congr_ae hae).symm.trans h2
    have herg_id := hT_erg id hid_mem
    rw [hid_int] at herg_id
    simp only [sub_zero] at herg_id
    have hK_cont : ContinuousOn (poissonKernel 0 z₀) Complex.unitCircleSet :=
      TauCeti.continuousOn_poissonKernel (c := 0) (w := z₀) (s := Complex.unitCircleSet) fun h ↦
        (mem_ball_zero_iff.mp hz₀_ball).ne (Complex.mem_unitCircleSet_iff.mp h)
    obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
    let MK' : ℝ := max MK 1
    have hMK'_pos : 0 < MK' := lt_of_lt_of_le zero_lt_one (le_max_right MK 1)
    let K : ℂ → ℂ := fun ξ ↦ (poissonKernel 0 z₀ ξ : ℂ)
    have hK_meas : Measurable K := by
      dsimp [K]
      simp_rw [poissonKernel_def]
      fun_prop
    have hK_bd : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖K ξ‖ ≤ MK' :=
      Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
        dsimp [K]
        rw [Complex.norm_real]
        exact (hMK ξ hξ).trans (le_max_left MK 1)
    let avgT : ℕ → ℂ → ℂ := fun N ξ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, T m ξ
    have hT_meas : ∀ m : ℕ, Measurable (T m) := fun m ↦
      (isInnerFunction_innerCompSeq hg (sub (ψ (m - 1)))).measurable_innerRadialMap
    have havgT_meas : ∀ N : ℕ, Measurable (avgT N) := fun N ↦
      measurable_const.mul (Finset.measurable_fun_sum _ fun m _ ↦ hT_meas m)
    have hint_lim_zero : Tendsto (fun N : ℕ ↦
        ∫ ξ, K ξ * avgT N ξ ∂Complex.unitCircleMeasure) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / (2 * MK')
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herg_id (4 * δ * δ) (by positivity)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hL2_lt : ∫ ξ, ‖avgT N ξ‖ ^ 2 ∂Complex.unitCircleMeasure < 4 * δ * δ := by
        have hd := hN₀ N hN
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd
      have havgT_bd : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖avgT N ξ‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · exact Eventually.of_forall fun _ ↦ by simp [avgT]
        · filter_upwards [ae_ball_iff (Finset.countable_toSet (Finset.Icc 1 N)) |>.mpr
            fun m _ ↦ (isInnerFunction_innerCompSeq hg
              (sub (ψ (m - 1)))).ae_mem_unitCircleSet_innerRadialMap] with ξ hξ
          dsimp [avgT]
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hsum_le : ‖∑ m ∈ Finset.Icc 1 N, T m ξ‖ ≤ (N : ℝ) :=
            (norm_sum_le _ _).trans_eq (by
              dsimp [T]
              rw [Finset.sum_eq_card_nsmul fun m hm ↦ by
                rw [innerBoundarySeq_apply]
                exact Complex.mem_unitCircleSet_iff.mp (hξ m hm)]
              simp [Nat.card_Icc])
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
      have hint_norm_sq : Integrable (fun ξ ↦ ‖avgT N ξ‖ ^ 2) Complex.unitCircleMeasure :=
        Integrable.of_bound ((havgT_meas N).norm.pow_const 2).aestronglyMeasurable 1
          (havgT_bd.mono fun ξ hξ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) hξ)
      have hint_norm : Integrable (fun ξ ↦ ‖avgT N ξ‖) Complex.unitCircleMeasure :=
        Integrable.of_bound (havgT_meas N).norm.aestronglyMeasurable 1
          (havgT_bd.mono fun ξ hξ ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
      have hint_prod : Integrable (fun ξ ↦ K ξ * avgT N ξ) Complex.unitCircleMeasure :=
        Integrable.of_bound (hK_meas.mul (havgT_meas N)).aestronglyMeasurable MK'
          (hK_bd.and havgT_bd |>.mono fun ξ ⟨h1, h2⟩ ↦ by
            rw [norm_mul]
            exact (mul_le_mul h1 h2 (norm_nonneg _) hMK'_pos.le).trans_eq (mul_one MK'))
      have hamgm : ∫ ξ, ‖avgT N ξ‖ ∂Complex.unitCircleMeasure ≤
          δ + (4 * δ)⁻¹ * ∫ ξ, ‖avgT N ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
        have hpt : ∀ ξ : ℂ, ‖avgT N ξ‖ ≤ δ + (4 * δ)⁻¹ * ‖avgT N ξ‖ ^ 2 := fun ξ ↦ by
          have hsq : 0 ≤ (2 * δ - ‖avgT N ξ‖) ^ 2 := sq_nonneg _
          have h4 : 0 < 4 * δ := by positivity
          rw [← mul_le_mul_iff_of_pos_left h4]
          field_simp [hδ_pos.ne']
          nlinarith
        calc ∫ ξ, ‖avgT N ξ‖ ∂Complex.unitCircleMeasure
            ≤ ∫ ξ, (δ + (4 * δ)⁻¹ * ‖avgT N ξ‖ ^ 2) ∂Complex.unitCircleMeasure :=
              integral_mono hint_norm ((integrable_const δ).add (hint_norm_sq.const_mul _)) hpt
          _ = δ + (4 * δ)⁻¹ * ∫ ξ, ‖avgT N ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
              rw [integral_add (integrable_const δ) (hint_norm_sq.const_mul _),
                integral_const, integral_const_mul]
              simp [Measure.real]
      have hbound : ‖∫ ξ, K ξ * avgT N ξ ∂Complex.unitCircleMeasure‖ < ε := by
        calc ‖∫ ξ, K ξ * avgT N ξ ∂Complex.unitCircleMeasure‖
            ≤ ∫ ξ, ‖K ξ * avgT N ξ‖ ∂Complex.unitCircleMeasure :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ξ, MK' * ‖avgT N ξ‖ ∂Complex.unitCircleMeasure := by
              refine integral_mono_ae hint_prod.norm (hint_norm.const_mul MK') ?_
              filter_upwards [hK_bd] with ξ hξ
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
          _ = MK' * ∫ ξ, ‖avgT N ξ‖ ∂Complex.unitCircleMeasure := integral_const_mul _ _
          _ ≤ MK' * (δ + (4 * δ)⁻¹ * ∫ ξ, ‖avgT N ξ‖ ^ 2 ∂Complex.unitCircleMeasure) :=
              mul_le_mul_of_nonneg_left hamgm hMK'_pos.le
          _ < MK' * (δ + (4 * δ)⁻¹ * (4 * δ * δ)) := by
              gcongr
          _ = ε := by
              dsimp [δ]
              field_simp [hMK'_pos.ne', hε.ne']
              ring
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hpoisson_eq : ∀ N : ℕ, 1 ≤ N →
        ∫ ξ, K ξ * avgT N ξ ∂Complex.unitCircleMeasure =
          (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, innerCompSeq g (sub (ψ (m - 1))) z₀ := by
      intro N _
      have hint_term : ∀ m ∈ Finset.Icc 1 N,
          Integrable (fun ξ ↦ K ξ * T m ξ) Complex.unitCircleMeasure := by
        intro m _
        refine Integrable.of_bound (hK_meas.mul (hT_meas m)).aestronglyMeasurable MK' ?_
        filter_upwards [hK_bd, (isInnerFunction_innerCompSeq hg
          (sub (ψ (m - 1)))).ae_mem_unitCircleSet_innerRadialMap] with ξ h1 h2
        dsimp [T]
        rw [norm_mul, innerBoundarySeq_apply, Complex.mem_unitCircleSet_iff.mp h2, mul_one]
        exact h1
      have hlin : (fun ξ ↦ K ξ * avgT N ξ) =
          fun ξ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, K ξ * T m ξ := by
        ext ξ
        dsimp [avgT]
        rw [← mul_assoc, mul_comm (K ξ), mul_assoc, Finset.mul_sum]
      rw [hlin, integral_const_mul, integral_finset_sum_aux _ _ hint_term]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hp := Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn
        (isInnerFunction_innerCompSeq hg (sub (ψ (m - 1)))).isBoundedHolomorphicOn hz₀_ball
      simpa [K, T, innerBoundarySeq_apply, Complex.real_smul] using hp.symm
    have hces_H : Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, innerCompSeq g (sub (ψ (m - 1))) z₀)
        atTop (𝓝 (H z₀)) := by
      have hdiff_tend : Tendsto (fun m : ℕ ↦ ‖innerCompSeq g (sub (ψ (m - 1))) z₀ - H z₀‖)
          atTop (𝓝 0) := by
        have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hlim_pt z₀ hz₀_ball)
        refine (h1.comp (tendsto_sub_atTop_nat 1)).congr fun m ↦ ?_
        rfl
      have hces := tendsto_cesaro_avg_of_tendsto_zero hdiff_tend
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hces
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hcard : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
      have hdecomp : (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, innerCompSeq g (sub (ψ (m - 1))) z₀ - H z₀ =
          (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, (innerCompSeq g (sub (ψ (m - 1))) z₀ - H z₀) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp [hN_ne]
      rw [hdecomp, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hlim_eq : Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, innerCompSeq g (sub (ψ (m - 1))) z₀)
        atTop (𝓝 0) :=
      hint_lim_zero.congr' ((Filter.eventually_ge_atTop 1).mono hpoisson_eq)
    exact hz₀_ne (tendsto_nhds_unique hces_H hlim_eq)

end ExamplesAndSubsequenceDichotomy

end Papers.arxiv_2405_06411

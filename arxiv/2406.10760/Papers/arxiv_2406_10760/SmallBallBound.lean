module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs
public import Papers.arxiv_2406_10760.GraphPartition

import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import PaperLib.Probability.AntiConcentration.LinearSmallBall
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2406_10760.Pseudolikelihood

/-!
# Small-Ball Bounds for Local Interaction Fields and Unweighted Dispersion

This module formalizes Section 4.2 of `arXiv:2406.10760`, establishing non-asymptotic and
sequential exponential small-ball bounds for subvectors of the local interaction fields
$m_i(\sigma) = \sum_{j \in V} J_{i, j} s(\sigma_j)$ on a good vertex subset $T \subseteq V$,
together with the resulting uniform small-ball probability bound for the unweighted empirical
dispersion $T_V(\sigma)$:

- **Proposition 4.4 (`prop:TN-reduced`)**:
  - `prob_min_subvector_localField_le_of_good` (single-$N$ bound for any given good subset $T$);
  - `prob_min_subvector_localField_le_single` (single-$N$ bound yielding a good subset $T$);
  - `prop_TN_reduced` (exact sequential statement under `IsThirdMomentSymmMatrix`,
    $d_{\max} \le C d$, and $d \to \infty$).
- **Proposition 4.5 (`prop:TN`)**:
  - `prob_min_unweightedTN_le_single` (single-$N$ bound via Markov control of
    $\max_{\sigma} |\bar{m}(\sigma)|$, an $\varepsilon$-net on $[-2^N, 2^N]$, and union bound
    over $\sigma \in \{-1, +1\}^V$ and net centers);
  - `prop_TN` (exact sequential statement under `IsThirdMomentSymmMatrix`, $d_{\max} \le C d$,
    and $d \to \infty$).

## Main declarations

- `Papers.arxiv_2406_10760.prob_min_subvector_localField_le_of_good`
- `Papers.arxiv_2406_10760.prob_min_subvector_localField_le_single`
- `Papers.arxiv_2406_10760.prop_TN_reduced`
- `Papers.arxiv_2406_10760.prob_min_unweightedTN_le_single`
- `Papers.arxiv_2406_10760.prop_TN`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`, Section 4.2, lines 1613–1808):
- Proposition 4.4 (`\label{prop:TN-reduced}`, lines 1613–1620, proved in Section 4.2.1, lines
  1693–1808): `prob_min_subvector_localField_le_of_good`,
  `prob_min_subvector_localField_le_single`, `prop_TN_reduced`.
- Proposition 4.5 (`\label{prop:TN}`, lines 1626–1677): `prob_min_unweightedTN_le_single`,
  `prop_TN`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_10760

/-! ### 1. Disjoint-Block Decomposition and Conditional Small-Ball Tensorization -/

section PropTNReduced

private lemma abs_le_one_add_abs_cube (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  by_cases hx : |x| ≤ 1
  · linarith [pow_nonneg (abs_nonneg x) 3]
  · push Not at hx
    have h1 : 1 ≤ |x| ^ 2 := by nlinarith
    have h2 : |x| ≤ |x| ^ 3 := by nlinarith [abs_nonneg x]
    linarith

private lemma integrable_abs_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_cube : Integrable (fun ω ↦ |f ω| ^ 3) μ) :
    Integrable (fun ω ↦ |f ω|) μ := by
  refine ((integrable_const (1 : ℝ)).add hf_cube).mono' hf_meas.norm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  change |(|f ω|)| ≤ 1 + |f ω| ^ 3
  rw [abs_abs]
  exact abs_le_one_add_abs_cube (f ω)

private noncomputable def upperPairOf {V : Type*} [LinearOrder V] (i j : V) (hij : i ≠ j) :
    {p : V × V // p.1 < p.2} :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private lemma upperPairOf_symm_entry {Ω V : Type*} [LinearOrder V]
    {G : Ω → Matrix V V ℝ} (hGsymm : ∀ ω, (G ω).IsSymm)
    {i j : V} (hij : i ≠ j) (ω : Ω) :
    G ω i j = G ω (upperPairOf i j hij).1.1 (upperPairOf i j hij).1.2 := by
  dsimp only [upperPairOf]
  split_ifs with h
  · rfl
  · exact (hGsymm ω).apply j i

private lemma upperPairOf_row_inj {V : Type*} [LinearOrder V] {T : Finset V}
    {i₁ j₁ i₂ j₂ : V} (hi₁ : i₁ ∈ T) (hj₁ : j₁ ∉ T) (hi₂ : i₂ ∈ T) (hj₂ : j₂ ∉ T)
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (heq : upperPairOf i₁ j₁ h₁ = upperPairOf i₂ j₂ h₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  dsimp only [upperPairOf] at heq
  split_ifs at heq with hlt₁ hlt₂ hlt₂ <;>
    obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.mp (congrArg Subtype.val heq) <;>
    dsimp only at hfst hsnd
  · exact ⟨hfst, hsnd⟩
  · exact absurd (hfst ▸ hi₁) hj₂
  · exact absurd (hfst.symm ▸ hi₂) hj₁
  · exact ⟨hsnd, hfst⟩

private lemma measureReal_add_indep_sup_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {S : Set (α × α)} (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ x : α, P.real {ω | (x, Y ω) ∈ S} ≤ b) :
    P.real {ω | (X ω, Y ω) ∈ S} ≤ b := by
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hmeas_eq : P {ω | (X ω, Y ω) ∈ S} = ((P.map X).prod (P.map Y)) S := by
    change P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) = _
    rw [← Measure.map_apply (hX.prodMk hY) hS, hmap]
  have hle : ((P.map X).prod (P.map Y)) S ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ x, (P.map Y) (Prod.mk x ⁻¹' S) ∂(P.map X)
        ≤ ∫⁻ _, ENNReal.ofReal b ∂(P.map X) := by
          refine lintegral_mono fun x ↦ ?_
          rw [Measure.map_apply hY (hS.preimage measurable_prodMk_left),
            ← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (hsec x)
      _ = ENNReal.ofReal b := by simp
  rw [measureReal_def, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb)

private lemma localField_split_block {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (σ : V → Bool) (T : Finset V) (i : V) :
    localField J σ i =
      (∑ j ∈ T, J i j * isingSpin (σ j)) + (∑ j ∈ Tᶜ, J i j * isingSpin (σ j)) := by
  rw [localField_apply, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

private lemma single_row_small_ball_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [LinearOrder V] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ} {B : ℝ}
    (hGsymm : ∀ ω, (G ω).IsSymm) (hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
    (hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
    (hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
    (hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
    (hGvar : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
    (hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B)
    (hd_pos : 0 < Γ.averageDegree) {T : Finset V} {i : V} (hiT : i ∈ T)
    (hout : Γ.averageDegree / 4 ≤ (outDegree Γ T i : ℝ))
    (σ : V → Bool) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    P.real {ω | |∑ j ∈ Tᶜ, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) - v| ≤ ε} ≤
      2 * √(2 / π) * ε + 108 * B * Γ.averageDegree ^ (-(1 / 6 : ℝ)) := by
  let R : Finset V := Tᶜ.filter fun j ↦ Γ.Adj i j
  have hR_card : (R.card : ℝ) = (outDegree Γ T i : ℝ) := by
    congr 1; rw [outDegree_def]; congr 1; ext j; simp [R, Finset.mem_compl]
  have hR_pos : 0 < (R.card : ℝ) := by linarith
  have hB_nn : 0 ≤ B := by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hR_pos)
    exact (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3).trans
      (hGmom3 (upperPairOf i j₀ (Γ.ne_of_adj (Finset.mem_filter.mp hj₀).2)))
  let e : R ≃ Fin R.card := R.equivFin
  let ξ : Fin R.card → Ω → ℝ := fun k ω ↦
    let p := upperPairOf i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)
    G ω p.1.1 p.1.2
  let a : Fin R.card → ℝ := fun k ↦ (1 / √Γ.averageDegree) * isingSpin (σ (e.symm k).1)
  have hmap_inj : Function.Injective (fun k : Fin R.card ↦
      upperPairOf i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)) := by
    intro k₁ k₂ heq
    have hj₁ := Finset.mem_filter.mp (e.symm k₁).2
    have hj₂ := Finset.mem_filter.mp (e.symm k₂).2
    have h1 := upperPairOf_row_inj hiT (Finset.mem_compl.mp hj₁.1) hiT
      (Finset.mem_compl.mp hj₂.1) (Γ.ne_of_adj hj₁.2) (Γ.ne_of_adj hj₂.2) heq
    exact e.symm.injective (Subtype.ext h1.2)
  have ha_sq : ∑ k : Fin R.card, a k ^ 2 = (R.card : ℝ) / Γ.averageDegree := by
    have hterm : ∀ k : Fin R.card, a k ^ 2 = 1 / Γ.averageDegree := fun k ↦ by
      dsimp only [a]
      rw [mul_pow, isingSpin_sq, mul_one, one_div_pow, Real.sq_sqrt hd_pos.le]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have ha_cube : ∑ k : Fin R.card, |a k| ^ 3 = (R.card : ℝ) / Γ.averageDegree ^ (3 / 2 : ℝ) := by
    have hterm : ∀ k : Fin R.card, |a k| ^ 3 = 1 / (√Γ.averageDegree) ^ 3 := fun k ↦ by
      dsimp only [a]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / √Γ.averageDegree), abs_isingSpin, mul_one,
        one_div_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hsum_sq_ge : 1 / 4 ≤ ∑ k : Fin R.card, a k ^ 2 := by
    rw [ha_sq, hR_card, le_div_iff₀ hd_pos]; linarith
  have ha_pos : 0 < √(∑ k : Fin R.card, a k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge_half : 1 / 2 ≤ √(∑ k : Fin R.card, a k ^ 2) := by
    have hhalf : (1 / 2 : ℝ) = √(1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hhalf]; exact Real.sqrt_le_sqrt hsum_sq_ge
  have hsum_eq : ∀ ω, ∑ j ∈ Tᶜ, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) =
      ∑ k : Fin R.card, a k * ξ k ω := fun ω ↦ by
    have hfilt : ∑ j ∈ Tᶜ, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) =
        ∑ j ∈ R, (1 / √Γ.averageDegree * isingSpin (σ j)) * G ω i j := by
      rw [← Finset.sum_filter_add_sum_filter_not Tᶜ (fun j ↦ Γ.Adj i j)]
      have hzero : ∑ j ∈ Tᶜ.filter (fun j ↦ ¬ Γ.Adj i j),
          disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp [disorderCouplingMatrix_apply, (Finset.mem_filter.mp hj).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hadj := (Finset.mem_filter.mp hj).2
      rw [disorderCouplingMatrix_apply, ite_eq_left hadj]; ring
    rw [hfilt, ← Finset.sum_coe_sort R]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp only [a, ξ, Equiv.symm_apply_apply]
    congr 1
    exact upperPairOf_symm_entry hGsymm (Γ.ne_of_adj (Finset.mem_filter.mp x.2).2) ω
  simp_rw [hsum_eq]
  have hsb := measureReal_abs_sum_mul_sub_le_l3_div_l2 (fun k ↦ (hGmeas _ _).aemeasurable)
    (hGind.precomp hmap_inj) (fun k ↦ hGint3 _) (fun k ↦ hGmean _) (fun k ↦ hGvar _)
    (fun k ↦ hGmom3 _) ha_pos hε v
  have hterm1 : √(2 / π) * (ε / √(∑ k : Fin R.card, a k ^ 2)) ≤ 2 * √(2 / π) * ε := by
    have hdiv : ε / √(∑ k : Fin R.card, a k ^ 2) ≤ 2 * ε := by
      rw [div_le_iff₀ ha_pos]; nlinarith
    exact (mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hratio_eq : (∑ k : Fin R.card, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : Fin R.card, a k ^ 2) =
      (R.card : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [ha_cube, ha_sq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_eq_rpow (R.card : ℝ),
      Real.sqrt_eq_rpow Γ.averageDegree,
      Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hd_pos.le, show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num]
    rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hd_pos _).ne', ← Real.rpow_sub hR_pos,
      show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6 : ℝ) by norm_num]
  have hratio_le : (R.card : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 2 * Γ.averageDegree ^ (-(1 / 6 : ℝ)) := by
    have hd4 : (0 : ℝ) < Γ.averageDegree / 4 := by positivity
    have hpow1 : (R.card : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (Γ.averageDegree / 4) ^ (-(1 / 6 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hd4.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd4 _)
        (Real.rpow_le_rpow hd4.le (by linarith) (by norm_num))
    have hpow2 : (Γ.averageDegree / 4) ^ (-(1 / 6 : ℝ)) =
        (4 : ℝ) ^ (1 / 6 : ℝ) * Γ.averageDegree ^ (-(1 / 6 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by norm_num),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        neg_neg, mul_comm]
    have h4_le : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      have h1 : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    exact (hpow1.trans_eq hpow2).trans
      (mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hd_pos.le _))
  have hterm2 :
      54 * B * ((∑ k : Fin R.card, |a k| ^ 3) ^ (1 / 3 : ℝ) / √(∑ k : Fin R.card, a k ^ 2)) ≤
        108 * B * Γ.averageDegree ^ (-(1 / 6 : ℝ)) := by
    rw [hratio_eq]
    calc 54 * B * (R.card : ℝ) ^ (-(1 / 6 : ℝ))
        ≤ 54 * B * (2 * Γ.averageDegree ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = 108 * B * Γ.averageDegree ^ (-(1 / 6 : ℝ)) := by ring
  linarith

private lemma prob_fixed_subset_localField_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [LinearOrder V] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ} {B : ℝ}
    (hGsymm : ∀ ω, (G ω).IsSymm) (hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
    (hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
    (hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
    (hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
    (hGvar : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
    (hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B)
    (hd_pos : 0 < Γ.averageDegree) {C : ℝ} (hC : 0 < C)
    {T : Finset V} (hT_good : IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T)
    {A : Finset V} (hAT : A ⊆ T) (hA_card : (T.card : ℝ) / 2 ≤ (A.card : ℝ))
    (σ : V → Bool) (γ δ : ℝ) (hδ_pos : 0 < δ)
    (hd0 : Γ.averageDegree ^ (-(1 / 6 : ℝ)) ≤ δ * √(32 * C))
    (hδ_small : Real.exp 2 * (2 * max 1 (2 + 108 * B)) * (δ * √(32 * C)) ≤
      (1 / 20 : ℝ) ^ (32 * C)) :
    P.real {ω | √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
      δ * √(Fintype.card V : ℝ)} ≤ (20 : ℝ)⁻¹ ^ Fintype.card V := by
  have hT_good' := (isGoodVertexSubset_iff Γ).mp hT_good
  let N : ℕ := Fintype.card V
  have hA_card_ge : (N : ℝ) / (32 * C) ≤ (A.card : ℝ) := by
    have h1 : (N : ℝ) / (32 * C) = (1 / (16 * C) * (N : ℝ)) / 2 := by ring
    linarith [hT_good'.1]
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  let X : Ω → (A → ℝ) := fun ω i ↦
    (∑ j ∈ T, disorderCouplingMatrix Γ (G ω) i.1 j * isingSpin (σ j)) - γ
  let Y : Ω → (A → ℝ) := fun ω i ↦
    ∑ j ∈ Tᶜ, disorderCouplingMatrix Γ (G ω) i.1 j * isingSpin (σ j)
  have hentry_meas : ∀ i j : V, Measurable (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) :=
    fun i j ↦ by
      by_cases hadj : Γ.Adj i j
      · have heq : (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) =
            fun ω ↦ (1 / √Γ.averageDegree) * G ω i j := by
          ext ω; simp [disorderCouplingMatrix_apply, hadj]
        rw [heq]; exact measurable_const.mul (hGmeas i j)
      · have heq : (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) = fun _ ↦ 0 := by
          ext ω; simp [disorderCouplingMatrix_apply, hadj]
        rw [heq]; exact measurable_const
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun i ↦
    (Finset.measurable_sum T fun j _ ↦ (hentry_meas i.1 j).mul measurable_const).sub
      measurable_const
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Tᶜ fun j _ ↦ (hentry_meas i.1 j).mul measurable_const
  let P₁ : Finset {p : V × V // p.1 < p.2} :=
    Finset.univ.filter fun p ↦ p.1.1 ∈ T ∧ p.1.2 ∈ T
  let P₂ : Finset {p : V × V // p.1 < p.2} :=
    Finset.univ.filter fun p ↦ (p.1.1 ∈ T ∧ p.1.2 ∉ T) ∨ (p.1.2 ∈ T ∧ p.1.1 ∉ T)
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₂ with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hp₁.2
    · exact hnot hp₁.1
  have hind_blocks := hGind.indepFun_finset P₁ P₂ hP_disj fun p ↦ hGmeas p.1.1 p.1.2
  let Φ₁ : (P₁ → ℝ) → (A → ℝ) := fun u i ↦
    (∑ j : T,
      if h : i.1 = j.1 then 0
      else if Γ.Adj i.1 j.1 then
        (1 / √Γ.averageDegree) *
          u ⟨upperPairOf i.1 j.1 h, by
            simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [upperPairOf]
            split_ifs
            · exact ⟨hAT i.2, j.2⟩
            · exact ⟨j.2, hAT i.2⟩⟩ * isingSpin (σ j.1)
      else 0) - γ
  let Φ₂ : (P₂ → ℝ) → (A → ℝ) := fun u i ↦
    ∑ j : (Tᶜ : Finset V),
      if Γ.Adj i.1 j.1 then
        (1 / √Γ.averageDegree) *
          u ⟨upperPairOf i.1 j.1 (fun heq ↦ (Finset.mem_compl.mp j.2) (heq ▸ hAT i.2)), by
            simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [upperPairOf]
            split_ifs
            · exact Or.inl ⟨hAT i.2, Finset.mem_compl.mp j.2⟩
            · exact Or.inr ⟨hAT i.2, Finset.mem_compl.mp j.2⟩⟩ * isingSpin (σ j.1)
      else 0
  have hΦ₁_meas : Measurable Φ₁ := measurable_pi_iff.mpr fun i ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦ by
      by_cases h : i.1 = j.1
      · simp only [dite_eq_left h]; exact measurable_const
      · by_cases hadj : Γ.Adj i.1 j.1
        · simp only [dite_eq_right h, ite_eq_left hadj]
          exact (measurable_const.mul (measurable_pi_apply _)).mul measurable_const
        · simp only [dite_eq_right h, ite_eq_right hadj]
          exact measurable_const).sub measurable_const
  have hΦ₂_meas : Measurable Φ₂ := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ by
      by_cases hadj : Γ.Adj i.1 j.1
      · simp only [ite_eq_left hadj]
        exact (measurable_const.mul (measurable_pi_apply _)).mul measurable_const
      · simp only [ite_eq_right hadj]; exact measurable_const
  have hX_comp : X = Φ₁ ∘ fun ω (p : P₁) ↦ G ω p.1.1.1 p.1.1.2 := by
    ext ω i
    simp only [Function.comp_apply, X, Φ₁]
    congr 1
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hne : i.1 = j.1
    · rw [dite_eq_left hne, ← hne, disorderCouplingMatrix_diag, zero_mul]
    · by_cases hadj : Γ.Adj i.1 j.1
      · rw [dite_eq_right hne, ite_eq_left hadj, disorderCouplingMatrix_apply, ite_eq_left hadj,
          ← upperPairOf_symm_entry hGsymm hne ω]
      · simp [hne, hadj, disorderCouplingMatrix_apply]
  have hY_comp : Y = Φ₂ ∘ fun ω (p : P₂) ↦ G ω p.1.1.1 p.1.1.2 := by
    ext ω i
    simp only [Function.comp_apply, Y, Φ₂]
    rw [← Finset.sum_coe_sort Tᶜ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : i.1 ≠ j.1 := fun heq ↦ (Finset.mem_compl.mp j.2) (heq ▸ hAT i.2)
    by_cases hadj : Γ.Adj i.1 j.1
    · rw [ite_eq_left hadj, disorderCouplingMatrix_apply, ite_eq_left hadj,
        ← upperPairOf_symm_entry hGsymm hne ω]
    · simp [hadj, disorderCouplingMatrix_apply]
  have hXY_ind : IndepFun X Y P := by
    rw [hX_comp, hY_comp]
    exact hind_blocks.comp hΦ₁_meas hΦ₂_meas
  let S : Set ((A → ℝ) × (A → ℝ)) :=
    {p | ∑ i : A, (p.1 i + p.2 i) ^ 2 ≤ δ ^ 2 * (N : ℝ)}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun p : (A → ℝ) × (A → ℝ) ↦ ∑ i : A, (p.1 i + p.2 i) ^ 2) := by
      fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hsub_ev : {ω | √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
      δ * √(N : ℝ)} ⊆ {ω | (X ω, Y ω) ∈ S} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, S] at hω ⊢
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hω 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt hN_nonneg] at hsq
    have hsum_eq : ∑ i : A, (X ω i + Y ω i) ^ 2 =
        ∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2 := by
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hid : X ω i + Y ω i = localField (disorderCouplingMatrix Γ (G ω)) σ i.1 - γ := by
        dsimp only [X, Y]; rw [localField_split_block _ σ T i.1]; ring
      rw [hid]
    rw [hsum_eq]; exact hsq
  refine (measureReal_mono hsub_ev).trans ?_
  refine measureReal_add_indep_sup_le hX_meas hY_meas hXY_ind hS_meas (by positivity) fun v ↦ ?_
  have hsec_eq : {ω | (v, Y ω) ∈ S} = {ω | ∑ i : A, (Y ω i + v i) ^ 2 ≤ δ ^ 2 * (N : ℝ)} := by
    ext ω; simp only [S, Set.mem_ofPred_eq, add_comm]
  rw [hsec_eq]
  let eA : A ≃ Fin A.card := Finset.equivFinOfCardEq rfl
  let Z : Fin A.card → Ω → ℝ := fun k ω ↦ Y ω (eA.symm k) + v (eA.symm k)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    ((measurable_pi_apply (eA.symm k)).comp hY_meas).add measurable_const
  have hZ_ind : iIndepFun Z P := by
    let P_row : Fin A.card → Finset {p : V × V // p.1 < p.2} := fun k ↦
      Finset.univ.filter fun p ↦
        (p.1.1 = (eA.symm k).1 ∧ p.1.2 ∉ T) ∨ (p.1.2 = (eA.symm k).1 ∧ p.1.1 ∉ T)
    have hP_row_disj : Pairwise (Function.onFun Disjoint P_row) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hi₁ := hAT (eA.symm k₁).2
      have hi₂ := hAT (eA.symm k₂).2
      have hk_ne : (eA.symm k₁).1 ≠ (eA.symm k₂).1 :=
        fun h ↦ hne (eA.symm.injective (Subtype.ext h))
      rcases hp₁ with ⟨h1, hnot₁⟩ | ⟨h1, hnot₁⟩ <;>
        rcases hp₂ with ⟨h2, hnot₂⟩ | ⟨h2, hnot₂⟩
      · exact hk_ne (h1.symm.trans h2)
      · exact hnot₂ (h1 ▸ hi₁)
      · exact hnot₁ (h2 ▸ hi₂)
      · exact hk_ne (h1.symm.trans h2)
    have hblocks := ProbabilityTheory.iIndepFun.finsets_comp
      (fun p ↦ (hGmeas p.1.1 p.1.2).aemeasurable) hGind P_row hP_row_disj
    let ψ : ∀ k : Fin A.card, (P_row k → ℝ) → ℝ := fun k u ↦
      (∑ j : (Tᶜ : Finset V),
        if Γ.Adj (eA.symm k).1 j.1 then
          (1 / √Γ.averageDegree) *
            u ⟨upperPairOf (eA.symm k).1 j.1
                (fun heq ↦ (Finset.mem_compl.mp j.2) (heq ▸ hAT (eA.symm k).2)), by
              simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [upperPairOf]
              split_ifs
              · exact Or.inl ⟨rfl, Finset.mem_compl.mp j.2⟩
              · exact Or.inr ⟨rfl, Finset.mem_compl.mp j.2⟩⟩ * isingSpin (σ j.1)
        else 0) + v (eA.symm k)
    have hψ_meas : ∀ k, Measurable (ψ k) := fun k ↦
      (Finset.measurable_sum Finset.univ fun j _ ↦ by
        by_cases hadj : Γ.Adj (eA.symm k).1 j.1
        · simp only [ite_eq_left hadj]
          exact (measurable_const.mul (measurable_pi_apply _)).mul measurable_const
        · simp only [ite_eq_right hadj]; exact measurable_const).add measurable_const
    have hZ_comp : Z = fun k ω ↦ ψ k (fun p ↦ G ω p.1.1.1 p.1.1.2) := by
      ext k ω
      simp only [Z, Y, ψ]
      congr 1
      rw [← Finset.sum_coe_sort Tᶜ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (eA.symm k).1 ≠ j.1 :=
        fun heq ↦ (Finset.mem_compl.mp j.2) (heq ▸ hAT (eA.symm k).2)
      by_cases hadj : Γ.Adj (eA.symm k).1 j.1
      · rw [ite_eq_left hadj, disorderCouplingMatrix_apply, ite_eq_left hadj,
          ← upperPairOf_symm_entry hGsymm hne ω]
      · simp [hadj, disorderCouplingMatrix_apply]
    rw [hZ_comp]
    exact hblocks.comp ψ hψ_meas
  let K' : ℝ := max 1 (2 + 108 * B)
  let K : ℝ := 2 * K'
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith
  have hB_nn : 0 ≤ B := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      by_contra hle
      push Not at hle
      have hN0 : N = 0 := by exact_mod_cast le_antisymm hle hN_nonneg
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hN0
      linarith [SimpleGraph.averageDegree_eq_zero_of_isEmpty Γ]
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT_good'.1))
    have hout₀ : 0 < (outDegree Γ T i₀ : ℝ) := lt_of_lt_of_le (by positivity) (hT_good'.2 i₀ hi₀)
    have hR₀ : (Finset.univ.filter fun j ↦ j ∉ T ∧ Γ.Adj i₀ j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hc0 : outDegree Γ T i₀ = 0 := by rw [outDegree_def, hempty, Finset.card_empty]
      simp [hc0] at hout₀
    obtain ⟨j₀, hj₀⟩ := hR₀
    exact (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3).trans
      (hGmom3 (upperPairOf i₀ j₀ (Γ.ne_of_adj (Finset.mem_filter.mp hj₀).2.2)))
  let ε₀ : ℝ := Γ.averageDegree ^ (-(1 / 6 : ℝ))
  have hε₀_nn : 0 ≤ ε₀ := Real.rpow_nonneg hd_pos.le _
  have hsmall : ∀ k : Fin A.card, ∀ δ' ≥ ε₀, P.real {ω | |Z k ω| ≤ δ'} ≤ K * δ' := by
    intro k δ' hδ'
    have hδ'_nn : 0 ≤ δ' := hε₀_nn.trans hδ'
    have hZk_eq : {ω | |Z k ω| ≤ δ'} =
        {ω | |∑ j ∈ Tᶜ, disorderCouplingMatrix Γ (G ω) (eA.symm k).1 j *
          isingSpin (σ j) - (-v (eA.symm k))| ≤ δ'} := by
      ext ω; simp [Z, Y, sub_neg_eq_add]
    rw [hZk_eq]
    have hrow := single_row_small_ball_le Γ hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 hd_pos
      (hAT (eA.symm k).2) (hT_good'.2 _ (hAT (eA.symm k).2)) σ hδ'_nn (-v (eA.symm k))
    have hpi_le : 2 * √(2 / π) ≤ 2 := by
      have hsq : √(2 / π) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      linarith
    have h2_le_K' : 2 + 108 * B ≤ K' := le_max_right _ _
    calc P.real _
        ≤ 2 * √(2 / π) * δ' + 108 * B * ε₀ := hrow
      _ ≤ 2 * δ' + 108 * B * δ' := by gcongr
      _ = (2 + 108 * B) * δ' := by ring
      _ ≤ K' * δ' := mul_le_mul_of_nonneg_right h2_le_K' hδ'_nn
      _ ≤ K * δ' := by dsimp only [K]; nlinarith
  let ε : ℝ := δ * √(32 * C)
  have htens := hZ_ind.measureReal_sum_sq_le_of_small_ball hZ_meas hK1 hε₀_nn hsmall hd0
  have hsub_tens : {ω | ∑ i : A, (Y ω i + v i) ^ 2 ≤ δ ^ 2 * (N : ℝ)} ⊆
      {ω | ∑ k : Fin A.card, Z k ω ^ 2 ≤ ε ^ 2 * (A.card : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show ∑ k : Fin A.card, Z k ω ^ 2 = ∑ i : A, (Y ω i + v i) ^ 2 from
      Fintype.sum_equiv eA.symm _ _ fun _ ↦ rfl]
    have hε_sq : ε ^ 2 * (A.card : ℝ) = δ ^ 2 * (32 * C * (A.card : ℝ)) := by
      dsimp only [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hε_sq]
    have hN_le : (N : ℝ) ≤ 32 * C * (A.card : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hA_card_ge; linarith
    exact hω.trans (mul_le_mul_of_nonneg_left hN_le (sq_nonneg δ))
  refine (measureReal_mono hsub_tens).trans (htens.trans ?_)
  have hpow_le_rpow : (Real.exp 2 * K * ε) ^ A.card ≤ ((1 / 20 : ℝ) ^ (32 * C)) ^ (A.card : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hδ_small (Nat.cast_nonneg _)
  have hrpow_le : ((1 / 20 : ℝ) ^ (32 * C)) ^ (A.card : ℝ) ≤ (20 : ℝ)⁻¹ ^ N := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 20),
      ← Real.rpow_natCast (20 : ℝ)⁻¹ N, one_div]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ (by positivity)] at hA_card_ge; linarith)
  exact hpow_le_rpow.trans hrpow_le

/-- Non-asymptotic single-$N$ form of **Proposition 4.4 (`prop:TN-reduced`)** for any fixed
$(1/(16C), d/4)$-good vertex subset $T \subseteq V$: there exist $\delta, d_0 > 0$ depending only
on $B$ and $C$ such that whenever $d \ge d_0$ and the strictly upper-triangular entries of $G$ are
independent, centered, with $\mathbb{E}[G_{i, j}^2] \ge 1$ and
$\mathbb{E}[|G_{i, j}|^3] \le B$, for every $\sigma \in \{-1, +1\}^V$ and $\gamma \in \mathbb{R}$,
$$\mathbb{P}\Bigl(\min_{A \subseteq T : |A| \ge |T| / 2} \|m_A(\sigma) - \gamma \mathbf{1}_A\|_2
\le \delta \sqrt{|V|}\Bigr) \le 10^{-|V|}.$$ -/
theorem prob_min_subvector_localField_le_of_good {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hd₀ : d₀ ≤ Γ.averageDegree)
        {T : Finset V} (_hT_good : IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
        (_hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B)
        (σ : V → Bool) (γ : ℝ),
        P.real {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
          √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
            δ * √(Fintype.card V : ℝ)} ≤ (10 : ℝ)⁻¹ ^ Fintype.card V := by
  let K : ℝ := 2 * max 1 (2 + 108 * B)
  have hK_pos : 0 < K := by
    have h2B : 0 < 2 + 108 * B := by linarith
    exact mul_pos two_pos (lt_of_lt_of_le h2B (le_max_right _ _))
  let δ : ℝ := ((1 / 20 : ℝ) ^ (32 * C)) / (Real.exp 2 * K * √(32 * C))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let ε : ℝ := δ * √(32 * C)
  have hε_pos : 0 < ε := mul_pos hδ_pos (Real.sqrt_pos.mpr (by positivity))
  let d₀ : ℝ := ε ^ (-(6 : ℝ))
  have hd₀_pos : 0 < d₀ := Real.rpow_pos_of_pos hε_pos _
  refine ⟨δ, hδ_pos, d₀, hd₀_pos, fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hd₀ {T} hT_good hGsymm hGmeas
      hGind hGint3 hGmean hGvar hGmom3 σ γ ↦ ?_⟩
  have hd_pos : 0 < Γ.averageDegree := hd₀_pos.trans_le hd₀
  have hd_pow : Γ.averageDegree ^ (-(1 / 6 : ℝ)) ≤ ε := by
    have h1 : Γ.averageDegree ^ (-(1 / 6 : ℝ)) ≤ d₀ ^ (-(1 / 6 : ℝ)) := by
      rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hd₀_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd₀_pos _)
        (Real.rpow_le_rpow hd₀_pos.le hd₀ (by norm_num))
    have h2 : d₀ ^ (-(1 / 6 : ℝ)) = ε := by
      dsimp only [d₀]; rw [← Real.rpow_mul hε_pos.le]; norm_num
    exact h1.trans_eq h2
  have hδ_small : Real.exp 2 * (2 * max 1 (2 + 108 * B)) * (δ * √(32 * C)) ≤
      (1 / 20 : ℝ) ^ (32 * C) := by
    have hfac : Real.exp 2 * K * √(32 * C) ≠ 0 := by positivity
    dsimp only [δ, K]
    exact le_of_eq (by field_simp [hfac])
  let ℱ : Finset (Finset V) := T.powerset.filter fun A ↦ (T.card : ℝ) / 2 ≤ (A.card : ℝ)
  have hsub : {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
      √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
        δ * √(Fintype.card V : ℝ)} ⊆
      ⋃ A ∈ ℱ, {ω | √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
        δ * √(Fintype.card V : ℝ)} := by
    intro ω ⟨A, hAT, hAc, hnorm⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAT, hAc⟩) hnorm
  have hunion := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le ℱ _)
  have hℱ_card : (ℱ.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by
    have h1 : ℱ.card ≤ 2 ^ T.card := by
      rw [← Finset.card_powerset]; exact Finset.card_filter_le _ _
    have h2 : 2 ^ T.card ≤ 2 ^ Fintype.card V :=
      Nat.pow_le_pow_right (by norm_num) (Finset.card_le_univ T)
    exact_mod_cast h1.trans h2
  have hterm : ∀ A ∈ ℱ,
      P.real {ω | √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
        δ * √(Fintype.card V : ℝ)} ≤ (20 : ℝ)⁻¹ ^ Fintype.card V := fun A hA ↦ by
    have hAf := Finset.mem_filter.mp hA
    exact prob_fixed_subset_localField_le Γ hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 hd_pos
      hC hT_good (Finset.mem_powerset.mp hAf.1) hAf.2 σ γ δ hδ_pos hd_pow hδ_small
  calc P.real _
      ≤ ∑ A ∈ ℱ, P.real {ω | √(∑ i ∈ A,
          (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
          δ * √(Fintype.card V : ℝ)} := hunion
    _ ≤ ∑ _A ∈ ℱ, (20 : ℝ)⁻¹ ^ Fintype.card V := Finset.sum_le_sum hterm
    _ = (ℱ.card : ℝ) * (20 : ℝ)⁻¹ ^ Fintype.card V := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card V * (20 : ℝ)⁻¹ ^ Fintype.card V :=
        mul_le_mul_of_nonneg_right hℱ_card (by positivity)
    _ = (10 : ℝ)⁻¹ ^ Fintype.card V := by rw [← mul_pow]; norm_num

/-- Non-asymptotic single-$N$ form of **Proposition 4.4 (`prop:TN-reduced`)**: for any
`N = |V| ≥ 2`, graph $\mathcal{G}$ with $d_{\max} \le C d$ and average degree
$d \ge d_0(B, C)$, and symmetric zero-diagonal random matrix $G$ whose strictly upper-triangular
entries are independent, centered, with $\mathbb{E}[G_{i, j}^2] \ge 1$ and
$\mathbb{E}[|G_{i, j}|^3] \le B$, there exists a good vertex subset $T \subseteq V$ satisfying
the small-ball bound $\le 10^{-|V|}$ for all $\sigma \in \{-1, +1\}^V$ and $\gamma \in \mathbb{R}$.
-/
theorem prob_min_subvector_localField_le_single {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hN : 2 ≤ Fintype.card V) (_hd₀ : d₀ ≤ Γ.averageDegree)
        (_hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
        (_hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B),
        ∃ T : Finset V, T.card ≤ Fintype.card V / 2 ∧
          IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T ∧
          ∀ (σ : V → Bool) (γ : ℝ),
            P.real {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
              √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - γ) ^ 2) ≤
                δ * √(Fintype.card V : ℝ)} ≤ (10 : ℝ)⁻¹ ^ Fintype.card V := by
  obtain ⟨δ, hδ_pos, d₀, hd₀_pos, hgood⟩ := prob_min_subvector_localField_le_of_good hB hC
  refine ⟨δ, hδ_pos, d₀, hd₀_pos, fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hN hd₀ hdeg hGsymm hGmeas
      hGind hGint3 hGmean hGvar hGmom3 ↦ ?_⟩
  obtain ⟨T, hT_card, hT_good⟩ := exists_good_vertex_subset Γ hN (hd₀_pos.trans_le hd₀) hdeg
  exact ⟨T, hT_card, hT_good, fun σ γ ↦
    hgood Γ hd₀ hT_good hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 σ γ⟩

/-- **Proposition 4.4 (`prop:TN-reduced`, sequential form)**: under `IsThirdMomentSymmMatrix`,
$d_{\max} \le C d$ eventually along `atTop`, $d \to \infty$, and $|V_n| \to \infty$, there exist
constants $\delta > 0$ and $K > 0$ such that for every $n \in \mathbb{N}$ (with a good vertex
subset $T_n \subseteq V_n$ whenever $|V_n| \ge 2$ and $d_{\max, n} \le C d_n$ holds), for every
$\sigma \in \{-1, +1\}^{V_n}$ and $\gamma \in \mathbb{R}$,
$$\mathbb{P}_n\Bigl(\min_{A \subseteq T_n : |A| \ge |T_n| / 2}
\|m_A(\sigma) - \gamma \mathbf{1}_A\|_2 \le \delta \sqrt{|V_n|}\Bigr) \le K / 10^{|V_n|}.$$ -/
theorem prop_TN_reduced {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    {Ω V : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, LinearOrder (V n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    (G : ∀ n, Ω n → Matrix (V n) (V n) ℝ)
    (hG : ∀ n, IsThirdMomentSymmMatrix (P n) (G n) B)
    (hdeg : ∀ᶠ n in atTop, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree)
    (hd_top : Tendsto (fun n ↦ (Γ n).averageDegree) atTop atTop)
    (hN_top : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ∃ T : Finset (V n),
        ((2 ≤ Fintype.card (V n) ∧ 0 < (Γ n).averageDegree ∧
          ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree) →
            T.card ≤ Fintype.card (V n) / 2 ∧
            IsGoodVertexSubset (Γ n) (1 / (16 * C)) ((Γ n).averageDegree / 4) T) ∧
        ∀ (σ : V n → Bool) (γ : ℝ),
          (P n).real {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
            √(∑ i ∈ A, (localField (disorderCouplingMatrix (Γ n) (G n ω)) σ i - γ) ^ 2) ≤
              δ * √(Fintype.card (V n) : ℝ)} ≤ K / (10 : ℝ) ^ Fintype.card (V n) := by
  classical
  obtain ⟨δ, hδ_pos, d₀, _, hsingle⟩ := prob_min_subvector_localField_le_single hB hC
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ Fintype.card (V n) ∧ d₀ ≤ (Γ n).averageDegree ∧
      ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree := by
    filter_upwards [hN_top.eventually (eventually_ge_atTop 2),
      hd_top.eventually (eventually_ge_atTop d₀), hdeg] with n hNn hdn hdegn
    exact ⟨by exact_mod_cast hNn, hdn, hdegn⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hne_range : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let K : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' hne_range fun n ↦ (10 : ℝ) ^ Fintype.card (V n))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ, hδ_pos, K, hK_pos, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨hN2, hd_ge, hdeg_n⟩ := hN₀ n hn
    obtain ⟨_, hsymm, _, hmeas, hind, hmom⟩ := isThirdMomentSymmMatrix_iff.mp (hG n)
    obtain ⟨T, hT_card, hT_good, hprob⟩ := hsingle (Γ n) hN2 hd_ge hdeg_n hsymm hmeas hind
      (fun p ↦ (hmom p).1) (fun p ↦ (hmom p).2.1)
      (fun p ↦ le_of_eq (hmom p).2.2.1.symm) (fun p ↦ (hmom p).2.2.2)
    refine ⟨T, fun _ ↦ ⟨hT_card, hT_good⟩, fun σ γ ↦ ?_⟩
    have h1 := hprob σ γ
    rw [inv_pow, ← one_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hn
    have hpow_le_K : (10 : ℝ) ^ Fintype.card (V n) ≤ K :=
      (Finset.le_sup' (fun k ↦ (10 : ℝ) ^ Fintype.card (V k))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hdiv_ge_one : 1 ≤ K / (10 : ℝ) ^ Fintype.card (V n) :=
      (one_le_div (by positivity)).mpr hpow_le_K
    by_cases hcond : 2 ≤ Fintype.card (V n) ∧ 0 < (Γ n).averageDegree ∧
        ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree
    · obtain ⟨T, hT_card, hT_good⟩ := exists_good_vertex_subset (Γ n) hcond.1 hcond.2.1 hcond.2.2
      exact ⟨T, fun _ ↦ ⟨hT_card, hT_good⟩, fun _ _ ↦ measureReal_le_one.trans hdiv_ge_one⟩
    · exact ⟨∅, fun h ↦ absurd h hcond, fun _ _ ↦ measureReal_le_one.trans hdiv_ge_one⟩

end PropTNReduced

/-! ### 2. Uniform Small-Ball Bound for the Unweighted Dispersion `T_N` (Proposition 4.5) -/

section PropTN

private lemma integrable_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using integrable_const (0 : ℝ)
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]; exact hfa.add hfs

private lemma integral_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_interval_eps_net {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ D : Finset ℝ,
      (∀ γ ∈ Set.Icc (-M) M, ∃ e ∈ D, |γ - e| ≤ ε) ∧
      (D.card : ℝ) ≤ 2 * M / ε + 2 := by
  let m : ℕ := Nat.ceil (2 * M / ε)
  let D : Finset ℝ := (Finset.range (m + 1)).image fun k : ℕ ↦ -M + (k : ℝ) * ε
  refine ⟨D, ?_, ?_⟩
  · intro γ hγ
    have hpos : 0 ≤ (γ + M) / ε := div_nonneg (by linarith [hγ.1]) hε.le
    let k : ℕ := Nat.floor ((γ + M) / ε)
    have hk_le_real : (k : ℝ) ≤ (γ + M) / ε := Nat.floor_le hpos
    have hdiv_le : (γ + M) / ε ≤ 2 * M / ε :=
      div_le_div_of_nonneg_right (by linarith [hγ.2]) hε.le
    have hk_mem : k ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (hdiv_le.trans (Nat.le_ceil _))))
    refine ⟨-M + (k : ℝ) * ε, Finset.mem_image_of_mem _ hk_mem, ?_⟩
    have h1 : (k : ℝ) * ε ≤ γ + M := (le_div_iff₀ hε).mp hk_le_real
    have h2 : γ + M < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hcard : D.card ≤ m + 1 :=
      Finset.card_image_le.trans (by simp only [Finset.card_range, le_refl])
    have hceil_lt : (m : ℝ) < 2 * M / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcard_r : (D.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
    linarith

private lemma abs_localFieldMean_le_sum_abs {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (σ : V → Bool) :
    |localFieldMean J σ| ≤ (1 / (Fintype.card V : ℝ)) * ∑ i : V, ∑ j : V, |J i j| := by
  have hinv_nn : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
  rw [localFieldMean_def, abs_mul, abs_of_nonneg hinv_nn]
  refine mul_le_mul_of_nonneg_left ?_ hinv_nn
  calc |∑ i : V, localField J σ i|
      ≤ ∑ i : V, |localField J σ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : V, ∑ j : V, |J i j| := Finset.sum_le_sum fun i _ ↦ by
        rw [localField_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_isingSpin, mul_one])

private lemma prob_max_localFieldMean_gt_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [LinearOrder V] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ} {B : ℝ}
    (hN : 1 ≤ Fintype.card V) (hd_pos : 0 < Γ.averageDegree)
    (hGsymm : ∀ ω, (G ω).IsSymm) (hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
    (hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
    (hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B)
    {M : ℝ} (hM : 0 < M) :
    P.real {ω | ∃ σ : V → Bool, M < |localFieldMean (disorderCouplingMatrix Γ (G ω)) σ|} ≤
      (1 + B) * √Γ.averageDegree / M := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let S : Ω → ℝ := fun ω ↦ (1 / N) * ∑ i : V, ∑ j : V, |disorderCouplingMatrix Γ (G ω) i j|
  have hsub : {ω | ∃ σ : V → Bool, M < |localFieldMean (disorderCouplingMatrix Γ (G ω)) σ|} ⊆
      {ω | M ≤ S ω} := fun ω ⟨σ, hσ⟩ ↦ le_of_lt (hσ.trans_le (abs_localFieldMean_le_sum_abs _ σ))
  have hS_nn : 0 ≤ᵐ[P] S := ae_of_all _ fun ω ↦ by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hint_entry : ∀ i j : V,
      Integrable (fun ω ↦ |disorderCouplingMatrix Γ (G ω) i j|) P := fun i j ↦ by
    by_cases hadj : Γ.Adj i j
    · let p := upperPairOf i j (Γ.ne_of_adj hadj)
      have heq : (fun ω ↦ |disorderCouplingMatrix Γ (G ω) i j|) =
          fun ω ↦ (1 / √Γ.averageDegree) * |G ω p.1.1 p.1.2| := by
        ext ω
        rw [disorderCouplingMatrix_apply, ite_eq_left hadj, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / √Γ.averageDegree),
          upperPairOf_symm_entry hGsymm (Γ.ne_of_adj hadj) ω]
      rw [heq]
      exact (integrable_abs_of_integrable_abs_cube (hGmeas _ _).aemeasurable
        (hGint3 p)).const_mul _
    · have heq : (fun ω ↦ |disorderCouplingMatrix Γ (G ω) i j|) = fun _ ↦ 0 := by
        ext ω; simp [disorderCouplingMatrix_apply, hadj]
      rw [heq]; exact integrable_zero _ _ _
  have hS_int : Integrable S P :=
    (integrable_sum_real Finset.univ fun i _ ↦
      integrable_sum_real Finset.univ fun j _ ↦ hint_entry i j).const_mul _
  have hmarkov : M * P.real {ω | M ≤ S ω} ≤ ∫ ω, S ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg hS_nn hS_int M
  have hint_le : ∫ ω, S ω ∂P ≤ (1 + B) * √Γ.averageDegree := by
    have hsum_int : ∫ ω, S ω ∂P =
        (1 / N) * ∑ i : V, ∑ j : V, ∫ ω, |disorderCouplingMatrix Γ (G ω) i j| ∂P := by
      dsimp only [S]
      rw [integral_const_mul, integral_sum_real Finset.univ fun i _ ↦
        integrable_sum_real Finset.univ fun j _ ↦ hint_entry i j]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦
        integral_sum_real Finset.univ fun j _ ↦ hint_entry i j
    rw [hsum_int]
    have hentry_le : ∀ i j : V,
        ∫ ω, |disorderCouplingMatrix Γ (G ω) i j| ∂P ≤
          if Γ.Adj i j then (1 / √Γ.averageDegree) * (1 + B) else 0 := fun i j ↦ by
      by_cases hadj : Γ.Adj i j
      · rw [ite_eq_left hadj]
        let p := upperPairOf i j (Γ.ne_of_adj hadj)
        have heq : (fun ω ↦ |disorderCouplingMatrix Γ (G ω) i j|) =
            fun ω ↦ (1 / √Γ.averageDegree) * |G ω p.1.1 p.1.2| := by
          ext ω
          rw [disorderCouplingMatrix_apply, ite_eq_left hadj, abs_mul,
            abs_of_pos (by positivity : 0 < 1 / √Γ.averageDegree),
            upperPairOf_symm_entry hGsymm (Γ.ne_of_adj hadj) ω]
        rw [heq, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : ∫ ω, |G ω p.1.1 p.1.2| ∂P ≤ ∫ ω, ((1 : ℝ) + |G ω p.1.1 p.1.2| ^ 3) ∂P :=
          integral_mono (integrable_abs_of_integrable_abs_cube
            (hGmeas _ _).aemeasurable (hGint3 p)) ((integrable_const (1 : ℝ)).add (hGint3 p))
            (fun ω ↦ abs_le_one_add_abs_cube (G ω p.1.1 p.1.2))
        rw [integral_add (integrable_const (1 : ℝ)) (hGint3 p), integral_const, probReal_univ,
          smul_eq_mul, mul_one] at h1
        linarith [hGmom3 p]
      · simp [disorderCouplingMatrix_apply, hadj]
    have hsum_le : ∑ i : V, ∑ j : V, ∫ ω, |disorderCouplingMatrix Γ (G ω) i j| ∂P ≤
        (1 / √Γ.averageDegree) * (1 + B) * (Γ.averageDegree * N) := by
      calc ∑ i : V, ∑ j : V, ∫ ω, |disorderCouplingMatrix Γ (G ω) i j| ∂P
          ≤ ∑ i : V, ∑ j : V, (if Γ.Adj i j then (1 / √Γ.averageDegree) * (1 + B) else 0) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_le i j
        _ = ∑ i : V, (Γ.degree i : ℝ) * ((1 / √Γ.averageDegree) * (1 + B)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 2
            exact congrArg Finset.card (by ext j; simp [SimpleGraph.mem_neighborFinset])
        _ = (∑ i : V, (Γ.degree i : ℝ)) * ((1 / √Γ.averageDegree) * (1 + B)) :=
            (Finset.sum_mul _ _ _).symm
        _ = (1 / √Γ.averageDegree) * (1 + B) * (Γ.averageDegree * N) := by
            rw [← SimpleGraph.averageDegree_mul_card_eq_sum_degrees Γ]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / N)
    have hsimp : (1 / N) * ((1 / √Γ.averageDegree) * (1 + B) * (Γ.averageDegree * N)) =
        (1 + B) * √Γ.averageDegree := by
      have hsqrt_ne : √Γ.averageDegree ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hmul_eq : Γ.averageDegree / √Γ.averageDegree = √Γ.averageDegree := by
        rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt hd_pos.le]
      calc (1 / N) * ((1 / √Γ.averageDegree) * (1 + B) * (Γ.averageDegree * N))
          = (1 + B) * (Γ.averageDegree / √Γ.averageDegree) * (N / N) := by ring
        _ = (1 + B) * √Γ.averageDegree := by rw [hmul_eq, div_self hN_pos.ne', mul_one]
    linarith
  exact (measureReal_mono hsub).trans ((le_div_iff₀ hM).mpr (by linarith))

private lemma natCast_le_four_thirds_pow_mul_two (k : ℕ) : (k : ℝ) ≤ 2 * (4 / 3 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      cases m' with
      | zero => norm_num
      | succ m'' =>
        have hstep : (4 / 3 : ℝ) ^ (m'' + 3) = (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (m'' + 2) := by
          rw [pow_succ']
        have hih : (m'' : ℝ) + 2 ≤ 2 * (4 / 3 : ℝ) ^ (m'' + 2) := by
          have := ih; push_cast at this; linarith
        have hge : (3 : ℝ) ≤ 2 * (4 / 3 : ℝ) ^ (m'' + 2) := by
          have : (2 : ℝ) ≤ (m'' : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m'']
          have hpow : (16 / 9 : ℝ) ≤ (4 / 3 : ℝ) ^ (m'' + 2) := by
            calc (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ 2 := by norm_num
              _ ≤ (4 / 3 : ℝ) ^ (m'' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hgoal : ((m'' + 3 : ℕ) : ℝ) = (m'' : ℝ) + 2 + 1 := by push_cast; ring
        rw [hgoal, hstep]
        linarith

/-- Non-asymptotic single-$N$ form of **Proposition 4.5 (`prop:TN`)**: for any $B, C > 0$, there
exist $c_1 > 0$, $c > 0$, $K > 0$, and $d_0 > 0$ depending only on $B$ and $C$ such that for every
graph $\mathcal{G}$ on $|V| \ge 2$ vertices with $d \ge d_0$ and $d_{\max} \le C d$, and every
symmetric random matrix $G$ whose strictly upper-triangular entries are independent, centered, with
$\mathbb{E}[G_{i, j}^2] \ge 1$ and $\mathbb{E}[|G_{i, j}|^3] \le B$,
$$\mathbb{P}\Bigl(\min_{\sigma \in \{-1, +1\}^V} T_V(\sigma) \le c_1\Bigr) \le K e^{-c |V|}.$$ -/
theorem prob_min_unweightedTN_le_single {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hN : 2 ≤ Fintype.card V) (_hd₀ : d₀ ≤ Γ.averageDegree)
        (_hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
        (_hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B),
        P.real {ω | ∃ σ : V → Bool, unweightedTN (disorderCouplingMatrix Γ (G ω)) σ ≤ c₁} ≤
          K * Real.exp (-c * (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨δ, hδ_pos, d₀, hd₀_pos, hsingle⟩ := prob_min_subvector_localField_le_single hB hC
  let c₁ : ℝ := δ ^ 2 / 2
  let c : ℝ := Real.log (3 / 2)
  let K : ℝ := 2 * (1 + B) + (4 / δ + 2)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨c₁, hc₁_pos, c, hc_pos, K, hK_pos, d₀, hd₀_pos,
    fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hN hd₀ hdeg hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 ↦ ?_⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hd_pos : 0 < Γ.averageDegree := hd₀_pos.trans_le hd₀
  let N : ℕ := Fintype.card V
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨T, _, _, hprob_T⟩ := hsingle Γ hN hd₀ hdeg hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3
  let M : ℝ := (2 : ℝ) ^ N
  obtain ⟨D, hD_cov, hD_card⟩ := exists_interval_eps_net (by positivity : 0 < M) (half_pos hδ_pos)
  let E_mean : Set Ω :=
    {ω | ∃ σ : V → Bool, M < |localFieldMean (disorderCouplingMatrix Γ (G ω)) σ|}
  let E_net : Set Ω :=
    ⋃ σ : V → Bool, ⋃ e ∈ D,
      {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
        √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤ δ * √(N : ℝ)}
  have hsub_tot :
      {ω | ∃ σ : V → Bool, unweightedTN (disorderCouplingMatrix Γ (G ω)) σ ≤ c₁} ⊆
        E_mean ∪ E_net := by
    intro ω ⟨σ, hTN⟩
    by_cases hmean : M < |localFieldMean (disorderCouplingMatrix Γ (G ω)) σ|
    · exact Or.inl ⟨σ, hmean⟩
    · right
      push Not at hmean
      let J := disorderCouplingMatrix Γ (G ω)
      obtain ⟨e, heD, hdist⟩ := hD_cov (localFieldMean J σ) (abs_le.mp hmean)
      have hsum_mean : ∑ i : V, (localField J σ i - localFieldMean J σ) ^ 2 ≤
          (δ / 2) ^ 2 * (N : ℝ) := by
        rw [unweightedTN_eq_two_div_sum_sq_sub_mean J σ] at hTN
        have h2 := mul_le_mul_of_nonneg_left hTN (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
        have hlhs : ((N : ℝ) / 2) * ((2 / (N : ℝ)) *
            ∑ i : V, (localField J σ i - localFieldMean J σ) ^ 2) =
            ∑ i : V, (localField J σ i - localFieldMean J σ) ^ 2 := by field_simp [hN_pos.ne']
        have hrhs : ((N : ℝ) / 2) * c₁ = (δ / 2) ^ 2 * (N : ℝ) := by dsimp only [c₁]; ring
        linarith
      have hdist_sq : (localFieldMean J σ - e) ^ 2 ≤ (δ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
      have hsum_e : ∑ i : V, (localField J σ i - e) ^ 2 ≤ δ ^ 2 * (N : ℝ) := by
        calc ∑ i : V, (localField J σ i - e) ^ 2
            ≤ ∑ i : V, (2 * (localField J σ i - localFieldMean J σ) ^ 2 +
                2 * (localFieldMean J σ - e) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
              nlinarith [sq_nonneg ((localField J σ i - localFieldMean J σ) -
                (localFieldMean J σ - e))]
          _ = 2 * ∑ i : V, (localField J σ i - localFieldMean J σ) ^ 2 +
                2 * (N : ℝ) * (localFieldMean J σ - e) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]; ring
          _ ≤ 2 * ((δ / 2) ^ 2 * (N : ℝ)) + 2 * (N : ℝ) * (δ / 2) ^ 2 := by gcongr
          _ = δ ^ 2 * (N : ℝ) := by ring
      have hsum_T : ∑ i ∈ T, (localField J σ i - e) ^ 2 ≤ δ ^ 2 * (N : ℝ) :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hsum_e
      have hsqrt_T : √(∑ i ∈ T, (localField J σ i - e) ^ 2) ≤ δ * √(N : ℝ) := by
        calc √(∑ i ∈ T, (localField J σ i - e) ^ 2)
            ≤ √(δ ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt hsum_T
          _ = δ * √(N : ℝ) := by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
      exact Set.mem_iUnion.mpr ⟨σ, Set.mem_biUnion heD
        ⟨T, Finset.Subset.refl T, by linarith [Nat.cast_nonneg (α := ℝ) T.card], hsqrt_T⟩⟩
  have hexp_eq : (2 / 3 : ℝ) ^ N = Real.exp (-c * (N : ℝ)) := by
    dsimp only [c]
    rw [show -Real.log (3 / 2) * (N : ℝ) = (N : ℝ) * Real.log (2 / 3) by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring,
      mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_natCast]
  have hP_mean : P.real E_mean ≤ 2 * (1 + B) * Real.exp (-c * (N : ℝ)) := by
    have hm := prob_max_localFieldMean_gt_le Γ (by omega) hd_pos hGsymm hGmeas hGint3 hGmom3
      (by positivity : 0 < M)
    have hd_le_N : Γ.averageDegree ≤ (N : ℝ) := by
      have hle : ∑ i : V, (Γ.degree i : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
        calc ∑ i : V, (Γ.degree i : ℝ)
            ≤ ∑ _i : V, (N : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                exact_mod_cast (Γ.degree_lt_card_verts i).le
          _ = (N : ℝ) * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, N]
      have hmul : Γ.averageDegree * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
        rw [SimpleGraph.averageDegree_mul_card_eq_sum_degrees Γ]; exact hle
      exact le_of_mul_le_mul_right hmul hN_pos
    have hsqrt_le : √Γ.averageDegree ≤ 2 * (4 / 3 : ℝ) ^ N := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have h1 : √Γ.averageDegree ≤ (N : ℝ) :=
        (Real.sqrt_le_sqrt hd_le_N).trans (by rw [Real.sqrt_le_left (by positivity)]; nlinarith)
      exact h1.trans (natCast_le_four_thirds_pow_mul_two N)
    have hdiv_le : √Γ.averageDegree / M ≤ 2 * (2 / 3 : ℝ) ^ N := by
      dsimp only [M]
      calc √Γ.averageDegree / (2 : ℝ) ^ N
          ≤ (2 * (4 / 3 : ℝ) ^ N) / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_right hsqrt_le (by positivity)
        _ = 2 * ((4 / 3 : ℝ) / 2) ^ N := by rw [mul_div_assoc, ← div_pow]
        _ = 2 * (2 / 3 : ℝ) ^ N := by norm_num
    calc P.real E_mean
        ≤ (1 + B) * √Γ.averageDegree / M := hm
      _ = (1 + B) * (√Γ.averageDegree / M) := mul_div_assoc _ _ _
      _ ≤ (1 + B) * (2 * (2 / 3 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 2 * (1 + B) * Real.exp (-c * (N : ℝ)) := by rw [hexp_eq]; ring
  have hP_net : P.real E_net ≤ (4 / δ + 2) * Real.exp (-c * (N : ℝ)) := by
    have hunion1 : P.real E_net ≤ ∑ σ : V → Bool, P.real (⋃ e ∈ D,
        {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
          √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
            δ * √(N : ℝ)}) := by
      have hEq : E_net = ⋃ σ ∈ (Finset.univ : Finset (V → Bool)), ⋃ e ∈ D,
          {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
            √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
              δ * √(N : ℝ)} := by ext ω; simp [E_net]
      rw [hEq]; exact measureReal_biUnion_finset_le Finset.univ _
    have hinner : ∀ σ : V → Bool,
        P.real (⋃ e ∈ D, {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
          √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
            δ * √(N : ℝ)}) ≤ (D.card : ℝ) * (10 : ℝ)⁻¹ ^ N := fun σ ↦ by
      calc P.real _
          ≤ ∑ e ∈ D, P.real {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
              √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
                δ * √(N : ℝ)} := measureReal_biUnion_finset_le D _
        _ ≤ ∑ _e ∈ D, (10 : ℝ)⁻¹ ^ N := Finset.sum_le_sum fun e _ ↦ hprob_T σ e
        _ = (D.card : ℝ) * (10 : ℝ)⁻¹ ^ N := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_spin : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have hD_le : (D.card : ℝ) ≤ (4 / δ + 2) * (2 : ℝ) ^ N := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      have h2 : 2 * M / (δ / 2) + 2 = (4 / δ) * (2 : ℝ) ^ N + 2 := by
        dsimp only [M]; field_simp [hδ_pos.ne']; ring
      linarith
    have hpow_le : ((2 : ℝ) ^ N * (2 : ℝ) ^ N) * (10 : ℝ)⁻¹ ^ N ≤ (2 / 3 : ℝ) ^ N := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) N
    calc P.real E_net
        ≤ ∑ _σ : V → Bool, ((D.card : ℝ) * (10 : ℝ)⁻¹ ^ N) :=
          hunion1.trans (Finset.sum_le_sum fun σ _ ↦ hinner σ)
      _ = (2 : ℝ) ^ N * ((D.card : ℝ) * (10 : ℝ)⁻¹ ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_spin]
      _ ≤ (2 : ℝ) ^ N * (((4 / δ + 2) * (2 : ℝ) ^ N) * (10 : ℝ)⁻¹ ^ N) := by gcongr
      _ = (4 / δ + 2) * (((2 : ℝ) ^ N * (2 : ℝ) ^ N) * (10 : ℝ)⁻¹ ^ N) := by ring
      _ ≤ (4 / δ + 2) * (2 / 3 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (4 / δ + 2) * Real.exp (-c * (N : ℝ)) := by rw [hexp_eq]
  calc P.real {ω | ∃ σ : V → Bool, unweightedTN (disorderCouplingMatrix Γ (G ω)) σ ≤ c₁}
      ≤ P.real (E_mean ∪ E_net) := measureReal_mono hsub_tot
    _ ≤ P.real E_mean + P.real E_net := measureReal_union_le E_mean E_net
    _ ≤ 2 * (1 + B) * Real.exp (-c * (N : ℝ)) + (4 / δ + 2) * Real.exp (-c * (N : ℝ)) :=
        add_le_add hP_mean hP_net
    _ = K * Real.exp (-c * (N : ℝ)) := by dsimp only [K]; ring

/-- **Proposition 4.5 (`prop:TN`, sequential form)**: under `IsThirdMomentSymmMatrix`,
$d_{\max} \le C d$ eventually along `atTop`, $d \to \infty$, and $|V_n| \to \infty$, there exist
constants $c_1, c, K > 0$ such that for every $n \in \mathbb{N}$,
$$\mathbb{P}_n\Bigl(\min_{\sigma \in \{-1, +1\}^{V_n}} T_{V_n}(\sigma) \le c_1\Bigr)
\le K \exp(-c |V_n|).$$ -/
theorem prop_TN {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    {Ω V : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (V n)]
    [∀ n, LinearOrder (V n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    (G : ∀ n, Ω n → Matrix (V n) (V n) ℝ)
    (hG : ∀ n, IsThirdMomentSymmMatrix (P n) (G n) B)
    (hdeg : ∀ᶠ n in atTop, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree)
    (hd_top : Tendsto (fun n ↦ (Γ n).averageDegree) atTop atTop)
    (hN_top : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ,
        (P n).real {ω | ∃ σ : V n → Bool,
          unweightedTN (disorderCouplingMatrix (Γ n) (G n ω)) σ ≤ c₁} ≤
            K * Real.exp (-c * (Fintype.card (V n) : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, c, hc_pos, K₀, hK₀_pos, d₀, _, hsingle⟩ :=
    prob_min_unweightedTN_le_single hB hC
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ Fintype.card (V n) ∧ d₀ ≤ (Γ n).averageDegree ∧
      ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree := by
    filter_upwards [hN_top.eventually (eventually_ge_atTop 2),
      hd_top.eventually (eventually_ge_atTop d₀), hdeg] with n hNn hdn hdegn
    exact ⟨by exact_mod_cast hNn, hdn, hdegn⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hne_range : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let K : ℝ := max K₀ ((Finset.range (N₀ + 1)).sup' hne_range
    fun n ↦ Real.exp (c * (Fintype.card (V n) : ℝ)))
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀_pos (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, c, hc_pos, K, hK_pos, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨hN2, hd_ge, hdeg_n⟩ := hN₀ n hn
    obtain ⟨_, hsymm, _, hmeas, hind, hmom⟩ := isThirdMomentSymmMatrix_iff.mp (hG n)
    have h1 := hsingle (Γ n) hN2 hd_ge hdeg_n hsymm hmeas hind
      (fun p ↦ (hmom p).1) (fun p ↦ (hmom p).2.1)
      (fun p ↦ le_of_eq (hmom p).2.2.1.symm) (fun p ↦ (hmom p).2.2.2)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at hn
    have hexp_le_K : Real.exp (c * (Fintype.card (V n) : ℝ)) ≤ K :=
      (Finset.le_sup' (fun k ↦ Real.exp (c * (Fintype.card (V k) : ℝ)))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hprod_ge : 1 ≤ K * Real.exp (-c * (Fintype.card (V n) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le_K
        (Real.exp_pos (-c * (Fintype.card (V n) : ℝ))).le
      rw [← Real.exp_add, show c * (Fintype.card (V n) : ℝ) + -c * (Fintype.card (V n) : ℝ) = 0
        by ring, Real.exp_zero] at hmul
      exact hmul
    exact measureReal_le_one.trans hprod_ge

end PropTN

end Papers.arxiv_2406_10760

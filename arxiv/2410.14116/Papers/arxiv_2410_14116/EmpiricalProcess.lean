module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v1), https://arxiv.org/abs/2410.14116v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Empirical Process Concentration and Sub-Gaussian Maximal Inequality

Uniform expectation bounds for empirical processes indexed by Lipschitz families on metric
products with polynomial $\ell_1$-metric covering numbers, covering bounds for compact Euclidean
subsets, and a sub-Gaussian finite-maximum expectation inequality.

## Main declarations

- `Papers.arxiv_2410_14116.HasPolyCovering`, `Papers.arxiv_2410_14116.euclideanPolyCoverK`,
  `Papers.arxiv_2410_14116.euclideanPolyCoverL`,
  `Papers.arxiv_2410_14116.hasPolyCovering_of_compact_euclidean`: polynomial $\ell_1$-metric
  covering condition on $\mathbb{X} \times \mathbb{U}$ and its verification for compact nonempty
  Euclidean subsets.
- `Papers.arxiv_2410_14116.empiricalProcConst`,
  `Papers.arxiv_2410_14116.integrable_sSup_empirical_discrepancy_pi`,
  `Papers.arxiv_2410_14116.integral_sSup_empirical_discrepancy_pi_le`,
  `Papers.arxiv_2410_14116.lemma_empirical_proc`: uniform $O((B + M) n^{-1/2})$ expectation
  bound for empirical averages of uniformly bounded, almost-surely Lipschitz function families.
- `Papers.arxiv_2410_14116.integrable_sup'_abs_of_subgaussian_tail`,
  `Papers.arxiv_2410_14116.integral_sup'_abs_le_of_subgaussian_tail`,
  `Papers.arxiv_2410_14116.integral_sup'_abs_le_of_subgaussian_tail_of_two_le`: sub-Gaussian
  finite-maximum expectation bounds via tail integration.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v1`):
- Appendix B.1:
  - `\label{app:empirical_proc}`: `HasPolyCovering`, `empiricalProcConst`,
    `integrable_sSup_empirical_discrepancy_pi`, `integral_sSup_empirical_discrepancy_pi_le`,
    `lemma_empirical_proc`.
  - `\label{remark:empir_proc}`: `euclideanPolyCoverK`, `euclideanPolyCoverL`,
    `hasPolyCovering_of_compact_euclidean`.
- Appendix B.2:
  - Sub-Gaussian maximal inequality (Van der Vaart & Wellner Lemmas 2.2.1–2.2.2):
    `integrable_sup'_abs_of_subgaussian_tail`, `integral_sup'_abs_le_of_subgaussian_tail`,
    `integral_sup'_abs_le_of_subgaussian_tail_of_two_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Polynomial $\ell_1$-Product Covering Condition and Compact Euclidean Subsets -/

section Covering

/-- Polynomial open-ball covering-number condition on the product $\mathbb{X} \times \mathbb{U}$
equipped with the $\ell_1$ product metric $d((x, u), (x', u')) = d_{\mathbb{X}}(x, x') +
d_{\mathbb{U}}(u, u')$: $K, L \ge 1$ and for every $\varepsilon > 0$ there is a finite open
$\varepsilon$-cover of cardinality at most $\max(1, (K / \varepsilon)^L)$. -/
def HasPolyCovering (X U : Type*) [PseudoMetricSpace X] [PseudoMetricSpace U] (K L : ℝ) : Prop :=
  1 ≤ K ∧ 1 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∃ S : Finset (X × U),
    (S.card : ℝ) ≤ max 1 ((K / ε) ^ L) ∧
    ∀ p : X × U, ∃ q ∈ S, dist p.1 q.1 + dist p.2 q.2 < ε

/-- Definitional expansion of `HasPolyCovering`. -/
lemma hasPolyCovering_def (X U : Type*) [PseudoMetricSpace X] [PseudoMetricSpace U] (K L : ℝ) :
    HasPolyCovering X U K L =
      (1 ≤ K ∧ 1 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∃ S : Finset (X × U),
        (S.card : ℝ) ≤ max 1 ((K / ε) ^ L) ∧
        ∀ p : X × U, ∃ q ∈ S, dist p.1 q.1 + dist p.2 q.2 < ε) := by rfl

/-- Characterization of `HasPolyCovering`. -/
@[simp] theorem hasPolyCovering_iff {X U : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U]
    {K L : ℝ} :
    HasPolyCovering X U K L ↔
      1 ≤ K ∧ 1 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∃ S : Finset (X × U),
        (S.card : ℝ) ≤ max 1 ((K / ε) ^ L) ∧
        ∀ p : X × U, ∃ q ∈ S, dist p.1 q.1 + dist p.2 q.2 < ε := by rfl

/-- Explicit covering-number scale parameter $K$ for compact Euclidean products of diameters
$D_1, D_2$. -/
def euclideanPolyCoverK (D1 D2 : ℝ) : ℝ := 1 + 9 * (max 0 D1 + max 0 D2)

/-- Definitional expansion of `euclideanPolyCoverK`. -/
lemma euclideanPolyCoverK_def (D1 D2 : ℝ) :
    euclideanPolyCoverK D1 D2 = 1 + 9 * (max 0 D1 + max 0 D2) := by rfl

/-- `euclideanPolyCoverK D1 D2` is always at least `1`. -/
theorem one_le_euclideanPolyCoverK (D1 D2 : ℝ) : 1 ≤ euclideanPolyCoverK D1 D2 := by
  rw [euclideanPolyCoverK_def]
  linarith [le_max_left (0 : ℝ) D1, le_max_left (0 : ℝ) D2]

/-- Explicit covering-number exponent $L$ for Euclidean products of dimensions $d_1, d_2$. -/
def euclideanPolyCoverL (d1 d2 : ℕ) : ℝ := max 1 ((d1 + d2 : ℕ) : ℝ)

/-- Definitional expansion of `euclideanPolyCoverL`. -/
lemma euclideanPolyCoverL_def (d1 d2 : ℕ) :
    euclideanPolyCoverL d1 d2 = max 1 ((d1 + d2 : ℕ) : ℝ) := by rfl

/-- `euclideanPolyCoverL d1 d2` is always at least `1`. -/
theorem one_le_euclideanPolyCoverL (d1 d2 : ℕ) : 1 ≤ euclideanPolyCoverL d1 d2 :=
  le_max_left 1 _

/-- Compact nonempty subsets of Euclidean spaces $\mathbb{R}^{d_1}$ and $\mathbb{R}^{d_2}$ satisfy
the polynomial $\ell_1$-product covering condition with explicit constants depending only on the
dimensions $d_1, d_2$ and diameters $\mathrm{diam}(S_1), \mathrm{diam}(S_2)$. -/
theorem hasPolyCovering_of_compact_euclidean {d1 d2 : ℕ}
    {S1 : Set (EuclideanSpace ℝ (Fin d1))} {S2 : Set (EuclideanSpace ℝ (Fin d2))}
    (hS1 : IsCompact S1) (hS1ne : S1.Nonempty) (hS2 : IsCompact S2) (hS2ne : S2.Nonempty) :
    HasPolyCovering S1 S2
      (euclideanPolyCoverK (Metric.diam S1) (Metric.diam S2))
      (euclideanPolyCoverL d1 d2) := by
  classical
  set D1 : ℝ := Metric.diam S1
  set D2 : ℝ := Metric.diam S2
  set K : ℝ := euclideanPolyCoverK D1 D2
  set L : ℝ := euclideanPolyCoverL d1 d2
  have hD1_nn : 0 ≤ D1 := Metric.diam_nonneg
  have hD2_nn : 0 ≤ D2 := Metric.diam_nonneg
  have hK_eq : K = 1 + 9 * (D1 + D2) := by
    rw [show K = euclideanPolyCoverK D1 D2 from rfl, euclideanPolyCoverK_def,
      max_eq_right hD1_nn, max_eq_right hD2_nn]
  refine (hasPolyCovering_iff).mpr
    ⟨one_le_euclideanPolyCoverK D1 D2, one_le_euclideanPolyCoverL d1 d2, fun ε hε ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS1ne
  obtain ⟨u₀, hu₀⟩ := hS2ne
  by_cases hbig : D1 + D2 < ε
  · refine ⟨{(⟨x₀, hx₀⟩, ⟨u₀, hu₀⟩)}, ?_, fun p ↦ ⟨(⟨x₀, hx₀⟩, ⟨u₀, hu₀⟩), by simp, ?_⟩⟩
    · simp only [Finset.card_singleton, Nat.cast_one, le_max_iff, le_refl, true_or]
    · exact (add_le_add (Metric.dist_le_diam_of_mem hS1.isBounded p.1.2 hx₀)
        (Metric.dist_le_diam_of_mem hS2.isBounded p.2.2 hu₀)).trans_lt hbig
  · push Not at hbig
    set δ : ℝ≥0 := Real.toNNReal (ε / 4)
    have hδ_pos : 0 < (δ : ℝ) := by rw [Real.coe_toNNReal _ (by positivity)]; positivity
    have hδ_ne : δ ≠ 0 := by exact_mod_cast hδ_pos.ne'
    have hS1_ball : S1 ⊆ Metric.closedBall x₀ (Real.toNNReal D1) := fun x hx ↦ by
      rw [Metric.mem_closedBall, Real.coe_toNNReal _ hD1_nn]
      exact Metric.dist_le_diam_of_mem hS1.isBounded hx hx₀
    have hS2_ball : S2 ⊆ Metric.closedBall u₀ (Real.toNNReal D2) := fun u hu ↦ by
      rw [Metric.mem_closedBall, Real.coe_toNNReal _ hD2_nn]
      exact Metric.dist_le_diam_of_mem hS2.isBounded hu hu₀
    obtain ⟨N1, hN1_sub, hN1_cov, hN1_card⟩ :=
      TauCeti.exists_finset_isCover_of_subset_closedBall hδ_ne hS1_ball
    obtain ⟨N2, hN2_sub, hN2_cov, hN2_card⟩ :=
      TauCeti.exists_finset_isCover_of_subset_closedBall hδ_ne hS2_ball
    let F1 : Finset S1 := N1.attach.image fun y ↦ ⟨y.1, hN1_sub y.2⟩
    let F2 : Finset S2 := N2.attach.image fun v ↦ ⟨v.1, hN2_sub v.2⟩
    refine ⟨F1 ×ˢ F2, ?_, fun p ↦ ?_⟩
    · have hratio_ge : 1 ≤ K / ε := by rw [one_le_div hε, hK_eq]; linarith
      have h1_le : 1 + 2 * (Real.toNNReal D1 : ℝ) / (δ : ℝ) ≤ K / ε := by
        rw [Real.coe_toNNReal _ hD1_nn, Real.coe_toNNReal _ (by positivity), hK_eq,
          show 1 + 2 * D1 / (ε / 4) = (ε + 8 * D1) / ε by field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      have h2_le : 1 + 2 * (Real.toNNReal D2 : ℝ) / (δ : ℝ) ≤ K / ε := by
        rw [Real.coe_toNNReal _ hD2_nn, Real.coe_toNNReal _ (by positivity), hK_eq,
          show 1 + 2 * D2 / (ε / 4) = (ε + 8 * D2) / ε by field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
      rw [finrank_euclideanSpace_fin] at hN1_card hN2_card
      have hN1_le : (F1.card : ℝ) ≤ (K / ε) ^ d1 :=
        (Nat.cast_le.mpr (by simpa [F1] using Finset.card_image_le (s := N1.attach))).trans
          (hN1_card.trans (pow_le_pow_left₀ (by positivity) h1_le d1))
      have hN2_le : (F2.card : ℝ) ≤ (K / ε) ^ d2 :=
        (Nat.cast_le.mpr (by simpa [F2] using Finset.card_image_le (s := N2.attach))).trans
          (hN2_card.trans (pow_le_pow_left₀ (by positivity) h2_le d2))
      have hprod_le : ((F1 ×ˢ F2).card : ℝ) ≤ (K / ε) ^ (d1 + d2) := by
        rw [Finset.card_product, Nat.cast_mul, pow_add]
        exact mul_le_mul hN1_le hN2_le (Nat.cast_nonneg _) (by positivity)
      have hpow_le : (K / ε) ^ (d1 + d2) ≤ (K / ε) ^ L := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hratio_ge (le_max_right 1 _)
      exact (hprod_le.trans hpow_le).trans (le_max_right 1 _)
    · obtain ⟨y, hyN1, hxy⟩ := Set.mem_iUnion₂.mp (hN1_cov.subset_iUnion_closedBall p.1.2)
      obtain ⟨v, hvN2, huv⟩ := Set.mem_iUnion₂.mp (hN2_cov.subset_iUnion_closedBall p.2.2)
      refine ⟨(⟨y, hN1_sub hyN1⟩, ⟨v, hN2_sub hvN2⟩), Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨⟨y, Finset.mem_coe.mp hyN1⟩, Finset.mem_attach _ _, rfl⟩,
         Finset.mem_image.mpr ⟨⟨v, Finset.mem_coe.mp hvN2⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
      have h1 : dist p.1.1 y ≤ ε / 4 := by
        simpa [Metric.mem_closedBall, δ, Real.coe_toNNReal _ (by positivity : 0 ≤ ε / 4)] using hxy
      have h2 : dist p.2.1 v ≤ ε / 4 := by
        simpa [Metric.mem_closedBall, δ, Real.coe_toNNReal _ (by positivity : 0 ≤ ε / 4)] using huv
      exact (add_le_add h1 h2).trans_lt (by linarith)

end Covering

/-! ### 2. Uniform Empirical Process Expectation Bound -/

section EmpiricalProcessBound

/-- Explicit universal constant in the uniform empirical process expectation bound, depending only
on the polynomial covering-number parameters $K$ and $L$. -/
def empiricalProcConst (K L : ℝ) : ℝ := 96 * K * (Real.sqrt (Real.log 4) + Real.sqrt L)

/-- Definitional expansion of `empiricalProcConst`. -/
lemma empiricalProcConst_def (K L : ℝ) :
    empiricalProcConst K L = 96 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) := by rfl

/-- Positivity of `empiricalProcConst K L` for $K, L \ge 1$. -/
theorem empiricalProcConst_pos {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    0 < empiricalProcConst K L := by
  rw [empiricalProcConst_def]
  have h1 : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 ≤ Real.sqrt (Real.log 4) := Real.sqrt_nonneg _
  have h3 : 0 < Real.sqrt (Real.log 4) + Real.sqrt L := by linarith
  have hK_pos : 0 < K := by linarith
  positivity

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp <| by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith

private lemma ae_lip_pi {X U W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U]
    [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {M : ℝ} {g : X × U → W → ℝ}
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U, |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ), ∀ i : Fin (n + 1), ∀ p q : X × U,
      |g p (x i) - g q (x i)| ≤ M * (dist p.1 q.1 + dist p.2 q.2) := by
  rw [ae_all_iff]
  exact fun i ↦
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).quasiMeasurePreserving.ae hg_lip

private lemma exists_countable_l1_dense {X U : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U]
    [Nonempty X] [Nonempty U] {K L : ℝ} (hcov : HasPolyCovering X U K L) :
    ∃ D : Set (X × U), D.Countable ∧ D.Nonempty ∧
      ∀ p : X × U, ∀ δ : ℝ, 0 < δ → ∃ q ∈ D, dist p.1 q.1 + dist p.2 q.2 < δ := by
  obtain ⟨_, _, hcover⟩ := (hasPolyCovering_iff).mp hcov
  choose S _ hScov using fun k : ℕ ↦ hcover (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨⋃ k : ℕ, (S k : Set (X × U)), Set.countable_iUnion fun k ↦ (S k).finite_toSet.countable,
    ?_, fun p δ hδ ↦ ?_⟩
  · obtain ⟨p₀⟩ := ‹Nonempty X›; obtain ⟨u₀⟩ := ‹Nonempty U›
    obtain ⟨q, hq, _⟩ := hScov 0 (p₀, u₀)
    exact ⟨q, Set.mem_iUnion.mpr ⟨0, hq⟩⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, hq, hdist⟩ := hScov k p
    exact ⟨q, Set.mem_iUnion.mpr ⟨k, hq⟩, hdist.trans hk⟩

private lemma tendsto_sup'_range_bdd {a : ℕ → ℝ} (hbdd : BddAbove (Set.range a)) :
    Tendsto (fun m : ℕ ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one a)
      atTop (𝓝 (sSup (Set.range a))) := by
  let s : ℕ → ℝ := fun m ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one a
  have hs_mono : Monotone s := fun _ _ hle ↦ Finset.sup'_le _ _ fun k hk ↦
    Finset.le_sup' a (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.add_le_add_right hle 1)))
  have hs_bdd : BddAbove (Set.range s) := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun _ ⟨m, hm⟩ ↦ hm ▸ Finset.sup'_le _ _ fun k _ ↦ hC ⟨k, rfl⟩⟩
  have hciSup : ⨆ m : ℕ, s m = sSup (Set.range a) := le_antisymm
    (ciSup_le fun _ ↦ Finset.sup'_le _ _ fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩)
    (csSup_le (Set.range_nonempty a) fun _ ⟨k, hk⟩ ↦
      hk ▸ (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (le_ciSup hs_bdd k))
  exact hciSup ▸ tendsto_atTop_ciSup hs_mono hs_bdd

private lemma empiricalL2Dist_le_of_lip {W : Type*} {n : ℕ} {x : Fin (n + 1) → W}
    {f g : W → ℝ} {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ i : Fin (n + 1), |f (x i) - g (x i)| ≤ C) :
    empiricalL2Dist x f g ≤ C := by
  rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsum : (∑ i : Fin (n + 1), (f (x i) - g (x i)) ^ 2) ≤ ((n + 1 : ℕ) : ℝ) * C ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ (sq_abs (f (x i) - g (x i))).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hlip i) 2)).trans_eq (by simp)
  have havg : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (f (x i) - g (x i)) ^ 2 ≤ C ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' (C ^ 2))
  exact (Real.sqrt_le_sqrt havg).trans_eq (Real.sqrt_sq hC)

private lemma integrableOn_and_integral_sqrt_log_max_div {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    IntegrableOn (fun ε : ℝ ↦ Real.sqrt (Real.log (max 1 (R / ε)))) (Set.Ioc 0 (2 * B)) ∧
    ∫ ε in Set.Ioc 0 (2 * B), Real.sqrt (Real.log (max 1 (R / ε))) ≤ 2 * R := by
  set M₀ : ℝ := min (2 * B) R
  have hM₀_nn : 0 ≤ M₀ := le_min (by linarith) hR.le
  have hR_int : IntegrableOn (fun ε : ℝ ↦ Real.sqrt R * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul (Real.sqrt R)
  have hM₀_int : IntegrableOn (fun ε : ℝ ↦ Real.sqrt R * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 M₀) :=
    hR_int.mono_set (Set.Ioc_subset_Ioc_right (min_le_right _ _))
  have hlog_zero : ∀ ε ∈ Set.Ioc M₀ (2 * B), Real.sqrt (Real.log (max 1 (R / ε))) = 0 := by
    intro ε hε
    have hRlt : R < ε := by
      rcases le_total (2 * B) R with hle | hle
      · have hEq : M₀ = 2 * B := min_eq_left hle; linarith [hε.1, hε.2]
      · have hEq : M₀ = R := min_eq_right hle; linarith [hε.1]
    rw [max_eq_left ((div_le_one (hR.trans hRlt)).mpr hRlt.le), Real.log_one, Real.sqrt_zero]
  have hmeas : AEStronglyMeasurable (fun ε : ℝ ↦ Real.sqrt (Real.log (max 1 (R / ε))))
      (volume.restrict (Set.Ioc 0 (2 * B))) :=
    (Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (measurable_const.max (measurable_const.div measurable_id)))).aestronglyMeasurable
  have hpt_le : ∀ ε ∈ Set.Ioc 0 M₀,
      Real.sqrt (Real.log (max 1 (R / ε))) ≤ Real.sqrt R * ε ^ (-(1 / 2 : ℝ)) := fun ε hε ↦ by
    have hε_pos : 0 < ε := hε.1
    rw [max_eq_right ((one_le_div hε_pos).mpr (hε.2.trans (min_le_right _ _)))]
    calc Real.sqrt (Real.log (R / ε))
      _ ≤ Real.sqrt (R / ε) := Real.sqrt_le_sqrt
          ((Real.log_le_sub_one_of_pos (div_pos hR hε_pos)).trans (by linarith))
      _ = Real.sqrt R * ε ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div hR.le, Real.rpow_neg hε_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h1 : IntegrableOn (fun ε : ℝ ↦ Real.sqrt (Real.log (max 1 (R / ε)))) (Set.Ioc 0 M₀) := by
    refine hM₀_int.mono' (hmeas.mono_set (Set.Ioc_subset_Ioc_right (min_le_left _ _))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hpt_le ε hε)
  have h2 : IntegrableOn (fun ε : ℝ ↦ Real.sqrt (Real.log (max 1 (R / ε)))) (Set.Ioc M₀ (2 * B)) :=
    (integrableOn_zero (μ := volume) (s := Set.Ioc M₀ (2 * B))).congr_fun
      (fun ε hε ↦ (hlog_zero ε hε).symm) measurableSet_Ioc
  have hsplit : Set.Ioc 0 (2 * B) = Set.Ioc 0 M₀ ∪ Set.Ioc M₀ (2 * B) :=
    (Set.Ioc_union_Ioc_eq_Ioc hM₀_nn (min_le_left _ _)).symm
  have hdisj : Disjoint (Set.Ioc 0 M₀) (Set.Ioc M₀ (2 * B)) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge ha.2 hb.1
  refine ⟨hsplit ▸ h1.union h2, ?_⟩
  have heval_R : ∫ ε in Set.Ioc 0 R, Real.sqrt R * ε ^ (-(1 / 2 : ℝ)) = 2 * R := by
    rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
    rw [← Real.sqrt_eq_rpow, div_eq_mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
    calc Real.sqrt R * (Real.sqrt R * 2) = 2 * (Real.sqrt R * Real.sqrt R) := by ring
      _ = 2 * R := by rw [Real.mul_self_sqrt hR.le]
  calc ∫ ε in Set.Ioc 0 (2 * B), Real.sqrt (Real.log (max 1 (R / ε)))
    _ = (∫ ε in Set.Ioc 0 M₀, Real.sqrt (Real.log (max 1 (R / ε)))) +
          ∫ ε in Set.Ioc M₀ (2 * B), Real.sqrt (Real.log (max 1 (R / ε))) := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioc h1 h2]
    _ = ∫ ε in Set.Ioc 0 M₀, Real.sqrt (Real.log (max 1 (R / ε))) := by
        rw [setIntegral_eq_zero_of_forall_eq_zero hlog_zero, add_zero]
    _ ≤ ∫ ε in Set.Ioc 0 M₀, Real.sqrt R * ε ^ (-(1 / 2 : ℝ)) :=
        setIntegral_mono_on h1 hM₀_int measurableSet_Ioc hpt_le
    _ ≤ ∫ ε in Set.Ioc 0 R, Real.sqrt R * ε ^ (-(1 / 2 : ℝ)) := by
        refine setIntegral_mono_set hR_int ?_
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _)
    _ = 2 * R := heval_R

private lemma absDudleyEntropyIntegral_finset_le {X U W : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace U] [DecidableEq (W → ℝ)] {K L B M : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hcov : HasPolyCovering X U K L)
    {g : X × U → W → ℝ} {n : ℕ} {x : Fin (n + 1) → W}
    (hx_lip : ∀ i : Fin (n + 1), ∀ p q : X × U,
      |g p (x i) - g q (x i)| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    (F : Finset (X × U)) :
    absDudleyEntropyIntegral (2 * B)
      (toEmpiricalL2 x '' ((insert (0 : W → ℝ) (F.image g) : Finset (W → ℝ)) : Set (W → ℝ))) ≤
      4 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) * (B + M) := by
  classical
  obtain ⟨hK1, hL1, hcover⟩ := (hasPolyCovering_iff).mp hcov
  let ℱ₀ : Finset (W → ℝ) := insert (0 : W → ℝ) (F.image g)
  let A : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (ℱ₀ : Set (W → ℝ))
  have hA_fin : A.Finite := ℱ₀.finite_toSet.image _
  have hA_ne : A.Nonempty :=
    ⟨toEmpiricalL2 x 0, 0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩
  set R : ℝ := 2 * K * M
  have hR_pos : 0 < R := by positivity
  have hpt : ∀ ε ∈ Set.Ioc 0 (2 * B),
      Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))) ≤
        Real.sqrt (Real.log 4) + Real.sqrt L * Real.sqrt (Real.log (max 1 (R / ε))) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    obtain ⟨S, hS_card, hS_cov⟩ := hcover (ε / (2 * M)) (by positivity)
    let Cext : Finset (EmpiricalL2 x) :=
      insert (toEmpiricalL2 x 0) (S.image fun q ↦ toEmpiricalL2 x (g q))
    have hCext_cov : Metric.IsCover (Real.toNNReal (ε / 2)) A (Cext : Set (EmpiricalL2 x)) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro u hu
      obtain ⟨f, hf, rfl⟩ := hu
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hfg
      · exact Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x 0,
          Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          by rw [Metric.mem_closedBall, dist_self]; exact NNReal.coe_nonneg _⟩
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hfg
        obtain ⟨q, hqS, hpq⟩ := hS_cov p
        refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x (g q),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem (fun q' ↦ toEmpiricalL2 x (g q')) hqS)), ?_⟩
        rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ (by positivity)]
        refine (empiricalL2Dist_le_of_lip (by positivity) fun i ↦ hx_lip i p q).trans ?_
        have hlt : M * (dist p.1 q.1 + dist p.2 q.2) < M * (ε / (2 * M)) :=
          mul_lt_mul_of_pos_left hpq hM
        have hEq : M * (ε / (2 * M)) = ε / 2 := by field_simp
        linarith
    have htwo : 2 * Real.toNNReal (ε / 2) = Real.toNNReal ε := NNReal.coe_injective <| by
      push_cast; rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hε_pos.le]; ring
    have hcov_le_encard : Metric.coveringNumber (Real.toNNReal ε) A ≤ (Cext.card : ℕ∞) := by
      calc Metric.coveringNumber (Real.toNNReal ε) A
        _ = Metric.coveringNumber (2 * Real.toNNReal (ε / 2)) A := by rw [htwo]
        _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) A :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber _ A
        _ ≤ (Cext : Set (EmpiricalL2 x)).encard := hCext_cov.externalCoveringNumber_le_encard
        _ = (Cext.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard Cext
    have htoNat_le : ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) ≤
        2 * max 1 ((R / ε) ^ L) := by
      have htop : Metric.coveringNumber (Real.toNNReal ε) A ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top Cext.card) hcov_le_encard
      have hnat : (Metric.coveringNumber (Real.toNNReal ε) A).toNat ≤ Cext.card :=
        ENat.natCast_le_natCast.mp ((ENat.natCast_toNat htop).trans_le hcov_le_encard)
      have hCext_card : (Cext.card : ℝ) ≤ 1 + (S.card : ℝ) := by
        have h1 : Cext.card ≤ (S.image fun q ↦ toEmpiricalL2 x (g q)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (S.image fun q ↦ toEmpiricalL2 x (g q)).card ≤ S.card := Finset.card_image_le
        exact_mod_cast (show Cext.card ≤ 1 + S.card by omega)
      rw [show K / (ε / (2 * M)) = R / ε by simp only [R]; field_simp] at hS_card
      calc ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)
        _ ≤ (Cext.card : ℝ) := Nat.cast_le.mpr hnat
        _ ≤ 1 + (S.card : ℝ) := hCext_card
        _ ≤ 1 + max 1 ((R / ε) ^ L) := by linarith
        _ ≤ 2 * max 1 ((R / ε) ^ L) := by linarith [le_max_left (1 : ℝ) ((R / ε) ^ L)]
    have hcov_pos : 0 < ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) := by
      have hpos : 0 < Metric.coveringNumber (Real.toNNReal ε) A :=
        Metric.coveringNumber_pos_iff.mpr hA_ne
      have htop : Metric.coveringNumber (Real.toNNReal ε) A ≠ ⊤ :=
        ((Metric.coveringNumber_le_encard_self A).trans_lt (Set.encard_lt_top_iff.mpr hA_fin)).ne
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
        hpos.ne' ((ENat.natCast_toNat htop).symm.trans (by simp [h0])))
    have hlog_max : Real.log (max 1 ((R / ε) ^ L)) = L * Real.log (max 1 (R / ε)) := by
      rcases le_or_gt (R / ε) 1 with hle | hgt
      · rw [max_eq_left (Real.rpow_le_one (div_nonneg hR_pos.le hε_pos.le) hle (by linarith)),
          max_eq_left hle, Real.log_one, mul_zero]
      · rw [max_eq_right (Real.one_le_rpow hgt.le (by linarith)), max_eq_right hgt.le,
          Real.log_rpow (div_pos hR_pos hε_pos)]
    have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
        Real.log 4 + L * Real.log (max 1 (R / ε)) := by
      calc Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))
        _ ≤ Real.log (4 * max 1 ((R / ε) ^ L)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 4 + Real.log (max 1 ((R / ε) ^ L)) :=
            Real.log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
        _ = Real.log 4 + L * Real.log (max 1 (R / ε)) := by rw [hlog_max]
    calc Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)))
      _ ≤ Real.sqrt (Real.log 4 + L * Real.log (max 1 (R / ε))) := Real.sqrt_le_sqrt hlog_le
      _ ≤ Real.sqrt (Real.log 4) + Real.sqrt (L * Real.log (max 1 (R / ε))) :=
          sqrt_add_le_sqrt_add_sqrt (Real.log_nonneg (by norm_num))
            (mul_nonneg (by linarith) (Real.log_nonneg (le_max_left 1 _)))
      _ = Real.sqrt (Real.log 4) + Real.sqrt L * Real.sqrt (Real.log (max 1 (R / ε))) := by
          rw [Real.sqrt_mul (by linarith)]
  obtain ⟨hint_log, hbd_log⟩ := integrableOn_and_integral_sqrt_log_max_div hB hR_pos
  have hint_lhs := integrableOn_absDudleyEntropyIntegrand_of_finite hA_fin (2 * B)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.sqrt (Real.log 4)) (Set.Ioc 0 (2 * B)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [absDudleyEntropyIntegral_def]
  calc ∫ ε in Set.Ioc 0 (2 * B),
          Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)))
    _ ≤ ∫ ε in Set.Ioc 0 (2 * B),
          (Real.sqrt (Real.log 4) + Real.sqrt L * Real.sqrt (Real.log (max 1 (R / ε)))) :=
        setIntegral_mono_on hint_lhs (hint_const.add (hint_log.const_mul _)) measurableSet_Ioc hpt
    _ = (∫ _ in Set.Ioc 0 (2 * B), Real.sqrt (Real.log 4)) +
          Real.sqrt L * ∫ ε in Set.Ioc 0 (2 * B), Real.sqrt (Real.log (max 1 (R / ε))) := by
        rw [integral_add hint_const (hint_log.const_mul _), integral_const_mul]
    _ ≤ 2 * B * Real.sqrt (Real.log 4) + Real.sqrt L * (2 * R) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_zero, smul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbd_log (Real.sqrt_nonneg _))
    _ ≤ 4 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) * (B + M) := by
        have ha : 0 ≤ Real.sqrt (Real.log 4) := Real.sqrt_nonneg _
        have hb : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
        simp only [R]
        nlinarith [mul_nonneg (show 0 ≤ 4 * K - 2 by linarith) (mul_nonneg hB.le ha),
          mul_nonneg (show 0 ≤ K by linarith) (mul_nonneg hB.le hb),
          mul_nonneg (show 0 ≤ K by linarith) (mul_nonneg hM.le ha)]

private lemma integral_empiricalSupDiscrepancy_finset_bound {X U W : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace U] [MeasurableSpace W]
    {μ : Measure W} [IsProbabilityMeasure μ] {B M K L : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hcov : HasPolyCovering X U K L)
    {g : X × U → W → ℝ} (hg_meas : ∀ p, Measurable (g p)) (hg_bdd : ∀ p w, |g p w| ≤ B)
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U,
      |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    (n : ℕ) (F : Finset (X × U)) :
    ∫ x : Fin (n + 1) → W, empiricalSupDiscrepancy μ (g '' (F : Set (X × U))) x
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) ≤
      empiricalProcConst K L * (B + M) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  classical
  let μpi : Measure (Fin (n + 1) → W) := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let ℱ₀ : Finset (W → ℝ) := insert (0 : W → ℝ) (F.image g)
  have h0 : (0 : W → ℝ) ∈ ℱ₀ := Finset.mem_insert_self _ _
  have hm0 : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hfg
    · exact measurable_const
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hfg; exact hg_meas p
  have hbdd0 : ∀ f ∈ ℱ₀, ∀ w, |f w| ≤ B := fun f hf w ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hfg
    · simpa using hB.le
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hfg; exact hg_bdd p w
  have hi0 : ∀ f ∈ ℱ₀, Integrable f μ := fun f hf ↦
    Integrable.of_bound (hm0 f hf).aestronglyMeasurable B
      (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hbdd0 f hf w))
  have hsub : g '' (F : Set (X × U)) ⊆ (ℱ₀ : Set (W → ℝ)) := by
    rw [← Finset.coe_image]; exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
  have hint_F : Integrable (empiricalSupDiscrepancy μ (g '' (F : Set (X × U)))) μpi :=
    integrable_empiricalSupDiscrepancy_of_bdd μ (F.finite_toSet.image g).countable
      (fun _ ⟨p, _, hp⟩ ↦ hp ▸ hg_meas p) hB.le (fun _ ⟨p, _, hp⟩ w ↦ hp ▸ hg_bdd p w)
  have hmono : ∫ x, empiricalSupDiscrepancy μ (g '' (F : Set (X × U))) x ∂μpi ≤
      ∫ x, empiricalSupDiscrepancy μ (ℱ₀ : Set (W → ℝ)) x ∂μpi :=
    integral_mono hint_F (integrable_empiricalSupDiscrepancy_finset μ hm0 hi0) fun x ↦
      empiricalSupDiscrepancy_mono hsub
        (bddAbove_empiricalSupDiscrepancy_of_osc μ hi0 (B := 2 * B)
          (fun f hf a b ↦ by linarith [abs_sub (f a) (f b), hbdd0 f hf a, hbdd0 f hf b]) x)
  have hsym := integral_empiricalSupDiscrepancy_finset_le (κ := Fin (n + 1)) μ ⟨0, h0⟩ hm0 hi0
  have hrad_le : absPopulationRademacherComplexity (Fin (n + 1)) μ (ℱ₀ : Set (W → ℝ)) ≤
      (12 / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        (4 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) * (B + M)) := by
    rw [absPopulationRademacherComplexity_def]
    calc ∫ x, absEmpiricalRademacherComplexity (ℱ₀ : Set (W → ℝ)) x ∂μpi
      _ ≤ ∫ _x : Fin (n + 1) → W, (12 / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (4 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) * (B + M)) ∂μpi := by
          refine integral_mono_ae
            (integrable_absEmpiricalRademacherComplexity_finset μ hm0 hi0) (integrable_const _) ?_
          filter_upwards [ae_lip_pi hg_lip n] with x hx
          have hdiam : ∀ f₁ ∈ ℱ₀, ∀ f₂ ∈ ℱ₀, empiricalL2Dist x f₁ f₂ ≤ 2 * B :=
            fun f₁ hf₁ f₂ hf₂ ↦ empiricalL2Dist_le_of_lip (by linarith) fun i ↦ by
              linarith [abs_sub (f₁ (x i)) (f₂ (x i)), hbdd0 f₁ hf₁ (x i), hbdd0 f₂ hf₂ (x i)]
          have hdud := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral
            x h0 (by linarith) hdiam
          rw [Fintype.card_fin] at hdud
          exact hdud.trans (mul_le_mul_of_nonneg_left
            (absDudleyEntropyIntegral_finset_le hB hM hcov hx F) (by positivity))
      _ = (12 / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (4 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) * (B + M)) := by
          rw [integral_const, probReal_univ, one_smul]
  calc ∫ x, empiricalSupDiscrepancy μ (g '' (F : Set (X × U))) x ∂μpi
    _ ≤ ∫ x, empiricalSupDiscrepancy μ (ℱ₀ : Set (W → ℝ)) x ∂μpi := hmono
    _ ≤ 2 * absPopulationRademacherComplexity (Fin (n + 1)) μ (ℱ₀ : Set (W → ℝ)) := hsym
    _ ≤ 2 * ((12 / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          (4 * K * (Real.sqrt (Real.log 4) + Real.sqrt L) * (B + M))) :=
        mul_le_mul_of_nonneg_left hrad_le zero_le_two
    _ = empiricalProcConst K L * (B + M) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [empiricalProcConst_def]; ring

private lemma sSup_range_eq_empiricalSupDiscrepancy_dense {X U W : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace U] [Nonempty X] [Nonempty U]
    [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {B M : ℝ}
    (hM : 0 < M) {g : X × U → W → ℝ}
    (hg_meas : ∀ p, Measurable (g p)) (hg_bdd : ∀ p w, |g p w| ≤ B)
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U,
      |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    {D : Set (X × U)} (hD_ne : D.Nonempty)
    (hD_dense : ∀ p : X × U, ∀ δ : ℝ, 0 < δ → ∃ q ∈ D, dist p.1 q.1 + dist p.2 q.2 < δ)
    {n : ℕ} {x : Fin (n + 1) → W}
    (hx_lip : ∀ i : Fin (n + 1), ∀ p q : X × U,
      |g p (x i) - g q (x i)| ≤ M * (dist p.1 q.1 + dist p.2 q.2)) :
    sSup (Set.range fun p : X × U ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g p (x i)) - ∫ w, g p w ∂μ|) =
      empiricalSupDiscrepancy μ (g '' D) x := by
  let Φ : X × U → ℝ := fun p ↦ |empiricalExpectation x (g p) - ∫ w, g p w ∂μ|
  have hΦ_eq : (fun p : X × U ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g p (x i)) - ∫ w, g p w ∂μ|) = Φ := by
    ext p; simp [Φ, empiricalExpectation_def]
  rw [hΦ_eq, empiricalSupDiscrepancy_def, ← Set.image_comp]
  change sSup (Set.range Φ) = sSup (Φ '' D)
  have hint_g : ∀ p, Integrable (g p) μ := fun p ↦
    Integrable.of_bound (hg_meas p).aestronglyMeasurable B
      (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hg_bdd p w))
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hΦ_bdd : ∀ p, Φ p ≤ 2 * B := fun p ↦
    abs_empiricalExpectation_sub_integral_le_of_osc μ (hint_g p)
      (fun a b ↦ by linarith [abs_sub (g p a) (g p b), hg_bdd p a, hg_bdd p b]) x
  have hΦ_lip : ∀ p q : X × U, |Φ p - Φ q| ≤ 2 * M * (dist p.1 q.1 + dist p.2 q.2) := fun p q ↦ by
    have h1 : |empiricalExpectation x (g p) - empiricalExpectation x (g q)| ≤
        M * (dist p.1 q.1 + dist p.2 q.2) := by
      rw [← empiricalExpectation_sub, empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      calc ((n + 1 : ℕ) : ℝ)⁻¹ * |∑ i : Fin (n + 1), (g p (x i) - g q (x i))|
        _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |g p (x i) - g q (x i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
        _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (n + 1), M * (dist p.1 q.1 + dist p.2 q.2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hx_lip i p q)
              (inv_nonneg.mpr hpos.le)
        _ = M * (dist p.1 q.1 + dist p.2 q.2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hpos.ne']
    have h2 : |∫ w, g p w ∂μ - ∫ w, g q w ∂μ| ≤ M * (dist p.1 q.1 + dist p.2 q.2) := by
      rw [← integral_sub (hint_g p) (hint_g q)]
      calc |∫ w, (g p w - g q w) ∂μ|
        _ ≤ ∫ w, |g p w - g q w| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _w, M * (dist p.1 q.1 + dist p.2 q.2) ∂μ :=
            integral_mono_ae ((hint_g p).sub (hint_g q)).abs (integrable_const _)
              (hg_lip.mono fun w hw ↦ hw p q)
        _ = M * (dist p.1 q.1 + dist p.2 q.2) := by rw [integral_const, probReal_univ, one_smul]
    have h3 : |Φ p - Φ q| ≤ |(empiricalExpectation x (g p) - empiricalExpectation x (g q)) -
        (∫ w, g p w ∂μ - ∫ w, g q w ∂μ)| := by
      simpa only [sub_sub_sub_comm] using abs_abs_sub_abs_le_abs_sub
        (empiricalExpectation x (g p) - ∫ w, g p w ∂μ)
        (empiricalExpectation x (g q) - ∫ w, g q w ∂μ)
    linarith [abs_sub (empiricalExpectation x (g p) - empiricalExpectation x (g q))
      (∫ w, g p w ∂μ - ∫ w, g q w ∂μ)]
  have hbdd_range : BddAbove (Set.range Φ) := ⟨2 * B, fun _ ⟨p, hp⟩ ↦ hp ▸ hΦ_bdd p⟩
  have hbdd_D : BddAbove (Φ '' D) := hbdd_range.mono (Set.image_subset_range Φ D)
  refine le_antisymm ?_ (csSup_le_csSup hbdd_range (hD_ne.image Φ) (Set.image_subset_range Φ D))
  refine csSup_le (Set.range_nonempty Φ) fun _ ⟨p, hp⟩ ↦ hp ▸ le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨q, hqD, hpq⟩ := hD_dense p (η / (2 * M)) (by positivity)
  have hlip_lt : |Φ p - Φ q| < η := (hΦ_lip p q).trans_lt
    ((mul_lt_mul_of_pos_left hpq (by positivity)).trans_eq (by field_simp))
  linarith [le_abs_self (Φ p - Φ q), le_csSup hbdd_D (Set.mem_image_of_mem Φ hqD)]

/-- Product-measure integrability of the uniform empirical discrepancy over $\mathbb{X} \times
\mathbb{U}$ under the polynomial covering-number and almost-sure Lipschitz hypotheses. -/
theorem integrable_sSup_empirical_discrepancy_pi
    {X U W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U] [Nonempty X] [Nonempty U]
    [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    {B M K L : ℝ} (hB : 0 < B) (hM : 0 < M) (hcov : HasPolyCovering X U K L)
    {g : X × U → W → ℝ} (hg_meas : ∀ p, Measurable (g p)) (hg_bdd : ∀ p w, |g p w| ≤ B)
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U,
      |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    (n : ℕ) :
    Integrable (fun x : Fin (n + 1) → W ↦ sSup (Set.range fun p : X × U ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g p (x i)) - ∫ w, g p w ∂μ|))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  obtain ⟨D, hD_count, hD_ne, hD_dense⟩ := exists_countable_l1_dense hcov
  have hint_dense := integrable_empiricalSupDiscrepancy_of_bdd (κ := Fin (n + 1)) μ
    (hD_count.image g) (fun _ ⟨p, _, hp⟩ ↦ hp ▸ hg_meas p) hB.le
    (fun _ ⟨p, _, hp⟩ w ↦ hp ▸ hg_bdd p w)
  refine hint_dense.congr ?_
  filter_upwards [ae_lip_pi hg_lip n] with x hx
  exact (sSup_range_eq_empiricalSupDiscrepancy_dense hM hg_meas hg_bdd hg_lip
    hD_ne hD_dense hx).symm

/-- Product-measure uniform expectation bound for empirical averages of uniformly bounded,
almost-surely Lipschitz functions on a product metric space with polynomial $\ell_1$ covering
numbers. -/
theorem integral_sSup_empirical_discrepancy_pi_le
    {X U W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U] [Nonempty X] [Nonempty U]
    [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    {B M K L : ℝ} (hB : 0 < B) (hM : 0 < M) (hcov : HasPolyCovering X U K L)
    {g : X × U → W → ℝ} (hg_meas : ∀ p, Measurable (g p)) (hg_bdd : ∀ p w, |g p w| ≤ B)
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U,
      |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    (n : ℕ) :
    ∫ x : Fin (n + 1) → W, sSup (Set.range fun p : X × U ↦
        |((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g p (x i)) - ∫ w, g p w ∂μ|)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) ≤
      empiricalProcConst K L * (B + M) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨D, hD_count, hD_ne, hD_dense⟩ := exists_countable_l1_dense hcov
  let μpi : Measure (Fin (n + 1) → W) := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  rw [integral_congr_ae ((ae_lip_pi hg_lip n).mono fun x hx ↦
    sSup_range_eq_empiricalSupDiscrepancy_dense hM hg_meas hg_bdd hg_lip hD_ne hD_dense hx)]
  obtain ⟨e, rfl⟩ := hD_count.exists_eq_range hD_ne
  let F : ℕ → Finset (X × U) := fun m ↦ (Finset.range (m + 1)).image e
  have hint_g : ∀ p, Integrable (g p) μ := fun p ↦
    Integrable.of_bound (hg_meas p).aestronglyMeasurable B
      (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hg_bdd p w))
  have hosc : ∀ p, ∀ a b : W, |g p a - g p b| ≤ 2 * B := fun p a b ↦ by
    linarith [abs_sub (g p a) (g p b), hg_bdd p a, hg_bdd p b]
  have htend : Tendsto (fun m : ℕ ↦
      ∫ x : Fin (n + 1) → W, empiricalSupDiscrepancy μ (g '' (F m : Set (X × U))) x ∂μpi)
      atTop (𝓝 (∫ x : Fin (n + 1) → W, empiricalSupDiscrepancy μ (g '' Set.range e) x ∂μpi)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
      (fun m ↦ (measurable_empiricalSupDiscrepancy μ ((F m).finite_toSet.image g).countable
        (fun _ ⟨p, _, hp⟩ ↦ hp ▸ hg_meas p)).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg _ _ _)]
      exact empiricalSupDiscrepancy_le_of_osc μ (B := 2 * B)
        (fun f hf ↦ by rcases hf with ⟨p, _, rfl⟩; exact hint_g p)
        (by linarith) (fun f hf a b ↦ by rcases hf with ⟨p, _, rfl⟩; exact hosc p a b) x
    · have hFm_eq : ∀ m : ℕ, empiricalSupDiscrepancy μ (g '' (F m : Set (X × U))) x =
          (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ |empiricalExpectation x (g (e k)) - ∫ w, g (e k) w ∂μ|) := fun m ↦ by
        rw [← Finset.coe_image, empiricalSupDiscrepancy_coe_finset_eq_sup' μ
            ((Finset.nonempty_range_add_one.image e).image g), Finset.sup'_image, Finset.sup'_image]
        rfl
      simp_rw [hFm_eq]
      rw [empiricalSupDiscrepancy_def, ← Set.image_comp, ← Set.range_comp]
      exact tendsto_sup'_range_bdd ⟨2 * B, fun _ ⟨k, hk⟩ ↦ hk ▸
        abs_empiricalExpectation_sub_integral_le_of_osc μ (hint_g (e k)) (hosc (e k)) x⟩
  exact le_of_tendsto htend (Eventually.of_forall fun m ↦
    integral_empiricalSupDiscrepancy_finset_bound hB hM hcov hg_meas hg_bdd hg_lip n (F m))

/-- Uniform empirical process concentration bound: for i.i.d. observations $(W_i)_{i \ge 0}$ with
law $\mu$ and a uniformly bounded, almost-surely Lipschitz family $g : \mathbb{X} \times \mathbb{U}
\to \mathbb{W} \to [-B, B]$ on a metric product satisfying `HasPolyCovering X U K L`, the uniform
empirical discrepancy over $\mathbb{X} \times \mathbb{U}$ is integrable and its expectation is
bounded by `empiricalProcConst K L * (B + M) * n ^ (-(1/2))` for all $n \ge 1$. -/
theorem lemma_empirical_proc
    {X U W Ω : Type*} [PseudoMetricSpace X] [PseudoMetricSpace U] [Nonempty X] [Nonempty U]
    [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    [MeasurableSpace Ω] {P : Measure Ω}
    {Wseq : ℕ → Ω → W} (hW_meas : ∀ i, Measurable (Wseq i))
    (hIndep : iIndepFun Wseq P) (hDist : ∀ i, P.map (Wseq i) = μ)
    {B M K L : ℝ} (hB : 0 < B) (hM : 0 < M) (hcov : HasPolyCovering X U K L)
    {g : X × U → W → ℝ} (hg_meas : ∀ p, Measurable (g p)) (hg_bdd : ∀ p w, |g p w| ≤ B)
    (hg_lip : ∀ᵐ w ∂μ, ∀ p q : X × U,
      |g p w - g q w| ≤ M * (dist p.1 q.1 + dist p.2 q.2))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ sSup (Set.range fun p : X × U ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|)) P ∧
    ∫ ω, sSup (Set.range fun p : X × U ↦
        |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|) ∂P ≤
      empiricalProcConst K L * (B + M) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨D, hD_count, hD_ne, hD_dense⟩ := exists_countable_l1_dense hcov
  let Xvec : Ω → (Fin (n + 1) → W) := fun ω i ↦ Wseq i ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval fun i : Fin (n + 1) ↦ hW_meas i
  let μpi : Measure (Fin (n + 1) → W) := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  have hmap : P.map Xvec = μpi := by
    have hInd_fin : iIndepFun (fun (i : Fin (n + 1)) (ω : Ω) ↦ Wseq i ω) P :=
      hIndep.precomp Fin.val_injective
    rw [hInd_fin.map_fun_eq_pi_map (fun i : Fin (n + 1) ↦ (hW_meas i).aemeasurable)]
    congr 1; funext i; exact hDist i
  let Hfull : (Fin (n + 1) → W) → ℝ := fun x ↦ sSup (Set.range fun p : X × U ↦
    |((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g p (x i)) - ∫ w, g p w ∂μ|)
  let Hdense : (Fin (n + 1) → W) → ℝ := empiricalSupDiscrepancy μ (g '' D)
  have hHfull_comp : (fun ω ↦ sSup (Set.range fun p : X × U ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g p (Wseq i ω)) - ∫ w, g p w ∂μ|)) =
      Hfull ∘ Xvec := by
    ext ω; simp only [Function.comp_apply, Hfull, Xvec]
    congr 1; ext r; simp only [Set.mem_range]
    exact exists_congr fun p ↦ by rw [Fin.sum_univ_eq_sum_range (fun i ↦ g p (Wseq i ω))]
  have hae_pi : Hfull =ᵐ[μpi] Hdense :=
    (ae_lip_pi hg_lip n).mono fun x hx ↦
      sSup_range_eq_empiricalSupDiscrepancy_dense hM hg_meas hg_bdd hg_lip hD_ne hD_dense hx
  have hae_P : Hfull ∘ Xvec =ᵐ[P] Hdense ∘ Xvec :=
    ae_of_ae_map (p := fun x ↦ Hfull x = Hdense x) hXvec_meas.aemeasurable (hmap.symm ▸ hae_pi)
  have hHdense_meas : Measurable Hdense :=
    measurable_empiricalSupDiscrepancy μ (hD_count.image g) (fun _ ⟨p, _, hp⟩ ↦ hp ▸ hg_meas p)
  have hHdense_int_P : Integrable (Hdense ∘ Xvec) P :=
    (integrable_map_measure hHdense_meas.aestronglyMeasurable hXvec_meas.aemeasurable).mp
      (hmap.symm ▸ integrable_empiricalSupDiscrepancy_of_bdd μ (hD_count.image g)
        (fun _ ⟨p, _, hp⟩ ↦ hp ▸ hg_meas p) hB.le (fun _ ⟨p, _, hp⟩ w ↦ hp ▸ hg_bdd p w))
  rw [hHfull_comp]
  refine ⟨hHdense_int_P.congr hae_P.symm, ?_⟩
  have hint_eq : ∫ ω, (Hfull ∘ Xvec) ω ∂P = ∫ x, Hfull x ∂μpi := by
    calc ∫ ω, (Hfull ∘ Xvec) ω ∂P
      _ = ∫ ω, Hdense (Xvec ω) ∂P := integral_congr_ae hae_P
      _ = ∫ x, Hdense x ∂(P.map Xvec) :=
          (integral_map hXvec_meas.aemeasurable hHdense_meas.aestronglyMeasurable).symm
      _ = ∫ x, Hdense x ∂μpi := by rw [hmap]
      _ = ∫ x, Hfull x ∂μpi := integral_congr_ae hae_pi.symm
  rw [hint_eq]
  have hconst_nn : 0 ≤ empiricalProcConst K L * (B + M) :=
    mul_nonneg (empiricalProcConst_pos ((hasPolyCovering_iff).mp hcov).1
      ((hasPolyCovering_iff).mp hcov).2.1).le (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hn_pos)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n))
  calc ∫ x, Hfull x ∂μpi
    _ ≤ empiricalProcConst K L * (B + M) / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        integral_sSup_empirical_discrepancy_pi_le hB hM hcov hg_meas hg_bdd hg_lip n
    _ = empiricalProcConst K L * (B + M) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ empiricalProcConst K L * (B + M) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hconst_nn

end EmpiricalProcessBound

/-! ### 3. Sub-Gaussian Finite-Maximum Expectation Inequality -/

section SubgaussianMaximal

private lemma sup'_abs_nonneg {Ω ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (Y : ι → Ω → ℝ) (ω : Ω) : 0 ≤ s.sup' hs (fun i ↦ |Y i ω|) := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact (abs_nonneg (Y i₀ ω)).trans (Finset.le_sup' (fun i ↦ |Y i ω|) hi₀)

private lemma measurable_finset_sup'_abs {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {Y : ι → Ω → ℝ} (hY : ∀ i ∈ s, Measurable (Y i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ |Y i ω|)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa [Function.comp_def] using
        continuous_abs.measurable.comp (hY a (Finset.mem_cons_self a ∅))
    · have hEq : (fun ω ↦ (Finset.cons a t hat).sup' hs (fun i ↦ |Y i ω|)) =
          fun ω ↦ max |Y a ω| (t.sup' ht (fun i ↦ |Y i ω|)) := by
        ext ω; exact Finset.sup'_cons ht (fun i ↦ |Y i ω|)
      rw [hEq]
      exact (continuous_abs.measurable.comp (hY a (Finset.mem_cons_self a t))).max
        (ih ht fun i hi ↦ hY i (Finset.mem_cons_of_mem hi))

private lemma lintegral_Ioi_mul_exp_neg_sq {c₀ τ : ℝ} (hc₀ : 0 < c₀) (hτ : 0 < τ) :
    ∫⁻ t in Set.Ioi τ, ENNReal.ofReal (t * Real.exp (-c₀ * t ^ 2)) =
      ENNReal.ofReal ((2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2)) := by
  let F : ℝ → ℝ := fun t ↦ -(2 * c₀)⁻¹ * Real.exp (-c₀ * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici τ, HasDerivAt F (t * Real.exp (-c₀ * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c₀ * s ^ 2) (-c₀ * (2 * t)) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-c₀)
    convert h1.exp.const_mul (-(2 * c₀)⁻¹) using 1
    field_simp
  have hpos : ∀ t ∈ Set.Ioi τ, 0 ≤ t * Real.exp (-c₀ * t ^ 2) := fun t ht ↦
    mul_nonneg (hτ.trans ht).le (Real.exp_pos _).le
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := by
      simpa [sq] using Filter.Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
    have hsq : Tendsto (fun t : ℝ ↦ -c₀ * t ^ 2) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₀) ht2
    simpa [F] using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(2 * c₀)⁻¹)
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c₀ * t ^ 2)) (Set.Ioi τ) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have heval : ∫ t in Set.Ioi τ, t * Real.exp (-c₀ * t ^ 2) =
      (2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]; simp [F]
  rw [← heval, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hpos t ht

private lemma lintegral_sup'_abs_le_of_subgaussian_tail {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : s.Nonempty)
    {Y : ι → Ω → ℝ} (hY_meas : ∀ i ∈ s, Measurable (Y i))
    {C₀ c₀ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (htail : ∀ i ∈ s, ∀ t : ℝ, 0 < t →
      P.real {ω | t ≤ |Y i ω|} ≤ 2 * C₀ * Real.exp (-c₀ * t ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (s.sup' hs (fun i ↦ |Y i ω|)) ∂P ≤
      ENNReal.ofReal (4 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (1 + s.card))) := by
  set Z : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ |Y i ω|)
  set m : ℝ := (s.card : ℝ)
  have hm_ge1 : 1 ≤ m := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hs)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm_ge : Real.log 2 ≤ Real.log (1 + m) := Real.log_le_log zero_lt_two (by linarith)
  have hlogC_pos : 0 < Real.log (1 + 2 * C₀) := Real.log_pos (by linarith)
  set τ : ℝ := Real.sqrt ((Real.log (1 + m) + Real.log (1 + 2 * C₀)) / c₀)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (div_pos (by linarith) hc₀)
  have hlayer := lintegral_eq_lintegral_meas_le P
    (ae_of_all _ (sup'_abs_nonneg hs Y)) (measurable_finset_sup'_abs hs hY_meas).aemeasurable
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 τ ∪ Set.Ioi τ :=
    (Set.Ioc_union_Ioi_eq_Ioi hτ_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) τ) (Set.Ioi τ) := Set.Ioc_disjoint_Ioi_same
  have h1 : ∫⁻ t in Set.Ioc 0 τ, P {ω | t ≤ Z ω} ≤ ENNReal.ofReal τ :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  have hunion : ∀ t : ℝ, 0 < t →
      P {ω | t ≤ Z ω} ≤ ENNReal.ofReal (2 * C₀ * m * Real.exp (-c₀ * t ^ 2)) := fun t ht ↦ by
    have hset : {ω | t ≤ Z ω} ⊆ ⋃ i ∈ s, {ω | t ≤ |Y i ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Z] at hω
      obtain ⟨i, hi, hti⟩ := (Finset.le_sup'_iff hs).mp hω
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hti⟩
    calc P {ω | t ≤ Z ω}
      _ ≤ P (⋃ i ∈ s, {ω | t ≤ |Y i ω|}) := measure_mono hset
      _ ≤ ∑ i ∈ s, P {ω | t ≤ |Y i ω|} := measure_biUnion_finset_le s _
      _ ≤ ∑ _i ∈ s, ENNReal.ofReal (2 * C₀ * Real.exp (-c₀ * t ^ 2)) :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal (htail i hi t ht)
      _ = ENNReal.ofReal (2 * C₀ * m * Real.exp (-c₀ * t ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have h2 : ∫⁻ t in Set.Ioi τ, P {ω | t ≤ Z ω} ≤
      ENNReal.ofReal ((2 * C₀ * m / τ) * ((2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2))) := by
    calc ∫⁻ t in Set.Ioi τ, P {ω | t ≤ Z ω}
      _ ≤ ∫⁻ t in Set.Ioi τ,
            ENNReal.ofReal (2 * C₀ * m / τ) * ENNReal.ofReal (t * Real.exp (-c₀ * t ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine (hunion t (hτ_pos.trans ht)).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1_le : 1 ≤ t / τ := (one_le_div hτ_pos).mpr (le_of_lt ht)
          have hmul : 2 * C₀ * m * Real.exp (-c₀ * t ^ 2) * 1 ≤
              2 * C₀ * m * Real.exp (-c₀ * t ^ 2) * (t / τ) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
          linarith [show 2 * C₀ * m * Real.exp (-c₀ * t ^ 2) * (t / τ) =
            2 * C₀ * m / τ * (t * Real.exp (-c₀ * t ^ 2)) by ring]
      _ = ENNReal.ofReal (2 * C₀ * m / τ) *
            ∫⁻ t in Set.Ioi τ, ENNReal.ofReal (t * Real.exp (-c₀ * t ^ 2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 * C₀ * m / τ) * ((2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2))) := by
          rw [lintegral_Ioi_mul_exp_neg_sq hc₀ hτ_pos, ← ENNReal.ofReal_mul (by positivity)]
  have hτ_sq : c₀ * τ ^ 2 = Real.log (1 + m) + Real.log (1 + 2 * C₀) := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hc₀.le)]; field_simp
  have hexp_τ : Real.exp (-c₀ * τ ^ 2) = ((1 + m) * (1 + 2 * C₀))⁻¹ := by
    rw [neg_mul, hτ_sq, Real.exp_neg, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by linarith)]
  have htail_le_τ : (2 * C₀ * m / τ) * ((2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2)) ≤ τ := by
    have hnum_le : 2 * C₀ * m * Real.exp (-c₀ * τ ^ 2) ≤ 1 := by
      rw [hexp_τ, ← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith
    have hden_ge : 1 ≤ 2 * c₀ * τ ^ 2 := by rw [mul_assoc, hτ_sq]; linarith
    rw [show (2 * C₀ * m / τ) * ((2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2)) =
      (2 * C₀ * m * Real.exp (-c₀ * τ ^ 2)) / (2 * c₀ * τ) by ring, div_le_iff₀ (by positivity)]
    linarith [show τ * (2 * c₀ * τ) = 2 * c₀ * τ ^ 2 by ring]
  have h2τ_le : 2 * τ ≤ 4 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (1 + m)) := by
    have hlogC_le : Real.log (1 + 2 * C₀) ≤ 2 * C₀ :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hsum_le : Real.log (1 + m) + Real.log (1 + 2 * C₀) ≤
        4 * (1 + 2 * C₀) * Real.log (1 + m) := by nlinarith
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hc₀.le),
      Real.sq_sqrt (div_nonneg (by linarith) hc₀.le), Real.sq_sqrt (by linarith)]
    have hdiv_le : (Real.log (1 + m) + Real.log (1 + 2 * C₀)) / c₀ ≤
        4 * ((1 + 2 * C₀) / c₀) * Real.log (1 + m) := by
      rw [show 4 * ((1 + 2 * C₀) / c₀) * Real.log (1 + m) =
        (4 * (1 + 2 * C₀) * Real.log (1 + m)) / c₀ by ring]
      exact div_le_div_of_nonneg_right hsum_le hc₀.le
    linarith
  calc ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P
    _ = ∫⁻ t in Set.Ioi 0, P {ω | t ≤ Z ω} := hlayer
    _ = (∫⁻ t in Set.Ioc 0 τ, P {ω | t ≤ Z ω}) + ∫⁻ t in Set.Ioi τ, P {ω | t ≤ Z ω} := by
        rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    _ ≤ ENNReal.ofReal (τ + (2 * C₀ * m / τ) * ((2 * c₀)⁻¹ * Real.exp (-c₀ * τ ^ 2))) :=
        (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add hτ_pos.le (by positivity)).symm
    _ ≤ ENNReal.ofReal (4 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (1 + m))) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- Integrability of the finite maximum $\max_{i \in s} |Y_i|$ of random variables satisfying a
uniform sub-Gaussian tail bound. -/
theorem integrable_sup'_abs_of_subgaussian_tail {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : s.Nonempty)
    {Y : ι → Ω → ℝ} (hY_meas : ∀ i ∈ s, Measurable (Y i))
    {C₀ c₀ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (htail : ∀ i ∈ s, ∀ t : ℝ, 0 < t →
      P.real {ω | t ≤ |Y i ω|} ≤ 2 * C₀ * Real.exp (-c₀ * t ^ 2)) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ |Y i ω|)) P := by
  refine ⟨(measurable_finset_sup'_abs hs hY_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (sup'_abs_nonneg hs Y))]
  exact lt_of_le_of_lt (lintegral_sup'_abs_le_of_subgaussian_tail hs hY_meas hC₀ hc₀ htail)
    ENNReal.ofReal_lt_top

/-- Sub-Gaussian finite-maximum expectation inequality: if each $Y_i$ ($i \in s$, $s$ nonempty
finite) satisfies $P(|Y_i| \ge t) \le 2 C_0 \exp(-c_0 t^2)$ for all $t > 0$, then
$\max_{i \in s} |Y_i|$ is integrable and
$\mathbb{E}[\max_{i \in s} |Y_i|] \le 4 \sqrt{(1 + 2 C_0)/c_0} \sqrt{\log(1 + |s|)}$. -/
theorem integral_sup'_abs_le_of_subgaussian_tail {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : s.Nonempty)
    {Y : ι → Ω → ℝ} (hY_meas : ∀ i ∈ s, Measurable (Y i))
    {C₀ c₀ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (htail : ∀ i ∈ s, ∀ t : ℝ, 0 < t →
      P.real {ω | t ≤ |Y i ω|} ≤ 2 * C₀ * Real.exp (-c₀ * t ^ 2)) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ |Y i ω|)) P ∧
    ∫ ω, s.sup' hs (fun i ↦ |Y i ω|) ∂P ≤
      4 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (1 + (s.card : ℝ))) := by
  have hint := integrable_sup'_abs_of_subgaussian_tail hs hY_meas hC₀ hc₀ htail
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (sup'_abs_nonneg hs Y))
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_sup'_abs_le_of_subgaussian_tail hs hY_meas hC₀ hc₀ htail)

/-- Sub-Gaussian finite-maximum expectation inequality for $|s| \ge 2$ with $\sqrt{\log |s|}$
scaling. -/
theorem integral_sup'_abs_le_of_subgaussian_tail_of_two_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : 2 ≤ s.card)
    {Y : ι → Ω → ℝ} (hY_meas : ∀ i ∈ s, Measurable (Y i))
    {C₀ c₀ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (htail : ∀ i ∈ s, ∀ t : ℝ, 0 < t →
      P.real {ω | t ≤ |Y i ω|} ≤ 2 * C₀ * Real.exp (-c₀ * t ^ 2)) :
    ∫ ω, s.sup' (Finset.card_pos.mp (by omega)) (fun i ↦ |Y i ω|) ∂P ≤
      6 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (s.card : ℝ)) := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hbase := (integral_sup'_abs_le_of_subgaussian_tail hne hY_meas hC₀ hc₀ htail).2
  have hm_ge2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs
  have hlog_pos : 0 < Real.log (s.card : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + (s.card : ℝ)) ≤ 2 * Real.log (s.card : ℝ) := by
    calc Real.log (1 + (s.card : ℝ))
      _ ≤ Real.log ((s.card : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log (s.card : ℝ) := by rw [Real.log_pow]; norm_num
  have hsqrt_le : 4 * Real.sqrt (Real.log (1 + (s.card : ℝ))) ≤
      6 * Real.sqrt (Real.log (s.card : ℝ)) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.log_nonneg (by linarith)),
        Real.sq_sqrt hlog_pos.le]
      linarith
  calc ∫ ω, s.sup' hne (fun i ↦ |Y i ω|) ∂P
    _ ≤ 4 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (1 + (s.card : ℝ))) := hbase
    _ = Real.sqrt ((1 + 2 * C₀) / c₀) * (4 * Real.sqrt (Real.log (1 + (s.card : ℝ)))) := by ring
    _ ≤ Real.sqrt ((1 + 2 * C₀) / c₀) * (6 * Real.sqrt (Real.log (s.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    _ = 6 * Real.sqrt ((1 + 2 * C₀) / c₀) * Real.sqrt (Real.log (s.card : ℝ)) := by ring

end SubgaussianMaximal

end Papers.arxiv_2410_14116

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.BernsteinCoeff

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.Independence.InfinitePi

/-!
# Summable Antitone Majorants and Uniform Legendre Convergence

Constructs universal `ℓ^p`-summable antitone (and coordinate-monotone) weighted majorants under
`0 < p < 1` for `(b, 1)`-holomorphic functions in `InHoloClass b`, proves uniform `ℓ^p_u`
membership, and derives absolute, pointwise, and uniform Legendre series convergence on
`UnitCubeInf`.

## Main declarations

* **Antitone, coordinate-monotone, and weighted `ℓ^p_u` majorants**:
  `exists_antitone_majorant_legendreCoeff`, `exists_anchored_majorant_legendreCoeff`,
  `inWeightedLp_legendreCoeff_of_inHoloClass`.
* **Absolute, pointwise, and uniform convergence**:
  `summable_legendreWeight_mul_norm_legendreCoeff`, `hasSum_legendreSeries_of_inHoloClass`,
  `norm_sub_legendrePartialSum_le_tsum`, `legendrePartialSum_tendsto_uniform`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Sections 4.2–4.4 (`\label{f_exp}`, `\label{t:best-s-term}`): Cohen–DeVore–Schwab `ℓ^p`
    summability and uniform Legendre expansion convergence.
  - Sections 6.3–6.4 (`\label{t:best-s-term-anchored}`, `\label{t:best-s-term-weighted}`):
    antitone, coordinate-monotone, and weighted `ℓ^p_u` majorants.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

private lemma integrable_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) : Integrable f μ :=
  have ⟨M, hM⟩ := (isCompact_range hf.norm).bddAbove
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x ↦ hM ⟨x, rfl⟩)

/-! ### 1. Summable Antitone, Coordinate-Monotone, and Weighted `ℓ^p_u` Majorants -/

section AntitoneMajorants

private lemma sum_tail_sub_le {S : Finset ℕ} {N₀ : ℕ} (hS : ∀ j ∈ S, N₀ ≤ j) {g : ℕ → ℝ}
    (hg_nn : ∀ j, 0 ≤ g j) (hg_sum : Summable g) : ∑ j ∈ S, g j ≤ ∑' k : ℕ, g (k + N₀) := by
  let T := Finset.range (S.sup id + 1 - N₀)
  have hsub : S ⊆ T.image (· + N₀) := fun j hj ↦ Finset.mem_image.mpr
    ⟨j - N₀, Finset.mem_range.mpr (by
      have hjN : N₀ ≤ j := hS j hj; have hsup : j ≤ S.sup id := Finset.le_sup (f := id) hj
      omega), Nat.sub_add_cancel (hS j hj)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hg_nn j).trans <|
    (Finset.sum_image fun _ _ _ _ h ↦ add_left_injective N₀ h).le.trans <|
      ((summable_nat_add_iff N₀).mpr hg_sum).sum_le_tsum T fun k _ ↦ hg_nn (k + N₀)

private lemma summable_tail_multinomial_p {N₀ : ℕ} {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1)
    {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable (fun j ↦ (w j) ^ p))
    (hw_lt : ∑' j : ℕ, (w (j + N₀)) ^ p ≤ 1 / 2) :
    Summable (fun μ : ℕ →₀ ℕ ↦
      if ∀ i ∈ μ.support, N₀ ≤ i then
        ((Finsupp.multinomial μ : ℝ) * ∏ i ∈ μ.support, (w i) ^ (μ i)) ^ p else 0) := by
  classical
  let term : (ℕ →₀ ℕ) → ℝ := fun μ ↦
    if ∀ i ∈ μ.support, N₀ ≤ i then
      ((Finsupp.multinomial μ : ℝ) * ∏ i ∈ μ.support, (w i) ^ (μ i)) ^ p else 0
  have hw_nn : ∀ j, 0 ≤ (w j) ^ p := fun j ↦ Real.rpow_nonneg (hw_pos j).le _
  have hw_prod_nn : ∀ μ : ℕ →₀ ℕ, 0 ≤ ∏ i ∈ μ.support, (w i) ^ (μ i) :=
    fun μ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw_pos i).le _
  refine summable_of_sum_le (fun μ ↦ by
    dsimp [term]; split_ifs
    · exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw_prod_nn μ)) _
    · exact le_rfl) (c := 2) fun S ↦ ?_
  let M := S.sup (fun μ ↦ μ.support.sup id) + 1; let D := S.sup multiIndexL1Norm + 1
  let J := Finset.Ico N₀ (max N₀ M); let S' := S.filter (fun μ ↦ ∀ i ∈ μ.support, N₀ ≤ i)
  have hJ_sum : ∑ j ∈ J, (w j) ^ p ≤ 1 / 2 :=
    (sum_tail_sub_le (fun j hj ↦ (Finset.mem_Ico.mp hj).1) hw_nn hw_sum).trans hw_lt
  have hsupp_J : ∀ μ ∈ S', μ.support ⊆ J := fun μ hμ i hi ↦ Finset.mem_Ico.mpr
    ⟨(Finset.mem_filter.mp hμ).2 i hi, lt_of_lt_of_le (by
      have h1 : i ≤ μ.support.sup id := Finset.le_sup (f := id) hi
      have h2 : μ.support.sup id ≤ S.sup (fun ν ↦ ν.support.sup id) :=
        Finset.le_sup (f := fun ν : ℕ →₀ ℕ ↦ ν.support.sup id) (Finset.mem_filter.mp hμ).1
      dsimp [M]; omega) (le_max_right N₀ M)⟩
  let Fterm : (ℕ → ℕ) → ℝ := fun f ↦ (Nat.multinomial J f : ℝ) * ∏ i ∈ J, ((w i) ^ p) ^ (f i)
  have hterm_le : ∀ μ ∈ S', term μ ≤ Fterm μ := fun μ hμ ↦ by
    rw [show term μ = ((Finsupp.multinomial μ : ℝ) * ∏ i ∈ μ.support, (w i) ^ (μ i)) ^ p from
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hμ).2 h]
    have hmn_pos : 1 ≤ Finsupp.multinomial μ := by
      rw [Finsupp.multinomial_eq]; exact Nat.multinomial_pos μ.support μ
    have hprod : (∏ i ∈ μ.support, (w i) ^ (μ i)) ^ p = ∏ i ∈ J, ((w i) ^ p) ^ (μ i) := by
      rw [← Real.finsetProd_rpow _ _ (fun i _ ↦ pow_nonneg (hw_pos i).le _)]
      refine (Finset.prod_subset (hsupp_J μ hμ) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero, Real.one_rpow]).trans
        (Finset.prod_congr rfl fun i _ ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hw_pos i).le, mul_comm,
            Real.rpow_mul (hw_pos i).le, Real.rpow_natCast])
    rw [Real.mul_rpow (Nat.cast_nonneg _) (hw_prod_nn μ), hprod]
    dsimp only [Fterm]; rw [← Finsupp.multinomial_eq_of_support_subset (hsupp_J μ hμ)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hmn_pos) hp1.le)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw_nn i) _)
  have hslice_le : ∀ n : ℕ,
      ∑ μ ∈ S'.filter (fun μ ↦ multiIndexL1Norm μ = n), Fterm μ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    let Sn := S'.filter (fun μ ↦ multiIndexL1Norm μ = n)
    have himg_sub : Sn.image (fun μ : ℕ →₀ ℕ ↦ (μ : ℕ → ℕ)) ⊆ J.piAntidiag n := fun f hf ↦ by
      rcases Finset.mem_image.mp hf with ⟨μ, hμ, rfl⟩
      rcases Finset.mem_filter.mp hμ with ⟨hμS', hnorm⟩; rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun i hi ↦ hsupp_J μ hμS' (Finsupp.mem_support_iff.mpr hi)⟩
      rw [← hnorm, multiIndexL1Norm_eq_sum]
      exact (Finset.sum_subset (hsupp_J μ hμS') fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    calc ∑ μ ∈ Sn, Fterm μ
        = ∑ f ∈ Sn.image (fun μ : ℕ →₀ ℕ ↦ (μ : ℕ → ℕ)), Fterm f :=
          (Finset.sum_image fun _ _ _ _ h ↦ DFunLike.coe_injective h).symm
      _ ≤ ∑ f ∈ J.piAntidiag n, Fterm f :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw_nn i) _)
      _ = (∑ i ∈ J, (w i) ^ p) ^ n := (Finset.sum_pow_eq_sum_piAntidiag J _ n).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hw_nn i) hJ_sum n
  calc ∑ μ ∈ S, term μ = ∑ μ ∈ S', term μ := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun μ _ ↦ by dsimp [term]; split_ifs <;> rfl
    _ ≤ ∑ n ∈ Finset.range D, (1 / 2 : ℝ) ^ n := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun μ hμ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_filter.mp hμ).1)))]
        exact Finset.sum_le_sum fun n _ ↦ (Finset.sum_le_sum fun μ hμ ↦
          hterm_le μ (Finset.mem_filter.mp hμ).1).trans (hslice_le n)
    _ ≤ 2 := ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
        (Finset.range D) fun _ _ ↦ by positivity).trans_eq
          (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

private lemma summable_headBoxTerm {p Chead ρbar : ℝ} (hp0 : 0 < p) (hρbar : 1 < ρbar)
    (hCh1 : 1 ≤ Chead) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      (if k = 0 then 1 else (2 * (k : ℝ) + 1) ^ (1 / p) * Chead * ρbar ^ (-(k : ℤ))) ^ p) := by
  have hρbar0 : 0 < ρbar := zero_lt_one.trans hρbar
  let r := (ρbar⁻¹) ^ p; have hr0 : 0 ≤ r := Real.rpow_nonneg (inv_nonneg.mpr hρbar0.le) _
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact Real.rpow_lt_one (inv_nonneg.mpr hρbar0.le) (inv_lt_one_of_one_lt₀ hρbar) hp0
  have hs := ((((summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).mul_left 2).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left 3)).add
    (summable_geometric_of_lt_one hr0 (by rwa [← Real.norm_of_nonneg hr0]))).congr (fun k : ℕ ↦
      show (2 * ((k : ℝ) ^ 2 * r ^ k) + 3 * ((k : ℝ) ^ 1 * r ^ k)) + r ^ k =
        (2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * r ^ k by ring) |>.mul_left (Chead ^ p)
  refine hs.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  split_ifs with hk
  · subst hk; simpa using Real.one_le_rpow hCh1 hp0.le
  · have hCh0 : 0 ≤ Chead := zero_le_one.trans hCh1
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) hCh0)
        (zpow_nonneg hρbar0.le _), Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hCh0,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one, zpow_neg,
      zpow_natCast, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hρbar0.le),
      mul_comm (k : ℝ) p, Real.rpow_mul (inv_nonneg.mpr hρbar0.le), Real.rpow_natCast]
    dsimp [r]; push_cast; linarith

private lemma exists_raw_majorant_polyellipse {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} (hb_pos : ∀ j, 0 < b j) (hb_lp : InLpSeq p b) :
    ∃ (N₀ : ℕ) (M₀ : (ℕ →₀ ℕ) → ℝ),
      (∀ ν, 0 ≤ M₀ ν) ∧
      Summable (fun μ : ℕ →₀ ℕ ↦ (multiIndexProd μ : ℝ) * (M₀ μ) ^ p) ∧
      (∀ ν : ℕ →₀ ℕ, ∃ ρ : ℕ → ℝ, (∀ j, 1 ≤ ρ j) ∧ (∀ i ∈ ν.support, 1 < ρ i) ∧
        Summable (fun j ↦ bernsteinExcess (ρ j) * b j) ∧
        ∑' j, bernsteinExcess (ρ j) * b j ≤ 1 ∧
        (legendreWeight ν) ^ (2 / p) *
          (∏ i ∈ ν.support, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ))) ≤ M₀ ν) ∧
      (Antitone b → ∀ ⦃i j : ℕ⦄, N₀ ≤ i → i < j →
        ∃ φ : (ℕ →₀ ℕ) → (ℕ →₀ ℕ), Function.Injective φ ∧
          ∀ δ : ℕ →₀ ℕ, M₀ (Finsupp.single j 1 + δ) ≤ M₀ (Finsupp.single i 1 + φ δ)) := by
  classical
  let A := (3 : ℝ) ^ (1 / p); have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  let K0 := 6 * Real.exp 1 * A; let K := (2 : ℝ) ^ (1 / p) * K0
  have hK0_pos : 0 < K0 := by positivity
  have hK_pos : 0 < K := by positivity
  have hb_sum1 : Summable b := (hb_lp.mono_exponent hp0 hp1.le).congr fun j ↦ by
    rw [Real.norm_of_nonneg (hb_pos j).le, Real.rpow_one]
  have hKb_sump : Summable (fun j ↦ (K * b j) ^ p) := by
    rw [inLpSeq_def] at hb_lp
    exact ((hb_lp.congr fun j ↦ by rw [Real.norm_of_nonneg (hb_pos j).le]).mul_left (K ^ p)).congr
      fun j ↦ (Real.mul_rpow hK_pos.le (hb_pos j).le).symm
  obtain ⟨N₀, hN₀_1, hN₀_p⟩ :=
    (((tendsto_sum_nat_add b).eventually (gt_mem_nhds (by positivity : 0 < 1 / (8 * A)))).and
      ((tendsto_sum_nat_add (fun j ↦ (K * b j) ^ p)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  let Bhead := 1 + ∑ j ∈ Finset.range N₀, b j
  have hBh_pos : 0 < Bhead := by
    dsimp [Bhead]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range N₀) ↦ (hb_pos j).le]
  let ρbar := invBernsteinExcess (1 / (2 * Bhead))
  have hρbar : 1 < ρbar := one_lt_invBernsteinExcess (by positivity)
  let Chead := max 1 (2 * ρbar / (ρbar - 1)); have hCh1 : 1 ≤ Chead := le_max_left _ _
  let headTerm : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else ((2 * (k : ℝ) + 1) ^ (1 / p)) * Chead * ρbar ^ (-(k : ℤ))
  have hhead_nn : ∀ k, 0 ≤ headTerm k := fun k ↦ by
    dsimp [headTerm]; split_ifs; · exact zero_le_one
    · have : 0 < Chead := zero_lt_one.trans_le hCh1; positivity
  let tailFactor : (ℕ →₀ ℕ) → ℝ := fun μ ↦
    (Finsupp.multinomial μ : ℝ) * ∏ i ∈ μ.support, (K0 * b i) ^ (μ i)
  have htail_nn : ∀ μ, 0 ≤ tailFactor μ := fun μ ↦
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (mul_pos hK0_pos (hb_pos i)).le _)
  let M₀ : (ℕ →₀ ℕ) → ℝ := fun ν ↦
    (∏ j ∈ Finset.range N₀, headTerm (ν j)) * tailFactor (ν.filter (N₀ ≤ ·))
  have hM₀_nn : ∀ ν, 0 ≤ M₀ ν := fun ν ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ hhead_nn (ν j)) (htail_nn _)
  have hM₀_sum : Summable (fun μ : ℕ →₀ ℕ ↦ (multiIndexProd μ : ℝ) * (M₀ μ) ^ p) := by
    let headBoxTerm : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * (headTerm k) ^ p
    have hhb_nn : ∀ k, 0 ≤ headBoxTerm k := fun k ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hhead_nn k) _)
    have hhead_tuple_sum : Summable (fun x : Fin N₀ → ℕ ↦ ∏ m : Fin N₀, headBoxTerm (x m)) :=
      (TauCeti.summable_norm_prod_of_summable_norm (ι := Fin N₀)
        (f := fun (_ : Fin N₀) k ↦ headBoxTerm k) fun _ ↦
          (summable_headBoxTerm hp0 hρbar hCh1).congr fun k ↦
            (Real.norm_of_nonneg (hhb_nn k)).symm).congr
        fun x ↦ Real.norm_of_nonneg (Finset.prod_nonneg fun m _ ↦ hhb_nn (x m))
    let tailBoxTerm : (ℕ →₀ ℕ) → ℝ := fun μ ↦
      if ∀ i ∈ μ.support, N₀ ≤ i then
        ((Finsupp.multinomial μ : ℝ) * ∏ i ∈ μ.support, (K * b i) ^ (μ i)) ^ p else 0
    have htail_box_nn : ∀ μ, 0 ≤ tailBoxTerm μ := fun μ ↦ by
      change 0 ≤ if ∀ i ∈ μ.support, N₀ ≤ i then
        ((Finsupp.multinomial μ : ℝ) * ∏ i ∈ μ.support, (K * b i) ^ (μ i)) ^ p else 0
      split_ifs
      · exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (mul_pos hK_pos (hb_pos i)).le _)) _
      · exact le_rfl
    have hprod_sum : Summable (fun q : (Fin N₀ → ℕ) × (ℕ →₀ ℕ) ↦
        (∏ m : Fin N₀, headBoxTerm (q.1 m)) * tailBoxTerm q.2) := summable_mul_of_summable_norm
      (hhead_tuple_sum.congr fun x ↦
        (Real.norm_of_nonneg (Finset.prod_nonneg fun m _ ↦ hhb_nn (x m))).symm)
      ((summable_tail_multinomial_p hp0 hp1 (fun j ↦ mul_pos hK_pos (hb_pos j))
        hKb_sump hN₀_p.le).congr fun μ ↦ (Real.norm_of_nonneg (htail_box_nn μ)).symm)
    have hinj :
        Function.Injective (fun μ : ℕ →₀ ℕ ↦ (fun m : Fin N₀ ↦ μ m.1, μ.filter (N₀ ≤ ·))) :=
      fun μ₁ μ₂ h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; ext j; by_cases hj : j < N₀
        · exact congr_fun h1 ⟨j, hj⟩
        · simpa [Finsupp.filter_apply_pos _ _ (not_lt.mp hj)] using DFunLike.congr_fun h2 j
    refine (hprod_sum.comp_injective hinj).of_nonneg_of_le
      (fun μ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hM₀_nn μ) _)) fun μ ↦ ?_
    let μT := μ.filter (N₀ ≤ ·)
    have hμT_supp : ∀ i ∈ μT.support, N₀ ≤ i := fun i hi ↦ by_contra fun hlt ↦
      (Finsupp.mem_support_iff.mp hi) (Finsupp.filter_apply_neg (N₀ ≤ ·) μ hlt)
    have hsupp_sub : μ.support ⊆ Finset.range N₀ ∪ μT.support := fun i hi ↦ by
      by_cases hiN : i < N₀; · exact Finset.mem_union_left _ (Finset.mem_range.mpr hiN)
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by
          rw [Finsupp.filter_apply_pos _ _ (not_lt.mp hiN)]; exact Finsupp.mem_support_iff.mp hi))
    have hmip : (multiIndexProd μ : ℝ) = (∏ j ∈ Finset.range N₀, ((μ j + 1 : ℕ) : ℝ)) *
        ∏ i ∈ μT.support, ((μT i + 1 : ℕ) : ℝ) := by
      rw [multiIndexProd_eq_prod_of_support_subset hsupp_sub,
        Finset.prod_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
          (Finset.mem_range.mp hi1).not_ge (hμT_supp i hi2)), Nat.cast_mul, Nat.cast_prod,
        Nat.cast_prod]
      congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Finsupp.filter_apply_pos _ _ (hμT_supp i hi)]
    rw [hmip, show M₀ μ = (∏ j ∈ Finset.range N₀, headTerm (μ j)) * tailFactor μT from rfl,
      Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ hhead_nn (μ j)) (htail_nn μT),
      show ((∏ j ∈ Finset.range N₀, ((μ j + 1 : ℕ) : ℝ)) *
          ∏ i ∈ μT.support, ((μT i + 1 : ℕ) : ℝ)) *
          ((∏ j ∈ Finset.range N₀, headTerm (μ j)) ^ p * (tailFactor μT) ^ p) =
        ((∏ j ∈ Finset.range N₀, ((μ j + 1 : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range N₀, headTerm (μ j)) ^ p) *
          ((∏ i ∈ μT.support, ((μT i + 1 : ℕ) : ℝ)) * (tailFactor μT) ^ p) by ring]
    refine mul_le_mul ?_ ?_ (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Real.rpow_nonneg (htail_nn μT) _)) (Finset.prod_nonneg fun m _ ↦ hhb_nn (μ m.1))
    · rw [← Real.finsetProd_rpow _ _ (fun j _ ↦ hhead_nn (μ j)), ← Finset.prod_mul_distrib,
        ← Fin.prod_univ_eq_prod_range]
    · rw [show (fun μ : ℕ →₀ ℕ ↦ (fun m : Fin N₀ ↦ μ m.1, μ.filter (N₀ ≤ ·))) μ =
          (fun m : Fin N₀ ↦ μ m.1, μT) from rfl,
        show tailBoxTerm μT = ((Finsupp.multinomial μT : ℝ) *
          ∏ i ∈ μT.support, (K * b i) ^ (μT i)) ^ p from
          ite_eq_left_iff.mpr fun h ↦ absurd hμT_supp h]
      have h2pow : ∏ i ∈ μT.support, ((μT i + 1 : ℕ) : ℝ) ≤
          ∏ i ∈ μT.support, (((2 : ℝ) ^ (1 / p)) ^ (μT i)) ^ p :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p)), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul zero_le_two, show 1 / p * (μT i : ℝ) * p = (μT i : ℝ) by
              field_simp [hp0.ne'], Real.rpow_natCast]
          exact_mod_cast (μT i).lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (htail_nn μT) _)).trans_eq ?_
      dsimp [tailFactor]
      have hp1_nn : 0 ≤ ∏ i ∈ μT.support, ((2 : ℝ) ^ (1 / p)) ^ μT i :=
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _
      have hp2_nn : 0 ≤ (Finsupp.multinomial μT : ℝ) * ∏ i ∈ μT.support, (K0 * b i) ^ (μT i) :=
        mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (mul_pos hK0_pos (hb_pos i)).le _)
      rw [Real.finsetProd_rpow _ (fun i ↦ ((2 : ℝ) ^ (1 / p)) ^ (μT i))
          (fun _ _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _) p,
        ← Real.mul_rpow hp1_nn hp2_nn]
      congr 1; rw [← mul_assoc, mul_comm (∏ i ∈ μT.support, _), mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by dsimp [K]; rw [← mul_pow]; ring
  have hpoly : ∀ ν : ℕ →₀ ℕ, ∃ ρ : ℕ → ℝ, (∀ j, 1 ≤ ρ j) ∧ (∀ i ∈ ν.support, 1 < ρ i) ∧
      Summable (fun j ↦ bernsteinExcess (ρ j) * b j) ∧ ∑' j, bernsteinExcess (ρ j) * b j ≤ 1 ∧
      (legendreWeight ν) ^ (2 / p) *
        (∏ i ∈ ν.support, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ))) ≤ M₀ ν := fun ν ↦ by
    let μT := ν.filter (N₀ ≤ ·)
    have hμT_supp : ∀ i ∈ μT.support, N₀ ≤ i := fun i hi ↦ by_contra fun hlt ↦
      (Finsupp.mem_support_iff.mp hi) (Finsupp.filter_apply_neg (N₀ ≤ ·) ν hlt)
    let nT := multiIndexL1Norm μT
    let E : ℕ → ℝ := fun j ↦ 2 * A + (μT j : ℝ) / (4 * (nT : ℝ) * b j)
    let ρ : ℕ → ℝ := fun j ↦
      if j < N₀ then ρbar else if j ∈ μT.support then invBernsteinExcess (E j) else 1
    have hE_ge : ∀ j, 2 * A ≤ E j := fun j ↦ by
      have : 0 ≤ (μT j : ℝ) / (4 * (nT : ℝ) * b j) := div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg nT)) (hb_pos j).le)
      dsimp [E]; linarith
    have hE_pos : ∀ j, 0 < E j := fun j ↦ by linarith [hE_ge j]
    have hρ_ge1 : ∀ j, 1 ≤ ρ j := fun j ↦ by
      dsimp [ρ]; split_ifs
      · exact hρbar.le
      · exact (one_lt_invBernsteinExcess (hE_pos j)).le
      · exact le_rfl
    have hρ_supp : ∀ i ∈ ν.support, 1 < ρ i := fun i hi ↦ by
      dsimp [ρ]; split_ifs with h1 h2
      · exact hρbar
      · exact one_lt_invBernsteinExcess (hE_pos i)
      · exfalso; apply h2; rw [Finsupp.mem_support_iff]; dsimp [μT]
        rw [Finsupp.filter_apply_pos _ _ (not_lt.mp h1)]; exact Finsupp.mem_support_iff.mp hi
    have hex_zero : ∀ j, j ∉ Finset.range N₀ ∪ μT.support → bernsteinExcess (ρ j) * b j = 0 :=
      fun j hj ↦ by
        rw [Finset.mem_union, Finset.mem_range, not_or] at hj
        rw [show ρ j = 1 by dsimp [ρ]; rw [ite_eq_right hj.1, ite_eq_right hj.2],
          bernsteinExcess_one, zero_mul]
    have hex_le1 : ∑' j, bernsteinExcess (ρ j) * b j ≤ 1 := by
      rw [tsum_eq_sum hex_zero, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_range.mp hi1).not_ge (hμT_supp i hi2))]
      have hhead_b : ∑ j ∈ Finset.range N₀, bernsteinExcess (ρ j) * b j ≤ 1 / 2 := by
        rw [show ∑ j ∈ Finset.range N₀, bernsteinExcess (ρ j) * b j =
            (1 / (2 * Bhead)) * ∑ j ∈ Finset.range N₀, b j by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp [ρ]; rw [ite_eq_left (Finset.mem_range.mp hj)]
          dsimp [ρbar]; rw [bernsteinExcess_invBernsteinExcess (by positivity)]]
        calc (1 / (2 * Bhead)) * ∑ j ∈ Finset.range N₀, b j
            ≤ (1 / (2 * Bhead)) * Bhead :=
              mul_le_mul_of_nonneg_left (by dsimp [Bhead]; linarith) (by positivity)
          _ = 1 / 2 := by field_simp [hBh_pos.ne']
      have htail_b : ∑ j ∈ μT.support, bernsteinExcess (ρ j) * b j ≤ 1 / 2 := by
        rcases eq_or_ne nT 0 with hnT0 | hnT_ne
        · have hempty : μT.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have := apply_le_multiIndexL1Norm μT i; dsimp [nT] at hnT0; omega
          rw [hempty]; norm_num
        · have hnT_pos : (0 : ℝ) < (nT : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnT_ne)
          have hsum_tail : ∑ j ∈ μT.support, bernsteinExcess (ρ j) * b j =
              (2 * A) * ∑ j ∈ μT.support, b j + 1 / 4 := by
            have hterm : ∀ j ∈ μT.support, bernsteinExcess (ρ j) * b j =
                2 * A * b j + (μT j : ℝ) / (4 * (nT : ℝ)) := fun j hj ↦ by
              dsimp [ρ]; rw [ite_eq_right (not_lt.mpr (hμT_supp j hj)), ite_eq_left hj,
                bernsteinExcess_invBernsteinExcess (hE_pos j).le]
              dsimp [E]; field_simp [(hb_pos j).ne', hnT_pos.ne']
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_div, show ∑ j ∈ μT.support, (μT j : ℝ) = (nT : ℝ) by
                dsimp [nT]; rw [multiIndexL1Norm_eq_sum]; push_cast; rfl,
              show (nT : ℝ) / (4 * (nT : ℝ)) = 1 / 4 by field_simp [hnT_pos.ne']]
          have hmul := mul_le_mul_of_nonneg_left
            ((sum_tail_sub_le hμT_supp (fun j ↦ (hb_pos j).le) hb_sum1).trans hN₀_1.le)
            (by positivity : 0 ≤ 2 * A)
          rw [show 2 * A * (1 / (8 * A)) = 1 / 4 by field_simp [hA_pos.ne']; ring] at hmul
          linarith
      linarith
    refine ⟨ρ, hρ_ge1, hρ_supp, summable_of_ne_finset_zero hex_zero, hex_le1, ?_⟩
    let S_head := ν.support.filter (· < N₀)
    have hsupp_eq : ν.support = S_head ∪ μT.support := by
      ext i; simp only [S_head, Finset.mem_union, Finset.mem_filter, Finsupp.mem_support_iff, μT]
      by_cases hi : i < N₀
      · simp [hi, Finsupp.filter_apply_neg (N₀ ≤ ·) ν (not_le.mpr hi)]
      · simp [hi, Finsupp.filter_apply_pos (N₀ ≤ ·) ν (not_lt.mp hi)]
    have hdisj' : Disjoint S_head μT.support := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi1).2.not_ge (hμT_supp i hi2)
    have hw_fact : (legendreWeight ν) ^ (2 / p) =
        ∏ i ∈ ν.support, (2 * (ν i : ℝ) + 1) ^ (1 / p) := by
      rw [show (legendreWeight ν) ^ (2 / p) = ((legendreWeight ν) ^ 2) ^ (1 / p) by
          rw [← Real.rpow_natCast (legendreWeight ν) 2, ← Real.rpow_mul (legendreWeight_pos ν).le]
          congr 1; push_cast; ring,
        sq_legendreWeight, Real.finsetProd_rpow _ _ (fun i _ ↦ by positivity)]
    have hterm_nn : ∀ i ∈ ν.support, 0 ≤ (2 * (ν i : ℝ) + 1) ^ (1 / p) *
        ((2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ))) := fun i hi ↦ by
      have h1 : 0 < ρ i - 1 := sub_pos.mpr (hρ_supp i hi); have h2 : 0 < ρ i := by linarith
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (div_nonneg (mul_nonneg zero_le_two h2.le) h1.le) (zpow_nonneg h2.le _))
    rw [hw_fact, ← Finset.prod_mul_distrib, hsupp_eq, Finset.prod_union hdisj']
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i hi ↦
        hterm_nn i (hsupp_eq ▸ Finset.mem_union_right _ hi))
      (Finset.prod_nonneg fun j _ ↦ hhead_nn (ν j))
    · rw [← Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        fun j hj hjS ↦ by
          have hν0 : ν j = 0 := by_contra fun hne ↦ hjS (Finset.mem_filter.mpr
            ⟨Finsupp.mem_support_iff.mpr hne, Finset.mem_range.mp hj⟩)
          dsimp [headTerm]; rw [ite_eq_left hν0]]
      refine Finset.prod_le_prod₀ (fun i hi ↦
        hterm_nn i (hsupp_eq ▸ Finset.mem_union_left _ hi)) fun i hi ↦ ?_
      rcases Finset.mem_filter.mp hi with ⟨hi_supp, hi_lt⟩
      have hρi : ρ i = ρbar := by dsimp [ρ]; exact ite_eq_left hi_lt
      dsimp [headTerm]; rw [ite_eq_right (Finsupp.mem_support_iff.mp hi_supp), hρi, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (zpow_nonneg (zero_lt_one.trans hρbar).le _)) (by positivity)
    · rcases eq_or_ne nT 0 with hnT0 | hnT_ne
      · have hempty : μT.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have := apply_le_multiIndexL1Norm μT i; dsimp [nT] at hnT0; omega
        change ∏ i ∈ μT.support, _ ≤ tailFactor μT
        dsimp [tailFactor]; rw [Finsupp.multinomial_eq, hempty, Finset.prod_empty,
          Finset.prod_empty, Nat.multinomial_empty, Nat.cast_one, one_mul]
      · have hnT_pos : (0 : ℝ) < (nT : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnT_ne)
        have hfac_i : ∀ i ∈ μT.support,
            (2 * (ν i : ℝ) + 1) ^ (1 / p) * ((2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ))) ≤
              (((nT : ℝ) ^ (μT i)) / ((μT i : ℝ) ^ (μT i))) * (6 * A * b i) ^ (μT i) :=
          fun i hi ↦ by
            have hiN := hμT_supp i hi
            rw [show ν i = μT i from (Finsupp.filter_apply_pos (N₀ ≤ ·) ν hiN).symm]
            have hμi_pos : 0 < μT i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have hμi_R : (0 : ℝ) < (μT i : ℝ) := Nat.cast_pos.mpr hμi_pos
            rw [show ρ i = invBernsteinExcess (E i) by
              dsimp [ρ]; rw [ite_eq_right (not_lt.mpr hiN), ite_eq_left hi]]
            have h3k : 2 * μT i + 1 ≤ 3 ^ (μT i) := by
              induction (μT i) with
              | zero => norm_num
              | succ m ihm => have := Nat.one_le_pow m 3 (by norm_num); omega
            have hw_le : (2 * (μT i : ℝ) + 1) ^ (1 / p) ≤ A ^ (μT i) :=
              (Real.rpow_le_rpow (by positivity)
                (by exact_mod_cast h3k : (2 * (μT i : ℝ) + 1) ≤ (3 : ℝ) ^ (μT i))
                (by positivity)).trans_eq (by dsimp [A]; rw [← Real.rpow_natCast (3 : ℝ),
                  ← Real.rpow_mul (by norm_num), mul_comm (μT i : ℝ),
                  Real.rpow_mul (by norm_num), Real.rpow_natCast])
            have hE2 : 2 ≤ E i := by linarith [hE_ge i, hA1]
            have hsq : 1 ≤ Real.sqrt ((1 + E i) ^ 2 - 1) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
            have hρ_ge : 4 ≤ invBernsteinExcess (E i) := by rw [invBernsteinExcess_def]; linarith
            have hpref_le : 2 * invBernsteinExcess (E i) / (invBernsteinExcess (E i) - 1) ≤
                (3 : ℝ) ^ (μT i) :=
              (show 2 * invBernsteinExcess (E i) / (invBernsteinExcess (E i) - 1) ≤ 3 from
                (div_le_iff₀ (by linarith)).mpr (by linarith)).trans
                (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hμi_pos)
            have hρ_ge_2E : 2 * E i ≤ invBernsteinExcess (E i) := by
              rw [invBernsteinExcess_def]
              have hge : E i - 1 ≤ Real.sqrt ((1 + E i) ^ 2 - 1) := by
                rw [← Real.sqrt_sq (by linarith : 0 ≤ E i - 1)]
                exact Real.sqrt_le_sqrt (by nlinarith)
              linarith
            have h2E_ge : (μT i : ℝ) / (2 * (nT : ℝ) * b i) ≤ 2 * E i := by
              have hdiv : (μT i : ℝ) / (2 * (nT : ℝ) * b i) =
                  2 * ((μT i : ℝ) / (4 * (nT : ℝ) * b i)) := by
                field_simp [(hb_pos i).ne', hnT_pos.ne']; ring
              dsimp [E]; linarith
            have hzpow_le : (invBernsteinExcess (E i)) ^ (-(μT i : ℤ)) ≤
                (2 * (nT : ℝ) * b i / (μT i : ℝ)) ^ (μT i) := by
              rw [zpow_neg, zpow_natCast, ← inv_pow]
              have h2nb_pos : 0 < 2 * (nT : ℝ) * b i :=
                mul_pos (mul_pos two_pos hnT_pos) (hb_pos i)
              have hρE_pos : 0 < invBernsteinExcess (E i) :=
                (div_pos hμi_R h2nb_pos).trans_le (h2E_ge.trans hρ_ge_2E)
              have hinv_le : (invBernsteinExcess (E i))⁻¹ ≤ 2 * (nT : ℝ) * b i / (μT i : ℝ) := by
                rw [← one_div, div_le_div_iff₀ hρE_pos hμi_R]
                have hmul := mul_le_mul_of_nonneg_right (h2E_ge.trans hρ_ge_2E) h2nb_pos.le
                rw [div_mul_cancel₀ _ h2nb_pos.ne'] at hmul; linarith
              exact pow_le_pow_left₀ (inv_nonneg.mpr hρE_pos.le) hinv_le (μT i)
            have hρ0_pos : 0 < invBernsteinExcess (E i) := by linarith
            calc (2 * (μT i : ℝ) + 1) ^ (1 / p) * ((2 * invBernsteinExcess (E i) /
                    (invBernsteinExcess (E i) - 1)) * (invBernsteinExcess (E i)) ^ (-(μT i : ℤ)))
                ≤ A ^ (μT i) * ((3 : ℝ) ^ (μT i) * (2 * (nT : ℝ) * b i / (μT i : ℝ)) ^ (μT i)) :=
                  mul_le_mul hw_le (mul_le_mul hpref_le hzpow_le (zpow_nonneg hρ0_pos.le _)
                    (by positivity)) (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hρ0_pos.le)
                      (by linarith)) (zpow_nonneg hρ0_pos.le _)) (pow_nonneg hA_pos.le _)
              _ = (((nT : ℝ) ^ (μT i)) / ((μT i : ℝ) ^ (μT i))) * (6 * A * b i) ^ (μT i) := by
                  rw [← div_pow, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1
                  field_simp [hμi_R.ne']; ring
        have hfac_pos : (0 : ℝ) < ∏ i ∈ μT.support, ((μT i).factorial : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hsp : (∏ i ∈ μT.support, ((μT i).factorial : ℝ)) *
            (Finsupp.multinomial μT : ℝ) = (nT.factorial : ℝ) := by
          rw [Finsupp.multinomial_eq]; exact_mod_cast Nat.multinomial_spec μT.support μT
        have hmn_ne : (Finsupp.multinomial μT : ℝ) ≠ 0 := by
          rw [Finsupp.multinomial_eq]; exact_mod_cast (Nat.multinomial_pos μT.support μT).ne'
        have hb_prod_nn : 0 ≤ ∏ i ∈ μT.support, (6 * A * b i) ^ (μT i) :=
          Finset.prod_nonneg fun i _ ↦ pow_nonneg (mul_pos (by positivity) (hb_pos i)).le _
        have hnT_sum_eq : ∑ i ∈ μT.support, μT i = nT := rfl
        calc ∏ i ∈ μT.support, (2 * (ν i : ℝ) + 1) ^ (1 / p) *
                ((2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ)))
            ≤ ((nT : ℝ) ^ nT / ∏ i ∈ μT.support, ((μT i : ℝ) ^ (μT i))) *
                ∏ i ∈ μT.support, (6 * A * b i) ^ (μT i) :=
              (Finset.prod_le_prod₀ (fun i hi ↦
                hterm_nn i (hsupp_eq ▸ Finset.mem_union_right _ hi)) hfac_i).trans_eq (by
                  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
                    Finset.prod_pow_eq_pow_sum, hnT_sum_eq])
          _ ≤ ((nT : ℝ) ^ nT / ∏ i ∈ μT.support, ((μT i).factorial : ℝ)) *
                ∏ i ∈ μT.support, (6 * A * b i) ^ (μT i) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (pow_nonneg hnT_pos.le _)
                hfac_pos (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
                  fun i _ ↦ by exact_mod_cast (μT i).factorial_le_pow)) hb_prod_nn
          _ = ((nT : ℝ) ^ nT / (nT.factorial : ℝ) * (Finsupp.multinomial μT : ℝ)) *
                ∏ i ∈ μT.support, (6 * A * b i) ^ (μT i) := by
              congr 1; rw [← hsp, div_mul_eq_mul_div]; field_simp [hfac_pos.ne', hmn_ne]
          _ ≤ (Real.exp (nT : ℝ) * (Finsupp.multinomial μT : ℝ)) *
                ∏ i ∈ μT.support, (6 * A * b i) ^ (μT i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (Real.pow_div_factorial_le_exp (nT : ℝ) (Nat.cast_nonneg nT) nT)
                (Nat.cast_nonneg _)) hb_prod_nn
          _ = tailFactor μT := by
              dsimp [tailFactor, K0]
              rw [show Real.exp (nT : ℝ) = ∏ i ∈ μT.support, (Real.exp 1) ^ (μT i) by
                  rw [Finset.prod_pow_eq_pow_sum, hnT_sum_eq, ← Real.exp_nat_mul, mul_one],
                mul_comm (∏ i ∈ μT.support, _), mul_assoc, ← Finset.prod_mul_distrib]
              congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow]; congr 1; ring
  refine ⟨N₀, M₀, hM₀_nn, hM₀_sum, hpoly, fun hb_anti i j hiN hij ↦ ?_⟩
  let τ := Equiv.swap i j
  let φ : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) := fun δ ↦
    if δ i = 0 then δ.mapDomain τ else δ - Finsupp.single i 1 + Finsupp.single j 1
  have hcase : ∀ δ : ℕ →₀ ℕ, (φ δ) j = 0 ↔ δ i = 0 := fun δ ↦ by
    by_cases h0 : δ i = 0
    · dsimp [φ]; rw [ite_eq_left h0, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap,
        Equiv.swap_apply_right, h0]
    · dsimp [φ]; rw [ite_eq_right h0]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  have hφ_inj : Function.Injective φ := fun δ₁ δ₂ h ↦ by
    by_cases h1 : δ₁ i = 0
    · have h2 : δ₂ i = 0 := (hcase δ₂).mp ((congrArg (fun f : ℕ →₀ ℕ ↦ f j) h).symm.trans
        ((hcase δ₁).mpr h1))
      dsimp [φ] at h; rw [ite_eq_left h1, ite_eq_left h2] at h
      exact Finsupp.mapDomain_injective τ.injective h
    · have h2 : δ₂ i ≠ 0 := fun h20 ↦ h1 ((hcase δ₁).mp
        ((congrArg (fun f : ℕ →₀ ℕ ↦ f j) h).trans ((hcase δ₂).mpr h20)))
      have hrw : ∀ δ : ℕ →₀ ℕ, δ i ≠ 0 →
          Finsupp.single i 1 + (δ - Finsupp.single i 1 + Finsupp.single j 1) =
            Finsupp.single j 1 + δ := fun δ hδ ↦ by
        rw [← add_assoc, add_tsub_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hδ)), add_comm]
      dsimp [φ] at h; rw [ite_eq_right h1, ite_eq_right h2] at h
      exact add_left_cancel (by rw [← hrw δ₁ h1, ← hrw δ₂ h2, h])
  refine ⟨φ, hφ_inj, fun δ ↦ ?_⟩
  by_cases h0 : δ i = 0
  · let νR := Finsupp.single j 1 + δ; let νL := Finsupp.single i 1 + φ δ
    have hτN : ∀ k, N₀ ≤ τ k ↔ N₀ ≤ k := fun k ↦ by
      rcases eq_or_ne k i with rfl | hki; · simp [τ, hiN, hiN.trans hij.le]
      · rcases eq_or_ne k j with rfl | hkj; · simp [τ, hiN, hiN.trans hij.le]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hνL_eq : νL = νR.mapDomain τ := by
      dsimp [νL, νR, φ]; rw [ite_eq_left h0, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      simp [τ]
    have hhead_eq : ∏ k ∈ Finset.range N₀, headTerm (νR k) =
        ∏ k ∈ Finset.range N₀, headTerm (νL k) := Finset.prod_congr rfl fun k hk ↦ by
      have hki : k ≠ i := by linarith [Finset.mem_range.mp hk]
      have hkj : k ≠ j := by linarith [Finset.mem_range.mp hk]
      rw [hνL_eq, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne hki hkj]
    let μR := νR.filter (N₀ ≤ ·); let μL := νL.filter (N₀ ≤ ·)
    have hemb : μR = μL.mapDomain τ := by
      ext k; rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
      by_cases hkN : N₀ ≤ k
      · rw [Finsupp.filter_apply_pos _ _ hkN, Finsupp.filter_apply_pos _ _ ((hτN k).mpr hkN),
          hνL_eq, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
        exact congrArg (νR ·) (Equiv.swap_apply_self i j k).symm
      · rw [Finsupp.filter_apply_neg _ _ hkN, Finsupp.filter_apply_neg _ _ (mt (hτN k).mp hkN)]
    have hμL_j : μL j = 0 := by
      dsimp [μL, νL, φ]; rw [ite_eq_left h0, Finsupp.filter_apply_pos _ _ (hiN.trans hij.le)]
      simp [Finsupp.single_eq_of_ne hij.ne', Finsupp.mapDomain_equiv_apply, τ, h0]
    have hsupp_map : (μL.mapDomain τ).support = μL.support.map τ.toEmbedding := by
      ext k
      simp only [Finsupp.mem_support_iff, Finset.mem_map_equiv,
        Finsupp.mapDomain_equiv_apply]
    have hmn_eq : Finsupp.multinomial μR = Finsupp.multinomial μL := by
      rw [hemb, Finsupp.multinomial_eq, Finsupp.multinomial_eq, hsupp_map]
      have h1 := Nat.multinomial_spec (μL.support.map τ.toEmbedding) (μL.mapDomain τ)
      rw [Finset.sum_map, Finset.prod_map] at h1
      have hsum : ∑ k ∈ μL.support, (μL.mapDomain τ) (τ.toEmbedding k) = ∑ k ∈ μL.support, μL k :=
        Finset.sum_congr rfl fun k _ ↦ by
          change (μL.mapDomain τ) (τ k) = μL k
          rw [Finsupp.mapDomain_equiv_apply, τ.symm_apply_apply]
      have hprd : ∏ k ∈ μL.support, ((μL.mapDomain τ) (τ.toEmbedding k)).factorial =
          ∏ k ∈ μL.support, (μL k).factorial := Finset.prod_congr rfl fun k _ ↦ by
        change ((μL.mapDomain τ) (τ k)).factorial = (μL k).factorial
        rw [Finsupp.mapDomain_equiv_apply, τ.symm_apply_apply]
      exact Nat.mul_left_cancel (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
        (by rw [h1, hprd, hsum, ← Nat.multinomial_spec μL.support μL])
    change (∏ k ∈ Finset.range N₀, headTerm (νR k)) * tailFactor μR ≤
      (∏ k ∈ Finset.range N₀, headTerm (νL k)) * tailFactor μL
    rw [hhead_eq]; refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ hhead_nn _)
    dsimp [tailFactor]; rw [hmn_eq]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [show ∏ k ∈ μR.support, (K0 * b k) ^ (μR k) =
        ∏ k ∈ μL.support, (K0 * b (τ k)) ^ (μL k) from by
      conv_lhs => rw [hemb, hsupp_map, Finset.prod_map]
      exact Finset.prod_congr rfl fun k _ ↦ by
        change (K0 * b (τ k)) ^ ((μL.mapDomain τ) (τ k)) = (K0 * b (τ k)) ^ (μL k)
        rw [Finsupp.mapDomain_equiv_apply, τ.symm_apply_apply]]
    refine Finset.prod_le_prod₀
      (fun k _ ↦ pow_nonneg (mul_pos hK0_pos (hb_pos _)).le _) fun k hk ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · rw [show τ k = j from Equiv.swap_apply_left k j]
      exact pow_le_pow_left₀ (mul_pos hK0_pos (hb_pos j)).le
        (mul_le_mul_of_nonneg_left (hb_anti hij.le) hK0_pos.le) _
    · rcases eq_or_ne k j with rfl | hkj
      · exfalso; exact Finsupp.mem_support_iff.mp hk hμL_j
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · rw [show Finsupp.single i 1 + φ δ = Finsupp.single j 1 + δ by
      dsimp [φ]; rw [ite_eq_right h0, ← add_assoc,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0)), add_comm]]

private lemma exists_antitone_envelope_of_raw {p : ℝ} (hp0 : 0 < p) {N₀ : ℕ}
    {M₀ : (ℕ →₀ ℕ) → ℝ} (hM₀_nn : ∀ ν, 0 ≤ M₀ ν)
    (hM₀_sum : Summable (fun μ : ℕ →₀ ℕ ↦ (multiIndexProd μ : ℝ) * (M₀ μ) ^ p)) :
    ∃ d : (ℕ →₀ ℕ) → ℝ,
      (∀ ν, 0 ≤ d ν) ∧ (∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ) ∧ Summable (fun ν ↦ (d ν) ^ p) ∧
      (∀ ν, M₀ ν ≤ d ν) ∧
      ((∀ ⦃i j : ℕ⦄, N₀ ≤ i → i < j →
          ∃ φ : (ℕ →₀ ℕ) → (ℕ →₀ ℕ), Function.Injective φ ∧
            ∀ δ : ℕ →₀ ℕ, M₀ (Finsupp.single j 1 + δ) ≤ M₀ (Finsupp.single i 1 + φ δ)) →
        ∀ ⦃i j : ℕ⦄, i ≤ j → d (Finsupp.single j 1) ≤ d (Finsupp.single i 1)) := by
  classical
  have hprod_sum : Summable (fun q : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ (M₀ (q.1 + q.2)) ^ p) := by
    refine summable_of_sum_le (fun q ↦ Real.rpow_nonneg (hM₀_nn _) _)
      (c := ∑' μ : ℕ →₀ ℕ, (multiIndexProd μ : ℝ) * (M₀ μ) ^ p) fun S ↦ ?_
    calc ∑ q ∈ S, (M₀ (q.1 + q.2)) ^ p
        = ∑ μ ∈ S.image (fun q ↦ q.1 + q.2),
            ∑ q ∈ S with q.1 + q.2 = μ, (M₀ (q.1 + q.2)) ^ p :=
          (Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem _ hq) _).symm
      _ ≤ ∑ μ ∈ S.image (fun q ↦ q.1 + q.2), (multiIndexProd μ : ℝ) * (M₀ μ) ^ p :=
          Finset.sum_le_sum fun μ _ ↦ by
            rw [show ∑ q ∈ S with q.1 + q.2 = μ, (M₀ (q.1 + q.2)) ^ p =
                ((S.filter fun q ↦ q.1 + q.2 = μ).card : ℝ) * (M₀ μ) ^ p by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hM₀_nn _) _); norm_cast
            exact (Finset.card_le_card_of_injOn (fun q ↦ q.1)
              (fun q hq ↦ Finset.mem_Iic.mpr ((Finset.mem_filter.mp hq).2 ▸ le_self_add))
              fun q₁ hq₁ q₂ hq₂ h1 ↦ by
                dsimp only at h1
                exact Prod.ext h1 (add_left_cancel (show q₁.1 + q₁.2 = q₁.1 + q₂.2 by
                  rw [(Finset.mem_filter.mp hq₁).2, ← (Finset.mem_filter.mp hq₂).2, h1]))).trans_eq
              (card_Iic_eq_multiIndexProd μ)
      _ ≤ ∑' μ : ℕ →₀ ℕ, (multiIndexProd μ : ℝ) * (M₀ μ) ^ p := hM₀_sum.sum_le_tsum _
            fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hM₀_nn _) _)
  have hslice_sum : ∀ ν : ℕ →₀ ℕ, Summable (fun δ : ℕ →₀ ℕ ↦ (M₀ (ν + δ)) ^ p) := fun ν ↦
    hprod_sum.comp_injective (i := fun δ : ℕ →₀ ℕ ↦ (ν, δ)) fun _ _ h ↦ (Prod.mk.inj h).2
  have htsum_ν_sum : Summable (fun ν : ℕ →₀ ℕ ↦ ∑' δ : ℕ →₀ ℕ, (M₀ (ν + δ)) ^ p) := by
    refine summable_of_sum_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (hM₀_nn _) _)
      (c := ∑' q : (ℕ →₀ ℕ) × (ℕ →₀ ℕ), (M₀ (q.1 + q.2)) ^ p) fun S ↦ ?_
    rw [← Summable.tsum_finsetSum (fun ν _ ↦ hslice_sum ν)]
    exact (summable_sum fun ν _ ↦ hslice_sum ν).tsum_le_of_sum_le fun T ↦ by
      rw [Finset.sum_comm,
        ← Finset.sum_product (f := fun q : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ (M₀ (q.1 + q.2)) ^ p)]
      exact hprod_sum.sum_le_tsum (S ×ˢ T) fun _ _ ↦ Real.rpow_nonneg (hM₀_nn _) _
  let d₀ : (ℕ →₀ ℕ) → ℝ := fun ν ↦ (∑' δ : ℕ →₀ ℕ, (M₀ (ν + δ)) ^ p) ^ (1 / p)
  have hd₀_nn : ∀ ν, 0 ≤ d₀ ν :=
    fun _ ↦ Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hM₀_nn _) _) _
  have hd₀_sum : Summable (fun ν ↦ (d₀ ν) ^ p) := htsum_ν_sum.congr fun ν ↦ by
    dsimp [d₀]; rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hM₀_nn _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hd₀_ge : ∀ ν, M₀ ν ≤ d₀ ν := fun ν ↦ by
    have h0 : (M₀ ν) ^ p ≤ ∑' δ : ℕ →₀ ℕ, (M₀ (ν + δ)) ^ p := by
      simpa using (hslice_sum ν).le_tsum (0 : ℕ →₀ ℕ) fun _ _ ↦ Real.rpow_nonneg (hM₀_nn _) _
    calc M₀ ν = ((M₀ ν) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (hM₀_nn ν), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ d₀ ν := Real.rpow_le_rpow (Real.rpow_nonneg (hM₀_nn ν) _) h0 (by positivity)
  have hd₀_anti : ∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d₀ ν ≤ d₀ μ := fun μ ν hle ↦
    Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hM₀_nn _) _)
      (Summable.tsum_le_tsum_of_inj (fun δ ↦ (ν - μ) + δ) (add_right_injective _)
        (fun _ _ ↦ Real.rpow_nonneg (hM₀_nn _) _)
        (fun δ ↦ by rw [← add_assoc, add_tsub_cancel_of_le hle])
        (hslice_sum ν) (hslice_sum μ)) (by positivity)
  let headSup : ℕ → ℝ := fun i ↦ if hi : i ≤ N₀ then
    (Finset.Icc i N₀).sup' (Finset.nonempty_Icc.mpr hi) (fun k ↦ d₀ (Finsupp.single k 1))
    else d₀ (Finsupp.single i 1)
  let d : (ℕ →₀ ℕ) → ℝ := fun ν ↦
    if ν = 0 then max (d₀ 0) (headSup 0)
    else if h : ∃ i < N₀, ν = Finsupp.single i 1 then max (d₀ ν) (headSup h.choose) else d₀ ν
  have hsingle_inj := Finsupp.single_left_injective (α := ℕ) (b := (1 : ℕ)) one_ne_zero
  have hd_single : ∀ i : ℕ, d (Finsupp.single i 1) =
      if i < N₀ then headSup i else d₀ (Finsupp.single i 1) := fun i ↦ by
    have hne0 : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    by_cases hi : i < N₀
    · have hex : ∃ k < N₀, Finsupp.single i 1 = Finsupp.single k 1 := ⟨i, hi, rfl⟩
      dsimp [d]; rw [ite_eq_right hne0, dite_eq_left hex,
        hsingle_inj hex.choose_spec.2.symm, ite_eq_left hi]
      exact max_eq_right (by
        dsimp [headSup]; rw [dite_eq_left hi.le]
        exact Finset.le_sup' (fun k ↦ d₀ (Finsupp.single k 1))
          (Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩))
    · have hnex : ¬ ∃ k < N₀, Finsupp.single i 1 = Finsupp.single k 1 := by
        rintro ⟨k, hk, heq⟩; exact hi (hsingle_inj heq ▸ hk)
      dsimp [d]; rw [ite_eq_right hne0, dite_eq_right hnex, ite_eq_right hi]
  have hd_ge_d₀ : ∀ ν, d₀ ν ≤ d ν := fun ν ↦ by
    change d₀ ν ≤ if ν = 0 then max (d₀ 0) (headSup 0) else
      if h : ∃ i < N₀, ν = Finsupp.single i 1 then max (d₀ ν) (headSup h.choose) else d₀ ν
    split_ifs with h0 h1
    · rw [h0]; exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_rfl
  have hd_sum : Summable (fun ν ↦ (d ν) ^ p) :=
    (hd₀_sum.add (summable_of_ne_finset_zero (f := fun ν ↦ (d ν) ^ p - (d₀ ν) ^ p)
      (s := insert 0 ((Finset.range N₀).image (fun i ↦ Finsupp.single i (1 : ℕ))))
      fun ν hν ↦ by
        rw [Finset.mem_insert, Finset.mem_image, not_or] at hν
        have hnex : ¬ ∃ i < N₀, ν = Finsupp.single i 1 := by
          rintro ⟨i, hi, rfl⟩; exact hν.2 ⟨i, Finset.mem_range.mpr hi, rfl⟩
        rw [show d ν = d₀ ν by dsimp [d]; rw [ite_eq_right hν.1, dite_eq_right hnex],
          sub_self])).congr fun ν ↦ by ring
  have hheadSup_anti : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N₀ → headSup j ≤ headSup i := fun i j hij hjN ↦ by
    dsimp [headSup]; rw [dite_eq_left hjN, dite_eq_left (hij.trans hjN)]
    exact Finset.sup'_mono _ (Finset.Icc_subset_Icc_left hij) (Finset.nonempty_Icc.mpr hjN)
  have hd_anti : ∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ := fun μ ν hle ↦ by
    by_cases hν0 : ν = 0
    · have hμ0 : μ = 0 := le_antisymm (hν0 ▸ hle) (fun _ ↦ Nat.zero_le _); rw [hμ0, hν0]
    · by_cases hex : ∃ i < N₀, ν = Finsupp.single i 1
      · rcases hex with ⟨i, hi, rfl⟩
        rcases eq_or_ne μ 0 with rfl | hμ0
        · rw [hd_single i, ite_eq_left hi, show d 0 = max (d₀ 0) (headSup 0) from ite_eq_left rfl]
          exact (hheadSup_anti (Nat.zero_le i) hi.le).trans (le_max_right _ _)
        · have hμ_eq : μ = Finsupp.single i 1 := by
            ext k; by_cases hki : k = i
            · subst hki; have hk1 : μ k ≤ 1 := by simpa using hle k
              rcases Nat.eq_zero_or_pos (μ k) with hk0 | _
              · exfalso; apply hμ0; ext l; by_cases hlk : l = k; · subst hlk; exact hk0
                · exact Nat.eq_zero_of_le_zero
                    (by simpa [Finsupp.single_eq_of_ne hlk] using hle l)
              · rw [Finsupp.single_eq_same]; omega
            · have hle_k : μ k ≤ 0 := by simpa [Finsupp.single_eq_of_ne hki] using hle k
              rw [Finsupp.single_eq_of_ne hki, Nat.eq_zero_of_le_zero hle_k]
          rw [hμ_eq]
      · rw [show d ν = d₀ ν by dsimp [d]; rw [ite_eq_right hν0, dite_eq_right hex]]
        exact (hd₀_anti hle).trans (hd_ge_d₀ μ)
  refine ⟨d, fun ν ↦ (hd₀_nn ν).trans (hd_ge_d₀ ν), hd_anti, hd_sum,
    fun ν ↦ (hd₀_ge ν).trans (hd_ge_d₀ ν), fun htail i j hij ↦ ?_⟩
  have hd₀_tail : ∀ ⦃a b : ℕ⦄, N₀ ≤ a → a ≤ b →
      d₀ (Finsupp.single b 1) ≤ d₀ (Finsupp.single a 1) := fun a b ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    · obtain ⟨φ, hφ_inj, hφ_le⟩ := htail ha hlt
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hM₀_nn _) _)
        (Summable.tsum_le_tsum_of_inj φ hφ_inj (fun _ _ ↦ Real.rpow_nonneg (hM₀_nn _) _)
          (fun δ ↦ Real.rpow_le_rpow (hM₀_nn _) (hφ_le δ) hp0.le) (hslice_sum _) (hslice_sum _))
        (by positivity)
  rw [hd_single i, hd_single j]
  by_cases hj : j < N₀
  · rw [ite_eq_left hj, ite_eq_left (hij.trans_lt hj)]; exact hheadSup_anti hij hj.le
  · rw [ite_eq_right hj]; by_cases hi : i < N₀
    · rw [ite_eq_left hi]
      exact (hd₀_tail le_rfl (not_lt.mp hj)).trans (by
        dsimp [headSup]; rw [dite_eq_left hi.le]; exact Finset.le_sup'
          (fun k ↦ d₀ (Finsupp.single k 1)) (Finset.mem_Icc.mpr ⟨hi.le, le_rfl⟩))
    · rw [ite_eq_right hi]; exact hd₀_tail (not_lt.mp hi) hij

private lemma lp_add_half_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℕ → ℝ}
    (hz_nn : ∀ j, 0 ≤ z j) (hz_lp : InLpSeq p z) : InLpSeq p (fun j ↦ z j + (1 / 2 : ℝ) ^ j) := by
  have hgeom : Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ p) ^ j) := summable_geometric_of_lt_one
    (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hp0)
  rw [inLpSeq_def] at hz_lp ⊢
  refine ((hz_lp.congr fun j ↦ by rw [Real.norm_of_nonneg (hz_nn j)]).add hgeom).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j ↦ ?_
  rw [Real.norm_of_nonneg (add_nonneg (hz_nn j) (by positivity))]
  refine (Real.rpow_add_le_add_rpow (hz_nn j) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j)
    hp0.le hp1.le).trans_eq ?_
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ p), ← Real.rpow_mul (by norm_num), mul_comm p (j : ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma majorant_from_bplus {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b bplus : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hbp_pos : ∀ j, 0 < bplus j) (hble : ∀ j, b j ≤ bplus j)
    (hbp_lp : InLpSeq p bplus) :
    ∃ d : (ℕ →₀ ℕ) → ℝ,
      (∀ ν, 0 ≤ d ν) ∧ (∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ) ∧
      (Antitone bplus → ∀ ⦃i j : ℕ⦄, i ≤ j → d (Finsupp.single j 1) ≤ d (Finsupp.single i 1)) ∧
      Summable (fun ν ↦ (d ν) ^ p) ∧
      (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        {f : UnitCubeInf → V}, InHoloClass b f → ∀ ν : ℕ →₀ ℕ,
          (legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ ≤ d ν ∧
            legendreWeight ν * ‖legendreCoeff f ν‖ ≤ d ν) := by
  obtain ⟨N₀, M₀, hM₀_nn, hM₀_sum, hpoly, htail⟩ :=
    exists_raw_majorant_polyellipse hp0 hp1 hbp_pos hbp_lp
  obtain ⟨d, hd_nn, hd_anti, hd_sum, hd_ge, hd_coord⟩ :=
    exists_antitone_envelope_of_raw hp0 (N₀ := N₀) hM₀_nn hM₀_sum
  refine ⟨d, hd_nn, hd_anti, fun ha ↦ hd_coord (htail ha), hd_sum, fun {V} _ _ _ {f} hf ν ↦ ?_⟩
  obtain ⟨ρ, hρ1, hρ_supp, hρ_sum, hρ_le, hM₀_le⟩ := hpoly ν
  have hc_le := norm_legendreCoeff_le_of_inHoloClass (fun j ↦ (hbp_pos j).le)
    (hf.mono hb hble) ν hρ1 hρ_supp hρ_sum hρ_le
  have h1 : (legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ ≤ d ν :=
    ((mul_le_mul_of_nonneg_left hc_le (Real.rpow_nonneg (legendreWeight_pos ν).le _)).trans
      hM₀_le).trans (hd_ge ν)
  have hw_le : legendreWeight ν ≤ (legendreWeight ν) ^ (2 / p) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_legendreWeight ν)
      ((one_le_div hp0).mpr (by linarith))
  exact ⟨h1, (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)).trans h1⟩

/-- **Universal antitone `ℓ^p` majorant for Legendre coefficients**: for `0 < p < 1` and
`b ∈ ℓ^p(ℕ)` (`b ≥ 0`), there exists a nonnegative antitone multi-index sequence `d ∈ ℓ^p`
(depending only on `p` and `b`) such that
`(legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ ≤ d ν` (and hence
`legendreWeight ν * ‖legendreCoeff f ν‖ ≤ d ν`) for every Banach space `V` and every
`f ∈ InHoloClass b`. -/
theorem exists_antitone_majorant_legendreCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ d : (ℕ →₀ ℕ) → ℝ,
      (∀ ν, 0 ≤ d ν) ∧ (∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ) ∧
      Summable (fun ν ↦ (d ν) ^ p) ∧
      (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        {f : UnitCubeInf → V}, InHoloClass b f → ∀ ν : ℕ →₀ ℕ,
          (legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ ≤ d ν ∧
            legendreWeight ν * ‖legendreCoeff f ν‖ ≤ d ν) := by
  obtain ⟨d, hd1, hd2, _, hd3, hd4⟩ := majorant_from_bplus hp0 hp1 hb
    (fun j ↦ add_pos_of_nonneg_of_pos (hb j) (by positivity))
    (fun j ↦ le_add_of_nonneg_right (by positivity)) (lp_add_half_pow hp0 hp1 hb hb_lp)
  exact ⟨d, hd1, hd2, hd3, hd4⟩

/-- **Universal coordinate-monotone (anchored) `ℓ^p` majorant for Legendre coefficients**: when
`b ∈ ℓ^p_M(ℕ)` (`0 < p < 1`, `b ≥ 0`), the universal antitone `ℓ^p` majorant `d` additionally
satisfies coordinate monotonicity `i ≤ j → d (e_j) ≤ d (e_i)`. -/
theorem exists_anchored_majorant_legendreCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ d : (ℕ →₀ ℕ) → ℝ,
      (∀ ν, 0 ≤ d ν) ∧ (∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ) ∧
      (∀ ⦃i j : ℕ⦄, i ≤ j → d (Finsupp.single j 1) ≤ d (Finsupp.single i 1)) ∧
      Summable (fun ν ↦ (d ν) ^ p) ∧
      (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        {f : UnitCubeInf → V}, InHoloClass b f → ∀ ν : ℕ →₀ ℕ,
          (legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ ≤ d ν ∧
            legendreWeight ν * ‖legendreCoeff f ν‖ ≤ d ν) := by
  let bt := minimalMonotoneMajorant b; have hbt_nn := minimalMonotoneMajorant_nonneg b
  have hbp_anti : Antitone (fun j ↦ bt j + (1 / 2 : ℝ) ^ j) := fun _ _ hij ↦ add_le_add
    (antitone_minimalMonotoneMajorant hb_mon.1 hij)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)
  obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := majorant_from_bplus hp0 hp1 hb
    (fun j ↦ add_pos_of_nonneg_of_pos (hbt_nn j) (by positivity))
    (fun j ↦ ((le_abs_self (b j)).trans (abs_le_minimalMonotoneMajorant hb_mon.1 j)).trans
      (le_add_of_nonneg_right (by positivity)))
    (lp_add_half_pow hp0 hp1 hbt_nn hb_mon.2)
  exact ⟨d, hd1, hd2, hd3 hbp_anti, hd4, hd5⟩

/-- **Uniform weighted `ℓ^p_u` membership of Legendre coefficients**: for `0 < p < 1` and
`b ∈ ℓ^p(ℕ)` (`b ≥ 0`), there exists `C > 0` such that `legendreCoeff f ∈ ℓ^p_u` with
`weightedLpNorm p legendreWeight (legendreCoeff f) ≤ C` uniformly for all `f ∈ InHoloClass b`. -/
theorem inWeightedLp_legendreCoeff_of_inHoloClass {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {f : UnitCubeInf → V}, InHoloClass b f →
        InWeightedLp p legendreWeight (legendreCoeff f) ∧
          weightedLpNorm p legendreWeight (legendreCoeff f) ≤ C := by
  obtain ⟨d, hd_nn, _, hd_sum, hd_maj⟩ := exists_antitone_majorant_legendreCoeff hp0 hp1 hb hb_lp
  let Ssum : ℝ := ∑' ν : ℕ →₀ ℕ, (d ν) ^ p; let C : ℝ := 1 + Ssum ^ (1 / p)
  have hC_pos : 0 < C := by
    have : 0 ≤ Ssum ^ (1 / p) :=
      Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) p) (1 / p)
    linarith
  refine ⟨C, hC_pos, fun {V} _ _ _ {f} hf ↦ ?_⟩
  have hterm_le : ∀ ν : ℕ →₀ ℕ,
      (legendreWeight ν) ^ (2 - p) * ‖legendreCoeff f ν‖ ^ p ≤ (d ν) ^ p := fun ν ↦ by
    calc (legendreWeight ν) ^ (2 - p) * ‖legendreCoeff f ν‖ ^ p
        ≤ (legendreWeight ν) ^ (2 : ℝ) * ‖legendreCoeff f ν‖ ^ p := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (one_le_legendreWeight ν) (by linarith))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ((legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖) ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg (legendreWeight_pos ν).le _) (norm_nonneg _),
            ← Real.rpow_mul (legendreWeight_pos ν).le, div_mul_cancel₀ _ hp0.ne']
      _ ≤ (d ν) ^ p := Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg (legendreWeight_pos ν).le _) (norm_nonneg _))
          (hd_maj hf ν).1 hp0.le
  have hsum_w := hd_sum.of_nonneg_of_le (fun ν ↦ mul_nonneg
    (Real.rpow_nonneg (legendreWeight_pos ν).le _) (Real.rpow_nonneg (norm_nonneg _) _)) hterm_le
  refine ⟨(inWeightedLp_def _ _ _).mpr hsum_w, ?_⟩
  rw [weightedLpNorm_def]
  exact (Real.rpow_le_rpow (tsum_nonneg fun ν ↦ mul_nonneg
      (Real.rpow_nonneg (legendreWeight_pos ν).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (hsum_w.tsum_le_tsum hterm_le hd_sum) (by positivity)).trans (by dsimp [C, Ssum]; linarith)

end AntitoneMajorants

/-! ### 2. Absolute, Pointwise, and Uniform Convergence of Legendre Expansions -/

section UniformConvergence

/-- **Absolute `L^∞`-weighted summability of Legendre coefficients**: for `0 < p < 1`,
`b ∈ ℓ^p(ℕ)` (`b ≥ 0`), and `f ∈ InHoloClass b`, `∑' ν, legendreWeight ν * ‖legendreCoeff f ν‖`
converges. -/
theorem summable_legendreWeight_mul_norm_legendreCoeff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) {f : UnitCubeInf → V} (hf : InHoloClass b f) :
    Summable (fun ν : ℕ →₀ ℕ ↦ legendreWeight ν * ‖legendreCoeff f ν‖) := by
  obtain ⟨d, hd_nn, _, hd_sum, hd_maj⟩ := exists_antitone_majorant_legendreCoeff hp0 hp1 hb hb_lp
  have hd_l1 : Summable d := (((inLpSeq_def p d).mpr (hd_sum.congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν)])).mono_exponent hp0 hp1.le).congr fun ν ↦ by
      rw [Real.norm_of_nonneg (hd_nn ν), Real.rpow_one]
  exact hd_l1.of_nonneg_of_le (fun ν ↦ mul_nonneg (legendreWeight_pos ν).le (norm_nonneg _))
    fun ν ↦ (hd_maj hf ν).2

private lemma eq_zero_of_continuous_of_integral_sq_eq_zero {h : UnitCubeInf → ℝ}
    (hh_cont : Continuous h) (hh_nn : ∀ y, 0 ≤ h y)
    (hh_int : ∫ y, h y ∂uniformCubeMeasure = 0) : ∀ y, h y = 0 := by
  intro y₀; by_contra hne
  let ε := h y₀ / 2
  have hy₀_pos : 0 < h y₀ := lt_of_le_of_ne (hh_nn y₀) (Ne.symm hne)
  have hε : 0 < ε := half_pos hy₀_pos
  obtain ⟨I, u, hu_open, hpi_sub⟩ := isOpen_pi_iff.mp
    (isOpen_lt (continuous_const : Continuous fun _ : UnitCubeInf ↦ ε) hh_cont) y₀
    (show ε < h y₀ from half_lt_self hy₀_pos)
  have hbox : ∀ i ∈ I, ∃ a b : ℝ, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      {x : Set.Icc (-1 : ℝ) 1 | a ≤ x.1 ∧ x.1 ≤ b} ⊆ u i := fun i hi ↦ by
    obtain ⟨r, _, hball⟩ := Metric.isOpen_iff.mp (hu_open i hi).1 (y₀ i) (hu_open i hi).2
    let yi := (y₀ i).1; have hyi := (y₀ i).2
    refine ⟨max (-1) (yi - r / 2), min 1 (yi + r / 2), le_max_left _ _, ?_, min_le_left _ _,
      fun x hx ↦ hball (Metric.mem_ball.mpr (by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right (-1) (yi - r / 2)).trans hx.1],
          by linarith [hx.2.trans (min_le_right 1 (yi + r / 2))]⟩))⟩
    by_cases hneg1 : yi = -1
    · rw [hneg1, max_eq_left (by linarith)]; exact lt_min (by norm_num) (by linarith)
    · exact (max_lt (lt_of_le_of_ne hyi.1 (Ne.symm hneg1)) (by linarith)).trans_le
        (le_min hyi.2 (by linarith))
  choose aFn bFn ha_ge hab hb_le hsub_u using hbox
  let t : ℕ → Set (Set.Icc (-1 : ℝ) 1) := fun i ↦
    if hi : i ∈ I then {x : Set.Icc (-1 : ℝ) 1 | aFn i hi ≤ x.1 ∧ x.1 ≤ bFn i hi} else Set.univ
  have ht_meas : ∀ i ∈ I, MeasurableSet (t i) := fun i hi ↦ by
    dsimp [t]; rw [dite_eq_left hi]
    exact ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)).measurableSet
  have ht_pos : ∀ i ∈ I, 0 < uniformIntervalMeasure (t i) := fun i hi ↦ by
    dsimp [t]; rw [dite_eq_left hi, uniformIntervalMeasure_def, smul_apply,
      (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).comap_apply]
    have himg : Subtype.val '' {x : Set.Icc (-1 : ℝ) 1 | aFn i hi ≤ x.1 ∧ x.1 ≤ bFn i hi} =
        Set.Icc (aFn i hi) (bFn i hi) := by
      ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦
        ⟨⟨v, (ha_ge i hi).trans hv.1, hv.2.trans (hb_le i hi)⟩, hv, rfl⟩⟩
    rw [himg, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i hi))).ne'
  let Bset : Set UnitCubeInf := (I : Set ℕ).pi t
  have hB_pos : 0 < uniformCubeMeasure Bset := by
    rw [uniformCubeMeasure_def, Measure.infinitePi_pi _ ht_meas]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (ht_pos i hi).ne')
  have hh_int' := integrable_compact (μ := uniformCubeMeasure) hh_cont
  have hge1 := setIntegral_ge_of_const_le (MeasurableSet.pi I.countable_toSet ht_meas)
    (measure_ne_top _ _) (fun y hy ↦ (hpi_sub fun i hi ↦ by
      have hti := hy i (Finset.mem_coe.mp hi); dsimp [t] at hti
      rw [dite_eq_left (Finset.mem_coe.mp hi)] at hti
      exact hsub_u i (Finset.mem_coe.mp hi) hti).le) hh_int'.integrableOn
  have hge2 := setIntegral_le_integral (s := Bset) hh_int' (Eventually.of_forall hh_nn)
  have hB_real : 0 < uniformCubeMeasure.real Bset :=
    ENNReal.toReal_pos hB_pos.ne' (measure_ne_top _ _)
  rw [smul_eq_mul] at hge1
  change uniformCubeMeasure.real Bset * ε ≤ ∫ x in Bset, h x ∂uniformCubeMeasure at hge1
  linarith [mul_pos hB_real hε]

/-- **Pointwise Legendre series expansion (`HasSum`) on `UnitCubeInf`**: for any Hilbert space
`V`, `0 < p < 1`, `b ∈ ℓ^p(ℕ)` (`b ≥ 0`), and `f ∈ InHoloClass b`, the Legendre series converges
to `f y` at every point `y ∈ UnitCubeInf`. -/
theorem hasSum_legendreSeries_of_inHoloClass {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) {f : UnitCubeInf → V} (hf : InHoloClass b f)
    (y : UnitCubeInf) :
    HasSum (fun ν : ℕ →₀ ℕ ↦ legendreMultiCube ν y • legendreCoeff f ν) (f y) := by
  have hsum_w := summable_legendreWeight_mul_norm_legendreCoeff hp0 hp1 hb hb_lp hf
  let term : (ℕ →₀ ℕ) → UnitCubeInf → V := fun ν z ↦ legendreMultiCube ν z • legendreCoeff f ν
  have hterm_le : ∀ (ν : ℕ →₀ ℕ) (z : UnitCubeInf),
      ‖term ν z‖ ≤ legendreWeight ν * ‖legendreCoeff f ν‖ := fun ν z ↦ by
    dsimp [term]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_legendreMultiCube_le ν z) (norm_nonneg _)
  let g : UnitCubeInf → V := fun z ↦ ∑' ν, term ν z
  have hg_cont : Continuous g := continuous_tsum
    (fun ν ↦ (continuous_legendreMultiCube ν).smul continuous_const) hsum_w hterm_le
  have htu_g : TendstoUniformly (fun (S : Finset (ℕ →₀ ℕ)) (z : UnitCubeInf) ↦
      legendrePartialSum S (legendreCoeff f) z) g atTop := by
    simpa only [legendrePartialSum_def] using
      tendstoUniformly_tsum (u := fun ν ↦ legendreWeight ν * ‖legendreCoeff f ν‖) hsum_w hterm_le
  have hg_coeff : ∀ μ : ℕ →₀ ℕ, legendreCoeff g μ = legendreCoeff f μ := fun μ ↦ by
    rw [eq_comm]; apply eq_of_forall_dist_le; intro ε hε
    let wμ := max (legendreWeight μ) 1
    have hwμ_pos : 0 < wμ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hball : ∀ᶠ S : Finset (ℕ →₀ ℕ) in atTop,
        ∀ z : UnitCubeInf, dist (g z) (legendrePartialSum S (legendreCoeff f) z) < ε / wμ := by
      rw [Metric.tendstoUniformly_iff] at htu_g
      filter_upwards [htu_g (ε / wμ) (div_pos hε hwμ_pos)] with S hS z; exact hS z
    obtain ⟨S, hS_dist, hμS⟩ := (hball.and (eventually_ge_atTop ({μ} : Finset (ℕ →₀ ℕ)))).exists
    rw [dist_eq_norm, ← (by rw [legendreCoeff_legendrePartialSum,
        ite_eq_left (hμS (Finset.mem_singleton_self μ))] :
        legendreCoeff (legendrePartialSum S (legendreCoeff f)) μ = legendreCoeff f μ),
      legendreCoeff_def, legendreCoeff_def]
    have hi1 : Integrable (fun z : UnitCubeInf ↦
        legendreMultiCube μ z • legendrePartialSum S (legendreCoeff f) z) uniformCubeMeasure :=
      integrable_compact ((continuous_legendreMultiCube μ).smul
        (continuous_legendrePartialSum S (legendreCoeff f)))
    have hi2 : Integrable (fun z : UnitCubeInf ↦ legendreMultiCube μ z • g z)
        uniformCubeMeasure := integrable_compact ((continuous_legendreMultiCube μ).smul hg_cont)
    rw [show ∫ z : UnitCubeInf, legendreMultiCube μ z • legendrePartialSum S (legendreCoeff f) z
          ∂uniformCubeMeasure -
        ∫ z : UnitCubeInf, legendreMultiCube μ z • g z ∂uniformCubeMeasure =
        ∫ z : UnitCubeInf, legendreMultiCube μ z •
          (legendrePartialSum S (legendreCoeff f) z - g z) ∂uniformCubeMeasure by
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev, ← dist_eq_norm]
      calc |legendreMultiCube μ z| * dist (g z) (legendrePartialSum S (legendreCoeff f) z)
          ≤ wμ * (ε / wμ) := mul_le_mul ((abs_legendreMultiCube_le μ z).trans (le_max_left _ _))
            (hS_dist z).le dist_nonneg hwμ_pos.le
        _ = ε := mul_div_cancel₀ ε hwμ_pos.ne')).trans_eq (by simp)
  have hdiff_coeff : ∀ μ : ℕ →₀ ℕ, legendreCoeff (fun z ↦ f z - g z) μ = 0 := fun μ ↦ by
    have hi1 : Integrable (fun z : UnitCubeInf ↦ legendreMultiCube μ z • f z)
        uniformCubeMeasure :=
      integrable_compact ((continuous_legendreMultiCube μ).smul (continuous_of_inHoloClass hf))
    have hi2 : Integrable (fun z : UnitCubeInf ↦ legendreMultiCube μ z • g z)
        uniformCubeMeasure := integrable_compact ((continuous_legendreMultiCube μ).smul hg_cont)
    rw [legendreCoeff_def, show (fun z : UnitCubeInf ↦ legendreMultiCube μ z • (f z - g z)) =
        fun z : UnitCubeInf ↦ legendreMultiCube μ z • f z - legendreMultiCube μ z • g z from
          funext fun z ↦ smul_sub _ _ _,
      integral_sub hi1 hi2, ← legendreCoeff_def, ← legendreCoeff_def, hg_coeff μ, sub_self]
  have hparseval := parseval_legendre_of_continuous ((continuous_of_inHoloClass hf).sub hg_cont)
  change ∫ y, ‖f y - g y‖ ^ 2 ∂uniformCubeMeasure =
    ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff (fun z ↦ f z - g z) ν‖ ^ 2 at hparseval
  rw [show (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff (fun z ↦ f z - g z) ν‖ ^ 2) = 0 by simp [hdiff_coeff]]
    at hparseval
  have hfy : f y = g y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (eq_zero_of_continuous_of_integral_sq_eq_zero
      (((continuous_of_inHoloClass hf).sub hg_cont).norm.pow 2)
      (fun _ ↦ sq_nonneg _) hparseval y)))
  exact hfy ▸ (Summable.of_norm_bounded hsum_w (fun ν ↦ hterm_le ν y)).hasSum

/-- **Uniform `L^∞` Legendre truncation bound**: for any Hilbert space `V`, `0 < p < 1`,
`b ∈ ℓ^p(ℕ)` (`b ≥ 0`), `f ∈ InHoloClass b`, finite index set `S`, and `y ∈ UnitCubeInf`,
`‖f y - legendrePartialSum S (legendreCoeff f) y‖ ≤ ∑' ν, if ν ∈ S then 0 else u_ν ‖c_ν‖`. -/
theorem norm_sub_legendrePartialSum_le_tsum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) {f : UnitCubeInf → V} (hf : InHoloClass b f)
    (S : Finset (ℕ →₀ ℕ)) (y : UnitCubeInf) :
    ‖f y - legendrePartialSum S (legendreCoeff f) y‖ ≤
      ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ := by
  classical
  have hsum_w := summable_legendreWeight_mul_norm_legendreCoeff hp0 hp1 hb hb_lp hf
  let term : (ℕ →₀ ℕ) → V := fun ν ↦ legendreMultiCube ν y • legendreCoeff f ν
  let tail : (ℕ →₀ ℕ) → V := fun ν ↦ if ν ∈ S then 0 else term ν
  have htail_le : ∀ ν, ‖tail ν‖ ≤ if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ :=
    fun ν ↦ by
      dsimp [tail]; split_ifs; · simp
      · dsimp [term]; rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_legendreMultiCube_le ν y) (norm_nonneg _)
  have hdom_tail :
      Summable (fun ν ↦ if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖) :=
    hsum_w.of_nonneg_of_le (fun ν ↦ by
      by_cases h : ν ∈ S <;> [simp [h];
        simp [h, mul_nonneg (legendreWeight_pos ν).le (norm_nonneg _)]])
      fun ν ↦ by by_cases h : ν ∈ S <;>
        [simp [h, mul_nonneg (legendreWeight_pos ν).le (norm_nonneg _)]; simp [h]]
  have htail_sum : Summable tail := Summable.of_norm_bounded hdom_tail htail_le
  have hfin_sum : Summable (fun ν ↦ if ν ∈ S then term ν else 0) :=
    summable_of_ne_finset_zero (s := S) fun ν hν ↦ ite_eq_right hν
  have hsplit : ∑' ν, term ν = legendrePartialSum S (legendreCoeff f) y + ∑' ν, tail ν := by
    rw [show (fun ν ↦ term ν) = fun ν ↦ (if ν ∈ S then term ν else 0) + tail ν from
        funext fun ν ↦ by dsimp [tail]; split_ifs <;> simp,
      hfin_sum.tsum_add htail_sum, tsum_eq_sum (s := S) (fun ν hν ↦ ite_eq_right hν)]
    congr 1; rw [legendrePartialSum_def]; exact Finset.sum_congr rfl fun ν hν ↦ ite_eq_left hν
  have htail_norm : Summable (fun ν ↦ ‖tail ν‖) :=
    hdom_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
  rw [(hasSum_legendreSeries_of_inHoloClass hp0 hp1 hb hb_lp hf y).tsum_eq.symm, hsplit,
    add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm htail_norm).trans (htail_norm.tsum_le_tsum htail_le hdom_tail)

/-- **Uniform convergence of finite Legendre partial sums on `UnitCubeInf`** along the filter of
finite multi-index sets `atTop`. -/
theorem legendrePartialSum_tendsto_uniform {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) {f : UnitCubeInf → V} (hf : InHoloClass b f) :
    TendstoUniformly (fun (S : Finset (ℕ →₀ ℕ)) (y : UnitCubeInf) ↦
      legendrePartialSum S (legendreCoeff f) y) f atTop := by
  have hsum_w := summable_legendreWeight_mul_norm_legendreCoeff hp0 hp1 hb hb_lp hf
  let fterm : (ℕ →₀ ℕ) → UnitCubeInf → V :=
    fun ν y ↦ legendreMultiCube ν y • legendreCoeff f ν
  rw [← tendstoUniformlyOn_univ]
  have htu := tendstoUniformlyOn_tsum (s := (Set.univ : Set UnitCubeInf)) hsum_w (f := fterm)
    fun ν y _ ↦ by
      dsimp [fterm]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_legendreMultiCube_le ν y) (norm_nonneg _)
  rw [show (fun y : UnitCubeInf ↦ ∑' ν : ℕ →₀ ℕ, fterm ν y) = f from
    funext fun y ↦ (hasSum_legendreSeries_of_inHoloClass hp0 hp1 hb hb_lp hf y).tsum_eq] at htu
  exact htu.congr
    (Eventually.of_forall fun S y _ ↦ (legendrePartialSum_def S (legendreCoeff f) y).symm)

end UniformConvergence

end Papers.arxiv_2404_03761

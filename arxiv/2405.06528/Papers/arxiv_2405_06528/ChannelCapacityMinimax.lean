module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v1), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.ChannelCapacity

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Strong Minimax Duality and Gaussian Attainment for Compound Channel Capacity

Full strong minimax duality and Gaussian worst-case noise attainment for Section II.B and
Appendix B of `arXiv:2405.06528v1`, proved strictly under standard Lean axioms:

1. **Lemma II.4 strong minimax duality** (`\label{lem:cdual}`, `\eqref{eq:wccap}` Eq. `(14)` =
   `\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)` = `\eqref{eq:app_cap_dual}` Eq. `(52)`):
   `primalCompoundCapacity_eq_dualCompoundCapacity` and
   `primalCompoundCapacity_eq_markovDualCompoundCapacity`, proved via Kneser's minimax theorem on
   the weakly compact convex 2-Wasserstein ball $\mathcal{W}_r(P_\circ)$ against finitely supported
   power-constrained inputs and weak lower semicontinuity of Kullback–Leibler divergence.
2. **Theorem II.3 strong minimax duality and Gaussian attainment** (`\label{th:main_cap}`,
   `\eqref{eq:capsup2}` Eq. `(18)`): `primalCompoundCapacity_multivariateGaussian_eq`,
   `exists_gaussian_attains_dualCompoundCapacity`, and
   `exists_gaussian_attains_primalCompoundCapacity`.
3. **Non-vacuity witness** (`compoundChannelCapacity_nonvacuity_fin_two`): concrete two-dimensional
   channel witnessing all standing hypotheses with finite, strictly positive compound capacity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2405_06528

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### 1. Kneser's minimax theorem via finite-dimensional Hahn–Banach separation -/

private lemma exists_concave_comb {α β : Type*} {K : Set α} {U : Set β} {F : α → β → ℝ}
    (hconc : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ x ∈ U, ∀ z ∈ K, (1 - t) * F z x₁ + t * F z x₂ ≤ F z x) :
    ∀ {m : ℕ} (_ : 0 < m) (x : Fin m → β) (_ : ∀ i, x i ∈ U) (p : Fin m → ℝ)
      (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1),
      ∃ xStar ∈ U, ∀ z ∈ K, ∑ i, p i * F z (x i) ≤ F z xStar
  | 0, hm, _, _, _, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, x, hx, p, _, hp1 => by
      refine ⟨x 0, hx 0, fun z _ ↦ ?_⟩
      simp only [Fin.sum_univ_one] at hp1 ⊢
      rw [hp1, one_mul]
  | m + 2, _, x, hx, p, hp0, hp1 => by
      set s : ℝ := ∑ i : Fin (m + 1), p i.castSucc
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hp0 i.castSucc
      have hsplit : s + p (Fin.last (m + 1)) = 1 := by
        simpa only [s, Fin.sum_univ_castSucc] using hp1
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · have hp_zero : ∀ i : Fin (m + 1), p i.castSucc = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp0 j.castSucc).mp hs_zero.symm
            i (Finset.mem_univ i)
        have hplast : p (Fin.last (m + 1)) = 1 := by linarith
        refine ⟨x (Fin.last (m + 1)), hx (Fin.last (m + 1)), fun z _ ↦ ?_⟩
        rw [Fin.sum_univ_castSucc, hplast, one_mul,
          Finset.sum_eq_zero fun i _ ↦ by rw [hp_zero i, zero_mul], zero_add]
      · let q : Fin (m + 1) → ℝ := fun i ↦ p i.castSucc / s
        have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (hp0 i.castSucc) hs_pos.le
        have hq1 : ∑ i : Fin (m + 1), q i = 1 := by
          simp only [q, ← Finset.sum_div]; exact div_self hs_pos.ne'
        obtain ⟨x₁, hx₁, hx₁_le⟩ := exists_concave_comb hconc (Nat.succ_pos m)
          (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc) q hq0 hq1
        set t : ℝ := p (Fin.last (m + 1))
        have ht0 : 0 ≤ t := hp0 (Fin.last (m + 1))
        have ht1 : t ≤ 1 := by linarith
        obtain ⟨xStar, hxStar, hStar⟩ := hconc x₁ hx₁ (x (Fin.last (m + 1)))
          (hx (Fin.last (m + 1))) t ⟨ht0, ht1⟩
        refine ⟨xStar, hxStar, fun z hz ↦ ?_⟩
        have hsum_q : ∑ i : Fin (m + 1), p i.castSucc * F z (x i.castSucc) =
            (1 - t) * ∑ i : Fin (m + 1), q i * F z (x i.castSucc) := by
          have h1t : 1 - t = s := by linarith
          rw [h1t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [q]; field_simp [hs_pos.ne']
        rw [Fin.sum_univ_castSucc, hsum_q]
        calc (1 - t) * ∑ i : Fin (m + 1), q i * F z (x i.castSucc) +
                t * F z (x (Fin.last (m + 1)))
            ≤ (1 - t) * F z x₁ + t * F z (x (Fin.last (m + 1))) :=
              add_le_add (mul_le_mul_of_nonneg_left (hx₁_le z hz) (by linarith)) le_rfl
          _ ≤ F z xStar := hStar z hz

private lemma kneser_minimax_le {α β : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hKne : K.Nonempty)
    {U : Set β} {F : α → β → ℝ}
    (hLSC : ∀ x ∈ U, LowerSemicontinuous fun z ↦ F z x)
    (hconv : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ z ∈ K, ∀ x ∈ U, F z x ≤ (1 - t) * F z₁ x + t * F z₂ x)
    (hconc : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ x ∈ U, ∀ z ∈ K, (1 - t) * F z x₁ + t * F z x₂ ≤ F z x)
    {c : ℝ} (hsup : ∀ x ∈ U, ∃ z ∈ K, F z x ≤ c) :
    ∃ z ∈ K, ∀ x ∈ U, F z x ≤ c := by
  classical
  by_contra hno
  push Not at hno
  have hcov : K ⊆ ⋃ x ∈ U, (fun z ↦ F z x) ⁻¹' Ioi c := fun z hz ↦ by
    obtain ⟨x, hxU, hlt⟩ := hno z hz
    exact Set.mem_biUnion hxU hlt
  obtain ⟨s₀, hs₀U, hs₀_fin, hscov⟩ := hK.elim_finite_subcover_image
    (fun x hx ↦ (hLSC x hx).isOpen_preimage c) hcov
  let s : Finset β := hs₀_fin.toFinset
  have hsU : ∀ y ∈ s, y ∈ U := fun y hy ↦ hs₀U (hs₀_fin.mem_toFinset.mp hy)
  have hs_ne : s.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hKne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hscov hz₀)
    exact ⟨y, hs₀_fin.mem_toFinset.mpr hy⟩
  let m : ℕ := s.card
  have hm : 0 < m := Finset.card_pos.mpr hs_ne
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let x : Fin m → β := fun i ↦ (e i).1
  have hxU : ∀ i, x i ∈ U := fun i ↦ hsU (e i).1 (e i).2
  have hfin_cov : ∀ z ∈ K, ∃ i : Fin m, c < F z (x i) := fun z hz ↦ by
    obtain ⟨y, hy, hlt⟩ := Set.mem_iUnion₂.mp (hscov hz)
    refine ⟨e.symm ⟨y, hs₀_fin.mem_toFinset.mpr hy⟩, ?_⟩
    simp only [Set.mem_preimage, Set.mem_Ioi] at hlt
    simpa only [x, Equiv.apply_symm_apply] using hlt
  let O : ℕ → Set α := fun n ↦ ⋃ i : Fin m, (fun z ↦ F z (x i)) ⁻¹' Ioi (c + ((n : ℝ) + 1)⁻¹)
  have hO_open : ∀ n, IsOpen (O n) := fun n ↦
    isOpen_iUnion fun i ↦ (hLSC (x i) (hxU i)).isOpen_preimage _
  have hO_cov : K ⊆ ⋃ n : ℕ, O n := fun z hz ↦ by
    obtain ⟨i, hi⟩ := hfin_cov z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hi)
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [one_div] at hn; linarith
  obtain ⟨t, htcov⟩ := hK.elim_finite_subcover O hO_open hO_cov
  let N : ℕ := t.sup id
  let δ : ℝ := ((N : ℝ) + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hgap : ∀ z ∈ K, ∃ i : Fin m, c + δ < F z (x i) := fun z hz ↦ by
    obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.mp (htcov hz)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzn
    simp only [Set.mem_preimage, Set.mem_Ioi] at hi
    have hnN : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hn)
    have hδ_le : δ ≤ ((n : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    exact ⟨i, by linarith⟩
  let C : Set (Fin m → ℝ) := {v | ∃ z ∈ K, ∀ i, F z (x i) ≤ v i}
  have hC_conv : Convex ℝ C := by
    intro v₁ ⟨z₁, hz₁, hv₁⟩ v₂ ⟨z₂, hz₂, hv₂⟩ a b ha hb hab
    obtain ⟨z, hz, hz_le⟩ := hconv z₁ hz₁ z₂ hz₂ b ⟨hb, by linarith⟩
    refine ⟨z, hz, fun i ↦ ?_⟩
    have ha_eq : a = 1 - b := by linarith
    have h1 := hz_le (x i) (hxU i)
    have h2 := hv₁ i
    have h3 := hv₂ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_eq]
    nlinarith
  have hnot_mem : (fun _ : Fin m ↦ c) ∉ closure C := by
    rw [Metric.mem_closure_iff]
    push Not
    refine ⟨δ, hδ, fun v hv ↦ ?_⟩
    obtain ⟨z, hz, hzv⟩ := hv
    obtain ⟨i, hi⟩ := hgap z hz
    have hdist_i : |c - v i| ≤ dist (fun _ : Fin m ↦ c) v := by
      simpa only [Real.dist_eq] using dist_le_pi_dist (fun _ : Fin m ↦ c) v i
    have hvi : c + δ < v i := lt_of_lt_of_le hi (hzv i)
    have habs : δ < |c - v i| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    linarith
  obtain ⟨L, u, hLu, huL⟩ := geometric_hahn_banach_point_closed hC_conv.closure isClosed_closure
    hnot_mem
  let w : Fin m → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ v : Fin m → ℝ, L v = ∑ i : Fin m, w i * v i := fun v ↦ by
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨z₀, hz₀⟩ := hKne
  let v₀ : Fin m → ℝ := fun i ↦ F z₀ (x i)
  have hv₀ : v₀ ∈ C := ⟨z₀, hz₀, fun _ ↦ le_rfl⟩
  have hw_nonneg : ∀ i : Fin m, 0 ≤ w i := fun i ↦ by
    by_contra hneg
    push Not at hneg
    let s₀ : ℝ := (|L v₀ - u| + 1) / (-w i)
    have hs₀ : 0 ≤ s₀ := div_nonneg (by positivity) (by linarith)
    have hv_mem : v₀ + s₀ • Pi.single i (1 : ℝ) ∈ C := by
      refine ⟨z₀, hz₀, fun j ↦ ?_⟩
      simp only [v₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith
    have hlt := huL _ (subset_closure hv_mem)
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hcalc : s₀ * w i = -(|L v₀ - u| + 1) := by
      have hwne : -w i ≠ 0 := by linarith
      dsimp only [s₀]
      rw [div_mul_eq_mul_div, div_eq_iff hwne]
      ring
    change u < L v₀ + s₀ * w i at hlt
    rw [hcalc] at hlt
    linarith [neg_le_abs (L v₀ - u), le_abs_self (L v₀ - u)]
  set W : ℝ := ∑ i : Fin m, w i
  have hW_pos : 0 < W := by
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_gt
    · have hw0 : ∀ i, w i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nonneg j).mp hW0.symm i (Finset.mem_univ i)
      have h1 : L (fun _ ↦ c) = 0 := by rw [hL_eq]; simp [hw0]
      have h2 : L v₀ = 0 := by rw [hL_eq]; simp [hw0]
      linarith [huL v₀ (subset_closure hv₀)]
    · exact hW_gt
  let p : Fin m → ℝ := fun i ↦ w i / W
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (hw_nonneg i) hW_pos.le
  have hp1 : ∑ i : Fin m, p i = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self hW_pos.ne'
  obtain ⟨xStar, hxStar, hStar⟩ := exists_concave_comb hconc hm x hxU p hp0 hp1
  obtain ⟨zStar, hzStar, hzStar_le⟩ := hsup xStar hxStar
  have hmemStar : (fun i ↦ F zStar (x i)) ∈ C := ⟨zStar, hzStar, fun _ ↦ le_rfl⟩
  have hsep := lt_trans hLu (huL _ (subset_closure hmemStar))
  rw [hL_eq, hL_eq, ← Finset.sum_mul] at hsep
  have hdiv : c < ∑ i : Fin m, p i * F zStar (x i) := by
    have hsum_eq : ∑ i : Fin m, p i * F zStar (x i) = (∑ i : Fin m, w i * F zStar (x i)) / W := by
      simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hsum_eq, lt_div_iff₀ hW_pos]
    linarith
  linarith [hStar zStar hzStar]

/-! ### 2. Convexity, finiteness, and weak lower semicontinuity of `additiveChannelMutualInfo` -/

private lemma klDiv_smul_add_smul_both_le {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ ν₁ ν₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (a b : ℝ≥0) :
    klDiv ((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂) ((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) ≤
      (a : ℝ≥0∞) * klDiv μ₁ ν₁ + (b : ℝ≥0∞) * klDiv μ₂ ν₂ := by
  have _ : IsFiniteMeasure ((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂) :=
    ⟨by simp [ENNReal.add_lt_top, ENNReal.mul_lt_top, measure_lt_top]⟩
  have _ : IsFiniteMeasure ((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) :=
    ⟨by simp [ENNReal.add_lt_top, ENNReal.mul_lt_top, measure_lt_top]⟩
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hint_f (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hint_e (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable (fun x ↦ Real.exp (f x) - 1) ρ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp C + 1) (.of_forall fun x ↦ ?_)
    have hfx : f x ≤ C := (le_abs_self (f x)).trans (hC x)
    calc ‖Real.exp (f x) - 1‖ = |Real.exp (f x) - 1| := Real.norm_eq_abs _
      _ ≤ |Real.exp (f x)| + |1| := abs_sub _ _
      _ = Real.exp (f x) + 1 := by rw [abs_of_pos (Real.exp_pos _), abs_one]
      _ ≤ Real.exp C + 1 := by linarith [Real.exp_le_exp.mpr hfx]
  have h1 : ∫ x, f x ∂((a : ℝ≥0∞) • μ₁ + (b : ℝ≥0∞) • μ₂) =
      (a : ℝ) * (∫ x, f x ∂μ₁) + (b : ℝ) * (∫ x, f x ∂μ₂) := by
    rw [integral_add_measure ((hint_f μ₁).smul_measure ENNReal.coe_ne_top)
        ((hint_f μ₂).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  have h2 : ∫ x, (Real.exp (f x) - 1) ∂((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) =
      (a : ℝ) * (∫ x, (Real.exp (f x) - 1) ∂ν₁) + (b : ℝ) * (∫ x, (Real.exp (f x) - 1) ∂ν₂) := by
    rw [integral_add_measure ((hint_e ν₁).smul_measure ENNReal.coe_ne_top)
        ((hint_e ν₂).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  rw [h1, h2, show ((a : ℝ) * ∫ x, f x ∂μ₁ + (b : ℝ) * ∫ x, f x ∂μ₂) -
      ((a : ℝ) * ∫ x, (Real.exp (f x) - 1) ∂ν₁ + (b : ℝ) * ∫ x, (Real.exp (f x) - 1) ∂ν₂) =
      (a : ℝ) * (∫ x, f x ∂μ₁ - ∫ x, (Real.exp (f x) - 1) ∂ν₁) +
      (b : ℝ) * (∫ x, f x ∂μ₂ - ∫ x, (Real.exp (f x) - 1) ∂ν₂) by ring]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
    rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
    exact le_iSup₂_of_le f hf (le_iSup_of_le ⟨C, hC⟩ le_rfl)
  · rw [ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
    rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
    exact le_iSup₂_of_le f hf (le_iSup_of_le ⟨C, hC⟩ le_rfl)

private lemma prod_smul_add_smul_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν₁ ν₂ : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (a b : ℝ≥0) :
    μ.prod ((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) =
      (a : ℝ≥0∞) • (μ.prod ν₁) + (b : ℝ≥0∞) • (μ.prod ν₂) := by
  have _ : IsFiniteMeasure ((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) :=
    ⟨by simp [ENNReal.add_lt_top, ENNReal.mul_lt_top, measure_lt_top]⟩
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod]
  ring

private lemma continuous_toEuclideanLin (H : Matrix ι ι ℝ) :
    Continuous (H.toEuclideanLin : V ι → V ι) :=
  H.toEuclideanLin.toContinuousLinearMap.continuous

private lemma additiveChannelMutualInfo_smul_add_smul_right_le (H : Matrix ι ι ℝ)
    (P_X P₁ P₂ : Measure (V ι)) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {a b : ℝ≥0} (hab : a + b = 1) :
    additiveChannelMutualInfo H P_X ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) ≤
      (a : ℝ≥0∞) * additiveChannelMutualInfo H P_X P₁ +
        (b : ℝ≥0∞) * additiveChannelMutualInfo H P_X P₂ := by
  have hprob : IsProbabilityMeasure ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) := ⟨by
    simp [← ENNReal.coe_add, hab]⟩
  have hm_joint : Measurable (fun p : V ι × V ι ↦ (p.1, H.toEuclideanLin p.1 + p.2)) :=
    (continuous_fst.prodMk (((continuous_toEuclideanLin H).comp continuous_fst).add
      continuous_snd)).measurable
  have hm_out : Measurable (fun p : V ι × V ι ↦ H.toEuclideanLin p.1 + p.2) :=
    (((continuous_toEuclideanLin H).comp continuous_fst).add continuous_snd).measurable
  have hjoint : additiveChannelJoint H P_X ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) =
      (a : ℝ≥0∞) • additiveChannelJoint H P_X P₁ +
        (b : ℝ≥0∞) • additiveChannelJoint H P_X P₂ := by
    rw [additiveChannelJoint_def, additiveChannelJoint_def, additiveChannelJoint_def,
      prod_smul_add_smul_right, Measure.map_add _ _ hm_joint,
      Measure.map_smul, Measure.map_smul] <;> exact hm_joint.aemeasurable
  have hout : additiveChannelOutput H P_X ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) =
      (a : ℝ≥0∞) • additiveChannelOutput H P_X P₁ +
        (b : ℝ≥0∞) • additiveChannelOutput H P_X P₂ := by
    rw [additiveChannelOutput_def, additiveChannelOutput_def, additiveChannelOutput_def,
      prod_smul_add_smul_right, Measure.map_add _ _ hm_out,
      Measure.map_smul, Measure.map_smul] <;> exact hm_out.aemeasurable
  rw [additiveChannelMutualInfo_eq_mutualInfo, additiveChannelMutualInfo_eq_mutualInfo,
    additiveChannelMutualInfo_eq_mutualInfo, mutualInfo_def, mutualInfo_def, mutualInfo_def,
    fst_additiveChannelJoint, fst_additiveChannelJoint, fst_additiveChannelJoint,
    snd_additiveChannelJoint, snd_additiveChannelJoint, snd_additiveChannelJoint,
    hjoint, hout, prod_smul_add_smul_right]
  exact klDiv_smul_add_smul_both_le _ _ _ _ a b

omit [DecidableEq ι] in
private lemma wassersteinEDist_smul_add_smul_le {P₁ P₂ P₀ : Measure (V ι)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₀]
    {r : ℝ} (h₁ : TauCeti.wassersteinEDist 2 P₁ P₀ ≤ ENNReal.ofReal r)
    (h₂ : TauCeti.wassersteinEDist 2 P₂ P₀ ≤ ENNReal.ofReal r)
    {a b : ℝ≥0} (hab : a + b = 1) :
    TauCeti.wassersteinEDist 2 ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) P₀ ≤ ENNReal.ofReal r := by
  obtain ⟨γ₁, hγ₁, hval₁⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2)
    two_ne_zero ENNReal.ofNat_ne_top P₁ P₀ ⟨P₁.prod P₀, TauCeti.isCoupling_prod P₁ P₀⟩
  obtain ⟨γ₂, hγ₂, hval₂⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2)
    two_ne_zero ENNReal.ofNat_ne_top P₂ P₀ ⟨P₂.prod P₀, TauCeti.isCoupling_prod P₂ P₀⟩
  set γ : Measure (V ι × V ι) := (a : ℝ≥0∞) • γ₁ + (b : ℝ≥0∞) • γ₂
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by rw [← ENNReal.coe_add, hab, ENNReal.coe_one]
  have hγ : TauCeti.IsCoupling γ ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) P₀ := by
    refine ⟨?_, ?_⟩
    · ext s hs
      rw [Measure.fst_apply hs, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, ← Measure.fst_apply hs, ← Measure.fst_apply hs,
        hγ₁.fst_eq, hγ₂.fst_eq]; rfl
    · ext s hs
      rw [Measure.snd_apply hs, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, ← Measure.snd_apply hs, ← Measure.snd_apply hs,
        hγ₁.snd_eq, hγ₂.snd_eq, ← add_mul, hab_enn, one_mul]
  have hsq_le : TauCeti.wassersteinEDist 2 ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) P₀ ^ (2 : ℝ) ≤
      ENNReal.ofReal r ^ (2 : ℝ) := by
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top hγ
    rw [ENNReal.toReal_ofNat] at hle
    refine hle.trans ?_
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul]
    have hlin (P : Measure (V ι)) (γ₀ : Measure (V ι × V ι))
        (hval : eLpNorm (fun z : V ι × V ι ↦ edist z.1 z.2) 2 γ₀ = TauCeti.wassersteinEDist 2 P P₀)
        (hW : TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r) :
        ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₀ ≤ ENNReal.ofReal r ^ (2 : ℝ) := by
      have heq := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := γ₀) two_ne_zero
        ENNReal.ofNat_ne_top measurable_edist.aemeasurable
      rw [ENNReal.toReal_ofNat] at heq
      rw [← heq, hval]
      exact ENNReal.rpow_le_rpow hW (by positivity)
    calc (a : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₁ +
            (b : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₂
        ≤ (a : ℝ≥0∞) * ENNReal.ofReal r ^ (2 : ℝ) + (b : ℝ≥0∞) * ENNReal.ofReal r ^ (2 : ℝ) :=
          add_le_add (mul_le_mul_right (hlin P₁ γ₁ hval₁ h₁) _)
            (mul_le_mul_right (hlin P₂ γ₂ hval₂ h₂) _)
      _ = ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * ENNReal.ofReal r ^ (2 : ℝ) := (add_mul _ _ _).symm
      _ = ENNReal.ofReal r ^ (2 : ℝ) := by rw [hab_enn, one_mul]
  have hroot := ENNReal.rpow_le_rpow hsq_le (show (0 : ℝ) ≤ 2⁻¹ by positivity)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_one] at hroot
  exact hroot

private lemma klDiv_le_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (hC : 0 < C) (hle : μ ≤ ENNReal.ofReal C • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log C) := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨M, hM⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hint_f : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M (.of_forall hM)
  have hint_exp (ρ : Measure α) [IsFiniteMeasure ρ] :
      Integrable (fun x ↦ Real.exp (f x)) ρ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp M) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (f x)).trans (hM x))
  have hpt : ∀ x, f x - Real.log C + 1 ≤ C⁻¹ * Real.exp (f x) := fun x ↦ by
    have h1 := Real.add_one_le_exp (f x - Real.log C)
    rw [Real.exp_sub, Real.exp_log hC, div_eq_inv_mul] at h1
    exact h1
  have hint_pt : (∫ x, f x ∂μ) - Real.log C + 1 ≤ C⁻¹ * ∫ x, Real.exp (f x) ∂μ := by
    have hint_sub : Integrable (fun x ↦ f x - Real.log C) μ := hint_f.sub (integrable_const _)
    have hmono := integral_mono (hint_sub.add (integrable_const 1))
      ((hint_exp μ).const_mul C⁻¹) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_sub (integrable_const 1), integral_sub hint_f (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul] at hmono
    exact hmono
  have hexp_mono : ∫ x, Real.exp (f x) ∂μ ≤ C * ∫ x, Real.exp (f x) ∂ν := by
    have hlin : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν := by
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(ENNReal.ofReal C • ν) :=
            lintegral_mono' hle le_rfl
        _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν := by
            rw [lintegral_smul_measure, smul_eq_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_exp μ)
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (hint_exp ν)
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hC.le] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))).mp hlin
  have hsub_one : ∫ x, (Real.exp (f x) - 1) ∂ν = (∫ x, Real.exp (f x) ∂ν) - 1 := by
    rw [integral_sub (hint_exp ν) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hmul_le : C⁻¹ * ∫ x, Real.exp (f x) ∂μ ≤ ∫ x, Real.exp (f x) ∂ν := by
    calc C⁻¹ * ∫ x, Real.exp (f x) ∂μ
        ≤ C⁻¹ * (C * ∫ x, Real.exp (f x) ∂ν) :=
          mul_le_mul_of_nonneg_left hexp_mono (inv_nonneg.mpr hC.le)
      _ = ∫ x, Real.exp (f x) ∂ν := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  linarith

private lemma setLIntegral_singleton_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (g : α → ℝ≥0∞) (a : α) :
    ∫⁻ x in ({a} : Set α), g x ∂μ = g a * μ {a} := by
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

private lemma setLIntegral_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (g : α → ℝ≥0∞) (s : Finset α) :
    ∫⁻ x in (s : Set α), g x ∂μ = ∑ a ∈ s, g a * μ {a} := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        lintegral_union s.measurableSet (Set.disjoint_singleton_left.mpr ha),
        setLIntegral_singleton_eq, ih, Finset.sum_insert ha]

private lemma additiveChannelMutualInfo_ne_top_of_finite_support (H : Matrix ι ι ℝ)
    {P_X P_Z : Measure (V ι)} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Z]
    {s : Finset (V ι)} (hs : P_X (s : Set (V ι))ᶜ = 0) :
    additiveChannelMutualInfo H P_X P_Z ≠ ∞ := by
  let κ := additiveChannelKernel H P_Z
  rw [additiveChannelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv]
  have hsplit : ∫⁻ x, klDiv (κ x) (κ ∘ₘ P_X) ∂P_X =
      ∑ a ∈ s, klDiv (κ a) (κ ∘ₘ P_X) * P_X {a} := by
    have hcompl : ∫⁻ x in (s : Set (V ι))ᶜ, klDiv (κ x) (κ ∘ₘ P_X) ∂P_X = 0 :=
      setLIntegral_measure_zero _ _ hs
    rw [← lintegral_add_compl _ s.measurableSet, hcompl, add_zero, setLIntegral_finset]
  rw [hsplit]
  refine (ENNReal.sum_lt_top.mpr fun a _ ↦ ?_).ne
  by_cases hpa : P_X {a} = 0
  · simp [hpa]
  · have hpa_lt : P_X {a} < ∞ := measure_lt_top P_X {a}
    have hpa_pos : 0 < (P_X {a}).toReal := ENNReal.toReal_pos hpa hpa_lt.ne
    let C : ℝ := (P_X {a}).toReal⁻¹
    have hC_pos : 0 < C := inv_pos.mpr hpa_pos
    have hC_eq : ENNReal.ofReal C = (P_X {a})⁻¹ := by
      dsimp only [C]
      rw [ENNReal.ofReal_inv_of_pos hpa_pos, ENNReal.ofReal_toReal hpa_lt.ne]
    have hle : κ a ≤ ENNReal.ofReal C • (κ ∘ₘ P_X) := by
      refine Measure.le_iff.mpr fun t ht ↦ ?_
      have hbind : κ a t * P_X {a} ≤ (κ ∘ₘ P_X) t := by
        calc κ a t * P_X {a}
            = ∫⁻ x in ({a} : Set (V ι)), κ x t ∂P_X :=
              (setLIntegral_singleton_eq P_X (fun x ↦ κ x t) a).symm
          _ ≤ ∫⁻ x, κ x t ∂P_X := setLIntegral_le_lintegral _ _
          _ = (κ ∘ₘ P_X) t := (Measure.bind_apply ht κ.aemeasurable).symm
      rw [smul_apply, smul_eq_mul, hC_eq]
      calc κ a t = (P_X {a})⁻¹ * (κ a t * P_X {a}) := by
              rw [mul_left_comm, ENNReal.inv_mul_cancel hpa hpa_lt.ne, mul_one]
        _ ≤ (P_X {a})⁻¹ * (κ ∘ₘ P_X) t := by gcongr
    have hkl : klDiv (κ a) (κ ∘ₘ P_X) ≤ ENNReal.ofReal (Real.log C) :=
      klDiv_le_of_le_smul hC_pos hle
    exact ENNReal.mul_lt_top (lt_of_le_of_lt hkl ENNReal.ofReal_lt_top) hpa_lt

private lemma continuous_toProbabilityMeasure_additiveChannelJoint (H : Matrix ι ι ℝ)
    (P_X : Measure (V ι)) [IsProbabilityMeasure P_X] :
    Continuous fun P_Z : ProbabilityMeasure (V ι) ↦
      (additiveChannelJoint H P_X (P_Z : Measure (V ι))).toProbabilityMeasure := by
  rw [continuous_iff_continuousAt]
  intro P_Z
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g_fn : V ι → ℝ := fun z ↦ ∫ x, f (x, H.toEuclideanLin x + z) ∂P_X
  have hg_cont : Continuous g_fn := by
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun z ↦ (f.continuous.comp (continuous_id.prodMk
        ((continuous_toEuclideanLin H).add continuous_const))).aestronglyMeasurable)
      (fun z ↦ .of_forall fun x ↦ f.norm_coe_le_norm _) (integrable_const ‖f‖)
      (.of_forall fun x ↦ ?_)
    exact f.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
  have hg_bdd : ∀ z₁ z₂, dist (g_fn z₁) (g_fn z₂) ≤ 2 * ‖f‖ := fun z₁ z₂ ↦ by
    have hnorm (z : V ι) : ‖g_fn z‖ ≤ ‖f‖ := by
      calc ‖g_fn z‖ ≤ ∫ x, ‖f (x, H.toEuclideanLin x + z)‖ ∂P_X :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂P_X := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (.of_forall fun _ ↦ f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp
    rw [dist_eq_norm]
    calc ‖g_fn z₁ - g_fn z₂‖ ≤ ‖g_fn z₁‖ + ‖g_fn z₂‖ := norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by linarith [hnorm z₁, hnorm z₂]
  let g : V ι →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g_fn, hg_cont⟩ (2 * ‖f‖) hg_bdd
  have hc_joint : Continuous (fun p : V ι × V ι ↦ (p.1, H.toEuclideanLin p.1 + p.2)) :=
    continuous_fst.prodMk (((continuous_toEuclideanLin H).comp continuous_fst).add continuous_snd)
  have heq (Q : ProbabilityMeasure (V ι)) :
      ∫ p, f p ∂(additiveChannelJoint H P_X (Q : Measure (V ι))) =
        ∫ z, g z ∂(Q : Measure (V ι)) := by
    rw [additiveChannelJoint_def,
      integral_map hc_joint.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    have hint : Integrable (fun p : V ι × V ι ↦ f (p.1, H.toEuclideanLin p.1 + p.2))
        (P_X.prod (Q : Measure (V ι))) :=
      Integrable.of_bound (f.continuous.comp hc_joint).aestronglyMeasurable
        ‖f‖ (.of_forall fun _ ↦ f.norm_coe_le_norm _)
    simpa only [g, g_fn, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using
      integral_prod_symm _ hint
  simpa only [Measure.coe_toProbabilityMeasure, id_eq, heq] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) g

private lemma continuous_toProbabilityMeasure_prod_additiveChannelOutput (H : Matrix ι ι ℝ)
    (P_X : Measure (V ι)) [IsProbabilityMeasure P_X] :
    Continuous fun P_Z : ProbabilityMeasure (V ι) ↦
      (P_X.prod (additiveChannelOutput H P_X (P_Z : Measure (V ι)))).toProbabilityMeasure := by
  rw [continuous_iff_continuousAt]
  intro P_Z
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g_fn : V ι → ℝ := fun z ↦ ∫ q, f (q.1, H.toEuclideanLin q.2 + z) ∂(P_X.prod P_X)
  have hg_cont : Continuous g_fn := by
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun z ↦ (f.continuous.comp (continuous_fst.prodMk
        (((continuous_toEuclideanLin H).comp continuous_snd).add
          continuous_const))).aestronglyMeasurable)
      (fun z ↦ .of_forall fun q ↦ f.norm_coe_le_norm _) (integrable_const ‖f‖)
      (.of_forall fun q ↦ ?_)
    exact f.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
  have hg_bdd : ∀ z₁ z₂, dist (g_fn z₁) (g_fn z₂) ≤ 2 * ‖f‖ := fun z₁ z₂ ↦ by
    have hnorm (z : V ι) : ‖g_fn z‖ ≤ ‖f‖ := by
      calc ‖g_fn z‖ ≤ ∫ q, ‖f (q.1, H.toEuclideanLin q.2 + z)‖ ∂(P_X.prod P_X) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂(P_X.prod P_X) := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (.of_forall fun _ ↦ f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp
    rw [dist_eq_norm]
    calc ‖g_fn z₁ - g_fn z₂‖ ≤ ‖g_fn z₁‖ + ‖g_fn z₂‖ := norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by linarith [hnorm z₁, hnorm z₂]
  let g : V ι →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g_fn, hg_cont⟩ (2 * ‖f‖) hg_bdd
  have hc_out : Continuous (fun p : V ι × V ι ↦ H.toEuclideanLin p.1 + p.2) :=
    ((continuous_toEuclideanLin H).comp continuous_fst).add continuous_snd
  have heq (Q : ProbabilityMeasure (V ι)) :
      ∫ p, f p ∂(P_X.prod (additiveChannelOutput H P_X (Q : Measure (V ι)))) =
        ∫ z, g z ∂(Q : Measure (V ι)) := by
    have hint_prod : Integrable (fun p : V ι × V ι ↦ f p)
        (P_X.prod (additiveChannelOutput H P_X (Q : Measure (V ι)))) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (.of_forall fun _ ↦ f.norm_coe_le_norm _)
    rw [integral_prod _ hint_prod]
    have hinner (x₁ : V ι) :
        ∫ y, f (x₁, y) ∂(additiveChannelOutput H P_X (Q : Measure (V ι))) =
          ∫ z, (∫ x₂, f (x₁, H.toEuclideanLin x₂ + z) ∂P_X) ∂(Q : Measure (V ι)) := by
      have hc_sec : Continuous (fun y : V ι ↦ f (x₁, y)) :=
        f.continuous.comp (continuous_const.prodMk continuous_id)
      rw [additiveChannelOutput_def,
        integral_map hc_out.measurable.aemeasurable hc_sec.aestronglyMeasurable]
      have hint_in : Integrable (fun p : V ι × V ι ↦ f (x₁, H.toEuclideanLin p.1 + p.2))
          (P_X.prod (Q : Measure (V ι))) :=
        Integrable.of_bound (hc_sec.comp hc_out).aestronglyMeasurable
          ‖f‖ (.of_forall fun _ ↦ f.norm_coe_le_norm _)
      exact integral_prod_symm _ hint_in
    simp_rw [hinner]
    have hint_outer : Integrable (fun p : V ι × V ι ↦
        ∫ x₂, f (p.1, H.toEuclideanLin x₂ + p.2) ∂P_X) (P_X.prod (Q : Measure (V ι))) := by
      have hint3 : Integrable (fun t : (V ι × V ι) × V ι ↦
          f (t.1.1, H.toEuclideanLin t.2 + t.1.2)) ((P_X.prod (Q : Measure (V ι))).prod P_X) :=
        Integrable.of_bound
          (f.continuous.comp (continuous_fst.fst.prodMk
            (((continuous_toEuclideanLin H).comp continuous_snd).add
              continuous_fst.snd))).aestronglyMeasurable
          ‖f‖ (.of_forall fun _ ↦ f.norm_coe_le_norm _)
      exact hint3.integral_prod_left
    rw [← integral_prod _ hint_outer, integral_prod_symm _ hint_outer]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hint_xx : Integrable (fun q : V ι × V ι ↦ f (q.1, H.toEuclideanLin q.2 + z))
        (P_X.prod P_X) :=
      Integrable.of_bound (f.continuous.comp (continuous_fst.prodMk
        (((continuous_toEuclideanLin H).comp continuous_snd).add
          continuous_const))).aestronglyMeasurable
        ‖f‖ (.of_forall fun _ ↦ f.norm_coe_le_norm _)
    simpa only [g, g_fn, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using
      (integral_prod _ hint_xx).symm
  simpa only [Measure.coe_toProbabilityMeasure, id_eq, heq] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) g

private lemma lowerSemicontinuous_additiveChannelMutualInfo (H : Matrix ι ι ℝ)
    (P_X : Measure (V ι)) [IsProbabilityMeasure P_X] :
    LowerSemicontinuous fun P_Z : ProbabilityMeasure (V ι) ↦
      additiveChannelMutualInfo H P_X (P_Z : Measure (V ι)) := by
  have hcont : Continuous fun P_Z : ProbabilityMeasure (V ι) ↦
      ((additiveChannelJoint H P_X (P_Z : Measure (V ι))).toProbabilityMeasure,
        (P_X.prod (additiveChannelOutput H P_X (P_Z : Measure (V ι)))).toProbabilityMeasure) :=
    (continuous_toProbabilityMeasure_additiveChannelJoint H P_X).prodMk
      (continuous_toProbabilityMeasure_prod_additiveChannelOutput H P_X)
  have hlsc : LowerSemicontinuous (fun P_Z : ProbabilityMeasure (V ι) ↦
      klDiv ((additiveChannelJoint H P_X (P_Z : Measure (V ι))).toProbabilityMeasure :
          Measure (V ι × V ι))
        ((P_X.prod (additiveChannelOutput H P_X (P_Z : Measure (V ι)))).toProbabilityMeasure :
          Measure (V ι × V ι))) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp hcont
  have heq : (fun P_Z : ProbabilityMeasure (V ι) ↦
      klDiv ((additiveChannelJoint H P_X (P_Z : Measure (V ι))).toProbabilityMeasure :
          Measure (V ι × V ι))
        ((P_X.prod (additiveChannelOutput H P_X (P_Z : Measure (V ι)))).toProbabilityMeasure :
          Measure (V ι × V ι))) =
      fun P_Z : ProbabilityMeasure (V ι) ↦
        additiveChannelMutualInfo H P_X (P_Z : Measure (V ι)) := by
    funext P_Z
    simp only [Measure.coe_toProbabilityMeasure]
    rw [additiveChannelMutualInfo_eq_mutualInfo, mutualInfo_def, fst_additiveChannelJoint,
      snd_additiveChannelJoint]
  exact heq ▸ hlsc

private lemma lowerSemicontinuous_toReal_of_ne_top {α : Type*} [TopologicalSpace α]
    {g : α → ℝ≥0∞} (hg : LowerSemicontinuous g) (hfin : ∀ z, g z ≠ ∞) :
    LowerSemicontinuous fun z ↦ (g z).toReal := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy : 0 ≤ y
  · have heq : (fun z ↦ (g z).toReal) ⁻¹' Ioi y = g ⁻¹' Ioi (ENNReal.ofReal y) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact (ENNReal.ofReal_lt_iff_lt_toReal hy (hfin z)).symm
    rw [heq]
    exact hg.isOpen_preimage (ENNReal.ofReal y)
  · have heq : (fun z ↦ (g z).toReal) ⁻¹' Ioi y = Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le (not_le.mp hy) ENNReal.toReal_nonneg
    rw [heq]
    exact isOpen_univ

/-! ### 3. Finite-support quantizer approximation for `additiveChannelCapacityMoment` -/

private def q1D (n : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ (n : ℝ) + 1 then (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)
  else if -((n : ℝ) + 1) ≤ t ∧ t < 0 then -((⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1))
  else 0

private lemma measurable_q1D (n : ℕ) : Measurable (q1D n) := by
  unfold q1D
  refine Measurable.ite ?_ ?_ (Measurable.ite ?_ ?_ measurable_const)
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurable_from_top.comp (Nat.floor_mono.measurable.comp
      (measurable_id.mul measurable_const))).div_const _
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  · exact ((measurable_from_top.comp (Nat.floor_mono.measurable.comp
      (measurable_neg.mul measurable_const))).div_const _).neg

private lemma abs_q1D_le (n : ℕ) (t : ℝ) : |q1D n t| ≤ |t| := by
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold q1D
  split_ifs with h1 h2
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg h1.1, div_le_iff₀ hM]
    exact Nat.floor_le (mul_nonneg h1.1 hM.le)
  · rw [abs_neg, abs_of_nonneg (by positivity), abs_of_neg h2.2, div_le_iff₀ hM]
    exact Nat.floor_le (mul_nonneg (neg_nonneg.mpr h2.2.le) hM.le)
  · simp [abs_nonneg]

private lemma tendsto_q1D (t : ℝ) : Tendsto (fun n : ℕ ↦ q1D n t) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt |t|
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN₁_le : |t| ≤ (n : ℝ) + 1 := by
    have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
    linarith
  have hinv_lt : ((n : ℝ) + 1)⁻¹ < ε := by
    have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N₂ : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    rw [one_div] at hN₂
    exact hle.trans_lt hN₂
  rw [Real.dist_eq]
  rcases le_or_gt 0 t with ht | ht
  · have h1 : 0 ≤ t ∧ t ≤ (n : ℝ) + 1 := ⟨ht, by rwa [abs_of_nonneg ht] at hN₁_le⟩
    have hq : q1D n t = (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
      simp only [q1D, h1, and_self, ↓reduceIte]
    rw [hq]
    have hfl_le : (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ t * ((n : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg ht hM.le)
    have hlt_fl : t * ((n : ℝ) + 1) < (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiff_le : t - (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1)⁻¹ := by
      rw [← mul_lt_mul_iff_left₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne',
        inv_mul_cancel₀ hM.ne']
      linarith
    have hdiff_nn : 0 ≤ t - (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_iff₀ hM]; exact hfl_le
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans hinv_lt
  · have hnot1 : ¬ (0 ≤ t ∧ t ≤ (n : ℝ) + 1) := fun h ↦ by linarith
    have h2 : -((n : ℝ) + 1) ≤ t ∧ t < 0 := ⟨by linarith [abs_of_neg ht], ht⟩
    have hq : q1D n t = -((⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) := by
      simp only [q1D, hnot1, h2, and_self, ↓reduceIte]
    rw [hq]
    have hfl_le : (⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ (-t) * ((n : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg (neg_nonneg.mpr ht.le) hM.le)
    have hlt_fl : (-t) * ((n : ℝ) + 1) < (⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiff_le : (-t) - (⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) < ((n : ℝ) + 1)⁻¹ := by
      rw [← mul_lt_mul_iff_left₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne',
        inv_mul_cancel₀ hM.ne']
      linarith
    have hdiff_nn : 0 ≤ (-t) - (⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_iff₀ hM]; exact hfl_le
    have habs_eq : |-((⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) - t| =
        (-t) - (⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
      rw [show -((⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) - t =
        (-t) - (⌊(-t) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) by ring, abs_of_nonneg hdiff_nn]
    rw [habs_eq]
    exact hdiff_le.trans hinv_lt

private lemma q1D_mem_finset (n : ℕ) :
    ∃ S : Finset ℝ, ∀ t : ℝ, q1D n t ∈ S := by
  let R : Finset ℕ := Finset.range ((n + 1) ^ 2 + 1)
  let S : Finset ℝ :=
    R.image (fun k : ℕ ↦ (k : ℝ) / ((n : ℝ) + 1)) ∪
    R.image (fun k : ℕ ↦ -((k : ℝ) / ((n : ℝ) + 1)))
  refine ⟨S, fun t ↦ ?_⟩
  unfold q1D
  split_ifs with h1 h2
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⌊t * ((n : ℝ) + 1)⌋₊, ?_, rfl⟩)
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    push_cast
    nlinarith [h1.1, h1.2]
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⌊(-t) * ((n : ℝ) + 1)⌋₊, ?_, rfl⟩)
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    push_cast
    nlinarith [h2.1, h2.2]
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, ?_, by simp⟩)
    simp [R]

private def qVec (n : ℕ) (x : V ι) : V ι :=
  WithLp.toLp 2 fun i ↦ q1D n (x i)

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_qVec [Finite ι] (n : ℕ) : Measurable (qVec (ι := ι) n) := by
  unfold qVec
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_q1D n).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

omit [DecidableEq ι] in
private lemma norm_sq_qVec_le (n : ℕ) (x : V ι) : ‖qVec n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖q1D n (x i)‖ ^ 2 ≤ ‖x i‖ ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact sq_le_sq.mpr (by simpa only [abs_abs] using abs_q1D_le n (x i))

omit [Fintype ι] [DecidableEq ι] in
private lemma tendsto_qVec (x : V ι) : Tendsto (fun n : ℕ ↦ qVec n x) atTop (𝓝 x) := by
  rw [show x = WithLp.toLp 2 (fun i ↦ x i) from rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_q1D (x i))

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_finset_qVec_mem [Finite ι] (n : ℕ) :
    ∃ s : Finset (V ι), ∀ x : V ι, qVec n x ∈ s := by
  have := Fintype.ofFinite ι; classical
  obtain ⟨S, hS⟩ := q1D_mem_finset n
  refine ⟨(Fintype.piFinset fun _ : ι ↦ S).image (WithLp.toLp 2), fun x ↦ ?_⟩
  exact Finset.mem_image.mpr ⟨fun i ↦ q1D n (x i),
    Fintype.mem_piFinset.mpr fun i ↦ hS (x i), rfl⟩

omit [DecidableEq ι] in
private lemma memLp_two_of_finite_support {P : Measure (V ι)} [IsProbabilityMeasure P]
    {s : Finset (V ι)} (hs : P (s : Set (V ι))ᶜ = 0) : MemLp id 2 P := by
  refine MemLp.of_bound aestronglyMeasurable_id (∑ a ∈ s, ‖a‖) ?_
  filter_upwards [ae_iff.mpr hs] with x hx
  exact Finset.single_le_sum (fun a _ ↦ norm_nonneg a) (Finset.mem_coe.mp hx)

private lemma additiveChannelCapacityMoment_eq_iSup_finSupp (H : Matrix ι ι ℝ)
    (P_Z : Measure (V ι)) [IsProbabilityMeasure P_Z] (B : ℝ) :
    additiveChannelCapacityMoment H P_Z B =
      ⨆ (P_X : Measure (V ι)) (_ : IsProbabilityMeasure P_X)
        (_ : ∃ s : Finset (V ι), P_X (s : Set (V ι))ᶜ = 0)
        (_ : (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ B),
        additiveChannelMutualInfo H P_X P_Z := by
  apply le_antisymm
  · set M : ℝ≥0∞ :=
      ⨆ (P_X : Measure (V ι)) (_ : IsProbabilityMeasure P_X)
        (_ : ∃ s : Finset (V ι), P_X (s : Set (V ι))ᶜ = 0)
        (_ : (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ B),
        additiveChannelMutualInfo H P_X P_Z
    refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun hX hmom ↦ ?_
    let P_n : ℕ → Measure (V ι) := fun n ↦ P_X.map (qVec n)
    have hprob_n (n : ℕ) : IsProbabilityMeasure (P_n n) := ⟨by
      dsimp only [P_n]
      rw [Measure.map_apply (measurable_qVec n) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hsupp_n (n : ℕ) : ∃ s : Finset (V ι), P_n n (s : Set (V ι))ᶜ = 0 := by
      obtain ⟨s, hs⟩ := exists_finset_qVec_mem (ι := ι) n
      refine ⟨s, ?_⟩
      rw [Measure.map_apply (measurable_qVec n) s.measurableSet.compl]
      have hempty : qVec n ⁻¹' (s : Set (V ι))ᶜ = ∅ := by
        ext x; simp [hs x]
      rw [hempty, measure_empty]
    have hmom_n (n : ℕ) : (∫ x, ‖x‖ ^ 2 ∂(P_n n)) ≤ B := by
      dsimp only [P_n]
      rw [integral_map (measurable_qVec n).aemeasurable
        (by fun_prop : Continuous fun x : V ι ↦ ‖x‖ ^ 2).aestronglyMeasurable]
      have hle : ∫ x, ‖qVec n x‖ ^ 2 ∂P_X ≤ ∫ x, ‖x‖ ^ 2 ∂P_X :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hX.norm.integrable_sq
          (.of_forall fun x ↦ norm_sq_qVec_le n x)
      exact hle.trans hmom
    have hle_M (n : ℕ) : additiveChannelMutualInfo H (P_n n) P_Z ≤ M :=
      le_iSup₂_of_le (P_n n) (hprob_n n) (le_iSup₂_of_le (hsupp_n n) (hmom_n n) le_rfl)
    let j_n : ℕ → ProbabilityMeasure (V ι × V ι) := fun n ↦
      (additiveChannelJoint H (P_n n) P_Z).toProbabilityMeasure
    let q_n : ℕ → ProbabilityMeasure (V ι × V ι) := fun n ↦
      ((P_n n).prod (additiveChannelOutput H (P_n n) P_Z)).toProbabilityMeasure
    let j_lim : ProbabilityMeasure (V ι × V ι) :=
      (additiveChannelJoint H P_X P_Z).toProbabilityMeasure
    let q_lim : ProbabilityMeasure (V ι × V ι) :=
      (P_X.prod (additiveChannelOutput H P_X P_Z)).toProbabilityMeasure
    have hm_joint : Measurable (fun p : V ι × V ι ↦ (p.1, H.toEuclideanLin p.1 + p.2)) :=
      (continuous_fst.prodMk (((continuous_toEuclideanLin H).comp continuous_fst).add
        continuous_snd)).measurable
    have hm_out : Measurable (fun p : V ι × V ι ↦ H.toEuclideanLin p.1 + p.2) :=
      (((continuous_toEuclideanLin H).comp continuous_fst).add continuous_snd).measurable
    have hj_tendsto : Tendsto j_n atTop (𝓝 j_lim) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have heq_n (n : ℕ) : ∫ p, f p ∂(j_n n : Measure (V ι × V ι)) =
          ∫ p, f (qVec n p.1, H.toEuclideanLin (qVec n p.1) + p.2) ∂(P_X.prod P_Z) := by
        simp only [j_n, Measure.coe_toProbabilityMeasure, additiveChannelJoint_def, P_n]
        nth_rw 1 [← Measure.map_id (μ := P_Z)]
        rw [Measure.map_prod_map P_X P_Z (measurable_qVec n) measurable_id,
          Measure.map_map hm_joint ((measurable_qVec n).prodMap measurable_id),
          integral_map (hm_joint.comp ((measurable_qVec n).prodMap measurable_id)).aemeasurable
            f.continuous.aestronglyMeasurable]
        rfl
      have heq_lim : ∫ p, f p ∂(j_lim : Measure (V ι × V ι)) =
          ∫ p, f (p.1, H.toEuclideanLin p.1 + p.2) ∂(P_X.prod P_Z) := by
        simp only [j_lim, Measure.coe_toProbabilityMeasure, additiveChannelJoint_def]
        rw [integral_map hm_joint.aemeasurable f.continuous.aestronglyMeasurable]
      simp_rw [heq_n, heq_lim]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp
          (hm_joint.comp ((measurable_qVec n).prodMap measurable_id))).aestronglyMeasurable)
        (integrable_const ‖f‖) (fun n ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _)
        (.of_forall fun p ↦ ?_)
      exact f.continuous.continuousAt.tendsto.comp ((tendsto_qVec p.1).prodMk_nhds
        (((continuous_toEuclideanLin H).continuousAt.tendsto.comp
          (tendsto_qVec p.1)).add tendsto_const_nhds))
    have hq_tendsto : Tendsto q_n atTop (𝓝 q_lim) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have heq_n (n : ℕ) : ∫ p, f p ∂(q_n n : Measure (V ι × V ι)) =
          ∫ t, f (qVec n t.1, H.toEuclideanLin (qVec n t.2.1) + t.2.2)
            ∂(P_X.prod (P_X.prod P_Z)) := by
        simp only [q_n, Measure.coe_toProbabilityMeasure, additiveChannelOutput_def, P_n]
        have hmap_out : (P_X.map (qVec n)).prod P_Z =
            (P_X.prod P_Z).map (Prod.map (qVec n) id) := by
          nth_rw 1 [← Measure.map_id (μ := P_Z)]
          exact Measure.map_prod_map P_X P_Z (measurable_qVec n) measurable_id
        have hm_comp : Measurable
            ((fun p : V ι × V ι ↦ H.toEuclideanLin p.1 + p.2) ∘ Prod.map (qVec n) id) :=
          hm_out.comp ((measurable_qVec n).prodMap measurable_id)
        rw [hmap_out, Measure.map_map hm_out ((measurable_qVec n).prodMap measurable_id),
          Measure.map_prod_map P_X (P_X.prod P_Z) (measurable_qVec n) hm_comp,
          integral_map ((measurable_qVec n).prodMap hm_comp).aemeasurable
            f.continuous.aestronglyMeasurable]
        rfl
      have heq_lim : ∫ p, f p ∂(q_lim : Measure (V ι × V ι)) =
          ∫ t, f (t.1, H.toEuclideanLin t.2.1 + t.2.2) ∂(P_X.prod (P_X.prod P_Z)) := by
        simp only [q_lim, Measure.coe_toProbabilityMeasure, additiveChannelOutput_def]
        nth_rw 1 [← Measure.map_id (μ := P_X)]
        rw [Measure.map_prod_map P_X (P_X.prod P_Z) measurable_id hm_out,
          integral_map (measurable_id.prodMap hm_out).aemeasurable
            f.continuous.aestronglyMeasurable]
        rfl
      simp_rw [heq_n, heq_lim]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp
          ((measurable_qVec n).prodMap
            (hm_out.comp ((measurable_qVec n).prodMap measurable_id)))).aestronglyMeasurable)
        (integrable_const ‖f‖) (fun n ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _)
        (.of_forall fun t ↦ ?_)
      exact f.continuous.continuousAt.tendsto.comp ((tendsto_qVec t.1).prodMk_nhds
        (((continuous_toEuclideanLin H).continuousAt.tendsto.comp
          (tendsto_qVec t.2.1)).add tendsto_const_nhds))
    have hmem_lim := (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.isClosed_preimage M)
      |>.mem_of_tendsto (hj_tendsto.prodMk_nhds hq_tendsto) (.of_forall fun n ↦ by
        change klDiv (j_n n : Measure (V ι × V ι)) (q_n n : Measure (V ι × V ι)) ≤ M
        simp only [j_n, q_n, Measure.coe_toProbabilityMeasure]
        have hmi := additiveChannelMutualInfo_eq_mutualInfo H (P_n n) P_Z
        rw [mutualInfo_def, fst_additiveChannelJoint, snd_additiveChannelJoint] at hmi
        rw [← hmi]
        exact hle_M n)
    change additiveChannelMutualInfo H P_X P_Z ≤ M
    rw [additiveChannelMutualInfo_eq_mutualInfo, mutualInfo_def, fst_additiveChannelJoint,
      snd_additiveChannelJoint]
    exact hmem_lim
  · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun ⟨s, hs⟩ hmom ↦ ?_
    exact le_iSup₂_of_le P_X hPX (le_iSup₂_of_le (memLp_two_of_finite_support hs) hmom le_rfl)

/-! ### 4. Full Lemma II.4 strong minimax duality (`\label{lem:cdual}`) -/

private lemma additiveChannelMutualInfo_smul_add_smul_left_ge (H : Matrix ι ι ℝ)
    (P₁ P₂ P_Z : Measure (V ι)) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure P_Z] {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ≥0∞) * additiveChannelMutualInfo H P₁ P_Z +
        (b : ℝ≥0∞) * additiveChannelMutualInfo H P₂ P_Z ≤
      additiveChannelMutualInfo H ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) P_Z := by
  rw [additiveChannelMutualInfo_def, additiveChannelMutualInfo_def, additiveChannelMutualInfo_def]
  exact InformationTheory.le_channelMutualInfo_smul_add_smul P₁ P₂ (additiveChannelKernel H P_Z) hab

private lemma minimax_convex_step (H : Matrix ι ι ℝ) {P₀ : Measure (V ι)}
    [IsProbabilityMeasure P₀] (r : ℝ)
    {z₁ z₂ : ProbabilityMeasure (V ι)}
    (hz₁ : TauCeti.wassersteinEDist 2 (z₁ : Measure (V ι)) P₀ ≤ ENNReal.ofReal r)
    (hz₂ : TauCeti.wassersteinEDist 2 (z₂ : Measure (V ι)) P₀ ≤ ENNReal.ofReal r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ z : ProbabilityMeasure (V ι),
      TauCeti.wassersteinEDist 2 (z : Measure (V ι)) P₀ ≤ ENNReal.ofReal r ∧
      ∀ (P_X : Measure (V ι)), IsProbabilityMeasure P_X →
        (∃ s : Finset (V ι), P_X (s : Set (V ι))ᶜ = 0) →
        (additiveChannelMutualInfo H P_X (z : Measure (V ι))).toReal ≤
          (1 - t) * (additiveChannelMutualInfo H P_X (z₁ : Measure (V ι))).toReal +
            t * (additiveChannelMutualInfo H P_X (z₂ : Measure (V ι))).toReal := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩
  let b : ℝ≥0 := ⟨t, ht0⟩
  have hab : a + b = 1 := Subtype.ext (by change (1 - t) + t = 1; ring)
  set μ : Measure (V ι) := (a : ℝ≥0∞) • (z₁ : Measure (V ι)) + (b : ℝ≥0∞) • (z₂ : Measure (V ι))
  have _ : IsProbabilityMeasure μ := ⟨by simp [μ, ← ENNReal.coe_add, hab]⟩
  refine ⟨μ.toProbabilityMeasure, ?_, ?_⟩
  · change TauCeti.wassersteinEDist 2 μ P₀ ≤ ENNReal.ofReal r
    exact wassersteinEDist_smul_add_smul_le hz₁ hz₂ hab
  · rintro P_X hPX ⟨s, hs⟩
    have hfin₁ := additiveChannelMutualInfo_ne_top_of_finite_support H (P_Z := (z₁ : Measure _)) hs
    have hfin₂ := additiveChannelMutualInfo_ne_top_of_finite_support H (P_Z := (z₂ : Measure _)) hs
    have hle := additiveChannelMutualInfo_smul_add_smul_right_le H P_X
      (z₁ : Measure _) (z₂ : Measure _) hab
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂⟩) hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hto
    rw [Measure.coe_toProbabilityMeasure]
    exact hto

private lemma minimax_concave_step (H : Matrix ι ι ℝ) (B : ℝ)
    {x₁ x₂ : Measure (V ι)} [IsProbabilityMeasure x₁] [IsProbabilityMeasure x₂]
    {s₁ s₂ : Finset (V ι)} (hs₁ : x₁ (s₁ : Set (V ι))ᶜ = 0) (hs₂ : x₂ (s₂ : Set (V ι))ᶜ = 0)
    (hm₁ : (∫ x, ‖x‖ ^ 2 ∂x₁) ≤ B) (hm₂ : (∫ x, ‖x‖ ^ 2 ∂x₂) ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ x : Measure (V ι), IsProbabilityMeasure x ∧
      (∃ s : Finset (V ι), x (s : Set (V ι))ᶜ = 0) ∧ (∫ v, ‖v‖ ^ 2 ∂x) ≤ B ∧
      ∀ z : ProbabilityMeasure (V ι),
        (1 - t) * (additiveChannelMutualInfo H x₁ (z : Measure (V ι))).toReal +
            t * (additiveChannelMutualInfo H x₂ (z : Measure (V ι))).toReal ≤
          (additiveChannelMutualInfo H x (z : Measure (V ι))).toReal := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩
  let b : ℝ≥0 := ⟨t, ht0⟩
  have hab : a + b = 1 := Subtype.ext (by change (1 - t) + t = 1; ring)
  set μ : Measure (V ι) := (a : ℝ≥0∞) • x₁ + (b : ℝ≥0∞) • x₂
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ← ENNReal.coe_add, hab]⟩
  have hsupp : ∃ s : Finset (V ι), μ (s : Set (V ι))ᶜ = 0 := by
    refine ⟨s₁ ∪ s₂, ?_⟩
    have hsub₁ : ((s₁ ∪ s₂ : Finset (V ι)) : Set (V ι))ᶜ ⊆ (s₁ : Set (V ι))ᶜ := fun y hy hy1 ↦
      hy (Finset.mem_coe.mpr (Finset.mem_union_left s₂ (Finset.mem_coe.mp hy1)))
    have hsub₂ : ((s₁ ∪ s₂ : Finset (V ι)) : Set (V ι))ᶜ ⊆ (s₂ : Set (V ι))ᶜ := fun y hy hy2 ↦
      hy (Finset.mem_coe.mpr (Finset.mem_union_right s₁ (Finset.mem_coe.mp hy2)))
    have h0₁ : x₁ ((s₁ ∪ s₂ : Finset (V ι)) : Set (V ι))ᶜ = 0 := measure_mono_null hsub₁ hs₁
    have h0₂ : x₂ ((s₁ ∪ s₂ : Finset (V ι)) : Set (V ι))ᶜ = 0 := measure_mono_null hsub₂ hs₂
    dsimp only [μ]
    rw [add_apply, smul_apply, smul_apply, h0₁, h0₂]
    simp
  have hmom : (∫ x, ‖x‖ ^ 2 ∂μ) ≤ B := by
    have hi₁ : Integrable (fun x : V ι ↦ ‖x‖ ^ 2) x₁ :=
      (memLp_two_of_finite_support hs₁).norm.integrable_sq
    have hi₂ : Integrable (fun x : V ι ↦ ‖x‖ ^ 2) x₂ :=
      (memLp_two_of_finite_support hs₂).norm.integrable_sq
    dsimp only [μ]
    rw [integral_add_measure (hi₁.smul_measure ENNReal.coe_ne_top)
        (hi₂.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
    change (1 - t) * (∫ x, ‖x‖ ^ 2 ∂x₁) + t * (∫ x, ‖x‖ ^ 2 ∂x₂) ≤ B
    nlinarith
  refine ⟨μ, hprob, hsupp, hmom, fun z ↦ ?_⟩
  obtain ⟨s, hs⟩ := hsupp
  have hfin := additiveChannelMutualInfo_ne_top_of_finite_support H (P_Z := (z : Measure _)) hs
  have hfin₁ := additiveChannelMutualInfo_ne_top_of_finite_support H (P_Z := (z : Measure _)) hs₁
  have hfin₂ := additiveChannelMutualInfo_ne_top_of_finite_support H (P_Z := (z : Measure _)) hs₂
  have hge := additiveChannelMutualInfo_smul_add_smul_left_ge H x₁ x₂ (z : Measure (V ι)) hab
  have hto := ENNReal.toReal_mono hfin hge
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hto
  exact hto

private lemma minimax_sup_step (H : Matrix ι ι ℝ) {P₀ : Measure (V ι)} {r B : ℝ}
    (htop : primalCompoundCapacity H P₀ r B ≠ ∞) {ε : ℝ≥0} (hε : 0 < ε)
    {P_X : Measure (V ι)} [IsProbabilityMeasure P_X]
    {s : Finset (V ι)} (hs : P_X (s : Set (V ι))ᶜ = 0)
    (hmom : (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ B) :
    ∃ z : ProbabilityMeasure (V ι),
      TauCeti.wassersteinEDist 2 (z : Measure (V ι)) P₀ ≤ ENNReal.ofReal r ∧
      (additiveChannelMutualInfo H P_X (z : Measure (V ι))).toReal ≤
        (primalCompoundCapacity H P₀ r B).toReal + (ε : ℝ) := by
  have hX : MemLp id 2 P_X := memLp_two_of_finite_support hs
  have htr : (TauCeti.covMatrix P_X).trace ≤ B :=
    (trace_covMatrix_le_integral_norm_sq hX).trans hmom
  set c : ℝ := (primalCompoundCapacity H P₀ r B).toReal + (ε : ℝ)
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
  have hc_eq : ENNReal.ofReal c = primalCompoundCapacity H P₀ r B + (ε : ℝ≥0∞) := by
    dsimp only [c]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg, ENNReal.ofReal_toReal htop,
      ENNReal.ofReal_coe_nnreal]
  have hinf_lt : (⨅ (P_Z : Measure (V ι)) (_ : IsProbabilityMeasure P_Z)
      (_ : TauCeti.wassersteinEDist 2 P_Z P₀ ≤ ENNReal.ofReal r),
      additiveChannelMutualInfo H P_X P_Z) < ENNReal.ofReal c := by
    have hle_primal : (⨅ (P_Z : Measure (V ι)) (_ : IsProbabilityMeasure P_Z)
        (_ : TauCeti.wassersteinEDist 2 P_Z P₀ ≤ ENNReal.ofReal r),
        additiveChannelMutualInfo H P_X P_Z) ≤ primalCompoundCapacity H P₀ r B :=
      le_iSup₂_of_le P_X inferInstance (le_iSup₂_of_le hX htr le_rfl)
    rw [hc_eq]
    exact lt_of_le_of_lt hle_primal (ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.mpr hε.ne'))
  rw [iInf_lt_iff] at hinf_lt
  obtain ⟨P_Z, hinf_lt⟩ := hinf_lt
  rw [iInf_lt_iff] at hinf_lt
  obtain ⟨hPZ, hinf_lt⟩ := hinf_lt
  rw [iInf_lt_iff] at hinf_lt
  obtain ⟨hW, hlt⟩ := hinf_lt
  exact ⟨P_Z.toProbabilityMeasure, hW, ENNReal.toReal_le_of_le_ofReal hc_pos.le hlt.le⟩

/-- **Full Lemma II.4 Strong Minimax Duality (`\label{lem:cdual}`, `\eqref{eq:wccap}` Eq. `(14)` =
`\eqref{eq:app_cap_dual}` Eq. `(52)`, `preliminaries.tex:190-204`)**: for any channel matrix
$H \in \mathbb{R}^{d \times d}$, any square-integrable nominal noise distribution
$P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$, any radius $r \ge 0$, and any power budget
$B \in \mathbb{R}$, the primal (max–min) and dual (min–max) compound channel capacities coincide:
$$\sup_{\substack{P_X \in \mathcal{P}_2(\mathbb{R}^d) \colon \\
    \mathrm{tr}(\mathrm{Cov}(P_X)) \le B}}
  \inf_{P_Z \in \mathcal{W}_r(P_\circ)} I(X; H X + Z)
  = \inf_{P_Z \in \mathcal{W}_r(P_\circ)}
    \sup_{\substack{P_X \in \mathcal{P}_2(\mathbb{R}^d) \colon \\
      \mathrm{tr}(\mathrm{Cov}(P_X)) \le B}} I(X; H X + Z).$$ -/
theorem primalCompoundCapacity_eq_dualCompoundCapacity (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    primalCompoundCapacity H P₀ r B = dualCompoundCapacity H P₀ r B := by
  apply le_antisymm (primalCompoundCapacity_le_dualCompoundCapacity H P₀ r B)
  have hP₀_mem : TauCeti.wassersteinEDist 2 P₀ P₀ ≤ ENNReal.ofReal r := by
    rw [TauCeti.wassersteinEDist_self, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_le_ofReal hr
  rcases lt_or_ge B 0 with hB_neg | _
  · have hdual0 : dualCompoundCapacity H P₀ r B ≤ 0 := by
      have hle_P0 : dualCompoundCapacity H P₀ r B ≤ additiveChannelCapacity H P₀ B :=
        iInf₂_le_of_le P₀ inferInstance (iInf_le_of_le hP₀_mem le_rfl)
      refine hle_P0.trans (iSup₂_le fun P_X _ ↦ iSup₂_le fun hX htr ↦ ?_)
      have hnn : 0 ≤ (TauCeti.covMatrix P_X).trace :=
        Finset.sum_nonneg fun _ _ ↦ (TauCeti.posSemidef_covMatrix P_X hX).diag_nonneg
      linarith
    exact hdual0.trans bot_le
  by_cases htop : primalCompoundCapacity H P₀ r B = ∞
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set c : ℝ := (primalCompoundCapacity H P₀ r B).toReal + (ε : ℝ)
  have hc_eq : ENNReal.ofReal c = primalCompoundCapacity H P₀ r B + (ε : ℝ≥0∞) := by
    dsimp only [c]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg, ENNReal.ofReal_toReal htop,
      ENNReal.ofReal_coe_nnreal]
  rw [← hc_eq]
  let K : Set (ProbabilityMeasure (V ι)) :=
    {P | TauCeti.wassersteinEDist 2 (P : Measure (V ι)) P₀ ≤ ENNReal.ofReal r}
  let U : Set (Measure (V ι)) :=
    {P_X | IsProbabilityMeasure P_X ∧ (∃ s : Finset (V ι), P_X (s : Set (V ι))ᶜ = 0) ∧
      (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ B}
  let F : ProbabilityMeasure (V ι) → Measure (V ι) → ℝ :=
    fun P_Z P_X ↦ (additiveChannelMutualInfo H P_X (P_Z : Measure (V ι))).toReal
  have hK_ne : K.Nonempty := ⟨P₀.toProbabilityMeasure, hP₀_mem⟩
  have hLSC : ∀ P_X ∈ U, LowerSemicontinuous fun P_Z : ProbabilityMeasure (V ι) ↦ F P_Z P_X := by
    rintro P_X ⟨hPX, ⟨s, hs⟩, _⟩
    exact lowerSemicontinuous_toReal_of_ne_top
      (lowerSemicontinuous_additiveChannelMutualInfo H P_X)
      fun P_Z ↦ additiveChannelMutualInfo_ne_top_of_finite_support H hs
  have hconv : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ z ∈ K, ∀ P_X ∈ U, F z P_X ≤ (1 - t) * F z₁ P_X + t * F z₂ P_X := by
    intro z₁ hz₁ z₂ hz₂ t ⟨ht0, ht1⟩
    obtain ⟨z, hz, hle⟩ := minimax_convex_step H r hz₁ hz₂ ht0 ht1
    exact ⟨z, hz, fun P_X ⟨hPX, hsupp, _⟩ ↦ hle P_X hPX hsupp⟩
  have hconc : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ x ∈ U, ∀ z ∈ K, (1 - t) * F z x₁ + t * F z x₂ ≤ F z x := by
    rintro x₁ ⟨hx₁, ⟨s₁, hs₁⟩, hm₁⟩ x₂ ⟨hx₂, ⟨s₂, hs₂⟩, hm₂⟩ t ⟨ht0, ht1⟩
    obtain ⟨x, hx, hsupp, hmom, hge⟩ := minimax_concave_step H B hs₁ hs₂ hm₁ hm₂ ht0 ht1
    exact ⟨x, ⟨hx, hsupp, hmom⟩, fun z _ ↦ hge z⟩
  have hsup : ∀ P_X ∈ U, ∃ z ∈ K, F z P_X ≤ c := by
    rintro P_X ⟨hPX, ⟨s, hs⟩, hmom⟩
    exact minimax_sup_step H htop hε hs hmom
  obtain ⟨zStar, hzStar, hStar⟩ := kneser_minimax_le (isCompact_wassersteinBall_prob hP₀ r)
    hK_ne hLSC hconv hconc hsup
  have hle_zStar : dualCompoundCapacity H P₀ r B ≤
      additiveChannelCapacity H (zStar : Measure (V ι)) B :=
    iInf₂_le_of_le (zStar : Measure (V ι)) inferInstance (iInf_le_of_le hzStar le_rfl)
  refine hle_zStar.trans ?_
  rw [← additiveChannelCapacityMoment_eq_additiveChannelCapacity H (zStar : Measure (V ι)) B,
    additiveChannelCapacityMoment_eq_iSup_finSupp H (zStar : Measure (V ι)) B]
  refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun ⟨s, hs⟩ hmom ↦ ?_
  have hfin := additiveChannelMutualInfo_ne_top_of_finite_support H (P_Z := (zStar : Measure _)) hs
  exact (ENNReal.ofReal_toReal hfin).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hStar P_X ⟨hPX, ⟨s, hs⟩, hmom⟩))

/-- **Full Lemma II.4 Markov-Kernel Strong Minimax Duality (`\label{lem:cdual}`,
`\eqref{eq:wccap}` Eq. `(14)` = `\eqref{eq:comp_cap_dual_lemm}` Eq. `(19)`,
`preliminaries.tex:190-204`)**: the primal compound capacity equals the Markov-kernel transport
dual compound capacity for any $H \in \mathbb{R}^{d \times d}$,
$P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$, $r \ge 0$, and $B \in \mathbb{R}$. -/
theorem primalCompoundCapacity_eq_markovDualCompoundCapacity (H : Matrix ι ι ℝ)
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    primalCompoundCapacity H P₀ r B = markovDualCompoundCapacity H P₀ r B := by
  rw [primalCompoundCapacity_eq_dualCompoundCapacity H hP₀ hr B,
    markovDualCompoundCapacity_eq_dualCompoundCapacity H hP₀ hr B]

/-! ### 5. Full Theorem II.3 strong minimax duality and Gaussian attainment -/

private lemma continuous_det_add_const (A : Matrix ι ι ℝ) :
    Continuous fun SZ : Matrix ι ι ℝ ↦ (SZ + A).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ ?_)
  simp only [Matrix.add_apply]
  exact (continuous_id.matrix_elem (σ i) i).add continuous_const

private lemma lowerSemicontinuousOn_gaussianChannelCapacity (H : Matrix ι ι ℝ) (B : ℝ) :
    LowerSemicontinuousOn (fun SZ : Matrix ι ι ℝ ↦ gaussianChannelCapacity H SZ B)
      {SZ | SZ.PosSemidef} := by
  simp_rw [gaussianChannelCapacity_def]
  refine lowerSemicontinuousOn_iSup fun S ↦ lowerSemicontinuousOn_iSup fun hS ↦
    lowerSemicontinuousOn_iSup fun _ ↦ lowerSemicontinuousOn_iSup fun δ ↦
      lowerSemicontinuousOn_iSup fun hδ ↦ ContinuousOn.lowerSemicontinuousOn ?_
  have hHSH : (H * S * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same H
  have hnum : Continuous fun SZ : Matrix ι ι ℝ ↦ (SZ + δ • 1 + H * S * Hᵀ).det := by
    simpa only [add_assoc] using continuous_det_add_const (δ • (1 : Matrix ι ι ℝ) + H * S * Hᵀ)
  have hden : Continuous fun SZ : Matrix ι ι ℝ ↦ (SZ + δ • 1).det :=
    continuous_det_add_const (δ • (1 : Matrix ι ι ℝ))
  refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
  refine ContinuousOn.log (hnum.continuousOn.div hden.continuousOn fun SZ hSZ ↦ ?_)
    fun SZ hSZ ↦ ?_
  · have hSZδ : (SZ + δ • 1).PosDef := by
      rw [add_comm]; exact (Matrix.PosDef.one.smul hδ).add_posSemidef hSZ
    exact hSZδ.det_pos.ne'
  · have hSZδ : (SZ + δ • 1).PosDef := by
      rw [add_comm]; exact (Matrix.PosDef.one.smul hδ).add_posSemidef hSZ
    exact div_ne_zero (hSZδ.add_posSemidef hHSH).det_pos.ne' hSZδ.det_pos.ne'

/-- **Full Theorem II.3 Strong Minimax Duality (`\label{th:main_cap}`, `\eqref{eq:wccap}` Eq. `(14)`
= `\eqref{eq:capsup2}` Eq. `(18)`, `preliminaries.tex:173-185`)**: for any channel matrix
$H \in \mathbb{R}^{d \times d}$, Gaussian nominal noise $P_\circ = \mathcal{N}(0, S_\circ)$
($S_\circ \succeq 0$), radius $r \ge 0$, and power budget $B \in \mathbb{R}$, the primal (max–min)
compound capacity equals the Bures–Wasserstein infimum of Gaussian channel capacities:
$$C_{\mathcal{N}(0, S_\circ)}^{\mathrm{primal}}(B, r) =
  \inf_{\substack{S_Z \succeq 0 \colon \\ \mathrm{BW}(S_Z, S_\circ) \le r}}
  C_{\mathcal{N}(0, S_Z)}(B).$$ -/
theorem primalCompoundCapacity_multivariateGaussian_eq (H : Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    primalCompoundCapacity H (multivariateGaussian 0 S₀) r B =
      ⨅ (SZ : Matrix ι ι ℝ) (_ : SZ.PosSemidef) (_ : buresWasserstein SZ S₀ ≤ r),
        gaussianChannelCapacity H SZ B := by
  rw [primalCompoundCapacity_eq_dualCompoundCapacity H IsGaussian.memLp_two_id hr B,
    dualCompoundCapacity_multivariateGaussian_eq H hS₀ hr B]

/-- **Gaussian Attainment for Dual Compound Capacity (`\label{th:main_cap}`, `\label{lem:cdual}`,
`preliminaries.tex:173-185, 199`)**: for a Gaussian nominal center
$P_\circ = \mathcal{N}(0, S_\circ)$ ($S_\circ \succeq 0$) and any $r \ge 0$, $B \in \mathbb{R}$,
the dual compound capacity infimum is attained by a Gaussian noise distribution
$\mathcal{N}(0, S_Z^*)$ with $S_Z^* \succeq 0$ and $\mathrm{BW}(S_Z^*, S_\circ) \le r$. -/
theorem exists_gaussian_attains_dualCompoundCapacity (H : Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    ∃ SZ : Matrix ι ι ℝ, SZ.PosSemidef ∧ buresWasserstein SZ S₀ ≤ r ∧
      dualCompoundCapacity H (multivariateGaussian 0 S₀) r B =
        additiveChannelCapacity H (multivariateGaussian 0 SZ) B := by
  let K : Set (Matrix ι ι ℝ) := {SZ | SZ.PosSemidef ∧ buresWasserstein SZ S₀ ≤ r}
  have hKne : K.Nonempty := ⟨S₀, hS₀, by rw [buresWasserstein_self hS₀]; exact hr⟩
  have hKcomp : IsCompact K := isCompact_buresWasserstein_ball hS₀ r
  have hlsc : LowerSemicontinuousOn (fun SZ ↦ gaussianChannelCapacity H SZ B) K :=
    (lowerSemicontinuousOn_gaussianChannelCapacity H B).mono fun _ h ↦ h.1
  obtain ⟨SZ, ⟨hSZ, hBW⟩, hmin⟩ := hlsc.exists_isMinOn hKne hKcomp
  refine ⟨SZ, hSZ, hBW, ?_⟩
  rw [dualCompoundCapacity_multivariateGaussian_eq H hS₀ hr B,
    additiveChannelCapacity_multivariateGaussian H hSZ B]
  exact le_antisymm
    (iInf₂_le_of_le SZ hSZ (iInf_le_of_le hBW le_rfl))
    (le_iInf₂ fun S hS ↦ le_iInf fun hSBW ↦ hmin ⟨hS, hSBW⟩)

/-- **Gaussian Attainment for Primal Compound Capacity (`\label{th:main_cap}`,
`preliminaries.tex:173-185, 199`)**: for a Gaussian nominal center
$P_\circ = \mathcal{N}(0, S_\circ)$ ($S_\circ \succeq 0$) and any $r \ge 0$, $B \in \mathbb{R}$,
the primal compound capacity is attained by a Gaussian noise distribution $\mathcal{N}(0, S_Z^*)$
with $S_Z^* \succeq 0$ and $\mathrm{BW}(S_Z^*, S_\circ) \le r$. -/
theorem exists_gaussian_attains_primalCompoundCapacity (H : Matrix ι ι ℝ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (B : ℝ) :
    ∃ SZ : Matrix ι ι ℝ, SZ.PosSemidef ∧ buresWasserstein SZ S₀ ≤ r ∧
      primalCompoundCapacity H (multivariateGaussian 0 S₀) r B =
        additiveChannelCapacity H (multivariateGaussian 0 SZ) B := by
  rw [primalCompoundCapacity_eq_dualCompoundCapacity H IsGaussian.memLp_two_id hr B]
  exact exists_gaussian_attains_dualCompoundCapacity H hS₀ hr B

/-! ### 6. Non-vacuity witness in dimension `Fin 2` -/

/-- **Non-vacuity witness for Lemma II.4 and Theorem II.3**: on $\mathbb{R}^2$ (`Fin 2`) with
identity channel $H = I_2$, standard Gaussian nominal noise $P_\circ = \mathcal{N}(0, I_2)$,
positive ambiguity radius $r = 1$, and positive power budget $B = 2$, all standing hypotheses hold,
strong minimax duality holds across the primal, dual, and Markov-kernel formulations, the infimum
is attained by a Gaussian noise covariance $S_Z^* \succeq 0$, and the compound capacity is strictly
positive and finite. -/
theorem compoundChannelCapacity_nonvacuity_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    let r : ℝ := 1
    let B : ℝ := 2
    S₀.PosSemidef ∧ MemLp id 2 P₀ ∧ 0 < r ∧ 0 < B ∧
      primalCompoundCapacity H P₀ r B = dualCompoundCapacity H P₀ r B ∧
      primalCompoundCapacity H P₀ r B = markovDualCompoundCapacity H P₀ r B ∧
      0 < primalCompoundCapacity H P₀ r B ∧
      primalCompoundCapacity H P₀ r B < ∞ ∧
      ∃ SZ : Matrix (Fin 2) (Fin 2) ℝ, SZ.PosSemidef ∧ buresWasserstein SZ S₀ ≤ r ∧
        primalCompoundCapacity H P₀ r B =
          additiveChannelCapacity H (multivariateGaussian 0 SZ) B := by
  dsimp only
  have hS₀ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hP₀ : MemLp id 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    IsGaussian.memLp_two_id
  obtain ⟨SZ, hSZ, hBW, hatt⟩ :=
    exists_gaussian_attains_primalCompoundCapacity (1 : Matrix (Fin 2) (Fin 2) ℝ) hS₀ zero_le_one 2
  have hpos : 0 < primalCompoundCapacity (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (multivariateGaussian 0 1) 1 2 := by
    rw [hatt, additiveChannelCapacity_multivariateGaussian 1 hSZ 2]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ 2 := by simp
    have hle := le_gaussianChannelCapacity_of_pos (1 : Matrix (Fin 2) (Fin 2) ℝ) SZ
      Matrix.PosSemidef.one htr1 zero_lt_one
    refine lt_of_lt_of_le ?_ hle
    have hM : (SZ + (1 : ℝ) • 1).PosDef := by
      rw [add_comm]; exact (Matrix.PosDef.one.smul zero_lt_one).add_posSemidef hSZ
    have hdet_pos : 0 < (SZ + (1 : ℝ) • 1).det := hM.det_pos
    have h00 : 0 ≤ SZ 0 0 := hSZ.diag_nonneg (i := 0)
    have h11 : 0 ≤ SZ 1 1 := hSZ.diag_nonneg (i := 1)
    have hdet_gt : (SZ + (1 : ℝ) • 1).det <
        (SZ + (1 : ℝ) • 1 + 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ).det := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.transpose_one, smul_eq_mul, mul_one, ↓reduceIte, Fin.isValue]
      norm_num
      nlinarith
    have hdiv_gt : 1 < (SZ + (1 : ℝ) • 1 + 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ).det /
        (SZ + (1 : ℝ) • 1).det := (one_lt_div hdet_pos).mpr hdet_gt
    exact ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (Real.log_pos hdiv_gt))
  have hlt_top : primalCompoundCapacity (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (multivariateGaussian 0 1) 1 2 < ∞ := by
    rw [primalCompoundCapacity_multivariateGaussian_eq 1 hS₀ zero_le_one 2]
    refine lt_of_le_of_lt
      (iInf₂_le_of_le (1 : Matrix (Fin 2) (Fin 2) ℝ) hS₀
        (iInf_le_of_le (by rw [buresWasserstein_self hS₀]; exact zero_le_one) le_rfl)) ?_
    rw [gaussianChannelCapacity_eq_of_posDef 1 Matrix.PosDef.one 2]
    refine lt_of_le_of_lt (iSup₂_le fun S hS ↦ iSup_le fun htr ↦ ?_)
      (ENNReal.ofReal_lt_top (r := 2⁻¹ * Real.log 9))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h00 : 0 ≤ S 0 0 := hS.diag_nonneg (i := 0)
    have h11 : 0 ≤ S 1 1 := hS.diag_nonneg (i := 1)
    have htr' : S 0 0 + S 1 1 ≤ 2 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    have hsym : S 1 0 = S 0 1 :=
      ((hS.isHermitian.apply 0 1).symm.trans (star_trivial _)).symm
    have hdet_le : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 * S * 1ᵀ).det /
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≤ 9 := by
      simp only [Matrix.det_one, div_one, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply,
        Matrix.mul_one, Matrix.one_mul, Matrix.transpose_one, ↓reduceIte, hsym, Fin.isValue]
      norm_num
      nlinarith [sq_nonneg (S 0 1)]
    have hdet_pos : 0 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 * S * 1ᵀ).det /
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
      have hHSH : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * S * 1ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hS.mul_mul_conjTranspose_same 1
      exact div_pos (Matrix.PosDef.one.add_posSemidef hHSH).det_pos Matrix.PosDef.one.det_pos
    exact Real.log_le_log hdet_pos hdet_le
  exact ⟨hS₀, hP₀, zero_lt_one, by norm_num,
    primalCompoundCapacity_eq_dualCompoundCapacity 1 hP₀ zero_le_one 2,
    primalCompoundCapacity_eq_markovDualCompoundCapacity 1 hP₀ zero_le_one 2,
    hpos, hlt_top, ⟨SZ, hSZ, hBW, hatt⟩⟩

end Papers.arxiv_2405_06528

end

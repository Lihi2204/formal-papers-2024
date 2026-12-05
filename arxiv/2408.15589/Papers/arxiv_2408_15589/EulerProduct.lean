module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Aymone, "On the positivity of some
   weighted partial sums of a random multiplicative function", arXiv:2408.15589 (v3),
   https://arxiv.org/abs/2408.15589, DOI: https://doi.org/10.1007/s00209-025-03842-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15589.Defs
public import Papers.arxiv_2408_15589.MaximalMoment
public import Papers.arxiv_2408_15589.TailHoeffding
public import Papers.arxiv_2408_15589.ExplicitNumberTheory

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Euler Product Lower Bound and Lemma 4.2

This module formalizes the almost-sure Euler product representation (Eq. (5)) and Lemma 4.2 of
`arXiv:2408.15589v3` (`sign_changes_III_revision.tex`), together with elementary logarithmic-power
comparison lemmas used in Section 4.

## Main declarations

- `Papers.arxiv_2408_15589.log_le_rpow_div` and
  `Papers.arxiv_2408_15589.rpow_div_log_rpow_ge`: polynomial-vs-logarithm comparison bounds.
- `Papers.arxiv_2408_15589.euler_product_ae_lower_bound`: almost-sure Euler product lower bound
  `\sum_{n \ge 1} f(n) n^{-\sigma} \ge \exp(\sum_p f(p) p^{-\sigma} -
  \frac{1}{2}\log((\sigma - 1/2)^{-1}) - C_E)` for `\sigma \in (1/2, 1)`.
- `Papers.arxiv_2408_15589.lemma_euler_product_probability_half_delta` and
  `Papers.arxiv_2408_15589.lemma_euler_product_probability`: Lemma 4.2 lower-bounding the
  probability that the full random Dirichlet series exceeds
  `\exp(-2 (\log x)^{1-\theta} (\log\log x)^{-\delta})` (and its auxiliary `\delta/2` variant
  used in Theorem 1.1).

## Source correspondence

- `sign_changes_III_revision.tex` (`arXiv:2408.15589v3`), Section 4 (`Proof of the main result`,
  Eq. (5), and Lemma 4.2).
-/

@[expose] public section

namespace Papers.arxiv_2408_15589

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology

section LogPowerBounds

/-- Elementary bound `\log u \le u^q / q` for `u > 0` and `q > 0`. -/
lemma log_le_rpow_div {u q : ℝ} (hu : 0 < u) (hq : 0 < q) :
    Real.log u ≤ u ^ q / q := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu q)
  rw [Real.log_rpow hu] at h1
  have h2 : q * Real.log u ≤ u ^ q := by linarith
  rwa [le_div_iff₀' hq]

/-- Explicit threshold ensuring `M \le u^a / (\log u)^b` for `u > 1` and `a, b, M > 0`. -/
lemma rpow_div_log_rpow_ge {u a b M : ℝ} (hu1 : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (huM : (M * ((a / (2 * b)) ^ (-b))) ^ (1 / (a / 2)) ≤ u) :
    M ≤ u ^ a / (Real.log u) ^ b := by
  let q : ℝ := a / (2 * b)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hlog_le : (Real.log u) ^ b ≤ (u ^ q / q) ^ b :=
    Real.rpow_le_rpow hlogu_pos.le (log_le_rpow_div hu_pos hq) hb.le
  have hpow_rewrite : (u ^ q / q) ^ b = q ^ (-b) * u ^ (a / 2) := by
    rw [Real.div_rpow (Real.rpow_nonneg hu_pos.le q) hq.le, ← Real.rpow_mul hu_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hq.le, mul_comm]
    congr 2
    dsimp only [q]
    field_simp [hb.ne']
  have ha2 : 0 < a / 2 := by positivity
  have hhalf_ge : M * q ^ (-b) ≤ u ^ (a / 2) := by
    have hbase_nn : 0 ≤ M * q ^ (-b) := mul_nonneg hM.le (Real.rpow_nonneg hq.le _)
    calc M * q ^ (-b) = ((M * q ^ (-b)) ^ (1 / (a / 2))) ^ (a / 2) := by
          rw [← Real.rpow_mul hbase_nn]
          have : (1 / (a / 2)) * (a / 2) = 1 := by field_simp [ha2.ne']
          rw [this, Real.rpow_one]
      _ ≤ u ^ (a / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) huM ha2.le
  have hprod : M * (Real.log u) ^ b ≤ u ^ a := by
    calc M * (Real.log u) ^ b ≤ M * (q ^ (-b) * u ^ (a / 2)) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans_eq hpow_rewrite) hM.le
      _ = (M * q ^ (-b)) * u ^ (a / 2) := by ring
      _ ≤ u ^ (a / 2) * u ^ (a / 2) :=
          mul_le_mul_of_nonneg_right hhalf_ge (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ a := by
          rw [← Real.rpow_add hu_pos]
          congr 1; ring
  rwa [le_div_iff₀ (Real.rpow_pos_of_pos hlogu_pos b)]

end LogPowerBounds

section EulerProductAndLemma42

private lemma log_one_add_lower_bound {u : ℝ} (hu : |u| ≤ 3 / 4) :
    u - u ^ 2 / 2 - 4 * |u| ^ 3 ≤ Real.log (1 + u) := by
  have hu_ge : -(3 / 4 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_le : u ≤ 3 / 4 := (abs_le.mp hu).2
  by_cases hu0 : 0 ≤ u
  · let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hg_deriv : ∀ t ∈ Set.Ioo (-(1 / 2 : ℝ)) 1,
        HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht => by
      rcases Set.mem_Ioo.mp ht with ⟨ht1_lo, _⟩
      have ht1 : 0 < 1 + t := by linarith
      have hd := ((hasDerivAt_id' t).const_add 1).log ht1.ne'
      have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1
          ring
        exact (hasDerivAt_id' t).sub h2
      convert hd.sub hpoly using 1
      field_simp [ht1.ne']
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        refine Real.continuousOn_log.comp (by fun_prop) fun t ht => ?_
        rcases Set.mem_Icc.mp ht with ⟨ht0, _⟩
        have hpos : 0 < 1 + t := by linarith
        exact hpos.ne'
      · intro t ht
        rw [interior_Icc] at ht
        rcases Set.mem_Ioo.mp ht with ⟨ht0, htu⟩
        exact (hg_deriv t ⟨by linarith, by linarith⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases Set.mem_Ioo.mp ht with ⟨ht0, htu⟩
        rw [(hg_deriv t ⟨by linarith, by linarith⟩).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith)
    have hg0 : g 0 ≤ g u := hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [g] at hg0
    have hg0_val : Real.log (1 + 0) - (0 - (0 : ℝ) ^ 2 / 2) = 0 := by simp
    have habs_nn : 0 ≤ 4 * |u| ^ 3 := by positivity
    linarith
  · push Not at hu0
    let h : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + 4 * t ^ 3)
    have hh_deriv : ∀ t ∈ Set.Ioo (-(7 / 8 : ℝ)) (1 / 4 : ℝ),
        HasDerivAt h (-t ^ 2 * (11 + 12 * t) / (1 + t)) t := fun t ht => by
      rcases Set.mem_Ioo.mp ht with ⟨ht1_lo, _⟩
      have ht1 : 0 < 1 + t := by linarith
      have hd := ((hasDerivAt_id' t).const_add 1).log ht1.ne'
      have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + 4 * s ^ 3)
          (1 - t + 12 * t ^ 2) t := by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1
          ring
        have h3 : HasDerivAt (fun s : ℝ => 4 * s ^ 3) (12 * t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).const_mul 4 using 1
          ring
        exact ((hasDerivAt_id' t).sub h2).add h3
      convert hd.sub hpoly using 1
      field_simp [ht1.ne']
      ring
    have hh_anti : AntitoneOn h (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        refine Real.continuousOn_log.comp (by fun_prop) fun t ht => ?_
        rcases Set.mem_Icc.mp ht with ⟨htu, _⟩
        have hpos : 0 < 1 + t := by linarith
        exact hpos.ne'
      · intro t ht
        rw [interior_Icc] at ht
        rcases Set.mem_Ioo.mp ht with ⟨htu, ht0⟩
        exact (hh_deriv t ⟨by linarith, by linarith⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases Set.mem_Ioo.mp ht with ⟨htu, ht0⟩
        rw [(hh_deriv t ⟨by linarith, by linarith⟩).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
        have hpos1 : 0 ≤ t ^ 2 := sq_nonneg t
        have hpos2 : 0 ≤ 11 + 12 * t := by linarith
        nlinarith
    have hh0 : h 0 ≤ h u := hh_anti ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    dsimp only [h] at hh0
    have hh0_val : Real.log (1 + 0) - (0 - (0 : ℝ) ^ 2 / 2 + 4 * (0 : ℝ) ^ 3) = 0 := by simp
    have habs_u : |u| = -u := abs_of_neg hu0
    have hcube : -4 * |u| ^ 3 = 4 * u ^ 3 := by rw [habs_u]; ring
    linarith

private lemma primeFinset_prod_props (t : Finset {p : ℕ // Nat.Prime p}) :
    Squarefree (∏ p ∈ t, p.1) ∧
      (∏ p ∈ t, p.1).primeFactors = t.image (fun p : {p : ℕ // Nat.Prime p} => p.1) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨squarefree_one, ?_⟩
    simp
  | @insert p t hp ih =>
    rw [Finset.prod_insert hp, Finset.image_insert]
    have hm_ne0 : (∏ q ∈ t, q.1) ≠ 0 := ih.1.ne_zero
    have hp_not_dvd : ¬ p.1 ∣ ∏ q ∈ t, q.1 := by
      intro hdvd
      have hmem : p.1 ∈ (∏ q ∈ t, q.1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hm_ne0⟩
      rw [ih.2, Finset.mem_image] at hmem
      obtain ⟨q, hqt, hqp⟩ := hmem
      exact hp (Subtype.ext hqp ▸ hqt)
    have hcop : Nat.Coprime p.1 (∏ q ∈ t, q.1) :=
      p.2.coprime_iff_not_dvd.mpr hp_not_dvd
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨p.2.squarefree, ih.1⟩, ?_⟩
    rw [Nat.primeFactors_mul p.2.ne_zero hm_ne0, ih.2, p.2.primeFactors]
    ext x; simp

private noncomputable def eulerTruncationSet (k : ℕ) : Finset ℕ :=
  ((Finset.Iic k).subtype Nat.Prime).powerset.image
    (fun t : Finset {p : ℕ // Nat.Prime p} => ∏ p ∈ t, p.1)

private lemma mem_eulerTruncationSet_props {k m : ℕ} (hm : m ∈ eulerTruncationSet k) :
    1 ≤ m ∧ Squarefree m := by
  unfold eulerTruncationSet at hm
  rw [Finset.mem_image] at hm
  obtain ⟨t, _, rfl⟩ := hm
  have hsq := (primeFinset_prod_props t).1
  exact ⟨Nat.one_le_iff_ne_zero.mpr hsq.ne_zero, hsq⟩

private lemma mem_eulerTruncationSet_of_le {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hsq : Squarefree m) : m ∈ eulerTruncationSet k := by
  unfold eulerTruncationSet
  rw [Finset.mem_image]
  let t : Finset {p : ℕ // Nat.Prime p} := m.primeFactors.subtype Nat.Prime
  refine ⟨t, Finset.mem_powerset.mpr fun p hp => ?_, ?_⟩
  · simp only [t, Finset.mem_subtype, Nat.mem_primeFactors] at hp
    simp only [Finset.mem_subtype, Finset.mem_Iic]
    exact le_trans (Nat.le_of_dvd (by omega) hp.2.1) hmk
  · have himg : t.image (fun p : {p : ℕ // Nat.Prime p} => p.1) = m.primeFactors := by
      ext q
      simp only [t, Finset.mem_image, Finset.mem_subtype, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨r, hrp⟩, ⟨_, hdvd, hm0⟩, rfl⟩
        exact ⟨hrp, hdvd, hm0⟩
      · rintro ⟨hqp, hdvd, hm0⟩
        exact ⟨⟨q, hqp⟩, ⟨hqp, hdvd, hm0⟩, rfl⟩
    have hprod_img : ∏ q ∈ t.image (fun p : {p : ℕ // Nat.Prime p} => p.1), q =
        ∏ p ∈ t, p.1 :=
      Finset.prod_image (fun a _ b _ h => Subtype.ext h)
    rw [← hprod_img, himg]
    exact Nat.prod_primeFactors_of_squarefree hsq

private noncomputable def eulerRemainder {Ω : Type*} (f : ℕ → Ω → ℝ) (σ : ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ m ∈ (eulerTruncationSet k).filter (fun m => k < m), f m ω / (m : ℝ) ^ σ

private lemma euler_prod_eq_partialSum_add_remainder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (σ : ℝ) (k : ℕ) (ω : Ω) :
    (∏ p ∈ (Finset.Iic k).subtype Nat.Prime, (1 + f p.1 ω / (p.1 : ℝ) ^ σ)) =
      partialSum f σ k ω + eulerRemainder f σ k ω := by
  classical
  rw [Finset.prod_one_add]
  have hpow_prod : ∀ t : Finset {p : ℕ // Nat.Prime p},
      ((∏ p ∈ t, p.1 : ℕ) : ℝ) ^ σ = ∏ p ∈ t, (p.1 : ℝ) ^ σ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
  have hterm : ∀ t ∈ ((Finset.Iic k).subtype Nat.Prime).powerset,
      (∏ p ∈ t, f p.1 ω / (p.1 : ℝ) ^ σ) =
        f (∏ p ∈ t, p.1) ω / ((∏ p ∈ t, p.1 : ℕ) : ℝ) ^ σ := by
    intro t _
    obtain ⟨hsq, hpf⟩ := primeFinset_prod_props t
    rw [hf.apply_of_squarefree hsq ω, hpf,
      Finset.prod_image (fun a _ b _ h => Subtype.ext h), hpow_prod t, Finset.prod_div_distrib]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun m : ℕ => f m ω / (m : ℝ) ^ σ)]
  · change ∑ m ∈ eulerTruncationSet k, f m ω / (m : ℝ) ^ σ = _
    rw [← Finset.sum_filter_add_sum_filter_not (eulerTruncationSet k) (fun m => m ≤ k)]
    congr 1
    · rw [partialSum_def, Nat.floor_natCast]
      refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
      · simp only [Finset.mem_filter] at hm
        exact Finset.mem_Icc.mpr ⟨(mem_eulerTruncationSet_props hm.1).1, hm.2⟩
      · simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, not_and] at hnot
        have hnsq : ¬ Squarefree m := fun hsq =>
          hnot (mem_eulerTruncationSet_of_le hm.1 hm.2 hsq) hm.2
        simp [hf.apply_of_not_squarefree hnsq ω]
    · dsimp only [eulerRemainder]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp [not_le]
  · intro t₁ _ t₂ _ heq
    have h1 := (primeFinset_prod_props t₁).2
    have h2 := (primeFinset_prod_props t₂).2
    dsimp only at heq
    rw [heq] at h1
    exact Finset.image_injective Subtype.val_injective (h1.symm.trans h2)

private lemma tail_nat_rpow_le {s : ℝ} (hs : 1 < s) (k : ℕ) (hk : 1 ≤ k) :
    (∑' n : ℕ, if k < n then (n : ℝ) ^ (-s) else 0) ≤ (k : ℝ) ^ (1 - s) / (s - 1) := by
  have h1m_neg : 1 - s < 0 := by linarith
  have h_step : ∀ r : ℕ, (((k + r) + 1 : ℕ) : ℝ) ^ (-s) ≤
      (((k + r : ℕ) : ℝ) ^ (1 - s) - ((k + (r + 1) : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    intro r
    let a : ℝ := ((k + r : ℕ) : ℝ)
    let b : ℝ := ((k + (r + 1) : ℕ) : ℝ)
    have ha_pos : 0 < a := by simp only [a]; positivity
    have hab : a < b := by simp only [a, b]; push_cast; linarith
    let g : ℝ → ℝ := fun t => t ^ (1 - s) / (1 - s)
    have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (t ^ (-s)) t := fun t ht => by
      have hd := ((Real.hasDerivAt_rpow_const (p := 1 - s)
        (Or.inl (lt_trans ha_pos ht.1).ne')).comp t (hasDerivAt_id' t)).div_const (1 - s)
      have hderiv_val : (1 - s) * t ^ (1 - s - 1) * 1 / (1 - s) = t ^ (-s) := by
        rw [mul_one, mul_div_cancel_left₀ _ h1m_neg.ne]; congr 1; ring
      rwa [hderiv_val] at hd
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
      (ContinuousOn.div_const ((continuousOn_id (s := Set.Icc a b)).rpow_const (p := 1 - s)
        fun _ ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne') _)
      (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt)
    have hpow_mono : b ^ (-s) ≤ c ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith)
    have hba1 : b - a = 1 := by simp only [a, b]; push_cast; ring
    have h1m_eq : 1 - s = -(s - 1) := by ring
    have hgb : g b - g a = (a ^ (1 - s) - b ^ (1 - s)) / (s - 1) := by
      simp only [g, h1m_eq, div_neg]; ring
    rw [hba1, div_one, (hg_deriv c hc).deriv] at hslope
    have hcast_eq : (((k + r) + 1 : ℕ) : ℝ) = b := by simp only [b]; push_cast; ring
    rw [hcast_eq]
    rwa [hslope, hgb] at hpow_mono
  have h_partial : ∀ N : ℕ, ∑ r ∈ Finset.range N, (((k + r) + 1 : ℕ) : ℝ) ^ (-s) ≤
      (k : ℝ) ^ (1 - s) / (s - 1) := by
    intro N
    refine (Finset.sum_le_sum fun r _ => h_step r).trans ?_
    simp only [div_eq_inv_mul]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun r => ((k + r : ℕ) : ℝ) ^ (1 - s)) N]
    simp only [Nat.cast_add, add_zero]
    have hN_nn : 0 ≤ ((k : ℝ) + (N : ℝ)) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
    nlinarith [inv_pos.mpr (show 0 < s - 1 by linarith)]
  have hsumm : Summable (fun n : ℕ => if k < n then (n : ℝ) ^ (-s) else 0) :=
    (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
  have hshift := hsumm.sum_add_tsum_nat_add (k + 1)
  have hzero_head : ∑ n ∈ Finset.range (k + 1), (if k < n then (n : ℝ) ^ (-s) else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp [not_lt.mpr (Nat.lt_succ_iff.mp hn)]
  have htail_shift :
      (∑' r : ℕ, if k < r + (k + 1) then ((r + (k + 1) : ℕ) : ℝ) ^ (-s) else 0) =
      ∑' r : ℕ, (((k + r) + 1 : ℕ) : ℝ) ^ (-s) := by
    refine tsum_congr fun r => ?_
    have hgt : k < r + (k + 1) := by omega
    rw [ite_eq_left_iff.mpr fun h => absurd hgt h]
    congr 2; omega
  rw [hzero_head, zero_add, htail_shift] at hshift
  rw [← hshift]
  exact Real.tsum_le_of_sum_range_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) h_partial

private lemma zeta_rpow_three_halves_le :
    (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have h1 := tail_nat_rpow_le (show (1 : ℝ) < 3 / 2 by norm_num) 1 le_rfl
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hhead : ∑ n ∈ Finset.range 2, (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Real.zero_rpow (show -(3 / 2 : ℝ) ≠ 0 by norm_num)]
  have htail_eq : (∑' r : ℕ, ((r + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
      ∑' n : ℕ, if 1 < n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0 := by
    have hsumm_if : Summable (fun n : ℕ => if 1 < n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).of_nonneg_of_le
        (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
    have hshift2 := hsumm_if.sum_add_tsum_nat_add 2
    have h0 : ∑ n ∈ Finset.range 2, (if 1 < n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    rw [h0, zero_add] at hshift2
    rw [← hshift2]
    refine tsum_congr fun r => ?_
    simp [show 1 < r + 2 by omega]
  rw [hhead, htail_eq] at hsplit
  have hval : ((1 : ℕ) : ℝ) ^ (1 - (3 / 2 : ℝ)) / ((3 / 2 : ℝ) - 1) = 2 := by norm_num
  linarith

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω => ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, ∑ i ∈ s, g i ω ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma integral_eulerRemainder_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ : ℝ} (hσ : 1 / 2 < σ) (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, (eulerRemainder f σ k ω) ^ 2 ∂μ ≤ (k : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
  let A_k := (eulerTruncationSet k).filter (fun m => k < m)
  have hsq_exp : ∀ ω, (eulerRemainder f σ k ω) ^ 2 =
      ∑ m ∈ A_k, ∑ n ∈ A_k, ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * (f m ω * f n ω) := by
    intro ω
    dsimp only [eulerRemainder]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m),
      ← Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  have hint_prod : ∀ m n : ℕ, Integrable (fun ω => f m ω * f n ω) μ := fun m n =>
    Integrable.of_bound ((hf.measurable m).mul (hf.measurable n)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (f m ω), hf.abs_le_one m ω, hf.abs_le_one n ω])
  simp_rw [hsq_exp]
  rw [integral_finset_sum' A_k fun m _ =>
    integrable_finset_sum' A_k fun n _ => (hint_prod m n).const_mul _]
  have hdiag : ∑ m ∈ A_k, ∫ ω, ∑ n ∈ A_k,
      ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * (f m ω * f n ω) ∂μ =
      ∑ m ∈ A_k, (m : ℝ) ^ (-(2 * σ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum' A_k fun n _ => (hint_prod m n).const_mul _]
    simp_rw [integral_const_mul, hf.integral_mul]
    have hsq_m : Squarefree m := (mem_eulerTruncationSet_props (Finset.mem_filter.mp hm).1).2
    rw [Finset.sum_eq_single m]
    · simp only [hsq_m, and_self, ↓reduceIte, mul_one]
      rw [← Real.rpow_add
        (by have := (mem_eulerTruncationSet_props (Finset.mem_filter.mp hm).1).1; positivity)]
      congr 1; ring
    · intro n _ hnm
      simp [Ne.symm hnm]
    · intro hnot
      exact absurd hm hnot
  rw [hdiag]
  have hsumm : Summable (fun n : ℕ => if k < n then (n : ℝ) ^ (-(2 * σ)) else 0) :=
    (Real.summable_nat_rpow.mpr (by linarith : -(2 * σ) < -1)).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
  have hsum_le : ∑ m ∈ A_k, (m : ℝ) ^ (-(2 * σ)) ≤
      ∑' n : ℕ, if k < n then (n : ℝ) ^ (-(2 * σ)) else 0 := by
    have heq_if : ∑ m ∈ A_k, (m : ℝ) ^ (-(2 * σ)) =
        ∑ m ∈ A_k, if k < m then (m : ℝ) ^ (-(2 * σ)) else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [ite_eq_left_iff.mpr fun hnot => absurd (Finset.mem_filter.mp hm).2 hnot]
    rw [heq_if]
    exact hsumm.sum_le_tsum A_k fun n _ => by split_ifs <;> positivity
  exact hsum_le.trans (tail_nat_rpow_le (show 1 < 2 * σ by linarith) k hk)

private lemma euler_product_ae_lower_bound_twelve {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᵐ ω ∂μ, ∃ L L_p : ℝ,
      Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
          f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
      Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L := by
  have hσ_gt : 1 / 2 < σ := hσ.1
  have hσ_lt1 : σ < 1 := hσ.2
  let ε : ℝ := (2 * σ - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let a : ℕ → ℝ := fun n => if 1 ≤ n then (n : ℝ) ^ (-σ) else 0
  have ha_summ : Summable (fun n : ℕ => a n ^ 2 * (Real.log n) ^ 2) := by
    have hC_le : ∀ n : ℕ, 1 ≤ n → (Real.log n) ^ 2 ≤ (2 / ε) ^ 2 * (n : ℝ) ^ ε := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlog : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
        have h := log_le_rpow_div hn_pos (show 0 < ε / 2 by positivity)
        calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) := h
          _ = (2 / ε) * (n : ℝ) ^ (ε / 2) := by field_simp [hε.ne']
      calc (Real.log (n : ℝ)) ^ 2 ≤ ((2 / ε) * (n : ℝ) ^ (ε / 2)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hlog 2
        _ = (2 / ε) ^ 2 * ((n : ℝ) ^ (ε / 2)) ^ 2 := by ring
        _ = (2 / ε) ^ 2 * (n : ℝ) ^ ε := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hn_pos.le]
            congr 1; norm_num
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_nat_rpow.mpr (by linarith : -(σ + 1 / 2) < -1)).mul_left ((2 / ε) ^ 2))
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have ha0 : a 0 = 0 := ite_eq_right_iff.mpr (by omega)
      rw [ha0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have ha_n : a n = (n : ℝ) ^ (-σ) := ite_eq_left_iff.mpr (by omega)
      rw [ha_n]
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hrpow : ((n : ℝ) ^ (-σ)) ^ 2 * (n : ℝ) ^ ε = (n : ℝ) ^ (-(σ + 1 / 2)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos_r.le,
          ← Real.rpow_add hn_pos_r]
        congr 1; dsimp only [ε]; push_cast; ring
      calc ((n : ℝ) ^ (-σ)) ^ 2 * (Real.log n) ^ 2
          ≤ ((n : ℝ) ^ (-σ)) ^ 2 * ((2 / ε) ^ 2 * (n : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left (hC_le n hn_pos) (sq_nonneg _)
        _ = (2 / ε) ^ 2 * (n : ℝ) ^ (-(σ + 1 / 2)) := by rw [← hrpow]; ring
  have hae_partial : ∀ᵐ ω ∂μ, ∃ L : ℝ,
      Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) := by
    refine (rademacher_menshov_ae_tendsto hf a ha_summ).mono fun ω ⟨L, hL⟩ => ⟨L, ?_⟩
    refine (hL.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    dsimp only [Function.comp_apply]
    have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have ha0 : a 0 = 0 := ite_eq_right_iff.mpr (by omega)
    rw [hrange_eq, Finset.sum_insert (by simp), partialSum_def, Nat.floor_natCast, ha0,
      zero_mul, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have han : a n = (n : ℝ) ^ (-σ) := ite_eq_left_iff.mpr (by omega)
    rw [han, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  have hae_prime : ∀ᵐ ω ∂μ, ∃ L_p : ℝ,
      Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
        f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) :=
    primeDirichletSeries_ae_tendsto hf hσ_gt
  have hE_meas : ∀ j : ℕ, Measurable (fun ω => (eulerRemainder f σ (2 ^ j) ω) ^ 2) := fun j =>
    (Finset.measurable_sum _ fun m _ => (hf.measurable m).div_const _).pow_const 2
  have hE_int : ∀ j : ℕ, Integrable (fun ω => (eulerRemainder f σ (2 ^ j) ω) ^ 2) μ := fun j => by
    let A_j := (eulerTruncationSet (2 ^ j)).filter (fun m => 2 ^ j < m)
    refine Integrable.of_bound (hE_meas j).aestronglyMeasurable
      ((∑ m ∈ A_j, (1 : ℝ)) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |eulerRemainder f σ (2 ^ j) ω| ≤ ∑ m ∈ A_j, (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
      have hm1 : 1 ≤ m := (mem_eulerTruncationSet_props (Finset.mem_filter.mp hm).1).1
      have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ σ :=
        Real.one_le_rpow (by exact_mod_cast hm1) (by linarith)
      exact div_le_one_of_le₀ ((hf.abs_le_one m ω).trans hpow1) (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hE_sum_int : Summable (fun j : ℕ => ∫ ω, (eulerRemainder f σ (2 ^ j) ω) ^ 2 ∂μ) := by
    let r : ℝ := (2 : ℝ) ^ (1 - 2 * σ)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun j => ?_) ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_right (2 * σ - 1)⁻¹)
    have h1 := integral_eulerRemainder_sq_le hf hσ_gt (2 ^ j) Nat.one_le_two_pow
    have hpow : ((2 ^ j : ℕ) : ℝ) ^ (1 - 2 * σ) = r ^ j := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast r j]
      dsimp only [r]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hpow, div_eq_mul_inv] at h1
    exact h1
  have hae_E : ∀ᵐ ω ∂μ, Filter.Tendsto (fun j : ℕ => eulerRemainder f σ (2 ^ j) ω)
      Filter.atTop (nhds 0) := by
    have h_ofReal : ∀ᵐ ω ∂μ,
        (∑' j : ℕ, ENNReal.ofReal ((eulerRemainder f σ (2 ^ j) ω) ^ 2)) < ⊤ := by
      refine ae_lt_top' (Measurable.tsum fun j =>
        ENNReal.measurable_ofReal.comp (hE_meas j)).aemeasurable ?_
      have h_lint : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal ((eulerRemainder f σ (2 ^ j) ω) ^ 2) ∂μ =
          ENNReal.ofReal (∫ ω, (eulerRemainder f σ (2 ^ j) ω) ^ 2 ∂μ) := fun j =>
        (ofReal_integral_eq_lintegral_ofReal (hE_int j)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
      rw [lintegral_tsum
        (f := fun j ω => ENNReal.ofReal ((eulerRemainder f σ (2 ^ j) ω) ^ 2))
        fun j => (ENNReal.measurable_ofReal.comp (hE_meas j)).aemeasurable]
      simp_rw [h_lint]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _)
        hE_sum_int]
      exact ENNReal.ofReal_ne_top
    refine h_ofReal.mono fun ω hω => ?_
    have hsumm_sq : Summable (fun j : ℕ => (eulerRemainder f σ (2 ^ j) ω) ^ 2) :=
      (ENNReal.summable_toReal hω.ne).congr fun j => ENNReal.toReal_ofReal (sq_nonneg _)
    have hsq_t := hsumm_sq.tendsto_atTop_zero
    have habs_t := (Real.continuous_sqrt.tendsto 0).comp hsq_t
    rw [Real.sqrt_zero] at habs_t
    have habs_eq : (fun j : ℕ => |eulerRemainder f σ (2 ^ j) ω|) =
        Real.sqrt ∘ (fun j : ℕ => (eulerRemainder f σ (2 ^ j) ω) ^ 2) := by
      ext j; exact (Real.sqrt_sq_eq_abs _).symm
    rw [← habs_eq] at habs_t
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_t)
  refine (hae_partial.and (hae_prime.and hae_E)).mono fun ω ⟨⟨L, hL⟩, ⟨L_p, hLp⟩, hE⟩ => ?_
  refine ⟨L, L_p, hL, hLp, ?_⟩
  have h_finite : ∀ k : ℕ,
      Real.exp ((∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ) -
        (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤
      partialSum f σ k ω + eulerRemainder f σ k ω := by
    intro k
    rw [← euler_prod_eq_partialSum_add_remainder hf σ k ω]
    have hpos_terms : ∀ p ∈ (Finset.Iic k).subtype Nat.Prime,
        0 < 1 + f p.1 ω / (p.1 : ℝ) ^ σ := by
      intro p _
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
      have hpow_gt : (1 : ℝ) < (p.1 : ℝ) ^ σ :=
        Real.one_lt_rpow (by linarith) (by linarith)
      have habs : |f p.1 ω / (p.1 : ℝ) ^ σ| < 1 := by
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.1) _),
          div_lt_one (by positivity)]
        exact (hf.abs_le_one p.1 ω).trans_lt hpow_gt
      linarith [(abs_lt.mp habs).1]
    have hprod_pos : 0 < ∏ p ∈ (Finset.Iic k).subtype Nat.Prime,
        (1 + f p.1 ω / (p.1 : ℝ) ^ σ) :=
      Finset.prod_pos hpos_terms
    rw [← Real.exp_log hprod_pos, Real.log_prod fun p hp => (hpos_terms p hp).ne']
    refine Real.exp_le_exp.mpr ?_
    have hterm_log : ∀ p ∈ (Finset.Iic k).subtype Nat.Prime,
        f p.1 ω / (p.1 : ℝ) ^ σ - (1 / 2) * (p.1 : ℝ) ^ (-(2 * σ)) -
          4 * (p.1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        Real.log (1 + f p.1 ω / (p.1 : ℝ) ^ σ) := by
      intro p _
      let u := f p.1 ω / (p.1 : ℝ) ^ σ
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
      have hf_abs : |f p.1 ω| = 1 := by
        rcases hf.prime_sign p.1 p.2 ω with h1 | h1 <;> simp [h1]
      have hu_abs : |u| = (p.1 : ℝ) ^ (-σ) := by
        dsimp only [u]
        rw [abs_div, hf_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.1) _),
          one_div, ← Real.rpow_neg (Nat.cast_nonneg p.1)]
      have hu_le34 : |u| ≤ 3 / 4 := by
        rw [hu_abs]
        have h1 : (p.1 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity)
              (show (0 : ℝ) < 2 by norm_num),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact h1.trans h2
      have hu_sq : u ^ 2 = (p.1 : ℝ) ^ (-(2 * σ)) := by
        rw [← sq_abs, hu_abs, ← Real.rpow_natCast ((p.1 : ℝ) ^ (-σ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg p.1)]
        congr 1; push_cast; ring
      have hu_cube : |u| ^ 3 ≤ (p.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hu_abs, ← Real.rpow_natCast ((p.1 : ℝ) ^ (-σ)) 3,
          ← Real.rpow_mul (Nat.cast_nonneg p.1)]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast; linarith
      have hlog_u := log_one_add_lower_bound hu_le34
      dsimp only [u] at hlog_u hu_sq hu_cube
      linarith
    have hsum_log : (∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ) -
        (1 / 2) * (∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(2 * σ))) -
        4 * (∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, Real.log (1 + f p.1 ω / (p.1 : ℝ) ^ σ) := by
      have hlin : (∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ) -
          (1 / 2) * (∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(2 * σ))) -
          4 * (∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(3 / 2 : ℝ))) =
          ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
            (f p.1 ω / (p.1 : ℝ) ^ σ - (1 / 2) * (p.1 : ℝ) ^ (-(2 * σ)) -
              4 * (p.1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hlin]
      exact Finset.sum_le_sum hterm_log
    have hprime2 : ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(2 * σ)) ≤
        Real.log ((σ - 1 / 2)⁻¹) := by
      have h1 : ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(2 * σ)) ≤
          ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ)) := by
        let emb : {p : ℕ // Nat.Prime p} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
        let g : ℕ → ℝ := fun n => if Nat.Prime n then (n : ℝ) ^ (-(2 * σ)) else 0
        have hsum_emb : ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(2 * σ)) =
            ∑ n ∈ ((Finset.Iic k).subtype Nat.Prime).map emb, g n := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [g, emb, Function.Embedding.coeFn_mk]
          exact (ite_eq_left_iff.mpr fun hnot => absurd p.2 hnot).symm
        have hsumm_g : Summable g :=
          (Real.summable_nat_rpow.mpr (by linarith : -(2 * σ) < -1)).of_nonneg_of_le
            (fun n => by dsimp only [g]; split_ifs <;> positivity)
            (fun n => by
              dsimp only [g]
              split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
        have htsum_eq : ∑' n : ℕ, g n = ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ)) := by
          have hsub : ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ)) =
              ∑' n : ℕ, (Set.ofPred Nat.Prime).indicator (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) n :=
            tsum_subtype (Set.ofPred Nat.Prime) (fun n : ℕ => (n : ℝ) ^ (-(2 * σ)))
          rw [hsub]
          refine tsum_congr fun n => ?_
          simp only [g, Set.indicator, Set.mem_ofPred_eq]
        rw [hsum_emb, ← htsum_eq]
        exact hsumm_g.sum_le_tsum _ (fun n _ => by dsimp only [g]; split_ifs <;> positivity)
      have h2 := prime_rpow_two_mul_tsum_le hσ_gt hσ_lt1
      have hlog_pos : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div (by linarith) hσ_lt1)
      linarith
    have hprime32 : ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
      let emb : {p : ℕ // Nat.Prime p} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
      have h1 : ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, (p.1 : ℝ) ^ (-(3 / 2 : ℝ)) =
          ∑ n ∈ ((Finset.Iic k).subtype Nat.Prime).map emb, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_map]; rfl
      rw [h1]
      exact ((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).sum_le_tsum _
        (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans zeta_rpow_three_halves_le
    linarith
  have h2pow : Filter.Tendsto (fun j : ℕ => 2 ^ j) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => hj.trans (Nat.lt_two_pow_self).le⟩
  have h_lhs : Filter.Tendsto (fun j : ℕ =>
      Real.exp ((∑ p ∈ (Finset.Iic (2 ^ j)).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ) -
        (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12)) Filter.atTop
      (nhds (Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (((hLp.comp h2pow).sub_const _).sub_const _)
  have h_rhs : Filter.Tendsto
      (fun j : ℕ => partialSum f σ ((2 ^ j : ℕ) : ℝ) ω + eulerRemainder f σ (2 ^ j) ω)
      Filter.atTop (nhds L) := by
    simpa using (hL.comp h2pow).add hE
  exact le_of_tendsto_of_tendsto h_lhs h_rhs
    (Filter.Eventually.of_forall fun j => by dsimp only; exact h_finite (2 ^ j))

/-- Euler product representation (`sign_changes_III_revision.tex`, Eq. (5)): for every
`\sigma \in (1/2, 1)`, there exists an absolute constant `C_E > 0` such that almost surely
`\sum_{n=1}^\infty f(n) n^{-\sigma}` and `\sum_p f(p) p^{-\sigma}` both converge as ordered
partial sums and satisfy
`\sum_{n=1}^\infty f(n) n^{-\sigma} \ge \exp(\sum_p f(p) p^{-\sigma} -
\frac{1}{2}\log((\sigma - 1/2)^{-1}) - C_E)`. -/
theorem euler_product_ae_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ C_E > 0, ∀ᵐ ω ∂μ, ∃ L L_p : ℝ,
      Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
          f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
      Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - C_E) ≤ L :=
  ⟨12, by norm_num, euler_product_ae_lower_bound_twelve hf hσ⟩

/-- Complement upper bound (`\delta / 2` scale) for the random Dirichlet series lower tail in
Lemma 4.2. -/
theorem euler_product_probability_half_delta_compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale θ σ
        μ ({ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
              Filter.atTop (nhds L) ∧
              Real.exp (-(1 / 2) * (Real.log x) ^ (1 - θ) /
                (Real.log (Real.log x)) ^ (δ / 2)) ≤ L}ᶜ) ≤
          ENNReal.ofReal (Real.exp (-2 * ((1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + 2 * δ)))) := by
  let a₁ : ℝ := 2 - 2 * θ
  let b₁ : ℝ := 1 + 2 * δ
  let M₁ : ℝ := 2 * θ * Real.log 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have hb₁ : 0 < b₁ := by dsimp only [b₁]; linarith
  have hM₁ : 0 < M₁ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [M₁]; positivity
  let a₂ : ℝ := 1 - θ
  let b₂ : ℝ := 1 + δ / 2
  let M₂ : ℝ := 4 * (θ / 2 + 12)
  have ha₂ : 0 < a₂ := sub_pos.mpr hθ1
  have hb₂ : 0 < b₂ := by dsimp only [b₂]; linarith
  have hM₂ : 0 < M₂ := by dsimp only [M₂]; linarith
  let B₁ : ℝ := (M₁ * ((a₁ / (2 * b₁)) ^ (-b₁))) ^ (1 / (a₁ / 2))
  let B₂ : ℝ := (M₂ * ((a₂ / (2 * b₂)) ^ (-b₂))) ^ (1 / (a₂ / 2))
  let U₁ : ℝ := max (Real.exp 1) (max (Real.exp (48 ^ (1 / δ))) (max B₁ B₂)) + 1
  have hU₁_gt_e : Real.exp 1 < U₁ := by
    have : Real.exp 1 ≤ max (Real.exp 1) (max (Real.exp (48 ^ (1 / δ))) (max B₁ B₂)) :=
      le_max_left _ _
    dsimp only [U₁]; linarith
  have hU₁_gt_48 : Real.exp (48 ^ (1 / δ)) < U₁ := by
    have : Real.exp (48 ^ (1 / δ)) ≤
        max (Real.exp 1) (max (Real.exp (48 ^ (1 / δ))) (max B₁ B₂)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [U₁]; linarith
  have hU₁_gt_B₁ : B₁ < U₁ := by
    have : B₁ ≤ max (Real.exp 1) (max (Real.exp (48 ^ (1 / δ))) (max B₁ B₂)) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    dsimp only [U₁]; linarith
  have hU₁_gt_B₂ : B₂ < U₁ := by
    have : B₂ ≤ max (Real.exp 1) (max (Real.exp (48 ^ (1 / δ))) (max B₁ B₂)) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    dsimp only [U₁]; linarith
  have hU₁_pos : 0 < U₁ := (Real.exp_pos 1).trans hU₁_gt_e
  let δ₀ : ℝ := min (1 / 4 : ℝ) (U₁ ^ (-θ))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hU₁_pos _)
  refine ⟨1 / 2 + δ₀, ⟨by linarith [min_le_right (1 / 4 : ℝ) (U₁ ^ (-θ))],
    by linarith [min_le_left (1 / 4 : ℝ) (U₁ ^ (-θ))]⟩, ?_⟩
  intro σ hσ
  dsimp only
  set x : ℝ := criticalScale θ σ
  have hσ_gt : 1 / 2 < σ := hσ.1
  have hσ_lt1 : σ < 1 := by linarith [hσ.2, min_le_left (1 / 4 : ℝ) (U₁ ^ (-θ))]
  have hx_gt1 : 1 < x := one_lt_criticalScale hσ_gt
  have hlogx_eq : Real.log x = (σ - 1 / 2) ^ (-(1 / θ)) := log_criticalScale θ σ
  have hU₁_le_logx : U₁ ≤ Real.log x := by
    rw [hlogx_eq]
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ_gt
    have hsub_le : σ - 1 / 2 ≤ U₁ ^ (-θ) := by
      linarith [hσ.2, min_le_right (1 / 4 : ℝ) (U₁ ^ (-θ))]
    have hrpow := Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le
      (show -(1 / θ) ≤ 0 by exact neg_nonpos.mpr (div_nonneg zero_le_one hθ0.le))
    have hcancel : (U₁ ^ (-θ)) ^ (-(1 / θ)) = U₁ := by
      rw [← Real.rpow_mul hU₁_pos.le]
      have : -θ * -(1 / θ) = 1 := by field_simp [hθ0.ne']
      rw [this, Real.rpow_one]
    rwa [hcancel] at hrpow
  have hlogx_gt_e : Real.exp 1 < Real.log x := hU₁_gt_e.trans_le hU₁_le_logx
  have hlogx_gt1 : 1 < Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlogx_gt_e.le
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans_le hllx_ge1
  have hsub_rpow : σ - 1 / 2 = (Real.log x) ^ (-θ) := by
    rw [hlogx_eq, ← Real.rpow_mul (sub_pos.mpr hσ_gt).le]
    have : -(1 / θ) * -θ = 1 := by field_simp [hθ0.ne']
    rw [this, Real.rpow_one]
  have hlog_sub_inv : Real.log ((σ - 1 / 2)⁻¹) = θ * Real.log (Real.log x) := by
    rw [hsub_rpow, ← Real.rpow_neg (zero_lt_one.trans hlogx_gt1).le, neg_neg,
      Real.log_rpow (zero_lt_one.trans hlogx_gt1)]
  let B : ℝ := (1 / 4) * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hCE_bound : (θ / 2) * Real.log (Real.log x) + 12 ≤ B := by
    have hM2_le := rpow_div_log_rpow_ge hlogx_gt1 ha₂ hb₂ hM₂
      (hU₁_gt_B₂.le.trans hU₁_le_logx)
    dsimp only [M₂, a₂, b₂] at hM2_le
    have hpow_split : (Real.log (Real.log x)) ^ (1 + δ / 2) =
        Real.log (Real.log x) * (Real.log (Real.log x)) ^ (δ / 2) := by
      rw [Real.rpow_add hllx_pos, Real.rpow_one]
    rw [hpow_split, le_div_iff₀ (mul_pos hllx_pos (Real.rpow_pos_of_pos hllx_pos _))] at hM2_le
    have h1 : (θ / 2) * Real.log (Real.log x) + 12 ≤ (θ / 2 + 12) * Real.log (Real.log x) := by
      nlinarith
    dsimp only [B]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hllx_pos _)]
    nlinarith [Real.rpow_pos_of_pos hllx_pos (δ / 2)]
  have h_compl_sub :
      {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
            Filter.atTop (nhds L) ∧
            Real.exp (-(1 / 2) * (Real.log x) ^ (1 - θ) /
              (Real.log (Real.log x)) ^ (δ / 2)) ≤ L}ᶜ ⊆
      {ω | ∃ L_p : ℝ, Filter.Tendsto (fun k : ℕ =>
            ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
            Filter.atTop (nhds L_p) ∧ B ≤ |L_p|} ∪
      {ω | ¬ (∃ L L_p : ℝ,
            Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
            Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
              f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
            Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L)} := by
    intro ω hω
    by_cases heuler : ∃ L L_p : ℝ,
        Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
          f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
        Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L
    · left
      obtain ⟨L, L_p, hL, hLp, hexp_le⟩ := heuler
      refine ⟨L_p, hLp, ?_⟩
      by_contra hlt
      push Not at hlt
      apply hω
      refine ⟨L, hL, ?_⟩
      have hLp_ge : -B ≤ L_p := by linarith [(abs_lt.mp hlt).1]
      have hexp_arg : -(1 / 2) * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2) ≤
          L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12 := by
        rw [hlog_sub_inv]
        have hneg_div : -(1 / 2) * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2) =
            -B - B := by
          dsimp only [B]; ring
        rw [hneg_div]
        linarith
      exact (Real.exp_le_exp.mpr hexp_arg).trans hexp_le
    · right
      exact heuler
  have h_ae_zero : μ {ω | ¬ (∃ L L_p : ℝ,
      Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
        f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
      Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L)} = 0 :=
    ae_iff.mp (euler_product_ae_lower_bound_twelve hf ⟨hσ_gt, hσ_lt1⟩)
  have hmeas_union : μ ({ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
        Filter.atTop (nhds L) ∧
        Real.exp (-(1 / 2) * (Real.log x) ^ (1 - θ) /
          (Real.log (Real.log x)) ^ (δ / 2)) ≤ L}ᶜ) ≤
      ENNReal.ofReal (2 * Real.exp (-B ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
    calc μ ({ω | _}ᶜ)
        ≤ μ ({ω | ∃ L_p : ℝ, _} ∪ {ω | ¬ (∃ L L_p : ℝ, _)}) := measure_mono h_compl_sub
      _ ≤ μ {ω | ∃ L_p : ℝ, _} + μ {ω | ¬ (∃ L L_p : ℝ, _)} := measure_union_le _ _
      _ = μ {ω | ∃ L_p : ℝ, _} := by rw [h_ae_zero, add_zero]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-B ^ 2 /
            (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) :=
          lemma_hoeffding_abs_tendsto hf hσ_gt hB_pos
  refine hmeas_union.trans (ENNReal.ofReal_le_ofReal ?_)
  set V : ℝ := ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))
  have hV_pos : 0 < V := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _)
    ((prime_rpow_two_mul_summable hσ_gt).le_tsum ⟨2, Nat.prime_two⟩
      (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hV_le : V ≤ θ * Real.log (Real.log x) := by
    have hlog_pos : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div (by linarith) hσ_lt1)
    linarith [prime_rpow_two_mul_tsum_le hσ_gt hσ_lt1]
  let T : ℝ := (1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
    (Real.log (Real.log x)) ^ (1 + 2 * δ)
  have hT_ge_log2 : Real.log 2 ≤ T := by
    have hM1_le := rpow_div_log_rpow_ge hlogx_gt1 ha₁ hb₁ hM₁
      (hU₁_gt_B₁.le.trans hU₁_le_logx)
    dsimp only [M₁, a₁, b₁, T] at hM1_le ⊢
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hllx_pos _)] at hM1_le ⊢
    have hmul := mul_le_mul_of_nonneg_left hM1_le (show 0 ≤ (2 * θ)⁻¹ by positivity)
    have hcancel : (2 * θ)⁻¹ * (2 * θ * Real.log 2 * (Real.log (Real.log x)) ^ (1 + 2 * δ)) =
        Real.log 2 * (Real.log (Real.log x)) ^ (1 + 2 * δ) := by
      field_simp [hθ0.ne']
    rw [hcancel] at hmul
    calc Real.log 2 * (Real.log (Real.log x)) ^ (1 + 2 * δ)
        ≤ (2 * θ)⁻¹ * (Real.log x) ^ (2 - 2 * θ) := hmul
      _ = 1 / (2 * θ) * (Real.log x) ^ (2 - 2 * θ) := by ring
  have hllx_delta_ge48 : 48 ≤ (Real.log (Real.log x)) ^ δ := by
    have hllx_ge : 48 ^ (1 / δ) ≤ Real.log (Real.log x) := by
      calc 48 ^ (1 / δ) = Real.log (Real.exp (48 ^ (1 / δ))) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.log x) :=
            Real.log_le_log (Real.exp_pos _) (hU₁_gt_48.le.trans hU₁_le_logx)
    calc (48 : ℝ) = (48 ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num)]
          have : (1 / δ) * δ = 1 := by field_simp [hδ.ne']
          rw [this, Real.rpow_one]
      _ ≤ (Real.log (Real.log x)) ^ δ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hllx_ge hδ.le
  have hBsq_eq : B ^ 2 / (2 * (θ * Real.log (Real.log x))) =
      (1 / (32 * θ)) * (Real.log x) ^ (2 - 2 * θ) / (Real.log (Real.log x)) ^ (1 + δ) := by
    dsimp only [B]
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((Real.log x) ^ (1 - θ)) 2,
      ← Real.rpow_mul (zero_lt_one.trans hlogx_gt1).le,
      ← Real.rpow_natCast ((Real.log (Real.log x)) ^ (δ / 2)) 2,
      ← Real.rpow_mul hllx_pos.le, div_div, mul_comm _ (2 * (θ * Real.log (Real.log x))),
      ← mul_assoc]
    have hpow_llx : Real.log (Real.log x) * (Real.log (Real.log x)) ^ (δ / 2 * (2 : ℕ)) =
        (Real.log (Real.log x)) ^ (1 + δ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log (Real.log x))]
      rw [← Real.rpow_add hllx_pos]
      congr 1; push_cast; ring
    have hnum_exp : (Real.log x) ^ ((1 - θ) * (2 : ℕ)) = (Real.log x) ^ (2 - 2 * θ) := by
      congr 1; push_cast; ring
    rw [mul_assoc (2 * θ), hpow_llx, hnum_exp]
    ring
  have h3T_le : 3 * T ≤ B ^ 2 / (2 * V) := by
    have h1 : 3 * T ≤ (1 / (32 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
        (Real.log (Real.log x)) ^ (1 + δ) := by
      dsimp only [T]
      have hpow_split : (Real.log (Real.log x)) ^ (1 + 2 * δ) =
          (Real.log (Real.log x)) ^ (1 + δ) * (Real.log (Real.log x)) ^ δ := by
        rw [← Real.rpow_add hllx_pos]
        congr 1; ring
      rw [hpow_split]
      have hnum_nn : 0 ≤ (Real.log x) ^ (2 - 2 * θ) := by positivity
      calc 3 * ((1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            ((Real.log (Real.log x)) ^ (1 + δ) * (Real.log (Real.log x)) ^ δ))
          = (3 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            ((Real.log (Real.log x)) ^ (1 + δ) * (Real.log (Real.log x)) ^ δ) := by ring
        _ ≤ (3 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            ((Real.log (Real.log x)) ^ (1 + δ) * 48) := by gcongr
        _ = (1 / (32 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + δ) := by ring
    have h2 : B ^ 2 / (2 * (θ * Real.log (Real.log x))) ≤ B ^ 2 / (2 * V) :=
      div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
    linarith
  have hexp_bound : 2 * Real.exp (-B ^ 2 / (2 * V)) ≤ Real.exp (-2 * T) := by
    have harg : -B ^ 2 / (2 * V) ≤ -2 * T - Real.log 2 := by
      have hneg : -B ^ 2 / (2 * V) = -(B ^ 2 / (2 * V)) := by ring
      rw [hneg]
      linarith
    calc 2 * Real.exp (-B ^ 2 / (2 * V))
        ≤ 2 * Real.exp (-2 * T - Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
      _ = 2 * (Real.exp (-2 * T) * (Real.exp (Real.log 2))⁻¹) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      _ = Real.exp (-2 * T) := by
          rw [Real.exp_log (by norm_num)]
          ring
  exact hexp_bound

/-- Lower-tail bound (`\delta / 2` scale) for the random Dirichlet series limit in Lemma 4.2:
for `\delta > 0` and `\theta \in (0, 1)`, for all `\sigma \in (1/2, \sigma_0]`,
`\mathbb{P}(\sum_{n=1}^\infty f(n) n^{-\sigma} \ge \exp(-\frac{1}{2} (\log x)^{1-\theta}
(\log\log x)^{-\delta/2})) \ge 1 - \exp(-\frac{1}{2\theta} (\log x)^{2-2\theta}
(\log\log x)^{-(1+2\delta)})`. -/
theorem lemma_euler_product_probability_half_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale θ σ
        ENNReal.ofReal (1 - Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + 2 * δ))) ≤
          μ {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
              Filter.atTop (nhds L) ∧
              Real.exp (-(1 / 2) * (Real.log x) ^ (1 - θ) /
                (Real.log (Real.log x)) ^ (δ / 2)) ≤ L} := by
  obtain ⟨σ₀, hσ₀, hcompl⟩ := euler_product_probability_half_delta_compl hf hδ hθ0 hθ1
  refine ⟨σ₀, hσ₀, fun {σ} hσ => ?_⟩
  dsimp only
  set x : ℝ := criticalScale θ σ
  let T : ℝ := (1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
    (Real.log (Real.log x)) ^ (1 + 2 * δ)
  have hlogx_gt1 : 1 < Real.log x := by
    rw [log_criticalScale]
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ.1
    have hsub_lt1 : σ - 1 / 2 < 1 := by linarith [hσ.2, hσ₀.2]
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hsub_pos hsub_lt1
      (neg_neg_of_pos (div_pos zero_lt_one hθ0))
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have hcompl_le : μ ({ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
        Filter.atTop (nhds L) ∧
        Real.exp (-(1 / 2) * (Real.log x) ^ (1 - θ) /
          (Real.log (Real.log x)) ^ (δ / 2)) ≤ L}ᶜ) ≤
      ENNReal.ofReal (Real.exp (-T)) := by
    refine (hcompl hσ).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    dsimp only [T]
    linarith
  have hnegT : -(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
      (Real.log (Real.log x)) ^ (1 + 2 * δ) = -T := by
    dsimp only [T]; ring
  rw [hnegT, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  let E : Set Ω := {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
    Filter.atTop (nhds L) ∧
    Real.exp (-(1 / 2) * (Real.log x) ^ (1 - θ) /
      (Real.log (Real.log x)) ^ (δ / 2)) ≤ L}
  have huniv : (1 : ℝ≥0∞) ≤ μ E + μ (Eᶜ) := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self E]
    exact measure_union_le E (Eᶜ)
  exact tsub_le_iff_right.mpr (huniv.trans (add_le_add le_rfl hcompl_le))

/-- **Lemma 4.2** (`sign_changes_III_revision.tex`, Section 4): for `\delta > 0` and
`\theta \in (0, 1)`, there exists `\sigma_0 \in (1/2, 1)` such that for all
`\sigma \in (1/2, \sigma_0]` and `x = \exp((\sigma - 1/2)^{-1/\theta})`,
`\mathbb{P}(\sum_{n=1}^\infty f(n) n^{-\sigma} \ge \exp(-2 (\log x)^{1-\theta}
(\log\log x)^{-\delta})) \ge 1 - \exp(-\frac{1}{2\theta} (\log x)^{2-2\theta}
(\log\log x)^{-(1+2\delta)})`. -/
theorem lemma_euler_product_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale θ σ
        ENNReal.ofReal (1 - Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + 2 * δ))) ≤
          μ {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
              Filter.atTop (nhds L) ∧
              Real.exp (-2 * (Real.log x) ^ (1 - θ) /
                (Real.log (Real.log x)) ^ δ) ≤ L} := by
  let a : ℝ := 1 - θ
  let b : ℝ := 1 + δ
  let M : ℝ := θ / 2 + 12
  have ha : 0 < a := sub_pos.mpr hθ1
  have hb : 0 < b := by dsimp only [b]; linarith
  have hM : 0 < M := by dsimp only [M]; linarith
  let B₀ : ℝ := (M * ((a / (2 * b)) ^ (-b))) ^ (1 / (a / 2))
  let U₁ : ℝ := max (Real.exp 1) B₀ + 1
  have hU₁_gt_e : Real.exp 1 < U₁ := by
    have : Real.exp 1 ≤ max (Real.exp 1) B₀ := le_max_left _ _; dsimp only [U₁]; linarith
  have hU₁_gt_B₀ : B₀ < U₁ := by
    have : B₀ ≤ max (Real.exp 1) B₀ := le_max_right _ _; dsimp only [U₁]; linarith
  have hU₁_pos : 0 < U₁ := (Real.exp_pos 1).trans hU₁_gt_e
  let δ₀ : ℝ := min (1 / 4 : ℝ) (U₁ ^ (-θ))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hU₁_pos _)
  refine ⟨1 / 2 + δ₀, ⟨by linarith [min_le_right (1 / 4 : ℝ) (U₁ ^ (-θ))],
    by linarith [min_le_left (1 / 4 : ℝ) (U₁ ^ (-θ))]⟩, ?_⟩
  intro σ hσ
  dsimp only
  set x : ℝ := criticalScale θ σ
  have hσ_gt : 1 / 2 < σ := hσ.1
  have hσ_lt1 : σ < 1 := by linarith [hσ.2, min_le_left (1 / 4 : ℝ) (U₁ ^ (-θ))]
  have hx_gt1 : 1 < x := one_lt_criticalScale hσ_gt
  have hlogx_eq : Real.log x = (σ - 1 / 2) ^ (-(1 / θ)) := log_criticalScale θ σ
  have hU₁_le_logx : U₁ ≤ Real.log x := by
    rw [hlogx_eq]
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ_gt
    have hsub_le : σ - 1 / 2 ≤ U₁ ^ (-θ) := by
      linarith [hσ.2, min_le_right (1 / 4 : ℝ) (U₁ ^ (-θ))]
    have hrpow := Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le
      (show -(1 / θ) ≤ 0 by exact neg_nonpos.mpr (div_nonneg zero_le_one hθ0.le))
    have hcancel : (U₁ ^ (-θ)) ^ (-(1 / θ)) = U₁ := by
      rw [← Real.rpow_mul hU₁_pos.le]
      have : -θ * -(1 / θ) = 1 := by field_simp [hθ0.ne']
      rw [this, Real.rpow_one]
    rwa [hcancel] at hrpow
  have hlogx_gt_e : Real.exp 1 < Real.log x := hU₁_gt_e.trans_le hU₁_le_logx
  have hlogx_gt1 : 1 < Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlogx_gt_e.le
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans_le hllx_ge1
  have hsub_rpow : σ - 1 / 2 = (Real.log x) ^ (-θ) := by
    rw [hlogx_eq, ← Real.rpow_mul (sub_pos.mpr hσ_gt).le]
    have : -(1 / θ) * -θ = 1 := by field_simp [hθ0.ne']
    rw [this, Real.rpow_one]
  have hlog_sub_inv : Real.log ((σ - 1 / 2)⁻¹) = θ * Real.log (Real.log x) := by
    rw [hsub_rpow, ← Real.rpow_neg (zero_lt_one.trans hlogx_gt1).le, neg_neg,
      Real.log_rpow (zero_lt_one.trans hlogx_gt1)]
  let B : ℝ := (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ δ
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hCE_bound : (θ / 2) * Real.log (Real.log x) + 12 ≤ B := by
    have hM_le := rpow_div_log_rpow_ge hlogx_gt1 ha hb hM
      (hU₁_gt_B₀.le.trans hU₁_le_logx)
    dsimp only [M, a, b] at hM_le
    have hpow_split : (Real.log (Real.log x)) ^ (1 + δ) =
        Real.log (Real.log x) * (Real.log (Real.log x)) ^ δ := by
      rw [Real.rpow_add hllx_pos, Real.rpow_one]
    rw [hpow_split, le_div_iff₀ (mul_pos hllx_pos (Real.rpow_pos_of_pos hllx_pos _))] at hM_le
    have h1 : (θ / 2) * Real.log (Real.log x) + 12 ≤ (θ / 2 + 12) * Real.log (Real.log x) := by
      nlinarith
    dsimp only [B]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hllx_pos _)]
    nlinarith [Real.rpow_pos_of_pos hllx_pos δ]
  have h_compl_sub :
      {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
            Filter.atTop (nhds L) ∧
            Real.exp (-2 * (Real.log x) ^ (1 - θ) /
              (Real.log (Real.log x)) ^ δ) ≤ L}ᶜ ⊆
      {ω | ∃ L_p : ℝ, Filter.Tendsto (fun k : ℕ =>
            ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
            Filter.atTop (nhds L_p) ∧ B ≤ -L_p} ∪
      {ω | ¬ (∃ L L_p : ℝ,
            Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
            Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
              f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
            Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L)} := by
    intro ω hω
    by_cases heuler : ∃ L L_p : ℝ,
        Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
          f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
        Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L
    · left
      obtain ⟨L, L_p, hL, hLp, hexp_le⟩ := heuler
      refine ⟨L_p, hLp, ?_⟩
      by_contra hlt
      push Not at hlt
      apply hω
      refine ⟨L, hL, ?_⟩
      have hLp_ge : -B ≤ L_p := by linarith
      have hexp_arg : -2 * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ δ ≤
          L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12 := by
        rw [hlog_sub_inv]
        have hneg_div : -2 * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ δ =
            -B - B := by
          dsimp only [B]; ring
        rw [hneg_div]
        linarith
      exact (Real.exp_le_exp.mpr hexp_arg).trans hexp_le
    · right
      exact heuler
  have h_ae_zero : μ {ω | ¬ (∃ L L_p : ℝ,
      Filter.Tendsto (fun N : ℕ => partialSum f σ N ω) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime,
        f p.1 ω / (p.1 : ℝ) ^ σ) Filter.atTop (nhds L_p) ∧
      Real.exp (L_p - (1 / 2) * Real.log ((σ - 1 / 2)⁻¹) - 12) ≤ L)} = 0 :=
    ae_iff.mp (euler_product_ae_lower_bound_twelve hf ⟨hσ_gt, hσ_lt1⟩)
  set V : ℝ := ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))
  have hV_pos : 0 < V := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _)
    ((prime_rpow_two_mul_summable hσ_gt).le_tsum ⟨2, Nat.prime_two⟩
      (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hV_le : V ≤ θ * Real.log (Real.log x) := by
    have hlog_pos : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div (by linarith) hσ_lt1)
    linarith [prime_rpow_two_mul_tsum_le hσ_gt hσ_lt1]
  have hBsq : -B ^ 2 / (2 * V) ≤
      -(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) / (Real.log (Real.log x)) ^ (1 + 2 * δ) := by
    have h1 : B ^ 2 / (2 * (θ * Real.log (Real.log x))) ≤ B ^ 2 / (2 * V) :=
      div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
    have h2 : B ^ 2 / (2 * (θ * Real.log (Real.log x))) =
        (1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) / (Real.log (Real.log x)) ^ (1 + 2 * δ) := by
      dsimp only [B]
      rw [div_pow, ← Real.rpow_natCast ((Real.log x) ^ (1 - θ)) 2,
        ← Real.rpow_mul (zero_lt_one.trans hlogx_gt1).le,
        ← Real.rpow_natCast ((Real.log (Real.log x)) ^ δ) 2,
        ← Real.rpow_mul hllx_pos.le, div_div, mul_comm _ (2 * (θ * Real.log (Real.log x))),
        ← mul_assoc]
      have hpow_llx : Real.log (Real.log x) * (Real.log (Real.log x)) ^ (δ * (2 : ℕ)) =
          (Real.log (Real.log x)) ^ (1 + 2 * δ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (Real.log x))]
        rw [← Real.rpow_add hllx_pos]
        congr 1; push_cast; ring
      have hnum_exp : (Real.log x) ^ ((1 - θ) * (2 : ℕ)) = (Real.log x) ^ (2 - 2 * θ) := by
        congr 1; push_cast; ring
      rw [mul_assoc (2 * θ), hpow_llx, hnum_exp]
      ring
    have hneg1 : -B ^ 2 / (2 * V) = -(B ^ 2 / (2 * V)) := by ring
    have hneg2 : -(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
        (Real.log (Real.log x)) ^ (1 + 2 * δ) =
        -((1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
          (Real.log (Real.log x)) ^ (1 + 2 * δ)) := by ring
    rw [hneg1, hneg2]
    linarith
  have hcompl_le : μ ({ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
        Filter.atTop (nhds L) ∧
        Real.exp (-2 * (Real.log x) ^ (1 - θ) /
          (Real.log (Real.log x)) ^ δ) ≤ L}ᶜ) ≤
      ENNReal.ofReal (Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
        (Real.log (Real.log x)) ^ (1 + 2 * δ))) := by
    calc μ ({ω | _}ᶜ)
        ≤ μ ({ω | ∃ L_p : ℝ, _} ∪ {ω | ¬ (∃ L L_p : ℝ, _)}) := measure_mono h_compl_sub
      _ ≤ μ {ω | ∃ L_p : ℝ, _} + μ {ω | ¬ (∃ L L_p : ℝ, _)} := measure_union_le _ _
      _ = μ {ω | ∃ L_p : ℝ, _} := by rw [h_ae_zero, add_zero]
      _ ≤ ENNReal.ofReal (Real.exp (-B ^ 2 / (2 * V))) :=
          lemma_hoeffding_neg hf hσ_gt hB_pos
      _ ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + 2 * δ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hBsq)
  rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  let E : Set Ω := {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
    Filter.atTop (nhds L) ∧
    Real.exp (-2 * (Real.log x) ^ (1 - θ) /
      (Real.log (Real.log x)) ^ δ) ≤ L}
  have huniv : (1 : ℝ≥0∞) ≤ μ E + μ (Eᶜ) := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self E]
    exact measure_union_le E (Eᶜ)
  exact tsub_le_iff_right.mpr (huniv.trans (add_le_add le_rfl hcompl_le))

end EulerProductAndLemma42

end Papers.arxiv_2408_15589
end

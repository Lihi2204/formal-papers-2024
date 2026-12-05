module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.YoungMeasures

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Dyadic Step Density for Valadier Approximation

This module proves that dyadic step graph functions `stepGraphFunction (2 ^ k) v` are dense in
`L¹(unitMeasure)`. Using this density, `ValadierRecovery.lean` and `ValadierBinary.lean`
construct deterministic step-graph recovery sequences `stepGraphFunction (m n) (u n)` converging
narrowly to bounded and binary Young measures along any sequence `m n → ∞`, as used in
Sections 5.2 and 6.1.2 of Zhang--Scott--Du--Porter (`arXiv:2408.00422v8`).

## Main declarations

- `Papers.arxiv_2408_00422.dyadic_step_density_L1`: density of dyadic step graph functions
  `stepGraphFunction (2 ^ k) v` in `L¹(unitMeasure)`.

(Bounded deterministic recovery sequences are in `ValadierRecovery.lean`, and closedness of binary
Young measures plus binary deterministic recovery sequences are in `ValadierBinary.lean`.)

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 6.1.2, proof of Theorem `\label{thm: dirichlet gamma convergence}`
(invoking Valadier's narrow density theorem `\cite[Proposition 8]{valadier1990young}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

section DyadicDensity

private lemma stepInterval_pow_two_sub_subset {k K : ℕ} (hk : k ≤ K) (p : Fin (2 ^ k))
    {q : Fin (2 ^ K)} (hq : q.val / 2 ^ (K - k) = p.val) :
    stepInterval (2 ^ K) q ⊆ stepInterval (2 ^ k) p := by
  have hk_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hK_pos : (0 : ℝ) < (2 ^ K : ℕ) := by positivity
  have hd_pos : 0 < 2 ^ (K - k) := Nat.pow_pos (by decide)
  have hpow : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hq_lo : p.val * 2 ^ (K - k) ≤ q.val := by
    rw [← hq]; exact Nat.div_mul_le_self q.val _
  have hq_hi : q.val + 1 ≤ (p.val + 1) * 2 ^ (K - k) := by
    have hdm := Nat.div_add_mod q.val (2 ^ (K - k))
    have hmlt := Nat.mod_lt q.val hd_pos
    rw [hq] at hdm
    nlinarith
  have hlo_nat : p.val * 2 ^ K ≤ q.val * 2 ^ k := by
    calc p.val * 2 ^ K = (p.val * 2 ^ (K - k)) * 2 ^ k := by rw [hpow]; ring
      _ ≤ q.val * 2 ^ k := Nat.mul_le_mul_right _ hq_lo
  have hhi_nat : (q.val + 1) * 2 ^ k ≤ (p.val + 1) * 2 ^ K := by
    calc (q.val + 1) * 2 ^ k ≤ ((p.val + 1) * 2 ^ (K - k)) * 2 ^ k :=
          Nat.mul_le_mul_right _ hq_hi
      _ = (p.val + 1) * 2 ^ K := by rw [hpow]; ring
  have hlo_r : (p.val : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (q.val : ℝ) / ((2 ^ K : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hk_pos hK_pos]
    exact_mod_cast hlo_nat
  have hhi_r : ((q.val : ℝ) + 1) / ((2 ^ K : ℕ) : ℝ) ≤
      ((p.val : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hK_pos hk_pos]
    exact_mod_cast hhi_nat
  intro x hxq
  by_cases hp0 : p.val = 0
  · rw [stepInterval_zero p hp0]
    have hhi0 : ((q.val : ℝ) + 1) / ((2 ^ K : ℕ) : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
      simpa [hp0] using hhi_r
    by_cases hq0 : q.val = 0
    · rw [stepInterval_zero q hq0] at hxq
      have hK_le_k : 1 / ((2 ^ K : ℕ) : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
        simpa [hq0] using hhi0
      exact ⟨hxq.1, hxq.2.trans_le hK_le_k⟩
    · rw [stepInterval_of_ne_zero q hq0] at hxq
      have hqpos : (0 : ℝ) < (q.val : ℝ) / ((2 ^ K : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) hK_pos
      exact ⟨lt_of_lt_of_le hqpos hxq.1, hxq.2.trans_le hhi0⟩
  · rw [stepInterval_of_ne_zero p hp0]
    have hq0 : q.val ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_div] at hq
      exact hp0 hq.symm
    rw [stepInterval_of_ne_zero q hq0] at hxq
    exact ⟨hlo_r.trans hxq.1, hxq.2.trans_le hhi_r⟩

private lemma iUnion_stepInterval_pow_two_sub {k K : ℕ} (hk : k ≤ K) (p : Fin (2 ^ k)) :
    (⋃ q ∈ Finset.univ.filter (fun q : Fin (2 ^ K) ↦ q.val / 2 ^ (K - k) = p.val),
      stepInterval (2 ^ K) q) = stepInterval (2 ^ k) p := by
  have hpow : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨q, hq_div, hxq⟩
    exact stepInterval_pow_two_sub_subset hk p hq_div hxq
  · intro hxp
    have hx_mem : x ∈ unitOpenInterval := stepInterval_subset_unitOpenInterval (2 ^ k) p hxp
    rw [← iUnion_stepInterval_eq_unitOpenInterval (n := 2 ^ K) (Nat.pow_pos (by decide)),
      Set.mem_iUnion] at hx_mem
    obtain ⟨q, hxq⟩ := hx_mem
    refine ⟨q, ?_, hxq⟩
    by_contra hne
    have hq_lt : q.val / 2 ^ (K - k) < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hpow]
      exact q.isLt
    let r : Fin (2 ^ k) := ⟨q.val / 2 ^ (K - k), hq_lt⟩
    have hr_ne : r ≠ p := fun h ↦ hne (congrArg Fin.val h)
    have hx_r : x ∈ stepInterval (2 ^ k) r :=
      stepInterval_pow_two_sub_subset hk r rfl hxq
    exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval (2 ^ k) hr_ne) hx_r hxp

private lemma exists_dyadic_finset_approx_generateSetAlgebra {t : Set ℝ}
    (ht : t ∈ generateSetAlgebra (Set.range Set.Iio)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (S : Finset (Fin (2 ^ k))),
      unitMeasure (symmDiff t (⋃ p ∈ S, stepInterval (2 ^ k) p)) < ENNReal.ofReal δ := by
  induction ht using generateSetAlgebra_induction generalizing δ with
  | base u hu =>
    rcases hu with ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) < δ := by
      simpa [one_div, inv_pow] using hk
    let n : ℕ := 2 ^ k
    have hn_pos : 0 < n := Nat.pow_pos (by decide)
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let S : Finset (Fin n) := Finset.univ.filter fun p : Fin n ↦
      ((p.val : ℝ) + 1) / (n : ℝ) ≤ a
    refine ⟨k, S, ?_⟩
    let U : Set ℝ := ⋃ p ∈ S, stepInterval n p
    have hU_sub : U ⊆ Set.Iio a := by
      refine Set.iUnion₂_subset fun p hp ↦ ?_
      have hpa : ((p.val : ℝ) + 1) / (n : ℝ) ≤ a := (Finset.mem_filter.mp hp).2
      intro x hx
      have hx_lt : x < ((p.val : ℝ) + 1) / (n : ℝ) := by
        rw [stepInterval_def] at hx
        split_ifs at hx with h0
        · simpa [h0] using hx.2
        · exact hx.2
      exact hx_lt.trans_le hpa
    have hdiff_sub : symmDiff (Set.Iio a) U ∩ unitOpenInterval ⊆
        Set.Ico (max 0 (a - 1 / (n : ℝ))) a := by
      intro x ⟨hx_sd, hx_01⟩
      have hx_in : x ∈ Set.Iio a \ U := by
        rcases hx_sd with h | h
        · exact h
        · exact absurd (hU_sub h.1) h.2
      have hx_lt_a : x < a := hx_in.1
      have hx_mem := hx_01
      rw [← iUnion_stepInterval_eq_unitOpenInterval hn_pos, Set.mem_iUnion] at hx_mem
      obtain ⟨p, hxp⟩ := hx_mem
      have hp_not : p ∉ S := fun hp ↦ hx_in.2 (Set.mem_biUnion hp hxp)
      have ha_lt : a < ((p.val : ℝ) + 1) / (n : ℝ) := by
        by_contra! hle
        exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hle⟩)
      have hp_lo : (p.val : ℝ) / (n : ℝ) ≤ x := by
        rw [stepInterval_def] at hxp
        split_ifs at hxp with h0
        · simp only [h0, Nat.cast_zero, zero_div]
          exact hxp.1.le
        · exact hxp.1
      have hsub_le : a - 1 / (n : ℝ) ≤ x := by
        have heq : ((p.val : ℝ) + 1) / (n : ℝ) - 1 / (n : ℝ) = (p.val : ℝ) / (n : ℝ) := by
          field_simp [hnr_pos.ne']
          ring
        linarith
      exact ⟨max_le (hx_01.1.le) hsub_le, hx_lt_a⟩
    have hmeas_le : unitMeasure (symmDiff (Set.Iio a) U) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
      have h1 : unitMeasure (symmDiff (Set.Iio a) U) =
          volume (symmDiff (Set.Iio a) U ∩ unitOpenInterval) := by
        rw [unitMeasure_def, unitOpenInterval_def,
          Measure.restrict_apply' measurableSet_Ioo]
      rw [h1]
      refine (measure_mono hdiff_sub).trans ?_
      rw [Real.volume_Ico]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [le_max_right (0 : ℝ) (a - 1 / (n : ℝ))]
    exact hmeas_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hk')
  | empty =>
    refine ⟨0, ∅, ?_⟩
    simpa [Set.biUnion_empty, symmDiff_self] using ENNReal.ofReal_pos.mpr hδ
  | compl u hu ih =>
    obtain ⟨k, S, hlt⟩ := ih hδ
    refine ⟨k, Sᶜ, ?_⟩
    have hn_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hcomp_eq : ∀ᵐ x ∂unitMeasure,
        x ∈ symmDiff uᶜ (⋃ p ∈ Sᶜ, stepInterval (2 ^ k) p) ↔
          x ∈ symmDiff u (⋃ p ∈ S, stepInterval (2 ^ k) p) := by
      filter_upwards [ae_mem_unitOpenInterval] with x hx
      have hx_mem := hx
      rw [← iUnion_stepInterval_eq_unitOpenInterval hn_pos, Set.mem_iUnion] at hx_mem
      obtain ⟨q, hxq⟩ := hx_mem
      have hmem_iff' : (x ∈ ⋃ p ∈ Sᶜ, stepInterval (2 ^ k) p) ↔
          ¬(x ∈ ⋃ p ∈ S, stepInterval (2 ^ k) p) := by
        constructor
        · intro h1 h2
          rcases Set.mem_iUnion₂.mp h1 with ⟨p, hp, hxp⟩
          rcases Set.mem_iUnion₂.mp h2 with ⟨r, hr, hxr⟩
          have hpr : p = r := by
            by_contra hne
            exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval (2 ^ k) hne) hxp hxr
          subst hpr
          exact (Finset.mem_compl.mp hp) hr
        · intro hnot
          exact Set.mem_biUnion (Finset.mem_compl.mpr fun hq ↦ hnot (Set.mem_biUnion hq hxq)) hxq
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, hmem_iff']
      tauto
    rwa [measure_congr (Filter.eventuallyEqSet_iff.mpr hcomp_eq)]
  | union u v hu hv ihu ihv =>
    obtain ⟨k₁, S₁, h₁⟩ := ihu (half_pos hδ)
    obtain ⟨k₂, S₂, h₂⟩ := ihv (half_pos hδ)
    let K : ℕ := max k₁ k₂
    have hk₁ : k₁ ≤ K := le_max_left _ _
    have hk₂ : k₂ ≤ K := le_max_right _ _
    let lift : ∀ {k : ℕ}, k ≤ K → Finset (Fin (2 ^ k)) → Finset (Fin (2 ^ K)) :=
      fun {_k} _ S ↦ Finset.univ.filter fun q : Fin (2 ^ K) ↦
        ∃ p ∈ S, q.val / 2 ^ (K - _k) = p.val
    have hEq : ∀ {k : ℕ} (hk : k ≤ K) (S : Finset (Fin (2 ^ k))),
        (⋃ q ∈ lift hk S, stepInterval (2 ^ K) q) = ⋃ p ∈ S, stepInterval (2 ^ k) p := by
      intro k hk S
      ext x
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, lift]
      constructor
      · rintro ⟨q, ⟨p, hp, hdiv⟩, hxq⟩
        refine ⟨p, hp, ?_⟩
        rw [← iUnion_stepInterval_pow_two_sub hk p]
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hdiv⟩) hxq
      · rintro ⟨p, hp, hxp⟩
        rw [← iUnion_stepInterval_pow_two_sub hk p] at hxp
        rcases Set.mem_iUnion₂.mp hxp with ⟨q, hq_filt, hxq⟩
        exact ⟨q, ⟨p, hp, (Finset.mem_filter.mp hq_filt).2⟩, hxq⟩
    refine ⟨K, lift hk₁ S₁ ∪ lift hk₂ S₂, ?_⟩
    have hUnionEq : (⋃ q ∈ lift hk₁ S₁ ∪ lift hk₂ S₂, stepInterval (2 ^ K) q) =
        (⋃ p ∈ S₁, stepInterval (2 ^ k₁) p) ∪ (⋃ p ∈ S₂, stepInterval (2 ^ k₂) p) := by
      rw [← hEq hk₁ S₁, ← hEq hk₂ S₂]
      ext x
      simp only [Finset.mem_union, Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨q, h1 | h2, hxq⟩
        · exact Or.inl ⟨q, h1, hxq⟩
        · exact Or.inr ⟨q, h2, hxq⟩
      · rintro (⟨q, h1, hxq⟩ | ⟨q, h2, hxq⟩)
        · exact ⟨q, Or.inl h1, hxq⟩
        · exact ⟨q, Or.inr h2, hxq⟩
    rw [hUnionEq]
    have hsub : symmDiff (u ∪ v) ((⋃ p ∈ S₁, stepInterval (2 ^ k₁) p) ∪
          (⋃ p ∈ S₂, stepInterval (2 ^ k₂) p)) ⊆
        symmDiff u (⋃ p ∈ S₁, stepInterval (2 ^ k₁) p) ∪
          symmDiff v (⋃ p ∈ S₂, stepInterval (2 ^ k₂) p) := Set.union_symmDiff_union_subset ..
    have hadd : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
    calc unitMeasure (symmDiff (u ∪ v) ((⋃ p ∈ S₁, stepInterval (2 ^ k₁) p) ∪
            (⋃ p ∈ S₂, stepInterval (2 ^ k₂) p)))
        ≤ unitMeasure (symmDiff u (⋃ p ∈ S₁, stepInterval (2 ^ k₁) p) ∪
            symmDiff v (⋃ p ∈ S₂, stepInterval (2 ^ k₂) p)) := measure_mono hsub
      _ ≤ unitMeasure (symmDiff u (⋃ p ∈ S₁, stepInterval (2 ^ k₁) p)) +
            unitMeasure (symmDiff v (⋃ p ∈ S₂, stepInterval (2 ^ k₂) p)) := measure_union_le _ _
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add h₁ h₂
      _ = ENNReal.ofReal δ := hadd

/-- Density of dyadic step graph functions `stepGraphFunction (2 ^ k) v` in `L¹(unitMeasure)`. -/
theorem dyadic_step_density_L1 {g : ℝ → ℝ} (hg : Integrable g unitMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (v : Fin (2 ^ k) → ℝ),
      ∫ x, |g x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure < ε := by
  let P : (ℝ → ℝ) → Prop := fun f ↦
    ∀ δ > 0, ∃ (k : ℕ) (v : Fin (2 ^ k) → ℝ),
      ∫ x, |f x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure < δ
  have hdense : unitMeasure.MeasureDense (generateSetAlgebra (Set.range Set.Iio)) := by
    refine Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite unitMeasure
      isSetAlgebra_generateSetAlgebra ?_
    rw [generateFrom_generateSetAlgebra_eq, ← borel_eq_generateFrom_Iio ℝ]
    rfl
  have h_ind : ∀ (c : ℝ) ⦃s : Set ℝ⦄, MeasurableSet s → unitMeasure s < ∞ →
      P (s.indicator fun _ ↦ c) := by
    intro c s hs _ δ hδ
    by_cases hc : c = 0
    · subst hc
      refine ⟨0, fun _ ↦ 0, ?_⟩
      simpa [stepGraphFunction_def] using hδ
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    let η : ℝ := δ / (2 * |c|)
    have hη : 0 < η := by positivity
    obtain ⟨t, ht_gen, -, hst⟩ := hdense.fin_meas_approx hs (measure_ne_top unitMeasure s) η hη
    obtain ⟨k, S, htu⟩ := exists_dyadic_finset_approx_generateSetAlgebra ht_gen hη
    classical
    let U : Set ℝ := ⋃ p ∈ S, stepInterval (2 ^ k) p
    let v : Fin (2 ^ k) → ℝ := fun p ↦ if p ∈ S then c else 0
    refine ⟨k, v, ?_⟩
    have hstep_ae : stepGraphFunction (2 ^ k) v =ᵐ[unitMeasure] U.indicator fun _ ↦ c := by
      filter_upwards [ae_mem_unitOpenInterval] with x hx
      rw [← iUnion_stepInterval_eq_unitOpenInterval (n := 2 ^ k) (Nat.pow_pos (by decide)),
        Set.mem_iUnion] at hx
      obtain ⟨p, hxp⟩ := hx
      rw [stepGraphFunction_apply_of_mem v hxp]
      by_cases hp : p ∈ S
      · have hxU : x ∈ U := Set.mem_biUnion hp hxp
        simp [v, hp, hxU]
      · have hxU : x ∉ U := by
          rintro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, hxq⟩
          have hpq : p = q := by
            by_contra hne
            exact Set.disjoint_left.mp (pairwise_disjoint_stepInterval (2 ^ k) hne) hxp hxq
          exact hp (hpq ▸ hq)
        simp [v, hp, hxU]
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion S fun p _ ↦
      measurableSet_stepInterval (2 ^ k) p
    have h_eq : (fun x ↦ |(s.indicator fun _ ↦ c) x - stepGraphFunction (2 ^ k) v x|) =ᵐ[
        unitMeasure] (symmDiff s U).indicator (fun _ ↦ |c|) := by
      filter_upwards [hstep_ae] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> by_cases hxU : x ∈ U <;> simp [hxs, hxU, Set.mem_symmDiff]
    have hsd_le :
        unitMeasure (symmDiff s U) ≤ unitMeasure (symmDiff s t) + unitMeasure (symmDiff t U) :=
      (measure_mono (symmDiff_triangle s t U)).trans (measure_union_le _ _)
    have hsd_lt : unitMeasure (symmDiff s U) < ENNReal.ofReal (δ / |c|) := by
      have hadd : ENNReal.ofReal η + ENNReal.ofReal η = ENNReal.ofReal (δ / |c|) := by
        rw [← ENNReal.ofReal_add hη.le hη.le]
        congr 1
        simp only [η]
        ring
      exact hsd_le.trans_lt ((ENNReal.add_lt_add hst htu).trans_eq hadd)
    rw [integral_congr_ae h_eq, integral_indicator (hs.symmDiff hU_meas), setIntegral_const,
      smul_eq_mul, mul_comm, measureReal_def]
    calc |c| * (unitMeasure (symmDiff s U)).toReal
        < |c| * (ENNReal.ofReal (δ / |c|)).toReal :=
          mul_lt_mul_of_pos_left (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsd_lt) hc_pos
      _ = |c| * (δ / |c|) := by rw [ENNReal.toReal_ofReal (by positivity)]
      _ = δ := mul_div_cancel₀ δ hc_pos.ne'
  have h_add : ∀ ⦃f g : ℝ → ℝ⦄, Disjoint (Function.support f) (Function.support g) →
      Integrable f unitMeasure → Integrable g unitMeasure → P f → P g → P (f + g) := by
    intro f g _ hf hg hPf hPg δ hδ
    obtain ⟨k₁, v₁, h₁⟩ := hPf (δ / 2) (half_pos hδ)
    obtain ⟨k₂, v₂, h₂⟩ := hPg (δ / 2) (half_pos hδ)
    let K : ℕ := max k₁ k₂
    have hk₁ : k₁ ≤ K := le_max_left _ _
    have hk₂ : k₂ ≤ K := le_max_right _ _
    let liftFn : ∀ {k : ℕ}, k ≤ K → (Fin (2 ^ k) → ℝ) → Fin (2 ^ K) → ℝ := fun {_k} hk v q ↦
      v ⟨q.val / 2 ^ (K - _k), by
        have hpow : 2 ^ K = 2 ^ _k * 2 ^ (K - _k) := by rw [← pow_add, Nat.add_sub_of_le hk]
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hpow]
        exact q.isLt⟩
    have hstep_lift : ∀ {k : ℕ} (hk : k ≤ K) (v : Fin (2 ^ k) → ℝ),
        stepGraphFunction (2 ^ K) (liftFn hk v) =ᵐ[unitMeasure] stepGraphFunction (2 ^ k) v := by
      intro k hk v
      filter_upwards [ae_mem_unitOpenInterval] with x hx
      have hxK := hx
      rw [← iUnion_stepInterval_eq_unitOpenInterval (n := 2 ^ K) (Nat.pow_pos (by decide)),
        Set.mem_iUnion] at hxK
      obtain ⟨q, hxq⟩ := hxK
      have hpow : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      have hp_lt : q.val / 2 ^ (K - k) < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hpow]
        exact q.isLt
      let p : Fin (2 ^ k) := ⟨q.val / 2 ^ (K - k), hp_lt⟩
      have hxp : x ∈ stepInterval (2 ^ k) p :=
        stepInterval_pow_two_sub_subset hk p rfl hxq
      rw [stepGraphFunction_apply_of_mem _ hxq, stepGraphFunction_apply_of_mem _ hxp]
    let v : Fin (2 ^ K) → ℝ := fun q ↦ liftFn hk₁ v₁ q + liftFn hk₂ v₂ q
    have hv_eq : stepGraphFunction (2 ^ K) v =ᵐ[unitMeasure]
        fun x ↦ stepGraphFunction (2 ^ k₁) v₁ x + stepGraphFunction (2 ^ k₂) v₂ x := by
      filter_upwards [ae_mem_unitOpenInterval, hstep_lift hk₁ v₁, hstep_lift hk₂ v₂] with x hx h1 h2
      have hxK := hx
      rw [← iUnion_stepInterval_eq_unitOpenInterval (n := 2 ^ K) (Nat.pow_pos (by decide)),
        Set.mem_iUnion] at hxK
      obtain ⟨q, hxq⟩ := hxK
      rw [stepGraphFunction_apply_of_mem v hxq]
      have hl1 : liftFn hk₁ v₁ q = stepGraphFunction (2 ^ K) (liftFn hk₁ v₁) x :=
        (stepGraphFunction_apply_of_mem (liftFn hk₁ v₁) hxq).symm
      have hl2 : liftFn hk₂ v₂ q = stepGraphFunction (2 ^ K) (liftFn hk₂ v₂) x :=
        (stepGraphFunction_apply_of_mem (liftFn hk₂ v₂) hxq).symm
      dsimp only [v]
      rw [hl1, hl2, h1, h2]
    refine ⟨K, v, ?_⟩
    have hi1 : Integrable (fun x ↦ |f x - stepGraphFunction (2 ^ k₁) v₁ x|) unitMeasure :=
      (hf.sub (Integrable.of_bound (measurable_stepGraphFunction _ _).aestronglyMeasurable
        (∑ i, |v₁ i|) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_stepGraphFunction_le_sum v₁ x))).abs
    have hi2 : Integrable (fun x ↦ |g x - stepGraphFunction (2 ^ k₂) v₂ x|) unitMeasure :=
      (hg.sub (Integrable.of_bound (measurable_stepGraphFunction _ _).aestronglyMeasurable
        (∑ i, |v₂ i|) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_stepGraphFunction_le_sum v₂ x))).abs
    have hstep_int : Integrable (stepGraphFunction (2 ^ K) v) unitMeasure :=
      Integrable.of_bound (measurable_stepGraphFunction _ _).aestronglyMeasurable
        (∑ i, |v i|) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_stepGraphFunction_le_sum v x)
    calc ∫ x, |(f + g) x - stepGraphFunction (2 ^ K) v x| ∂unitMeasure
        ≤ ∫ x, (|f x - stepGraphFunction (2 ^ k₁) v₁ x| +
            |g x - stepGraphFunction (2 ^ k₂) v₂ x|) ∂unitMeasure := by
          refine integral_mono_ae ((hf.add hg).sub hstep_int).abs (hi1.add hi2) ?_
          filter_upwards [hv_eq] with x hx
          rw [hx, Pi.add_apply]
          calc |f x + g x - (stepGraphFunction (2 ^ k₁) v₁ x + stepGraphFunction (2 ^ k₂) v₂ x)|
              = |(f x - stepGraphFunction (2 ^ k₁) v₁ x) +
                  (g x - stepGraphFunction (2 ^ k₂) v₂ x)| := by ring_nf
            _ ≤ |f x - stepGraphFunction (2 ^ k₁) v₁ x| +
                  |g x - stepGraphFunction (2 ^ k₂) v₂ x| := abs_add_le _ _
      _ = ∫ x, |f x - stepGraphFunction (2 ^ k₁) v₁ x| ∂unitMeasure +
            ∫ x, |g x - stepGraphFunction (2 ^ k₂) v₂ x| ∂unitMeasure := integral_add hi1 hi2
      _ < δ / 2 + δ / 2 := add_lt_add h₁ h₂
      _ = δ := add_halves δ
  have h_closed : IsClosed {f : ℝ →₁[unitMeasure] ℝ | P f} := by
    rw [← isSeqClosed_iff_isClosed]
    intro fseq g hfseq hlim δ hδ
    have hnorm : Tendsto (fun n ↦ ‖fseq n - g‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hnorm (δ / 2) (half_pos hδ)
    obtain ⟨k, v, hvk⟩ := hfseq N (δ / 2) (half_pos hδ)
    refine ⟨k, v, ?_⟩
    have hg_int : Integrable (g : ℝ → ℝ) unitMeasure := L1.integrable_coeFn g
    have hfN_int : Integrable (fseq N : ℝ → ℝ) unitMeasure := L1.integrable_coeFn (fseq N)
    have hstep_int : Integrable (stepGraphFunction (2 ^ k) v) unitMeasure :=
      Integrable.of_bound (measurable_stepGraphFunction _ _).aestronglyMeasurable
        (∑ i, |v i|) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_stepGraphFunction_le_sum v x)
    have hdist : ∫ x, |(g : ℝ → ℝ) x - (fseq N : ℝ → ℝ) x| ∂unitMeasure = ‖fseq N - g‖ := by
      have hae := Lp.coeFn_sub (fseq N) g
      have heq : ∫ x, |(g : ℝ → ℝ) x - (fseq N : ℝ → ℝ) x| ∂unitMeasure =
          ∫ x, ‖((fseq N - g : ℝ →₁[unitMeasure] ℝ) : ℝ → ℝ) x‖ ∂unitMeasure := by
        refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
        dsimp only
        rw [abs_sub_comm, ← Pi.sub_apply, ← hx, Real.norm_eq_abs]
      rw [heq, ← L1.norm_eq_integral_norm]
    have hN' : ‖fseq N - g‖ < δ / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
    have hsplit_int :
        ∫ x, (|(g : ℝ → ℝ) x - (fseq N : ℝ → ℝ) x| +
            |(fseq N : ℝ → ℝ) x - stepGraphFunction (2 ^ k) v x|) ∂unitMeasure =
          ∫ x, |(g : ℝ → ℝ) x - (fseq N : ℝ → ℝ) x| ∂unitMeasure +
            ∫ x, |(fseq N : ℝ → ℝ) x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure :=
      integral_add (hg_int.sub hfN_int).abs (hfN_int.sub hstep_int).abs
    calc ∫ x, |(g : ℝ → ℝ) x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure
        ≤ ∫ x, (|(g : ℝ → ℝ) x - (fseq N : ℝ → ℝ) x| +
            |(fseq N : ℝ → ℝ) x - stepGraphFunction (2 ^ k) v x|) ∂unitMeasure := by
          refine integral_mono (hg_int.sub hstep_int).abs
            ((hg_int.sub hfN_int).abs.add (hfN_int.sub hstep_int).abs) fun x ↦ ?_
          exact abs_sub_le _ _ _
      _ = ‖fseq N - g‖ +
            ∫ x, |(fseq N : ℝ → ℝ) x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure := by
          rw [hsplit_int, hdist]
      _ < δ / 2 + δ / 2 := add_lt_add hN' hvk
      _ = δ := add_halves δ
  have h_ae : ∀ ⦃f g : ℝ → ℝ⦄, f =ᵐ[unitMeasure] g → Integrable f unitMeasure → P f → P g := by
    intro f g hfg _ hPf δ hδ
    obtain ⟨k, v, hk⟩ := hPf δ hδ
    refine ⟨k, v, ?_⟩
    have heq : ∫ x, |g x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure =
        ∫ x, |f x - stepGraphFunction (2 ^ k) v x| ∂unitMeasure :=
      integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx])
    rwa [heq]
  exact Integrable.induction P h_ind h_add h_closed h_ae hg ε hε

end DyadicDensity

end Papers.arxiv_2408_00422

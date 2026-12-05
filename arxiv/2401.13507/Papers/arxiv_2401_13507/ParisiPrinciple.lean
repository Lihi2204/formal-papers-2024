module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13507.BoltzmannGibbs
public import Papers.arxiv_2401_13507.ParisiLemma

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousOn

/-!
# The Parisi Variational Principle for GREM-TAP Free Energies

Proof of Theorem 2.2 (`parisi_grem_tap_teor`), the combined Theorem 2.1 + 2.2 limiting GREM-TAP
free energy formula, and the `n = 1` REM-TAP specialization (Remark 2.3, `remark_remtap_1rsb`) for
Sebastiani and Schmidt, *On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`).

## Main declarations

* `parisiFunctional_parisiMeasure_eq_parisiValue_of_isMin`: duality equality
  `Φ[G^{q̄, m̄}] - H(G^{q̄, m̄} | μ) = parisiValue Φ φ f γ Θ μ q̄ m̄` (`main.tex:666`).
* `parisiPrinciple`, `parisiPrinciple_of_continuous`: Theorem 2.2,
  `sup_{ν ∈ K} (Φ(∫ φ dν) + ∫ f dν - H(ν | μ)) = inf_{(q, m) ∈ [inf φ, sup φ] × Δ} P(q, m)`.
* `continuousOn_parisiFunctional_of_continuous`, `continuous_parisiFunctional_of_continuous`,
  `parisiFunctional_sub_klDiv_le_parisiValue`: weak continuity and weak duality bound.
* `gremFreeEnergy_tendsto_parisiPrinciple`: combined Theorem 2.1 + 2.2 almost-sure Parisi limit
  for `gremFreeEnergy`.
* `parisiValue_one`, `parisiPrinciple_one`: `n = 1` REM-TAP case.
* `exists_parisiPrinciple_witness`: joint non-vacuity witness on `n = 2` with Gaussian disorder.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Theorem 2.1 + Theorem 2.2 (`main.tex:342-378`, `665-666`):
    `parisiFunctional_parisiMeasure_eq_parisiValue_of_isMin`, `parisiPrinciple`,
    `parisiPrinciple_of_continuous`, `gremFreeEnergy_tendsto_parisiPrinciple`.
  - Remark 2.3 (`main.tex:380-384`): `parisiValue_one`, `parisiPrinciple_one`.

## Formalization Notes

None in this module (see `ErrataCounterexamples.lean` and `README.md#formalization-notes` for
`main.tex:319,355`,
`main.tex:427`, and `main.tex:453`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

section Helpers

private lemma toReal_klDiv_prefixMarginal_eq_sum_condEnt' {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {r : ℕ} (hr : r ≤ n) :
    (klDiv (prefixMarginal r hr (parisiMeasure Φ φ f μ q m) : Measure (Fin r → ℝ))
        (prefixMarginal r hr (prodMeasure μ) : Measure (Fin r → ℝ))).toReal =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r),
        ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m j x
          ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := by
  rw [toReal_klDiv_prefixMarginal_parisiMeasure Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hr]
  have hterm : ∀ j : Fin r,
      m ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
          (∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m (j.1 + 1) x
              ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
            ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m j.1 x
              ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))) =
        ∫ x : Fin n → ℝ, parisiCondEnt Φ φ f μ q m ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ x
          ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) := fun j ↦
    (integral_parisiCondEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
      ⟨j.1, lt_of_lt_of_le j.isLt hr⟩).symm
  simp_rw [hterm]
  refine Finset.sum_bij (fun (j : Fin r) _ ↦ (⟨j.1, lt_of_lt_of_le j.isLt hr⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma entropicBound_eq_sum_filter' {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ)
    {r : ℕ} (hr : r ≤ n) :
    entropicBound γ Θ r hr =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), γ j * Θ * Real.log 2 := by
  rw [entropicBound_def, Finset.mul_sum]
  refine Finset.sum_bij (fun (j : Fin r) _ ↦ Fin.castLE hr j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro j _; dsimp only [Fin.castLE]; ring

end Helpers

/-! ### 1. Duality Equality, Theorem 2.2 (`parisi_grem_tap_teor`), and Remark 2.3 (`n = 1`) -/

section ParisiPrinciple

/-- Duality equality at a minimizer `qm = (q̄, m̄)` (`main.tex:666`):
`Φ[G^{q̄, m̄}] - H(G^{q̄, m̄} | μ) = parisiValue Φ φ f γ Θ μ q̄ m̄`. -/
theorem parisiFunctional_parisiMeasure_eq_parisiValue_of_isMin {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1) (Θ : ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0) :
    Φ (∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) -
        (klDiv (parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal =
      parisiValue Φ φ f γ Θ μ qm.1 qm.2 := by
  let G := parisiMeasure Φ φ f μ qm.1 qm.2
  have hm_pos : ∀ j : Fin n, 0 < qm.2 j := fun j ↦ parisiSimplex_pos hqm_mem.2 j
  have hq_eq : ∫ x, φ x ∂(G : Measure (Fin n → ℝ)) = qm.1 :=
    integral_varphi_parisiMeasure_eq_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem
      hqm_min (hΦ_diff qm.1 hqm_mem.1) (hΦ'_diff qm.1 hqm_mem.1) (hΦ''_neg qm.1 hqm_mem.1)
  have hφ_int_G : Integrable φ (G : Measure (Fin n → ℝ)) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ (ae_of_all _ hφ_bdd)
  have hf_int_G : Integrable f (G : Measure (Fin n → ℝ)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable Cf (ae_of_all _ hf_bdd)
  have hPn_G : ∫ x, parisiAux Φ φ f μ qm.1 qm.2 n x ∂(G : Measure (Fin n → ℝ)) =
      qm.1 * deriv Φ qm.1 + ∫ x, f x ∂(G : Measure (Fin n → ℝ)) := by
    have heq : parisiAux Φ φ f μ qm.1 qm.2 n = fun x ↦ deriv Φ qm.1 * φ x + f x :=
      funext fun x ↦ parisiAux_of_le Φ φ f μ qm.1 qm.2 le_rfl x
    rw [heq, integral_add (hφ_int_G.const_mul _) hf_int_G, integral_const_mul, hq_eq, mul_comm]
  have htele :
      (∑ k : Fin n, (qm.2 k)⁻¹ * ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
        ∂(G : Measure (Fin n → ℝ))) =
        ∫ x, parisiAux Φ φ f μ qm.1 qm.2 n x ∂(G : Measure (Fin n → ℝ)) -
          parisiAux Φ φ f μ qm.1 qm.2 0 0 := by
    have hterm : ∀ k : Fin n,
        (qm.2 k)⁻¹ * ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x ∂(G : Measure (Fin n → ℝ)) =
          ∫ x, parisiAux Φ φ f μ qm.1 qm.2 (k.1 + 1) x ∂(G : Measure (Fin n → ℝ)) -
            ∫ x, parisiAux Φ φ f μ qm.1 qm.2 k.1 x ∂(G : Measure (Fin n → ℝ)) := fun k ↦ by
      dsimp only [G]
      rw [integral_parisiCondEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1 hm_pos k]
      have hne : qm.2 k ≠ 0 := (hm_pos k).ne'
      field_simp
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        ∫ x, parisiAux Φ φ f μ qm.1 qm.2 (j + 1) x ∂(G : Measure (Fin n → ℝ)) -
          ∫ x, parisiAux Φ φ f μ qm.1 qm.2 j x ∂(G : Measure (Fin n → ℝ))),
      Finset.sum_range_sub (fun j ↦
        ∫ x, parisiAux Φ φ f μ qm.1 qm.2 j x ∂(G : Measure (Fin n → ℝ))),
      show ∫ x, parisiAux Φ φ f μ qm.1 qm.2 0 x ∂(G : Measure (Fin n → ℝ)) =
        parisiAux Φ φ f μ qm.1 qm.2 0 0 by
          simp_rw [parisiAux_zero_const Φ φ f μ qm.1 qm.2]; simp]
  have hkl_G : (klDiv (G : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal =
      ∑ k : Fin n, ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
        ∂(G : Measure (Fin n → ℝ)) := by
    have h := toReal_klDiv_prefixMarginal_eq_sum_condEnt' Φ hφ_meas hf_meas hφ_bdd hf_bdd
      μ qm.1 hm_pos le_rfl
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < n) = Finset.univ := by
      ext j; simp
    dsimp only [G]
    simpa only [prefixMarginal_self, hfilt] using h
  have hΘ_eq : Θ * Real.log 2 = ∑ k : Fin n, γ k * Θ * Real.log 2 := by
    calc Θ * Real.log 2 = 1 * (Θ * Real.log 2) := (one_mul _).symm
      _ = (∑ k : Fin n, γ k) * (Θ * Real.log 2) := by rw [hγ_sum]
      _ = ∑ k : Fin n, γ k * Θ * Real.log 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff_eq :
      parisiValue Φ φ f γ Θ μ qm.1 qm.2 -
          (Φ (∫ x, φ x ∂(G : Measure (Fin n → ℝ))) + ∫ x, f x ∂(G : Measure (Fin n → ℝ)) -
            (klDiv (G : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) =
        ∑ k : Fin n, ((qm.2 k)⁻¹ - 1) *
          (γ k * Θ * Real.log 2 - ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
            ∂(G : Measure (Fin n → ℝ))) := by
    rw [parisiValue_apply, hq_eq, hkl_G]
    have hsum_div : (∑ k : Fin n, γ k * Θ * Real.log 2 / qm.2 k) =
        ∑ k : Fin n, (qm.2 k)⁻¹ * (γ k * Θ * Real.log 2) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hP0_eq : parisiAux Φ φ f μ qm.1 qm.2 0 0 =
        qm.1 * deriv Φ qm.1 + ∫ x, f x ∂(G : Measure (Fin n → ℝ)) -
          ∑ k : Fin n, (qm.2 k)⁻¹ * ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
            ∂(G : Measure (Fin n → ℝ)) := by
      linarith [hPn_G, htele]
    rw [hP0_eq, hsum_div]
    have hsub1 : (∑ k : Fin n, (qm.2 k)⁻¹ * (γ k * Θ * Real.log 2)) -
        (∑ k : Fin n, (qm.2 k)⁻¹ * ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
          ∂(G : Measure (Fin n → ℝ))) -
        (Θ * Real.log 2 - ∑ k : Fin n, ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
          ∂(G : Measure (Fin n → ℝ))) =
        ∑ k : Fin n, ((qm.2 k)⁻¹ - 1) *
          (γ k * Θ * Real.log 2 - ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 k x
            ∂(G : Measure (Fin n → ℝ))) := by
      rw [hΘ_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hvanish : ∀ r : ℕ, ∀ hr : r ≤ n,
      (r = n ∨ (∀ h : r < n, 0 < r →
        qm.2 ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) h⟩ < qm.2 ⟨r, h⟩)) →
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r),
        ((qm.2 j)⁻¹ - 1) *
          (γ j * Θ * Real.log 2 - ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
            ∂(G : Measure (Fin n → ℝ))) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr hr_jump
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by ext j; simp
        rw [hfilt, Finset.sum_empty]
      · set k₀ : Fin n := ⟨r - 1, by omega⟩
        set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ qm.2 j = qm.2 k₀)
        set j₀ : Fin n := S.min' ⟨k₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only [k₀]; omega, rfl⟩⟩
        have hj₀_mem : j₀ ∈ S := Finset.min'_mem S _
        have hj₀_lt : j₀.1 < r := (Finset.mem_filter.mp hj₀_mem).2.1
        have hj₀_eq : qm.2 j₀ = qm.2 k₀ := (Finset.mem_filter.mp hj₀_mem).2.2
        have hj₀_le : j₀.1 ≤ n := hj₀_lt.le.trans hr
        have hmem_S : ∀ j : Fin n, j ∈ S ↔ j₀.1 ≤ j.1 ∧ j.1 < r := fun j ↦ by
          constructor
          · intro hj
            exact ⟨Fin.le_def.mp (Finset.min'_le S j hj), (Finset.mem_filter.mp hj).2.1⟩
          · intro ⟨h1, h2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_⟩
            have hj_le_k₀ : j ≤ k₀ := Fin.le_def.mpr (by dsimp only [k₀]; omega)
            have hj₀_le_j : j₀ ≤ j := Fin.le_def.mpr h1
            exact le_antisymm ((mem_parisiSimplex_iff.mp hqm_mem.2).1 hj_le_k₀)
              (hj₀_eq ▸ (mem_parisiSimplex_iff.mp hqm_mem.2).1 hj₀_le_j)
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1)) S := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          have h1 : j.1 < j₀.1 := (Finset.mem_filter.mp hj1).2
          have h2 : j₀.1 ≤ j.1 := ((hmem_S j).mp hj2).1
          omega
        have hunion : Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1) ∪ S =
            Finset.univ.filter (fun j : Fin n ↦ j.1 < r) := by
          ext j
          rw [Finset.mem_union, hmem_S j]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hj₀_jump : ∀ h : j₀.1 < n, 0 < j₀.1 →
            qm.2 ⟨j₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₀.1 1) h⟩ < qm.2 ⟨j₀.1, h⟩ :=
          fun h hj0_pos ↦ by
            set p : Fin n := ⟨j₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₀.1 1) h⟩
            have hp_lt : p < j₀ := Fin.lt_def.mpr (by dsimp only [p]; omega)
            have hp_not : p ∉ S := fun hmem ↦ absurd (Finset.min'_le S p hmem) (not_le_of_gt hp_lt)
            have hp_ne : qm.2 p ≠ qm.2 k₀ := fun heq ↦
              hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; omega, heq⟩)
            have hle := (mem_parisiSimplex_iff.mp hqm_mem.2).1 hp_lt.le
            rw [hj₀_eq] at hle
            have hlt_k₀ := lt_of_le_of_ne hle hp_ne
            rw [← hj₀_eq] at hlt_k₀
            exact hlt_k₀
        have hih := ih j₀.1 hj₀_lt hj₀_le (Or.inr hj₀_jump)
        rw [← hunion, Finset.sum_union hdisj, hih, zero_add]
        have hS_factor :
            (∑ j ∈ S, ((qm.2 j)⁻¹ - 1) *
              (γ j * Θ * Real.log 2 - ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
                ∂(G : Measure (Fin n → ℝ)))) =
              ((qm.2 k₀)⁻¹ - 1) *
                ((∑ j ∈ S, γ j * Θ * Real.log 2) -
                  ∑ j ∈ S, ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
                    ∂(G : Measure (Fin n → ℝ))) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2.2, mul_sub]
        rw [hS_factor]
        rcases eq_or_lt_of_le (parisiSimplex_le_one hqm_mem.2 k₀) with hm_one | hm_lt_one
        · by_cases hrn : r = n
          · rw [hm_one, inv_one, sub_self, zero_mul]
          · have hr_lt : r < n := lt_of_le_of_ne hr hrn
            have hSat_r := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas
              hφ_bdd hf_bdd γ Θ μ hqm_mem hqm_min hr
              (fun hlt _ ↦ by
                rcases hr_jump with h_eq | h_l
                · exact absurd h_eq hlt.ne
                · exact h_l hlt hr0)
              (fun hr_eq _ ↦ absurd hr_eq hrn)
            have hSat_j0 := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas
              hφ_bdd hf_bdd γ Θ μ hqm_mem hqm_min hj₀_le hj₀_jump
              (fun h _ ↦ absurd (h ▸ hj₀_lt) (not_lt_of_ge hr))
            rw [toReal_klDiv_prefixMarginal_eq_sum_condEnt' Φ hφ_meas hf_meas hφ_bdd hf_bdd
                μ qm.1 hm_pos hr,
              entropicBound_eq_sum_filter' γ Θ hr, ← hunion, Finset.sum_union hdisj,
              Finset.sum_union hdisj,
              ← toReal_klDiv_prefixMarginal_eq_sum_condEnt' Φ hφ_meas hf_meas hφ_bdd hf_bdd
                μ qm.1 hm_pos hj₀_le,
              ← entropicBound_eq_sum_filter' γ Θ hj₀_le, hSat_j0] at hSat_r
            dsimp only [G]
            have hsub0 : (∑ j ∈ S, γ j * Θ * Real.log 2) -
                ∑ j ∈ S, ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
                  ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) = 0 := by linarith
            rw [hsub0, mul_zero]
        · have hSat_r := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas
            hφ_bdd hf_bdd γ Θ μ hqm_mem hqm_min hr
            (fun hlt _ ↦ by
              rcases hr_jump with h_eq | h_l
              · exact absurd h_eq hlt.ne
              · exact h_l hlt hr0)
            (fun hr_eq _ ↦ by
              have hk0_eq : k₀ = ⟨n - 1, Nat.sub_lt (hr_eq ▸ hr0) Nat.zero_lt_one⟩ :=
                Fin.ext (by dsimp only [k₀]; omega)
              rwa [← hk0_eq])
          have hSat_j0 := toReal_klDiv_prefixMarginal_eq_of_isMin_jump Φ hφ_meas hf_meas
            hφ_bdd hf_bdd γ Θ μ hqm_mem hqm_min hj₀_le hj₀_jump
            (fun h _ ↦ absurd (h ▸ hj₀_lt) (not_lt_of_ge hr))
          rw [toReal_klDiv_prefixMarginal_eq_sum_condEnt' Φ hφ_meas hf_meas hφ_bdd hf_bdd
              μ qm.1 hm_pos hr,
            entropicBound_eq_sum_filter' γ Θ hr, ← hunion, Finset.sum_union hdisj,
            Finset.sum_union hdisj,
            ← toReal_klDiv_prefixMarginal_eq_sum_condEnt' Φ hφ_meas hf_meas hφ_bdd hf_bdd
              μ qm.1 hm_pos hj₀_le,
            ← entropicBound_eq_sum_filter' γ Θ hj₀_le, hSat_j0] at hSat_r
          dsimp only [G]
          have hsub0 : (∑ j ∈ S, γ j * Θ * Real.log 2) -
              ∑ j ∈ S, ∫ x, parisiCondEnt Φ φ f μ qm.1 qm.2 j x
                ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) = 0 := by linarith
          rw [hsub0, mul_zero]
  have hfull := hvanish n le_rfl (Or.inl rfl)
  have hfilt_univ : Finset.univ.filter (fun j : Fin n ↦ j.1 < n) = Finset.univ := by
    ext j; simp
  rw [hfilt_univ] at hfull
  linarith [hdiff_eq]

/-- Parisi variational principle (`main.tex:368-378`): for bounded
measurable `φ, f` and `Φ` twice differentiable with `Φ'' < 0` on `[inf φ, sup φ]`,
`sup_{ν ∈ K} (Φ(∫ φ dν) + ∫ f dν - H(ν | μ)) = inf_{(q, m) ∈ [inf φ, sup φ] × Δ} P(q, m)`. -/
theorem parisiPrinciple {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0) :
    sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
        Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
          ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
          (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
        entropicSet γ Θ μ) =
      sInf ((fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)) := by
  have hΦ_cont : ContinuousOn Φ (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ))) :=
    continuousOn_of_forall_continuousAt fun x hx ↦ (hΦ_diff x hx).continuousAt
  have hΦ'_cont : ContinuousOn (deriv Φ) (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ))) :=
    continuousOn_of_forall_continuousAt fun x hx ↦ (hΦ'_diff x hx).continuousAt
  obtain ⟨qm, hqm_mem, hqm_min⟩ := exists_isMinOn_parisiValue Φ hφ_meas hf_meas hφ_bdd hf_bdd
    hγ_pos hΘ μ hΦ_cont hΦ'_cont
  set G := parisiMeasure Φ φ f μ qm.1 qm.2
  have hG_mem : G ∈ entropicSet γ Θ μ :=
    parisiMeasure_mem_entropicSet_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem hqm_min
  have hmax : ∀ ν ∈ entropicSet γ Θ μ,
      Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
        (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal ≤
      Φ (∫ x : Fin n → ℝ, φ x ∂(G : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(G : Measure (Fin n → ℝ)) -
        (klDiv (G : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal :=
    fun ν hν ↦ le_parisiFunctional_parisiMeasure_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd
      hγ_sum Θ μ hqm_mem hqm_min hΦ_diff hΦ'_diff hΦ''_neg hν
  have heq_val := parisiFunctional_parisiMeasure_eq_parisiValue_of_isMin Φ hφ_meas hf_meas
    hφ_bdd hf_bdd hγ_sum Θ μ hqm_mem hqm_min hΦ_diff hΦ'_diff hΦ''_neg
  set lhsSet := (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
    Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
      ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
      (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
    entropicSet γ Θ μ
  set rhsSet := (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2) ''
    (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
  have hlhs_ne : lhsSet.Nonempty := ⟨_, G, hG_mem, rfl⟩
  have hlhs_bdd : BddAbove lhsSet := by
    refine ⟨Φ (∫ x : Fin n → ℝ, φ x ∂(G : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(G : Measure (Fin n → ℝ)) -
        (klDiv (G : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    exact hmax ν hν
  have hlhs_eq : sSup lhsSet =
      Φ (∫ x : Fin n → ℝ, φ x ∂(G : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(G : Measure (Fin n → ℝ)) -
        (klDiv (G : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal :=
    le_antisymm
      (csSup_le hlhs_ne fun _ ⟨ν, hν, hEq⟩ ↦ hEq ▸ hmax ν hν)
      (le_csSup hlhs_bdd ⟨G, hG_mem, rfl⟩)
  have hrhs_ne : rhsSet.Nonempty := ⟨_, qm, hqm_mem, rfl⟩
  have hrhs_bdd : BddBelow rhsSet := by
    refine ⟨parisiValue Φ φ f γ Θ μ qm.1 qm.2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hqm_min hp
  have hrhs_eq : sInf rhsSet = parisiValue Φ φ f γ Θ μ qm.1 qm.2 :=
    le_antisymm
      (csInf_le hrhs_bdd ⟨qm, hqm_mem, rfl⟩)
      (le_csInf hrhs_ne fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hqm_min hp)
  rw [hlhs_eq, hrhs_eq]
  exact heq_val

/-- Parisi variational principle specialized to continuous bounded `φ, f`
(`main.tex:355, 368-378`). -/
theorem parisiPrinciple_of_continuous {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_cont : Continuous φ) (hf_cont : Continuous f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0) :
    sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
        Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
          ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
          (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
        entropicSet γ Θ μ) =
      sInf ((fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)) :=
  parisiPrinciple Φ hφ_cont.measurable hf_cont.measurable hφ_bdd hf_bdd hγ_pos hγ_sum hΘ μ
    hΦ_diff hΦ'_diff hΦ''_neg

/-- Weak continuity of `ν ↦ Φ (∫ φ dν) + ∫ f dν` when `Φ` is continuous and `φ, f` are
continuous and bounded (`main.tex:355-356`, `\eqref{specific_functional}`). -/
theorem continuous_parisiFunctional_of_continuous {n : ℕ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_cont : Continuous φ) (hf_cont : Continuous f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf) :
    Continuous (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
      Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ))) := by
  let φ_bcf : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    ⟨⟨φ, hφ_cont⟩, 2 * Cφ, fun x y ↦ by
      rw [Real.dist_eq]
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ Cφ + Cφ := add_le_add (hφ_bdd x) (hφ_bdd y)
        _ = 2 * Cφ := by ring⟩
  let f_bcf : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    ⟨⟨f, hf_cont⟩, 2 * Cf, fun x y ↦ by
      rw [Real.dist_eq]
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ Cf + Cf := add_le_add (hf_bdd x) (hf_bdd y)
        _ = 2 * Cf := by ring⟩
  have h1 := hΦ.comp (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ_bcf)
  have h2 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f_bcf
  exact h1.add h2

/-- Weak duality bound in the Parisi principle: for every `ν ∈ entropicSet γ Θ μ` and every
`(q, m) ∈ [inf φ, sup φ] × parisiSimplex n`, `Φ[ν] - H(ν | μ) ≤ parisiValue ... q m`. -/
theorem parisiFunctional_sub_klDiv_le_parisiValue {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ)
    {q : ℝ} (hq : q ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)))
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n) :
    Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
        (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal ≤
      parisiValue Φ φ f γ Θ μ q m := by
  have hΦ_cont : ContinuousOn Φ (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ))) :=
    continuousOn_of_forall_continuousAt fun x hx ↦ (hΦ_diff x hx).continuousAt
  have hΦ'_cont : ContinuousOn (deriv Φ) (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ))) :=
    continuousOn_of_forall_continuousAt fun x hx ↦ (hΦ'_diff x hx).continuousAt
  obtain ⟨qm, hqm_mem, hqm_min⟩ := exists_isMinOn_parisiValue Φ hφ_meas hf_meas hφ_bdd hf_bdd
    hγ_pos hΘ μ hΦ_cont hΦ'_cont
  have h1 := le_parisiFunctional_parisiMeasure_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd
    hγ_sum Θ μ hqm_mem hqm_min hΦ_diff hΦ'_diff hΦ''_neg hν
  have h2 := parisiFunctional_parisiMeasure_eq_parisiValue_of_isMin Φ hφ_meas hf_meas
    hφ_bdd hf_bdd hγ_sum Θ μ hqm_mem hqm_min hΦ_diff hΦ'_diff hΦ''_neg
  have h3 : parisiValue Φ φ f γ Θ μ qm.1 qm.2 ≤ parisiValue Φ φ f γ Θ μ q m :=
    hqm_min (a := (q, m)) ⟨hq, hm⟩
  linarith

/-- Explicit formula for `parisiValue` at `n = 1` (`main.tex:380-384`): the nonlinearity
produces the same Legendre correction
`Φ(q) - q Φ'(q)`. -/
theorem parisiValue_one (Φ : ℝ → ℝ) (φ f : (Fin 1 → ℝ) → ℝ) (γ : Fin 1 → ℝ)
    (hγ_sum : ∑ k : Fin 1, γ k = 1) (Θ : ℝ) (μ : Fin 1 → ProbabilityMeasure ℝ) (q : ℝ)
    (m : Fin 1 → ℝ) :
    parisiValue Φ φ f γ Θ μ q m =
      Φ q - q * deriv Φ q +
        (m 0)⁻¹ * Real.log (∫ y : ℝ, Real.exp (m 0 * (deriv Φ q * φ (fun _ ↦ y) + f (fun _ ↦ y)))
          ∂(μ 0 : Measure ℝ)) +
        Θ * Real.log 2 * ((m 0)⁻¹ - 1) := by
  have hγ0 : γ 0 = 1 := by simpa only [Fin.sum_univ_one] using hγ_sum
  have hpar : parisiAux Φ φ f μ q m 0 0 =
      (m 0)⁻¹ * Real.log (∫ y : ℝ, Real.exp (m 0 * (deriv Φ q * φ (fun _ ↦ y) + f (fun _ ↦ y)))
        ∂(μ 0 : Measure ℝ)) := by
    rw [parisiAux_lt Φ φ f μ q m Nat.zero_lt_one]
    have hfun : (fun y : ℝ ↦ Real.exp (m ⟨0, Nat.zero_lt_one⟩ *
        parisiAux Φ φ f μ q m 1 (Function.update (0 : Fin 1 → ℝ) ⟨0, Nat.zero_lt_one⟩ y))) =
        fun y : ℝ ↦ Real.exp (m 0 * (deriv Φ q * φ (fun _ ↦ y) + f (fun _ ↦ y))) := by
      ext y
      have hupd : Function.update (0 : Fin 1 → ℝ) ⟨0, Nat.zero_lt_one⟩ y = fun _ ↦ y := by
        ext i
        rw [Subsingleton.elim i 0]
        simp
      rw [parisiAux_of_le Φ φ f μ q m le_rfl, hupd]
      rfl
    rw [show (0 : ℕ) + 1 = 1 from rfl, hfun]
    rfl
  rw [parisiValue_apply, hpar, Fin.sum_univ_one, hγ0]
  ring

/-- The `n = 1` REM-TAP Parisi variational principle (`main.tex:380-384`). -/
theorem parisiPrinciple_one (Φ : ℝ → ℝ) {φ f : (Fin 1 → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin 1 → ℝ} (hγ_sum : ∑ k : Fin 1, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin 1 → ProbabilityMeasure ℝ)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0) :
    sSup ((fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦
        Φ (∫ x : Fin 1 → ℝ, φ x ∂(ν : Measure (Fin 1 → ℝ))) +
          ∫ x : Fin 1 → ℝ, f x ∂(ν : Measure (Fin 1 → ℝ)) -
          (klDiv (ν : Measure (Fin 1 → ℝ)) (prodMeasure μ : Measure (Fin 1 → ℝ))).toReal) ''
        entropicSet γ Θ μ) =
      sInf ((fun p : ℝ × ℝ ↦
        Φ p.1 - p.1 * deriv Φ p.1 +
          p.2⁻¹ * Real.log (∫ y : ℝ, Real.exp (p.2 * (deriv Φ p.1 * φ (fun _ ↦ y) +
            f (fun _ ↦ y))) ∂(μ 0 : Measure ℝ)) +
          Θ * Real.log 2 * (p.2⁻¹ - 1)) ''
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ Set.Ioc 0 1)) := by
  have hγ_pos : ∀ k : Fin 1, 0 < γ k := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have h0 : γ 0 = 1 := by simpa only [Fin.sum_univ_one] using hγ_sum
    linarith
  have hmain := parisiPrinciple Φ hφ_meas hf_meas hφ_bdd hf_bdd hγ_pos hγ_sum hΘ μ
    hΦ_diff hΦ'_diff hΦ''_neg
  have hset_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex 1) =
      (fun p : ℝ × ℝ ↦
        Φ p.1 - p.1 * deriv Φ p.1 +
          p.2⁻¹ * Real.log (∫ y : ℝ, Real.exp (p.2 * (deriv Φ p.1 * φ (fun _ ↦ y) +
            f (fun _ ↦ y))) ∂(μ 0 : Measure ℝ)) +
          Θ * Real.log 2 * (p.2⁻¹ - 1)) ''
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ Set.Ioc 0 1) := by
    ext v
    constructor
    · rintro ⟨⟨q, m⟩, ⟨hq, hm⟩, rfl⟩
      refine ⟨(q, m 0), ⟨hq, parisiSimplex_pos hm 0, parisiSimplex_le_one hm 0⟩, ?_⟩
      exact (parisiValue_one Φ φ f γ hγ_sum Θ μ q m).symm
    · rintro ⟨⟨q, t⟩, ⟨hq, ht0, ht1⟩, rfl⟩
      refine ⟨(q, fun _ ↦ t), Set.mem_prod.mpr ⟨hq, mem_parisiSimplex_iff.mpr
        ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ht0, fun _ ↦ ht1⟩⟩, ?_⟩
      exact parisiValue_one Φ φ f γ hγ_sum Θ μ q (fun _ ↦ t)
  rwa [hset_eq] at hmain

/-- Weak continuity of `ν ↦ Φ (∫ φ dν) + ∫ f dν` assuming `Φ` is continuous only on
`[inf φ, sup φ]` and `φ, f` are continuous and bounded. -/
theorem continuousOn_parisiFunctional_of_continuous {n : ℕ} {Φ : ℝ → ℝ}
    {φ f : (Fin n → ℝ) → ℝ} (hφ_cont : Continuous φ) (hf_cont : Continuous f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (hΦ : ContinuousOn Φ (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)))) :
    Continuous (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
      Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ))) := by
  let φ_bcf : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    ⟨⟨φ, hφ_cont⟩, 2 * Cφ, fun x y ↦ by
      rw [Real.dist_eq]
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ Cφ + Cφ := add_le_add (hφ_bdd x) (hφ_bdd y)
        _ = 2 * Cφ := by ring⟩
  let f_bcf : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    ⟨⟨f, hf_cont⟩, 2 * Cf, fun x y ↦ by
      rw [Real.dist_eq]
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ Cf + Cf := add_le_add (hf_bdd x) (hf_bdd y)
        _ = 2 * Cf := by ring⟩
  have hφ_bddB : BddBelow (Set.range φ) :=
    ⟨-Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).1⟩
  have hφ_bddA : BddAbove (Set.range φ) :=
    ⟨Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).2⟩
  have hmem : ∀ ν : ProbabilityMeasure (Fin n → ℝ),
      ∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ)) ∈
        Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) := fun ν ↦ by
    have hint : Integrable φ (ν : Measure (Fin n → ℝ)) :=
      Integrable.of_bound hφ_cont.measurable.aestronglyMeasurable Cφ (ae_of_all _ hφ_bdd)
    refine ⟨?_, ?_⟩
    · rw [← show ∫ _ : Fin n → ℝ, sInf (Set.range φ) ∂(ν : Measure (Fin n → ℝ)) =
          sInf (Set.range φ) by simp]
      exact integral_mono (integrable_const _) hint fun x ↦ csInf_le hφ_bddB ⟨x, rfl⟩
    · rw [← show ∫ _ : Fin n → ℝ, sSup (Set.range φ) ∂(ν : Measure (Fin n → ℝ)) =
          sSup (Set.range φ) by simp]
      exact integral_mono hint (integrable_const _) fun x ↦ le_csSup hφ_bddA ⟨x, rfl⟩
  have h1 : Continuous (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
      Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ)))) :=
    hΦ.comp_continuous (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ_bcf)
      hmem
  have h2 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f_bcf
  exact h1.add h2

/-- Combined Boltzmann–Gibbs and Parisi variational limit (`main.tex:342-378`): for bounded
continuous `φ, f`, twice differentiable `Φ` with `Φ'' < 0` on `[inf φ, sup φ]`, and independent
GREM disorder `X`, the finite-volume GREM free energy converges almost surely to
`inf_{(q, m) ∈ [inf φ, sup φ] × Δ} P(q, m) + Θ * log 2`. -/
theorem gremFreeEnergy_tendsto_parisiPrinciple {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_cont : Continuous φ) (hf_cont : Continuous f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ
        (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
          Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
            ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)))
        X N ω) atTop
      (𝓝 (sInf ((fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)) +
        Θ * Real.log 2)) := by
  have hΦ_contOn : ContinuousOn Φ (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ))) :=
    continuousOn_of_forall_continuousAt fun x hx ↦ (hΦ_diff x hx).continuousAt
  have h_cont := continuousOn_parisiFunctional_of_continuous hφ_cont hf_cont hφ_bdd hf_bdd hΦ_contOn
  have h_bg := boltzmannGibbsPrinciple hγ_pos hγ_sum hΘ μ hX_ind hX_law h_cont
  have h_par := parisiPrinciple_of_continuous Φ hφ_cont hf_cont hφ_bdd hf_bdd hγ_pos hγ_sum hΘ μ
    hΦ_diff hΦ'_diff hΦ''_neg
  simpa only [h_par] using h_bg

/-- Joint non-vacuity witness for `parisiPrinciple_of_continuous` and
`gremFreeEnergy_tendsto_parisiPrinciple` on `n = 2` with Gaussian disorder, `Φ(x) = (1 - x^2)/4`,
`φ(x) = tanh(x₀ + x₁)^2`, and `f(x) = tanh(x₀ + x₁)`. -/
theorem exists_parisiPrinciple_witness :
    ∃ (n : ℕ) (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ) (γ : Fin n → ℝ) (Θ : ℝ)
      (μ : Fin n → ProbabilityMeasure ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : GremNode n → Ω → ℝ),
      n = 2 ∧ (∀ k : Fin n, 0 < γ k) ∧ (∑ k : Fin n, γ k = 1) ∧ 0 < Θ ∧
        Continuous φ ∧ Continuous f ∧ (∃ Cφ, ∀ x, |φ x| ≤ Cφ) ∧ (∃ Cf, ∀ x, |f x| ≤ Cf) ∧
        (∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x) ∧
        (∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
          DifferentiableAt ℝ (deriv Φ) x) ∧
        (∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), deriv (deriv Φ) x < 0) ∧
        iIndepFun X P ∧ (∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P) ∧
        (∃ x y, φ x ≠ φ y) ∧ (∃ x y, f x ≠ f y) ∧
        ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ
            (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
              Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
                ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)))
            X N ω) atTop
          (𝓝 (sInf ((fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2) ''
            (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)) +
            Θ * Real.log 2)) := by
  let Φ : ℝ → ℝ := tapPhiSK 1
  let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.tanh (x 0 + x 1) ^ 2
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.tanh (x 0 + x 1)
  let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hγ_pos : ∀ k : Fin 2, 0 < γ k := fun k ↦ by fin_cases k <;> norm_num [γ]
  have hγ_sum : ∑ k : Fin 2, γ k = 1 := by norm_num [γ, Fin.sum_univ_two]
  let μ : Fin 2 → ProbabilityMeasure ℝ := fun _ ↦ ⟨gaussianReal 0 1, inferInstance⟩
  let P : Measure (GremNode 2 → ℝ) := Measure.infinitePi fun _ : GremNode 2 ↦ gaussianReal 0 1
  let X : GremNode 2 → (GremNode 2 → ℝ) → ℝ := fun node ω ↦ ω node
  have hX_ind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : GremNode 2) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hX_law : ∀ node : GremNode 2, HasLaw (X node) (μ node.1 : Measure ℝ) P := fun node ↦
    ⟨(measurable_pi_apply node).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : GremNode 2 ↦ gaussianReal 0 1) node⟩
  have htanh_cont : Continuous Real.tanh := by
    have heq : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun y ↦ (Real.cosh_pos y).ne')
  have hsum_cont : Continuous fun x : Fin 2 → ℝ ↦ x 0 + x 1 :=
    (continuous_apply 0).add (continuous_apply 1)
  have hφ_cont : Continuous φ := (htanh_cont.comp hsum_cont).pow 2
  have hf_cont : Continuous f := htanh_cont.comp hsum_cont
  have hφ_bdd : ∀ x : Fin 2 → ℝ, |φ x| ≤ 1 := fun x ↦ by
    dsimp only [φ]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Real.tanh_sq_lt_one _).le
  have hf_bdd : ∀ x : Fin 2 → ℝ, |f x| ≤ 1 := fun x ↦ (Real.abs_tanh_lt_one _).le
  have hΦ_has : ∀ x : ℝ, HasDerivAt Φ (-(1 / 2 : ℝ) * x) x := fun x ↦ by
    have heq : Φ = fun t : ℝ ↦ (1 / 4 : ℝ) * (1 - t ^ 2) := funext fun t ↦ by
      dsimp only [Φ]
      rw [tapPhiSK_apply]
      ring
    rw [heq]
    have hpow := hasDerivAt_pow 2 x
    convert ((hasDerivAt_const x (1 : ℝ)).sub hpow).const_mul (1 / 4 : ℝ) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hΦ_deriv : deriv Φ = fun t : ℝ ↦ -(1 / 2 : ℝ) * t :=
    funext fun t ↦ (hΦ_has t).deriv
  have hΦ'_has : ∀ x : ℝ, HasDerivAt (deriv Φ) (-(1 / 2 : ℝ)) x := fun x ↦ by
    rw [hΦ_deriv]
    simpa using (hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))
  have htanh1_pos : 0 < Real.tanh (1 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh : 0 < Real.sinh 1 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      have h2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 (by norm_num)
      linarith
    exact div_pos hsinh (Real.cosh_pos 1)
  have hφ_ne : φ 0 ≠ φ (fun _ ↦ 1 / 2) := by
    dsimp only [φ]
    have h0 : Real.tanh ((0 : Fin 2 → ℝ) 0 + (0 : Fin 2 → ℝ) 1) ^ 2 = 0 := by simp
    have h1 : 0 < Real.tanh (1 / 2 + 1 / 2 : ℝ) ^ 2 := by
      rw [add_halves]
      exact sq_pos_of_pos htanh1_pos
    linarith
  have hf_ne : f 0 ≠ f (fun _ ↦ 1 / 2) := by
    dsimp only [f]
    have h0 : Real.tanh ((0 : Fin 2 → ℝ) 0 + (0 : Fin 2 → ℝ) 1) = 0 := by simp
    have h1 : 0 < Real.tanh (1 / 2 + 1 / 2 : ℝ) := by
      rw [add_halves]
      exact htanh1_pos
    linarith
  exact ⟨2, Φ, φ, f, γ, 1, μ, (GremNode 2 → ℝ), inferInstance, P, inferInstance, X,
    rfl, hγ_pos, hγ_sum, one_pos, hφ_cont, hf_cont, ⟨1, hφ_bdd⟩, ⟨1, hf_bdd⟩,
    fun x _ ↦ (hΦ_has x).differentiableAt,
    fun x _ ↦ (hΦ'_has x).differentiableAt,
    fun x _ ↦ by rw [(hΦ'_has x).deriv]; norm_num,
    hX_ind, hX_law, ⟨0, fun _ ↦ 1 / 2, hφ_ne⟩, ⟨0, fun _ ↦ 1 / 2, hf_ne⟩,
    gremFreeEnergy_tendsto_parisiPrinciple Φ hφ_cont hf_cont hφ_bdd hf_bdd
      hγ_pos hγ_sum one_pos μ hX_ind hX_law
      (fun x _ ↦ (hΦ_has x).differentiableAt)
      (fun x _ ↦ (hΦ'_has x).differentiableAt)
      (fun x _ ↦ by rw [(hΦ'_has x).deriv]; norm_num)⟩

end ParisiPrinciple

end Papers.arxiv_2401_13507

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

public import Papers.arxiv_2401_13507.KullbackLeiblerTools
public import Papers.arxiv_2401_13507.ParisiDerivatives

import Mathlib.Analysis.Convex.Deriv

/-!
# Lemma 4.1 (`lem_derivatives`): Telescoping Divergence Gaps and Parisi Measure Optimality

Proof of Lemma 4.1 (`lem_derivatives`) from Section 4 of Sebastiani and Schmidt,
*On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`).

## Main declarations

* `parisiD`, `parisiD_zero`, `parisiD_self`, `parisiD_step`, `parisiD_one_nonneg`,
  `parisiD_nonneg`: telescoping divergence gaps `D_k` (`0 ≤ k ≤ n`) between the Parisi measure
  `G^{q̄, m̄}` and any `ν ∈ entropicSet γ Θ μ` (`main.tex:558-561`, `635-663`).
* `le_parisiFunctional_parisiMeasure_of_isMin`: Lemma 4.1, proving
  maximality of `G^{q̄, m̄}` for `Φ(∫ φ dν) + ∫ f dν - H(ν | μ)` over `entropicSet γ Θ μ`.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Lemma 4.1 (`main.tex:460-471`, proof `main.tex:552-663`): `parisiD`, `parisiD_step`,
    `parisiD_nonneg`, `le_parisiFunctional_parisiMeasure_of_isMin`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Concavity Tangent Bound and Auxiliary Prefix Identities -/

section Helpers

private lemma pos_of_sum_eq_one {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1) :
    0 < n := by
  by_contra h
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn0
  simp at hγ_sum

private lemma concaveOn_of_deriv2_neg_Icc {Φ : ℝ → ℝ} {a b : ℝ}
    (hΦ_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc a b, deriv (deriv Φ) x < 0) :
    ConcaveOn ℝ (Set.Icc a b) Φ :=
  concaveOn_of_deriv2_nonpos' (convex_Icc a b)
    (fun x hx ↦ (hΦ_diff x hx).differentiableWithinAt)
    (fun x hx ↦ (hΦ'_diff x hx).differentiableWithinAt)
    fun x hx ↦ (hΦ''_neg x hx).le

private lemma concave_tangent_le {Φ : ℝ → ℝ} {s : Set ℝ} (hconc : ConcaveOn ℝ s Φ)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hΦx : DifferentiableAt ℝ Φ x) :
    Φ y - Φ x ≤ deriv Φ x * (y - x) := by
  let g : ℝ → ℝ := fun t ↦ Φ (x + t * (y - x))
  have hg : HasDerivAt g (deriv Φ x * (y - x)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t * (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
    have hΦx' : HasDerivAt Φ (deriv Φ x) (x + 0 * (y - x)) := by
      simpa only [zero_mul, add_zero] using hΦx.hasDerivAt
    exact hΦx'.comp 0 hlin
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, Φ y - Φ x ≤ t⁻¹ • (g (0 + t) - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : (1 - t) • x + t • y = x + t * (y - x) := by
      simp only [smul_eq_mul]
      ring
    have hle : (1 - t) • Φ x + t • Φ y ≤ Φ ((1 - t) • x + t • y) :=
      hconc.2 hx hy (by linarith [ht.2]) ht.1.le (by ring)
    rw [hpt, smul_eq_mul, smul_eq_mul] at hle
    have hmul : t * (Φ y - Φ x) ≤ g (0 + t) - g 0 := by
      dsimp only [g]
      rw [zero_add, zero_mul, add_zero]
      linarith [show (1 - t) * Φ x + t * Φ y - Φ x = t * (Φ y - Φ x) by ring]
    rw [smul_eq_mul, le_inv_mul_iff₀ ht.1]
    linarith
  exact ge_of_tendsto hg.tendsto_slope_zero_right hev

private lemma integrable_parisiAux_prob {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (ν : ProbabilityMeasure (Fin n → ℝ)) (k : ℕ) :
    Integrable (parisiAux Φ φ f μ q m k) (ν : Measure (Fin n → ℝ)) :=
  Integrable.of_bound (measurable_parisiAux Φ hφ_meas hf_meas μ q m k).aestronglyMeasurable
    (|deriv Φ q| * Cφ + Cf)
    (ae_of_all _ fun x ↦ abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x)

private lemma integral_sub_parisiAux_le_inv_mul_klDiv {n : ℕ} (Φ : ℝ → ℝ)
    {φ f : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {ν : ProbabilityMeasure (Fin n → ℝ)}
    (hν : ν ∈ entropicSet γ Θ μ) {k : ℕ} (hk : k < n) :
    ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m (k + 1) x ∂(ν : Measure (Fin n → ℝ)) -
        ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m k x ∂(ν : Measure (Fin n → ℝ)) ≤
      (m ⟨k, hk⟩)⁻¹ *
        ((klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
            (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal -
          (klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
            (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ))).toReal) := by
  set k₀ : Fin n := ⟨k, hk⟩
  have hmk : 0 < m k₀ := hm_pos k₀
  have hkl : klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
      (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mem_entropicSet_iff.mp hν (k + 1) hk)
  let h : (Fin n → ℝ) → ℝ := fun x ↦ m k₀ * parisiAux Φ φ f μ q m (k + 1) x
  have hh_meas : Measurable h :=
    (measurable_parisiAux Φ hφ_meas hf_meas μ q m (k + 1)).const_mul _
  have hh_bdd : ∀ x, |h x| ≤ m k₀ * (|deriv Φ q| * Cφ + Cf) := fun x ↦ by
    dsimp only [h]
    rw [abs_mul, abs_of_pos hmk]
    exact mul_le_mul_of_nonneg_left
      (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k + 1) x) hmk.le
  have hh_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < k + 1 → x j = x' j) → h x = h x' :=
    fun x x' hxx' ↦ congrArg (m k₀ * ·)
      (parisiAux_eq_of_lt_eq Φ φ f μ q m (n - (k + 1)) (k + 1) rfl x x' hxx')
  have hdv := fiberwise_donsker_varadhan μ ν hk hkl hh_meas hh_bdd hh_dep
  have hlog : (fun x : Fin n → ℝ ↦
      Real.log (∫ y : ℝ, Real.exp (h (Function.update x k₀ y)) ∂(μ k₀ : Measure ℝ))) =
      fun x ↦ m k₀ * parisiAux Φ φ f μ q m k x := by
    ext x
    dsimp only [h]
    rw [integral_exp_parisiAux_eq Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k₀ x, Real.log_exp]
  rw [hlog] at hdv
  have hint1 := integrable_parisiAux_prob Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ν (k + 1)
  have hint0 := integrable_parisiAux_prob Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos ν k
  change ∫ x, m k₀ * parisiAux Φ φ f μ q m (k + 1) x ∂(ν : Measure (Fin n → ℝ)) -
      ∫ x, m k₀ * parisiAux Φ φ f μ q m k x ∂(ν : Measure (Fin n → ℝ)) ≤ _ at hdv
  rw [integral_const_mul, integral_const_mul, ← mul_sub] at hdv
  have hmul := mul_le_mul_of_nonneg_left hdv (inv_pos.mpr hmk).le
  have hne : m k₀ ≠ 0 := hmk.ne'
  calc ∫ x, parisiAux Φ φ f μ q m (k + 1) x ∂(ν : Measure (Fin n → ℝ)) -
        ∫ x, parisiAux Φ φ f μ q m k x ∂(ν : Measure (Fin n → ℝ))
      = (m k₀)⁻¹ * (m k₀ * (∫ x, parisiAux Φ φ f μ q m (k + 1) x ∂(ν : Measure (Fin n → ℝ)) -
          ∫ x, parisiAux Φ φ f μ q m k x ∂(ν : Measure (Fin n → ℝ)))) := by
        field_simp
    _ ≤ _ := hmul

private lemma klDiv_prefixMarginal_zero_toReal {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure (Fin n → ℝ)) :
    (klDiv (prefixMarginal 0 (Nat.zero_le n) ν : Measure (Fin 0 → ℝ))
      (prefixMarginal 0 (Nat.zero_le n) (prodMeasure μ) : Measure (Fin 0 → ℝ))).toReal = 0 := by
  have heq : (prefixMarginal 0 (Nat.zero_le n) ν : Measure (Fin 0 → ℝ)) =
      (prefixMarginal 0 (Nat.zero_le n) (prodMeasure μ) : Measure (Fin 0 → ℝ)) := by
    ext s _
    by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x 0 ▸ h0
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0 (Subsingleton.elim 0 x ▸ hx)
      rw [hs, measure_empty, measure_empty]
  rw [heq, klDiv_self, ENNReal.toReal_zero]

end Helpers

/-! ### 2. Lemma 4.1 (`lem_derivatives`): Telescoping Divergence Gaps `D_k` -/

section Lemma41

/-- Weight `(m_k)⁻¹` for `k < n` and `1` for `k ≥ n` used in the telescoping divergence gaps
`parisiD` (`main.tex:558-559`). -/
private def parisiGapWeight {n : ℕ} (m : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then (m ⟨k, h⟩)⁻¹ else 1

/-- Telescoping free-energy / relative-entropy divergence gap `D_k` between `G^{q̄, m̄}` and `ν`
(`main.tex:558-559`): for `k < n`,
`∫ P_k dG - (parisiGapWeight m k) * H(G^(k) | μ^(k)) - (∫ P_k dν - ...)`
(matching `D_j` for `1 ≤ j ≤ n - 1` and collapsing to `0` at `k = 0`), and for `k ≥ n`,
`Φ[G] - H(G | μ) - (Φ[ν] - H(ν | μ))`. -/
def parisiD {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (ν : ProbabilityMeasure (Fin n → ℝ)) (k : ℕ) : ℝ :=
  if hk : k < n then
    (∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m k x
        ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
      (m ⟨k, hk⟩)⁻¹ *
        (klDiv (prefixMarginal k hk.le (parisiMeasure Φ φ f μ q m) : Measure (Fin k → ℝ))
          (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ))).toReal) -
    (∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m k x ∂(ν : Measure (Fin n → ℝ)) -
      (m ⟨k, hk⟩)⁻¹ *
        (klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
          (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ))).toReal)
  else
    (Φ (∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))) +
      ∫ x : Fin n → ℝ, f x ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
      (klDiv (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))
        (prodMeasure μ : Measure (Fin n → ℝ))).toReal) -
    (Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
      ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
      (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal)

/-- At `k = 0` (`0 < n`), `parisiD ... 0 = 0`. -/
theorem parisiD_zero {n : ℕ} (hn : 0 < n) (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (ν : ProbabilityMeasure (Fin n → ℝ)) :
    parisiD Φ φ f μ q m ν 0 = 0 := by
  simp only [parisiD, hn, ↓reduceDIte]
  have hG : (klDiv (prefixMarginal 0 (Nat.zero_le n) (parisiMeasure Φ φ f μ q m) :
      Measure (Fin 0 → ℝ))
      (prefixMarginal 0 (Nat.zero_le n) (prodMeasure μ) : Measure (Fin 0 → ℝ))).toReal = 0 :=
    klDiv_prefixMarginal_zero_toReal μ (parisiMeasure Φ φ f μ q m)
  have hν : (klDiv (prefixMarginal 0 (Nat.zero_le n) ν : Measure (Fin 0 → ℝ))
      (prefixMarginal 0 (Nat.zero_le n) (prodMeasure μ) : Measure (Fin 0 → ℝ))).toReal = 0 :=
    klDiv_prefixMarginal_zero_toReal μ ν
  simp only [parisiAux_zero_const Φ φ f μ q m, integral_const, probReal_univ, smul_eq_mul,
    one_mul, hG, hν, mul_zero, sub_zero, sub_self]

/-- At `k = n`, `parisiD ... n` is the full free-energy gap `Φ[G] - H(G|μ) - (Φ[ν] - H(ν|μ))`. -/
theorem parisiD_self {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    (ν : ProbabilityMeasure (Fin n → ℝ)) :
    parisiD Φ φ f μ q m ν n =
      (Φ (∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ)) -
        (klDiv (parisiMeasure Φ φ f μ q m : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal) -
      (Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
        (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) := by
  simp only [parisiD, lt_irrefl n, ↓reduceDIte]

/-- Monotonicity step `parisiD ... k ≤ parisiD ... (k + 1)` for `k < n`
(`main.tex:561, 619-663`). -/
theorem parisiD_step {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {qm : ℝ × (Fin n → ℝ)}
    (hqm_mem : qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n)
    (hqm_min : IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm)
    (hΦ_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)), DifferentiableAt ℝ Φ x)
    (hΦ'_diff : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      DifferentiableAt ℝ (deriv Φ) x)
    (hΦ''_neg : ∀ x ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)),
      deriv (deriv Φ) x < 0)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ)
    {k : ℕ} (hk : k < n) :
    parisiD Φ φ f μ qm.1 qm.2 ν k ≤ parisiD Φ φ f μ qm.1 qm.2 ν (k + 1) := by
  let G := parisiMeasure Φ φ f μ qm.1 qm.2
  have hm_pos : ∀ j : Fin n, 0 < qm.2 j := fun j ↦ parisiSimplex_pos hqm_mem.2 j
  have hG_step :
      ∫ x : Fin n → ℝ, parisiAux Φ φ f μ qm.1 qm.2 (k + 1) x ∂(G : Measure (Fin n → ℝ)) -
          ∫ x : Fin n → ℝ, parisiAux Φ φ f μ qm.1 qm.2 k x ∂(G : Measure (Fin n → ℝ)) =
        (qm.2 ⟨k, hk⟩)⁻¹ *
          ((klDiv (prefixMarginal (k + 1) hk G : Measure (Fin (k + 1) → ℝ))
              (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal -
            (klDiv (prefixMarginal k hk.le G : Measure (Fin k → ℝ))
              (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ))).toReal) := by
    dsimp only [G]
    rw [toReal_klDiv_prefixMarginal_succ_sub Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1 hm_pos
        ⟨k, hk⟩,
      integral_parisiCondEnt Φ hφ_meas hf_meas hφ_bdd hf_bdd μ qm.1 hm_pos ⟨k, hk⟩]
    have hne : qm.2 ⟨k, hk⟩ ≠ 0 := (hm_pos ⟨k, hk⟩).ne'
    field_simp
  have hν_step := integral_sub_parisiAux_le_inv_mul_klDiv Φ hφ_meas hf_meas hφ_bdd hf_bdd
    γ Θ μ qm.1 hm_pos hν hk
  have hkl_mono := inv_mul_klDiv_prefixMarginal_sub_ge Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ
    hqm_mem hqm_min (Nat.succ_pos k) hk hν
  have hmk_eq : (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (Nat.add_sub_cancel k 1)
  rw [hmk_eq] at hkl_mono
  have h_gap :
      parisiD Φ φ f μ qm.1 qm.2 ν k ≤
        (∫ x, parisiAux Φ φ f μ qm.1 qm.2 (k + 1) x ∂(G : Measure (Fin n → ℝ)) -
          parisiGapWeight qm.2 (k + 1) *
            (klDiv (prefixMarginal (k + 1) hk G : Measure (Fin (k + 1) → ℝ))
              (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal) -
        (∫ x, parisiAux Φ φ f μ qm.1 qm.2 (k + 1) x ∂(ν : Measure (Fin n → ℝ)) -
          parisiGapWeight qm.2 (k + 1) *
            (klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
              (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal) := by
    simp only [parisiD, hk, ↓reduceDIte]
    dsimp only [parisiGapWeight, G] at *
    linarith [hG_step, hν_step, hkl_mono]
  by_cases hk1 : k + 1 < n
  · simp only [parisiD, hk, hk1, ↓reduceDIte] at h_gap ⊢
    dsimp only [parisiGapWeight, G] at h_gap
    simpa only [hk1, ↓reduceDIte] using h_gap
  · have hkn : k + 1 = n := le_antisymm hk (Nat.le_of_not_lt hk1)
    simp only [parisiD, hk, hk1, ↓reduceDIte] at h_gap ⊢
    dsimp only [parisiGapWeight, G] at h_gap
    simp only [hk1, ↓reduceDIte, one_mul] at h_gap
    set a : ℝ := sInf (Set.range φ)
    set b : ℝ := sSup (Set.range φ)
    have hφ_bddB : BddBelow (Set.range φ) :=
      ⟨-Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).1⟩
    have hφ_bddA : BddAbove (Set.range φ) :=
      ⟨Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).2⟩
    have hconc : ConcaveOn ℝ (Set.Icc a b) Φ :=
      concaveOn_of_deriv2_neg_Icc hΦ_diff hΦ'_diff hΦ''_neg
    have hφ_int_ν : Integrable φ (ν : Measure (Fin n → ℝ)) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ (ae_of_all _ hφ_bdd)
    have hf_int_G : Integrable f (G : Measure (Fin n → ℝ)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable Cf (ae_of_all _ hf_bdd)
    have hf_int_ν : Integrable f (ν : Measure (Fin n → ℝ)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable Cf (ae_of_all _ hf_bdd)
    have hφ_int_G : Integrable φ (G : Measure (Fin n → ℝ)) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ (ae_of_all _ hφ_bdd)
    have hν_range : ∫ x, φ x ∂(ν : Measure (Fin n → ℝ)) ∈ Set.Icc a b := by
      refine ⟨?_, ?_⟩
      · rw [← show ∫ _, a ∂(ν : Measure (Fin n → ℝ)) = a by simp]
        exact integral_mono (integrable_const a) hφ_int_ν fun x ↦ csInf_le hφ_bddB ⟨x, rfl⟩
      · rw [← show ∫ _, b ∂(ν : Measure (Fin n → ℝ)) = b by simp]
        exact integral_mono hφ_int_ν (integrable_const b) fun x ↦ le_csSup hφ_bddA ⟨x, rfl⟩
    have hq_eq : ∫ x, φ x ∂(G : Measure (Fin n → ℝ)) = qm.1 :=
      integral_varphi_parisiMeasure_eq_of_isMin Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem
        hqm_min (hΦ_diff qm.1 hqm_mem.1) (hΦ'_diff qm.1 hqm_mem.1) (hΦ''_neg qm.1 hqm_mem.1)
    have htan := concave_tangent_le hconc hqm_mem.1 hν_range (hΦ_diff qm.1 hqm_mem.1)
    have htan' :
        Φ (∫ x, φ x ∂(ν : Measure (Fin n → ℝ))) - Φ (∫ x, φ x ∂(G : Measure (Fin n → ℝ))) ≤
          deriv Φ qm.1 * ∫ x, φ x ∂(ν : Measure (Fin n → ℝ)) -
            deriv Φ qm.1 * ∫ x, φ x ∂(G : Measure (Fin n → ℝ)) := by
      calc Φ (∫ x, φ x ∂(ν : Measure (Fin n → ℝ))) - Φ (∫ x, φ x ∂(G : Measure (Fin n → ℝ)))
          = Φ (∫ x, φ x ∂(ν : Measure (Fin n → ℝ))) - Φ qm.1 := by rw [hq_eq]
        _ ≤ deriv Φ qm.1 * (∫ x, φ x ∂(ν : Measure (Fin n → ℝ)) - qm.1) := htan
        _ = deriv Φ qm.1 * ∫ x, φ x ∂(ν : Measure (Fin n → ℝ)) -
              deriv Φ qm.1 * ∫ x, φ x ∂(G : Measure (Fin n → ℝ)) := by rw [hq_eq, mul_sub]
    have hPn_G : ∫ x, parisiAux Φ φ f μ qm.1 qm.2 (k + 1) x ∂(G : Measure (Fin n → ℝ)) =
        deriv Φ qm.1 * ∫ x, φ x ∂(G : Measure (Fin n → ℝ)) +
          ∫ x, f x ∂(G : Measure (Fin n → ℝ)) := by
      have heq : parisiAux Φ φ f μ qm.1 qm.2 (k + 1) = fun x ↦ deriv Φ qm.1 * φ x + f x :=
        funext fun x ↦ parisiAux_of_le Φ φ f μ qm.1 qm.2 hkn.ge x
      rw [heq, integral_add (hφ_int_G.const_mul _) hf_int_G, integral_const_mul]
    have hPn_ν : ∫ x, parisiAux Φ φ f μ qm.1 qm.2 (k + 1) x ∂(ν : Measure (Fin n → ℝ)) =
        deriv Φ qm.1 * ∫ x, φ x ∂(ν : Measure (Fin n → ℝ)) +
          ∫ x, f x ∂(ν : Measure (Fin n → ℝ)) := by
      have heq : parisiAux Φ φ f μ qm.1 qm.2 (k + 1) = fun x ↦ deriv Φ qm.1 * φ x + f x :=
        funext fun x ↦ parisiAux_of_le Φ φ f μ qm.1 qm.2 hkn.ge x
      rw [heq, integral_add (hφ_int_ν.const_mul _) hf_int_ν, integral_const_mul]
    have hkl_G : (klDiv (prefixMarginal (k + 1) hk G : Measure (Fin (k + 1) → ℝ))
        (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal =
        (klDiv (G : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal := by
      subst hkn
      simp only [prefixMarginal_self]
    have hkl_ν : (klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
        (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal =
        (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal := by
      subst hkn
      simp only [prefixMarginal_self]
    rw [hPn_G, hPn_ν, hkl_G, hkl_ν] at h_gap
    dsimp only [G] at h_gap htan'
    linarith

/-- Nonnegativity of `parisiD ... 1` (`main.tex:562-586`). -/
theorem parisiD_one_nonneg {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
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
      deriv (deriv Φ) x < 0)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ) :
    0 ≤ parisiD Φ φ f μ qm.1 qm.2 ν 1 := by
  have hn := pos_of_sum_eq_one hγ_sum
  have h0 := parisiD_zero hn Φ φ f μ qm.1 qm.2 ν
  exact h0 ▸ parisiD_step Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hqm_mem hqm_min
    hΦ_diff hΦ'_diff hΦ''_neg hν hn

/-- Nonnegativity of `parisiD ... k` for every `k ≤ n` (`main.tex:561`). -/
theorem parisiD_nonneg {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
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
      deriv (deriv Φ) x < 0)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ)
    {k : ℕ} (hk : k ≤ n) :
    0 ≤ parisiD Φ φ f μ qm.1 qm.2 ν k := by
  have hn := pos_of_sum_eq_one hγ_sum
  induction k with
  | zero => exact (parisiD_zero hn Φ φ f μ qm.1 qm.2 ν).ge
  | succ k ih =>
    exact (ih (Nat.le_of_lt hk)).trans (parisiD_step Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ
      hqm_mem hqm_min hΦ_diff hΦ'_diff hΦ''_neg hν hk)

/-- Variational optimality of the Parisi Gibbs measure (`main.tex:460-471`): for any minimizer
`qm = (q̄, m̄)` of `parisiValue` on
`[inf φ, sup φ] × parisiSimplex n`, the Gibbs measure `G = parisiMeasure ... q̄ m̄` lies in
`entropicSet γ Θ μ` and maximizes `Φ(∫ φ dν) + ∫ f dν - H(ν | μ)` over `entropicSet γ Θ μ`. -/
theorem le_parisiFunctional_parisiMeasure_of_isMin {n : ℕ} (Φ : ℝ → ℝ)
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
      deriv (deriv Φ) x < 0)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ) :
    Φ (∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(ν : Measure (Fin n → ℝ)) -
        (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal ≤
      Φ (∫ x : Fin n → ℝ, φ x ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, f x ∂(parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ)) -
        (klDiv (parisiMeasure Φ φ f μ qm.1 qm.2 : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal := by
  have hn := parisiD_nonneg Φ hφ_meas hf_meas hφ_bdd hf_bdd hγ_sum Θ μ hqm_mem hqm_min
    hΦ_diff hΦ'_diff hΦ''_neg hν le_rfl
  rw [parisiD_self] at hn
  linarith

end Lemma41

end Papers.arxiv_2401_13507

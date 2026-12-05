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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Definitions for GREM Approximations of TAP Free Energies

Definitions and foundational algebraic identities from Sections 1 and 2 of
Sebastiani and Schmidt, *On the GREM approximation of TAP free energies*
(`arXiv:2401.13507v1`).

## Main declarations

* Section 1 (SK/TAP motivation): `coinTossingRate`, `coinTossingRate_eq_artanh_sub_log_cosh`,
  `skSymmCoupling`, `tapFreeEnergy`, `tapLocalField`, `tapFunctionalValue`,
  `tapFreeEnergy_eq_tapFunctionalValue_of_tapEq`.
* Section 2 (GREM empirical measures and entropic constraint): `prodMeasure`, `prefixProj`,
  `prefixMarginal`, `entropicBound`, `entropicSet`, `GremNode`, `branchCount`, `GremIndex`,
  `gremPrefix`, `gremVec`, `gremEmpirical`, `gremFreeEnergy`.
* Section 2 (Parisi functional and SK specialization): `parisiSimplex`, `parisiAux`, `parisiValue`,
  `tapPhiSK`, `tapVarphiSK`, `tapFSK`, `tapFunctionalSK`.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equations `\eqref{TAP_fe_no_cav}`–`\eqref{TAP_SK_function_2}`:
    `coinTossingRate_eq_artanh_sub_log_cosh`, `tapFreeEnergy_eq_tapFunctionalValue_of_tapEq`.
  - Equations `\eqref{GREM_TAP_free_energy}`, `\eqref{GREM_vectors}`, `\eqref{set_K}`:
    `prodMeasure`, `prefixMarginal`, `entropicSet`, `gremVec`, `gremEmpirical`, `gremFreeEnergy`.
  - Equations `\eqref{TAP_SK_functional}`, `\eqref{specific_SK}`, `\eqref{recursive_Par}`,
    `\eqref{parisi_grem_tap}`: `parisiSimplex`, `parisiAux`, `parisiValue`, `tapPhiSK`,
    `tapVarphiSK`, `tapFSK`, `tapFunctionalSK`.

## Formalization Notes

See `README.md#formalization-notes` for Case-1 documentation of the unboundedness and
lack of weak continuity of `tapFSK` / `tapFunctionalSK` (`main.tex:319,355`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Section 1: SK/TAP Free Energy Identities -/

section Section1TAP

/-- Classical coin-tossing rate function `I(m) = ((1 + m) / 2) * log (1 + m) +
((1 - m) / 2) * log (1 - m)` on `(-1, 1)` (`main.tex:245`). -/
def coinTossingRate (m : ℝ) : ℝ :=
  ((1 + m) / 2) * Real.log (1 + m) + ((1 - m) / 2) * Real.log (1 - m)

/-- Definitional unfolding of `coinTossingRate`. -/
theorem coinTossingRate_def (m : ℝ) :
    coinTossingRate m =
      ((1 + m) / 2) * Real.log (1 + m) + ((1 - m) / 2) * Real.log (1 - m) := by rfl

/-- Evaluation simp lemma for `coinTossingRate`. -/
@[simp]
theorem coinTossingRate_apply (m : ℝ) :
    coinTossingRate m =
      ((1 + m) / 2) * Real.log (1 + m) + ((1 - m) / 2) * Real.log (1 - m) := by rfl

/-- Alternative representation `I(m) = m * artanh m - log (cosh (artanh m))` for `m ∈ (-1, 1)`
(`main.tex:247`, `\eqref{alternative_coin_tossing}`). -/
theorem coinTossingRate_eq_artanh_sub_log_cosh {m : ℝ} (hm : m ∈ Set.Ioo (-1 : ℝ) 1) :
    coinTossingRate m = m * Real.artanh m - Real.log (Real.cosh (Real.artanh m)) := by
  set x : ℝ := Real.artanh m
  have hm_tanh : m = Real.tanh x := (Real.tanh_artanh hm).symm
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h1p : 1 + m = Real.exp x / Real.cosh x := by
    rw [hm_tanh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hc : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  have h1m : 1 - m = Real.exp (-x) / Real.cosh x := by
    rw [hm_tanh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hc : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  have hl1 : Real.log (1 + m) = x - Real.log (Real.cosh x) := by
    rw [h1p, Real.log_div (Real.exp_pos _).ne' hcosh_pos.ne', Real.log_exp]
  have hl2 : Real.log (1 - m) = -x - Real.log (Real.cosh x) := by
    rw [h1m, Real.log_div (Real.exp_pos _).ne' hcosh_pos.ne', Real.log_exp]
  rw [coinTossingRate_apply, hl1, hl2]
  ring

/-- Symmetrized SK coupling `(J i j + J j i) / √2` (`main.tex:241`). -/
def skSymmCoupling {N : ℕ} (J : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  (J i j + J j i) / Real.sqrt 2

/-- Definitional unfolding of `skSymmCoupling`. -/
theorem skSymmCoupling_def {N : ℕ} (J : Fin N → Fin N → ℝ) (i j : Fin N) :
    skSymmCoupling J i j = (J i j + J j i) / Real.sqrt 2 := by rfl

/-- Evaluation simp lemma for `skSymmCoupling`. -/
@[simp]
theorem skSymmCoupling_apply {N : ℕ} (J : Fin N → Fin N → ℝ) (i j : Fin N) :
    skSymmCoupling J i j = (J i j + J j i) / Real.sqrt 2 := by rfl

/-- `skSymmCoupling` is symmetric in `(i, j)`. -/
theorem skSymmCoupling_symm {N : ℕ} (J : Fin N → Fin N → ℝ) (i j : Fin N) :
    skSymmCoupling J i j = skSymmCoupling J j i := by
  simp [add_comm]

/-- Thouless–Anderson–Palmer free energy (`main.tex:243`, `\eqref{TAP_fe_no_cav}`). -/
def tapFreeEnergy {N : ℕ} (β h : ℝ) (J : Fin N → Fin N → ℝ) (m : Fin N → ℝ) : ℝ :=
  (β / Real.sqrt N) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        skSymmCoupling J p.1 p.2 * m p.1 * m p.2 +
    h * ∑ i : Fin N, m i -
    ∑ i : Fin N, coinTossingRate (m i) +
    (β ^ 2 * N / 4) * (1 - ((N : ℝ)⁻¹ * ∑ i : Fin N, m i ^ 2)) ^ 2

/-- Definitional unfolding of `tapFreeEnergy`. -/
theorem tapFreeEnergy_def {N : ℕ} (β h : ℝ) (J : Fin N → Fin N → ℝ) (m : Fin N → ℝ) :
    tapFreeEnergy β h J m =
      (β / Real.sqrt N) *
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            skSymmCoupling J p.1 p.2 * m p.1 * m p.2 +
        h * ∑ i : Fin N, m i -
        ∑ i : Fin N, coinTossingRate (m i) +
        (β ^ 2 * N / 4) * (1 - ((N : ℝ)⁻¹ * ∑ i : Fin N, m i ^ 2)) ^ 2 := by rfl

/-- TAP cavity / local field at site `i` (`main.tex:255`, `\eqref{eff_fields}`). -/
def tapLocalField {N : ℕ} (β : ℝ) (J : Fin N → Fin N → ℝ) (m : Fin N → ℝ) (i : Fin N) : ℝ :=
  (Real.sqrt N)⁻¹ * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
      skSymmCoupling J i j * m j) -
    β * (1 - (N : ℝ)⁻¹ * ∑ j : Fin N, m j ^ 2) * m i

/-- Definitional unfolding of `tapLocalField`. -/
theorem tapLocalField_def {N : ℕ} (β : ℝ) (J : Fin N → Fin N → ℝ) (m : Fin N → ℝ) (i : Fin N) :
    tapLocalField β J m i =
      (Real.sqrt N)⁻¹ * (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
          skSymmCoupling J i j * m j) -
        β * (1 - (N : ℝ)⁻¹ * ∑ j : Fin N, m j ^ 2) * m i := by rfl

/-- Rewritten TAP functional `TAP_N(m)` in terms of local fields (`main.tex:266-267`,
`\eqref{TAP_SK_function}`). -/
def tapFunctionalValue {N : ℕ} (β h : ℝ) (J : Fin N → Fin N → ℝ) (m : Fin N → ℝ) : ℝ :=
  (β ^ 2 / 4) * N *
      (1 - ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.tanh (h + β * tapLocalField β J m j) ^ 2) ^ 2) +
    ∑ i : Fin N,
      (-(β / 2) * tapLocalField β J m i * Real.tanh (h + β * tapLocalField β J m i) +
        Real.log (Real.cosh (h + β * tapLocalField β J m i)))

/-- Definitional unfolding of `tapFunctionalValue`. -/
theorem tapFunctionalValue_def {N : ℕ} (β h : ℝ) (J : Fin N → Fin N → ℝ) (m : Fin N → ℝ) :
    tapFunctionalValue β h J m =
      (β ^ 2 / 4) * N *
          (1 - ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.tanh (h + β * tapLocalField β J m j) ^ 2) ^ 2) +
        ∑ i : Fin N,
          (-(β / 2) * tapLocalField β J m i * Real.tanh (h + β * tapLocalField β J m i) +
            Real.log (Real.cosh (h + β * tapLocalField β J m i))) := by rfl

private lemma sum_off_diag_symm_eq_two_mul_lt {N : ℕ} (a : Fin N → Fin N → ℝ)
    (ha : ∀ i j, a i j = a j i) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i), a i j) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), a p.1 p.2 := by
  have hrew : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i), a i j) =
      ∑ p : Fin N × Fin N, if p.1 ≠ p.2 then a p.1 p.2 else 0 := by
    simp only [Finset.sum_filter, ne_eq]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, eq_comm]
  have hsplit : (∑ p : Fin N × Fin N, if p.1 ≠ p.2 then a p.1 p.2 else 0) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), a p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hfilt : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)) =
        Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
    rw [← Finset.sum_union hdisj, hfilt, Finset.sum_filter]
  have hswap :
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), a p.1 p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), a p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simpa [Finset.mem_filter] using hp
    · intro p _ q _ h
      ext <;> simp_all
    · intro q hq
      exact ⟨(q.2, q.1), by simpa [Finset.mem_filter] using hq, rfl⟩
    · intro p _
      exact ha p.1 p.2
  linarith

/-- On any interior TAP solution `m_i = tanh (h + β * h_i(m))` (`m_i ∈ (-1, 1)`), the TAP free
energy `\eqref{TAP_fe_no_cav}` equals `tapFunctionalValue` `\eqref{TAP_SK_function}`
(`main.tex:264-290`). -/
theorem tapFreeEnergy_eq_tapFunctionalValue_of_tapEq {N : ℕ} (hN : 0 < N)
    {β h : ℝ} (J : Fin N → Fin N → ℝ) {m : Fin N → ℝ}
    (hm_range : ∀ i : Fin N, m i ∈ Set.Ioo (-1 : ℝ) 1)
    (htap : ∀ i : Fin N, m i = Real.tanh (h + β * tapLocalField β J m i)) :
    tapFreeEnergy β h J m = tapFunctionalValue β h J m := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set q : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, m i ^ 2
  have hq_tan : q = (N : ℝ)⁻¹ * ∑ j : Fin N, Real.tanh (h + β * tapLocalField β J m j) ^ 2 := by
    dsimp only [q]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [htap j]
  have hfield : ∀ i : Fin N, β * tapLocalField β J m i = Real.artanh (m i) - h := by
    intro i
    have h1 := congrArg Real.artanh (htap i)
    rw [Real.artanh_tanh] at h1
    linarith
  have hJ_sub : ∀ i : Fin N,
      (β / 2) * (Real.sqrt N)⁻¹ *
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i), skSymmCoupling J i j * m j) =
        (1 / 2) * Real.artanh (m i) - h / 2 + (β ^ 2 / 2) * (1 - q) * m i := by
    intro i
    have hi := hfield i
    rw [tapLocalField_def] at hi
    dsimp only [q]
    linarith
  have hsum_J :
      (β / Real.sqrt N) *
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            skSymmCoupling J p.1 p.2 * m p.1 * m p.2 =
        ∑ i : Fin N, ((β / 2) * (Real.sqrt N)⁻¹ *
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
            skSymmCoupling J i j * m j)) * m i := by
    have hsymm : ∀ i j : Fin N,
        skSymmCoupling J i j * m i * m j = skSymmCoupling J j i * m j * m i := by
      intro i j
      rw [skSymmCoupling_symm]
      ring
    have h2 := sum_off_diag_symm_eq_two_mul_lt (fun i j ↦ skSymmCoupling J i j * m i * m j) hsymm
    have hlhs :
        (∑ i : Fin N, ((β / 2) * (Real.sqrt N)⁻¹ *
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
            skSymmCoupling J i j * m j)) * m i) =
          ((β / 2) * (Real.sqrt N)⁻¹) *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i),
              skSymmCoupling J i j * m i * m j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, h2]
    ring
  have hsum_q : (∑ i : Fin N, (β ^ 2 / 2) * (1 - q) * m i * m i) =
      (β ^ 2 * N / 2) * (1 - q) * q := by
    have h1 : (∑ i : Fin N, (β ^ 2 / 2) * (1 - q) * m i * m i) =
        (β ^ 2 / 2) * (1 - q) * ∑ i : Fin N, m i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    dsimp only [q]
    field_simp
  have hsum_I : ∀ i : Fin N,
      ((1 / 2) * Real.artanh (m i) - h / 2 + h) * m i - coinTossingRate (m i) =
        (-(β / 2) * tapLocalField β J m i * Real.tanh (h + β * tapLocalField β J m i) +
          Real.log (Real.cosh (h + β * tapLocalField β J m i))) := by
    intro i
    rw [coinTossingRate_eq_artanh_sub_log_cosh (hm_range i)]
    have harg : h + β * tapLocalField β J m i = Real.artanh (m i) := by
      have := hfield i
      linarith
    rw [← htap i, harg]
    rw [show -(β / 2) * tapLocalField β J m i * m i =
        -(1 / 2) * (β * tapLocalField β J m i) * m i by ring, hfield i]
    ring
  rw [tapFreeEnergy_def, tapFunctionalValue_def, ← hq_tan, hsum_J]
  have hsplit_sum :
      (∑ i : Fin N, ((β / 2) * (Real.sqrt N)⁻¹ *
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i), skSymmCoupling J i j * m j)) * m i) =
      (∑ i : Fin N, ((1 / 2) * Real.artanh (m i) - h / 2) * m i) +
        ∑ i : Fin N, (β ^ 2 / 2) * (1 - q) * m i * m i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hJ_sub i]
    ring
  have h_hsum : h * ∑ i : Fin N, m i = ∑ i : Fin N, h * m i := by rw [Finset.mul_sum]
  rw [hsplit_sum, hsum_q, h_hsum]
  have hcomb :
      ((∑ i : Fin N, ((1 / 2) * Real.artanh (m i) - h / 2) * m i) +
          (β ^ 2 * N / 2) * (1 - q) * q +
          (∑ i : Fin N, h * m i) - ∑ i : Fin N, coinTossingRate (m i) +
          (β ^ 2 * N / 4) * (1 - q) ^ 2) =
        ((β ^ 2 * N / 4) * (1 - q) ^ 2 + (β ^ 2 * N / 2) * (1 - q) * q) +
          ∑ i : Fin N, (((1 / 2) * Real.artanh (m i) - h / 2 + h) * m i -
            coinTossingRate (m i)) := by
    have hsum_all :
        (∑ i : Fin N, ((1 / 2) * Real.artanh (m i) - h / 2) * m i) +
            (∑ i : Fin N, h * m i) - ∑ i : Fin N, coinTossingRate (m i) =
          ∑ i : Fin N, (((1 / 2) * Real.artanh (m i) - h / 2 + h) * m i -
            coinTossingRate (m i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hcomb]
  have hpoly : (β ^ 2 * N / 4) * (1 - q) ^ 2 + (β ^ 2 * N / 2) * (1 - q) * q =
      (β ^ 2 / 4) * N * (1 - q ^ 2) := by ring
  rw [hpoly]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hsum_I i

end Section1TAP

/-! ### 2. Section 2: Product Laws, Marginals, and Entropic Set `K` -/

section GremSetup

/-- Product probability measure `μ = ⨂ k, μ k` on `Fin n → ℝ` (`main.tex:339`). -/
def prodMeasure {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨Measure.pi (fun k : Fin n ↦ (μ k : Measure ℝ)), inferInstance⟩

/-- Underlying measure of `prodMeasure μ`. -/
@[simp]
theorem prodMeasure_toMeasure {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) :
    (prodMeasure μ : Measure (Fin n → ℝ)) =
      Measure.pi (fun k : Fin n ↦ (μ k : Measure ℝ)) := by rfl

/-- Projection from `Fin n → ℝ` to the first `k ≤ n` coordinates (`main.tex:334`). -/
def prefixProj {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun j ↦ x (Fin.castLE hk j)

/-- Definitional unfolding of `prefixProj`. -/
theorem prefixProj_def {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    prefixProj (n := n) k hk = fun x j ↦ x (Fin.castLE hk j) := by rfl

/-- Evaluation simp lemma for `prefixProj`. -/
@[simp]
theorem prefixProj_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (j : Fin k) :
    prefixProj k hk x j = x (Fin.castLE hk j) := by rfl

/-- `prefixProj k hk` is continuous. -/
theorem continuous_prefixProj {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Continuous (prefixProj (n := n) k hk) :=
  continuous_pi fun j ↦ continuous_apply (Fin.castLE hk j)

/-- `prefixProj k hk` is measurable. -/
theorem measurable_prefixProj {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Measurable (prefixProj (n := n) k hk) :=
  (continuous_prefixProj k hk).measurable

/-- Prefix marginal `ν^(k)` on the first `k ≤ n` coordinates (`main.tex:334`). -/
def prefixMarginal {n : ℕ} (k : ℕ) (hk : k ≤ n) (ν : ProbabilityMeasure (Fin n → ℝ)) :
    ProbabilityMeasure (Fin k → ℝ) :=
  ν.map (prefixProj k hk)

/-- Definitional unfolding of `prefixMarginal`. -/
theorem prefixMarginal_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (ν : ProbabilityMeasure (Fin n → ℝ)) :
    prefixMarginal k hk ν = ν.map (prefixProj k hk) := by rfl

/-- Underlying measure of `prefixMarginal k hk ν`. -/
@[simp]
theorem prefixMarginal_toMeasure {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ν : ProbabilityMeasure (Fin n → ℝ)) :
    (prefixMarginal k hk ν : Measure (Fin k → ℝ)) =
      (ν : Measure (Fin n → ℝ)).map (prefixProj k hk) := by rfl

/-- Weak continuity of `prefixMarginal k hk`. -/
theorem continuous_prefixMarginal {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Continuous (prefixMarginal (n := n) k hk) :=
  ProbabilityMeasure.continuous_map (continuous_prefixProj k hk)

/-- The `n`-th marginal `ν^(n)` equals `ν`. -/
@[simp]
theorem prefixMarginal_self {n : ℕ} (ν : ProbabilityMeasure (Fin n → ℝ)) :
    prefixMarginal n le_rfl ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  have hid : prefixProj (n := n) n le_rfl = id := by
    ext x j
    rfl
  rw [prefixMarginal_toMeasure, hid, Measure.map_id]

/-- The `k`-th prefix marginal of `prodMeasure μ` is `prodMeasure` of the prefix of `μ`. -/
theorem prefixMarginal_prodMeasure {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ)
    (k : ℕ) (hk : k ≤ n) :
    prefixMarginal k hk (prodMeasure μ) = prodMeasure (fun j : Fin k ↦ μ (Fin.castLE hk j)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [prefixMarginal_toMeasure, prodMeasure_toMeasure, prodMeasure_toMeasure]
  let e : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  exact (TauCeti.measurePreserving_pi_comp_embedding
    (fun j : Fin n ↦ (μ j : Measure ℝ)) e).map_eq

/-- Marginal relative-entropy threshold `Θ * log 2 * ∑_{j < k} γ_j` (`main.tex:351`). -/
def entropicBound {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (k : ℕ) (hk : k ≤ n) : ℝ :=
  Θ * Real.log 2 * ∑ j : Fin k, γ (Fin.castLE hk j)

/-- Definitional unfolding of `entropicBound`. -/
theorem entropicBound_def {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (k : ℕ) (hk : k ≤ n) :
    entropicBound γ Θ k hk = Θ * Real.log 2 * ∑ j : Fin k, γ (Fin.castLE hk j) := by rfl

/-- At `k = 0`, `entropicBound` vanishes. -/
@[simp]
theorem entropicBound_zero {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) :
    entropicBound γ Θ 0 (Nat.zero_le n) = 0 := by
  simp [entropicBound_def]

/-- At `k = n` with `∑ j, γ j = 1`, `entropicBound` equals `Θ * Real.log 2`. -/
theorem entropicBound_self {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (hγ : ∑ j : Fin n, γ j = 1) :
    entropicBound γ Θ n le_rfl = Θ * Real.log 2 := by
  simp [entropicBound_def, hγ]

/-- Entropic constraint set `K` (`main.tex:351`, `\eqref{set_K}`): probability measures `ν`
whose `k`-th prefix marginal `ν^(k)` satisfies `H(ν^(k) | μ^(k)) ≤ Θ * log 2 * ∑_{j < k} γ_j`
for every `k ≤ n`. -/
def entropicSet {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) :
    Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {ν : ProbabilityMeasure (Fin n → ℝ) | ∀ (k : ℕ) (hk : k ≤ n),
    klDiv (prefixMarginal k hk ν : Measure (Fin k → ℝ))
      (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) ≤
      ENNReal.ofReal (entropicBound γ Θ k hk)}

/-- Definitional unfolding of `entropicSet`. -/
theorem entropicSet_def {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) :
    entropicSet γ Θ μ = {ν : ProbabilityMeasure (Fin n → ℝ) | ∀ (k : ℕ) (hk : k ≤ n),
      klDiv (prefixMarginal k hk ν : Measure (Fin k → ℝ))
        (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) ≤
        ENNReal.ofReal (entropicBound γ Θ k hk)} := by rfl

/-- Membership characterization for `entropicSet`. -/
@[simp]
theorem mem_entropicSet_iff {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    {μ : Fin n → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure (Fin n → ℝ)} :
    ν ∈ entropicSet γ Θ μ ↔ ∀ (k : ℕ) (hk : k ≤ n),
      klDiv (prefixMarginal k hk ν : Measure (Fin k → ℝ))
        (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) ≤
        ENNReal.ofReal (entropicBound γ Θ k hk) := by rfl

/-- Equivalence between `k ≤ n` and `k ∈ {1, ..., n}` (`Fin n`) in `entropicSet`. -/
theorem mem_entropicSet_iff_fin {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    {μ : Fin n → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure (Fin n → ℝ)} :
    ν ∈ entropicSet γ Θ μ ↔ ∀ k : Fin n,
      klDiv (prefixMarginal (k.1 + 1) k.isLt ν : Measure (Fin (k.1 + 1) → ℝ))
        (prefixMarginal (k.1 + 1) k.isLt (prodMeasure μ) : Measure (Fin (k.1 + 1) → ℝ)) ≤
        ENNReal.ofReal (entropicBound γ Θ (k.1 + 1) k.isLt) := by
  constructor
  · intro h k
    exact h (k.1 + 1) k.isLt
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have heq : (prefixMarginal 0 hk ν : Measure (Fin 0 → ℝ)) =
          (prefixMarginal 0 hk (prodMeasure μ) : Measure (Fin 0 → ℝ)) := by
        ext s _
        by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
        · have hs : s = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x 0 ▸ h0
          rw [hs, measure_univ, measure_univ]
        · have hs : s = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0 (Subsingleton.elim 0 x ▸ hx)
          rw [hs, measure_empty, measure_empty]
      rw [heq, klDiv_self]
      exact bot_le
    · rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨k', rfl⟩
      exact h ⟨k', hk⟩

/-- The product reference measure `prodMeasure μ` lies in `entropicSet γ Θ μ`. -/
theorem prodMeasure_mem_entropicSet {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) : prodMeasure μ ∈ entropicSet γ Θ μ := by
  rw [mem_entropicSet_iff]
  intro k hk
  rw [klDiv_self]
  exact bot_le

/-- For `ν ∈ entropicSet γ Θ μ` with `∑ j, γ j = 1`, the full relative entropy `H(ν | μ)` is
at most `ENNReal.ofReal (Θ * Real.log 2)`. -/
theorem klDiv_le_of_mem_entropicSet {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    {μ : Fin n → ProbabilityMeasure ℝ} (hγ_sum : ∑ j : Fin n, γ j = 1)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ) :
    klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) ≤
      ENNReal.ofReal (Θ * Real.log 2) := by
  have h := hν n le_rfl
  rwa [prefixMarginal_self, prefixMarginal_self, entropicBound_self γ Θ hγ_sum] at h

/-- Every `ν ∈ entropicSet γ Θ μ` has finite full relative entropy `klDiv ν μ ≠ ⊤` (when
`∑ j, γ j = 1`). -/
theorem klDiv_ne_top_of_mem_entropicSet {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    {μ : Fin n → ProbabilityMeasure ℝ} (hγ_sum : ∑ j : Fin n, γ j = 1)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ) :
    klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_of_mem_entropicSet hγ_sum hν)

end GremSetup

/-! ### 3. Section 2: GREM Hierarchy, Empirical Measures, and Free Energy -/

section GremHierarchy

/-- Canonical index for the GREM array of i.i.d. level variables `X^(k)_{α_1,...,α_k, i}`:
level `k : Fin n`, ancestor tuple `Fin (k.1 + 1) → ℕ`, and site `i : ℕ`. -/
abbrev GremNode (n : ℕ) : Type := Σ k : Fin n, (Fin (k.1 + 1) → ℕ) × ℕ

/-- Integer branching factor `⌊2^(γ_k Θ N)⌋` at level `k` and volume `N` (`main.tex:309`). -/
def branchCount {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (N : ℕ) (k : Fin n) : ℕ :=
  Nat.floor ((2 : ℝ) ^ (γ k * Θ * (N : ℝ)))

/-- Definitional unfolding of `branchCount`. -/
theorem branchCount_def {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (N : ℕ) (k : Fin n) :
    branchCount γ Θ N k = Nat.floor ((2 : ℝ) ^ (γ k * Θ * (N : ℝ))) := by rfl

/-- When `γ k ≥ 0` and `Θ ≥ 0`, `branchCount γ Θ N k ≥ 1` for all `N`. -/
theorem branchCount_pos {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hγ : ∀ k, 0 ≤ γ k) (N : ℕ) (k : Fin n) : 0 < branchCount γ Θ N k := by
  rw [branchCount_def, Nat.floor_pos]
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg (hγ k) hΘ) (Nat.cast_nonneg N))

/-- Configuration tree index `α = (α_0, ..., α_{n-1})` at volume `N` (`main.tex:309`). -/
abbrev GremIndex {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (N : ℕ) : Type :=
  Π k : Fin n, Fin (branchCount γ Θ N k)

/-- Ancestor prefix `(α_0, ..., α_k)` extracted from `α : GremIndex γ Θ N`. -/
def gremPrefix {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N : ℕ}
    (k : Fin n) (α : GremIndex γ Θ N) : Fin (k.1 + 1) → ℕ :=
  fun j ↦ (α ⟨j.1, by omega⟩).val

/-- Definitional unfolding of `gremPrefix`. -/
theorem gremPrefix_def {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N : ℕ}
    (k : Fin n) (α : GremIndex γ Θ N) :
    gremPrefix k α = fun j ↦ (α ⟨j.1, by omega⟩).val := by rfl

/-- Evaluation simp lemma for `gremPrefix`. -/
@[simp]
theorem gremPrefix_apply {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N : ℕ}
    (k : Fin n) (α : GremIndex γ Θ N) (j : Fin (k.1 + 1)) :
    gremPrefix k α j = (α ⟨j.1, by omega⟩).val := by rfl

/-- The GREM vector `X_{α, i} ∈ ℝ^n` (`main.tex:314`, `\eqref{GREM_vectors}`). -/
def gremVec {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) (α : GremIndex γ Θ N) (i : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun k ↦ X ⟨k, gremPrefix k α, i⟩ ω

/-- Definitional unfolding of `gremVec`. -/
theorem gremVec_def {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) (α : GremIndex γ Θ N) (i : ℕ) (ω : Ω) :
    gremVec γ Θ X N α i ω = fun k ↦ X ⟨k, gremPrefix k α, i⟩ ω := by rfl

/-- Evaluation simp lemma for `gremVec`. -/
@[simp]
theorem gremVec_apply {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) (α : GremIndex γ Θ N) (i : ℕ) (ω : Ω) (k : Fin n) :
    gremVec γ Θ X N α i ω k = X ⟨k, gremPrefix k α, i⟩ ω := by rfl

/-- Empirical measure `L_{N, α} = N⁻¹ ∑_{i < N} δ_{X_{α, i}}` (`main.tex:311`). -/
def gremEmpirical {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) [NeZero N] (α : GremIndex γ Θ N) (ω : Ω) :
    ProbabilityMeasure (Fin n → ℝ) :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ gremVec γ Θ X N α i.1 ω)

/-- Definitional unfolding of `gremEmpirical`. -/
theorem gremEmpirical_def {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) [NeZero N] (α : GremIndex γ Θ N) (ω : Ω) :
    gremEmpirical γ Θ X N α ω =
      TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦ gremVec γ Θ X N α i.1 ω) := by rfl

/-- Finite-volume GREM free energy `f_N = N⁻¹ log ∑_α exp(N Φ[L_{N,α}])` (`main.tex:344`). -/
def gremFreeEnergy {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ) (X : GremNode n → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  if hN : 0 < N then
    let _ : NeZero N := ⟨hN.ne'⟩
    (N : ℝ)⁻¹ * Real.log (∑ α : GremIndex γ Θ N,
      Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)))
  else 0

/-- Definitional expansion of `gremFreeEnergy` for `0 < N`. -/
theorem gremFreeEnergy_pos {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ) (X : GremNode n → Ω → ℝ)
    {N : ℕ} (hN : 0 < N) [NeZero N] (ω : Ω) :
    gremFreeEnergy γ Θ Φ X N ω =
      (N : ℝ)⁻¹ * Real.log (∑ α : GremIndex γ Θ N,
        Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω))) := by
  simp [gremFreeEnergy, hN]

end GremHierarchy

/-! ### 4. Section 2: Parisi Functional and SK/TAP Specialization -/

section ParisiAndSK

/-- Ordered simplex `Δ = {m ∈ (0, 1]^n : m_0 ≤ m_1 ≤ ... ≤ m_{n-1}}` (`main.tex:364`). -/
def parisiSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {m : Fin n → ℝ | Monotone m ∧ (∀ k : Fin n, 0 < m k) ∧ (∀ k : Fin n, m k ≤ 1)}

/-- Definitional unfolding of `parisiSimplex`. -/
theorem parisiSimplex_def (n : ℕ) :
    parisiSimplex n =
      {m : Fin n → ℝ | Monotone m ∧ (∀ k : Fin n, 0 < m k) ∧ (∀ k : Fin n, m k ≤ 1)} := by rfl

/-- Membership characterization for `parisiSimplex n`. -/
@[simp]
theorem mem_parisiSimplex_iff {n : ℕ} {m : Fin n → ℝ} :
    m ∈ parisiSimplex n ↔ Monotone m ∧ (∀ k : Fin n, 0 < m k) ∧ (∀ k : Fin n, m k ≤ 1) := by
  rfl

/-- Constant vector `fun _ ↦ 1` lies in `parisiSimplex n`. -/
theorem ones_mem_parisiSimplex (n : ℕ) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ parisiSimplex n :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl⟩

/-- Every element of `parisiSimplex n` has strictly positive coordinates. -/
theorem parisiSimplex_pos {n : ℕ} {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n) (k : Fin n) :
    0 < m k := hm.2.1 k

/-- Every element of `parisiSimplex n` has coordinates at most `1`. -/
theorem parisiSimplex_le_one {n : ℕ} {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n) (k : Fin n) :
    m k ≤ 1 := hm.2.2 k

/-- Recursive Parisi functions `P_k^{q, m}` embedded on `Fin n → ℝ` via coordinate updates
(`main.tex:359-362`, `\eqref{recursive_Par}`). For `k ≥ n` it evaluates to
`Φ'(q) * φ(x) + f(x)`, and for `k < n` it integrates out coordinate `k` against `μ_k`. -/
def parisiAux {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | k, x =>
    if hk : k < n then
      (m ⟨k, hk⟩)⁻¹ *
        Real.log (∫ y : ℝ, Real.exp (m ⟨k, hk⟩ *
          parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hk⟩ y))
            ∂(μ ⟨k, hk⟩ : Measure ℝ))
    else
      deriv Φ q * φ x + f x
termination_by k => n - k

/-- At `k ≥ n`, `parisiAux` equals `deriv Φ q * φ x + f x`. -/
@[simp]
theorem parisiAux_of_le {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {k : ℕ} (hk : n ≤ k) (x : Fin n → ℝ) :
    parisiAux Φ φ f μ q m k x = deriv Φ q * φ x + f x := by
  rw [parisiAux]
  split_ifs with h
  · exact absurd h (Nat.not_lt.mpr hk)
  · rfl

/-- At `k < n`, `parisiAux` satisfies the one-step log-exponential recursion. -/
theorem parisiAux_lt {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ)
    {k : ℕ} (hk : k < n) (x : Fin n → ℝ) :
    parisiAux Φ φ f μ q m k x =
      (m ⟨k, hk⟩)⁻¹ *
        Real.log (∫ y : ℝ, Real.exp (m ⟨k, hk⟩ *
          parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hk⟩ y))
            ∂(μ ⟨k, hk⟩ : Measure ℝ)) := by
  rw [parisiAux]
  split_ifs
  rfl

/-- `parisiAux ... k x` depends only on coordinates `j < k`. -/
theorem parisiAux_eq_of_lt_eq {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    ∀ (d : ℕ) (k : ℕ), n - k = d → ∀ (x x' : Fin n → ℝ),
      (∀ j : Fin n, j.1 < k → x j = x' j) →
      parisiAux Φ φ f μ q m k x = parisiAux Φ φ f μ q m k x' := by
  intro d
  induction d with
  | zero =>
    intro k hk x x' hxx'
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    have hxeq : x = x' := funext fun j ↦ hxx' j (lt_of_lt_of_le j.isLt hnk)
    rw [hxeq]
  | succ d ih =>
    intro k hk x x' hxx'
    have hkn : k < n := by omega
    rw [parisiAux_lt _ _ _ _ _ _ hkn, parisiAux_lt _ _ _ _ _ _ hkn]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have heq := ih (k + 1) (by omega) (Function.update x ⟨k, hkn⟩ y)
      (Function.update x' ⟨k, hkn⟩ y) (fun j hj ↦ by
        by_cases hjk : j = ⟨k, hkn⟩
        · subst hjk; simp
        · have hjlt : j.1 < k := by
            have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
            omega
          simp [Function.update_of_ne hjk, hxx' j hjlt])
    dsimp only
    rw [heq]

/-- At level `0`, `parisiAux ... 0 x` is independent of `x`. -/
theorem parisiAux_zero_const {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) (x : Fin n → ℝ) :
    parisiAux Φ φ f μ q m 0 x = parisiAux Φ φ f μ q m 0 0 :=
  parisiAux_eq_of_lt_eq Φ φ f μ q m n 0 (Nat.sub_zero n) x 0
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))

/-- Finite-dimensional Parisi functional `P(q, m)` (`main.tex:376`, `\eqref{parisi_grem_tap}`). -/
def parisiValue {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ) (γ : Fin n → ℝ)
    (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) : ℝ :=
  Φ q - q * deriv Φ q + parisiAux Φ φ f μ q m 0 0 +
    (∑ k : Fin n, γ k * Θ * Real.log 2 / m k) - Θ * Real.log 2

/-- Definitional unfolding of `parisiValue`. -/
theorem parisiValue_def {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ) (γ : Fin n → ℝ)
    (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    parisiValue Φ φ f γ Θ μ q m =
      Φ q - q * deriv Φ q + parisiAux Φ φ f μ q m 0 0 +
        (∑ k : Fin n, γ k * Θ * Real.log 2 / m k) - Θ * Real.log 2 := by rfl

/-- Evaluation simp lemma for `parisiValue`. -/
@[simp]
theorem parisiValue_apply {n : ℕ} (Φ : ℝ → ℝ) (φ f : (Fin n → ℝ) → ℝ) (γ : Fin n → ℝ)
    (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (m : Fin n → ℝ) :
    parisiValue Φ φ f γ Θ μ q m =
      Φ q - q * deriv Φ q + parisiAux Φ φ f μ q m 0 0 +
        (∑ k : Fin n, γ k * Θ * Real.log 2 / m k) - Θ * Real.log 2 := by rfl

/-- SK outer nonlinearity `Φ_SK(x) = (β^2 / 4) * (1 - x^2)` (`main.tex:325`). -/
def tapPhiSK (β x : ℝ) : ℝ := (β ^ 2 / 4) * (1 - x ^ 2)

/-- Definitional unfolding of `tapPhiSK`. -/
theorem tapPhiSK_def (β x : ℝ) : tapPhiSK β x = (β ^ 2 / 4) * (1 - x ^ 2) := by rfl

/-- Evaluation simp lemma for `tapPhiSK`. -/
@[simp]
theorem tapPhiSK_apply (β x : ℝ) : tapPhiSK β x = (β ^ 2 / 4) * (1 - x ^ 2) := by rfl

/-- SK bounded observable `φ_SK(x) = tanh^2(h + β x)` (`main.tex:326`). -/
def tapVarphiSK (β h x : ℝ) : ℝ := Real.tanh (h + β * x) ^ 2

/-- Definitional unfolding of `tapVarphiSK`. -/
theorem tapVarphiSK_def (β h x : ℝ) :
    tapVarphiSK β h x = Real.tanh (h + β * x) ^ 2 := by rfl

/-- Evaluation simp lemma for `tapVarphiSK`. -/
@[simp]
theorem tapVarphiSK_apply (β h x : ℝ) :
    tapVarphiSK β h x = Real.tanh (h + β * x) ^ 2 := by rfl

/-- SK field function `f_SK(x) = -(β / 2) * x * tanh(h + β x) + log(cosh(h + β x))`
(`main.tex:327`). -/
def tapFSK (β h x : ℝ) : ℝ :=
  -(β / 2) * x * Real.tanh (h + β * x) + Real.log (Real.cosh (h + β * x))

/-- Definitional unfolding of `tapFSK`. -/
theorem tapFSK_def (β h x : ℝ) :
    tapFSK β h x =
      -(β / 2) * x * Real.tanh (h + β * x) + Real.log (Real.cosh (h + β * x)) := by rfl

/-- Evaluation simp lemma for `tapFSK`. -/
@[simp]
theorem tapFSK_apply (β h x : ℝ) :
    tapFSK β h x =
      -(β / 2) * x * Real.tanh (h + β * x) + Real.log (Real.cosh (h + β * x)) := by rfl

/-- Formal TAP-SK functional `Φ_TAP[ν]` evaluated at `ν` (`main.tex:321`,
`\eqref{TAP_SK_functional}`). Note that `tapFSK` is unbounded (`README.md#formalization-notes`), so
`∫ f_SK` is
meaningful on measures with finite first moment or bounded support. -/
def tapFunctionalSK {n : ℕ} (β h : ℝ) (ν : ProbabilityMeasure (Fin n → ℝ)) : ℝ :=
  tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ))) +
    ∫ x : Fin n → ℝ, tapFSK β h (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ))

/-- Definitional unfolding of `tapFunctionalSK`. -/
theorem tapFunctionalSK_def {n : ℕ} (β h : ℝ) (ν : ProbabilityMeasure (Fin n → ℝ)) :
    tapFunctionalSK β h ν =
      tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ))) +
        ∫ x : Fin n → ℝ, tapFSK β h (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ)) := by rfl

end ParisiAndSK

end Papers.arxiv_2401_13507

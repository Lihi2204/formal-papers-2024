module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Conditional Expectation Symmetry for Nonnegative Lévy Increments

Formalizes Section 5, Theorem 5.2 (`\label{thm:id_model}`, `Backlog_v5.tex:465-490`) of
Lindskog and Wüthrich, *Claims processing and costs under capacity constraints*
(`arXiv:2409.09091v1`), under standard Lean axioms.

## Proof structure (`Backlog_v5.tex:469-490`)

1. **Exchangeable i.i.d. conditional expectation symmetry (`Backlog_v5.tex:470, 478`)**:
   - `map_pair_iid_eval_sum_eq`: for i.i.d. random variables `Z : Fin n → Ω → ℝ`, the joint law
     of `(Z i, ∑ j, Z j)` agrees with that of `(Z ⟨0, hn⟩, ∑ j, Z j)`.
   - `condExp_iid_eval_given_sum` and `condExp_iid_partialSum_given_sum`: conditional on the total
     sum `S = ∑ j, Z j`, `P[Z ⟨0, hn⟩ | σ(S)] =ᵐ[P] S / n` and the partial sum of the first `m`
     coordinates has conditional expectation `(m / n) * S`.
2. **Nonnegativity of Lévy grid increments (`Backlog_v5.tex:473-479`)**:
   - `ae_nonneg_levyGridIncrement`, `ae_nonneg_levyGridEval`, and `ae_levyGridEval_le_one`: when
     `X` is a real Lévy process with `0 ≤ᵐ[P] X 1`, every uniform grid increment on `[0, 1]` is
     almost surely nonnegative and bounded above by `X 1`.
3. **Stochastic continuity, almost-sure subsequence, and dominated conditional convergence
   (`Backlog_v5.tex:480-489`)**:
   - `tendstoInMeasure_levyGridEval`: stochastic continuity along rational grid approximations
     `m k / n k → t`.
   - `ae_tendsto_condExp_of_dominated_convergence`: almost-sure dominated convergence for
     conditional expectations.
   - `condExp_levyProcess_unit_ae_eq`: `P[X t | σ(X 1)] =ᵐ[P] fun ω ↦ t * X 1 ω` for `t ∈ [0, 1]`.
4. **Main theorem and Poisson witness (`Backlog_v5.tex:465-467`)**:
   - `thm_id_model`, `thm_id_model_indep_and_expectation`, `thm_id_model_of_moments`, and
     `unitPoissonProcess_id_model_witness`.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-! ## Exchangeable i.i.d. conditional expectation symmetry (`Backlog_v5.tex:470, 478`) -/

/-- For an independent, identically distributed family `Z : Fin n → Ω → ℝ`, the joint law of any
coordinate `Z i` together with the total sum `∑ j, Z j` equals that of `(Z ⟨0, hn⟩, ∑ j, Z j)`. -/
theorem map_pair_iid_eval_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : Fin n, IdentDistrib (Z i) (Z ⟨0, hn⟩) P P) (i : Fin n) :
    P.map (fun ω ↦ (Z i ω, ∑ j : Fin n, Z j ω)) =
      P.map (fun ω ↦ (Z ⟨0, hn⟩ ω, ∑ j : Fin n, Z j ω)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let σ : Fin n ≃ Fin n := Equiv.swap i i₀
  have hZσ_indep : iIndepFun (fun j ↦ Z (σ j)) P := h_indep.precomp σ.injective
  have hZσ_ident : ∀ j : Fin n, IdentDistrib (Z (σ j)) (Z j) P P :=
    fun j ↦ (h_ident (σ j)).trans (h_ident j).symm
  have h_pi : IdentDistrib (fun ω j ↦ Z (σ j) ω) (fun ω j ↦ Z j ω) P P :=
    IdentDistrib.pi hZσ_ident hZσ_indep h_indep
  let Φ : (Fin n → ℝ) → ℝ × ℝ := fun v ↦ (v i₀, ∑ j : Fin n, v j)
  have hΦ : Measurable Φ :=
    (measurable_pi_apply i₀).prodMk
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have h_comp := (h_pi.comp hΦ).map_eq
  have h_lhs : (Φ ∘ fun ω j ↦ Z (σ j) ω) = fun ω ↦ (Z i ω, ∑ j : Fin n, Z j ω) := by
    funext ω
    simp only [Function.comp_apply, Φ, σ, i₀, Equiv.swap_apply_right]
    congr 1
    exact σ.sum_comp (fun j ↦ Z j ω)
  have h_rhs : (Φ ∘ fun ω j ↦ Z j ω) = fun ω ↦ (Z i₀ ω, ∑ j : Fin n, Z j ω) := rfl
  rwa [h_lhs, h_rhs] at h_comp

/-- For measurable i.i.d. integrable real random variables `Z : Fin n → Ω → ℝ`, any two
coordinates have almost surely equal conditional expectations given the total sum. -/
theorem condExp_iid_eval_ae_eq_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : Fin n, IdentDistrib (Z i) (Z ⟨0, hn⟩) P P) (i : Fin n) :
    P[Z i | MeasurableSpace.comap (fun ω ↦ ∑ j : Fin n, Z j ω) inferInstance] =ᵐ[P]
      P[Z ⟨0, hn⟩ | MeasurableSpace.comap (fun ω ↦ ∑ j : Fin n, Z j ω) inferInstance] := by
  simpa using TauCeti.MeasureTheory.condExp_comp_ae_eq_of_pair_law_eq
    (Z i) (Z ⟨0, hn⟩) (fun ω ↦ ∑ j : Fin n, Z j ω)
    (h_ident i).aemeasurable_fst (h_ident ⟨0, hn⟩).aemeasurable_snd
    (map_pair_iid_eval_sum_eq hn h_indep h_ident i) measurable_id.aestronglyMeasurable

/-- By exchangeability of measurable integrable i.i.d. summands `Z : Fin n → Ω → ℝ`, the
conditional expectation of `Z ⟨0, hn⟩` given the total sum `S = ∑ j, Z j` equals `S / n` a.s. -/
theorem condExp_iid_eval_given_sum {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (h_meas : ∀ i : Fin n, Measurable (Z i))
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : Fin n, IdentDistrib (Z i) (Z ⟨0, hn⟩) P P)
    (h_int : Integrable (Z ⟨0, hn⟩) P) :
    P[Z ⟨0, hn⟩ | MeasurableSpace.comap (fun ω ↦ ∑ j : Fin n, Z j ω) inferInstance] =ᵐ[P]
      fun ω ↦ (∑ j : Fin n, Z j ω) / (n : ℝ) := by
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, Z j ω
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun j _ ↦ h_meas j
  have hmS_le : MeasurableSpace.comap S inferInstance ≤ mΩ := hS_meas.comap_le
  have hZ_int : ∀ i : Fin n, Integrable (Z i) P :=
    fun i ↦ (h_ident i).integrable_iff.mpr h_int
  have hS_eq_sum : S = ∑ j : Fin n, Z j := by ext ω; simp [S]
  have hS_int : Integrable S P := by
    rw [hS_eq_sum]
    exact integrable_finsetSum' Finset.univ fun i _ ↦ hZ_int i
  have hS_sm : StronglyMeasurable[MeasurableSpace.comap S inferInstance] S :=
    (@measurable_iff_comap_le _ _ (MeasurableSpace.comap S inferInstance) _ S).mpr le_rfl
      |>.stronglyMeasurable
  have h_cond_S : P[S | MeasurableSpace.comap S inferInstance] = S :=
    condExp_of_stronglyMeasurable hmS_le hS_sm hS_int
  have h_sum_cond : P[S | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      ∑ i : Fin n, P[Z i | MeasurableSpace.comap S inferInstance] := by
    simpa [← hS_eq_sum] using
      condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hZ_int i)
        (MeasurableSpace.comap S inferInstance)
  have h_all_eq : ∀ᵐ ω ∂P, ∀ i : Fin n,
      P[Z i | MeasurableSpace.comap S inferInstance] ω =
        P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω :=
    ae_all_iff.mpr fun i ↦ condExp_iid_eval_ae_eq_first hn h_indep h_ident i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  filter_upwards [h_sum_cond, h_all_eq] with ω hsum hall
  have h1 : S ω = (n : ℝ) * P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω := by
    calc
      S ω = P[S | MeasurableSpace.comap S inferInstance] ω := (congrFun h_cond_S ω).symm
      _ = ∑ i : Fin n, P[Z i | MeasurableSpace.comap S inferInstance] ω := by
        simpa [Finset.sum_apply] using hsum
      _ = ∑ _i : Fin n, P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω :=
        Finset.sum_congr rfl fun i _ ↦ hall i
      _ = (n : ℝ) * P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω := by simp
  exact eq_div_of_mul_eq hn_ne (by linarith)

/-- For measurable integrable i.i.d. random variables `Z : Fin n → Ω → ℝ` and `m ≤ n`, the
conditional expectation of the partial sum of the first `m` coordinates given the total sum `S`
equals `(m / n) * S` almost surely. -/
theorem condExp_iid_partialSum_given_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) {Z : Fin n → Ω → ℝ}
    (h_meas : ∀ i : Fin n, Measurable (Z i))
    (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : Fin n, IdentDistrib (Z i) (Z ⟨0, hn⟩) P P)
    (h_int : Integrable (Z ⟨0, hn⟩) P) :
    P[fun ω ↦ ∑ i : Fin n, (if i.val < m then Z i ω else 0) |
        MeasurableSpace.comap (fun ω ↦ ∑ j : Fin n, Z j ω) inferInstance] =ᵐ[P]
      fun ω ↦ ((m : ℝ) / (n : ℝ)) * ∑ j : Fin n, Z j ω := by
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, Z j ω
  let Y : Fin n → Ω → ℝ := fun i ω ↦ if i.val < m then Z i ω else 0
  have hZ_int : ∀ i : Fin n, Integrable (Z i) P :=
    fun i ↦ (h_ident i).integrable_iff.mpr h_int
  have hY_int : ∀ i : Fin n, Integrable (Y i) P := by
    intro i
    by_cases hi : i.val < m
    · simpa [Y, hi] using hZ_int i
    · simp [Y, hi]
  have hY_cond : ∀ i : Fin n,
      P[Y i | MeasurableSpace.comap S inferInstance] =ᵐ[P]
        fun ω ↦ if i.val < m then
          P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω else 0 := by
    intro i
    by_cases hi : i.val < m
    · have h_eq : Y i = Z i := by ext ω; simp [Y, hi]
      rw [h_eq]
      filter_upwards [condExp_iid_eval_ae_eq_first hn h_indep h_ident i] with ω hω
      simpa [hi] using hω
    · have h_eq : Y i = 0 := by ext ω; simp [Y, hi]
      rw [h_eq, condExp_zero]
      exact Eventually.of_forall fun ω ↦ by simp [hi]
  have h_card : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
    have h_map : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range m := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hmn⟩, hk, rfl⟩⟩
    simpa [Finset.card_map] using congrArg Finset.card h_map
  have hY_sum_eq : (fun ω ↦ ∑ i : Fin n, Y i ω) = ∑ i : Fin n, Y i := by ext ω; simp
  have h_sum_cond : P[fun ω ↦ ∑ i : Fin n, Y i ω | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      ∑ i : Fin n, P[Y i | MeasurableSpace.comap S inferInstance] := by
    rw [hY_sum_eq]
    exact condExp_finsetSum (fun i _ ↦ hY_int i) (MeasurableSpace.comap S inferInstance)
  filter_upwards [h_sum_cond, ae_all_iff.mpr hY_cond,
    condExp_iid_eval_given_sum hn h_meas h_indep h_ident h_int] with ω hsum hall h0
  calc
    P[fun ω ↦ ∑ i : Fin n, Y i ω | MeasurableSpace.comap S inferInstance] ω
      = ∑ i : Fin n, P[Y i | MeasurableSpace.comap S inferInstance] ω := by
        simpa [Finset.sum_apply] using hsum
    _ = ∑ i : Fin n,
        (if i.val < m then P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω else 0) :=
      Finset.sum_congr rfl fun i _ ↦ hall i
    _ = (m : ℝ) * P[Z ⟨0, hn⟩ | MeasurableSpace.comap S inferInstance] ω := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_card]
    _ = (m : ℝ) * (S ω / (n : ℝ)) := by rw [h0]
    _ = ((m : ℝ) / (n : ℝ)) * S ω := by ring

/-! ## Uniform grid increments of a Lévy process (`Backlog_v5.tex:473-479`) -/

private lemma levyGridIncrement_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (n : ℕ) :
    iIndepFun (fun (v : Fin n) ω ↦
      X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω) P := by
  let grid : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) / (n : ℝ), by positivity⟩
  have h_mono : Monotone grid := fun i j hij ↦
    Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n))
  exact (hX.hasIndepIncrements.nat h_mono).precomp Fin.val_injective

private lemma levyGridIncrement_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {n : ℕ} (v : Fin n) :
    IdentDistrib (fun ω ↦ X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω)
      (X (1 / (n : ℝ))) P P := by
  have hs : (0 : ℝ) ≤ (v.val : ℝ) / (n : ℝ) := by positivity
  have hst : (v.val : ℝ) / (n : ℝ) ≤ ((v.val + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ v.val) (Nat.cast_nonneg n)
  have hdiff : ((v.val + 1 : ℕ) : ℝ) / (n : ℝ) - (v.val : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
    push_cast
    ring
  rw [← hdiff]
  exact hX.identDistrib_sub hs hst

private lemma levyGridIncrement_partialSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {n m : ℕ} (hmn : m ≤ n) (ω : Ω) :
    (∑ v : Fin n, if v.val < m then
      X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω else 0) =
      X ((m : ℝ) / (n : ℝ)) ω := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if k < m then X (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((k : ℝ) / (n : ℝ)) ω else 0) n]
  have h_filter : (Finset.range n).filter (· < m) = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hmn, h⟩⟩
  rw [← Finset.sum_filter, h_filter,
    Finset.sum_range_sub (fun k ↦ X ((k : ℝ) / (n : ℝ)) ω) m]
  simp [hX.zero_apply ω]

private lemma levyGridIncrement_totalSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    (∑ v : Fin n, (X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω)) =
      X 1 ω := by
  have h := levyGridIncrement_partialSum_eq hX (le_refl n) ω
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [Fin.is_lt, div_self hn_ne] using h

/-- If a real Lévy process `X` satisfies `0 ≤ᵐ[P] X 1`, then every uniform grid increment
`X ((v + 1) / n) - X (v / n)` on `[0, 1]` is almost surely nonnegative. -/
theorem ae_nonneg_levyGridIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (hX1_nonneg : 0 ≤ᵐ[P] X 1)
    {n : ℕ} (hn : 0 < n) (v : Fin n) :
    0 ≤ᵐ[P] fun ω ↦ X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω := by
  let Z : Fin n → Ω → ℝ := fun u ω ↦
    X (((u.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((u.val : ℝ) / (n : ℝ)) ω
  have h_indep : iIndepFun Z P := levyGridIncrement_iIndepFun hX n
  have h_ident : ∀ u : Fin n, IdentDistrib (Z u) (Z ⟨0, hn⟩) P P :=
    fun u ↦ (levyGridIncrement_identDistrib hX u).trans
      (levyGridIncrement_identDistrib hX ⟨0, hn⟩).symm
  have h_neg_null : ∀ ε : ℝ, 0 < ε → P {ω | Z ⟨0, hn⟩ ω < -ε} = 0 := by
    intro ε hε
    by_contra h_ne
    let A : Fin n → Set Ω := fun u ↦ (Z u) ⁻¹' Set.Iio (-ε)
    have hA_comap : ∀ u ∈ (Finset.univ : Finset (Fin n)),
        MeasurableSet[MeasurableSpace.comap (Z u) inferInstance] (A u) :=
      fun u _ ↦ ⟨Set.Iio (-ε), measurableSet_Iio, rfl⟩
    have hA_meas_eq : ∀ u : Fin n, P (A u) = P (A ⟨0, hn⟩) :=
      fun u ↦ (h_ident u).measure_mem_eq measurableSet_Iio
    have h_inter_ne : P (⋂ u ∈ (Finset.univ : Finset (Fin n)), A u) ≠ 0 := by
      rw [h_indep.meas_biInter hA_comap]
      simp only [hA_meas_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_ne_zero n h_ne
    have h_sub : (⋂ u ∈ (Finset.univ : Finset (Fin n)), A u) ⊆ {ω | ¬ (0 : Ω → ℝ) ω ≤ X 1 ω} := by
      intro ω hω
      simp only [Set.mem_iInter, Finset.mem_univ, true_implies, A, Set.mem_preimage,
        Set.mem_Iio] at hω
      have h_ne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have h_sum_lt : ∑ u : Fin n, Z u ω < ∑ _u : Fin n, (-ε) :=
        Finset.sum_lt_sum_of_nonempty h_ne_univ fun u _ ↦ hω u
      have h_rhs_neg : ∑ _u : Fin n, (-ε) < 0 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        nlinarith
      rw [levyGridIncrement_totalSum_eq hX hn ω] at h_sum_lt
      exact not_le.mpr (h_sum_lt.trans h_rhs_neg)
    exact h_inter_ne (measure_mono_null h_sub (ae_iff.mp hX1_nonneg))
  have hZ0_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ⟨0, hn⟩ ω := by
    rw [ae_iff]
    have h_eq : {ω | ¬ 0 ≤ Z ⟨0, hn⟩ ω} =
        ⋃ k : ℕ, {ω | Z ⟨0, hn⟩ ω < -(1 / ((k : ℝ) + 1))} := by
      ext ω
      simp only [not_le, Set.mem_ofPred, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [h_eq]
    exact measure_iUnion_null fun k ↦ h_neg_null (1 / ((k : ℝ) + 1)) (by positivity)
  exact (h_ident v).symm.ae_snd measurableSet_Ici hZ0_nonneg

/-- For a real Lévy process `X` with `0 ≤ᵐ[P] X 1`, every grid evaluation `X (m / n)` with
`m ≤ n` and `0 < n` is almost surely nonnegative. -/
theorem ae_nonneg_levyGridEval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (hX1_nonneg : 0 ≤ᵐ[P] X 1)
    {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    0 ≤ᵐ[P] X ((m : ℝ) / (n : ℝ)) := by
  have h_all : ∀ᵐ ω ∂P, ∀ v : Fin n,
      0 ≤ X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω :=
    ae_all_iff.mpr fun v ↦ ae_nonneg_levyGridIncrement hX hX1_nonneg hn v
  filter_upwards [h_all] with ω hω
  rw [← levyGridIncrement_partialSum_eq hX hmn ω]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact hω v
  · exact le_rfl

/-- For a real Lévy process `X` with `0 ≤ᵐ[P] X 1`, every grid evaluation `X (m / n)` with
`m ≤ n` and `0 < n` is almost surely bounded above by `X 1`. -/
theorem ae_levyGridEval_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (hX1_nonneg : 0 ≤ᵐ[P] X 1)
    {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    X ((m : ℝ) / (n : ℝ)) ≤ᵐ[P] X 1 := by
  have h_all : ∀ᵐ ω ∂P, ∀ v : Fin n,
      0 ≤ X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω :=
    ae_all_iff.mpr fun v ↦ ae_nonneg_levyGridIncrement hX hX1_nonneg hn v
  filter_upwards [h_all] with ω hω
  rw [← levyGridIncrement_partialSum_eq hX hmn ω, ← levyGridIncrement_totalSum_eq hX hn ω]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hω v

/-- For a real Lévy process `X` with `0 ≤ᵐ[P] X 1` and `Integrable (X 1) P`, the conditional
expectation of `X (m / n)` given `X 1` equals `(m / n) * X 1` almost surely for `m ≤ n` and
`0 < n`. -/
theorem condExp_levyGridEval_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (hX1_nonneg : 0 ≤ᵐ[P] X 1)
    (hX1_int : Integrable (X 1) P) {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    P[X ((m : ℝ) / (n : ℝ)) | MeasurableSpace.comap (X 1) inferInstance] =ᵐ[P]
      fun ω ↦ ((m : ℝ) / (n : ℝ)) * X 1 ω := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Fin n → Ω → ℝ := fun v ω ↦
    X (((v.val + 1 : ℕ) : ℝ) / (n : ℝ)) ω - X ((v.val : ℝ) / (n : ℝ)) ω
  have hZ_meas : ∀ v : Fin n, Measurable (Z v) := fun v ↦
    (hX.measurable_eval (by positivity)).sub (hX.measurable_eval (by positivity))
  have hZ_indep : iIndepFun Z P := levyGridIncrement_iIndepFun hX n
  have hZ_ident : ∀ v : Fin n, IdentDistrib (Z v) (Z ⟨0, hn⟩) P P :=
    fun v ↦ (levyGridIncrement_identDistrib hX v).trans
      (levyGridIncrement_identDistrib hX ⟨0, hn⟩).symm
  have hZ0_int : Integrable (Z ⟨0, hn⟩) P := by
    have hZ0_eq : Z ⟨0, hn⟩ = X ((1 : ℕ) / (n : ℝ)) := by
      ext ω
      simp [Z, hX.zero_apply ω]
    rw [hZ0_eq]
    refine hX1_int.mono' (hX.measurable_eval (by positivity)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_levyGridEval hX hX1_nonneg hn hn,
      ae_levyGridEval_le_one hX hX1_nonneg hn hn] with ω h0 hle
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  have h_sum_eq : (fun ω ↦ ∑ v : Fin n, Z v ω) = X 1 :=
    funext fun ω ↦ levyGridIncrement_totalSum_eq hX hn ω
  have h_part_eq : (fun ω ↦ ∑ v : Fin n, if v.val < m then Z v ω else 0) =
      X ((m : ℝ) / (n : ℝ)) :=
    funext fun ω ↦ levyGridIncrement_partialSum_eq hX hmn ω
  have h_raw := condExp_iid_partialSum_given_sum hn hmn hZ_meas hZ_indep hZ_ident hZ0_int
  rw [h_sum_eq, h_part_eq] at h_raw
  filter_upwards [h_raw] with ω hω
  rw [hω, levyGridIncrement_totalSum_eq hX hn ω]

/-! ## Stochastic continuity and dominated conditional convergence (`Backlog_v5.tex:480-489`) -/

/-- By stochastic continuity of a Lévy process `X`, for any `t ≥ 0` and sequences `m, n : ℕ → ℕ`
with `(m k : ℝ) / (n k : ℝ) → t`, the grid evaluations `X ((m k : ℝ) / (n k : ℝ))` converge in
probability to `X t`. -/
theorem tendstoInMeasure_levyGridEval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t)
    {m n : ℕ → ℕ} (h_lim : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 t)) :
    TendstoInMeasure P (fun k ω ↦ X ((m k : ℝ) / (n k : ℝ)) ω) atTop (X t) := by
  have h_nhdsWithin : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝[Set.Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h_lim, Eventually.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h_half := (hX.tendsto_measure_norm_sub_gt ht (half_pos hε)).comp h_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_half
    (fun _ ↦ bot_le) fun k ↦ measure_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le (half_lt_self hε) hω

/-- Almost-sure dominated convergence for conditional expectations on a finite measure space: if
`fs k → f` almost everywhere with `|fs k ω| ≤ bound ω` almost everywhere for an integrable `bound`,
then `P[fs k | m] → P[f | m]` almost everywhere. -/
theorem ae_tendsto_condExp_of_dominated_convergence {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {fs : ℕ → Ω → ℝ} {f : Ω → ℝ} (bound : Ω → ℝ)
    (hfs_meas : ∀ k, AEStronglyMeasurable (fs k) P)
    (h_bound_int : Integrable bound P)
    (hfs_bound : ∀ k, ∀ᵐ ω ∂P, |fs k ω| ≤ bound ω)
    (hfs_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ fs k ω) atTop (𝓝 (f ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ (P[fs k | m]) ω) atTop (𝓝 ((P[f | m]) ω)) := by
  by_cases hm : m ≤ mΩ; swap
  · simp_rw [condExp_of_not_le hm, Pi.zero_apply]
    exact Eventually.of_forall fun _ ↦ tendsto_const_nhds
  have hf_meas : AEStronglyMeasurable f P := aestronglyMeasurable_of_tendsto_ae _ hfs_meas hfs_ae
  have hfs_int : ∀ k, Integrable (fs k) P := fun k ↦
    h_bound_int.mono' (hfs_meas k) (by filter_upwards [hfs_bound k] with ω hω; simpa using hω)
  have hf_bound : ∀ᵐ ω ∂P, |f ω| ≤ bound ω := by
    filter_upwards [ae_all_iff.mpr hfs_bound, hfs_ae] with ω hbd hlim
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall hbd)
  have hf_int : Integrable f P :=
    h_bound_int.mono' hf_meas (by filter_upwards [hf_bound] with ω hω; simpa using hω)
  let B : Ω → ℝ := fun ω ↦ 2 * max (bound ω) 0
  have hB_int : Integrable B P := (h_bound_int.sup (integrable_zero Ω ℝ P)).const_mul 2
  let W : ℕ → Ω → ℝ := fun N ω ↦ ⨆ j : ℕ, min (B ω) |fs (N + j) ω - f ω|
  have hW_bdd : ∀ N ω, BddAbove (Set.range fun j : ℕ ↦ min (B ω) |fs (N + j) ω - f ω|) :=
    fun N ω ↦ ⟨B ω, by rintro _ ⟨j, rfl⟩; exact min_le_left _ _⟩
  have hW_nonneg : ∀ N ω, 0 ≤ W N ω := fun N ω ↦
    le_ciSup_of_le (hW_bdd N ω) 0 (le_min (by positivity) (abs_nonneg _))
  have hW_le_B : ∀ N ω, W N ω ≤ B ω := fun N ω ↦ ciSup_le fun _ ↦ min_le_left _ _
  have hW_anti : ∀ N ω, W (N + 1) ω ≤ W N ω := fun N ω ↦
    ciSup_le fun j ↦ by
      simpa [Nat.add_right_comm, Nat.add_assoc] using le_ciSup (hW_bdd N ω) (j + 1)
  have hW_meas : ∀ N, AEStronglyMeasurable (W N) P := by
    intro N
    refine (AEMeasurable.iSup fun j ↦ ?_).aestronglyMeasurable
    exact hB_int.1.aemeasurable.min ((hfs_meas (N + j)).sub hf_meas).norm.aemeasurable
  have hW_int : ∀ N, Integrable (W N) P := fun N ↦
    hB_int.mono' (hW_meas N) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg N ω)]
      exact hW_le_B N ω)
  have h_diff_le_W : ∀ N k, N ≤ k → ∀ᵐ ω ∂P, |fs k ω - f ω| ≤ W N ω := by
    intro N k hNk
    filter_upwards [hfs_bound k, hf_bound] with ω hfk hfω
    have hb0 : 0 ≤ bound ω := (abs_nonneg _).trans hfω
    have h_le_B : |fs k ω - f ω| ≤ B ω := by
      have htri : |fs k ω - f ω| ≤ |fs k ω| + |f ω| := abs_sub _ _
      have hmax : max (bound ω) 0 = bound ω := max_eq_left hb0
      simp only [B, hmax]
      linarith
    have h_eq_min : |fs k ω - f ω| = min (B ω) |fs k ω - f ω| := (min_eq_right h_le_B).symm
    rw [h_eq_min]
    have hk_eq : N + (k - N) = k := Nat.add_sub_of_le hNk
    simpa [hk_eq] using le_ciSup (hW_bdd N ω) (k - N)
  have hW_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N ↦ W N ω) atTop (𝓝 0) := by
    filter_upwards [hfs_ae] with ω hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hlim (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hW_nonneg N ω)]
    have h_le : W N ω ≤ ε / 2 := ciSup_le fun j ↦
      (min_le_right _ _).trans (by
        simpa [Real.dist_eq] using (hN₀ (N + j) (Nat.le_add_right_of_le hN)).le)
    linarith
  have h_int_W_tendsto : Tendsto (fun N ↦ ∫ ω, W N ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence B hW_meas hB_int
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg N ω)]
        exact hW_le_B N ω)
      hW_tendsto
  have h_cond_W_nonneg : ∀ N, 0 ≤ᵐ[P] P[W N | m] :=
    fun N ↦ condExp_nonneg (Eventually.of_forall (hW_nonneg N))
  have h_cond_W_anti : ∀ N, P[W (N + 1) | m] ≤ᵐ[P] P[W N | m] :=
    fun N ↦ condExp_mono (hW_int (N + 1)) (hW_int N) (Eventually.of_forall (hW_anti N))
  let L : Ω → ℝ := fun ω ↦ ⨅ N : ℕ, (P[W N | m]) ω
  have hL_meas : AEStronglyMeasurable L P :=
    (AEMeasurable.iInf fun N ↦
      integrable_condExp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have h_cond_W_lim : ∀ᵐ ω ∂P,
      (∀ N, 0 ≤ (P[W N | m]) ω) ∧ Antitone (fun N ↦ (P[W N | m]) ω) ∧
        Tendsto (fun N ↦ (P[W N | m]) ω) atTop (𝓝 (L ω)) := by
    filter_upwards [ae_all_iff.mpr h_cond_W_nonneg, ae_all_iff.mpr h_cond_W_anti] with ω h0 hanti
    have h_antitone : Antitone (fun N ↦ (P[W N | m]) ω) := antitone_nat_of_succ_le hanti
    have h_bdd : BddBelow (Set.range fun N ↦ (P[W N | m]) ω) :=
      ⟨0, by rintro _ ⟨N, rfl⟩; exact h0 N⟩
    exact ⟨h0, h_antitone, tendsto_atTop_ciInf h_antitone h_bdd⟩
  have hL_nonneg : 0 ≤ᵐ[P] L := by
    filter_upwards [h_cond_W_lim] with ω ⟨h0, _, hlim⟩
    exact ge_of_tendsto' hlim h0
  have hL_le_W0 : ∀ᵐ ω ∂P, ‖L ω‖ ≤ (P[W 0 | m]) ω := by
    filter_upwards [h_cond_W_lim, hL_nonneg] with ω ⟨_, hanti, hlim⟩ hL0
    rw [Real.norm_eq_abs, abs_of_nonneg hL0]
    exact le_of_tendsto hlim (Eventually.of_forall fun N ↦ hanti (Nat.zero_le N))
  have hL_int : Integrable L P := integrable_condExp.mono' hL_meas hL_le_W0
  have h_int_L_zero : ∫ ω, L ω ∂P = 0 := by
    have h_tendsto_L : Tendsto (fun N ↦ ∫ ω, (P[W N | m]) ω ∂P) atTop (𝓝 (∫ ω, L ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (P[W 0 | m])
        (fun _ ↦ integrable_condExp.1) integrable_condExp
        (fun N ↦ by
          filter_upwards [h_cond_W_lim] with ω ⟨h0, hanti, _⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 N)]
          exact hanti (Nat.zero_le N))
        (by filter_upwards [h_cond_W_lim] with ω hω; exact hω.2.2)
    have h_eq_W : (fun N ↦ ∫ ω, (P[W N | m]) ω ∂P) = fun N ↦ ∫ ω, W N ω ∂P :=
      funext fun N ↦ integral_condExp hm
    rw [h_eq_W] at h_tendsto_L
    exact tendsto_nhds_unique h_tendsto_L h_int_W_tendsto
  have hL_ae_zero : L =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hL_nonneg hL_int).mp h_int_L_zero
  have h_cond_bound : ∀ N k, N ≤ k →
      ∀ᵐ ω ∂P, |(P[fs k | m]) ω - (P[f | m]) ω| ≤ (P[W N | m]) ω := by
    intro N k hNk
    have h_upper : fs k - f ≤ᵐ[P] W N := by
      filter_upwards [h_diff_le_W N k hNk] with ω hω
      exact (le_abs_self _).trans hω
    have h_lower : -(W N) ≤ᵐ[P] fs k - f := by
      filter_upwards [h_diff_le_W N k hNk] with ω hω
      exact neg_le_of_abs_le hω
    filter_upwards [condExp_sub (hfs_int k) hf_int m,
      condExp_mono (m := m) ((hfs_int k).sub hf_int) (hW_int N) h_upper,
      condExp_mono (m := m) (hW_int N).neg ((hfs_int k).sub hf_int) h_lower,
      condExp_neg (W N) m] with ω hsub hup hlow hneg
    have hsub' : (P[fs k - f | m]) ω = (P[fs k | m]) ω - (P[f | m]) ω := hsub
    have hneg' : (P[-W N | m]) ω = -(P[W N | m]) ω := hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_cond_bound_all : ∀ᵐ ω ∂P, ∀ N k, N ≤ k →
      |(P[fs k | m]) ω - (P[f | m]) ω| ≤ (P[W N | m]) ω :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      if hNk : N ≤ k then (h_cond_bound N k hNk).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ (hNk h).elim
  filter_upwards [h_cond_W_lim, hL_ae_zero, h_cond_bound_all] with ω ⟨_, _, hWlim⟩ hL0 hbd
  have hL0' : L ω = 0 := hL0
  rw [hL0'] at hWlim
  rw [Metric.tendsto_atTop] at hWlim ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hWlim ε hε
  refine ⟨N₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h_le : |(P[fs k | m]) ω - (P[f | m]) ω| ≤ (P[W N₀ | m]) ω := hbd N₀ k hk
  have h_lt : (P[W N₀ | m]) ω < ε := by
    have := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  exact h_le.trans_lt h_lt

/-- For a real Lévy process `X` with `0 ≤ᵐ[P] X 1` and `Integrable (X 1) P`, at every `t ∈ [0, 1]`
the conditional expectation of `X t` given `X 1` equals `t * X 1` almost surely. -/
theorem condExp_levyProcess_unit_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (hX1_nonneg : 0 ≤ᵐ[P] X 1)
    (hX1_int : Integrable (X 1) P) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    P[X t | MeasurableSpace.comap (X 1) inferInstance] =ᵐ[P] fun ω ↦ t * X 1 ω := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let n : ℕ → ℕ := fun k ↦ k + 1
  let m : ℕ → ℕ := fun k ↦ Nat.floor (((k + 1 : ℕ) : ℝ) * t)
  have hn_pos : ∀ k, 0 < n k := fun k ↦ Nat.succ_pos k
  have hmn_le : ∀ k, m k ≤ n k := fun k ↦
    Nat.floor_le_of_le (by
      calc
        ((k + 1 : ℕ) : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) := mul_one _)
  have h_ratio_lim : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 t) := by
    have h_inv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h_low : Tendsto (fun k : ℕ ↦ t - 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub h_inv_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_low tendsto_const_nhds (fun k ↦ ?_)
      (fun k ↦ ?_)
    · have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h_lt : ((k + 1 : ℕ) : ℝ) * t - 1 ≤ (m k : ℝ) := by
        have := (Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * t)).le
        linarith
      have h_div : (((k + 1 : ℕ) : ℝ) * t - 1) / ((n k : ℕ) : ℝ) ≤
          (m k : ℝ) / (n k : ℝ) := div_le_div_of_nonneg_right h_lt hk_pos.le
      have h_eq : (((k + 1 : ℕ) : ℝ) * t - 1) / ((n k : ℕ) : ℝ) =
          t - 1 / ((k : ℝ) + 1) := by
        change (((k + 1 : ℕ) : ℝ) * t - 1) / ((k + 1 : ℕ) : ℝ) = t - 1 / ((k : ℝ) + 1)
        rw [sub_div, mul_div_cancel_left₀ t hk_pos.ne']
        push_cast
        rfl
      rwa [h_eq] at h_div
    · have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h_le : (m k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * t :=
        Nat.floor_le (mul_nonneg hk_pos.le ht.1)
      have h_div : (m k : ℝ) / (n k : ℝ) ≤ (((k + 1 : ℕ) : ℝ) * t) / ((n k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h_le hk_pos.le
      have h_eq : (((k + 1 : ℕ) : ℝ) * t) / ((n k : ℕ) : ℝ) = t :=
        mul_div_cancel_left₀ t hk_pos.ne'
      rwa [h_eq] at h_div
  have h_in_prob : TendstoInMeasure P (fun k ω ↦ X ((m k : ℝ) / (n k : ℝ)) ω) atTop (X t) :=
    tendstoInMeasure_levyGridEval hX ht.1 h_ratio_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := h_in_prob.exists_seq_tendsto_ae
  have h_sub_meas : ∀ j, AEStronglyMeasurable (X ((m (ns j) : ℝ) / (n (ns j) : ℝ))) P :=
    fun j ↦ (hX.measurable_eval
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).aestronglyMeasurable
  have h_sub_bound : ∀ j, ∀ᵐ ω ∂P, |X ((m (ns j) : ℝ) / (n (ns j) : ℝ)) ω| ≤ X 1 ω := by
    intro j
    filter_upwards [ae_nonneg_levyGridEval hX hX1_nonneg (hn_pos (ns j)) (hmn_le (ns j)),
      ae_levyGridEval_le_one hX hX1_nonneg (hn_pos (ns j)) (hmn_le (ns j))] with ω h0 hle
    rwa [abs_of_nonneg h0]
  have h_cond_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun j ↦ (P[X ((m (ns j) : ℝ) / (n (ns j) : ℝ)) |
          MeasurableSpace.comap (X 1) inferInstance]) ω)
        atTop (𝓝 ((P[X t | MeasurableSpace.comap (X 1) inferInstance]) ω)) :=
    ae_tendsto_condExp_of_dominated_convergence (X 1) h_sub_meas hX1_int h_sub_bound hns_ae
  have h_cond_step : ∀ᵐ ω ∂P, ∀ j : ℕ,
      (P[X ((m (ns j) : ℝ) / (n (ns j) : ℝ)) |
          MeasurableSpace.comap (X 1) inferInstance]) ω =
        ((m (ns j) : ℝ) / (n (ns j) : ℝ)) * X 1 ω :=
    ae_all_iff.mpr fun j ↦
      condExp_levyGridEval_ae_eq hX hX1_nonneg hX1_int (hn_pos (ns j)) (hmn_le (ns j))
  have h_sub_ratio : Tendsto (fun j ↦ (m (ns j) : ℝ) / (n (ns j) : ℝ)) atTop (𝓝 t) :=
    h_ratio_lim.comp hns_mono.tendsto_atTop
  filter_upwards [h_cond_tendsto, h_cond_step] with ω hlim hstep
  have h_rhs_lim : Tendsto
      (fun j ↦ (P[X ((m (ns j) : ℝ) / (n (ns j) : ℝ)) |
          MeasurableSpace.comap (X 1) inferInstance]) ω) atTop (𝓝 (t * X 1 ω)) := by
    simpa [hstep] using h_sub_ratio.mul_const (X 1 ω)
  exact tendsto_nhds_unique hlim h_rhs_lim

/-! ## Main Lévy representation theorem and Poisson witness (`Backlog_v5.tex:465-467`) -/

/-- If `R_ij` and `R_tot - R_ij` are nonnegative random variables with `R_tot` integrable,
`0 < μ`, `μ_j ∈ (0, μ)`, and `X` is a real Lévy process satisfying `X 1 = R_tot` and
`X (μ_j / μ) = R_ij`, then `P[R_ij | σ(R_tot)] =ᵐ[P] fun ω ↦ (μ_j / μ) * R_tot ω`. -/
theorem thm_id_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R_ij R_tot : Ω → ℝ} {μ μ_j : ℝ} {X : ℝ → Ω → ℝ}
    (h_nonneg_ij : ∀ ω, 0 ≤ R_ij ω)
    (h_nonneg_rem : ∀ ω, 0 ≤ R_tot ω - R_ij ω)
    (h_int_tot : Integrable R_tot P)
    (h_mu_pos : 0 < μ)
    (h_muj : μ_j ∈ Set.Ioo 0 μ)
    (h_levy : IsLevyProcess P X)
    (hX1 : X 1 = R_tot)
    (hXt : X (μ_j / μ) = R_ij) :
    P[R_ij | MeasurableSpace.comap R_tot inferInstance] =ᵐ[P]
      fun ω ↦ (μ_j / μ) * R_tot ω := by
  have ht_mem : μ_j / μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h_muj.1.le h_mu_pos.le, (div_le_one h_mu_pos).mpr h_muj.2.le⟩
  have hX1_nonneg : 0 ≤ᵐ[P] X 1 :=
    hX1.symm ▸ (Eventually.of_forall fun ω ↦ by
      change 0 ≤ R_tot ω
      linarith [h_nonneg_ij ω, h_nonneg_rem ω])
  have hX1_int : Integrable (X 1) P := hX1.symm ▸ h_int_tot
  simpa [hX1, hXt] using condExp_levyProcess_unit_ae_eq h_levy hX1_nonneg hX1_int ht_mem

/-- Under the Lévy representation hypotheses with `∫ ω, R_tot ω ∂P = μ`, `R_ij` and
`R_tot - R_ij` are automatically independent, `R_ij` is integrable with expectation `μ_j`, and
`P[R_ij | σ(R_tot)] =ᵐ[P] fun ω ↦ (μ_j / μ) * R_tot ω`. -/
theorem thm_id_model_indep_and_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R_ij R_tot : Ω → ℝ} {μ μ_j : ℝ} {X : ℝ → Ω → ℝ}
    (h_nonneg_ij : ∀ ω, 0 ≤ R_ij ω)
    (h_nonneg_rem : ∀ ω, 0 ≤ R_tot ω - R_ij ω)
    (h_int_tot : Integrable R_tot P)
    (h_mean_tot : ∫ ω, R_tot ω ∂P = μ)
    (h_mu_pos : 0 < μ)
    (h_muj : μ_j ∈ Set.Ioo 0 μ)
    (h_levy : IsLevyProcess P X)
    (hX1 : X 1 = R_tot)
    (hXt : X (μ_j / μ) = R_ij) :
    IndepFun R_ij (fun ω ↦ R_tot ω - R_ij ω) P ∧
      Integrable R_ij P ∧
      (∫ ω, R_ij ω ∂P = μ_j) ∧
      (P[R_ij | MeasurableSpace.comap R_tot inferInstance] =ᵐ[P]
        fun ω ↦ (μ_j / μ) * R_tot ω) := by
  have _ : IsProbabilityMeasure P := h_levy.isProbabilityMeasure
  have ht_mem : μ_j / μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h_muj.1.le h_mu_pos.le, (div_le_one h_mu_pos).mpr h_muj.2.le⟩
  have h_cond :=
    thm_id_model h_nonneg_ij h_nonneg_rem h_int_tot h_mu_pos h_muj h_levy hX1 hXt
  have h_indep : IndepFun R_ij (fun ω ↦ R_tot ω - R_ij ω) P := by
    let s : ℝ≥0 := ⟨μ_j / μ, ht_mem.1⟩
    have hrs : (0 : ℝ≥0) ≤ s := ht_mem.1
    have hst : s ≤ (1 : ℝ≥0) := ht_mem.2
    have h_raw : IndepFun (X (μ_j / μ)) (X 1 - X (μ_j / μ)) P :=
      h_levy.hasIndepIncrements.indepFun_eval_sub hrs hst
        (Eventually.of_forall h_levy.zero_apply)
    have h_sub_eq : X 1 - X (μ_j / μ) = fun ω ↦ R_tot ω - R_ij ω := by
      rw [hX1, hXt]
      rfl
    rwa [h_sub_eq, hXt] at h_raw
  have hRij_meas : Measurable R_ij := hXt ▸ h_levy.measurable_eval ht_mem.1
  have hRij_int : Integrable R_ij P :=
    h_int_tot.mono' hRij_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg_ij ω)]
      linarith [h_nonneg_rem ω])
  have hRtot_meas : Measurable R_tot := hX1 ▸ h_levy.measurable_eval zero_le_one
  have h_mean_ij : ∫ ω, R_ij ω ∂P = μ_j := by
    calc
      ∫ ω, R_ij ω ∂P
        = ∫ ω, (P[R_ij | MeasurableSpace.comap R_tot inferInstance]) ω ∂P :=
          (integral_condExp hRtot_meas.comap_le).symm
      _ = ∫ ω, (μ_j / μ) * R_tot ω ∂P := integral_congr_ae h_cond
      _ = (μ_j / μ) * ∫ ω, R_tot ω ∂P := integral_const_mul (μ_j / μ) R_tot
      _ = (μ_j / μ) * μ := by rw [h_mean_tot]
      _ = μ_j := div_mul_cancel₀ μ_j h_mu_pos.ne'
  exact ⟨h_indep, hRij_int, h_mean_ij, h_cond⟩

/-- Moment-parameterized variant: when `R_ij` and `R_tot - R_ij` are nonnegative with strictly
positive expectations, `∫ ω, R_tot ω ∂P = μ`, and `∫ ω, R_ij ω ∂P = μ_j`, positivity `0 < μ` and
`μ_j ∈ (0, μ)` follow automatically and `P[R_ij | σ(R_tot)] =ᵐ[P] fun ω ↦ (μ_j / μ) * R_tot ω`. -/
theorem thm_id_model_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R_ij R_tot : Ω → ℝ} {μ μ_j : ℝ} {X : ℝ → Ω → ℝ}
    (h_nonneg_ij : ∀ ω, 0 ≤ R_ij ω)
    (h_nonneg_rem : ∀ ω, 0 ≤ R_tot ω - R_ij ω)
    (h_int_tot : Integrable R_tot P)
    (h_mean_tot : ∫ ω, R_tot ω ∂P = μ)
    (h_mean_ij : ∫ ω, R_ij ω ∂P = μ_j)
    (h_pos_ij : 0 < ∫ ω, R_ij ω ∂P)
    (h_pos_rem : 0 < ∫ ω, (R_tot ω - R_ij ω) ∂P)
    (h_levy : IsLevyProcess P X)
    (hX1 : X 1 = R_tot)
    (hXt : X (μ_j / μ) = R_ij) :
    0 < μ ∧ μ_j ∈ Set.Ioo 0 μ ∧
      (P[R_ij | MeasurableSpace.comap R_tot inferInstance] =ᵐ[P]
        fun ω ↦ (μ_j / μ) * R_tot ω) := by
  have h_muj_pos : 0 < μ_j := h_mean_ij ▸ h_pos_ij
  have hRtot_nonneg : ∀ ω, 0 ≤ R_tot ω := fun ω ↦ by linarith [h_nonneg_ij ω, h_nonneg_rem ω]
  have h_mu_nonneg : 0 ≤ μ := h_mean_tot ▸ integral_nonneg hRtot_nonneg
  have h_mu_ne : μ ≠ 0 := by
    intro h0
    have hRtot_zero : R_tot =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hRtot_nonneg) h_int_tot).mp
        (h_mean_tot.trans h0)
    have hRij_zero : R_ij =ᵐ[P] 0 := by
      filter_upwards [hRtot_zero] with ω hω
      have h0ω : R_tot ω = 0 := hω
      have hle : R_ij ω ≤ R_tot ω := by linarith [h_nonneg_rem ω]
      change R_ij ω = 0
      linarith [h_nonneg_ij ω]
    have h_int_zero : ∫ ω, R_ij ω ∂P = 0 := integral_eq_zero_of_ae hRij_zero
    exact h_pos_ij.ne' h_int_zero
  have h_mu_pos : 0 < μ := lt_of_le_of_ne h_mu_nonneg h_mu_ne.symm
  have hRij_meas : Measurable R_ij :=
    hXt ▸ h_levy.measurable_eval (div_nonneg h_muj_pos.le h_mu_pos.le)
  have hRij_int : Integrable R_ij P :=
    h_int_tot.mono' hRij_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg_ij ω)]
      linarith [h_nonneg_rem ω])
  have h_rem_eq : ∫ ω, (R_tot ω - R_ij ω) ∂P = μ - μ_j := by
    rw [integral_sub h_int_tot hRij_int, h_mean_tot, h_mean_ij]
  have h_muj_lt : μ_j < μ := sub_pos.mp (h_rem_eq ▸ h_pos_rem)
  have h_muj : μ_j ∈ Set.Ioo 0 μ := ⟨h_muj_pos, h_muj_lt⟩
  exact ⟨h_mu_pos, h_muj,
    thm_id_model h_nonneg_ij h_nonneg_rem h_int_tot h_mu_pos h_muj h_levy hX1 hXt⟩

/-- Non-degenerate stochastic witness for the Lévy conditional expectation identity using the
unit-rate Poisson process on `Measure (ℝ × ℝ)` at times `1 / 2` and `1`. -/
theorem unitPoissonProcess_id_model_witness :
    let P := ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
    IsLevyProcess P unitPoissonProcess ∧
      (∀ ω, 0 ≤ unitPoissonProcess (1 / 2) ω) ∧
      (∀ ω, 0 ≤ unitPoissonProcess 1 ω - unitPoissonProcess (1 / 2) ω) ∧
      IndepFun (unitPoissonProcess (1 / 2))
        (fun ω ↦ unitPoissonProcess 1 ω - unitPoissonProcess (1 / 2) ω) P ∧
      Integrable (unitPoissonProcess 1) P ∧
      (∫ ω, unitPoissonProcess 1 ω ∂P = 1) ∧
      (∫ ω, unitPoissonProcess (1 / 2) ω ∂P = 1 / 2) ∧
      0 < P {ω | unitPoissonProcess (1 / 2) ω = 1} ∧
      (P[unitPoissonProcess (1 / 2) |
          MeasurableSpace.comap (unitPoissonProcess 1) inferInstance] =ᵐ[P]
        fun ω ↦ (1 / 2 : ℝ) * unitPoissonProcess 1 ω) := by
  let P := ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have h_sub : IsSubordinator P unitPoissonProcess := by
    rw [unitPoissonProcess_def]
    exact isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have h_levy : IsLevyProcess P unitPoissonProcess := h_sub.isLevyProcess
  have h_nonneg_half : ∀ ω, 0 ≤ unitPoissonProcess (1 / 2) ω :=
    fun ω ↦ h_sub.nonneg ω (by positivity)
  have h_nonneg_rem : ∀ ω, 0 ≤ unitPoissonProcess 1 ω - unitPoissonProcess (1 / 2) ω :=
    fun ω ↦ sub_nonneg.mpr (h_sub.monotoneOn ω
      (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr zero_le_one) (by norm_num))
  have h_law1 := hasLaw_unitPoissonProcess (zero_le_one)
  have h_int1 : Integrable (unitPoissonProcess 1) P :=
    h_law1.integrable (memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (1 : ℝ).toNNReal 1))
  have h_mean1 : ∫ ω, unitPoissonProcess 1 ω ∂P = 1 := by
    rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure h_law1]
    simp
  have h_half_eq : ((1 / 2 : ℝ) / (1 : ℝ)) = 1 / 2 := div_one (1 / 2 : ℝ)
  have h_full := thm_id_model_indep_and_expectation (μ := 1) (μ_j := 1 / 2)
    h_nonneg_half h_nonneg_rem h_int1 h_mean1 zero_lt_one ⟨by norm_num, by norm_num⟩
    h_levy rfl (by rw [h_half_eq])
  have h_cond : P[unitPoissonProcess (1 / 2) |
      MeasurableSpace.comap (unitPoissonProcess 1) inferInstance] =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * unitPoissonProcess 1 ω := by
    simpa [h_half_eq] using h_full.2.2.2
  exact ⟨h_levy, h_nonneg_half, h_nonneg_rem, h_full.1, h_int1, h_mean1, h_full.2.2.1,
    unitPoissonLaw_half_eq_one_pos, h_cond⟩

end Papers.arxiv_2409_09091

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_03813.BellDifference
public import Papers.arxiv_2404_03813.Probability
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Papers.arxiv_2404_03813.BinomialMedian
import Papers.arxiv_2404_03813.DKW

/-!
# Agnostic Tomography Definition, Algorithm 1, and Correctness

This module formalizes Definition 1.1, Algorithm 1 (`Stabilizer Product State Approximation`),
Lemma 3.3 (`lem:sampling_conditional`), Lemma 3.4 (`lem:inner_succeeds_1/4`), Theorem 3.5
(`thm:alg-correctness`), and Corollary A.4 (mixed-state correctness) of
Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`).

## Main definitions

* `Papers.arxiv_2404_03813.stabProdStateSet`
* `Papers.arxiv_2404_03813.IsAgnosticTomography` (Definition 1.1)
* `Papers.arxiv_2404_03813.IsProperAgnosticTomography` (Definition 1.1)
* `Papers.arxiv_2404_03813.AlgParams` and `algParams` (Algorithm 1 parameter schedule)
* `Papers.arxiv_2404_03813.candidateGroupsFromBatch` and `allCandidateGroups`
* `Papers.arxiv_2404_03813.stabilizerProductAlg` (Algorithm 1)

## Main results

* `Papers.arxiv_2404_03813.sampling_conditional_of_bounds` (abstract Lemma 3.3)
* `Papers.arxiv_2404_03813.sampling_conditional` (Lemma 3.3, pure states)
* `Papers.arxiv_2404_03813.sampling_conditional_mixed` (Lemma 3.3, mixed states)
* `Papers.arxiv_2404_03813.inner_succeeds_quarter` (Lemma 3.4, pure states)
* `Papers.arxiv_2404_03813.inner_succeeds_quarter_mixed` (Lemma 3.4, mixed states)
* `Papers.arxiv_2404_03813.alg_correctness_mixed` (Corollary A.4)
* `Papers.arxiv_2404_03813.alg_correctness_pure` (Theorem 3.5)
* `Papers.arxiv_2404_03813.isProperAgnosticTomography_stabilizerProductAlg`

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Sections 1.1, 3.1, and Appendix A.3.
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators
open Cslib.Quantum Cslib.Probability.PMF
open scoped ComplexOrder

/-! ### Definition 1.1: Agnostic tomography and proper agnostic tomography -/

/-- The class `StabProd_n = {|0⟩, |1⟩, |+⟩, |-⟩, |i⟩, |-i⟩}^{⊗ n}` of `n`-qubit stabilizer
product states (`main.tex:308`, `470`). -/
noncomputable def stabProdStateSet (n : ℕ) : Set (EuclideanSpace ℂ (Fin n → Bool)) :=
  Set.range fun d : StabProdDesc n => stabProdState d.1 d.2

lemma sSup_stabProdStateSet_eq_stabProdFidelity {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    sSup ((fun φ => ((pureState φ * ρ).trace).re) '' stabProdStateSet n) =
      stabProdFidelity ρ := by
  have himg : (fun φ => ((pureState φ * ρ).trace).re) '' stabProdStateSet n =
      Set.range (fun d : StabProdDesc n => ((pureState (stabProdState d.1 d.2) * ρ).trace).re) := by
    ext r
    simp only [Set.mem_image, stabProdStateSet, Set.mem_range]
    exact ⟨fun ⟨_, ⟨d, rfl⟩, hr⟩ => ⟨d, hr⟩, fun ⟨d, hr⟩ => ⟨stabProdState d.1 d.2, ⟨d, rfl⟩, hr⟩⟩
  rw [himg]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨d, rfl⟩
    exact fidelity_le_stabProdFidelity ρ d
  · obtain ⟨d, hd⟩ := exists_stabProdDesc_eq_stabProdFidelity ρ
    rw [← hd]
    exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨d, rfl⟩

/-- **Definition 1.1 (Agnostic tomography, `main.tex:255-260`)**:
Given copies of an arbitrary unknown mixed state `ρ`, `alg ρ hρ` outputs a classical description
`d : Desc` of a pure quantum state `decode d` (`‖decode d‖ = 1`) satisfying
`⟨decode d|ρ|decode d⟩ ≥ sup_{|φ⟩ ∈ C} ⟨φ|ρ|φ⟩ - ε` with probability at least `1 - δ`. -/
def IsAgnosticTomography {n : ℕ} {Desc : Type*}
    (C : Set (EuclideanSpace ℂ (Fin n → Bool)))
    (decode : Desc → EuclideanSpace ℂ (Fin n → Bool))
    (ε δ : ℝ)
    (alg : (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) → IsDensityMatrix ρ → PMF Desc) : Prop :=
  ∀ (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ),
    1 - δ ≤ ((alg ρ hρ).toOuterMeasure
      {d : Desc | ‖decode d‖ = 1 ∧
        sSup ((fun φ => ((pureState φ * ρ).trace).re) '' C) - ε ≤
          ((pureState (decode d) * ρ).trace).re}).toReal

/-- **Definition 1.1 (Proper agnostic tomography, `main.tex:261`)**:
Agnostic tomography with respect to `C` whose output state always belongs to `C`. -/
def IsProperAgnosticTomography {n : ℕ} {Desc : Type*}
    (C : Set (EuclideanSpace ℂ (Fin n → Bool)))
    (decode : Desc → EuclideanSpace ℂ (Fin n → Bool))
    (ε δ : ℝ)
    (alg : (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) → IsDensityMatrix ρ → PMF Desc) : Prop :=
  IsAgnosticTomography C decode ε δ alg ∧
    ∀ (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) (d : Desc),
      d ∈ (alg ρ hρ).support → decode d ∈ C

lemma IsAgnosticTomography.prob_ge {n : ℕ} {Desc : Type*}
    {C : Set (EuclideanSpace ℂ (Fin n → Bool))}
    {decode : Desc → EuclideanSpace ℂ (Fin n → Bool)} {ε δ : ℝ}
    {alg : (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) → IsDensityMatrix ρ → PMF Desc}
    (h : IsAgnosticTomography C decode ε δ alg)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) :
    1 - δ ≤ ((alg ρ hρ).toOuterMeasure
      {d : Desc | ‖decode d‖ = 1 ∧
        sSup ((fun φ => ((pureState φ * ρ).trace).re) '' C) - ε ≤
          ((pureState (decode d) * ρ).trace).re}).toReal :=
  h ρ hρ

lemma IsProperAgnosticTomography.isAgnosticTomography {n : ℕ} {Desc : Type*}
    {C : Set (EuclideanSpace ℂ (Fin n → Bool))}
    {decode : Desc → EuclideanSpace ℂ (Fin n → Bool)} {ε δ : ℝ}
    {alg : (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) → IsDensityMatrix ρ → PMF Desc}
    (h : IsProperAgnosticTomography C decode ε δ alg) :
    IsAgnosticTomography C decode ε δ alg :=
  h.1

lemma IsProperAgnosticTomography.mem_class {n : ℕ} {Desc : Type*}
    {C : Set (EuclideanSpace ℂ (Fin n → Bool))}
    {decode : Desc → EuclideanSpace ℂ (Fin n → Bool)} {ε δ : ℝ}
    {alg : (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) → IsDensityMatrix ρ → PMF Desc}
    (h : IsProperAgnosticTomography C decode ε δ alg)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (d : Desc) (hd : d ∈ (alg ρ hρ).support) :
    decode d ∈ C :=
  h.2 ρ hρ d hd

/-! ### Lemma 3.3: Conditional Bell difference sampling captures almost all generators -/

/-- Helper: positive-mass support witness for `q | S` whenever `0 < ∑_{x ∈ S} q(x)`. -/
lemma exists_support_of_sum_pos {α : Type*} (q : PMF α)
    (S : Finset α) (hpos : 0 < ∑ x ∈ S, (q x).toReal) :
    ∃ x ∈ (S : Set α), x ∈ q.support := by
  by_contra hall
  push Not at hall
  have hzero : ∀ x ∈ S, (q x).toReal = 0 := fun x hx => by
    have hns : x ∉ q.support := hall x hx
    rw [(q.apply_eq_zero_iff x).mpr hns, ENNReal.toReal_zero]
  rw [Finset.sum_eq_zero hzero] at hpos
  exact lt_irrefl 0 hpos

/-- **Abstract Lemma 3.3 (`lem:sampling_conditional`, `main.tex:665-705`)**:
For any distribution `q` over `WeylIndex n` satisfying `q(x) ≤ 2^{-n}` for all `x` and
`∑_{x ∈ S} q(x) ≥ τ^4` on a stabilizer product group `S = stabProdGroupSet axes`, if
`V_1, …, V_k ~ q | S` are i.i.d. conditioned on `S`, `1/2 < p < 1`, `n ≥ 1`, and `p^k ≤ δ / n`,
then with probability at least `1 - δ`,
`log₂ |⟨⟨V_1, …, V_k⟩⟩| ≥ n - 4 log₂(1 / τ) / (1 - H(p))`. -/
theorem sampling_conditional_of_bounds {n k : ℕ} (hn : 1 ≤ n)
    (q : PMF (WeylIndex n)) (axes : StabProdGroup n)
    {τ p δ : ℝ} (hτ : 0 < τ) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    (hq_ub : ∀ x : WeylIndex n, (q x).toReal ≤ 1 / (2 : ℝ) ^ n)
    (hq_mass : τ ^ 4 ≤ ∑ x ∈ stabProdGroupSet axes, (q x).toReal)
    (hk : p ^ k ≤ δ / (n : ℝ)) :
    let S := stabProdGroupSet axes
    let hsupp : ∃ x ∈ (S : Set (WeylIndex n)), x ∈ q.support :=
      exists_support_of_sum_pos q S (lt_of_lt_of_le (by positivity) hq_mass)
    let Y : PMF (WeylIndex n) := q.filter (S : Set (WeylIndex n)) hsupp
    1 - δ ≤ ((iid Y k).toOuterMeasure
      {V : Fin k → WeylIndex n |
        (n : ℝ) - 4 * Real.logb 2 (1 / τ) / (1 - binEntropyBits p) ≤
          Real.logb 2 (#(localSpan (Finset.univ.image V)) : ℝ)}).toReal := by
  classical
  intro S hsupp Y
  -- Step 1: Total mass on S equals `∑_{x ∈ S} (q x).toReal ≥ τ^4 > 0`
  have hPS_eq : (q.toOuterMeasure (S : Set (WeylIndex n))).toReal =
      ∑ x ∈ S, (q x).toReal := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ a ∈ Finset.univ, if a ∈ S then (q a).toReal else 0)
    · refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S <;> simp [ha]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hPS_ge : τ ^ 4 ≤ (q.toOuterMeasure (S : Set (WeylIndex n))).toReal :=
    hPS_eq ▸ hq_mass
  have hPS_pos : 0 < (q.toOuterMeasure (S : Set (WeylIndex n))).toReal :=
    lt_of_lt_of_le (by positivity) hPS_ge
  -- Step 2: Pointwise upper bound on `Y`, giving min-entropy ≥ n - 4 log₂(1/τ)
  have hY_le : ∀ x : WeylIndex n,
      (Y x).toReal ≤ (2 : ℝ) ^ (-((n : ℝ) - 4 * Real.logb 2 (1 / τ))) := by
    intro x
    have hfilt := filter_apply_toReal q (S : Set (WeylIndex n)) hsupp x
    change (Y x).toReal = _ at hfilt
    rw [hfilt]
    have hrhs_eq : (2 : ℝ) ^ (-((n : ℝ) - 4 * Real.logb 2 (1 / τ))) =
        1 / (τ ^ 4 * (2 : ℝ) ^ n) := by
      rw [neg_sub, Real.rpow_sub two_pos, Real.rpow_natCast,
        show (4 : ℝ) * Real.logb 2 (1 / τ) = Real.logb 2 (1 / τ) * (4 : ℕ) by norm_num; ring,
        Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) (by positivity),
        Real.rpow_natCast, one_div_pow]
      field_simp [hτ.ne']
    rw [hrhs_eq]
    split_ifs
    · have h1 : (q x).toReal / (q.toOuterMeasure (S : Set (WeylIndex n))).toReal ≤
          (1 / (2 : ℝ) ^ n) / (τ ^ 4) := by
        calc (q x).toReal / (q.toOuterMeasure (S : Set (WeylIndex n))).toReal
            ≤ (1 / (2 : ℝ) ^ n) / (q.toOuterMeasure (S : Set (WeylIndex n))).toReal :=
              div_le_div_of_nonneg_right (hq_ub x) hPS_pos.le
          _ ≤ (1 / (2 : ℝ) ^ n) / (τ ^ 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hPS_ge
      refine h1.trans_eq ?_
      field_simp [hτ.ne']
    · positivity
  have hminH : (n : ℝ) - 4 * Real.logb 2 (1 / τ) ≤ minEntropy Y :=
    (le_minEntropy_iff Y).mpr hY_le
  have hH_Y : (n : ℝ) - 4 * Real.logb 2 (1 / τ) ≤ entropy Y :=
    hminH.trans (minEntropy_le_entropy Y)
  -- Step 3: Map `Y` bijectively on `S` to indicator bitstring `Ybits : PMF (Fin n → Bool)`
  let toBits : WeylIndex n → (Fin n → Bool) := fun x j => decide (weylCoord x j ≠ .I)
  let fromBits : (Fin n → Bool) → WeylIndex n := fun b =>
    (weylIndexEquivPauliTuple n).symm fun j => if b j then (axes j).toPauli1 else .I
  have hfrom_mem : ∀ b : Fin n → Bool, fromBits b ∈ S := fun b => by
    rw [show S = stabProdGroupSet axes from rfl, mem_stabProdGroupSet_iff]
    intro j
    have hc : weylCoord (fromBits b) j = if b j then (axes j).toPauli1 else .I :=
      weylCoord_equiv_symm _ j
    rw [hc]
    split_ifs <;> simp
  have hto_from : ∀ b : Fin n → Bool, toBits (fromBits b) = b := fun b => by
    ext j
    have hc : weylCoord (fromBits b) j = if b j then (axes j).toPauli1 else .I :=
      weylCoord_equiv_symm _ j
    dsimp only [toBits]
    rw [hc]
    cases b j <;> simp [PauliAxis.toPauli1_ne_I]
  have hfrom_to : ∀ x ∈ S, fromBits (toBits x) = x := fun x hx => by
    apply (weylIndexEquivPauliTuple n).injective
    rw [(weylIndexEquivPauliTuple n).apply_symm_apply]
    ext j
    rw [weylIndexEquivPauliTuple_apply]
    have hj := (mem_stabProdGroupSet_iff axes x).mp hx j
    dsimp only [toBits]
    rcases hj with hI | hA
    · simp [hI]
    · simp [hA, PauliAxis.toPauli1_ne_I]
  let Ybits : PMF (Fin n → Bool) := Y.map toBits
  have hYbits_eq : ∀ b : Fin n → Bool, Ybits b = Y (fromBits b) := fun b => by
    dsimp only [Ybits]
    rw [PMF.map_apply, tsum_eq_single (fromBits b)]
    · rw [hto_from b]; simp
    · intro x hx
      by_cases hxS : x ∈ S
      · have hne : b ≠ toBits x := fun h => hx (by rw [h, hfrom_to x hxS])
        simp [hne]
      · have hY0 : Y x = 0 := PMF.filter_apply_eq_zero_of_notMem hsupp hxS
        simp [hY0]
  have hH_bits : entropy Ybits = entropy Y := by
    rw [entropy_eq_sum, entropy_eq_sum]
    congr 1
    have hY_sum : ∑ x : WeylIndex n, Real.negMulLog (Y x).toReal =
        ∑ x ∈ S, Real.negMulLog (Y x).toReal := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      have h0 : Y x = 0 := PMF.filter_apply_eq_zero_of_notMem hsupp hx
      simp [h0]
    rw [hY_sum]
    refine Finset.sum_bij (fun b _ => fromBits b) (fun b _ => hfrom_mem b) ?_ ?_ ?_
    · intro b₁ _ b₂ _ hEq
      calc b₁ = toBits (fromBits b₁) := (hto_from b₁).symm
        _ = toBits (fromBits b₂) := by rw [hEq]
        _ = b₂ := hto_from b₂
    · intro x hx
      exact ⟨toBits x, Finset.mem_univ _, hfrom_to x hx⟩
    · intro b _
      rw [hYbits_eq b]
  -- Step 4: Entropy subadditivity via `Cslib.Probability.PMF.entropy_le_sum_entropy_map_eval`
  have hsubadd : entropy Ybits ≤ ∑ j : Fin n, entropy (Ybits.map fun b => b j) :=
    entropy_le_sum_entropy_map_eval Ybits
  let r : Fin n → ℝ := fun j => ((Ybits.map fun b => b j) false).toReal
  have hr_eq_true : ∀ j : Fin n,
      ((Ybits.map fun b => b j) true).toReal = 1 - r j := fun j => by
    have hsum := sum_toReal (Ybits.map fun b => b j)
    rw [Fintype.sum_bool] at hsum
    dsimp only [r]
    linarith
  have hr_le_one : ∀ j : Fin n, r j ≤ 1 := fun j => toReal_apply_le_one _ _
  have hr_nonneg : ∀ j : Fin n, 0 ≤ r j := fun _ => ENNReal.toReal_nonneg
  have hH_coord : ∀ j : Fin n,
      entropy (Ybits.map fun b => b j) = binEntropyBits (r j) := fun j => by
    rw [entropy_bool, hr_eq_true j]
    exact real_binEntropy_one_sub_div_log_two (r j)
  have hsum_H : (n : ℝ) - 4 * Real.logb 2 (1 / τ) ≤ ∑ j : Fin n, binEntropyBits (r j) := by
    calc (n : ℝ) - 4 * Real.logb 2 (1 / τ)
        ≤ entropy Y := hH_Y
      _ = entropy Ybits := hH_bits.symm
      _ ≤ ∑ j : Fin n, entropy (Ybits.map fun b => b j) := hsubadd
      _ = ∑ j : Fin n, binEntropyBits (r j) := Finset.sum_congr rfl fun j _ => hH_coord j
  -- Step 5: High-entropy coordinates `J = {j | H(p) ≤ H(r_j)}` satisfy `r_j ≤ p` and `|J| ≥ n - t`
  let J : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n => binEntropyBits p ≤ binEntropyBits (r j)
  have hr_le_p : ∀ j ∈ J, r j ≤ p := fun j hj =>
    le_of_binEntropyBits_le hp0 hp1 (hr_le_one j) (Finset.mem_filter.mp hj).2
  have hHp_lt : binEntropyBits p < 1 := binEntropyBits_lt_one (ne_of_gt hp0)
  have h1mH_pos : 0 < 1 - binEntropyBits p := sub_pos.mpr hHp_lt
  have hJ_card : (n : ℝ) - 4 * Real.logb 2 (1 / τ) / (1 - binEntropyBits p) ≤ (#J : ℝ) := by
    have hsplit := Finset.sum_add_sum_compl J (fun j => binEntropyBits (r j))
    have hJ_ub : ∑ j ∈ J, binEntropyBits (r j) ≤ (#J : ℝ) := by
      calc ∑ j ∈ J, binEntropyBits (r j)
          ≤ ∑ _j ∈ J, (1 : ℝ) := Finset.sum_le_sum fun j _ => binEntropyBits_le_one (r j)
        _ = (#J : ℝ) := by simp
    have hJc_ub : ∑ j ∈ Jᶜ, binEntropyBits (r j) ≤ ((n : ℝ) - (#J : ℝ)) * binEntropyBits p := by
      have h1 : ∑ j ∈ Jᶜ, binEntropyBits (r j) ≤ ∑ _j ∈ Jᶜ, binEntropyBits p := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnot : ¬ binEntropyBits p ≤ binEntropyBits (r j) := by
          simpa [J] using Finset.mem_compl.mp hj
        exact le_of_lt (not_le.mp hnot)
      refine h1.trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
      have hle : #J ≤ n := by simpa using Finset.card_le_univ J
      rw [Nat.cast_sub hle]
    have hcomb : (n : ℝ) - 4 * Real.logb 2 (1 / τ) ≤
        (#J : ℝ) + ((n : ℝ) - (#J : ℝ)) * binEntropyBits p := by
      linarith [hsum_H, hsplit, hJ_ub, hJc_ub]
    have hdiff : ((n : ℝ) - (#J : ℝ)) * (1 - binEntropyBits p) ≤ 4 * Real.logb 2 (1 / τ) := by
      linarith
    have hdiv := (le_div_iff₀ h1mH_pos).mpr hdiff
    linarith
  -- Step 6: Union bound over `j ∈ J` for all `k` samples having `I` at coordinate `j`
  let goodEv : Set (Fin k → WeylIndex n) :=
    {V | (n : ℝ) - 4 * Real.logb 2 (1 / τ) / (1 - binEntropyBits p) ≤
      Real.logb 2 (#(localSpan (Finset.univ.image V)) : ℝ)}
  let badCoord : Fin n → Set (Fin k → WeylIndex n) :=
    fun j => {V | ∀ i : Fin k, weylCoord (V i) j = .I}
  have hbad_sub : goodEvᶜ ∩ (iid Y k).support ⊆ ⋃ j ∈ J, badCoord j := by
    intro V ⟨hnotGood, hVsupp⟩
    by_contra hnotBad
    simp only [Set.mem_iUnion, badCoord, Set.mem_ofPred_eq, not_exists, not_forall] at hnotBad
    apply hnotGood
    simp only [goodEv, Set.mem_ofPred_eq]
    have hVS : ∀ i : Fin k, V i ∈ S := fun i => by
      have hVi : V i ∈ Y.support := by
        rw [iid_eq_pi, mem_support_pi_iff] at hVsupp
        exact hVsupp i
      exact (PMF.filter_apply_ne_zero_iff (p := q) (s := (S : Set (WeylIndex n))) (h := hsupp)
        (V i)).mp hVi |>.1
    have hcomm : ∀ x ∈ Finset.univ.image V, ∀ y ∈ Finset.univ.image V, LocallyCommutes x y := by
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
      exact locallyCommutes_of_mem_stabProdGroupSet axes (hVS i) (hVS l)
    have hcard_span : #(localSpan (Finset.univ.image V)) =
        2 ^ #(activeQubits (Finset.univ.image V)) := card_localSpan hcomm
    rw [hcard_span, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
    have hJ_sub : J ⊆ activeQubits (Finset.univ.image V) := by
      intro j hj
      obtain ⟨i, hi⟩ := hnotBad j hj
      exact (mem_activeQubits_iff _ j).mpr
        ⟨V i, Finset.mem_image_of_mem V (Finset.mem_univ i), hi⟩
    exact hJ_card.trans (Nat.cast_le.mpr (Finset.card_le_card hJ_sub))
  have hcoord_prob : ∀ j : Fin n,
      ((iid Y k).toOuterMeasure (badCoord j)).toReal = (r j) ^ k := fun j => by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ V : Fin k → WeylIndex n,
        ∏ i : Fin k, (if weylCoord (V i) j = .I then (Y (V i)).toReal else 0))
    · refine Finset.sum_congr rfl fun V _ => ?_
      by_cases hV : V ∈ badCoord j
      · simp only [hV, ↓reduceIte, iid_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ => by simp [hV i]
      · simp only [hV, ↓reduceIte]
        have hex : ∃ i : Fin k, weylCoord (V i) j ≠ .I := by
          by_contra hall; push Not at hall; exact hV hall
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    rw [← Fintype.prod_sum (fun (_ : Fin k) (x : WeylIndex n) =>
      if weylCoord x j = .I then (Y x).toReal else 0)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    -- Show `∑ x, (if weylCoord x j = .I then (Y x).toReal else 0) = r j`
    dsimp only [r, Ybits]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [Function.comp_apply, toBits]
    by_cases hI : weylCoord x j = .I
    · simp [hI]
    · simp [hI]
  -- Compute `Pr[goodEvᶜ] ≤ ∑ j ∈ J, (r j)^k ≤ #J * p^k ≤ n * p^k ≤ δ`
  have hbad_le : ((iid Y k).toOuterMeasure goodEvᶜ).toReal ≤ δ := by
    have hsame : (iid Y k).toOuterMeasure goodEvᶜ =
        (iid Y k).toOuterMeasure (goodEvᶜ ∩ (iid Y k).support) := by
      apply le_antisymm
      · rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun V => ?_
        by_cases hV : V ∈ (iid Y k).support
        · by_cases hg : V ∈ goodEvᶜ <;> simp [hV, hg]
        · have h0 : (iid Y k) V = 0 := ((iid Y k).apply_eq_zero_iff V).mpr hV
          simp [h0]
      · exact MeasureTheory.measure_mono Set.inter_subset_left
    have hunion : ((iid Y k).toOuterMeasure (⋃ j ∈ J, badCoord j)).toReal ≤
        ∑ j ∈ J, ((iid Y k).toOuterMeasure (badCoord j)).toReal := by
      have hmu : (iid Y k).toOuterMeasure (⋃ j ∈ J, badCoord j) ≤
          ∑ j ∈ J, (iid Y k).toOuterMeasure (badCoord j) :=
        MeasureTheory.measure_biUnion_finset_le _ _
      rw [← ENNReal.toReal_sum (fun j _ => toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun j _ => toOuterMeasure_ne_top _ _) hmu
    have h1 : ((iid Y k).toOuterMeasure goodEvᶜ).toReal ≤ ∑ j ∈ J, (r j) ^ k := by
      rw [hsame]
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := (iid Y k).toOuterMeasure) hbad_sub)
      exact (hmono.trans hunion).trans_eq (Finset.sum_congr rfl fun j _ => hcoord_prob j)
    have h2 : ∑ j ∈ J, (r j) ^ k ≤ (#J : ℝ) * p ^ k := by
      calc ∑ j ∈ J, (r j) ^ k
          ≤ ∑ _j ∈ J, p ^ k :=
            Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (hr_nonneg j) (hr_le_p j hj) k
        _ = (#J : ℝ) * p ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (#J : ℝ) * p ^ k ≤ (n : ℝ) * p ^ k := by
      have hle : (#J : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ J : #J ≤ n)
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h4 : (n : ℝ) * p ^ k ≤ δ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have := (le_div_iff₀ hn_pos).mp hk
      linarith
    exact ((h1.trans h2).trans h3).trans h4
  have hcompl_add :
      ((iid Y k).toOuterMeasure goodEv).toReal + ((iid Y k).toOuterMeasure goodEvᶜ).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    have htot := sum_toReal (iid Y k)
    rw [← htot]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases hV : V ∈ goodEv <;> simp [hV]
  linarith

/-- **Lemma 3.3 (pure states, `lem:sampling_conditional`, `main.tex:665-705`)**. -/
theorem sampling_conditional {n k : ℕ} (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℂ (Fin n → Bool)} (hψ : ‖ψ‖ = 1)
    (axes : StabProdGroup n) (signs : Fin n → Bool)
    {p δ : ℝ} (hτ : 0 < ‖inner ℂ (stabProdState axes signs) ψ‖ ^ 2)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hk : p ^ k ≤ δ / (n : ℝ)) :
    let S := unsignedStabGroup (stabProdState axes signs)
    let q := bellDiffDistPure ψ hψ
    let hsupp : ∃ x ∈ (S : Set (WeylIndex n)), x ∈ q.support := by
      refine exists_support_of_sum_pos q S ?_
      exact lt_of_lt_of_le (pow_pos hτ 4)
        (sum_bellDiffDistPure_stab_ge hψ (isStabilizerState_stabProdState axes signs))
    1 - δ ≤ ((iid (q.filter (S : Set (WeylIndex n)) hsupp) k).toOuterMeasure
      {V : Fin k → WeylIndex n |
        (n : ℝ) - 4 * Real.logb 2 (1 / (‖inner ℂ (stabProdState axes signs) ψ‖ ^ 2)) /
            (1 - binEntropyBits p) ≤
          Real.logb 2 (#(localSpan (Finset.univ.image V)) : ℝ)}).toReal := by
  have hSeq : unsignedStabGroup (stabProdState axes signs) = stabProdGroupSet axes :=
    unsignedStabGroup_stabProdState axes signs
  simpa only [hSeq] using
    sampling_conditional_of_bounds hn (bellDiffDistPure ψ hψ) axes hτ hp0 hp1
      (bellDiffDistPure_le_inv_two_pow ψ hψ)
      (hSeq ▸ sum_bellDiffDistPure_stab_ge hψ (isStabilizerState_stabProdState axes signs))
      hk

/-- **Lemma 3.3 (mixed states, Appendix A.3)**: analogue of Lemma 3.3 for `q_ρ`. -/
theorem sampling_conditional_mixed {n k : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (axes : StabProdGroup n) (signs : Fin n → Bool)
    {p δ : ℝ} (hτ : 0 < ((pureState (stabProdState axes signs) * ρ).trace).re)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hk : p ^ k ≤ δ / (n : ℝ)) :
    let S := unsignedStabGroup (stabProdState axes signs)
    let q := bellDiffDistMixed ρ hρ
    let hsupp : ∃ x ∈ (S : Set (WeylIndex n)), x ∈ q.support := by
      refine exists_support_of_sum_pos q S ?_
      exact lt_of_lt_of_le (pow_pos hτ 4)
        (sum_bellDiffDistMixed_stab_ge hρ (isStabilizerState_stabProdState axes signs))
    1 - δ ≤ ((iid (q.filter (S : Set (WeylIndex n)) hsupp) k).toOuterMeasure
      {V : Fin k → WeylIndex n |
        (n : ℝ) - 4 * Real.logb 2 (1 / ((pureState (stabProdState axes signs) * ρ).trace).re) /
            (1 - binEntropyBits p) ≤
          Real.logb 2 (#(localSpan (Finset.univ.image V)) : ℝ)}).toReal := by
  have hSeq : unsignedStabGroup (stabProdState axes signs) = stabProdGroupSet axes :=
    unsignedStabGroup_stabProdState axes signs
  simpa only [hSeq] using
    sampling_conditional_of_bounds hn (bellDiffDistMixed ρ hρ) axes hτ hp0 hp1
      (fun x => (bellDiffDistMixed_le_purity_div hρ x).1.trans
        (bellDiffDistMixed_le_purity_div hρ x).2)
      (hSeq ▸ sum_bellDiffDistMixed_stab_ge hρ (isStabilizerState_stabProdState axes signs))
      hk

/-! ### Algorithm 1 parameters and candidate-group generation (`main.tex:563-616`) -/

/-- Parameter bundle for Algorithm 1 (`main.tex:571-579`). -/
@[ext]
structure AlgParams where
  /-- Number of outer loop repetitions `m_outer`. -/
  mOuter : ℕ
  /-- Clique size `k`. -/
  k : ℕ
  /-- Number of Bell difference samples per outer iteration `m_clique`. -/
  mClique : ℕ
  /-- Dimension shortfall threshold `t`. -/
  t : ℝ
  /-- Number of copies measured per candidate stabilizer product group `m_est`. -/
  mEst : ℕ

/-- Concrete parameter schedule of Algorithm 1 (`main.tex:571-579`):
* `m_outer = max 1 ⌈log_{3/4}(δ / 2)⌉`
* `k = max 1 ⌈log_p(1 / (2 n))⌉`
* `m_clique = ⌊(k + 1) / τ^4⌋`
* `t = 4 log₂(1 / τ) / (1 - H(p))`
* `m_est = max 1 ⌈8 log(4 m_outer C(m_clique, k) 3^t / δ) / ε^2⌉`. -/
noncomputable def algParams (n : ℕ) (ε τ p δ : ℝ) : AlgParams :=
  let mOuter := max 1 ⌈Real.logb (3 / 4) (δ / 2)⌉₊
  let k := max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊
  let mClique := ⌊((k : ℝ) + 1) / τ ^ 4⌋₊
  let t := 4 * Real.logb 2 (1 / τ) / (1 - binEntropyBits p)
  let mEst := max 1 ⌈8 * Real.log
    (4 * (mOuter : ℝ) * (Nat.choose mClique k : ℝ) * (3 : ℝ) ^ t / δ) / ε ^ 2⌉₊
  ⟨mOuter, k, mClique, t, mEst⟩

lemma algParams_mOuter (n : ℕ) (ε τ p δ : ℝ) :
    (algParams n ε τ p δ).mOuter = max 1 ⌈Real.logb (3 / 4) (δ / 2)⌉₊ := by rfl

lemma algParams_k (n : ℕ) (ε τ p δ : ℝ) :
    (algParams n ε τ p δ).k = max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ := by rfl

lemma algParams_mClique (n : ℕ) (ε τ p δ : ℝ) :
    (algParams n ε τ p δ).mClique = ⌊(((algParams n ε τ p δ).k : ℝ) + 1) / τ ^ 4⌋₊ := by rfl

lemma algParams_t (n : ℕ) (ε τ p δ : ℝ) :
    (algParams n ε τ p δ).t = 4 * Real.logb 2 (1 / τ) / (1 - binEntropyBits p) := by rfl

lemma algParams_mEst (n : ℕ) (ε τ p δ : ℝ) :
    let P := algParams n ε τ p δ
    P.mEst = max 1 ⌈8 * Real.log
      (4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ) / ε ^ 2⌉₊ := by rfl

lemma algParams_mOuter_pos (n : ℕ) (ε τ p δ : ℝ) : 0 < (algParams n ε τ p δ).mOuter := by
  dsimp only [algParams]; omega

lemma algParams_k_pos (n : ℕ) (ε τ p δ : ℝ) : 0 < (algParams n ε τ p δ).k := by
  dsimp only [algParams]; omega

lemma algParams_mEst_pos (n : ℕ) (ε τ p δ : ℝ) : 0 < (algParams n ε τ p δ).mEst := by
  dsimp only [algParams]; omega

lemma algParams_three_quarters_pow_le (n : ℕ) (ε τ p : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    ((3 : ℝ) / 4) ^ (algParams n ε τ p δ).mOuter ≤ δ / 2 := by
  dsimp only [algParams]
  have hle : Real.logb (3 / 4) (δ / 2) ≤ ((max 1 ⌈Real.logb (3 / 4) (δ / 2)⌉₊ : ℕ) : ℝ) := by
    have h1 : Real.logb (3 / 4) (δ / 2) ≤ (⌈Real.logb (3 / 4) (δ / 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.logb (3 / 4) (δ / 2)⌉₊ : ℝ) ≤
        ((max 1 ⌈Real.logb (3 / 4) (δ / 2)⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 _
    exact h1.trans h2
  rw [← Real.rpow_natCast]
  calc ((3 : ℝ) / 4) ^ ((max 1 ⌈Real.logb (3 / 4) (δ / 2)⌉₊ : ℕ) : ℝ)
      ≤ ((3 : ℝ) / 4) ^ Real.logb (3 / 4) (δ / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle
    _ = δ / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

lemma algParams_p_pow_k_le {n : ℕ} (hn : 1 ≤ n) (ε τ δ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ (algParams n ε τ p δ).k ≤ 1 / (2 * (n : ℝ)) := by
  dsimp only [algParams]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle : Real.logb p (1 / (2 * (n : ℝ))) ≤
      ((max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (Real.logb p (1 / (2 * (n : ℝ))))
    have h2 : (⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ : ℝ) ≤
        ((max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 _
    exact h1.trans h2
  rw [← Real.rpow_natCast]
  calc p ^ ((max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ : ℕ) : ℝ)
      ≤ p ^ Real.logb p (1 / (2 * (n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hle
    _ = 1 / (2 * (n : ℝ)) := Real.rpow_logb hp0 hp1.ne (by positivity)

lemma algParams_k_le_floor_mClique_mul (n : ℕ) (ε p δ : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (algParams n ε τ p δ).k ≤ ⌊((algParams n ε τ p δ).mClique : ℝ) * τ ^ 4⌋₊ := by
  dsimp only [algParams]
  set k := max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊
  have hτ4_pos : 0 < τ ^ 4 := pow_pos hτ0 4
  have hτ4_lt1 : τ ^ 4 < 1 := pow_lt_one₀ hτ0.le hτ1 (by norm_num)
  have hfl : ((k : ℝ) + 1) / τ ^ 4 - 1 < (⌊((k : ℝ) + 1) / τ ^ 4⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hmul : (((k : ℝ) + 1) / τ ^ 4 - 1) * τ ^ 4 <
      (⌊((k : ℝ) + 1) / τ ^ 4⌋₊ : ℝ) * τ ^ 4 :=
    mul_lt_mul_of_pos_right hfl hτ4_pos
  have hlhs : (((k : ℝ) + 1) / τ ^ 4 - 1) * τ ^ 4 = (k : ℝ) + 1 - τ ^ 4 := by
    field_simp [hτ4_pos.ne']
  rw [hlhs] at hmul
  exact Nat.le_floor (by linarith)

lemma algParams_k_le_mClique (n : ℕ) (ε p δ : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (algParams n ε τ p δ).k ≤ (algParams n ε τ p δ).mClique := by
  have hk := algParams_k_le_floor_mClique_mul n ε p δ hτ0 hτ1
  have hτ4_le1 : τ ^ 4 ≤ 1 := pow_le_one₀ hτ0.le hτ1.le
  have hfl : (⌊((algParams n ε τ p δ).mClique : ℝ) * τ ^ 4⌋₊ : ℝ) ≤
      ((algParams n ε τ p δ).mClique : ℝ) * τ ^ 4 :=
    Nat.floor_le (by positivity)
  have hle : ((algParams n ε τ p δ).k : ℝ) ≤ ((algParams n ε τ p δ).mClique : ℝ) := by
    calc ((algParams n ε τ p δ).k : ℝ)
        ≤ (⌊((algParams n ε τ p δ).mClique : ℝ) * τ ^ 4⌋₊ : ℝ) := by exact_mod_cast hk
      _ ≤ ((algParams n ε τ p δ).mClique : ℝ) * τ ^ 4 := hfl
      _ ≤ ((algParams n ε τ p δ).mClique : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hτ4_le1 (Nat.cast_nonneg _)
      _ = ((algParams n ε τ p δ).mClique : ℝ) := mul_one _
  exact_mod_cast hle

lemma algParams_t_pos (n : ℕ) (ε δ : ℝ) {τ p : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hp0 : 1 / 2 < p) : 0 < (algParams n ε τ p δ).t := by
  dsimp only [algParams]
  have h1τ : 1 < 1 / τ := (one_lt_div hτ0).mpr hτ1
  have hlog : 0 < Real.logb 2 (1 / τ) := Real.logb_pos one_lt_two h1τ
  have hden : 0 < 1 - binEntropyBits p := sub_pos.mpr (binEntropyBits_lt_one (ne_of_gt hp0))
  positivity

lemma algParams_mEst_ge (n : ℕ) (ε τ p δ : ℝ) :
    let P := algParams n ε τ p δ
    8 * Real.log (4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ) /
      ε ^ 2 ≤ (P.mEst : ℝ) := by
  intro P
  set x : ℝ :=
    8 * Real.log (4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ) / ε ^ 2
  have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hmax : (⌈x⌉₊ : ℝ) ≤ (P.mEst : ℝ) := by
    have : ⌈x⌉₊ ≤ P.mEst := le_max_right 1 _
    exact_mod_cast this
  exact hceil.trans hmax

/-- Candidate stabilizer product groups collected in one outer iteration of Algorithm 1
(Lines 586–609): union of `extensionsOfLocalSpan (B.image W)` over all `k`-cliques `B` of
locally commuting samples with `log₂ |⟨⟨B.image W⟩⟩| ≥ n - t`. -/
noncomputable def candidateGroupsFromBatch {n : ℕ} (P : AlgParams)
    (W : Fin P.mClique → WeylIndex n) : Finset (StabProdGroup n) := by
  classical
  exact ((Finset.powersetCard P.k (Finset.univ : Finset (Fin P.mClique))).filter fun B =>
    (∀ i ∈ B, ∀ j ∈ B, LocallyCommutes (W i) (W j)) ∧
      (n : ℝ) - P.t ≤ Real.logb 2 (#(localSpan (B.image W)) : ℝ)).biUnion
    fun B => extensionsOfLocalSpan (B.image W)

/-- Cardinality bound on candidate groups per outer iteration (`main.tex:766-768`):
at most `C(m_clique, k) * 3^{⌊t⌋}` groups. -/
lemma card_candidateGroupsFromBatch_le {n : ℕ} (P : AlgParams)
    (W : Fin P.mClique → WeylIndex n) :
    #(candidateGroupsFromBatch P W) ≤ Nat.choose P.mClique P.k * 3 ^ ⌊P.t⌋₊ := by
  classical
  dsimp only [candidateGroupsFromBatch]
  refine (Finset.card_biUnion_le).trans ?_
  have hterm : ∀ B ∈ (Finset.powersetCard P.k (Finset.univ : Finset (Fin P.mClique))).filter
      (fun B => (∀ i ∈ B, ∀ j ∈ B, LocallyCommutes (W i) (W j)) ∧
        (n : ℝ) - P.t ≤ Real.logb 2 (#(localSpan (B.image W)) : ℝ)),
      #(extensionsOfLocalSpan (B.image W)) ≤ 3 ^ ⌊P.t⌋₊ := by
    intro B hB
    obtain ⟨_, hcomm_idx, hlog⟩ := Finset.mem_filter.mp hB
    have hcomm : ∀ x ∈ B.image W, ∀ y ∈ B.image W, LocallyCommutes x y := by
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hcomm_idx i hi j hj
    rw [card_extensionsOfLocalSpan hcomm]
    rw [card_localSpan hcomm, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    have hle_n : #(activeQubits (B.image W)) ≤ n := by
      simpa using Finset.card_le_univ (activeQubits (B.image W))
    have hsub_le : ((n - #(activeQubits (B.image W)) : ℕ) : ℝ) ≤ P.t := by
      rw [Nat.cast_sub hle_n]; linarith
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_floor hsub_le)
  calc ∑ B ∈ (Finset.powersetCard P.k (Finset.univ : Finset (Fin P.mClique))).filter _,
        #(extensionsOfLocalSpan (B.image W))
      ≤ ∑ _B ∈ (Finset.powersetCard P.k (Finset.univ : Finset (Fin P.mClique))).filter _,
        3 ^ ⌊P.t⌋₊ := Finset.sum_le_sum hterm
    _ ≤ ∑ _B ∈ Finset.powersetCard P.k (Finset.univ : Finset (Fin P.mClique)), 3 ^ ⌊P.t⌋₊ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Nat.choose P.mClique P.k * 3 ^ ⌊P.t⌋₊ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- All candidate stabilizer product groups collected across all `m_outer` outer iterations. -/
noncomputable def allCandidateGroups {n : ℕ} (P : AlgParams)
    (Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n) : Finset (StabProdGroup n) := by
  classical
  exact Finset.univ.biUnion fun r : Fin P.mOuter => candidateGroupsFromBatch P (Ws r)

lemma card_allCandidateGroups_le {n : ℕ} (P : AlgParams)
    (Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n) :
    #(allCandidateGroups P Ws) ≤ P.mOuter * Nat.choose P.mClique P.k * 3 ^ ⌊P.t⌋₊ := by
  classical
  dsimp only [allCandidateGroups]
  calc #(Finset.univ.biUnion fun r : Fin P.mOuter => candidateGroupsFromBatch P (Ws r))
      ≤ ∑ r : Fin P.mOuter, #(candidateGroupsFromBatch P (Ws r)) := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin P.mOuter, Nat.choose P.mClique P.k * 3 ^ ⌊P.t⌋₊ :=
        Finset.sum_le_sum fun r _ => card_candidateGroupsFromBatch_le P (Ws r)
    _ = P.mOuter * Nat.choose P.mClique P.k * 3 ^ ⌊P.t⌋₊ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-! ### Lemma 3.4: Each outer iteration discovers the optimal stabilizer product group w.p. ≥ 1/4 -/

/-- **Abstract Lemma 3.4 (`lem:inner_succeeds_1/4`, `main.tex:734-745`)**:
For any distribution `q` over `WeylIndex n` satisfying `q(x) ≤ 2^{-n}` and
`∑_{x ∈ S*} q(x) ≥ τ^4` on `S* = stabProdGroupSet axes`, with `P = algParams n ε τ p δ`,
a single outer iteration of Algorithm 1 includes `axes` in `candidateGroupsFromBatch P W` with
probability at least `1 / 4`. -/
theorem inner_succeeds_quarter_of_bounds {n : ℕ} (hn : 1 ≤ n)
    (q : PMF (WeylIndex n)) (axes : StabProdGroup n)
    {ε τ p δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    (hq_ub : ∀ x : WeylIndex n, (q x).toReal ≤ 1 / (2 : ℝ) ^ n)
    (hq_mass : τ ^ 4 ≤ ∑ x ∈ stabProdGroupSet axes, (q x).toReal) :
    let P := algParams n ε τ p δ
    (1 : ℝ) / 4 ≤ ((iid q P.mClique).toOuterMeasure
      {W : Fin P.mClique → WeylIndex n | axes ∈ candidateGroupsFromBatch P W}).toReal := by
  classical
  intro P
  let S : Finset (WeylIndex n) := stabProdGroupSet axes
  have hqS_eq : (q.toOuterMeasure (S : Set (WeylIndex n))).toReal = ∑ x ∈ S, (q x).toReal := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ a ∈ Finset.univ, if a ∈ S then (q a).toReal else 0)
    · refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S <;> simp [ha]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  let qS : ℝ := (q.toOuterMeasure (S : Set (WeylIndex n))).toReal
  have hqS_ge : τ ^ 4 ≤ qS := by dsimp only [qS]; rw [hqS_eq]; exact hq_mass
  have hqS_pos : 0 < qS := lt_of_lt_of_le (by positivity) hqS_ge
  have hsupp : ∃ x ∈ (S : Set (WeylIndex n)), x ∈ q.support :=
    exists_support_of_sum_pos q S (by rw [← hqS_eq]; exact hqS_pos)
  let Y : PMF (WeylIndex n) := q.filter (S : Set (WeylIndex n)) hsupp
  -- Step 1: Lemma 3.3 with `δ' = 1 / 2` gives conditional success ≥ 1 / 2
  have hcond_half : (1 : ℝ) / 2 ≤ ((iid Y P.k).toOuterMeasure
      {V : Fin P.k → WeylIndex n |
        (n : ℝ) - P.t ≤ Real.logb 2 (#(localSpan (Finset.univ.image V)) : ℝ)}).toReal := by
    have hk_le : p ^ P.k ≤ ((1 : ℝ) / 2) / (n : ℝ) := by
      have h := algParams_p_pow_k_le hn ε τ δ (by linarith) hp1
      refine h.trans_eq ?_
      ring
    have hlem := sampling_conditional_of_bounds hn q axes hτ0 hp0 hp1 hq_ub hq_mass hk_le
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hlem
    exact hlem
  -- Step 2: Kaas–Buhrman median (`iid_count_ge_floor_ge_half`) gives `Pr[|Hit(W)| ≥ k] ≥ 1 / 2`
  let Hit : (Fin P.mClique → WeylIndex n) → Finset (Fin P.mClique) :=
    fun W => Finset.univ.filter fun i : Fin P.mClique => W i ∈ S
  have hhit_half : (1 : ℝ) / 2 ≤ ((iid q P.mClique).toOuterMeasure
      {W : Fin P.mClique → WeylIndex n | P.k ≤ #(Hit W)}).toReal := by
    have hmed := iid_count_ge_floor_ge_half q S P.mClique (by positivity : (0 : ℝ) ≤ τ ^ 4) hqS_ge
    have hk_fl : P.k ≤ ⌊(P.mClique : ℝ) * τ ^ 4⌋₊ :=
      algParams_k_le_floor_mClique_mul n ε p δ hτ0 hτ1
    have hsub : {W : Fin P.mClique → WeylIndex n | ⌊(P.mClique : ℝ) * τ ^ 4⌋₊ ≤ #(Hit W)} ⊆
        {W : Fin P.mClique → WeylIndex n | P.k ≤ #(Hit W)} :=
      fun _ hW => hk_fl.trans hW
    exact hmed.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub))
  -- Step 3: Fiberwise factorization over `A = Hit(W)` with `#A ≥ k`
  let goodK : Set (Fin P.k → WeylIndex n) :=
    {V | (n : ℝ) - P.t ≤ Real.logb 2 (#(localSpan (Finset.univ.image V)) : ℝ)}
  have hfiber : ∀ A : Finset (Fin P.mClique), P.k ≤ #A →
      ((iid Y P.k).toOuterMeasure goodK).toReal *
        (∑ W ∈ Finset.univ.filter (fun W => Hit W = A), ((iid q P.mClique) W).toReal) ≤
      ∑ W ∈ Finset.univ.filter (fun W => Hit W = A),
        if axes ∈ candidateGroupsFromBatch P W then ((iid q P.mClique) W).toReal else 0 := by
    intro A hAk
    obtain ⟨B, hBA, hBk⟩ := Finset.exists_subset_card_eq hAk
    have hcard_eq : Fintype.card (Fin P.k) = Fintype.card B := by
      rw [Fintype.card_fin, Fintype.card_coe, hBk]
    let eB : Fin P.k ≃ B := Fintype.equivOfCardEq hcard_eq
    let restrictB : (Fin P.mClique → WeylIndex n) → (Fin P.k → WeylIndex n) :=
      fun W r => W (eB r).1
    -- Whenever `Hit W = A` and `restrictB W ∈ goodK`, `axes ∈ candidateGroupsFromBatch P W`
    have himp : ∀ W ∈ Finset.univ.filter (fun W => Hit W = A),
        restrictB W ∈ goodK → axes ∈ candidateGroupsFromBatch P W := by
      intro W hW hgood
      have hHitA : Hit W = A := (Finset.mem_filter.mp hW).2
      have hBS : ∀ i ∈ B, W i ∈ S := fun i hi => by
        have hiA : i ∈ Hit W := hHitA.symm ▸ hBA hi
        exact (Finset.mem_filter.mp hiA).2
      have himg_eq : B.image W = Finset.univ.image (restrictB W) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, restrictB]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨eB.symm ⟨i, hi⟩, by simp⟩
        · rintro ⟨r, rfl⟩
          exact ⟨(eB r).1, (eB r).2, rfl⟩
      dsimp only [candidateGroupsFromBatch]
      refine Finset.mem_biUnion.mpr ⟨B, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBk⟩,
          fun i hi j hj => locallyCommutes_of_mem_stabProdGroupSet axes (hBS i hi) (hBS j hj), ?_⟩
        rw [himg_eq]
        exact hgood
      · rw [mem_extensionsOfLocalSpan_iff]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hBS i hi
    -- Lower bound the RHS by restricting to `restrictB W ∈ goodK`
    have hle_rhs :
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A),
          (if restrictB W ∈ goodK then ((iid q P.mClique) W).toReal else 0) ≤
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A),
          (if axes ∈ candidateGroupsFromBatch P W then ((iid q P.mClique) W).toReal else 0) := by
      refine Finset.sum_le_sum fun W hW => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (himp W hW h1) h2
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    refine le_trans ?_ hle_rhs
    -- Compute sums on `{W | Hit W = A}` by splitting `Fin P.mClique` into `B` and `Bᶜ`
    let splitEquiv : (Fin P.mClique → WeylIndex n) ≃
        ((Fin P.k → WeylIndex n) × ((Bᶜ : Finset (Fin P.mClique)) → WeylIndex n)) :=
      { toFun := fun W => (restrictB W, fun i => W i.1)
        invFun := fun p i =>
          if hi : i ∈ B then p.1 (eB.symm ⟨i, hi⟩)
          else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun W => by
          funext i
          by_cases hi : i ∈ B
          · simp [hi, restrictB]
          · simp [hi]
        right_inv := fun ⟨V, U⟩ => by
          refine Prod.ext (funext fun r => ?_) (funext fun i => ?_)
          · dsimp only [restrictB]
            simp [(eB r).2]
          · have hnot : i.1 ∉ B := Finset.mem_compl.mp i.2
            simp [hnot] }
    have hsplit_hit : ∀ (V : Fin P.k → WeylIndex n)
        (U : (Bᶜ : Finset (Fin P.mClique)) → WeylIndex n),
        Hit (splitEquiv.symm (V, U)) = A ↔
          (∀ r : Fin P.k, V r ∈ S) ∧
          (∀ i : (Bᶜ : Finset (Fin P.mClique)), U i ∈ S ↔ i.1 ∈ A) := by
      intro V U
      constructor
      · intro hEq
        refine ⟨fun r => ?_, fun i => ?_⟩
        · have hmem : (eB r).1 ∈ Hit (splitEquiv.symm (V, U)) := hEq ▸ hBA (eB r).2
          have hS := (Finset.mem_filter.mp hmem).2
          simpa [splitEquiv, (eB r).2] using hS
        · have hiff : i.1 ∈ Hit (splitEquiv.symm (V, U)) ↔ i.1 ∈ A := by rw [hEq]
          have hnot : i.1 ∉ B := Finset.mem_compl.mp i.2
          simpa [Hit, splitEquiv, hnot] using hiff
      · rintro ⟨hVS, hUS⟩
        ext i
        simp only [Hit, Finset.mem_filter, Finset.mem_univ, true_and, splitEquiv,
          Equiv.coe_fn_symm_mk]
        split_ifs with hi
        · exact ⟨fun _ => hBA hi, fun _ => hVS _⟩
        · exact hUS ⟨i, Finset.mem_compl.mpr hi⟩
    have hsplit_prob : ∀ (V : Fin P.k → WeylIndex n)
        (U : (Bᶜ : Finset (Fin P.mClique)) → WeylIndex n),
        ((iid q P.mClique) (splitEquiv.symm (V, U))).toReal =
          (∏ r : Fin P.k, (q (V r)).toReal) *
          (∏ i : (Bᶜ : Finset (Fin P.mClique)), (q (U i)).toReal) := fun V U => by
      rw [iid_apply, ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl B]
      congr 1
      · refine Finset.prod_bij (fun i hi => eB.symm ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _)
          ?_ ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ hEq
          exact congrArg Subtype.val (eB.symm.injective hEq)
        · intro r _
          exact ⟨(eB r).1, (eB r).2, by simp⟩
        · intro i hi
          simp [splitEquiv, hi]
      · rw [← Finset.prod_coe_sort Bᶜ]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hnot : i.1 ∉ B := Finset.mem_compl.mp i.2
        simp [splitEquiv, hnot]
    let tailSum : ℝ :=
      ∑ U : (Bᶜ : Finset (Fin P.mClique)) → WeylIndex n,
        if ∀ i : (Bᶜ : Finset (Fin P.mClique)), U i ∈ S ↔ i.1 ∈ A then
          ∏ i : (Bᶜ : Finset (Fin P.mClique)), (q (U i)).toReal
        else 0
    have hfiber_gen : ∀ (pred : (Fin P.k → WeylIndex n) → Prop) [DecidablePred pred],
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A),
          (if pred (restrictB W) then ((iid q P.mClique) W).toReal else 0) =
        (∑ V : Fin P.k → WeylIndex n,
          if pred V ∧ ∀ r : Fin P.k, V r ∈ S then ∏ r : Fin P.k, (q (V r)).toReal else 0) *
          tailSum := by
      intro pred _
      dsimp only [tailSum]
      rw [Finset.sum_filter]
      rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun U _ => ?_
      have hrb : restrictB (splitEquiv.symm (V, U)) = V :=
        congrArg Prod.fst (splitEquiv.apply_symm_apply (V, U))
      rw [hrb, hsplit_prob V U]
      by_cases hhit : Hit (splitEquiv.symm (V, U)) = A
      · have ⟨hVS, hUS⟩ := (hsplit_hit V U).mp hhit
        by_cases hpV : pred V <;> simp [hhit, hpV, hVS, hUS]
      · simp only [hhit, ↓reduceIte]
        by_cases hVS : ∀ r, V r ∈ S
        · have hnotUS : ¬∀ i : (Bᶜ : Finset (Fin P.mClique)), U i ∈ S ↔ i.1 ∈ A :=
            fun hUS => hhit ((hsplit_hit V U).mpr ⟨hVS, hUS⟩)
          simp only [hnotUS, ↓reduceIte, mul_zero]
        · simp only [hVS, and_false, ↓reduceIte, zero_mul]
    have hV_scale : ∀ (pred : (Fin P.k → WeylIndex n) → Prop) [DecidablePred pred],
        (∑ V : Fin P.k → WeylIndex n,
          if pred V ∧ ∀ r : Fin P.k, V r ∈ S then ∏ r : Fin P.k, (q (V r)).toReal else 0) =
        qS ^ P.k * (∑ V : Fin P.k → WeylIndex n,
          if pred V then ((iid Y P.k) V).toReal else 0) := by
      intro pred _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hYV : qS ^ P.k * ((iid Y P.k) V).toReal =
          if ∀ r : Fin P.k, V r ∈ S then ∏ r : Fin P.k, (q (V r)).toReal else 0 := by
        rw [iid_apply, ENNReal.toReal_prod]
        have hY_term : ∀ r : Fin P.k, (Y (V r)).toReal =
            if V r ∈ S then (q (V r)).toReal / qS else 0 := fun r => by
          rw [show Y = q.filter (S : Set (WeylIndex n)) hsupp from rfl, filter_apply_toReal]
          by_cases hr : V r ∈ S <;> simp [hr, qS]
        simp_rw [hY_term]
        split_ifs with hVS
        · have hprod : ∏ r : Fin P.k, (if V r ∈ S then (q (V r)).toReal / qS else 0) =
              (∏ r : Fin P.k, (q (V r)).toReal) / qS ^ P.k := by
            calc ∏ r : Fin P.k, (if V r ∈ S then (q (V r)).toReal / qS else 0)
                = ∏ r : Fin P.k, (q (V r)).toReal / qS :=
                  Finset.prod_congr rfl fun r _ => by simp only [hVS r, ↓reduceIte]
              _ = (∏ r : Fin P.k, (q (V r)).toReal) / qS ^ P.k := by
                  rw [Finset.prod_div_distrib, Finset.prod_const,
                    Finset.card_univ, Fintype.card_fin]
          rw [hprod, mul_div_cancel₀ _ (pow_ne_zero P.k hqS_pos.ne')]
        · push Not at hVS
          obtain ⟨r, hr⟩ := hVS
          rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), mul_zero]
      by_cases hpV : pred V
      · simp only [hpV, ↓reduceIte, true_and]
        rw [hYV]
      · simp only [hpV, false_and, ↓reduceIte, mul_zero]
    have hLHS_eq :
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A), ((iid q P.mClique) W).toReal =
        qS ^ P.k * tailSum := by
      have h := hfiber_gen (fun _ => True)
      simp only [↓reduceIte] at h
      rw [h, hV_scale (fun _ => True)]
      simp only [↓reduceIte, sum_toReal, mul_one]
    have hRHS_eq :
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A),
          (if restrictB W ∈ goodK then ((iid q P.mClique) W).toReal else 0) =
        ((iid Y P.k).toOuterMeasure goodK).toReal * (qS ^ P.k * tailSum) := by
      rw [hfiber_gen (fun V => V ∈ goodK), hV_scale (fun V => V ∈ goodK),
        toOuterMeasure_apply_toReal, mul_assoc, mul_left_comm]
    rw [hLHS_eq, hRHS_eq]
  -- Step 4: Sum over all `A` with `#A ≥ k`
  rw [toOuterMeasure_apply_toReal]
  have hpart_ge :
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin P.mClique))).filter (fun A => P.k ≤ #A),
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A),
          (if axes ∈ candidateGroupsFromBatch P W then ((iid q P.mClique) W).toReal else 0) ≤
      ∑ W : Fin P.mClique → WeylIndex n,
        if W ∈ {W | axes ∈ candidateGroupsFromBatch P W} then
          ((iid q P.mClique) W).toReal else 0 := by
    rw [← Finset.sum_biUnion]
    · have hsub :
          ((Finset.univ : Finset (Finset (Fin P.mClique))).filter (fun A => P.k ≤ #A)).biUnion
            (fun A => Finset.univ.filter (fun W => Hit W = A)) ⊆ Finset.univ :=
        Finset.subset_univ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl).trans_eq ?_
      refine Finset.sum_congr rfl fun W _ => by
        by_cases hW : axes ∈ candidateGroupsFromBatch P W <;> simp [hW]
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro W h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hhit_part :
      ((iid q P.mClique).toOuterMeasure
        {W : Fin P.mClique → WeylIndex n | P.k ≤ #(Hit W)}).toReal =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin P.mClique))).filter (fun A => P.k ≤ #A),
        ∑ W ∈ Finset.univ.filter (fun W => Hit W = A), ((iid q P.mClique) W).toReal := by
    have hbi_eq :
        ((Finset.univ : Finset (Finset (Fin P.mClique))).filter (fun A => P.k ≤ #A)).biUnion
          (fun A => Finset.univ.filter (fun W => Hit W = A)) =
        Finset.univ.filter (fun W => P.k ≤ #(Hit W)) := by
      ext W
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨A, hA, hEq⟩ => hEq ▸ hA, fun h => ⟨Hit W, h, rfl⟩⟩
    rw [toOuterMeasure_apply_toReal, ← Finset.sum_biUnion, hbi_eq, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun W _ => by
        by_cases hW : P.k ≤ #(Hit W) <;> simp [hW]
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro W h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hstep :
      ((iid Y P.k).toOuterMeasure goodK).toReal *
        ((iid q P.mClique).toOuterMeasure
          {W : Fin P.mClique → WeylIndex n | P.k ≤ #(Hit W)}).toReal ≤
      ∑ W : Fin P.mClique → WeylIndex n,
        if W ∈ {W | axes ∈ candidateGroupsFromBatch P W} then
          ((iid q P.mClique) W).toReal else 0 := by
    rw [hhit_part, Finset.mul_sum]
    exact (Finset.sum_le_sum fun A hA => hfiber A (Finset.mem_filter.mp hA).2).trans hpart_ge
  have hprod : (1 : ℝ) / 4 ≤
      ((iid Y P.k).toOuterMeasure goodK).toReal *
        ((iid q P.mClique).toOuterMeasure
          {W : Fin P.mClique → WeylIndex n | P.k ≤ #(Hit W)}).toReal := by
    have h1 := mul_le_mul hcond_half hhit_half (by norm_num) ENNReal.toReal_nonneg
    linarith
  refine (hprod.trans hstep).trans_eq ?_
  refine Finset.sum_congr rfl fun W _ => by
    by_cases hW : axes ∈ candidateGroupsFromBatch P W <;> simp [hW]

/-- **Lemma 3.4 (mixed states, Appendix A.3)**. -/
theorem inner_succeeds_quarter_mixed {n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (axes : StabProdGroup n) (signs : Fin n → Bool)
    {ε τ p δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    (hfid : τ ≤ ((pureState (stabProdState axes signs) * ρ).trace).re) :
    let P := algParams n ε τ p δ
    (1 : ℝ) / 4 ≤ ((iid (bellDiffDistMixed ρ hρ) P.mClique).toOuterMeasure
      {W : Fin P.mClique → WeylIndex n | axes ∈ candidateGroupsFromBatch P W}).toReal := by
  have hSeq : unsignedStabGroup (stabProdState axes signs) = stabProdGroupSet axes :=
    unsignedStabGroup_stabProdState axes signs
  have hmass : τ ^ 4 ≤ ∑ x ∈ stabProdGroupSet axes, (bellDiffDistMixed ρ hρ x).toReal :=
    (pow_le_pow_left₀ hτ0.le hfid 4).trans
      (hSeq ▸ sum_bellDiffDistMixed_stab_ge hρ (isStabilizerState_stabProdState axes signs))
  exact inner_succeeds_quarter_of_bounds hn (bellDiffDistMixed ρ hρ) axes hτ0 hτ1 hp0 hp1
    (fun x => (bellDiffDistMixed_le_purity_div hρ x).1.trans
      (bellDiffDistMixed_le_purity_div hρ x).2)
    hmass

/-- **Lemma 3.4 (pure states, `lem:inner_succeeds_1/4`, `main.tex:734-745`)**. -/
theorem inner_succeeds_quarter {n : ℕ} (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℂ (Fin n → Bool)} (hψ : ‖ψ‖ = 1)
    (axes : StabProdGroup n) (signs : Fin n → Bool)
    {ε τ p δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    (hfid : τ ≤ ‖inner ℂ (stabProdState axes signs) ψ‖ ^ 2) :
    let P := algParams n ε τ p δ
    (1 : ℝ) / 4 ≤ ((iid (bellDiffDistPure ψ hψ) P.mClique).toOuterMeasure
      {W : Fin P.mClique → WeylIndex n | axes ∈ candidateGroupsFromBatch P W}).toReal := by
  rw [← bellDiffDistMixed_pureState ψ hψ]
  exact inner_succeeds_quarter_mixed hn (isDensityMatrix_pureState hψ) axes signs hτ0 hτ1 hp0 hp1
    (by rwa [trace_pureState_mul_pureState_re])

/-! ### Full Algorithm 1 (`stabilizerProductAlg`) and Theorem 3.5 / Corollary A.4 -/

/-- Default stabilizer product state `|0^n⟩` returned only in the negligible event that no
candidate stabilizer product group passes the dimension threshold. -/
def defaultStabProdDesc (n : ℕ) : StabProdDesc n :=
  (fun _ => .Z, fun _ => false)

/-- Given a finite collection `G` of candidate stabilizer product groups and `mEst` `S`-basis
measurement outcomes `shots g` for each `g ∈ G`, return the stabilizer product state `(axes, s)`
with `axes ∈ G` maximizing the empirical frequency `ô_{(axes, s)}` (Lines 602–614). -/
noncomputable def pickBestCandidate {n : ℕ} (G : Finset (StabProdGroup n)) (mEst : ℕ)
    (shots : (g : G) → Fin mEst → (Fin n → Bool)) : StabProdDesc n := by
  classical
  by_cases hG : G.Nonempty
  · let cand : Finset (StabProdDesc n) := G.product (Finset.univ : Finset (Fin n → Bool))
    have hcand : cand.Nonempty := hG.product Finset.univ_nonempty
    let score : StabProdDesc n → ℝ := fun d =>
      if h : d.1 ∈ G then empiricalProb (shots ⟨d.1, h⟩) d.2 else -1
    exact (Finset.exists_max_image cand score hcand).choose
  · exact defaultStabProdDesc n

private lemma pickBestCandidate_mem_and_ge {n : ℕ} (G : Finset (StabProdGroup n)) (mEst : ℕ)
    (shots : (g : G) → Fin mEst → (Fin n → Bool))
    {axes : StabProdGroup n} (haxes : axes ∈ G) (signs : Fin n → Bool) :
    let d := pickBestCandidate G mEst shots
    ∃ hd : d.1 ∈ G,
      empiricalProb (shots ⟨axes, haxes⟩) signs ≤ empiricalProb (shots ⟨d.1, hd⟩) d.2 := by
  classical
  have hG : G.Nonempty := ⟨axes, haxes⟩
  let cand : Finset (StabProdDesc n) := G.product (Finset.univ : Finset (Fin n → Bool))
  have hcand : cand.Nonempty := hG.product Finset.univ_nonempty
  let score : StabProdDesc n → ℝ := fun d =>
    if h : d.1 ∈ G then empiricalProb (shots ⟨d.1, h⟩) d.2 else -1
  have hspec := (Finset.exists_max_image cand score hcand).choose_spec
  have hd_eq : pickBestCandidate G mEst shots =
      (Finset.exists_max_image cand score hcand).choose := by
    simp only [pickBestCandidate, hG, ↓reduceDIte]
  have hd_mem : (pickBestCandidate G mEst shots).1 ∈ G := by
    rw [hd_eq]
    exact (Finset.mem_product.mp hspec.1).1
  refine ⟨hd_mem, ?_⟩
  have hmax := hspec.2 (axes, signs) (Finset.mem_product.mpr ⟨haxes, Finset.mem_univ signs⟩)
  rw [← hd_eq] at hmax
  simpa only [score, haxes, hd_mem, ↓reduceDIte] using hmax

/-- **Algorithm 1 (`Stabilizer Product State Approximation`, `main.tex:563-616`)**:
Draws `m_outer` independent batches of `m_clique` Bell difference samples (`4` copies of `ρ` each),
collects all candidate stabilizer product groups `G = allCandidateGroups P Ws`, measures `m_est`
copies of `ρ` in the `g`-basis for each `g ∈ G`, and returns the stabilizer product state
maximizing the empirical measurement probability `ô_φ`. -/
noncomputable def stabilizerProductAlg (n : ℕ) (P : AlgParams)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) :
    PMF (StabProdDesc n) :=
  (iid (iid (bellDiffDistMixed ρ hρ) P.mClique) P.mOuter).bind fun Ws =>
    let G := allCandidateGroups P Ws
    (pi fun g : G => iid ((stabProdBasisPOVM g.1).measureDensity ρ hρ) P.mEst).map
      fun shots => pickBestCandidate G P.mEst shots

/-- Helper: event probability under `PMF.bind` on a finite domain. -/
private lemma toOuterMeasure_bind_toReal {α β : Type*} [Fintype α] [Finite β]
    (μ : PMF α) (K : α → PMF β) (E : Set β) :
    ((μ.bind K).toOuterMeasure E).toReal =
      ∑ a : α, (μ a).toReal * ((K a).toOuterMeasure E).toReal := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_apply_toReal]
  have hbind : ∀ b : β, ((μ.bind K) b).toReal = ∑ a : α, (μ a).toReal * (K a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  have hrew : ∀ b : β,
      (if b ∈ E then ((μ.bind K) b).toReal else 0) =
      ∑ a : α, (μ a).toReal * (if b ∈ E then (K a b).toReal else 0) := fun b => by
    rw [hbind b]
    split_ifs
    · rfl
    · simp
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, toOuterMeasure_apply_toReal]

/-- **Corollary A.4 (Mixed-state correctness of Algorithm 1, `main.tex:1029-1031`)**:
For any `n ≥ 1`, `0 < ε ≤ τ < 1`, `1/2 < p < 1`, `0 < δ < 1`, and any `n`-qubit mixed state `ρ`
promised to satisfy `stabProdFidelity ρ ≥ τ`, Algorithm 1 outputs a stabilizer product state `|φ⟩`
with `⟨φ|ρ|φ⟩ ≥ stabProdFidelity ρ - ε` with probability at least `1 - δ`. -/
theorem alg_correctness_mixed {n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {ε τ p δ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hprom : τ ≤ stabProdFidelity ρ) :
    let P := algParams n ε τ p δ
    1 - δ ≤ ((stabilizerProductAlg n P ρ hρ).toOuterMeasure
      {d : StabProdDesc n |
        stabProdFidelity ρ - ε ≤ ((pureState (stabProdState d.1 d.2) * ρ).trace).re}).toReal := by
  classical
  intro P
  have hτ0 : 0 < τ := lt_of_lt_of_le hε hετ
  have ht_pos : 0 < P.t := algParams_t_pos n ε δ hτ0 hτ1 hp0
  have hmEst_pos : 0 < P.mEst := algParams_mEst_pos n ε τ p δ
  -- Optimal stabilizer product state `d* = (axes*, signs*)` attaining `stabProdFidelity ρ`
  obtain ⟨dstar, hdstar⟩ := exists_stabProdDesc_eq_stabProdFidelity ρ
  let axesStar : StabProdGroup n := dstar.1
  let signsStar : Fin n → Bool := dstar.2
  have hfid_star : τ ≤ ((pureState (stabProdState axesStar signsStar) * ρ).trace).re :=
    hdstar.symm ▸ hprom
  -- Step 1: Outer loop finds `axesStar ∈ allCandidateGroups P Ws` with probability ≥ 1 - δ / 2
  let μOuter : PMF (Fin P.mOuter → Fin P.mClique → WeylIndex n) :=
    iid (iid (bellDiffDistMixed ρ hρ) P.mClique) P.mOuter
  let foundEv : Set (Fin P.mOuter → Fin P.mClique → WeylIndex n) :=
    {Ws | axesStar ∈ allCandidateGroups P Ws}
  have hfound_ge : 1 - δ / 2 ≤ (μOuter.toOuterMeasure foundEv).toReal := by
    let batchPMF : PMF (Fin P.mClique → WeylIndex n) := iid (bellDiffDistMixed ρ hρ) P.mClique
    let missBatch : Set (Fin P.mClique → WeylIndex n) :=
      {W | axesStar ∉ candidateGroupsFromBatch P W}
    have hhit_ge : (1 : ℝ) / 4 ≤
        (batchPMF.toOuterMeasure {W | axesStar ∈ candidateGroupsFromBatch P W}).toReal :=
      inner_succeeds_quarter_mixed hn hρ axesStar signsStar hτ0 hτ1 hp0 hp1 hfid_star
    have hmiss_le : (batchPMF.toOuterMeasure missBatch).toReal ≤ 3 / 4 := by
      have hadd : (batchPMF.toOuterMeasure {W | axesStar ∈ candidateGroupsFromBatch P W}).toReal +
          (batchPMF.toOuterMeasure missBatch).toReal = 1 := by
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib,
          ← sum_toReal batchPMF]
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hW : axesStar ∈ candidateGroupsFromBatch P W <;> simp [missBatch, hW]
      linarith
    have hmiss_all : (μOuter.toOuterMeasure foundEvᶜ).toReal =
        (batchPMF.toOuterMeasure missBatch).toReal ^ P.mOuter := by
      rw [toOuterMeasure_apply_toReal]
      trans (∑ Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n,
          ∏ r : Fin P.mOuter,
            if axesStar ∉ candidateGroupsFromBatch P (Ws r) then
              (batchPMF (Ws r)).toReal else 0)
      · refine Finset.sum_congr rfl fun Ws _ => ?_
        have hiff : Ws ∈ foundEvᶜ ↔
            ∀ r : Fin P.mOuter, axesStar ∉ candidateGroupsFromBatch P (Ws r) := by
          simp [foundEv, allCandidateGroups]
        split_ifs with hWs
        · rw [show μOuter = iid batchPMF P.mOuter from rfl, iid_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun r _ => by simp [hiff.mp hWs r]
        · have hex : ∃ r : Fin P.mOuter, axesStar ∈ candidateGroupsFromBatch P (Ws r) := by
            by_contra hall; push Not at hall; exact hWs (hiff.mpr hall)
          obtain ⟨r, hr⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm
      rw [← Fintype.prod_sum (fun (_ : Fin P.mOuter) (W : Fin P.mClique → WeylIndex n) =>
        if axesStar ∉ candidateGroupsFromBatch P W then (batchPMF W).toReal else 0)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, toOuterMeasure_apply_toReal]
      congr 1
      refine Finset.sum_congr rfl fun W _ => by
        by_cases hW : axesStar ∉ candidateGroupsFromBatch P W <;> simp [missBatch, hW]
    have hmiss_all_le : (μOuter.toOuterMeasure foundEvᶜ).toReal ≤ δ / 2 := by
      rw [hmiss_all]
      exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hmiss_le P.mOuter).trans
        (algParams_three_quarters_pow_le n ε τ p hδ0)
    have hadd : (μOuter.toOuterMeasure foundEv).toReal +
        (μOuter.toOuterMeasure foundEvᶜ).toReal = 1 := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib,
        ← sum_toReal μOuter]
      refine Finset.sum_congr rfl fun Ws _ => ?_
      by_cases hWs : Ws ∈ foundEv <;> simp [hWs]
    linarith
  -- Step 2: Conditioned on `Ws ∈ foundEv`, estimation succeeds with probability ≥ 1 - δ / 2
  let maxGroups : ℕ := P.mOuter * Nat.choose P.mClique P.k * 3 ^ ⌊P.t⌋₊
  have hmaxG_pos : 0 < maxGroups := by
    have h1 : 0 < P.mOuter := algParams_mOuter_pos n ε τ p δ
    have h2 : 0 < Nat.choose P.mClique P.k :=
      Nat.choose_pos (algParams_k_le_mClique n ε p δ hτ0 hτ1)
    have h3 : 0 < 3 ^ ⌊P.t⌋₊ := by positivity
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  let δSingle : ℝ := δ / (2 * (maxGroups : ℝ))
  have hδSingle_pos : 0 < δSingle := by positivity
  have hmEst_ge : 2 * Real.log (2 / δSingle) / (ε / 2) ^ 2 ≤ (P.mEst : ℝ) := by
    have h3le : ((3 : ℝ) ^ ⌊P.t⌋₊) ≤ (3 : ℝ) ^ P.t := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht_pos.le)
    have harg_le : 2 / δSingle ≤
        4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ := by
      have hEq : 2 / δSingle = 4 * (maxGroups : ℝ) / δ := by
        dsimp only [δSingle]; field_simp [hδ0.ne']; ring
      rw [hEq]
      have hmg : 4 * (maxGroups : ℝ) =
          4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ ⌊P.t⌋₊ := by
        dsimp only [maxGroups]; push_cast; ring
      rw [hmg]
      gcongr
    have hlog_le : Real.log (2 / δSingle) ≤
        Real.log (4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ) :=
      Real.log_le_log (by positivity) harg_le
    have hlhs : 2 * Real.log (2 / δSingle) / (ε / 2) ^ 2 =
        8 * Real.log (2 / δSingle) / ε ^ 2 := by
      field_simp [hε.ne']; ring
    rw [hlhs]
    have h1 : 8 * Real.log (2 / δSingle) / ε ^ 2 ≤
        8 * Real.log (4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ) /
          ε ^ 2 := by gcongr
    exact h1.trans (algParams_mEst_ge n ε τ p δ)
  let goodOut : Set (StabProdDesc n) :=
    {d | stabProdFidelity ρ - ε ≤ ((pureState (stabProdState d.1 d.2) * ρ).trace).re}
  have hcond_est : ∀ Ws ∈ foundEv,
      1 - δ / 2 ≤
        (((pi fun g : allCandidateGroups P Ws =>
            iid ((stabProdBasisPOVM g.1).measureDensity ρ hρ) P.mEst).map
          fun shots => pickBestCandidate (allCandidateGroups P Ws) P.mEst shots).toOuterMeasure
          goodOut).toReal := by
    intro Ws hWs
    let G := allCandidateGroups P Ws
    let shotsPMF := pi fun g : G => iid ((stabProdBasisPOVM g.1).measureDensity ρ hρ) P.mEst
    let badShot : (g : G) → Set ((g : G) → Fin P.mEst → (Fin n → Bool)) := fun g =>
      {shots | ε / 2 < linftyDist (empiricalPMF hmEst_pos (shots g))
        ((stabProdBasisPOVM g.1).measureDensity ρ hρ)}
    have hgood_of_not_bad :
        ∀ shots : (g : G) → Fin P.mEst → (Fin n → Bool),
          (∀ g : G, shots ∉ badShot g) → pickBestCandidate G P.mEst shots ∈ goodOut := by
      intro shots hok
      obtain ⟨hdG, hge_emp⟩ := pickBestCandidate_mem_and_ge G P.mEst shots hWs signsStar
      set d := pickBestCandidate G P.mEst shots
      have hle_d : linftyDist (empiricalPMF hmEst_pos (shots ⟨d.1, hdG⟩))
          ((stabProdBasisPOVM d.1).measureDensity ρ hρ) ≤ ε / 2 :=
        not_lt.mp (hok ⟨d.1, hdG⟩)
      have hle_star : linftyDist (empiricalPMF hmEst_pos (shots ⟨axesStar, hWs⟩))
          ((stabProdBasisPOVM axesStar).measureDensity ρ hρ) ≤ ε / 2 :=
        not_lt.mp (hok ⟨axesStar, hWs⟩)
      have herr_d := (abs_sub_le_linftyDist _ _ d.2).trans hle_d
      have herr_star := (abs_sub_le_linftyDist _ _ signsStar).trans hle_star
      rw [empiricalPMF_apply_toReal, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal ((stabProdBasisPOVM d.1).densityProb_nonneg hρ.posSemidef d.2),
        stabProdBasisPOVM_densityProb] at herr_d
      rw [empiricalPMF_apply_toReal, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal
          ((stabProdBasisPOVM axesStar).densityProb_nonneg hρ.posSemidef signsStar),
        stabProdBasisPOVM_densityProb, hdstar] at herr_star
      have h1 := (abs_le.mp herr_d).2
      have h2 := (abs_le.mp herr_star).1
      simp only [goodOut, Set.mem_ofPred_eq]
      linarith
    -- Map preimage bound
    have hmap_ge : (shotsPMF.toOuterMeasure (⋂ g : G, (badShot g)ᶜ)).toReal ≤
        ((shotsPMF.map fun shots => pickBestCandidate G P.mEst shots).toOuterMeasure
          goodOut).toReal := by
      have hsub : (⋂ g : G, (badShot g)ᶜ) ⊆
          (fun shots => pickBestCandidate G P.mEst shots) ⁻¹' goodOut := by
        intro shots hshots
        simp only [Set.mem_iInter, Set.mem_compl_iff] at hshots
        exact hgood_of_not_bad shots hshots
      have hpre : (shotsPMF.map fun shots => pickBestCandidate G P.mEst shots).toOuterMeasure
            goodOut =
          shotsPMF.toOuterMeasure
            ((fun shots => pickBestCandidate G P.mEst shots) ⁻¹' goodOut) := by
        rw [PMF.toOuterMeasure_map_apply]
      rw [hpre]
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    refine le_trans ?_ hmap_ge
    -- Bound probability of `⋃ g : G, badShot g` by `δ / 2` via Lemma 2.3 + union bound
    have hbad_each : ∀ g : G, (shotsPMF.toOuterMeasure (badShot g)).toReal ≤ δSingle := fun g => by
      have hpre : badShot g =
          (fun shots : (g : G) → Fin P.mEst → (Fin n → Bool) => shots g) ⁻¹'
            {ω : Fin P.mEst → (Fin n → Bool) | ε / 2 < linftyDist (empiricalPMF hmEst_pos ω)
              ((stabProdBasisPOVM g.1).measureDensity ρ hρ)} := rfl
      have hmap : shotsPMF.toOuterMeasure (badShot g) =
          (shotsPMF.map (fun shots => shots g)).toOuterMeasure
            {ω : Fin P.mEst → (Fin n → Bool) | ε / 2 < linftyDist (empiricalPMF hmEst_pos ω)
              ((stabProdBasisPOVM g.1).measureDensity ρ hρ)} := by
        rw [PMF.toOuterMeasure_map_apply, hpre]
      rw [hmap, pi_map_eval]
      exact infinity_estimation_fintype hmEst_pos
        ((stabProdBasisPOVM g.1).measureDensity ρ hρ) (half_pos hε) hδSingle_pos hmEst_ge
    have hunion : (shotsPMF.toOuterMeasure (⋃ g : G, badShot g)).toReal ≤ δ / 2 := by
      have hmu : shotsPMF.toOuterMeasure (⋃ g : G, badShot g) ≤
          ∑ g : G, shotsPMF.toOuterMeasure (badShot g) := by
        have hbi : (⋃ g : G, badShot g) = ⋃ g ∈ (Finset.univ : Finset G), badShot g := by
          ext s; simp
        rw [hbi]
        exact MeasureTheory.measure_biUnion_finset_le _ _
      have h1 : (shotsPMF.toOuterMeasure (⋃ g : G, badShot g)).toReal ≤
          ∑ g : G, (shotsPMF.toOuterMeasure (badShot g)).toReal := by
        rw [← ENNReal.toReal_sum (fun g _ => toOuterMeasure_ne_top _ _)]
        exact ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun g _ => toOuterMeasure_ne_top _ _) hmu
      have h2 : ∑ g : G, (shotsPMF.toOuterMeasure (badShot g)).toReal ≤ (#G : ℝ) * δSingle := by
        calc ∑ g : G, (shotsPMF.toOuterMeasure (badShot g)).toReal
            ≤ ∑ _g : G, δSingle := Finset.sum_le_sum fun g _ => hbad_each g
          _ = (#G : ℝ) * δSingle := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h3 : (#G : ℝ) * δSingle ≤ δ / 2 := by
        have hG_le : (#G : ℝ) ≤ (maxGroups : ℝ) := by
          exact_mod_cast card_allCandidateGroups_le P Ws
        calc (#G : ℝ) * δSingle
            ≤ (maxGroups : ℝ) * δSingle := mul_le_mul_of_nonneg_right hG_le hδSingle_pos.le
          _ = δ / 2 := by dsimp only [δSingle]; field_simp [show (maxGroups : ℝ) ≠ 0 by positivity]
      exact (h1.trans h2).trans h3
    have hcompl_eq : (⋂ g : G, (badShot g)ᶜ) = (⋃ g : G, badShot g)ᶜ := by
      ext s; simp
    have hadd : (shotsPMF.toOuterMeasure (⋂ g : G, (badShot g)ᶜ)).toReal +
        (shotsPMF.toOuterMeasure (⋃ g : G, badShot g)).toReal = 1 := by
      rw [hcompl_eq, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib, ← sum_toReal shotsPMF]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ ⋃ g : G, badShot g
      · simp only [Set.mem_compl_iff, hs, not_true_eq_false, ↓reduceIte, zero_add]
      · simp only [Set.mem_compl_iff, hs, not_false_eq_true, ↓reduceIte, add_zero]
    linarith
  -- Step 3: Combine outer discovery (≥ 1 - δ / 2) and inner estimation (≥ 1 - δ / 2)
  dsimp only [stabilizerProductAlg]
  rw [toOuterMeasure_bind_toReal]
  have hge_sum :
      ∑ Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n,
        (if Ws ∈ foundEv then (μOuter Ws).toReal * (1 - δ / 2) else 0) ≤
      ∑ Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n,
        (μOuter Ws).toReal *
          (((pi fun g : allCandidateGroups P Ws =>
              iid ((stabProdBasisPOVM g.1).measureDensity ρ hρ) P.mEst).map
            fun shots => pickBestCandidate (allCandidateGroups P Ws) P.mEst shots).toOuterMeasure
            goodOut).toReal := by
    refine Finset.sum_le_sum fun Ws _ => ?_
    split_ifs with hWs
    · exact mul_le_mul_of_nonneg_left (hcond_est Ws hWs) ENNReal.toReal_nonneg
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hlhs_eq :
      ∑ Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n,
        (if Ws ∈ foundEv then (μOuter Ws).toReal * (1 - δ / 2) else 0) =
      (μOuter.toOuterMeasure foundEv).toReal * (1 - δ / 2) := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Ws _ => ?_
    split_ifs <;> ring
  have hquad : 1 - δ ≤ (μOuter.toOuterMeasure foundEv).toReal * (1 - δ / 2) := by
    have h1 : (1 - δ / 2) * (1 - δ / 2) ≤ (μOuter.toOuterMeasure foundEv).toReal * (1 - δ / 2) :=
      mul_le_mul_of_nonneg_right hfound_ge (by linarith)
    nlinarith [sq_nonneg δ]
  exact hquad.trans (hlhs_eq.symm.trans_le hge_sum)

/-- **Theorem 3.5 (`thm:alg-correctness`, `main.tex:749-752`)**:
Pure-state correctness of Algorithm 1 under promise `stabProdFidelityPure ψ ≥ τ`. -/
theorem alg_correctness_pure {n : ℕ} (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℂ (Fin n → Bool)} (hψ : ‖ψ‖ = 1)
    {ε τ p δ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hprom : τ ≤ stabProdFidelityPure ψ) :
    let P := algParams n ε τ p δ
    1 - δ ≤ ((stabilizerProductAlg n P (pureState ψ) (isDensityMatrix_pureState hψ)).toOuterMeasure
      {d : StabProdDesc n |
        stabProdFidelityPure ψ - ε ≤ ‖inner ℂ (stabProdState d.1 d.2) ψ‖ ^ 2}).toReal := by
  have h := alg_correctness_mixed hn (isDensityMatrix_pureState hψ) hε hετ hτ1 hp0 hp1 hδ0 hδ1
    (by rwa [stabProdFidelity_pureState])
  simpa only [stabProdFidelity_pureState, trace_pureState_mul_pureState_re] using h

/-- **Unpromised proper agnostic tomography** (`main.tex:327`):
Setting `τ = ε`, Algorithm 1 satisfies `IsProperAgnosticTomography` for `StabProd_n` on ALL
mixed states `ρ` without any fidelity promise. -/
theorem isProperAgnosticTomography_stabilizerProductAlg {n : ℕ} (hn : 1 ≤ n)
    {ε p δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsProperAgnosticTomography (stabProdStateSet n)
      (fun d : StabProdDesc n => stabProdState d.1 d.2) ε δ
      (stabilizerProductAlg n (algParams n ε ε p δ)) := by
  refine ⟨fun ρ hρ => ?_, fun _ _ d _ => ⟨d, rfl⟩⟩
  have hnorm : ∀ d : StabProdDesc n, ‖stabProdState d.1 d.2‖ = 1 :=
    fun d => norm_stabProdState d.1 d.2
  simp_rw [hnorm, true_and]
  rw [sSup_stabProdStateSet_eq_stabProdFidelity]
  by_cases hprom : ε ≤ stabProdFidelity ρ
  · exact alg_correctness_mixed hn hρ hε0 le_rfl hε1 hp0 hp1 hδ0 hδ1 hprom
  · push Not at hprom
    have huniv :
        {d : StabProdDesc n |
          stabProdFidelity ρ - ε ≤ ((pureState (stabProdState d.1 d.2) * ρ).trace).re} =
        Set.univ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hnn : 0 ≤ ((pureState (stabProdState d.1 d.2) * ρ).trace).re :=
        (Complex.nonneg_iff.mp
          (Matrix.PosSemidef.trace_mul_nonneg (posSemidef_pureState _) hρ.posSemidef)).1
      linarith
    rw [huniv, toOuterMeasure_apply_toReal]
    simp only [Set.mem_univ, ↓reduceIte, sum_toReal]
    linarith

end Papers.arxiv_2404_03813

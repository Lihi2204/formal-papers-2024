module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.RegimesAndRates

/-!
# Section 4: Auxiliary Lemmas for Poisson Processes with Uniform Catastrophes

This module formalizes Section 4 (*Auxiliary results*) of Logachov, Logachova, and Yambartsev
(`arXiv:2411.19255`, `cimart.tex:763-948`), together with the companion upper-tail Poisson Chernoff
bound and finite-tuple cardinality bound used in Section 3 (`cimart.tex:379-386, 457-460,
545-553`).

## Main definitions and results

- `lemma_5_4_poisson_lower_tail`, `lemma_5_4_poisson_lower_tail_ennreal`: Lemma 4.1 (`\label{l5.4}`,
  `cimart.tex:767-785`), exponential lower-tail Chernoff bound for a Poisson random variable.
- `poisson_upper_tail_le_exp`, `poisson_upper_tail_le_exp_ennreal`: exponential upper-tail Chernoff
  bound for a Poisson random variable (`cimart.tex:379-386, 627-636, 717-730`).
- `sum_Icc_exp_neg_le_one`, `catastropheTupleSet`, `card_catastropheTupleSet_le_exp`,
  `card_catastropheTupleSet_mul_pow_le`, `lemma_5_2_uniform_catastrophe_sum_le`: Lemma 4.2
  (`\label{l5.2}`, `cimart.tex:457-460, 545-553, 788-794`).
- `tildeZeta`, `hatZeta`: coupled catastrophe jumps for Lemma 4.4 (`\label{l5.1}`,
  `cimart.tex:826-830`).
- `tildeZeta_uniform`, `hatZeta_uniform`, `tildeZeta_at_zero`, `tildeZeta_mem_Icc`,
  `tildeZeta_sub_hatZeta_mem_Icc_of_pos`, `tildeZeta_sub_hatZeta_mem_Icc_of_zero`,
  `abs_sub_tildeZeta_sub_hatZeta_le`: marginal uniformity and single-step contraction inequalities
  for Lemma 4.4 (`\label{l5.1}`, `cimart.tex:834-902`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ### Section 4.1: Lemma 4.1 and Upper-Tail Poisson Chernoff Bounds -/

/-- For a random variable `ν : Ω → ℕ` with `HasLaw ν (poissonMeasure β) P`, every exponential
moment `ω ↦ Real.exp (s * (ν ω : ℝ))` is integrable and has expectation
`Real.exp ((β : ℝ) * (Real.exp s - 1))` (`cimart.tex:781-782`). -/
private theorem integrable_and_integral_exp_mul_of_hasLaw_poisson [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Ω → ℕ} {β : ℝ≥0} (hν : HasLaw ν (poissonMeasure β) P) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s * (ν ω : ℝ))) P ∧
      (∫ ω, Real.exp (s * (ν ω : ℝ)) ∂P) = Real.exp ((β : ℝ) * (Real.exp s - 1)) := by
  have hcast : HasLaw (fun ω ↦ (ν ω : ℝ)) Po(ℝ, β) P :=
    (hasLaw_map (P := poissonMeasure β) (X := (Nat.cast : ℕ → ℝ))
      Measurable.of_discrete.aemeasurable).fun_comp hν
  have hint : Integrable (fun ω ↦ Real.exp (s * (ν ω : ℝ))) P :=
    hcast.integrable_comp (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure β s)
  have hmgf : (∫ ω, Real.exp (s * (ν ω : ℝ)) ∂P) = Real.exp ((β : ℝ) * (Real.exp s - 1)) := by
    change mgf (fun ω ↦ (ν ω : ℝ)) P s = Real.exp ((β : ℝ) * (Real.exp s - 1))
    rw [← TauCeti.Probability.pgf_exp, TauCeti.Probability.HasLaw.pgf_eq hν,
      TauCeti.Probability.pgf_poissonMeasure]
  exact ⟨hint, hmgf⟩

/-- **Lemma 4.1 (`\label{l5.4}`, `cimart.tex:767-785`)**: For any random variable `ν : Ω → ℕ` with
Poisson distribution of mean `β : ℝ≥0`, any `u ∈ (0, 1)`, and any `z : ℝ`,
`P.real {ω | (ν ω : ℝ) ≤ z} ≤ Real.exp (-(β : ℝ) * (1 - u) - z * Real.log u)`. -/
theorem lemma_5_4_poisson_lower_tail [MeasurableSpace Ω] {P : Measure Ω} {ν : Ω → ℕ}
    {β : ℝ≥0} (hν : HasLaw ν (poissonMeasure β) P) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    P.real {ω | (ν ω : ℝ) ≤ z} ≤ Real.exp (-(β : ℝ) * (1 - u) - z * Real.log u) := by
  have : IsProbabilityMeasure P := hν.isProbabilityMeasure
  let s : ℝ := Real.log u
  have hs_neg : s < 0 := Real.log_neg hu.1 hu.2
  obtain ⟨hint, hmgf⟩ := integrable_and_integral_exp_mul_of_hasLaw_poisson hν s
  have hsub : {ω | (ν ω : ℝ) ≤ z} ⊆
      {ω | Real.exp (s * z) ≤ Real.exp (s * (ν ω : ℝ))} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω hs_neg.le)
  have hmono : P.real {ω | (ν ω : ℝ) ≤ z} ≤
      P.real {ω | Real.exp (s * z) ≤ Real.exp (s * (ν ω : ℝ))} :=
    measureReal_mono hsub
  have hmarkov : Real.exp (s * z) *
      P.real {ω | Real.exp (s * z) ≤ Real.exp (s * (ν ω : ℝ))} ≤
        ∫ ω, Real.exp (s * (ν ω : ℝ)) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint
      (Real.exp (s * z))
  have hexp_s : Real.exp s = u := Real.exp_log hu.1
  rw [hmgf, hexp_s] at hmarkov
  have hle : Real.exp (s * z) * P.real {ω | (ν ω : ℝ) ≤ z} ≤
      Real.exp ((β : ℝ) * (u - 1)) :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmarkov
  have hdiv : P.real {ω | (ν ω : ℝ) ≤ z} ≤
      Real.exp ((β : ℝ) * (u - 1)) / Real.exp (s * z) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hle
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp [s]
  ring

/-- `ENNReal` measure version of **Lemma 4.1 (`\label{l5.4}`, `cimart.tex:767-785`)**. -/
theorem lemma_5_4_poisson_lower_tail_ennreal [MeasurableSpace Ω] {P : Measure Ω} {ν : Ω → ℕ}
    {β : ℝ≥0} (hν : HasLaw ν (poissonMeasure β) P) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    P {ω | (ν ω : ℝ) ≤ z} ≤
      ENNReal.ofReal (Real.exp (-(β : ℝ) * (1 - u) - z * Real.log u)) := by
  have : IsProbabilityMeasure P := hν.isProbabilityMeasure
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (lemma_5_4_poisson_lower_tail hν hu z)

/-- Companion upper-tail Poisson Chernoff bound (`cimart.tex:379-386, 627-636, 717-730`):
for `HasLaw ν (poissonMeasure β) P`, `r > 0`, and `z : ℝ`,
`P.real {ω | z ≤ (ν ω : ℝ)} ≤ Real.exp ((β : ℝ) * (Real.exp r - 1) - r * z)`. -/
theorem poisson_upper_tail_le_exp [MeasurableSpace Ω] {P : Measure Ω} {ν : Ω → ℕ}
    {β : ℝ≥0} (hν : HasLaw ν (poissonMeasure β) P) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    P.real {ω | z ≤ (ν ω : ℝ)} ≤ Real.exp ((β : ℝ) * (Real.exp r - 1) - r * z) := by
  have : IsProbabilityMeasure P := hν.isProbabilityMeasure
  obtain ⟨hint, hmgf⟩ := integrable_and_integral_exp_mul_of_hasLaw_poisson hν r
  have hsub : {ω | z ≤ (ν ω : ℝ)} ⊆
      {ω | Real.exp (r * z) ≤ Real.exp (r * (ν ω : ℝ))} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hr.le)
  have hmono : P.real {ω | z ≤ (ν ω : ℝ)} ≤
      P.real {ω | Real.exp (r * z) ≤ Real.exp (r * (ν ω : ℝ))} :=
    measureReal_mono hsub
  have hmarkov : Real.exp (r * z) *
      P.real {ω | Real.exp (r * z) ≤ Real.exp (r * (ν ω : ℝ))} ≤
        ∫ ω, Real.exp (r * (ν ω : ℝ)) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint
      (Real.exp (r * z))
  rw [hmgf] at hmarkov
  have hle : Real.exp (r * z) * P.real {ω | z ≤ (ν ω : ℝ)} ≤
      Real.exp ((β : ℝ) * (Real.exp r - 1)) :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmarkov
  have hdiv : P.real {ω | z ≤ (ν ω : ℝ)} ≤
      Real.exp ((β : ℝ) * (Real.exp r - 1)) / Real.exp (r * z) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hle
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]

/-- `ENNReal` measure version of the upper-tail Poisson Chernoff bound
(`cimart.tex:379-386, 627-636, 717-730`). -/
theorem poisson_upper_tail_le_exp_ennreal [MeasurableSpace Ω] {P : Measure Ω} {ν : Ω → ℕ}
    {β : ℝ≥0} (hν : HasLaw ν (poissonMeasure β) P) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    P {ω | z ≤ (ν ω : ℝ)} ≤
      ENNReal.ofReal (Real.exp ((β : ℝ) * (Real.exp r - 1) - r * z)) := by
  have : IsProbabilityMeasure P := hν.isProbabilityMeasure
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (poisson_upper_tail_le_exp hν hr z)

/-! ### Section 4.2: Lemma 4.2 and Catastrophe-Tuple Set `V` -/

/-- Telescoping geometric sum identity `(1 - e⁻¹) ∑_{r=1}^m e^{-r} = e⁻¹ - e^{-(m+1)}`. -/
private theorem one_sub_exp_neg_one_mul_sum_Icc (m : ℕ) :
    (1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc 1 m, Real.exp (-(r : ℝ)) =
      Real.exp (-1) - Real.exp (-1) ^ (m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
    have hpow : Real.exp (-((m + 1 : ℕ) : ℝ)) = Real.exp (-1) ^ (m + 1) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hpow]
    ring

/-- Finite geometric series bound `∑_{r=1}^m e^{-r} ≤ 1` used in Lemma 4.2. -/
theorem sum_Icc_exp_neg_le_one (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, Real.exp (-(r : ℝ)) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    simp
  have hq_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h2q : 2 * Real.exp (-1) ≤ 1 := by nlinarith
  have hpow_nonneg : 0 ≤ Real.exp (-1) ^ (m + 1) := by positivity
  have htel := one_sub_exp_neg_one_mul_sum_Icc m
  nlinarith

/-- The finite set `V` of catastrophe jump tuples `h : Fin N → ℕ` satisfying `1 ≤ h l ≤ m` for all
`l` and `∑ l, h l ≤ S` (`cimart.tex:457-460`). -/
def catastropheTupleSet (N m : ℕ) (S : ℝ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 m).filter
    fun h : Fin N → ℕ ↦ ∑ l : Fin N, (h l : ℝ) ≤ S

/-- Unapplied definitional equality for `catastropheTupleSet`. -/
theorem catastropheTupleSet_def (N m : ℕ) (S : ℝ) :
    catastropheTupleSet N m S =
      (Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 m).filter
        fun h : Fin N → ℕ ↦ ∑ l : Fin N, (h l : ℝ) ≤ S := by
  rfl

/-- Characterization of membership in `catastropheTupleSet N m S` (`cimart.tex:457-460`). -/
theorem mem_catastropheTupleSet {N m : ℕ} {S : ℝ} {h : Fin N → ℕ} :
    h ∈ catastropheTupleSet N m S ↔
      (∀ l : Fin N, 1 ≤ h l ∧ h l ≤ m) ∧ ∑ l : Fin N, (h l : ℝ) ≤ S := by
  simp [catastropheTupleSet, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The cardinality of `catastropheTupleSet N m S` is at most `Real.exp S`
(`cimart.tex:547-552, 788-794`). -/
theorem card_catastropheTupleSet_le_exp (N m : ℕ) (S : ℝ) :
    ((catastropheTupleSet N m S).card : ℝ) ≤ Real.exp S := by
  let U : Finset (Fin N → ℕ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 m
  calc
    ((catastropheTupleSet N m S).card : ℝ)
        = ∑ _h ∈ catastropheTupleSet N m S, (1 : ℝ) := by simp
    _ ≤ ∑ h ∈ catastropheTupleSet N m S, Real.exp (S - ∑ l : Fin N, (h l : ℝ)) := by
        refine Finset.sum_le_sum fun h hh ↦ ?_
        have hsum : ∑ l : Fin N, (h l : ℝ) ≤ S := (mem_catastropheTupleSet.mp hh).2
        exact Real.one_le_exp (sub_nonneg.mpr hsum)
    _ ≤ ∑ h ∈ U, Real.exp (S - ∑ l : Fin N, (h l : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U)
          (fun _ _ _ ↦ (Real.exp_pos _).le)
    _ = Real.exp S * ∑ h ∈ U, ∏ l : Fin N, Real.exp (-(h l : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [sub_eq_add_neg, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ = Real.exp S * ∏ _l : Fin N, ∑ r ∈ Finset.Icc 1 m, Real.exp (-(r : ℝ)) := by
        dsimp only [U]
        rw [Finset.prod_univ_sum]
    _ ≤ Real.exp S * ∏ _l : Fin N, (1 : ℝ) := by
        gcongr
        exact sum_Icc_exp_neg_le_one m
    _ = Real.exp S := by simp

/-- Weighted cardinality bound for the set `V = catastropheTupleSet N m S`
(`cimart.tex:547-552`):
`((catastropheTupleSet N m S).card : ℝ) * (1 / m) ^ N ≤ (1 / m) ^ N * Real.exp S`. -/
theorem card_catastropheTupleSet_mul_pow_le (N m : ℕ) (S : ℝ) :
    ((catastropheTupleSet N m S).card : ℝ) * (1 / (m : ℝ)) ^ N ≤
      (1 / (m : ℝ)) ^ N * Real.exp S := by
  rw [mul_comm _ ((1 / (m : ℝ)) ^ N)]
  exact mul_le_mul_of_nonneg_left (card_catastropheTupleSet_le_exp N m S) (by positivity)

/-- Reindexing a sum over `Finset.Icc 1 N` as a sum over `Fin N`. -/
private theorem sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ l : Fin N, f (l.1 + 1) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Fin.sum_univ_castSucc, ih]
    rfl

/-- For any tuple `h ∈ catastropheTupleSet N m S`, the event
`⋂ l : Fin N, {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)}` has probability `(1 / m) ^ N`
(`cimart.tex:547-548`). -/
private theorem measure_iInter_zeta_eq_of_mem_catastropheTupleSet [MeasurableSpace Ω]
    {P : Measure Ω} {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {N m : ℕ} {S : ℝ} {h : Fin N → ℕ} (hh : h ∈ catastropheTupleSet N m S) :
    P (⋂ l : Fin N, {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)}) =
      ENNReal.ofReal ((1 / (m : ℝ)) ^ N) := by
  have hbounds : ∀ l : Fin N, 1 ≤ h l ∧ h l ≤ m := (mem_catastropheTupleSet.mp hh).1
  have hindep : iIndepFun (fun (l : Fin N) (ω : Ω) ↦ M.ζ (l.1 + 1) m ω) P :=
    (M.iIndepFun_ζ_row m).precomp Fin.val_injective
  have hmeas : ∀ l : Fin N,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ζ (l.1 + 1) m ω) inferInstance]
        {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)} :=
    fun l ↦ ⟨{(h l : ℤ)}, measurableSet_singleton _, rfl⟩
  rw [hindep.meas_iInter hmeas]
  have hprod : ∏ l : Fin N, P {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)} =
      ∏ _l : Fin N, ENNReal.ofReal (1 / (m : ℝ)) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    exact M.ζ_uniform (Nat.add_pos_right l.1 zero_lt_one) (hbounds l).1 (hbounds l).2
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity)]

/-- General uniform catastrophe sum bound (`cimart.tex:547-552, 788-794`):
for any `N m : ℕ` with `1 ≤ m` and any `S : ℝ`,
`P.real {ω | (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) ≤ S} ≤ (1 / m) ^ N * Real.exp S`. -/
theorem uniform_catastrophe_sum_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    P.real {ω | (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) ≤ S} ≤
      (1 / (m : ℝ)) ^ N * Real.exp S := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by omega)
  have hsub : {ω | (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) ≤ S} ⊆
      ⋃ h ∈ catastropheTupleSet N m S, ⋂ l : Fin N, {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)} := by
    intro ω hω
    let h : Fin N → ℕ := fun l ↦ Int.toNat (M.ζ (l.1 + 1) m ω)
    have h_eq : ∀ l : Fin N, (h l : ℤ) = M.ζ (l.1 + 1) m ω := by
      intro l
      have h1 := (M.ζ_mem_Icc (Nat.add_pos_right l.1 zero_lt_one) hm_pos ω).1
      exact Int.toNat_of_nonneg (by omega)
    have h_mem : h ∈ catastropheTupleSet N m S := by
      rw [mem_catastropheTupleSet]
      refine ⟨fun l ↦ ?_, ?_⟩
      · have hIcc := M.ζ_mem_Icc (Nat.add_pos_right l.1 zero_lt_one) hm_pos ω
        have hcast := h_eq l
        omega
      · have hsum_eq : ∑ l : Fin N, (h l : ℝ) = (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) := by
          rw [sum_Icc_one_eq_sum_fin]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact_mod_cast h_eq l
        rw [hsum_eq]
        exact hω
    exact mem_iUnion₂.mpr ⟨h, h_mem, mem_iInter.mpr fun l ↦ (h_eq l).symm⟩
  have hle_ennreal :
      P {ω | (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) ≤ S} ≤
        ENNReal.ofReal (((catastropheTupleSet N m S).card : ℝ) * (1 / (m : ℝ)) ^ N) := by
    calc
      P {ω | (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) ≤ S}
          ≤ P (⋃ h ∈ catastropheTupleSet N m S,
              ⋂ l : Fin N, {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)}) := measure_mono hsub
      _ ≤ ∑ h ∈ catastropheTupleSet N m S,
            P (⋂ l : Fin N, {ω | M.ζ (l.1 + 1) m ω = (h l : ℤ)}) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _h ∈ catastropheTupleSet N m S, ENNReal.ofReal ((1 / (m : ℝ)) ^ N) :=
          Finset.sum_congr rfl fun h hh ↦ measure_iInter_zeta_eq_of_mem_catastropheTupleSet M hh
      _ = ENNReal.ofReal (((catastropheTupleSet N m S).card : ℝ) * (1 / (m : ℝ)) ^ N) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  have hreal :
      P.real {ω | (∑ k ∈ Finset.Icc 1 N, M.ζ k m ω : ℝ) ≤ S} ≤
        ((catastropheTupleSet N m S).card : ℝ) * (1 / (m : ℝ)) ^ N := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ennreal).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact hreal.trans (card_catastropheTupleSet_mul_pow_le N m S)

/-- **Lemma 4.2 (`\label{l5.2}`, `cimart.tex:788-794`)**: For any
`M : UniformCatastropheModel Ω P alpha lam mu`, scaling function `φ : ℝ → ℝ`, and `v δ a T : ℝ`
with `1 ≤ ⌊δ * φ T⌋₊`,
`P.real {ω | (∑ k ∈ Finset.Icc 1 ⌊v * φ T⌋₊, M.ζ k ⌊δ * φ T⌋₊ ω : ℝ) ≤ 2 * a * φ T} ≤
  (1 / ⌊δ * φ T⌋₊) ^ ⌊v * φ T⌋₊ * Real.exp (2 * a * φ T)`. -/
theorem lemma_5_2_uniform_catastrophe_sum_le [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) (φ : ℝ → ℝ)
    (v δ a T : ℝ) (hδ : 1 ≤ ⌊δ * φ T⌋₊) :
    P.real {ω | (∑ k ∈ Finset.Icc 1 ⌊v * φ T⌋₊, M.ζ k ⌊δ * φ T⌋₊ ω : ℝ) ≤ 2 * a * φ T} ≤
      (1 / (⌊δ * φ T⌋₊ : ℝ)) ^ ⌊v * φ T⌋₊ * Real.exp (2 * a * φ T) :=
  uniform_catastrophe_sum_le M ⌊v * φ T⌋₊ hδ (2 * a * φ T)

/-! ### Section 4.3: Lemma 4.4 and Corollary 4.5 -/

/-- First coupled catastrophe jump `\tilde{\zeta}_k(x, y)` (`cimart.tex:826-830`). -/
def tildeZeta (ζ : ℕ → ℕ → Ω → ℤ) (k x y : ℕ) (ω : Ω) : ℤ :=
  if k = 0 then
    0
  else if 0 < min x y then
    (ζ k (x * y) ω - 1) / (y : ℤ) + 1
  else
    ζ k x ω

/-- Unapplied definitional equality for `tildeZeta`. -/
theorem tildeZeta_def (ζ : ℕ → ℕ → Ω → ℤ) (k x y : ℕ) (ω : Ω) :
    tildeZeta ζ k x y ω =
      if k = 0 then
        0
      else if 0 < min x y then
        (ζ k (x * y) ω - 1) / (y : ℤ) + 1
      else
        ζ k x ω := by
  rfl

/-- Second coupled catastrophe jump `\hat{\zeta}_k(x, y)` (`cimart.tex:826-830`). -/
def hatZeta (ζ : ℕ → ℕ → Ω → ℤ) (k x y : ℕ) (ω : Ω) : ℤ :=
  if k = 0 then
    0
  else if 0 < min x y then
    (ζ k (x * y) ω - 1) / (x : ℤ) + 1
  else
    ζ k y ω

/-- Unapplied definitional equality for `hatZeta`. -/
theorem hatZeta_def (ζ : ℕ → ℕ → Ω → ℤ) (k x y : ℕ) (ω : Ω) :
    hatZeta ζ k x y ω =
      if k = 0 then
        0
      else if 0 < min x y then
        (ζ k (x * y) ω - 1) / (x : ℤ) + 1
      else
        ζ k y ω := by
  rfl

/-- Symmetry between `hatZeta` and `tildeZeta`: `\hat{\zeta}_k(x, y) = \tilde{\zeta}_k(y, x)`. -/
@[simp]
theorem hatZeta_eq_tildeZeta_swap (ζ : ℕ → ℕ → Ω → ℤ) (k x y : ℕ) (ω : Ω) :
    hatZeta ζ k x y ω = tildeZeta ζ k y x ω := by
  simp [hatZeta, tildeZeta, Nat.min_comm, Nat.mul_comm]

@[simp]
theorem tildeZeta_zero (ζ : ℕ → ℕ → Ω → ℤ) (x y : ℕ) (ω : Ω) :
    tildeZeta ζ 0 x y ω = 0 := by
  simp [tildeZeta]

theorem hatZeta_zero (ζ : ℕ → ℕ → Ω → ℤ) (x y : ℕ) (ω : Ω) :
    hatZeta ζ 0 x y ω = 0 := by
  simp [hatZeta]

/-- When `x = y`, `\tilde{\zeta}_k(x, x) = \hat{\zeta}_k(x, x)` and their difference is `0`
(equation (\ref{21.11.1}), `cimart.tex:848-851`). -/
theorem tildeZeta_sub_hatZeta_self (ζ : ℕ → ℕ → Ω → ℤ) (k x : ℕ) (ω : Ω) :
    tildeZeta ζ k x x ω - hatZeta ζ k x x ω = 0 := by
  rw [hatZeta_eq_tildeZeta_swap, sub_self]

/-- Integer division characterization: for `0 < y` and `1 ≤ r`,
`(z - 1) / y + 1 = r` holds if and only if `(r - 1) * y + 1 ≤ z ≤ r * y`. -/
private theorem ediv_sub_one_add_one_eq_iff {z : ℤ} {y r : ℕ}
    (hy : 0 < y) (hr : 1 ≤ r) :
    (z - 1) / (y : ℤ) + 1 = (r : ℤ) ↔
      (((r - 1) * y + 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((r * y : ℕ) : ℤ) := by
  have hyZ : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy
  have hdiv := Int.mul_ediv_add_emod (z - 1) (y : ℤ)
  have hmod0 : 0 ≤ (z - 1) % (y : ℤ) := Int.emod_nonneg (z - 1) (by omega)
  have hmod1 : (z - 1) % (y : ℤ) < (y : ℤ) := Int.emod_lt_of_pos (z - 1) hyZ
  have hcast1 : (((r - 1) * y + 1 : ℕ) : ℤ) = ((r : ℤ) - 1) * (y : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
  have hcast2 : ((r * y : ℕ) : ℤ) = (r : ℤ) * (y : ℤ) := Nat.cast_mul r y
  rw [hcast1, hcast2]
  constructor
  · intro hq
    have hq' : (z - 1) / (y : ℤ) = (r : ℤ) - 1 := by omega
    rw [hq'] at hdiv
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    set q := (z - 1) / (y : ℤ)
    have hlow : (y : ℤ) * ((r : ℤ) - 1) < (y : ℤ) * (q + 1) := by linarith
    have hhigh : (y : ℤ) * q < (y : ℤ) * (r : ℤ) := by linarith
    have hq1 : (r : ℤ) - 1 < q + 1 := lt_of_mul_lt_mul_left hlow hyZ.le
    have hq2 : q < (r : ℤ) := lt_of_mul_lt_mul_left hhigh hyZ.le
    omega

/-- Marginal uniform distribution of `\tilde{\zeta}_k(x, y)` (`cimart.tex:834-837`):
for `k > 0`, `x > 0`, `y > 0`, and `1 ≤ r ≤ x`,
`P {ω | tildeZeta M.ζ k x y ω = r} = ENNReal.ofReal (1 / x)` and coincides with
`P {ω | M.ζ k x ω = r}`. -/
theorem tildeZeta_uniform [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {k x y r : ℕ}
    (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hr1 : 1 ≤ r) (hrx : r ≤ x) :
    P {ω | tildeZeta M.ζ k x y ω = (r : ℤ)} = ENNReal.ofReal (1 / (x : ℝ)) ∧
      P {ω | tildeZeta M.ζ k x y ω = (r : ℤ)} = P {ω | M.ζ k x ω = (r : ℤ)} := by
  have hmin : 0 < min x y := lt_min hx hy
  have hxy : 0 < x * y := Nat.mul_pos hx hy
  have hset : {ω | tildeZeta M.ζ k x y ω = (r : ℤ)} =
      ⋃ j ∈ Finset.Icc ((r - 1) * y + 1) (r * y), {ω | M.ζ k (x * y) ω = (j : ℤ)} := by
    ext ω
    simp only [mem_ofPred_eq, tildeZeta, hk.ne', ↓reduceIte, hmin, mem_iUnion, Finset.mem_Icc]
    have _hz1 : 1 ≤ M.ζ k (x * y) ω := (M.ζ_mem_Icc hk hxy ω).1
    rw [ediv_sub_one_add_one_eq_iff hy hr1]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Int.toNat (M.ζ k (x * y) ω), ?_, ?_⟩
      · omega
      · exact (Int.toNat_of_nonneg (by omega)).symm
    · rintro ⟨j, ⟨hj1, hj2⟩, hj⟩
      rw [hj]
      exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.Icc ((r - 1) * y + 1) (r * y)) : Set ℕ)
      (fun j : ℕ ↦ {ω | M.ζ k (x * y) ω = (j : ℤ)}) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    exact hij (Int.ofNat.inj (hωi.symm.trans hωj))
  have hmeas : ∀ j ∈ Finset.Icc ((r - 1) * y + 1) (r * y),
      MeasurableSet {ω | M.ζ k (x * y) ω = (j : ℤ)} :=
    fun j _ ↦ (M.measurable_ζ k (x * y)) (measurableSet_singleton (j : ℤ))
  have hprob : P {ω | tildeZeta M.ζ k x y ω = (r : ℤ)} = ENNReal.ofReal (1 / (x : ℝ)) := by
    rw [hset, measure_biUnion_finset hdisj hmeas]
    have hsum : ∑ j ∈ Finset.Icc ((r - 1) * y + 1) (r * y),
        P {ω | M.ζ k (x * y) ω = (j : ℤ)} =
          ∑ _j ∈ Finset.Icc ((r - 1) * y + 1) (r * y),
            ENNReal.ofReal (1 / ((x * y : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      have hj_pos : 1 ≤ j := le_trans (Nat.le_add_left 1 _) hj1
      have hj_le : j ≤ x * y := hj2.trans (Nat.mul_le_mul_right y hrx)
      exact M.ζ_uniform hk hj_pos hj_le
    rw [hsum, Finset.sum_const, Nat.card_Icc]
    have hcard : r * y + 1 - ((r - 1) * y + 1) = y := by
      have hmul : r * y = (r - 1) * y + y := by
        calc
          r * y = (r - 1 + 1) * y := by rw [Nat.sub_add_cancel hr1]
          _ = (r - 1) * y + y := by ring
      omega
    rw [hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg y)]
    congr 1
    have hxR : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hyR : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    push_cast
    field_simp [hxR, hyR]
  exact ⟨hprob, hprob.trans (M.ζ_uniform hk hr1 hrx).symm⟩

/-- Marginal uniform distribution of `\hat{\zeta}_k(x, y)` (`cimart.tex:836-837`):
for `k > 0`, `x > 0`, `y > 0`, and `1 ≤ v ≤ y`,
`P {ω | hatZeta M.ζ k x y ω = v} = ENNReal.ofReal (1 / y)` and coincides with
`P {ω | M.ζ k y ω = v}`. -/
theorem hatZeta_uniform [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {k x y v : ℕ}
    (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hv1 : 1 ≤ v) (hvy : v ≤ y) :
    P {ω | hatZeta M.ζ k x y ω = (v : ℤ)} = ENNReal.ofReal (1 / (y : ℝ)) ∧
      P {ω | hatZeta M.ζ k x y ω = (v : ℤ)} = P {ω | M.ζ k y ω = (v : ℤ)} := by
  simp_rw [hatZeta_eq_tildeZeta_swap]
  exact tildeZeta_uniform M hk hy hx hv1 hvy

/-- Support and reflection properties of `tildeZeta`: `tildeZeta M.ζ k 0 y ω = -1` and
`1 ≤ tildeZeta M.ζ k x y ω ≤ x` for `k > 0, x > 0`. -/
theorem tildeZeta_at_zero [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {k : ℕ} (hk : 0 < k) (y : ℕ) (ω : Ω) :
    tildeZeta M.ζ k 0 y ω = -1 := by
  simp [tildeZeta, hk.ne', M.ζ_at_zero hk ω]

theorem tildeZeta_mem_Icc [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {k x : ℕ} (hk : 0 < k) (hx : 0 < x)
    (y : ℕ) (ω : Ω) :
    1 ≤ tildeZeta M.ζ k x y ω ∧ tildeZeta M.ζ k x y ω ≤ (x : ℤ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [tildeZeta, hk.ne', M.ζ_mem_Icc hk hx ω]
  · have hy' : 0 < y := Nat.pos_of_ne_zero hy
    have hmin : 0 < min x y := lt_min hx hy'
    have hxy : 0 < x * y := Nat.mul_pos hx hy'
    have hIcc := M.ζ_mem_Icc hk hxy ω
    simp only [tildeZeta, hk.ne', ↓reduceIte, hmin]
    have hyZ : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy'
    have hdiv := Int.mul_ediv_add_emod (M.ζ k (x * y) ω - 1) (y : ℤ)
    have hmod0 : 0 ≤ (M.ζ k (x * y) ω - 1) % (y : ℤ) :=
      Int.emod_nonneg _ (by omega)
    have hmod1 : (M.ζ k (x * y) ω - 1) % (y : ℤ) < (y : ℤ) :=
      Int.emod_lt_of_pos _ hyZ
    have hq_nonneg : 0 ≤ (M.ζ k (x * y) ω - 1) / (y : ℤ) :=
      Int.ediv_nonneg (by omega) hyZ.le
    have hxy_cast : ((x * y : ℕ) : ℤ) = (x : ℤ) * (y : ℤ) := Nat.cast_mul x y
    have hlt : (y : ℤ) * ((M.ζ k (x * y) ω - 1) / (y : ℤ)) < (y : ℤ) * (x : ℤ) := by
      linarith
    have hq_lt : (M.ζ k (x * y) ω - 1) / (y : ℤ) < (x : ℤ) :=
      lt_of_mul_lt_mul_left hlt hyZ.le
    omega

/-- Difference inequality (\ref{new5.2}) (`cimart.tex:852-868`):
when `k > 0`, `x > y`, and `y > 0`,
`0 ≤ tildeZeta M.ζ k x y ω - hatZeta M.ζ k x y ω ≤ x - y`. -/
theorem tildeZeta_sub_hatZeta_mem_Icc_of_pos [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {k x y : ℕ}
    (hk : 0 < k) (hy : 0 < y) (hyx : y < x) (ω : Ω) :
    0 ≤ tildeZeta M.ζ k x y ω - hatZeta M.ζ k x y ω ∧
      tildeZeta M.ζ k x y ω - hatZeta M.ζ k x y ω ≤ (x : ℤ) - (y : ℤ) := by
  have hx : 0 < x := lt_trans hy hyx
  have hmin : 0 < min x y := lt_min hx hy
  have hxy : 0 < x * y := Nat.mul_pos hx hy
  have hIcc := M.ζ_mem_Icc hk hxy ω
  simp only [tildeZeta, hatZeta, hk.ne', ↓reduceIte, hmin]
  set a : ℤ := M.ζ k (x * y) ω - 1
  set q₁ : ℤ := a / (y : ℤ)
  set q₂ : ℤ := a / (x : ℤ)
  have hxZ : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
  have hyZ : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy
  have hyxZ : (y : ℤ) < (x : ℤ) := by exact_mod_cast hyx
  have ha0 : 0 ≤ a := by omega
  have hxy_cast : ((x * y : ℕ) : ℤ) = (x : ℤ) * (y : ℤ) := Nat.cast_mul x y
  have ha1 : a ≤ (x : ℤ) * (y : ℤ) - 1 := by linarith [hIcc.2]
  have hdiv1 := Int.mul_ediv_add_emod a (y : ℤ)
  have hmod10 : 0 ≤ a % (y : ℤ) := Int.emod_nonneg a hyZ.ne'
  have hmod11 : a % (y : ℤ) < (y : ℤ) := Int.emod_lt_of_pos a hyZ
  have hdiv2 := Int.mul_ediv_add_emod a (x : ℤ)
  have hmod20 : 0 ≤ a % (x : ℤ) := Int.emod_nonneg a hxZ.ne'
  have hmod21 : a % (x : ℤ) < (x : ℤ) := Int.emod_lt_of_pos a hxZ
  have hq2_nonneg : 0 ≤ q₂ := Int.ediv_nonneg ha0 hxZ.le
  have hlow_mul : (y : ℤ) * q₂ < (y : ℤ) * (q₁ + 1) := by nlinarith
  have hlow : q₂ < q₁ + 1 := lt_of_mul_lt_mul_left hlow_mul hyZ.le
  have hxyZ : (0 : ℤ) < (x : ℤ) * (y : ℤ) := mul_pos hxZ hyZ
  have hhigh_mul :
      ((x : ℤ) * (y : ℤ)) * (q₁ - q₂) <
        ((x : ℤ) * (y : ℤ)) * ((x : ℤ) - (y : ℤ) + 1) := by
    nlinarith
  have hhigh : q₁ - q₂ < (x : ℤ) - (y : ℤ) + 1 :=
    lt_of_mul_lt_mul_left hhigh_mul hxyZ.le
  omega

/-- Difference inequality (\ref{new5.3}) (`cimart.tex:871-876`):
when `k > 0` and `x > 0`,
`2 ≤ tildeZeta M.ζ k x 0 ω - hatZeta M.ζ k x 0 ω ≤ x + 1`. -/
theorem tildeZeta_sub_hatZeta_mem_Icc_of_zero [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {k x : ℕ}
    (hk : 0 < k) (hx : 0 < x) (ω : Ω) :
    2 ≤ tildeZeta M.ζ k x 0 ω - hatZeta M.ζ k x 0 ω ∧
      tildeZeta M.ζ k x 0 ω - hatZeta M.ζ k x 0 ω ≤ (x : ℤ) + 1 := by
  have hIcc := M.ζ_mem_Icc hk hx ω
  simp only [tildeZeta, hatZeta, hk.ne', ↓reduceIte, Nat.min_zero, lt_self_iff_false,
    M.ζ_at_zero hk ω]
  omega

/-- Single-step contraction inequality (`cimart.tex:884-902`):
for all `k > 0`, `u v : ℕ`, and `ω : Ω`,
`|((u : ℤ) - (v : ℤ)) - (tildeZeta M.ζ k u v ω - hatZeta M.ζ k u v ω)| ≤ |(u : ℤ) - (v : ℤ)|`. -/
theorem abs_sub_tildeZeta_sub_hatZeta_le [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {k : ℕ}
    (hk : 0 < k) (u v : ℕ) (ω : Ω) :
    |((u : ℤ) - (v : ℤ)) - (tildeZeta M.ζ k u v ω - hatZeta M.ζ k u v ω)| ≤
      |(u : ℤ) - (v : ℤ)| := by
  have haux : ∀ a b : ℕ, b ≤ a →
      |((a : ℤ) - (b : ℤ)) - (tildeZeta M.ζ k a b ω - hatZeta M.ζ k a b ω)| ≤
        |(a : ℤ) - (b : ℤ)| := by
    intro a b hba
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · have hab : |(a : ℤ) - (b : ℤ)| = (a : ℤ) - (b : ℤ) :=
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))
      rw [hab, abs_le]
      rcases eq_or_ne b 0 with rfl | hb
      · have h0 := tildeZeta_sub_hatZeta_mem_Icc_of_zero M hk hlt ω
        constructor <;> omega
      · have hp := tildeZeta_sub_hatZeta_mem_Icc_of_pos M hk (Nat.pos_of_ne_zero hb) hlt ω
        constructor <;> omega
  rcases le_total v u with hvu | huv
  · exact haux u v hvu
  · have hswap := haux v u huv
    have h1 : ((u : ℤ) - (v : ℤ)) - (tildeZeta M.ζ k u v ω - hatZeta M.ζ k u v ω) =
        -(((v : ℤ) - (u : ℤ)) - (tildeZeta M.ζ k v u ω - hatZeta M.ζ k v u ω)) := by
      simp only [hatZeta_eq_tildeZeta_swap]
      ring
    rw [h1, abs_neg, abs_sub_comm (u : ℤ) (v : ℤ)]
    exact hswap

end Papers.arxiv_2411_19255

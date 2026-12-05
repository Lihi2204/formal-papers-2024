module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05832.Chernoff
public import Papers.arxiv_2408_05832.ModelFree

/-!
# Probabilistic Assembly and High-Probability Polsby-Popper Bound

High-probability assembly of the Polsby-Popper upper bound for majority-minority voting
districts under independent uniform draws in Alexeev-Mixon (`arXiv:2408.05832v1`) under
standard Lean axioms: almost-sure closure membership, precinct-counting bounds, Binomial
Chernoff union-bound assembly with the model-free bound, and asymptotic consequences.

## Main declarations

* `Papers.«arxiv-2408.05832».ae_forall_mem_closure_of_isUniform`,
  `Papers.«arxiv-2408.05832».innerPrecinctCount`,
  `Papers.«arxiv-2408.05832».interPrecinctCount`,
  `Papers.«arxiv-2408.05832».section3_precinct_count_bounds`,
  `Papers.«arxiv-2408.05832».card_closure_precincts_le`.
* `Papers.«arxiv-2408.05832».mainResultConst`, `Papers.«arxiv-2408.05832».section3ErrorBound`,
  `Papers.«arxiv-2408.05832».tendsto_section3ErrorBound_zero`,
  `Papers.«arxiv-2408.05832».main_result_quantitative`,
  `Papers.«arxiv-2408.05832».main_result_exact_prob_bound`,
  `Papers.«arxiv-2408.05832».main_result`, `Papers.«arxiv-2408.05832».main_result_exact`,
  `Papers.«arxiv-2408.05832».main_result_tendsto`.

## Source correspondence

`main.tex` (`arXiv:2408.05832v1`), Section 1 (lines 54-64) and
Section 3 (lines 222-323). See `README.md#formalization-notes` for the Jordan-curve note.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Uniform Draws and Precinct Counting Bounds -/

/-- Independent uniform draws from a positive-finite-area set `S` almost surely lie in
`closure S`. -/
theorem ae_forall_mem_closure_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {S : Set R2} (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞)
    {X : Fin n → Ω → R2} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω ∈ closure S := by
  have _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond volume S) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_fin
  rw [ae_all_iff]; intro i; rw [ae_iff]
  have hmeas : MeasurableSet (closure S) := isClosed_closure.measurableSet
  change P ((X i) ⁻¹' (closure S)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (h_unif i).aemeasurable hmeas.compl,
    (h_unif i).map_eq, prob_compl_eq_zero_iff hmeas, ProbabilityTheory.cond_apply' hmeas,
    inter_eq_self_of_subset_left subset_closure, ENNReal.inv_mul_cancel hS_pos.ne' hS_fin]

/-- Number of inner unit precincts of `S'` (`unitPrecinctInterior p ⊆ S'`). -/
noncomputable def innerPrecinctCount (S' : Set R2) : ℕ :=
  {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S'}.ncard

/-- Unapplied definitional equation for `innerPrecinctCount`. -/
theorem innerPrecinctCount_def : innerPrecinctCount =
    fun S' : Set R2 ↦ {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S'}.ncard := by rfl

@[simp] theorem innerPrecinctCount_apply (S' : Set R2) :
    innerPrecinctCount S' = {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S'}.ncard := by rfl

/-- Number of unit precincts whose open interior intersects `S'`. -/
noncomputable def interPrecinctCount (S' : Set R2) : ℕ :=
  {p : ℤ × ℤ | (unitPrecinctInterior p ∩ S').Nonempty}.ncard

/-- Unapplied definitional equation for `interPrecinctCount`. -/
theorem interPrecinctCount_def : interPrecinctCount =
    fun S' : Set R2 ↦ {p : ℤ × ℤ | (unitPrecinctInterior p ∩ S').Nonempty}.ncard := by rfl

@[simp] theorem interPrecinctCount_apply (S' : Set R2) :
    interPrecinctCount S' = {p : ℤ × ℤ | (unitPrecinctInterior p ∩ S').Nonempty}.ncard := by rfl

private lemma volume_gridLines_eq_zero :
    volume ({x : R2 | ∃ z : ℤ, x 0 = z} ∪ {x : R2 | ∃ z : ℤ, x 1 = z}) = 0 := by
  have mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hline (i : Fin 2) (r : ℝ) : volume {x : R2 | x i = r} = 0 := by
    rw [show {x : R2 | x i = r} = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Set.pi univ (Function.update (fun _ ↦ univ) i ({r} : Set ℝ)) by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, MeasurableEquiv.toLp_symm_apply, Set.mem_pi, mem_univ,
        forall_const, Fin.forall_fin_two, Fin.isValue]
      fin_cases i <;> simp [and_comm],
      mp.measure_preimage ((MeasurableSet.univ_pi fun j ↦
        by by_cases hj : j = i <;> simp [hj]).nullMeasurableSet), volume_pi_pi]
    fin_cases i <;> simp [Fin.prod_univ_two]
  rw [show {x : R2 | ∃ z : ℤ, x 0 = z} = ⋃ z : ℤ, {x : R2 | x 0 = (z : ℝ)} by ext x; simp,
    show {x : R2 | ∃ z : ℤ, x 1 = z} = ⋃ z : ℤ, {x : R2 | x 1 = (z : ℝ)} by ext x; simp]
  exact measure_union_null (measure_iUnion_null fun z ↦ hline 0 z)
    (measure_iUnion_null fun z ↦ hline 1 z)

private lemma finite_innerPrecinct {S' : Set R2} (hbdd : IsBounded S') :
    {p : ℤ × ℤ | unitPrecinctInterior p ⊆ S'}.Finite :=
  (finite_unitPrecinct_inter_nonempty hbdd).subset fun p hp ↦
    let ⟨x, hx⟩ := nonempty_of_measure_ne_zero
      (by rw [volume_unitPrecinctInterior p]; exact one_ne_zero)
    ⟨x, unitPrecinctInterior_subset_unitPrecinct p hx, hp hx⟩

private lemma ncard_real_le_add_of_subset {A B C : Set (ℤ × ℤ)} (hB : B.Finite) (hC : C.Finite)
    (hsub : A ⊆ B ∪ C) : (A.ncard : ℝ) ≤ (B.ncard : ℝ) + (C.ncard : ℝ) := by
  exact_mod_cast (Set.ncard_le_ncard hsub (hB.union hC)).trans (Set.ncard_union_le B C)

private lemma inter_frontier_nonempty_of_not_subset {p : ℤ × ℤ} {S' : Set R2}
    (hne : (unitPrecinctInterior p ∩ S').Nonempty) (hnsub : ¬ unitPrecinctInterior p ⊆ S') :
    (unitPrecinctInterior p ∩ frontier S').Nonempty := by
  by_contra hnot; rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
  obtain ⟨x₀, hx₀p, hx₀S⟩ := hne
  have hint {x} (hxp : x ∈ unitPrecinctInterior p) (hcl : x ∈ closure S') :
      x ∈ interior S' := by
    by_contra hni; exact Set.disjoint_left.1 hnot hxp ⟨hcl, hni⟩
  have hcov : unitPrecinctInterior p ⊆ interior S' ∪ (closure S')ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure S'
    · exact Or.inl (hint hx hcl)
    · exact Or.inr hcl
  exact hnsub (((isPreconnected_unitPrecinctInterior p).subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hcov
    ⟨x₀, hx₀p, hint hx₀p (subset_closure hx₀S)⟩).trans interior_subset)

/-- Area-perimeter sandwich bounds for `innerPrecinctCount` and `interPrecinctCount`. -/
theorem section3_precinct_count_bounds {S' : Set R2} (hS'_bdd : IsBounded S')
    (hS'_jordan : TauCeti.IsJordanCurve (frontier S')) (hS'_rect : μH[1] (frontier S') ≠ ∞)
    (hS'_len : 1 < (μH[1] (frontier S')).toReal) :
    volume.real S' - 4 * (μH[1] (frontier S')).toReal ≤ (innerPrecinctCount S' : ℝ) ∧
      (innerPrecinctCount S' : ℝ) ≤ volume.real S' ∧
      volume.real S' ≤ (interPrecinctCount S' : ℝ) ∧
      (interPrecinctCount S' : ℝ) ≤ volume.real S' + 4 * (μH[1] (frontier S')).toReal := by
  have hinter_fin : {p : ℤ × ℤ | (unitPrecinctInterior p ∩ S').Nonempty}.Finite :=
    (finite_unitPrecinct_inter_nonempty hS'_bdd).subset fun p ⟨x, hxp, hxS⟩ ↦
      ⟨x, unitPrecinctInterior_subset_unitPrecinct p hxp, hxS⟩
  have hin_fin := finite_innerPrecinct hS'_bdd
  have h_in_le_area : (innerPrecinctCount S' : ℝ) ≤ volume.real S' := by
    rw [innerPrecinctCount_apply, Set.ncard_eq_toFinset_card _ hin_fin]
    exact card_inner_unitPrecincts_le_volume_real hS'_bdd.measure_lt_top.ne
      fun p hp ↦ (hin_fin.mem_toFinset).1 hp
  have h_area_le_inter : volume.real S' ≤ (interPrecinctCount S' : ℝ) := by
    let F := hinter_fin.toFinset
    let G : Set R2 := {x : R2 | ∃ z : ℤ, x 0 = z} ∪ {x : R2 | ∃ z : ℤ, x 1 = z}
    have hcov : S' ⊆ G ∪ ⋃ p ∈ F, unitPrecinctInterior p := fun x hxS ↦ by
      by_cases hxG : x ∈ G
      · exact Or.inl hxG
      · right; let p := precinctIndex x
        have hm := (mem_unitPrecinct_iff p x).1 (mem_unitPrecinct_precinctIndex x)
        have hxp : x ∈ unitPrecinctInterior p := (mem_unitPrecinctInterior_iff p x).2
          ⟨⟨lt_of_le_of_ne hm.1.1 (fun h ↦ hxG (Or.inl ⟨p.1, h.symm⟩)), hm.1.2⟩,
           ⟨lt_of_le_of_ne hm.2.1 (fun h ↦ hxG (Or.inr ⟨p.2, h.symm⟩)), hm.2.2⟩⟩
        exact mem_biUnion ((hinter_fin.mem_toFinset).2 ⟨x, hxp, hxS⟩) hxp
    have hvol : volume S' ≤ (F.card : ℝ≥0∞) := by
      refine ((measure_mono hcov).trans (measure_union_le _ _)).trans ?_
      rw [volume_gridLines_eq_zero, zero_add]
      exact (measure_biUnion_finset_le (μ := volume) F unitPrecinctInterior).trans_eq
        (by simp [volume_unitPrecinctInterior])
    rw [interPrecinctCount_apply, Set.ncard_eq_toFinset_card _ hinter_fin, measureReal_def]
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top F.card) hvol
  have hfr_fin : {p : ℤ × ℤ | (unitPrecinctInterior p ∩ frontier S').Nonempty}.Finite :=
    (finite_unitPrecinct_inter_nonempty hS'_jordan.isCompact.isBounded).subset
      fun p ⟨x, hxp, hx⟩ ↦ ⟨x, unitPrecinctInterior_subset_unitPrecinct p hxp, hx⟩
  have hreal : (interPrecinctCount S' : ℝ) ≤ (innerPrecinctCount S' : ℝ) +
      ({p : ℤ × ℤ | (unitPrecinctInterior p ∩ frontier S').Nonempty}.ncard : ℝ) := by
    rw [interPrecinctCount_apply, innerPrecinctCount_apply]
    refine ncard_real_le_add_of_subset hin_fin hfr_fin fun p hp ↦ ?_
    by_cases h : unitPrecinctInterior p ⊆ S'
    · exact Or.inl h
    · exact Or.inr (inter_frontier_nonempty_of_not_subset hp h)
  have hfr_le := card_unitPrecinctInteriors_inter_jordanCurve_le hS'_jordan hS'_rect hS'_len
  exact ⟨by linarith, h_in_le_area, h_area_le_inter, by linarith⟩

/-- Upper bound `area(S') + 4 length(∂S')` on half-open unit precincts meeting `closure S'`. -/
theorem card_closure_precincts_le {S' : Set R2} (hS'_bdd : IsBounded S')
    (hS'_jordan : TauCeti.IsJordanCurve (frontier S')) (hS'_rect : μH[1] (frontier S') ≠ ∞)
    (hS'_len : 1 < (μH[1] (frontier S')).toReal) :
    ({p : ℤ × ℤ | (unitPrecinct p ∩ closure S').Nonempty}.ncard : ℝ) ≤
      volume.real S' + 4 * (μH[1] (frontier S')).toReal := by
  have hfr_fin := finite_unitPrecinct_inter_nonempty hS'_jordan.isCompact.isBounded
  have hreal : ({p : ℤ × ℤ | (unitPrecinct p ∩ closure S').Nonempty}.ncard : ℝ) ≤
      (innerPrecinctCount S' : ℝ) +
        ({p : ℤ × ℤ | (unitPrecinct p ∩ frontier S').Nonempty}.ncard : ℝ) := by
    rw [innerPrecinctCount_apply]
    refine ncard_real_le_add_of_subset (finite_innerPrecinct hS'_bdd) hfr_fin
      fun p ⟨x₀, hp, hcl⟩ ↦ ?_
    by_cases hfr : (unitPrecinct p ∩ frontier S').Nonempty
    · exact Or.inr hfr
    · left; rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hfr
      have hx₀_int : x₀ ∈ interior S' := by
        by_contra hni; exact Set.disjoint_left.1 hfr hp ⟨hcl, hni⟩
      exact (unitPrecinctInterior_subset_unitPrecinct p).trans
        ((unitPrecinct_subset_interior_of_disjoint_frontier ⟨x₀, hp, interior_subset hx₀_int⟩
          hfr).trans interior_subset)
  linarith [(section3_precinct_count_bounds hS'_bdd hS'_jordan hS'_rect hS'_len).2.1,
    card_unitPrecincts_inter_jordanCurve_le hS'_jordan hS'_rect hS'_len]

/-! ### 2. Quantitative Concentration and Polsby-Popper Bounds -/

/-- Universal constant `64 π` in the high-probability Polsby-Popper upper bound. -/
noncomputable def mainResultConst : ℝ := 64 * Real.pi

/-- Definitional formula for `mainResultConst`. -/
theorem mainResultConst_def : mainResultConst = 64 * Real.pi := by rfl

/-- Strict positivity of `mainResultConst`. -/
theorem mainResultConst_pos : 0 < mainResultConst := by rw [mainResultConst_def]; positivity

/-- Quantitative failure-probability bound inside and outside the asymptotic scaling regime. -/
noncomputable def section3ErrorBound (κ α β : ℝ) (n : ℕ) : ℝ :=
  if 4 ≤ Real.log (n : ℝ) ∧ κ * Real.log (n : ℝ) ^ 4 < 4 * Real.pi * (n : ℝ) ∧
      2 * Real.log (n : ℝ) ≤ α * (n : ℝ) ∧ 4 ≤ (1 - 2 * α) * Real.log (n : ℝ) ∧
      1152 * Real.log (n : ℝ) ≤ β * (n : ℝ) then
    section3FailureProb κ (min (α / 4) (1 / 16)) n
  else 1

/-- Unapplied definitional equation for `section3ErrorBound`. -/
theorem section3ErrorBound_def (κ α β : ℝ) : section3ErrorBound κ α β = fun n : ℕ ↦
    if 4 ≤ Real.log (n : ℝ) ∧ κ * Real.log (n : ℝ) ^ 4 < 4 * Real.pi * (n : ℝ) ∧
        2 * Real.log (n : ℝ) ≤ α * (n : ℝ) ∧ 4 ≤ (1 - 2 * α) * Real.log (n : ℝ) ∧
        1152 * Real.log (n : ℝ) ≤ β * (n : ℝ) then
      section3FailureProb κ (min (α / 4) (1 / 16)) n
    else 1 := by rfl

@[simp] theorem section3ErrorBound_apply (κ α β : ℝ) (n : ℕ) : section3ErrorBound κ α β n =
    if 4 ≤ Real.log (n : ℝ) ∧ κ * Real.log (n : ℝ) ^ 4 < 4 * Real.pi * (n : ℝ) ∧
        2 * Real.log (n : ℝ) ≤ α * (n : ℝ) ∧ 4 ≤ (1 - 2 * α) * Real.log (n : ℝ) ∧
        1152 * Real.log (n : ℝ) ≤ β * (n : ℝ) then
      section3FailureProb κ (min (α / 4) (1 / 16)) n
    else 1 := by rfl

private lemma tendsto_log_pow_four_div_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 4 / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto (fun n : ℕ ↦ (4096 : ℝ) * Real.exp (-(Real.log (n : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (hlog_top.atTop_div_const (r := 2) (by norm_num)))).const_mul 4096
  refine squeeze_zero'
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n _; positivity) ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  set s : ℝ := Real.log (n : ℝ) / 8
  have hlog_le : Real.log (n : ℝ) ≤ 8 * Real.exp s := by
    linarith [show Real.log (n : ℝ) = 8 * s by dsimp [s]; ring, Real.add_one_le_exp s]
  have hpow : Real.log (n : ℝ) ^ 4 ≤ 4096 * Real.exp (4 * s) :=
    (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hlog_le 4).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
  have hn_eq : (n : ℝ) = Real.exp (8 * s) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hn)]; congr 1; dsimp [s]; ring
  exact (by rw [← hn_eq] : Real.log (n : ℝ) ^ 4 / (n : ℝ) =
      Real.log (n : ℝ) ^ 4 / Real.exp (8 * s)).trans_le
    ((div_le_div_of_nonneg_right hpow (Real.exp_nonneg _)).trans_eq
      (by rw [mul_div_assoc, ← Real.exp_sub]; congr 2; dsimp [s]; ring))

/-- For fixed `κ > 0`, `α ∈ (0, 1 / 2)`, and `β ∈ (0, 1)`, `section3ErrorBound κ α β n → 0`. -/
theorem tendsto_section3ErrorBound_zero {κ α β : ℝ} (hκ : 0 < κ)
    (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Filter.Tendsto (section3ErrorBound κ α β) Filter.atTop (nhds 0) := by
  have hα_pos : 0 < α := hα.1; have h12α : 0 < 1 - 2 * α := by linarith [hα.2]
  have hβ_pos : 0 < β := hβ.1
  have hmin_pos : 0 < min (α / 4) (1 / 16) := lt_min (by positivity) (by norm_num)
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : 0 < min (4 * Real.pi / κ) (min (α / 2) (β / 1152)) := by positivity
  refine (tendsto_section3FailureProb_zero hκ hmin_pos).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
    hlog_top.eventually_ge_atTop (max 4 (4 / (1 - 2 * α))),
    tendsto_log_pow_four_div_zero.eventually (gt_mem_nhds hpos)] with n hn1 hlog hpow
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h4 : 4 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog
  have h4α : 4 ≤ (1 - 2 * α) * Real.log (n : ℝ) :=
    (div_le_iff₀' h12α).mp ((le_max_right _ _).trans hlog)
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 4 :=
    (mul_one (Real.log (n : ℝ))).symm.trans_le ((mul_le_mul_of_nonneg_left
      (one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ Real.log (n : ℝ)))
      (by linarith)).trans_eq (by ring))
  have hdiv : Real.log (n : ℝ) / (n : ℝ) < min (α / 2) (β / 1152) :=
    (div_le_div_of_nonneg_right hlog_le hn_pos.le).trans_lt (hpow.trans_le (min_le_right _ _))
  rw [section3ErrorBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h4,
    by linarith [(div_lt_div_iff₀ hn_pos hκ).1 (hpow.trans_le (min_le_left _ _))],
    by linarith [(div_lt_iff₀ hn_pos).1 (hdiv.trans_le (min_le_left _ _))], h4α,
    by linarith [(div_lt_iff₀ hn_pos).1 (hdiv.trans_le (min_le_right _ _))]⟩ h]

private lemma measureReal_biUnion_le_card_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι) (f : ι → Set Ω) {B : ℝ}
    (hB : ∀ x ∈ s, P.real (f x) ≤ B) : P.real (⋃ x ∈ s, f x) ≤ (s.card : ℝ) * B := by
  have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun x _ ↦ measure_ne_top P (f x))
    (measure_biUnion_finset_le s f)
  rw [ENNReal.toReal_sum fun x _ ↦ measure_ne_top P (f x)] at hle
  exact ((show P.real (⋃ x ∈ s, f x) ≤ ∑ x ∈ s, P.real (f x) by
    simpa [measureReal_def] using hle).trans (Finset.sum_le_sum hB)).trans_eq (by simp)

private lemma pos_of_four_le_log {n : ℕ} (hlog : 4 ≤ Real.log (n : ℝ)) :
    1 ≤ n ∧ 0 < (n : ℝ) := by
  have hn1 : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    simp [hn0] at hlog; linarith
  exact ⟨hn1, Nat.cast_pos.mpr hn1⟩

private lemma ncard_add_compl_fin {n : ℕ} (M : Set (Fin n)) :
    (M.ncard : ℝ) + ((Mᶜ : Set (Fin n)).ncard : ℝ) = n := by
  have h := Set.ncard_union_eq disjoint_compl_right (Set.toFinite M) (Set.toFinite Mᶜ)
  rw [union_compl_self M, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact_mod_cast h.symm

private lemma image_smulOfNeZero {r : ℝ} (hr : r ≠ 0) (A : Set R2) :
    (Homeomorph.smulOfNeZero r hr) '' A = r • A := by
  ext y; simp [Homeomorph.smulOfNeZero, Set.mem_smul_set]

private lemma isJordanCurve_and_rect_smul {A : Set R2} {r : ℝ} (hr : 0 < r)
    (hJ : TauCeti.IsJordanCurve (frontier A)) (hrect : μH[1] (frontier A) ≠ ∞) :
    TauCeti.IsJordanCurve (frontier (r • A)) ∧ μH[1] (frontier (r • A)) ≠ ∞ := by
  have hfr₀ : frontier (r • A) = (Homeomorph.smulOfNeZero r hr.ne') '' frontier A := by
    rw [← image_smulOfNeZero hr.ne' A, (Homeomorph.smulOfNeZero r hr.ne').image_frontier A]
  refine ⟨hfr₀ ▸ hJ.image_homeomorph (Homeomorph.smulOfNeZero r hr.ne'), ?_⟩
  rw [hfr₀, image_smulOfNeZero hr.ne', Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne']
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hrect

private def goodDistrictEvent (S : Set R2) (α β : ℝ) (n : ℕ) {Ω : Type*}
    (X : Fin n → Ω → R2) (M : Set (Fin n)) : Set Ω :=
  {ω | ∀ D : Set R2, D ⊆ S → TauCeti.IsJordanCurve (frontier D) → μH[1] (frontier D) ≠ ∞ →
    IsMajorityMinority (fun i ↦ X i ω) M D → β * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) →
    polsbyPopper D ≤ mainResultConst * (1 / (1 - 2 * α)) *
      (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ)))}

private lemma section3_prob_bound_core {S : Set R2} (hS_bdd : IsBounded S)
    (hS_jordan : TauCeti.IsJordanCurve (frontier S)) (hS_rect : μH[1] (frontier S) ≠ ∞)
    (hS_pos : 0 < volume S) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ_pos : 0 < β)
    {n : ℕ} (hlog : 4 ≤ Real.log (n : ℝ))
    (hκ_lt : polsbyPopper S * Real.log (n : ℝ) ^ 4 < 4 * Real.pi * (n : ℝ))
    (hβ_log : 1152 * Real.log (n : ℝ) ≤ β * (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → R2) (M : Set (Fin n))
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P)
    {α' μ_min δ_min μ_maj δ_maj : ℝ} (hμ_min_pos : 0 < μ_min) (hδ_min0 : 0 ≤ δ_min)
    (hδ_min1 : δ_min ≤ 1) (hM_hi : (M.ncard : ℝ) * (Real.log (n : ℝ) ^ 4 / (n : ℝ)) ≤ μ_min)
    (hexp_min : Real.exp (-δ_min ^ 2 * μ_min / 3) ≤ Real.exp (-(α' / 3) * Real.log (n : ℝ) ^ 2))
    (hμ_maj_nn : 0 ≤ μ_maj) (hμ_maj_hi : μ_maj ≤ Real.log (n : ℝ) ^ 4) (hδ_maj0 : 0 ≤ δ_maj)
    (hMc_lo : μ_maj ≤ ((Mᶜ : Set (Fin n)).ncard : ℝ) * (Real.log (n : ℝ) ^ 4 / (n : ℝ)))
    (hexp_maj :
      Real.exp (-δ_maj ^ 2 * μ_maj / 3) ≤ Real.exp (-(1 / 6 : ℝ) * Real.log (n : ℝ) ^ 2))
    (hb_lo : (1 / 2) * (1 - 2 * α) * Real.log (n : ℝ) ^ 4 ≤
      (1 - δ_maj) * μ_maj - (1 + δ_min) * μ_min) :
    1 - section3FailureProb (polsbyPopper S) α' n ≤ P.real (goodDistrictEvent S α β n X M) := by
  have _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set L : ℝ := Real.log (n : ℝ); set κ : ℝ := polsbyPopper S
  have hL_pos : 0 < L := by linarith
  obtain ⟨hn1, hn_pos⟩ := pos_of_four_le_log hlog
  have hS_fin : volume S ≠ ∞ := hS_bdd.measure_lt_top.ne
  have hS_vol_pos : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin
  have hκ_pos : 0 < κ := polsbyPopper_pos hS_bdd hS_jordan hS_rect hS_pos
  set r : ℝ := Real.sqrt ((n : ℝ) / (volume.real S * L ^ 4))
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 * volume.real S = (n : ℝ) / L ^ 4 := by
    dsimp [r]; rw [Real.sq_sqrt (by positivity)]; field_simp [hS_vol_pos.ne', hL_pos.ne']
  have hinv_area : 1 / (r ^ 2 * volume.real S) = L ^ 4 / (n : ℝ) := by rw [hr_sq, one_div_div]
  let S' : Set R2 := r • S; have hS'_bdd : IsBounded S' := hS_bdd.smul₀ r
  have hS'_vol : volume.real S' = (n : ℝ) / L ^ 4 :=
    (volume_real_smul_R2 hr_pos.le S).trans hr_sq
  obtain ⟨hS'_jordan, hS'_rect⟩ := isJordanCurve_and_rect_smul hr_pos hS_jordan hS_rect
  have hS'_len_eq : (μH[1] (frontier S')).toReal =
      Real.sqrt (4 * Real.pi * (n : ℝ) / (κ * L ^ 4)) := by
    have hlen_pos : 0 < (μH[1] (frontier S')).toReal :=
      length_pos_of_isJordanCurve hS'_jordan hS'_rect
    have hpp : κ = 4 * Real.pi * ((n : ℝ) / L ^ 4) / (μH[1] (frontier S')).toReal ^ 2 := by
      have := (polsbyPopper_smul hr_pos S).symm; rwa [polsbyPopper_def S', hS'_vol] at this
    have hsq : (μH[1] (frontier S')).toReal ^ 2 = 4 * Real.pi * (n : ℝ) / (κ * L ^ 4) := by
      field_simp [hκ_pos.ne', hL_pos.ne', hlen_pos.ne'] at hpp ⊢; linarith
    rw [← hsq, Real.sqrt_sq hlen_pos.le]
  have hS'_len_gt1 : 1 < (μH[1] (frontier S')).toReal := by
    rw [hS'_len_eq]
    simpa using Real.sqrt_lt_sqrt zero_le_one ((lt_div_iff₀ (by positivity)).2 (by linarith))
  let k : ℕ := section3Subdivision n
  obtain ⟨hk2, hk_lo, hk_hi⟩ := section3Subdivision_bounds hlog
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let μ_blk : ℝ := L ^ 4 / (k : ℝ) ^ 2; let c : ℝ := (3 / 2) * μ_blk
  let a : ℝ := (1 + δ_min) * μ_min; let z_lo : ℝ := (1 - δ_maj) * μ_maj; let b : ℝ := z_lo - a
  have hμ_blk_lo : 12 * L ≤ μ_blk := by
    dsimp [μ_blk]; rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hk_hi (by positivity : 0 ≤ 12 * L),
      show 12 * L * (L ^ 3 / 12) = L ^ 4 by ring]
  have hc_hi : c ≤ 72 * L := by
    dsimp [c, μ_blk]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hk_lo (by positivity : 0 ≤ 72 * L),
      show 72 * L * (L ^ 3 / 48) = (3 / 2) * L ^ 4 by ring]
  have hc_pos : 0 < c := by positivity
  have ha_pos : 0 < a := by positivity
  have h12α : 0 < 1 - 2 * α := by linarith [hα.2]
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  have hz_hi : z_lo ≤ L ^ 4 :=
    (mul_le_of_le_one_left hμ_maj_nn (by linarith)).trans hμ_maj_hi
  have hPcl_fin := finite_unitPrecinct_inter_nonempty hS'_bdd.closure
  let P_cl := hPcl_fin.toFinset; let B_cl := P_cl.biUnion (precinctCensusBlocks k)
  have hPin_fin := finite_innerPrecinct hS'_bdd; let P_in := hPin_fin.toFinset
  have hPcl_card : (P_cl.card : ℝ) ≤ section3PrecinctBound κ n := by
    have hc_eq : (P_cl.card : ℝ) =
        ({p : ℤ × ℤ | (unitPrecinct p ∩ closure S').Nonempty}.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card _ hPcl_fin).symm
    rw [hc_eq, section3PrecinctBound_apply]
    simpa [hS'_vol, hS'_len_eq, L, κ] using
      card_closure_precincts_le hS'_bdd hS'_jordan hS'_rect hS'_len_gt1
  have hBcl_card : (B_cl.card : ℝ) ≤ section3PrecinctBound κ n * (L ^ 3 / 12) := by
    have hnat : B_cl.card ≤ P_cl.card * k ^ 2 :=
      (Finset.card_biUnion_le).trans_eq (by simp [card_precinctCensusBlocks])
    exact (show (B_cl.card : ℝ) ≤ P_cl.card * (k : ℝ) ^ 2 by exact_mod_cast hnat).trans
      (mul_le_mul hPcl_card hk_hi (by positivity) ((Nat.cast_nonneg P_cl.card).trans hPcl_card))
  have hPin_card : (P_in.card : ℝ) ≤ (n : ℝ) / L ^ 4 := by
    have hc_eq : (P_in.card : ℝ) = innerPrecinctCount S' := by
      rw [innerPrecinctCount_apply]; exact_mod_cast (Set.ncard_eq_toFinset_card _ hPin_fin).symm
    rw [hc_eq, ← hS'_vol]
    exact (section3_precinct_count_bounds hS'_bdd hS'_jordan hS'_rect hS'_len_gt1).2.1
  let E_out : Set Ω := {ω | ¬ ∀ i : Fin n, X i ω ∈ closure S}
  let E_blk : Set Ω := ⋃ q ∈ B_cl,
    {ω | c < ({i : Fin n | i ∈ (univ : Set (Fin n)) ∧ r • X i ω ∈ censusBlock k q}.ncard : ℝ)}
  let E_min : Set Ω := ⋃ p ∈ P_cl,
    {ω | a < ({i : Fin n | i ∈ M ∧ r • X i ω ∈ unitPrecinct p}.ncard : ℝ)}
  let E_maj : Set Ω := ⋃ p ∈ P_in,
    {ω | ({i : Fin n | i ∈ (Mᶜ : Set (Fin n)) ∧ r • X i ω ∈ unitPrecinct p}.ncard : ℝ) < z_lo}
  let E_bad : Set Ω := E_out ∪ E_blk ∪ E_min ∪ E_maj
  have hE_out_zero : P E_out = 0 :=
    ae_iff.1 (ae_forall_mem_closure_of_isUniform hS_pos hS_fin h_indep h_unif)
  have hnm_bad : NullMeasurableSet E_bad P :=
    (((NullMeasurableSet.of_null hE_out_zero).union
      (B_cl.nullMeasurableSet_biUnion fun q _ ↦ nullMeasurableSet_ncard_hit_gt r c
        (measurableSet_censusBlock k q) univ fun i _ ↦ (h_unif i).aemeasurable)).union
      (P_cl.nullMeasurableSet_biUnion fun p _ ↦ nullMeasurableSet_ncard_hit_gt r a
        (measurableSet_unitPrecinct p) M fun i _ ↦ (h_unif i).aemeasurable)).union
      (P_in.nullMeasurableSet_biUnion fun p _ ↦ nullMeasurableSet_ncard_hit_lt r z_lo
        (measurableSet_unitPrecinct p) Mᶜ fun i _ ↦ (h_unif i).aemeasurable)
  have hP_blk : P.real E_blk ≤ section3PrecinctBound κ n * (L ^ 3 / 12) * (2 / (n : ℝ)) := by
    refine (measureReal_biUnion_le_card_mul B_cl _ (B := 2 / (n : ℝ)) fun q _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_right hBcl_card (by positivity))
    rw [show c = (1 + (1 / 2 : ℝ)) * μ_blk by dsimp [c]; ring]
    refine (ncard_hit_censusBlock_gt_prob_le_exp_div_three hS_pos hS_fin hr_pos hk_pos q
      h_indep h_unif univ (by positivity) ?_ (by norm_num) (by norm_num)).trans
      (exp_censusBlock_chernoff_le_two_div hn1 hμ_blk_lo)
    rw [show ((univ : Set (Fin n)).ncard : ℝ) = n by simp, mul_assoc ((k : ℝ) ^ 2), hr_sq]
    dsimp [μ_blk]; field_simp [hn_pos.ne', hk_real_pos.ne', hL_pos.ne']; exact le_rfl
  have hP_min : P.real E_min ≤ section3PrecinctBound κ n * (2 * Real.exp (-(α' / 3) * L ^ 2)) :=
    (measureReal_biUnion_le_card_mul P_cl _ (B := 2 * Real.exp (-(α' / 3) * L ^ 2)) fun p _ ↦
      ((ncard_hit_unitPrecinct_gt_prob_le_exp_div_three hS_pos hS_fin hr_pos p h_indep h_unif
        M hμ_min_pos.le (by rwa [hinv_area]) hδ_min0 hδ_min1).trans hexp_min).trans
        (by linarith [Real.exp_pos (-(α' / 3) * L ^ 2)])).trans
      (mul_le_mul_of_nonneg_right hPcl_card (by positivity))
  have hP_maj : P.real E_maj ≤ ((n : ℝ) / L ^ 4) * (2 * Real.exp (-(1 / 6 : ℝ) * L ^ 2)) :=
    (measureReal_biUnion_le_card_mul P_in _ (B := 2 * Real.exp (-(1 / 6 : ℝ) * L ^ 2))
      fun p hp ↦ ((ncard_hit_lt_inner_precinct_prob_le_exp_div_three hS_pos hS_fin hr_pos
        ((hPin_fin.mem_toFinset).1 hp) h_indep h_unif Mᶜ hμ_maj_nn (by rwa [hinv_area])
        hδ_maj0).trans hexp_maj).trans
        (by linarith [Real.exp_pos (-(1 / 6 : ℝ) * L ^ 2)])).trans
      (mul_le_mul_of_nonneg_right hPin_card (by positivity))
  have hP_bad : P.real E_bad ≤ section3FailureProb κ α' n := by
    have hE_out_real : P.real E_out = 0 := by simp [measureReal_def, hE_out_zero]
    have hu1 := measureReal_union_le (μ := P) (E_out ∪ E_blk ∪ E_min) E_maj
    have hu2 := measureReal_union_le (μ := P) (E_out ∪ E_blk) E_min
    have hu3 := measureReal_union_le (μ := P) E_out E_blk
    rw [section3FailureProb_apply]
    dsimp only [E_bad, L, κ] at hu1 hu2 hu3 hP_blk hP_min hP_maj ⊢; linarith
  have hgood_sub : E_badᶜ ⊆ goodDistrictEvent S α β n X M := by
    intro ω hω D hDS hD_jordan hD_rect hD_mm hd_lo
    simp only [E_bad, mem_compl_iff, mem_union, not_or] at hω
    obtain ⟨⟨⟨hω_cl, hω_blk⟩, hω_min⟩, hω_maj⟩ := hω
    rw [Set.mem_ofPred_eq, not_not] at hω_cl
    let loc' : Fin n → R2 := fun i ↦ r • X i ω
    have hloc'_cl (i : Fin n) : loc' i ∈ closure S' := by
      have hcl := (Homeomorph.smulOfNeZero r hr_pos.ne').image_closure S
      rw [image_smulOfNeZero, image_smulOfNeZero] at hcl
      rw [← hcl, ← image_smulOfNeZero hr_pos.ne']; exact ⟨X i ω, hω_cl i, rfl⟩
    have h_min_cap (p : ℤ × ℤ) :
        ({i : Fin n | i ∈ M ∧ loc' i ∈ unitPrecinct p}.ncard : ℝ) ≤ a := by
      by_cases hp : p ∈ P_cl
      · exact not_lt.1 fun h ↦ hω_min (mem_biUnion hp h)
      · have hemp : {i : Fin n | i ∈ M ∧ loc' i ∈ unitPrecinct p} = ∅ := by
          ext i; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun _ hm ↦ hp ((hPcl_fin.mem_toFinset).2 ⟨loc' i, hm, hloc'_cl i⟩)
        rw [hemp, Set.ncard_empty, Nat.cast_zero]; exact ha_pos.le
    have h_maj_gap (p : ℤ × ℤ) (hp_sub : unitPrecinctInterior p ⊆ S') :
        ({i : Fin n | i ∈ M ∧ loc' i ∈ unitPrecinct p}.ncard : ℝ) + b ≤
          ({i : Fin n | i ∉ M ∧ loc' i ∈ unitPrecinct p}.ncard : ℝ) := by
      have hz_le : z_lo ≤ ({i : Fin n | i ∉ M ∧ loc' i ∈ unitPrecinct p}.ncard : ℝ) :=
        not_lt.1 fun h ↦ hω_maj (mem_biUnion ((hPin_fin.mem_toFinset).2 hp_sub) h)
      have hmin_le := h_min_cap p; dsimp only [b]; linarith
    have h_blk_cap (q : ℤ × ℤ) : ({i : Fin n | loc' i ∈ censusBlock k q}.ncard : ℝ) ≤ c := by
      rcases ({i : Fin n | loc' i ∈ censusBlock k q}).eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
      · rw [hemp, Set.ncard_empty, Nat.cast_zero]; exact hc_pos.le
      · have hq_mem : q ∈ B_cl := Finset.mem_biUnion.2 ⟨precinctIndex (loc' i₀),
          (hPcl_fin.mem_toFinset).2
            ⟨loc' i₀, mem_unitPrecinct_precinctIndex (loc' i₀), hloc'_cl i₀⟩,
          (eq_censusBlockIndex_of_mem_censusBlock hk_pos hi₀) ▸
            mem_precinctCensusBlocks_of_mem_unitPrecinct hk_pos
              (mem_unitPrecinct_precinctIndex (loc' i₀))⟩
        exact (show {i : Fin n | i ∈ (univ : Set (Fin n)) ∧ r • X i ω ∈ censusBlock k q} =
          {i : Fin n | loc' i ∈ censusBlock k q} by ext i; simp [loc']) ▸
          not_lt.1 fun h ↦ hω_blk (mem_biUnion hq_mem h)
    let D' : Set R2 := r • D
    obtain ⟨hD'_jordan, hD'_rect⟩ := isJordanCurve_and_rect_smul hr_pos hD_jordan hD_rect
    have hset_eq (Q : Fin n → Prop) :
        {i : Fin n | Q i ∧ loc' i ∈ D'} = {i : Fin n | Q i ∧ X i ω ∈ D} := by
      ext i; simp [loc', D', smul_mem_smul_set_iff₀ hr_pos.ne']
    have htot_eq : {i : Fin n | loc' i ∈ D'} = {i : Fin n | X i ω ∈ D} := by
      simpa using hset_eq fun _ ↦ True
    have hD'_mm : IsMajorityMinority loc' M D' := by
      rw [isMajorityMinority_iff, hset_eq, hset_eq]
      exact (isMajorityMinority_iff _ M D).1 hD_mm
    set d : ℝ := ({i : Fin n | X i ω ∈ D}.ncard : ℝ)
    have hmf := model_free hk_pos ha_pos hb_pos hc_pos S' loc' M h_min_cap h_maj_gap h_blk_cap
      (Set.smul_set_mono hDS) ((hS_bdd.subset hDS).smul₀ r) hD'_jordan hD'_rect hD'_mm
      (by rw [htot_eq]; change 4 * c < d; linarith)
    rw [polsbyPopper_smul hr_pos D, htot_eq] at hmf
    have hab_le : (a + b) / b ≤ 2 / (1 - 2 * α) := by
      rw [show a + b = z_lo by dsimp [b]; ring, div_le_div_iff₀ hb_pos h12α]
      linarith [mul_le_mul_of_nonneg_right hz_hi h12α.le]
    have hsqrt_ge4 : 4 ≤ Real.sqrt (d / c) := (Real.le_sqrt (by norm_num) (by positivity)).2
      ((le_div_iff₀ hc_pos).2 (by linarith))
    have hc_le_sq : c ≤ (2 * L ^ 2 / (k : ℝ)) ^ 2 := by
      rw [show (2 * L ^ 2 / (k : ℝ)) ^ 2 = 4 * (L ^ 4 / (k : ℝ) ^ 2) by ring]
      dsimp [c, μ_blk]; linarith [show 0 ≤ L ^ 4 / (k : ℝ) ^ 2 by positivity]
    have hdc_lo : (Real.sqrt (β * (n : ℝ)) * (k : ℝ) / (2 * L ^ 2)) ^ 2 ≤ d / c :=
      (by rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hk_real_pos.ne',
            hL_pos.ne'] : (Real.sqrt (β * (n : ℝ)) * (k : ℝ) / (2 * L ^ 2)) ^ 2 =
          β * (n : ℝ) / (2 * L ^ 2 / (k : ℝ)) ^ 2).trans_le
        ((div_le_div_of_nonneg_right hd_lo (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hc_pos hc_le_sq))
    have hsqrt_dc_lo : Real.sqrt (β * (n : ℝ)) * (k : ℝ) / (2 * L ^ 2) ≤ Real.sqrt (d / c) := by
      have := Real.sqrt_le_sqrt hdc_lo; rwa [Real.sqrt_sq (by positivity)] at this
    have hβn_pos : 0 < Real.sqrt (β * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hk_div_le : (k : ℝ) / (Real.sqrt (d / c) - 2) ≤
        4 * (L ^ 2 / Real.sqrt (β * (n : ℝ))) :=
      ((div_le_div_of_nonneg_left hk_real_pos.le (by positivity) (by linarith :
          (1 / 2) * Real.sqrt (d / c) ≤ Real.sqrt (d / c) - 2)).trans
        (div_le_div_of_nonneg_left hk_real_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_dc_lo (by norm_num)))).trans_eq
        (by field_simp [hk_real_pos.ne', hL_pos.ne', hβn_pos.ne']; ring)
    exact (hmf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hab_le (by positivity)) hk_div_le
      (div_nonneg hk_real_pos.le (by linarith)) (by positivity))).trans_eq
      (by rw [mainResultConst_def]; ring)
  have hcompl : P.real E_badᶜ = 1 - P.real E_bad := probReal_compl_eq_one_sub₀ hnm_bad
  have hmono : P.real E_badᶜ ≤ P.real (goodDistrictEvent S α β n X M) :=
    measureReal_mono hgood_sub
  linarith

/-- Quantitative high-probability Polsby-Popper upper bound allowing integer rounding
`|(M.ncard : ℝ) - α * n| ≤ 1` of the minority size. -/
theorem main_result_quantitative {S : Set R2} (hS_bdd : IsBounded S)
    (hS_jordan : TauCeti.IsJordanCurve (frontier S)) (hS_rect : μH[1] (frontier S) ≠ ∞)
    (hS_pos : 0 < volume S) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin n → Ω → R2) (M : Set (Fin n)) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P)
    (hM : |(M.ncard : ℝ) - α * (n : ℝ)| ≤ 1) :
    1 - section3ErrorBound (polsbyPopper S) α β n ≤
      P.real {ω | ∀ D : Set R2, D ⊆ S → TauCeti.IsJordanCurve (frontier D) →
        μH[1] (frontier D) ≠ ∞ → IsMajorityMinority (fun i ↦ X i ω) M D →
        β * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) →
        polsbyPopper D ≤ mainResultConst * (1 / (1 - 2 * α)) *
          (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ)))} := by
  by_cases hreg : 4 ≤ Real.log (n : ℝ) ∧
      polsbyPopper S * Real.log (n : ℝ) ^ 4 < 4 * Real.pi * (n : ℝ) ∧
      2 * Real.log (n : ℝ) ≤ α * (n : ℝ) ∧ 4 ≤ (1 - 2 * α) * Real.log (n : ℝ) ∧
      1152 * Real.log (n : ℝ) ≤ β * (n : ℝ)
  · rw [section3ErrorBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
    obtain ⟨hlog, hκ_lt, h2α, h4α, h1152⟩ := hreg
    set L : ℝ := Real.log (n : ℝ); have hL_pos : 0 < L := by linarith
    have hn_pos : (0 : ℝ) < n := (pos_of_four_le_log hlog).2
    have hα_pos : 0 < α := hα.1; have h1_α : 0 < 1 - α := by linarith [hα.2]
    let α' : ℝ := min (α / 4) (1 / 16)
    let μ_min : ℝ := (1 + 1 / (2 * L)) * α * L ^ 4; let δ_min : ℝ := 1 / (2 * L)
    let μ_maj : ℝ := (1 - 1 / (2 * L)) * (1 - α) * L ^ 4; let δ_maj : ℝ := 3 / (2 * L)
    have h18 : 1 / (2 * L) ≤ 1 / 8 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    have h1_sub_min_ge : (7 / 8 : ℝ) ≤ 1 - 1 / (2 * L) := by linarith
    have hM_le : (M.ncard : ℝ) ≤ (1 + 1 / (2 * L)) * α * (n : ℝ) := by
      have : 1 ≤ α * (n : ℝ) / (2 * L) := (le_div_iff₀ (by positivity)).2 (by linarith)
      linarith [(abs_le.1 hM).2,
        show (1 + 1 / (2 * L)) * α * (n : ℝ) = α * (n : ℝ) + α * (n : ℝ) / (2 * L) by ring]
    have hM_hi : (M.ncard : ℝ) * (L ^ 4 / (n : ℝ)) ≤ μ_min :=
      (mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq
        (by dsimp [μ_min]; field_simp [hn_pos.ne'])
    have hMc_ge : (1 - 1 / (2 * L)) * (1 - α) * (n : ℝ) ≤ ((Mᶜ : Set (Fin n)).ncard : ℝ) := by
      have h2L : 2 * L ≤ (1 - α) * (n : ℝ) :=
        h2α.trans (mul_le_mul_of_nonneg_right (by linarith [hα.2]) hn_pos.le)
      have : 1 ≤ (1 - α) * (n : ℝ) / (2 * L) := (le_div_iff₀ (by positivity)).2 (by linarith)
      linarith [(abs_le.1 hM).2, ncard_add_compl_fin M,
        show (1 - 1 / (2 * L)) * (1 - α) * (n : ℝ) =
          (n : ℝ) - α * (n : ℝ) - (1 - α) * (n : ℝ) / (2 * L) by ring]
    have hMc_lo : μ_maj ≤ ((Mᶜ : Set (Fin n)).ncard : ℝ) * (L ^ 4 / (n : ℝ)) :=
      (by dsimp [μ_maj]; field_simp [hn_pos.ne'] : μ_maj =
        ((1 - 1 / (2 * L)) * (1 - α) * (n : ℝ)) * (L ^ 4 / (n : ℝ))).trans_le
        (mul_le_mul_of_nonneg_right hMc_ge (by positivity))
    have hexp_min : Real.exp (-δ_min ^ 2 * μ_min / 3) ≤ Real.exp (-(α' / 3) * L ^ 2) := by
      rw [show -δ_min ^ 2 * μ_min / 3 = -((1 + 1 / (2 * L)) * α / 12) * L ^ 2 by
        dsimp [δ_min, μ_min]; field_simp [hL_pos.ne']; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_left (α / 4) (1 / 16), sq_nonneg L,
        show 0 ≤ (1 / (2 * L)) * α * L ^ 2 by positivity])
    have hexp_maj : Real.exp (-δ_maj ^ 2 * μ_maj / 3) ≤ Real.exp (-(1 / 6 : ℝ) * L ^ 2) := by
      rw [show -δ_maj ^ 2 * μ_maj / 3 = -(3 / 4 * ((1 - 1 / (2 * L)) * (1 - α))) * L ^ 2 by
        dsimp [δ_maj, μ_maj]; field_simp [hL_pos.ne']; ring]
      have h716 : (7 / 16 : ℝ) ≤ (1 - 1 / (2 * L)) * (1 - α) := by nlinarith [hα.2]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg L])
    have hμ_maj_hi : μ_maj ≤ L ^ 4 := by
      dsimp [μ_maj]; exact mul_le_of_le_one_left (by positivity)
        (by nlinarith [show 0 ≤ 1 / (2 * L) by positivity])
    have hb_lo : (1 / 2) * (1 - 2 * α) * L ^ 4 ≤ (1 - δ_maj) * μ_maj - (1 + δ_min) * μ_min := by
      have hid : (1 - δ_maj) * μ_maj - (1 + δ_min) * μ_min - (1 / 2) * (1 - 2 * α) * L ^ 4 =
          (((1 / 2) * ((1 - 2 * α) * L - 4) + α) * L + (3 - 4 * α) / 4) * L ^ 2 := by
        dsimp [δ_maj, μ_maj, δ_min, μ_min]; field_simp [hL_pos.ne']; ring
      linarith [mul_nonneg (add_nonneg (mul_nonneg (by linarith :
          0 ≤ (1 / 2) * ((1 - 2 * α) * L - 4) + α) hL_pos.le)
        (by linarith [hα.2] : 0 ≤ (3 - 4 * α) / 4)) (sq_nonneg L)]
    exact section3_prob_bound_core hS_bdd hS_jordan hS_rect hS_pos hα hβ.1 hlog hκ_lt h1152
      P X M h_indep h_unif (by positivity) (by positivity) (by dsimp [δ_min]; linarith)
      hM_hi hexp_min (by positivity) hμ_maj_hi (by positivity) hMc_lo hexp_maj hb_lo
  · rw [section3ErrorBound_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hreg, sub_self]
    exact measureReal_nonneg

/-- Exact-parameter specialization of the quantitative Polsby-Popper bound when
`(M.ncard : ℝ) = α * n`, giving `1 - section3FailureProb (polsbyPopper S) α n`. -/
theorem main_result_exact_prob_bound {S : Set R2} (hS_bdd : IsBounded S)
    (hS_jordan : TauCeti.IsJordanCurve (frontier S)) (hS_rect : μH[1] (frontier S) ≠ ∞)
    (hS_pos : 0 < volume S) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hlog : 4 ≤ Real.log (n : ℝ))
    (hκ_lt : polsbyPopper S * Real.log (n : ℝ) ^ 4 < 4 * Real.pi * (n : ℝ))
    (hα_log : 2 ≤ (1 - 2 * α) * Real.log (n : ℝ))
    (hβ_log : 1152 * Real.log (n : ℝ) ≤ β * (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → R2) (M : Set (Fin n))
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P)
    (hM : (M.ncard : ℝ) = α * (n : ℝ)) :
    1 - section3FailureProb (polsbyPopper S) α n ≤
      P.real {ω | ∀ D : Set R2, D ⊆ S → TauCeti.IsJordanCurve (frontier D) →
        μH[1] (frontier D) ≠ ∞ → IsMajorityMinority (fun i ↦ X i ω) M D →
        β * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) →
        polsbyPopper D ≤ mainResultConst * (1 / (1 - 2 * α)) *
          (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ)))} := by
  set L : ℝ := Real.log (n : ℝ); have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < n := (pos_of_four_le_log hlog).2
  have hα_pos : 0 < α := hα.1; have h1_α : 0 ≤ 1 - α := by linarith [hα.2]
  have hMc : ((Mᶜ : Set (Fin n)).ncard : ℝ) = (1 - α) * (n : ℝ) := by
    linarith [ncard_add_compl_fin M, hM, show (1 - α) * (n : ℝ) = (n : ℝ) - α * (n : ℝ) by ring]
  have hb_lo : (1 / 2) * (1 - 2 * α) * L ^ 4 ≤
      (1 - 1 / L) * ((1 - α) * L ^ 4) - (1 + 1 / L) * (α * L ^ 4) := by
    rw [show (1 - 1 / L) * ((1 - α) * L ^ 4) - (1 + 1 / L) * (α * L ^ 4) =
        (1 - 2 * α) * L ^ 4 - L ^ 3 by
      simpa [mul_assoc] using section3_majority_surplus_eq (α := α) hL_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hα_log (by positivity : 0 ≤ (1 / 2) * L ^ 3),
      show (1 - 2 * α) * L * ((1 / 2) * L ^ 3) = (1 / 2) * (1 - 2 * α) * L ^ 4 by ring]
  exact section3_prob_bound_core hS_bdd hS_jordan hS_rect hS_pos hα hβ.1 hlog hκ_lt hβ_log
    P X M h_indep h_unif (by positivity) (by positivity) ((div_le_one hL_pos).2 (by linarith))
    (by rw [hM]; field_simp [hn_pos.ne']; exact le_rfl)
    (le_of_eq (congrArg Real.exp (by dsimp [L]; field_simp [hL_pos.ne']))) (by positivity)
    (mul_le_of_le_one_left (by positivity) (by linarith)) (by positivity)
    (by rw [hMc]; field_simp [hn_pos.ne']; exact le_rfl)
    (exp_inner_precinct_chernoff_le hα.2.le hL_pos.ne') hb_lo

/-! ### 3. Main High-Probability Polsby-Popper Theorem and Asymptotic Corollaries -/

/-- **Main high-probability Polsby-Popper theorem**: universal constant `c₀ > 0` and error
function `o(κ, α, β, n) → 0` bounding `PP(D) ≤ c₀ * (1 / (1 - 2 α)) * (log^2 n / √(β n))`
simultaneously across all majority-minority districts `D ⊆ S` with at least `β n` draws. -/
theorem main_result :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ o : ℝ → ℝ → ℝ → ℕ → ℝ,
      (∀ κ : ℝ, 0 < κ → ∀ α ∈ Ioo (0 : ℝ) (1 / 2), ∀ β ∈ Ioo (0 : ℝ) 1,
        Filter.Tendsto (o κ α β) Filter.atTop (nhds 0)) ∧
      ∀ (S : Set R2), IsBounded S → TauCeti.IsJordanCurve (frontier S) →
        μH[1] (frontier S) ≠ ∞ → 0 < volume S →
        ∀ α ∈ Ioo (0 : ℝ) (1 / 2), ∀ β ∈ Ioo (0 : ℝ) 1,
        ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
          (X : Fin n → Ω → R2) (M : Set (Fin n)),
          ProbabilityTheory.iIndepFun X P →
          (∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) →
          |(M.ncard : ℝ) - α * (n : ℝ)| ≤ 1 →
          1 - o (polsbyPopper S) α β n ≤
            P.real {ω | ∀ D : Set R2, D ⊆ S → TauCeti.IsJordanCurve (frontier D) →
              μH[1] (frontier D) ≠ ∞ → IsMajorityMinority (fun i ↦ X i ω) M D →
              β * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) →
              polsbyPopper D ≤ c₀ * (1 / (1 - 2 * α)) *
                (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ)))} :=
  ⟨mainResultConst, mainResultConst_pos, section3ErrorBound,
    fun _ hκ _ hα _ hβ ↦ tendsto_section3ErrorBound_zero hκ hα hβ,
    fun _ hS_bdd hS_jordan hS_rect hS_pos _ hα _ hβ n _ _ P X M h_indep h_unif hM ↦
      main_result_quantitative hS_bdd hS_jordan hS_rect hS_pos hα hβ n P X M h_indep h_unif hM⟩

/-- Exact-fraction corollary of `main_result_quantitative` when `(M.ncard : ℝ) = α * n`. -/
theorem main_result_exact {S : Set R2} (hS_bdd : IsBounded S)
    (hS_jordan : TauCeti.IsJordanCurve (frontier S)) (hS_rect : μH[1] (frontier S) ≠ ∞)
    (hS_pos : 0 < volume S) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin n → Ω → R2) (M : Set (Fin n)) (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P)
    (hM : (M.ncard : ℝ) = α * (n : ℝ)) :
    1 - section3ErrorBound (polsbyPopper S) α β n ≤
      P.real {ω | ∀ D : Set R2, D ⊆ S → TauCeti.IsJordanCurve (frontier D) →
        μH[1] (frontier D) ≠ ∞ → IsMajorityMinority (fun i ↦ X i ω) M D →
        β * (n : ℝ) ≤ ({i : Fin n | X i ω ∈ D}.ncard : ℝ) →
        polsbyPopper D ≤ mainResultConst * (1 / (1 - 2 * α)) *
          (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ)))} :=
  main_result_quantitative hS_bdd hS_jordan hS_rect hS_pos hα hβ n P X M h_indep h_unif
    (by simp [hM])

/-- Asymptotic probability-`1` convergence along any sequence `(Ω n, P n, X n, M n)` of `n`
independent uniform draws from `S` with `||M n| - α n| ≤ 1`. -/
theorem main_result_tendsto {S : Set R2} (hS_bdd : IsBounded S)
    (hS_jordan : TauCeti.IsJordanCurve (frontier S)) (hS_rect : μH[1] (frontier S) ≠ ∞)
    (hS_pos : 0 < volume S) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : ∀ n, Fin n → Ω n → R2) (M : ∀ n, Set (Fin n))
    (h_indep : ∀ n, ProbabilityTheory.iIndepFun (X n) (P n))
    (h_unif : ∀ n (i : Fin n), MeasureTheory.pdf.IsUniform (X n i) S (P n))
    (hM : ∀ n, |((M n).ncard : ℝ) - α * (n : ℝ)| ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (P n).real {ω | ∀ D : Set R2, D ⊆ S → TauCeti.IsJordanCurve (frontier D) →
        μH[1] (frontier D) ≠ ∞ → IsMajorityMinority (fun i ↦ X n i ω) (M n) D →
        β * (n : ℝ) ≤ ({i : Fin n | X n i ω ∈ D}.ncard : ℝ) →
        polsbyPopper D ≤ mainResultConst * (1 / (1 - 2 * α)) *
          (Real.log (n : ℝ) ^ 2 / Real.sqrt (β * (n : ℝ)))})
      Filter.atTop (nhds 1) := by
  have hκ_pos : 0 < polsbyPopper S := polsbyPopper_pos hS_bdd hS_jordan hS_rect hS_pos
  have hlo : Filter.Tendsto
      (fun n : ℕ ↦ 1 - section3ErrorBound (polsbyPopper S) α β n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_section3ErrorBound_zero hκ_pos hα hβ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n ↦ main_result_quantitative hS_bdd hS_jordan hS_rect hS_pos hα hβ n
      (P n) (X n) (M n) (h_indep n) (h_unif n) (hM n)) fun n ↦ ?_
  have _ : IsProbabilityMeasure (P n) := (h_indep n).isProbabilityMeasure
  exact measureReal_le_one

end Papers.arxiv_2408_05832

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16590.CausalStationarity

/-!
# Uniqueness of Stationary Max-ARMA(p, q) Processes and Remark 1

Necessity of `α_i < 1`, almost-sure uniqueness of any stationary solution to the `Max-ARMA(p, q)`
recursion, innovation scale identification `γ = gammaParam hp α β σ`, the exact Remark 1
stationarity-and-margin characterization, and the `Max-ARMA(1, 0)` specialization (Eq. (2.4)).

## Main declarations

* `Papers.«arxiv-2403.16590».isStationaryMaxArmaCoeffs_of_isMaxArmaProcess`: necessity of
  `α_i < 1` for any `Max-ARMA(p, q)` process with identically distributed marginals.
* `Papers.«arxiv-2403.16590».ae_eq_causalMaxArma_of_isMaxArmaProcess`: almost-sure coincidence
  with `causalMaxArma`.
* `Papers.«arxiv-2403.16590».isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess`,
  `Papers.«arxiv-2403.16590».remark1_stationary_frechet_iff`: Remark 1 equivalence.
* `Papers.«arxiv-2403.16590».gammaParam_one_zero_mem_Ioo`: Eq. (2.4) `γ = 1 - α₁ ∈ (0, 1)`.

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/marginal.tex` (`\label{Max-ARMA:rmk::gamma}`, `\label{Max-ARMA:eq::gamma}`,
  `\label{Max-ARMA:eq:gamma_Max-ARMA10}`): all declarations in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

private lemma frechet_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {γ : ℝ}
    (hZ : HasLaw Z (frechetScaleMeasure 1 γ) P) : ∀ᵐ ω ∂P, 0 < Z ω := by
  have hr : P.real {ω | Z ω ≤ 0} = 0 := by
    rw [hZ.measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
    change (frechetScaleMeasure 1 γ).real (Iic 0) = 0
    rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]
  have hz : P {ω | ¬ 0 < Z ω} = 0 := by
    simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hr
  exact ae_iff.mpr hz

/-- Any `Max-ARMA(p, q)` process with identically distributed marginals must satisfy
`IsStationaryMaxArmaCoeffs` (`α_i < 1` for all `i`). -/
theorem isStationaryMaxArmaCoeffs_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} {γ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ)
    (hident : ∀ t : ℤ, IdentDistrib (X t) (X 0) P P) :
    IsStationaryMaxArmaCoeffs hp α β := by
  rw [isMaxArmaProcess_iff] at hX
  obtain ⟨hP, hc, hγ, _, hZ, _, hrec, hindXZ⟩ := hX
  rw [isMaxArmaRecursion_iff] at hrec
  let _ : IsProbabilityMeasure P := hP
  have hXpos : ∀ᵐ ω ∂P, 0 < X 0 ω := by
    have hZ0 : ∀ᵐ ω ∂P, 0 < Z 0 ω := frechet_ae_pos (hZ 0)
    filter_upwards [hrec 0, hZ0] with ω hω hz
    have hle : β 0 * Z (0 - (0 : Fin (q + 1)).1) ω ≤ X 0 ω := by
      rw [hω]
      exact le_max_of_le_right (Finset.le_sup'
        (f := fun j : Fin (q + 1) ↦ β j * Z (0 - j.1) ω) (Finset.mem_univ 0))
    rw [hc.beta_zero, Fin.val_zero, Nat.cast_zero, sub_zero, one_mul] at hle
    exact lt_of_lt_of_le hz hle
  have htend : Tendsto (fun M : ℕ ↦ P.real {ω | X 0 ω ≤ (M : ℝ)}) atTop (𝓝 1) := by
    have hunion : (⋃ M : ℕ, {ω | X 0 ω ≤ (M : ℝ)}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (X 0 ω)
    have hmono : Monotone (fun M : ℕ ↦ {ω | X 0 ω ≤ (M : ℝ)}) :=
      fun m n hmn ω (hω : X 0 ω ≤ m) ↦ hω.trans (Nat.cast_le.mpr hmn)
    have ht_enn : Tendsto (fun M : ℕ ↦ P {ω | X 0 ω ≤ (M : ℝ)}) atTop
        (𝓝 (P (⋃ M : ℕ, {ω | X 0 ω ≤ (M : ℝ)}))) :=
      tendsto_measure_iUnion_atTop hmono
    rw [hunion, measure_univ] at ht_enn
    have ht := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht_enn
    simpa [measureReal_def, Function.comp_def] using ht
  obtain ⟨M, hM_pos, hMP⟩ : ∃ M : ℕ, 0 < M ∧ 0 < P.real {ω | X 0 ω ≤ (M : ℝ)} := by
    have hev : ∀ᶠ M : ℕ in atTop, (1 / 2 : ℝ) < P.real {ω | X 0 ω ≤ (M : ℝ)} :=
      htend.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨max N 1, by omega, lt_trans (by norm_num) (hN (max N 1) (le_max_left N 1))⟩
  rw [isStationaryMaxArmaCoeffs_iff]
  refine ⟨hc, fun i ↦ ?_⟩
  by_contra! hi
  let t : ℤ := (i.1 + 1 : ℕ)
  have hsub : {ω | X t ω ≤ (M : ℝ)} ≤ᵐ[P] {ω | X 0 ω ≤ (M : ℝ) ∧ Z t ω ≤ (M : ℝ)} := by
    filter_upwards [hrec t, hXpos] with ω hω h0
    intro (ht_le : X t ω ≤ M)
    have hα_le : α i * X 0 ω ≤ X t ω := by
      have h0eq : t - ((i.1 + 1 : ℕ) : ℤ) = 0 := by simp [t]
      rw [hω, ← h0eq]
      exact le_max_of_le_left (Finset.le_sup'
        (f := fun k : Fin p ↦ α k * X (t - (k.1 + 1)) ω) (Finset.mem_univ i))
    have hZ_le : β 0 * Z t ω ≤ X t ω := by
      rw [hω]
      have h0 : β 0 * Z (t - (0 : Fin (q + 1)).1) ω ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) :=
        Finset.le_sup' (fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) (Finset.mem_univ 0)
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h0
      exact le_max_of_le_right h0
    rw [hc.beta_zero, one_mul] at hZ_le
    have hx_le : X 0 ω ≤ α i * X 0 ω := le_mul_of_one_le_left h0.le hi
    exact ⟨hx_le.trans (hα_le.trans ht_le), hZ_le.trans ht_le⟩
  have hle_meas : P.real {ω | X t ω ≤ (M : ℝ)} ≤
      P.real ({ω | X 0 ω ≤ (M : ℝ)} ∩ {ω | Z t ω ≤ (M : ℝ)}) := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  have hind0t : IndepFun (X 0) (Z t) P := hindXZ 0 t (by positivity)
  have hinter : P ({ω | X 0 ω ≤ (M : ℝ)} ∩ {ω | Z t ω ≤ (M : ℝ)}) =
      P {ω | X 0 ω ≤ (M : ℝ)} * P {ω | Z t ω ≤ (M : ℝ)} := by
    have hset1 : {ω | X 0 ω ≤ (M : ℝ)} = X 0 ⁻¹' Set.Iic (M : ℝ) := rfl
    have hset2 : {ω | Z t ω ≤ (M : ℝ)} = Z t ⁻¹' Set.Iic (M : ℝ) := rfl
    rw [hset1, hset2]
    exact hind0t.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic
  have hinter_real : P.real ({ω | X 0 ω ≤ (M : ℝ)} ∩ {ω | Z t ω ≤ (M : ℝ)}) =
      P.real {ω | X 0 ω ≤ (M : ℝ)} * P.real {ω | Z t ω ≤ (M : ℝ)} := by
    simp only [measureReal_def, hinter, ENNReal.toReal_mul]
  have hZ_prob : P.real {ω | Z t ω ≤ (M : ℝ)} = Real.exp (-γ / (M : ℝ)) := by
    have hIic : (frechetScaleMeasure 1 γ).real (Set.Iic (M : ℝ)) =
        cdf (frechetScaleMeasure 1 γ) (M : ℝ) := by
      let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
        isProbabilityMeasure_frechetScaleMeasure one_pos hγ
      rw [cdf_eq_real]
    rw [(hZ t).measureReal_eq (p := fun y ↦ y ≤ (M : ℝ)) measurableSet_Iic]
    change (frechetScaleMeasure 1 γ).real (Set.Iic (M : ℝ)) = _
    rw [hIic, cdf_frechetScaleMeasure_of_pos one_pos hγ (Nat.cast_pos.mpr hM_pos),
      Real.rpow_neg_one, inv_div]
    congr 1; ring
  have hZ_lt : Real.exp (-γ / (M : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Nat.cast_pos.mpr hM_pos)
  have hX_eq : P.real {ω | X t ω ≤ (M : ℝ)} = P.real {ω | X 0 ω ≤ (M : ℝ)} := by
    have hmem := (hident t).measure_mem_eq (measurableSet_Iic (a := (M : ℝ)))
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal hmem
  rw [hinter_real, hZ_prob, hX_eq] at hle_meas
  nlinarith

private lemma ae_le_of_isMaxArmaRecursion_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (hrec : IsMaxArmaRecursion P X Z hp α β)
    (τ : ℕ) :
    ∀ᵐ ω ∂P, ∀ (t : ℤ) (ja : Fin (q + 1) × (Fin p → Fin (τ + 1))),
      ja ∈ maxArmaIndexSet p q τ →
        (β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1) * Z (t - τ) ω ≤ X t ω := by
  rw [isMaxArmaRecursion_iff] at hrec
  have hall : ∀ᵐ ω ∂P, ∀ t : ℤ,
      X t ω = max
        (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦ α i * X (t - (i.1 + 1)) ω)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) :=
    ae_all_iff.mpr hrec
  filter_upwards [hall] with ω hω
  induction τ using Nat.strong_induction_on with
  | ind τ ih =>
    intro t ja hja
    rw [mem_maxArmaIndexSet] at hja
    by_cases ha0 : ∃ i : Fin p, 1 ≤ (ja.2 i).1
    · obtain ⟨i, hi⟩ := ha0
      have hterm_le : (i.1 + 1) * (ja.2 i).1 ≤ ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 :=
        Finset.single_le_sum (f := fun k : Fin p ↦ (k.1 + 1) * (ja.2 k).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h1 : (i.1 + 1) * (ja.2 i).1 ≤ τ := hterm_le.trans (by omega)
      have h2 : i.1 + 1 ≤ (i.1 + 1) * (ja.2 i).1 := Nat.le_mul_of_pos_right _ hi
      have hi_le : i.1 + 1 ≤ τ := h2.trans h1
      let s := τ - (i.1 + 1)
      have hs_lt : s < τ := by dsimp [s]; omega
      have hsub_le : (ja.2 i).1 - 1 ≤ s := by
        have hmul : (i.1 + 1) * ((ja.2 i).1 - 1) + (i.1 + 1) = (i.1 + 1) * (ja.2 i).1 := by
          rw [← mul_add_one, Nat.sub_add_cancel hi]
        have hle_mul : (ja.2 i).1 - 1 ≤ (i.1 + 1) * ((ja.2 i).1 - 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
        omega
      let b : Fin p → Fin (s + 1) := fun k ↦
        if hk : k = i then ⟨(ja.2 k).1 - 1, by rw [hk]; omega⟩
        else ⟨(ja.2 k).1, by
          have hk_mul : (ja.2 k).1 ≤ (k.1 + 1) * (ja.2 k).1 :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos k.1)
          have hpair : (i.1 + 1) * (ja.2 i).1 + (k.1 + 1) * (ja.2 k).1 ≤
              ∑ m : Fin p, (m.1 + 1) * (ja.2 m).1 :=
            Finset.add_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hk)
          omega⟩
      have hsum_b : ∑ k : Fin p, (k.1 + 1) * (b k).1 + (i.1 + 1) =
          ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 := by
        have hb_eq : (fun k : Fin p ↦ (k.1 + 1) * (ja.2 k).1) =
            fun k : Fin p ↦ (k.1 + 1) * (b k).1 + if k = i then (i.1 + 1) else 0 := by
          ext k
          by_cases hk : k = i
          · subst hk
            have hbval : (b k).1 = (ja.2 k).1 - 1 := by simp [b]
            have hbi : (b k).1 + 1 = (ja.2 k).1 := by omega
            calc (k.1 + 1) * (ja.2 k).1
                = (k.1 + 1) * ((b k).1 + 1) := by rw [hbi]
              _ = (k.1 + 1) * (b k).1 + (k.1 + 1) := by ring
              _ = (k.1 + 1) * (b k).1 + if k = k then (k.1 + 1) else 0 := by simp
          · simp [b, hk]
        rw [hb_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
      have hmem_s : (ja.1, b) ∈ maxArmaIndexSet p q s := by
        rw [mem_maxArmaIndexSet]; dsimp only; omega
      have hih := ih s hs_lt (t - (i.1 + 1 : ℕ)) (ja.1, b) hmem_s
      have hprod : (∏ k : Fin p, α k ^ (ja.2 k).1) = α i * ∏ k : Fin p, α k ^ (b k).1 := by
        have hsplit : (∏ k : Fin p, α k ^ (ja.2 k).1) =
            α i ^ (ja.2 i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (ja.2 k).1) (Finset.mem_univ i)).symm
        have hsplit' : (∏ k : Fin p, α k ^ (b k).1) =
            α i ^ (b i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (b k).1) (Finset.mem_univ i)).symm
        have herase : ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 =
            ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [b, hne]
        rw [hsplit, hsplit', herase]
        have hbi : (ja.2 i).1 = (b i).1 + 1 := by
          have hbval : (b i).1 = (ja.2 i).1 - 1 := by simp [b]
          omega
        rw [hbi, pow_succ']; ring
      have hsub_t : t - (i.1 + 1 : ℕ) - (s : ℤ) = t - (τ : ℤ) := by
        dsimp [s]; rw [Nat.cast_sub hi_le]; push_cast; ring
      rw [hprod]
      have hstep_le : α i * X (t - (i.1 + 1 : ℕ)) ω ≤ X t ω := by
        rw [hω t]
        exact le_max_of_le_left (Finset.le_sup'
          (f := fun k : Fin p ↦ α k * X (t - (k.1 + 1)) ω) (Finset.mem_univ i))
      calc (β ja.1 * (α i * ∏ k : Fin p, α k ^ (b k).1)) * Z (t - τ) ω
          = α i * ((β ja.1 * ∏ k : Fin p, α k ^ (b k).1) * Z (t - (i.1 + 1 : ℕ) - s) ω) := by
            rw [hsub_t]; ring
        _ ≤ α i * X (t - (i.1 + 1 : ℕ)) ω := mul_le_mul_of_nonneg_left hih (hc.alpha_nonneg i)
        _ ≤ X t ω := hstep_le
    · push Not at ha0
      have haz : ∀ i : Fin p, (ja.2 i).1 = 0 := fun i ↦ Nat.lt_one_iff.mp (ha0 i)
      have hj_eq : ja.1.1 = τ := by
        have hsum0 : ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [haz i]
        omega
      have hprod1 : ∏ i : Fin p, α i ^ (ja.2 i).1 = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [haz i]
      have hZ_eq : β ja.1 * Z (t - (τ : ℤ)) ω = β ja.1 * Z (t - (ja.1.1 : ℤ)) ω := by
        rw [hj_eq]
      rw [hprod1, mul_one, hZ_eq, hω t]
      exact le_max_of_le_right (Finset.le_sup'
        (f := fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) (Finset.mem_univ ja.1))

private def arFrontierSet (p n : ℕ) : Finset (Fin p → Fin (n + p)) :=
  Finset.univ.filter fun a ↦
    n ≤ ∑ i : Fin p, (i.1 + 1) * (a i).1 ∧ ∑ i : Fin p, (i.1 + 1) * (a i).1 < n + p

private lemma arFrontierSet_nonempty {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (arFrontierSet p n).Nonempty := by
  let a0 : Fin p → Fin (n + p) :=
    fun i ↦ if i.1 = 0 then ⟨n, by omega⟩ else ⟨0, by omega⟩
  refine ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hsum : ∑ i : Fin p, (i.1 + 1) * (a0 i).1 = n := by
    rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
    · simp [a0]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [a0, hi0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  omega

private lemma arFrontierSet_unroll_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {γ : ℝ} (hγ : 0 < γ)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P)
    (hrec : IsMaxArmaRecursion P X Z hp α β) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, X t ω ≤ max (causalMaxArma hp α β Z t ω)
      ((arFrontierSet p n).sup' (arFrontierSet_nonempty hp n) fun a ↦
        (∏ i : Fin p, α i ^ (a i).1) *
          X (t - (∑ i : Fin p, (i.1 + 1) * (a i).1 : ℕ)) ω) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  rw [isMaxArmaRecursion_iff] at hrec
  have hall_rec : ∀ᵐ ω ∂P, ∀ t : ℤ,
      X t ω = max
        (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦ α i * X (t - (i.1 + 1)) ω)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) :=
    ae_all_iff.mpr hrec
  have hall_bdd : ∀ᵐ ω ∂P, ∀ s : ℤ,
      BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (s - τ) ω) :=
    ae_all_iff.mpr fun s ↦ ae_bddAbove_causalMaxArma_terms h hγ hZ s
  have hall_pos : ∀ᵐ ω ∂P, ∀ s : ℤ, 0 < Z s ω :=
    ae_all_iff.mpr fun s ↦ frechet_ae_pos (hZ s)
  filter_upwards [hall_rec, hall_bdd, hall_pos] with ω hω_rec hω_bdd hω_pos
  induction n with
  | zero =>
    intro t
    let a0 : Fin p → Fin (0 + p) := fun _ ↦ ⟨0, by omega⟩
    have ha0 : a0 ∈ arFrontierSet p 0 := by
      rw [arFrontierSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [a0]
      · simp only [a0, mul_zero, Finset.sum_const_zero, zero_add]
        omega
    have hle : (∏ i : Fin p, α i ^ (a0 i).1) *
        X (t - (∑ i : Fin p, (i.1 + 1) * (a0 i).1 : ℕ)) ω ≤
        (arFrontierSet p 0).sup' (arFrontierSet_nonempty hp 0) fun a ↦
          (∏ i : Fin p, α i ^ (a i).1) *
            X (t - (∑ i : Fin p, (i.1 + 1) * (a i).1 : ℕ)) ω :=
      Finset.le_sup' (f := fun a : Fin p → Fin (0 + p) ↦
        (∏ i : Fin p, α i ^ (a i).1) * X (t - (∑ i : Fin p, (i.1 + 1) * (a i).1 : ℕ)) ω) ha0
    have hxt : X t ω = (∏ i : Fin p, α i ^ (a0 i).1) *
        X (t - (∑ i : Fin p, (i.1 + 1) * (a0 i).1 : ℕ)) ω := by
      simp [a0]
    exact le_max_of_le_right (hxt ▸ hle)
  | succ n ih =>
    intro t
    refine (ih t).trans (max_le (le_max_left _ _) (Finset.sup'_le _ _ fun a ha ↦ ?_))
    rw [arFrontierSet, Finset.mem_filter] at ha
    obtain ⟨_, hlo, hhi⟩ := ha
    set d : ℕ := ∑ i : Fin p, (i.1 + 1) * (a i).1
    by_cases hd : n + 1 ≤ d
    · let a' : Fin p → Fin ((n + 1) + p) := fun i ↦ ⟨(a i).1, by have := (a i).2; omega⟩
      have ha' : a' ∈ arFrontierSet p (n + 1) := by
        rw [arFrontierSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsum' : ∑ i : Fin p, (i.1 + 1) * (a' i).1 = d := rfl
        rw [hsum']; omega
      refine le_max_of_le_right ?_
      exact Finset.le_sup' (f := fun b : Fin p → Fin ((n + 1) + p) ↦
        (∏ i : Fin p, α i ^ (b i).1) * X (t - (∑ i : Fin p, (i.1 + 1) * (b i).1 : ℕ)) ω) ha'
    · have hdn : d = n := by omega
      have hprod_nn : 0 ≤ ∏ i : Fin p, α i ^ (a i).1 :=
        Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc.alpha_nonneg i) _
      rw [hdn, hω_rec (t - (n : ℤ)), mul_max_of_nonneg _ _ hprod_nn]
      refine max_le ?_ ?_
      · obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          (fun k : Fin p ↦ α k * X (t - (n : ℤ) - (k.1 + 1)) ω)
        rw [hi_eq]
        let a' : Fin p → Fin ((n + 1) + p) := fun k ↦
          if hk : k = i then ⟨(a k).1 + 1, by
            have hk1 : (a k).1 ≤ d := by
              calc (a k).1 ≤ (k.1 + 1) * (a k).1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos k.1)
                _ ≤ d := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (a m).1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            omega⟩
          else ⟨(a k).1, by have := (a k).2; omega⟩
        have hsum_a' : ∑ k : Fin p, (k.1 + 1) * (a' k).1 = n + (i.1 + 1) := by
          have ha_eq : (fun k : Fin p ↦ (k.1 + 1) * (a' k).1) =
              fun k : Fin p ↦ (k.1 + 1) * (a k).1 + if k = i then (i.1 + 1) else 0 := by
            ext k
            by_cases hk : k = i
            · subst hk; simp [a', mul_add]
            · simp [a', hk]
          rw [ha_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
          omega
        have ha' : a' ∈ arFrontierSet p (n + 1) := by
          rw [arFrontierSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hsum_a']
          have hip : i.1 + 1 ≤ p := i.2
          omega
        have hprod_a' : (∏ k : Fin p, α k ^ (a' k).1) = α i * ∏ k : Fin p, α k ^ (a k).1 := by
          have hsplit : (∏ k : Fin p, α k ^ (a' k).1) =
              α i ^ (a' i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (a' k).1 :=
            (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (a' k).1) (Finset.mem_univ i)).symm
          have hsplit' : (∏ k : Fin p, α k ^ (a k).1) =
              α i ^ (a i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (a k).1 :=
            (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (a k).1) (Finset.mem_univ i)).symm
          have herase : ∏ k ∈ Finset.univ.erase i, α k ^ (a' k).1 =
              ∏ k ∈ Finset.univ.erase i, α k ^ (a k).1 := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hne : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [a', hne]
          rw [hsplit, hsplit', herase]
          have hbi : (a' i).1 = (a i).1 + 1 := by simp [a']
          rw [hbi, pow_succ']; ring
        have hsub_t : t - (n : ℤ) - ((i.1 + 1 : ℕ) : ℤ) =
            t - ((∑ k : Fin p, (k.1 + 1) * (a' k).1 : ℕ) : ℤ) := by
          rw [hsum_a']; push_cast; ring
        have heq_term : (∏ k : Fin p, α k ^ (a k).1) * (α i * X (t - (n : ℤ) - (i.1 + 1)) ω) =
            (∏ k : Fin p, α k ^ (a' k).1) *
              X (t - ((∑ k : Fin p, (k.1 + 1) * (a' k).1 : ℕ) : ℤ)) ω := by
          rw [hprod_a', ← hsub_t]; push_cast; ring
        rw [heq_term]
        exact le_max_of_le_right (Finset.le_sup' (f := fun b : Fin p → Fin ((n + 1) + p) ↦
          (∏ k : Fin p, α k ^ (b k).1) * X (t - (∑ k : Fin p, (k.1 + 1) * (b k).1 : ℕ)) ω) ha')
      · obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun m : Fin (q + 1) ↦ β m * Z (t - (n : ℤ) - m.1) ω)
        rw [hj_eq]
        let a_cast : Fin p → Fin (n + j.1 + 1) := fun k ↦
          ⟨(a k).1, by
            have hk_le : (a k).1 ≤ d := by
              calc (a k).1 ≤ (k.1 + 1) * (a k).1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos k.1)
                _ ≤ d := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (a m).1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            omega⟩
        have hmem_S : (j, a_cast) ∈ maxArmaIndexSet p q (n + j.1) := by
          rw [mem_maxArmaIndexSet]; dsimp only [a_cast]; omega
        have hγ_le : β j * ∏ k : Fin p, α k ^ (a k).1 ≤ gammaSeq hp α β (n + j.1) :=
          le_gammaSeq_of_mem hp α β hmem_S
        have hsub_t : t - (n : ℤ) - (j.1 : ℤ) = t - ((n + j.1 : ℕ) : ℤ) := by
          push_cast; ring
        have hZ_nn : 0 ≤ Z (t - ((n + j.1 : ℕ) : ℤ)) ω := (hω_pos _).le
        refine le_max_of_le_left ?_
        calc (∏ k : Fin p, α k ^ (a k).1) * (β j * Z (t - (n : ℤ) - j.1) ω)
            = (β j * ∏ k : Fin p, α k ^ (a k).1) * Z (t - ((n + j.1 : ℕ) : ℤ)) ω := by
              rw [hsub_t]; ring
          _ ≤ gammaSeq hp α β (n + j.1) * Z (t - ((n + j.1 : ℕ) : ℤ)) ω :=
              mul_le_mul_of_nonneg_right hγ_le hZ_nn
          _ ≤ causalMaxArma hp α β Z t ω := by
              rw [causalMaxArma_apply]; exact le_ciSup (hω_bdd t) (n + j.1)

/-- Almost-sure uniqueness of any stationary `Max-ARMA(p, q)` process: `X t =ᵐ[P] causalMaxArma`. -/
theorem ae_eq_causalMaxArma_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ : ℝ}
    (hX : IsMaxArmaProcess P X Z hp α β γ) (hident : ∀ t : ℤ, IdentDistrib (X t) (X 0) P P)
    (t : ℤ) :
    X t =ᵐ[P] causalMaxArma hp α β Z t := by
  have hstat : IsStationaryMaxArmaCoeffs hp α β :=
    isStationaryMaxArmaCoeffs_of_isMaxArmaProcess hX hident
  rw [isMaxArmaProcess_iff] at hX
  obtain ⟨hP, hc, hγ, _, hZ, hX_meas, hrec, _⟩ := hX
  let _ : IsProbabilityMeasure P := hP
  have hle_all : ∀ᵐ ω ∂P, ∀ τ : ℕ,
      gammaSeq hp α β τ * Z (t - τ) ω ≤ X t ω := by
    rw [ae_all_iff]
    intro τ
    filter_upwards [ae_le_of_isMaxArmaRecursion_step hc hrec τ] with ω hω
    obtain ⟨ja, hja, heq⟩ := exists_mem_eq_gammaSeq hp α β τ
    rw [← heq]
    exact hω t ja hja
  have hY_le_X : causalMaxArma hp α β Z t ≤ᵐ[P] X t := by
    filter_upwards [hle_all, ae_bddAbove_causalMaxArma_terms hstat hγ hZ t] with ω hω hbdd
    rw [causalMaxArma_apply, ciSup_le_iff hbdd]
    exact hω
  have hX_pos : ∀ᵐ ω ∂P, ∀ s : ℤ, 0 < X s ω := by
    rw [ae_all_iff]
    intro s
    have hZs : ∀ᵐ ω ∂P, 0 < Z s ω := frechet_ae_pos (hZ s)
    rw [isMaxArmaRecursion_iff] at hrec
    filter_upwards [hrec s, hZs] with ω hω hz
    have hle : β 0 * Z (s - (0 : Fin (q + 1)).1) ω ≤ X s ω := by
      rw [hω]
      exact le_max_of_le_right (Finset.le_sup'
        (f := fun j : Fin (q + 1) ↦ β j * Z (s - j.1) ω) (Finset.mem_univ 0))
    rw [hc.beta_zero, Fin.val_zero, Nat.cast_zero, sub_zero, one_mul] at hle
    exact lt_of_lt_of_le hz hle
  have hY_pos : ∀ᵐ ω ∂P, 0 < causalMaxArma hp α β Z t ω := ae_pos_causalMaxArma hstat hγ hZ t
  have hr_pos : 0 < alphaMax hp α := hc.alphaMax_pos
  have hr_lt : alphaMax hp α < 1 := hstat.alphaMax_lt_one
  have hX_le_Y : X t ≤ᵐ[P] causalMaxArma hp α β Z t := by
    have hstep_eps : ∀ k : ℕ,
        P.real {ω | causalMaxArma hp α β Z t ω + 1 / ((k : ℝ) + 1) ≤ X t ω} = 0 := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hprob_n : ∀ n : ℕ,
          P.real {ω | causalMaxArma hp α β Z t ω + ε ≤ X t ω} ≤
            (p : ℝ) * P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X 0 ω} := fun n ↦ by
        have hrn_pos : 0 < alphaMax hp α ^ (n / p) := pow_pos hr_pos _
        have hsub : {ω | causalMaxArma hp α β Z t ω + ε ≤ X t ω} ≤ᵐ[P]
            {ω | ∃ d ∈ Finset.Ico n (n + p), ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω} := by
          filter_upwards [arFrontierSet_unroll_ae hstat hγ hZ hrec n, hX_pos, hY_pos]
            with ω hω hω_Xpos hω_Ypos
          intro (hω_gap : causalMaxArma hp α β Z t ω + ε ≤ X t ω)
          have ht_le := hω t
          have hsup_ge : causalMaxArma hp α β Z t ω + ε ≤
              (arFrontierSet p n).sup' (arFrontierSet_nonempty hp n) fun a ↦
                (∏ i : Fin p, α i ^ (a i).1) *
                  X (t - (∑ i : Fin p, (i.1 + 1) * (a i).1 : ℕ)) ω := by
            rcases le_max_iff.mp (hω_gap.trans ht_le) with h1 | h2
            · exfalso; linarith
            · exact h2
          have hε_le_sup : ε ≤ (arFrontierSet p n).sup' (arFrontierSet_nonempty hp n) fun a ↦
              (∏ i : Fin p, α i ^ (a i).1) *
                X (t - (∑ i : Fin p, (i.1 + 1) * (a i).1 : ℕ)) ω := by
            linarith [hω_Ypos]
          obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' (arFrontierSet_nonempty hp n)
            (fun a ↦ (∏ i : Fin p, α i ^ (a i).1) *
              X (t - (∑ i : Fin p, (i.1 + 1) * (a i).1 : ℕ)) ω)
          rw [ha_eq] at hε_le_sup
          rw [arFrontierSet, Finset.mem_filter] at ha
          obtain ⟨_, hlo, hhi⟩ := ha
          let d : ℕ := ∑ i : Fin p, (i.1 + 1) * (a i).1
          have hdiv : n / p ≤ ∑ i : Fin p, (a i).1 := by
            refine Nat.div_le_of_le_mul ?_
            have hp_sum : ∑ i : Fin p, (i.1 + 1) * (a i).1 ≤ ∑ i : Fin p, p * (a i).1 :=
              Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (by omega)
            rw [← Finset.mul_sum] at hp_sum
            omega
          have hprod_le : ∏ i : Fin p, α i ^ (a i).1 ≤ alphaMax hp α ^ (n / p) := by
            calc ∏ i : Fin p, α i ^ (a i).1
                ≤ ∏ i : Fin p, alphaMax hp α ^ (a i).1 :=
                  Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hc.alpha_nonneg i) _)
                    (fun i _ ↦ pow_le_pow_left₀ (hc.alpha_nonneg i) (le_alphaMax hp α i) _)
              _ = alphaMax hp α ^ (∑ i : Fin p, (a i).1) := by rw [Finset.prod_pow_eq_pow_sum]
              _ ≤ alphaMax hp α ^ (n / p) := pow_le_pow_of_le_one hr_pos.le hr_lt.le hdiv
          have hterm_le : (∏ i : Fin p, α i ^ (a i).1) * X (t - d) ω ≤
              alphaMax hp α ^ (n / p) * X (t - d) ω :=
            mul_le_mul_of_nonneg_right hprod_le (hω_Xpos (t - d)).le
          refine ⟨d, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
          rw [div_le_iff₀' hrn_pos]
          exact hε_le_sup.trans hterm_le
        have hsub' : {ω | causalMaxArma hp α β Z t ω + ε ≤ X t ω} ≤ᵐ[P]
            ⋃ d ∈ Finset.Ico n (n + p),
              {ω | ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω} := by
          filter_upwards [hsub] with ω hω hmem
          obtain ⟨d, hd, hle⟩ := hω hmem
          exact Set.mem_biUnion hd hle
        have hmono : P.real {ω | causalMaxArma hp α β Z t ω + ε ≤ X t ω} ≤
            P.real (⋃ d ∈ Finset.Ico n (n + p),
              {ω | ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω}) :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub')
        have hbi : P.real (⋃ d ∈ Finset.Ico n (n + p),
              {ω | ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω}) ≤
            ∑ d ∈ Finset.Ico n (n + p),
              P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω} :=
          measureReal_biUnion_finset_le _ _
        have hident_sum : ∑ d ∈ Finset.Ico n (n + p),
              P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω} =
            (p : ℝ) * P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X 0 ω} := by
          have hterm_eq : ∀ d : ℕ,
              P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X (t - d) ω} =
                P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X 0 ω} := fun d ↦ by
            have hmem := (hident (t - d)).measure_mem_eq
              (measurableSet_Ici (a := ε / alphaMax hp α ^ (n / p)))
            simp only [measureReal_def]
            exact congrArg ENNReal.toReal hmem
          have hcard : n + p - n = p := by omega
          simp_rw [hterm_eq, Finset.sum_const, Nat.card_Ico, hcard, nsmul_eq_mul]
        exact (hmono.trans hbi).trans_eq hident_sum
      have htend_zero : Tendsto
          (fun n : ℕ ↦ (p : ℝ) * P.real {ω | ε / alphaMax hp α ^ (n / p) ≤ X 0 ω})
          atTop (𝓝 0) := by
        have ht_r : Tendsto (fun n : ℕ ↦ alphaMax hp α ^ (n / p)) atTop (𝓝 0) := by
          refine tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt |>.comp ?_
          rw [tendsto_atTop_atTop]
          intro b
          refine ⟨b * p, fun n hn ↦ (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hn)⟩
        have ht_div : Tendsto (fun n : ℕ ↦ ε / alphaMax hp α ^ (n / p)) atTop atTop :=
          Tendsto.const_mul_atTop hε (tendsto_inv_nhdsGT_zero.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_r
              (Eventually.of_forall fun n ↦ pow_pos hr_pos _)))
        have ht_tail : Tendsto (fun R : ℝ ↦ P.real {ω | R ≤ X 0 ω}) atTop (𝓝 0) := by
          have hI : Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℝ) ≤ X 0 ω}) atTop (𝓝 0) := by
            have hinter : (⋂ m : ℕ, {ω | (m : ℝ) ≤ X 0 ω}) = ∅ := by
              ext ω
              simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                not_forall, not_le]
              exact exists_nat_gt (X 0 ω)
            have hm : ∀ m : ℕ, NullMeasurableSet {ω | (m : ℝ) ≤ X 0 ω} P := fun m ↦
              (hX_meas 0).nullMeasurableSet_preimage measurableSet_Ici
            have hanti : Antitone (fun m : ℕ ↦ {ω | (m : ℝ) ≤ X 0 ω}) :=
              fun m n hmn ω (hω : (n : ℝ) ≤ X 0 ω) ↦ (Nat.cast_le.mpr hmn).trans hω
            have ht_enn : Tendsto (fun m : ℕ ↦ P {ω | (m : ℝ) ≤ X 0 ω}) atTop (𝓝 0) := by
              have := tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top P _⟩
              simpa [hinter, Function.comp_def] using this
            simpa [measureReal_def, Function.comp_def] using
              (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht_enn
          rw [Metric.tendsto_atTop] at hI ⊢
          intro δ hδ
          obtain ⟨N, hN⟩ := hI δ hδ
          refine ⟨(N : ℝ), fun R hR ↦ ?_⟩
          have hsub_mem : P.real {ω | R ≤ X 0 ω} ≤ P.real {ω | (N : ℝ) ≤ X 0 ω} :=
            measureReal_mono (fun ω (hω : R ≤ X 0 ω) ↦ hR.trans hω)
          have hN_lt : P.real {ω | (N : ℝ) ≤ X 0 ω} < δ := by
            simpa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
          exact hsub_mem.trans_lt hN_lt
        have ht_mul := (ht_tail.comp ht_div).const_mul (p : ℝ)
        rwa [mul_zero] at ht_mul
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero
        (Eventually.of_forall hprob_n)) measureReal_nonneg
    have hlt_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
        X t ω < causalMaxArma hp α β Z t ω + 1 / ((k : ℝ) + 1) := by
      rw [ae_all_iff]
      intro k
      have h0 : P {ω | ¬ X t ω < causalMaxArma hp α β Z t ω + 1 / ((k : ℝ) + 1)} = 0 := by
        simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp (hstep_eps k)
      exact ae_iff.mpr h0
    filter_upwards [hlt_all] with ω hω
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    linarith [hω k, hk]
  exact hX_le_Y.antisymm hY_le_X

/-- Any stationary `Max-ARMA(p, q)` process with `frechetScaleMeasure 1 σ` marginals satisfies
`IsStationaryMaxArmaCoeffs`, `γ = gammaParam hp α β σ`, and `X t =ᵐ[P] causalMaxArma hp α β Z t`. -/
theorem isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} {γ σ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ)
    (hstat_X : IsTwoSidedStationary P X) (hσ : 0 < σ)
    (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) :
    IsStationaryMaxArmaCoeffs hp α β ∧ γ = gammaParam hp α β σ ∧
      ∀ t : ℤ, X t =ᵐ[P] causalMaxArma hp α β Z t := by
  have hX' := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hX'.1
  have hident : ∀ t : ℤ, IdentDistrib (X t) (X 0) P P := fun t ↦
    (hstat_X.hasLaw_eq hX0 t).identDistrib hX0
  have hstat : IsStationaryMaxArmaCoeffs hp α β :=
    isStationaryMaxArmaCoeffs_of_isMaxArmaProcess hX hident
  have hae : ∀ t : ℤ, X t =ᵐ[P] causalMaxArma hp α β Z t :=
    ae_eq_causalMaxArma_of_isMaxArmaProcess hX hident
  have hc0_σ : HasLaw (causalMaxArma hp α β Z 0) (frechetScaleMeasure 1 σ) P :=
    hX0.congr (hae 0).symm
  have hc0_γ : HasLaw (causalMaxArma hp α β Z 0)
      (frechetScaleMeasure 1 (γ * ∑' τ : ℕ, gammaSeq hp α β τ)) P :=
    hasLaw_causalMaxArma hstat hX'.2.2.1 hX'.2.2.2.1 hX'.2.2.2.2.1 0
  have hlaw_eq : frechetScaleMeasure 1 σ =
      frechetScaleMeasure 1 (γ * ∑' τ : ℕ, gammaSeq hp α β τ) :=
    hc0_σ.map_eq.symm.trans hc0_γ.map_eq
  have hs_pos : 0 < γ * ∑' τ : ℕ, gammaSeq hp α β τ :=
    mul_pos hX'.2.2.1 (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq hstat))
  have hcdf_eq := congrArg (fun μ : Measure ℝ ↦ cdf μ 1) hlaw_eq
  rw [cdf_frechetScaleMeasure_of_pos one_pos hσ one_pos,
    cdf_frechetScaleMeasure_of_pos one_pos hs_pos one_pos,
    Real.exp_eq_exp, neg_inj, one_div, Real.rpow_neg_one, Real.rpow_neg_one,
    one_div, inv_inv, inv_inv] at hcdf_eq
  have hsum_ne : ∑' τ : ℕ, gammaSeq hp α β τ ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq hstat)).ne'
  refine ⟨hstat, ?_, hae⟩
  rw [gammaParam_def, hcdf_eq, mul_assoc, mul_inv_cancel₀ hsum_ne, mul_one]

/-- Remark 1 (`Sections/marginal.tex`): under `IsMaxArmaCoeffs hp α β`, `0 < γ`, and `0 < σ`,
existence of a stationary `Max-ARMA(p, q)` process with `frechetScaleMeasure 1 σ` marginals holds
if and only if `∀ i : Fin p, α i < 1` and `γ = gammaParam hp α β σ`. -/
theorem remark1_stationary_frechet_iff {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    ((∀ i : Fin p, α i < 1) ∧ γ = gammaParam hp α β σ) ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
        IsMaxArmaProcess P X Z hp α β γ ∧
        IsTwoSidedStationary P X ∧
        (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 σ) P) := by
  constructor
  · rintro ⟨hα, rfl⟩
    exact exists_stationary_maxArmaProcess hp α β
      ((isStationaryMaxArmaCoeffs_iff hp α β).mpr ⟨hc, hα⟩) hσ
  · rintro ⟨Ω, _, P, X, Z, hX, hstat_X, hmarg⟩
    obtain ⟨hstat, hγ_eq, _⟩ :=
      isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ (hmarg 0)
    exact ⟨((isStationaryMaxArmaCoeffs_iff hp α β).mp hstat).2, hγ_eq⟩

/-- Equation (2.4) (`Sections/marginal.tex`): for a stationary `Max-ARMA(1, 0)` process with unit
Fréchet marginals (`σ = 1`), `γ = 1 - α₁ ∈ (0, 1)`. -/
theorem gammaParam_one_zero_mem_Ioo {α : Fin 1 → ℝ} {β : Fin 1 → ℝ}
    (h : IsStationaryMaxArmaCoeffs (le_refl 1) α β) :
    gammaParam (le_refl 1) α β 1 = 1 - α 0 ∧
      gammaParam (le_refl 1) α β 1 ∈ Set.Ioo 0 1 := by
  have hc := ((isStationaryMaxArmaCoeffs_iff (le_refl 1) α β).mp h).1
  have heq : gammaParam (le_refl 1) α β 1 = 1 - α 0 := gammaParam_one_zero h
  have hpos : 0 < α 0 := by simpa using hc.alpha_last_pos
  have hlt : α 0 < 1 := h.alpha_lt_one 0
  exact ⟨heq, by rw [heq]; exact ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2403_16590

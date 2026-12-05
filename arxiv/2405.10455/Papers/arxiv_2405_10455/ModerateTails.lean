module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.ModerateMoments
public import Papers.arxiv_2405_10455.ExtremalLeaves

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Moderate-tail regime: weak and almost sure divergence of leaf counts

Proofs of weak divergence (`Λ_n → ∞` in probability) and almost sure divergence (`Λ_n → ∞` a.s.)
in the moderate-tail regime (`E Z = ∞` and `E min_{1 ≤ i ≤ c} Z^(i) < ∞`) for both the `c`-choice
(`c ≥ 2`) and two-choice subtractive random forest models, together with configuration (iii)
almost sure consistency `V_n → 0`.

## Main declarations

* `chernoff_kDCount_le`: Poissonian Chernoff tail bound on the leaf-degree count `kDCount`.
* `k_weak_behavior_case_2`, `weak_behavior_case_2`: `Λ_n → ∞` in probability in the moderate-tail
  regime (`Surf2arXiv.tex:718-723, 878-911`).
* `k_L_to_infinity_as`, `L_to_infinity_as`: `Λ_n → ∞` almost surely in the moderate-tail regime
  (`Surf2arXiv.tex:535-538, 917-952, 1054-1064`), using the `q_1 = 0`-free finite-window barrier
  from `OneChoice.lean`.
* `ae_tendsto_prefVal_moderate_configThree`: `V_n → 0` almost surely in configuration (iii) under
  moderate tails.

## Source correspondence

* Section 1.3 (`Surf2arXiv.tex:535-538`): statement of Theorem `L to infinity almost surely`.
* Section 4.1 (`Surf2arXiv.tex:718-723, 878-952`): proofs of Proposition `weak behavior case 2`
  and Theorem `L to infinity almost surely`.
* Section 5 (`Surf2arXiv.tex:1054-1064`): `k`-choice moderate-tail theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### Shared block-independence and Chernoff tail helpers -/

private lemma measurable_blockSigma_set {Ω α : Type*} [MeasurableSpace α]
    {c : ℕ} {F : Fin c × ℕ → Ω → ℕ} {T : Set ℕ} {f : (Fin c → ℕ → ℕ) → α}
    (hf_meas : Measurable f)
    (hf_dep : ∀ x y : Fin c → ℕ → ℕ, (∀ i, ∀ t ∈ T, x i t = y i t) → f x = f y) :
    Measurable[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T)]
      fun ω => f (fun i t => F (i, t) ω) := by
  classical
  let mask : ((Set.univ : Set (Fin c)) ×ˢ T → ℕ) → Fin c → ℕ → ℕ :=
    fun u i t => if ht : t ∈ T then u ⟨(i, t), Set.mem_univ i, ht⟩ else 0
  have hmask : Measurable mask := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => ?_
    by_cases ht : t ∈ T
    · simp only [mask, ht, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [mask, ht, ↓reduceDIte]
      exact measurable_const
  rw [show (fun ω => f (fun i t => F (i, t) ω)) = (f ∘ mask) ∘
      (fun ω (p : ((Set.univ : Set (Fin c)) ×ˢ T : Set (Fin c × ℕ))) => F p.1 ω) from
    funext fun ω => hf_dep _ _ fun i t ht => by simp [mask, ht],
    blockSigma_eq_comap_restrict]
  exact (hf_meas.comp hmask).comp
    (comap_measurable (fun ω (p : ((Set.univ : Set (Fin c)) ×ˢ T : Set (Fin c × ℕ))) => F p.1 ω))

private lemma measureReal_inter_blockSigma_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} {F : Fin c × ℕ → Ω → ℕ} (hF : ∀ p, Measurable (F p)) (hindep : iIndepFun F P)
    {A B : Set ℕ} (hAB : Disjoint A B) {E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ A)] E₁)
    (hE₂ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ B)] E₂) :
    P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
  have hdisj : Disjoint ((Set.univ : Set (Fin c)) ×ˢ A) ((Set.univ : Set (Fin c)) ×ˢ B) :=
    Set.disjoint_left.2 fun ⟨_, r⟩ h1 h2 => Set.disjoint_left.1 hAB h1.2 h2.2
  rw [measureReal_def,
    ((indep_blockSigma_of_disjoint hindep hF hdisj).indepSet_of_measurableSet
      hE₁ hE₂).measure_inter_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma iIndepFun_of_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    {α : Type*} [MeasurableSpace α] (g : ℕ → (Fin c → ℕ) → α)
    (hg : ∀ m, Measurable (g m)) :
    iIndepFun (fun m ω => g m (fun i => Z i m ω)) P := by
  let F : Fin c × ℕ → Ω → ℕ := fun p => Z p.1 p.2
  have hF : ∀ p, Measurable (F p) := fun p => hZ p.1 p.2
  let B : ℕ → Set (Fin c × ℕ) := fun m => (Set.univ : Set (Fin c)) ×ˢ ({m} : Set ℕ)
  have hm : ∀ m, Measurable[blockSigma F (B m)] (fun ω => g m (fun i => Z i m ω)) := fun m => by
    let f : (Fin c → ℕ → ℕ) → α := fun x => g m (fun i => x i m)
    have hf_meas : Measurable f := (hg m).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply m).comp (measurable_pi_apply i))
    exact measurable_blockSigma_set (F := F) (T := {m}) hf_meas
      fun x y hxy => by dsimp [f]; congr 1; ext i; exact hxy i m rfl
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi => hsets i (Finset.mem_insert_of_mem hi)
    have h2 : MeasurableSet[blockSigma F (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, (fun ω => g i (fun r => Z r i ω)) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi =>
        ((hm i).mono (blockSigma_mono (Set.subset_biUnion_of_mem hi)) le_rfl) (hs i hi)
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) := Set.disjoint_left.2 fun ⟨_, k⟩ hka hks => by
      simp only [B, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
        exists_prop] at hka hks
      rcases hks with ⟨j, hjs, hj⟩
      exact ha (hka ▸ hj ▸ hjs)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ((indep_blockSigma_of_disjoint hindep hF hdisj).indepSet_of_measurableSet
        ((hm a) (hsets a (Finset.mem_insert_self a s))) h2).measure_inter_eq_mul, ih hs]

private lemma measureReal_kMax_ge_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (m k : ℕ) :
    P.real {ω | k ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)} =
      pStarProb c (P.map (Z 0 0)) k := by
  let Zmax : Ω → ℕ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)
  have hm_indep := hindep.precomp (g := fun i : Fin c => (i, m)) fun i j h => (Prod.mk.inj h).1
  have hcompl_eq : {ω | k ≤ Zmax ω}ᶜ = ⋂ i : Fin c, (Z i m) ⁻¹' Set.Iio k := by ext ω; simp [Zmax]
  have hmeas_lt := (hm_indep.iIndep.meas_iInter
    fun i => ⟨Set.Iio k, measurableSet_Iio, rfl⟩).symm.trans (congrArg P hcompl_eq.symm)
  have hcoord : ∀ i : Fin c, P.real ((Z i m) ⁻¹' Set.Iio k) = 1 - pProb (P.map (Z 0 0)) k := by
    intro i
    rw [show (Z i m) ⁻¹' Set.Iio k = ((Z i m) ⁻¹' Set.Ici k)ᶜ by ext ω; simp,
      measureReal_compl ((hZ i m) measurableSet_Ici), measureReal_def, measure_univ,
      ENNReal.toReal_one, measureReal_def, ← Measure.map_apply (hZ i m) measurableSet_Ici,
      (hid i m).map_eq, pProb_def, measureReal_def]
  have hcompl_real : P.real {ω | k ≤ Zmax ω}ᶜ = (1 - pProb (P.map (Z 0 0)) k) ^ c := by
    rw [measureReal_def, ← hmeas_lt, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmeas_max : Measurable Zmax :=
    (measurable_of_countable (f := fun x : Fin c → ℕ =>
      Finset.univ.sup' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i m)
  have hc : P.real {ω | k ≤ Zmax ω}ᶜ = P.real Set.univ - P.real {ω | k ≤ Zmax ω} :=
    measureReal_compl (hmeas_max measurableSet_Ici)
  rw [hcompl_real, measureReal_def, measure_univ, ENNReal.toReal_one] at hc
  change P.real {ω | k ≤ Zmax ω} = _
  rw [pStarProb_def]
  linarith

private lemma pStarProb_anti (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a b : ℕ} (hab : a ≤ b) :
    pStarProb c μ b ≤ pStarProb c μ a := by
  rw [pStarProb_def, pStarProb_def]
  have hpa := sub_nonneg.2 (pProb_le_one μ a)
  have hle : 1 - pProb μ a ≤ 1 - pProb μ b := sub_le_sub_left (pProb_anti μ hab) 1
  exact sub_le_sub_left (pow_le_pow_left₀ hpa hle c) 1

private lemma sum_Icc_pStarProb_sub (c : ℕ) (μ : Measure ℕ) (n d : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (pStarProb c μ (m + d) - pStarProb c μ (m + d + 1)) =
      pStarProb c μ (1 + d) - pStarProb c μ (n + 1 + d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]
    rw [show n + 1 + 1 + d = n + 1 + d + 1 by omega]
    ring

/-! ### Chernoff tail bound on `kDCount` (`Surf2arXiv.tex:897-902`) -/

/-- Multiplicative Chernoff bound on the leaf-degree count `kDCount` (`Surf2arXiv.tex:897-902`):
for `k ≤ 0` and `y ≥ 1`,
`P(D_{n,k} ≥ y) ≤ (e / y)^y * (p_{(1 - k).toNat}^*)^y`. -/
theorem chernoff_kDCount_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (n : ℕ) {k : ℤ} (hk : k ≤ 0) {y : ℝ} (hy : 1 ≤ y) :
    P.real {ω | y ≤ (kDCount (fun i r => Z i r ω) n k : ℝ)} ≤
      (Real.exp 1 / y) ^ y * (pStarProb c (P.map (Z 0 0)) (1 - k).toNat) ^ y := by
  let μ : Measure ℕ := P.map (Z 0 0)
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0 0).aemeasurable).2 ‹_›
  let d : ℕ := (-k).toNat
  have hkd : k = -(d : ℤ) := by omega
  have h1k : (1 - k).toNat = 1 + d := by omega
  rw [h1k]
  let p : ℝ := pStarProb c μ (1 + d)
  have hp_nn : 0 ≤ p := pStarProb_nonneg c μ (1 + d)
  have hp_le1 : p ≤ 1 := pStarProb_le_one c μ (1 + d)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  let g : ℕ → (Fin c → ℕ) → ℝ := fun m x =>
    if Finset.univ.sup' Finset.univ_nonempty x = m + d then 1 else 0
  let X : ℕ → Ω → ℝ := fun m ω => g m (fun i => Z i m ω)
  have hg_meas : ∀ m, Measurable (g m) := fun m => measurable_of_countable _
  have hX_meas : ∀ m, Measurable (X m) := fun m =>
    (hg_meas m).comp (measurable_pi_iff.2 fun i => hZ i m)
  have hX_ind : iIndepFun X P := iIndepFun_of_slice hZ hindep g hg_meas
  have hX_01 : ∀ m, ∀ᵐ ω ∂P, X m ω ∈ Set.Icc (0 : ℝ) 1 := fun m =>
    ae_of_all _ fun ω => by dsimp [X, g]; split_ifs <;> simp
  have hsum_eq : ∀ ω, (kDCount (fun i r => Z i r ω) n k : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, X m ω := fun ω => by
    rw [kDCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [X, g]
    have hiff : ((Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω) : ℕ) : ℤ) =
        (m : ℤ) - k ↔ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω) = m + d := by
      rw [hkd]; omega
    simp_rw [hiff]; split_ifs <;> simp
  have hEX : ∀ m : ℕ, P[X m] = pStarProb c μ (m + d) - pStarProb c μ (m + d + 1) := fun m => by
    let Zmax : Ω → ℕ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)
    have hZmax : Measurable Zmax :=
      (measurable_of_countable (f := fun x : Fin c → ℕ =>
        Finset.univ.sup' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i m)
    have hX_ind_eq : X m = (Zmax ⁻¹' {m + d}).indicator (fun _ => (1 : ℝ)) := by
      ext ω; simp [X, g, Zmax, Set.indicator]
    have hsdiff : Zmax ⁻¹' {m + d} =
        {ω | m + d ≤ Zmax ω} \ {ω | m + d + 1 ≤ Zmax ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    have hsub : {ω | m + d + 1 ≤ Zmax ω} ⊆ {ω | m + d ≤ Zmax ω} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; omega
    rw [hX_ind_eq, integral_indicator (hZmax (measurableSet_singleton _)), setIntegral_const,
      smul_eq_mul, mul_one, hsdiff, measureReal_sdiff hsub (hZmax measurableSet_Ici)
      (measure_ne_top P _), measureReal_kMax_ge_local hZ hindep hid m (m + d),
      measureReal_kMax_ge_local hZ hindep hid m (m + d + 1)]
  have hsum_exp_le : ∑ m ∈ Finset.Icc 1 n, P[X m] ≤ p := by
    simp_rw [hEX, sum_Icc_pStarProb_sub]
    exact sub_le_self _ (pStarProb_nonneg c μ _)
  by_cases hp0 : p = 0
  · have hzero : ∀ m ∈ Finset.Icc 1 n, P {ω | X m ω ≠ 0} = 0 := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      let Zmax : Ω → ℕ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)
      have hsub : {ω | X m ω ≠ 0} ⊆ {ω | m + d ≤ Zmax ω} := fun ω hω => by
        simp only [Set.mem_ofPred_eq, X, g, Zmax] at hω ⊢
        split_ifs at hω with h
        · omega
        · exact absurd rfl hω
      have hreal0 : P.real {ω | m + d ≤ Zmax ω} = 0 := by
        rw [measureReal_kMax_ge_local hZ hindep hid m (m + d)]
        have hle := pStarProb_anti c μ (by omega : 1 + d ≤ m + d)
        exact le_antisymm (hle.trans_eq hp0) (pStarProb_nonneg c μ _)
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
      exact measure_mono_null hsub (hreal0.resolve_right (measure_ne_top _ _))
    have hae0 : ∀ᵐ ω ∂P, ∑ m ∈ Finset.Icc 1 n, X m ω = 0 := by
      have hae_all : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n, X m ω = 0 :=
        (ae_ball_iff (Finset.Icc 1 n).countable_toSet).2 fun m hm => ae_iff.2 (hzero m hm)
      filter_upwards [hae_all] with ω hω
      exact Finset.sum_eq_zero hω
    have hP0 : P.real {ω | y ≤ (kDCount (fun i r => Z i r ω) n k : ℝ)} = 0 := by
      simp_rw [hsum_eq]
      have hnull : P {ω | y ≤ ∑ m ∈ Finset.Icc 1 n, X m ω} = 0 :=
        measure_mono_null (fun ω (hω : y ≤ ∑ m ∈ Finset.Icc 1 n, X m ω) =>
          show ∑ m ∈ Finset.Icc 1 n, X m ω ≠ 0 by linarith) (ae_iff.1 hae0)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    rw [hP0]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hp_nn _)
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    let t : ℝ := Real.log (y / p)
    have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hp_pos).2 (hp_le1.trans hy))
    have hmgf_markov := measure_ge_le_exp_mul_mgf (μ := P)
      (X := fun ω => ∑ m ∈ Finset.Icc 1 n, X m ω)
      y ht_nn (hX_ind.integrable_exp_mul_sum_of_ae_mem_Icc (s := Finset.Icc 1 n)
        (fun m _ => (hX_meas m).aemeasurable) (fun m _ => hX_01 m) t)
    have hmgf_bound := hX_ind.mgf_sum_le_exp_mul_exp_sub_one (s := Finset.Icc 1 n)
      (fun m _ => (hX_meas m).aemeasurable) (fun m _ => hX_01 m) t
    have hexp_t : Real.exp t = y / p := Real.exp_log (div_pos hy_pos hp_pos)
    have hexp_sub_nn : 0 ≤ Real.exp t - 1 := sub_nonneg.2 (Real.one_le_exp ht_nn)
    have hmul_le : (∑ m ∈ Finset.Icc 1 n, P[X m]) * (Real.exp t - 1) ≤ y := by
      calc (∑ m ∈ Finset.Icc 1 n, P[X m]) * (Real.exp t - 1)
          ≤ p * (Real.exp t - 1) := mul_le_mul_of_nonneg_right hsum_exp_le hexp_sub_nn
        _ = p * (y / p - 1) := by rw [hexp_t]
        _ = y - p := by field_simp [hp_pos.ne']
        _ ≤ y := sub_le_self y hp_nn
    have hpow_eq : Real.exp (-t * y) * Real.exp y = (Real.exp 1 / y) ^ y * p ^ y := by
      have h1 : Real.exp (-t * y) = (p / y) ^ y := by
        rw [Real.rpow_def_of_pos (div_pos hp_pos hy_pos)]
        congr 1
        dsimp [t]
        rw [Real.log_div hp_pos.ne' hy_pos.ne', Real.log_div hy_pos.ne' hp_pos.ne']
        ring
      have h2 : Real.exp y = (Real.exp 1) ^ y := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      rw [h1, h2, Real.div_rpow hp_nn hy_pos.le, Real.div_rpow (Real.exp_pos 1).le hy_pos.le]
      ring
    simp_rw [hsum_eq]
    calc P.real {ω | y ≤ ∑ m ∈ Finset.Icc 1 n, X m ω}
        ≤ Real.exp (-t * y) * mgf (fun ω => ∑ m ∈ Finset.Icc 1 n, X m ω) P t := hmgf_markov
      _ ≤ Real.exp (-t * y) * Real.exp ((∑ m ∈ Finset.Icc 1 n, P[X m]) * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left hmgf_bound (Real.exp_pos _).le
      _ ≤ Real.exp (-t * y) * Real.exp y :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmul_le) (Real.exp_pos _).le
      _ = (Real.exp 1 / y) ^ y * p ^ y := hpow_eq

/-! ### Weak divergence in the moderate-tail regime (`weak behavior case 2`) -/

/-- Moderate-tail weak consistency in configuration (iii) for `c ≥ 2` choices
(`Surf2arXiv.tex:718-723, 878-911, 1054-1064`): when `Z` is aperiodic with `E Z = ∞` and
`E[min_{1 ≤ i ≤ c} Z^(i)] < ∞`, `Λ_n → ∞` in probability. -/
theorem k_weak_behavior_case_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hpos : P.map (Z 0 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hint : Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P) :
    IsWeaklyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n) := by
  let μ : Measure ℕ := P.map (Z 0 0)
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0 0).aemeasurable).2 ‹_›
  have hEJ_div := k_lemma_Divergence hc hZ hindep hid hpos haper hinf hint
  have hsecond := (k_lemma_second_moment hc hZ hindep hid hpos haper hinf hint).2
  have hsum_p : Summable (fun d : ℕ => (pProb μ (1 + d)) ^ c) := by
    have hs := (integrable_min_iff_summable_tail_pow (P := P) (Z := fun i => Z i 0)
      (fun i => hZ i 0) (hindep.precomp (g := fun i : Fin c => (i, 0))
        fun _ _ h => (Prod.mk.inj h).1) (fun i => hid i 0)).1 hint
    refine hs.congr fun d => ?_
    rw [pProb_def, measureReal_def, measureReal_def, Measure.map_apply (hZ 0 0) measurableSet_Ici]
    congr 4; ext ω; simp only [Set.mem_Ici]; omega
  have hsum_pStar : Summable (fun d : ℕ => (pStarProb c μ (1 + d)) ^ c) := by
    refine Summable.of_nonneg_of_le (fun d => pow_nonneg (pStarProb_nonneg c μ _) c)
      (fun d => ?_) (hsum_p.mul_left ((c : ℝ) ^ c))
    calc (pStarProb c μ (1 + d)) ^ c
        ≤ ((c : ℝ) * pProb μ (1 + d)) ^ c :=
          pow_le_pow_left₀ (pStarProb_nonneg c μ _) (pStarProb_le_mul_pProb c μ _) c
      _ = (c : ℝ) ^ c * (pProb μ (1 + d)) ^ c := mul_pow _ _ _
  rw [isWeaklyConsistentConfigThree_def]
  intro M
  let x : ℝ := (M : ℝ) + 1
  have hx_pos : 0 < x := by positivity
  let EJ : ℕ → ℝ := fun n => ∫ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ∂P
  let y : ℕ → ℝ := fun n => EJ n / (2 * x)
  let tailTerm : ℕ → ℝ := fun n =>
    (Real.exp 1 / y n) ^ (y n) * ∑' d : ℕ, (pStarProb c μ (1 + d)) ^ c
  have hy_div : Tendsto y atTop atTop := hEJ_div.atTop_div_const (by positivity)
  have hpow_lim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (y n)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)).comp hy_div
  have htail_lim : Tendsto tailTerm atTop (𝓝 0) := by
    have hS_lim : Tendsto (fun n : ℕ =>
        (1 / 2 : ℝ) ^ (y n) * ∑' d : ℕ, (pStarProb c μ (1 + d)) ^ c) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow_lim.mul_const _
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg
      (Real.rpow_nonneg (div_nonneg (Real.exp_pos 1).le ?_) _)
      (tsum_nonneg fun _ => pow_nonneg (pStarProb_nonneg c μ _) c)) ?_ hS_lim
    · exact div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (by positivity)
    · filter_upwards [(tendsto_atTop.1 hy_div) (max (c : ℝ) (2 * Real.exp 1))] with n hn
      have hy6 : 2 * Real.exp 1 ≤ y n := (le_max_right _ _).trans hn
      have hy_pos : 0 < y n := (mul_pos zero_lt_two (Real.exp_pos 1)).trans_le hy6
      have hdiv_le : Real.exp 1 / y n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hy_pos zero_lt_two]; linarith
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (div_nonneg (Real.exp_pos 1).le hy_pos.le) hdiv_le hy_pos.le)
        (tsum_nonneg fun _ => pow_nonneg (pStarProb_nonneg c μ _) c)
  have hsum_lim : Tendsto (fun n : ℕ =>
      P.real {ω | (kJCount (fun i r => Z i r ω) n : ℝ) ≤ EJ n / 2} + tailTerm n)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hsecond.add htail_lim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum_lim
  filter_upwards [(tendsto_atTop.1 hy_div) (max (c : ℝ) (2 * Real.exp 1))] with n hn
  have hy_c : (c : ℝ) ≤ y n := (le_max_left _ _).trans hn
  have hy_pos : 0 < y n :=
    (mul_pos zero_lt_two (Real.exp_pos 1)).trans_le ((le_max_right _ _).trans hn)
  have hy_one : 1 ≤ y n := (by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ (c : ℝ)).trans hy_c
  have hsub : {ω | kNumLeaves (fun i r => Z i r ω) n ≤ M} ⊆
      {ω | (kJCount (fun i r => Z i r ω) n : ℝ) ≤ EJ n / 2} ∪
        ⋃ d : ℕ, {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le]
      at hnot hω ⊢
    have hcard_lt : ((kLSetStar (fun i r => Z i r ω) n).card : ℝ) < x := by
      have h1 : (kLSetStar (fun i r => Z i r ω) n).card ≤
          kNumLeaves (fun i r => Z i r ω) n := by
        rw [kNumLeaves_def]
        exact kLSetStar_card_le_card_kLeafSet (fun i r => Z i r ω) n
      dsimp [x]
      exact_mod_cast (h1.trans hω).trans_lt (Nat.lt_succ_self M)
    have hJ_le : (kJCount (fun i r => Z i r ω) n : ℝ) ≤ EJ n / 2 := by
      have hJ1 : (kJCount (fun i r => Z i r ω) n : ℝ) ≤
          ∑ k ∈ kLSetStar (fun i r => Z i r ω) n,
            (kDCount (fun i r => Z i r ω) n k : ℝ) := by
        exact_mod_cast kJCount_le_sum_kDCount (fun i r => Z i r ω) n
      have hJ2 : ∑ k ∈ kLSetStar (fun i r => Z i r ω) n,
            (kDCount (fun i r => Z i r ω) n k : ℝ) ≤
          ∑ _k ∈ kLSetStar (fun i r => Z i r ω) n, y n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk0 : k ≤ 0 := (mem_kLeafSet_iff.1 (kLSetStar_subset_kLeafSet _ _ hk)).2
        have hkd : -((-k).toNat : ℤ) = k := by omega
        exact hkd ▸ (hnot.2 (-k).toNat).le
      rw [Finset.sum_const, nsmul_eq_mul] at hJ2
      calc (kJCount (fun i r => Z i r ω) n : ℝ)
          ≤ ((kLSetStar (fun i r => Z i r ω) n).card : ℝ) * y n := hJ1.trans hJ2
        _ ≤ x * y n := mul_le_mul_of_nonneg_right hcard_lt.le hy_pos.le
        _ = EJ n / 2 := by dsimp [y]; field_simp [hx_pos.ne']
    exact (not_le_of_gt hnot.1) hJ_le
  have hunion_le : P.real (⋃ d : ℕ, {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)}) ≤
      tailTerm n := by
    have hchernoff : ∀ d : ℕ,
        P.real {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)} ≤
          (Real.exp 1 / y n) ^ (y n) * (pStarProb c μ (1 + d)) ^ c := fun d => by
      have hc_bound := chernoff_kDCount_le hZ hindep hid n (k := -(d : ℤ)) (by omega) hy_one
      rw [show (1 - (-(d : ℤ))).toNat = 1 + d by omega] at hc_bound
      refine hc_bound.trans (mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (div_nonneg (Real.exp_pos 1).le hy_pos.le) _))
      have hp_pow : (pStarProb c μ (1 + d)) ^ (y n) ≤ (pStarProb c μ (1 + d)) ^ (c : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (pStarProb_nonneg c μ _) (pStarProb_le_one c μ _)
          (Nat.cast_nonneg c) hy_c
      rwa [Real.rpow_natCast] at hp_pow
    have hsum_term : Summable fun d : ℕ =>
        (Real.exp 1 / y n) ^ (y n) * (pStarProb c μ (1 + d)) ^ c :=
      hsum_pStar.mul_left _
    have hmeas_enn : P (⋃ d : ℕ, {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)}) ≤
        ENNReal.ofReal (tailTerm n) := by
      calc P (⋃ d : ℕ, {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)})
          ≤ ∑' d : ℕ, P {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)} :=
            measure_iUnion_le _
        _ ≤ ∑' d : ℕ, ENNReal.ofReal
              ((Real.exp 1 / y n) ^ (y n) * (pStarProb c μ (1 + d)) ^ c) := by
            refine tsum_le_tsum fun d => ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal (hchernoff d)
        _ = ENNReal.ofReal (∑' d : ℕ, (Real.exp 1 / y n) ^ (y n) * (pStarProb c μ (1 + d)) ^ c) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun d => mul_nonneg
              (Real.rpow_nonneg (div_nonneg (Real.exp_pos 1).le hy_pos.le) _)
              (pow_nonneg (pStarProb_nonneg c μ _) c)) hsum_term).symm
        _ = ENNReal.ofReal (tailTerm n) := by rw [tsum_mul_left]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_enn).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg
        (Real.rpow_nonneg (div_nonneg (Real.exp_pos 1).le hy_pos.le) _)
        (tsum_nonneg fun _ => pow_nonneg (pStarProb_nonneg c μ _) c)))
  calc P.real {ω | kNumLeaves (fun i r => Z i r ω) n ≤ M}
      ≤ P.real ({ω | (kJCount (fun i r => Z i r ω) n : ℝ) ≤ EJ n / 2} ∪
          ⋃ d : ℕ, {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | (kJCount (fun i r => Z i r ω) n : ℝ) ≤ EJ n / 2} +
          P.real (⋃ d : ℕ, {ω | y n ≤ (kDCount (fun i r => Z i r ω) n (-(d : ℤ)) : ℝ)}) :=
        measureReal_union_le _ _
    _ ≤ P.real {ω | (kJCount (fun i r => Z i r ω) n : ℝ) ≤ EJ n / 2} + tailTerm n :=
        add_le_add le_rfl hunion_le

/-- Two-choice moderate-tail weak consistency in configuration (iii)
(`Surf2arXiv.tex:718-723, 878-911`, Proposition `weak behavior case 2`):
when `Z` is aperiodic with `E Z = ∞` and `E min(Z, W) < ∞`, `Λ_n → ∞` in probability. -/
theorem weak_behavior_case_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    IsWeaklyConsistentConfigThree P
      (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) := by
  let ZW : Fin 2 → ℕ → Ω → ℕ := fun i k ω => pairFinTwo (fun r => Z r ω) (fun r => W r ω) i k
  have hZW : ∀ i k, Measurable (ZW i k) := fun i k => by fin_cases i <;> simp [ZW, hZ k, hW k]
  have hindep' : iIndepFun (fun p : Fin 2 × ℕ => ZW p.1 p.2) P := by
    let e : Fin 2 × ℕ → Bool × ℕ := fun p => (p.1 == 0, p.2)
    have he : Function.Injective e := fun ⟨i₁, _⟩ ⟨i₂, _⟩ h => by
      simp only [e, Prod.mk.injEq] at h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    convert hindep.precomp he with ⟨i, k⟩ ω; fin_cases i <;> simp [e, ZW]
  have hid' : ∀ i k, IdentDistrib (ZW i k) (ZW 0 0) P P := fun i k => by
    fin_cases i <;> simp [ZW, hidZ k, hidW k]
  have hZW00 : ZW 0 0 = Z 0 := funext fun ω => pairFinTwo_zero (fun r => Z r ω) (fun r => W r ω) 0
  have hpos' : P.map (ZW 0 0) {0} = 0 := hZW00 ▸ hpos
  have haper' : IsAperiodicDist (P.map (ZW 0 0)) := hZW00 ▸ haper
  have hinf' : ¬Integrable (fun ω => (ZW 0 0 ω : ℝ)) P := hZW00 ▸ hinf
  have hweak := k_weak_behavior_case_2 (c := 2) le_rfl hZW hindep' hid' hpos' haper' hinf'
    (by simpa [ZW] using hint)
  simpa only [show ∀ (n : ℕ) (ω : Ω), numLeaves (fun k => Z k ω) (fun k => W k ω) n =
      kNumLeaves (fun i r => ZW i r ω) n from fun n ω => by
    rw [numLeaves_def, kNumLeaves_def,
      show (fun i r => ZW i r ω) = pairFinTwo (fun r => Z r ω) (fun r => W r ω) from rfl,
      kLeafSet_pairFinTwo]] using hweak

/-! ### Almost sure divergence in the moderate-tail regime (`L to infinity almost surely`) -/

private def zChainFirstBelow (n : ℕ) (s : ℕ → ℕ) (v : ℤ) : ℤ :=
  if h : v ≤ n then v
  else
    have hlt : (v - (stepPos s v : ℤ)).toNat < v.toNat := by
      have := stepPos_pos s v
      omega
    zChainFirstBelow n s (v - (stepPos s v : ℤ))
termination_by v.toNat

private lemma zChainFirstBelow_def (n : ℕ) (s : ℕ → ℕ) (v : ℤ) :
    zChainFirstBelow n s v =
      if v ≤ n then v else zChainFirstBelow n s (v - (stepPos s v : ℤ)) := by
  rw [zChainFirstBelow]
  split_ifs <;> rfl

private lemma zChainFirstBelow_le (n : ℕ) (s : ℕ → ℕ) (v : ℤ) :
    zChainFirstBelow n s v ≤ n := by
  induction hv : v.toNat using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rw [zChainFirstBelow_def]
    split_ifs with h
    · exact h
    · have := stepPos_pos s v
      exact ih _ (by omega) _ rfl

private lemma zChainFirstBelow_mem_zChain (n : ℕ) (s : ℕ → ℕ) (v : ℤ) :
    zChainFirstBelow n s v ∈ zChain s v := by
  induction hv : v.toNat using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rw [zChainFirstBelow_def]
    split_ifs with h
    · exact self_mem_zChain s v
    · have := stepPos_pos s v
      have hmem := ih _ (by omega) (v - (stepPos s v : ℤ)) rfl
      rw [zChain_pos s (by omega), Finset.mem_insert]
      right
      simpa [stepPos_def] using hmem

private lemma zChainFirstBelow_ge_of_forall {n : ℕ} {K₀ : ℤ} {s : ℕ → ℕ} {v : ℤ}
    (hv : (n : ℤ) ≤ v) (hK₀ : K₀ ≤ n)
    (hstep : ∀ j : ℕ, n + 1 ≤ j → K₀ ≤ (j : ℤ) - (stepPos s j : ℤ)) :
    K₀ ≤ zChainFirstBelow n s v := by
  induction hv_ind : v.toNat using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rw [zChainFirstBelow_def]
    by_cases hnle : v ≤ n
    · simp only [hnle, ↓reduceIte]; exact hK₀.trans hv
    · simp only [hnle, ↓reduceIte]
      have hv_nat : n + 1 ≤ v.toNat := by omega
      have hnext := hstep v.toNat hv_nat
      rw [stepPos_def, Int.toNat_natCast] at hnext
      have hsp : (stepPos s v : ℤ) = (max 1 (s v.toNat) : ℤ) := by simp [stepPos_def]
      by_cases hle : v - (stepPos s v : ℤ) ≤ n
      · rw [zChainFirstBelow_def]; simp only [hle, ↓reduceIte]
        have hcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
        omega
      · have := stepPos_pos s v
        exact ih _ (by omega) (by omega) rfl

private lemma zChain_max_one_eq_local (s : ℕ → ℕ) (n : ℤ) :
    zChain (fun k => max 1 (s k)) n = zChain s n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [zChain_pos _ (by omega), zChain_pos s (by omega)]
      have hmax : max (1 : ℤ) ((max 1 (s n.toNat) : ℕ) : ℤ) = max (1 : ℤ) (s n.toNat : ℤ) := by
        omega
      rw [hmax]
      congr 1
      have h1 : (1 : ℤ) ≤ max 1 (s n.toNat : ℤ) := le_max_left 1 _
      exact ih _ (by omega) _ rfl

private lemma zChainFirstBelow_congr_tail {n : ℕ} {s₁ s₂ : ℕ → ℕ} {v : ℤ}
    (h : ∀ j : ℕ, n + 1 ≤ j → j ≤ v.toNat → s₁ j = s₂ j) :
    zChainFirstBelow n s₁ v = zChainFirstBelow n s₂ v := by
  induction hv_ind : v.toNat using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    conv_lhs => rw [zChainFirstBelow_def]
    conv_rhs => rw [zChainFirstBelow_def]
    split_ifs with hle
    · rfl
    · have hs : s₁ v.toNat = s₂ v.toNat := h v.toNat (by omega) (by omega)
      have hsp : stepPos s₁ v = stepPos s₂ v := by simp [stepPos_def, hs]
      rw [hsp]
      have := stepPos_pos s₂ v
      exact ih _ (by omega) (fun j hj1 hj2 => h j hj1 (by omega)) rfl

private lemma union_range_icc_prob_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} {F : Fin c × ℕ → Ω → ℕ}
    (hF : ∀ p, Measurable (F p)) (hindep : iIndepFun F P)
    {K K₀ n m : ℕ} (hK1 : 1 ≤ K) {ε : ℝ} (hε : 0 < ε)
    {I : ℕ → Ω → ℤ} {Λ : ℕ → Ω → ℕ}
    (hI_block : ∀ r, Measurable[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ Set.Ici (n + 1))] (I r))
    (hΛ_block : ∀ t ≤ n, Measurable[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ Set.Iic n)] (Λ t))
    (hΛ_meas : ∀ t, Measurable (Λ t))
    (hweak_K₀ : ∀ t ≥ K₀, P.real {ω | Λ t ω ≤ m} < ε / (2 * (K : ℝ))) :
    P.real (⋃ r ∈ Finset.range K, ⋃ t ∈ Finset.Icc K₀ n,
      {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) < ε / 2 := by
  have hdisj_sets : Disjoint (Set.Iic n) (Set.Ici (n + 1)) := by
    simp [Set.disjoint_left]
  have hterm_r : ∀ r ∈ Finset.range K,
      P.real (⋃ t ∈ Finset.Icc K₀ n, {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) <
        ε / (2 * (K : ℝ)) := fun r _ => by
    have hdisj_t : (Finset.Icc K₀ n : Set ℕ).PairwiseDisjoint
        (fun t => {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) := fun _ _ _ _ hne =>
      Set.disjoint_left.2 fun _ h1 h2 => hne (Int.ofNat.inj (h1.1.symm.trans h2.1))
    have hmeas_t : ∀ t ∈ Finset.Icc K₀ n,
        MeasurableSet ({ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) := fun t _ =>
      (((hI_block r).mono (blockSigma_le _ fun p _ => hF p) le_rfl)
        (measurableSet_singleton _)).inter ((hΛ_meas t) measurableSet_Iic)
    rw [measureReal_def, measure_biUnion_finset hdisj_t hmeas_t,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp_rw [← measureReal_def]
    have hfac : ∀ t ∈ Finset.Icc K₀ n,
        P.real ({ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) =
          P.real {ω | I r ω = (t : ℤ)} * P.real {ω | Λ t ω ≤ m} := fun t ht => by
      rw [Set.inter_comm, mul_comm]
      exact measureReal_inter_blockSigma_gen hF hindep hdisj_sets
        ((hΛ_block t (Finset.mem_Icc.1 ht).2) (measurableSet_Iic (a := m)))
        ((hI_block r) (measurableSet_singleton (t : ℤ)))
    rw [Finset.sum_congr rfl hfac]
    have hprob_sum_le : ∑ t ∈ Finset.Icc K₀ n, P.real {ω | I r ω = (t : ℤ)} ≤ 1 := by
      have hdisj_I : (Finset.Icc K₀ n : Set ℕ).PairwiseDisjoint (fun t => {ω | I r ω = (t : ℤ)}) :=
        fun _ _ _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (Int.ofNat.inj (h1.symm.trans h2))
      have hmeas_I : ∀ t ∈ Finset.Icc K₀ n, MeasurableSet {ω | I r ω = (t : ℤ)} := fun t _ =>
        ((hI_block r).mono (blockSigma_le _ fun p _ => hF p) le_rfl)
          (measurableSet_singleton _)
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
        ← measure_biUnion_finset hdisj_I hmeas_I, ← measureReal_def]
      exact measureReal_le_one
    by_cases hsum_zero : ∑ t ∈ Finset.Icc K₀ n, P.real {ω | I r ω = (t : ℤ)} = 0
    · have h0 : ∑ t ∈ Finset.Icc K₀ n,
          P.real {ω | I r ω = (t : ℤ)} * P.real {ω | Λ t ω ≤ m} = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => measureReal_nonneg)).1
            hsum_zero t ht
          rw [hz, zero_mul]
      rw [h0]; positivity
    · have hsum_pos : 0 < ∑ t ∈ Finset.Icc K₀ n, P.real {ω | I r ω = (t : ℤ)} :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Ne.symm hsum_zero)
      have hstrict : ∑ t ∈ Finset.Icc K₀ n,
            P.real {ω | I r ω = (t : ℤ)} * P.real {ω | Λ t ω ≤ m} <
          (ε / (2 * (K : ℝ))) * ∑ t ∈ Finset.Icc K₀ n, P.real {ω | I r ω = (t : ℤ)} := by
        rw [Finset.mul_sum]
        have hex : ∃ t ∈ Finset.Icc K₀ n, 0 < P.real {ω | I r ω = (t : ℤ)} := by
          by_contra hnone; push Not at hnone
          exact hsum_pos.ne' (Finset.sum_eq_zero fun t ht =>
            le_antisymm (hnone t ht) measureReal_nonneg)
        obtain ⟨t₀, ht₀, hpt₀⟩ := hex
        refine Finset.sum_lt_sum (fun t ht => ?_) ⟨t₀, ht₀, ?_⟩
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hweak_K₀ t (Finset.mem_Icc.1 ht).1).le
            measureReal_nonneg
        · rw [mul_comm]
          exact mul_lt_mul_of_pos_right (hweak_K₀ t₀ (Finset.mem_Icc.1 ht₀).1) hpt₀
      exact hstrict.trans_le (mul_le_of_le_one_right (by positivity) hprob_sum_le)
  have h1 := measureReal_biUnion_finset_le (μ := P) (Finset.range K)
    fun r => ⋃ t ∈ Finset.Icc K₀ n, {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}
  have h2 : ∑ r ∈ Finset.range K, P.real (⋃ t ∈ Finset.Icc K₀ n,
        {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) <
      ∑ _r ∈ Finset.range K, (ε / (2 * (K : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hK1⟩ hterm_r
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have heq : (K : ℝ) * (ε / (2 * (K : ℝ))) = ε / 2 := by field_simp [hKpos.ne']
  exact h1.trans_lt (h2.trans_eq heq)

private lemma k_L_to_infinity_null_m {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hweak : IsWeaklyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n))
    (K : ℕ) (hK1 : 1 ≤ K)
    (M' : ℕ → Ω → ℕ) (hM'_def : ∀ k ω, M' k ω =
      max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)))
    (hM'_meas : ∀ k, Measurable (M' k)) (hM'_ind : iIndepFun M' P)
    (hM'_id : ∀ k, IdentDistrib (M' k) (M' 0) P P)
    (hM'_int : Integrable (fun ω => (M' 0 ω : ℝ)) P)
    (hbar : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ n : ℕ,
      (m + windowBarrierTime K fun k => M' (m + k) ω) + K ≤ n →
        ∃ j ∈ Finset.Ico (m + windowBarrierTime K fun k => M' (m + k) ω)
          ((m + windowBarrierTime K fun k => M' (m + k) ω) + K),
          (j : ℤ) ∈ zChain (fun k => M' k ω) n)
    (m : ℕ) :
    P (⋂ N : ℕ, ⋃ k ≥ N, {ω | kNumLeaves (fun i r => Z i r ω) k ≤ m}) = 0 := by
  let F : Fin c × ℕ → Ω → ℕ := fun p ω => Z p.1 p.2 ω
  have hF : ∀ p, Measurable (F p) := fun p => hZ p.1 p.2
  let Λ : ℕ → Ω → ℕ := fun n ω => kNumLeaves (fun i r => Z i r ω) n
  have hΛ_meas : ∀ n, Measurable (Λ n) := fun n => measurable_kNumLeaves hZ n
  let T₀ : Ω → ℕ := fun ω => windowBarrierTime K (fun u => M' u ω)
  have hT₀_meas : Measurable T₀ :=
    (measurable_windowBarrierTime K).comp (measurable_pi_iff.2 hM'_meas)
  have hsum_M' : Summable (fun j : ℕ => P.real {ω | j + 1 ≤ M' 0 ω}) :=
    (integrable_natCast_iff_summable_tail (hM'_meas 0)).1 hM'_int
  suffices hlim : Tendsto (fun n : ℕ => P.real (⋃ k ≥ 2 * n, {ω | Λ k ω ≤ m})) atTop (𝓝 0) by
    have hle : ∀ n : ℕ, P.real (⋂ N : ℕ, ⋃ k ≥ N, {ω | Λ k ω ≤ m}) ≤
        P.real (⋃ k ≥ 2 * n, {ω | Λ k ω ≤ m}) := fun n =>
      measureReal_mono (Set.iInter_subset _ (2 * n))
    have hreal0 : P.real (⋂ N : ℕ, ⋃ k ≥ N, {ω | Λ k ω ≤ m}) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [isWeaklyConsistentConfigThree_def] at hweak
  obtain ⟨K₀', hK₀'⟩ := Metric.tendsto_atTop.1 (hweak m) (ε / (2 * (K : ℝ))) (by positivity)
  let K₀ : ℕ := max 1 K₀'
  have hK₀1 : 1 ≤ K₀ := le_max_left 1 K₀'
  have hweak_K₀ : ∀ t ≥ K₀, P.real {ω | Λ t ω ≤ m} < ε / (2 * (K : ℝ)) := fun t ht => by
    have hdist := hK₀' t ((le_max_right 1 K₀').trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
  have hT₀_lim : Tendsto (fun n : ℕ => P.real {ω | n < T₀ ω + K}) atTop (𝓝 0) := by
    have hinter : (⋂ n : ℕ, {ω | n < T₀ ω + K}) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]; exact ⟨T₀ ω + K, le_rfl⟩
    have hm_lim := tendsto_measure_iInter_atTop
      (fun n => ((hT₀_meas.add_const K) measurableSet_Ioi).nullMeasurableSet)
      (fun n₁ n₂ hn ω hω => lt_of_le_of_lt hn hω) ⟨0, measure_ne_top P _⟩
    rw [show (⋂ n : ℕ, (fun x => T₀ x + K) ⁻¹' Set.Ioi n) = ∅ from hinter, measure_empty]
      at hm_lim
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm_lim
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp.congr fun _ => by simp only [Function.comp_apply, measureReal_def]; rfl
  let S_tail : ℕ → ℝ := fun L => ∑' j : ℕ, P.real {ω | j + L + 1 ≤ M' 0 ω}
  have hS_lim : Tendsto S_tail atTop (𝓝 0) := by
    have heq : S_tail = fun L =>
        (∑' j : ℕ, P.real {ω | j + 1 ≤ M' 0 ω}) -
          ∑ j ∈ Finset.range L, P.real {ω | j + 1 ≤ M' 0 ω} := by
      ext L
      have hadd := hsum_M'.sum_add_tsum_nat_add L
      simp_rw [show ∀ j : ℕ, j + L + 1 = j + 1 + L from fun _ => by omega] at hadd ⊢
      change _ = (∑' j : ℕ, P.real {ω | j + 1 ≤ M' 0 ω}) - _
      simp_rw [show ∀ j : ℕ, P.real {ω | j + 1 + L ≤ M' 0 ω} =
          P.real {ω | j + L + 1 ≤ M' 0 ω} from fun j => by congr 2; ext ω; omega] at hadd
      linarith
    rw [heq]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j, P.real {ω | j + 1 ≤ M' 0 ω})).sub
      hsum_M'.hasSum.tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_order.1 hT₀_lim).2 (ε / 4) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((tendsto_order.1 hS_lim).2 (ε / 4) (by positivity))
  refine ⟨max K₀ (max N₁ (N₂ + K₀)), fun n hn => ?_⟩
  have hnK₀ : K₀ ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n + 1 - K₀ := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let Tn : Ω → ℕ := fun ω => windowBarrierTime K (fun u => M' (n + u) ω)
  let M'_of : (Fin c → ℕ → ℕ) → ℕ → ℕ :=
    fun x k => max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => x i k))
  let T_of : (Fin c → ℕ → ℕ) → ℕ :=
    fun x => windowBarrierTime K (fun u => M'_of x (n + u))
  let I_of : ℕ → (Fin c → ℕ → ℕ) → ℤ :=
    fun r x => zChainFirstBelow n (M'_of x) ((n + T_of x + r : ℕ) : ℤ)
  let I : ℕ → Ω → ℤ := fun r ω => I_of r (fun i j => Z i j ω)
  have hT_of_meas : Measurable T_of := (measurable_windowBarrierTime K).comp
    (measurable_pi_iff.2 fun u => (measurable_of_countable (f := fun v : Fin c → ℕ =>
      max 1 (Finset.univ.inf' Finset.univ_nonempty v))).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply (n + u)).comp (measurable_pi_apply i)))
  have hT_of_dep : ∀ x y : Fin c → ℕ → ℕ,
      (∀ i, ∀ j ∈ Set.Ici (n + 1), x i j = y i j) → T_of x = T_of y := by
    intro x y hxy
    refine windowBarrierTime_congr_pos fun u hu1 => ?_
    dsimp [M'_of]; congr 2; ext i; exact hxy i (n + u) (Set.mem_Ici.2 (by omega))
  have hI_of_meas : ∀ r, Measurable (I_of r) := fun r => by
    refine measurable_to_countable' fun a => ?_
    have hpre : I_of r ⁻¹' {a} = ⋃ t : ℕ,
        (T_of ⁻¹' {t}) ∩ {x : Fin c → ℕ → ℕ |
          zChainFirstBelow n (M'_of x) ((n + t + r : ℕ) : ℤ) = a} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_ofPred_eq, I_of]
      exact ⟨fun hx => ⟨T_of x, rfl, hx⟩, fun ⟨t, ht, hx⟩ => ht ▸ hx⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun t => (hT_of_meas (measurableSet_singleton t)).inter ?_
    have hm_fix : Measurable fun x : Fin c → ℕ → ℕ =>
        zChainFirstBelow n (M'_of x) ((n + t + r : ℕ) : ℤ) :=
      measurable_of_prefix_k (Ω := Fin c → ℕ → ℕ) (c := c) (N := n + t + r)
        (f := fun x : Fin c → ℕ → ℕ => zChainFirstBelow n (M'_of x) ((n + t + r : ℕ) : ℤ))
        (Z := fun i k x => x i k)
        (fun x y hxy => zChainFirstBelow_congr_tail fun j _ hj2 => by
          dsimp [M'_of]; congr 2; ext i; exact hxy i j (by omega))
        (fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i))
    exact hm_fix (measurableSet_singleton a)
  have hI_of_dep : ∀ r, ∀ x y : Fin c → ℕ → ℕ,
      (∀ i, ∀ j ∈ Set.Ici (n + 1), x i j = y i j) → I_of r x = I_of r y := by
    intro r x y hxy
    dsimp [I_of]
    rw [hT_of_dep x y hxy]
    exact zChainFirstBelow_congr_tail fun j hj1 _ => by
      dsimp [M'_of]; congr 2; ext i; exact hxy i j (Set.mem_Ici.2 hj1)
  have hI_block : ∀ r, Measurable[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ Set.Ici (n + 1))]
      (I r) := fun r => measurable_blockSigma_set (hI_of_meas r) (hI_of_dep r)
  have hΛ_block : ∀ t ≤ n,
      Measurable[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ Set.Iic n)] (Λ t) := fun t ht => by
    refine measurable_blockSigma_set (measurable_kNumLeaves (Z := fun i k (x : Fin c → ℕ → ℕ) =>
        x i k) (fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i)) t)
      fun x y hxy => ?_
    rw [kNumLeaves_def, kNumLeaves_def]
    congr 1
    ext z
    simp only [mem_kLeafSet_iff, kReachSet_congr fun i k _ hk2 =>
      hxy i k (Set.mem_Iic.2 ((hk2.trans_eq (Int.toNat_natCast t)).trans ht))]
  let B : Set Ω := ⋃ s : ℕ, {ω | n + 1 + s + 1 - K₀ ≤ M' (n + 1 + s) ω}
  let E_bar : Set Ω := {ω | n < Tn ω + K}
  have hTn_prob : P.real E_bar = P.real {ω | n < T₀ ω + K} := by
    have hidT : IdentDistrib Tn T₀ P P :=
      identDistrib_windowBarrierTime_shift hM'_meas hM'_ind hM'_id K n
    change P.real (((fun x => x + K) ∘ Tn) ⁻¹' Set.Ioi n) =
      P.real (((fun x => x + K) ∘ T₀) ⁻¹' Set.Ioi n)
    have hTn_meas : Measurable Tn :=
      (measurable_windowBarrierTime K).comp (measurable_pi_iff.2 fun u => hM'_meas (n + u))
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply ((measurable_add_const K).comp hTn_meas) measurableSet_Ioi,
      ← Measure.map_apply ((measurable_add_const K).comp hT₀_meas) measurableSet_Ioi,
      (hidT.comp (measurable_add_const K)).map_eq]
  have hB_prob : P.real B ≤ S_tail (n + 1 - K₀) := by
    have hsum_shift : Summable fun s : ℕ => P.real {ω | s + (n + 1 - K₀) + 1 ≤ M' 0 ω} :=
      (summable_nat_add_iff (n + 1 - K₀)).2 hsum_M'
    have henn : P B ≤ ENNReal.ofReal (S_tail (n + 1 - K₀)) := by
      calc P B ≤ ∑' s : ℕ, P {ω | n + 1 + s + 1 - K₀ ≤ M' (n + 1 + s) ω} :=
            measure_iUnion_le _
        _ = ∑' s : ℕ, ENNReal.ofReal (P.real {ω | s + (n + 1 - K₀) + 1 ≤ M' 0 ω}) := by
            refine tsum_congr fun s => ?_
            have hidx : n + 1 + s + 1 - K₀ = s + (n + 1 - K₀) + 1 := by omega
            rw [hidx, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
            congr 2
            change P (M' (n + 1 + s) ⁻¹' Set.Ici (s + (n + 1 - K₀) + 1)) =
              P (M' 0 ⁻¹' Set.Ici (s + (n + 1 - K₀) + 1))
            rw [← Measure.map_apply (hM'_meas (n + 1 + s)) measurableSet_Ici,
              ← Measure.map_apply (hM'_meas 0) measurableSet_Ici, (hM'_id (n + 1 + s)).map_eq]
        _ = ENNReal.ofReal (∑' s : ℕ, P.real {ω | s + (n + 1 - K₀) + 1 ≤ M' 0 ω}) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum_shift).symm
        _ = ENNReal.ofReal (S_tail (n + 1 - K₀)) := rfl
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg))
  have hcover : (⋃ k ≥ 2 * n, {ω | Λ k ω ≤ m}) ≤ᵐ[P]
      E_bar ∪ B ∪ ⋃ r ∈ Finset.range K, ⋃ t ∈ Finset.Icc K₀ n,
        {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m} := by
    filter_upwards [hbar n] with ω hω_bar hω_ev
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hω_ev
    rcases hω_ev with ⟨k, hk2n, hΛk⟩
    by_cases hE : ω ∈ E_bar
    · exact Or.inl (Or.inl hE)
    · by_cases hB : ω ∈ B
      · exact Or.inl (Or.inr hB)
      · right
        simp only [E_bar, Tn, Set.mem_ofPred_eq, not_lt] at hE
        simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hB
        have hk_ge : n + Tn ω + K ≤ k := by dsimp [Tn]; omega
        obtain ⟨j, hj_mem, hj_chain⟩ := hω_bar k hk_ge
        rw [Finset.mem_Ico] at hj_mem
        change n + Tn ω ≤ j ∧ j < n + Tn ω + K at hj_mem
        let r : ℕ := j - (n + Tn ω)
        have hr_lt : r < K := by omega
        have hj_eq : n + Tn ω + r = j := by omega
        have hM_eq : (fun s => M' s ω) = M'_of (fun i j => Z i j ω) :=
          funext fun s => hM'_def s ω
        have hIr_eq : I r ω = zChainFirstBelow n (fun s => M' s ω) (j : ℤ) := by
          change zChainFirstBelow n (M'_of fun i j => Z i j ω)
            ((n + T_of (fun i j => Z i j ω) + r : ℕ) : ℤ) = _
          have hT_eq : T_of (fun i j => Z i j ω) = Tn ω := by
            dsimp [T_of, Tn]; rw [← hM_eq]
          rw [hT_eq, hj_eq, ← hM_eq]
        have hIr_mem : I r ω ∈ zChain (fun s => M' s ω) k := by
          rw [hIr_eq]
          exact zChain_subset_of_mem hj_chain (zChainFirstBelow_mem_zChain n _ _)
        have hIr_le : I r ω ≤ (n : ℤ) := by
          rw [hIr_eq]; exact zChainFirstBelow_le n _ _
        have hIr_ge : (K₀ : ℤ) ≤ I r ω := by
          rw [hIr_eq]
          refine zChainFirstBelow_ge_of_forall (by omega : (n : ℤ) ≤ (j : ℤ))
            (by omega) fun v hv => ?_
          obtain ⟨s, rfl⟩ : ∃ s, v = n + 1 + s := ⟨v - (n + 1), by omega⟩
          have hbs := hB s
          have hsp : stepPos (fun u => M' u ω) ((n + 1 + s : ℕ) : ℤ) = M' (n + 1 + s) ω := by
            rw [stepPos_def, Int.toNat_natCast, hM'_def]
            omega
          rw [hsp]
          omega
        let t : ℕ := (I r ω).toNat
        have ht_cast : (t : ℤ) = I r ω := Int.toNat_of_nonneg (by omega)
        have ht_icc : t ∈ Finset.Icc K₀ n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hIr_reach : I r ω ∈ kReachSet (fun i s => Z i s ω) k := by
          refine kSChain_subset_kReachSet (fun i s => Z i s ω) k ?_
          rw [kSChain_def, ← zChain_max_one_eq_local,
            show (fun s => max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => Z i s ω))) =
              fun s => M' s ω from funext fun s => (hM'_def s ω).symm]
          exact hIr_mem
        have hΛt : Λ t ω ≤ m := by
          dsimp [Λ]
          rw [ht_cast]
          exact (kNumLeaves_mono_of_mem hIr_reach).trans hΛk
        exact Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hr_lt,
          Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨ht_icc, ht_cast.symm, hΛt⟩⟩⟩⟩
  have hsum_r_le : P.real (⋃ r ∈ Finset.range K, ⋃ t ∈ Finset.Icc K₀ n,
      {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) < ε / 2 :=
    union_range_icc_prob_lt hF hindep hK1 hε hI_block hΛ_block hΛ_meas hweak_K₀
  have hE_lt : P.real E_bar < ε / 4 := by
    rw [hTn_prob]; exact hN₁ n hnN₁
  have hB_lt : P.real B < ε / 4 := hB_prob.trans_lt (hN₂ _ hnN₂)
  calc P.real (⋃ k ≥ 2 * n, {ω | Λ k ω ≤ m})
      ≤ P.real (E_bar ∪ B ∪ ⋃ r ∈ Finset.range K, ⋃ t ∈ Finset.Icc K₀ n,
          {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)
    _ ≤ P.real (E_bar ∪ B) + P.real (⋃ r ∈ Finset.range K, ⋃ t ∈ Finset.Icc K₀ n,
          {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) := measureReal_union_le _ _
    _ ≤ (P.real E_bar + P.real B) + P.real (⋃ r ∈ Finset.range K, ⋃ t ∈ Finset.Icc K₀ n,
          {ω | I r ω = (t : ℤ)} ∩ {ω | Λ t ω ≤ m}) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

/-- Moderate-tail almost sure divergence of `Λ_n` in the `c`-choice (`c ≥ 2`) model
(`Surf2arXiv.tex:1054-1064`): when `Z` is aperiodic with `E Z = ∞` and
`E[min_{1 ≤ i ≤ c} Z^(i)] < ∞`, `Λ_n → ∞` almost surely (without requiring `q_1 > 0`). -/
theorem k_L_to_infinity_as {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hpos : P.map (Z 0 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hint : Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P) :
    IsStronglyConsistentConfigThree P
      (fun n ω => kNumLeaves (fun i r => Z i r ω) n) := by
  have hweak := k_weak_behavior_case_2 hc hZ hindep hid hpos haper hinf hint
  let M' : ℕ → Ω → ℕ := fun k ω =>
    max 1 (Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω))
  have hM'_meas : ∀ k, Measurable (M' k) := fun k =>
    measurable_const.max ((measurable_of_countable (f := fun x : Fin c → ℕ =>
      Finset.univ.inf' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i k))
  have hM'_ind : iIndepFun M' P := iIndepFun_of_slice hZ hindep
    (fun _ x => max 1 (Finset.univ.inf' Finset.univ_nonempty x))
    (fun _ => measurable_of_countable _)
  have hM'_id : ∀ k, IdentDistrib (M' k) (M' 0) P P := fun k => by
    have hk := hindep.precomp (g := fun i : Fin c => (i, k)) fun _ _ h => (Prod.mk.inj h).1
    have h0 := hindep.precomp (g := fun i : Fin c => (i, 0)) fun _ _ h => (Prod.mk.inj h).1
    have hZmin : ∀ r,
        Measurable fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i r ω) :=
      fun r => (measurable_of_countable (f := fun x : Fin c → ℕ =>
        Finset.univ.inf' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i r)
    have hmap_k : P.map (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) =
        minLaw c (P.map (Z 0 0)) := by
      rw [minLaw_eq_map_of_iid (fun i => hZ i k) hk (fun i => (hid i k).trans (hid 0 k).symm),
        (hid 0 k).map_eq]
    have hmap_0 : P.map (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω)) =
        minLaw c (P.map (Z 0 0)) :=
      minLaw_eq_map_of_iid (fun i => hZ i 0) h0 (fun i => hid i 0)
    have hid_min : IdentDistrib
        (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω))
        (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω)) P P :=
      ⟨(hZmin k).aemeasurable, (hZmin 0).aemeasurable, hmap_k.trans hmap_0.symm⟩
    exact hid_min.comp measurable_from_top
  have hM'_pos : P.map (M' 0) {0} = 0 := by
    rw [Measure.map_apply (hM'_meas 0) (measurableSet_singleton 0),
      show M' 0 ⁻¹' {0} = ∅ by ext ω; simp [M'], measure_empty]
  have hM'_int : Integrable (fun ω => (M' 0 ω : ℝ)) P :=
    ((integrable_const (1 : ℝ)).add hint).mono'
      (measurable_from_top.comp (hM'_meas 0)).aestronglyMeasurable (ae_of_all _ fun ω => by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by dsimp [M']; omega : M' 0 ω ≤ 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => Z i 0 ω)))
  obtain ⟨K, hK1, hbar⟩ :=
    exists_windowBarrierTime_of_integrable hM'_meas hM'_ind hM'_id hM'_pos hM'_int
  have hnull_m : ∀ m : ℕ,
      P (⋂ N : ℕ, ⋃ k ≥ N, {ω | kNumLeaves (fun i r => Z i r ω) k ≤ m}) = 0 :=
    k_L_to_infinity_null_m hZ hindep hweak K hK1 M' (fun _ _ => rfl)
      hM'_meas hM'_ind hM'_id hM'_int hbar
  have hzero_all :
      P (⋃ m : ℕ, ⋂ N : ℕ, ⋃ k ≥ N, {ω | kNumLeaves (fun i r => Z i r ω) k ≤ m}) = 0 :=
    measure_iUnion_null hnull_m
  rw [isStronglyConsistentConfigThree_def]
  have hae_not :
      ∀ᵐ ω ∂P, ω ∉ ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k ≥ N, {ω | kNumLeaves (fun i r => Z i r ω) k ≤ m} :=
    mem_ae_iff.2 (by
      change P ((⋃ m : ℕ, ⋂ N : ℕ, ⋃ k ≥ N,
        {ω | kNumLeaves (fun i r => Z i r ω) k ≤ m})ᶜ)ᶜ = 0
      rw [compl_compl]
      exact hzero_all)
  filter_upwards [hae_not] with ω hω
  rw [tendsto_atTop_atTop]
  intro m
  by_contra hnot
  push Not at hnot
  have : ω ∈ ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k ≥ N, {ω | kNumLeaves (fun i r => Z i r ω) k ≤ m} := by
    refine Set.mem_iUnion.2 ⟨m, Set.mem_iInter.2 fun N => ?_⟩
    obtain ⟨k, hkN, hklt⟩ := hnot N
    exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hkN, hklt.le⟩⟩
  exact hω this

/-- Two-choice moderate-tail almost sure divergence of `Λ_n`
(`Surf2arXiv.tex:535-538, 917-952`, Theorem `L to infinity almost surely`):
when `Z` is aperiodic with `E Z = ∞` and `E min(Z, W) < ∞`, `Λ_n → ∞` almost surely. -/
theorem L_to_infinity_as {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    IsStronglyConsistentConfigThree P
      (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) := by
  let ZW : Fin 2 → ℕ → Ω → ℕ := fun i k ω => pairFinTwo (fun r => Z r ω) (fun r => W r ω) i k
  have hZW : ∀ i k, Measurable (ZW i k) := fun i k => by fin_cases i <;> simp [ZW, hZ k, hW k]
  have hindep' : iIndepFun (fun p : Fin 2 × ℕ => ZW p.1 p.2) P := by
    let e : Fin 2 × ℕ → Bool × ℕ := fun p => (p.1 == 0, p.2)
    have he : Function.Injective e := fun ⟨i₁, _⟩ ⟨i₂, _⟩ h => by
      simp only [e, Prod.mk.injEq] at h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    convert hindep.precomp he with ⟨i, k⟩ ω; fin_cases i <;> simp [e, ZW]
  have hid' : ∀ i k, IdentDistrib (ZW i k) (ZW 0 0) P P := fun i k => by
    fin_cases i <;> simp [ZW, hidZ k, hidW k]
  have hZW00 : ZW 0 0 = Z 0 := funext fun ω => pairFinTwo_zero (fun r => Z r ω) (fun r => W r ω) 0
  have hpos' : P.map (ZW 0 0) {0} = 0 := hZW00 ▸ hpos
  have haper' : IsAperiodicDist (P.map (ZW 0 0)) := hZW00 ▸ haper
  have hinf' : ¬Integrable (fun ω => (ZW 0 0 ω : ℝ)) P := hZW00 ▸ hinf
  have hstrong := k_L_to_infinity_as (c := 2) le_rfl hZW hindep' hid' hpos' haper' hinf'
    (by simpa [ZW] using hint)
  simpa only [show ∀ (n : ℕ) (ω : Ω), numLeaves (fun k => Z k ω) (fun k => W k ω) n =
      kNumLeaves (fun i r => ZW i r ω) n from fun n ω => by
    rw [numLeaves_def, kNumLeaves_def,
      show (fun i r => ZW i r ω) = pairFinTwo (fun r => Z r ω) (fun r => W r ω) from rfl,
      kLeafSet_pairFinTwo]] using hstrong

/-- Moderate-tail strong consistency in configuration (iii) for preference values:
when `Z` is aperiodic with `E Z = ∞` and `E min(Z, W) < ∞`, and `(U_i)_{i ≤ 0}` are i.i.d.
`Uniform(0, 1)` independent of `(Z, W)`, `V_n → 0` almost surely (`Surf2arXiv.tex:338, 535`). -/
theorem ae_tendsto_prefVal_moderate_configThree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P)
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZWU_indep : IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n)
      atTop (𝓝 0) :=
  ae_tendsto_prefVal_of_isStronglyConsistentConfigThree hZ hW hindep hidZ hidW hU hU_law hU_indep
    hZWU_indep (L_to_infinity_as hZ hW hindep hidZ hidW hpos haper hinf hint)

end Papers.arxiv_2405_10455

end

end

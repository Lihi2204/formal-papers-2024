module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.LinearityTest
public import Papers.arxiv_2410_15187.SimModels

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Positivity of BLT Asymptotic Variances and Joint Theorem 2 Witness (`arXiv:2410.15187v1`)

Establishes strict positivity of every diagonal BLT asymptotic variance (`asympVar_bltWeight_pos`)
for nonvanishing linear filters driven by centered `L^6` i.i.d. innovations with `κ_2 > 0` and
`κ_4 ≥ 0`, and constructs a genuine joint non-vacuity witness
(`thm_lin_test_witness_ar2_expCentered`) instantiating Theorem 2 (`thm_lin_test`) on the
Section 5.1 AR(2) process with `Exp(1) - 1` innovations (`ar2Filter`, `expCenteredMeasure`,
`M = 1`) under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section LinearityTestWitness

private lemma pairRowBlock_disjoint {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    Pairwise fun r₁ r₂ : Fin m ↦ Disjoint (pairRowBlock A B r₁) (pairRowBlock A B r₂) := by
  intro r₁ r₂ hr
  refine disjoint_left.mpr ?_
  rintro (c | d) h₁ h₂
  · exact disjoint_left.mp (pairwiseDisjoint_rowSupport hA hr)
      (mem_rowSupport.mpr (inl_mem_pairRowBlock.mp h₁))
      (mem_rowSupport.mpr (inl_mem_pairRowBlock.mp h₂))
  · exact disjoint_left.mp (pairwiseDisjoint_rowSupport hB hr)
      (mem_rowSupport.mpr (inr_mem_pairRowBlock.mp h₁))
      (mem_rowSupport.mpr (inr_mem_pairRowBlock.mp h₂))

private lemma biUnion_pairRowBlock_univ {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    (Finset.univ : Finset (Fin m)).biUnion (pairRowBlock A B) = Finset.univ := by
  ext (c | d) <;> simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  · exact ⟨colOwner hA c, inl_mem_pairRowBlock.mpr (apply_colOwner_eq_one hA c)⟩
  · exact ⟨colOwner hB d, inr_mem_pairRowBlock.mpr (apply_colOwner_eq_one hB d)⟩

private lemma pairRowBlock_nonempty {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} (hA : IsBinaryPartitionMatrix A)
    (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) (r : Fin m) :
    (pairRowBlock A B r).Nonempty := by
  obtain ⟨c, hc⟩ := hA.2.1 r
  exact ⟨Sum.inl c, inl_mem_pairRowBlock.mpr hc⟩

private lemma pairRowBlock_card_eq_add {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) (r : Fin m) :
    (pairRowBlock A B r).card = (rowSupport A r).card + (rowSupport B r).card := by
  let e : rowSupport A r ⊕ rowSupport B r ≃ pairRowBlock A B r :=
    { toFun := Sum.elim (fun c ↦ ⟨Sum.inl c.1, inl_mem_pairRowBlock.mpr (mem_rowSupport.mp c.2)⟩)
        (fun d ↦ ⟨Sum.inr d.1, inr_mem_pairRowBlock.mpr (mem_rowSupport.mp d.2)⟩)
      invFun := fun x ↦ match x with
        | ⟨Sum.inl c, hx⟩ => Sum.inl ⟨c, mem_rowSupport.mpr (inl_mem_pairRowBlock.mp hx)⟩
        | ⟨Sum.inr d, hx⟩ => Sum.inr ⟨d, mem_rowSupport.mpr (inr_mem_pairRowBlock.mp hx)⟩
      left_inv := by rintro (⟨c, hc⟩ | ⟨d, hd⟩) <;> rfl
      right_inv := by rintro ⟨(c | d), hx⟩ <;> rfl }
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e.symm

private lemma sum_pairRowBlock_elim {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) (r : Fin m) :
    (∑ x ∈ pairRowBlock A B r, (Sum.elim (zeroSumAugment θ) (-zeroSumAugment ω)) x) =
      (∑ c, (A r c : ℝ) * zeroSumAugment θ c) - ∑ d, (B r d : ℝ) * zeroSumAugment ω d := by
  have hdisj : Disjoint ((rowSupport A r).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((rowSupport B r).map ⟨Sum.inr, Sum.inr_injective⟩) :=
    disjoint_left.mpr fun x h₁ h₂ ↦ by
      obtain ⟨c, _, rfl⟩ := mem_map.mp h₁
      obtain ⟨d, _, hEq⟩ := mem_map.mp h₂
      exact Sum.inl_ne_inr hEq.symm
  rw [pairRowBlock_def, sum_union hdisj, sum_map, sum_map]
  simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  · calc ∑ c ∈ rowSupport A r, zeroSumAugment θ c
        = ∑ c ∈ Finset.univ.filter (fun c ↦ A r c = 1), zeroSumAugment θ c := rfl
      _ = ∑ c, (A r c : ℝ) * zeroSumAugment θ c := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun c _ ↦ ?_
          rcases hA.1 r c with hc | hc <;> simp [hc]
  · calc ∑ d ∈ rowSupport B r, zeroSumAugment ω d
        = ∑ d ∈ Finset.univ.filter (fun d ↦ B r d = 1), zeroSumAugment ω d := rfl
      _ = ∑ d, (B r d : ℝ) * zeroSumAugment ω d := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun d _ ↦ ?_
          rcases hB.1 r d with hd | hd <;> simp [hd]

private lemma blockPolyspectrumProd_twoSidedLinearProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    {A B : Matrix (Fin m) (Fin 3) ℕ} (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) {θ ω : Fin 2 → ℝ}
    (hcong : IsModRowCongruent A B θ ω) :
    blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B θ ω =
      (∏ r : Fin m, (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ)) *
        (bltPsi ψ θ * conj (bltPsi ψ ω)) := by
  let ξ : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (zeroSumAugment θ) (-zeroSumAugment ω)
  have hrow (r : Fin m) :
      polyspectralDensity (twoSidedLinearProcess ψ ε) P (blockFreqVec A B r θ ω) =
        (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ) *
          ∏ x ∈ pairRowBlock A B r, filterTransferFun ψ (ξ x) := by
    let S := pairRowBlock A B r
    have hS_pos : 1 ≤ S.card := one_le_card.mpr (pairRowBlock_nonempty hA B r)
    have hS_le : S.card ≤ 6 := (Finset.card_le_univ S).trans (by simp)
    have hk : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hS_pos
    have hmem : MemLp (ε 0) (((S.card - 1 + 1 : ℕ) : ℝ≥0∞)) P :=
      hεLp.mono_exponent (by exact_mod_cast hk.symm ▸ hS_le)
    rw [polyspectralDensity_twoSidedLinearProcess hε hmem hψ, hk, mul_assoc]
    congr 1
    let iso : Fin (S.card - 1 + 1) ≃ S := (Fin.castOrderIso hk).toEquiv.trans S.equivFin.symm
    let u_last : S := S.equivFin.symm ⟨S.card - 1, Nat.sub_lt hS_pos zero_lt_one⟩
    have hiso_last : iso (Fin.last (S.card - 1)) = u_last := by
      apply S.equivFin.injective
      ext
      simp [iso, u_last]
    have hiso_cast (i : Fin (S.card - 1)) :
        blockFreqVec A B r θ ω i = ξ (iso i.castSucc).1 := by
      rw [blockFreqVec_def]; rfl
    have hsum_split : (∑ x ∈ S, ξ x) =
        ξ u_last.1 + ∑ i : Fin (S.card - 1), blockFreqVec A B r θ ω i := by
      have hbi : (∑ x ∈ S, ξ x) = ∑ j : Fin (S.card - 1 + 1), ξ (iso j).1 := by
        rw [← Finset.sum_coe_sort S ξ]
        exact (Fintype.sum_equiv iso _ _ fun _ ↦ rfl).symm
      rw [hbi, Fin.sum_univ_castSucc, hiso_last, add_comm]
      congr 1
    have hprod_split : (∏ x ∈ S, filterTransferFun ψ (ξ x)) =
        filterTransferFun ψ (ξ u_last.1) *
          ∏ i : Fin (S.card - 1), filterTransferFun ψ (blockFreqVec A B r θ ω i) := by
      have hbi : (∏ x ∈ S, filterTransferFun ψ (ξ x)) =
          ∏ j : Fin (S.card - 1 + 1), filterTransferFun ψ (ξ (iso j).1) := by
        rw [← Finset.prod_coe_sort S (fun x ↦ filterTransferFun ψ (ξ x))]
        exact (Fintype.prod_equiv iso _ _ fun _ ↦ rfl).symm
      rw [hbi, Fin.prod_univ_castSucc, hiso_last, mul_comm]
      congr 1
    obtain ⟨q, hq⟩ := hcong r
    rw [← sum_pairRowBlock_elim hA hB θ ω r] at hq
    have harg : -∑ i : Fin (S.card - 1), blockFreqVec A B r θ ω i =
        ξ u_last.1 + 2 * Real.pi * ((-q : ℤ) : ℝ) := by
      push_cast; linarith
    rw [hprod_split, harg, filterTransferFun_add_two_pi_int]
  rw [blockPolyspectrumProd_def, Finset.prod_congr rfl fun r _ ↦ hrow r,
    Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_biUnion (fun r₁ _ r₂ _ hr ↦ pairRowBlock_disjoint hA hB hr),
    biUnion_pairRowBlock_univ hA hB, Fintype.prod_sum_type, Fin.prod_univ_three,
    Fin.prod_univ_three, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
    show (1 : Fin 3) = Fin.castSucc 1 from rfl, show (2 : Fin 3) = Fin.last 2 from rfl]
  simp only [ξ, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, zeroSumAugment_castSucc,
    zeroSumAugment_last, Fin.sum_univ_two, bltPsi_apply, map_mul, conj_filterTransferFun,
    neg_neg]

private lemma bltWeight_mul_conj_mul_blockPolyspectrumProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    {A B : Matrix (Fin m) (Fin 3) ℕ} (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) (j k : ℤ) {θ ω : Fin 2 → ℝ}
    (hcong : IsModRowCongruent A B θ ω) :
    bltWeight ψ j k θ * conj (bltWeight ψ j k ω) *
        blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B θ ω =
      (∏ r : Fin m, (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ)) *
        cexp (I * ((j : ℂ) * ((θ 0 : ℂ) - (ω 0 : ℂ)) +
          (k : ℂ) * ((θ 1 : ℂ) - (ω 1 : ℂ)))) := by
  rw [blockPolyspectrumProd_twoSidedLinearProcess hψ hε hεLp hA hB hcong,
    bltWeight_apply, bltWeight_apply, map_div₀, ← Complex.exp_conj]
  have h1 : bltPsi ψ θ ≠ 0 := bltPsi_ne_zero hψ_ne θ
  have h2 : conj (bltPsi ψ ω) ≠ 0 := star_ne_zero.mpr (bltPsi_ne_zero hψ_ne ω)
  have hexp :
      cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) *
          cexp ((starRingEnd ℂ) (I * ((j : ℂ) * (ω 0 : ℂ) + (k : ℂ) * (ω 1 : ℂ)))) =
        cexp (I * ((j : ℂ) * ((θ 0 : ℂ) - (ω 0 : ℂ)) +
          (k : ℂ) * ((θ 1 : ℂ) - (ω 1 : ℂ)))) := by
    rw [← exp_add]
    congr 1
    simp only [map_mul, conj_I, map_add, map_intCast, conj_ofReal]
    ring
  calc (cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) / bltPsi ψ θ) *
        (cexp ((starRingEnd ℂ) (I * ((j : ℂ) * (ω 0 : ℂ) + (k : ℂ) * (ω 1 : ℂ)))) /
          (starRingEnd ℂ) (bltPsi ψ ω)) *
        ((∏ r : Fin m, (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ)) *
          (bltPsi ψ θ * (starRingEnd ℂ) (bltPsi ψ ω)))
      = (∏ r : Fin m, (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ)) *
          (cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) *
            cexp ((starRingEnd ℂ) (I * ((j : ℂ) * (ω 0 : ℂ) + (k : ℂ) * (ω 1 : ℂ))))) := by
        field_simp [h1, h2]
    _ = _ := by rw [hexp]

private lemma setIntegral_torusBox_cexp_linear_ite {d : ℕ} (c : Fin d → ℤ) :
    ∫ z in torusBox d, cexp (I * ∑ i : Fin d, (c i : ℂ) * (z i : ℂ)) ∂(torusMeasure d) =
      if c = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [Complex.real_smul, torusMeasure_torusBox_real]
  · rw [ite_eq_right hc]
    have hint1 (m : ℤ) : ∫ x in Icc (-Real.pi) Real.pi, cexp (I * (m : ℂ) * (x : ℂ)) =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
      by_cases hm : m = 0
      · subst hm
        simp [Real.volume_real_Icc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        ring
      · rw [ite_eq_right hm, ← setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        let c₀ : ℂ := I * (m : ℂ)
        have hc₀ : c₀ ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ ↦ cexp (c₀ * (x : ℂ)))
            (fun x _ ↦ by simpa [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hc₀] using
              (((ofRealCLM.hasDerivAt (x := x)).const_mul c₀).cexp).div_const c₀)
            ((by fun_prop : Continuous fun x : ℝ ↦ cexp (c₀ * (x : ℂ))).intervalIntegrable _ _),
          show cexp (c₀ * (Real.pi : ℂ)) = cexp (c₀ * ((-Real.pi : ℝ) : ℂ)) by
            rw [show c₀ * (Real.pi : ℂ) =
                c₀ * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * I) by
              dsimp [c₀]; push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one],
          sub_self]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    simp only [Pi.zero_apply] at hi₀
    rw [torusMeasure_def, torusBox_def, Measure.restrict_pi_pi (fun _ ↦ volume) _,
      show (fun z : Fin d → ℝ ↦ cexp (I * ∑ i : Fin d, (c i : ℂ) * (z i : ℂ))) =
        fun z ↦ ∏ i : Fin d, cexp (I * (c i : ℂ) * (z i : ℂ)) from funext fun z ↦ by
          rw [mul_sum, exp_sum]; exact prod_congr rfl fun _ _ ↦ by ring_nf,
      integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦ cexp (I * (c i : ℂ) * (x : ℂ)))]
    exact prod_eq_zero (mem_univ i₀) (by rw [hint1 (c i₀), ite_eq_right hi₀])

private lemma setIntegral_blt_phase {m : ℕ} (hm : 1 ≤ m)
    {A B : Matrix (Fin m) (Fin 3) ℕ} (hA : IsBinaryPartitionMatrix A)
    (j k : ℤ) (c : Fin (2 + 1 - m + 2) → ℤ)
    (hlin : ∀ z : Fin (2 + 1 - m + 2) → ℝ, ∃ q : ℤ,
      ((j : ℝ) * (constrainedTheta hm hA B z 0 -
          constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0) +
        (k : ℝ) * (constrainedTheta hm hA B z 1 -
          constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1)) -
        ∑ i : Fin (2 + 1 - m + 2), (c i : ℝ) * z i = 2 * Real.pi * (q : ℝ)) :
    (∫ z in torusBox (2 + 1 - m + 2),
      cexp (I * ((j : ℂ) * ((constrainedTheta hm hA B z 0 : ℂ) -
            (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
          (k : ℂ) * ((constrainedTheta hm hA B z 1 : ℂ) -
            (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1 : ℂ))))
      ∂(torusMeasure (2 + 1 - m + 2))) =
      if c = 0 then ((2 * Real.pi) ^ (2 + 1 - m + 2) : ℂ) else 0 := by
  have heq (z : Fin (2 + 1 - m + 2) → ℝ) :
      cexp (I * ((j : ℂ) * ((constrainedTheta hm hA B z 0 : ℂ) -
            (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
          (k : ℂ) * ((constrainedTheta hm hA B z 1 : ℂ) -
            (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1 : ℂ)))) =
        cexp (I * ∑ i : Fin (2 + 1 - m + 2), (c i : ℂ) * (z i : ℂ)) := by
    obtain ⟨q, hq⟩ := hlin z
    have hc : (j : ℂ) * ((constrainedTheta hm hA B z 0 : ℂ) -
          (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
        (k : ℂ) * ((constrainedTheta hm hA B z 1 : ℂ) -
          (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1 : ℂ)) =
        (∑ i : Fin (2 + 1 - m + 2), (c i : ℂ) * (z i : ℂ)) + (q : ℂ) * (2 * Real.pi) := by
      exact_mod_cast (by linarith :
        ((j : ℝ) * (constrainedTheta hm hA B z 0 -
            constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0) +
          (k : ℝ) * (constrainedTheta hm hA B z 1 -
            constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1)) =
        (∑ i : Fin (2 + 1 - m + 2), (c i : ℝ) * z i) + (q : ℝ) * (2 * Real.pi))
    rw [hc, mul_add, show I * ((q : ℂ) * (2 * Real.pi)) = (q : ℂ) * (2 * Real.pi * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ heq z,
    setIntegral_torusBox_cexp_linear_ite c]

private lemma asympCovLayer_bltWeight_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    {j k : ℤ} (hjk : (j, k) ≠ (0, 0)) :
    asympCovLayer (twoSidedLinearProcess ψ ε) P (bltWeight ψ j k) (bltWeight ψ j k) 1 le_rfl =
      0 := by
  rw [asympCovLayer_def]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun A hA ↦ sum_eq_zero fun B hB ↦ ?_)
  have hAb := mem_validPartitionMatrices.mp hA
  have hBb := mem_validPartitionMatrices.mp hB
  simp only [hAb, ↓reduceDIte]
  have hfree : freeCols hAb = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [card_freeCols le_rfl hAb])
  have h0m : (0 : Fin 2) ∈ freeCols hAb := by rw [hfree]; exact Finset.mem_univ _
  have h1m : (1 : Fin 2) ∈ freeCols hAb := by rw [hfree]; exact Finset.mem_univ _
  let r₀ := (freeColIso le_rfl hAb).symm ⟨0, h0m⟩
  let r₁ := (freeColIso le_rfl hAb).symm ⟨1, h1m⟩
  have hne : r₀ ≠ r₁ := fun h ↦ absurd (congrArg (fun r ↦ (freeColIso le_rfl hAb r).1) h)
    (by simp only [r₀, r₁, OrderIso.apply_symm_apply]; decide)
  let c : Fin 4 → ℤ := fun idx ↦
    if idx = Fin.castAdd 2 r₀ then j
    else if idx = Fin.castAdd 2 r₁ then k
    else if idx = 2 then -j
    else -k
  have hc_ne : c ≠ 0 := by
    intro h0
    have h2 : c 2 = 0 := congrFun h0 2
    have h3 : c 3 = 0 := congrFun h0 3
    have hlt₀ : (Fin.castAdd 2 r₀ : Fin 4).1 < 2 := r₀.2
    have hlt₁ : (Fin.castAdd 2 r₁ : Fin 4).1 < 2 := r₁.2
    have hn2₀ : (2 : Fin 4) ≠ Fin.castAdd 2 r₀ := Fin.ne_of_val_ne (by omega)
    have hn2₁ : (2 : Fin 4) ≠ Fin.castAdd 2 r₁ := Fin.ne_of_val_ne (by omega)
    have hn3₀ : (3 : Fin 4) ≠ Fin.castAdd 2 r₀ := Fin.ne_of_val_ne (by omega)
    have hn3₁ : (3 : Fin 4) ≠ Fin.castAdd 2 r₁ := Fin.ne_of_val_ne (by omega)
    simp only [c, hn2₀, hn2₁, hn3₀, hn3₁, ↓reduceIte,
      show (3 : Fin 4) ≠ 2 by decide] at h2 h3
    exact hjk (Prod.ext (by omega) (by omega))
  have heq_int :
      (∫ z in torusBox (2 + 1 - 1 + 2),
        bltWeight ψ j k (constrainedTheta le_rfl hAb B z) *
          conj (bltWeight ψ j k (constrainedOmega (m := 1) (k₁ := 2) (k₂ := 2) z)) *
          blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B
            (constrainedTheta le_rfl hAb B z)
            (constrainedOmega (m := 1) (k₁ := 2) (k₂ := 2) z)
        ∂(torusMeasure (2 + 1 - 1 + 2))) =
      (diagCumulant (pairRowBlock A B 0).card (ε 0) P : ℂ) *
        ∫ z in torusBox (2 + 1 - 1 + 2),
          cexp (I * ((j : ℂ) * ((constrainedTheta le_rfl hAb B z 0 : ℂ) -
                (constrainedOmega (m := 1) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
              (k : ℂ) * ((constrainedTheta le_rfl hAb B z 1 : ℂ) -
                (constrainedOmega (m := 1) (k₁ := 2) (k₂ := 2) z 1 : ℂ))))
          ∂(torusMeasure (2 + 1 - 1 + 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ ?_
    rw [bltWeight_mul_conj_mul_blockPolyspectrumProd hψ hψ_ne hε hεLp hAb hBb j k
      (isModRowCongruent_constrained le_rfl hAb hBb z), Fin.prod_univ_one]
  rw [heq_int, setIntegral_blt_phase le_rfl hAb j k c fun z ↦ ?_,
    ite_eq_right hc_ne, mul_zero]
  obtain ⟨q₀, hq₀⟩ := exists_int_sub_torusMod2Pi (z (Fin.castAdd 2 r₀))
  obtain ⟨q₁, hq₁⟩ := exists_int_sub_torusMod2Pi (z (Fin.castAdd 2 r₁))
  obtain ⟨q₂, hq₂⟩ := exists_int_sub_torusMod2Pi (z 2)
  obtain ⟨q₃, hq₃⟩ := exists_int_sub_torusMod2Pi (z 3)
  have hsum_c : ∑ idx : Fin 4, (c idx : ℝ) * z idx =
      (j : ℝ) * z (Fin.castAdd 2 r₀) + (k : ℝ) * z (Fin.castAdd 2 r₁) -
        (j : ℝ) * z 2 - (k : ℝ) * z 3 := by
    have h2₀ : (Fin.castAdd 2 r₀ : Fin 4) ≠ 2 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; have := r₀.2; omega
    have h3₀ : (Fin.castAdd 2 r₀ : Fin 4) ≠ 3 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; have := r₀.2; omega
    have h2₁ : (Fin.castAdd 2 r₁ : Fin 4) ≠ 2 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; have := r₁.2; omega
    have h3₁ : (Fin.castAdd 2 r₁ : Fin 4) ≠ 3 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; have := r₁.2; omega
    have hr01 : Fin.castAdd 2 r₀ ≠ Fin.castAdd 2 r₁ := fun h ↦
      hne (Fin.ext (by simpa using Fin.ext_iff.mp h))
    have hsub : ({Fin.castAdd 2 r₀, Fin.castAdd 2 r₁, 2, 3} : Finset (Fin 4)) = Finset.univ := by
      have hc4 : ({Fin.castAdd 2 r₀, Fin.castAdd 2 r₁, 2, 3} : Finset (Fin 4)).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          Finset.card_singleton]
        · simp
        · simp [h2₁, h3₁]
        · simp [hr01, h2₀, h3₀]
      exact Finset.eq_univ_of_card _ (by rw [hc4, Fintype.card_fin])
    rw [← hsub, sum_insert (by simp [hr01, h2₀, h3₀]),
      sum_insert (by simp [h2₁, h3₁]), sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset _)),
      sum_singleton]
    simp only [c, ↓reduceIte, hr01.symm, h2₀.symm, h2₁.symm, h3₀.symm, h3₁.symm,
      show (3 : Fin 4) ≠ 2 by decide]
    push_cast; ring
  refine ⟨-(j * q₀ + k * q₁ - j * q₂ - k * q₃), ?_⟩
  rw [constrainedTheta_of_mem_freeCols le_rfl hAb B z h0m,
    constrainedTheta_of_mem_freeCols le_rfl hAb B z h1m,
    constrainedOmega_def, constrainedOmega_def,
    show (Fin.natAdd (2 + 1 - 1) (0 : Fin 2) : Fin 4) = 2 from rfl,
    show (Fin.natAdd (2 + 1 - 1) (1 : Fin 2) : Fin 4) = 3 from rfl, hsum_c]
  push_cast; linear_combination -(j : ℝ) * hq₀ - (k : ℝ) * hq₁ + (j : ℝ) * hq₂ + (k : ℝ) * hq₃

private lemma eq_of_row_eq_two {A B : Matrix (Fin 2) (Fin 3) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (i₀ : Fin 2) (hrow : ∀ d : Fin 3, B i₀ d = A i₀ d) : B = A := by
  let i₁ : Fin 2 := if i₀ = 0 then 1 else 0
  have hi₁ : i₁ ≠ i₀ := by fin_cases i₀ <;> decide
  have hu : (Finset.univ : Finset (Fin 2)) = {i₀, i₁} := by fin_cases i₀ <;> decide
  ext r d
  have hsumB := hB.2.2 d
  have hsumA := hA.2.2 d
  rw [hu, sum_pair hi₁.symm] at hsumB hsumA
  rcases (by fin_cases i₀ <;> fin_cases r <;> simp [i₁] : r = i₀ ∨ r = i₁) with rfl | rfl
  · exact hrow d
  · rw [hrow d] at hsumB; omega

private lemma two_row_prod_diagCumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℤ → Ω → ℝ) {A : Matrix (Fin 2) (Fin 3) ℕ} (hA : IsBinaryPartitionMatrix A) :
    (∏ r : Fin 2, diagCumulant (pairRowBlock A A r).card (ε 0) P) =
      diagCumulant 2 (ε 0) P * diagCumulant 4 (ε 0) P := by
  have hs0 : (rowSupport A 0).card + (rowSupport A 1).card = 3 := by
    have h := sum_row_sum_eq hA
    simp_rw [← card_rowSupport hA] at h
    simpa [Fin.sum_univ_two] using h
  have hc0 := one_le_card.mpr (rowSupport_nonempty hA 0)
  have hc1 := one_le_card.mpr (rowSupport_nonempty hA 1)
  have h0 : (pairRowBlock A A 0).card = 2 * (rowSupport A 0).card := by
    rw [pairRowBlock_card_eq_add, two_mul]
  have h1 : (pairRowBlock A A 1).card = 2 * (rowSupport A 1).card := by
    rw [pairRowBlock_card_eq_add, two_mul]
  rw [Fin.prod_univ_two, h0, h1]
  rcases (by omega : (rowSupport A 0).card = 1 ∧ (rowSupport A 1).card = 2 ∨
      (rowSupport A 0).card = 2 ∧ (rowSupport A 1).card = 1) with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · rw [h0', h1']
  · rw [h0', h1', mul_comm]

private lemma zeroSumAugment_three (v : Fin 2 → ℝ) :
    zeroSumAugment v 0 = v 0 ∧ zeroSumAugment v 1 = v 1 ∧
      zeroSumAugment v 2 = -(v 0 + v 1) := by
  refine ⟨zeroSumAugment_castSucc v 0, zeroSumAugment_castSucc v 1, ?_⟩
  simpa [Fin.sum_univ_two] using zeroSumAugment_last v

private lemma asympCovLayer_bltWeight_two_re_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hk2 : 0 ≤ diagCumulant 2 (ε 0) P) (hk4 : 0 ≤ diagCumulant 4 (ε 0) P)
    {j k : ℤ} (hjk : (j, k) ≠ (0, 0)) :
    0 ≤ (asympCovLayer (twoSidedLinearProcess ψ ε) P (bltWeight ψ j k)
      (bltWeight ψ j k) 2 (by omega)).re := by
  rw [asympCovLayer_def]
  have hpref : 0 ≤ (2 * Real.pi) ^ (2 - 1) / ((2 : ℕ).factorial : ℝ) := by positivity
  rw [Complex.re_ofReal_mul]
  refine mul_nonneg hpref ?_
  rw [Complex.re_sum]
  refine sum_nonneg fun A hA ↦ ?_
  rw [Complex.re_sum]
  refine sum_nonneg fun B hB ↦ ?_
  have hAb := mem_validPartitionMatrices.mp hA
  have hBb := mem_validPartitionMatrices.mp hB
  simp only [hAb, ↓reduceDIte]
  let i₁ : Fin 2 := lastRow hAb
  let i₀ : Fin 2 := if i₁ = 0 then 1 else 0
  have hi₀ : i₀ ≠ i₁ := by
    dsimp [i₀]
    split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  let fcol : Fin 2 := (freeColIso (by omega : 1 ≤ 2) hAb 0).1
  have hfcol_mem : fcol ∈ freeCols hAb := (freeColIso (by omega : 1 ≤ 2) hAb 0).2
  let pcol : Fin 2 := rowPivot hAb i₀ hi₀
  have hpcol_eq : A i₀ pcol.castSucc = 1 := apply_rowPivot_eq_one hAb i₀ hi₀
  have hf_ne_p : fcol ≠ pcol := fun h ↦
    (mem_sdiff.mp hfcol_mem).2 (h ▸ mem_map.mpr ⟨⟨i₀, hi₀⟩, mem_univ _, rfl⟩)
  have hf01 : fcol = 0 ∨ fcol = 1 := by
    obtain ⟨v, hv⟩ := fcol
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> [left; right] <;> rfl
  have hp01 : pcol = 0 ∨ pcol = 1 := by
    obtain ⟨v, hv⟩ := pcol
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> [left; right] <;> rfl
  let a : ℕ := A i₀ fcol.castSucc
  have ha01 : a = 0 ∨ a = 1 := hAb.1 i₀ fcol.castSucc
  have hAi0_last : A i₀ (Fin.last 2) = 0 := apply_eq_zero_of_ne_colOwner hAb hi₀
  let cf : ℤ := if fcol = 0 then j else k
  let cp : ℤ := if pcol = 0 then j else k
  let c : Fin 3 → ℤ :=
    ![cf - cp * (a : ℤ),
      cp * ((B i₀ 0 : ℤ) - (B i₀ 2 : ℤ)) - j,
      cp * ((B i₀ 1 : ℤ) - (B i₀ 2 : ℤ)) - k]
  have hint_prod :
      (∫ z in torusBox (2 + 1 - 2 + 2),
        bltWeight ψ j k (constrainedTheta (by omega : 1 ≤ 2) hAb B z) *
          conj (bltWeight ψ j k (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)) *
          blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B
            (constrainedTheta (by omega : 1 ≤ 2) hAb B z)
            (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)
        ∂(torusMeasure (2 + 1 - 2 + 2))) =
      (∏ r : Fin 2, (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ)) *
        ∫ z in torusBox (2 + 1 - 2 + 2),
          cexp (I * ((j : ℂ) * ((constrainedTheta (by omega : 1 ≤ 2) hAb B z 0 : ℂ) -
                (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
              (k : ℂ) * ((constrainedTheta (by omega : 1 ≤ 2) hAb B z 1 : ℂ) -
                (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z 1 : ℂ))))
          ∂(torusMeasure (2 + 1 - 2 + 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ ?_
    exact bltWeight_mul_conj_mul_blockPolyspectrumProd hψ hψ_ne hε hεLp hAb hBb j k
      (isModRowCongruent_constrained (by omega : 1 ≤ 2) hAb hBb z)
  have hphase :
      (∫ z in torusBox (2 + 1 - 2 + 2),
        cexp (I * ((j : ℂ) * ((constrainedTheta (by omega : 1 ≤ 2) hAb B z 0 : ℂ) -
              (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
            (k : ℂ) * ((constrainedTheta (by omega : 1 ≤ 2) hAb B z 1 : ℂ) -
              (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z 1 : ℂ))))
        ∂(torusMeasure (2 + 1 - 2 + 2))) = if c = 0 then ((2 * Real.pi) ^ 3 : ℂ) else 0 := by
    refine setIntegral_blt_phase (by omega : 1 ≤ 2) hAb j k c fun z ↦ ?_
    have hθf : constrainedTheta (by omega : 1 ≤ 2) hAb B z fcol = torusMod2Pi (z 0) := by
      rw [constrainedTheta_of_mem_freeCols (by omega : 1 ≤ 2) hAb B z hfcol_mem]
      congr 1; simp [fcol]
    have hθp : constrainedTheta (by omega : 1 ≤ 2) hAb B z pcol =
        torusMod2Pi (pivotLinearArg (by omega : 1 ≤ 2) hAb B i₀ z) :=
      constrainedTheta_rowPivot (by omega : 1 ≤ 2) hAb B z hi₀
    have hpiv : pivotLinearArg (by omega : 1 ≤ 2) hAb B i₀ z =
        ((B i₀ 0 : ℝ) - (B i₀ 2 : ℝ)) * z 1 +
          ((B i₀ 1 : ℝ) - (B i₀ 2 : ℝ)) * z 2 - (a : ℝ) * z 0 := by
      rw [pivotLinearArg_def, Fin.sum_univ_three, Fin.sum_univ_one]
      obtain ⟨h0, h1, h2⟩ := zeroSumAugment_three (fun j ↦ z (Fin.natAdd (2 + 1 - 2) j))
      rw [h0, h1, h2]
      have hnat0 : z (Fin.natAdd (2 + 1 - 2) 0) = z 1 := rfl
      have hnat1 : z (Fin.natAdd (2 + 1 - 2) 1) = z 2 := rfl
      have hfree0 : (freeColIso (by omega : 1 ≤ 2) hAb 0).1 = fcol := rfl
      have hcast0 : z (Fin.castAdd 2 0) = z 0 := rfl
      rw [hnat0, hnat1, hfree0, hcast0]
      change _ - (A i₀ fcol.castSucc : ℝ) * z 0 = _
      ring
    obtain ⟨q₀, hq₀⟩ := exists_int_sub_torusMod2Pi (z 0)
    obtain ⟨qp, hqp⟩ := exists_int_sub_torusMod2Pi
      (pivotLinearArg (by omega : 1 ≤ 2) hAb B i₀ z)
    obtain ⟨q₁, hq₁⟩ := exists_int_sub_torusMod2Pi (z 1)
    obtain ⟨q₂, hq₂⟩ := exists_int_sub_torusMod2Pi (z 2)
    have hω0 : constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z 0 = torusMod2Pi (z 1) := rfl
    have hω1 : constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z 1 = torusMod2Pi (z 2) := rfl
    rw [hω0, hω1, Fin.sum_univ_three]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rcases hf01 with hf | hf <;> rcases hp01 with hp | hp
    · exact absurd (hf.trans hp.symm) hf_ne_p
    · refine ⟨-(j * q₀ + k * qp - j * q₁ - k * q₂), ?_⟩
      rw [hf] at hθf
      rw [hp] at hθp
      rw [hpiv] at hθp hqp
      have hcf : cf = j := ite_eq_left hf
      have hcp : cp = k := ite_eq_right (by rw [hp]; decide)
      rw [hθf, hθp, hcf, hcp]
      push_cast
      linear_combination -(j : ℝ) * hq₀ - (k : ℝ) * hqp + (j : ℝ) * hq₁ + (k : ℝ) * hq₂
    · refine ⟨-(k * q₀ + j * qp - j * q₁ - k * q₂), ?_⟩
      rw [hf] at hθf
      rw [hp] at hθp
      rw [hpiv] at hθp hqp
      have hcf : cf = k := ite_eq_right (by rw [hf]; decide)
      have hcp : cp = j := ite_eq_left hp
      rw [hθf, hθp, hcf, hcp]
      push_cast
      linear_combination -(k : ℝ) * hq₀ - (j : ℝ) * hqp + (j : ℝ) * hq₁ + (k : ℝ) * hq₂
    · exact absurd (hf.trans hp.symm) hf_ne_p
  have hc0_imp_eq : c = 0 → B = A := fun hc0 ↦ by
    have hc_0 : cf - cp * (a : ℤ) = 0 := congrFun hc0 0
    have hc_1 : cp * ((B i₀ 0 : ℤ) - (B i₀ 2 : ℤ)) - j = 0 := congrFun hc0 1
    have hc_2 : cp * ((B i₀ 1 : ℤ) - (B i₀ 2 : ℤ)) - k = 0 := congrFun hc0 2
    have hcp_ne : cp ≠ 0 := fun hcp0 ↦ by
      rw [hcp0, zero_mul, sub_zero] at hc_0
      rcases hf01 with hf | hf <;> rcases hp01 with hp | hp
      · exact hf_ne_p (hf.trans hp.symm)
      · simp only [cf, cp, hf, hp, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hc_0 hcp0
        exact hjk (Prod.ext hc_0 hcp0)
      · simp only [cf, cp, hf, hp, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hc_0 hcp0
        exact hjk (Prod.ext hcp0 hc_0)
      · exact hf_ne_p (hf.trans hp.symm)
    have hB0 : (B i₀ 0 : ℤ) = 0 ∨ (B i₀ 0 : ℤ) = 1 := by
      rcases hBb.1 i₀ 0 with h | h <;> simp [h]
    have hB1 : (B i₀ 1 : ℤ) = 0 ∨ (B i₀ 1 : ℤ) = 1 := by
      rcases hBb.1 i₀ 1 with h | h <;> simp [h]
    have hB2 : (B i₀ 2 : ℤ) = 0 ∨ (B i₀ 2 : ℤ) = 1 := by
      rcases hBb.1 i₀ 2 with h | h <;> simp [h]
    exact eq_of_row_eq_two hAb hBb i₀ fun d ↦ by
      have h012 : ∀ r₀ r₁ r₂ : ℕ,
          (B i₀ 0 : ℤ) = r₀ → (B i₀ 1 : ℤ) = r₁ → (B i₀ 2 : ℤ) = r₂ →
          A i₀ 0 = r₀ → A i₀ 1 = r₁ → A i₀ 2 = r₂ → B i₀ d = A i₀ d := by
        intro r₀ r₁ r₂ hb0 hb1 hb2 ha0 ha1 ha2
        fin_cases d <;> dsimp <;> omega
      rcases ha01 with ha0 | ha1
      · rcases hf01 with hf | hf <;> rcases hp01 with hp | hp
        · exact absurd (hf.trans hp.symm) hf_ne_p
        · have hcf : cf = j := ite_eq_left hf
          have hcp : cp = k := ite_eq_right (by rw [hp]; decide)
          rw [hcf, hcp, ha0, Nat.cast_zero, mul_zero, sub_zero] at hc_0
          rw [hcp] at hc_1 hc_2
          have hk_ne : k ≠ 0 := hcp ▸ hcp_ne
          have hB02 : k * ((B i₀ 0 : ℤ) - (B i₀ 2 : ℤ)) = 0 := by linear_combination hc_1 + hc_0
          have hB02' : (B i₀ 0 : ℤ) = (B i₀ 2 : ℤ) := by
            rcases mul_eq_zero.mp hB02 with h | h <;> [exact absurd h hk_ne; omega]
          have hB12 : k * ((B i₀ 1 : ℤ) - (B i₀ 2 : ℤ) - 1) = 0 := by linear_combination hc_2
          have hB12' : (B i₀ 1 : ℤ) - (B i₀ 2 : ℤ) = 1 := by
            rcases mul_eq_zero.mp hB12 with h | h <;> [exact absurd h hk_ne; omega]
          exact h012 0 1 0 (by omega) (by omega) (by omega)
            (by simpa [a, hf] using ha0)
            (by simpa [hp] using hpcol_eq)
            (by simpa [show Fin.last 2 = (2 : Fin 3) from rfl] using hAi0_last)
        · have hcf : cf = k := ite_eq_right (by rw [hf]; decide)
          have hcp : cp = j := ite_eq_left hp
          rw [hcf, hcp, ha0, Nat.cast_zero, mul_zero, sub_zero] at hc_0
          rw [hcp] at hc_1 hc_2
          have hj_ne : j ≠ 0 := hcp ▸ hcp_ne
          have hB12 : j * ((B i₀ 1 : ℤ) - (B i₀ 2 : ℤ)) = 0 := by linear_combination hc_2 + hc_0
          have hB12' : (B i₀ 1 : ℤ) = (B i₀ 2 : ℤ) := by
            rcases mul_eq_zero.mp hB12 with h | h <;> [exact absurd h hj_ne; omega]
          have hB02 : j * ((B i₀ 0 : ℤ) - (B i₀ 2 : ℤ) - 1) = 0 := by linear_combination hc_1
          have hB02' : (B i₀ 0 : ℤ) - (B i₀ 2 : ℤ) = 1 := by
            rcases mul_eq_zero.mp hB02 with h | h <;> [exact absurd h hj_ne; omega]
          exact h012 1 0 0 (by omega) (by omega) (by omega)
            (by simpa [hp] using hpcol_eq)
            (by simpa [a, hf] using ha0)
            (by simpa [show Fin.last 2 = (2 : Fin 3) from rfl] using hAi0_last)
        · exact absurd (hf.trans hp.symm) hf_ne_p
      · have hj_eq_k : j = cp ∧ k = cp := by
          rcases hf01 with hf | hf <;> rcases hp01 with hp | hp
          · exact absurd (hf.trans hp.symm) hf_ne_p
          · have hcf : cf = j := ite_eq_left hf
            have hcp : cp = k := ite_eq_right (by rw [hp]; decide)
            rw [hcf, ha1, Nat.cast_one, mul_one] at hc_0
            exact ⟨by omega, hcp.symm⟩
          · have hcf : cf = k := ite_eq_right (by rw [hf]; decide)
            have hcp : cp = j := ite_eq_left hp
            rw [hcf, ha1, Nat.cast_one, mul_one] at hc_0
            exact ⟨hcp.symm, by omega⟩
          · exact absurd (hf.trans hp.symm) hf_ne_p
        have hB02 : cp * ((B i₀ 0 : ℤ) - (B i₀ 2 : ℤ) - 1) = 0 := by
          linear_combination hc_1 + hj_eq_k.1
        have hB12 : cp * ((B i₀ 1 : ℤ) - (B i₀ 2 : ℤ) - 1) = 0 := by
          linear_combination hc_2 + hj_eq_k.2
        have hB02' : (B i₀ 0 : ℤ) - (B i₀ 2 : ℤ) = 1 := by
          rcases mul_eq_zero.mp hB02 with h | h <;> [exact absurd h hcp_ne; omega]
        have hB12' : (B i₀ 1 : ℤ) - (B i₀ 2 : ℤ) = 1 := by
          rcases mul_eq_zero.mp hB12 with h | h <;> [exact absurd h hcp_ne; omega]
        have hA01 : A i₀ 0 = 1 ∧ A i₀ 1 = 1 := by
          rcases hf01 with hf | hf <;> rcases hp01 with hp | hp
          · exact absurd (hf.trans hp.symm) hf_ne_p
          · exact ⟨by simpa [a, hf] using ha1, by simpa [hp] using hpcol_eq⟩
          · exact ⟨by simpa [hp] using hpcol_eq, by simpa [a, hf] using ha1⟩
          · exact absurd (hf.trans hp.symm) hf_ne_p
        exact h012 1 1 0 (by omega) (by omega) (by omega) hA01.1 hA01.2
          (by simpa [show Fin.last 2 = (2 : Fin 3) from rfl] using hAi0_last)
  rw [hint_prod, hphase]
  split_ifs with hc0
  · obtain rfl := (hc0_imp_eq hc0).symm
    have hprod_eq : (∏ r : Fin 2, (diagCumulant (pairRowBlock A A r).card (ε 0) P : ℂ)) =
        ((diagCumulant 2 (ε 0) P * diagCumulant 4 (ε 0) P : ℝ) : ℂ) := by
      norm_cast; exact two_row_prod_diagCumulant ε hAb
    rw [hprod_eq, show (2 * (Real.pi : ℂ)) ^ 3 = (((2 * Real.pi) ^ 3 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg hk2 hk4) (by positivity)
  · simp

private lemma rowSupport_card_eq_one_three {A : Matrix (Fin 3) (Fin 3) ℕ}
    (hA : IsBinaryPartitionMatrix A) (r : Fin 3) : (rowSupport A r).card = 1 := by
  have hs := sum_row_sum_eq hA
  simp_rw [← card_rowSupport hA] at hs
  rw [Fin.sum_univ_three] at hs
  have hc0 := one_le_card.mpr (rowSupport_nonempty hA 0)
  have hc1 := one_le_card.mpr (rowSupport_nonempty hA 1)
  have hc2 := one_le_card.mpr (rowSupport_nonempty hA 2)
  have h0 : (rowSupport A 0).card = 1 := by omega
  have h1 : (rowSupport A 1).card = 1 := by omega
  have h2 : (rowSupport A 2).card = 1 := by omega
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

private lemma freeCols_empty_three {A : Matrix (Fin 3) (Fin 3) ℕ}
    (hA : IsBinaryPartitionMatrix A) : freeCols hA = ∅ :=
  Finset.card_eq_zero.mp (by simp [card_freeCols (by omega : 1 ≤ 3) hA])

private lemma three_row_prod_diagCumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℤ → Ω → ℝ) {A B : Matrix (Fin 3) (Fin 3) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    (∏ r : Fin 3, (diagCumulant (pairRowBlock A B r).card (ε 0) P : ℂ)) =
      (((diagCumulant 2 (ε 0) P) ^ 3 : ℝ) : ℂ) := by
  have hc (r : Fin 3) : (pairRowBlock A B r).card = 2 := by
    rw [pairRowBlock_card_eq_add, rowSupport_card_eq_one_three hA r,
      rowSupport_card_eq_one_three hB r]
  simp_rw [hc, Finset.prod_const, card_univ, Fintype.card_fin]
  push_cast; rfl

private noncomputable def bltLayer3Term {Ω : Type*} [MeasurableSpace Ω]
    (ψ : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (P : Measure Ω) (j k : ℤ)
    (A B : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  (if hAb : IsBinaryPartitionMatrix A then
    ∫ z in torusBox (2 + 1 - 3 + 2),
      bltWeight ψ j k (constrainedTheta (by omega : 1 ≤ 3) hAb B z) *
        conj (bltWeight ψ j k (constrainedOmega z)) *
        blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B
          (constrainedTheta (by omega : 1 ≤ 3) hAb B z) (constrainedOmega z)
      ∂(torusMeasure (2 + 1 - 3 + 2))
  else 0).re

private lemma bltLayer3Term_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (j k : ℤ) {A B : Matrix (Fin 3) (Fin 3) ℕ} (hAb : IsBinaryPartitionMatrix A)
    (hBb : IsBinaryPartitionMatrix B) (c : Fin 2 → ℤ)
    (hc : c =
      ![j * ((B (colOwner hAb 0) 0 : ℤ) - (B (colOwner hAb 0) 2 : ℤ)) +
          k * ((B (colOwner hAb 1) 0 : ℤ) - (B (colOwner hAb 1) 2 : ℤ)) - j,
        j * ((B (colOwner hAb 0) 1 : ℤ) - (B (colOwner hAb 0) 2 : ℤ)) +
          k * ((B (colOwner hAb 1) 1 : ℤ) - (B (colOwner hAb 1) 2 : ℤ)) - k]) :
    bltLayer3Term ψ ε P j k A B =
      if c = 0 then (diagCumulant 2 (ε 0) P) ^ 3 * (2 * Real.pi) ^ 2 else 0 := by
  subst hc
  let i₀ := colOwner hAb (0 : Fin 3)
  let i₁ := colOwner hAb (1 : Fin 3)
  let c₀ : Fin 2 → ℤ :=
    ![j * ((B i₀ 0 : ℤ) - (B i₀ 2 : ℤ)) + k * ((B i₁ 0 : ℤ) - (B i₁ 2 : ℤ)) - j,
      j * ((B i₀ 1 : ℤ) - (B i₀ 2 : ℤ)) + k * ((B i₁ 1 : ℤ) - (B i₁ 2 : ℤ)) - k]
  change bltLayer3Term ψ ε P j k A B =
    if c₀ = 0 then (diagCumulant 2 (ε 0) P) ^ 3 * (2 * Real.pi) ^ 2 else 0
  rw [bltLayer3Term, dite_eq_left hAb]
  have hint_prod :
      (∫ z in torusBox (2 + 1 - 3 + 2),
        bltWeight ψ j k (constrainedTheta (by omega : 1 ≤ 3) hAb B z) *
          conj (bltWeight ψ j k (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z)) *
          blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B
            (constrainedTheta (by omega : 1 ≤ 3) hAb B z)
            (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z)
        ∂(torusMeasure (2 + 1 - 3 + 2))) =
      (((diagCumulant 2 (ε 0) P) ^ 3 : ℝ) : ℂ) *
        ∫ z in torusBox (2 + 1 - 3 + 2),
          cexp (I * ((j : ℂ) * ((constrainedTheta (by omega : 1 ≤ 3) hAb B z 0 : ℂ) -
                (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
              (k : ℂ) * ((constrainedTheta (by omega : 1 ≤ 3) hAb B z 1 : ℂ) -
                (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z 1 : ℂ))))
          ∂(torusMeasure (2 + 1 - 3 + 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ ?_
    rw [bltWeight_mul_conj_mul_blockPolyspectrumProd hψ hψ_ne hε hεLp hAb hBb j k
      (isModRowCongruent_constrained (by omega : 1 ≤ 3) hAb hBb z),
      three_row_prod_diagCumulant ε hAb hBb]
  have hphase :
      (∫ z in torusBox (2 + 1 - 3 + 2),
        cexp (I * ((j : ℂ) * ((constrainedTheta (by omega : 1 ≤ 3) hAb B z 0 : ℂ) -
              (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z 0 : ℂ)) +
            (k : ℂ) * ((constrainedTheta (by omega : 1 ≤ 3) hAb B z 1 : ℂ) -
              (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z 1 : ℂ))))
        ∂(torusMeasure (2 + 1 - 3 + 2))) = if c₀ = 0 then ((2 * Real.pi) ^ 2 : ℂ) else 0 := by
    refine setIntegral_blt_phase (by omega : 1 ≤ 3) hAb j k c₀ fun z ↦ ?_
    have hfree : freeCols hAb = ∅ := freeCols_empty_three hAb
    have h0_not : (0 : Fin 2) ∉ freeCols hAb := by simp [hfree]
    have h1_not : (1 : Fin 2) ∉ freeCols hAb := by simp [hfree]
    have hθ0 : constrainedTheta (by omega : 1 ≤ 3) hAb B z 0 =
        torusMod2Pi (pivotLinearArg (by omega : 1 ≤ 3) hAb B i₀ z) := by
      simp [constrainedTheta_def, h0_not, i₀]
    have hθ1 : constrainedTheta (by omega : 1 ≤ 3) hAb B z 1 =
        torusMod2Pi (pivotLinearArg (by omega : 1 ≤ 3) hAb B i₁ z) := by
      simp [constrainedTheta_def, h1_not, i₁]
    have hpiv (r : Fin 3) : pivotLinearArg (by omega : 1 ≤ 3) hAb B r z =
        ((B r 0 : ℝ) - (B r 2 : ℝ)) * z 0 + ((B r 1 : ℝ) - (B r 2 : ℝ)) * z 1 := by
      rw [pivotLinearArg_def, Fin.sum_univ_three, Fin.sum_univ_zero, sub_zero]
      obtain ⟨h0, h1, h2⟩ := zeroSumAugment_three (fun j ↦ z (Fin.natAdd (2 + 1 - 3) j))
      rw [h0, h1, h2]
      have hnat0 : z (Fin.natAdd (2 + 1 - 3) 0) = z 0 := rfl
      have hnat1 : z (Fin.natAdd (2 + 1 - 3) 1) = z 1 := rfl
      rw [hnat0, hnat1]
      ring
    obtain ⟨q₀, hq₀⟩ := exists_int_sub_torusMod2Pi (pivotLinearArg (by omega : 1 ≤ 3) hAb B i₀ z)
    obtain ⟨q₁, hq₁⟩ := exists_int_sub_torusMod2Pi (pivotLinearArg (by omega : 1 ≤ 3) hAb B i₁ z)
    obtain ⟨qw0, hqw0⟩ := exists_int_sub_torusMod2Pi (z 0)
    obtain ⟨qw1, hqw1⟩ := exists_int_sub_torusMod2Pi (z 1)
    have hω0 : constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z 0 = torusMod2Pi (z 0) := rfl
    have hω1 : constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z 1 = torusMod2Pi (z 1) := rfl
    rw [hθ0, hθ1, hω0, hω1, hpiv i₀, hpiv i₁] at *
    rw [Fin.sum_univ_two]
    simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    refine ⟨-(j * q₀ + k * q₁ - j * qw0 - k * qw1), ?_⟩
    push_cast
    linear_combination -(j : ℝ) * hq₀ - (k : ℝ) * hq₁ + (j : ℝ) * hqw0 + (k : ℝ) * hqw1
  rw [hint_prod, hphase]
  split_ifs
  · rw [show (((diagCumulant 2 (ε 0) P) ^ 3 : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) ^ 2 =
        (((diagCumulant 2 (ε 0) P) ^ 3 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  · simp

private lemma bltLayer3Term_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hk2 : 0 ≤ diagCumulant 2 (ε 0) P) (j k : ℤ)
    {A B : Matrix (Fin 3) (Fin 3) ℕ} (hAb : IsBinaryPartitionMatrix A)
    (hBb : IsBinaryPartitionMatrix B) :
    0 ≤ bltLayer3Term ψ ε P j k A B := by
  rw [bltLayer3Term_eq hψ hψ_ne hε hεLp j k hAb hBb _ rfl]
  split_ifs
  · positivity
  · exact le_rfl

private def bltId3 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun a b ↦ if a = b then 1 else 0

private lemma isBinaryPartitionMatrix_bltId3 : IsBinaryPartitionMatrix bltId3 := by
  refine ⟨fun a b ↦ by dsimp [bltId3]; split_ifs <;> simp, fun a ↦ ⟨a, by simp [bltId3]⟩,
    fun b ↦ ?_⟩
  fin_cases b <;> simp [bltId3]

private lemma re_asympCovLayer_blt_three {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (j k : ℤ) :
    (asympCovLayer (twoSidedLinearProcess ψ ε) P (bltWeight ψ j k)
        (bltWeight ψ j k) 3 (by omega)).re =
      ((2 * Real.pi) ^ (3 - 1) / ((3 : ℕ).factorial : ℝ)) *
        ∑ A ∈ validPartitionMatrices 3 3, ∑ B ∈ validPartitionMatrices 3 3,
          bltLayer3Term ψ ε P j k A B := by
  rw [asympCovLayer_def, Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun A _ ↦ ?_)
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun B _ ↦ by simp only [bltLayer3Term]

private lemma bltLayer3Term_bltId3_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hk2 : 0 < diagCumulant 2 (ε 0) P) (j k : ℤ) :
    0 < bltLayer3Term ψ ε P j k bltId3 bltId3 := by
  have hi0 : colOwner isBinaryPartitionMatrix_bltId3 (0 : Fin 3) = 0 :=
    ((eq_colOwner_iff isBinaryPartitionMatrix_bltId3).mpr (by simp [bltId3])).symm
  have hi1 : colOwner isBinaryPartitionMatrix_bltId3 (1 : Fin 3) = 1 :=
    ((eq_colOwner_iff isBinaryPartitionMatrix_bltId3).mpr (by simp [bltId3])).symm
  have hc0 : (0 : Fin 2 → ℤ) =
      ![j * ((bltId3 (colOwner isBinaryPartitionMatrix_bltId3 0) 0 : ℤ) -
            (bltId3 (colOwner isBinaryPartitionMatrix_bltId3 0) 2 : ℤ)) +
          k * ((bltId3 (colOwner isBinaryPartitionMatrix_bltId3 1) 0 : ℤ) -
            (bltId3 (colOwner isBinaryPartitionMatrix_bltId3 1) 2 : ℤ)) - j,
        j * ((bltId3 (colOwner isBinaryPartitionMatrix_bltId3 0) 1 : ℤ) -
            (bltId3 (colOwner isBinaryPartitionMatrix_bltId3 0) 2 : ℤ)) +
          k * ((bltId3 (colOwner isBinaryPartitionMatrix_bltId3 1) 1 : ℤ) -
            (bltId3 (colOwner isBinaryPartitionMatrix_bltId3 1) 2 : ℤ)) - k] := by
    rw [hi0, hi1]
    ext idx; fin_cases idx <;> simp [bltId3]
  rw [bltLayer3Term_eq hψ hψ_ne hε hεLp j k
    isBinaryPartitionMatrix_bltId3 isBinaryPartitionMatrix_bltId3 0 hc0, ite_eq_left rfl]
  positivity

private lemma sum_sum_bltLayer3Term_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hk2 : 0 < diagCumulant 2 (ε 0) P) (j k : ℤ)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℕ))
    (hS : ∀ A ∈ S, IsBinaryPartitionMatrix A) (hid : bltId3 ∈ S) :
    0 < ∑ A ∈ S, ∑ B ∈ S, bltLayer3Term ψ ε P j k A B := by
  have hterm_nn : ∀ A ∈ S, ∀ B ∈ S, 0 ≤ bltLayer3Term ψ ε P j k A B := fun A hA B hB ↦
    bltLayer3Term_nonneg hψ hψ_ne hε hεLp hk2.le j k (hS A hA) (hS B hB)
  have hlt := bltLayer3Term_bltId3_pos hψ hψ_ne hε hεLp hk2 j k
  have h1 : bltLayer3Term ψ ε P j k bltId3 bltId3 ≤
      ∑ B ∈ S, bltLayer3Term ψ ε P j k bltId3 B :=
    Finset.single_le_sum (fun B hB ↦ hterm_nn bltId3 hid B hB) hid
  have h2 : ∑ B ∈ S, bltLayer3Term ψ ε P j k bltId3 B ≤
      ∑ A ∈ S, ∑ B ∈ S, bltLayer3Term ψ ε P j k A B :=
    Finset.single_le_sum (fun A hA ↦ sum_nonneg fun B hB ↦ hterm_nn A hA B hB) hid
  exact hlt.trans_le (h1.trans h2)

private lemma asympCovLayer_bltWeight_three_re_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hk2 : 0 < diagCumulant 2 (ε 0) P) (j k : ℤ) :
    0 < (asympCovLayer (twoSidedLinearProcess ψ ε) P (bltWeight ψ j k)
      (bltWeight ψ j k) 3 (by omega)).re := by
  rw [re_asympCovLayer_blt_three]
  exact mul_pos (by positivity)
    (sum_sum_bltLayer3Term_pos hψ hψ_ne hε hεLp hk2 j k (validPartitionMatrices 3 3)
      (fun _ hA ↦ (mem_validPartitionMatrices (m := 3) (n := 3)).mp hA)
      ((mem_validPartitionMatrices (m := 3) (n := 3)).mpr isBinaryPartitionMatrix_bltId3))

/-- For every two-sided linear process `X_t = ψ(B)ε_t` with centered `L^6` i.i.d. innovations
satisfying `0 < κ_2(ε_0)` and `0 ≤ κ_4(ε_0)` and nonvanishing transfer function `ψ(e^{-iθ}) ≠ 0`,
every BLT asymptotic variance `asympVar X P (bltWeight ψ j k)` for `(j, k) ≠ (0, 0)` is strictly
positive. -/
theorem asympVar_bltWeight_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hk2 : 0 < diagCumulant 2 (ε 0) P) (hk4 : 0 ≤ diagCumulant 4 (ε 0) P)
    {j k : ℤ} (hjk : (j, k) ≠ (0, 0)) :
    0 < asympVar (twoSidedLinearProcess ψ ε) P (bltWeight ψ j k) := by
  rw [asympVar_def, asympCov_def, show min (2 + 1) (2 + 1) = 3 by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    Nat.reduceEqDiff, OfNat.one_ne_ofNat, or_self, not_false_eq_true]
  rw [dite_eq_left (by omega : 1 ≤ 1), dite_eq_left (by omega : 1 ≤ 2),
    dite_eq_left (by omega : 1 ≤ 3), asympCovLayer_bltWeight_one hψ hψ_ne hε hεLp hjk,
    zero_add, Complex.add_re]
  exact add_pos_of_nonneg_of_pos
    (asympCovLayer_bltWeight_two_re_nonneg hψ hψ_ne hε hεLp hk2.le hk4 hjk)
    (asympCovLayer_bltWeight_three_re_pos hψ hψ_ne hε hεLp hk2 j k)

/-- Hermiticity of `\mathbb{CV}_{BLT}^{(1)}` for the Section 5.1 AR(2) process with
`Exp(1) - 1` innovations. -/
theorem isHermitian_bltCovMatrix_ar2_expCentered :
    (bltCovMatrix 1 (twoSidedLinearProcess ar2Filter coordInnov)
      (iidSeqMeasure expCenteredMeasure) ar2Filter).IsHermitian := by
  have : IsProbabilityMeasure expCenteredMeasure := isProbabilityMeasure_expCenteredMeasure
  have : IsProbabilityMeasure (iidSeqMeasure expCenteredMeasure) :=
    isProbabilityMeasure_iidSeqMeasure
  exact isHermitian_bltCovMatrix_twoSidedLinearProcess isTwoSidedIID_coordInnov
    ((identDistrib_coordInnov_zero (μ := expCenteredMeasure)).symm.memLp_snd
      (memLp_id_expCenteredMeasure 6))
    (summable_int_abs_mul_of_pow_seven (summable_int_pow_mul_abs_ar2Filter 7))
    filterTransferFun_ar2Filter_ne_zero

/-- **Joint non-vacuity witness for Theorem 2 (`thm_lin_test`)**:
the Section 5.1 causal AR(2) process `X_t - X_{t-1} + 0.9 X_{t-2} = ε_t` with i.i.d. centered
unit-rate exponential innovations `ε_t ~ Exp(1) - 1` (`κ_2 = 1`, `κ_4 = 6`) satisfies every
hypothesis of `thm_lin_test` (`∑ |j|^7 |ψ_j| < ∞`, `ψ(e^{-iθ}) ≠ 0`, `E[ε_0] = 0`, `ε_0 ∈ L^6`,
strict positivity `0 < V_{g_{j,k}, g_{j,k}}` for all `(j, k) ∈ \mathcal{v}^{(1)}`), and its BLT
statistic `bltStat 1 T X P ar2Filter` converges in distribution to `∑ j : Fin 3, ν_j ζ_j`
for i.i.d. `ζ_j ~ χ²_1`. -/
theorem thm_lin_test_witness_ar2_expCentered :
    let P : Measure (ℤ → ℝ) := iidSeqMeasure expCenteredMeasure
    let ε : ℤ → (ℤ → ℝ) → ℝ := coordInnov
    let ψ : ℤ → ℝ := ar2Filter
    let P' : Measure (Fin 3 → ℝ) :=
      Measure.pi fun _ : Fin ((1 + 1) ^ 2 - 1) ↦ TauCeti.Probability.chiSquaredMeasure 1
    let ζ : Fin ((1 + 1) ^ 2 - 1) → (Fin 3 → ℝ) → ℝ := fun j ω' ↦ ω' j
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure P' ∧
    Summable (fun j : ℤ ↦ |(j : ℝ)| ^ 7 * |ψ j|) ∧
    (∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) ∧
    IsTwoSidedIID ε P ∧
    (∫ ω, ε 0 ω ∂P = 0) ∧
    MemLp (ε 0) 6 P ∧
    (∀ v ∈ bltFreqGrid 1,
      0 < asympVar (twoSidedLinearProcess ψ ε) P (bltWeight ψ v.1 v.2)) ∧
    iIndepFun ζ P' ∧
    (∀ j, HasLaw (ζ j) (TauCeti.Probability.chiSquaredMeasure 1) P') ∧
    (@TendstoInDistribution ℕ ℝ (Fin ((1 + 1) ^ 2 - 1) → ℝ) (fun _ ↦ ℤ → ℝ)
      (fun _ ↦ inferInstance) inferInstance inferInstance inferInstance inferInstance
      (fun (T : ℕ) ω ↦ bltStat 1 T (twoSidedLinearProcess ψ ε) P ψ ω) atTop
      (fun ω' ↦ ∑ j : Fin ((1 + 1) ^ 2 - 1),
        bltEigenval 1 (twoSidedLinearProcess ψ ε) P ψ
          isHermitian_bltCovMatrix_ar2_expCentered j * ζ j ω')
      (fun _ ↦ P)
      (fun _ ↦ @isProbabilityMeasure_iidSeqMeasure expCenteredMeasure
        isProbabilityMeasure_expCenteredMeasure)
      P'
      (@Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one)) := by
  have : IsProbabilityMeasure expCenteredMeasure := isProbabilityMeasure_expCenteredMeasure
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P : Measure (ℤ → ℝ) := iidSeqMeasure expCenteredMeasure
  let ε : ℤ → (ℤ → ℝ) → ℝ := coordInnov
  let ψ : ℤ → ℝ := ar2Filter
  let P' : Measure (Fin 3 → ℝ) :=
    Measure.pi fun _ : Fin ((1 + 1) ^ 2 - 1) ↦ TauCeti.Probability.chiSquaredMeasure 1
  let ζ : Fin ((1 + 1) ^ 2 - 1) → (Fin 3 → ℝ) → ℝ := fun j ω' ↦ ω' j
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_iidSeqMeasure
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hψ7 : Summable fun j : ℤ ↦ |(j : ℝ)| ^ 7 * |ψ j| := summable_int_pow_mul_abs_ar2Filter 7
  have hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0 := filterTransferFun_ar2Filter_ne_zero
  have hε : IsTwoSidedIID ε P := isTwoSidedIID_coordInnov
  have hlaw : IdentDistrib (ε 0) id P expCenteredMeasure := identDistrib_coordInnov_zero
  have hmean : ∫ ω, ε 0 ω ∂P = 0 := by
    have hmap : P.map (ε 0) = expCenteredMeasure := by simpa [Measure.map_id] using hlaw.map_eq
    have hint := integral_map hlaw.aemeasurable_fst measurable_id.aestronglyMeasurable
    rw [hmap] at hint
    have hm1 := integral_pow_expCenteredMeasure_one
    simp only [pow_one] at hm1
    simpa [hm1] using hint.symm
  have hεLp : MemLp (ε 0) 6 P := hlaw.symm.memLp_snd (memLp_id_expCenteredMeasure 6)
  have hk2 : 0 < diagCumulant 2 (ε 0) P := by
    rw [diagCumulant_eq_of_identDistrib hlaw 2, diagCumulant_two_id_expCenteredMeasure]
    exact zero_lt_one
  have hk4 : 0 ≤ diagCumulant 4 (ε 0) P := by
    rw [diagCumulant_eq_of_identDistrib hlaw 4, diagCumulant_four_id_expCenteredMeasure]
    norm_num
  have hvar_pos : ∀ v ∈ bltFreqGrid 1,
      0 < asympVar (twoSidedLinearProcess ψ ε) P (bltWeight ψ v.1 v.2) := fun v hv ↦
    asympVar_bltWeight_pos summable_abs_ar2Filter hψ_ne hε hεLp hk2 hk4
      (ne_zero_of_mem_bltFreqGrid hv)
  have hζ_ind : iIndepFun ζ P' := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hζ_law : ∀ j, HasLaw (ζ j) (TauCeti.Probability.chiSquaredMeasure 1) P' := fun j ↦
    { aemeasurable := (measurable_pi_apply j).aemeasurable
      map_eq :=
        (measurePreserving_eval (fun _ ↦ TauCeti.Probability.chiSquaredMeasure 1) j).map_eq }
  have hclt := thm_lin_test hψ7 hψ_ne hε hmean hεLp hvar_pos hζ_ind hζ_law
  exact ⟨hP, hP', hψ7, hψ_ne, hε, hmean, hεLp, hvar_pos, hζ_ind, hζ_law, hclt⟩

end LinearityTestWitness

end Papers.arxiv_2410_15187

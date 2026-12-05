module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Xiao Ma, "Coding Theorems for
   Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels",
   arXiv:2402.13603 (v1), https://arxiv.org/abs/2402.13603v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13603.Preliminary
public import Papers.arxiv_2402_13603.PartialErrorExponent
import PaperLib.InformationTheory.Coding.CoveringRate
import PaperLib.InformationTheory.Coding.SpherePacking
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coding Theorem for Convolutional RaS Code Ensemble (Theorem 2 & Section V)

Formalization of the suffix-typicality ML decoder, BIOS zero-codeword reduction, low-weight and
stopping-time high-weight bounds (Section IV.D), Theorem 2 (`theorem_for_conv`,
`theorem_for_conv_ratio`), termination remarks, and time-invariant delay form (Eq. 54) from
`arXiv:2402.13603v1`, proved under standard Lean axioms.

## Main declarations
- `convSuffixTypicalDecoder`, `convShiftedList`, `sum_dmcExtend_convSuffixTypicalDecoder_le`,
  `card_convShiftedList_prefix_fiber_le`: suffix-typicality ML decoder and zero-codeword shift.
- `theorem_for_conv`, `theorem_for_conv_ratio`: Conv-RaS coding theorem
  (`k * H(U) < (n - k) * C(W)`).
- `terminatedConvRaSRate_eq`, `terminatedConvRaSRate_tendsto`,
  `convRaSEncodeSegment_terminated_zero`, `terminatedConvRaS_frameError_le`,
  `toeplitzConvRaSMatrix`, `timeInvariantConvRaSEncode_eq_convRaSMatrix`,
  `timeInvariantConvRaSEncode_eq_sum_delayShift`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2402_13603

private abbrev TruncConvMat (k r m : ℕ) :=
  {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) // IsTruncConvRaSMatrix k r m G}

private lemma pi_add_cancel {ι : Type*} (x y : ι → ZMod 2) : (x + y) + y = x := by
  ext i; simp [add_assoc, (by decide : ∀ a : ZMod 2, a + a = 0) (y i)]

private lemma two_pow_mul_logb {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (2 : ℝ) ^ (b * Real.logb 2 a) = a ^ b := by
  rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) ha]

private lemma ite_one_le_sum_ite {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    {a : α} (ha : a ∈ S) (hP : P a) : (1 : ℝ) ≤ ∑ x ∈ S, if P x then (1 : ℝ) else 0 :=
  (ite_eq_left_iff.mpr (absurd hP)).symm.trans_le (Finset.single_le_sum
    (f := fun x ↦ if P x then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> norm_num) ha)

private lemma choose_le_two_rpow_qary {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ((n.choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / n)) := by
  have hs := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn hkn
  rw [TauCeti.hammingSphereVolume_def, show (2 : ℕ) - 1 = 1 by decide, one_pow, mul_one] at hs
  exact_mod_cast hs

private lemma exists_mem_finset_iff_equivFin {α : Type*} (L : Finset α) (P : α → Prop) :
    (∃ v ∈ L, P v) ↔ ∃ i : Fin L.card, P (L.equivFin.symm i).1 :=
  ⟨fun ⟨v, hv, h⟩ ↦ ⟨L.equivFin ⟨v, hv⟩, by simpa using h⟩,
   fun ⟨i, h⟩ ↦ ⟨_, (L.equivFin.symm i).2, h⟩⟩

private lemma exists_le_of_sum_pmf_mul_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    {c : ℝ} (hsum : ∑ a : α, (μ a).toReal * f a ≤ c) : ∃ a : α, f a ≤ c := by
  by_contra hno; push Not at hno
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, 0 < (μ a₀).toReal := by_contra fun h0 ↦ by
    push Not at h0; have h1 := μ.sum_toReal_eq_one
    simp [fun a ↦ le_antisymm (h0 a) ENNReal.toReal_nonneg] at h1
  have hlt := Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hno a).le
    ENNReal.toReal_nonneg) ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hno a₀) ha₀⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hlt; linarith

private lemma sum_truncConv_fubini {Y : Type*} [Fintype Y] {k r m : ℕ}
    (w : (Fin ((m + 1) * r) → Y) → ℝ) (P : (Fin ((m + 1) * r) → Y) → TruncConvMat k r m → ℝ) :
    (∑ G, (truncConvRaSEnsemblePMF k r m G).toReal * ∑ y', w y' * P y' G) =
      ∑ y', w y' * ∑ G, (truncConvRaSEnsemblePMF k r m G).toReal * P y' G := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_truncConv_mono {Y : Type*} [Fintype Y] {k r m : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) {f g : (Fin ((m + 1) * r) → Y) → TruncConvMat k r m → ℝ}
    (hfg : ∀ y' G, f y' G ≤ g y' G) :
    (∑ y', (dmcExtend ((m + 1) * r) W 0 y').toReal * ∑ G : TruncConvMat k r m,
      (truncConvRaSEnsemblePMF k r m G).toReal * f y' G) ≤ ∑ y', (dmcExtend ((m + 1) * r) W 0
      y').toReal * ∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal * g y' G :=
  Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G _ ↦
    mul_le_mul_of_nonneg_left (hfg y' G) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private lemma sum_truncConv_fubini_dep {Y ι : Type*} [Fintype Y] {k r m : ℕ}
    {δ : ι → Type*} (w : (Fin ((m + 1) * r) → Y) → ℝ) (T : Finset ι)
    (H : ∀ τ : ι, Finset (δ τ)) (f : ∀ τ : ι, δ τ → (Fin ((m + 1) * r) → Y) →
      TruncConvMat k r m → ℝ) :
    (∑ y', w y' * ∑ G, (truncConvRaSEnsemblePMF k r m G).toReal * ∑ τ ∈ T, ∑ h ∈ H τ,
      f τ h y' G) = ∑ τ ∈ T, ∑ h ∈ H τ, ∑ y', w y' * ∑ G,
      (truncConvRaSEnsemblePMF k r m G).toReal * f τ h y' G := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

private lemma rpow_neg_mul_gallager_of_base_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (p R γ : ℝ) {N : ℕ} {P A : ℝ}
    (hP : P ≤ A ^ γ * (partialGallagerBase W p γ) ^ N) (hA0 : 0 ≤ A)
    (hA : A ≤ (2 : ℝ) ^ ((N : ℝ) * R)) (hγ0 : 0 ≤ γ) (hB0 : 0 ≤ partialGallagerBase W p γ) :
    P ≤ (2 : ℝ) ^ (-(N : ℝ) * (partialGallagerE₀ W p γ - γ * R)) := by
  rcases hB0.eq_or_lt with h0 | hpos
  · by_cases hN : N = 0
    · subst hN; simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, neg_zero, pow_zero,
        mul_one] at hA hP ⊢; exact hP.trans (Real.rpow_le_one hA0 hA hγ0)
    · rw [← h0, zero_pow hN, mul_zero] at hP; exact hP.trans (Real.rpow_nonneg zero_le_two _)
  · have hpN : (partialGallagerBase W p γ) ^ N = (2 : ℝ) ^ (-(N : ℝ) * partialGallagerE₀ W p γ) :=
      by rw [partialGallagerE₀_def, neg_mul_neg, mul_comm (N : ℝ), Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) hpos, Real.rpow_natCast]
    have hAr : A ^ γ ≤ (2 : ℝ) ^ ((N : ℝ) * (γ * R)) := (Real.rpow_le_rpow hA0 hA hγ0).trans_eq
      (by rw [← Real.rpow_mul zero_le_two]; congr 1; ring)
    exact (hP.trans (mul_le_mul hAr hpN.le (pow_nonneg hB0 N) (Real.rpow_nonneg zero_le_two _))
      ).trans_eq (by rw [← Real.rpow_add zero_lt_two]; congr 1; ring)

private lemma rpow_neg_sSup_of_forall_gamma {P : ℝ} (N : ℕ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    {g : ℝ → ℝ} (hg : ∀ γ ∈ Set.Icc (0 : ℝ) 1, P ≤ (2 : ℝ) ^ (-(N : ℝ) * g γ)) :
    P ≤ (2 : ℝ) ^ (-(N : ℝ) * sSup (g '' Set.Icc (0 : ℝ) 1)) := by
  rcases hP0.eq_or_lt with rfl | hP_pos; · exact Real.rpow_nonneg zero_le_two _
  by_cases hN : N = 0; · subst hN; simpa using hP1
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hsup : sSup (g '' Set.Icc (0 : ℝ) 1) ≤ -Real.logb 2 P / (N : ℝ) :=
    csSup_le ⟨g 0, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ by
      have h1 := (Real.logb_le_iff_le_rpow one_lt_two hP_pos).mpr (hg γ hγ)
      rw [le_div_iff₀ hNp, mul_comm]; linarith
  exact (Real.logb_le_iff_le_rpow one_lt_two hP_pos).mp (by linarith [(le_div_iff₀' hNp).mp hsup])

private lemma trunc_list_error_prob_bounds {Y Ω : Type*} [Fintype Y] [Fintype Ω]
    (W : DiscreteChannel (ZMod 2) Y) (μL : PMF Ω) {L N : ℕ} (X : Fin L → Ω → Fin N → ZMod 2) :
    let P : ℝ := ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal * ∑ ω : Ω, (μL ω).toReal *
      (if ∃ i : Fin L, dmcExtend N W 0 y ≤ dmcExtend N W (X i ω) y then (1 : ℝ) else 0)
    0 ≤ P ∧ P ≤ 1 := ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
  (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)),
  (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg : _ ≤ ∑ y : Fin N → Y, (dmcExtend N W 0 y).toReal * ∑ ω : Ω,
      (μL ω).toReal * (1 : ℝ)).trans_eq
    (by simp_rw [mul_one, μL.sum_toReal_eq_one, mul_one, (dmcExtend N W 0).sum_toReal_eq_one])⟩

private lemma vecMul_truncConv_map_toReal {k r m : ℕ} (hk : 0 < k)
    (v : Fin ((m + 1) * k) → ZMod 2) (x : Fin ((m + 1) * r) → ZMod 2) :
    ((truncConvRaSEnsemblePMF k r m).map (fun G ↦ v ᵥ* G.1) x).toReal =
      ∏ j : Fin (m + 1), ∏ a : Fin r, (bernoulliPMF (parityBitProb k fun i : Fin (j.1 + 1) ↦
            weightProfile v (Fin.castLE (Nat.succ_le_of_lt j.isLt) i))
          (parityBitProb_nonneg _ fun _ ↦ weightProfile_le v _)
          (parityBitProb_lt_one hk _ fun _ ↦ weightProfile_le v _).le
          (subblockSplit x j a)).toReal := by
  rw [vecMul_truncConvRaSEnsemblePMF_map hk v, PMF.pi_apply, ENNReal.toReal_prod,
    ← (finProdFinEquiv (m := m + 1) (n := r)).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← subblockSplit_apply x j a]
  exact congrArg (fun j' : Fin (m + 1) ↦ (bernoulliPMF (parityBitProb k fun i : Fin (j'.1 + 1) ↦
      weightProfile v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j'.isLt)⟩)
    (parityBitProb_nonneg _ fun _ ↦ weightProfile_le v _)
    (parityBitProb_lt_one hk _ fun _ ↦ weightProfile_le v _).le (subblockSplit x j a)).toReal)
    (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, a)))

/-! ### 1. Suffix-typicality ML decoder and BIOS zero-codeword reduction -/

section SuffixTypicalDecoder

/-- Suffix-typicality ML decoder for `u^{(0)}`: maximizes `dmcExtend ((m + 1) * r) W (u' ᵥ* G) y`
over `suffixTypicalList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊`, returning `subblockSplit u' 0`. -/
def convSuffixTypicalDecoder {Y : Type*} (k r m : ℕ) (W : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (δ : ℝ) (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2))
    (y : Fin ((m + 1) * r) → Y) : Fin k → ZMod 2 := by
  classical
  let L := Finset.univ.filter fun u' : Fin ((m + 1) * k) → ZMod 2 ↦
    u' ∈ suffixTypicalList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
  exact if hL : L.Nonempty then subblockSplit
    (Finset.exists_max_image L (fun u' ↦ dmcExtend ((m + 1) * r) W (u' ᵥ* G) y) hL).choose 0
  else 0

lemma convSuffixTypicalDecoder_def {Y : Type*} (k r m : ℕ) (W : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (δ : ℝ) (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2))
    (y : Fin ((m + 1) * r) → Y) : convSuffixTypicalDecoder k r m W pU δ G y = by
      classical
      let L := Finset.univ.filter fun u' : Fin ((m + 1) * k) → ZMod 2 ↦
        u' ∈ suffixTypicalList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
      exact if hL : L.Nonempty then subblockSplit (Finset.exists_max_image L
        (fun u' ↦ dmcExtend ((m + 1) * r) W (u' ᵥ* G) y) hL).choose 0 else 0 := by rfl

/-- Shifted competing list `{u' + u | u' ∈ suffixTypicalList, u'^{(0)} ≠ u^{(0)}}`. -/
def convShiftedList (m k : ℕ) (pU : PMF (ZMod 2)) (δ : ℝ) (T : ℕ)
    (u : Fin ((m + 1) * k) → ZMod 2) : Finset (Fin ((m + 1) * k) → ZMod 2) := by
  classical
  exact (Finset.univ.filter fun u' : Fin ((m + 1) * k) → ZMod 2 ↦
    u' ∈ suffixTypicalList m k pU δ T ∧ subblockSplit u' 0 ≠ subblockSplit u 0).image (· + u)

lemma convShiftedList_def (m k : ℕ) (pU : PMF (ZMod 2)) (δ : ℝ) (T : ℕ)
    (u : Fin ((m + 1) * k) → ZMod 2) : convShiftedList m k pU δ T u = by
      classical
      exact (Finset.univ.filter fun u' : Fin ((m + 1) * k) → ZMod 2 ↦ u' ∈
        suffixTypicalList m k pU δ T ∧ subblockSplit u' 0 ≠ subblockSplit u 0).image
        (· + u) := by rfl

/-- Every element of `convShiftedList m k pU δ T u` has a nonzero initial sub-block. -/
theorem subblockSplit_zero_ne_of_mem_convShiftedList {m k : ℕ} {pU : PMF (ZMod 2)} {δ : ℝ}
    {T : ℕ} {u v : Fin ((m + 1) * k) → ZMod 2} (hv : v ∈ convShiftedList m k pU δ T u) :
    subblockSplit v 0 ≠ 0 := by
  classical
  rw [convShiftedList_def, Finset.mem_image] at hv; obtain ⟨u', hu', rfl⟩ := hv
  intro h0; rw [subblockSplit_add] at h0; exact (Finset.mem_filter.mp hu').2.2
    (by simpa [pi_add_cancel] using congrArg (· + subblockSplit u 0) h0)

/-- BIOS zero-codeword reduction for the Conv-RaS suffix-typical decoder on fixed `u`, shifting
competing messages `u'` to `u' + u ∈ convShiftedList`. -/
theorem sum_dmcExtend_convSuffixTypicalDecoder_le {Y : Type*} [Fintype Y] {k r m : ℕ}
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π)
    (pU : PMF (ZMod 2)) (δ : ℝ)
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2))
    {u : Fin ((m + 1) * k) → ZMod 2}
    (hu : u ∈ suffixTypicalList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) :
    (∑ y : Fin ((m + 1) * r) → Y,
        if convSuffixTypicalDecoder k r m W pU δ G y = subblockSplit u 0 then (0 : ℝ)
        else (dmcExtend ((m + 1) * r) W (u ᵥ* G) y).toReal) ≤
      ∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y').toReal *
        (if ∃ v ∈ convShiftedList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ u,
            dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G) y'
          then (1 : ℝ) else 0) := by
  classical
  set T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
  let e := outputSymBlockEquiv hW.involutive (u ᵥ* G); conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have he0 : dmcExtend ((m + 1) * r) W (u ᵥ* G) y = dmcExtend ((m + 1) * r) W 0 (e y) := by
    simpa [e] using hW.dmcExtend_apply_eq_zero_act ((m + 1) * r) (u ᵥ* G) y
  by_cases hdec : convSuffixTypicalDecoder k r m W pU δ G y = subblockSplit u 0
  · simp only [hdec, ite_true]; exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  · simp only [hdec, ite_false]; rw [convSuffixTypicalDecoder_def] at hdec; dsimp only at hdec
    split_ifs at hdec with hL'
    · let f := fun u' : Fin ((m + 1) * k) → ZMod 2 ↦ dmcExtend ((m + 1) * r) W (u' ᵥ* G) y
      have hsp := (Finset.exists_max_image _ f hL').choose_spec
      let u' := (Finset.exists_max_image _ f hL').choose
      have he_u' : f u' = dmcExtend ((m + 1) * r) W ((u' + u) ᵥ* G) (e y) := by
        dsimp [f]; nth_rw 1 [← pi_add_cancel u' u]; rw [Matrix.add_vecMul]
        simpa [e] using hW.dmcExtend_apply_add ((m + 1) * r) ((u' + u) ᵥ* G) (u ᵥ* G) y
      have hex : ∃ v ∈ convShiftedList m k pU δ T u,
          dmcExtend ((m + 1) * r) W 0 (e y) ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G) (e y) :=
        ⟨u' + u, convShiftedList_def m k pU δ T u ▸ Finset.mem_image.mpr
          ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsp.1).2, hdec⟩,
            rfl⟩, by rw [← he0, ← he_u']; exact hsp.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hu⟩)⟩
      rw [he0]; split_ifs; rw [mul_one]
    · exact absurd ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩ hL'

/-- Prefix-fiber cardinality bound for `convShiftedList` via injection `v ↦ v + u`. -/
theorem card_convShiftedList_prefix_fiber_le {m k : ℕ} (pU : PMF (ZMod 2)) (δ : ℝ) (T : ℕ)
    (u : Fin ((m + 1) * k) → ZMod 2) (τ : Fin (m + 1)) (hT : T ≤ m - τ.1)
    (h : Fin (τ.1 + 1) → Fin k → ZMod 2) :
    (((convShiftedList m k pU δ T u).filter (fun v ↦ ∀ i : Fin (τ.1 + 1),
        subblockSplit v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = h i)).card : ℝ) ≤
      (2 : ℝ) ^ (((m - τ.1) * k : ℝ) * (pmfEntropyBase 2 pU + δ)) := by
  classical
  let hS (i : Fin (τ.1 + 1)) := h i + subblockSplit u (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i)
  let S_tgt := {u' ∈ suffixTypicalList m k pU δ T | ∀ i : Fin (τ.1 + 1),
    subblockSplit u' (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = hS i}
  let L_fib := (convShiftedList m k pU δ T u).filter fun v ↦ ∀ i : Fin (τ.1 + 1),
    subblockSplit v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = h i
  have hcard : L_fib.card ≤ Nat.card S_tgt := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun ⟨v, hv⟩ ↦ ⟨v + u, by
      obtain ⟨hmv, hpv⟩ := Finset.mem_filter.mp hv
      rw [convShiftedList_def, Finset.mem_image] at hmv; obtain ⟨u', hu', rfl⟩ := hmv
      exact ⟨by simpa [pi_add_cancel] using (Finset.mem_filter.mp hu').2.1, fun i ↦ by
        dsimp only [hS]; rw [subblockSplit_add, ← hpv i, subblockSplit_add]⟩⟩ : L_fib → S_tgt)
      fun _ _ heq ↦ Subtype.ext <| by
        simpa [pi_add_cancel] using congrArg (· + u) (congrArg Subtype.val heq)
  exact (Nat.cast_le.mpr hcard).trans (card_suffixTypicalList_prefix_fiber_le pU δ T τ hT hS)

end SuffixTypicalDecoder

/-! ### 2. Combinatorial bounds, stopping time, and Section IV.D list-error estimates -/

section SectionIVDBounds

private lemma choose_mono_half {n t T : ℕ} (ht : t ≤ T) (hT : 2 * T ≤ n) :
    n.choose t ≤ n.choose T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; induction d with
  | zero => simp
  | succ d ih =>
    rw [show t + (d + 1) = t + d + 1 by omega]
    exact (ih (by omega) (by omega)).trans (Nat.le_of_mul_le_mul_right (by
      rw [Nat.choose_succ_right_eq n (t + d)]; exact Nat.mul_le_mul_left _ (by omega)) (by omega))

private lemma card_finFun_supp_eq_le {n t : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (z : β) :
    (Finset.univ.filter fun f : Fin n → β ↦ (Finset.univ.filter fun i ↦ f i ≠ z).card = t).card
      ≤ n.choose t * Fintype.card β ^ t := by
  classical
  let supp (f : Fin n → β) := Finset.univ.filter fun i ↦ f i ≠ z
  let Ft := Finset.univ.filter fun f : Fin n → β ↦ (supp f).card = t
  refine (Finset.card_le_card (fun f hf ↦ Finset.mem_biUnion.mpr ⟨supp f,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩,
    Finset.mem_filter.mpr ⟨hf, rfl⟩⟩ : Ft ⊆ (Finset.univ.powersetCard t).biUnion fun S ↦
      Ft.filter fun f ↦ supp f = S)).trans (Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun S hS ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]))
  have hc := Fintype.card_le_of_injective (fun ⟨f, _⟩ (i : S) ↦ f i.1 :
    (Ft.filter fun f ↦ supp f = S) → (S → β)) fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq ↦ Subtype.ext <|
      funext fun i ↦ if hi : i ∈ S then congrFun heq ⟨i, hi⟩ else by
        have hz f (hf : f ∈ Ft.filter fun f ↦ supp f = S) : f i = z := by_contra fun hn ↦
          hi ((Finset.mem_filter.mp hf).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
        exact (hz f₁ hf₁).trans (hz f₂ hf₂).symm
  rw [← Fintype.card_coe]; exact hc.trans_eq (by simp [(Finset.mem_powersetCard.mp hS).2])

private lemma lowWeightProfileSet_card_le {k m T : ℕ} (hT1 : 1 ≤ T) (hT2 : 2 * T ≤ m + 1) :
    ((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)).filter
        fun w ↦ 1 ≤ weightProfileHammingWeight w ∧ weightProfileHammingWeight w ≤ T).card ≤
      (m + 1) * (m + 1).choose T * (k + 1) ^ T := by
  classical
  let W_low := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)).filter
    fun w ↦ 1 ≤ weightProfileHammingWeight w ∧ weightProfileHammingWeight w ≤ T
  refine (Finset.card_le_card (fun w hw ↦ Finset.mem_biUnion.mpr ⟨weightProfileHammingWeight w,
    Finset.mem_Icc.mpr (Finset.mem_filter.mp hw).2, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩ :
    W_low ⊆ (Finset.Icc 1 T).biUnion fun t ↦ W_low.filter fun w ↦
      weightProfileHammingWeight w = t)).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun t ht ↦ ?_).trans ((by rw [Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, ← mul_assoc] : ∑ _ ∈ Finset.Icc 1 T,
      (m + 1).choose T * (k + 1) ^ T = T * (m + 1).choose T * (k + 1) ^ T).trans_le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  let φ : (W_low.filter fun w ↦ weightProfileHammingWeight w = t) → Finset.univ.filter
      (fun f : Fin (m + 1) → Fin (k + 1) ↦ (Finset.univ.filter fun i ↦ f i ≠ 0).card = t) :=
    fun ⟨w, hw⟩ ↦ ⟨fun i ↦ ⟨w i, Finset.mem_range.mp ((Fintype.mem_piFinset.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1) i)⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        conv_rhs => rw [← (Finset.mem_filter.mp hw).2, weightProfileHammingWeight_def]
        exact congrArg Finset.card (Finset.ext fun i ↦ by simp [Fin.ext_iff])⟩⟩
  have hle := Fintype.card_le_of_injective φ fun _ _ h ↦ Subtype.ext <| funext fun i ↦
    congrArg Fin.val (congrFun (congrArg Subtype.val h) i)
  have hFt := card_finFun_supp_eq_le (n := m + 1) (t := t) (0 : Fin (k + 1))
  simp only [Fintype.card_coe, Fintype.card_fin] at hle hFt
  exact (hle.trans hFt).trans (Nat.mul_le_mul (choose_mono_half (Finset.mem_Icc.mp ht).2 hT2)
    (Nat.pow_le_pow_right (Nat.succ_pos k) (Finset.mem_Icc.mp ht).2))

private lemma card_weightProfile_fiber_le_two_pow {k m T : ℕ} {w : Fin (m + 1) → ℕ}
    (hT : weightProfileHammingWeight w ≤ T) :
    (Finset.univ.filter fun u : Fin ((m + 1) * k) → ZMod 2 ↦ weightProfile u = w).card ≤
      2 ^ (k * T) := by
  classical
  let F := Finset.univ.filter fun u : Fin ((m + 1) * k) → ZMod 2 ↦ weightProfile u = w
  let S := Finset.univ.filter fun i : Fin (m + 1) ↦ w i ≠ 0
  have hc := Fintype.card_le_of_injective (fun ⟨u, _⟩ (i : S) ↦ subblockSplit u i.1 :
    F → (S → Fin k → ZMod 2)) fun u₁ u₂ h ↦ Subtype.ext <| by
      rw [← subblockJoin_subblockSplit u₁.1, ← subblockJoin_subblockSplit u₂.1]
      refine congrArg subblockJoin (funext fun i ↦ if hi : w i = 0 then ?_ else
        congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      have hz v (hv : v ∈ F) : subblockSplit v i = 0 := by
        rw [← hammingNorm_eq_zero, ← weightProfile_apply, (Finset.mem_filter.mp hv).2, hi]
      exact (hz u₁.1 u₁.2).trans (hz u₂.1 u₂.2).symm
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card 2, ← pow_mul] at hc
  exact hc.trans <| Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left k (by simpa [weightProfileHammingWeight_def, S] using hT))

private lemma sqrt_floor_ge15 {m : ℕ} (hm : 15 ≤ m) :
    4 ≤ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ ∧ 4 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ ≤ m + 1 ∧
      2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ < m ∧
      ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ - 1 ≤ m - ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ := by
  set T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
  have hT4 : 4 ≤ T :=
    Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 16 ≤ m + 1)))
  have hTT : T * T ≤ m + 1 := by
    rw [← Nat.cast_le (α := ℝ)]; push_cast
    exact (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.floor_le (Real.sqrt_nonneg _))
      (Nat.cast_nonneg T) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
  have h4T : 4 * T ≤ m + 1 := (Nat.mul_le_mul_right T hT4).trans hTT
  exact ⟨hT4, h4T, by omega, by omega⟩

private lemma convLowWeight_list_error_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) {k r m : ℕ} (hk : 0 < k) (hr : 0 < r) (hm : 15 ≤ m) :
    (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y').toReal *
        ∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
          (if ∃ v : Fin ((m + 1) * k) → ZMod 2, subblockSplit v 0 ≠ 0 ∧
              weightProfileHammingWeight (weightProfile v) ≤ 2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ ∧
              dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y'
            then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ (-((m : ℝ) + 1) * ((r : ℝ) * partialErrorExponent W (1 / ((k : ℝ) + 1))
          (((k * (2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) : ℕ) : ℝ) / (((m + 1) * r : ℕ) : ℝ)) -
        Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) -
        Real.qaryEntropyBase 2 ((2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1)) -
        (2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1))) := by
  classical
  set T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊; set ρ₁ : ℝ := 1 / ((k : ℝ) + 1)
  set R₂ : ℝ := ((k * (2 * T) : ℕ) : ℝ) / (((m + 1) * r : ℕ) : ℝ)
  obtain ⟨_, h4T, _, _⟩ := sqrt_floor_ge15 hm
  let W_low0 := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)).filter
    fun w ↦ w 0 ≠ 0 ∧ weightProfileHammingWeight w ≤ 2 * T
  let L_w w := Finset.univ.filter fun v : Fin ((m + 1) * k) → ZMod 2 ↦ weightProfile v = w
  have hpt y' (G : TruncConvMat k r m) : (if ∃ v : Fin ((m + 1) * k) → ZMod 2,
      subblockSplit v 0 ≠ 0 ∧ weightProfileHammingWeight (weightProfile v) ≤ 2 * T ∧
      dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y'
      then (1 : ℝ) else 0) ≤ ∑ w ∈ W_low0, if ∃ v ∈ L_w w, dmcExtend ((m + 1) * r) W 0 y' ≤
        dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then 1 else 0 := by
    split_ifs with h
    · obtain ⟨v, hv0, hvT, hle⟩ := h
      exact ite_one_le_sum_ite W_low0 _ (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (weightProfile_le v i)),
        by simpa [weightProfile_apply, hammingNorm_eq_zero] using hv0, hvT⟩)
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hle⟩
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hw_bound w (hw : w ∈ W_low0) : (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W
      0 y').toReal * ∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
      (if ∃ v ∈ L_w w, dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y'
        then 1 else 0)) ≤
      (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W ρ₁ R₂) := by
    have hw_mem := Finset.mem_filter.mp hw
    have hw_le i : w i ≤ k :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hw_mem.1 i))
    have hL_card : ((L_w w).card : ℝ) ≤ (2 : ℝ) ^ ((((m + 1) * r : ℕ) : ℝ) * R₂) := by
      rw [show (((m + 1) * r : ℕ) : ℝ) * R₂ = ((k * (2 * T) : ℕ) : ℝ) from
        mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
      exact_mod_cast card_weightProfile_fiber_le_two_pow hw_mem.2.2
    let X (i : Fin (L_w w).card) (G : TruncConvMat k r m) := ((L_w w).equivFin.symm i).1 ᵥ* G.1
    let ρ (j : Fin (m + 1)) : ℝ :=
      parityBitProb k fun i : Fin (j.1 + 1) ↦ w (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)
    have hρ0 j : 0 ≤ ρ j := parityBitProb_nonneg _ fun _ ↦ hw_le _
    have hρ1 j : ρ j ≤ 1 := (parityBitProb_lt_one hk _ fun _ ↦ hw_le _).le
    have hX i x : (PMF.map (X i) (truncConvRaSEnsemblePMF k r m) x).toReal ≤ 1 *
        ∏ j : Fin (m + 1), ∏ a : Fin r,
          (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) (subblockSplit x j a)).toReal := by
      have hwu := (Finset.mem_filter.mp ((L_w w).equivFin.symm i).2).2
      rw [one_mul, vecMul_truncConv_map_toReal hk]; simp_rw [toReal_bernoulliPMF_apply, hwu]; rfl
    simp_rw [exists_mem_finset_iff_equivFin (L_w w) fun v ↦
      dmcExtend ((m + 1) * r) W 0 _ ≤ dmcExtend ((m + 1) * r) W (v ᵥ* _) _]
    obtain ⟨hP0, hP1⟩ := trunc_list_error_prob_bounds W (truncConvRaSEnsemblePMF k r m) X
    rw [partialErrorExponent_def]
    refine rpow_neg_sSup_of_forall_gamma ((m + 1) * r) hP0 hP1 fun γ ⟨hγ0, hγ1⟩ ↦ ?_
    have hgal := gallager_list_error_segment_bernoulli_le W (truncConvRaSEnsemblePMF k r m) X
      zero_le_one ρ hρ0 hρ1 hX hγ0 hγ1; rw [mul_one] at hgal
    have hbase : (∏ j : Fin (m + 1), (partialGallagerBase W (ρ j) γ) ^ r) ≤
        (partialGallagerBase W ρ₁ γ) ^ ((m + 1) * r) := (Finset.prod_le_prod₀ (fun j _ ↦
      pow_nonneg (partialGallagerBase_nonneg W (hρ0 j) (hρ1 j) hγ0) r) fun j _ ↦
      pow_le_pow_left₀ (partialGallagerBase_nonneg W (hρ0 j) (hρ1 j) hγ0)
      (partialGallagerBase_antitone_p W hγ0 hγ1 (by positivity)
        (parityBitProb_ge_of_weight_ne_zero hk (fun _ ↦ hw_le _) fun hz ↦
          hw_mem.2.1 (congrFun hz 0)) (hρ1 j)) r).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm])
    exact rpow_neg_mul_gallager_of_base_le W ρ₁ R₂ γ (hgal.trans (mul_le_mul_of_nonneg_left hbase
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (Nat.cast_nonneg _) hL_card hγ0
      (partialGallagerBase_nonneg W (by positivity) ((div_le_one (by positivity)).mpr
        (by linarith)) hγ0)
  have hW_card : (W_low0.card : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (((m : ℝ) + 1) *
      Real.qaryEntropyBase 2 ((2 * T : ℝ) / ((m : ℝ) + 1))) * ((k : ℝ) + 1) ^ (2 * T) := by
    have hc1 : W_low0.card ≤ (m + 1) * (m + 1).choose (2 * T) * (k + 1) ^ (2 * T) :=
      (Finset.card_le_card fun w hw ↦ by
        obtain ⟨hw1, hw2, hw3⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw1, Nat.succ_le_of_lt (weightProfileHammingWeight_def w ▸
          Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩), hw3⟩).trans
        (lowWeightProfileSet_card_le (by omega) (by omega))
    have hc2 := choose_le_two_rpow_qary (n := m + 1) (k := 2 * T) (by omega) (by omega)
    exact (Nat.cast_le.mpr hc1).trans (by push_cast at hc2 ⊢; gcongr)
  refine (sum_truncConv_mono W hpt).trans ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine ((Finset.sum_le_sum hw_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hW_card (Real.rpow_nonneg zero_le_two _)).trans_eq ?_)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  nth_rw 1 [(Real.rpow_logb zero_lt_two (by norm_num) hm1).symm]
  rw [← Real.rpow_natCast ((k : ℝ) + 1), ← two_pow_mul_logb (by positivity : (0 : ℝ) < k + 1),
    ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
  congr 1; push_cast; field_simp [hm1.ne']; ring

private noncomputable def prefixNzCount {m : ℕ} (w : Fin (m + 1) → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 ≤ t ∧ w i ≠ 0).card

private noncomputable def stoppingTime {m : ℕ} (T : ℕ) (w : Fin (m + 1) → ℕ) : ℕ :=
  sInf {t : ℕ | t ≤ m ∧ T ≤ prefixNzCount w t}

private lemma prefixNzCount_le_succ {m : ℕ} (w : Fin (m + 1) → ℕ) (t : ℕ) :
    prefixNzCount w t ≤ t + 1 :=
  (Finset.card_le_card_of_injOn (fun i : Fin (m + 1) ↦ i.1) (fun _ hi ↦ Finset.mem_coe.mpr
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1)))
    (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range _)

private lemma prefixNzCount_succ_le {m : ℕ} (w : Fin (m + 1) → ℕ) (t : ℕ) :
    prefixNzCount w (t + 1) ≤ prefixNzCount w t + 1 := by
  classical
  let s₀ := Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 ≤ t ∧ w i ≠ 0
  by_cases htm : t + 1 ≤ m
  · refine (Finset.card_le_card fun i hi ↦ ?_).trans
      (Finset.card_insert_le ⟨t + 1, Nat.lt_succ_of_le htm⟩ s₀)
    rcases Nat.lt_or_eq_of_le (Finset.mem_filter.mp hi).2.1 with hlt | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp hlt, (Finset.mem_filter.mp hi).2.2⟩)
    · exact (Fin.ext heq : i = ⟨t + 1, Nat.lt_succ_of_le htm⟩) ▸ Finset.mem_insert_self _ s₀
  · exact (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hi).2; have := Nat.lt_succ_iff.mp i.isLt; omega,
      (Finset.mem_filter.mp hi).2.2⟩).trans (Nat.le_succ _)

private lemma stoppingTime_props {m T : ℕ} (hT : 1 ≤ T) (h2T : 2 * T ≤ m)
    {w : Fin (m + 1) → ℕ} (hw : 2 * T < weightProfileHammingWeight w) :
    T - 1 ≤ stoppingTime T w ∧ stoppingTime T w ≤ m - T ∧
      prefixNzCount w (stoppingTime T w) = T := by
  classical
  let S : Set ℕ := {t : ℕ | t ≤ m ∧ T ≤ prefixNzCount w t}; set τ := stoppingTime T w
  have hτS : τ ∈ S := Nat.sInf_mem ⟨m, le_rfl, by
    rw [show prefixNzCount w m = weightProfileHammingWeight w from by
      rw [prefixNzCount, weightProfileHammingWeight_def]; congr 1; ext i
      simp [Nat.lt_succ_iff.mp i.isLt]]; omega⟩
  have hτm : τ ≤ m := hτS.1
  have hpref_eq : prefixNzCount w τ = T := by
    rcases Nat.eq_zero_or_pos τ with h0 | hpos
    · rw [h0] at hτS ⊢; have := prefixNzCount_le_succ w 0; have := hτS.2; omega
    · have hnot : τ - 1 ∉ S := Nat.notMem_of_lt_sInf (Nat.sub_lt hpos zero_lt_one)
      have hlt : prefixNzCount w (τ - 1) < T := by_contra fun hg ↦ hnot ⟨by omega, not_lt.mp hg⟩
      have hstep := prefixNzCount_succ_le w (τ - 1); rw [Nat.sub_add_cancel hpos] at hstep
      have := hτS.2; omega
  have htail_eq : prefixNzCount w τ + (Finset.univ.filter fun i : Fin (m + 1) ↦ τ < i.1 ∧
      w i ≠ 0).card = weightProfileHammingWeight w := by
    rw [prefixNzCount, weightProfileHammingWeight_def]
    simpa [Finset.filter_filter, and_comm] using (Finset.univ.filter fun i : Fin (m + 1) ↦
      w i ≠ 0).card_filter_add_card_filter_not (fun i : Fin (m + 1) ↦ i.1 ≤ τ)
  have htail_le : (Finset.univ.filter fun i : Fin (m + 1) ↦ τ < i.1 ∧ w i ≠ 0).card ≤ m - τ :=
    (Finset.card_le_card_of_injOn (fun i : Fin (m + 1) ↦ i.1) (fun i hi ↦ Finset.mem_coe.mpr
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1, Nat.lt_succ_iff.mp
        i.isLt⟩)) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Nat.card_Ioc τ m)
  have := hτS.2.trans (prefixNzCount_le_succ w τ); exact ⟨by omega, by omega, hpref_eq⟩

private lemma truncConv_prefix_tail_prob_le {k r m T : ℕ} (hk : 0 < k) (τ : Fin (m + 1))
    (v : Fin ((m + 1) * k) → ZMod 2)
    (hT : T ≤ weightProfileHammingWeight (fun i : Fin (τ.1 + 1) ↦
      weightProfile v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i)))
    (ρ : Fin (m + 1) → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    (hρ_eq : ∀ j : Fin (m + 1), j.1 ≤ τ.1 → parityBitProb k (fun i : Fin (j.1 + 1) ↦
      weightProfile v (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)) = ρ j)
    (x : Fin ((m + 1) * r) → ZMod 2) :
    ((truncConvRaSEnsemblePMF k r m).map (fun G ↦ v ᵥ* G.1) x).toReal ≤
      ∏ j : Fin (m + 1), if j.1 ≤ τ.1
        then ∏ a : Fin r, (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j) (subblockSplit x j a)).toReal
        else ((1 / 2 : ℝ) * (1 + (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T)) ^ r := by
  rw [vecMul_truncConv_map_toReal hk v x]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    fun j _ ↦ ?_
  let wj i : ℕ := weightProfile v (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)
  split_ifs with hj
  · exact le_of_eq (Finset.prod_congr rfl fun a _ ↦ by
      rw [toReal_bernoulliPMF_apply, toReal_bernoulliPMF_apply, hρ_eq j hj])
  · have hTj : T ≤ weightProfileHammingWeight wj := by
      rw [weightProfileHammingWeight_def] at hT ⊢
      exact hT.trans (Finset.card_le_card_of_injOn (fun i : Fin (τ.1 + 1) ↦ ⟨i.1, by omega⟩)
        (fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩))
        fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    obtain ⟨hb1, hb2⟩ := abs_le.mp (abs_parityBitProb_prefix_sub_half_le hk (weightProfile_le v)
      j hTj)
    change _ ≤ parityBitProb k wj - 1 / 2 at hb1; change parityBitProb k wj - 1 / 2 ≤ _ at hb2
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun a _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [toReal_bernoulliPMF_apply]; split_ifs <;> linarith

private lemma convHighWeight_fiber_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) {k r m T : ℕ} (hk : 0 < k) (hr : 0 < r)
    (pU : PMF (ZMod 2)) (δ : ℝ) (u : Fin ((m + 1) * k) → ZMod 2)
    (τ : Fin (m + 1)) (hT_le : T ≤ m - τ.1) (h : Fin (τ.1 + 1) → Fin k → ZMod 2)
    (hh0 : h 0 ≠ 0) (hhT : (Finset.univ.filter fun i : Fin (τ.1 + 1) ↦ h i ≠ 0).card = T) :
    (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y').toReal *
      ∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
        (if ∃ v ∈ (convShiftedList m k pU δ T u).filter (fun v ↦ ∀ i : Fin (τ.1 + 1),
            subblockSplit v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = h i),
            dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y'
          then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * convPartialErrorExponent W (1 / ((k : ℝ) + 1))
        (((k : ℝ) / (r : ℝ)) * (pmfEntropyBase 2 pU + δ) +
          Real.logb 2 (1 + (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T)) τ.1 m) := by
  classical
  set ρ₁ : ℝ := 1 / ((k : ℝ) + 1); set η : ℝ := (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T
  set R₃ : ℝ := ((k : ℝ) / (r : ℝ)) * (pmfEntropyBase 2 pU + δ) + Real.logb 2 (1 + η)
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hr_pos : (0 : ℝ) < r := by positivity
  have hη_nn : 0 ≤ η := pow_nonneg (div_nonneg (by linarith) (by positivity)) T
  have hτm : τ.1 ≤ m := Nat.lt_succ_iff.mp τ.isLt
  let L := (convShiftedList m k pU δ T u).filter fun v ↦
    ∀ i : Fin (τ.1 + 1), subblockSplit v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = h i
  let X (i : Fin L.card) (G : TruncConvMat k r m) := (L.equivFin.symm i).1 ᵥ* G.1
  let w_h (i : Fin (τ.1 + 1)) := hammingNorm (h i)
  have hw_h_le i : w_h i ≤ k := by
    simpa [w_h, Fintype.card_fin] using hammingNorm_le_card_fintype (x := h i)
  let ρ (j : Fin (m + 1)) : ℝ := if hj : j.1 ≤ τ.1 then parityBitProb k
    (fun i : Fin (j.1 + 1) ↦ w_h (Fin.castLE (Nat.succ_le_succ hj) i)) else 1 / 2
  have hρ0 j : 0 ≤ ρ j := by
    dsimp [ρ]; split_ifs <;> [exact parityBitProb_nonneg _ fun _ ↦ hw_h_le _; norm_num]
  have hρ1 j : ρ j ≤ 1 := by
    dsimp [ρ]; split_ifs <;> [exact (parityBitProb_lt_one hk _ fun _ ↦ hw_h_le _).le; norm_num]
  have hρ_ge j (hj : j.1 ≤ τ.1) : ρ₁ ≤ ρ j := by
    dsimp [ρ]; rw [dite_eq_left hj]; exact parityBitProb_ge_of_weight_ne_zero hk
      (fun _ ↦ hw_h_le _) fun hz ↦ hh0 (by simpa [w_h, hammingNorm_eq_zero] using congrFun hz 0)
  have hL_card : (L.card : ℝ) * (1 + η) ^ ((m - τ.1) * r) ≤
      (2 : ℝ) ^ ((((m - τ.1) * r : ℕ) : ℝ) * R₃) := by
    rw [show (1 + η) ^ ((m - τ.1) * r) = (2 : ℝ) ^ ((((m - τ.1) * r : ℕ) : ℝ) *
        Real.logb 2 (1 + η)) from by rw [← Real.rpow_natCast, two_pow_mul_logb (by linarith)]]
    refine (mul_le_mul_of_nonneg_right (card_convShiftedList_prefix_fiber_le pU δ T u τ hT_le h)
      (Real.rpow_nonneg zero_le_two _)).trans_eq ?_
    rw [← Real.rpow_add zero_lt_two]; congr 1
    dsimp [R₃]; push_cast [Nat.cast_sub hτm]; field_simp [hr_pos.ne']
  have hX i x : (PMF.map (X i) (truncConvRaSEnsemblePMF k r m) x).toReal ≤ ∏ j : Fin (m + 1),
      if j.1 ≤ τ.1 then ∏ a : Fin r, (bernoulliPMF (ρ j) (hρ0 j) (hρ1 j)
        (subblockSplit x j a)).toReal else ((1 / 2 : ℝ) * (1 + η)) ^ r := by
    have hv_pre := (Finset.mem_filter.mp (L.equivFin.symm i).2).2
    refine truncConv_prefix_tail_prob_le hk τ _ (by
      rw [weightProfileHammingWeight_def, ← hhT]; refine le_of_eq (congrArg Finset.card ?_)
      ext s; simp [weightProfile_apply, hv_pre s, hammingNorm_eq_zero]) ρ hρ0 hρ1 (fun j hj ↦ by
      dsimp [ρ]; rw [dite_eq_left hj]; congr 1; funext s
      rw [weightProfile_apply, ← (Fin.ext rfl : Fin.castLE (Nat.succ_le_of_lt τ.isLt)
        (Fin.castLE (Nat.succ_le_succ hj) s) = Fin.castLE (Nat.succ_le_of_lt j.isLt) s),
        hv_pre]) x
  simp_rw [show (convShiftedList m k pU δ T u).filter (fun v ↦ ∀ i : Fin (τ.1 + 1),
    subblockSplit v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = h i) = L from rfl,
    exists_mem_finset_iff_equivFin L fun v ↦
      dmcExtend ((m + 1) * r) W 0 _ ≤ dmcExtend ((m + 1) * r) W (v ᵥ* _) _]
  exact gallager_list_error_segment_prefix_suffix_le W (truncConvRaSEnsemblePMF k r m) hτm X ρ
    hρ0 hρ1 (by positivity) (by dsimp [ρ₁]; rw [div_lt_one (by positivity)]; linarith) hρ_ge hη_nn
    hL_card hX

private lemma convHighWeight_list_error_le_of_T {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) {k r m T : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hT1 : 1 ≤ T) (h2T : 2 * T < m) (pU : PMF (ZMod 2)) (δ : ℝ)
    (u : Fin ((m + 1) * k) → ZMod 2) :
    (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W 0 y').toReal *
        ∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
          (if ∃ v ∈ convShiftedList m k pU δ T u,
              2 * T < weightProfileHammingWeight (weightProfile v) ∧
              dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y'
            then (1 : ℝ) else 0)) ≤
      ∑ τ ∈ Finset.Icc (T - 1) (m - T), ((m + 1).choose T : ℝ) * (2 : ℝ) ^ (k * T) *
        (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * convPartialErrorExponent W (1 / ((k : ℝ) + 1))
          (((k : ℝ) / (r : ℝ)) * (pmfEntropyBase 2 pU + δ) +
            Real.logb 2 (1 + (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T)) τ m) := by
  let T_set := Finset.univ.filter fun τ : Fin (m + 1) ↦ T - 1 ≤ τ.1 ∧ τ.1 ≤ m - T
  let H_pref (τ : Fin (m + 1)) := Finset.univ.filter fun h : Fin (τ.1 + 1) → Fin k → ZMod 2 ↦
    h 0 ≠ 0 ∧ (Finset.univ.filter fun i : Fin (τ.1 + 1) ↦ h i ≠ 0).card = T
  let F (τ : Fin (m + 1)) (h : Fin (τ.1 + 1) → Fin k → ZMod 2) := (convShiftedList m k pU δ
    T u).filter fun v ↦ ∀ i : Fin (τ.1 + 1), subblockSplit v
      (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i) = h i
  have hH_card (τ : Fin (m + 1)) : (H_pref τ).card ≤ (m + 1).choose T * 2 ^ (k * T) := by
    have hc := (Finset.card_le_card (fun _ hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hh).2.2⟩ : H_pref τ ⊆ _)).trans
      (card_finFun_supp_eq_le (n := τ.1 + 1) (t := T) (0 : Fin k → ZMod 2))
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 2, ← pow_mul] at hc
    exact hc.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose T τ.isLt))
  have hpt y' (G : TruncConvMat k r m) : (if ∃ v ∈ convShiftedList m k pU δ T u,
      2 * T < weightProfileHammingWeight (weightProfile v) ∧ dmcExtend ((m + 1) * r) W 0 y' ≤
        dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then (1 : ℝ) else 0) ≤
      ∑ τ ∈ T_set, ∑ h ∈ H_pref τ, if ∃ v ∈ F τ h, dmcExtend ((m + 1) * r) W 0 y' ≤
        dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨v, hv_mem, hv_wt, hvP⟩ := hex
      obtain ⟨hτ_lo, hτ_hi, hτ_nz⟩ := stoppingTime_props hT1 h2T.le hv_wt
      let τ : Fin (m + 1) := ⟨stoppingTime T (weightProfile v), by omega⟩
      let h i := subblockSplit v (Fin.castLE (Nat.succ_le_of_lt τ.isLt) i)
      have hh0 : h 0 ≠ 0 := by
        simpa [h, (Fin.ext rfl : Fin.castLE (Nat.succ_le_of_lt τ.isLt) 0 = 0)] using
          subblockSplit_zero_ne_of_mem_convShiftedList hv_mem
      have hh_nz : (Finset.univ.filter fun i : Fin (τ.1 + 1) ↦ h i ≠ 0).card = T := by
        rw [show T = prefixNzCount (weightProfile v) τ.1 from hτ_nz.symm, prefixNzCount]
        exact Finset.card_bij (fun i _ ↦ Fin.castLE (Nat.succ_le_of_lt τ.isLt) i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp i.isLt, by
            simpa [weightProfile_apply, hammingNorm_eq_zero] using (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h1 ↦ Fin.ext (Fin.mk.inj h1)) fun j hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le
            (Finset.mem_filter.mp hj).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [h, weightProfile_apply, hammingNorm_eq_zero]
                using (Finset.mem_filter.mp hj).2.2⟩, rfl⟩
      exact (ite_one_le_sum_ite (H_pref τ) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0,
          hh_nz⟩) ⟨v, Finset.mem_filter.mpr ⟨hv_mem, fun _ ↦ rfl⟩, hvP⟩).trans
        (Finset.single_le_sum (f := fun τ' ↦ ∑ h' ∈ H_pref τ', if ∃ v' ∈ F τ' h',
          dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v' ᵥ* G.1) y' then (1 : ℝ)
          else 0) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_lo, hτ_hi⟩))
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have h1 := (sum_truncConv_mono W hpt).trans_eq (sum_truncConv_fubini_dep
    (w := fun y' ↦ (dmcExtend ((m + 1) * r) W 0 y').toReal) T_set H_pref fun τ h y'
    (G : TruncConvMat k r m) ↦ if ∃ v ∈ F τ h, dmcExtend ((m + 1) * r) W 0 y' ≤
      dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then (1 : ℝ) else 0)
  refine (h1.trans (Finset.sum_le_sum fun τ hτ ↦ ?_)).trans_eq
    (Finset.sum_bij (fun τ _ ↦ τ.1) (fun _ hτ ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hτ).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun τ hτ ↦ ⟨⟨τ, by have := (Finset.mem_Icc.mp hτ).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hτ⟩, rfl⟩) fun _ _ ↦ rfl)
  exact ((Finset.sum_le_sum fun h hh ↦ convHighWeight_fiber_le W hk hr pU δ u τ
    (by have := (Finset.mem_filter.mp hτ).2.2; omega) h (Finset.mem_filter.mp hh).2.1
    (Finset.mem_filter.mp hh).2.2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hH_card τ) (Real.rpow_nonneg zero_le_two _))

end SectionIVDBounds

/-! ### 3. Main Conv-RaS Coding Theorem (Theorem 2) -/

section MainConvTheorems

private lemma tendsto_sqrt_succ_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private lemma tendsto_floor_sqrt_div_succ_zero :
    Filter.Tendsto (fun m : ℕ ↦ (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_succ_atTop)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs := Real.sqrt_pos.mpr hm1; have hfl := Nat.floor_le (Real.sqrt_nonneg ((m : ℝ) + 1))
  have hsq := Real.mul_self_sqrt hm1.le; rw [div_le_div_iff₀ hm1 hs]; nlinarith

private lemma tendsto_qary_sqrt_noise (a b : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) +
      Real.qaryEntropyBase 2 (a * (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1)) +
      b * (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_div : Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1))
      Filter.atTop (nhds 0) := squeeze_zero
    (fun m ↦ div_nonneg (Real.logb_nonneg one_lt_two (by linarith)) (by positivity)) (fun m ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hs := Real.sqrt_pos.mpr hm1; have hsq := Real.mul_self_sqrt hm1.le
      have hlog_le : Real.log ((m : ℝ) + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1) := by
        conv_lhs => rw [← Real.sq_sqrt hm1.le, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos hs]
      rw [Real.logb, div_div, div_le_div_iff₀ (mul_pos hlog2 hm1) hs,
        show 2 / Real.log 2 * (Real.log 2 * ((m : ℝ) + 1)) = 2 * ((m : ℝ) + 1) by field_simp]
      nlinarith [mul_le_mul_of_nonneg_right hlog_le hs.le])
    ((tendsto_const_nhds (x := (2 / Real.log 2 : ℝ))).div_atTop tendsto_sqrt_succ_atTop)
  have hqary := (Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp
    (tendsto_floor_sqrt_div_succ_zero.const_mul a)
  rw [mul_zero, Real.qaryEntropyBase_zero] at hqary
  simpa [mul_div_assoc] using
    (hlog_div.add hqary).add (tendsto_floor_sqrt_div_succ_zero.const_mul b)

private lemma tendsto_two_rpow_neg_mul_succ_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-((m : ℝ) + 1) * c)) Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [show (fun m : ℕ ↦ (2 : ℝ) ^ (-((m : ℝ) + 1) * c)) = fun m : ℕ ↦
      Real.exp (-(Real.log 2 * c) * ((m : ℝ) + 1)) from
    funext fun m ↦ by rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring]
  exact Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop (mul_pos hlog2 hc) ((tendsto_natCast_atTop_atTop
      (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))).congr fun _ ↦ by dsimp; ring)

private lemma convPartialErrorExponent_le_of_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) {ρ₁ : ℝ} (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {τ m : ℕ} (hτ : τ ≤ m) :
    convPartialErrorExponent W ρ₁ R₂ τ m ≤ convPartialErrorExponent W ρ₁ R₁ τ m := by
  rw [convPartialErrorExponent_def, convPartialErrorExponent_def]
  have hbdd : BddAbove ((fun γ : ℝ ↦ (((τ : ℝ) + 1) / ((m : ℝ) + 1)) * partialGallagerE₀ W ρ₁ γ +
      (((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)) * (partialGallagerE₀ W (1 / 2) γ - γ * R₁)) ''
      Set.Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn ((continuousOn_const.mul
    (continuousOn_partialGallagerE₀_gamma W hρ₁0 hρ₁1)).add (continuousOn_const.mul
      ((continuousOn_partialGallagerE₀_gamma W (p := 1 / 2) (by norm_num) (by norm_num)).sub
        (continuousOn_id.mul continuousOn_const))))).bddAbove
  exact csSup_le ⟨_, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hR
      hγ.1) _) (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hτ)) (by positivity)))).trans
      (le_csSup hbdd ⟨γ, hγ, rfl⟩)

private lemma ite_zero_one_le_add {P Q R : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {dR : Decidable R} (h : P → Q ∨ R) :
    (@ite ℝ P dP 1 0) ≤ (@ite ℝ Q dQ 1 0) + (@ite ℝ R dR 1 0) := by
  by_cases hP : P
  · rcases h hP with hQ | hR <;> [simp [hP, hQ]; simp [hP, hR]] <;> split_ifs <;> norm_num
  · simp [hP]; split_ifs <;> norm_num

private lemma convGoodMessage_error_le {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π)
    (pU : PMF (ZMod 2)) {k r m : ℕ} (hk : 0 < k) (hr : 0 < r) (hm : 15 ≤ m) (δ : ℝ)
    {u : Fin ((m + 1) * k) → ZMod 2}
    (hu : u ∈ suffixTypicalList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) :
    (∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
      ∑ y : Fin ((m + 1) * r) → Y,
        if convSuffixTypicalDecoder k r m W pU δ G.1 y = subblockSplit u 0 then (0 : ℝ)
        else (dmcExtend ((m + 1) * r) W (u ᵥ* G.1) y).toReal) ≤
      (2 : ℝ) ^ (-((m : ℝ) + 1) * ((r : ℝ) * partialErrorExponent W (1 / ((k : ℝ) + 1))
          (((k * (2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) : ℕ) : ℝ) / (((m + 1) * r : ℕ) : ℝ)) -
        Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) -
        Real.qaryEntropyBase 2 ((2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1)) -
        (2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1))) +
      ∑ τ ∈ Finset.Icc (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ - 1) (m - ⌊Real.sqrt ((m : ℝ) + 1)⌋₊),
        ((m + 1).choose ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) *
          (2 : ℝ) ^ (k * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) *
          (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * convPartialErrorExponent W (1 / ((k : ℝ) + 1))
            (((k : ℝ) / (r : ℝ)) * (pmfEntropyBase 2 pU + δ) +
              Real.logb 2 (1 + (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊))
            τ m) := by
  obtain ⟨hT4, _, h2T_lt, _⟩ := sqrt_floor_ge15 hm
  have h1 := (Finset.sum_le_sum fun (G : TruncConvMat k r m) _ ↦ mul_le_mul_of_nonneg_left
    (sum_dmcExtend_convSuffixTypicalDecoder_le hW pU δ G.1 hu) ENNReal.toReal_nonneg).trans_eq
    (sum_truncConv_fubini _ _)
  let A y' (G : TruncConvMat k r m) : ℝ := if ∃ v : Fin ((m + 1) * k) → ZMod 2,
    subblockSplit v 0 ≠ 0 ∧ weightProfileHammingWeight (weightProfile v) ≤
      2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ ∧ dmcExtend ((m + 1) * r) W 0 y' ≤
      dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then 1 else 0
  let B y' (G : TruncConvMat k r m) : ℝ :=
    if ∃ v ∈ convShiftedList m k pU δ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ u,
      2 * ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ < weightProfileHammingWeight (weightProfile v) ∧
      dmcExtend ((m + 1) * r) W 0 y' ≤ dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then 1 else 0
  have hpt y' (G : TruncConvMat k r m) : (if ∃ v ∈ convShiftedList m k pU δ
      ⌊Real.sqrt ((m : ℝ) + 1)⌋₊ u, dmcExtend ((m + 1) * r) W 0 y' ≤
        dmcExtend ((m + 1) * r) W (v ᵥ* G.1) y' then (1 : ℝ) else 0) ≤ A y' G + B y' G :=
    ite_zero_one_le_add fun ⟨v, hvL, hle⟩ ↦ (le_or_gt _ _).imp
      (fun hw ↦ ⟨v, subblockSplit_zero_ne_of_mem_convShiftedList hvL, hw, hle⟩)
      (fun hw ↦ ⟨v, hvL, hw, hle⟩)
  refine h1.trans ((sum_truncConv_mono W hpt).trans ?_)
  (conv_lhs => simp only [mul_add, Finset.sum_add_distrib]); refine add_le_add ?_ ?_
  · convert convLowWeight_list_error_le W hk hr hm
  · convert convHighWeight_list_error_le_of_T (T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) W hk hr
      (le_trans (by decide) hT4) h2T_lt pU δ u

private lemma ensemble_firstErrorEventProb_le {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π)
    (pU : PMF (ZMod 2)) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hcap : (k : ℝ) * pmfEntropyBase 2 pU < (r : ℝ) * infoCapacity W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ m ≥ m₀,
      ∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
        firstErrorEventProb W pU (convRaSExtension G.1 G.2)
          (convSuffixTypicalDecoder k r m W pU δ G.1) ≤ ε := by
  classical
  have hk_pos : (0 : ℝ) < k := (by positivity); have hr_pos : (0 : ℝ) < r := (by positivity)
  let H_u := pmfEntropyBase 2 pU
  have hC_pos : 0 < infoCapacity W := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hk_pos.le (pmfEntropyBase_nonneg 2 pU)) hcap) hr_pos.le
  let δ := (infoCapacity W - ((k : ℝ) / r) * H_u) / (2 * ((k : ℝ) / r))
  have hgap : 0 < infoCapacity W - ((k : ℝ) / r) * H_u :=
    sub_pos.mpr (by rw [div_mul_eq_mul_div, div_lt_iff₀ hr_pos]; linarith)
  have hδ_pos : 0 < δ := div_pos hgap (mul_pos (by norm_num) (div_pos hk_pos hr_pos))
  let ρ₁ : ℝ := 1 / ((k : ℝ) + 1)
  have hρ₁_mem : ρ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ρ₁]; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hI₁_pos := partialMutualInfo₀_pos_of_mem_Ioo W (hW.infoCapacity_pos_iff.mp hC_pos) hρ₁_mem
  let R_star2 := partialMutualInfo₀ W ρ₁ / 2
  have hc₂_pos : 0 < partialErrorExponent W ρ₁ R_star2 := partialErrorExponent_pos_of_lt W
    hρ₁_mem.1.le hρ₁_mem.2 (show R_star2 < partialMutualInfo₀ W ρ₁ by dsimp [R_star2]; linarith)
  let R_star3 := ((k : ℝ) / r) * (H_u + δ) + (infoCapacity W - (k / r : ℝ) * H_u) / 4
  have hR_star3_lt : R_star3 < partialMutualInfo₀ W (1 / 2) := by
    rw [← IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₀_half hW]
    have hδ_mul : ((k : ℝ) / r) * δ = (infoCapacity W - ((k : ℝ) / r) * H_u) / 2 := by
      dsimp [δ]; field_simp [hk_pos.ne', hr_pos.ne']
    dsimp [R_star3]; rw [mul_add, hδ_mul]; linarith [hgap]
  obtain ⟨_, _, c₃, hc₃_pos, hc₃⟩ :=
    convPartialErrorExponent_pos_uniform W hρ₁_mem.1.le hρ₁_mem.2 hI₁_pos hR_star3_lt
  let T (m : ℕ) := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
  let R₂ (m : ℕ) : ℝ := ((k * (2 * T m) : ℕ) : ℝ) / (((m + 1) * r : ℕ) : ℝ)
  let η (m : ℕ) : ℝ := (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T m
  let R₃ (m : ℕ) : ℝ := ((k : ℝ) / r) * (H_u + δ) + Real.logb 2 (1 + η m)
  have hT_top : Filter.Tendsto T Filter.atTop Filter.atTop := Filter.tendsto_atTop.mpr fun N ↦
    (Filter.tendsto_atTop.mp tendsto_sqrt_succ_atTop (N : ℝ)).mono fun _ ↦ Nat.le_floor
  have hR₂_zero : Filter.Tendsto R₂ Filter.atTop (nhds 0) := by
    rw [show R₂ = fun m : ℕ ↦ (2 * (k : ℝ) / r) * ((T m : ℝ) / ((m : ℝ) + 1)) from
      funext fun m ↦ by dsimp [R₂]; push_cast; field_simp [hr_pos.ne']]
    simpa using tendsto_floor_sqrt_div_succ_zero.const_mul (2 * (k : ℝ) / r)
  have hη_zero : Filter.Tendsto η Filter.atTop (nhds 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]) (by positivity))
    ((div_lt_one (by positivity)).mpr (by linarith))).comp hT_top
  have hR₃_ev : ∀ᶠ (m : ℕ) in Filter.atTop, R₃ m ≤ R_star3 := by
    have hlog : Filter.Tendsto (fun m ↦ Real.logb 2 (1 + η m)) Filter.atTop (nhds 0) := by
      have hc : ContinuousAt (Real.logb 2) 1 := by simp
      simpa [Function.comp_def, Real.logb_one] using
        hc.tendsto.comp (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hη_zero)
    filter_upwards [hlog.eventually (Iic_mem_nhds (div_pos hgap (by norm_num : (0 : ℝ) < 4)))]
      with m hm
    dsimp [R₃, R_star3]; linarith
  have hlim_le (E : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hE : ∀ᶠ (m : ℕ) in Filter.atTop, c ≤ E m) :
      ∀ᶠ (m : ℕ) in Filter.atTop, (2 : ℝ) ^ (-((m : ℝ) + 1) * E m) ≤ ε / 3 := by
    filter_upwards [hE, (tendsto_two_rpow_neg_mul_succ_zero hc).eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with m hmE hmt
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)).trans hmt
  let E_low (m : ℕ) : ℝ := (r : ℝ) * partialErrorExponent W ρ₁ (R₂ m) -
    Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) - Real.qaryEntropyBase 2
      ((2 * T m : ℝ) / ((m : ℝ) + 1)) - (2 * T m : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1)
  have hlow_ev := hlim_le E_low (c := (r : ℝ) * partialErrorExponent W ρ₁ R_star2 / 2)
    (by positivity) <| by
      filter_upwards [hR₂_zero.eventually (Iic_mem_nhds (show 0 < R_star2 by
          dsimp [R_star2]; positivity)), (tendsto_qary_sqrt_noise 2 (2 * Real.logb 2
          ((k : ℝ) + 1))).eventually (Iic_mem_nhds (by
          positivity : (0 : ℝ) < (r : ℝ) * partialErrorExponent W ρ₁ R_star2 / 2))] with m h1 h2
      have := mul_le_mul_of_nonneg_left
        (partialErrorExponent_anti_R W hρ₁_mem.1.le hρ₁_mem.2.le h1) hr_pos.le
      dsimp only [E_low, T] at *; rw [show 2 * (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) *
        Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1) = 2 * Real.logb 2 ((k : ℝ) + 1) *
        (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1) by ring]; linarith
  let E_high (m : ℕ) : ℝ := (r : ℝ) * c₃ - Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) -
    Real.qaryEntropyBase 2 ((T m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * (T m : ℝ) / ((m : ℝ) + 1)
  have hhigh_ev := hlim_le E_high (c := (r : ℝ) * c₃ / 2) (by positivity) <| by
    filter_upwards [(tendsto_qary_sqrt_noise 1 (k : ℝ)).eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < (r : ℝ) * c₃ / 2))] with m hm
    dsimp only [E_high, T] at hm ⊢; simp only [one_mul] at hm; linarith
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 15).and
    (hR₃_ev.and (hlow_ev.and (hhigh_ev.and ((tendsto_suffixTypicalList_compl_zero hk pU hδ_pos
      ).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))))))
  refine ⟨m₀, δ, hδ_pos, fun m hm ↦ ?_⟩
  obtain ⟨hm15, hmR₃, hmlow, hmhigh, hmtyp⟩ := hm₀ m hm
  obtain ⟨_, _, _, _⟩ := sqrt_floor_ge15 hm15
  have hhigh_sum_le : (∑ τ ∈ Finset.Icc (T m - 1) (m - T m), ((m + 1).choose (T m) : ℝ) *
      (2 : ℝ) ^ (k * T m) * (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) *
        convPartialErrorExponent W ρ₁ (R₃ m) τ m)) ≤ (2 : ℝ) ^ (-((m : ℝ) + 1) * E_high m) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hch_le := choose_le_two_rpow_qary (n := m + 1) (k := T m) (by omega)
      (by dsimp [T]; omega)
    push_cast at hch_le
    let M : ℝ := (2 : ℝ) ^ (((m : ℝ) + 1) * Real.qaryEntropyBase 2
        ((T m : ℝ) / ((m : ℝ) + 1))) * (2 : ℝ) ^ (k * T m) *
      (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * c₃)
    refine (Finset.sum_le_sum (g := fun _ ↦ M) fun τ hτ ↦ ?_).trans ?_
    · have hτm : τ ≤ m := (Finset.mem_Icc.mp hτ).2.trans (Nat.sub_le m (T m))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hch_le (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (mul_le_mul_of_nonpos_left
          ((hc₃ m τ hτm).2.trans (convPartialErrorExponent_le_of_le W hρ₁_mem.1.le hρ₁_mem.2
            hmR₃ hτm)) (neg_nonpos.mpr (Nat.cast_nonneg ((m + 1) * r)))))
        (by positivity) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (by rw [Nat.card_Icc]; omega :
      (Finset.Icc (T m - 1) (m - T m)).card ≤ m + 1)) (by positivity)).trans_eq ?_
    dsimp [E_high, M]; push_cast
    nth_rw 1 [(Real.rpow_logb zero_lt_two (by norm_num) hm1_pos).symm]
    rw [← Real.rpow_natCast (2 : ℝ) (k * T m), ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1
    push_cast; field_simp [hm1_pos.ne']; ring
  let g (u : Fin ((m + 1) * k) → ZMod 2) : ℝ := ∑ G : TruncConvMat k r m,
    (truncConvRaSEnsemblePMF k r m G).toReal * ∑ y : Fin ((m + 1) * r) → Y,
      if convSuffixTypicalDecoder k r m W pU δ G.1 y = subblockSplit u 0 then (0 : ℝ)
      else (dmcExtend ((m + 1) * r) W (u ᵥ* G.1) y).toReal
  have hsum_eq : (∑ G : TruncConvMat k r m, (truncConvRaSEnsemblePMF k r m G).toReal *
      firstErrorEventProb W pU (convRaSExtension G.1 G.2) (convSuffixTypicalDecoder k r m W pU δ
        G.1)) = ∑ u, (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal * g u := by
    simp_rw [firstErrorEventProb_def, convRaSExtension_trunc, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp_rw [g, Finset.mul_sum, mul_left_comm ((truncConvRaSEnsemblePMF k r m _).toReal)]
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (· ∈ suffixTypicalList m k pU δ (T m))]
  have hgood_tot : (∑ u ∈ Finset.univ.filter (· ∈ suffixTypicalList m k pU δ (T m)),
      (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal * g u) ≤ 2 * ε / 3 :=
    (Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ((convGoodMessage_error_le hW pU hk
      hr hm15 δ (Finset.mem_filter.mp hu).2).trans <| (add_le_add hmlow (hhigh_sum_le.trans
      hmhigh)).trans_eq (by ring : ε / 3 + ε / 3 = 2 * ε / 3)) ENNReal.toReal_nonneg).trans <| by
    rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg
      fun _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.pi _).sum_toReal_eq_one)
      (by positivity)).trans_eq (one_mul _)
  have hbad_tot : (∑ u ∈ Finset.univ.filter (· ∉ suffixTypicalList m k pU δ (T m)),
      (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal * g u) ≤ ε / 3 := by
    have hG_le u : g u ≤ 1 := (Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        ).trans_eq (dmcExtend ((m + 1) * r) W (u ᵥ* G.1)).sum_toReal_eq_one)
      ENNReal.toReal_nonneg).trans_eq (by
        simp_rw [mul_one]; exact (truncConvRaSEnsemblePMF k r m).sum_toReal_eq_one)
    refine (Finset.sum_le_sum fun u _ ↦ (mul_le_mul_of_nonneg_left (hG_le u)
      ENNReal.toReal_nonneg).trans_eq (mul_one _)).trans ?_
    rw [Finset.sum_filter]; exact (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Set.indicator, Set.mem_compl_iff]; rfl).trans_le hmtyp
  exact (add_le_add hgood_tot hbad_tot).trans_eq (by ring)

/-- **Theorem 2**: for any BIOS channel `W`, binary source `pU`,
positive integers `k < n` satisfying `k * H(U) < (n - k) * C(W)`, and any `ε > 0`, there exists
`m₀` such that for all `m > m₀` there exist a Conv-RaS generator matrix
`G : ConvRaSMatrix k (n - k) m` and a decoder `dec₀` achieving first-error-event probability
`firstErrorEventProb W pU G dec₀ ≤ ε`. -/
theorem theorem_for_conv {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π)
    (pU : PMF (ZMod 2)) {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hcap : (k : ℝ) * pmfEntropyBase 2 pU < ((n - k : ℕ) : ℝ) * infoCapacity W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m > m₀, ∃ (G : ConvRaSMatrix k (n - k) m)
        (dec₀ : (Fin ((m + 1) * (n - k)) → Y) → (Fin k → ZMod 2)),
        firstErrorEventProb W pU G dec₀ ≤ ε := by
  obtain ⟨m₀, δ, _, hm₀⟩ :=
    ensemble_firstErrorEventProb_le hW pU hk (Nat.sub_pos_of_lt hkn) hcap hε
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨G, hG⟩ := exists_le_of_sum_pmf_mul_le (truncConvRaSEnsemblePMF k (n - k) m)
    (fun G ↦ firstErrorEventProb W pU (convRaSExtension G.1 G.2)
      (convSuffixTypicalDecoder k (n - k) m W pU δ G.1)) (hm₀ m hm.le)
  exact ⟨convRaSExtension G.1 G.2, convSuffixTypicalDecoder k (n - k) m W pU δ G.1, hG⟩

/-- **Theorem 2 (ratio form)**: exact statement matching `k / (n - k) < C(W) / H(U)` when
`0 < H(U)`. -/
theorem theorem_for_conv_ratio {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π)
    (pU : PMF (ZMod 2)) {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hH : 0 < pmfEntropyBase 2 pU)
    (hcap : (k : ℝ) / ((n - k : ℕ) : ℝ) < infoCapacity W / pmfEntropyBase 2 pU)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m > m₀, ∃ (G : ConvRaSMatrix k (n - k) m)
        (dec₀ : (Fin ((m + 1) * (n - k)) → Y) → (Fin k → ZMod 2)),
        firstErrorEventProb W pU G dec₀ ≤ ε := by
  have hr : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  rw [div_lt_div_iff₀ hr hH] at hcap; exact theorem_for_conv hW pU hk hkn (by linarith) hε

end MainConvTheorems

/-! ### 4. Termination remark (Section IV.D, L770) and time-invariant delay form (Eq. 54) -/

section TerminationAndDelay

/-- Algebraic identity for the rate of a terminated Conv-RaS code with `m^3` data sub-blocks and
`m` zero-padding sub-blocks: `(m^3 * k) / ((m^3 + m) * r) = (m^2 * k) / (r * (1 + m^2))`. -/
theorem terminatedConvRaSRate_eq {k r m : ℕ} (hm : 0 < m) (hr : 0 < r) :
    ((m ^ 3 * k : ℕ) : ℝ) / (((m ^ 3 + m) * r : ℕ) : ℝ) =
      ((m : ℝ) ^ 2 * (k : ℝ)) / ((r : ℝ) * (1 + (m : ℝ) ^ 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := (by positivity); have hr0 : (r : ℝ) ≠ 0 := (by positivity)
  push_cast; field_simp; ring

/-- The terminated Conv-RaS rate converges to `k / r` as the coupling memory `m → ∞`. -/
theorem terminatedConvRaSRate_tendsto (k : ℕ) {r : ℕ} (hr : 0 < r) :
    Filter.Tendsto (fun m : ℕ ↦ ((m ^ 3 * k : ℕ) : ℝ) / (((m ^ 3 + m) * r : ℕ) : ℝ))
      Filter.atTop (nhds ((k : ℝ) / (r : ℝ))) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hlim := (tendsto_const_nhds (x := (k : ℝ))).div ((tendsto_const_nhds (x := (r : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))))
    (mul_ne_zero hr0 (by norm_num))
  rw [add_zero, mul_one] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [terminatedConvRaSRate_eq hm hr]; field_simp [hm0, hr0]; ring

/-- Padding `m` zero sub-blocks after `M` data sub-blocks terminates Conv-RaS encoding cleanly:
every parity output sub-block `convRaSEncodeSegment G u j` vanishes for `j ≥ M + m`. -/
theorem convRaSEncodeSegment_terminated_zero {k r m M : ℕ} (G : ConvRaSMatrix k r m)
    (u : ℕ → Fin k → ZMod 2) (hu : ∀ i, M ≤ i → u i = 0) {j : ℕ} (hj : M + m ≤ j) :
    convRaSEncodeSegment G u j = 0 := by
  rw [convRaSEncodeSegment_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : M ≤ i <;>
    [rw [hu i hi, Matrix.zero_vecMul]; rw [G.zero_of_gt i j (by omega), Matrix.vecMul_zero]]

/-- Sequential / decision-feedback union bound for terminated Conv-RaS decoding (Remark L770):
each genie stage `≤ ε` implies whole-frame error `≤ M * ε` (`m ^ 3 * ε` for `M = m ^ 3`). -/
theorem terminatedConvRaS_frameError_le {Ω : Type*} [Fintype Ω] {k M : ℕ}
    (μ : PMF Ω) (u dec_causal dec_genie : Fin M → Ω → Fin k → ZMod 2) {ε : ℝ}
    (hcausal : ∀ (i : Fin M) (ω : Ω),
      (∀ l : Fin M, l < i → dec_causal l ω = u l ω) → dec_causal i ω = dec_genie i ω)
    (hstage : ∀ i : Fin M,
      (∑ ω : Ω, (μ ω).toReal * (if dec_genie i ω = u i ω then (0 : ℝ) else 1)) ≤ ε) :
    (∑ ω : Ω, (μ ω).toReal *
        (if (fun i ↦ dec_causal i ω) = (fun i ↦ u i ω) then (0 : ℝ) else 1)) ≤
      (M : ℝ) * ε := by
  classical
  have hpt ω : (if (fun i ↦ dec_causal i ω) = (fun i ↦ u i ω) then (0 : ℝ) else 1) ≤
      ∑ i : Fin M, if dec_genie i ω = u i ω then (0 : ℝ) else 1 := by
    split_ifs with heq
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · have hex : ∃ t : ℕ, ∃ ht : t < M, dec_causal ⟨t, ht⟩ ω ≠ u ⟨t, ht⟩ ω :=
        by_contra fun hno ↦ heq (funext fun i ↦ by_contra fun hn ↦ hno ⟨i.1, i.isLt, hn⟩)
      let i : Fin M := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
      have hne : dec_genie i ω ≠ u i ω := (hcausal i ω fun l hl ↦
        by_contra fun hn ↦ Nat.find_min hex hl ⟨l.isLt, hn⟩) ▸ (Nat.find_spec hex).2
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm.le.trans (Finset.single_le_sum
        (f := fun j : Fin M ↦ if dec_genie j ω = u j ω then (0 : ℝ) else 1)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i))
  refine (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω)
    ENNReal.toReal_nonneg).trans ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun i _ ↦ hstage i).trans_eq (by simp [nsmul_eq_mul])

/-- Time-invariant Toeplitz `ConvRaSMatrix k r m` determined by `(m + 1)` low-weight matrices
`P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2)` (Section V, Eq. 54). -/
def toeplitzConvRaSMatrix {k r m : ℕ} (P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2))
    (hP : ∀ (t : Fin (m + 1)) (c : Fin r), (fun a : Fin k ↦ P t a c) ∈ lowWeightCols k) :
    ConvRaSMatrix k r m where
  block i j := if h : i ≤ j ∧ j - i ≤ m then P ⟨j - i, Nat.lt_succ_of_le h.2⟩ else 0
  zero_of_lt _ _ _ := dite_eq_right fun h ↦ by omega
  zero_of_gt _ _ _ := dite_eq_right fun h ↦ by omega
  col_mem i j c := by
    split_ifs with h
    · exact hP ⟨j - i, Nat.lt_succ_of_le h.2⟩ c
    · exact zero_mem_lowWeightCols k

@[simp, grind =] theorem toeplitzConvRaSMatrix_block {k r m : ℕ}
    (P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2))
    (hP : ∀ (t : Fin (m + 1)) (c : Fin r), (fun a : Fin k ↦ P t a c) ∈ lowWeightCols k)
    (i j : ℕ) : (toeplitzConvRaSMatrix P hP).block i j =
      if h : i ≤ j ∧ j - i ≤ m then P ⟨j - i, Nat.lt_succ_of_le h.2⟩ else 0 := by rfl

/-- Exact equivalence between `convRaSEncodeSegment` on `toeplitzConvRaSMatrix P hP` and
`timeInvariantConvRaSEncode` from Eq. (54). -/
theorem timeInvariantConvRaSEncode_eq_convRaSMatrix {k r m M : ℕ}
    (P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2))
    (hP : ∀ (t : Fin (m + 1)) (c : Fin r), (fun a : Fin k ↦ P t a c) ∈ lowWeightCols k)
    (u : Fin (M + 1) → Fin k → ZMod 2) (j : Fin (M + m + 1)) :
    convRaSEncodeSegment (toeplitzConvRaSMatrix P hP)
        (fun i ↦ if h : i < M + 1 then u ⟨i, h⟩ else 0) j.1 =
      timeInvariantConvRaSEncode P u j := by
  classical
  rw [convRaSEncodeSegment_def, timeInvariantConvRaSEncode_def]
  let f i : Fin r → ZMod 2 := if h : i < M + 1 then (if h2 : i ≤ j.1 ∧ j.1 - i ≤ m
    then u ⟨i, h⟩ ᵥ* P ⟨j.1 - i, Nat.lt_succ_of_le h2.2⟩ else 0) else 0
  have h1 : (∑ i ∈ Finset.range (j.1 + 1), (if h : i < M + 1 then u ⟨i, h⟩ else 0) ᵥ*
      (toeplitzConvRaSMatrix P hP).block i j.1) = ∑ i ∈ Finset.range (M + m + 1), f i := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ M + m + 1)) fun i _ hi ↦ by
      rw [Finset.mem_range] at hi; dsimp [f]; split_ifs <;> [omega; rfl; rfl]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [f]; rw [toeplitzConvRaSMatrix_block]
    by_cases hiM : i < M + 1 <;>
      [(simp only [hiM, dite_true]; split_ifs <;> [rfl; exact Matrix.vecMul_zero _]);
       simp only [hiM, dite_false, Matrix.zero_vecMul]]
  rw [h1, ← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ M + m + 1)) fun i _ hi ↦ by
      rw [Finset.mem_range] at hi; dsimp [f]; simp only [hi, dite_false],
    ← Fin.sum_univ_eq_sum_range f]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp [f]; split_ifs <;> first | rfl | exact absurd i.isLt ‹_›

/-- Direct delay-operator identity from Eq. (54): `x = ∑_{i=0}^M u^{(i)} P D^{i(n-k)}`. -/
theorem timeInvariantConvRaSEncode_eq_sum_delayShift {k r m M : ℕ}
    (P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2))
    (u : Fin (M + 1) → Fin k → ZMod 2) :
    subblockJoin (timeInvariantConvRaSEncode P u) = fun t ↦ ∑ i : Fin (M + 1),
      let uP : Fin ((m + 1) * r) → ZMod 2 := subblockJoin fun s : Fin (m + 1) ↦ u i ᵥ* P s
      if h : t.1 < (m + 1) * r + i.1 * r then delayShift (i.1 * r) uP ⟨t.1, h⟩ else 0 := by
  ext t; rcases ht : finProdFinEquiv.symm t with ⟨j, c⟩
  have ht_val : t.1 = c.1 + r * j.1 :=
    (congrArg Fin.val (ht.symm ▸ finProdFinEquiv.apply_symm_apply t)).symm
  rw [subblockJoin_def]; dsimp only; rw [ht, timeInvariantConvRaSEncode_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : t.1 < (m + 1) * r + i.1 * r ↔ j.1 < m + 1 + i.1 := by
    rw [ht_val]; exact ⟨fun h ↦ by_contra fun hg ↦ by nlinarith [Nat.mul_le_mul_left r (not_lt.mp
      hg)], fun h ↦ by nlinarith [Nat.mul_le_mul_left r (Nat.succ_le_of_lt h), c.isLt]⟩
  have h2 : i.1 * r ≤ t.1 ↔ i.1 ≤ j.1 := by
    rw [ht_val]
    refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, fun h ↦ by nlinarith [Nat.mul_le_mul_left r h]⟩
    have := Nat.mul_le_mul_left r (show j.1 + 1 ≤ i.1 from not_le.mp hlt); nlinarith [c.isLt]
  by_cases hij : i.1 ≤ j.1 ∧ j.1 - i.1 ≤ m
  · rw [dite_eq_left (h1.mpr (by omega)), dite_eq_left hij, delayShift_apply,
      dite_eq_left (h2.mpr hij.1), subblockJoin_def]; dsimp only
    rw [show (⟨t.1 - i.1 * r, by omega⟩ : Fin ((m + 1) * r)) =
        finProdFinEquiv (⟨j.1 - i.1, Nat.lt_succ_of_le hij.2⟩, c) from Fin.ext <| by
      change t.1 - i.1 * r = c.1 + r * (j.1 - i.1); rw [ht_val, Nat.mul_sub_left_distrib,
        mul_comm i.1 r]; have := Nat.mul_le_mul_left r hij.1; omega, Equiv.symm_apply_apply]
  · simp only [dite_eq_right hij, Pi.zero_apply]; split_ifs with hlt
    · rw [delayShift_apply, dite_eq_right fun hle ↦
        hij ⟨h2.mp hle, by have := h1.mp hlt; omega⟩]
    · rfl

end TerminationAndDelay

end Papers.arxiv_2402_13603

end
